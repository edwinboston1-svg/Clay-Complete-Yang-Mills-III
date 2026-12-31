/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.WeightedGreenRemainderAndWilsonCornerWords4D
import Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

/-!
# Weighted errors of the two original Wilson pairs and their signed odd rows

Retain the full normalization when estimating the two rows. A common
positive factor then cancels for the finite Haar comparison.
-/

namespace Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D

open Filter Topology
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax infNorm_ax ax_zero normSq_ax)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D (cornerFace bilPairCost)
open Aperanton.PairOfTwoWordsOfCornerBilinears4D
open Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D
  (all_pseudoscalar_pairs all_offdiag_pairs)
open scoped Real

open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D

open Aperanton.WeightedGreenRemainderAndWilsonCornerWords4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

theorem weighted_pseudo :
    Tendsto (fun x : SiteZ4 ↦ weight x *
      (normSq x ^ 4 * wordKernel pseudoWord pseudoWord x - -1 / (4 * π ^ 4)))
      cofinite (𝓝 0) := by
  refine (weighted_word pseudoWord pseudoWord).congr' ?_
  filter_upwards [eventually_one_le_normSq] with x hx
  have hQ : normSq x ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
  have hd : (4 * π ^ 2 * normSq x) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (by positivity) hQ)
  have hd2 : (4 * π ^ 4 : ℝ) ≠ 0 := by positivity
  have e : 3072 * (-(1 / 768) * normSq x ^ 2) / (4 * π ^ 2 * normSq x) ^ 2 =
      -1 / (4 * π ^ 4) := by
    rw [div_eq_div_iff hd hd2]
    ring
  rw [angWord_pseudo,e]

theorem weighted_stress :
    Tendsto (fun x : SiteZ4 ↦ weight x *
      (normSq x ^ 4 * wordKernel offWord offWord x - offLimit x)) cofinite (𝓝 0) := by
  refine (weighted_word offWord offWord).congr fun x ↦ ?_
  rw [angWord_off]
  unfold offLimit
  ring

set_option maxHeartbeats 900000 in
-- Compare the two error rates in the same supremum norm shell.
theorem weighted_window {Kf Lf : SiteZ4 → ℝ} {C₀ : ℝ}
    (hlim : Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 * Kf x - Lf x)) cofinite (𝓝 0))
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ {t : ℕ}, T₀ ≤ t → ∀ {x : SiteZ4}, t ≤ infNormZ4 x →
      infNormZ4 x + 1 ≤ 8 * t → ∀ {V : ℝ}, (t : ℝ) ^ 18 * |V - Kf x| ≤ C₀ →
        Real.sqrt t * |normSq x ^ 4 * V - Lf x| ≤ ε := by
  have hk := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx ↦ Finset.le_sup hx⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 256 ^ 4 * C₀ := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (K + 1) (max 2 T₁), le_max_of_le_right (le_max_left 2 T₁), ?_⟩
  intro t ht x hxt hx8 V hV
  have ht2 : 2 ≤ t := (le_max_of_le_right (le_max_left 2 T₁)).trans ht
  have htK : K + 1 ≤ t := (le_max_left _ _).trans ht
  have htT : T₁ ≤ t := (le_max_of_le_right (le_max_right 2 T₁)).trans ht
  have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htr]
  have hxk : dist (weight x * (normSq x ^ 4 * Kf x - Lf x)) 0 < ε / 2 := by
    by_contra hcon
    have h1 := hK x (hk.mem_toFinset.mpr hcon)
    omega
  rw [Real.dist_eq, sub_zero, abs_mul,
    abs_of_nonneg (show 0 ≤ weight x from Real.sqrt_nonneg _)] at hxk
  have hN : (infNormZ4 x : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 x ≤ 8 * t := by omega
    exact_mod_cast h1
  have h4 := normSq_le x
  have h5 : (infNormZ4 x : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQ : normSq x ≤ 256 * (t : ℝ) ^ 2 := by nlinarith only [h4,h5]
  have hQ4 : normSq x ^ 4 ≤ 256 ^ 4 * (t : ℝ) ^ 8 := by
    have h7 := pow_le_pow_left₀ (normSq_nonneg x) hQ 4
    calc normSq x ^ 4 ≤ (256 * (t : ℝ) ^ 2) ^ 4 := h7
      _ = 256 ^ 4 * (t : ℝ) ^ 8 := by ring
  have ht18 : (0 : ℝ) < (t : ℝ) ^ 18 := pow_pos ht0 18
  have ht10 : (0 : ℝ) < (t : ℝ) ^ 10 := pow_pos ht0 10
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |V - Kf x| := ⟨_, rfl⟩
  rw [← hD] at hV
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact abs_nonneg _
  have hd : D ≤ C₀ / (t : ℝ) ^ 18 := by
    rw [le_div_iff₀ ht18,mul_comm D]
    exact hV
  have h1 : normSq x ^ 4 * D ≤ C / (t : ℝ) ^ 10 := by
    have h8 : normSq x ^ 4 * D ≤ 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 18) :=
      mul_le_mul hQ4 hd hD0 (by positivity)
    have h9 : 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 18) = C / (t : ℝ) ^ 10 := by
      rw [eq_div_iff ht10.ne',hC]
      calc 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 18) * (t : ℝ) ^ 10
          = 256 ^ 4 * (C₀ / (t : ℝ) ^ 18 * (t : ℝ) ^ 18) := by ring
        _ = 256 ^ 4 * C₀ := by rw [div_mul_cancel₀ _ ht18.ne']
    rw [h9] at h8
    exact h8
  have h2 : Real.sqrt t * (C / (t : ℝ) ^ 10) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht10]
    have h3 : 2 * C / ε < (t : ℝ) := hT₁.trans_le (by exact_mod_cast htT)
    rw [div_lt_iff₀ hε] at h3
    have h6 : Real.sqrt t * (t : ℝ) ≤ (t : ℝ) ^ 10 := by
      calc
        _ ≤ (t : ℝ) * t := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith only [htr]⟩) ht0.le
        _ ≤ _ := by
          rw [← sq]
          exact pow_le_pow_right₀ (by linarith only [htr]) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h3.le (Real.sqrt_nonneg (t:ℝ)),
      mul_le_mul_of_nonneg_right h6 hε.le]
  have hw : Real.sqrt t ≤ weight x := Real.sqrt_le_sqrt (by exact_mod_cast hxt)
  have e : normSq x ^ 4 * V - Lf x =
      normSq x ^ 4 * (V - Kf x) + (normSq x ^ 4 * Kf x - Lf x) := by ring
  rw [e]
  have h3 := abs_add_le (normSq x ^ 4 * (V - Kf x)) (normSq x ^ 4 * Kf x - Lf x)
  have h10 : |normSq x ^ 4 * (V - Kf x)| = normSq x ^ 4 * D := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4),hD]
  refine (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (t : ℝ))).trans ?_
  rw [mul_add,h10]
  have hu := (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (t : ℝ))).trans h2
  have hv := (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans hxk.le
  linarith only [hu,hv]

theorem weighted_pseudo_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          Real.sqrt t * |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqDualPseudoscalarField χ z)
              (plaqDualPseudoscalarField χ (atSite z x))) - -1 / (4 * π ^ 4)| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := weighted_window (C₀ := bilPairCost 1 6 1 / 16) weighted_pseudo hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := all_pseudoscalar_pairs he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

theorem weighted_stress_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          Real.sqrt t * |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 1 z)
              (plaqStressTensorField χ 0 1 (atSite z x))) - offLimit x| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := weighted_window (C₀ := bilPairCost 1 6 1 / 16) weighted_stress hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := all_offdiag_pairs he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

def decay (n : ℕ) : ℝ := 1 / Real.sqrt n

theorem decay_pos {n : ℕ} (hn : 0 < n) : 0 < decay n := by
  unfold decay
  positivity

theorem decay_anti {m n : ℕ} (hm : 0 < m) (hle : m ≤ n) : decay n ≤ decay m :=
  one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hle))

theorem weighted_axis (o : Channel) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → T ≤ t →
      16*t^36 ≤ M → (t : ℝ)^300 ≤ β → ∀ z : Site4D (cube4 M), ∀ r : ℕ,
      0 < r → t ≤ r → r + 1 ≤ 8*t →
      |(r : ℝ)^8 * signal o β z (ax r) - coeff o| ≤ decay t * (ε * coeff o) := by
  have he := mul_pos hε (coeff_pos o)
  obtain ⟨T,hT⟩ := weighted_pseudo_law he
  obtain ⟨R,hR⟩ := weighted_stress_law he
  refine ⟨max 1 (max T R), le_max_left _ _, ?_⟩
  intro M m t _ β hM hm ht hs hb z r hr h₁ h₂
  have ht₀ : 0 < t := by omega
  have ht : max T R ≤ t := by omega
  unfold decay
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm _ (Real.sqrt t)]
  have ha : t ≤ infNormZ4 (ax r) := by simpa [infNorm_ax] using h₁
  have hu : infNormZ4 (ax r) + 1 ≤ 8*t := by simpa [infNorm_ax] using h₂
  rw [signal_eq, ← abs_neg]
  cases o with
  | pseudo =>
    have h := hT hM hm (le_trans (le_max_left _ _) ht) hs hb z ha hu
    rw [normSq_ax, Int.cast_natCast, ← pow_mul] at h
    unfold coeff at h
    unfold mark coeff
    convert h using 3
    ring
  | stress =>
    have hn : (r : ℤ) ≠ 0 := by omega
    have h := hR hM hm (le_trans (le_max_right _ _) ht) hs hb z ha hu
    rw [offLimit_ax hn, normSq_ax, Int.cast_natCast, ← pow_mul] at h
    unfold coeff at h
    unfold mark coeff
    convert h using 3
    ring

/-- The factor is small already at a fixed explicit scale. -/
theorem decay_small {n : ℕ} (hn : 2304 ≤ n) : decay n ≤ 1/48 := by
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 48)
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  exact_mod_cast (by norm_num; exact hn : 48 ^ 2 ≤ n)

theorem weighted_rows (o : Channel) :
    ∃ T : ℕ, 2304 ≤ T ∧ ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 0 < w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      ∀ z : Site4D (cube4 M), let δ := decay (128*w)
      (0 < late o β z w ∧ (1-δ) * late o β z w ≤ 256 * (1+δ) * late o β z (2*w)) ∧
      ∀ D : ℕ, 8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ δ * (coeff o / 2) →
        0 < lateQ D o β z w ∧
        (1-δ) * lateQ D o β z w ≤ 256 * (1+δ) * lateQ D o β z (2*w) := by
  obtain ⟨T,_,hT⟩ := weighted_axis o (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨max 2304 T, le_max_left _ _, ?_⟩
  intro M m w _ β hM hm hw ht hs hb z ε
  have he : 0 < ε := decay_pos (by positivity)
  have he' : ε < 1 := lt_of_le_of_lt (decay_small (by omega)) (by norm_num)
  have hx := hT hM hm (le_trans (le_max_right _ _) ht) hs hb z
  constructor
  · apply retain_of he he' (coeff_pos o) hw (signal o β z)
    intro r hr h₁ h₂
    exact (hx r hr h₁ h₂).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (coeff_pos o).le (by norm_num)) he.le)
  intro D hd heD
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h (r : ℕ) (hr : 0 < r) (h₁ : 128*w ≤ r) (h₂ : r+1 ≤ 8*(128*w)) :
      |(r : ℝ)^8 * priced D o β z (ax r) - coeff o| ≤ ε * coeff o := by
    have hu : (r : ℝ) ≤ 1024 * (w : ℝ) := by exact_mod_cast (by omega : r ≤ 1024*w)
    have h₃ := perturb (by positivity) (pow_le_pow_left₀ (by positivity) hu 8)
      (hx r hr h₁ h₂) (price_pair o z (ax r) hp.le hd)
    unfold allowance at heD
    change _ ≤ decay (128*w) * (coeff o / 2) at heD
    change _ ≤ decay (128*w) * coeff o
    exact h₃.trans (by linarith only [heD])
  have hq (b : ℕ) : oddRow (priced D o β z) b = (β^2 / shiftedZ M β) * lateQ D o β z b := by
    unfold oddRow priced lateQ
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  obtain ⟨hu,hv⟩ := retain_of he he' (coeff_pos o) hw (priced D o β z) h
  rw [hq] at hu
  rw [hq, hq] at hv
  have hn := div_pos (pow_pos hp 2) (shiftedZ_pos M β)
  refine ⟨pos_of_mul_pos_right hu hn.le, le_of_mul_le_mul_left ?_ hn⟩
  linarith only [hv]

end
end Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
