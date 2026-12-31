/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D
import Aperanton.HaarDegreeAtThePhysicalWilsonMaskAndBox4D

/-!
# The actual masked rows and signed stress predictor on the wider window

Reapply the calibrated joint test of HaarDegreeAtThePhysicalWilsonMaskAndBox4D
without changing the odd rows, the drift, the mask, the displaced box or
the common degree. Only selected links need the longer chart.
-/

namespace Aperanton.SignedMasksAndTheStressBudgetAtCouplingPower1264D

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
open scoped Real

open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D

open Aperanton.WeightedGreenRemainderAndWilsonCornerWords4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

open Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D (pseudo_law stress_law)
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D (decay decay_pos decay_small)
open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open Aperanton.TwoSidedStressBoxAndTheSignedWilsonLogResponse4D
  (loss reference interval in_interval compare_loss)
open Aperanton.HaarDegreeAtThePhysicalWilsonMaskAndBox4D (degree covers_width degree_spec)
open Aperanton.WilsonStressBoxAndRetention4D
open Aperanton.ClayYangMillsDefs Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D (schedule_step)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D SU2Group L₂
local notation "coupling" => twoLoopBetaSchedule SU2Group L₂

theorem short_axis (o : Channel) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → T ≤ t →
      16*t^18 ≤ M → (t : ℝ)^126 ≤ β → ∀ z : Site4D (cube4 M), ∀ r : ℕ,
      0 < r → t ≤ r → r + 1 ≤ 8*t →
      |(r : ℝ)^8 * signal o β z (ax r) - coeff o| ≤ decay t * (ε * coeff o) := by
  have he := mul_pos hε (coeff_pos o)
  obtain ⟨T,hT⟩ := pseudo_law he
  obtain ⟨R,hR⟩ := stress_law he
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

theorem short_rows (o : Channel) :
    ∃ T : ℕ, 2304 ≤ T ∧ ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 0 < w →
      T ≤ 128*w → 16*(128*w)^18 ≤ M → ((128*w : ℕ) : ℝ)^126 ≤ β →
      ∀ z : Site4D (cube4 M), let δ := decay (128*w)
      (0 < late o β z w ∧ (1-δ) * late o β z w ≤ 256 * (1+δ) * late o β z (2*w)) ∧
      ∀ D : ℕ, 8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ δ * (coeff o / 2) →
        0 < lateQ D o β z w ∧
        (1-δ) * lateQ D o β z w ≤ 256 * (1+δ) * lateQ D o β z (2*w) := by
  obtain ⟨T,_,hT⟩ := short_axis o (show (0:ℝ) < 1/2 by norm_num)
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

theorem drift_126 {β : ℕ → ℝ} {C : ℝ} {J : ℕ}
    (hp : ∀ k, 0 < β k) (hc : 0 ≤ C)
    (h : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    {m n t : ℕ} (hn : J ≤ n) (hm : n < m) (hd : m - n ≤ t)
    (ht : 1 ≤ t) (hC : 2 * C ≤ t) (hb : (t : ℝ) ^ 126 ≤ β m) :
    1 - decay t ≤ (β n / β (n+1))^2 ∧ (β n / β (n+1))^2 ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := schedule_span h hn hm.le
  have h₂ := (schedule_span h (n := n+1) (by omega) hm).1
  have h₃ := mul_le_mul_of_nonneg_right
    (show ((m-n:ℕ):ℝ) ≤ t by exact_mod_cast hd) hc
  have h₄ : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [ht']⟩
  have h₅ : 2*(t:ℝ)*C * Real.sqrt t ≤ β m := by
    calc
      _ ≤ 2*(t:ℝ)*C * t := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ ≤ (t:ℝ)^3 := by linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg (t:ℝ))]
      _ ≤ _ := (pow_le_pow_right₀ ht' (by norm_num : 3 ≤ 126)).trans hb
  have ht₀ : (0:ℝ) < t := by linarith only [ht']
  have h₆ : 2*(t:ℝ)*C ≤ decay t * β m := by
    rw [decay, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h₅
  have h₇ : 1-decay t/2 ≤ β n / β m := by
    rw [le_div_iff₀ (hp m)]
    linarith only [h₁.2,h₃,h₆]
  have h₈ := h₇.trans (div_le_div_of_nonneg_left (hp n).le (hp _) h₂)
  exact ⟨by linarith only [h₈, sq_nonneg (β n / β (n+1) - 1)],
    pow_le_one₀ (div_nonneg (hp _).le (hp _).le) ((div_le_one (hp _)).mpr (h n hn).1)⟩

theorem masks_126 (o : Channel) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    ∃ J T : ℕ, 2304 ≤ T ∧ ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ) (j m w H : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M K m))) (A : Finset ℕ),
      let βs := coupling b e
      let N := twoLoopTorusSide M K m
      let g := drift o βs m
      J ≤ j → 0 < w → T ≤ H → A ⊆ Finset.range (m-j) →
      (∀ i ∈ A, H ≤ radius w i ∧ 16*(radius w i)^18 ≤ N ∧
        (radius w i : ℝ)^126 ≤ βs m) →
      Paid (rows o βs m w z) g A H ∧
      ∀ D : ℕ, 8 * Real.exp 1 * βs m ≤ D →
        (∀ i ∈ A, allowance N D (2^i*w) (βs m) ≤ decay (radius w i)*(coeff o / 2)) →
        Paid (contracts D o βs m w z) g A H := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (schedule_step hb hl he)
  obtain ⟨T,hT₀,hT⟩ := short_rows o
  obtain ⟨B,hB⟩ := exists_nat_gt (2*(4*c₁))
  have hc := (oneLoopSlope_and_dyadicStep_pos SU2Group L₂).1
  obtain ⟨_,hpos,_⟩ := twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hb hl
  refine ⟨J,max T B,hT₀.trans (le_max_left _ _),?_⟩
  intro M _ K j m w H z A βs N g hj hw hH hA hp
  have ht := (le_max_left _ _).trans hH
  have hr := fun i (hi : i ∈ A) ↦ (hp i hi).1
  have hg (i : ℕ) (hi : i ∈ A) : 1 - decay (radius w i) ≤ g i := by
    have hi' := Finset.mem_range.mp (hA hi)
    have hd : m-(m-i-1) ≤ radius w i := by
      have hs : i < 2^i*w := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hw)
      unfold radius
      omega
    have hC : 2*(4*c₁) ≤ (radius w i : ℝ) :=
      hB.le.trans (by exact_mod_cast ((le_max_right _ _).trans hH).trans (hr i hi))
    have hg' := (drift_126 hpos (show 0 ≤ 4*c₁ by positivity) hJ (by omega : J ≤ m-i-1)
      (by omega : m-i-1 < m) hd (radius_pos hw i) hC (hp i hi).2.2).1
    rw [show m-i-1+1 = m-i by omega] at hg'
    unfold g drift
    cases o with
    | stress => exact sub_le_self _ (decay_pos (radius_pos hw i)).le
    | pseudo => exact hg'
  obtain ⟨l,hl'⟩ := twoLoopTorusSide_even M K m
  have hN : twoLoopTorusSide M K m = 2*l := hl'.trans (two_mul l).symm
  have hs (i : ℕ) (hi : i ∈ A) : 2 ≤ l := by
    have hx := (hp i hi).2.1
    have hN' : N = 2*l := hN
    have hrp := pow_pos (radius_pos hw i) 18
    omega
  constructor
  · apply pay hw (hT₀.trans ht) hA hr hg
    intro i hi
    unfold rows
    rw [pow_succ', mul_assoc 2]
    exact (hT hN (hs i hi) (by positivity : 0 < 2^i*w)
      (ht.trans (hr i hi)) (hp i hi).2.1 (hp i hi).2.2 z).1
  intro D hd hcost
  apply pay hw (hT₀.trans ht) hA hr hg
  intro i hi
  unfold contracts
  rw [pow_succ', mul_assoc 2]
  exact (hT hN (hs i hi) (by positivity : 0 < 2^i*w)
    (ht.trans (hr i hi)) (hp i hi).2.1 (hp i hi).2.2 z).2 D hd (hcost i hi)

theorem unweighted {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T ≤ t →
      16 * t ^ 18 ≤ M → (t : ℝ) ^ 126 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 1 z)
              (plaqStressTensorField χ 0 1 (atSite z x))) - offLimit x| ≤ ε := by
  obtain ⟨T,hT⟩ := stress_law he
  refine ⟨max 1 T,?_⟩
  intro M m t _ β hM hm ht hs hb z x hx hx'
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht'
  exact (le_mul_of_one_le_left (abs_nonneg _) h).trans
    (hT hM hm (by omega) hs hb z hx hx')

theorem interval_126 :
    ∃ T : ℕ, ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 8 ≤ w →
      T ≤ 128*w → 16*(128*w)^18 ≤ M → ((128*w : ℕ) : ℝ)^126 ≤ β →
      ∀ z : Site4D (cube4 M), interval (signal .stress β z) w ∧
      ∀ D : ℕ, 8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ coeff .stress / 20000 →
        interval (priced D .stress β z) w := by
  obtain ⟨T,hT⟩ := unweighted
    (show 0 < coeff .stress / 20000 from div_pos (coeff_pos _) (by norm_num))
  refine ⟨T, ?_⟩
  intro M m w _ β hM hm hw ht hs hb z
  have hw' : 0 < w := by omega
  constructor
  · refine in_interval hw (signal .stress β z) ?_
    intro x hx hx'
    rw [signal_eq, neg_neg]
    exact (hT hM hm ht hs hb z (by omega : 128*w ≤ infNormZ4 x) (by omega)).trans
      (by linarith only [coeff_pos .stress])
  intro D hd heD
  refine in_interval hw (priced D .stress β z) ?_
  intro x hx hx'
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h₀ := hT hM hm ht hs hb z (by omega : 128*w ≤ infNormZ4 x) (by omega)
  have h₁ : (infNormZ4 x : ℝ) ≤ 256 * (w : ℝ) := by exact_mod_cast hx'
  have h₂ : 0 ≤ normSq x := (sq_nonneg _).trans (sq_infNorm_le_normSq x)
  have h₃ : normSq x ≤ (1024 * (w : ℝ))^2 := by
    linarith only [normSq_le x, pow_le_pow_left₀ (by positivity) h₁ 2, sq_nonneg (w : ℝ)]
  have h₄ : |-signal .stress β z x - -priced D .stress β z x| ≤
      β^2 * (faces M : ℝ) * (1/2 : ℝ)^D := by
    rw [neg_sub_neg, abs_sub_comm]
    exact price_pair .stress z x hp.le hd
  rw [signal_eq, neg_neg] at h₄
  have h₅ := pow_le_pow_left₀ h₂ h₃ 4
  rw [← pow_mul] at h₅
  refine (perturb (by positivity) h₅ h₀ h₄).trans ?_
  unfold allowance at heD
  norm_num only [Nat.reduceMul]
  linarith only [heD]

theorem log_budget_126 :
    ∃ T : ℕ, ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 8 ≤ w →
      T ≤ 128*w → 16*(128*w)^18 ≤ M → ((128*w : ℕ) : ℝ)^126 ≤ β →
      ∀ z : Site4D (cube4 M),
      let B := loss (signal .stress (reference w β) z) w
      let A := loss (signal .stress β z) w
      0 < B ∧ 0 < A ∧ |Real.log (A/B)| ≤ 1/4 ∧ Real.log (A/B) + 1/2^29 < 28483/100000 ∧
      2 * (early β z w - displaced β z w) < early β z w / 48 ∧
      ∀ D : ℕ, 8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ coeff .stress / 20000 →
        let F := priced D .stress β z
        0 < loss F w ∧ |Real.log (loss F w/B)| ≤ 1/4 ∧
        Real.log (loss F w/B) + 1/2^29 < 28483/100000 ∧
        2 * (earlyOf F w - displacedOf F w) < earlyOf F w / 48 := by
  obtain ⟨T,hT⟩ := interval_126
  refine ⟨T,?_⟩
  intro M m w _ β hM hm hw ht hs hb z B A
  have hw' : 0 < w := by omega
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hr : β ≤ reference w β := le_max_of_le_left (by linarith)
  have hg := (hT hM hm hw ht hs (hb.trans hr) z).1
  obtain ⟨hf,hD⟩ := hT hM hm hw ht hs hb z
  obtain ⟨h₁,h₂,h₃⟩ := compare_loss hf hg
  refine ⟨lt_of_lt_of_le (by norm_num) hg.2.1,lt_of_lt_of_le (by norm_num) hf.2.1,h₁,h₂,h₃,?_⟩
  intro D hd heD
  have hu := hD D hd heD
  exact ⟨lt_of_lt_of_le (by norm_num) hu.2.1,compare_loss hu hg⟩

theorem joint_126 (o : Channel) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * c₁ ≤ b) (hl : ∀ n, -c₁ ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    ∃ J T : ℕ, 2304 ≤ T ∧ ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ) (j m w H p : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M K m))) (A : Finset ℕ),
      let βs := coupling b e
      let N := twoLoopTorusSide M K m
      let g := drift o βs m
      let v := 2^(m-j)*w
      let q := 128*v
      let D := degree N m q (βs m) + p
      J ≤ j → 0 < w → T ≤ H → A ⊆ Finset.range (m-j) →
      (∀ i ∈ A, H ≤ radius w i ∧ 16*(radius w i)^18 ≤ N ∧
        (radius w i : ℝ)^126 ≤ βs m) →
      Paid (rows o βs m w z) g A H ∧ Paid (contracts D o βs m w z) g A H ∧
      (H ≤ q → 16*q^18 ≤ N → (q:ℝ)^126 ≤ βs m →
        let B := loss (signal .stress (reference v (βs m)) z) v
        let F := priced D .stress (βs m) z
        0 < B ∧ Real.log (loss (signal .stress (βs m) z) v / B) + 1/2^29 < 28483/100000 ∧
        2 * (early (βs m) z v - displaced (βs m) z v) < early (βs m) z v / 48 ∧
        0 < loss F v ∧ Real.log (loss F v / B) + 1/2^29 < 28483/100000 ∧
        2 * (earlyOf F v - displacedOf F v) < earlyOf F v / 48) := by
  obtain ⟨J,T,h₀,hT⟩ := masks_126 o hb hl he
  obtain ⟨R,hR⟩ := log_budget_126
  refine ⟨J,max T R,h₀.trans (le_max_left _ _),?_⟩
  intro M _ K j m w H p z A βs N g v q D hj hw hH hA h
  have hd := (degree_spec N m q p (βs m)).1
  obtain ⟨h₁,h₂⟩ := hT K j m w H z A hj hw ((le_max_left _ _).trans hH) hA h
  refine ⟨h₁,h₂ D hd ?_,?_⟩
  · intro i hi
    have hi' := (Finset.mem_range.mp (hA hi)).le
    have hq : 128*(2^i*w) ≤ q :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi'))
    exact (covers_width (N := N) (m := m) (p := p) (βs m) o (by positivity) hq).1
  intro hq hs hβ
  have hv : 8 ≤ v := by unfold q at hq; omega
  obtain ⟨l,hl'⟩ := twoLoopTorusSide_even M K m
  have hN : twoLoopTorusSide M K m = 2*l := hl'.trans (two_mul l).symm
  have hL : 2 ≤ l := by
    have ha : 0 < q^18 := by unfold q; positivity
    have hb' : N = 2*l := hN
    omega
  obtain ⟨hB,_,_,ht,hu,hf⟩ := hR hN hL hv (by omega : R ≤ q) hs hβ z
  have hcost := (covers_width (N := N) (m := m) (p := p) (βs m) .stress
    (by omega : 0 < v) (le_refl (128*v))).2
  obtain ⟨hF,_,hx,hy⟩ := hf D hd hcost
  exact ⟨hB,ht,hu,hF,hx,hy⟩

end
end Aperanton.SignedMasksAndTheStressBudgetAtCouplingPower1264D
