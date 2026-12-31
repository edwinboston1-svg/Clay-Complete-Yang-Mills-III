/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ThreeWilsonPairsAtCouplingPower126InOneChart4D
import Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D

/-!
# Uniform weighted angular laws for the three Wilson fields
-/

namespace Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D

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

open Aperanton.ThreeWilsonPairsAtCouplingPower126InOneChart4D
  (short_pseudo short_stress short_difference)
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D (weighted_pseudo weighted_stress)
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

local notation "c₀" => (fun _ : Fin 4 ↦ false)

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem weighted_corner (ε ε' : Fin 4 → Bool) (w : Word κ) (w' : Word κ') :
    Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 * cornerWordKernel ε ε' w w' x -
      12 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2)) cofinite (𝓝 0) := by
  have h0 : Tendsto (fun x : SiteZ4 ↦ (12 : ℝ) *
      ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (weight x * (normSq x ^ 4 * pairEntries w w' x (ε, k) (ε', k') - pairPim w w' x k k')))
      cofinite (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset κ) fun k _ ↦
      tendsto_finsetSum (Finset.univ : Finset κ') fun k' _ ↦
        (weighted_pair w w' (ε, k) (ε', k')).const_mul
          (w.wt k * w'.wt k')).const_mul (12 : ℝ)
    simp only [mul_zero,Finset.sum_const_zero] at h
    exact h
  have key : ∀ x : SiteZ4, (12 : ℝ) *
      ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (normSq x ^ 4 * pairEntries w w' x (ε, k) (ε', k') - pairPim w w' x k k') =
      normSq x ^ 4 * cornerWordKernel ε ε' w w' x -
        12 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := fun x ↦ by
    have e : ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (normSq x ^ 4 * pairEntries w w' x (ε, k) (ε', k') - pairPim w w' x k k') =
        normSq x ^ 4 * (∑ k : κ, ∑ k' : κ',
            w.wt k * w'.wt k' * pairEntries w w' x (ε, k) (ε', k')) -
          ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' * pairPim w w' x k k' := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    unfold cornerWordKernel
    rw [e,sum_letters_pairPim]
    ring
  refine h0.congr fun x ↦ ?_
  rw [← key, mul_left_comm (weight x) 12, Finset.mul_sum (a := weight x)]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

theorem weighted_diff :
    Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 *
      cornerWordKernel c₀ c₀ diffWord diffWord x - diffLimit x)) cofinite (𝓝 0) := by
  refine (weighted_corner c₀ c₀ diffWord diffWord).congr fun x ↦ ?_
  rw [angWord_diff]
  unfold diffLimit
  ring

set_option maxHeartbeats 900000 in
-- Compare the two error rates in the same supremum norm shell.
theorem short_window {Kf Lf : SiteZ4 → ℝ} {C₀ : ℝ}
    (hlim : Tendsto (fun x : SiteZ4 ↦ weight x * (normSq x ^ 4 * Kf x - Lf x)) cofinite (𝓝 0))
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ {t : ℕ}, T₀ ≤ t → ∀ {x : SiteZ4}, t ≤ infNormZ4 x →
      infNormZ4 x + 1 ≤ 8 * t → ∀ {V : ℝ}, (t : ℝ) ^ 9 * |V - Kf x| ≤ C₀ →
        Real.sqrt t * |normSq x ^ 4 * V - Lf x| ≤ ε := by
  have hk := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx ↦ Finset.le_sup hx⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 256 ^ 4 * C₀ := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt ((2 * C / ε)^2)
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
  have ht9 : (0 : ℝ) < (t : ℝ) ^ 9 := pow_pos ht0 9
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |V - Kf x| := ⟨_, rfl⟩
  rw [← hD] at hV
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact abs_nonneg _
  have hd : D ≤ C₀ / (t : ℝ) ^ 9 := by
    rw [le_div_iff₀ ht9,mul_comm D]
    exact hV
  have h1 : normSq x ^ 4 * D ≤ C / (t : ℝ) := by
    have h8 : normSq x ^ 4 * D ≤ 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 9) :=
      mul_le_mul hQ4 hd hD0 (by positivity)
    have h9 : 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 9) = C / (t : ℝ) := by
      rw [eq_div_iff ht0.ne',hC]
      calc 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 9) * (t : ℝ)
          = 256 ^ 4 * (C₀ / (t : ℝ) ^ 9 * (t : ℝ) ^ 9) := by ring
        _ = 256 ^ 4 * C₀ := by rw [div_mul_cancel₀ _ ht9.ne']
    rw [h9] at h8
    exact h8
  have h2 : Real.sqrt t * (C / (t : ℝ)) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht0]
    have h3 : 2 * C / ε < Real.sqrt t :=
      Real.lt_sqrt_of_sq_lt (hT₁.trans_le (by exact_mod_cast htT))
    rw [div_lt_iff₀ hε] at h3
    have h6 := mul_le_mul_of_nonneg_left h3.le (Real.sqrt_nonneg (t:ℝ))
    rw [← mul_assoc _ _ ε, ← sq, Real.sq_sqrt ht0.le] at h6
    linarith only [h6]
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

theorem pseudo_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 18 ≤ M → (t : ℝ) ^ 126 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          Real.sqrt t * |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqDualPseudoscalarField χ z)
              (plaqDualPseudoscalarField χ (atSite z x))) - -1 / (4 * π ^ 4)| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := short_window (C₀ := bilPairCost 1 6 1 / 16) weighted_pseudo hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := short_pseudo he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

theorem stress_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 18 ≤ M → (t : ℝ) ^ 126 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          Real.sqrt t * |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 1 z)
              (plaqStressTensorField χ 0 1 (atSite z x))) - offLimit x| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := short_window (C₀ := bilPairCost 1 6 1 / 16) weighted_stress hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := short_stress he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

theorem difference_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 18 ≤ M → (t : ℝ) ^ 126 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          Real.sqrt t * |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (ivfsWeylCurvDiff su2FundRep z)
              (ivfsWeylCurvDiff su2FundRep (atSite z x))) - diffLimit x| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := short_window (C₀ := 16 * bilPairCost 1 6 1) weighted_diff hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := short_difference he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

end
end Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D
