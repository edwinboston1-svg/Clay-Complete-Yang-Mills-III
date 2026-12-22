/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
import Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D

/-!
# From restricted dyadic orders to the spanning annulus estimate

Use a single reference event for every exponent. Only the large
radii inside the requested ultraviolet window require moment input.
The final bound is on the full diagonal Wilson measure.
-/
namespace Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false
noncomputable section

abbrev F₂ := FullPlaquetteExponentForTheWilsonAnnulus4D.fundamental
local notation "dyRate" => DyadicMomentsToExponentialTailsAndIntegrals4D.rate

theorem select_strength {a B : ℝ} (ha : 0 < a) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ 0 < (a * C)⁻¹ ∧ (a * C)⁻¹ ≤ a⁻¹ ∧ (a * C)⁻¹ ≤ dyRate B / 2 := by
  let c := min a⁻¹ (dyRate B / 2)
  have hRate := DyadicMomentsToExponentialTailsAndIntegrals4D.rate_pos hB
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hca : c ≤ a⁻¹ := min_le_left _ _
  have hc' : a ≤ c⁻¹ := (le_inv_comm₀ ha hc).mpr hca
  refine ⟨c⁻¹ / a, (one_le_div ha).mpr hc', ?_⟩
  rw [mul_div_cancel₀ _ ha.ne', inv_inv]
  exact ⟨hc, hca, min_le_right _ _⟩

/-- The orders are required only above the reference crossover. -/
def largeOrders (M : ℕ) [NeZero M] (ε ε₀ B : ℝ) (j R : ℕ) (β : ℝ) : Prop :=
  2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
    dyadicBound F₂.wilsonPlaq β R
      (sparse F₂ ε (2 * R) (annulusCap F₂ ε F₂.c_R⁻¹ j R) (box M j))
      (spanningCutSetGoodEvent4D F₂ ε₀ (twoLoopTorusSide M (fun i ↦ i) j) R)
      (plaqCubeCellField F₂.wilsonPlaq 0) B

theorem su2_orders_all_radii (M : ℕ) [NeZero M] {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B)
    (ε₀ : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F₂ ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope F₂ ≤ δ j) :
    let β := faithfulTwoLoopBetaSchedule F₂ b δ
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → largeOrders M ε ε₀ B j R (β j) →
        ymExpect4D SU2Group F₂.wilsonPlaq (β j) (box M j)
          (annulusWeight F₂ (twoLoopTorusSide M (fun i ↦ i) j) (β j)
            (F₂.c_R * C)⁻¹ ε₀ R) ≤ A := by
  intro β
  obtain ⟨C, hC, hc, hcc, hRate⟩ := select_strength F₂.hc_R_pos hB
  let c := (F₂.c_R * C)⁻¹
  let K := (2 + 8 * c) * (2 * (M : ℝ)) ^ 4
  have hK : 0 ≤ K := by unfold K c; positivity
  refine ⟨C, max (1 + Real.exp 50) (1 + Real.sqrt 2 + K), hC,
    le_max_of_le_left (le_add_of_nonneg_right (Real.exp_pos _).le), ?_⟩
  filter_upwards [fixed_sparse_change F₂ M hε (inv_nonneg.mpr F₂.hc_R_pos.le),
    eventually_ge_atTop 1] with j he hj
  intro R hR hA
  rcases le_or_gt (c * (R : ℝ) ^ 4) (2 * β j) with h|h
  · have hpos := mul_pos F₂.hc_R_pos (zero_lt_one.trans_le hC)
    exact le_max_of_le_left (su2_diagonal M C hC ε₀ hb hδ j hj R hR
      ((inv_mul_le_iff₀ hpos).mp h))
  refine le_max_of_le_right ?_
  let L := twoLoopTorusSide M (fun i ↦ i) j
  let S := sparse F₂ ε (2 * R) (annulusCap F₂ ε F₂.c_R⁻¹ j R) (box M j)
  let D := spanningCutSetGoodEvent4D F₂ ε₀ L R
  have hS : MeasurableSet S := sparse_meas F₂ ε _ _
  have hD : MeasurableSet D := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    F₂ ε₀ (M := L) (R := R)).2.1
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group F₂.rep
  have hf : Continuous (plaqCubeCellField F₂.wilsonPlaq (N := box M j) 0) :=
    continuous_plaqCubeCellField hs _
  have hφ := abs_wilsonPlaq_le_and_one_pos F₂
  have hO := hA (h.trans_le (mul_le_mul_of_nonneg_right hcc (by positivity)))
  have hm := restricted_mgf_of_dyadic hs (β j) hR hS hD hf.measurable
    (abs_plaqCubeCellField_le _ hφ.1 hφ.2 0) hB hO hc hRate
  have hx := (he (β j) (schedule_floor F₂ hb hδ j) R hR).2 c hc.le hcc ε₀
  have hz : Real.exp (-((R : ℝ) ^ 4) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hh := (le_abs_self _).trans (hx.trans (mul_le_of_le_one_right hK hz))
  rw [add_comm _ K]
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl hm)

theorem su2_spanning_estimate (M : ℕ) [NeZero M] {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B)
    (ε₀ ℓ δuv : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F₂ ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope F₂ ≤ δ j)
    (ho : ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      largeOrders M ε ε₀ B j R (faithfulTwoLoopBetaSchedule F₂ b δ j)) :
    let β := faithfulTwoLoopBetaSchedule F₂ b δ
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
        let L := twoLoopTorusSide M (fun i ↦ i) j
        ymExpect4D SU2Group F₂.wilsonPlaq (β j) (cube4 L)
          ((spanningCutSetGoodEvent4D F₂ ε₀ L R).indicator
            (fun U ↦ Real.exp (((F₂.c_R * C)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred SU2Group F₂.wilsonPlaq (β j) L R
                (plaqCubeCellField F₂.wilsonPlaq) 0 U|))) ≤ A := by
  intro β
  obtain ⟨C, A, hC, hA, he⟩ := su2_orders_all_radii M hε hB ε₀ hb hδ
  refine ⟨C, A, hC, hA, ?_⟩
  filter_upwards [he, ho] with j hj h
  exact fun R hR hu ↦ hj R hR (h R hR hu)

end
end Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
