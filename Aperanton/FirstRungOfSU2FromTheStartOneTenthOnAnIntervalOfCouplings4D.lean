/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D

/-!
# The first rung of SU(2) from the start `1/10`, on an interval of couplings

Namespace `Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D`.

The two-loop step of the carrier of SU(2) is `T₂(y) = y + c log 2 + (51/121) c² log 2 / y`
with `c = 11 / (6 π²)`, so the coupling `x₁ = T₂(x₀)` of the first rung is not a rational
number. This module fixes the start `x₀ = 1/10`, encloses `x₁`, and states the first rung
from a hypothesis on every coupling of the enclosure, with no two-loop step in it.

* `su2_carrierTwoLoopStep_tenth_bounds`: `32956 / 100000 ≤ T₂(1/10) ≤ 32957 / 100000`.
* `su2_first_rung_from_tenth_of_three_totals`: if `threeTotals w < exp (1 / 90)` on the slice
  `4³` at Wilson's weight `w = exp (β χ)` for every `β` of that interval, then the coupling
  `T₂(1/10)` has a cold box, and there is a base side `M₁ > 0` such that for every `M ≥ M₁`
  the box of the side `M` at `1/10` reads at most `1 / 700` and
  `A(T₂(1/10); 2M) ≤ A(1/10; M) + 1 / 700`.
* `su2_first_rung_from_tenth_of_variance`: the same from
  `kernelSq w q² - t² < (exp (1 / 90) - 1) (vacLevel w q²)²` at every `β` of the interval.
* `su2_first_rung_from_tenth_of_units`: the same from some `ρ ≥ 0` with `LayerBound w ρ` and
  `ρ (τ - vacLevel w q) < (exp (1 / 90) - 1) (vacLevel w q)²` at every `β` of the interval.

The fields it supplies: `hlt` of `su2_first_rung_of_three_totals` (root 1970), `hvar` of
`su2_first_rung_of_variance` and `h` of `su2_first_rung_of_units` (root 1971), at the start
`1/10`.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D
open Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClayCompleteJaffeWittenTarget4D (killingRatio_su2_eq_four)

noncomputable section

/-- **The first step of SU(2) from the start `1/10`.** The two-loop step of the carrier of
SU(2) at `1/10` lies between `0.32956` and `0.32957`. -/
theorem su2_carrierTwoLoopStep_tenth_bounds :
    32956 / 100000 ≤ carrierTwoLoopStep
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) (1 / 10) ∧
      carrierTwoLoopStep
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) (1 / 10) ≤ 32957 / 100000 := by
  have hcR : (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful).c_R = 4 := killingRatio_su2_eq_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hπlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hπhi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hl_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hL0 : 0 ≤ Real.log 2 := le_trans (by norm_num) hl_lo.le
  have hπ2lo : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hπ2hi : Real.pi ^ 2 < 9.86961 := by nlinarith
  have hc : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) = 11 / (6 * Real.pi ^ 2) := by
    unfold faithfulOneLoopSlope
    rw [hcR]
    field_simp
    ring
  unfold carrierTwoLoopStep
  rw [hc]
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 11 / (6 * Real.pi ^ 2) := ⟨_, rfl⟩
  rw [← hcd]
  have hc_lo : (0.185755 : ℝ) ≤ c := by
    rw [hcd, le_div_iff₀ (by positivity)]
    linarith
  have hc_hi : c ≤ 0.185756 := by
    rw [hcd, div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc_lo
  have hcL_lo : (0.185755 : ℝ) * 0.6931471803 ≤ c * Real.log 2 :=
    mul_le_mul hc_lo hl_lo.le (by norm_num) hc0
  have hcL_hi : c * Real.log 2 ≤ 0.185756 * 0.6931471808 :=
    mul_le_mul hc_hi hl_hi.le hL0 (by norm_num)
  have hsq_lo : (0.185755 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc_lo 2
  have hsq_hi : c ^ 2 ≤ (0.185756 : ℝ) ^ 2 := pow_le_pow_left₀ hc0 hc_hi 2
  have hq_lo : (0.185755 : ℝ) ^ 2 * 0.6931471803 ≤ c ^ 2 * Real.log 2 :=
    mul_le_mul hsq_lo hl_lo.le (by norm_num) (sq_nonneg c)
  have hq_hi : c ^ 2 * Real.log 2 ≤ (0.185756 : ℝ) ^ 2 * 0.6931471808 :=
    mul_le_mul hsq_hi hl_hi.le hL0 (by norm_num)
  have e3 : (51 / 121 : ℝ) * c ^ 2 * Real.log 2 / (1 / 10) =
      10 * (51 / 121) * (c ^ 2 * Real.log 2) := by ring
  rw [e3]
  constructor <;> linarith

/-- **The first rung of SU(2) from the start `1/10`, from the three totals on an interval of
couplings.** If on the slice `4³`, at Wilson's weight `w = exp (β χ)` for every `β` between
`0.32956` and `0.32957`, `threeTotals w < exp (1 / 90)`, then the coupling
`x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side `M₁ > 0` such that
for every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`. -/
theorem su2_first_rung_from_tenth_of_three_totals
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      threeTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2)
        (wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) β) < Real.exp (1 / 90)) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_of_three_totals (by norm_num) (by norm_num)
    (h _ su2_carrierTwoLoopStep_tenth_bounds.1 su2_carrierTwoLoopStep_tenth_bounds.2)

/-- **The first rung of SU(2) from the start `1/10`, from the variance of the layer on an
interval of couplings.** If on the slice `4³`, at Wilson's weight `w = exp (β χ)` for every
`β` between `0.32956` and `0.32957`,
`kernelSq w q² - t² < (exp (1 / 90) - 1) (vacLevel w q²)²`, then the conclusion of
`su2_first_rung_from_tenth_of_three_totals` holds. -/
theorem su2_first_rung_from_tenth_of_variance
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ,
        w = wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
          (Real.exp (1 / 90) - 1) *
            (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_of_variance (by norm_num) (by norm_num) rfl
    (h _ su2_carrierTwoLoopStep_tenth_bounds.1 su2_carrierTwoLoopStep_tenth_bounds.2 _ rfl)

/-- **The first rung of SU(2) from the start `1/10`, from the top level and the trace of the
layer on an interval of couplings.** If on the slice `4³`, at Wilson's weight `w = exp (β χ)`
for every `β` between `0.32956` and `0.32957`, some `ρ ≥ 0` has `LayerBound w ρ` and
`ρ (τ - vacLevel w q) < (exp (1 / 90) - 1) (vacLevel w q)²`, then the conclusion of
`su2_first_rung_from_tenth_of_three_totals` holds. -/
theorem su2_first_rung_from_tenth_of_units
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ,
        w = wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) β →
        ∃ ρ : ℝ, 0 ≤ ρ ∧ LayerBound SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ρ ∧
          ρ * (kernelTrace SU2Group (fun _ : Fin 3 ↦ 2 * 2) w -
              vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
                halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) <
            (Real.exp (1 / 90) - 1) *
              (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
                halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 := by
  obtain ⟨ρ, hρ0, hE, hlt⟩ := h _ su2_carrierTwoLoopStep_tenth_bounds.1
    su2_carrierTwoLoopStep_tenth_bounds.2 _ rfl
  exact su2_first_rung_of_units (by norm_num) (by norm_num) rfl hρ0 hE hlt

end

end Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
