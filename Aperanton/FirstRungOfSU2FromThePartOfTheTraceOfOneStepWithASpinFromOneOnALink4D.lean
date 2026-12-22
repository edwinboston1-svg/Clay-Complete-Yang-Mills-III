/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheTraceOfOneStepWithTheCyclesOfTheLengthsFourSixAndEight4D
import Aperanton.SpinOneHalfPartOfTheTraceOnTheSliceOfSideFourWithTheLinesAndTheCyclesOfTheLengthEight4D
import Aperanton.TraceOfOneStepOfTheLayerOfSU2SplitIntoTheSpinOneHalfPartAndThePartWithASpinFromOne4D

/-!
# The first rung of SU(2) from the part of the trace of one step with a spin from one on a link

Namespace `Aperanton.FirstRungFromThePartWithASpinFromOne4D`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_pieces` (root 2059):
with this root its three numbers are one number `Uhi`, a ceiling of the part of the trace of one
step with a spin from one on a link.

## What it proves
For SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`, with `hiLayer β V` the part of the
layer on the diagonal with a spin from one on a link, over the level of the vacuum:

* `trace_side_four_window_le8`: for `0.32956 ≤ β ≤ 0.32957`, if the integral of
  `hiLayer β V` against the weight of the slice is at most `Uhi` times the total of the weight,
  the trace of one step is at most `(1 + (0.31656 + Uhi)) · (vacLevel · halfTotal)`.
* `su2_first_rung_from_tenth_of_hiLayer`: THE STATEMENT. If
  `(0.03246 + (0.31656 + Uhi - 0.23024))² < 49 / 2000` and on the window the integral of
  `hiLayer β V` against the weight of the slice is at most `Uhi` times the total, then the
  coupling one step after `1 / 10` is a cold coupling of the swap defect of SU(2), and from a
  size on the swap defect at `1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`.
* `su2_first_rung_from_tenth_of_hiLayer_number`: the same with `Uhi = 377 / 10000`.

## From which hypotheses
The ceiling `Uhi` of the integral of `hiLayer` against the weight of the slice on the window.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FirstRungFromThePartWithASpinFromOne4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D (halfLayer)
open Aperanton.FirstRungFromTheTraceEight4D
open Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D (halfLayer_side_four_window_le8)
open Aperanton.SplitOfTheTraceOfOneStep4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFRH (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

/-- **The trace of one step on the slice of side four at the window of the first rung, from the
part with a spin from one**, with the ceiling `1.31656` of the spin one half part. -/
theorem trace_side_four_window_le8 {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {Uhi : ℝ}
    (hi : ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
      Uhi * ∫ V, spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) :
    ∫ V, spatW SU2Group (wilsonP χ β) V *
        layerOf SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) V V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
      (1 + (31656 / 100000 + Uhi)) *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β)) := by
  refine trace_le_of_parts ?_ hi
  have h := halfLayer_side_four_window_le8 hβ1 hβ2
  have e : (1 + 31656 / 100000 : ℝ) = 131656 / 100000 := by norm_num
  rw [e]
  exact h

/-- **The first rung of SU(2) from the part of the trace of one step with a spin from one on a
link.** On the slice `fun _ ↦ 2 * 2`: if on the window `0.32956 ≤ β ≤ 0.32957` the integral of
`hiLayer β V` against the weight of the slice is at most `Uhi` times the total of the weight,
with `(0.03246 + (0.31656 + Uhi - 0.23024))² < 49 / 2000`, then the coupling one step after
`1 / 10` is a cold coupling, and from a size on the swap defect at `1 / 10` is at most `1 / 700`
and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_hiLayer {Uhi : ℝ}
    (hU : (3246 / 100000 + (31656 / 100000 + Uhi - 23024 / 100000)) ^ 2 < (49 / 2000 : ℝ))
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
        Uhi * ∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) :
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
  su2_first_rung_from_tenth_of_trace8 (U := 31656 / 100000 + Uhi) hU fun β hβ1 hβ2 ↦
    trace_side_four_window_le8 hβ1 hβ2 (h β hβ1 hβ2)

/-- **The same with the number `377 / 10000`.** -/
theorem su2_first_rung_from_tenth_of_hiLayer_number
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
        377 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) :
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
  su2_first_rung_from_tenth_of_hiLayer (Uhi := 377 / 10000) (by norm_num) h

end

end Aperanton.FirstRungFromThePartWithASpinFromOne4D
