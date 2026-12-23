/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneLinkAtASpinFromThreeHalvesSummedOverTheLinksOfTheSliceOfSideFourAtTheWindow4D
import Aperanton.FirstRungOfSU2FromTheLeadingTermAndTheWeightOfTheTermsAfterItInTheCutLayer4D

/-!
# The first rung of SU(2) from the sum over the pairs of links in the cut layer

Namespace `Aperanton.FirstRungFromThePairsOfLinks4D`.

The integral of the cut layer `hiLayerJ β V` against the weight of the slice is three sums
(`integral_hiLayerJ_split`): the layers with the spin one at one link, the layers with one link
at a spin from three halves, and the terms of the pairs of links. On the slice of side four at
the window `0.32956 ≤ β ≤ 0.32957` the first is at most `1139 / 100000` of the total of the
weight (`lead_side_four_window_le`) and the second at most `303 / 1000000`
(`sum_oneJ_side_four_window_le`).

* `integral_hiLayerJ_le_of_pairs`: for an injective rank `ρ` of the links and `0 ≤ g < 1`: if the
  sum over the pairs `ρ e < ρ e'` of the integrals of `pairJ ρ β e e'` is at most `g` times the
  integral of the whole cut layer (the spin one half part plus `hiLayerJ`), the integral of
  `hiLayerJ β V` is at most `(0.01139 + 0.000303 + 1.31656 g) / (1 - g)` times the total.
* `su2_first_rung_from_tenth_of_pairs`: THE STATEMENT. With `0 ≤ g ≤ 189 / 10000`: if on the
  window the sum over the pairs is at most `g` times the integral of the whole cut layer, the
  coupling one step after `1 / 10` is a cold coupling, and from a size on the swap defect at
  `1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`.

The hypothesis `h` of `su2_first_rung_from_tenth_of_rest` (root 2101) asks the two last sums
together at most `191 / 10000` of the integral of the whole cut layer; here the one hypothesis
is on the sum over the pairs alone.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.FirstRungFromThePairsOfLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D (oneLayer)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D
  (lead_side_four_window_le oneLayerAll_eq_erase)
open Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D (halfLayer_side_four_window_le8)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D
  (lead_family_eq integral_spatW_nonneg)
open Aperanton.OneLinkAtASpinFromThreeHalvesOnTheSliceOfSideFour4D
  (sum_oneJ_side_four_window_le)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFRP (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The ceiling of the cut layer from the sum over the pairs -/

section Parts

/-- **The ceiling of the cut layer from the sum over the pairs.** On the slice of side four at
the window, for an injective rank of the links and `0 ≤ g < 1`: if the sum over the pairs of
the integrals of the terms of the pairs is at most `g` times the integral of the whole cut
layer, then the integral of `hiLayerJ β V` is at most
`(1139 / 100000 + 303 / 1000000 + 1.31656 g) / (1 - g)` times the total of the weight. -/
theorem integral_hiLayerJ_le_of_pairs {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (ρ : Link3D M4 → ℕ) (hρ : Function.Injective ρ)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hpairs : ∑ e : Link3D M4, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          ∫ V, pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4) ≤
      g * (∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4) +
          ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4))) :
    ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      (1139 / 100000 + 303 / 1000000 + g * (131656 / 100000)) / (1 - g) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hsplit := integral_hiLayerJ_split ρ hρ β
  rw [lead_family_eq β] at hsplit
  have hlead := lead_side_four_window_le hβ1 hβ2
  simp only [oneLayerAll_eq_erase] at hlead
  have hone := sum_oneJ_side_four_window_le hβ1 hβ2
  have hhalf := halfLayer_side_four_window_le8 hβ1 hβ2
  have h1g : 0 < 1 - g := by linarith
  have hgh := mul_le_mul_of_nonneg_left hhalf hg0
  rw [div_mul_eq_mul_div, le_div_iff₀ h1g]
  linarith

end Parts

/-! ## Section 2. The first rung -/

section Rung

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung

/-- **The first rung of SU(2) from the sum over the pairs of links.** On the slice
`fun _ ↦ 2 * 2`, for an injective rank `ρ` of the links and `0 ≤ g ≤ 189 / 10000`: if on the
window `0.32956 ≤ β ≤ 0.32957` the sum over the pairs `ρ e < ρ e'` of the integrals of the terms
of the pairs is at most `g` times the integral of the whole cut layer, then the coupling one
step after `1 / 10` is a cold coupling, and from a size on the swap defect at `1 / 10` is at
most `1 / 700` and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_pairs (ρ : Link3D M4 → ℕ) (hρ : Function.Injective ρ)
    {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 189 / 10000)
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∑ e : Link3D M4, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          ∫ V, pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4) ≤
        g * (∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group M4) +
            ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group M4))) :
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
  su2_first_rung_from_tenth_of_hiLayerJ_number fun β hβ1 hβ2 ↦ by
    have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
      integral_spatW_nonneg β
    have hg1 : g < 1 := by linarith
    have h1 := integral_hiLayerJ_le_of_pairs hβ1 hβ2 ρ hρ hg0 hg1 (h β hβ1 hβ2)
    have h1g : 0 < 1 - g := by linarith
    have hc : (1139 / 100000 + 303 / 1000000 + g * (131656 / 100000)) / (1 - g) ≤
        373 / 10000 := by
      rw [div_le_iff₀ h1g]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hc hq)

end Rung

end

end Aperanton.FirstRungFromThePairsOfLinks4D
