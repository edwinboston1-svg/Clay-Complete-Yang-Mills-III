/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LayerOfSU2CutAtTheSpinThreeSplitByTheFirstTwoLinksInARank4D
import Aperanton.LayerWithTheSpinOneAtOneLinkOnTheSliceOfSideFourAtTheWindowIsAtMostANumber4D

/-!
# The first rung of SU(2) from the leading term and the weight of the terms after it in the cut
layer

Namespace `Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_hiLayerJ_number`: the
ceiling `373 / 10000` of the integral of `hiLayerJ` against the weight of the slice. With this
root that ceiling is two statements: a ceiling `lead` of the layers with the spin one at one
link, and a weight `g` of the terms after them against the whole layer.

## What it proves
On the slice `fun _ ↦ 2 * 2` at the window `0.32956 ≤ β ≤ 0.32957`, with `t = spinLevel 1 β`,
an injective rank `ρ` of the links, and `oneLayer`, `oneJ`, `pairJ` the three families of the
split of the cut layer:

* `lead_family_eq`: on every slice, `cJ β 2` times the sum over the links of the integrals of
  `oneLayer t e (the links other than e) V` against the weight of the slice is the integral of
  the sum over the links of `3 · spinLevel 2 β · oneLayer t e (the links other than e) V`
  against the weight.
* `integral_spatW_nonneg`: the total of the weight of the slice is not negative.
* `integral_hiLayerJ_le_of_parts`: for `0 ≤ g < 1`: if the integral of the sum over the links
  of `3 · spinLevel 2 β · oneLayer` against the weight is at most `lead` times the total, and
  the sum of the integrals of `oneJ` and of `pairJ` is at most `g` times the integral of
  `halfLayer + hiLayerJ`, then the integral of `hiLayerJ` is at most
  `(lead + 1.31656 g) / (1 - g)` times the total.
* `su2_first_rung_from_tenth_of_parts`: THE STATEMENT. If the two hypotheses hold on the window
  with `lead + 1.31656 g ≤ 0.0373 (1 - g)`, then the coupling one step after `1 / 10` is a cold
  coupling of the swap defect of SU(2), and from a size on the swap defect at `1 / 10` is at
  most `1 / 700` and the step loses at most `1 / 700`.
* `su2_first_rung_from_tenth_of_parts_number`: the same with `lead = 1139 / 100000` and
  `g = 191 / 10000`.
* `su2_first_rung_from_tenth_of_rest`: the same with the ceiling `1139 / 100000` of the
  leading sum taken from `lead_side_four_window_le`: the weight `191 / 10000` of the terms
  after the leading sum is its one hypothesis.

## From which hypotheses
The ceiling `lead` of the layers with the spin one at one link and the weight `g` of the terms
after them, on the window; in the last statement the weight `191 / 10000` alone.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`; `lead_family_eq` on every slice.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (continuous_weight)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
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

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFRW (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The leading family and the ceiling of the cut layer -/

section Parts

/-- **The leading family against the weight of the slice.** `cJ β 2` times the sum over the
links of the integrals of the layers with the spin one at one link is the integral of the sum
over the links of `3 · spinLevel 2 β` times the layer. -/
theorem lead_family_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    cJ β 2 * ∑ e : Link3D M,
        ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, (∑ e : Link3D M,
          3 * spinLevel 2 β * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hc : cJ β 2 = 3 * spinLevel 2 β := by
    rw [cJ_eq]
    norm_num
  have e1 : ∀ V : Link3D M → SU2Group,
      (∑ e : Link3D M,
          3 * spinLevel 2 β * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
        spatW SU2Group (wilsonP χ β) V =
      ∑ e : Link3D M, 3 * spinLevel 2 β *
        (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V) := fun V ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ mul_assoc _ _ _
  have hi : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      3 * spinLevel 2 β * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
        spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice
      (continuous_const.mul ((continuous_oneLayer_slice (spinLevel 1 β) e).mul hS))
  have e2 : ∫ V, (∑ e : Link3D M,
          3 * spinLevel 2 β * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∑ e : Link3D M, ∫ V, 3 * spinLevel 2 β *
        (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) :=
    (integral_congr_ae (Filter.Eventually.of_forall e1)).trans
      (integral_finsetSum _ fun e _ ↦ hi e)
  rw [e2, hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ (integral_const_mul _ _).symm

/-- The total of the weight of the slice is not negative. -/
theorem integral_spatW_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  integral_nonneg fun V ↦ spatW_nonneg SU2Group (fun _ _ ↦ (Real.exp_pos _).le) V

/-- **The ceiling of the cut layer from the leading term and the weight of the terms after
it.** On the slice of side four at the window, for an injective rank of the links and
`0 ≤ g < 1`: if the integral of the sum over the links of `3 · spinLevel 2 β` times the layer
with the spin one at the link is at most `lead` times the total of the weight, and the sum of
the integrals of the layers with one link at a spin from three halves and of the terms of the
pairs is at most `g` times the integral of the whole cut layer, then the integral of
`hiLayerJ β V` is at most `(lead + 1.31656 g) / (1 - g)` times the total. -/
theorem integral_hiLayerJ_le_of_parts {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (ρ : Link3D M4 → ℕ) (hρ : Function.Injective ρ)
    {lead g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hlead : ∫ V, (∑ e : Link3D M4,
          3 * spinLevel 2 β * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      lead * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
    (hrest : ∑ e : Link3D M4,
          ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) +
        ∑ e : Link3D M4, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          ∫ V, pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4) ≤
      g * (∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4) +
          ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4))) :
    ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      (lead + g * (131656 / 100000)) / (1 - g) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hsplit := integral_hiLayerJ_split ρ hρ β
  rw [lead_family_eq β] at hsplit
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

/-- **The first rung of SU(2) from the leading term and the weight of the terms after it.** On
the slice `fun _ ↦ 2 * 2`, for an injective rank `ρ` of the links and numbers `lead`,
`0 ≤ g < 1` with `lead + 1.31656 g ≤ 0.0373 (1 - g)`: if on the window `0.32956 ≤ β ≤ 0.32957`
the integral of the sum over the links of `3 · spinLevel 2 β` times the layer with the spin one
at the link is at most `lead` times the total of the weight of the slice, and the sum of the
integrals of the layers with one link at a spin from three halves and of the terms of the pairs
is at most `g` times the integral of the whole cut layer, then the coupling one step after
`1 / 10` is a cold coupling, and from a size on the swap defect at `1 / 10` is at most `1 / 700`
and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_parts (ρ : Link3D M4 → ℕ) (hρ : Function.Injective ρ)
    {lead g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hnum : lead + g * (131656 / 100000) ≤ 373 / 10000 * (1 - g))
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, (∑ e : Link3D M4,
            3 * spinLevel 2 β * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        lead * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ∧
      ∑ e : Link3D M4,
            ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) +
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
    have h1 := integral_hiLayerJ_le_of_parts hβ1 hβ2 ρ hρ hg0 hg1 (h β hβ1 hβ2).1
      (h β hβ1 hβ2).2
    have h1g : 0 < 1 - g := by linarith
    have hc : (lead + g * (131656 / 100000)) / (1 - g) ≤ 373 / 10000 := by
      rw [div_le_iff₀ h1g]
      exact hnum
    exact h1.trans (mul_le_mul_of_nonneg_right hc hq)

/-- **The same with the numbers `lead = 1139 / 100000` and `g = 191 / 10000`.** -/
theorem su2_first_rung_from_tenth_of_parts_number (ρ : Link3D M4 → ℕ)
    (hρ : Function.Injective ρ)
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, (∑ e : Link3D M4,
            3 * spinLevel 2 β * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        1139 / 100000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ∧
      ∑ e : Link3D M4,
            ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) +
          ∑ e : Link3D M4, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
            ∫ V, pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group M4) ≤
        191 / 10000 * (∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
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
  su2_first_rung_from_tenth_of_parts ρ hρ (lead := 1139 / 100000) (g := 191 / 10000)
    (by norm_num) (by norm_num) (by norm_num) h

/-- **The first rung of SU(2) from the weight of the terms after the leading sum.** With the
ceiling `1139 / 100000` of the leading sum (`lead_side_four_window_le`): if on the window the
sum of the integrals of the layers with one link at a spin from three halves and of the terms
of the pairs is at most `191 / 10000` times the integral of the whole cut layer, the coupling
one step after `1 / 10` is a cold coupling, and from a size on the swap defect at `1 / 10` is
at most `1 / 700` and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_rest (ρ : Link3D M4 → ℕ) (hρ : Function.Injective ρ)
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∑ e : Link3D M4,
            ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) +
          ∑ e : Link3D M4, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
            ∫ V, pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group M4) ≤
        191 / 10000 * (∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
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
  su2_first_rung_from_tenth_of_parts_number ρ hρ fun β hβ1 hβ2 ↦ by
    have hl := lead_side_four_window_le hβ1 hβ2
    simp only [oneLayerAll_eq_erase] at hl
    exact ⟨hl, h β hβ1 hβ2⟩

end Rung

end

end Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D
