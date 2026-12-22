/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentredConditionOfTheFirstRungFromTheTraceOfOneStepThePairsAndTheFloorOfAnIndexSet4D
import Aperanton.SumOverThePairsOfTheCyclesOfTheLengthsFourSixAndEight4D
import Aperanton.FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourSixAndEight4D

/-!
# The first rung of SU(2) from the trace of one step, with the cycles of the lengths four, six
# and eight as the index set

## What it binds
`su2_first_rung_from_tenth_of_pieces` of the centred condition from the trace, the pairs and
the floor of an index set (root 2059); `pair_sum8_le` of the sum over the pairs of the cycles of
the lengths four, six and eight; `floor8_le` of the floor of their weighted second moments;
`fam8`, `walkD_eq_of_linkSet_eq8` of the different sets of links; `descs8`, `good_of_mem8` of
the cycles of the length eight; `chained_walkD`, `nodup_links_walkD`, `walkD_ne_nil` of root
2045; `entry`, `qTot` of root 2047; `linkSet` of root 2034; `wint`, `halfTotal`, `vacLevel`,
`layerOf` of the centred totals of a slice.

## The statement it supplies
`su2_first_rung_from_tenth_of_trace8`: THE FIRST RUNG OF SU(2) FROM THE START `1/10`, FROM THE
TRACE OF ONE STEP ALONE. Let `U` be a real number with

    (0.03246 + (U − 0.23024))² < 49 / 2000

(every `U ≤ 0.3543` is one). If for every `β` with `0.32956 ≤ β ≤ 0.32957`, on the slice `4³`
with Wilson's weight, the trace of one step is at most `(1 + U) C q`:

    ∫ spatW(V) · layerOf V V  ≤  (1 + U) · (vacLevel · halfTotal),

then the coupling `x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side
`M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700`
and `A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`.

`su2_first_rung_from_tenth_of_trace8_number`: the same with the number `1354 / 1000` in the
place of `1 + U`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_pieces` (root 2059):
with this root its three numbers are one number, the ceiling of the trace of one step.

## What it proves
The index set is the set of the 42160 walks `fam8`, each with a descriptor of `descs8` that
has it as its walk (`dOf`, `dOf_spec`): the walk is closed, with different links, not empty
(`chained_walkD`, `nodup_links_walkD`, `walkD_ne_nil`), and two different walks differ by a
link held by one and not by the other (`exists_link_of_ne`). The sum over the pairs is the sum
of the entries (`sq_cov_eq_entry`) and is at most `(0.03246)² q⁴`; the sum of the weighted
second moments is at least `0.23024 q` (`wint_sq_eq`).

## From which hypotheses
The ceiling of the trace of one step on the window, with a number `U` under the bar.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FirstRungFromTheTraceEight4D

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
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.KernelOfPositiveTypeAndTheMeanOfItsDiagonal4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
open Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D
open Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D (linkSet)
open Aperanton.WalksByMovesOnTheTorus4D (siteOf)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.CyclesFourSixEightDifferent4D
open Aperanton.PairSumEight4D
open Aperanton.FloorOfTheFamilyEight4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulFR8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The index set -/

/-- A descriptor of the list that has a walk of the family as its walk. -/
def dOf (i : {g // g ∈ fam8.toFinset}) : Desc :=
  Classical.choose (List.mem_map.mp (List.mem_toFinset.mp i.2))

theorem dOf_spec (i : {g // g ∈ fam8.toFinset}) : dOf i ∈ descs8 ∧ walkD (dOf i) = i.1 :=
  Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp i.2))

/-- Two members of the list with different walks differ by a link that one holds and the other
does not. -/
theorem exists_link_of_ne {d d' : Desc} (hd : d ∈ descs8) (hd' : d' ∈ descs8)
    (hne : walkD d ≠ walkD d') :
    ∃ e, (e ∈ (walkD d).map Prod.fst ∧ e ∉ (walkD d').map Prod.fst) ∨
      (e ∈ (walkD d').map Prod.fst ∧ e ∉ (walkD d).map Prod.fst) := by
  by_contra hcon
  refine hne (walkD_eq_of_linkSet_eq8 hd hd' ?_)
  ext e
  simp only [linkSet, List.mem_toFinset]
  constructor
  · intro he
    by_contra hn
    exact hcon ⟨e, Or.inl ⟨he, hn⟩⟩
  · intro he
    by_contra hn
    exact hcon ⟨e, Or.inr ⟨he, hn⟩⟩

/-! ## Section 2. The entries and the second moments in the two forms -/

/-- The square in the sum over the pairs of the weld is the entry. -/
theorem sq_cov_eq_entry (β : ℝ) (g g' : List (Step M4)) :
    (halfTotal SU2Group M4 (wilsonP χ β) *
          wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (fun V ↦ χ (walkVal g V) * χ (walkVal g' V)) -
        wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (fun V ↦ χ (walkVal g V)) *
          wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (fun V ↦ χ (walkVal g' V))) ^ 2 = entry β g g' := by
  have hw0 : ∀ p (u : SU2Group), 0 ≤ wilsonP χ β p u := fun _ _ ↦ (Real.exp_pos _).le
  have e0 : halfTotal SU2Group M4 (wilsonP χ β) =
      ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    halfTotal_eq_integral_spatW SU2Group hw0
  have e1 : wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
      (fun V ↦ χ (walkVal g V) * χ (walkVal g' V)) =
      ∫ V, χ (walkVal g V) * χ (walkVal g' V) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
    unfold wint
    exact integral_congr_ae (Eventually.of_forall fun V ↦ by ring)
  have e2 : ∀ p : List (Step M4), wint (sliceHaar3D SU2Group M4)
      (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal p V)) =
      ∫ V, χ (walkVal p V) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
    intro p
    unfold wint
    exact integral_congr_ae (Eventually.of_forall fun V ↦ by ring)
  rw [e0, e1, e2 g, e2 g']
  rfl

/-- The weighted mean of the square of the character of a walk, in the two forms. -/
theorem wint_sq_eq (β : ℝ) (g : List (Step M4)) :
    wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (fun V ↦ χ (walkVal g V) * χ (walkVal g V)) =
      ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) := by
  unfold wint
  exact integral_congr_ae (Eventually.of_forall fun V ↦ by ring)

theorem halfTotal_eq_qTot (β : ℝ) : halfTotal SU2Group M4 (wilsonP χ β) = qTot β :=
  halfTotal_eq_integral_spatW SU2Group fun _ _ ↦ (Real.exp_pos _).le

/-! ## Section 3. The first rung from the trace of one step -/

/-- **The first rung of SU(2) from the start `1/10`, from the trace of one step alone.** On the
slice `4³`: if for every `β` between `0.32956` and `0.32957` the trace of one step is at most
`(1 + U) C q`, with a number `U` such that `(0.03246 + (U − 0.23024))² < 49 / 2000`, then the
coupling `x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side `M₁ > 0`
such that for every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`. -/
theorem su2_first_rung_from_tenth_of_trace8 {U : ℝ}
    (hU : (3246 / 100000 + (U - 23024 / 100000)) ^ 2 < (49 / 2000 : ℝ))
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, spatW SU2Group (wilsonP χ β) V *
          layerOf SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) V V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
        (1 + U) * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β))) :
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
  refine su2_first_rung_from_tenth_of_pieces
    (ι := {g // g ∈ fam8.toFinset}) (fun i ↦ i.1)
    (fun i ↦ siteOf (dOf i).c0 (dOf i).c1 (dOf i).c2) ?_ ?_ ?_ ?_ ?_
  · -- a closed walk
    intro i
    have hc := chained_walkD (good_of_mem8 (dOf_spec i).1)
    rw [(dOf_spec i).2] at hc
    exact hc
  · -- different links
    intro i
    have hn := nodup_links_walkD (good_of_mem8 (dOf_spec i).1)
    rw [(dOf_spec i).2] at hn
    exact hn
  · -- not empty
    intro i
    have hn := walkD_ne_nil (good_of_mem8 (dOf_spec i).1)
    rw [(dOf_spec i).2] at hn
    exact hn
  · -- two different walks differ by a link
    intro i j hij
    have hne : walkD (dOf i) ≠ walkD (dOf j) := by
      rw [(dOf_spec i).2, (dOf_spec j).2]
      exact fun e ↦ hij (Subtype.ext e)
    have hex := exists_link_of_ne (dOf_spec i).1 (dOf_spec j).1 hne
    rw [(dOf_spec i).2, (dOf_spec j).2] at hex
    exact hex
  · -- the three numbers
    intro β h1 h2
    refine ⟨U, (3246 / 100000) ^ 2, 23024 / 100000, by positivity, h β h1 h2, ?_, ?_, ?_⟩
    · -- the sum over the pairs
      have hp := pair_sum8_le h1 h2
      have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
      have e : ∑ i : {g // g ∈ fam8.toFinset}, ∑ j : {g // g ∈ fam8.toFinset},
          spinLevel 1 β ^ (i.1).length * spinLevel 1 β ^ (j.1).length *
            (halfTotal SU2Group M4 (wilsonP χ β) *
                wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
                  (fun V ↦ χ (walkVal i.1 V) * χ (walkVal j.1 V)) -
              wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
                  (fun V ↦ χ (walkVal i.1 V)) *
                wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
                  (fun V ↦ χ (walkVal j.1 V))) ^ 2 =
          ∑ g ∈ fam8.toFinset, ∑ g' ∈ fam8.toFinset,
            spinLevel 1 β ^ g.length * spinLevel 1 β ^ g'.length * entry β g g' := by
        rw [← Finset.sum_coe_sort fam8.toFinset]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort fam8.toFinset]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq_cov_eq_entry]
      refine le_trans (le_of_eq e) ?_
      rw [halfTotal_eq_qTot]
      refine hp.trans (mul_le_mul_of_nonneg_right ?_ hq4)
      norm_num
    · -- the floor
      have hf := floor8_le h1 h2
      have e : ∑ i : {g // g ∈ fam8.toFinset}, spinLevel 1 β ^ (i.1).length *
          wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
            (fun V ↦ χ (walkVal i.1 V) * χ (walkVal i.1 V)) =
          ∑ g ∈ fam8.toFinset, spinLevel 1 β ^ g.length *
            ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
              ∂(sliceHaar3D SU2Group M4) := by
        rw [← Finset.sum_coe_sort fam8.toFinset]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [wint_sq_eq]
      rw [halfTotal_eq_qTot]
      exact hf.trans (le_of_eq e.symm)
    · -- the bar
      rw [Real.sqrt_sq (by norm_num)]
      exact hU

/-- **The first rung of SU(2) from the start `1/10`, from the ceiling `1.354 C q` of the trace
of one step.** -/
theorem su2_first_rung_from_tenth_of_trace8_number
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, spatW SU2Group (wilsonP χ β) V *
          layerOf SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) V V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
        1354 / 1000 * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β))) :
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
  refine su2_first_rung_from_tenth_of_trace8 (U := 354 / 1000) (by norm_num) fun β h1 h2 ↦ ?_
  have e : (1 + 354 / 1000 : ℝ) = 1354 / 1000 := by norm_num
  rw [e]
  exact h β h1 h2

end

end Aperanton.FirstRungFromTheTraceEight4D
