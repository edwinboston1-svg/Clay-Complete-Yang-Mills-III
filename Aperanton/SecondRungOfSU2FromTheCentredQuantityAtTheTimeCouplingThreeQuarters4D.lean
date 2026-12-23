/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondRungOfSU2FromTheCentredQuantityAtARaisedTimeCouplingOnTheSliceOfSideFour4D
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceGivenTheLinksOffIt4D

/-!
# The second rung of SU(2) from the centred quantity at the time coupling three quarters

WHAT IT BINDS. `su2_second_rung_from_tenth_of_raised`, the second rung from the centred quantity
at a raised time coupling `y`, with its hypotheses `hq`, `hpos` on the level of the spin one half
and `hν` on the centred quantity of the weight `mixP β y`; `spinLevel_one_le`,
`spinLevel_one_ge` of the module of the ballot moments; the table `ballot_tab`.

WHAT IT PROVES.
* `level_one_second_window_le`: `spinLevel 1 κ ≤ 0.23528` for `0 ≤ κ ≤ 0.48892`.
* `level_one_three_quarters_ge`: `0.34414 ≤ spinLevel 1 (3/4)`.
* `level_one_ratio_le`: for `0 ≤ β ≤ 0.48892`, `spinLevel 1 β ≤ 0.6837 spinLevel 1 (3/4)`.
* `su2_second_rung_from_tenth_of_three_quarters`: THE SECOND RUNG OF SU(2) FROM ONE INEQUALITY.
  If at every coupling `β` of the window `0.48890 ≤ β ≤ 0.48892` the centred quantity of the
  weight with the time coupling `3/4` and the slice coupling `β` on the slice `4³` is at most
  `ν (vacLevel Q²)²` with `ν ≤ 51/100`, the second point of the orbit of `1/10` under the
  two-loop step has a cold box.

THE FIELD IT WORKS TOWARDS. The cold schedule of the first premise of the end theorem, at the
second point of the orbit of `1/10`: with the two numbers on the level of the spin one half
proved here, the hypothesis `hν` is the one statement the point still takes.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.SecondRungOfSU2AtTheTimeCouplingThreeQuarters4D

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
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D (mixP)
open Aperanton.SecondRungOfSU2FromARaisedTimeCoupling4D

noncomputable section

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

/-- The level of the spin one half is at most `0.23528` on `0 ≤ κ ≤ 0.48892`. -/
theorem level_one_second_window_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 48892 / 100000) :
    spinLevel 1 κ ≤ 23528 / 100000 :=
  spinLevel_one_le (K := 14) h0 h (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

/-- The level of the spin one half at the coupling `3/4` is at least `0.34414`. -/
theorem level_one_three_quarters_ge : (34414 / 100000 : ℝ) ≤ spinLevel 1 (3 / 4) :=
  spinLevel_one_ge (K := 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

/-- The ratio of the levels of the spin one half on the second window and at `3/4`. -/
theorem level_one_ratio_le {β : ℝ} (h0 : 0 ≤ β) (h : β ≤ 48892 / 100000) :
    spinLevel 1 β ≤ 6837 / 10000 * spinLevel 1 (3 / 4) := by
  have h1 := level_one_second_window_le h0 h
  have h2 := level_one_three_quarters_ge
  nlinarith

/-- **The second rung of SU(2) from one inequality at the time coupling `3/4`.** If at every
coupling `β` of the window `0.48890 ≤ β ≤ 0.48892` the centred quantity of the weight with the
time coupling `3/4` and the slice coupling `β` on the slice `4³` is at most `ν (vacLevel Q²)²`
with `ν ≤ 51/100`, the second point of the orbit of `1/10` under the two-loop step has a cold
box. -/
theorem su2_second_rung_from_tenth_of_three_quarters {ν : ℝ} (hνnum : ν ≤ 51 / 100)
    (hν : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4)) *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4)) ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4)) *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4))) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4))
            (halfOf SU2Group (mixP β (3 / 4))) ^ 2 ≤
        ν * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4)) *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β (3 / 4)) ^ 2) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  have hpos : 0 < spinLevel 1 (3 / 4) := lt_of_lt_of_le (by norm_num) level_one_three_quarters_ge
  have hnum : (((6837 : ℝ) / 10000) ^ 4) ^ 2 * ν < 49 / 2000 := by
    have h1 : (((6837 : ℝ) / 10000) ^ 4) ^ 2 * ν ≤ (((6837 : ℝ) / 10000) ^ 4) ^ 2 * (51 / 100) :=
      mul_le_mul_of_nonneg_left hνnum (by positivity)
    exact lt_of_le_of_lt h1 (by norm_num)
  exact su2_second_rung_from_tenth_of_raised (y := 3 / 4) (q := 6837 / 10000) (ν := ν)
    (ε := 49 / 2000) (by norm_num) le_rfl (by norm_num) (by norm_num) hpos
    (fun β h1 h2 ↦ level_one_ratio_le (le_trans (by norm_num) h1) h2) hν hnum

end

end Aperanton.SecondRungOfSU2AtTheTimeCouplingThreeQuarters4D
