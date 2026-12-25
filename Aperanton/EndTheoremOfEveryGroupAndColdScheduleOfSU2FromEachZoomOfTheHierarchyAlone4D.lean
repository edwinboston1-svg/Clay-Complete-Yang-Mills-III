/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
import Aperanton.EndTheoremOfSU2OnTheAnnulusMomentsAndStressExcessFromTheFormsOfTheFirstPremise4D
import Aperanton.TheOpenStepOneZoomAtATime4D

/-!
# The end theorem of every group and the cold schedule of SU(2), from each zoom of the hierarchy
alone

Namespace `Aperanton.EndTheoremsFromEachZoomOfTheHierarchyAlone4D`.

`TheOpenStepOneZoomAtATime4D` holds the statement of one zoom of the hierarchy:
`LevelLosesLessThanATenth s β k` asks numbers `c` and `ℓ < 21/200` with
`levelDefect s β k (2N) ≤ c · levelDefect s β (k + 1) N + ℓ` for infinitely many `N`. From it,
at the zooms of settings beyond every bound: `UnboundedCold` (`unboundedCold_of_each_zoom`);
at the zooms of one setting: a cold box at that setting
(`exists_count_coldCoupling_of_each_zoom`). The two theorems here put these in the places of the
first hypotheses of two end statements of the library. They are the two theorems that the
archive `each-zoom.zip` of 2026-12-24 wrote for the modules of roots 2444 and 2492
(`hand_20261210b/each_zoom_1224/edit_1_complete_theory.txt`, `edit_2_cold_schedule_su2.txt`);
they stand here in a module of their own, with their statements and their proofs as written,
and the two modules are not changed.

## The statements
* `completeTheory_of_each_zoom_and_sandwich`: `completeTheory_of_coldChains_and_sandwich` of root
  2444 with its first hypothesis in a weaker form. For a simply connected compact connected
  simple Lie group whose carrier is faithful: FROM the statement of one zoom at every zoom of
  settings beyond every bound, the two size conditions on a threshold, the sandwich above it,
  the four statements on the fields and the statement on the tower: the grounded theory, the
  complete theory and the complete theory of a faithful carrier. No sum and no product over the
  zooms is asked.
* `su2_exists_coldSchedule_of_each_zoom_and_endpoint_bounds`:
  `su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds` of root 2492 with its one cold
  box taken from the hierarchy. FROM the statement of one zoom at every zoom of ONE coupling at
  or above the threshold `uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem`, and the two
  endpoint bounds of the doubled box: a base side, a first coupling and corrections with
  `ColdSchedule` of the carrier of SU(2). With it as `hex`,
  `su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess` of root 2492
  asks the first premise of the end theorem of SU(2) one zoom at a time, at one setting.

## The constant at the values its hypotheses force
The threshold is at least `1` (root 2490), so the one coupling is at least `1`; at one setting
only finitely many zooms are asked in truth (the late ones lose less than a tenth by
themselves, `late_steps_lose_little`), and the count is existential: the end of the hierarchy
of root 2487 gives it with no bound.

## The controls
`one_zoom_undoes_the_cold`: where no box is cold at a setting, one zoom does not lose less than
a tenth, so the hypothesis of the second theorem fails there at that zoom. The endpoint bounds
are not touched: they hold the rate of the couplings in the side, and no statement on the
zooms gives it.

## The field it works towards
The first premise `ColdSchedule` of the end theorems of SU(2), and the premise `UnboundedCold`
of the end statement of every group; FROM the statement of one zoom, which is a hypothesis.

The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremsFromEachZoomOfTheHierarchyAlone4D

noncomputable section

/-! ## Section 1. Every simply connected group -/

section EveryGroup

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
open Aperanton.ClayMasterAssembly4D
  (FieldStatements TowerStatement completeTheory_of_unboundedCold_and_sandwich)

/-- **The complete theory from each zoom alone and the sandwich.** The theorem
`completeTheory_of_coldChains_and_sandwich` of root 2444 with its first premise in a weaker
form: at settings beyond every bound each zoom of the hierarchy of Wilson's weight loses less
than a tenth by itself, in boxes as large as one likes (`LevelLosesLessThanATenth`). No sum and
no product over the zooms is asked, and no number is shared by two of them. -/
theorem completeTheory_of_each_zoom_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hz : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ∀ k, Aperanton.EachZoom4D.LevelLosesLessThanATenth L.carrier.wilsonPlaq β k)
    {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) :=
  completeTheory_of_unboundedCold_and_sandwich L hfaith hℓ
    (Aperanton.EachZoom4D.unboundedCold_of_each_zoom L hz) hc1 hrem hsand hfields htower

end EveryGroup

/-! ## Section 2. SU(2): the one cold box from the zooms of one coupling -/

section SU2

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.SimpleLieMatrixReduction4D (lastColdOf)
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D (uvTwoLoopEntranceThreshold)
open Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
  (su2DefCarrier)
open Aperanton.EndTheoremOfSU2OnAnnulusMomentsFromFormsOfFirstPremise4D
  (su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds)

/-- **A COLD TWO-LOOP SCHEDULE OF SU(2) FROM EACH ZOOM ALONE AND THE ENDPOINT BOUNDS.** The one
cold box of `su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds` of root 2492, taken
from the hierarchy. At ONE coupling `β` at or above the threshold let each zoom lose less than a
tenth by itself, in boxes as large as one likes (`LevelLosesLessThanATenth`). Only finitely many
zooms are asked in truth, for the late ones do so by themselves. With the two endpoint bounds as
before: a base side, a first coupling and corrections with `ColdSchedule`. -/
theorem su2_exists_coldSchedule_of_each_zoom_and_endpoint_bounds {C_rem β : ℝ}
    (hβ : uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤ β)
    (hz : ∀ k, Aperanton.EachZoom4D.LevelLosesLessThanATenth
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β k)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N →
      let b := lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N
      let Δ₂ := caswellJonesDyadicIncrement su2DefCarrier b
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β' (2 * N)) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e := by
  have h0 : (0 : ℝ) ≤ β := zero_le_one.trans
    ((Aperanton.EndTheoremOfSU2FromOneColdBoxAndEndpointBounds4D.one_le_uvTwoLoopEntranceThreshold
      su2DefCarrier 2 C_rem).trans hβ)
  obtain ⟨n, hn⟩ := Aperanton.EachZoom4D.exists_count_coldCoupling_of_each_zoom
    su2IsCompactConnectedSimpleLieGroup h0
  obtain ⟨N₁, hN₁, hbox⟩ := hn fun k _ ↦ hz k
  exact su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds hN₁ hβ hbox hend

end SU2

end

end Aperanton.EndTheoremsFromEachZoomOfTheHierarchyAlone4D
