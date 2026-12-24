/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
import Aperanton.ClayMasterAssembly4D
import Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
import Aperanton.SecondPremiseOfSU2FromTheExcessVarianceOfOneBoxAndTheTwoCarries4D

/-!
# The complete theory from cold chains of the hierarchy at unbounded couplings and the sandwich

Namespace
`Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D`.

* `completeTheory_of_coldChains_and_sandwich`: for a simply connected compact connected simple
  Lie group `G` whose carrier is faithful: FROM cold chains of the hierarchy of Wilson's weight
  at unbounded settings (`ColdChainAt`, the module of the set 1224mf), the two size conditions
  on a threshold, the sandwich above it (`UVColdTiltTwoLoopSandwichAboveHyp`), the four
  statements on the fields (`FieldStatements`) and the statement on the tower
  (`TowerStatement`): the grounded theory, the complete theory and the complete theory of a
  faithful carrier (the master assembly, piece 16, with its first hypothesis taken from the
  hierarchy).
* `su2_complete_of_cold_schedule_excess_variance_and_two_carries`: for SU(2): FROM one cold
  schedule, the bundle of the second premise with the excess conditional variance of one box
  and the two carries (root 2432), and the tower statement: the three structures of the finish
  line are inhabited (root 2433 with root 2432).
* `su2_complete_of_coldChains_sandwich_excess_variance_and_two_carries`: for SU(2): FROM cold
  chains of the hierarchy at unbounded settings, the two size conditions and the sandwich, and,
  at every cold two-loop schedule, the bundle of the second premise in the form of root 2432 and
  the tower statement: the three structures of the finish line are inhabited. The cold schedule
  is the one that the cold boxes at unbounded couplings and the sandwich give
  (`coldSequence_of_unboundedCold_and_sandwich`, then
  `exists_cold_faithfulTwoLoopSchedule_of_coldSequence`); its base and its corrections are not
  chosen, so the second and the third premise are asked at every cold schedule.

WHAT EACH HYPOTHESIS IS. The cold chains: a bound of the curvature along the move by `(w k)²`
times the comparison on the boxes of a chain whose end level is cold. The sandwich: the step of
the last cold coupling from a side to its double within `C_rem / b²` of the two-loop increment.
The bundle of root 2432: the excess conditional variance of one box bounded below on the
spanning event, the moment of the core oscillation, the midpoint clause and the two carries.
The tower statement: the thirteen clauses of the free-base tower class at the lattice limits.
No theorem of the library concludes any of the four for SU(2).

THE CONTROLS: a cold box at the setting itself is a cold chain with no zoom
(`coldChainAt_of_cold_box`), so the first hypothesis holds wherever cold boxes at unbounded
couplings are known by another road; the statements do not use the number of zooms of a chain.

THE FIELD IT WORKS TOWARDS: the three structures `GroundedYangMills4D`,
`ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D` of SU(2) and of every simply
connected group with a faithful carrier, with the first premise taken from the hierarchy with
a free number of zooms.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

namespace Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D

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
open Aperanton.SimpleLieSharpRateAndE8Group4D (simpleLieDim)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
open Aperanton.SecondPremiseOfSU2FromTheExcessVarianceOfOneBoxAndTheTwoCarries4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
  (ColdSequenceWithSummableTwoLoopSteps exists_cold_faithfulTwoLoopSchedule_of_coldSequence)
open Aperanton.ClayMasterAssembly4D
  (FieldStatements TowerStatement completeTheory_of_unboundedCold_and_sandwich
    coldSequence_of_unboundedCold_and_sandwich)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D

noncomputable section

/-- **The complete theory from cold chains of the hierarchy and the sandwich.** For a simply
connected compact connected simple Lie group whose carrier is faithful: FROM cold chains of the
hierarchy of Wilson's weight at unbounded settings, the two size conditions on a threshold, the
sandwich above it, the four statements on the fields and the statement on the tower: the
grounded theory, the complete theory and the complete theory of a faithful carrier. -/
theorem completeTheory_of_coldChains_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hch : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ColdChainAt L.carrier.wilsonPlaq β)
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
    (unboundedCold_of_coldChains L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj hch)
    hc1 hrem hsand hfields htower

/-- The carrier of the datum of SU(2): the one of the end theorem of root 1594 at SU(2). -/
abbrev su2DefCarrier :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-- **The end theorem of SU(2) with the excess variance and the two carries.** From one cold
schedule of the carrier of SU(2), the bundle of the second premise with the excess conditional
variance of one box in the place of the moment clause and the two carries in the places of the
two-point clause and of the four-point conjunct, and the tower statement, on the tori of any
`K` with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_excess_variance_and_two_carries {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule su2DefCarrier M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverExcessVarianceAndTwoCarriesLayer2AHyp su2DefCarrier ℓ_conf M K
      (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_cold_schedule_and_two_carries hℓ hcs K hK
    (coverTwoAndFourPointCarryLayer2AHyp_of_excessVariance su2DefCarrier hℓ
      (tendsto_atTop_mono hK tendsto_id) (faithfulTwoLoopBetaSchedule su2DefCarrier b e) h2A)
    hfb

/-- **The end theorem of SU(2) with the hierarchy, the sandwich, the excess variance and the two
carries.** FROM cold chains of the hierarchy of Wilson's weight of SU(2) at unbounded settings,
the two size conditions on a threshold and the sandwich above it, and, at every cold two-loop
schedule of the carrier, the bundle of the second premise in the form of root 2432 and the
tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the finish
line are inhabited. -/
theorem su2_complete_of_coldChains_sandwich_excess_variance_and_two_carries {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf)
    (hch : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      ColdChainAt su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope su2DefCarrier ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope su2DefCarrier * Real.log 2) *
      β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup
      su2DefCarrier β_uv C_rem)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverExcessVarianceAndTwoCarriesLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) := by
  have hU : UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
    unboundedCold_of_coldChains
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_conj hch
  have hseq : ColdSequenceWithSummableTwoLoopSteps su2DefCarrier 1 :=
    coldSequence_of_unboundedCold_and_sandwich su2IsCompactConnectedSimpleLieGroup
      su2DefCarrier rfl hU hc1 hrem hsand
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, h4⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence su2DefCarrier hseq
  have : NeZero (dyadicConfBase 1 m₀) := ⟨by unfold dyadicConfBase; positivity⟩
  have hcs : ColdSchedule su2DefCarrier (dyadicConfBase 1 m₀) β₀ δβ := by
    unfold ColdSchedule
    exact ⟨h1, h2, h3, h4⟩
  exact su2_complete_of_cold_schedule_excess_variance_and_two_carries hℓ hcs K hK
    (h2A (dyadicConfBase 1 m₀) β₀ δβ hcs) (hfb (dyadicConfBase 1 m₀) β₀ δβ hcs)

end

end Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
