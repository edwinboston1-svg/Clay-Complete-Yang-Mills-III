/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
import Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D

/-!
# The end theorem of SU(2) on the carries of its two-point and four-point functions

Namespace
`Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The datum `su2IsCompactConnectedSimpleLieGroup` of SU(2) and its carrier
`FaithfulGaugeCarrier.ofSimpleLieGroup`, the data of the end theorem
`complete_of_cold_schedule_and_spanning_cut_set` of root 1594 at SU(2); the dimension
`simpleLieDim` of the Lie algebra of a datum and its value `su2_lieDim` at SU(2) (root 468); the
bundle `CoverTwoAndFourPointCarryLayer2AHyp` of root 2416, which is
`CoverSpanningCutSetLayer2AHyp` with the carry `TwoPointCarry` of root 2391 in the place of its
two-point clause and the carry `FourPointCarry` in the place of its four-point conjunct.

## What it proves

* `simpleLieDim_su2`: the dimension of the Lie algebra of the datum of SU(2) is `3`, in the name
  `simpleLieDim` the two-point clause uses. It is `su2_lieDim` of root 468; no proof of the
  dimension is given here.
* `su2_carrier_wilsonPlaq`, `su2_carrier_cR`: the carrier of the end theorem at SU(2) has the
  character of the fundamental representation as its plaquette function and the constant `4`.
* `su2_h2A_of_two_carries`: THE SECOND INPUT OF THE END THEOREM AT SU(2). At a cold schedule
  `ColdSchedule F M b e` of the carrier `F` of SU(2), the bundle
  `CoverTwoAndFourPointCarryLayer2AHyp F ℓ M K β` at `β = faithfulTwoLoopBetaSchedule F b e`
  gives `CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup F ℓ M K β`, the
  premise `h2A` of the end theorem. No hypothesis is asked of the constants.
* `su2_complete_of_cold_schedule_and_two_carries`: THE END THEOREM AT SU(2) ON THE TWO CARRIES.
  From the cold schedule, the bundle with the two carries and the tower statement: the three
  structures `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
  `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited.
* `su2_least_positive_energy_is_the_greatest_gap_of_two_carries`: the statement of root 1594 on
  the least positive point of the energy spectrum at SU(2), from the same three inputs.

## The constant at the values the hypotheses force

For SU(2) the carrier has the dimension `2`, its constant is `4` and its Lie algebra has the
dimension `3`: the constant of the two-point clause is `cAFCube 2 4 3 = 9 / 7744`
(root 2354). The floor of the four-point conjunct is the one of root 2416.

## The controls

The three equalities the two carries ask of the data are read at the data of root 1594: the
plaquette function of the carrier is the character of the fundamental representation by
definition, the constant is `killingRatio_su2_eq_four`, the dimension is `su2_lieDim`. The two
other clauses of the second input (the moment clause and the midpoint clause) and the two other
premises pass unchanged.

## The field it works towards

The premise `h2A` of the end theorem of root 1594 at SU(2), in its two-point clause and its
four-point conjunct. After this root the end theorem at SU(2) reads: the cold schedule, the
moment clause and the midpoint clause of `CoverSpanningCutSetLayer2AHyp`, the carries
`TwoPointCarry` and `FourPointCarry`, and the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D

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

noncomputable section

/-! ## The data of the end theorem at SU(2) -/

/-- The dimension of the Lie algebra of the datum of SU(2) is `3`: `su2_lieDim` of root 468 in
the name the two-point clause uses. -/
theorem simpleLieDim_su2 : simpleLieDim su2IsCompactConnectedSimpleLieGroup = 3 :=
  Aperanton.Su2SharpEquipartition4D.su2_lieDim


/-- The plaquette function of the carrier of the datum of SU(2) is the character of the
fundamental representation. -/
theorem su2_carrier_wilsonPlaq
    (hfaith : Function.Injective su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ) :
    (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      hfaith).wilsonPlaq = charPlaq SU2Group su2FundRep :=
  rfl

/-- The constant of the carrier of the datum of SU(2) is `4`. -/
theorem su2_carrier_cR
    (hfaith : Function.Injective su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ) :
    (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      hfaith).c_R = 4 :=
  killingRatio_su2_eq_four

/-- THE SECOND INPUT OF THE END THEOREM AT SU(2) FROM THE TWO CARRIES. At a cold schedule of the
carrier of SU(2), the bundle with the carries `TwoPointCarry` and `FourPointCarry` in the places
of the two-point clause and of the four-point conjunct gives `CoverSpanningCutSetLayer2AHyp`
along the two-loop schedule of the cold schedule. -/
theorem su2_h2A_of_two_carries
    (hfaith : Function.Injective su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup hfaith) M b e)
    (K : ℕ → ℕ)
    (h : CoverTwoAndFourPointCarryLayer2AHyp (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) b e)) :
    CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) b e) := by
  obtain ⟨hb, hlo, h0, _⟩ := hcs
  exact su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop
    su2IsCompactConnectedSimpleLieGroup
    (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup hfaith)
    (su2_carrier_wilsonPlaq hfaith) (su2_carrier_cR hfaith) simpleLieDim_su2 hℓ K hb hlo h0 h

/-! ## The end theorem at SU(2) -/

/-- THE END THEOREM AT SU(2) ON THE TWO CARRIES. From one cold schedule of the defining carrier
of SU(2), the bundle of the second input with the carries `TwoPointCarry` and `FourPointCarry`
in the places of the two-point clause and of the four-point conjunct, and the tower statement,
on the tori of any `K` with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_and_two_carries {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverTwoAndFourPointCarryLayer2AHyp (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) :=
  complete_of_cold_schedule_and_spanning_cut_set su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK (su2_h2A_of_two_carries su2_carrier_faithful hℓ hcs K h2A) hfb

/-- The statement of root 1594 on the least positive point of the energy spectrum at SU(2),
with the two carries in the places of the two-point clause and of the four-point conjunct. -/
theorem su2_least_positive_energy_is_the_greatest_gap_of_two_carries {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverTwoAndFourPointCarryLayer2AHyp (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    ∃ (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) (m : ℝ),
      0 < m ∧ Q.jw1_local_poly.Δ_full ≤ m ∧
      IsLeast (energySpectrum Q ∩ Set.Ioi 0) m ∧
      IsGreatest {d : ℝ | 0 < d ∧ Disjoint (energySpectrum Q) (Set.Ioo 0 d)} m ∧
      ∀ (v : Q.jw1_local_poly.H_full) (t : ℝ),
        (∫ E : ℝ, Complex.exp (Complex.I * ((E * t : ℝ) : ℂ)) ∂energyLaw Q v) =
          ⟪v, Q.jw1_local_poly.U_full ⟨![t, 0, 0, 0], 1⟩ v⟫_ℂ :=
  su2_least_positive_energy_is_the_greatest_gap hℓ hcs K hK
    (su2_h2A_of_two_carries su2_carrier_faithful hℓ hcs K h2A) hfb

end

end Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
