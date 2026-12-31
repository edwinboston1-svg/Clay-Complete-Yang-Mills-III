/-
  Known answers of root 1594,
  CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D.
  KA1: the complete structure on the tori `K(m) = m + 1`.
  KA2: at the least positive point `m` of the energy spectrum of the complete structure, the
       spectrum has no point in `(0, m)`.
  KA3: at `SU(2)` the least positive point belongs to the energy spectrum.
-/
import Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped InnerProductSpace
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
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D

namespace Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4DProbe

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

theorem ka1
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (h2A : CoverSpanningCutSetLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M (fun m ↦ m + 1)
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e (fun m ↦ m + 1)) :
    Nonempty (ClayCompleteYangMills4D G L) :=
  (complete_of_cold_schedule_and_spanning_cut_set L hfaith hℓ hcs (fun m ↦ m + 1)
    (fun m ↦ Nat.le_succ m) h2A hfb).2.1

theorem ka2
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverSpanningCutSetLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    ∃ (Q : ClayCompleteYangMills4D G L) (m : ℝ), 0 < m ∧
      Disjoint (energySpectrum Q) (Set.Ioo 0 m) := by
  obtain ⟨Q, m, hm, _, _, hgreat, _⟩ :=
    least_positive_energy_is_the_greatest_gap L hfaith hℓ hcs K hK h2A hfb
  exact ⟨Q, m, hm, hgreat.1.2⟩

theorem ka3 {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    ∃ (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) (m : ℝ),
      0 < m ∧ m ∈ energySpectrum Q := by
  obtain ⟨Q, m, hm, _, hleast, _, _⟩ :=
    su2_least_positive_energy_is_the_greatest_gap hℓ hcs K hK h2A hfb
  exact ⟨Q, m, hm, hleast.1.1⟩

end
end Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4DProbe

#print axioms Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4DProbe.ka1
#print axioms Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4DProbe.ka2
#print axioms Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4DProbe.ka3
