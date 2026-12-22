/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CompleteTheoryFromTheSparseGridMinimum4D

/-!
# The complete theory from the statement on the spanning cut set event, with its greatest gap

For a simply connected compact connected simple group with a faithful carrier, on the tori
`twoLoopTorusSide M K m` of any `K` with `m ≤ K m`, the three structures of the finish line
follow from three inputs at one cold schedule of the carrier:

* the cold schedule itself (`ColdSchedule`);
* the Layer-2A statement on the spanning cut set event (`CoverSpanningCutSetLayer2AHyp`);
* the tower statement (`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`).

`complete_on_diagonal` of `OnePhysicalTorusSequence4D` asks `FourScalarBounds` on the tori
`K(m) = m`, and the first of the four asks two conditional products on a trajectory.  Here the
statement on the spanning cut set event stands in the place of the four, through
`coverSubExpMGFLayer2AHyp_of_spanningCutSet`; the Layer-3A statement is
`layer3A_transfer_of_same_plaq_and_killing`, which uses no hypothesis on the lattice measure;
the mixed statement is `mixed_of_one_free_tower`.

With `FullEnergySpectrum4D` the complete structure so obtained has a least positive point of
its energy spectrum, at or above the gap of the structure.  That point is the greatest `d` for
which the spectrum has no point in `(0, d)`, and the energy law of every vector is the measure
of the time translations of the full field space.  The last part states the statement at
`SU(2)` with its defining carrier.
-/

set_option autoImplicit false

namespace Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D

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
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

/-- The three structures from one cold schedule, the statement on the spanning cut set event
    and the tower statement, on the tori of any `K` with `m ≤ K m`. -/
theorem complete_of_cold_schedule_and_spanning_cut_set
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
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨hb, hlo, h0, hcold⟩ := hcs
  have hβ_top := (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) (NeZero.pos M) hb hlo).1
  have hid := twoLoopBetaSchedule_eq_faithful_ofSimpleLieGroup L hfaith b e
  have hslope := (hid 0).2
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ b := by
    rw [← hslope]
    exact hb
  have hδG : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ e m := fun m ↦ by
    rw [← hslope]
    exact hlo m
  exact complete_on_one_torus_sequence L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hb hlo hcold hβc hδG h0
    (fun m ↦ (hid m).1) K hK
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
    (coverSubExpMGFLayer2AHyp_of_spanningCutSet L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hβ_top h2A)
    (layer3A_transfer_of_same_plaq_and_killing L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf hβc hδG h0
      K (tendsto_atTop_mono hK tendsto_id) fun m ↦ by
        rw [(hid m).1]
        exact hcold m)
    (mixed_of_one_free_tower L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ b e _ K
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hfb)

/-- The complete structure so obtained, with the least positive point of its energy spectrum.
    That point is at or above the gap of the structure, it is the greatest `d` for which the
    spectrum has no point in `(0, d)`, and the energy law of every vector is the measure of the
    time translations of the full field space. -/
theorem least_positive_energy_is_the_greatest_gap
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
      Q.jw1_local_poly.Δ_full ≤ m ∧
      IsLeast (energySpectrum Q ∩ Set.Ioi 0) m ∧
      IsGreatest {d : ℝ | 0 < d ∧ Disjoint (energySpectrum Q) (Set.Ioo 0 d)} m ∧
      ∀ (v : Q.jw1_local_poly.H_full) (t : ℝ),
        (∫ E : ℝ, Complex.exp (Complex.I * ((E * t : ℝ) : ℂ)) ∂energyLaw Q v) =
          ⟪v, Q.jw1_local_poly.U_full ⟨![t, 0, 0, 0], 1⟩ v⟫_ℂ := by
  obtain ⟨_, ⟨Q⟩, _⟩ :=
    complete_of_cold_schedule_and_spanning_cut_set L hfaith hℓ hcs K hK h2A hfb
  obtain ⟨m, hm, hΔ, hleast, hgreat⟩ := finite_positive_mass Q
  exact ⟨Q, m, hm, hΔ, hleast, hgreat, fun v t ↦ (energyLaw_spec Q v).1 t⟩

/-- The statement at `SU(2)` with its defining carrier. -/
theorem su2_least_positive_energy_is_the_greatest_gap {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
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
      0 < m ∧ Q.jw1_local_poly.Δ_full ≤ m ∧
      IsLeast (energySpectrum Q ∩ Set.Ioi 0) m ∧
      IsGreatest {d : ℝ | 0 < d ∧ Disjoint (energySpectrum Q) (Set.Ioo 0 d)} m ∧
      ∀ (v : Q.jw1_local_poly.H_full) (t : ℝ),
        (∫ E : ℝ, Complex.exp (Complex.I * ((E * t : ℝ) : ℂ)) ∂energyLaw Q v) =
          ⟪v, Q.jw1_local_poly.U_full ⟨![t, 0, 0, 0], 1⟩ v⟫_ℂ :=
  least_positive_energy_is_the_greatest_gap su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK h2A hfb

end
end Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
