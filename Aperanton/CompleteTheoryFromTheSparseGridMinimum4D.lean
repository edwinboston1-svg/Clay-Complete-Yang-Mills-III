/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SparseWilsonGrid4D
import Aperanton.OnePhysicalTorusSequence4D
import Aperanton.FullEnergySpectrum4D

/-!
# The complete theory and its least positive energy from the minimum over the grid

For a simply connected compact connected simple group with a faithful carrier, the three
structures of the finish line follow from two inputs: the cold schedule in one of its three
equivalent forms (the schedule itself, the signed windows of `SignedWilsonIntervals4D`, the
minima over the grids of `SparseWilsonGrid4D` tending to zero), and the four scalar statements
with the tower statement at every cold schedule of the carrier, on the tori `K(m) = m`.

The equivalences return a cold schedule on a base side and with an intercept of their own, so
the scalar statements and the tower statement are asked at every cold schedule
(`StatementsAtEveryColdSchedule`).  With `FullEnergySpectrum4D` the complete structure so
obtained has a least positive point of its energy spectrum.
-/

set_option autoImplicit false

namespace Aperanton.CompleteTheoryFromTheSparseGridMinimum4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D Aperanton.SparseWilsonGrid4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

/-- The four scalar statements and the tower statement, asked at every cold schedule of the
    carrier of the group, on the tori `K(m) = m`. -/
def StatementsAtEveryColdSchedule (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) (ℓ_conf : ℝ) : Prop :=
  ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ),
    ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e →
    FourScalarBounds L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M (fun m ↦ m)
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e) ∧
    FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e (fun m ↦ m)

/-- The three structures from one cold schedule and the statements at every cold schedule. -/
theorem complete_of_cold_schedule (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨hforms, hfb⟩ := hst M b e hcs
  exact complete_on_diagonal L hfaith hℓ hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2 hforms hfb

/-- The three structures from signed windows and the statements at every cold schedule. -/
theorem complete_of_signed_windows (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hwin : ∃ (M : ℕ) (_ : NeZero M) (b : ℝ),
      2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ b ∧
      Windows (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b)
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨M, b, e, hM, hcs⟩ :=
    (cold_iff_signed_intervals (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)).mpr hwin
  have : NeZero M := ⟨hM.ne'⟩
  exact complete_of_cold_schedule L hfaith hℓ hcs hst

/-- The three structures from the minima over the grids and the statements at every cold
    schedule. -/
theorem complete_of_sparse_grid (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hgrid : ∃ (M : ℕ) (_ : NeZero M) (b : ℝ),
      2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ b ∧
      Tendsto (minimumCost (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b ε q)
        atTop (𝓝 0))
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨M, b, e, hM, hcs⟩ :=
    (cold_iff_sparse_grid (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hε hq).mpr hgrid
  have : NeZero M := ⟨hM.ne'⟩
  exact complete_of_cold_schedule L hfaith hℓ hcs hst

/-- The complete structure from the minima over the grids, with the least positive point of
    its energy spectrum. -/
theorem least_positive_energy_of_sparse_grid (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hgrid : ∃ (M : ℕ) (_ : NeZero M) (b : ℝ),
      2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ b ∧
      Tendsto (minimumCost (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b ε q)
        atTop (𝓝 0))
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    ∃ (Q : ClayCompleteYangMills4D G L) (m : ℝ), 0 < m ∧
      Q.jw1_local_poly.Δ_full ≤ m ∧ IsLeast (energySpectrum Q ∩ Set.Ioi 0) m := by
  obtain ⟨_, ⟨Q⟩, _⟩ := complete_of_sparse_grid L hfaith hℓ hε hq hgrid hst
  obtain ⟨m, hm, hΔ, hleast, _⟩ := finite_positive_mass Q
  exact ⟨Q, m, hm, hΔ, hleast⟩

/-- The same from one cold schedule. -/
theorem least_positive_energy_of_cold_schedule (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    ∃ (Q : ClayCompleteYangMills4D G L) (m : ℝ), 0 < m ∧
      Q.jw1_local_poly.Δ_full ≤ m ∧ IsLeast (energySpectrum Q ∩ Set.Ioi 0) m := by
  obtain ⟨_, ⟨Q⟩, _⟩ := complete_of_cold_schedule L hfaith hℓ hcs hst
  obtain ⟨m, hm, hΔ, hleast, _⟩ := finite_positive_mass Q
  exact ⟨Q, m, hm, hΔ, hleast⟩

end
end Aperanton.CompleteTheoryFromTheSparseGridMinimum4D
