import Aperanton.CompleteTheoryFromTheSparseGridMinimum4D

/-!
# Known answers for CompleteTheoryFromTheSparseGridMinimum4D

K1. For a faithful carrier and fixed positive ε and q: the minima over the grids tend to zero
    at some base side and intercept if and only if signed windows exist at some base side and
    intercept (the two equivalences of the cold schedule, chained).
K2. The statements at every cold schedule give the four scalar statements at a given cold
    schedule, on the tori K(m) = m.
K3. From one cold schedule and the statements at every cold schedule there is a complete
    structure whose energy spectrum has a positive point.
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SignedWilsonIntervals4D Aperanton.SparseWilsonGrid4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.CompleteTheoryFromTheSparseGridMinimum4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

-- K1
example {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    (∃ (M : ℕ) (_ : NeZero M) (b : ℝ), 2 * faithfulOneLoopSlope F ≤ b ∧
        Tendsto (minimumCost F M b ε q) atTop (𝓝 0)) ↔
    (∃ (M : ℕ) (_ : NeZero M) (b : ℝ), 2 * faithfulOneLoopSlope F ≤ b ∧ Windows F M b) :=
  (cold_iff_sparse_grid F hε hq).symm.trans (cold_iff_signed_intervals F)

-- K2
example [SimplyConnectedSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ}
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    FourScalarBounds L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M (fun m ↦ m)
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e) :=
  (hst M b e hcs).1

-- K3
example [SimplyConnectedSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (hst : StatementsAtEveryColdSchedule L hfaith ℓ_conf) :
    ∃ (Q : ClayCompleteYangMills4D G L) (m : ℝ), 0 < m ∧ m ∈ energySpectrum Q := by
  obtain ⟨Q, m, hm, _, hleast⟩ := least_positive_energy_of_cold_schedule L hfaith hℓ hcs hst
  exact ⟨Q, m, hm, hleast.1.1⟩

end
