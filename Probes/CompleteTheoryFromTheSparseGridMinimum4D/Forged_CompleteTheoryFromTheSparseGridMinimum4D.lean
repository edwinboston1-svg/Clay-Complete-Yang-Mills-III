import Aperanton.CompleteTheoryFromTheSparseGridMinimum4D

/-!
# A forged claim on CompleteTheoryFromTheSparseGridMinimum4D

THE CLAIM: the complete structure follows from one cold schedule ALONE, with nothing asked of
the four scalar statements and of the tower statement.  The module asks them at every cold
schedule; a cold schedule is a statement on the comparison of two boxes and says nothing of the
correlations of the cube field.

STAKED BEFORE THE RUN: one error, a type mismatch at the term trivial (a proof of True where
the four scalar statements and the tower statement are asked).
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
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

example (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e) :
    Nonempty (ClayCompleteYangMills4D G L) :=
  (complete_of_cold_schedule L hfaith hℓ hcs (fun _ _ _ _ _ ↦ trivial)).2.1

end
