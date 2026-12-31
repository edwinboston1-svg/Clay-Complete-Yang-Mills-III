import Aperanton.FullEnergySpectrum4D

/-!
# A forged claim on FullEnergySpectrum4D

THE CLAIM: the least positive point of the energy spectrum is AT MOST the threshold of the
structure.  The module proves the other order, the threshold at most the least positive point;
the two are equal only where the threshold is itself a point of the spectrum.

STAKED BEFORE THE RUN: one error, a type mismatch at the term finite_positive_mass Q (the
order of the two numbers).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.FullEnergySpectrum4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  (Q : ClayCompleteYangMills4D G L)

example : ∃ m : ℝ, 0 < m ∧ m ≤ Q.jw1_local_poly.Δ_full ∧
    IsLeast (energySpectrum Q ∩ Set.Ioi 0) m ∧
    IsGreatest {d : ℝ | 0 < d ∧ Disjoint (energySpectrum Q) (Set.Ioo 0 d)} m :=
  finite_positive_mass Q

end
