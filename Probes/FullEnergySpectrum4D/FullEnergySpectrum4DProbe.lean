import Aperanton.FullEnergySpectrum4D

/-!
# Known answers for FullEnergySpectrum4D

K1. The least positive point of the energy spectrum lies in the spectrum, and no point of the
    spectrum lies strictly between zero and it.
K2. Zero and the least positive point are two different points of the spectrum.
K3. The energy law of the vacuum has the total mass one.
K4. The energy law of a vector has the total mass, the square of its norm.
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

-- K1
example : ∃ m : ℝ, 0 < m ∧ m ∈ energySpectrum Q ∧
    ∀ E ∈ energySpectrum Q, 0 < E → m ≤ E := by
  obtain ⟨m, hm, _, hleast, _⟩ := finite_positive_mass Q
  exact ⟨m, hm, hleast.1.1, fun E hE h0 ↦ hleast.2 ⟨hE, h0⟩⟩

-- K2
example : ∃ m ∈ energySpectrum Q, m ≠ 0 ∧ (0 : ℝ) ∈ energySpectrum Q := by
  obtain ⟨m, hm, _, hleast, _⟩ := finite_positive_mass Q
  exact ⟨m, hleast.1.1, hm.ne', vacuum_in_energySpectrum Q⟩

-- K3
example : (energyLaw Q Q.jw1_local_poly.Ω_full).real Set.univ = 1 := by
  have h := (energyLaw_spec Q Q.jw1_local_poly.Ω_full).2
  rw [h, Q.jw1_local_poly.hΩ_full_norm]
  norm_num

-- K4
example (v : Q.jw1_local_poly.H_full) : (energyLaw Q v).real Set.univ = ‖v‖ ^ 2 :=
  (energyLaw_spec Q v).2

end
