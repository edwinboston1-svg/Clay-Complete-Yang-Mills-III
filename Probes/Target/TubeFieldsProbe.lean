/-
  TubeFieldsProbe.lean -- known answer K61 for the four tube fields of the core (module
  ClaySpecTubeFieldsFree4D; the Clay spec page's section 76, staked `1db5b0971b`).

    K61 On `trivialCore L` (the space `ℂ`, every operator the identity) the companion term
        `degenerateTubeCore (trivialCore L)` has `U_tube 0 e₀ = 0`, the term's own `U_tube 0 e₀`
        is the identity of `ℂ`, and the identity of `ℂ` is not zero.  The two terms have the same
        space and the same mass.  So two terms of the core that agree in every field but the tube
        family differ there: the four tube fields do not pin it.
  Expected: accepted; the `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ClaySpecTubeFieldsFree4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecTrivialCore4D Aperanton.ClaySpecTubeFieldsFree4D

namespace Aperanton.Probes.TubeFields

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- K61. -/
theorem k61_trivial (L : IsCompactConnectedSimpleLieGroup G) :
    (degenerateTubeCore (trivialCore L)).U_tube 0 timeUnit = 0 ∧
      (trivialCore L).U_tube 0 timeUnit = ContinuousLinearMap.id ℂ ℂ ∧
      (ContinuousLinearMap.id ℂ ℂ) ≠ 0 ∧
      (degenerateTubeCore (trivialCore L)).H = (trivialCore L).H ∧
      (degenerateTubeCore (trivialCore L)).Δ = (trivialCore L).Δ := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · have hne : timeUnit ≠ 0 := by
      have h := smul_timeUnit_ne_zero (t := 1) one_ne_zero
      rwa [one_smul] at h
    exact degenerateTubeCore_U_tube_of_ne (trivialCore L) 0 hne
  · intro h
    have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h
    simp at h1

end Aperanton.Probes.TubeFields

#print axioms Aperanton.Probes.TubeFields.k61_trivial
