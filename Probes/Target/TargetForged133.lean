/-
  TargetForged133.lean -- G133 (the Clay spec page's section 76): clustering in the mean handed a
  function whose Minkowski transform vanishes on the shell of ANOTHER mass.
  `mean_cluster_of_core` asks that the transform vanishes on the shell of the mass `Q.Δ` of the
  term; here it is known to vanish on the shell of a mass `Δ'`.
  Expected: REFUSED, one error, an application type mismatch at `hf`.
-/
import Aperanton.ClaySpecMeanCluster4D

open MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecMeanCluster4D

theorem forged133 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (φ ψ : Q.H) (f : SchwartzMap Spacetime4 ℂ) (Δ' : ℝ)
    (hf : ∀ p ∈ PositiveMassShell4D Δ', minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x * ⟪φ, Q.U_poincare ⟨x, 1⟩ ψ⟫_ℂ) =
      (∫ x : Spacetime4, f x) * (⟪φ, Q.Ω⟫_ℂ * ⟪Q.Ω, ψ⟫_ℂ) :=
  mean_cluster_of_core Q φ ψ f hf
