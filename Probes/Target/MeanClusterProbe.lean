/-
  MeanClusterProbe.lean -- known answer K62 for clustering in the mean (module
  ClaySpecMeanCluster4D; the Clay spec page's section 76, staked `1db5b0971b`).

    K62 CL2 on `trivialCore L` (the space `ℂ`, the vacuum `1`, every operator the identity) at
        `φ = ψ = 2`: for every Schwartz function whose Minkowski transform vanishes on the shell
        of the mass of the trivial core, `∫ f(x) · ⟪2, 2⟫ dx = (∫ f) · 4`; the right side is
        `(∫ f) · (⟪2, 1⟫ ⟪1, 2⟫)`.
  Expected: accepted; the `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ClaySpecMeanCluster4D
import Aperanton.ClaySpecTrivialCore4D

open MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecTrivialCore4D Aperanton.ClaySpecMeanCluster4D

namespace Aperanton.Probes.MeanCluster

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- K62. -/
theorem k62_trivial (L : IsCompactConnectedSimpleLieGroup G) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ PositiveMassShell4D (trivialCore L).Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x * ⟪(2 : ℂ), (2 : ℂ)⟫_ℂ) = (∫ x : Spacetime4, f x) * 4 := by
  have h : (∫ x : Spacetime4, f x * ⟪(2 : ℂ), (2 : ℂ)⟫_ℂ) =
      (∫ x : Spacetime4, f x) * (⟪(2 : ℂ), (1 : ℂ)⟫_ℂ * ⟪(1 : ℂ), (2 : ℂ)⟫_ℂ) :=
    mean_cluster_of_core (trivialCore L) (2 : ℂ) (2 : ℂ) f hf
  rw [h]
  congr 1
  simp only [RCLike.inner_apply', map_one, map_ofNat]
  norm_num

end Aperanton.Probes.MeanCluster

#print axioms Aperanton.Probes.MeanCluster.k62_trivial
