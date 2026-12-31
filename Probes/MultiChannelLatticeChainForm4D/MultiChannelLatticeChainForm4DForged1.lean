import Aperanton.MultiChannelLatticeChainForm4D

/-!
# Control of the multi-channel lattice chain form: the sign of another channel

The statement of `mcForm_latMixS` (whose conclusion is an identity of the Wilson expectation
`ymExpect4D`) with the covariance under the cell reflection given with the sign of ONE FIXED
channel `α₀` for every channel. The theorem asks the sign of each channel.
It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/c2/gen_probes_c2a.mjs.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeChainForm4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.CubeMeshContraction4D (cube4_eq_cons4)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_sign_of_another_channel {ι : Type*} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1) (α₀ : ι)
    (hcell_bad : ∀ (α : ι) (x : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 x) U = θ α₀ * φ α x (reflLinkConfig0 U))
    (x y : MCPChain ι →₀ ℝ) :
    mcForm (latMixS N s β a φ) θ x y =
      ymExpect4D G s β N (fun U ↦
        mcChainPoly N a φ x (reflLinkConfig0 U) * mcChainPoly N a φ y U) :=
  mcForm_latMixS hs hs_conj hs_inv β ha φ hcont θ hθ hcell_bad x y

end

end Aperanton.MultiChannelLatticeChainForm4DForged1
