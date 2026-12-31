import Aperanton.MultiChannelChainWindow4D

/-!
# Control 3 of the multi-channel rung: the sign of another channel

The statement of `mc_rung` with the covariance under the cell reflection given with the sign
of ONE FIXED channel `α₀` for every channel. The rung asks the sign of each channel.

The Clay-synthesis page, section 9V.4. It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/c2/gen_probes_c2a.mjs.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelChainWindow4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.CubeMeshContraction4D (cube4_eq_cons4)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelChainWindow4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_sign_of_another_channel {ι : Type*} {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : N = cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ (α : ι) (σ : Site4D N), Continuous (φ α σ))
    (hgauge : ∀ (α : ι) (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G),
      φ α σ (gaugeTransform4D γ U) = φ α σ U)
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1) (α₀ : ι)
    (hcell : ∀ (α : ι) (σ : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 σ) U = θ α₀ * φ α σ (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ α (shift0Site j σ) U = φ α σ (shift0Conf j U))
    (B : ι → ℝ) (hB0 : ∀ α, 0 ≤ B α)
    (hB : ∀ (α : ι) (σ : Site4D N) (U : Link4D N → G), |φ α σ U| ≤ B α)
    (x : MCPChain ι →₀ ℝ) (r : ℕ)
    (hloc : ∀ P ∈ x.support, ∀ (i : Fin P.1) (σ : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r σ e.1 → U e = V e) →
        φ (P.2.1 i) σ U = φ (P.2.1 i) σ V)
    {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.1) (v : Spacetime4), P.2.2.1 i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (hlow : ((r : ℝ) + 1) * a ≤ t₁)
    (hroom : 2 * R₁ + (4 * (r : ℝ) + 4) * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    |mcForm (latMixS N (charPlaq G R) β a φ) θ x (mcShiftLin (a * (j : ℝ)) x) -
        (mcForm (latMixS N (charPlaq G R) β a φ) θ x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (mcForm (latMixS N (charPlaq G R) β a φ) θ x x -
            (mcForm (latMixS N (charPlaq G R) β a φ) θ x
              (Finsupp.single (mcVac ι) 1)) ^ 2) 0 +
        12 * mcWinConst B x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) :=
  mc_rung R hβ hN₀ hcold k M hM hN ha φ hcont hgauge θ hθ hcell hshift B hB0 hB x r hloc
    hR₁ hbd j hlow hroom

end

end Aperanton.MultiChannelChainWindow4DForged3
