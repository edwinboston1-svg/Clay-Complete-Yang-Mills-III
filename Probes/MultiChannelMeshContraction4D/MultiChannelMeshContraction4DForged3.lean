import Aperanton.MultiChannelMeshContraction4D

/-!
# Control 3 of the multi-channel mesh contraction: bounds that are exponential at one fixed rate

The statement of `growth_of_subExp_twoLoop` with the bound `B α m ≤ exp(c₀ / a m)` at ONE
fixed `c₀ > 0` in the place of every `c > 0`. The growth asks a sub-exponential bound.

The Clay-synthesis page, sections 9V and 9W.4. It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/c2/gen_probes_c2b.mjs.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelChainWindow4D Aperanton.MultiChannelMeshContraction4D

namespace Aperanton.MultiChannelMeshContraction4DForged3

noncomputable section

theorem forged_bounds_at_one_rate {ι : Type*} {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁]
    (k : ℕ → ℕ) (hk : ∀ m : ℕ, m ≤ k m) (B : ι → ℕ → ℝ)
    (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hBsub : ∀ α : ι,
      ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c₀ / twoLoopSpacing ℓ M₁ m))
    (x : MCPChain ι →₀ ℝ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun α ↦ B α m) x ^ 2)
      atTop (𝓝 0) :=
  growth_of_subExp_twoLoop hℓ M₁ k hk B hB0 hBsub x

end

end Aperanton.MultiChannelMeshContraction4DForged3
