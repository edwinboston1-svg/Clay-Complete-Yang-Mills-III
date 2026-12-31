/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D

/-!
# Negative Control G4 for `Aperanton.MultiChannelOSReconstruction4D`

Passes `atTop` instead of `𝓝[>] 0` to `mcOS_hcont`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelOSReconstruction4DForged4

open Filter Topology
open Aperanton Aperanton.ClayMillenniumSpec4D Aperanton.MultiChannelOSReconstruction4D

theorem forged_mcor_g4 {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign)
    (x : MCPChain ι →₀ ℝ) :
    Tendsto (fun ε : ℝ ↦ (mcOSData hmc).S x ((mcOSData hmc).shift ε x))
      atTop (𝓝 ((mcOSData hmc).S x x)) :=
  mcOS_hcont hmc x

end Aperanton.MultiChannelOSReconstruction4DForged4
