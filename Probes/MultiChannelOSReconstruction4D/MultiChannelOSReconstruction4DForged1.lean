/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D

/-!
# Negative Control G1 for `Aperanton.MultiChannelOSReconstruction4D`

Weakens zero-point normalization `W_mix 0 αs F = F 0` to `= 2 * F 0` in `mcGNSVacuum_norm`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelOSReconstruction4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.MultiChannelOSReconstruction4D

theorem forged_mcor_g1 {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (hW0_bad : ∀ (αs : Fin 0 → ι) (F : SchwartzMap (SpacetimeN 0) ℂ), W_mix 0 αs F = 2 * F 0) :
    ‖mcGNSVacuum W_mix hpos‖ = 1 :=
  mcGNSVacuum_norm W_mix hpos hW0_bad

end Aperanton.MultiChannelOSReconstruction4DForged1
