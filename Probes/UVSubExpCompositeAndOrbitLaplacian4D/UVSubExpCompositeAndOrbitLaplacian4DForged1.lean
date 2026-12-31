/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

set_option autoImplicit false

namespace Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged1

open Filter Topology
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

/-- Forged1: weakens `0 < α` to `0 ≤ α` (`hα_bad`) in
    `twoLoopSpacing_abs_log_sandwich_and_rpow_equiv` on `(ℓ_conf = 1, M₀ = 2)` (at `α = 0`,
    `(1 + |log a_m|) ^ 0 = 1 ↛ 0`). Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_log_spacing_zero_exponent
    {α : ℝ} (hα_bad : 0 ≤ α) :
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing 1 2 m)|) ^ (-α))
      atTop (𝓝 0) := by
  have hf := @twoLoopSpacing_abs_log_sandwich_and_rpow_equiv 1 one_pos 2 inferInstance α
  have hf1 := fun h ↦ (hf h).2.2
  exact hf1 hα_bad

end Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged1
