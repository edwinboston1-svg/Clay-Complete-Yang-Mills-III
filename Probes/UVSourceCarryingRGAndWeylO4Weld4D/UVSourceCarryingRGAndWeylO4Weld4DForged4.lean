/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged4

open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

/-- Forged4: drops `s ≤ m` (`hsm_bad : m ≤ s`) in `dyadic_curvSq_step_cancels_canonicalCubeScale`
    (where `ℕ` subtraction `m - s = 0` truncates). Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_dyadic_curvSq_reversed_octave {s m : ℕ} (hsm_bad : m ≤ s) :
    canonicalCubeScale 1 (twoLoopSpacing 1 1) m *
        (1 * ((1 / 16 : ℝ)) ^ (m - s) * (1 : ℝ) ^ 2) =
      (1 : ℝ)⁻¹ * 1 * ((twoLoopSpacing 1 1 s)⁻¹) ^ 4 * (1 : ℝ) ^ 2 := by
  have hf := dyadic_curvSq_step_cancels_canonicalCubeScale
    (c_R := 1) (ℓ_conf := 1) one_pos one_pos 1 1 1 (s := s) (m := m)
  exact hf hsm_bad

end Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged4
