/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedSaddleCompositeOpRG4D

set_option autoImplicit false

namespace Aperanton.UVCurvedSaddleCompositeOpRG4DForged4

open Filter
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCurvedSaddleCompositeOpRG4D

/-- Forged4: weakens `0 < c_tad` to `0 ≤ c_tad` (`hctad_bad`) in
    `unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const` (false at `c_tad = 0`). Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_uv_tadpole_zero_coeff {c_tad : ℝ} (hctad_bad : 0 ≤ c_tad) :
    Tendsto
      (fun m : ℕ ↦
        canonicalCubeScale 1 (twoLoopSpacing 1 1) m * (c_tad / ((m : ℝ) + 1)))
      atTop atTop := by
  have hf := @unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const 1 1 c_tad one_pos one_pos
  exact (hf hctad_bad (M₁ := 1) one_pos 1 0).1

end Aperanton.UVCurvedSaddleCompositeOpRG4DForged4
