/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

set_option autoImplicit false

open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

/- Forged3 (`MCTP3b`): reverses `s₁ ≤ m` to `m ≤ s₁` in `canonicalCubeScale_dyadic_step_eq`. -/

example (c_R : ℝ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {s₁ m : ℕ} (hms : m ≤ s₁) :
    canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m * (16 : ℝ)⁻¹ ^ (m - s₁) =
      canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) s₁ :=
  (canonicalCubeScale_dyadic_step_eq c_R (ℓ_conf := ℓ_conf) hℓ M₁ (s₁ := s₁) (m := m) hms).2
