/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

/-!
# Forged Control 2 (`PLHJ1b` Weakening `a < b` to `a ≤ b`)

Must FAIL with a single Lean type error and `0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged2

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

-- Forged2: Weakens `a < b` to `a ≤ b` in `prekopa_leindler_box_pos_midpoint`!
theorem forged2_box_pl_degenerate {a b : ℝ} (hab : a ≤ b) :
    Real.sqrt (boxIterIntegral 1 a b (fun _ ↦ 1) * boxIterIntegral 1 a b (fun _ ↦ 1)) ≤
      boxIterIntegral 1 a b (fun _ ↦ 1) :=
  prekopa_leindler_box_pos_midpoint (a := a) (b := b) hab 1
    (g₁ := fun _ ↦ 1) (g₂ := fun _ ↦ 1) (h := fun _ ↦ 1)
    continuous_const continuous_const continuous_const
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    (fun _ _ _ _ ↦ by simp only [mul_one, Real.sqrt_one, le_refl])

end Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged2
