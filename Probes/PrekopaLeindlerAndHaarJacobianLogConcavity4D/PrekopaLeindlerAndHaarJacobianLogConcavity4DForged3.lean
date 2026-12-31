/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

/-!
# Forged Control 3 (`PLHJ3b` Weakening `euclidNorm3 x < 2 * π` to `≤ 2 * π`)

Must FAIL with a single Lean type error and `0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged3

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

-- Forged3: Weakens strict `< 2 * Real.pi` to `≤ 2 * Real.pi` in `su2HaarNegLogJac`!
theorem forged3_alcove_boundary
    {x y : Fin 3 → ℝ} (hx : euclidNorm3 x ≤ 2 * Real.pi) (hy : euclidNorm3 y < 2 * Real.pi) :
    2 * su2NegLogSinc (euclidNorm3 (fun i ↦ (x i + y i) / 2) / 2) ≤
      (2 * su2NegLogSinc (euclidNorm3 x / 2) + 2 * su2NegLogSinc (euclidNorm3 y / 2)) / 2 :=
  su2HaarNegLogJac_midpoint_convex_alcove (x := x) (y := y) hx hy

end Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged3
