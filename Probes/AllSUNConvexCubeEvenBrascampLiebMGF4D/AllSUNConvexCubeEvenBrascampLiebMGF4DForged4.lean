/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# Control `Forged4` (Alcove Boundary `|u| = π` Singularity Control) for
# `Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D`

Weakens the strict alcove bound `|u| < Real.pi` to `|u| ≤ Real.pi` in
`sun_haar_log_jacobian_concave_on_alcove_cube` (sharp since `sin π = 0` makes `1 / sin^2 π`
degenerate). Lean must refuse `hu_bad` with `LEAN_RC=1` and zero metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged4

open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

theorem forged4_alcove_boundary_pi_allowed_in_sinc_curv
    (u : ℝ) (hu0 : u ≠ 0) (hu_bad : |u| ≤ Real.pi) :
    (2 / 3 : ℝ) ≤ 2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2) :=
  @sun_haar_log_jacobian_concave_on_alcove_cube.2.2.2.1 u hu0 hu_bad

end Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged4
