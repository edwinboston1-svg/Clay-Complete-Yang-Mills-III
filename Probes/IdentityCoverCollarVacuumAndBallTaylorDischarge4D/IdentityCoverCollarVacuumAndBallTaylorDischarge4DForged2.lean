/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

/-!
# Forged Control 2 (`IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged2`)

Relaxes the negative-step cubic Taylor bound `‖f (-a) - P₂ (-a)‖ ≤ B₃ * a ^ 3` to `0 ≤ B₃ * a ^ 3`
in `symCentralDiff_even_quadratic_cancel_and_cubic_bound`. Must fail to compile (`LEAN_RC=1`,
`errors=1`, `warnings=0`, `mvars=0`); refuted by `k5b_forged2_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged2

open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

theorem forged_symCentralDiff_cubic_bound_without_neg_step
    (c₀ c₁ c₂ : ℂ) (f : ℝ → ℂ) {a B₃ : ℝ} (ha : 0 < a)
    (hpos : ‖f a - (c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2)‖ ≤ B₃ * a ^ 3)
    (hB : 0 ≤ B₃ * a ^ 3) :
    ‖(f a - f (-a)) / (2 * (a : ℂ)) - c₁‖ ≤ B₃ * a ^ 2 :=
  (symCentralDiff_even_quadratic_cancel_and_cubic_bound c₀ c₁ c₂ 0 0 0).2.1 f ha hpos hB

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged2
