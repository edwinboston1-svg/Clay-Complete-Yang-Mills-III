/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

/-!
# Forged Negative Control 1 (`LFPM1a`):
Weakening `0 ≤ y` to `-3 ≤ y` in `monomial_div_factorial_le_exp` at `k = 2` must be refused.
Countermodel: `y = -2`, `(-2)^2 / 2! = 2 > exp(-2)`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged1

open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

theorem forged1_negative_base_monomial (y : ℝ) (hy_bad : -3 ≤ y) :
    y ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp y :=
  monomial_div_factorial_le_exp hy_bad 2

end Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged1
