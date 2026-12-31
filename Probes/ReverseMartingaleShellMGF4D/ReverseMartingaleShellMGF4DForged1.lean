/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D

/-!
# Forged Control 1: Interval Bound `|x| ≤ b` Bent to `|x| ≤ 2 * b` in `exp_mul_le_affine_cosh`

Countermodel: `b = 1`, `x = 2`, `t = 1` gives `e^2 ≈ 7.389 > cosh 1 + 2 * sinh 1 ≈ 3.893`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.ReverseMartingaleShellMGF4D

example {b x : ℝ} (hb : 0 < b) (hx_bad : |x| ≤ 2 * b) (t : ℝ) :
    Real.exp (t * x) ≤
      (Real.exp (t * b) + Real.exp (-(t * b))) / 2 +
        ((Real.exp (t * b) - Real.exp (-(t * b))) / (2 * b)) * x :=
  exp_mul_le_affine_cosh (b := b) (x := x) hb hx_bad t
