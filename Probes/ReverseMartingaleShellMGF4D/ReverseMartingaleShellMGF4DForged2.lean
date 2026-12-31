/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ReverseMartingaleShellMGF4D

/-!
# Forged Control 2: Sub-Gaussian Coefficient `u ^ 2 / 2` Bent to `u ^ 2 / 4`

Countermodel: `u = 1` gives `(e + e⁻¹) / 2 ≈ 1.543 > e^(1/4) ≈ 1.284`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.ReverseMartingaleShellMGF4D

example (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 4) :=
  avg_exp_neg_le_exp_sq_half u
