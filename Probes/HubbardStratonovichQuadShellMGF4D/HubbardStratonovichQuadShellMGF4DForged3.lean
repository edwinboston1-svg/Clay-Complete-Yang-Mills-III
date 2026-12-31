/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HubbardStratonovichQuadShellMGF4D

/-!
# Forged Control 3: Sign `0 ≤ a` Flipped to `a ≤ 0` in `hubbard_stratonovich_exp_sq_eq`

Countermodel: at `a = -1 < 0`, `Real.sqrt (-1) = 0`, so the RHS equals `1` at `y = 1` whereas
`Real.exp ((-1) * 1 ^ 2) = e⁻¹ < 1`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.HubbardStratonovichQuadShellMGF4DForged3

open Aperanton.HubbardStratonovichQuadShellMGF4D

theorem forged3_negative_a {a : ℝ} (ha_bad : a ≤ 0) (y : ℝ) :
    Real.exp (a * y ^ 2) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ z : ℝ, Real.exp (-(z ^ 2) + (2 * Real.sqrt a * z) * y) :=
  hubbard_stratonovich_exp_sq_eq ha_bad y

end Aperanton.HubbardStratonovichQuadShellMGF4DForged3
