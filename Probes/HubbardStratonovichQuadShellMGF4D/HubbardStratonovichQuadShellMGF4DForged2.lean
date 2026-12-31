/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HubbardStratonovichQuadShellMGF4D

/-!
# Forged Control 2: Weight Normalization `∑ j, w j = 1` Bent to `∑ j, w j = 1 / 2` in `HSQM2a`

Countermodel: for `m = 1`, `w 0 = 1 / 2`, `u 0 = 0`, `exp (0) = 1 > 1 / 2 = (1 / 2) * exp (0)`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.HubbardStratonovichQuadShellMGF4DForged2

open Finset
open Aperanton.HubbardStratonovichQuadShellMGF4D

theorem forged2_weights_sum_half {w u : Fin 1 → ℝ}
    (hw_nn : ∀ j : Fin 1, 0 ≤ w j) (hw_bad : ∑ j : Fin 1, w j = 1 / 2) :
    Real.exp (∑ j : Fin 1, w j * u j) ≤ ∑ j : Fin 1, w j * Real.exp (u j) :=
  discrete_exp_weighted_sum_le one_pos hw_nn hw_bad

end Aperanton.HubbardStratonovichQuadShellMGF4DForged2
