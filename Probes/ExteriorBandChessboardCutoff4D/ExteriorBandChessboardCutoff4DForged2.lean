/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExteriorBandChessboardCutoff4D

/-!
# Forged Control 2: Torus Size `2 * (r_in + 2 + R) ≤ M` Bent to `r_in + 2 + R ≤ M` in `EBC3`

Countermodel: `M = 3`, `r_in = 0`, `R = 1` satisfies `0 + 2 + 1 ≤ 3`, yet `torusInfDist 3 0 x ≤ 1`
everywhere on `ZMod 3`, so `(extBandPlaqs 3 0 2).card = 0 < 6`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.ExteriorBandChessboardCutoff4D

example {M r_in R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM_bad : r_in + 2 + R ≤ M) :
    6 * R ^ 4 ≤ (extBandPlaqs M r_in (r_in + 1 + R)).card :=
  six_mul_pow_four_le_card_extBandPlaqs (M := M) (r_in := r_in) (R := R) hR hM_bad
