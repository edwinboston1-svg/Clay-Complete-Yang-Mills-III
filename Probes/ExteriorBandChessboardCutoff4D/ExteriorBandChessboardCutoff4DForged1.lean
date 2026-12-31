/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExteriorBandChessboardCutoff4D

/-!
# Forged Control 1: Plateau Threshold `t ≤ 1 / 2` Bent to `t ≤ 1` in `unitRamp_of_le_half`

Countermodel: `t = 1` gives `unitRamp 1 = 0 ≠ 1`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.ExteriorBandChessboardCutoff4D

example {t : ℝ} (ht_bad : t ≤ 1) : unitRamp t = 1 :=
  unitRamp_of_le_half (t := t) ht_bad
