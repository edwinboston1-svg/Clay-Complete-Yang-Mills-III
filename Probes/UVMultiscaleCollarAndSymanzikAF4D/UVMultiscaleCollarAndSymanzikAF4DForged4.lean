/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D

set_option autoImplicit false

namespace Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged4

open Aperanton.UVMultiscaleCollarAndSymanzikAF4D

/-- Forged4: weakens `d ≠ 4` to `0 < d` (`hd_bad`) in
    `d_ne_four_green_not_harmonic_and_corner_shift_o1_foils`, admitting `d = 4` where `(4 - 4) = 0`.
    Must fail with a single `Application type mismatch` at `hd_bad` and `0` `?m`. -/
theorem forged_dim_four_nonharmonic
    (d : ℕ) (hd_bad : 0 < d) :
    (((d : ℝ) - 4) / (2 * Real.pi ^ 2 * (1 : ℝ) ^ 4) ≠ 0) :=
  (d_ne_four_green_not_harmonic_and_corner_shift_o1_foils (d := d) (r := 1) (a := 1)
    hd_bad one_pos one_pos).1

end Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged4
