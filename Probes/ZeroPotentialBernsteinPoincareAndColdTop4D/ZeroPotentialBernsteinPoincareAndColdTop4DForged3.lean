/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

/-!
# Forged Control 3: `3 ≤ K m` Bent to `0 ≤ K m` in `ZPBP1a`

Countermodel: at `K m = 0`, `M_m = 2 * N_m < 16` when `N_m = 4`, so `M_m / 16 = 0` and `R_top = 1`
at `R = 1`, giving `(R / R_top) ^ 4 = 1 > (1 / 2) ^ 4 * 1` at `δ_uv = 1, ℓ_conf = 1`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged3

open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
open Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

theorem forged_uv_div_top_without_K_ge_three
    (K : ℕ → ℕ) (m R : ℕ) (hR1 : 1 ≤ R) (hK0 : 0 ≤ K m)
    (hRa : (R : ℝ) * twoLoopSpacing 1 4 m ≤ (1 : ℝ) / 16) :
    ((R : ℝ) / (dyadicTopSixteenth (twoLoopTorusSide 4 K m) R hR1 : ℝ)) ^ 4 ≤
      ((1 : ℝ) / (2 * 1)) ^ 4 * (1 / 16 : ℝ) ^ (K m) :=
  @uvRadius_div_dyadicTopSixteenth_pow4_le 1 1 one_pos zero_le_one 4 inferInstance
    K m R hR1 hK0 hRa

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged3
