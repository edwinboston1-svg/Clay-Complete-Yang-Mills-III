/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

/-!
# Forged Control 2: `Tendsto K atTop atTop` Omitted in `ZPBP1b`

Countermodel: for the constant schedule `K ≡ 3`, `R_top` stays proportional to `N_m`, so for
`C_macro = 10 ^ 8` and `R = N_m / 32`, `C_macro / R_top ^ 4` exceeds `(1 / 2) * C_sh / R ^ 4` for
every `m`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged2

open Filter Topology
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
open Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

theorem forged_macro_squeeze_without_tendsto_K
    (K : ℕ → ℕ) (hK0 : K 0 = 3) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      (R : ℝ) * twoLoopSpacing 1 16 m ≤ (1 : ℝ) / 16 →
      (1000 : ℝ) / (dyadicTopSixteenth (twoLoopTorusSide 16 K m) R hR1 : ℝ) ^ 4 ≤
        (1 / 2 : ℝ) * 1 / (R : ℝ) ^ 4 :=
  @macro_top_scale_eventually_le_half_uv_scale 1 1 1 one_pos zero_le_one one_pos
    1000 16 inferInstance K hK0

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged2
