/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

/-!
# Forged Control 3: `Tendsto K atTop atTop` Replaced by Bounded `K m ≤ 2` in `HTEC2a`

Countermodel: for `M₁ = 1` and constant `K m = 1` (`twoLoopTorusSide 1 K 0 = 4`), `8 * 0 + 8 = 8 >
4`, so `8 * torusSixteenthCutoff 1 K m + 8 ≤ twoLoopTorusSide 1 K m` fails at `m = 0` (and for all
`m = 0` on bounded `K`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Filter
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

example (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_bad : ∀ m : ℕ, K m ≤ 2) :
    ∀ᶠ m : ℕ in atTop,
      16 ≤ twoLoopTorusSide M₁ K m ∧
      8 * torusSixteenthCutoff M₁ K m + 8 ≤ twoLoopTorusSide M₁ K m :=
  torusSixteenthCutoff_eight_fit_of_tendsto_atTop M₁ hK_bad
