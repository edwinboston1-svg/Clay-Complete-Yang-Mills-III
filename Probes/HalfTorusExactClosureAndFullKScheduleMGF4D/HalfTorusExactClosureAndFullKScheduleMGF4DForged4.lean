/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

/-!
# Forged Control 4: Cutoff Bound `R < M / 16` Bent to `M / 16 ≤ R` in `HTEC3a`

Countermodel: at `M = 32` (`M / 16 = 2`) and `R = 4 ≥ M / 16`, `dyadicStepsTo 4 _ 2 = 0` and
`R_top = 4 = 2 * (M / 16)`, falsifying the strict upper bound `R_top < 2 * (M / 16)`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

example {M R : ℕ} (hR : 1 ≤ R) (hR_bad : M / 16 ≤ R) :
    M / 16 ≤ 2 ^ dyadicStepsTo R hR (M / 16) * R ∧
    2 ^ dyadicStepsTo R hR (M / 16) * R < 2 * (M / 16) ∧
    2 ^ dyadicStepsTo R hR (M / 16) * R ≤ M / 2 ∧
    M / 2 ≤ 12 * (2 ^ dyadicStepsTo R hR (M / 16) * R) :=
  dyadicTop_in_sixteenth_to_eighth hR hR_bad
