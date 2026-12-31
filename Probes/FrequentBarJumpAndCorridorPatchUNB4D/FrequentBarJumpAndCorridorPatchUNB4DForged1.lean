/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

/-!
# Forged Control 1 for `Aperanton.FrequentBarJumpAndCorridorPatchUNB4D`

Countermodel (Rule 15.6 — bends a hypothesis directly on `swapDefect4D`): weakens the one-point
sublevel bar bound `swapDefect4D ... ≤ 1 / 75` in `unboundedCold_of_bar_step_frequently` to
`≤ 1 / 60` (strictly above the doubling threshold `1 / 75`). If a defect profile stays below
`1 / 80` up to `β = 1` and jumps to `1 / 65 ∈ (1 / 75, 1 / 60]` for all `β > 1` and all `N`, then
`lastColdOf N = 1` for all `N` (so `UnboundedCold` is false) even though `1 / 65 ≤ 1 / 60` holds
at `lastColdOf (2 ^ k * M) + δ` for every `k`.

## What this file does not prove

Negative forged control (`LEAN_RC=1`, `1` error, `0` warnings); must fail to compile.
-/

set_option autoImplicit false

namespace Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged1

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

theorem forged_bar_sixty_unboundedCold
    (hfreq_bad : ∃ᶠ k : ℕ in atTop,
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 4) + (1 / 10 : ℝ))
        (2 ^ k * 4) ≤ 1 / 60) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) :=
  unboundedCold_of_bar_step_frequently SU2Group su2IsCompactConnectedSimpleLieGroup
    (M := 4) (δ := 1 / 10) (Nat.zero_lt_succ 3)
    (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_succ 9))) hfreq_bad

end Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged1
