/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

/-!
# Forged Control 2 for `Aperanton.FrequentBarJumpAndCorridorPatchUNB4D`

Countermodel: bends `0 < δ` in `unboundedCold_of_bar_step_frequently` to `0 ≤ δ`. At `δ = 0`,
`swapDefect4D (lastColdOf N + 0) N = 1 / 80 ≤ 1 / 75` holds tautologically at every side `N > 0`
even if `lastColdOf N` is bounded above by `1` for all `N`.

## What this file does not prove

Negative forged control (`LEAN_RC=1`, `1` error, `0` warnings); must fail to compile.
-/

set_option autoImplicit false

namespace Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged2

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

theorem forged_zero_step_unboundedCold
    {δ : ℝ} (hδ_bad : 0 ≤ δ)
    (hfreq : ∃ᶠ k : ℕ in atTop,
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 4) + δ)
        (2 ^ k * 4) ≤ 1 / 75) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) :=
  unboundedCold_of_bar_step_frequently SU2Group su2IsCompactConnectedSimpleLieGroup
    (by decide : 0 < 4) hδ_bad hfreq

end Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged2
