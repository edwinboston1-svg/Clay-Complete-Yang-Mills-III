/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

/-!
# Forged Control 1: `0 < N₀` Bent to `0 ≤ N₀` in `BACV2a` (`one_sub_tailRate_ge`)

Countermodel: at `N₀ = 0`, `tailRate 0 = (17 / 20) ^ 0 = 1`, so `1 - tailRate 0 = 0`, whereas
Wait: `3 / 0 = 0` in Lean, so instead bend `macroCubeSites4D_card` by dropping `2 * r + 1 ≤ L`!
At `L = 1`, `r = 1` (`2 * r + 1 = 3 > 1`), `Site4D (cube4 1)` has only `1` site, refuting
`card = 3 ^ 4 = 81`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

theorem forged_macroCubeSites4D_card_without_fit
    {L r : ℕ} [NeZero L] (hr_bent : r ≤ L) (z : Site4D (cube4 L)) :
    (macroCubeSites4D L r z).card = (2 * r + 1) ^ 4 ∧
      (macroCubeSites4D L r z).Nonempty :=
  @macroCubeSites4D_card L r inferInstance hr_bent z

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged1
