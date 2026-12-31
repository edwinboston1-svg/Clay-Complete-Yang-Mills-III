/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

/-!
# Forged Control 3 for `BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D`

Weakens the non-wrapping torus bound `2 * r + 1 ≤ M` to `r ≤ M` in `centeredCubeSites_card`.
Countermodel: `M = 2, r = 1`, where `(2 * r + 1)^4 = 81 > 16 = Fintype.card (Site4D (cube4 2))`!

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged3

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

theorem forged_centeredCubeSites_wrapping
    {M r : ℕ} [NeZero M] (hr_weak : r ≤ M) (z : Site4D (cube4 M)) :
    (centeredCubeSites M r z).card = (2 * r + 1) ^ 4 :=
  centeredCubeSites_card (M := M) (r := r) hr_weak z

end Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged3
