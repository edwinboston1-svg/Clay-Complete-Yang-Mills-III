/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

/-!
# Forged Control 2 for `CovariantKatoDiamagneticAndGaugeInvFriedrichs4D`

Drops interior gauge-invariance of the Boltzmann weight `W_B` (passing `(1 = 1)` in place of
`IsInteriorPatchGaugeInvariant m x₀ W_B`) in
`condExpSub_preserves_isInteriorPatchGaugeInvariant`.
Countermodel: if `W_B` pins a single link inside `B \ A` that shares a plaquette in `g` with a link
in `A`, `condExpSub (probHaar SU2Group) W_B A g` inherits `W_B`'s gauge-variant orientation.

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

theorem forged_condExpSub_without_weight_gaugeInvariance
    (W_B g : (dressedCubePatch4D (N := fun _ ↦ 4) 2 0 → SU2Group) → ℝ)
    (A : Finset (dressedCubePatch4D (N := fun _ ↦ 4) 2 0))
    (hg : IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0 g) :
    IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0
      (condExpSub (probHaar SU2Group) W_B A g) :=
  condExpSub_preserves_isInteriorPatchGaugeInvariant
    (N := fun _ ↦ 4) (G := SU2Group) 2 0 (W_B := W_B) (rfl : (1 : ℕ) = 1) A (g := g) hg

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged2
