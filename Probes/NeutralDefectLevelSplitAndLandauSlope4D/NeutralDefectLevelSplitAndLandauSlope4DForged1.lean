/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

/-!
# Forged Control 1: `swapDefect4D ≤ log 2` Dropped in `neutralDefect_le_swapDefect4D_of_le_log_two`

Countermodel: when `A ≫ log 2` with `F_half = 3` and `e^{-A} = 1 / 10` (`F_full = 0`),
`e^{-D_0} = (1 / 10) * 16 > 1 / 10` flips sign when `F_full` saturates `e^{D_0} F_half^2`, breaking
`2 e^{-A} - (1 - e^{-A}) F_half ≥ 0` (`2 / 10 - (9 / 10) * 3 = -5 / 2 < 0`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

example {A : Type} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep SU2Group d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → SU2Group} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center SU2Group)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hbar_bad : 0 ≤ swapDefect4D SU2Group (charPlaq SU2Group R) β L) :
    neutralDefect SU2Group (charPlaq SU2Group R) β L τ ≤
      swapDefect4D SU2Group (charPlaq SU2Group R) β L :=
  neutralDefect_le_swapDefect4D_of_le_log_two SU2Group R hβ L hτ0 hτc hρ hη hmul hbar_bad
