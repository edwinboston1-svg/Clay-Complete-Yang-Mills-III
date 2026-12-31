/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-!
# Forged Control 3 for `Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D`

Bends `gks_first_walshNonneg_exp` (`MFCI4c`) by omitting `hH : IsWalshNonneg H`.
Countermodel: on `E = Unit`, take `H σ = -walshChar (fun _ ↦ 1) σ`; then at `B = fun _ ↦ 1`,
`∑ σ, walshChar B σ * exp (H σ) = exp (-1) - exp 1 < 0`, refuting `IsWalshNonneg (exp ∘ H)`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged3

open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

noncomputable section

theorem forged_gks_first_without_walshNonneg {E : Type*} [Fintype E] [DecidableEq E]
    (H : (E → ZMod 2) → ℝ) :
    IsWalshNonneg (fun σ ↦ Real.exp (H σ)) :=
  @gks_first_walshNonneg_exp E inferInstance inferInstance H

end

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged3
