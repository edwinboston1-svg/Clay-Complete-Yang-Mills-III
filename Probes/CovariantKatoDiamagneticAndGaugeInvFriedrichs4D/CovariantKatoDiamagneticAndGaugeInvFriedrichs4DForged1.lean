/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

/-!
# Forged Control 1 for `CovariantKatoDiamagneticAndGaugeInvFriedrichs4D`

Bends the isometric contraction hypothesis `‖U_f x μ v‖ ≤ ‖v‖` in
`kato_covGreenTrunc_norm_le_scalarGreenTrunc` to `‖U_f x μ v‖ ≤ 2 * ‖v‖`.
Countermodel: `E = ℝ`, `U_f x μ = (2 : ℝ) • LinearMap.id`, `U_b x μ = (2 : ℝ) • LinearMap.id`,
`K = 2`, `Φ ≡ 1`, where `covGreenTrunc = (1 / 8) * (1 + 2) = 3 / 8 > 2 / 8 = scalarGreenTrunc`.

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged1

open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

theorem forged_kato_relaxed_operator_norm
    (U_f U_b : (Fin 4 → ℤ) → Fin 4 → (ℝ →ₗ[ℝ] ℝ))
    (hUf_weak : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : ℝ), ‖U_f x μ v‖ ≤ 2 * ‖v‖)
    (hUb : ∀ (x : Fin 4 → ℤ) (μ : Fin 4) (v : ℝ), ‖U_b x μ v‖ ≤ ‖v‖)
    (K : ℕ) (Φ : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) :
    ‖covGreenTrunc U_f U_b K Φ x‖ ≤ scalarGreenTrunc K (fun y ↦ ‖Φ y‖) x :=
  kato_covGreenTrunc_norm_le_scalarGreenTrunc
    (E := ℝ) (U_f := U_f) (U_b := U_b) hUf_weak hUb K Φ x

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged1
