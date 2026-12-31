/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

/-!
# Forged Control 4 for `CovariantKatoDiamagneticAndGaugeInvFriedrichs4D`

Weakens `∑_{j ≤ k} η j ≤ 1 / 2` to `∑_{j ≤ k} η j ≤ 1` in `weierstrass_dyadic_gap_lower_bound`.
Countermodel: `Γ₀ = 1`, `η 0 = 1`, `η (k + 1) = 0`, `Γ 0 = 1`, `Γ (k + 1) = 0`, where
`(1 - η 0) * Γ 0 = 0 ≤ Γ 1` and `∑ η = 1 ≤ 1`, yet `Γ 1 = 0 < 1 / 2`.

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged4

open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

theorem forged_weierstrass_sum_one
    (Γ η : ℕ → ℝ) (Γ₀ : ℝ) (hΓ₀ : 0 < Γ₀) (hbase : Γ₀ ≤ Γ 0)
    (hη_nn : ∀ k : ℕ, 0 ≤ η k)
    (hη_sum_weak : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), η j) ≤ 1)
    (hstep : ∀ k : ℕ, (1 - η k) * Γ k ≤ Γ (k + 1)) (k : ℕ) :
    (1 / 2 : ℝ) * Γ₀ ≤ Γ k :=
  weierstrass_dyadic_gap_lower_bound
    (Γ := Γ) (η := η) (Γ₀ := Γ₀) hΓ₀ hbase hη_nn hη_sum_weak hstep k

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged4
