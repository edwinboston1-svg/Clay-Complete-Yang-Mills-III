/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Negative Control `Forged3` (Overshoot Window Guard) for
`Aperanton.EvenParityJacobianAndFirstCrossingWeld4D`

Weakens `(hwin : c_hi ≤ β_target - β_floor)` to `(hwin_bad : c_lo ≤ β_target - β_floor)` in
`first_crossing_from_top_into_window` (allowing step overshoot past `[β_floor, β_target]`). Must
fail with `LEAN_RC=1` (`errors=1`, `warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged3

open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

theorem forged3_overshoot_window_guard
    (P : ℕ → ℝ → Prop)
    (β_floor β_target β_bare c_lo c_hi : ℝ)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    (hwin_bad : c_lo ≤ β_target - β_floor)
    (hhot : β_target < β_bare)
    (hbase : P 0 β_bare)
    (hstep : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi) :
    (∃ m : ℕ, m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      ∃ β_m : ℝ, P m β_m ∧ β_floor ≤ β_m ∧ β_m ≤ β_target) ∧
    (∀ {β_f β_t c_h : ℝ}, 0 < c_h → β_t - β_f < c_h →
      ∃ (Q : ℕ → ℝ → Prop) (β₀ : ℝ),
        β_t < β₀ ∧ Q 0 β₀ ∧
        (∀ k β, Q k β → β_t < β → ∃ β', Q (k + 1) β' ∧ c_h ≤ β - β' ∧ β - β' ≤ c_h) ∧
        ¬ ∃ m β_m, Q m β_m ∧ β_f ≤ β_m ∧ β_m ≤ β_t) :=
  first_crossing_from_top_into_window P
    (β_floor := β_floor) (β_target := β_target) (β_bare := β_bare)
    (c_lo := c_lo) (c_hi := c_hi)
    hc_lo hcle hwin_bad hhot hbase hstep

end Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged3
