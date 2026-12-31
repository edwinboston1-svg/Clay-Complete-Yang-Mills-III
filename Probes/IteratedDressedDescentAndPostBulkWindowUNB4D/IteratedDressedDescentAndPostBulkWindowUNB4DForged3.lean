/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

/-!
# Control 3 of `IteratedDressedDescentAndPostBulkWindowUNB4D`

Drops `500 * C_step * (1 + 1 / Δ) ≤ β_IR` to `0 ≤ β_IR` in
`af_linear_descent_invSq_sum_le_and_u1_5d_foils` (allowing `C_step / β_IR ^ 2 > 1 / 500`).
-/

set_option autoImplicit false

namespace Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged3

open scoped BigOperators
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

theorem forged3 {C_step β_IR : ℝ} (hC : 0 ≤ C_step) (hβ1 : 1 ≤ β_IR) (h_bad : 0 ≤ β_IR) :
    ∑ j ∈ Finset.range 1, C_step / ((fun _ : ℕ ↦ β_IR) j) ^ 2 ≤ 1 / 500 :=
  (af_linear_descent_invSq_sum_le_and_u1_5d_foils.1 zero_lt_one
    (lt_of_lt_of_le zero_lt_one hβ1) hC 1 (fun _ ↦ β_IR)
    (fun _ _ ↦ le_rfl) (fun j hj ↦ False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hj)))).2
    hβ1 h_bad

end Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged3
