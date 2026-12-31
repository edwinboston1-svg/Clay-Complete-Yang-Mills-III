/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

/-!
# Control 4 of `IteratedDressedDescentAndPostBulkWindowUNB4D`

Weakens `(3 / 2) * c_5d < β₀` to `0 < β₀` in `af_linear_descent_invSq_sum_le_and_u1_5d_foils`
(below the 5D UV fixed point `(3 / 2) * c_5d`, `fiveDimClassicalIterCoupling` decreases).
-/

set_option autoImplicit false

namespace Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged4

open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

theorem forged4 {c_5d β₀ : ℝ} (h_bad : 0 < β₀) :
    StrictMono (fiveDimClassicalIterCoupling c_5d β₀) :=
  (af_linear_descent_invSq_sum_le_and_u1_5d_foils.2.2 (c_5d := c_5d) (β₀ := β₀) h_bad).2.1

end Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged4
