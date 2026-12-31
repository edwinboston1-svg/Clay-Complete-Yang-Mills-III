/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

set_option autoImplicit false

namespace Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged4

open scoped BigOperators
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

/-- Forged4: weakens `1 ≤ k` to `0 ≤ k` (`hk_bad`) in `real_prod_abs_le_avg_pow` (false at `k = 0`
    where `1 / 0 = 0` on RHS while LHS `|∏_{Fin 0} y| = 1`!). Must fail with `LEAN_RC=1` and `0`
    `?m`. -/
theorem forged_amgm_k_ge_zero {k : ℕ} (hk_bad : 0 ≤ k) (y : Fin k → ℝ) :
    |∏ i : Fin k, y i| ≤ (1 / (k : ℝ)) * ∑ i : Fin k, |y i| ^ k :=
  (real_prod_abs_le_avg_pow (k := k) hk_bad y).2

end Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged4
