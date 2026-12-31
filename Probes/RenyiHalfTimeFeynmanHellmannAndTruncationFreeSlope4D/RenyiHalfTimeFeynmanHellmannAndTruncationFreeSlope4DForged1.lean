/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-!
# Forged Control 1: `0 < t i` Bent to `t i ≤ 0` in `RHFD1a`

Countermodel: at `t 0 = -1 / 2` on `Fin 1`, `1 + T = 1 / 2` while `1 + S = 5 / 4`, making
`2 log(1 + T) - log(1 + S) = -2 log 2 - log(5/4) < 0` while `(t 0)² log(1 / (t 0)²) > 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged1

open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

theorem forged_negative_ratio_renyiHalf {t : Fin 1 → ℝ} (ht_bent : ∀ i : Fin 1, t i ≤ 0) :
    (∑ i : Fin 1, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
      2 * (1 + ∑ i : Fin 1, (t i) ^ 2) *
        Real.log ((1 + ∑ i : Fin 1, t i) / (1 + ∑ i : Fin 1, (t i) ^ 2))) ∧
    (2 * (1 + ∑ i : Fin 1, (t i) ^ 2) *
        Real.log ((1 + ∑ i : Fin 1, t i) / (1 + ∑ i : Fin 1, (t i) ^ 2)) ≤
      (1 + ∑ i : Fin 1, (t i) ^ 2) * renyiHalfDefectFn t) :=
  @weighted_log_inv_le_two_log_ratio_and_renyiHalf (Fin 1) inferInstance t ht_bent

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged1
