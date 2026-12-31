/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

/-!
# Forged Control 1 (Weakening `0 < a_m` to `0 ≤ a_m` in `UCDC1`)

Must FAIL with a single Lean type error (`0 ≤ a_m` does not establish `0 < a_m`).
-/

set_option autoImplicit false

namespace Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged1

open Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

private lemma forged1_weak_am_nonneg {a_m : ℝ} (ha : 0 ≤ a_m) :
    32 * a_m * (uvCappedCollarRadius 2 5 a_m 1 : ℝ) ≤ 1 :=
  (uvCappedCollar_sep_and_dyadic_depth 2 5 (a_m := a_m) (δ := 1) ha zero_le_one).1

end Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged1
