/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

/-!
# Forged Control 3 (Weakening `0 < r_UV` to `0 ≤ r_UV` in `UCDC4`)

Must FAIL with a single Lean type error (`0 ≤ r_UV` does not establish `0 < r_UV`).
-/

set_option autoImplicit false

namespace Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged3

open Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

private lemma forged3_weak_rUV_nonneg {r_UV : ℝ} (hr : 0 ≤ r_UV) :
    (min (1 : ℝ) r_UV)⁻¹ ^ (4 * 1) ≤
      (max 1 r_UV⁻¹) ^ (4 * 1) * (1 + (1 : ℝ) ^ (-(4 * (1 : ℤ) + 3))) :=
  min_uv_cap_inv_pow_le_shell_target (r_UV := r_UV) (δ := 1) hr one_pos 1

end Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged3
