/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

set_option autoImplicit false

namespace Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D

open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

/-- Forged probe 2 (`WJMC2` control): weakens `2 ≤ L` to `1 ≤ L` in
    `higherPower_linearMGF_exponent_unbounded`. Must fail with 1 error and `0 ?m`. -/
theorem forged2_weakens_L_ge_2_to_ge_1
    {L : ℕ} (hL_weak : 1 ≤ L) {lam c₀ : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀) (M : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧
      M < lam * (c₀ * (R : ℝ)) ^ (2 * L) - (c₀ * (R : ℝ)) ^ 2 / 2 :=
  higherPower_linearMGF_exponent_unbounded (L := L) hL_weak (lam := lam) (c₀ := c₀) hlam hc₀ M

end Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D
