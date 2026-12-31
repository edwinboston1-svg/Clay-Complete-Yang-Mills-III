/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

set_option autoImplicit false

namespace Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D

open Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

/-- Forged probe 2 (`DL2I1` control): weakens `k ≤ K_R` to `k ≤ K_R + 1` in
    `dyadicL2_polymer_instanton_contraction_le`. Must fail with 1 error and `0 ?m`. -/
theorem forged2_weakens_k_le_KR
    {K_R : ℕ} {c₁ c₂ c_inst β_min : ℝ}
    (I : DyadicL2CurvedRGInvariant4D K_R c₁ c₂ c_inst β_min)
    {k : ℕ} (hk_weak : k ≤ K_R + 1) :
    I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
      2 * I.C_kp * Real.exp (-(c_inst * β_min)) * (1 - (1 / 2 : ℝ) ^ k) ∧
    I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
      2 * I.C_kp * Real.exp (-(c_inst * β_min)) :=
  dyadicL2_polymer_instanton_contraction_le (K_R := K_R) (c₁ := c₁) (c₂ := c₂)
    (c_inst := c_inst) (β_min := β_min) I k hk_weak

end Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D
