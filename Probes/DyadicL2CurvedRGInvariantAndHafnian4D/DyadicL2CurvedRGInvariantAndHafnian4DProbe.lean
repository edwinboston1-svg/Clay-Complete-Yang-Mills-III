/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

set_option autoImplicit false

namespace Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

/-- Positive probe 1 (`DL2I1` dyadic multiscale polymer-instanton contraction). -/
theorem probe_dl2i1_dyadicL2_contraction
    {K_R : ℕ} {c₁ c₂ c_inst β_min : ℝ}
    (I : DyadicL2CurvedRGInvariant4D K_R c₁ c₂ c_inst β_min)
    {k : ℕ} (hk : k ≤ K_R) :
    I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
      2 * I.C_kp * Real.exp (-(c_inst * β_min)) * (1 - (1 / 2 : ℝ) ^ k) ∧
    I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
      2 * I.C_kp * Real.exp (-(c_inst * β_min)) :=
  dyadicL2_polymer_instanton_contraction_le I k hk

/-- Positive probe 2 (`DL2I2` Gauss pairing `n ^ n ≤ (n!)^2` and 4D Hafnian absorption lifted to
    `linkHaar4D SU2Group (cube4 2)`). -/
theorem probe_dl2i2_hafnian_on_linkHaar4D_su2
    {n : ℕ} (hn : 1 ≤ n) (L : Fin n → ℕ) :
    n ^ n ≤ (Nat.factorial n) ^ 2 ∧
    (∫ _U : Link4D (cube4 2) → SU2Group,
        (∏ i : Fin n, (1 + Real.log (n : ℝ)) ^ (L i))
        ∂linkHaar4D SU2Group (cube4 2)) ≤
      (∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i))) *
        (Nat.factorial n : ℝ) ^ 2 := by
  refine ⟨dl2i_self_pow_le_factorial_sq n, ?_⟩
  simp only [integral_const, probReal_univ, one_smul]
  exact prod_one_add_log_pow_le_factorial_sq hn L

/-- Positive probe 3 (`DL2I3` two-sided `InS3MonotoneCone` separation of Wilson & `K_line` from
    `#9 BC*` and pure-adjoint `SO(3)`). -/
theorem probe_dl2i3_s3_monotone_cone :
    InS3MonotoneCone (2 : ℝ) 0 ∧
    InS3MonotoneCone (2 : ℝ) (-(1 / 2 : ℝ)) ∧
    ¬ InS3MonotoneCone (148 / 100 : ℝ) (90 / 100 : ℝ) ∧
    ¬ InS3MonotoneCone (0 : ℝ) 1 := by
  have h := s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3
  exact ⟨h.1 2 (by norm_num),
    h.2.1 2 (-(1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num),
    h.2.2.1,
    h.2.2.2 1⟩

end Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D
