/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# `L = 2` Dyadic Multiscale Polymer-Instanton Invariant, 4D Sphere-Packing `(1 + log n)^(L i) ≤
C_i * (n!)^2` Hafnian Absorption, and `S^3` Geodesic-Monotonicity Cone Exclusion of `#9 BC*`
(`DL2I1`–`DL2I3`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 125 (`DL2I1`–`DL2I3`):

1. **`DL2I1` (`DyadicL2CurvedRGInvariant4D`, `dyadicL2_polymer_instanton_contraction_le`):**
   Formalizes the `L = 2` multiscale step invariant across `0 ≤ k ≤ K_R` (`R_m / 2^{K_R} ∈ [3, 6)`
   strictly below the `R = 6` lattice Nielsen–Olesen threshold), proving by induction on `k` that
   `φ(k + 1) ≤ φ(k) / 2 + C_kp * exp(-(c_inst * β(k)))` with `β_min ≤ β(k)` implies
   `φ(k) ≤ φ(0) / 2 ^ k + 2 * C_kp * exp(-(c_inst * β_min))` uniformly for all `k ≤ K_R`.
2. **`DL2I2` (`dl2i_self_pow_le_factorial_sq`, `prod_one_add_log_pow_le_factorial_sq`):**
   Exact zero-Stirling formalization of the 4D sphere-packing Hafnian–Permanent `(n!)^2` absorption
   (`Suite 98 KAT 98.1` / `egm-design §1B`): proves `(n : ℕ) ^ n ≤ (Nat.factorial n) ^ 2` for all
   `n : ℕ` via Gauss reversal `(k + 1) * (n - k) ≥ n`, and deduces for all `1 ≤ n` and arbitrary
   channel half-degrees `L : Fin n → ℕ` (`fullChanDim4D = 4 * L i`, including `L i ≥ 3`) that
   `∏ i : Fin n, (1 + Real.log n) ^ (L i) ≤ (∏ i, Real.exp 1 * (L i) ^ (L i)) * (n!) ^ 2`.
3. **`DL2I3` (`InS3MonotoneCone`, `s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3`):**
   Formalizes `KMON1` (`Suite 95 KAT 95.3b` & `Suite 98 KAT 98.3`): proves pure Wilson (`0 < β_F`,
   `β_A = 0`) and negative-adjoint `K_line` (`-(3 / 8) * β_F < β_A ≤ 0`) lie strictly inside the
   `S^3` geodesic-monotonicity cone `0 < β_F - (8 / 3) * |β_A|`, whereas both `#9 BC* (1.48, +0.90)`
   and pure-adjoint `SO(3)` (`β_F = 0`) are strictly refused (`Restore(π) ≤ 0`).

## Candor (`Law 51`, `Reading Log §§62.66–62.72`)
`W = 0` on geometric-series contraction, Gauss factorial pairing, and elementary inequalities.
Constructing a concrete `DyadicL2CurvedRGInvariant4D` from the full nonlinear 4D `SU(N)`
`linkHaar4D` Wilson measure remains open. `(UNB)` is not proved. `52.8(2)` and `52.8(3)` (`52.5`)
are not proved. `CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional continuum Yang–Mills mass
gap is not proved. Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*`.
-/

set_option autoImplicit false

namespace Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

open Finset

noncomputable section

/-! ## Section 1 (`DL2I1`): `L = 2` Dyadic Multiscale Polymer & Instanton Step Invariant -/

/-- Minimal 4-field `L = 2` dyadic multiscale invariant across `0 ≤ k ≤ K_R` (`R_m / 2^{K_R} < 6`,
    avoiding the `R = 6` single-step Nielsen–Olesen tachyonic mode while suppressing topological
    instanton lumps via `c_inst * β_run k`). -/
structure DyadicL2CurvedRGInvariant4D (K_R : ℕ) (c₁ c₂ c_inst β_min : ℝ) : Type where
  β_run : ℕ → ℝ
  w_aniso : ℕ → ℝ
  φ_kp : ℕ → ℝ
  C₃ : ℝ
  C_w : ℝ
  C_6 : ℝ
  C_kp : ℝ
  hc_inst : 0 ≤ c_inst
  hC_kp : 0 ≤ C_kp
  hβ_floor : ∀ k ≤ K_R, β_min ≤ β_run k
  hBeta_step : ∀ k < K_R,
    |β_run (k + 1) - (β_run k - c₁ * Real.log 2 - c₂ * Real.log 2 / β_run k)| ≤
      C₃ / (β_run k) ^ 2
  hWeyl_step : ∀ k < K_R,
    |w_aniso (k + 1)| ≤
      (1 - (7 / 11 : ℝ) * c₁ * Real.log 2 / β_run k) * |w_aniso k| +
        C_w / (β_run k) ^ 2 + C_6 * ((1 / 4 : ℝ) ^ k)
  hPolymer_inst : ∀ k < K_R,
    φ_kp (k + 1) ≤ φ_kp k / 2 + C_kp * Real.exp (-(c_inst * β_run k))

/-- **`DL2I1` (`dyadicL2_polymer_instanton_contraction_le`):**
    Exact inductive bound for any `I : DyadicL2CurvedRGInvariant4D`: for every `k ≤ K_R`,
    `I.φ_kp k ≤ I.φ_kp 0 / 2 ^ k + 2 * I.C_kp * exp(-(c_inst * β_min)) * (1 - (1 / 2) ^ k)`
    and hence `I.φ_kp k ≤ I.φ_kp 0 / 2 ^ k + 2 * I.C_kp * exp(-(c_inst * β_min))`. -/
theorem dyadicL2_polymer_instanton_contraction_le
    {K_R : ℕ} {c₁ c₂ c_inst β_min : ℝ}
    (I : DyadicL2CurvedRGInvariant4D K_R c₁ c₂ c_inst β_min) :
    ∀ k ≤ K_R,
      I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
        2 * I.C_kp * Real.exp (-(c_inst * β_min)) * (1 - (1 / 2 : ℝ) ^ k) ∧
      I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
        2 * I.C_kp * Real.exp (-(c_inst * β_min)) := by
  set E_min : ℝ := I.C_kp * Real.exp (-(c_inst * β_min))
  have hE_nn : 0 ≤ E_min := mul_nonneg I.hC_kp (Real.exp_pos _).le
  intro k hk_le
  have hmain : I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k + 2 * E_min * (1 - (1 / 2 : ℝ) ^ k) := by
    induction k with
    | zero =>
        simp only [pow_zero, div_one, sub_self, mul_zero, add_zero, le_rfl]
    | succ m ih =>
        have hm_lt : m < K_R := Nat.lt_of_succ_le hk_le
        have hm_le : m ≤ K_R := hm_lt.le
        have hih := ih hm_le
        have hstep := I.hPolymer_inst m hm_lt
        have hβ := I.hβ_floor m hm_le
        have hexp_le : Real.exp (-(c_inst * I.β_run m)) ≤ Real.exp (-(c_inst * β_min)) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hβ I.hc_inst
          linarith
        have hterm_le : I.C_kp * Real.exp (-(c_inst * I.β_run m)) ≤ E_min :=
          mul_le_mul_of_nonneg_left hexp_le I.hC_kp
        have hdiv_pow : (I.φ_kp 0 / (2 : ℝ) ^ m) / 2 = I.φ_kp 0 / (2 : ℝ) ^ (m + 1) := by
          rw [div_div, pow_succ]
        have hgeom : (2 * E_min * (1 - (1 / 2 : ℝ) ^ m)) / 2 + E_min =
            2 * E_min * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [pow_succ]
          ring
        linarith
  have hmain' : I.φ_kp k ≤ I.φ_kp 0 / (2 : ℝ) ^ k +
      2 * I.C_kp * Real.exp (-(c_inst * β_min)) * (1 - (1 / 2 : ℝ) ^ k) := by
    dsimp only [E_min] at hmain
    linarith
  refine ⟨hmain', hmain'.trans ?_⟩
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  dsimp only [E_min] at hE_nn
  nlinarith

/-! ## Section 2 (`DL2I2`): Exact Gauss Pairing `n ^ n ≤ (n!)^2` & 4D Hafnian `(n!)^2` Absorption -/

private lemma factor_pair_ge (n k : ℕ) (hk : k < n) :
    n ≤ (k + 1) * (n - k) := by
  set m : ℕ := n - 1 - k
  have hnk : n - k = m + 1 := by omega
  have hkm : k + 1 + m = n := by omega
  have hmul : (k + 1) * (m + 1) = k * m + (k + 1 + m) := by ring
  rw [hnk, hmul, hkm]
  exact Nat.le_add_left n (k * m)

private lemma prod_range_rev_factorial :
    ∀ n : ℕ, (∏ k ∈ Finset.range n, (n - k)) = Nat.factorial n
  | 0 => rfl
  | n + 1 => by
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero]
      have hcongr : (∏ k ∈ Finset.range n, (n + 1 - (k + 1))) =
          ∏ k ∈ Finset.range n, (n - k) :=
        Finset.prod_congr rfl fun k _ ↦ by omega
      rw [hcongr, prod_range_rev_factorial n, Nat.factorial_succ, mul_comm]

/-- Exact zero-Stirling combinatorial inequality `n ^ n ≤ (n!) ^ 2` for all `n : ℕ`. -/
theorem dl2i_self_pow_le_factorial_sq (n : ℕ) :
    n ^ n ≤ (Nat.factorial n) ^ 2 := by
  have h1 : (∏ k ∈ Finset.range n, (k + 1)) = Nat.factorial n :=
    Finset.prod_range_add_one_eq_factorial n
  have h2 : (∏ k ∈ Finset.range n, (n - k)) = Nat.factorial n := prod_range_rev_factorial n
  calc n ^ n
      = ∏ _k ∈ Finset.range n, n := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range n, ((k + 1) * (n - k)) :=
        Finset.prod_le_prod fun k hk ↦ factor_pair_ge n k (Finset.mem_range.mp hk)
    _ = (∏ k ∈ Finset.range n, (k + 1)) * (∏ k ∈ Finset.range n, (n - k)) :=
        Finset.prod_mul_distrib
    _ = (Nat.factorial n) ^ 2 := by rw [h1, h2, sq]

private lemma pow_le_self_pow_mul_exp_local {u : ℝ} (hu : 0 ≤ u) (L : ℕ) :
    u ^ L ≤ (L : ℝ) ^ L * Real.exp u := by
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · simp only [pow_zero, one_mul, Real.one_le_exp hu]
  · have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hdiv_nn : 0 ≤ u / (L : ℝ) := div_nonneg hu hL_real.le
    have hstep : u / (L : ℝ) ≤ Real.exp (u / (L : ℝ)) := by
      have h1 := Real.add_one_le_exp (u / (L : ℝ))
      linarith
    have hpow : (u / (L : ℝ)) ^ L ≤ (Real.exp (u / (L : ℝ))) ^ L :=
      pow_le_pow_left₀ hdiv_nn hstep L
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ u hL_real.ne'] at hpow
    have hLL_pos : (0 : ℝ) < (L : ℝ) ^ L := pow_pos hL_real L
    exact (div_le_iff₀ hLL_pos).mp hpow |>.trans_eq (mul_comm _ _)

/-- **`DL2I2` (`prod_one_add_log_pow_le_factorial_sq`):**
    Formalization of the 4D sphere-packing Hafnian–Permanent `(n!)^2` absorption (`egm-design §1B`
    & `Suite 98 KAT 98.1`): for every `n ≥ 1` and any tuple of half-degrees `L : Fin n → ℕ`
    (including arbitrarily high-dimension composite operators `L i ≥ 3`),
    `∏ i, (1 + log n) ^ (L i) ≤ (∏ i, exp 1 * (L i) ^ (L i)) * (n!) ^ 2`. -/
theorem prod_one_add_log_pow_le_factorial_sq
    {n : ℕ} (hn : 1 ≤ n) (L : Fin n → ℕ) :
    (∏ i : Fin n, (1 + Real.log (n : ℝ)) ^ (L i)) ≤
      (∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i))) * (Nat.factorial n : ℝ) ^ 2 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_real
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_real
  have hu_nn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hexp_eq : Real.exp (1 + Real.log (n : ℝ)) = Real.exp 1 * (n : ℝ) := by
    rw [Real.exp_add, Real.exp_log hn_pos]
  have hfactor : ∀ i : Fin n,
      (1 + Real.log (n : ℝ)) ^ (L i) ≤ (Real.exp 1 * (L i : ℝ) ^ (L i)) * (n : ℝ) := fun i ↦ by
    have h1 := pow_le_self_pow_mul_exp_local hu_nn (L i)
    rw [hexp_eq] at h1
    linarith
  have hprod1 : (∏ i : Fin n, (1 + Real.log (n : ℝ)) ^ (L i)) ≤
      ∏ i : Fin n, ((Real.exp 1 * (L i : ℝ) ^ (L i)) * (n : ℝ)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg hu_nn (L i)) (fun i _ ↦ hfactor i)
  have hprod_eq : (∏ i : Fin n, ((Real.exp 1 * (L i : ℝ) ^ (L i)) * (n : ℝ))) =
      (∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i))) * (n : ℝ) ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn_le : (n : ℝ) ^ n ≤ (Nat.factorial n : ℝ) ^ 2 := by
    exact_mod_cast dl2i_self_pow_le_factorial_sq n
  have hpre_nn : 0 ≤ ∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i)) :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos 1).le (pow_nonneg (Nat.cast_nonneg _) _)
  calc (∏ i : Fin n, (1 + Real.log (n : ℝ)) ^ (L i))
      ≤ (∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i))) * (n : ℝ) ^ n := by
        rwa [hprod_eq] at hprod1
    _ ≤ (∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i))) * (Nat.factorial n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hnn_le hpre_nn

/-! ## Section 3 (`DL2I3`): `S^3` Geodesic-Monotonicity Cone Exclusion of `#9 BC*` & `SO(3)` -/

/-- `KMON1` `S^3` geodesic-monotonicity cone on fundamental-adjoint `(β_F, β_A)` couplings:
    ensures strict positive restoring slope `-d(log w)/dθ / sin θ = β_F + (8/3) β_A cos θ > 0`
    across all `θ ∈ (0, π)` (including antipodal `g = -I` where `cos π = -1`). -/
def InS3MonotoneCone (β_F β_A : ℝ) : Prop :=
  0 < β_F - (8 / 3 : ℝ) * |β_A|

/-- **`DL2I3` (`s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3`):**
    Two-sided separation:
    1. Pure Wilson (`0 < β_F, β_A = 0`) and negative-adjoint `K_line` (`-(3 / 8) * β_F < β_A ≤ 0`)
       lie strictly inside `InS3MonotoneCone`;
    2. Bhanot–Creutz critical endpoint `#9 BC* (1.48, +0.90)` and pure-adjoint `SO(3)` (`β_F = 0`)
       are strictly refused. -/
theorem s3MonotoneCone_separates_wilson_kline_from_bcStar_and_so3 :
    (∀ β_F : ℝ, 0 < β_F → InS3MonotoneCone β_F 0) ∧
    (∀ β_F β_A : ℝ, 0 < β_F → β_A ≤ 0 → -(3 / 8 : ℝ) * β_F < β_A →
      InS3MonotoneCone β_F β_A) ∧
    ¬ InS3MonotoneCone (148 / 100 : ℝ) (90 / 100 : ℝ) ∧
    (∀ β_A : ℝ, ¬ InS3MonotoneCone 0 β_A) := by
  refine ⟨fun β_F hβ ↦ ?_, fun β_F β_A _hF hle hgt ↦ ?_, ?_, fun β_A h0 ↦ ?_⟩
  · unfold InS3MonotoneCone
    simp only [abs_zero, mul_zero, sub_zero]
    exact hβ
  · unfold InS3MonotoneCone
    rw [abs_of_nonpos hle]
    linarith
  · unfold InS3MonotoneCone
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 90 / 100)]
    norm_num
  · unfold InS3MonotoneCone at h0
    have hnn : 0 ≤ |β_A| := abs_nonneg β_A
    linarith

end

end Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D
