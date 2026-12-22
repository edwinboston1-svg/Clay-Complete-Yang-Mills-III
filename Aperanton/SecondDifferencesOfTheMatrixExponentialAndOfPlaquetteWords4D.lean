/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LieExpHaarJacobian4D
import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

/-!
# Second differences of the matrix exponential and of plaquette words

Namespace `Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D`.

## What it binds

The Frobenius norm `frobNorm` of the library with its series tools (`matrix_exp_hasSum`,
`hasSum_matrix_and_frobNorm_le`, `real_exp_hasSum`), the bound of the trace of a product by the
two Frobenius norms (`abs_re_trace_mul_le_frobNorm`, root 1016) and the first difference of the
matrix exponential (`frobNorm_exp_sub_exp_le`).

## What it proves

1. `even_odd_pow_nonneg`, `frobNorm_pow_mul_le`, `frobNorm_even_odd_pow_le`: for matrices `A`,
   `V` with `frobNorm A <= a` and `frobNorm V <= v`, the even part past the order zero
   `(A + V)^n + (A - V)^n - 2 A^n` and the odd part `(A + V)^n - (A - V)^n` of the powers are
   at most the same parts of the powers of the numbers `a + v` and `a - v`.
2. `frobNorm_exp_second_diff_le`, `frobNorm_exp_second_diff_le_sq`: THE SECOND DIFFERENCE OF
   THE EXPONENTIAL. `frobNorm (exp (A + V) + exp (A - V) - 2 exp A)` is at most
   `exp (a + v) + exp (a - v) - 2 exp a`, with `a`, `v` the norms of `A`, `V` and no condition
   on `A` and `V`; for `v <= 1` it is at most `2 exp a v ^ 2`.
3. `UTriple P Z M e f`: three unitary matrices with `frobNorm (P - Z) <= e`,
   `frobNorm (M - Z) <= e` and `frobNorm (P + M - 2 Z) <= f`. The rules `utriple_const`,
   `utriple_mono`, `utriple_symm`, `utriple_of_pair`, `utriple_const_mul`, `utriple_mul` (the
   product of two triples is a triple with `e + e'` and `f + f' + 2 e e'`),
   `utriple_conjTranspose` and `utriple_exp` (the triple `exp (A + V)`, `exp A`, `exp (A - V)`
   with `2 v` and `3 v ^ 2`, for `2 a + v <= 1/2`).
4. `utriple_abs_re_trace_first_le`, `utriple_abs_re_trace_second_le`,
   `abs_re_trace_sandwich_first_le`, `abs_re_trace_sandwich_second_le`: against every matrix
   `C` the first and the second difference of `Re tr (C T)` along a triple are at most
   `frobNorm C` times `e` and times `f`; the same for `Re tr (L C R)` with a triple on each
   side of `C`.
5. `plaqWord`, `utriple_plaqWord`, `abs_re_trace_plaqWord_second_le`, `wordSecond_exp_le`: the
   plaquette word `a_1 a_2 a_3^* a_4^*` of four triples is a triple with `e_1 + e_2 + e_3 + e_4`
   and `f_1 + f_2 + f_3 + f_4 + 2 (sum over the six pairs of e_i e_j)`; the second difference
   of `Re tr (C word)`; for four triples of exponentials the second bound is at most
   `15 (v_1^2 + v_2^2 + v_3^2 + v_4^2)`.
6. `plaqWord_sub_eq`, `abs_re_trace_plaqWord_sub_first_le`,
   `abs_re_trace_plaqWord_sub_second_le`: THE CHANGE OF A PLAQUETTE WORD UNDER A CHANGE OF ITS
   CONSTANT LEFT FACTORS. For matrices `W_i`, `W_i'` (six of the eight unitary) and four
   triples, the first and the second difference along the triples of
   `Re tr word (W' X) - Re tr word (W X)` are at most the sum of the four
   `frobNorm (W_i' - W_i)` times `e_1 + e_2 + e_3 + e_4` and times
   `f_1 + f_2 + f_3 + f_4 + 2 (sum of e_i e_j)`: of the first order in the change of the
   constants and of the first and of the second order along the triples.

## The field it works towards

The chart field of the block step has the link matrices `W_e exp (X_e)`, with `W_e` the
background and `X_e` linear in the chart coordinates. Statement 5 with the triples of
statement 3 bounds the second differences of a plaquette term of the chart potential in the
chart coordinates by a form of the second degree; statement 6 bounds the second differences of
the change of a plaquette term under a move of the background by the size of the move times
such a form. These are the hypotheses `SecondDiffLe` of root 2022 for the chart potential and
for the difference of the chart potentials at two backgrounds. It works towards the dial share
errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the
rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Complex square matrices of every size; no group and no lattice enters.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D

open scoped Nat Matrix
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

noncomputable section

/-! ## Section 1. The even and the odd part of the powers of `A + V` and `A - V` -/

/-- The even part past the order zero and the odd part of the powers of `a + v` and `a - v`
    are not negative. -/
theorem even_odd_pow_nonneg {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ (a + v) ^ n + (a - v) ^ n - 2 * a ^ n ∧ 0 ≤ (a + v) ^ n - (a - v) ^ n := by
  induction n with
  | zero => constructor <;> norm_num
  | succ n ih =>
    obtain ⟨hs, hd⟩ := ih
    have e1 : (a + v) ^ (n + 1) + (a - v) ^ (n + 1) - 2 * a ^ (n + 1) =
        ((a + v) ^ n + (a - v) ^ n - 2 * a ^ n) * a + ((a + v) ^ n - (a - v) ^ n) * v := by
      ring
    have e2 : (a + v) ^ (n + 1) - (a - v) ^ (n + 1) =
        ((a + v) ^ n - (a - v) ^ n) * a + ((a + v) ^ n + (a - v) ^ n - 2 * a ^ n) * v +
          2 * a ^ n * v := by
      ring
    rw [e1, e2]
    exact ⟨add_nonneg (mul_nonneg hs ha) (mul_nonneg hd hv),
      add_nonneg (add_nonneg (mul_nonneg hd ha) (mul_nonneg hs hv))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha n)) hv)⟩

/-- A power times a matrix: the norm is at most the power of the norm times the norm. -/
theorem frobNorm_pow_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    frobNorm (A ^ n * B) ≤ frobNorm A ^ n * frobNorm B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : A ^ (n + 1) * B = A * (A ^ n * B) := by
      rw [pow_succ', Matrix.mul_assoc]
    have e2 : frobNorm A ^ (n + 1) * frobNorm B = frobNorm A * (frobNorm A ^ n * frobNorm B) := by
      ring
    rw [e1, e2]
    exact (frobNorm_mul_le A (A ^ n * B)).trans
      (mul_le_mul_of_nonneg_left ih (frobNorm_nonneg A))

/-- **The even and the odd part of the powers.** For `frobNorm A ≤ a` and `frobNorm V ≤ v`
    the even part past the order zero and the odd part of the `n`-th powers of `A + V` and
    `A - V` are at most those of the numbers `a + v` and `a - v`. -/
theorem frobNorm_even_odd_pow_le {d : ℕ} {A V : Matrix (Fin d) (Fin d) ℂ} {a v : ℝ}
    (hA : frobNorm A ≤ a) (hV : frobNorm V ≤ v) (n : ℕ) :
    frobNorm ((A + V) ^ n + (A - V) ^ n - (A ^ n + A ^ n)) ≤
        (a + v) ^ n + (a - v) ^ n - 2 * a ^ n ∧
      frobNorm ((A + V) ^ n - (A - V) ^ n) ≤ (a + v) ^ n - (a - v) ^ n := by
  have ha0 : 0 ≤ a := (frobNorm_nonneg A).trans hA
  have hv0 : 0 ≤ v := (frobNorm_nonneg V).trans hV
  induction n with
  | zero =>
    constructor
    · simp
      norm_num
    · simp
  | succ n ih =>
    obtain ⟨hS, hD⟩ := ih
    obtain ⟨hs0, hd0⟩ := even_odd_pow_nonneg ha0 hv0 n
    have eS : (A + V) ^ (n + 1) + (A - V) ^ (n + 1) - (A ^ (n + 1) + A ^ (n + 1)) =
        ((A + V) ^ n + (A - V) ^ n - (A ^ n + A ^ n)) * A +
          ((A + V) ^ n - (A - V) ^ n) * V := by
      rw [pow_succ, pow_succ, pow_succ]
      noncomm_ring
    have eD : (A + V) ^ (n + 1) - (A - V) ^ (n + 1) =
        ((A + V) ^ n - (A - V) ^ n) * A +
          ((A + V) ^ n + (A - V) ^ n - (A ^ n + A ^ n)) * V + (A ^ n * V + A ^ n * V) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have hAn : frobNorm (A ^ n * V) ≤ a ^ n * v :=
      (frobNorm_pow_mul_le A V n).trans
        (mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg A) hA n) hV (frobNorm_nonneg V)
          (pow_nonneg ha0 n))
    have m1 : frobNorm (((A + V) ^ n + (A - V) ^ n - (A ^ n + A ^ n)) * A) ≤
        ((a + v) ^ n + (a - v) ^ n - 2 * a ^ n) * a :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hS hA (frobNorm_nonneg A) hs0)
    have m2 : frobNorm (((A + V) ^ n - (A - V) ^ n) * V) ≤ ((a + v) ^ n - (a - v) ^ n) * v :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hD hV (frobNorm_nonneg V) hd0)
    have m3 : frobNorm (((A + V) ^ n - (A - V) ^ n) * A) ≤ ((a + v) ^ n - (a - v) ^ n) * a :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hD hA (frobNorm_nonneg A) hd0)
    have m4 : frobNorm (((A + V) ^ n + (A - V) ^ n - (A ^ n + A ^ n)) * V) ≤
        ((a + v) ^ n + (a - v) ^ n - 2 * a ^ n) * v :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hS hV (frobNorm_nonneg V) hs0)
    constructor
    · rw [eS]
      have h := (frobNorm_add_le _ _).trans (add_le_add m1 m2)
      have e : (a + v) ^ (n + 1) + (a - v) ^ (n + 1) - 2 * a ^ (n + 1) =
          ((a + v) ^ n + (a - v) ^ n - 2 * a ^ n) * a + ((a + v) ^ n - (a - v) ^ n) * v := by
        ring
      rw [e]
      exact h
    · rw [eD]
      have h5 := (frobNorm_add_le (A ^ n * V) (A ^ n * V)).trans (add_le_add hAn hAn)
      have h := (frobNorm_add_le _ _).trans
        (add_le_add ((frobNorm_add_le _ _).trans (add_le_add m3 m4)) h5)
      have e : (a + v) ^ (n + 1) - (a - v) ^ (n + 1) =
          ((a + v) ^ n - (a - v) ^ n) * a + ((a + v) ^ n + (a - v) ^ n - 2 * a ^ n) * v +
            (a ^ n * v + a ^ n * v) := by
        ring
      rw [e]
      exact h

/-! ## Section 2. The second difference of the exponential -/

/-- **The second difference of the matrix exponential.** With no condition on the two
    matrices: the norm of `exp (A + V) + exp (A - V) - 2 exp A` is at most the same second
    difference of the real exponential at the norms. -/
theorem frobNorm_exp_second_diff_le {d : ℕ} (A V : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp (A + V) + NormedSpace.exp (A - V) -
        (NormedSpace.exp A + NormedSpace.exp A)) ≤
      Real.exp (frobNorm A + frobNorm V) + Real.exp (frobNorm A - frobNorm V) -
        2 * Real.exp (frobNorm A) := by
  have hsum : HasSum (fun n : ℕ ↦ ((n !⁻¹ : ℚ) • (A + V) ^ n + (n !⁻¹ : ℚ) • (A - V) ^ n) -
      ((n !⁻¹ : ℚ) • A ^ n + (n !⁻¹ : ℚ) • A ^ n))
      (NormedSpace.exp (A + V) + NormedSpace.exp (A - V) -
        (NormedSpace.exp A + NormedSpace.exp A)) :=
    ((matrix_exp_hasSum (A + V)).add (matrix_exp_hasSum (A - V))).sub
      ((matrix_exp_hasSum A).add (matrix_exp_hasSum A))
  have hb : HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * ((frobNorm A + frobNorm V) ^ n +
      (frobNorm A - frobNorm V) ^ n - 2 * frobNorm A ^ n))
      (Real.exp (frobNorm A + frobNorm V) + Real.exp (frobNorm A - frobNorm V) -
        2 * Real.exp (frobNorm A)) := by
    have h := ((real_exp_hasSum (frobNorm A + frobNorm V)).add
      (real_exp_hasSum (frobNorm A - frobNorm V))).sub
      ((real_exp_hasSum (frobNorm A)).mul_left 2)
    convert h using 1
    funext n
    ring
  have hterm : ∀ n : ℕ, frobNorm (((n !⁻¹ : ℚ) • (A + V) ^ n + (n !⁻¹ : ℚ) • (A - V) ^ n) -
      ((n !⁻¹ : ℚ) • A ^ n + (n !⁻¹ : ℚ) • A ^ n)) ≤
      (n ! : ℝ)⁻¹ * ((frobNorm A + frobNorm V) ^ n + (frobNorm A - frobNorm V) ^ n -
        2 * frobNorm A ^ n) := by
    intro n
    rw [rat_inv_factorial_smul_eq_real, rat_inv_factorial_smul_eq_real,
      rat_inv_factorial_smul_eq_real, ← smul_add, ← smul_add, ← smul_sub, frobNorm_smul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (frobNorm_even_odd_pow_le le_rfl le_rfl n).1
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have htsum := (hasSum_matrix_and_frobNorm_le hb.summable hterm).2
  rw [hsum.tsum_eq, hb.tsum_eq] at htsum
  exact htsum

/-- **The second difference of the matrix exponential, for a step of norm at most one.** -/
theorem frobNorm_exp_second_diff_le_sq {d : ℕ} (A V : Matrix (Fin d) (Fin d) ℂ)
    (hV : frobNorm V ≤ 1) :
    frobNorm (NormedSpace.exp (A + V) + NormedSpace.exp (A - V) -
        (NormedSpace.exp A + NormedSpace.exp A)) ≤
      2 * Real.exp (frobNorm A) * frobNorm V ^ 2 := by
  have h := frobNorm_exp_second_diff_le A V
  have hv0 := frobNorm_nonneg V
  have e : Real.exp (frobNorm A + frobNorm V) + Real.exp (frobNorm A - frobNorm V) -
      2 * Real.exp (frobNorm A) =
      2 * Real.exp (frobNorm A) * (Real.cosh (frobNorm V) - 1) := by
    rw [Real.cosh_eq, sub_eq_add_neg (frobNorm A) (frobNorm V), Real.exp_add, Real.exp_add]
    ring
  have hc : Real.cosh (frobNorm V) - 1 ≤ frobNorm V ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq (frobNorm V)
    have hv2 : frobNorm V ^ 2 ≤ 1 := pow_le_one₀ hv0 hV
    have hy0 : 0 ≤ frobNorm V ^ 2 / 2 := by positivity
    have hy1 : frobNorm V ^ 2 / 2 < 1 := by linarith
    have h2 := Real.exp_bound_div_one_sub_of_interval hy0 hy1
    have h3 : 1 / (1 - frobNorm V ^ 2 / 2) ≤ 1 + frobNorm V ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (frobNorm V)) (sub_nonneg.mpr hv2)]
    linarith
  calc frobNorm (NormedSpace.exp (A + V) + NormedSpace.exp (A - V) -
        (NormedSpace.exp A + NormedSpace.exp A))
      ≤ Real.exp (frobNorm A + frobNorm V) + Real.exp (frobNorm A - frobNorm V) -
          2 * Real.exp (frobNorm A) := h
    _ = 2 * Real.exp (frobNorm A) * (Real.cosh (frobNorm V) - 1) := e
    _ ≤ 2 * Real.exp (frobNorm A) * frobNorm V ^ 2 :=
        mul_le_mul_of_nonneg_left hc (by positivity)

/-! ## Section 3. Triples of unitary matrices -/

/-- Three unitary matrices with the two first differences `P - Z`, `M - Z` at most `e` and
    the second difference `P + M - (Z + Z)` at most `f` in the Frobenius norm. -/
structure UTriple {d : ℕ} (P Z M : Matrix (Fin d) (Fin d) ℂ) (e f : ℝ) : Prop where
  memP : P ∈ Matrix.unitaryGroup (Fin d) ℂ
  memZ : Z ∈ Matrix.unitaryGroup (Fin d) ℂ
  memM : M ∈ Matrix.unitaryGroup (Fin d) ℂ
  firstP : frobNorm (P - Z) ≤ e
  firstM : frobNorm (M - Z) ≤ e
  second : frobNorm (P + M - (Z + Z)) ≤ f

variable {d : ℕ} {P Z M P' Z' M' W : Matrix (Fin d) (Fin d) ℂ} {e f e' f' : ℝ}

theorem utriple_first_nonneg (h : UTriple P Z M e f) : 0 ≤ e := (frobNorm_nonneg _).trans h.firstP

theorem utriple_second_nonneg (h : UTriple P Z M e f) : 0 ≤ f := (frobNorm_nonneg _).trans h.second

/-- Larger bounds. -/
theorem utriple_mono (h : UTriple P Z M e f) (he : e ≤ e') (hf : f ≤ f') : UTriple P Z M e' f' :=
  ⟨h.memP, h.memZ, h.memM, h.firstP.trans he, h.firstM.trans he, h.second.trans hf⟩

/-- The two outer matrices exchanged. -/
theorem utriple_symm (h : UTriple P Z M e f) : UTriple M Z P e f := by
  refine ⟨h.memM, h.memZ, h.memP, h.firstM, h.firstP, ?_⟩
  rw [add_comm M P]
  exact h.second

/-- A constant triple. -/
theorem utriple_const (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) : UTriple W W W 0 0 := by
  refine ⟨hW, hW, hW, ?_, ?_, ?_⟩
  · rw [sub_self, frobNorm_zero]
  · rw [sub_self, frobNorm_zero]
  · rw [sub_self, frobNorm_zero]

/-- Two unitary matrices as a triple. -/
theorem utriple_of_pair (hP : P ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : frobNorm (P - Z) ≤ e) :
    UTriple P Z P e (2 * e) := by
  refine ⟨hP, hZ, hP, h, h, ?_⟩
  have e1 : P + P - (Z + Z) = (P - Z) + (P - Z) := by abel
  rw [e1]
  have h2 := frobNorm_add_le (P - Z) (P - Z)
  linarith

/-- A constant unitary factor on the left keeps the bounds. -/
theorem utriple_const_mul (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : UTriple P Z M e f) :
    UTriple (W * P) (W * Z) (W * M) e f := by
  have key : ∀ X : Matrix (Fin d) (Fin d) ℂ, frobNorm (W * X) = frobNorm X :=
    fun X ↦ frobNorm_unitary_mul_left ⟨W, hW⟩ X
  refine ⟨mul_mem hW h.memP, mul_mem hW h.memZ, mul_mem hW h.memM, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_sub, key]
    exact h.firstP
  · rw [← Matrix.mul_sub, key]
    exact h.firstM
  · have e1 : W * P + W * M - (W * Z + W * Z) = W * (P + M - (Z + Z)) := by
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add]
    rw [e1, key]
    exact h.second

/-- **The product of two triples.** The first bounds add; the second bound is the sum of the
    two second bounds and twice the product of the two first bounds. -/
theorem utriple_mul (h : UTriple P Z M e f) (h' : UTriple P' Z' M' e' f') :
    UTriple (P * P') (Z * Z') (M * M') (e + e') (f + f' + 2 * e * e') := by
  have hr : ∀ (X U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      frobNorm (X * U) = frobNorm X := fun X U hU ↦ frobNorm_unitary_mul_right X ⟨U, hU⟩
  have hl : ∀ (U X : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      frobNorm (U * X) = frobNorm X := fun U X hU ↦ frobNorm_unitary_mul_left ⟨U, hU⟩ X
  refine ⟨mul_mem h.memP h'.memP, mul_mem h.memZ h'.memZ, mul_mem h.memM h'.memM, ?_, ?_, ?_⟩
  · have e1 : P * P' - Z * Z' = (P - Z) * P' + Z * (P' - Z') := by
      noncomm_ring
    rw [e1]
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hr _ _ h'.memP]
      exact h.firstP
    · rw [hl _ _ h.memZ]
      exact h'.firstP
  · have e1 : M * M' - Z * Z' = (M - Z) * M' + Z * (M' - Z') := by
      noncomm_ring
    rw [e1]
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hr _ _ h'.memM]
      exact h.firstM
    · rw [hl _ _ h.memZ]
      exact h'.firstM
  · have e1 : P * P' + M * M' - (Z * Z' + Z * Z') =
        (P + M - (Z + Z)) * Z' + (P - Z) * (P' - Z') + (M - Z) * (M' - Z') +
          Z * (P' + M' - (Z' + Z')) := by
      noncomm_ring
    rw [e1]
    have t1 : frobNorm ((P + M - (Z + Z)) * Z') ≤ f := by
      rw [hr _ _ h'.memZ]
      exact h.second
    have t2 : frobNorm ((P - Z) * (P' - Z')) ≤ e * e' :=
      (frobNorm_mul_le _ _).trans
        (mul_le_mul h.firstP h'.firstP (frobNorm_nonneg _) (utriple_first_nonneg h))
    have t3 : frobNorm ((M - Z) * (M' - Z')) ≤ e * e' :=
      (frobNorm_mul_le _ _).trans
        (mul_le_mul h.firstM h'.firstM (frobNorm_nonneg _) (utriple_first_nonneg h))
    have t4 : frobNorm (Z * (P' + M' - (Z' + Z'))) ≤ f' := by
      rw [hl _ _ h.memZ]
      exact h'.second
    have s1 := frobNorm_add_le ((P + M - (Z + Z)) * Z' + (P - Z) * (P' - Z') +
      (M - Z) * (M' - Z')) (Z * (P' + M' - (Z' + Z')))
    have s2 := frobNorm_add_le ((P + M - (Z + Z)) * Z' + (P - Z) * (P' - Z'))
      ((M - Z) * (M' - Z'))
    have s3 := frobNorm_add_le ((P + M - (Z + Z)) * Z') ((P - Z) * (P' - Z'))
    linarith

/-- The triple of the conjugate transposes has the same bounds. -/
theorem utriple_conjTranspose (h : UTriple P Z M e f) : UTriple Pᴴ Zᴴ Mᴴ e f := by
  refine ⟨((⟨P, h.memP⟩ : Matrix.unitaryGroup (Fin d) ℂ)⁻¹).2,
    ((⟨Z, h.memZ⟩ : Matrix.unitaryGroup (Fin d) ℂ)⁻¹).2,
    ((⟨M, h.memM⟩ : Matrix.unitaryGroup (Fin d) ℂ)⁻¹).2, ?_, ?_, ?_⟩
  · rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    exact h.firstP
  · rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    exact h.firstM
  · rw [← Matrix.conjTranspose_add, ← Matrix.conjTranspose_add, ← Matrix.conjTranspose_sub,
      frobNorm_conjTranspose]
    exact h.second

/-- **The triple of exponentials.** For `2 frobNorm A + frobNorm V ≤ 1/2` and the three
    exponentials unitary: the first differences are at most `2 frobNorm V` and the second
    difference at most `3 frobNorm V ^ 2`. -/
theorem utriple_exp {A V : Matrix (Fin d) (Fin d) ℂ}
    (hP : NormedSpace.exp (A + V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hZ : NormedSpace.exp A ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hM : NormedSpace.exp (A - V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hAV : 2 * frobNorm A + frobNorm V ≤ 1 / 2) :
    UTriple (NormedSpace.exp (A + V)) (NormedSpace.exp A) (NormedSpace.exp (A - V))
      (2 * frobNorm V) (3 * frobNorm V ^ 2) := by
  have ha0 := frobNorm_nonneg A
  have hv0 := frobNorm_nonneg V
  refine ⟨hP, hZ, hM, ?_, ?_, ?_⟩
  · have h1 := frobNorm_add_le A V
    have h := frobNorm_exp_sub_exp_le (A := A + V) (B := A) (by linarith)
    rwa [add_sub_cancel_left] at h
  · have h1 := frobNorm_sub_le A V
    have h := frobNorm_exp_sub_exp_le (A := A - V) (B := A) (by linarith)
    have e1 : A - V - A = -V := by abel
    rwa [e1, frobNorm_neg] at h
  · have h := frobNorm_exp_second_diff_le_sq A V (by linarith)
    have he : Real.exp (frobNorm A) ≤ 3 / 2 := by
      have h2 := Real.exp_bound_div_one_sub_of_interval ha0 (by linarith : frobNorm A < 1)
      have h3 : 1 / (1 - frobNorm A) ≤ 3 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have h5 : Real.exp (frobNorm A) * frobNorm V ^ 2 ≤ 3 / 2 * frobNorm V ^ 2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    linarith

/-- The first difference of `Re tr (C T)` along a triple. -/
theorem utriple_abs_re_trace_first_le (h : UTriple P Z M e f) (C : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (C * P)).re - (Matrix.trace (C * Z)).re| ≤ frobNorm C * e := by
  have e1 : (Matrix.trace (C * P)).re - (Matrix.trace (C * Z)).re =
      (Matrix.trace (C * (P - Z))).re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [e1]
  exact (abs_re_trace_mul_le_frobNorm C (P - Z)).trans
    (mul_le_mul_of_nonneg_left h.firstP (frobNorm_nonneg C))

/-- **The second difference of `Re tr (C T)` along a triple.** -/
theorem utriple_abs_re_trace_second_le (h : UTriple P Z M e f) (C : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (C * P)).re + (Matrix.trace (C * M)).re -
        2 * (Matrix.trace (C * Z)).re| ≤ frobNorm C * f := by
  have e1 : (Matrix.trace (C * P)).re + (Matrix.trace (C * M)).re -
      2 * (Matrix.trace (C * Z)).re = (Matrix.trace (C * (P + M - (Z + Z)))).re := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Complex.sub_re, Complex.add_re, Complex.add_re]
    ring
  rw [e1]
  exact (abs_re_trace_mul_le_frobNorm C _).trans
    (mul_le_mul_of_nonneg_left h.second (frobNorm_nonneg C))

/-- The first difference of `Re tr (L C R)` with a triple on each side of `C`. -/
theorem abs_re_trace_sandwich_first_le {d : ℕ}
    {LP LZ LM RP RZ RM : Matrix (Fin d) (Fin d) ℂ} {eL fL eR fR : ℝ}
    (hL : UTriple LP LZ LM eL fL) (hR : UTriple RP RZ RM eR fR)
    (C : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (LP * C * RP)).re - (Matrix.trace (LZ * C * RZ)).re| ≤
      frobNorm C * (eR + eL) := by
  have rot : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
      Matrix.trace (X * C * Y) = Matrix.trace (C * (Y * X)) := fun X Y ↦ by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [rot LP RP, rot LZ RZ]
  exact utriple_abs_re_trace_first_le (utriple_mul hR hL) C

/-- **The second difference of `Re tr (L C R)` with a triple on each side of `C`.** -/
theorem abs_re_trace_sandwich_second_le {d : ℕ}
    {LP LZ LM RP RZ RM : Matrix (Fin d) (Fin d) ℂ} {eL fL eR fR : ℝ}
    (hL : UTriple LP LZ LM eL fL) (hR : UTriple RP RZ RM eR fR)
    (C : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (LP * C * RP)).re + (Matrix.trace (LM * C * RM)).re -
        2 * (Matrix.trace (LZ * C * RZ)).re| ≤ frobNorm C * (fR + fL + 2 * eR * eL) := by
  have rot : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
      Matrix.trace (X * C * Y) = Matrix.trace (C * (Y * X)) := fun X Y ↦ by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [rot LP RP, rot LM RM, rot LZ RZ]
  exact utriple_abs_re_trace_second_le (utriple_mul hR hL) C

/-! ## Section 4. Plaquette words -/

/-- The plaquette word of four link matrices. -/
def plaqWord {d : ℕ} (a₁ a₂ a₃ a₄ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  a₁ * a₂ * a₃ᴴ * a₄ᴴ

/-- **The plaquette word of four triples is a triple.** -/
theorem utriple_plaqWord {d : ℕ}
    {P₁ Z₁ M₁ P₂ Z₂ M₂ P₃ Z₃ M₃ P₄ Z₄ M₄ : Matrix (Fin d) (Fin d) ℂ}
    {e₁ f₁ e₂ f₂ e₃ f₃ e₄ f₄ : ℝ}
    (h₁ : UTriple P₁ Z₁ M₁ e₁ f₁) (h₂ : UTriple P₂ Z₂ M₂ e₂ f₂)
    (h₃ : UTriple P₃ Z₃ M₃ e₃ f₃) (h₄ : UTriple P₄ Z₄ M₄ e₄ f₄) :
    UTriple (plaqWord P₁ P₂ P₃ P₄) (plaqWord Z₁ Z₂ Z₃ Z₄) (plaqWord M₁ M₂ M₃ M₄)
      (e₁ + e₂ + e₃ + e₄)
      (f₁ + f₂ + f₃ + f₄ +
        2 * (e₁ * e₂ + e₁ * e₃ + e₁ * e₄ + e₂ * e₃ + e₂ * e₄ + e₃ * e₄)) := by
  unfold plaqWord
  exact utriple_mono (utriple_mul (utriple_mul (utriple_mul h₁ h₂) (utriple_conjTranspose h₃))
    (utriple_conjTranspose h₄)) (le_of_eq (by ring)) (le_of_eq (by ring))

/-- **The second difference of `Re tr (C word)` along four triples.** -/
theorem abs_re_trace_plaqWord_second_le {d : ℕ}
    {P₁ Z₁ M₁ P₂ Z₂ M₂ P₃ Z₃ M₃ P₄ Z₄ M₄ : Matrix (Fin d) (Fin d) ℂ}
    {e₁ f₁ e₂ f₂ e₃ f₃ e₄ f₄ : ℝ}
    (h₁ : UTriple P₁ Z₁ M₁ e₁ f₁) (h₂ : UTriple P₂ Z₂ M₂ e₂ f₂)
    (h₃ : UTriple P₃ Z₃ M₃ e₃ f₃) (h₄ : UTriple P₄ Z₄ M₄ e₄ f₄)
    (C : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (C * plaqWord P₁ P₂ P₃ P₄)).re +
        (Matrix.trace (C * plaqWord M₁ M₂ M₃ M₄)).re -
        2 * (Matrix.trace (C * plaqWord Z₁ Z₂ Z₃ Z₄)).re| ≤
      frobNorm C * (f₁ + f₂ + f₃ + f₄ +
        2 * (e₁ * e₂ + e₁ * e₃ + e₁ * e₄ + e₂ * e₃ + e₂ * e₄ + e₃ * e₄)) :=
  utriple_abs_re_trace_second_le (utriple_plaqWord h₁ h₂ h₃ h₄) C

/-- The second bound of the word of four triples of exponentials is at most fifteen times the
    sum of the squares of the four steps. -/
theorem wordSecond_exp_le (v₁ v₂ v₃ v₄ : ℝ) :
    3 * v₁ ^ 2 + 3 * v₂ ^ 2 + 3 * v₃ ^ 2 + 3 * v₄ ^ 2 +
        2 * (2 * v₁ * (2 * v₂) + 2 * v₁ * (2 * v₃) + 2 * v₁ * (2 * v₄) + 2 * v₂ * (2 * v₃) +
          2 * v₂ * (2 * v₄) + 2 * v₃ * (2 * v₄)) ≤
      15 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2) := by
  nlinarith [sq_nonneg (v₁ - v₂), sq_nonneg (v₁ - v₃), sq_nonneg (v₁ - v₄),
    sq_nonneg (v₂ - v₃), sq_nonneg (v₂ - v₄), sq_nonneg (v₃ - v₄)]

/-- The difference of two plaquette words whose link matrices differ by their left factors:
    one term for each link, with the difference of the two left factors of that link in it. -/
theorem plaqWord_sub_eq {d : ℕ}
    (W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' X₁ X₂ X₃ X₄ : Matrix (Fin d) (Fin d) ℂ) :
    plaqWord (W₁' * X₁) (W₂' * X₂) (W₃' * X₃) (W₄' * X₄) -
        plaqWord (W₁ * X₁) (W₂ * X₂) (W₃ * X₃) (W₄ * X₄) =
      (W₁' - W₁) * (X₁ * (W₂' * X₂) * (W₃' * X₃)ᴴ * (W₄' * X₄)ᴴ) +
        W₁ * X₁ * (W₂' - W₂) * (X₂ * (W₃' * X₃)ᴴ * (W₄' * X₄)ᴴ) +
        W₁ * X₁ * (W₂ * X₂) * X₃ᴴ * (W₃' - W₃)ᴴ * (W₄' * X₄)ᴴ +
        W₁ * X₁ * (W₂ * X₂) * (W₃ * X₃)ᴴ * X₄ᴴ * (W₄' - W₄)ᴴ := by
  unfold plaqWord
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub]
  noncomm_ring

/-- The difference of the real traces of the two words, one term for each link. -/
theorem re_trace_plaqWord_sub_eq {d : ℕ}
    (W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' X₁ X₂ X₃ X₄ : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (plaqWord (W₁' * X₁) (W₂' * X₂) (W₃' * X₃) (W₄' * X₄))).re -
        (Matrix.trace (plaqWord (W₁ * X₁) (W₂ * X₂) (W₃ * X₃) (W₄ * X₄))).re =
      (Matrix.trace ((W₁' - W₁) * (X₁ * (W₂' * X₂) * (W₃' * X₃)ᴴ * (W₄' * X₄)ᴴ))).re +
        (Matrix.trace (W₁ * X₁ * (W₂' - W₂) * (X₂ * (W₃' * X₃)ᴴ * (W₄' * X₄)ᴴ))).re +
        (Matrix.trace (W₁ * X₁ * (W₂ * X₂) * X₃ᴴ * (W₃' - W₃)ᴴ * (W₄' * X₄)ᴴ)).re +
        (Matrix.trace ((W₄' - W₄)ᴴ * (W₁ * X₁ * (W₂ * X₂) * (W₃ * X₃)ᴴ * X₄ᴴ))).re := by
  rw [← Complex.sub_re, ← Matrix.trace_sub, plaqWord_sub_eq, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re,
    Matrix.trace_mul_comm (W₁ * X₁ * (W₂ * X₂) * (W₃ * X₃)ᴴ * X₄ᴴ) ((W₄' - W₄)ᴴ)]

/-- **The first difference along four triples of the change of a plaquette word under a change
    of its constant left factors.** -/
theorem abs_re_trace_plaqWord_sub_first_le {d : ℕ}
    {W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' P₁ Z₁ M₁ P₂ Z₂ M₂ P₃ Z₃ M₃ P₄ Z₄ M₄ :
      Matrix (Fin d) (Fin d) ℂ}
    {e₁ f₁ e₂ f₂ e₃ f₃ e₄ f₄ : ℝ}
    (hW₁ : W₁ ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW₂ : W₂ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW₃ : W₃ ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW₂' : W₂' ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW₃' : W₃' ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW₄' : W₄' ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h₁ : UTriple P₁ Z₁ M₁ e₁ f₁) (h₂ : UTriple P₂ Z₂ M₂ e₂ f₂)
    (h₃ : UTriple P₃ Z₃ M₃ e₃ f₃) (h₄ : UTriple P₄ Z₄ M₄ e₄ f₄) :
    |((Matrix.trace (plaqWord (W₁' * P₁) (W₂' * P₂) (W₃' * P₃) (W₄' * P₄))).re -
          (Matrix.trace (plaqWord (W₁ * P₁) (W₂ * P₂) (W₃ * P₃) (W₄ * P₄))).re) -
        ((Matrix.trace (plaqWord (W₁' * Z₁) (W₂' * Z₂) (W₃' * Z₃) (W₄' * Z₄))).re -
          (Matrix.trace (plaqWord (W₁ * Z₁) (W₂ * Z₂) (W₃ * Z₃) (W₄ * Z₄))).re)| ≤
      (frobNorm (W₁' - W₁) + frobNorm (W₂' - W₂) + frobNorm (W₃' - W₃) +
          frobNorm (W₄' - W₄)) * (e₁ + e₂ + e₃ + e₄) := by
  have b1 := utriple_abs_re_trace_first_le
    (utriple_mul (utriple_mul (utriple_mul h₁ (utriple_const_mul hW₂' h₂))
      (utriple_conjTranspose (utriple_const_mul hW₃' h₃)))
      (utriple_conjTranspose (utriple_const_mul hW₄' h₄))) (W₁' - W₁)
  have b2 := abs_re_trace_sandwich_first_le (utriple_const_mul hW₁ h₁)
    (utriple_mul (utriple_mul h₂ (utriple_conjTranspose (utriple_const_mul hW₃' h₃)))
      (utriple_conjTranspose (utriple_const_mul hW₄' h₄))) (W₂' - W₂)
  have b3 := abs_re_trace_sandwich_first_le
    (utriple_mul (utriple_mul (utriple_const_mul hW₁ h₁) (utriple_const_mul hW₂ h₂))
      (utriple_conjTranspose h₃))
    (utriple_conjTranspose (utriple_const_mul hW₄' h₄)) ((W₃' - W₃)ᴴ)
  have b4 := utriple_abs_re_trace_first_le
    (utriple_mul (utriple_mul (utriple_mul (utriple_const_mul hW₁ h₁)
      (utriple_const_mul hW₂ h₂)) (utriple_conjTranspose (utriple_const_mul hW₃ h₃)))
      (utriple_conjTranspose h₄)) ((W₄' - W₄)ᴴ)
  rw [frobNorm_conjTranspose] at b3 b4
  rw [re_trace_plaqWord_sub_eq W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' P₁ P₂ P₃ P₄,
    re_trace_plaqWord_sub_eq W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' Z₁ Z₂ Z₃ Z₄]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- **The second difference along four triples of the change of a plaquette word under a
    change of its constant left factors.** Of the first order in the change of the constants
    and of the second order along the triples. -/
theorem abs_re_trace_plaqWord_sub_second_le {d : ℕ}
    {W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' P₁ Z₁ M₁ P₂ Z₂ M₂ P₃ Z₃ M₃ P₄ Z₄ M₄ :
      Matrix (Fin d) (Fin d) ℂ}
    {e₁ f₁ e₂ f₂ e₃ f₃ e₄ f₄ : ℝ}
    (hW₁ : W₁ ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW₂ : W₂ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW₃ : W₃ ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW₂' : W₂' ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW₃' : W₃' ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW₄' : W₄' ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h₁ : UTriple P₁ Z₁ M₁ e₁ f₁) (h₂ : UTriple P₂ Z₂ M₂ e₂ f₂)
    (h₃ : UTriple P₃ Z₃ M₃ e₃ f₃) (h₄ : UTriple P₄ Z₄ M₄ e₄ f₄) :
    |((Matrix.trace (plaqWord (W₁' * P₁) (W₂' * P₂) (W₃' * P₃) (W₄' * P₄))).re -
          (Matrix.trace (plaqWord (W₁ * P₁) (W₂ * P₂) (W₃ * P₃) (W₄ * P₄))).re) +
        ((Matrix.trace (plaqWord (W₁' * M₁) (W₂' * M₂) (W₃' * M₃) (W₄' * M₄))).re -
          (Matrix.trace (plaqWord (W₁ * M₁) (W₂ * M₂) (W₃ * M₃) (W₄ * M₄))).re) -
        2 * ((Matrix.trace (plaqWord (W₁' * Z₁) (W₂' * Z₂) (W₃' * Z₃) (W₄' * Z₄))).re -
          (Matrix.trace (plaqWord (W₁ * Z₁) (W₂ * Z₂) (W₃ * Z₃) (W₄ * Z₄))).re)| ≤
      (frobNorm (W₁' - W₁) + frobNorm (W₂' - W₂) + frobNorm (W₃' - W₃) +
          frobNorm (W₄' - W₄)) *
        (f₁ + f₂ + f₃ + f₄ +
          2 * (e₁ * e₂ + e₁ * e₃ + e₁ * e₄ + e₂ * e₃ + e₂ * e₄ + e₃ * e₄)) := by
  have b1 := utriple_abs_re_trace_second_le
    (utriple_mul (utriple_mul (utriple_mul h₁ (utriple_const_mul hW₂' h₂))
      (utriple_conjTranspose (utriple_const_mul hW₃' h₃)))
      (utriple_conjTranspose (utriple_const_mul hW₄' h₄))) (W₁' - W₁)
  have b2 := abs_re_trace_sandwich_second_le (utriple_const_mul hW₁ h₁)
    (utriple_mul (utriple_mul h₂ (utriple_conjTranspose (utriple_const_mul hW₃' h₃)))
      (utriple_conjTranspose (utriple_const_mul hW₄' h₄))) (W₂' - W₂)
  have b3 := abs_re_trace_sandwich_second_le
    (utriple_mul (utriple_mul (utriple_const_mul hW₁ h₁) (utriple_const_mul hW₂ h₂))
      (utriple_conjTranspose h₃))
    (utriple_conjTranspose (utriple_const_mul hW₄' h₄)) ((W₃' - W₃)ᴴ)
  have b4 := utriple_abs_re_trace_second_le
    (utriple_mul (utriple_mul (utriple_mul (utriple_const_mul hW₁ h₁)
      (utriple_const_mul hW₂ h₂)) (utriple_conjTranspose (utriple_const_mul hW₃ h₃)))
      (utriple_conjTranspose h₄)) ((W₄' - W₄)ᴴ)
  rw [frobNorm_conjTranspose] at b3 b4
  rw [re_trace_plaqWord_sub_eq W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' P₁ P₂ P₃ P₄,
    re_trace_plaqWord_sub_eq W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' M₁ M₂ M₃ M₄,
    re_trace_plaqWord_sub_eq W₁ W₂ W₃ W₄ W₁' W₂' W₃' W₄' Z₁ Z₂ Z₃ Z₄]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

end

end Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
