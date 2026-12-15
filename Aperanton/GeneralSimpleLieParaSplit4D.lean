/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The commutators of two orthonormal bases of a Lie subalgebra of skew-Hermitian matrices

Every statement of this module is proved from Mathlib alone. Namespace
`Aperanton.GeneralSimpleLieParaSplit4D`.

## What it proves
* `GLP1` (`frobInnerC`, `frobNormSqC`, `frobInnerC_symm`, `frobInnerC_conj_unitary`,
  `LieSubalgebraFrame`, `projLie`, `frobNormSqC_projLie`, `frobInnerC_eq_projLie`,
  `IsOrthBasisOf`, `isOrthBasisOf_conj_unitary`). `⟨A, B⟩ = Re Tr (Aᴴ B)`.
  `LieSubalgebraFrame d m c_R`: `m` skew-Hermitian `d × d` matrices `T`, orthonormal, whose
  commutators are real combinations of them, with
  `∑ a b, ⟨[T a, T b], T c⟩ ⟨[T a, T b], T e⟩ = c_R` for `c = e` and `0` otherwise.
  `projLie F S = ∑ c, ⟨T c, S⟩ • T c`, with `‖projLie F S‖² = ∑ c, ⟨T c, S⟩²`. An orthonormal
  basis of the span is `X i = ∑ a, O i a • T a` with `O` real orthogonal; conjugation by a
  unitary matrix that keeps the span carries the frame to such a basis.
* `GLP2` (`orth_sum_sq_invariance`, `mixed_block_general`). For two orthonormal bases `X`, `Y`
  of the span and any matrix `S`:
  `∑ i j, ((1/2) ⟨[X i, Y j], S⟩)² = (c_R / 4) ‖projLie F S‖²`.
* `GLP3` (`orth_sum_bilin_invariance`, `mixed_orthogonal_general`). For two such bases and any
  matrices `B`, `S`: `∑ i j, ⟨[X i, Y j], B⟩ ⟨X i * S, Y j * S⟩ = 0`.
* `GLP4` (`plaq_para_sq_sum_general`, `grad_sq_le_para_general`, `logDet_para_drop_general`).
  For four orthonormal bases of the span, the sum of `GLP2` over the twelve ordered pairs of
  different positions is `3 c_R ‖projLie F S_p‖²`; if `gradSq ≤ 24 B_tot` and
  `paraSq = 3 c_R B_tot` with `c_R ≥ 0`, then `c_R gradSq ≤ 8 paraSq`; and
  `-(paraSq / (4 Λ²)) = -(3 c_R / (4 Λ²)) B_tot` for `Λ ≠ 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.GeneralSimpleLieParaSplit4D
open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Section 1 (`GLP1`). The inner product, the frame of a Lie subalgebra, conjugation by a unitary matrix -/

/-- Real Frobenius inner product `Re Tr (Aᴴ B)` on `d × d` complex matrices. -/
def frobInnerC {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ := (Aᴴ * B).trace.re

/-- Squared Frobenius norm `Re Tr (Aᴴ A)`. -/
def frobNormSqC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := frobInnerC A A
lemma frobInnerC_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A B = frobInnerC B A := by
  unfold frobInnerC
  have h : (Aᴴ * B)ᴴ = Bᴴ * A
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine (calc (Aᴴ * B).trace.re = ((Aᴴ * B)ᴴ).trace.re := ?_
      _ = (Bᴴ * A).trace.re := ?_)
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [h]
lemma frobInnerC_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : frobInnerC (A + B) C = frobInnerC A C + frobInnerC B C := by
  unfold frobInnerC
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
lemma frobInnerC_add_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A (B + C) = frobInnerC A B + frobInnerC A C := by
  unfold frobInnerC
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
lemma frobInnerC_neg_left {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC (-A) B = -frobInnerC A B := by
  unfold frobInnerC
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
lemma frobInnerC_smul_left {d : ℕ} (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC ((r : ℂ) • A) B = r * frobInnerC A B := by
  unfold frobInnerC
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
lemma frobInnerC_smul_right {d : ℕ} (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A ((r : ℂ) • B) = r * frobInnerC A B := by
  rw [frobInnerC_symm, frobInnerC_smul_left, frobInnerC_symm]
lemma frobInnerC_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInnerC (f i) B := by
  classical
  induction' s using Finset.induction_on with a s ha ih
  simp [frobInnerC]
  rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInnerC_add_left, ih]
lemma frobInnerC_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (A : Matrix (Fin d) (Fin d) ℂ) (f : ι → Matrix (Fin d) (Fin d) ℂ) : frobInnerC A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInnerC A (f i) := by
  rw [frobInnerC_symm, frobInnerC_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ frobInnerC_symm _ _
lemma frobInnerC_conj_unitary {d : ℕ} (V : Matrix.unitaryGroup (Fin d) ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) : frobInnerC (V.1 * A * V.1ᴴ) (V.1 * B * V.1ᴴ) = frobInnerC A B := by
  have hVu1 : V.1ᴴ * V.1 = 1
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  unfold frobInnerC
  have hmul : (V.1 * A * V.1ᴴ)ᴴ * (V.1 * B * V.1ᴴ) = V.1 * ((Aᴴ * B) * V.1ᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine (calc V.1 * (Aᴴ * V.1ᴴ) * (V.1 * B * V.1ᴴ) = V.1 * (Aᴴ * ((V.1ᴴ * V.1) * (B * V.1ᴴ))) := ?_
      _ = V.1 * ((Aᴴ * B) * V.1ᴴ) := ?_)
  simp only [Matrix.mul_assoc]
  rw [hVu1, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, Matrix.mul_assoc, hVu1, Matrix.mul_one]

/-- **A FRAME OF A LIE SUBALGEBRA** (`LieSubalgebraFrame d m c_R`). `m` skew-Hermitian `d × d` matrices `T`, orthonormal for `Re Tr (Aᴴ B)`, whose commutators are real combinations of them, with `∑ a b, ⟨[T a, T b], T c⟩ ⟨[T a, T b], T e⟩` equal to `c_R` for `c = e` and to `0` otherwise. -/
structure LieSubalgebraFrame (d m : ℕ) (c_R : ℝ) where
  T : Fin m → Matrix (Fin d) (Fin d) ℂ
  skew : ∀ a : Fin m, (T a)ᴴ = -T a
  orth : ∀ a b : Fin m, frobInnerC (T a) (T b) = if a = b then 1 else 0
  comm_closed : ∀ a b : Fin m, ∃ coeff : Fin m → ℝ, T a * T b - T b * T a = ∑ c : Fin m, (coeff c : ℂ) • T c
  killing_bilin : ∀ c e : Fin m, ∑ a : Fin m, ∑ b : Fin m, frobInnerC (T a * T b - T b * T a) (T c) * frobInnerC (T a * T b - T b * T a) (T e) = if c = e then c_R else 0

/-- The projection `projLie F S = ∑ c, ⟨T c, S⟩ • T c` of a matrix `S` on the real span of the frame. -/
def projLie {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) (S : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := ∑ c : Fin m, (frobInnerC (F.T c) S : ℂ) • F.T c

/-- The squared norm of the projection: `‖projLie F S‖² = ∑ c, ⟨T c, S⟩²`. -/
theorem frobNormSqC_projLie {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) (S : Matrix (Fin d) (Fin d) ℂ) : frobNormSqC (projLie F S) = ∑ c : Fin m, (frobInnerC (F.T c) S) ^ 2 := by
  unfold frobNormSqC projLie
  rw [frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [frobInnerC_smul_left, frobInnerC_sum_right]
  have hinner : ∑ e : Fin m, frobInnerC (F.T c) ((frobInnerC (F.T e) S : ℂ) • F.T e) = frobInnerC (F.T c) S
  simp_rw [frobInnerC_smul_right, F.orth]
  simp
  rw [hinner, sq]

/-- Any element in the real span of `F.T` pairs identically with `S` and with `projLie F S`. -/
lemma frobInnerC_eq_projLie {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : ∃ v : Fin m → ℝ, Z = ∑ c : Fin m, (v c : ℂ) • F.T c) (S : Matrix (Fin d) (Fin d) ℂ) : frobInnerC Z S = frobInnerC Z (projLie F S) := by
  rcases hZ with ⟨v, rfl⟩
  rw [frobInnerC_sum_left, frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [frobInnerC_smul_left, frobInnerC_smul_left]
  congr 1
  unfold projLie
  rw [frobInnerC_sum_right]
  simp_rw [frobInnerC_smul_right, F.orth]
  simp

/-- `X` is an orthonormal basis of the real span of the frame: `X i = ∑ a, O i a • T a` for an orthogonal real matrix `O`. -/
def IsOrthBasisOf {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) (X : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop := ∃ O : Matrix (Fin m) (Fin m) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ ∀ i : Fin m, X i = ∑ a : Fin m, (O i a : ℂ) • F.T a

/-- **CONJUGATION BY A UNITARY MATRIX THAT KEEPS THE SPAN** (`isOrthBasisOf_conj_unitary`). If a unitary `V` carries every `T i` into the real span of the frame under `Z ↦ V Z Vᴴ`, the family `i ↦ V * T i * Vᴴ` is an orthonormal basis of that span. -/
theorem isOrthBasisOf_conj_unitary {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) (V : Matrix.unitaryGroup (Fin d) ℂ) (hstab : ∀ i : Fin m, ∃ v : Fin m → ℝ, V.1 * F.T i * V.1ᴴ = ∑ a : Fin m, (v a : ℂ) • F.T a) : IsOrthBasisOf F (fun i ↦ V.1 * F.T i * V.1ᴴ) := by
  let O : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i a ↦ frobInnerC (V.1 * F.T i * V.1ᴴ) (F.T a)
  have hexp : ∀ i : Fin m, V.1 * F.T i * V.1ᴴ = ∑ a : Fin m, (O i a : ℂ) • F.T a
  intro i
  obtain ⟨v, hv⟩ := hstab i
  rw [hv]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  dsimp [O]
  rw [hv, frobInnerC_sum_left]
  simp_rw [frobInnerC_smul_left, F.orth]
  simp
  have hOOt : O * Oᵀ = 1
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : frobInnerC (V.1 * F.T i * V.1ᴴ) (V.1 * F.T j * V.1ᴴ) = ∑ a : Fin m, O i a * O j a
  rw [hexp i, hexp j, frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [frobInnerC_smul_left, frobInnerC_sum_right]
  simp_rw [frobInnerC_smul_right, F.orth]
  simp
  rw [frobInnerC_conj_unitary, F.orth] at h1
  simpa [Matrix.transpose_apply] using h1.symm
  have hOtO : Oᵀ * O = 1 := mul_eq_one_comm.mp hOOt
  exact ⟨O, hOtO, hOOt, hexp⟩

/-! ## Section 2 (`GLP2`). The sum of the squares of the commutators of two bases against a matrix -/

/-- Orthogonal invariance of the Frobenius norm of a bilinear array `M : Fin m → Fin m → ℝ`. -/
lemma orth_sum_sq_invariance {m : ℕ} {O₁ O₂ : Matrix (Fin m) (Fin m) ℝ} (hO₁ : O₁ᵀ * O₁ = 1) (hO₂ : O₂ᵀ * O₂ = 1) (M : Fin m → Fin m → ℝ) : ∑ i : Fin m, ∑ j : Fin m, (∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * M a b) ^ 2 = ∑ a : Fin m, ∑ b : Fin m, (M a b) ^ 2 := by
  have hcol : ∀ (O : Matrix (Fin m) (Fin m) ℝ) (_hO : Oᵀ * O = 1) (f : Fin m → ℝ), ∑ i : Fin m, (∑ a : Fin m, O i a * f a) ^ 2 = ∑ a : Fin m, (f a) ^ 2
  intro O hO f
  have h1 : ∀ i : Fin m, (∑ a : Fin m, O i a * f a) ^ 2 = ∑ a : Fin m, ∑ a' : Fin m, (O i a * O i a') * (f a * f a')
  intro i
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∑ a' : Fin m, ∑ i : Fin m, (O i a * O i a') * (f a * f a') = ∑ a' : Fin m, (if a = a' then (1 : ℝ) else 0) * (f a * f a')
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have h := congrFun (congrFun hO a) a'
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  rw [hinner]
  simp [sq]
  have hstep1 : ∀ i : Fin m, ∑ j : Fin m, (∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * M a b) ^ 2 = ∑ b : Fin m, (∑ a : Fin m, O₁ i a * M a b) ^ 2
  intro i
  have hre : ∀ j : Fin m, (∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * M a b) = ∑ b : Fin m, O₂ j b * (∑ a : Fin m, O₁ i a * M a b)
  intro j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring
  simp_rw [hre]
  exact hcol O₂ hO₂ (fun b ↦ ∑ a : Fin m, O₁ i a * M a b)
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hstep2 : ∀ b : Fin m, ∑ i : Fin m, (∑ a : Fin m, O₁ i a * M a b) ^ 2 = ∑ a : Fin m, (M a b) ^ 2 := fun b ↦ hcol O₁ hO₁ (fun a ↦ M a b)
  simp_rw [hstep2]
  exact Finset.sum_comm

/-- **`GLP2` (`mixed_block_general`).** For a frame `F`, two orthonormal bases `X`, `Y` of its span and any matrix `S`: `∑ i j, ((1/2) ⟨[X i, Y j], S⟩)² = (c_R / 4) ‖projLie F S‖²`. -/
theorem mixed_block_general {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) {X Y : Fin m → Matrix (Fin d) (Fin d) ℂ} (hX : IsOrthBasisOf F X) (hY : IsOrthBasisOf F Y) (S : Matrix (Fin d) (Fin d) ℂ) : ∑ i : Fin m, ∑ j : Fin m, ((1 / 2 : ℝ) * frobInnerC (X i * Y j - Y j * X i) S) ^ 2 = (c_R / 4) * frobNormSqC (projLie F S) := by
  rcases hX with ⟨O₁, hO₁t, _, hXeq⟩
  rcases hY with ⟨O₂, hO₂t, _, hYeq⟩
  have hcomm_exp : ∀ i j : Fin m, frobInnerC (X i * Y j - Y j * X i) S = ∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * frobInnerC (F.T a * F.T b - F.T b * F.T a) S
  intro i j
  rw [hXeq i, hYeq j]
  have hmul : (∑ a : Fin m, (O₁ i a : ℂ) • F.T a) * (∑ b : Fin m, (O₂ j b : ℂ) • F.T b) - (∑ b : Fin m, (O₂ j b : ℂ) • F.T b) * (∑ a : Fin m, (O₁ i a : ℂ) • F.T a) = ∑ a : Fin m, ∑ b : Fin m, ((O₁ i a * O₂ j b : ℝ) : ℂ) • (F.T a * F.T b - F.T b * F.T a)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a ↦ ((O₂ j b : ℂ) • F.T b) * ((O₁ i a : ℂ) • F.T a))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, smul_sub]
  rw [mul_comm (O₂ j b : ℂ) (O₁ i a : ℂ)]
  rw [hmul, frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact frobInnerC_smul_left _ _ _
  have hpull : ∑ i : Fin m, ∑ j : Fin m, ((1 / 2 : ℝ) * frobInnerC (X i * Y j - Y j * X i) S) ^ 2 = (1 / 4 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (frobInnerC (X i * Y j - Y j * X i) S) ^ 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring
  rw [hpull]
  simp_rw [hcomm_exp]
  rw [orth_sum_sq_invariance hO₁t hO₂t]
  have hbase : ∑ a : Fin m, ∑ b : Fin m, (frobInnerC (F.T a * F.T b - F.T b * F.T a) S) ^ 2 = c_R * frobNormSqC (projLie F S)
  have hproj : ∀ a b : Fin m, frobInnerC (F.T a * F.T b - F.T b * F.T a) S = ∑ c : Fin m, frobInnerC (F.T c) S * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c)
  intro a b
  rw [frobInnerC_eq_projLie F (F.comm_closed a b) S]
  unfold projLie
  rw [frobInnerC_sum_right]
  refine Finset.sum_congr rfl fun c _ ↦ frobInnerC_smul_right _ _ _
  simp_rw [hproj]
  have hexp_sq : ∀ a b : Fin m, (∑ c : Fin m, frobInnerC (F.T c) S * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c)) ^ 2 = ∑ c : Fin m, ∑ e : Fin m, (frobInnerC (F.T c) S * frobInnerC (F.T e) S) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))
  intro a b
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring
  simp_rw [hexp_sq]
  refine (calc ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m, (frobInnerC (F.T c) S * frobInnerC (F.T e) S) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e)) = ∑ c : Fin m, ∑ e : Fin m, (frobInnerC (F.T c) S * frobInnerC (F.T e) S) * (∑ a : Fin m, ∑ b : Fin m, frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e)) := ?_
      _ = ∑ c : Fin m, ∑ e : Fin m, (frobInnerC (F.T c) S * frobInnerC (F.T e) S) * (if c = e then c_R else 0) := ?_
      _ = c_R * ∑ c : Fin m, (frobInnerC (F.T c) S) ^ 2 := ?_
      _ = c_R * frobNormSqC (projLie F S) := ?_)
  have hswap1 : ∀ a : Fin m, (∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m, (frobInnerC (F.T c) S * frobInnerC (F.T e) S) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))) = ∑ c : Fin m, ∑ e : Fin m, ∑ b : Fin m, (frobInnerC (F.T c) S * frobInnerC (F.T e) S) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))
  intro a
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [F.killing_bilin c e]
  simp [Finset.mul_sum, sq, mul_comm]
  rw [frobNormSqC_projLie]
  rw [hbase]
  ring

/-! ## Section 3 (`GLP3`). The commutators of two bases against the products -/

/-- Orthogonal invariance of a bilinear pairing `∑ i j, (O₁ α O₂ᵀ)_{ij} * (O₁ β O₂ᵀ)_{ij}`. -/
lemma orth_sum_bilin_invariance {m : ℕ} {O₁ O₂ : Matrix (Fin m) (Fin m) ℝ} (hO₁ : O₁ᵀ * O₁ = 1) (hO₂ : O₂ᵀ * O₂ = 1) (α β : Fin m → Fin m → ℝ) : ∑ i : Fin m, ∑ j : Fin m, (∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * α a b) * (∑ a' : Fin m, ∑ b' : Fin m, O₁ i a' * O₂ j b' * β a' b') = ∑ a : Fin m, ∑ b : Fin m, α a b * β a b := by
  have hcol : ∀ (O : Matrix (Fin m) (Fin m) ℝ) (_hO : Oᵀ * O = 1) (f g : Fin m → ℝ), ∑ i : Fin m, (∑ a : Fin m, O i a * f a) * (∑ a' : Fin m, O i a' * g a') = ∑ a : Fin m, f a * g a
  intro O hO f g
  have h1 : ∀ i : Fin m, (∑ a : Fin m, O i a * f a) * (∑ a' : Fin m, O i a' * g a') = ∑ a : Fin m, ∑ a' : Fin m, (O i a * O i a') * (f a * g a')
  intro i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∑ a' : Fin m, ∑ i : Fin m, (O i a * O i a') * (f a * g a') = ∑ a' : Fin m, (if a = a' then (1 : ℝ) else 0) * (f a * g a')
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have h := congrFun (congrFun hO a) a'
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  rw [hinner]
  simp
  have hstep1 : ∀ i : Fin m, ∑ j : Fin m, (∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * α a b) * (∑ a' : Fin m, ∑ b' : Fin m, O₁ i a' * O₂ j b' * β a' b') = ∑ b : Fin m, (∑ a : Fin m, O₁ i a * α a b) * (∑ a' : Fin m, O₁ i a' * β a' b)
  intro i
  have hre : ∀ (M : Fin m → Fin m → ℝ) (j : Fin m), (∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * M a b) = ∑ b : Fin m, O₂ j b * (∑ a : Fin m, O₁ i a * M a b)
  intro M j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring
  simp_rw [hre α, hre β]
  exact hcol O₂ hO₂ (fun b ↦ ∑ a : Fin m, O₁ i a * α a b) (fun b ↦ ∑ a' : Fin m, O₁ i a' * β a' b)
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hstep2 : ∀ b : Fin m, ∑ i : Fin m, (∑ a : Fin m, O₁ i a * α a b) * (∑ a' : Fin m, O₁ i a' * β a' b) = ∑ a : Fin m, α a b * β a b := fun b ↦ hcol O₁ hO₁ (fun a ↦ α a b) (fun a' ↦ β a' b)
  simp_rw [hstep2]
  exact Finset.sum_comm

/-- **`GLP3` (`mixed_orthogonal_general`).** For a frame `F`, two orthonormal bases `X`, `Y` of its span and any matrices `B`, `S`: `∑ i j, ⟨[X i, Y j], B⟩ ⟨X i * S, Y j * S⟩ = 0`. The first factor changes sign and the second does not when the two frame indices are exchanged. -/
theorem mixed_orthogonal_general {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) {X Y : Fin m → Matrix (Fin d) (Fin d) ℂ} (hX : IsOrthBasisOf F X) (hY : IsOrthBasisOf F Y) (B S : Matrix (Fin d) (Fin d) ℂ) : ∑ i : Fin m, ∑ j : Fin m, frobInnerC (X i * Y j - Y j * X i) B * frobInnerC (X i * S) (Y j * S) = 0 := by
  rcases hX with ⟨O₁, hO₁t, _, hXeq⟩
  rcases hY with ⟨O₂, hO₂t, _, hYeq⟩
  let α : Fin m → Fin m → ℝ := fun a b ↦ frobInnerC (F.T a * F.T b - F.T b * F.T a) B
  let β : Fin m → Fin m → ℝ := fun a b ↦ frobInnerC (F.T a * S) (F.T b * S)
  have hcomm_exp : ∀ i j : Fin m, frobInnerC (X i * Y j - Y j * X i) B = ∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * α a b
  intro i j
  rw [hXeq i, hYeq j]
  have hmul : (∑ a : Fin m, (O₁ i a : ℂ) • F.T a) * (∑ b : Fin m, (O₂ j b : ℂ) • F.T b) - (∑ b : Fin m, (O₂ j b : ℂ) • F.T b) * (∑ a : Fin m, (O₁ i a : ℂ) • F.T a) = ∑ a : Fin m, ∑ b : Fin m, ((O₁ i a * O₂ j b : ℝ) : ℂ) • (F.T a * F.T b - F.T b * F.T a)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a ↦ ((O₂ j b : ℂ) • F.T b) * ((O₁ i a : ℂ) • F.T a))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, smul_sub]
  rw [mul_comm (O₂ j b : ℂ) (O₁ i a : ℂ)]
  rw [hmul, frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun b _ ↦ frobInnerC_smul_left _ _ _
  have hsym_exp : ∀ i j : Fin m, frobInnerC (X i * S) (Y j * S) = ∑ a : Fin m, ∑ b : Fin m, O₁ i a * O₂ j b * β a b
  intro i j
  rw [hXeq i, hYeq j, Finset.sum_mul, Finset.sum_mul, frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_mul, frobInnerC_smul_left, frobInnerC_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_mul, frobInnerC_smul_right]
  dsimp [β]
  ring
  simp_rw [hcomm_exp, hsym_exp]
  rw [orth_sum_bilin_invariance hO₁t hO₂t α β]
  have hanti : ∀ a b : Fin m, α b a * β b a = -(α a b * β a b)
  intro a b
  have hα : α b a = -α a b
  dsimp [α]
  rw [← neg_sub (F.T a * F.T b) (F.T b * F.T a), frobInnerC_neg_left]
  have hβ : β b a = β a b := frobInnerC_symm _ _
  rw [hα, hβ]
  ring
  have hneg : ∑ a : Fin m, ∑ b : Fin m, α a b * β a b = -(∑ a : Fin m, ∑ b : Fin m, α a b * β a b)
  refine (calc ∑ a : Fin m, ∑ b : Fin m, α a b * β a b = ∑ b : Fin m, ∑ a : Fin m, α a b * β a b := Finset.sum_comm
      _ = ∑ a : Fin m, ∑ b : Fin m, α b a * β b a := rfl
      _ = ∑ a : Fin m, ∑ b : Fin m, -(α a b * β a b) := ?_
      _ = -(∑ a : Fin m, ∑ b : Fin m, α a b * β a b) := ?_)
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hanti a b
  simp only [Finset.sum_neg_distrib]
  linarith

/-! ## Section 4 (`GLP4`). Four bases around a square, and two arithmetic consequences -/

/-- **`GLP4` (`plaq_para_sq_sum_general`).** For four orthonormal bases of the span of a frame, the sum of `GLP2` over the twelve ordered pairs of different positions is `3 c_R ‖projLie F S_p‖²`. -/
theorem plaq_para_sq_sum_general {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) (frame : Fin 4 → Fin m → Matrix (Fin d) (Fin d) ℂ) (hframe : ∀ k : Fin 4, IsOrthBasisOf F (frame k)) (S_p : Matrix (Fin d) (Fin d) ℂ) : ∑ k₁ : Fin 4, ∑ k₂ ∈ Finset.univ.erase k₁, ∑ i : Fin m, ∑ j : Fin m, ((1 / 2 : ℝ) * frobInnerC (frame k₁ i * frame k₂ j - frame k₂ j * frame k₁ i) S_p) ^ 2 = 3 * c_R * frobNormSqC (projLie F S_p) := by
  have hpair : ∀ (k₁ k₂ : Fin 4), ∑ i : Fin m, ∑ j : Fin m, ((1 / 2 : ℝ) * frobInnerC (frame k₁ i * frame k₂ j - frame k₂ j * frame k₁ i) S_p) ^ 2 = (c_R / 4) * frobNormSqC (projLie F S_p) := fun k₁ k₂ ↦ mixed_block_general F (hframe k₁) (hframe k₂) S_p
  simp_rw [hpair]
  have hcard : ∀ k₁ : Fin 4, (Finset.univ.erase k₁ : Finset (Fin 4)).card = 3
  intro k₁
  rw [Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_const, hcard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- (`grad_sq_le_para_general`) If `gradSq ≤ 24 B_tot` and `paraSq = 3 c_R B_tot` with `c_R ≥ 0`, then `c_R · gradSq ≤ 8 · paraSq`. -/
theorem grad_sq_le_para_general {c_R gradSq paraSq B_tot : ℝ} (hc : 0 ≤ c_R) (hgrad : gradSq ≤ 24 * B_tot) (hpara : paraSq = 3 * c_R * B_tot) : c_R * gradSq ≤ 8 * paraSq := by
  rw [hpara]
  nlinarith

/-- (`logDet_para_drop_general`) If `paraSq = 3 c_R B_tot` and `Λ ≠ 0`, then `-(paraSq / (4 Λ²)) = -(3 c_R / (4 Λ²)) B_tot`. -/
theorem logDet_para_drop_general {c_R Λ paraSq B_tot : ℝ} (hΛ : Λ ≠ 0) (hpara : paraSq = 3 * c_R * B_tot) : -(paraSq / (4 * Λ ^ 2)) = -(3 * c_R / (4 * Λ ^ 2)) * B_tot := by
  rw [hpara]
  field_simp [hΛ]

end
end Aperanton.GeneralSimpleLieParaSplit4D
