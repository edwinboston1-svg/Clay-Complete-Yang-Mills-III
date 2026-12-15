/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.LatticeGaugeModel4D
import Aperanton.GeneralSimpleLieParaSplit4D

/-!
# The curl form of a field of turns on the whole box, two frames, and the commutators with a frame

Namespace `Aperanton.WeitzenbockSplitAndHaarJacobian4D`.

## What it proves
* `WCR1` (`exact_lattice_weitzenbock_bochner_split`, `bochnerForm_nonneg`,
  `wilsonHessMatWeitz_isSymm`, `wilsonHessMatWeitz_lorentzOffDiag`,
  `trace_lorentzBlockDiag_mul_weitzenbock_eq_zero`, `wilsonHessMatWeitz_abelian_eq_zero`). On a
  periodic box of four dimensions take a field `U` of unitary matrices on the links and a field
  `X` of matrices on the links. Write `X̃ (x, μ) = U (x, μ) X (x, μ) U (x, μ)ᴴ` for the direction
  of a link seen at its first site. At a plaquette with corner `x` in the plane `μ < ν`, with
  holonomy `U_p` and `Ad Z = U_p Z U_pᴴ`, the four transported directions are `A₁ = X̃ (x, μ)`,
  `A₂ = U (x, μ) X̃ (x + e_μ, ν) U (x, μ)ᴴ`, `A₃ = U (x, ν) X̃ (x + e_ν, μ) U (x, ν)ᴴ` and
  `A₄ = X̃ (x, ν)`. With the four forms
  `totalCurlForm = ∑ p, ‖(A₁ - Ad A₃) + (A₂ - Ad A₄)‖²`,
  `covGaugeFixForm = ∑ x, ‖∑ α, (X̃ (x, α) - X (x - e_α, α))‖²`,
  `bochnerForm = ∑ x μ, ‖X̃ (x, μ) - X (x - e_μ, μ)‖² + ∑ p, (‖A₁ - Ad A₃‖² + ‖A₂ - Ad A₄‖²)`,
  `weitzenbockForm = ∑ p, 2 ⟨A₁, A₄ - Ad A₄⟩`,
  the identity `totalCurlForm U X + covGaugeFixForm U X = bochnerForm U X + weitzenbockForm U X`
  holds for every `U` and every `X`. The Bochner form is a sum of squares. The matrix
  `wilsonHessMatWeitz U T` of the Weitzenböck form on the pairs (link, generator `T_a`) is
  symmetric; its entries between two links of the same direction are zero; its trace against
  every matrix whose entries between links of different directions vanish is zero; and it is
  the zero matrix when every holonomy commutes with every transported generator.
* `WCR1b` (`flat_feynman_gauge_eq_four_scalar_laplacians`). At the flat field `U = 1` the
  Weitzenböck form is zero and
  `totalCurlForm 1 X + covGaugeFixForm 1 X = ∑ μ α x, ‖X (x + e_α, μ) - X (x, μ)‖²`: one copy of
  the form of the scalar lattice Laplacian for each of the four components.
* `GLP5` (`so3BasisFast_orth`, `so3BasisFast_comm_all`, `so3LieSubalgebraFrameFast`,
  `u1LieSubalgebraFrame`). The three antisymmetric `3 × 3` matrices with entries `±1/√2` are a
  frame of a Lie subalgebra in the sense of root 1343 with the constant `1`: orthonormal, with
  `[T_0, T_1] = -(1/√2) T_2` and its cyclic images. The one matrix `(i)` is a frame with the
  constant `0`.
* `HJC` (`frobInnerC_comm_cyclic`, `frobInnerC_ad_skew`, `sum_frobNormSq_ad_and_trace_ad_sq`).
  For skew-Hermitian matrices `⟨[A, B], C⟩ = ⟨[C, A], B⟩` and `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩`. For a
  frame `F` of a Lie subalgebra with the constant `c_R` and `X = ∑ c, x_c T_c` in its real
  span: `∑ a, ‖[X, T_a]‖² = c_R ‖X‖²`, and `∑ a, ⟨[X, [X, T_a]], T_a⟩ = -c_R ‖X‖²`, which is the
  trace of `ad_X ∘ ad_X` on the span; hence `(1/24) ∑ a, ⟨[X, [X, T_a]], T_a⟩ = -(c_R/24) ‖X‖²`.
* `MEQ` (`history_C3_to_C7_multi_equilibrium_general`, `two_equilibria_witness_log_two`). For a
  real symmetric matrix `M ≠ 0` on a finite nonempty set, with no sign condition on its
  entries, and `Z n = Tr (M ^ n)`: there are a real `L` and a real `d ≥ 1` such that, with
  `p n = Z n e ^ (-n L)` and `D n = 2 log Z n - log Z (2 n)`: `p (2 (m + 1))` falls with `m`, is
  at least `d`, and tends to `d`; for `t = 2 (m + 1)` and every `k`,
  `log p t = ∑ j < k, D (2 ^ j t) / 2 ^ (j + 1) + log p (2 ^ k t) / 2 ^ k`; and for
  `t = 2 (m + 1)`, `p (2 t) - d ≤ (p t - d) ^ 2` and
  `D t = log d + 2 log (1 + (p t - d) / d) - log (1 + (p (2 t) - d) / d)`. Here `e ^ L` is the
  largest absolute value of an eigenvalue of `M` and `d` the number of eigenvalues that attain
  it. For the identity matrix on two points, `2 log Z t - log Z (2 t) = log 2` at every `t`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.WeitzenbockSplitAndHaarJacobian4D
open Filter Set Topology Finset
open scoped BigOperators Matrix ComplexConjugate
open Aperanton.LatticeGaugeModel4D
open Aperanton.GeneralSimpleLieParaSplit4D

noncomputable section

/-! ## Section 1 (`WCR1`). The curl form and the gauge-fixing form are the Bochner form and the Weitzenböck form -/

section LatticeWeitzenbock

/-- Forward lattice step `x ↦ x + e_μ` on `Site4D N`. -/
def stepFwd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) (μ : Fin 4) : Site4D N := Function.update x μ (x μ + 1)

/-- Backward lattice step `x ↦ x - e_μ` on `Site4D N`. -/
def stepBwd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) (μ : Fin 4) : Site4D N := Function.update x μ (x μ - 1)
lemma stepFwd_stepBwd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) (μ : Fin 4) : stepFwd (stepBwd x μ) μ = x := by
  funext ν
  by_cases h : ν = μ <;> simp [stepFwd, stepBwd, h]
lemma stepBwd_stepFwd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) (μ : Fin 4) : stepBwd (stepFwd x μ) μ = x := by
  funext ν
  by_cases h : ν = μ <;> simp [stepFwd, stepBwd, h]
lemma stepFwd_comm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) (μ ν : Fin 4) : stepFwd (stepFwd x μ) ν = stepFwd (stepFwd x ν) μ := by
  by_cases hμν : μ = ν
  · subst hμν
    rfl
  · unfold stepFwd
    rw [Function.update_of_ne (Ne.symm hμν), Function.update_of_ne hμν]
    exact Function.update_comm hμν _ _ _

/-- Equivalence of `Site4D N` given by shifting along direction `μ`. -/
def stepFwdEquiv {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4) : Site4D N ≃ Site4D N where
  toFun x := stepFwd x μ
  invFun x := stepBwd x μ
  left_inv x := stepBwd_stepFwd x μ
  right_inv x := stepFwd_stepBwd x μ
lemma sum_stepFwd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {α : Type*} [AddCommMonoid α] (μ : Fin 4) (f : Site4D N → α) : ∑ x : Site4D N, f (stepFwd x μ) = ∑ x : Site4D N, f x := Equiv.sum_comp (stepFwdEquiv μ) f
lemma frobInnerC_sub_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : frobInnerC (A - B) C = frobInnerC A C - frobInnerC B C := by
  unfold frobInnerC
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
lemma frobInnerC_sub_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A (B - C) = frobInnerC A B - frobInnerC A C := by
  unfold frobInnerC
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
lemma frobNormSqC_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormSqC A := by
  unfold frobNormSqC frobInnerC
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have h : (star (A j i) * A j i).re = Complex.normSq (A j i) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [h]
  exact Complex.normSq_nonneg _
lemma frobNormSqC_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobNormSqC (A + B) = frobNormSqC A + frobNormSqC B + 2 * frobInnerC A B := by
  unfold frobNormSqC
  rw [frobInnerC_add_left, frobInnerC_add_right, frobInnerC_add_right, frobInnerC_symm B A]
  ring
lemma frobNormSqC_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobNormSqC (A - B) = frobNormSqC (B - A) := by
  unfold frobNormSqC
  rw [frobInnerC_sub_left, frobInnerC_sub_right, frobInnerC_sub_right, frobInnerC_sub_left, frobInnerC_sub_right, frobInnerC_sub_right, frobInnerC_symm B A]
  ring

/-- Plaquette holonomy `U_p = U(x, μ) U(x + e_μ, ν) U(x + e_ν, μ)⁻¹ U(x, ν)⁻¹`. -/
def plaqHol {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) : Matrix.unitaryGroup (Fin d) ℂ := U (x, μ) * U (stepFwd x μ, ν) * (U (stepFwd x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Left-transported link field `Xtilde(x, μ) = U(x, μ) X(x, μ) U(x, μ)ᴴ` sitting at `x`. -/
def Xtilde {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (e : Link4D N) : Matrix (Fin d) (Fin d) ℂ := (U e).1 * X e * (U e).1ᴴ

/-- Incoming parallel-transported field `b(x, α) = U(x - e_α, α)ᴴ Xtilde(x - e_α, α) U(x - e_α, α)`. -/
def incomingField {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (α : Fin 4) : Matrix (Fin d) (Fin d) ℂ := (U (stepBwd x α, α)).1ᴴ * Xtilde U X (stepBwd x α, α) * (U (stepBwd x α, α)).1
lemma incomingField_stepFwd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (α : Fin 4) : incomingField U X (stepFwd x α) α = X (x, α) := by
  have hVu : (U (x, α)).1ᴴ * (U (x, α)).1 = 1
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (U (x, α))
  unfold incomingField Xtilde
  rw [stepBwd_stepFwd]
  refine (calc (U (x, α)).1ᴴ * ((U (x, α)).1 * X (x, α) * (U (x, α)).1ᴴ) * (U (x, α)).1 = ((U (x, α)).1ᴴ * (U (x, α)).1) * X (x, α) * ((U (x, α)).1ᴴ * (U (x, α)).1) := ?_
      _ = X (x, α) := ?_)
  simp only [Matrix.mul_assoc]
  rw [hVu, Matrix.one_mul, Matrix.mul_one]

/-- Exact lattice covariant divergence `(d_U^* Xtilde)(x) = ∑ α, (Xtilde(x, α) - b(x, α))`. -/
def covDiv {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) : Matrix (Fin d) (Fin d) ℂ := ∑ α : Fin 4, (Xtilde U X (x, α) - incomingField U X x α)

/-- Covariant gauge-fixing quadratic form `∑ x, ‖(d_U^* Xtilde)(x)‖_F²`. -/
def covGaugeFixForm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ x : Site4D N, frobNormSqC (covDiv U X x)

/-- Transported link fields `A₁, A₂, A₃, A₄` at plaquette corner `x`. -/
def plaqA1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ _ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ := Xtilde U X (x, μ)
def plaqA2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ := (U (x, μ)).1 * Xtilde U X (stepFwd x μ, ν) * (U (x, μ)).1ᴴ
def plaqA3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ := (U (x, ν)).1 * Xtilde U X (stepFwd x ν, μ) * (U (x, ν)).1ᴴ
def plaqA4 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (_μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ := Xtilde U X (x, ν)

/-- Adjoint conjugation `Ad_{U_p}(Z) = U_p Z U_pᴴ` by the plaquette holonomy. -/
def adPlaq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (Z : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := (plaqHol U x μ ν).1 * Z * (plaqHol U x μ ν).1ᴴ

/-- Exact plaquette curl in left-transported coordinates. -/
def plaqCurlTrans {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ := (plaqA1 U X x μ ν - adPlaq U x μ ν (plaqA3 U X x μ ν)) + (plaqA2 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν))

/-- Total Wilson curl quadratic form summed over all plaquettes `(x, μ < ν)`. -/
def totalCurlForm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, frobNormSqC (plaqCurlTrans U X x μ ν)

/-- The Bochner form: the sum, over the sites, the components `μ` and the directions `α`, of the squared covariant difference of the `μ` component along `α`. -/
def bochnerForm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := (∑ x : Site4D N, ∑ μ : Fin 4, frobNormSqC (Xtilde U X (x, μ) - incomingField U X x μ)) + ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, (frobNormSqC (plaqA1 U X x μ ν - adPlaq U x μ ν (plaqA3 U X x μ ν)) + frobNormSqC (plaqA2 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν)))

/-- The Weitzenböck form `∑_{x, μ < ν} 2 ⟨A₁, (1 - Ad_{U_p}) A₄⟩`: it couples the components of two different directions through the holonomy of the plaquette. -/
def weitzenbockForm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, 2 * frobInnerC (plaqA1 U X x μ ν) (plaqA4 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν))
lemma bochnerForm_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ bochnerForm U X := by
  unfold bochnerForm
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (frobNormSqC_nonneg _) (frobNormSqC_nonneg _))

/-- **`WCR1` (`exact_lattice_weitzenbock_bochner_split`).** On every periodic box of four dimensions, for every field `U` of unitary matrices on the links and every field `X` of matrices on the links, `totalCurlForm U X + covGaugeFixForm U X = bochnerForm U X + weitzenbockForm U X`. -/
theorem exact_lattice_weitzenbock_bochner_split {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : totalCurlForm U X + covGaugeFixForm U X = bochnerForm U X + weitzenbockForm U X := by
  have hgf_site : ∀ x : Site4D N, frobNormSqC (covDiv U X x) = (∑ μ : Fin 4, frobNormSqC (Xtilde U X (x, μ) - incomingField U X x μ)) + ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, 2 * frobInnerC (Xtilde U X (x, μ) - incomingField U X x μ) (Xtilde U X (x, ν) - incomingField U X x ν)
  intro x
  let g : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun α ↦ Xtilde U X (x, α) - incomingField U X x α
  change frobNormSqC (∑ α : Fin 4, g α) = (∑ μ : Fin 4, frobNormSqC (g μ)) + ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, 2 * frobInnerC (g μ) (g ν)
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  have hIoi0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [hIoi0, hIoi1, hIoi2, hIoi3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, Fin.reduceEq, or_self, not_false_eq_true]
  rw [frobNormSqC_add, frobNormSqC_add, frobNormSqC_add]
  simp only [frobInnerC_add_left]
  ring
  have hgf_sum : covGaugeFixForm U X = (∑ x : Site4D N, ∑ μ : Fin 4, frobNormSqC (Xtilde U X (x, μ) - incomingField U X x μ)) + ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, 2 * frobInnerC (Xtilde U X (x, μ) - incomingField U X x μ) (Xtilde U X (x, ν) - incomingField U X x ν)
  unfold covGaugeFixForm
  simp_rw [hgf_site, Finset.sum_add_distrib]
  have hcorner : ∀ (μ ν : Fin 4), (∑ x : Site4D N, 2 * frobInnerC (Xtilde U X (x, μ) - incomingField U X x μ) (Xtilde U X (x, ν) - incomingField U X x ν)) = ∑ x : Site4D N, (2 * frobInnerC (plaqA1 U X x μ ν) (plaqA4 U X x μ ν) - 2 * frobInnerC (plaqA1 U X x μ ν) (plaqA2 U X x μ ν) - 2 * frobInnerC (plaqA3 U X x μ ν) (plaqA4 U X x μ ν) + 2 * frobInnerC (adPlaq U x μ ν (plaqA3 U X x μ ν)) (plaqA2 U X x μ ν))
  intro μ ν
  have hsplit : ∀ x : Site4D N, 2 * frobInnerC (Xtilde U X (x, μ) - incomingField U X x μ) (Xtilde U X (x, ν) - incomingField U X x ν) = 2 * frobInnerC (Xtilde U X (x, μ)) (Xtilde U X (x, ν)) - 2 * frobInnerC (incomingField U X x μ) (Xtilde U X (x, ν)) - 2 * frobInnerC (Xtilde U X (x, μ)) (incomingField U X x ν) + 2 * frobInnerC (incomingField U X x μ) (incomingField U X x ν)
  intro x
  rw [frobInnerC_sub_left, frobInnerC_sub_right, frobInnerC_sub_right]
  ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ x : Site4D N, 2 * frobInnerC (Xtilde U X (x, μ)) (Xtilde U X (x, ν))) = ∑ x : Site4D N, 2 * frobInnerC (plaqA1 U X x μ ν) (plaqA4 U X x μ ν) := rfl
  have ht2 : (∑ x : Site4D N, 2 * frobInnerC (incomingField U X x μ) (Xtilde U X (x, ν))) = ∑ x : Site4D N, 2 * frobInnerC (plaqA1 U X x μ ν) (plaqA2 U X x μ ν)
  rw [← sum_stepFwd μ (fun x ↦ 2 * frobInnerC (incomingField U X x μ) (Xtilde U X (x, ν)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [incomingField_stepFwd]
  have hconj := frobInnerC_conj_unitary (U (x, μ)) (X (x, μ)) (Xtilde U X (stepFwd x μ, ν))
  change 2 * frobInnerC (X (x, μ)) (Xtilde U X (stepFwd x μ, ν)) = 2 * frobInnerC (Xtilde U X (x, μ)) (plaqA2 U X x μ ν)
  rw [← hconj]
  rfl
  have ht3 : (∑ x : Site4D N, 2 * frobInnerC (Xtilde U X (x, μ)) (incomingField U X x ν)) = ∑ x : Site4D N, 2 * frobInnerC (plaqA3 U X x μ ν) (plaqA4 U X x μ ν)
  rw [← sum_stepFwd ν (fun x ↦ 2 * frobInnerC (Xtilde U X (x, μ)) (incomingField U X x ν))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [incomingField_stepFwd]
  have hconj := frobInnerC_conj_unitary (U (x, ν)) (Xtilde U X (stepFwd x ν, μ)) (X (x, ν))
  change 2 * frobInnerC (Xtilde U X (stepFwd x ν, μ)) (X (x, ν)) = 2 * frobInnerC (plaqA3 U X x μ ν) (Xtilde U X (x, ν))
  rw [← hconj]
  rfl
  have ht4 : (∑ x : Site4D N, 2 * frobInnerC (incomingField U X x μ) (incomingField U X x ν)) = ∑ x : Site4D N, 2 * frobInnerC (adPlaq U x μ ν (plaqA3 U X x μ ν)) (plaqA2 U X x μ ν)
  rw [← sum_stepFwd μ (fun x ↦ 2 * frobInnerC (incomingField U X x μ) (incomingField U X x ν)), ← sum_stepFwd ν (fun x ↦ 2 * frobInnerC (incomingField U X (stepFwd x μ) μ) (incomingField U X (stepFwd x μ) ν))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : incomingField U X (stepFwd (stepFwd x ν) μ) μ = X (stepFwd x ν, μ) := incomingField_stepFwd U X (stepFwd x ν) μ
  have h2 : incomingField U X (stepFwd (stepFwd x ν) μ) ν = X (stepFwd x μ, ν)
  rw [stepFwd_comm]
  exact incomingField_stepFwd U X (stepFwd x μ) ν
  rw [h1, h2]
  let W₂ : Matrix.unitaryGroup (Fin d) ℂ := U (x, μ) * U (stepFwd x μ, ν)
  have hconj := frobInnerC_conj_unitary W₂ (X (stepFwd x ν, μ)) (X (stepFwd x μ, ν))
  have hL : W₂.1 * X (stepFwd x ν, μ) * W₂.1ᴴ = adPlaq U x μ ν (plaqA3 U X x μ ν)
  have hunit_inv : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, (V⁻¹).1 = V.1ᴴ
  intro V
  simp [Matrix.star_eq_conjTranspose]
  have hunit_self : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, V.1ᴴ * V.1 = 1
  intro V
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  unfold adPlaq plaqA3 plaqHol Xtilde
  simp only [W₂, Submonoid.coe_mul, hunit_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hU4 : (U (x, ν)).1ᴴ * (U (x, ν)).1 = 1 := hunit_self (U (x, ν))
  have hU3 : (U (stepFwd x ν, μ)).1ᴴ * (U (stepFwd x ν, μ)).1 = 1 := hunit_self (U (stepFwd x ν, μ))
  have hE : ∀ Z : Matrix (Fin d) (Fin d) ℂ, (U (x, ν)).1ᴴ * ((U (x, ν)).1 * Z) = Z := fun Z ↦ by rw [← Matrix.mul_assoc, hU4, Matrix.one_mul]
  have hC : ∀ Z : Matrix (Fin d) (Fin d) ℂ, (U (stepFwd x ν, μ)).1ᴴ * ((U (stepFwd x ν, μ)).1 * Z) = Z := fun Z ↦ by rw [← Matrix.mul_assoc, hU3, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hE, hC]
  have hR : W₂.1 * X (stepFwd x μ, ν) * W₂.1ᴴ = plaqA2 U X x μ ν
  unfold plaqA2 Xtilde
  simp only [W₂, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← hconj, hL, hR]
  rw [ht1, ht2, ht3, ht4]
  have hcurl_plaq : ∀ (x : Site4D N) (μ ν : Fin 4), frobNormSqC (plaqCurlTrans U X x μ ν) = frobNormSqC (plaqA1 U X x μ ν - adPlaq U x μ ν (plaqA3 U X x μ ν)) + frobNormSqC (plaqA2 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν)) + 2 * frobInnerC (plaqA1 U X x μ ν) (plaqA2 U X x μ ν) + 2 * frobInnerC (plaqA3 U X x μ ν) (plaqA4 U X x μ ν) - 2 * frobInnerC (plaqA1 U X x μ ν) (adPlaq U x μ ν (plaqA4 U X x μ ν)) - 2 * frobInnerC (adPlaq U x μ ν (plaqA3 U X x μ ν)) (plaqA2 U X x μ ν)
  intro x μ ν
  unfold plaqCurlTrans
  rw [frobNormSqC_add, frobInnerC_sub_left, frobInnerC_sub_right, frobInnerC_sub_right]
  have had : frobInnerC (adPlaq U x μ ν (plaqA3 U X x μ ν)) (adPlaq U x μ ν (plaqA4 U X x μ ν)) = frobInnerC (plaqA3 U X x μ ν) (plaqA4 U X x μ ν) := frobInnerC_conj_unitary (plaqHol U x μ ν) (plaqA3 U X x μ ν) (plaqA4 U X x μ ν)
  rw [had]
  ring
  rw [hgf_sum]
  unfold totalCurlForm bochnerForm weitzenbockForm
  have hswap : ∀ f : Site4D N → Fin 4 → Fin 4 → ℝ, (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, f x μ ν) = ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, ∑ x : Site4D N, f x μ ν
  intro f
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
  rw [hswap, hswap, hswap, hswap]
  have hcancel : (∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, ∑ x : Site4D N, frobNormSqC (plaqCurlTrans U X x μ ν)) + (∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, ∑ x : Site4D N, 2 * frobInnerC (Xtilde U X (x, μ) - incomingField U X x μ) (Xtilde U X (x, ν) - incomingField U X x ν)) = (∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, ∑ x : Site4D N, (frobNormSqC (plaqA1 U X x μ ν - adPlaq U x μ ν (plaqA3 U X x μ ν)) + frobNormSqC (plaqA2 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν)))) + (∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, ∑ x : Site4D N, 2 * frobInnerC (plaqA1 U X x μ ν) (plaqA4 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν)))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hcorner μ ν, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hcurl_plaq x μ ν, frobInnerC_sub_right]
  ring
  linarith

/-- The symmetric bilinear form of the Weitzenböck form on two fields on the links. -/
def weitzenbockBilin {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (X Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, (frobInnerC (plaqA1 U X x μ ν) (plaqA4 U Y x μ ν - adPlaq U x μ ν (plaqA4 U Y x μ ν)) + frobInnerC (plaqA1 U Y x μ ν) (plaqA4 U X x μ ν - adPlaq U x μ ν (plaqA4 U X x μ ν)))

/-- The matrix of the Weitzenböck form on the pairs (link, generator `T_a`). -/
def wilsonHessMatWeitz {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ) : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ := Matrix.of fun i j ↦ weitzenbockBilin U (fun e ↦ if e = i.1 then T i.2 else 0) (fun e ↦ if e = j.1 then T j.2 else 0)
theorem wilsonHessMatWeitz_isSymm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ) : (wilsonHessMatWeitz U T).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, wilsonHessMatWeitz, Matrix.of_apply, weitzenbockBilin]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ add_comm _ _

/-- Every entry of `wilsonHessMatWeitz U T` between two links of the same direction is zero. -/
theorem wilsonHessMatWeitz_lorentzOffDiag {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (x y : Site4D N) (μ ν : Fin 4) (hμν : μ = ν) (a b : Fin m) : wilsonHessMatWeitz U T ((x, μ), a) ((y, ν), b) = 0 := by
  subst hμν
  unfold wilsonHessMatWeitz weitzenbockBilin
  simp only [Matrix.of_apply]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
  have hαβ : α ≠ β := (Finset.mem_Ioi.mp hβ).ne
  by_cases hα : α = μ
  subst hα
  have hβμ : β ≠ α := hαβ.symm
  have hA4_1 : plaqA4 U (fun e ↦ if e = (y, α) then T b else 0) z α β = 0
  simp [plaqA4, Xtilde, hβμ]
  have hA4_2 : plaqA4 U (fun e ↦ if e = (x, α) then T a else 0) z α β = 0
  simp [plaqA4, Xtilde, hβμ]
  simp [hA4_1, hA4_2, adPlaq, frobInnerC]
  have hA1_1 : plaqA1 U (fun e ↦ if e = (x, μ) then T a else 0) z α β = 0
  simp [plaqA1, Xtilde, hα]
  have hA1_2 : plaqA1 U (fun e ↦ if e = (y, μ) then T b else 0) z α β = 0
  simp [plaqA1, Xtilde, hα]
  simp [hA1_1, hA1_2, frobInnerC]

/-- For every matrix `D` whose entries between links of different directions vanish, `Tr (D * wilsonHessMatWeitz U T) = 0`. -/
theorem trace_lorentzBlockDiag_mul_weitzenbock_eq_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ) (hD : ∀ (x y : Site4D N) (μ ν : Fin 4), μ ≠ ν → ∀ (a b : Fin m), D ((x, μ), a) ((y, ν), b) = 0) : Matrix.trace (D * wilsonHessMatWeitz U T) = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases i with ⟨⟨x, μ⟩, a⟩
  rcases j with ⟨⟨y, ν⟩, b⟩
  by_cases hμν : μ = ν
  rw [wilsonHessMatWeitz_lorentzOffDiag U T y x ν μ hμν.symm b a, mul_zero]
  rw [hD x y μ ν hμν a b, zero_mul]

/-- If every plaquette holonomy commutes with every transported generator `U_e T_a U_eᴴ`, then `wilsonHessMatWeitz U T = 0`. -/
theorem wilsonHessMatWeitz_abelian_eq_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ (x : Site4D N) (μ ν : Fin 4) (e : Link4D N) (a : Fin m), (plaqHol U x μ ν).1 * ((U e).1 * T a * (U e).1ᴴ) = ((U e).1 * T a * (U e).1ᴴ) * (plaqHol U x μ ν).1) : wilsonHessMatWeitz U T = 0 := by
  have hunit_self : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, V.1 * V.1ᴴ = 1
  intro V
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  have had_id : ∀ (x y : Site4D N) (μ ν α : Fin 4) (a : Fin m), adPlaq U x μ ν (plaqA4 U (fun e ↦ if e = (y, α) then T a else 0) x μ ν) = plaqA4 U (fun e ↦ if e = (y, α) then T a else 0) x μ ν
  intro x y μ ν α a
  unfold adPlaq plaqA4 Xtilde
  by_cases h : (x, ν) = (y, α)
  simp only [h, ↓reduceIte]
  rw [hcomm x μ ν (y, α) a, Matrix.mul_assoc, hunit_self (plaqHol U x μ ν), Matrix.mul_one]
  simp [h]
  ext i j
  rcases i with ⟨⟨x, μ⟩, a⟩
  rcases j with ⟨⟨y, ν⟩, b⟩
  unfold wilsonHessMatWeitz weitzenbockBilin
  simp only [Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  rw [had_id z y α β ν b, had_id z x α β μ a, sub_self, sub_self]
  simp [frobInnerC]

/-! ## Section 2 (`WCR1b`). At the flat field: four copies of the scalar Laplacian -/

/-- The flat field `U = 1` on the links. -/
def unitConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} : Link4D N → Matrix.unitaryGroup (Fin d) ℂ := fun _ ↦ 1

/-- **`WCR1b` (`flat_feynman_gauge_eq_four_scalar_laplacians`).** At the flat field the Weitzenböck form is zero and `totalCurlForm 1 X + covGaugeFixForm 1 X = ∑ μ α x, ‖X (x + e_α, μ) - X (x, μ)‖²`: one copy of the form of the scalar lattice Laplacian for each of the four components. -/
theorem flat_feynman_gauge_eq_four_scalar_laplacians {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : weitzenbockForm (unitConfig (N := N) (d := d)) X = 0 ∧ totalCurlForm (unitConfig (N := N) (d := d)) X + covGaugeFixForm (unitConfig (N := N) (d := d)) X = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ x : Site4D N, frobNormSqC (X (stepFwd x α, μ) - X (x, μ)) := by
  have h1_coe : ((1 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 1 := rfl
  have hXtilde : ∀ e : Link4D N, Xtilde (unitConfig (N := N) (d := d)) X e = X e
  intro e
  simp [Xtilde, unitConfig]
  have hinc : ∀ x α, incomingField (unitConfig (N := N) (d := d)) X x α = X (stepBwd x α, α)
  intro x α
  simp [incomingField, hXtilde, unitConfig]
  have hhol : ∀ x μ ν, plaqHol (unitConfig (N := N) (d := d)) x μ ν = 1
  intro x μ ν
  simp [plaqHol, unitConfig]
  have had : ∀ x μ ν Z, adPlaq (unitConfig (N := N) (d := d)) x μ ν Z = Z
  intro x μ ν Z
  simp [adPlaq, hhol]
  have hweitz0 : weitzenbockForm (unitConfig (N := N) (d := d)) X = 0
  unfold weitzenbockForm
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [had, sub_self]
  simp [frobInnerC]
  refine ⟨hweitz0, ?_⟩
  rw [exact_lattice_weitzenbock_bochner_split, hweitz0, add_zero]
  unfold bochnerForm plaqA1 plaqA2 plaqA3 plaqA4
  simp_rw [had, hXtilde, hinc]
  simp only [unitConfig, h1_coe, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hdiag : (∑ x : Site4D N, ∑ μ : Fin 4, frobNormSqC (X (x, μ) - X (stepBwd x μ, μ))) = ∑ μ : Fin 4, ∑ x : Site4D N, frobNormSqC (X (stepFwd x μ, μ) - X (x, μ))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← sum_stepFwd μ (fun x ↦ frobNormSqC (X (x, μ) - X (stepBwd x μ, μ)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [stepBwd_stepFwd]
  let F : Fin 4 → Fin 4 → ℝ := fun μ α ↦ ∑ x : Site4D N, frobNormSqC (X (stepFwd x α, μ) - X (x, μ))
  have hoff : (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, (frobNormSqC (X (x, μ) - X (stepFwd x ν, μ)) + frobNormSqC (X (stepFwd x μ, ν) - X (x, ν)))) = (∑ μ : Fin 4, ∑ α ∈ Finset.Ioi μ, F μ α) + ∑ μ : Fin 4, ∑ α ∈ Finset.Iio μ, F μ α
  simp_rw [Finset.sum_add_distrib]
  have hswap1 : (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, frobNormSqC (X (x, μ) - X (stepFwd x ν, μ))) = ∑ μ : Fin 4, ∑ α ∈ Finset.Ioi μ, F μ α
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun x _ ↦ frobNormSqC_sub_comm _ _
  have hswap2 : (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, frobNormSqC (X (stepFwd x μ, ν) - X (x, ν))) = ∑ μ : Fin 4, ∑ α ∈ Finset.Iio μ, F μ α
  rw [Finset.sum_comm]
  have h1 : (∑ α : Fin 4, ∑ x : Site4D N, ∑ β ∈ Finset.Ioi α, frobNormSqC (X (stepFwd x α, β) - X (x, β))) = ∑ α : Fin 4, ∑ β ∈ Finset.Ioi α, F β α
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  rw [h1]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hIoi0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have hIio0 : Finset.Iio (0 : Fin 4) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 4) = {0} := by decide
  have hIio2 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
  have hIio3 : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by decide
  rw [hIoi0, hIoi1, hIoi2, hIoi3, hIio0, hIio1, hIio2, hIio3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, Fin.reduceEq, or_self, not_false_eq_true]
  ring
  rw [hswap1, hswap2]
  rw [hdiag, hoff]
  change (∑ μ : Fin 4, F μ μ) + ((∑ μ : Fin 4, ∑ α ∈ Finset.Ioi μ, F μ α) + ∑ μ : Fin 4, ∑ α ∈ Finset.Iio μ, F μ α) = ∑ μ : Fin 4, ∑ α : Fin 4, F μ α
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hpart : ∀ μ : Fin 4, F μ μ + ((∑ α ∈ Finset.Ioi μ, F μ α) + ∑ α ∈ Finset.Iio μ, F μ α) = ∑ α : Fin 4, F μ α
  intro μ
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have g0 : Finset.Iio (0 : Fin 4) = ∅ := by decide
  have g1 : Finset.Iio (1 : Fin 4) = {0} := by decide
  have g2 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
  have g3 : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by decide
  rw [Fin.sum_univ_four]
  rcases (by decide : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) μ with rfl | rfl | rfl | rfl <;> simp only [h0, h1, h2, h3, g0, g1, g2, g3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, Fin.reduceEq, or_self, not_false_eq_true] <;> ring
  exact hpart μ
end LatticeWeitzenbock

/-! ## Section 3 (`GLP5`). The frames of `so(3)` and of `u(1)` -/

section FastSimpleWitnesses

/-- Three antisymmetric `3 × 3` matrices with entries `±1/√2`: an orthonormal basis of `so(3)` inside the skew-Hermitian matrices. -/
def so3BasisFast (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); match a with | 0 => !![0, 0, 0; 0, 0, s; 0, -s, 0] | 1 => !![0, 0, -s; 0, 0, 0; s, 0, 0] | 2 => !![0, s, 0; -s, 0, 0; 0, 0, 0]
lemma one_div_sqrt_two_sq_fast : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  linarith
lemma so3BasisFast_orth (a b : Fin 3) : frobInnerC (so3BasisFast a) (so3BasisFast b) = if a = b then 1 else 0 := by
  have hs := one_div_sqrt_two_sq_fast
  unfold so3BasisFast
  generalize (1 / Real.sqrt 2 : ℝ) = r at hs ⊢
  fin_cases a <;> fin_cases b <;> simp [frobInnerC, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;> linarith
lemma so3BasisFast_comm_01 : so3BasisFast 0 * so3BasisFast 1 - so3BasisFast 1 * so3BasisFast 0 = ((-(1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3BasisFast]
lemma so3BasisFast_comm_12 : so3BasisFast 1 * so3BasisFast 2 - so3BasisFast 2 * so3BasisFast 1 = ((-(1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3BasisFast]
lemma so3BasisFast_comm_20 : so3BasisFast 2 * so3BasisFast 0 - so3BasisFast 0 * so3BasisFast 2 = ((-(1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3BasisFast]
lemma so3BasisFast_comm_all (a b : Fin 3) : so3BasisFast a * so3BasisFast b - so3BasisFast b * so3BasisFast a = if a = 0 ∧ b = 1 then ((-(1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 2 else if a = 1 ∧ b = 0 then (((1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 2 else if a = 1 ∧ b = 2 then ((-(1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 0 else if a = 2 ∧ b = 1 then (((1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 0 else if a = 2 ∧ b = 0 then ((-(1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 1 else if a = 0 ∧ b = 2 then (((1 / Real.sqrt 2 : ℝ) : ℂ)) • so3BasisFast 1 else 0 := by
  fin_cases a <;> fin_cases b
  simp
  simpa using so3BasisFast_comm_01
  have h := congrArg Neg.neg so3BasisFast_comm_20
  simpa [neg_sub, neg_smul] using h
  have h := congrArg Neg.neg so3BasisFast_comm_01
  simpa [neg_sub, neg_smul] using h
  simp
  simpa using so3BasisFast_comm_12
  simpa using so3BasisFast_comm_20
  have h := congrArg Neg.neg so3BasisFast_comm_12
  simpa [neg_sub, neg_smul] using h
  simp

/-- **`GLP5` (`so3LieSubalgebraFrameFast`).** The three matrices `so3BasisFast` are a frame of a Lie subalgebra in the sense of root 1343 with the constant `1`: skew-Hermitian, orthonormal, with `[T_0, T_1] = -(1/√2) T_2` and its cyclic images, and `∑ a b, ⟨[T_a, T_b], T_c⟩ ⟨[T_a, T_b], T_e⟩` equal to `1` for `c = e` and to `0` otherwise. -/
def so3LieSubalgebraFrameFast : LieSubalgebraFrame 3 3 1 where
  T := so3BasisFast
  skew a := by
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [so3BasisFast, Matrix.conjTranspose_apply]
  orth := so3BasisFast_orth
  comm_closed a b := by
    refine ⟨fun c ↦ if a = 0 ∧ b = 1 then (if c = 2 then -(1 / Real.sqrt 2) else 0) else if a = 1 ∧ b = 0 then (if c = 2 then 1 / Real.sqrt 2 else 0) else if a = 1 ∧ b = 2 then (if c = 0 then -(1 / Real.sqrt 2) else 0) else if a = 2 ∧ b = 1 then (if c = 0 then 1 / Real.sqrt 2 else 0) else if a = 2 ∧ b = 0 then (if c = 1 then -(1 / Real.sqrt 2) else 0) else if a = 0 ∧ b = 2 then (if c = 1 then 1 / Real.sqrt 2 else 0) else 0, ?_⟩
    rw [so3BasisFast_comm_all a b, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp
  killing_bilin c e := by
    have hs := one_div_sqrt_two_sq_fast
    have k01 := so3BasisFast_comm_01
    have k12 := so3BasisFast_comm_12
    have k20 := so3BasisFast_comm_20
    have k10 : so3BasisFast 1 * so3BasisFast 0 - so3BasisFast 0 * so3BasisFast 1 = (((1 / Real.sqrt 2 : ℝ)) : ℂ) • so3BasisFast 2 := by
      rw [← neg_sub, k01, neg_smul, neg_neg]
    have k21 : so3BasisFast 2 * so3BasisFast 1 - so3BasisFast 1 * so3BasisFast 2 = (((1 / Real.sqrt 2 : ℝ)) : ℂ) • so3BasisFast 0 := by
      rw [← neg_sub, k12, neg_smul, neg_neg]
    have k02 : so3BasisFast 0 * so3BasisFast 2 - so3BasisFast 2 * so3BasisFast 0 = (((1 / Real.sqrt 2 : ℝ)) : ℂ) • so3BasisFast 1 := by
      rw [← neg_sub, k20, neg_smul, neg_neg]
    have hp : ∀ j k : Fin 3, frobInnerC ((((1 / Real.sqrt 2 : ℝ)) : ℂ) • so3BasisFast j) (so3BasisFast k) = (1 / Real.sqrt 2) * (if j = k then 1 else 0) := fun j k ↦ by
      rw [frobInnerC_smul_left, so3BasisFast_orth]
    have hn : ∀ j k : Fin 3, frobInnerC ((-(((1 / Real.sqrt 2 : ℝ)) : ℂ)) • so3BasisFast j) (so3BasisFast k) = -((1 / Real.sqrt 2) * (if j = k then 1 else 0)) := fun j k ↦ by
      rw [neg_smul, frobInnerC_neg_left, frobInnerC_smul_left, so3BasisFast_orth]
    have hz : ∀ B : Matrix (Fin 3) (Fin 3) ℂ, frobInnerC (0 : Matrix (Fin 3) (Fin 3) ℂ) B = 0 := fun B ↦ by
      simp [frobInnerC]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, sub_self, k01, k12, k20, k10, k21, k02, hp, hn, hz]
    generalize (1 / Real.sqrt 2 : ℝ) = r at hs ⊢
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl <;> rcases (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e with rfl | rfl | rfl <;> simp <;> linarith

/-- The frame of `u(1)`: the one matrix `(i)`, with the constant `0`. -/
def u1LieSubalgebraFrame : LieSubalgebraFrame 1 1 0 where
  T _ := !![Complex.I]
  skew _ := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.conjTranspose_apply]
  orth a b := by
    fin_cases a
    fin_cases b
    simp [frobInnerC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  comm_closed _ _ := ⟨fun _ ↦ 0, by simp⟩
  killing_bilin c e := by
    fin_cases c
    fin_cases e
    simp [frobInnerC]
end FastSimpleWitnesses

/-! ## Section 4 (`HJC`). The commutators of an element of the span with a frame -/

section HaarJacobianCasimir

/-- Cyclic invariance of structure constants for skew-Hermitian matrices: `⟨[A, B], C⟩ = ⟨[C, A], B⟩`. -/
lemma frobInnerC_comm_cyclic {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B) (hC : Cᴴ = -C) : frobInnerC (A * B - B * A) C = frobInnerC (C * A - A * C) B := by
  unfold frobInnerC
  have hL : (A * B - B * A)ᴴ * C = B * A * C - A * B * C
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hR : (C * A - A * C)ᴴ * B = A * C * B - C * A * B
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hC, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hL, hR, Matrix.trace_sub, Matrix.trace_sub]
  have hc1 : (B * A * C).trace = (A * C * B).trace
  rw [Matrix.mul_assoc B A C, Matrix.trace_mul_comm B (A * C)]
  have hc2 : (A * B * C).trace = (C * A * B).trace
  rw [Matrix.trace_mul_comm (A * B) C, Matrix.mul_assoc]
  rw [hc1, hc2]

/-- Skew-adjointness of `ad_X` on skew-Hermitian matrices: `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩`. -/
lemma frobInnerC_ad_skew {d : ℕ} {X Y Z : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (hZ : Zᴴ = -Z) : frobInnerC (X * Y - Y * X) Z = -frobInnerC Y (X * Z - Z * X) := by
  rw [frobInnerC_comm_cyclic hX hY hZ, ← neg_sub (X * Z) (Z * X), frobInnerC_neg_left, frobInnerC_symm]

/-- **`HJC` (`sum_frobNormSq_ad_and_trace_ad_sq`).** For a frame `F` of a Lie subalgebra with the constant `c_R` and `X = ∑ c, x_c T_c` in its real span: `∑ a, ‖[X, T_a]‖² = c_R ‖X‖²`; `∑ a, ⟨[X, [X, T_a]], T_a⟩ = -c_R ‖X‖²`, the trace of `ad_X ∘ ad_X` on the span; and `(1/24) ∑ a, ⟨[X, [X, T_a]], T_a⟩ = -(c_R/24) ‖X‖²`. -/
theorem sum_frobNormSq_ad_and_trace_ad_sq {d m : ℕ} {c_R : ℝ} (F : LieSubalgebraFrame d m c_R) (x : Fin m → ℝ) : let X : Matrix (Fin d) (Fin d) ℂ := ∑ c : Fin m, (x c : ℂ) • F.T c; (∑ a : Fin m, frobNormSqC (X * F.T a - F.T a * X) = c_R * frobNormSqC X) ∧ (∑ a : Fin m, frobInnerC (X * (X * F.T a - F.T a * X) - (X * F.T a - F.T a * X) * X) (F.T a) = -c_R * frobNormSqC X) ∧ ((1 / 24 : ℝ) * ∑ a : Fin m, frobInnerC (X * (X * F.T a - F.T a * X) - (X * F.T a - F.T a * X) * X) (F.T a) = -(c_R / 24) * frobNormSqC X) := by
  intro X
  have hX_skew : Xᴴ = -X
  simp only [X]
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hstar : star ((x c : ℝ) : ℂ) = ((x c : ℝ) : ℂ) := Complex.conj_ofReal (x c)
  rw [Matrix.conjTranspose_smul, hstar, F.skew c, smul_neg]
  have hX_norm : frobNormSqC X = ∑ c : Fin m, (x c) ^ 2
  simp only [X]
  unfold frobNormSqC
  rw [frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [frobInnerC_smul_left, frobInnerC_sum_right]
  simp_rw [frobInnerC_smul_right, F.orth]
  simp [sq]
  have hcomm_in_span : ∀ a : Fin m, ∃ v : Fin m → ℝ, X * F.T a - F.T a * X = ∑ b : Fin m, (v b : ℂ) • F.T b
  intro a
  choose coeff hcoeff using fun c : Fin m ↦ F.comm_closed c a
  refine ⟨fun b ↦ ∑ c : Fin m, x c * coeff c b, ?_⟩
  have h1 : X * F.T a - F.T a * X = ∑ c : Fin m, (x c : ℂ) • (F.T c * F.T a - F.T a * F.T c)
  simp only [X]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [h1]
  simp_rw [hcoeff, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Complex.ofReal_mul]
  have hcomm_norm : ∀ a : Fin m, frobNormSqC (X * F.T a - F.T a * X) = ∑ b : Fin m, (frobInnerC (X * F.T a - F.T a * X) (F.T b)) ^ 2
  intro a
  obtain ⟨v, hv⟩ := hcomm_in_span a
  have hproj_eq : projLie F (X * F.T a - F.T a * X) = X * F.T a - F.T a * X
  rw [hv]
  unfold projLie
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [frobInnerC_sum_right]
  simp_rw [frobInnerC_smul_right, F.orth]
  simp
  nth_rewrite 1 [← hproj_eq]
  rw [frobNormSqC_projLie]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [frobInnerC_symm]
  have hentry : ∀ a b : Fin m, frobInnerC (X * F.T a - F.T a * X) (F.T b) = ∑ c : Fin m, x c * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c)
  intro a b
  have h1 : X * F.T a - F.T a * X = ∑ c : Fin m, (x c : ℂ) • (F.T c * F.T a - F.T a * F.T c)
  simp only [X]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [h1, frobInnerC_sum_left]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [frobInnerC_smul_left, frobInnerC_comm_cyclic (F.skew c) (F.skew a) (F.skew b), frobInnerC_comm_cyclic (F.skew b) (F.skew c) (F.skew a)]
  have hsum_sq : ∑ a : Fin m, frobNormSqC (X * F.T a - F.T a * X) = c_R * frobNormSqC X
  simp_rw [hcomm_norm, hentry]
  have hexp : ∀ a b : Fin m, (∑ c : Fin m, x c * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c)) ^ 2 = ∑ c : Fin m, ∑ e : Fin m, (x c * x e) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))
  intro a b
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring
  simp_rw [hexp]
  have hswap1 : ∀ a : Fin m, (∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m, (x c * x e) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))) = ∑ c : Fin m, ∑ e : Fin m, ∑ b : Fin m, (x c * x e) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))
  intro a
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have hswap2 : (∑ c : Fin m, ∑ a : Fin m, ∑ e : Fin m, ∑ b : Fin m, (x c * x e) * (frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))) = ∑ c : Fin m, ∑ e : Fin m, (x c * x e) * (∑ a : Fin m, ∑ b : Fin m, frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T c) * frobInnerC (F.T a * F.T b - F.T b * F.T a) (F.T e))
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap2]
  simp_rw [F.killing_bilin]
  rw [hX_norm]
  simp [Finset.mul_sum, sq, mul_comm]
  have htr_ad2 : ∑ a : Fin m, frobInnerC (X * (X * F.T a - F.T a * X) - (X * F.T a - F.T a * X) * X) (F.T a) = -c_R * frobNormSqC X
  have hterm : ∀ a : Fin m, frobInnerC (X * (X * F.T a - F.T a * X) - (X * F.T a - F.T a * X) * X) (F.T a) = -frobNormSqC (X * F.T a - F.T a * X)
  intro a
  have hcomm_skew : (X * F.T a - F.T a * X)ᴴ = -(X * F.T a - F.T a * X)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX_skew, F.skew a, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub]
  exact frobInnerC_ad_skew hX_skew hcomm_skew (F.skew a)
  simp_rw [hterm, Finset.sum_neg_distrib, hsum_sq]
  ring
  refine ⟨hsum_sq, htr_ad2, ?_⟩
  rw [htr_ad2]
  ring
end HaarJacobianCasimir

/-! ## Section 5 (`MEQ`). The traces of the powers of a symmetric matrix, with no sign condition -/

section MultiEquilibriumGeneral

/-- A real symmetric matrix is `U diag(lam) Uᵀ` with `U` orthogonal. -/
private lemma real_symm_spectral_decomp_wz {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} (hM : M.IsSymm) : ∃ (U : Matrix I I ℝ) (lam : I → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal lam * Uᵀ := by
  have hH : M.IsHermitian := hM
  let U : Matrix I I ℝ := (hH.eigenvectorUnitary : Matrix I I ℝ)
  have hUtU : Uᵀ * U = 1
  have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1
  have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ
  have h := hH.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  exact ⟨U, hH.eigenvalues, hUtU, hUUt, hspec⟩

/-- The trace of the `n`-th power of `U diag(lam) Uᵀ`, `U` orthogonal, is `∑ lam i ^ n`. -/
private lemma trace_pow_of_spectral_wz {I : Type*} [Fintype I] [DecidableEq I]
    {U M : Matrix I I ℝ} {lam : I → ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hdiag : M = U * Matrix.diagonal lam * Uᵀ) (n : ℕ) :
    (M ^ n).trace = ∑ i, lam i ^ n := by
  have hpow : ∀ n : ℕ, M ^ n = U * Matrix.diagonal (fun i ↦ lam i ^ n) * Uᵀ := by
    intro n
    induction n with
    | zero =>
      have h1 : (fun i : I ↦ lam i ^ 0) = fun _ ↦ (1 : ℝ) := by
        funext i
        exact pow_zero _
      rw [pow_zero, h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
    | succ n ih =>
      rw [pow_succ, ih]
      calc U * Matrix.diagonal (fun i ↦ lam i ^ n) * Uᵀ * M
          = U * Matrix.diagonal (fun i ↦ lam i ^ n) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) := by
            rw [← hdiag]
        _ = U * (Matrix.diagonal (fun i ↦ lam i ^ n) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ lam i ^ (n + 1)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- For numbers `q i` of `[0, 1]`, one of them `1`, with `d` the number of those equal to `1`:
    `∑ q i ^ (m + 1)` falls with `m`, stays at or above `d ≥ 1`, tends to `d`, and its excess
    over `d` at `2 m + 2` is at most the square of its excess at `m + 1`. -/
private lemma sum_pow_unit_interval_wz {I : Type*} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hex : ∃ i, q i = 1) :
    ∃ d : ℝ, 1 ≤ d ∧ Antitone (fun m : ℕ ↦ ∑ i, q i ^ (m + 1)) ∧
      (∀ m : ℕ, d ≤ ∑ i, q i ^ (m + 1)) ∧
      Tendsto (fun m : ℕ ↦ ∑ i, q i ^ (m + 1)) atTop (nhds d) ∧
      ∀ m : ℕ, (∑ i, q i ^ (2 * m + 1 + 1)) - d ≤ ((∑ i, q i ^ (m + 1)) - d) ^ 2 := by
  classical
  have hsplit : ∀ n : ℕ, ∑ i, q i ^ (n + 1) =
      ((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i ^ (n + 1) := by
    intro n
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i = 1)
      (fun i ↦ q i ^ (n + 1))]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, one_pow, Nat.cast_one]
  have hlt : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i < 1 := fun i hi ↦
    lt_of_le_of_ne (hq1 i) (Finset.mem_filter.mp hi).2
  have hE_nn : ∀ n : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i ^ (n + 1) :=
    fun n ↦ Finset.sum_nonneg fun i _ ↦ pow_nonneg (hq0 i) _
  have hd1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ) := by
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < (Finset.univ.filter (fun i ↦ q i = 1)).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    exact_mod_cast hpos
  refine ⟨((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ), hd1, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_of_le_one (hq0 i) (hq1 i) (Nat.succ_le_succ hmn)
  · intro m
    rw [hsplit m]
    linarith [hE_nn m]
  · have hE : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i ^ (m + 1))
        atTop (nhds 0) := by
      have h := tendsto_finsetSum (Finset.univ.filter (fun i ↦ ¬ q i = 1))
        (fun i hi ↦ (tendsto_pow_atTop_nhds_zero_of_lt_one (hq0 i) (hlt i hi)).comp
          (tendsto_add_atTop_nat 1))
      rw [Finset.sum_const_zero] at h
      exact h
    have h2 := (tendsto_const_nhds
      (x := ((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ))).add hE
    rw [add_zero] at h2
    exact h2.congr fun m ↦ (hsplit m).symm
  · intro m
    rw [hsplit (2 * m + 1), hsplit m, add_sub_cancel_left, add_sub_cancel_left]
    have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1),
        q i ^ (2 * m + 1 + 1) = q i ^ (m + 1) * q i ^ (m + 1) := fun i _ ↦ by
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl h1, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ q j ^ (m + 1)) (fun j _ ↦ pow_nonneg (hq0 j) _) hi)
      (pow_nonneg (hq0 i) _)

/-- For every `g : ℕ → ℝ`: `g t = ∑ j < k, (2 g (2 ^ j t) - g (2 · 2 ^ j t)) / 2 ^ (j + 1) +
    g (2 ^ k t) / 2 ^ k`. -/
private lemma dyadic_telescope_wz (g : ℕ → ℝ) (t k : ℕ) :
    g t = (∑ j ∈ Finset.range k,
        (2 * g (2 ^ j * t) - g (2 * (2 ^ j * t))) / (2 : ℝ) ^ (j + 1)) +
      g (2 ^ k * t) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    rw [h2]
    have hstep : (2 * g (2 ^ k * t) - g (2 * (2 ^ k * t))) / (2 : ℝ) ^ (k + 1) +
        g (2 * (2 ^ k * t)) / (2 : ℝ) ^ (k + 1) = g (2 ^ k * t) / (2 : ℝ) ^ k := by
      rw [pow_succ, ← add_div, sub_add_cancel, mul_comm ((2 : ℝ) ^ k) 2,
        mul_div_mul_left _ _ two_ne_zero]
    linarith [ih, hstep]

/-- **`MEQ` (`history_C3_to_C7_multi_equilibrium_general`).** For a real symmetric matrix `M ≠ 0` on a finite nonempty set, with `Z n = Tr (M ^ n)`: there are a real `L` and a real `d ≥ 1` such that, with `p n = Z n e ^ (-n L)` and `D n = 2 log Z n - log Z (2 n)`: `p (2 (m + 1))` falls with `m`, is at least `d`, and tends to `d`; for `t = 2 (m + 1)` and every `k`, `log p t = ∑ j < k, D (2 ^ j t) / 2 ^ (j + 1) + log p (2 ^ k t) / 2 ^ k`; and for `t = 2 (m + 1)`, `p (2 t) - d ≤ (p t - d) ^ 2` and `D t = log d + 2 log (1 + (p t - d) / d) - log (1 + (p (2 t) - d) / d)`. No sign condition is placed on the entries of `M`. -/
theorem history_C3_to_C7_multi_equilibrium_general {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {M : Matrix X X ℝ} (hM : M.IsSymm) (hM_ne : M ≠ 0) : ∃ (L d : ℝ), 1 ≤ d ∧ let Z : ℕ → ℝ := fun n ↦ (M ^ n).trace; let p : ℕ → ℝ := fun n ↦ Z n * Real.exp (-(n : ℝ) * L); let D : ℕ → ℝ := fun n ↦ 2 * Real.log (Z n) - Real.log (Z (2 * n)); (Antitone (fun m : ℕ ↦ p (2 * (m + 1)))) ∧ (∀ m : ℕ, d ≤ p (2 * (m + 1))) ∧ Tendsto (fun m : ℕ ↦ p (2 * (m + 1))) atTop (nhds d) ∧ (∀ (m k : ℕ), let t := 2 * (m + 1); Real.log (p t) = (∑ j ∈ Finset.range k, D (2 ^ j * t) / (2 : ℝ) ^ (j + 1)) + Real.log (p (2 ^ k * t)) / (2 : ℝ) ^ k) ∧ (∀ m : ℕ, let t := 2 * (m + 1); p (2 * t) - d ≤ (p t - d) ^ 2 ∧ D t = Real.log d + 2 * Real.log (1 + (p t - d) / d) - Real.log (1 + (p (2 * t) - d) / d)) := by
  obtain ⟨U, lam, hUtU, hUUt, hdiag⟩ := real_symm_spectral_decomp_wz (M := M) hM
  have hZ : ∀ n : ℕ, (M ^ n).trace = ∑ i, lam i ^ n :=
    trace_pow_of_spectral_wz hUtU hUUt hdiag
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : X ↦ |lam i|)
  have hi₀' : Finset.univ.sup' Finset.univ_nonempty (fun i : X ↦ |lam i|) = |lam i₀| := hi₀
  have hle : ∀ i, |lam i| ≤ |lam i₀| := fun i ↦ by
    rw [← hi₀']
    exact Finset.le_sup' (fun i : X ↦ |lam i|) (Finset.mem_univ i)
  have hρ_pos : 0 < |lam i₀| := by
    by_contra hcon
    have hρ0 : |lam i₀| ≤ 0 := not_lt.mp hcon
    have hlam0 : ∀ i, lam i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm ((hle i).trans hρ0) (abs_nonneg _))
    have hdz : Matrix.diagonal lam = 0 := by
      ext i j
      rw [Matrix.diagonal_apply, Matrix.zero_apply, hlam0 i]
      exact ite_self 0
    exact hM_ne (by rw [hdiag, hdz, Matrix.mul_zero, Matrix.zero_mul])
  generalize hρ : |lam i₀| = ρ at hle hρ_pos
  have hq0 : ∀ i, 0 ≤ (lam i / ρ) ^ 2 := fun i ↦ sq_nonneg _
  have hq1 : ∀ i, (lam i / ρ) ^ 2 ≤ 1 := by
    intro i
    rw [div_pow, div_le_one (pow_pos hρ_pos 2), ← sq_abs (lam i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hex : ∃ i, (lam i / ρ) ^ 2 = 1 := by
    refine ⟨i₀, ?_⟩
    rw [div_pow, ← sq_abs (lam i₀), hρ, div_self (pow_ne_zero 2 hρ_pos.ne')]
  obtain ⟨d, hd1, hanti, hdle, htend, hsq⟩ :=
    sum_pow_unit_interval_wz (fun i ↦ (lam i / ρ) ^ 2) hq0 hq1 hex
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd1
  refine ⟨Real.log ρ, d, hd1, ?_⟩
  intro Z p D
  have hpn : ∀ n : ℕ, p n = ∑ i, (lam i / ρ) ^ n := by
    intro n
    change (M ^ n).trace * Real.exp (-(n : ℝ) * Real.log ρ) = _
    rw [hZ n, neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hρ_pos n),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, div_eq_mul_inv]
  have hpe : ∀ m : ℕ, p (2 * (m + 1)) = ∑ i, ((lam i / ρ) ^ 2) ^ (m + 1) := by
    intro m
    rw [hpn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_mul]
  have hfun : (fun m : ℕ ↦ p (2 * (m + 1))) = fun m : ℕ ↦ ∑ i, ((lam i / ρ) ^ 2) ^ (m + 1) :=
    funext hpe
  have hp_even_pos : ∀ m : ℕ, 0 < p (2 * (m + 1)) := fun m ↦ by
    rw [hpe m]
    linarith [hdle m]
  have heven : ∀ j m : ℕ, ∃ m' : ℕ, 2 ^ j * (2 * (m + 1)) = 2 * (m' + 1) := by
    intro j m
    have hK : 0 < 2 ^ j * (m + 1) := Nat.mul_pos (pow_pos (by norm_num) j) (Nat.succ_pos m)
    refine ⟨2 ^ j * (m + 1) - 1, ?_⟩
    have h1 : 2 ^ j * (2 * (m + 1)) = 2 * (2 ^ j * (m + 1)) := by ring
    rw [h1]
    omega
  have hp_pow_pos : ∀ j m : ℕ, 0 < p (2 ^ j * (2 * (m + 1))) := by
    intro j m
    obtain ⟨m', hm'⟩ := heven j m
    rw [hm']
    exact hp_even_pos m'
  have hlogZ : ∀ n : ℕ, 0 < p n → Real.log (Z n) = Real.log (p n) + (n : ℝ) * Real.log ρ := by
    intro n hp
    have hZp : Z n = p n * Real.exp ((n : ℝ) * Real.log ρ) := by
      change (M ^ n).trace = (M ^ n).trace * Real.exp (-(n : ℝ) * Real.log ρ) *
        Real.exp ((n : ℝ) * Real.log ρ)
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hZp, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hDeq : ∀ n : ℕ, 0 < p n → 0 < p (2 * n) →
      D n = 2 * Real.log (p n) - Real.log (p (2 * n)) := by
    intro n hp hp2
    change 2 * Real.log (Z n) - Real.log (Z (2 * n)) = _
    rw [hlogZ n hp, hlogZ (2 * n) hp2]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact hanti
  · intro m
    rw [hpe m]
    exact hdle m
  · rw [hfun]
    exact htend
  · intro m k
    change Real.log (p (2 * (m + 1))) =
      (∑ j ∈ Finset.range k, D (2 ^ j * (2 * (m + 1))) / (2 : ℝ) ^ (j + 1)) +
        Real.log (p (2 ^ k * (2 * (m + 1)))) / (2 : ℝ) ^ k
    have hT := dyadic_telescope_wz (fun n ↦ Real.log (p n)) (2 * (m + 1)) k
    refine hT.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : 2 * (2 ^ j * (2 * (m + 1))) = 2 ^ (j + 1) * (2 * (m + 1)) := by ring
    have hp2 : 0 < p (2 * (2 ^ j * (2 * (m + 1)))) := by
      rw [h2]
      exact hp_pow_pos (j + 1) m
    rw [hDeq _ (hp_pow_pos j m) hp2]
  · intro m
    change p (2 * (2 * (m + 1))) - d ≤ (p (2 * (m + 1)) - d) ^ 2 ∧
      D (2 * (m + 1)) = Real.log d + 2 * Real.log (1 + (p (2 * (m + 1)) - d) / d) -
        Real.log (1 + (p (2 * (2 * (m + 1))) - d) / d)
    have hidx : 2 * (2 * (m + 1)) = 2 * (2 * m + 1 + 1) := by ring
    have h2t : p (2 * (2 * (m + 1))) = ∑ i, ((lam i / ρ) ^ 2) ^ (2 * m + 1 + 1) := by
      rw [hidx, hpe]
    have hpt : 0 < p (2 * (m + 1)) := hp_even_pos m
    have hp2t : 0 < p (2 * (2 * (m + 1))) := by
      rw [hidx]
      exact hp_even_pos (2 * m + 1)
    refine ⟨?_, ?_⟩
    · rw [h2t, hpe m]
      exact hsq m
    · rw [hDeq _ hpt hp2t]
      have e1 : 1 + (p (2 * (m + 1)) - d) / d = p (2 * (m + 1)) / d := by
        rw [sub_div, div_self hd0.ne']
        ring
      have e2 : 1 + (p (2 * (2 * (m + 1))) - d) / d = p (2 * (2 * (m + 1))) / d := by
        rw [sub_div, div_self hd0.ne']
        ring
      rw [e1, e2, Real.log_div hpt.ne' hd0.ne', Real.log_div hp2t.ne' hd0.ne']
      ring

/-- The identity matrix on two points is symmetric and not zero, and `2 log Tr (M ^ t) - log Tr (M ^ (2 t)) = log 2` at every `t`. -/
theorem two_equilibria_witness_log_two (t : ℕ) : let M : Matrix (Fin 2) (Fin 2) ℝ := 1; M.IsSymm ∧ M ≠ 0 ∧ 2 * Real.log (M ^ t).trace - Real.log (M ^ (2 * t)).trace = Real.log 2 := by
  intro M
  refine ⟨Matrix.isSymm_one, one_ne_zero, ?_⟩
  simp only [M, one_pow, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  ring
end MultiEquilibriumGeneral
end
end Aperanton.WeitzenbockSplitAndHaarJacobian4D
