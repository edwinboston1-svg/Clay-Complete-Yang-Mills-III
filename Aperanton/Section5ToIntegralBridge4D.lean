/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# From the second order of the deficit to an integral over a block

Every statement of this module is proved from Mathlib alone. Namespace
`Aperanton.Section5ToIntegralBridge4D`.

## What it proves
* `SIB1` (`frobInnerC`, `frobNormC`, `abs_frobInnerC_le`, `frobNormC_add_le`,
  `frobNormC_mul_le`, `frobNormC_unitary_mul`, `frobNormC_mul_unitary`, `frobNormC_of_unitary`,
  `abs_taylor_cubic_remainder_le`, `SmoothUnitaryCurve`, `SmoothUnitaryCurve.mul`,
  `SmoothUnitaryCurve.expSkew`, `plaquette_exact_cubic_remainder_le`). If `f` has derivatives
  of the first three orders and `|f‴| ≤ M` on `[0, 1]`, then
  `|f 1 - f 0 - f′ 0 - (1/2) f″ 0| ≤ M / 6`. For four skew-Hermitian matrices `Y 0, …, Y 3` and
  a unitary `U_p`, the function
  `f t = d - Re Tr (exp (t Y 0) exp (t Y 1) exp (t Y 2) exp (t Y 3) U_p)` has derivatives of the
  first three orders at every `t`, the third at most `√d (∑ k, ‖Y k‖)³` in absolute value, and
  `|f 1 - f 0 - f′ 0 - (1/2) f″ 0| ≤ (√d / 6) (∑ k, ‖Y k‖)³`.
* `SIB2` (`scalar_log_one_add_le_sub_sq`, `scalar_log_one_add_ge_sub_sq`,
  `real_symm_spectral_decomp`, `half_log_det_add_relative_sandwich`).
  `log (1 + x) ≤ x - x² / (2κ)` for `κ ≥ 1`, `-1 < x ≤ κ - 1`, and
  `x - x² / (2α) ≤ log (1 + x)` for `0 < α ≤ 1`, `α - 1 ≤ x`. For real symmetric `K` with a
  positive form, real symmetric `P`, and `α vᵀ K v ≤ vᵀ (K + P) v ≤ κ vᵀ K v`:
  `(1/2) Tr (K⁻¹ P) - (1/(4α)) Tr ((K⁻¹ P)²) ≤ (1/2) (log det (K + P) - log det K)
  ≤ (1/2) Tr (K⁻¹ P) - (1/(4κ)) Tr ((K⁻¹ P)²)`.
* `SIB3` (`integral_prod_fin`, `volume_preserving_orth_mulVec`,
  `integral_gaussian_matrix_posDef`, `curved_laplace_integral_log_sandwich`). An orthogonal
  matrix preserves the volume of `Fin n → ℝ`. For a real symmetric `H` with a positive form,
  `∫ exp (-(1/2) xᵀ H x) = √((2π)ⁿ / det H)`. For a measurable set `B` and a measurable `R` with
  `|R x| ≤ ε₀ + (ε₂/2) xᵀ H x` on `B`, `0 ≤ ε₂ < 1`, and a share `τ < 1` of the integral of
  `exp (-((1+ε₂)/2) xᵀ H x)` outside `B`: the logarithm of `∫ over B of exp (-(1/2) xᵀ H x - R x)`
  lies between `(n/2) log (2π) - (1/2) log det H - (n/2) log (1+ε₂) - ε₀ + log (1-τ)` and
  `(n/2) log (2π) - (1/2) log det H - (n/2) log (1-ε₂) + ε₀`.
* `SIB4` (`curved_vs_free_smallField_integral_antiScreening_sandwich`). For real symmetric `K`,
  `H_weitz`, `H_para`, `H_cos` with `P_tot` their sum of the last three,
  `α vᵀ K v ≤ vᵀ (K + P_tot) v ≤ κ vᵀ K v`, `Tr (K⁻¹ H_weitz) = 0` and `Tr (K⁻¹ H_cos) ≤ 0`:
  the logarithm of the ratio of `∫ over B of exp (-(1/2) xᵀ (K + P_tot) x - R x)` to
  `∫ exp (-(1/2) xᵀ K x)` lies between
  `-(1/2) Tr (K⁻¹ H_para) + (1/(4κ)) Tr ((K⁻¹ P_tot)²) - (n/2) log (1+ε₂) - ε₀ + log (1-τ)` and
  `-(1/2) Tr (K⁻¹ (H_para + H_cos)) + (1/(4α)) Tr ((K⁻¹ P_tot)²) - (n/2) log (1-ε₂) + ε₀`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.Section5ToIntegralBridge4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Section 1 (`SIB1`). The deficit of a square along a further turn: the third order -/

section PlaquetteCubicRemainder

/-- Real Frobenius inner product `Re Tr(Aᴴ B)` on `d × d` complex matrices. -/
def frobInnerC {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ := (Aᴴ * B).trace.re

/-- Frobenius norm `√(Re Tr(Aᴴ A))` on `d × d` complex matrices. -/
def frobNormC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.sqrt (frobInnerC A A)
lemma frobInnerC_self_eq_sum_normSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : frobInnerC A A = ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (A i j) := by
  unfold frobInnerC
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
lemma frobInnerC_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobInnerC A A := by
  rw [frobInnerC_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
lemma frobNormC_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormC A := Real.sqrt_nonneg _
lemma frobNormC_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : frobNormC A ^ 2 = frobInnerC A A := Real.sq_sqrt (frobInnerC_self_nonneg A)

/-- Cauchy–Schwarz for Frobenius inner product: `|Re Tr(Aᴴ B)| ≤ ‖A‖_F ‖B‖_F`. -/
lemma abs_frobInnerC_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : |frobInnerC A B| ≤ frobNormC A * frobNormC B := by
  have hsq : frobInnerC A B ^ 2 ≤ frobInnerC A A * frobInnerC B B
  have h1 : |frobInnerC A B| ≤ ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖
  unfold frobInnerC
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine (calc |∑ j : Fin d, ∑ i : Fin d, (star (A i j) * B i j).re| ≤ ∑ j : Fin d, |∑ i : Fin d, (star (A i j) * B i j).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, ∑ i : Fin d, |(star (A i j) * B i j).re| := Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, ∑ i : Fin d, ‖A i j‖ * ‖B i j‖ := ?_
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ := Finset.sum_comm
      _ = ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := (Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ ‖A p.1 p.2‖ * ‖B p.1 p.2‖)).symm)
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hre := Complex.abs_re_le_norm (star (A i j) * B i j)
  rw [norm_mul, Complex.star_def, RCLike.norm_conj] at hre
  exact hre
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.1 p.2‖)
  have hA : ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2 = frobInnerC A A
  rw [Fintype.sum_prod_type, frobInnerC_self_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Complex.sq_norm (A i j)
  have hB : ∑ p : Fin d × Fin d, ‖B p.1 p.2‖ ^ 2 = frobInnerC B B
  rw [Fintype.sum_prod_type, frobInnerC_self_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Complex.sq_norm (B i j)
  rw [hA, hB] at hCS
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  exact h2.trans hCS
  have hprod : (frobNormC A * frobNormC B) ^ 2 = frobInnerC A A * frobInnerC B B
  rw [mul_pow, frobNormC_sq, frobNormC_sq]
  rw [← hprod] at hsq
  have hnn : 0 ≤ frobNormC A * frobNormC B := mul_nonneg (frobNormC_nonneg A) (frobNormC_nonneg B)
  nlinarith [sq_abs (frobInnerC A B), abs_nonneg (frobInnerC A B)]

/-- Triangle inequality for Frobenius norm: `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
lemma frobNormC_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobNormC (A + B) ≤ frobNormC A + frobNormC B := by
  have hsq : frobInnerC (A + B) (A + B) ≤ (frobNormC A + frobNormC B) ^ 2
  have hexp : frobInnerC (A + B) (A + B) = frobInnerC A A + frobInnerC B B + 2 * frobInnerC A B
  unfold frobInnerC
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
  have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re
  have h : (Aᴴ * B)ᴴ = Bᴴ * A
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  linarith
  rw [hexp, add_sq, frobNormC_sq, frobNormC_sq]
  have hcs := (le_abs_self _).trans (abs_frobInnerC_le A B)
  linarith
  rw [frobNormC, Real.sqrt_le_iff]
  exact ⟨add_nonneg (frobNormC_nonneg A) (frobNormC_nonneg B), hsq⟩

/-- Submultiplicativity of Frobenius norm: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_F`. -/
lemma frobNormC_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : frobNormC (A * B) ≤ frobNormC A * frobNormC B := by
  have hsq : frobInnerC (A * B) (A * B) ≤ frobInnerC A A * frobInnerC B B
  rw [frobInnerC_self_eq_sum_normSq, frobInnerC_self_eq_sum_normSq, frobInnerC_self_eq_sum_normSq]
  have hpt : ∀ i j : Fin d, Complex.normSq ((A * B) i j) ≤ (∑ k : Fin d, Complex.normSq (A i k)) * (∑ k : Fin d, Complex.normSq (B k j))
  intro i j
  rw [Matrix.mul_apply, ← Complex.sq_norm]
  have h1 : ‖∑ k : Fin d, A i k * B k j‖ ≤ ∑ k : Fin d, ‖A i k‖ * ‖B k j‖
  refine (calc ‖∑ k : Fin d, A i k * B k j‖ ≤ ∑ k : Fin d, ‖A i k * B k j‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := ?_)
  simp_rw [norm_mul]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖)
  simp_rw [Complex.sq_norm] at hCS
  exact h2.trans hCS
  refine (calc ∑ i : Fin d, ∑ j : Fin d, Complex.normSq ((A * B) i j) ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, Complex.normSq (A i k)) * (∑ k : Fin d, Complex.normSq (B k j)) := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : Fin d, ∑ k : Fin d, Complex.normSq (A i k)) * (∑ j : Fin d, ∑ k : Fin d, Complex.normSq (B k j)) := ?_
      _ = (∑ i : Fin d, ∑ k : Fin d, Complex.normSq (A i k)) * (∑ k : Fin d, ∑ j : Fin d, Complex.normSq (B k j)) := ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦ Complex.normSq (B k j))]
  rw [frobNormC, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (frobNormC_nonneg A) (frobNormC_nonneg B), ?_⟩
  rw [mul_pow, frobNormC_sq, frobNormC_sq]
  exact hsq

/-- Left and right unitary invariance of Frobenius norm. -/
lemma frobNormC_unitary_mul {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) (A : Matrix (Fin d) (Fin d) ℂ) : frobNormC (V * A) = frobNormC A := by
  unfold frobNormC frobInnerC
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V A, hV, Matrix.one_mul]
lemma frobNormC_mul_unitary {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : V * Vᴴ = 1) (A : Matrix (Fin d) (Fin d) ℂ) : frobNormC (A * V) = frobNormC A := by
  unfold frobNormC frobInnerC
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Vᴴ, ← Matrix.mul_assoc Aᴴ A, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- Frobenius norm of any unitary `d × d` matrix is `√d`. -/
lemma frobNormC_of_unitary {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) : frobNormC V = Real.sqrt (d : ℝ) := by
  unfold frobNormC frobInnerC
  rw [hV, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]

/-- Scaling Frobenius norm by a real scalar `r ≥ 0`. -/
lemma frobNormC_smul_nonneg {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (A : Matrix (Fin d) (Fin d) ℂ) : frobNormC (r • A) = r * frobNormC A := by
  have h1 : frobInnerC (r • A) (r • A) = r ^ 2 * frobInnerC A A
  rw [frobInnerC_self_eq_sum_normSq, frobInnerC_self_eq_sum_normSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring
  unfold frobNormC
  rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- (`abs_taylor_cubic_remainder_le`) If `f` has the derivatives `f1`, `f2`, `f3` of the first three orders at every real number and `|f3 t| ≤ M` on `[0, 1]`, then `|f 1 - f 0 - f1 0 - (1/2) f2 0| ≤ M / 6`. -/
theorem abs_taylor_cubic_remainder_le {f f1 f2 f3 : ℝ → ℝ} {M : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (h3 : ∀ t, HasDerivAt f2 (f3 t) t) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f3 t| ≤ M) : |f 1 - f 0 - f1 0 - (1 / 2 : ℝ) * f2 0| ≤ M / 6 := by
  let R : ℝ → ℝ := fun t ↦ f 1 - f t - (1 - t) * f1 t - (1 / 2 : ℝ) * (1 - t) ^ 2 * f2 t
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (-(1 / 2 : ℝ) * (1 - t) ^ 2 * f3 t) t
  intro t
  have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t
  exact (hasDerivAt_id' t).const_sub (1 : ℝ)
  have h1mt_sq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t
  have h := (hasDerivAt_pow 2 (1 - t)).comp t h1mt
  refine h.congr_deriv ?_
  ring
  have ht1 : HasDerivAt (fun s : ℝ ↦ f 1 - f s) (-f1 t) t := (h1 t).const_sub (f 1)
  have ht2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * f1 s) (-1 * f1 t + (1 - t) * f2 t) t := h1mt.mul (h2 t)
  have ht3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s) ^ 2 * f2 s) (((1 / 2 : ℝ) * (-2 * (1 - t))) * f2 t + ((1 / 2 : ℝ) * (1 - t) ^ 2) * f3 t) t := (h1mt_sq.const_mul (1 / 2 : ℝ)).mul (h3 t)
  refine ((ht1.sub ht2).sub ht3).congr_deriv ?_
  ring
  have hcube : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (M / 6) * (1 - s) ^ 3) (-(1 / 2 : ℝ) * (1 - t) ^ 2 * M) t
  intro t
  have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t
  exact (hasDerivAt_id' t).const_sub (1 : ℝ)
  have h3p := ((hasDerivAt_pow 3 (1 - t)).comp t h1mt).const_mul (M / 6)
  refine h3p.congr_deriv ?_
  ring
  have hR1 : R 1 = 0
  simp [R]
  have hR0 : R 0 = f 1 - f 0 - f1 0 - (1 / 2 : ℝ) * f2 0
  simp [R]
  have hhi : R 0 ≤ M / 6
  let gm : ℝ → ℝ := fun t ↦ R t - (M / 6) * (1 - t) ^ 3
  have hgm_d : ∀ t, HasDerivAt gm ((1 / 2 : ℝ) * (1 - t) ^ 2 * (M - f3 t)) t := fun t ↦ ((hR_deriv t).sub (hcube t)).congr_deriv (by ring)
  have hmono : MonotoneOn gm (Set.Icc 0 1)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ ↦ (hgm_d t).continuousAt.continuousWithinAt) (fun t _ ↦ (hgm_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hgm_d t).deriv]
  have hf3 := (abs_le.mp (hM t (interior_subset ht))).2
  exact mul_nonneg (by positivity) (by linarith)
  have hle := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp [gm] at hle
  rw [hR1] at hle
  norm_num at hle
  linarith
  have hlo : -(M / 6) ≤ R 0
  let gp : ℝ → ℝ := fun t ↦ R t + (M / 6) * (1 - t) ^ 3
  have hgp_d : ∀ t, HasDerivAt gp (-(1 / 2 : ℝ) * (1 - t) ^ 2 * (f3 t + M)) t := fun t ↦ ((hR_deriv t).add (hcube t)).congr_deriv (by ring)
  have hanti : AntitoneOn gp (Set.Icc 0 1)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ ↦ (hgp_d t).continuousAt.continuousWithinAt) (fun t _ ↦ (hgp_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hgp_d t).deriv]
  have hf3 := (abs_le.mp (hM t (interior_subset ht))).1
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (1 - t)]) (by linarith)
  have hle := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp [gp] at hle
  rw [hR1] at hle
  norm_num at hle
  linarith
  rw [← hR0, abs_le]
  exact ⟨hlo, hhi⟩

section MatrixCurveBounds
open scoped Matrix.Norms.Frobenius

/-- A curve `A` of unitary matrices with its first three derivatives `A1`, `A2`, `A3`, of norms at most `a`, `a²`, `a³`. -/
structure SmoothUnitaryCurve {d : ℕ} (A : ℝ → Matrix (Fin d) (Fin d) ℂ) (a : ℝ) where
  ha : 0 ≤ a
  A1 : ℝ → Matrix (Fin d) (Fin d) ℂ
  A2 : ℝ → Matrix (Fin d) (Fin d) ℂ
  A3 : ℝ → Matrix (Fin d) (Fin d) ℂ
  hd1 : ∀ t, HasDerivAt A (A1 t) t
  hd2 : ∀ t, HasDerivAt A1 (A2 t) t
  hd3 : ∀ t, HasDerivAt A2 (A3 t) t
  hunitL : ∀ t, (A t)ᴴ * A t = 1
  hunitR : ∀ t, A t * (A t)ᴴ = 1
  h1 : ∀ t, frobNormC (A1 t) ≤ a
  h2 : ∀ t, frobNormC (A2 t) ≤ a ^ 2
  h3 : ∀ t, frobNormC (A3 t) ≤ a ^ 3

/-- The product of two such curves with the bounds `a` and `b` is such a curve with the bound `a + b`. -/
def SmoothUnitaryCurve.mul {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℂ} {a b : ℝ} (cA : SmoothUnitaryCurve A a) (cB : SmoothUnitaryCurve B b) : SmoothUnitaryCurve (fun t ↦ A t * B t) (a + b) where
  ha := add_nonneg cA.ha cB.ha
  A1 := fun t ↦ cA.A1 t * B t + A t * cB.A1 t
  A2 := fun t ↦ cA.A2 t * B t + (2 : ℝ) • (cA.A1 t * cB.A1 t) + A t * cB.A2 t
  A3 := fun t ↦ cA.A3 t * B t + (3 : ℝ) • (cA.A2 t * cB.A1 t) + (3 : ℝ) • (cA.A1 t * cB.A2 t) + A t * cB.A3 t
  hd1 := fun t ↦ (cA.hd1 t).mul (cB.hd1 t)
  hd2 := fun t ↦ by
    have h := ((cA.hd2 t).mul (cB.hd1 t)).add ((cA.hd1 t).mul (cB.hd2 t))
    refine h.congr_deriv ?_
    rw [two_smul]
    abel
  hd3 := fun t ↦ by
    have h1 := (cA.hd3 t).mul (cB.hd1 t)
    have h2 := ((cA.hd2 t).mul (cB.hd2 t)).const_smul (2 : ℝ)
    have h3 := (cA.hd1 t).mul (cB.hd3 t)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have h3a : (3 : ℝ) • (cA.A2 t * cB.A1 t) = cA.A2 t * cB.A1 t + (2 : ℝ) • (cA.A2 t * cB.A1 t)
    rw [show (3 : ℝ) = 1 + 2 by norm_num, add_smul, one_smul]
    have h3b : (3 : ℝ) • (cA.A1 t * cB.A2 t) = (2 : ℝ) • (cA.A1 t * cB.A2 t) + cA.A1 t * cB.A2 t
    rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, one_smul]
    rw [smul_add, h3a, h3b]
    abel
  hunitL := fun t ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A t)ᴴ (A t) (B t), cA.hunitL t, Matrix.one_mul, cB.hunitL t]
  hunitR := fun t ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B t) (B t)ᴴ (A t)ᴴ, cB.hunitR t, Matrix.one_mul, cA.hunitR t]
  h1 := fun t ↦ by
    have h := frobNormC_add_le (cA.A1 t * B t) (A t * cB.A1 t)
    rw [frobNormC_mul_unitary (cB.hunitR t), frobNormC_unitary_mul (cA.hunitL t)] at h
    linarith [cA.h1 t, cB.h1 t]
  h2 := fun t ↦ by
    have h1 := frobNormC_add_le (cA.A2 t * B t + (2 : ℝ) • (cA.A1 t * cB.A1 t)) (A t * cB.A2 t)
    have h2 := frobNormC_add_le (cA.A2 t * B t) ((2 : ℝ) • (cA.A1 t * cB.A1 t))
    rw [frobNormC_mul_unitary (cB.hunitR t), frobNormC_smul_nonneg (by norm_num)] at h2
    rw [frobNormC_unitary_mul (cA.hunitL t)] at h1
    have hmul : frobNormC (cA.A1 t * cB.A1 t) ≤ a * b := (frobNormC_mul_le _ _).trans (mul_le_mul (cA.h1 t) (cB.h1 t) (frobNormC_nonneg _) cA.ha)
    nlinarith [cA.h2 t, cB.h2 t]
  h3 := fun t ↦ by
    have ha1 := frobNormC_add_le (cA.A3 t * B t + (3 : ℝ) • (cA.A2 t * cB.A1 t) + (3 : ℝ) • (cA.A1 t * cB.A2 t)) (A t * cB.A3 t)
    have ha2 := frobNormC_add_le (cA.A3 t * B t + (3 : ℝ) • (cA.A2 t * cB.A1 t)) ((3 : ℝ) • (cA.A1 t * cB.A2 t))
    have ha3 := frobNormC_add_le (cA.A3 t * B t) ((3 : ℝ) • (cA.A2 t * cB.A1 t))
    rw [frobNormC_mul_unitary (cB.hunitR t), frobNormC_smul_nonneg (by norm_num)] at ha3
    rw [frobNormC_smul_nonneg (by norm_num)] at ha2
    rw [frobNormC_unitary_mul (cA.hunitL t)] at ha1
    have hm1 : frobNormC (cA.A2 t * cB.A1 t) ≤ a ^ 2 * b := (frobNormC_mul_le _ _).trans (mul_le_mul (cA.h2 t) (cB.h1 t) (frobNormC_nonneg _) (sq_nonneg a))
    have hm2 : frobNormC (cA.A1 t * cB.A2 t) ≤ a * b ^ 2 := (frobNormC_mul_le _ _).trans (mul_le_mul (cA.h1 t) (cB.h2 t) (frobNormC_nonneg _) cA.ha)
    nlinarith [cA.h3 t, cB.h3 t]

/-- For a skew-Hermitian `Y`, the curve `t ↦ exp (t • Y)` is such a curve with the bound `‖Y‖`. -/
def SmoothUnitaryCurve.expSkew {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) (hY : Yᴴ = -Y) : SmoothUnitaryCurve (fun t : ℝ ↦ NormedSpace.exp (t • Y)) (frobNormC Y) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Y)) (NormedSpace.exp (t • Y) * Y) t := fun t ↦ hasDerivAt_exp_smul_const Y t
  have hexp_star : ∀ t : ℝ, (NormedSpace.exp (t • Y))ᴴ = NormedSpace.exp (-(t • Y))
  intro t
  have hst : (t • Y)ᴴ = -(t • Y)
  rw [Matrix.conjTranspose_smul, star_trivial, hY, smul_neg]
  rw [← Matrix.exp_conjTranspose, hst]
  have hunitL : ∀ t : ℝ, (NormedSpace.exp (t • Y))ᴴ * NormedSpace.exp (t • Y) = 1
  intro t
  rw [hexp_star t, ← Matrix.exp_add_of_commute (-(t • Y)) (t • Y) (Commute.neg_left (Commute.refl _)), neg_add_cancel, NormedSpace.exp_zero]
  have hunitR : ∀ t : ℝ, NormedSpace.exp (t • Y) * (NormedSpace.exp (t • Y))ᴴ = 1
  intro t
  rw [hexp_star t, ← Matrix.exp_add_of_commute (t • Y) (-(t • Y)) (Commute.neg_right (Commute.refl _)), add_neg_cancel, NormedSpace.exp_zero]
  exact
    { ha := frobNormC_nonneg Y
      A1 := fun t ↦ NormedSpace.exp (t • Y) * Y
      A2 := fun t ↦ NormedSpace.exp (t • Y) * (Y * Y)
      A3 := fun t ↦ NormedSpace.exp (t • Y) * (Y * Y * Y)
      hd1 := hderiv
      hd2 := fun t ↦ by
        have h := (hderiv t).mul_const Y
        rw [Matrix.mul_assoc] at h
        exact h
      hd3 := fun t ↦ by
        have h := (hderiv t).mul_const (Y * Y)
        rw [Matrix.mul_assoc] at h
        have he : Y * (Y * Y) = Y * Y * Y := (Matrix.mul_assoc Y Y Y).symm
        rw [he] at h
        exact h
      hunitL := hunitL
      hunitR := hunitR
      h1 := fun t ↦ by rw [frobNormC_unitary_mul (hunitL t)]
      h2 := fun t ↦ by
        rw [frobNormC_unitary_mul (hunitL t), sq]
        exact frobNormC_mul_le Y Y
      h3 := fun t ↦ by
        rw [frobNormC_unitary_mul (hunitL t)]
        calc frobNormC (Y * Y * Y) ≤ frobNormC (Y * Y) * frobNormC Y := frobNormC_mul_le _ _
          _ ≤ (frobNormC Y * frobNormC Y) * frobNormC Y :=
              mul_le_mul_of_nonneg_right (frobNormC_mul_le Y Y) (frobNormC_nonneg Y)
          _ = frobNormC Y ^ 3 := by ring }

/-- **`SIB1` (`plaquette_exact_cubic_remainder_le`).** For four skew-Hermitian matrices `Y 0, …, Y 3` and a unitary `U_p`, the function `f t = d - Re Tr (exp (t Y 0) exp (t Y 1) exp (t Y 2) exp (t Y 3) U_p)` has derivatives `f1`, `f2`, `f3` of the first three orders at every `t`, with `|f3 t| ≤ √d (∑ k, ‖Y k‖)³` at every `t` and `|f 1 - f 0 - f1 0 - (1/2) f2 0| ≤ (√d / 6) (∑ k, ‖Y k‖)³`. -/
theorem plaquette_exact_cubic_remainder_le {d : ℕ} (Y : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ k, (Y k)ᴴ = -Y k) (Up : Matrix (Fin d) (Fin d) ℂ) (hUp : Upᴴ * Up = 1) : let P : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ NormedSpace.exp (t • Y 0) * NormedSpace.exp (t • Y 1) * NormedSpace.exp (t • Y 2) * NormedSpace.exp (t • Y 3); let f : ℝ → ℝ := fun t ↦ (d : ℝ) - (P t * Up).trace.re; ∃ f1 f2 f3 : ℝ → ℝ, (∀ t, HasDerivAt f (f1 t) t) ∧ (∀ t, HasDerivAt f1 (f2 t) t) ∧ (∀ t, HasDerivAt f2 (f3 t) t) ∧ (∀ t, |f3 t| ≤ Real.sqrt (d : ℝ) * (∑ k : Fin 4, frobNormC (Y k)) ^ 3) ∧ |f 1 - f 0 - f1 0 - (1 / 2 : ℝ) * f2 0| ≤ (Real.sqrt (d : ℝ) / 6) * (∑ k : Fin 4, frobNormC (Y k)) ^ 3 := by
  intro P f
  let c0 := SmoothUnitaryCurve.expSkew (Y 0) (hY 0)
  let c1 := SmoothUnitaryCurve.expSkew (Y 1) (hY 1)
  let c2 := SmoothUnitaryCurve.expSkew (Y 2) (hY 2)
  let c3 := SmoothUnitaryCurve.expSkew (Y 3) (hY 3)
  let cP := ((c0.mul c1).mul c2).mul c3
  have hsum : frobNormC (Y 0) + frobNormC (Y 1) + frobNormC (Y 2) + frobNormC (Y 3) = ∑ k : Fin 4, frobNormC (Y k)
  rw [Fin.sum_univ_four]
  let L_tr : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ -(M * Up).trace.re
      map_add' := fun A B ↦ by
        rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        ring
      map_smul' := fun r A ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]
        ring }
  let CL := LinearMap.toContinuousLinearMap L_tr
  let f1 : ℝ → ℝ := fun t ↦ -(cP.A1 t * Up).trace.re
  let f2 : ℝ → ℝ := fun t ↦ -(cP.A2 t * Up).trace.re
  let f3 : ℝ → ℝ := fun t ↦ -(cP.A3 t * Up).trace.re
  have hd1 : ∀ t, HasDerivAt f (f1 t) t
  intro t
  have h : HasDerivAt (fun s : ℝ ↦ CL (P s)) (CL (cP.A1 t)) t := CL.hasFDerivAt.comp_hasDerivAt t (cP.hd1 t)
  have hf_eq : f = fun s : ℝ ↦ (d : ℝ) + CL (P s)
  funext s
  change (d : ℝ) - (P s * Up).trace.re = (d : ℝ) + -(P s * Up).trace.re
  ring
  rw [hf_eq]
  exact h.const_add (d : ℝ)
  have hd2 : ∀ t, HasDerivAt f1 (f2 t) t
  intro t
  exact CL.hasFDerivAt.comp_hasDerivAt t (cP.hd2 t)
  have hd3 : ∀ t, HasDerivAt f2 (f3 t) t
  intro t
  exact CL.hasFDerivAt.comp_hasDerivAt t (cP.hd3 t)
  have hf3_le : ∀ t, |f3 t| ≤ Real.sqrt (d : ℝ) * (∑ k : Fin 4, frobNormC (Y k)) ^ 3
  intro t
  have htr_eq : f3 t = -frobInnerC (Upᴴ) (cP.A3 t)
  dsimp [f3, frobInnerC]
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [htr_eq, abs_neg]
  have hcs := abs_frobInnerC_le Upᴴ (cP.A3 t)
  have hUpH : frobNormC Upᴴ = Real.sqrt (d : ℝ)
  have hUpR : Up * Upᴴ = 1 := mul_eq_one_comm.mp hUp
  have h := frobNormC_of_unitary (V := Upᴴ) (by rw [Matrix.conjTranspose_conjTranspose]; exact hUpR)
  exact h
  rw [hUpH] at hcs
  have h3 : frobNormC (cP.A3 t) ≤ (∑ k : Fin 4, frobNormC (Y k)) ^ 3 := le_of_le_of_eq (cP.h3 t) (congrArg (fun x : ℝ ↦ x ^ 3) hsum)
  exact hcs.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  refine ⟨f1, f2, f3, hd1, hd2, hd3, hf3_le, ?_⟩
  have hrem := abs_taylor_cubic_remainder_le hd1 hd2 hd3 (fun t _ ↦ hf3_le t)
  linarith [show Real.sqrt (d : ℝ) * (∑ k : Fin 4, frobNormC (Y k)) ^ 3 / 6 = Real.sqrt (d : ℝ) / 6 * (∑ k : Fin 4, frobNormC (Y k)) ^ 3 by ring]
end MatrixCurveBounds
end PlaquetteCubicRemainder

/-! ## Section 2 (`SIB2`). The logarithm of a determinant between two bounds relative to the matrix -/

section TwoSidedRelativeLoewner

/-- Upper scalar bound: `log(1 + x) ≤ x - x² / (2κ)` for `κ ≥ 1`, `-1 < x ≤ κ - 1`. -/
theorem scalar_log_one_add_le_sub_sq {κ x : ℝ} (hκ : 1 ≤ κ) (hx_lo : -1 < x) (hx_hi : x ≤ κ - 1) : Real.log (1 + x) ≤ x - x ^ 2 / (2 * κ) := by
  have hκ0 : 0 < κ
  linarith
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / (2 * κ)
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt f (t * (t + 1 - κ) / (κ * (1 + t))) t
  intro t ht
  have ht1 : 0 < 1 + t
  linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t
  exact ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1.ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * κ)) (t / κ) t
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t
  simpa using (hasDerivAt_pow 2 t)
  refine (hsq.div_const (2 * κ)).congr_deriv ?_
  field_simp [hκ0.ne']
  refine ((h1.sub (hasDerivAt_id t)).add h2).congr_deriv ?_
  field_simp [ht1.ne', hκ0.ne']
  ring
  have hf0 : f 0 = 0
  simp [f]
  have hfx : f x ≤ 0
  rcases le_or_gt 0 x with hx0 | hx0
  have hanti : AntitoneOn f (Set.Icc 0 x)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt) (fun t ht ↦ (hderiv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
  have ht' : t ∈ Set.Icc 0 x := interior_subset ht
  rw [(hderiv t (by linarith [ht'.1])).deriv]
  have ht1 : 0 < 1 + t
  linarith [ht'.1]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_iff.mpr (Or.inl ⟨ht'.1, by linarith [ht'.2]⟩)) (mul_pos hκ0 ht1).le
  linarith [hanti (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0]
  have hmono : MonotoneOn f (Set.Icc x 0)
  refine monotoneOn_of_deriv_nonneg (convex_Icc x 0) (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt) (fun t ht ↦ (hderiv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
  have ht' : t ∈ Set.Icc x 0 := interior_subset ht
  rw [(hderiv t (by linarith [ht'.1])).deriv]
  have ht1 : 0 < 1 + t
  linarith [ht'.1]
  exact div_nonneg (mul_nonneg_iff.mpr (Or.inr ⟨ht'.2, by linarith [ht'.2]⟩)) (mul_pos hκ0 ht1).le
  linarith [hmono (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0.le]
  dsimp [f] at hfx
  linarith

/-- Lower scalar bound: `x - x² / (2α) ≤ log(1 + x)` for `0 < α ≤ 1` and `α - 1 ≤ x`. -/
theorem scalar_log_one_add_ge_sub_sq {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx_lo : α - 1 ≤ x) : x - x ^ 2 / (2 * α) ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / (2 * α)
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt g (t * (t + 1 - α) / (α * (1 + t))) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * α)) (t / α) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      refine (hsq.div_const (2 * α)).congr_deriv ?_
      field_simp [hα0.ne']
    refine ((h1.sub (hasDerivAt_id t)).add h2).congr_deriv ?_
    field_simp [ht1.ne', hα0.ne']
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hmono : MonotoneOn g (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv t
            (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        have ht' : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hderiv t (by linarith [ht'.1])).deriv]
        have ht1 : 0 < 1 + t := by linarith [ht'.1]
        exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.1])) (mul_pos hα0 ht1).le
      have h := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
      linarith
    · have hanti : AntitoneOn g (Set.Icc x 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x 0)
          (fun t ht ↦ (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv t
            (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        have ht' : t ∈ Set.Icc x 0 := interior_subset ht
        rw [(hderiv t (by linarith [ht'.1])).deriv]
        have ht1 : 0 < 1 + t := by linarith [ht'.1]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_iff.mpr (Or.inr ⟨ht'.2, by linarith [ht'.1]⟩)) (mul_pos hα0 ht1).le
      have h := hanti (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0.le
      linarith
  dsimp only [g] at hgx
  linarith
lemma real_symm_spectral_decomp {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} (hM : M.IsSymm) : ∃ (U : Matrix I I ℝ) (lam : I → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal lam * Uᵀ := by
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

/-- The quadratic form of `U diag(lam) Uᵀ` at `U u`, `U` orthogonal, is `∑ lam i (u i) ^ 2`. -/
private lemma quadForm_orth_mulVec_sib {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    dotProduct (U.mulVec u) ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := by
            rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The quadratic form of `S H S` at `w`, `S` symmetric, is the quadratic form of `H` at `S w`. -/
private lemma quadForm_conj_sib {I : Type*} [Fintype I] (S H : Matrix I I ℝ)
    (hS : Sᵀ = S) (w : I → ℝ) :
    dotProduct w ((S * H * S).mulVec w) = dotProduct (S.mulVec w) (H.mulVec (S.mulVec w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS]

/-- A vector `W e_i`, `W` orthogonal, is not zero. -/
private lemma orth_mulVec_single_ne_zero_sib {I : Type*} [Fintype I] [DecidableEq I]
    {W : Matrix I I ℝ} (hW : Wᵀ * W = 1) (i : I) : W.mulVec (Pi.single i (1 : ℝ)) ≠ 0 := by
  intro h0
  have h1 : (Wᵀ * W).mulVec (Pi.single i (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [hW, Matrix.one_mulVec] at h1
  have hi := congrFun h1 i
  simp at hi

/-- `∑ j, ν j (e_i j) ^ 2 = ν i`. -/
private lemma sum_mul_single_sq_sib {I : Type*} [Fintype I] [DecidableEq I] (ν : I → ℝ) (i : I) :
    ∑ j : I, ν j * (Pi.single i (1 : ℝ) : I → ℝ) j ^ 2 = ν i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The eigenvalues of a symmetric matrix with a positive form are positive. -/
private lemma eigen_pos_of_posDef_sib {I : Type*} [Fintype I] [DecidableEq I]
    {K U : Matrix I I ℝ} {lam : I → ℝ} (hUtU : Uᵀ * U = 1)
    (hK_diag : K = U * Matrix.diagonal lam * Uᵀ)
    (hK_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (K.mulVec v)) (i : I) : 0 < lam i := by
  have hq : dotProduct (U.mulVec (Pi.single i 1)) (K.mulVec (U.mulVec (Pi.single i 1))) =
      lam i := by
    rw [hK_diag, quadForm_orth_mulVec_sib hUtU lam (Pi.single i 1), sum_mul_single_sq_sib lam i]
  rw [← hq]
  exact hK_pos _ (orth_mulVec_single_ne_zero_sib hUtU i)

/-- The determinant of `U diag(lam) Uᵀ`, `U` orthogonal, is `∏ lam i`. -/
private lemma det_orth_diag_sib {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) :
    (U * Matrix.diagonal lam * Uᵀ).det = ∏ i : I, lam i := by
  have hUdet2 : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUtU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  calc U.det * (∏ i : I, lam i) * U.det = (U.det * U.det) * (∏ i : I, lam i) := by ring
    _ = ∏ i : I, lam i := by rw [hUdet2, one_mul]

/-- **`SIB2` (`half_log_det_add_relative_sandwich`).** For real symmetric `K` with a positive form, real symmetric `P`, and `0 < α ≤ 1 ≤ κ` with `α vᵀ K v ≤ vᵀ (K + P) v ≤ κ vᵀ K v` for every `v`: `det K > 0`, `det (K + P) > 0`, and `(1/2) Tr (K⁻¹ P) - (1/(4α)) Tr ((K⁻¹ P)²) ≤ (1/2) (log det (K + P) - log det K) ≤ (1/2) Tr (K⁻¹ P) - (1/(4κ)) Tr ((K⁻¹ P)²)`. -/
theorem half_log_det_add_relative_sandwich {I : Type*} [Fintype I] [DecidableEq I] {K P : Matrix I I ℝ} (hK : K.IsSymm) (hP : P.IsSymm) (hK_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (K.mulVec v)) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 1 ≤ κ) (hlo : ∀ v : I → ℝ, α * dotProduct v (K.mulVec v) ≤ dotProduct v ((K + P).mulVec v)) (hhi : ∀ v : I → ℝ, dotProduct v ((K + P).mulVec v) ≤ κ * dotProduct v (K.mulVec v)) : 0 < K.det ∧ 0 < (K + P).det ∧ (1 / 2 : ℝ) * Matrix.trace (K⁻¹ * P) - (1 / (4 * α)) * Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) ≤ (1 / 2 : ℝ) * (Real.log (K + P).det - Real.log K.det) ∧ (1 / 2 : ℝ) * (Real.log (K + P).det - Real.log K.det) ≤ (1 / 2 : ℝ) * Matrix.trace (K⁻¹ * P) - (1 / (4 * κ)) * Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) := by
  obtain ⟨U, lam, hUtU, hUUt, hK_diag⟩ := real_symm_spectral_decomp hK
  have hsingle_ne : ∀ (W : Matrix I I ℝ), Wᵀ * W = 1 → ∀ i : I,
      W.mulVec (Pi.single i (1 : ℝ)) ≠ 0 := by
    intro W hW i h0
    have h1 : (Wᵀ * W).mulVec (Pi.single i (1 : ℝ)) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [hW, Matrix.one_mulVec] at h1
    have hi := congrFun h1 i
    simp at hi
  have hsingle_sum : ∀ (ν : I → ℝ) (i : I),
      ∑ j : I, ν j * (Pi.single i (1 : ℝ) : I → ℝ) j ^ 2 = ν i := by
    intro ν i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hlam_pos : ∀ i : I, 0 < lam i := by
    intro i
    have hq : dotProduct (U.mulVec (Pi.single i 1)) (K.mulVec (U.mulVec (Pi.single i 1))) =
        lam i := by
      rw [hK_diag, quadForm_orth_mulVec_sib hUtU lam (Pi.single i 1), hsingle_sum lam i]
    rw [← hq]
    exact hK_pos _ (hsingle_ne U hUtU i)
  have hUdet2 : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUtU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hK_inv : K⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hK_diag]
    calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ lam i * (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun i : I ↦ lam i * (lam i)⁻¹) = fun _ ↦ (1 : ℝ) := by
              funext i
              exact mul_inv_cancel₀ (ne_of_gt (hlam_pos i))
            rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hKdet_eq : K.det = ∏ i : I, lam i := by
    rw [hK_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc U.det * (∏ i : I, lam i) * U.det = (U.det * U.det) * (∏ i : I, lam i) := by ring
      _ = ∏ i : I, lam i := by rw [hUdet2, one_mul]
  have hKdet_pos : 0 < K.det := hKdet_eq ▸ Finset.prod_pos fun i _ ↦ hlam_pos i
  set S : Matrix I I ℝ := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ with hS_def
  have hS_symm : Sᵀ = S := by
    rw [hS_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * S = K⁻¹ := by
    rw [hS_def, hK_inv]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
            · rfl
  have hSKS : S * K * S = 1 := by
    rw [hS_def, hK_diag]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal lam * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · have hs : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
              have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
                Real.mul_self_sqrt (hlam_pos i).le
              field_simp [hs]
              linarith
            · rfl
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hSdet2 : S.det * S.det = K.det⁻¹ := by
    have h1 : (S * K * S).det = 1 := by rw [hSKS, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hne : K.det ≠ 0 := ne_of_gt hKdet_pos
    field_simp [hne]
    linarith
  set M : Matrix I I ℝ := S * (K + P) * S with hM_def
  have hKP_symm : (K + P)ᵀ = K + P := by
    rw [Matrix.transpose_add, hK.eq, hP.eq]
  have hM_symm : M.IsSymm := by
    change (S * (K + P) * S)ᵀ = S * (K + P) * S
    rw [Matrix.transpose_mul, hS_symm, Matrix.transpose_mul, hS_symm, hKP_symm]
    exact (Matrix.mul_assoc S (K + P) S).symm
  obtain ⟨V, μ, hVtV, hVVt, hM_diag⟩ := real_symm_spectral_decomp hM_symm
  have hVdet2 : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hVtV
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hμ_bd : ∀ i : I, α ≤ μ i ∧ μ i ≤ κ := by
    intro i
    have hwM : dotProduct (V.mulVec (Pi.single i 1)) (M.mulVec (V.mulVec (Pi.single i 1))) =
        μ i := by
      rw [hM_diag, quadForm_orth_mulVec_sib hVtV μ (Pi.single i 1), hsingle_sum μ i]
    have hμ_eq : μ i = dotProduct (S.mulVec (V.mulVec (Pi.single i 1)))
        ((K + P).mulVec (S.mulVec (V.mulVec (Pi.single i 1)))) := by
      rw [← hwM]
      exact quadForm_conj_sib S (K + P) hS_symm _
    have hwK : dotProduct (S.mulVec (V.mulVec (Pi.single i 1)))
        (K.mulVec (S.mulVec (V.mulVec (Pi.single i 1)))) =
        dotProduct (V.mulVec (Pi.single i 1)) (V.mulVec (Pi.single i (1 : ℝ))) := by
      have h1 := quadForm_conj_sib S K hS_symm (V.mulVec (Pi.single i (1 : ℝ)))
      rw [hSKS, Matrix.one_mulVec] at h1
      exact h1.symm
    have hww : dotProduct (V.mulVec (Pi.single i 1)) (V.mulVec (Pi.single i (1 : ℝ))) = 1 := by
      have h1 := quadForm_orth_mulVec_sib hVtV (fun _ : I ↦ (1 : ℝ)) (Pi.single i 1)
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt, Matrix.one_mulVec] at h1
      rw [h1]
      exact hsingle_sum (fun _ : I ↦ (1 : ℝ)) i
    refine ⟨?_, ?_⟩
    · rw [hμ_eq]
      have h1 := hlo (S.mulVec (V.mulVec (Pi.single i (1 : ℝ))))
      rw [hwK, hww, mul_one] at h1
      exact h1
    · rw [hμ_eq]
      have h1 := hhi (S.mulVec (V.mulVec (Pi.single i (1 : ℝ))))
      rw [hwK, hww, mul_one] at h1
      exact h1
  have hμ_pos : ∀ i : I, 0 < μ i := fun i ↦ lt_of_lt_of_le hα0 (hμ_bd i).1
  set Kc : Matrix I I ℝ := S * P * S with hKc_def
  have hKc_eq : Kc = M - 1 := by
    rw [hKc_def, hM_def, Matrix.mul_add, Matrix.add_mul, hSKS, add_sub_cancel_left]
  have hKc_diag : Kc = V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ := by
    rw [hKc_eq, hM_diag]
    have h1 : (1 : Matrix I I ℝ) = V * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
    conv_lhs => arg 2; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have htr_K1 : Matrix.trace Kc = ∑ i : I, (μ i - 1) := by
    rw [hKc_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hKc_sq : Kc * Kc = V * Matrix.diagonal (fun i ↦ (μ i - 1) * (μ i - 1)) * Vᵀ := by
    rw [hKc_diag]
    calc V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ *
          (V * Matrix.diagonal (fun i ↦ μ i - 1) * Vᵀ)
        = V * (Matrix.diagonal (fun i ↦ μ i - 1) * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ μ i - 1)) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ (μ i - 1) * (μ i - 1)) * Vᵀ := by
            rw [hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have htr_K2 : Matrix.trace (Kc * Kc) = ∑ i : I, (μ i - 1) * (μ i - 1) := by
    rw [hKc_sq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htr_Y1 : Matrix.trace (K⁻¹ * P) = ∑ i : I, (μ i - 1) := by
    rw [← htr_K1, hKc_def, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S, Matrix.mul_assoc]
  have htr_Y2 : Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) = ∑ i : I, (μ i - 1) * (μ i - 1) := by
    rw [← htr_K2, hKc_def]
    calc Matrix.trace (K⁻¹ * P * (K⁻¹ * P))
        = Matrix.trace (S * (S * P * S * S * P)) := by
            rw [← hSS]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * P * S * S * P) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * P * S * (S * P * S)) := by simp only [Matrix.mul_assoc]
  have hMdet_eq : M.det = ∏ i : I, μ i := by
    rw [hM_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc V.det * (∏ i : I, μ i) * V.det = (V.det * V.det) * (∏ i : I, μ i) := by ring
      _ = ∏ i : I, μ i := by rw [hVdet2, one_mul]
  have hMdet_ratio : M.det = (K + P).det / K.det := by
    rw [hM_def, Matrix.det_mul, Matrix.det_mul, div_eq_mul_inv]
    calc S.det * (K + P).det * S.det = (K + P).det * (S.det * S.det) := by ring
      _ = (K + P).det * K.det⁻¹ := by rw [hSdet2]
  have hprod_pos : 0 < ∏ i : I, μ i := Finset.prod_pos fun i _ ↦ hμ_pos i
  have hKPdet_pos : 0 < (K + P).det := by
    have h1 : 0 < (K + P).det / K.det := by
      rw [← hMdet_ratio, hMdet_eq]
      exact hprod_pos
    have h2 := mul_pos h1 hKdet_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hKdet_pos)] at h2
  have hlog_eq : Real.log (K + P).det - Real.log K.det = ∑ i : I, Real.log (μ i) := by
    rw [← Real.log_div (ne_of_gt hKPdet_pos) (ne_of_gt hKdet_pos), ← hMdet_ratio, hMdet_eq,
      Real.log_prod fun i _ ↦ ne_of_gt (hμ_pos i)]
  have hsum_le : ∑ i : I, Real.log (μ i) ≤
      ∑ i : I, ((μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * κ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := scalar_log_one_add_le_sub_sq hκ (x := μ i - 1) (by linarith [hμ_pos i])
      (by linarith [(hμ_bd i).2])
    have h2 : (1 : ℝ) + (μ i - 1) = μ i := by ring
    rw [h2] at h1
    calc Real.log (μ i) ≤ (μ i - 1) - (μ i - 1) ^ 2 / (2 * κ) := h1
      _ = (μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * κ) := by ring
  have hsum_ge : ∑ i : I, ((μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * α)) ≤
      ∑ i : I, Real.log (μ i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := scalar_log_one_add_ge_sub_sq hα0 hα1 (x := μ i - 1) (by linarith [(hμ_bd i).1])
    have h2 : (1 : ℝ) + (μ i - 1) = μ i := by ring
    rw [h2] at h1
    calc (μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * α)
        = (μ i - 1) - (μ i - 1) ^ 2 / (2 * α) := by ring
      _ ≤ Real.log (μ i) := h1
  have hrhs : ∀ c : ℝ, ∑ i : I, ((μ i - 1) - (μ i - 1) * (μ i - 1) / (2 * c)) =
      (∑ i : I, (μ i - 1)) - 2 * ((1 / (4 * c)) * ∑ i : I, (μ i - 1) * (μ i - 1)) := by
    intro c
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨hKdet_pos, hKPdet_pos, ?_, ?_⟩
  · rw [hlog_eq, htr_Y1, htr_Y2]
    linarith [hsum_ge, hrhs α]
  · rw [hlog_eq, htr_Y1, htr_Y2]
    linarith [hsum_le, hrhs κ]
end TwoSidedRelativeLoewner

/-! ## Section 3 (`SIB3`). The Gaussian integral of a matrix, and an integral near it -/

section CurvedLaplaceIntegral

/-- Fubini product integral on `Fin n → ℝ` against Lebesgue `volume`. -/
theorem integral_prod_fin {n : ℕ} (f : Fin n → ℝ → ℝ) : (∫ x : Fin n → ℝ, ∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∫ t : ℝ, f i t :=
  MeasureTheory.integral_fintype_prod_volume_eq_prod f

/-- Orthogonal matrix `U` (`U * Uᵀ = 1`, `Uᵀ * U = 1`) preserves Lebesgue `volume` on `Fin n → ℝ`. -/
lemma volume_preserving_orth_mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) : MeasurePreserving (fun y : Fin n → ℝ ↦ U.mulVec y) volume volume := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r x ↦ Matrix.mulVec_smul U r x
      invFun := Uᵀ.mulVec
      left_inv := fun y ↦ by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      right_inv := fun y ↦ by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec] }
  have hdet_sq : (LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ^ 2 = 1
  have hmat : LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Uᵀ.det
  change LinearMap.det (Matrix.toLin' Uᵀ) = Uᵀ.det
  exact LinearMap.det_toLin' Uᵀ
  rw [hmat, sq]
  have h := congrArg Matrix.det hUtU
  rw [Matrix.det_mul, Matrix.det_one] at h
  rw [Matrix.det_transpose] at h ⊢
  exact h
  have habs_det : |LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1
  have h1 : |LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| ^ 2 = 1
  rw [sq_abs]
  exact hdet_sq
  nlinarith [abs_nonneg (LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))]
  have hmeas : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  have hpre := MeasureTheory.Measure.addHaar_preimage_linearEquiv volume e s
  rw [habs_det, ENNReal.ofReal_one, one_mul] at hpre
  rw [Measure.map_apply (show Measurable (fun y : Fin n → ℝ ↦ U.mulVec y) from hmeas) hs]
  exact hpre

/-- (`integral_gaussian_matrix_posDef`) For a real symmetric `H` on `Fin n` with a positive form: `det H > 0`, the function `x ↦ exp (-(1/2) xᵀ H x)` is integrable, its integral is `√((2π)ⁿ / det H)`, and the logarithm of the integral is `(n/2) log (2π) - (1/2) log det H`. -/
theorem integral_gaussian_matrix_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hH_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) : 0 < H.det ∧ Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) ∧ (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) = Real.sqrt ((2 * Real.pi) ^ n / H.det) ∧ Real.log (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) = ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det := by
  obtain ⟨U, lam, hUtU, hUUt, hH_diag⟩ := real_symm_spectral_decomp hH
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ eigen_pos_of_posDef_sib hUtU hH_diag hH_pos i
  have hHdet_eq : H.det = ∏ i : Fin n, lam i
  rw [hH_diag]
  exact det_orth_diag_sib hUtU lam
  have hHdet_pos : 0 < H.det
  rw [hHdet_eq]
  exact Finset.prod_pos fun i _ ↦ hlam_pos i
  have hmp := volume_preserving_orth_mulVec hUtU hUUt
  have hquad_orth : ∀ y : Fin n → ℝ, dotProduct (U.mulVec y) (H.mulVec (U.mulVec y)) = ∑ i : Fin n, lam i * (y i) ^ 2
  intro y
  rw [hH_diag]
  exact quadForm_orth_mulVec_sib hUtU lam y
  have hcomp_eq : (fun y : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct (U.mulVec y) (H.mulVec (U.mulVec y)))) = fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(lam i / 2) * (y i) ^ 2)
  funext y
  rw [hquad_orth y, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  ring
  have hint_prod : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(lam i / 2) * (y i) ^ 2))
  have h1d : ∀ i : Fin n, Integrable (fun t : ℝ ↦ Real.exp (-(lam i / 2) * t ^ 2)) := fun i ↦ integrable_exp_neg_mul_sq (by linarith [hlam_pos i] : 0 < lam i / 2)
  exact MeasureTheory.Integrable.fintype_prod (f := fun i t ↦ Real.exp (-(lam i / 2) * t ^ 2)) (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) h1d
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := U.mulVec
      invFun := Uᵀ.mulVec
      left_inv := fun y ↦ by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      right_inv := fun y ↦ by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      measurable_toFun := hmp.measurable
      measurable_invFun := (volume_preserving_orth_mulVec (U := Uᵀ) (by rw [Matrix.transpose_transpose]; exact hUUt) (by rw [Matrix.transpose_transpose]; exact hUtU)).measurable }
  have hemb : MeasurableEmbedding (fun y : Fin n → ℝ ↦ U.mulVec y) := e.measurableEmbedding
  have hint_H : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)))
  have hcomp : Integrable ((fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) ∘ fun y : Fin n → ℝ ↦ U.mulVec y)
  change Integrable (fun y : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct (U.mulVec y) (H.mulVec (U.mulVec y))))
  rw [hcomp_eq]
  exact hint_prod
  exact (hmp.integrable_comp_emb hemb).mp hcomp
  have hval : (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) = Real.sqrt ((2 * Real.pi) ^ n / H.det)
  rw [← hmp.integral_comp hemb (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)))]
  change (∫ y : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct (U.mulVec y) (H.mulVec (U.mulVec y)))) = Real.sqrt ((2 * Real.pi) ^ n / H.det)
  rw [hcomp_eq, integral_prod_fin (fun i t ↦ Real.exp (-(lam i / 2) * t ^ 2))]
  have h1d : ∀ i : Fin n, (∫ t : ℝ, Real.exp (-(lam i / 2) * t ^ 2)) = Real.sqrt (2 * Real.pi / lam i)
  intro i
  have h := integral_gaussian (lam i / 2)
  have hpi : Real.pi / (lam i / 2) = 2 * Real.pi / lam i
  field_simp [(hlam_pos i).ne']
  simpa [neg_mul, hpi] using h
  simp_rw [h1d]
  have hprod_sqrt : (∏ i : Fin n, Real.sqrt (2 * Real.pi / lam i)) = Real.sqrt (∏ i : Fin n, (2 * Real.pi / lam i))
  have hsq : (∏ i : Fin n, Real.sqrt (2 * Real.pi / lam i)) ^ 2 = ∏ i : Fin n, (2 * Real.pi / lam i)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (div_nonneg (by positivity) (hlam_pos i).le)
  rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _)]
  rw [hprod_sqrt, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hHdet_eq]
  have hlog : Real.log (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) = ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det
  rw [hval, Real.log_sqrt (div_nonneg (by positivity) hHdet_pos.le), Real.log_div (pow_pos (by positivity) n).ne' hHdet_pos.ne', Real.log_pow]
  ring
  exact ⟨hHdet_pos, hint_H, hval, hlog⟩

/-- **`SIB3` (`curved_laplace_integral_log_sandwich`).** For a real symmetric `H` with a positive form, a measurable set `B`, a measurable `R` with `|R x| ≤ ε₀ + (ε₂/2) xᵀ H x` on `B`, `0 ≤ ε₂ < 1`, and `τ < 1` with `∫ over the complement of B of exp (-((1+ε₂)/2) xᵀ H x) ≤ τ ∫ exp (-((1+ε₂)/2) xᵀ H x)`: the integral `I_B = ∫ over B of exp (-(1/2) xᵀ H x - R x)` is positive and `(n/2) log (2π) - (1/2) log det H - (n/2) log (1+ε₂) - ε₀ + log (1-τ) ≤ log I_B ≤ (n/2) log (2π) - (1/2) log det H - (n/2) log (1-ε₂) + ε₀`. -/
theorem curved_laplace_integral_log_sandwich {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hH_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {R : (Fin n → ℝ) → ℝ} (hR_meas : Measurable R) {ε₀ ε₂ τ : ℝ} (hε₂_nn : 0 ≤ ε₂) (hε₂_lt : ε₂ < 1) (hτ_lt : τ < 1) (hR_bound : ∀ x ∈ B, |R x| ≤ ε₀ + (ε₂ / 2) * dotProduct x (H.mulVec x)) (htail : (∫ x in Bᶜ, Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x))) ≤ τ * ∫ x : Fin n → ℝ, Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x))) : let I_B : ℝ := ∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x); 0 < I_B ∧ ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det - ((n : ℝ) / 2) * Real.log (1 + ε₂) - ε₀ + Real.log (1 - τ) ≤ Real.log I_B ∧ Real.log I_B ≤ ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det - ((n : ℝ) / 2) * Real.log (1 - ε₂) + ε₀ := by
  intro I_B
  have h1m : 0 < 1 - ε₂
  linarith
  have h1p : 0 < 1 + ε₂
  linarith
  have h1τ : 0 < 1 - τ
  linarith
  have hHm : ((1 - ε₂) • H).IsSymm := hH.smul (1 - ε₂)
  have hHp : ((1 + ε₂) • H).IsSymm := hH.smul (1 + ε₂)
  have hHm_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (((1 - ε₂) • H).mulVec v)
  intro v hv
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos h1m (hH_pos v hv)
  have hHp_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (((1 + ε₂) • H).mulVec v)
  intro v hv
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos h1p (hH_pos v hv)
  obtain ⟨hHdet_pos, _, _, _⟩ := integral_gaussian_matrix_posDef hH hH_pos
  obtain ⟨hHmdet_pos, hint_m, hval_m, hlog_m⟩ := integral_gaussian_matrix_posDef hHm hHm_pos
  obtain ⟨hHpdet_pos, hint_p, hval_p, hlog_p⟩ := integral_gaussian_matrix_posDef hHp hHp_pos
  have hquad_smul : ∀ (c : ℝ) (x : Fin n → ℝ), -(1 / 2 : ℝ) * dotProduct x ((c • H).mulVec x) = -(c / 2) * dotProduct x (H.mulVec x)
  intro c x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring
  have hfun : ∀ c : ℝ, (fun x : Fin n → ℝ ↦ Real.exp (-(c / 2) * dotProduct x (H.mulVec x))) = fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x ((c • H).mulVec x))
  intro c
  funext x
  rw [hquad_smul c x]
  have hint_m' : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-((1 - ε₂) / 2) * dotProduct x (H.mulVec x)))
  rw [hfun (1 - ε₂)]
  exact hint_m
  have hint_p' : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x)))
  rw [hfun (1 + ε₂)]
  exact hint_p
  have hpt_hi : ∀ x ∈ B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x) ≤ Real.exp ε₀ * Real.exp (-((1 - ε₂) / 2) * dotProduct x (H.mulVec x))
  intro x hx
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := (abs_le.mp (hR_bound x hx)).1
  linarith
  have hpt_lo : ∀ x ∈ B, Real.exp (-ε₀) * Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x)) ≤ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x)
  intro x hx
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := (abs_le.mp (hR_bound x hx)).2
  linarith
  have hmeas_int : Measurable (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x))
  have hq_cont : Continuous (fun x : Fin n → ℝ ↦ dotProduct x (H.mulVec x))
  unfold dotProduct Matrix.mulVec
  refine continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul ?_
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact Real.continuous_exp.measurable.comp ((continuous_const.mul hq_cont).measurable.sub hR_meas)
  have hint_B : IntegrableOn (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x)) B
  refine (hint_m'.const_mul (Real.exp ε₀)).integrableOn.mono' hmeas_int.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hB] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hpt_hi x hx
  have hIB_hi : I_B ≤ Real.exp ε₀ * ∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (((1 - ε₂) • H).mulVec x))
  refine (calc I_B ≤ ∫ x in B, Real.exp ε₀ * Real.exp (-((1 - ε₂) / 2) * dotProduct x (H.mulVec x)) := ?_
      _ = Real.exp ε₀ * ∫ x in B, Real.exp (-((1 - ε₂) / 2) * dotProduct x (H.mulVec x)) := MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp ε₀ * ∫ x : Fin n → ℝ, Real.exp (-((1 - ε₂) / 2) * dotProduct x (H.mulVec x)) := ?_
      _ = Real.exp ε₀ * ∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (((1 - ε₂) • H).mulVec x)) := ?_)
  refine MeasureTheory.setIntegral_mono_on hint_B (hint_m'.const_mul (Real.exp ε₀)).integrableOn hB hpt_hi
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact MeasureTheory.setIntegral_le_integral hint_m' (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
  simp_rw [hquad_smul]
  have hIB_lo : Real.exp (-ε₀) * (1 - τ) * (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (((1 + ε₂) • H).mulVec x))) ≤ I_B
  have hsplit := MeasureTheory.integral_add_compl hB hint_p'
  have hB_ge : (1 - τ) * (∫ x : Fin n → ℝ, Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x))) ≤ ∫ x in B, Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x))
  linarith
  refine (calc Real.exp (-ε₀) * (1 - τ) * (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (((1 + ε₂) • H).mulVec x))) = Real.exp (-ε₀) * ((1 - τ) * ∫ x : Fin n → ℝ, Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x))) := ?_
      _ ≤ Real.exp (-ε₀) * ∫ x in B, Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x)) := mul_le_mul_of_nonneg_left hB_ge (Real.exp_pos _).le
      _ = ∫ x in B, Real.exp (-ε₀) * Real.exp (-((1 + ε₂) / 2) * dotProduct x (H.mulVec x)) := (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ I_B := MeasureTheory.setIntegral_mono_on (hint_p'.const_mul (Real.exp (-ε₀))).integrableOn hint_B hB hpt_lo)
  simp_rw [hquad_smul]
  ring
  have hGp_pos : 0 < ∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (((1 + ε₂) • H).mulVec x))
  rw [hval_p]
  exact Real.sqrt_pos.mpr (div_pos (pow_pos (by positivity) n) hHpdet_pos)
  have hGm_pos : 0 < ∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (((1 - ε₂) • H).mulVec x))
  rw [hval_m]
  exact Real.sqrt_pos.mpr (div_pos (pow_pos (by positivity) n) hHmdet_pos)
  have hIB_pos : 0 < I_B := lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) h1τ) hGp_pos) hIB_lo
  have hdet_smul_p : Real.log ((1 + ε₂) • H).det = (n : ℝ) * Real.log (1 + ε₂) + Real.log H.det
  rw [Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_pos h1p n).ne' hHdet_pos.ne', Real.log_pow]
  have hdet_smul_m : Real.log ((1 - ε₂) • H).det = (n : ℝ) * Real.log (1 - ε₂) + Real.log H.det
  rw [Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_pos h1m n).ne' hHdet_pos.ne', Real.log_pow]
  refine ⟨hIB_pos, ?_, ?_⟩
  have h := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos _) h1τ) hGp_pos) hIB_lo
  rw [Real.log_mul (mul_pos (Real.exp_pos _) h1τ).ne' hGp_pos.ne', Real.log_mul (Real.exp_pos _).ne' h1τ.ne', Real.log_exp, hlog_p, hdet_smul_p] at h
  linarith
  have h := Real.log_le_log hIB_pos hIB_hi
  rw [Real.log_mul (Real.exp_pos _).ne' hGm_pos.ne', Real.log_exp, hlog_m, hdet_smul_m] at h
  linarith
end CurvedLaplaceIntegral

/-! ## Section 4 (`SIB4`). The integral of a block against the Gaussian integral -/

section Section5IntegralBridge

/-- **`SIB4` (`curved_vs_free_smallField_integral_antiScreening_sandwich`).** For real symmetric `K`, `H_weitz`, `H_para`, `H_cos`, with `K` of positive form, `P_tot = H_weitz + H_para + H_cos`, `0 < α ≤ 1 ≤ κ` and `α vᵀ K v ≤ vᵀ (K + P_tot) v ≤ κ vᵀ K v`, `Tr (K⁻¹ H_weitz) = 0`, `Tr (K⁻¹ H_cos) ≤ 0`, and `B`, `R`, `ε₀`, `ε₂`, `τ` as in `SIB3` for `H₁ = K + P_tot`: with `Z_sf = ∫ over B of exp (-(1/2) xᵀ H₁ x - R x)` and `Z_0 = ∫ exp (-(1/2) xᵀ K x)`, both are positive and `-(1/2) Tr (K⁻¹ H_para) + (1/(4κ)) Tr ((K⁻¹ P_tot)²) - (n/2) log (1+ε₂) - ε₀ + log (1-τ) ≤ log (Z_sf / Z_0) ≤ -(1/2) Tr (K⁻¹ (H_para + H_cos)) + (1/(4α)) Tr ((K⁻¹ P_tot)²) - (n/2) log (1-ε₂) + ε₀`. -/
theorem curved_vs_free_smallField_integral_antiScreening_sandwich {n : ℕ} {K H_weitz H_para H_cos : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) (hW : H_weitz.IsSymm) (hP : H_para.IsSymm) (hC : H_cos.IsSymm) (hK_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (K.mulVec v)) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 1 ≤ κ) (hlo : ∀ v : Fin n → ℝ, α * dotProduct v (K.mulVec v) ≤ dotProduct v ((K + (H_weitz + H_para + H_cos)).mulVec v)) (hhi : ∀ v : Fin n → ℝ, dotProduct v ((K + (H_weitz + H_para + H_cos)).mulVec v) ≤ κ * dotProduct v (K.mulVec v)) (htrW : Matrix.trace (K⁻¹ * H_weitz) = 0) (htrC : Matrix.trace (K⁻¹ * H_cos) ≤ 0) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {R : (Fin n → ℝ) → ℝ} (hR_meas : Measurable R) {ε₀ ε₂ τ : ℝ} (hε₂_nn : 0 ≤ ε₂) (hε₂_lt : ε₂ < 1) (hτ_lt : τ < 1) (hR_bound : ∀ x ∈ B, |R x| ≤ ε₀ + (ε₂ / 2) * dotProduct x ((K + (H_weitz + H_para + H_cos)).mulVec x)) (htail : (∫ x in Bᶜ, Real.exp (-((1 + ε₂) / 2) * dotProduct x ((K + (H_weitz + H_para + H_cos)).mulVec x))) ≤ τ * ∫ x : Fin n → ℝ, Real.exp (-((1 + ε₂) / 2) * dotProduct x ((K + (H_weitz + H_para + H_cos)).mulVec x))) : let P_tot : Matrix (Fin n) (Fin n) ℝ := H_weitz + H_para + H_cos; let H₁ : Matrix (Fin n) (Fin n) ℝ := K + P_tot; let Z_sf : ℝ := ∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H₁.mulVec x) - R x); let Z_0 : ℝ := ∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (K.mulVec x)); 0 < Z_sf ∧ 0 < Z_0 ∧ -(1 / 2 : ℝ) * Matrix.trace (K⁻¹ * H_para) + (1 / (4 * κ)) * Matrix.trace ((K⁻¹ * P_tot) * (K⁻¹ * P_tot)) - ((n : ℝ) / 2) * Real.log (1 + ε₂) - ε₀ + Real.log (1 - τ) ≤ Real.log (Z_sf / Z_0) ∧ Real.log (Z_sf / Z_0) ≤ -(1 / 2 : ℝ) * Matrix.trace (K⁻¹ * (H_para + H_cos)) + (1 / (4 * α)) * Matrix.trace ((K⁻¹ * P_tot) * (K⁻¹ * P_tot)) - ((n : ℝ) / 2) * Real.log (1 - ε₂) + ε₀ := by
  intro P_tot H₁ Z_sf Z_0
  have hP_tot_symm : P_tot.IsSymm := (hW.add hP).add hC
  have hH₁_symm : H₁.IsSymm := hK.add hP_tot_symm
  have hH₁_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H₁.mulVec v) := fun v hv ↦ lt_of_lt_of_le (mul_pos hα0 (hK_pos v hv)) (hlo v)
  obtain ⟨hKdet_pos, hH₁det_pos, hlogdet_lo, hlogdet_hi⟩ := half_log_det_add_relative_sandwich hK hP_tot_symm hK_pos hα0 hα1 hκ hlo hhi
  obtain ⟨_, _, hZ0_val, hZ0_log⟩ := integral_gaussian_matrix_posDef hK hK_pos
  have hZ0_pos : 0 < Z_0
  dsimp [Z_0]
  rw [hZ0_val]
  exact Real.sqrt_pos.mpr (div_pos (pow_pos (by positivity) n) hKdet_pos)
  obtain ⟨hZsf_pos, hZsf_lo, hZsf_hi⟩ := curved_laplace_integral_log_sandwich hH₁_symm hH₁_pos hB hR_meas hε₂_nn hε₂_lt hτ_lt hR_bound htail
  have htr_split : Matrix.trace (K⁻¹ * P_tot) = Matrix.trace (K⁻¹ * H_para) + Matrix.trace (K⁻¹ * H_cos)
  dsimp [P_tot]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, htrW, zero_add]
  have htr_split2 : Matrix.trace (K⁻¹ * P_tot) = Matrix.trace (K⁻¹ * (H_para + H_cos))
  rw [htr_split, Matrix.mul_add, Matrix.trace_add]
  refine ⟨hZsf_pos, hZ0_pos, ?_, ?_⟩
  rw [Real.log_div hZsf_pos.ne' hZ0_pos.ne']
  have hneg_det : -(1 / 2 : ℝ) * (Real.log H₁.det - Real.log K.det) ≥ -(1 / 2 : ℝ) * Matrix.trace (K⁻¹ * P_tot) + (1 / (4 * κ)) * Matrix.trace ((K⁻¹ * P_tot) * (K⁻¹ * P_tot))
  linarith
  linarith [hZsf_lo, hZ0_log, hneg_det, htr_split, htrC]
  rw [Real.log_div hZsf_pos.ne' hZ0_pos.ne']
  have hneg_det : -(1 / 2 : ℝ) * (Real.log H₁.det - Real.log K.det) ≤ -(1 / 2 : ℝ) * Matrix.trace (K⁻¹ * P_tot) + (1 / (4 * α)) * Matrix.trace ((K⁻¹ * P_tot) * (K⁻¹ * P_tot))
  linarith
  linarith [hZsf_hi, hZ0_log, hneg_det, htr_split2]
end Section5IntegralBridge
end
end Aperanton.Section5ToIntegralBridge4D
