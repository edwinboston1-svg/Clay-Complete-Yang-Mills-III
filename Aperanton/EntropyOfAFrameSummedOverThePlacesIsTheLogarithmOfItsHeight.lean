/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClusterTraceInequality

/-!
# The entropy of a frame summed over the places is the logarithm of its height

WHAT IT BINDS. A frame `W : Matrix (n ⊕ n) κ ℝ`: `κ` vectors of the phase space of `n`
oscillators, the first `n` coordinates the positions and the last `n` the momenta, with the
symplectic form `Matrix.J n ℝ` of Mathlib and the Euclidean form of the vacuum. Its two Gram
matrices: `gram W = Wᵀ * W` and `sympGram W = Wᵀ * J * W`. The spectral data of a real
symmetric matrix is `Aperanton.ClusterTrace.spectral_data` of the library.

THE READING. For the vacuum of `n` oscillators the reduced state of the subsystem spanned by
the frame is Gaussian, and its entropy of order two is the logarithm of the volume of the frame
over the absolute value of the Pfaffian of the symplectic form on it: `realTerm W` (written
with the determinants; the determinant of `sympGram W` is the square of the Pfaffian). At a
prime `p`, for the state of the lattice of the integer points, the entropy of the subsystem is
the valuation at `p` of the Pfaffian of the symplectic form on a basis of the integer points of
the subsystem, times `log p`: `placeTerm p N` with `N` the determinant of `sympGram W`. The
module holds the two terms as defined and proves the statements below about them; the states
are the reading and stand in this header.

WHAT IT PROVES.
* `det_le_one_of_le_one`: a positive semidefinite real matrix `P` with `1 - P` positive
  semidefinite has determinant at most one.
* `exists_congruence_to_one`: a positive semidefinite real matrix of non-zero determinant is
  carried to the identity by a congruence.
* `abs_det_transpose_mul_mul_le`: THE INEQUALITY OF WIRTINGER FOR A FRAME. For a real matrix
  `W` and an orthogonal `R`, `|det (Wᵀ R W)| ≤ det (Wᵀ W)`.
* `abs_det_sympGram_le`, `realTerm_nonneg`, `placeTerm_nonneg`: the term of the real place and
  the terms of the primes are not negative.
* `half_log_abs_eq_sum_placeTerm`: the sum over the primes of the terms of an integer `N` is
  `(1/2) log |N|`.
* `sum_places`: THE SUM OVER THE PLACES. If the determinant of `sympGram W` is the integer
  `N ≠ 0`, then `realTerm W` plus the sum over the primes of `placeTerm p N` is
  `(1/2) log (det (gram W))`: the logarithm of the height of the frame, the volume of its
  lattice.
* `det_gram_mul`, `det_sympGram_mul`, `realTerm_mul`: under a change of basis `U` the two
  determinants are multiplied by `(det U)²`, and the term of the real place does not change.
* `realTerm_eq_zero_of_complex`: if the span of the frame is stable under the symplectic matrix
  (`J W = W C`) and `gram W` is not degenerate, the term of the real place is zero.
* `ofInt`, `det_sympGram_ofInt`, `sum_places_int`: for an integer frame the determinant of the
  symplectic Gram matrix is an integer, and the sum over the places holds with no hypothesis
  but that it is not zero.
* `exFrame`, `det_gram_exFrame`, `det_sympGram_exFrame`, `one_sub_exp_neg_two_realTerm_exFrame`:
  A KNOWN ANSWER. For one position and a momentum shared between two oscillators with the
  weights `k` and `l`, the determinants are `k² + l²` and `k²`, and
  `1 - exp (-2 * realTerm) = l² / (k² + l²)`.

THE PROOF OF THE INEQUALITY. If `det (Wᵀ W) = 0`, a vector of the kernel of `Wᵀ W` is in the
kernel of `W`, so of `Wᵀ R W`. Otherwise a congruence `N` carries `Wᵀ W` to the identity,
`Q = W N` has orthonormal columns, `1 - Q Qᵀ` is a projection, and with `K = Qᵀ R Q`,
`1 - Kᵀ K = (R Q)ᵀ (1 - Q Qᵀ) (R Q)` is positive semidefinite; so `det (Kᵀ K) ≤ 1`, and
`det K = (det N)² det (Wᵀ R W)` with `(det N)² det (Wᵀ W) = 1`.

THE FIELD IT WORKS TOWARDS. The fading rate of the chart of a clean ring group
(`su2FadingRate = sqrt (q² / (q² + 1))`, `q` the ratio of the cross rate to the modulus rate,
root `LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D`): its square is
`l² / (k² + l²)` at `q = l / k`, the number `1 - exp (-2 * realTerm)` of the known answer.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.EntropyOfAFrameSummedOverThePlacesIsTheLogarithmOfItsHeight

open Matrix

/-! ## Positive semidefinite matrices below the identity -/

/-- The spectral data of a real symmetric matrix, with transposes. -/
theorem spectral_transpose {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℝ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix κ κ ℝ, Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal hA.eigenvalues := by
  obtain ⟨U, hUU, -, hspec⟩ := Aperanton.ClusterTrace.spectral_data A hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hUU hspec
  refine ⟨U, hUU, ?_⟩
  have e : Uᵀ * (U * diagonal hA.eigenvalues * Uᵀ) * U = diagonal hA.eigenvalues := by
    calc Uᵀ * (U * diagonal hA.eigenvalues * Uᵀ) * U
        = Uᵀ * U * diagonal hA.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal hA.eigenvalues := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rwa [← hspec] at e

/-- A positive semidefinite real matrix below the identity has determinant at most one. -/
theorem det_le_one_of_le_one {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (h1 : (1 - P).PosSemidef) : P.det ≤ 1 := by
  obtain ⟨U, hUU, hPU⟩ := spectral_transpose hP.1
  have e2 : Uᴴ * (1 - P) * U = 1 - diagonal hP.1.eigenvalues := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hUU, hPU]
  have hpsd : (1 - diagonal hP.1.eigenvalues).PosSemidef := by
    have h := h1.conjTranspose_mul_mul_same U
    rwa [e2] at h
  have hle : ∀ i, hP.1.eigenvalues i ≤ 1 := by
    intro i
    have h := hpsd.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h
    linarith
  rw [hP.1.det_eq_prod_eigenvalues]
  calc ∏ i, ((hP.1.eigenvalues i : ℝ) : ℝ) ≤ ∏ _i : κ, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => by simpa using hP.eigenvalues_nonneg i)
          (fun i _ => by simpa using hle i)
    _ = 1 := Finset.prod_const_one

/-- A positive semidefinite real matrix of non-zero determinant is carried to the identity by a
congruence. -/
theorem exists_congruence_to_one {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hdet : A.det ≠ 0) : ∃ N : Matrix κ κ ℝ, Nᵀ * A * N = 1 := by
  obtain ⟨U, -, hAU⟩ := spectral_transpose hA.1
  have hpos : ∀ i, 0 < hA.1.eigenvalues i := by
    intro i
    refine lt_of_le_of_ne (hA.eigenvalues_nonneg i) fun h0 => hdet ?_
    rw [hA.1.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← h0])
  refine ⟨U * diagonal fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹, ?_⟩
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹) * Uᵀ * A *
        (U * diagonal fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹)
      = diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹) * (Uᵀ * A * U) *
          diagonal fun i => (Real.sqrt (hA.1.eigenvalues i))⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hAU, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
          ← Matrix.diagonal_one]
        congr 1
        funext i
        have hne : Real.sqrt (hA.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
        have h := Real.mul_self_sqrt (hpos i).le
        have e : (Real.sqrt (hA.1.eigenvalues i))⁻¹ *
            (Real.sqrt (hA.1.eigenvalues i) * Real.sqrt (hA.1.eigenvalues i)) *
            (Real.sqrt (hA.1.eigenvalues i))⁻¹ = 1 := by
          rw [mul_assoc, mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
            mul_inv_cancel₀ hne]
        rw [h] at e
        exact e

/-! ## The inequality of Wirtinger for a frame -/

/-- For a matrix `Q` with orthonormal columns, `1 - Q Qᵀ` is a symmetric idempotent. -/
theorem proj_idem {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    {Q : Matrix m κ ℝ} (hQQ : Qᵀ * Q = 1) :
    (1 - Q * Qᵀ)ᵀ * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
  have hPi : Q * Qᵀ * (Q * Qᵀ) = Q * Qᵀ := by
    calc Q * Qᵀ * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [hQQ, Matrix.mul_one]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    hPi, sub_self, sub_zero]

/-- The compression of an orthogonal matrix to the span of orthonormal columns is a
contraction. -/
theorem contraction_posSemidef {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
    [DecidableEq κ] {Q : Matrix m κ ℝ} {R : Matrix m m ℝ} (hR : Rᵀ * R = 1)
    (hQQ : Qᵀ * Q = 1) : (1 - (Qᵀ * R * Q)ᵀ * (Qᵀ * R * Q)).PosSemidef := by
  have hproj : (1 - Q * Qᵀ).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Q * Qᵀ)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, proj_idem hQQ] at h
  have h := hproj.conjTranspose_mul_mul_same (R * Q)
  have hKt : (Qᵀ * R * Q)ᵀ = Qᵀ * Rᵀ * Q := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have e : (R * Q)ᴴ * (1 - Q * Qᵀ) * (R * Q) = 1 - (Qᵀ * R * Q)ᵀ * (Qᵀ * R * Q) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hKt]
    calc (R * Q)ᵀ * (1 - Q * Qᵀ) * (R * Q)
        = Qᵀ * Rᵀ * (R * Q) - Qᵀ * Rᵀ * (Q * Qᵀ) * (R * Q) := by
          rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = Qᵀ * (Rᵀ * R) * Q - Qᵀ * Rᵀ * Q * (Qᵀ * R * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 - Qᵀ * Rᵀ * Q * (Qᵀ * R * Q) := by rw [hR, Matrix.mul_one, hQQ]
  rwa [e] at h

/-- **The inequality of Wirtinger for a frame.** For a real matrix `W` and an orthogonal `R`,
`|det (Wᵀ R W)| ≤ det (Wᵀ W)`. -/
theorem abs_det_transpose_mul_mul_le {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
    [DecidableEq κ] (W : Matrix m κ ℝ) (R : Matrix m m ℝ) (hR : Rᵀ * R = 1) :
    |(Wᵀ * R * W).det| ≤ (Wᵀ * W).det := by
  have hA : (Wᵀ * W).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self W
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  by_cases hdet : (Wᵀ * W).det = 0
  · obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h0 : v ⬝ᵥ ((Wᵀ * W) *ᵥ v) = 0 := by rw [hAv, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
    have hWv : W *ᵥ v = 0 := dotProduct_self_eq_zero.mp h0
    have hBv : (Wᵀ * R * W) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hWv, Matrix.mulVec_zero]
    have hB0 : (Wᵀ * R * W).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hBv⟩
    exact le_of_eq (by rw [hB0, abs_zero, hdet])
  · obtain ⟨N, hN⟩ := exists_congruence_to_one hA hdet
    have hQQ : (W * N)ᵀ * (W * N) = 1 := by
      rw [Matrix.transpose_mul]
      calc Nᵀ * Wᵀ * (W * N) = Nᵀ * (Wᵀ * W) * N := by simp only [Matrix.mul_assoc]
        _ = 1 := hN
    have hc := contraction_posSemidef hR hQQ
    have hKK : (((W * N)ᵀ * R * (W * N))ᵀ * ((W * N)ᵀ * R * (W * N))).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self ((W * N)ᵀ * R * (W * N))
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have h1 := det_le_one_of_le_one hKK hc
    have hKeq : (W * N)ᵀ * R * (W * N) = Nᵀ * (Wᵀ * R * W) * N := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [Matrix.det_mul, Matrix.det_transpose, hKeq, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose] at h1
    have hNdet := congrArg Matrix.det hN
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hNdet
    have hn0 : N.det ≠ 0 := by
      intro h0
      rw [h0] at hNdet
      simp at hNdet
    have hn2 : 0 < N.det ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hn0).symm
    have hna : N.det ^ 2 * (Wᵀ * W).det = 1 := by linear_combination hNdet
    have habs : |N.det ^ 2 * (Wᵀ * R * W).det| ≤ 1 := by
      rw [abs_le_one_iff_mul_self_le_one]
      nlinarith [h1]
    rw [abs_mul, abs_of_pos hn2] at habs
    have hmul : N.det ^ 2 * |(Wᵀ * R * W).det| ≤ N.det ^ 2 * (Wᵀ * W).det := by
      rw [hna]
      exact habs
    exact le_of_mul_le_mul_left hmul hn2

/-! ## The two Gram matrices of a frame and the terms of the places -/

/-- The symplectic matrix of the phase space is orthogonal. -/
theorem J_transpose_mul_J (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.J n ℝ)ᵀ * Matrix.J n ℝ = 1 := by
  rw [Matrix.J_transpose, Matrix.neg_mul, Matrix.J_squared, neg_neg]

/-- The Gram matrix of the frame for the Euclidean form. -/
def gram {n κ : Type*} [Fintype n] (W : Matrix (n ⊕ n) κ ℝ) : Matrix κ κ ℝ := Wᵀ * W

/-- The Gram matrix of the frame for the symplectic form. -/
def sympGram {n κ : Type*} [Fintype n] [DecidableEq n] (W : Matrix (n ⊕ n) κ ℝ) :
    Matrix κ κ ℝ :=
  Wᵀ * Matrix.J n ℝ * W

/-- The determinant of the symplectic Gram matrix is at most the determinant of the Euclidean
Gram matrix, in absolute value. -/
theorem abs_det_sympGram_le {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (W : Matrix (n ⊕ n) κ ℝ) : |(sympGram W).det| ≤ (gram W).det :=
  abs_det_transpose_mul_mul_le W (Matrix.J n ℝ) (J_transpose_mul_J n)

noncomputable section

/-- The term of the real place. -/
def realTerm {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (W : Matrix (n ⊕ n) κ ℝ) : ℝ :=
  1 / 2 * Real.log ((gram W).det / |(sympGram W).det|)

/-- The term of the prime `p` for the integer `N`. -/
def placeTerm (p : ℕ) (N : ℤ) : ℝ := 1 / 2 * (N.natAbs.factorization p : ℝ) * Real.log p

theorem realTerm_nonneg {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (W : Matrix (n ⊕ n) κ ℝ) (h : (sympGram W).det ≠ 0) : 0 ≤ realTerm W := by
  unfold realTerm
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [le_div_iff₀ (abs_pos.mpr h), one_mul]
  exact abs_det_sympGram_le W

theorem placeTerm_nonneg (p : ℕ) (N : ℤ) : 0 ≤ placeTerm p N :=
  mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg p)

/-- The sum over the primes of the terms of an integer `N` is `(1/2) log |N|`. -/
theorem half_log_abs_eq_sum_placeTerm (N : ℤ) :
    1 / 2 * Real.log |(N : ℝ)| = ∑ p ∈ N.natAbs.primeFactors, placeTerm p N := by
  have h1 : |(N : ℝ)| = (N.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold placeTerm
  ring

/-- **The sum over the places.** If the determinant of the symplectic Gram matrix of the frame
is the integer `N ≠ 0`, the term of the real place and the terms of the primes add up to the
logarithm of the height of the frame. -/
theorem sum_places {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {W : Matrix (n ⊕ n) κ ℝ} {N : ℤ} (hN : (sympGram W).det = (N : ℝ)) (hN0 : N ≠ 0) :
    realTerm W + ∑ p ∈ N.natAbs.primeFactors, placeTerm p N =
      1 / 2 * Real.log (gram W).det := by
  have hNr : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN0
  have habs : 0 < |(N : ℝ)| := abs_pos.mpr hNr
  have hS : 0 < |(sympGram W).det| := by
    rw [hN]
    exact habs
  have hG : 0 < (gram W).det := lt_of_lt_of_le hS (abs_det_sympGram_le W)
  rw [← half_log_abs_eq_sum_placeTerm]
  unfold realTerm
  rw [hN, Real.log_div hG.ne' habs.ne']
  ring

/-! ## A change of basis of the frame -/

theorem det_gram_mul {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (W : Matrix (n ⊕ n) κ ℝ) (U : Matrix κ κ ℝ) :
    (gram (W * U)).det = U.det ^ 2 * (gram W).det := by
  have e : (W * U)ᵀ * (W * U) = Uᵀ * (Wᵀ * W) * U := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  unfold gram
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem det_sympGram_mul {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (W : Matrix (n ⊕ n) κ ℝ) (U : Matrix κ κ ℝ) :
    (sympGram (W * U)).det = U.det ^ 2 * (sympGram W).det := by
  have e : (W * U)ᵀ * Matrix.J n ℝ * (W * U) = Uᵀ * (Wᵀ * Matrix.J n ℝ * W) * U := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  unfold sympGram
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The term of the real place is a function of the span of the frame. -/
theorem realTerm_mul {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (W : Matrix (n ⊕ n) κ ℝ) (U : Matrix κ κ ℝ) (hU : U.det ≠ 0) :
    realTerm (W * U) = realTerm W := by
  have hU2 : 0 < U.det ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hU).symm
  unfold realTerm
  rw [det_gram_mul, det_sympGram_mul, abs_mul, abs_of_pos hU2,
    mul_div_mul_left _ _ hU2.ne']

/-! ## A complex frame -/

/-- **A complex frame has no entropy at the real place.** If the span of the frame is stable
under the symplectic matrix (`J W = W C`) and the Euclidean Gram matrix is not degenerate, the
term of the real place is zero. -/
theorem realTerm_eq_zero_of_complex {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (W : Matrix (n ⊕ n) κ ℝ) (C : Matrix κ κ ℝ)
    (hC : Matrix.J n ℝ * W = W * C) (hG : (gram W).det ≠ 0) : realTerm W = 0 := by
  have hS : sympGram W = gram W * C := by
    unfold sympGram gram
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc]
  have h1 : gram W * (C * C) = -gram W := by
    unfold gram
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W C C, ← hC, Matrix.mul_assoc, ← hC,
      ← Matrix.mul_assoc (Matrix.J n ℝ), Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul,
      Matrix.mul_neg]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, mul_comm ((-1 : ℝ) ^ _)] at h2
  have h3 : C.det * C.det = (-1 : ℝ) ^ Fintype.card κ := mul_left_cancel₀ hG h2
  have h4 : C.det * C.det = 1 := by
    rcases neg_one_pow_eq_or ℝ (Fintype.card κ) with h | h
    · rw [h3, h]
    · have h5 := mul_self_nonneg C.det
      rw [h3, h] at h5
      linarith
  have hC1 : |C.det| = 1 := by
    rcases mul_self_eq_one_iff.mp h4 with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have hG0 : 0 < (gram W).det := by
    have hpsd : (gram W).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self W
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h
    exact lt_of_le_of_ne hpsd.det_nonneg hG.symm
  unfold realTerm
  rw [hS, Matrix.det_mul, abs_mul, hC1, mul_one, abs_of_pos hG0, div_self hG, Real.log_one,
    mul_zero]

/-! ## An integer frame -/

/-- The symplectic matrix over the integers maps to the symplectic matrix over the reals. -/
theorem J_map_intCast (n : Type*) [DecidableEq n] :
    (Matrix.J n ℤ).map (Int.castRingHom ℝ) = Matrix.J n ℝ := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]

/-- The frame of an integer matrix. -/
def ofInt {n κ : Type*} (W : Matrix (n ⊕ n) κ ℤ) : Matrix (n ⊕ n) κ ℝ :=
  W.map (Int.castRingHom ℝ)

/-- The determinant of the symplectic Gram matrix of an integer frame is an integer. -/
theorem det_sympGram_ofInt {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (W : Matrix (n ⊕ n) κ ℤ) :
    (sympGram (ofInt W)).det = ((Wᵀ * Matrix.J n ℤ * W).det : ℝ) := by
  have h1 : (((Wᵀ * Matrix.J n ℤ * W).det : ℤ) : ℝ) =
      ((Wᵀ * Matrix.J n ℤ * W).map (Int.castRingHom ℝ)).det :=
    (Int.castRingHom ℝ).map_det _
  rw [h1, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, J_map_intCast]
  rfl

/-- **The sum over the places for an integer frame.** For an integer frame on which the
symplectic form is not degenerate, the term of the real place and the terms of the primes, read
on the integer determinant of the symplectic Gram matrix, add up to the logarithm of the
height. -/
theorem sum_places_int {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (W : Matrix (n ⊕ n) κ ℤ) (h : (Wᵀ * Matrix.J n ℤ * W).det ≠ 0) :
    realTerm (ofInt W) +
        ∑ p ∈ (Wᵀ * Matrix.J n ℤ * W).det.natAbs.primeFactors,
          placeTerm p (Wᵀ * Matrix.J n ℤ * W).det =
      1 / 2 * Real.log (gram (ofInt W)).det :=
  sum_places (det_sympGram_ofInt W) h

/-! ## A known answer -/

/-- The frame of one position and a momentum shared between two oscillators with the weights
`k` and `l`. -/
def exFrame (k l : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
  Matrix.of (Sum.elim ![![1, 0], ![0, 0]] ![![0, k], ![0, l]])

theorem det_gram_exFrame (k l : ℝ) : (gram (exFrame k l)).det = k ^ 2 + l ^ 2 := by
  have e00 : gram (exFrame k l) 0 0 = 1 := by
    simp [gram, exFrame, Matrix.mul_apply, Fintype.sum_sum_type]
  have e01 : gram (exFrame k l) 0 1 = 0 := by
    simp [gram, exFrame, Matrix.mul_apply, Fintype.sum_sum_type]
  have e10 : gram (exFrame k l) 1 0 = 0 := by
    simp [gram, exFrame, Matrix.mul_apply, Fintype.sum_sum_type]
  have e11 : gram (exFrame k l) 1 1 = k * k + l * l := by
    simp [gram, exFrame, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [Matrix.det_fin_two, e00, e01, e10, e11]
  ring

theorem det_sympGram_exFrame (k l : ℝ) : (sympGram (exFrame k l)).det = k ^ 2 := by
  have e00 : sympGram (exFrame k l) 0 0 = 0 := by
    simp [sympGram, exFrame, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type]
  have e01 : sympGram (exFrame k l) 0 1 = -k := by
    simp [sympGram, exFrame, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type]
  have e10 : sympGram (exFrame k l) 1 0 = k := by
    simp [sympGram, exFrame, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type]
  have e11 : sympGram (exFrame k l) 1 1 = 0 := by
    simp [sympGram, exFrame, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [Matrix.det_fin_two, e00, e01, e10, e11]
  ring

/-- **The known answer.** `1 - exp (-2 * realTerm) = l² / (k² + l²)`. -/
theorem one_sub_exp_neg_two_realTerm_exFrame {k : ℝ} (hk : k ≠ 0) (l : ℝ) :
    1 - Real.exp (-2 * realTerm (exFrame k l)) = l ^ 2 / (k ^ 2 + l ^ 2) := by
  have hk2 : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hk).symm
  have hs : 0 < k ^ 2 + l ^ 2 := by positivity
  have hr : 0 < (k ^ 2 + l ^ 2) / k ^ 2 := div_pos hs hk2
  have e : -2 * (1 / 2 * Real.log ((k ^ 2 + l ^ 2) / k ^ 2)) =
      -Real.log ((k ^ 2 + l ^ 2) / k ^ 2) := by ring
  unfold realTerm
  rw [det_gram_exFrame, det_sympGram_exFrame, abs_of_pos hk2, e, Real.exp_neg,
    Real.exp_log hr, inv_div, one_sub_div hs.ne']
  congr 1
  ring

/-- The square of a rate `sqrt (q² / (q² + 1))` at `q = l / k` is the number of the known
answer. -/
theorem sq_rate_eq (k l : ℝ) (hk : k ≠ 0) :
    (l / k) ^ 2 / ((l / k) ^ 2 + 1) = l ^ 2 / (k ^ 2 + l ^ 2) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hs : (0 : ℝ) < k ^ 2 + l ^ 2 :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg _) hk2.symm) (sq_nonneg _)
  rw [div_pow, div_add_one hk2, div_div_div_cancel_right₀ hk2]
  congr 1
  ring

end

end Aperanton.EntropyOfAFrameSummedOverThePlacesIsTheLogarithmOfItsHeight
