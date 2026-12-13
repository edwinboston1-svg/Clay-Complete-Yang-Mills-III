/-
  Aperanton/KleinSandwichAndSpectralSumDerivative4D.lean -- THE TWO-SIDED TRACE SANDWICH OF TWO REAL
  SYMMETRIC MATRICES THROUGH THE SQUARED OVERLAPS OF THEIR EIGENBASES (KS1, KS2), AND THE DERIVATIVE
  OF A SPECTRAL SUM WHOSE SCALAR FUNCTION CARRIES THE PARAMETER (KS3).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 28 (staked before the first compile, commit 50f864c33c).  Step 1.0 of the plan of record.

  (UNB) is NOT proved and (A) is NOT proved; this module proves neither.  It is general linear
  algebra and one-variable calculus: no eigenvalue is differentiated and no eigenvector is asked to
  be continuous.

  KS1 `overlapSq_row_sum`, `overlapSq_col_sum`, `rayleighDiag_eq_sum_overlap`, `rayleighDiag_self`.
  KS2 `klein_two_sided`.
  KS3 `hasDerivAt_spectralSum_param`.
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
import Aperanton.TempleKatoFeynmanHellmann4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.TempleKatoFeynmanHellmann4D

namespace Aperanton.KleinSandwichAndSpectralSumDerivative4D

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ## Part 0. The eigenvector matrix -/

/-- The eigenvector matrix of a real symmetric matrix. -/
abbrev eigU {A : Matrix I I ℝ} (hA : A.IsHermitian) : Matrix I I ℝ :=
  (hA.eigenvectorUnitary : Matrix I I ℝ)

lemma eigU_conj_mul {A : Matrix I I ℝ} (hA : A.IsHermitian) : (eigU hA)ᴴ * eigU hA = 1 :=
  (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1

lemma eigU_mul_conj {A : Matrix I I ℝ} (hA : A.IsHermitian) : eigU hA * (eigU hA)ᴴ = 1 :=
  (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2

lemma eq_eigU_diag {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    A = eigU hA * Matrix.diagonal hA.eigenvalues * (eigU hA)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
    hA.spectral_theorem

lemma rayleighDiag_eq_entry {B : Matrix I I ℝ} (hB : B.IsHermitian) (X : Matrix I I ℝ) (l : I) :
    rayleighDiag hB X l = ((eigU hB)ᴴ * X * eigU hB) l l := by
  unfold rayleighDiag
  rfl

/-! ## Part 1. KS1: the squared overlaps are doubly stochastic -/

/-- The squared overlaps of the eigenbases of two real symmetric matrices. -/
def overlapSq {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k l : I) : ℝ :=
  (((eigU hA)ᴴ * eigU hB) k l) ^ 2

lemma overlapSq_nonneg {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k l : I) :
    0 ≤ overlapSq hA hB k l :=
  sq_nonneg _

private lemma ovl_mul_conj {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((eigU hA)ᴴ * eigU hB) * ((eigU hA)ᴴ * eigU hB)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (eigU hA)ᴴ * eigU hB * ((eigU hB)ᴴ * eigU hA)
      = (eigU hA)ᴴ * (eigU hB * (eigU hB)ᴴ) * eigU hA := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [eigU_mul_conj, Matrix.mul_one, eigU_conj_mul]

private lemma ovl_conj_mul {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((eigU hA)ᴴ * eigU hB)ᴴ * ((eigU hA)ᴴ * eigU hB) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (eigU hB)ᴴ * eigU hA * ((eigU hA)ᴴ * eigU hB)
      = (eigU hB)ᴴ * (eigU hA * (eigU hA)ᴴ) * eigU hB := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [eigU_mul_conj, Matrix.mul_one, eigU_conj_mul]

/-- **KS1a.** Every row of the squared overlaps sums to one. -/
theorem overlapSq_row_sum {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : I) :
    ∑ l, overlapSq hA hB k l = 1 := by
  have h := congrFun (congrFun (ovl_mul_conj hA hB) k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_apply, star_trivial, overlapSq, sq]

/-- **KS1b.** Every column of the squared overlaps sums to one. -/
theorem overlapSq_col_sum {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (l : I) :
    ∑ k, overlapSq hA hB k l = 1 := by
  have h := congrFun (congrFun (ovl_conj_mul hA hB) l) l
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, star_trivial, overlapSq, sq]

/-- **KS1c.** The Rayleigh diagonal of `A` in the eigenbasis of `B` is the overlap average of the
    eigenvalues of `A`. -/
theorem rayleighDiag_eq_sum_overlap {A B : Matrix I I ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (l : I) :
    rayleighDiag hB A l = ∑ k, hA.eigenvalues k * overlapSq hA hB k l := by
  have h : (eigU hB)ᴴ * A * eigU hB =
      (eigU hB)ᴴ * (eigU hA * Matrix.diagonal hA.eigenvalues * (eigU hA)ᴴ) * eigU hB :=
    congrArg (fun X : Matrix I I ℝ ↦ (eigU hB)ᴴ * X * eigU hB) (eq_eigU_diag hA)
  have hconj : (eigU hB)ᴴ * A * eigU hB =
      ((eigU hA)ᴴ * eigU hB)ᴴ * Matrix.diagonal hA.eigenvalues * ((eigU hA)ᴴ * eigU hB) := by
    rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [rayleighDiag_eq_entry, hconj, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, overlapSq]
  ring

/-- **KS1d.** In its own eigenbasis the Rayleigh diagonal of a matrix is its eigenvalue. -/
theorem rayleighDiag_self {B : Matrix I I ℝ} (hB : B.IsHermitian) (l : I) :
    rayleighDiag hB B l = hB.eigenvalues l := by
  rw [rayleighDiag_eq_sum_overlap hB hB l]
  have hc : ∀ k, overlapSq hB hB k l = if k = l then 1 else 0 := by
    intro k
    rw [overlapSq, eigU_conj_mul, Matrix.one_apply]
    split_ifs <;> simp
  simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_overlap_left {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (g : I → ℝ) : ∑ k, ∑ l, overlapSq hA hB k l * g k = ∑ k, g k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, overlapSq_row_sum, one_mul]

private lemma sum_overlap_right {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (g : I → ℝ) : ∑ k, ∑ l, overlapSq hA hB k l * g l = ∑ l, g l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, overlapSq_col_sum, one_mul]

private lemma sum_overlap_mixed {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (g : I → ℝ) :
    ∑ k, ∑ l, overlapSq hA hB k l * (hA.eigenvalues k * g l) =
      ∑ l, g l * rayleighDiag hB A l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rayleighDiag_eq_sum_overlap hA hB l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ## Part 2. KS2: the two-sided sandwich -/

/-- The overlap sum of the first-order Taylor remainders of a scalar function. -/
theorem sum_overlap_taylor {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f f' : ℝ → ℝ) :
    ∑ k, ∑ l, overlapSq hA hB k l *
        (f (hA.eigenvalues k) - f (hB.eigenvalues l) -
          (hA.eigenvalues k - hB.eigenvalues l) * f' (hB.eigenvalues l)) =
      ∑ k, f (hA.eigenvalues k) - ∑ l, f (hB.eigenvalues l) -
        ∑ l, f' (hB.eigenvalues l) * (rayleighDiag hB A l - hB.eigenvalues l) := by
  have hsplit : ∑ k, ∑ l, overlapSq hA hB k l *
        (f (hA.eigenvalues k) - f (hB.eigenvalues l) -
          (hA.eigenvalues k - hB.eigenvalues l) * f' (hB.eigenvalues l)) =
      ∑ k, ∑ l, overlapSq hA hB k l * f (hA.eigenvalues k) -
        ∑ k, ∑ l, overlapSq hA hB k l * f (hB.eigenvalues l) -
        ∑ k, ∑ l, overlapSq hA hB k l * (hA.eigenvalues k * f' (hB.eigenvalues l)) +
        ∑ k, ∑ l, overlapSq hA hB k l * (f' (hB.eigenvalues l) * hB.eigenvalues l) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h1 := sum_overlap_left hA hB (fun k ↦ f (hA.eigenvalues k))
  have h2 := sum_overlap_right hA hB (fun l ↦ f (hB.eigenvalues l))
  have h3 := sum_overlap_mixed hA hB (fun l ↦ f' (hB.eigenvalues l))
  have h4 := sum_overlap_right hA hB (fun l ↦ f' (hB.eigenvalues l) * hB.eigenvalues l)
  rw [hsplit, h1, h2, h3, h4]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The overlap sum of the squared differences of the eigenvalues. -/
theorem sum_overlap_sq {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k, ∑ l, overlapSq hA hB k l * (hA.eigenvalues k - hB.eigenvalues l) ^ 2 =
      ∑ k, hA.eigenvalues k ^ 2 - ∑ l, hB.eigenvalues l ^ 2 -
        ∑ l, 2 * hB.eigenvalues l * (rayleighDiag hB A l - hB.eigenvalues l) := by
  have h := sum_overlap_taylor hA hB (fun x ↦ x ^ 2) (fun x ↦ 2 * x)
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **KS2 (`klein_two_sided`).** A scalar second-order Taylor bound on the eigenvalues gives the
    two-sided trace sandwich; its right side is `M` times the trace of the squared difference. -/
theorem klein_two_sided {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f f' : ℝ → ℝ) (M : ℝ)
    (hsc : ∀ k l, |f (hA.eigenvalues k) - f (hB.eigenvalues l) -
        (hA.eigenvalues k - hB.eigenvalues l) * f' (hB.eigenvalues l)| ≤
        M * (hA.eigenvalues k - hB.eigenvalues l) ^ 2) :
    |∑ k, f (hA.eigenvalues k) - ∑ l, f (hB.eigenvalues l) -
        ∑ l, f' (hB.eigenvalues l) * (rayleighDiag hB A l - hB.eigenvalues l)| ≤
      M * (∑ k, hA.eigenvalues k ^ 2 - ∑ l, hB.eigenvalues l ^ 2 -
        ∑ l, 2 * hB.eigenvalues l * (rayleighDiag hB A l - hB.eigenvalues l)) := by
  rw [← sum_overlap_taylor hA hB f f', ← sum_overlap_sq hA hB]
  calc |∑ k, ∑ l, overlapSq hA hB k l *
          (f (hA.eigenvalues k) - f (hB.eigenvalues l) -
            (hA.eigenvalues k - hB.eigenvalues l) * f' (hB.eigenvalues l))|
      ≤ ∑ k, ∑ l, |overlapSq hA hB k l *
          (f (hA.eigenvalues k) - f (hB.eigenvalues l) -
            (hA.eigenvalues k - hB.eigenvalues l) * f' (hB.eigenvalues l))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k, ∑ l, overlapSq hA hB k l *
          (M * (hA.eigenvalues k - hB.eigenvalues l) ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (overlapSq_nonneg hA hB k l)]
        exact mul_le_mul_of_nonneg_left (hsc k l) (overlapSq_nonneg hA hB k l)
    _ = M * ∑ k, ∑ l, overlapSq hA hB k l * (hA.eigenvalues k - hB.eigenvalues l) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring

/-! ## Part 3. KS3: the derivative of a spectral sum with a parameter -/

private lemma hasDerivAt_finset_sum {ι : Type*} (u : Finset ι) {G : ι → ℝ → ℝ} {G' : ι → ℝ}
    {x : ℝ} (h : ∀ i ∈ u, HasDerivAt (G i) (G' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ u, G i y) (∑ i ∈ u, G' i) x :=
  (HasDerivAt.sum h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])

private lemma hasDerivAt_mul_of_continuousAt_of_zero {u v : ℝ → ℝ} {v' x₀ : ℝ}
    (hu : ContinuousAt u x₀) (hv : HasDerivAt v v' x₀) (hv0 : v x₀ = 0) :
    HasDerivAt (fun x ↦ u x * v x) (u x₀ * v') x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hs : slope (fun x ↦ u x * v x) x₀ = fun y ↦ u y * slope v x₀ y := by
    funext y
    simp only [slope_def_field, hv0, mul_zero, sub_zero]
    ring
  rw [hs]
  exact (hu.tendsto.mono_left nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.mp hv)

private lemma hasDerivAt_of_sandwich {g Lf Rf : ℝ → ℝ} {d M x₀ : ℝ}
    (hL : HasDerivAt Lf d x₀) (hR : HasDerivAt Rf 0 x₀) (hR0 : Rf x₀ = 0) (hL0 : Lf x₀ = g x₀)
    (hk : ∀ᶠ b in 𝓝 x₀, |g b - Lf b| ≤ M * Rf b) : HasDerivAt g d x₀ := by
  rw [hasDerivAt_iff_isLittleO] at hL hR ⊢
  simp only [hR0, sub_zero, smul_zero] at hR
  have hbig : (fun b ↦ g b - Lf b) =O[𝓝 x₀] fun b ↦ M * Rf b :=
    Asymptotics.IsBigO.of_bound 1 (hk.mono fun b hb ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hb.trans (le_abs_self _))
  have hsum := hL.add (hbig.trans_isLittleO (hR.const_mul_left M))
  refine hsum.congr_left fun b ↦ ?_
  simp only [hL0, smul_eq_mul]
  ring

/-- The Rayleigh diagonal in a FIXED eigenbasis is differentiable along an entrywise
    differentiable family. -/
theorem hasDerivAt_rayleighDiag {B : Matrix I I ℝ} (hB : B.IsHermitian)
    {T : ℝ → Matrix I I ℝ} {T' : Matrix I I ℝ} {β₀ : ℝ}
    (hT : ∀ i j, HasDerivAt (fun b ↦ T b i j) (T' i j) β₀) (l : I) :
    HasDerivAt (fun b ↦ rayleighDiag hB (T b) l) (rayleighDiag hB T' l) β₀ := by
  have hform : ∀ X : Matrix I I ℝ, rayleighDiag hB X l =
      ∑ j, ∑ i, (eigU hB)ᴴ l i * X i j * eigU hB j l := by
    intro X
    rw [rayleighDiag_eq_entry, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [hform]
  exact hasDerivAt_finset_sum Finset.univ fun j _ ↦
    hasDerivAt_finset_sum Finset.univ fun i _ ↦
      ((hT i j).const_mul ((eigU hB)ᴴ l i)).mul_const (eigU hB j l)

/-- **KS3 (`hasDerivAt_spectralSum_param`).** Along an entrywise differentiable family of real
    symmetric matrices, the spectral sum of a scalar function that carries the parameter has the
    derivative `Σ_l ∂F(β₀, b_l) + Σ_l F'(β₀, b_l) · rayleighDiag_l`.  Asked: the second-order
    sandwich with one constant near `β₀`; at each base eigenvalue, the differentiability of
    `β ↦ F β b_l` and the continuity of `β ↦ F' β b_l`. -/
theorem hasDerivAt_spectralSum_param {T : ℝ → Matrix I I ℝ} {T' : Matrix I I ℝ} {β₀ : ℝ}
    (hT : ∀ i j, HasDerivAt (fun b ↦ T b i j) (T' i j) β₀)
    (hH : ∀ b, (T b).IsHermitian)
    (F F' : ℝ → ℝ → ℝ) (Fdot : I → ℝ) (M : ℝ)
    (hsc : ∀ᶠ b in 𝓝 β₀, ∀ k l,
      |F b ((hH b).eigenvalues k) - F b ((hH β₀).eigenvalues l) -
          ((hH b).eigenvalues k - (hH β₀).eigenvalues l) * F' b ((hH β₀).eigenvalues l)| ≤
        M * ((hH b).eigenvalues k - (hH β₀).eigenvalues l) ^ 2)
    (hF : ∀ l, HasDerivAt (fun b ↦ F b ((hH β₀).eigenvalues l)) (Fdot l) β₀)
    (hF' : ∀ l, ContinuousAt (fun b ↦ F' b ((hH β₀).eigenvalues l)) β₀) :
    HasDerivAt (fun b ↦ ∑ k, F b ((hH b).eigenvalues k))
      (∑ l, Fdot l + ∑ l, F' β₀ ((hH β₀).eigenvalues l) * rayleighDiag (hH β₀) T' l) β₀ := by
  have hray : ∀ l, HasDerivAt
      (fun b ↦ rayleighDiag (hH β₀) (T b) l - (hH β₀).eigenvalues l)
      (rayleighDiag (hH β₀) T' l) β₀ := fun l ↦
    (hasDerivAt_rayleighDiag (hH β₀) hT l).sub_const _
  have hray0 : ∀ l, rayleighDiag (hH β₀) (T β₀) l - (hH β₀).eigenvalues l = 0 := fun l ↦ by
    rw [rayleighDiag_self]
    exact sub_self _
  -- the linear part
  have hL : HasDerivAt
      (fun b ↦ ∑ l, F b ((hH β₀).eigenvalues l) +
        ∑ l, F' b ((hH β₀).eigenvalues l) *
          (rayleighDiag (hH β₀) (T b) l - (hH β₀).eigenvalues l))
      (∑ l, Fdot l + ∑ l, F' β₀ ((hH β₀).eigenvalues l) * rayleighDiag (hH β₀) T' l) β₀ :=
    (hasDerivAt_finset_sum Finset.univ fun l _ ↦ hF l).add
      (hasDerivAt_finset_sum Finset.univ fun l _ ↦
        hasDerivAt_mul_of_continuousAt_of_zero (hF' l) (hray l) (hray0 l))
  -- the remainder: the trace of the squared difference
  have hS2 : HasDerivAt (fun b ↦ ∑ k, (hH b).eigenvalues k ^ 2)
      (∑ l, 2 * (hH β₀).eigenvalues l * rayleighDiag (hH β₀) T' l) β₀ := by
    have h := hasDerivAt_trace_pow_feynman_hellmann T T' β₀ hT (hH β₀) (N := 2) (by norm_num)
    dsimp only at h
    have hfun : (fun b ↦ Matrix.trace (T b ^ 2)) = fun b ↦ ∑ k, (hH b).eigenvalues k ^ 2 := by
      funext b
      exact Aperanton.trace_pow_eq_sum_eigenvalues_pow (T b) (hH b) 2
    rw [hfun] at h
    convert h using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rayleighDiag_eq_entry]
    have e : (2 - 1 : ℕ) = 1 := rfl
    simp only [e, pow_one, Nat.cast_ofNat]
    ring
  have hR : HasDerivAt
      (fun b ↦ ∑ k, (hH b).eigenvalues k ^ 2 - ∑ l, (hH β₀).eigenvalues l ^ 2 -
        ∑ l, 2 * (hH β₀).eigenvalues l *
          (rayleighDiag (hH β₀) (T b) l - (hH β₀).eigenvalues l)) 0 β₀ := by
    have h2 : HasDerivAt
        (fun b ↦ ∑ l, 2 * (hH β₀).eigenvalues l *
          (rayleighDiag (hH β₀) (T b) l - (hH β₀).eigenvalues l))
        (∑ l, 2 * (hH β₀).eigenvalues l * rayleighDiag (hH β₀) T' l) β₀ :=
      hasDerivAt_finset_sum Finset.univ fun l _ ↦ (hray l).const_mul _
    have h := (hS2.sub_const (∑ l, (hH β₀).eigenvalues l ^ 2)).sub h2
    rwa [sub_self] at h
  -- the sandwich at each nearby parameter
  have hklein : ∀ᶠ b in 𝓝 β₀,
      |∑ k, F b ((hH b).eigenvalues k) -
          (∑ l, F b ((hH β₀).eigenvalues l) +
            ∑ l, F' b ((hH β₀).eigenvalues l) *
              (rayleighDiag (hH β₀) (T b) l - (hH β₀).eigenvalues l))| ≤
        M * (∑ k, (hH b).eigenvalues k ^ 2 - ∑ l, (hH β₀).eigenvalues l ^ 2 -
          ∑ l, 2 * (hH β₀).eigenvalues l *
            (rayleighDiag (hH β₀) (T b) l - (hH β₀).eigenvalues l)) := by
    filter_upwards [hsc] with b hb
    have h := klein_two_sided (hH b) (hH β₀) (F b) (F' b) M hb
    rw [← sub_sub]
    exact h
  have hL0 : ∑ l, F β₀ ((hH β₀).eigenvalues l) +
      ∑ l, F' β₀ ((hH β₀).eigenvalues l) *
        (rayleighDiag (hH β₀) (T β₀) l - (hH β₀).eigenvalues l) =
      ∑ k, F β₀ ((hH β₀).eigenvalues k) := by
    simp only [hray0, mul_zero, Finset.sum_const_zero, add_zero]
  have hR0 : ∑ k, (hH β₀).eigenvalues k ^ 2 - ∑ l, (hH β₀).eigenvalues l ^ 2 -
      ∑ l, 2 * (hH β₀).eigenvalues l *
        (rayleighDiag (hH β₀) (T β₀) l - (hH β₀).eigenvalues l) = 0 := by
    simp only [hray0, mul_zero, Finset.sum_const_zero, sub_self]
  exact hasDerivAt_of_sandwich hL hR hR0 hL0 hklein

end

end Aperanton.KleinSandwichAndSpectralSumDerivative4D
