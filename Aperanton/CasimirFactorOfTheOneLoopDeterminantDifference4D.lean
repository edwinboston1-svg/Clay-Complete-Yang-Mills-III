/-
  Aperanton.CasimirFactorOfTheOneLoopDeterminantDifference4D
  For a fluctuation operator of the form `H₀ ⊗ 1 + L₁ ⊗ D + L₂ ⊗ D²` with a skew colour factor
  `D`, the one-loop determinant difference is the squared Frobenius norm of `D` times the one
  scalar lattice number `(1/2) Tr(H₀⁻¹ L₂) − (1/4) Tr((H₀⁻¹ L₁)²)`, up to the cubic remainder of
  the two-vertex expansion.
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

set_option linter.style.header false

/-!
# The one-loop determinant difference is the Casimir times one scalar lattice number

## What it binds

The quadratic form `quadFormMat` of a real matrix (the module of the multiscale descent) and the
two-vertex expansion of a Gaussian fluctuation determinant,
`gaussian_twoVertex_log_det_contact_plus_variance_bound` (root 586): for a coercive symmetric
`H₀` and symmetric `V₁`, `V₂` with `Tr(H₀⁻¹ V₁) = 0`,
`−(1/2) (log det (H₀ + V₁ + V₂) − log det H₀)` is `−(1/2) Tr(H₀⁻¹ V₂) + (1/4) Tr((H₀⁻¹ V₁)²)` up to
a cubic remainder.

## What the module proves

A background that is covariantly constant along one direction `X` of the Lie algebra enters the
Hessian of the fluctuations only through the operator `D = ad_X`, which is skew for the Frobenius
inner product. On the index set `I × J` (`I` the lattice indices, `J` a basis of the Lie algebra)
the Hessian then has the form `H₀ ⊗ 1 + L₁ ⊗ D + L₂ ⊗ D²` with `L₁` skew and `L₂` symmetric.

* `CF1` (`quadFormMat_kronecker_one`, `coercive_kronecker_one`). The quadratic form of `H ⊗ 1`
  is the sum over `J` of the quadratic forms of `H`; a coercivity constant of `H` is one of
  `H ⊗ 1`.
* `CF2` (`isHermitian_kronecker_one`, `isHermitian_skew_kronecker_skew`,
  `isHermitian_kronecker_sq_skew`). `H₀ ⊗ 1`, `L₁ ⊗ D` and `L₂ ⊗ D²` are symmetric.
* `CF3` (`trace_inv_kronecker_one_mul`, `trace_sq_inv_kronecker_one_mul`). THE TRACES FACTOR:
  `Tr((H ⊗ 1)⁻¹ (L ⊗ E)) = Tr(H⁻¹ L) tr(E)` and
  `Tr(((H ⊗ 1)⁻¹ (L ⊗ D))²) = Tr((H⁻¹ L)²) tr(D²)`.
* `CF4` (`trace_eq_zero_of_skew`, `trace_mul_self_of_skew`). For a skew `D`: `tr(D) = 0`, so the
  first-order term of the determinant vanishes with no hypothesis, and `tr(D²) = −Σ_{j,k} D_jk²`.
* `CF5` (`oneLoop_logDet_difference_sub_casimir_mul_scalar_le`). THE FACTORISATION. With
  `Cas = Σ_{j,k} D_jk²` and the scalar number
  `T = (1/2) Tr(H₀⁻¹ L₂) − (1/4) Tr((H₀⁻¹ L₁)²)` of the lattice operators alone,
  `|−(1/2) (log det (H₀ ⊗ 1 + L₁ ⊗ D + L₂ ⊗ D²) − log det (H₀ ⊗ 1)) − Cas · T|` is at most root
  586's cubic remainder on `I × J`.
* `CF6` (`trace_sq_factor_skew_nonpos`). THE SIGN OF THE SECOND TERM: for `G = Rᴴ R` and a skew
  `L`, `Tr((G L)²) ≤ 0`, so `−(1/4) Tr((H₀⁻¹ L₁)²)` is not negative whenever `H₀⁻¹` is given in
  the form `Rᴴ R`.

## How it meets the other roots

Root 586 holds the expansion of a plaquette at a curved background with its first-order term
`plaqParamagneticSpinQuad`, the two-vertex expansion of the determinant, and the Casimir trace
`Σ_a ⟨[X, e_a], [Y, e_a]⟩ = c_R ⟨X, Y⟩`, which for `D = ad_X` in an orthonormal basis is
`Cas = c_R ‖X‖²`. With `CF5` the one-loop change of the weight of a coarse field that is
covariantly constant along `X` is `c_R ‖X‖² T`: the group enters by `c_R` alone, and the sign and
the size of the change are those of the one number `T` of the scalar lattice operators `H₀`,
`L₁`, `L₂`. Part (d2) of the rung tool (Task B2 of the plan of the seven statements) asks the
value of that number. This module is a tool of Task B2.
-/

set_option autoImplicit false

namespace Aperanton.CasimirFactorOfTheOneLoopDeterminantDifference4D

open Matrix Finset
open scoped Kronecker
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-- **`CF1` (`quadFormMat_kronecker_one`).** The quadratic form of `H ⊗ 1` is the sum over the
    second index of the quadratic forms of `H`. -/
theorem quadFormMat_kronecker_one {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (H : Matrix I I ℝ) (v : I × J → ℝ) :
    quadFormMat (H ⊗ₖ (1 : Matrix J J ℝ)) v = ∑ j : J, quadFormMat H (fun i ↦ v (i, j)) := by
  unfold quadFormMat
  simp only [Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **`CF1` (`coercive_kronecker_one`).** A coercivity constant of `H` is one of `H ⊗ 1`. -/
theorem coercive_kronecker_one {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {H : Matrix I I ℝ} {c : ℝ}
    (hco : ∀ w : I → ℝ, c * (∑ i : I, (w i) ^ 2) ≤ quadFormMat H w) (v : I × J → ℝ) :
    c * (∑ x : I × J, (v x) ^ 2) ≤ quadFormMat (H ⊗ₖ (1 : Matrix J J ℝ)) v := by
  rw [quadFormMat_kronecker_one, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hco (fun i ↦ v (i, j))

/-- **`CF2` (`isHermitian_kronecker_one`).** -/
theorem isHermitian_kronecker_one {I J : Type*} [DecidableEq J]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) :
    (H ⊗ₖ (1 : Matrix J J ℝ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hH.eq, conjTranspose_one]

/-- **`CF2` (`isHermitian_skew_kronecker_skew`).** The product of two skew factors is
    symmetric. -/
theorem isHermitian_skew_kronecker_skew {I J : Type*} {L : Matrix I I ℝ} {D : Matrix J J ℝ}
    (hL : Lᴴ = -L) (hD : Dᴴ = -D) : (L ⊗ₖ D).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hL, hD]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp

/-- The square of a skew matrix is symmetric. -/
theorem isHermitian_mul_self_of_skew {J : Type*} [Fintype J] {D : Matrix J J ℝ}
    (hD : Dᴴ = -D) :
    (D * D).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, hD, neg_mul_neg]

/-- **`CF2` (`isHermitian_kronecker_sq_skew`).** -/
theorem isHermitian_kronecker_sq_skew {I J : Type*} [Fintype J]
    {L : Matrix I I ℝ} {D : Matrix J J ℝ}
    (hL : L.IsHermitian) (hD : Dᴴ = -D) : (L ⊗ₖ (D * D)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hL.eq, (isHermitian_mul_self_of_skew hD).eq]

/-- **`CF3` (`trace_inv_kronecker_one_mul`).** THE FIRST TRACE FACTORS. -/
theorem trace_inv_kronecker_one_mul {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (H L : Matrix I I ℝ) (E : Matrix J J ℝ) :
    trace ((H ⊗ₖ (1 : Matrix J J ℝ))⁻¹ * (L ⊗ₖ E)) = trace (H⁻¹ * L) * trace E := by
  rw [inv_kronecker, inv_one, ← mul_kronecker_mul, one_mul, trace_kronecker]

/-- **`CF3` (`trace_sq_inv_kronecker_one_mul`).** THE SECOND TRACE FACTORS. -/
theorem trace_sq_inv_kronecker_one_mul {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (H L : Matrix I I ℝ) (D : Matrix J J ℝ) :
    trace (((H ⊗ₖ (1 : Matrix J J ℝ))⁻¹ * (L ⊗ₖ D)) ^ 2) =
      trace ((H⁻¹ * L) ^ 2) * trace (D * D) := by
  rw [inv_kronecker, inv_one, ← mul_kronecker_mul, one_mul, pow_two, ← mul_kronecker_mul,
    trace_kronecker, pow_two]

/-- **`CF4` (`trace_eq_zero_of_skew`).** A skew real matrix has trace zero. -/
theorem trace_eq_zero_of_skew {J : Type*} [Fintype J] {D : Matrix J J ℝ} (hD : Dᴴ = -D) :
    trace D = 0 := by
  have h : trace Dᴴ = trace D := by
    rw [trace_conjTranspose]
    simp
  rw [hD, trace_neg] at h
  linarith

/-- **`CF4` (`trace_mul_self_of_skew`).** For a skew `D`, `tr(D²) = −Σ_{j,k} D_jk²`. -/
theorem trace_mul_self_of_skew {J : Type*} [Fintype J] {D : Matrix J J ℝ} (hD : Dᴴ = -D) :
    trace (D * D) = -∑ j : J, ∑ k : J, (D j k) ^ 2 := by
  have hjk : ∀ j k : J, D k j = -D j k := fun j k ↦ by
    have h := congrFun (congrFun hD j) k
    simpa [conjTranspose_apply] using h
  unfold trace
  simp only [diag_apply, mul_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hjk j k]
  ring

/-- **`CF5` (`oneLoop_logDet_difference_sub_casimir_mul_scalar_le`).** THE ONE-LOOP DETERMINANT
    DIFFERENCE IS THE CASIMIR TIMES ONE SCALAR NUMBER. For a coercive symmetric `H₀`, a skew
    `L₁`, a symmetric `L₂` on the lattice indices and a skew `D` on the Lie algebra indices, with
    quadratic-form bounds `δ₁`, `δ₂` of `L₁ ⊗ D` and `L₂ ⊗ D²`, `δ₁ + δ₂ ≤ c_lo / 2`:
    `−(1/2) (log det (H₀ ⊗ 1 + L₁ ⊗ D + L₂ ⊗ D²) − log det (H₀ ⊗ 1))` is within root 586's cubic
    remainder of `(Σ_{j,k} D_jk²) ((1/2) Tr(H₀⁻¹ L₂) − (1/4) Tr((H₀⁻¹ L₁)²))`. No hypothesis on
    the first-order trace is taken: it vanishes because `D` is skew. -/
theorem oneLoop_logDet_difference_sub_casimir_mul_scalar_le
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (H₀ L₁ L₂ : Matrix I I ℝ) (D : Matrix J J ℝ)
    (hH₀ : H₀.IsHermitian) (hL₁ : L₁ᴴ = -L₁) (hL₂ : L₂.IsHermitian) (hD : Dᴴ = -D)
    {c_lo δ₁ δ₂ : ℝ} (hc_lo : 0 < c_lo) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₁ + δ₂ ≤ c_lo / 2)
    (hco : ∀ w : I → ℝ, c_lo * (∑ i : I, (w i) ^ 2) ≤ quadFormMat H₀ w)
    (hV₁ : ∀ v : I × J → ℝ,
      |quadFormMat (L₁ ⊗ₖ D) v| ≤ δ₁ * (∑ x : I × J, (v x) ^ 2))
    (hV₂ : ∀ v : I × J → ℝ,
      |quadFormMat (L₂ ⊗ₖ (D * D)) v| ≤ δ₂ * (∑ x : I × J, (v x) ^ 2)) :
    0 < (H₀ ⊗ₖ (1 : Matrix J J ℝ)).det ∧
    0 < (H₀ ⊗ₖ (1 : Matrix J J ℝ) + (L₁ ⊗ₖ D + L₂ ⊗ₖ (D * D))).det ∧
    |-(1 / 2 : ℝ) *
          (Real.log (H₀ ⊗ₖ (1 : Matrix J J ℝ) + (L₁ ⊗ₖ D + L₂ ⊗ₖ (D * D))).det -
            Real.log (H₀ ⊗ₖ (1 : Matrix J J ℝ)).det) -
        (∑ j : J, ∑ k : J, (D j k) ^ 2) *
          ((1 / 2 : ℝ) * trace (H₀⁻¹ * L₂) - (1 / 4 : ℝ) * trace ((H₀⁻¹ * L₁) ^ 2))| ≤
      (Fintype.card (I × J) : ℝ) *
        ((2 / 3 : ℝ) * ((δ₁ + δ₂) / c_lo) ^ 3 + (1 / 2 : ℝ) * (δ₁ / c_lo) * (δ₂ / c_lo) +
          (1 / 4 : ℝ) * (δ₂ / c_lo) ^ 2) := by
  have hH : (H₀ ⊗ₖ (1 : Matrix J J ℝ)).IsHermitian := isHermitian_kronecker_one hH₀
  have hV1 : (L₁ ⊗ₖ D).IsHermitian := isHermitian_skew_kronecker_skew hL₁ hD
  have hV2 : (L₂ ⊗ₖ (D * D)).IsHermitian := isHermitian_kronecker_sq_skew hL₂ hD
  have htad : trace ((H₀ ⊗ₖ (1 : Matrix J J ℝ))⁻¹ * (L₁ ⊗ₖ D)) = 0 := by
    rw [trace_inv_kronecker_one_mul, trace_eq_zero_of_skew hD, mul_zero]
  obtain ⟨hd0, hd1, hb⟩ := gaussian_twoVertex_log_det_contact_plus_variance_bound
    (H₀ ⊗ₖ (1 : Matrix J J ℝ)) (L₁ ⊗ₖ D) (L₂ ⊗ₖ (D * D)) hH hV1 hV2 hc_lo hδ₁ hδ₂ hδ
    (coercive_kronecker_one hco) hV₁ hV₂ htad
  refine ⟨hd0, hd1, ?_⟩
  have hid : -(1 / 2 : ℝ) * trace ((H₀ ⊗ₖ (1 : Matrix J J ℝ))⁻¹ * (L₂ ⊗ₖ (D * D))) +
        (1 / 4 : ℝ) * trace (((H₀ ⊗ₖ (1 : Matrix J J ℝ))⁻¹ * (L₁ ⊗ₖ D)) ^ 2) =
      (∑ j : J, ∑ k : J, (D j k) ^ 2) *
        ((1 / 2 : ℝ) * trace (H₀⁻¹ * L₂) - (1 / 4 : ℝ) * trace ((H₀⁻¹ * L₁) ^ 2)) := by
    rw [trace_inv_kronecker_one_mul, trace_sq_inv_kronecker_one_mul, trace_mul_self_of_skew hD]
    ring
  rw [← hid]
  exact hb

/-- **`CF6` (`trace_sq_factor_skew_nonpos`).** THE SIGN OF THE SECOND TERM. For `G = Rᴴ R` and a
    skew `L`, `Tr((G L)²) = −Σ_{j,k} (R L Rᴴ)_jk² ≤ 0`. -/
theorem trace_sq_factor_skew_nonpos {I : Type*} [Fintype I] [DecidableEq I]
    (R L : Matrix I I ℝ) (hL : Lᴴ = -L) :
    trace ((Rᴴ * R * L) ^ 2) ≤ 0 := by
  have hMs : (R * L * Rᴴ)ᴴ = -(R * L * Rᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hL]
    simp [Matrix.mul_assoc]
  have hcyc : trace ((Rᴴ * R * L) ^ 2) = trace (R * L * Rᴴ * (R * L * Rᴴ)) := by
    rw [pow_two]
    calc trace (Rᴴ * R * L * (Rᴴ * R * L))
        = trace (Rᴴ * (R * L * Rᴴ * (R * L))) := by simp only [Matrix.mul_assoc]
      _ = trace (R * L * Rᴴ * (R * L) * Rᴴ) := trace_mul_comm _ _
      _ = trace (R * L * Rᴴ * (R * L * Rᴴ)) := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_self_of_skew hMs]
  have hnn : 0 ≤ ∑ j : I, ∑ k : I, ((R * L * Rᴴ) j k) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  linarith

end Aperanton.CasimirFactorOfTheOneLoopDeterminantDifference4D
