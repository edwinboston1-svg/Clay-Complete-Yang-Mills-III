/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CentreFluxSectorTrace4D
import Aperanton.WilsonDeterminant

/-!
# The excess variance of a quadratic observable of a Gaussian vector

Namespace
`Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The Gaussian laws `stdGaussian` and `multivariateGaussian` on `EuclideanSpace ℝ ι`, `ι` a finite
set, and the quadratic observable `quadObs A x = 1 / 2 * x ⬝ A x`. The free lattice field and the
field pinned at a boundary are laws of this kind: the pinned law has the covariance `D` (the Green
function with the boundary field zero) and the mean `h` (the extension of the boundary field), the
free law the covariance `D + E` with `E` positive semidefinite.

## What it proves

1. `gaussianReal_moments`, `quadratic_gaussianReal`: the first four moments of the standard
   Gaussian law on the line, and the mean `c` and the variance `2 c ^ 2 + b ^ 2` of
   `c x ^ 2 + b x`.
2. `quadPoly_stdGaussian`: under the standard Gaussian law the polynomial
   `1 / 2 * x ⬝ K x + b ⬝ x` has the mean `1 / 2 * tr K` and the variance
   `1 / 2 * tr (K K) + b ⬝ b`.
3. `quadObs_multivariateGaussian`: under the Gaussian law of the mean `h` and the covariance `S`
   the observable has the mean `1 / 2 * tr (A S) + 1 / 2 * h ⬝ A h` and the variance
   `1 / 2 * tr (A S A S) + (A h) ⬝ S (A h)`; `covariance_quadObs_multivariateGaussian`: the
   covariance of two of them is `1 / 2 * tr (A S B S) + (A h) ⬝ S (B h)`.
4. `integral_free_eq_integral_pinned`: THE FREE LAW IS THE MEAN OF THE PINNED LAWS over a boundary
   field with the Gaussian law of the covariance `E`.
5. `casimirShift_eq`, `casimirShift_nonneg`: THE CASIMIR SHIFT, the mean of the observable under
   the free law less its mean under the pinned law with the boundary field zero, is
   `1 / 2 * tr (A E)`, and it is not negative.
6. `variance_pinned_zero_le`: the variance under the pinned law is least at the boundary field
   zero.
7. `variance_free_sub_variance_pinned_le`: THE EXCESS VARIANCE IS BOUNDED BY THE CASIMIR SHIFT.
   For `A`, `D`, `E` positive semidefinite with `A D A ≤ κ A` the variance under the free law
   exceeds that under the pinned law, at every boundary field, by at most `2 κ c + 2 c ^ 2`, where
   `c` is the Casimir shift.

## The row

Root 2298 bounds the centred conditional mean of a box from a lower bound of the conditional
variance less the variance on the torus; root 2302 asks for such a bound for one box. Statement 7
is that bound for Gaussian laws: the lower bound is `-(2 κ c + 2 c ^ 2)`, with no condition on the
boundary field and with the shift of ONE mean in the place of two variances.

## The constants

On the line, with `A = 1`, `D = d`, `E = e` and `κ = d`, the difference of the variances at the
boundary field zero is `d e + e ^ 2 / 2`, the shift is `c = e / 2`, and `2 κ c + 2 c ^ 2` is
`d e + e ^ 2 / 2`: the bound is attained.

## The controls

At `d = 0` the hypothesis holds with `κ = 0` and the difference is `e ^ 2 / 2`: the bound without
its second term fails. Statement 7 has one side: the variance under the pinned law less that under
the free law contains `(A h) ⬝ D (A h)`, which has no bound over the boundary field `h` when
`A D A` is not zero.

## The field it works towards

The first statement of `CoverExcessVarianceLayer2AHyp` (root 2302), the lower bound of the excess
conditional variance: this is its Gaussian case, and the form in which a comparison of the
interacting laws with Gaussian ones enters.

## The proofs

Statement 1: the derivatives of `exp (t ^ 2 / 2)` at `0`. Statement 2: in the basis of the
eigenvectors of `K` the polynomial is a sum of functions of independent coordinates. Statement 3:
the law is the image of the standard one under `x ↦ h + S ^ (1/2) x`. Statement 4: characteristic
functions. Statement 7: `tr (A D A E) ≤ κ tr (A E)` and `tr (A E A E) ≤ (tr (A E)) ^ 2`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace
  Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift

noncomputable section

/-! ## Section 1. The standard Gaussian law on the line -/

theorem hasDerivAt_mul_exp_sq_half {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (fun t ↦ f t * Real.exp (t ^ 2 / 2))
      ((f' t + t * f t) * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  exact ((hf t).mul h1.exp).congr_deriv (by ring)

theorem zero_mem_interior_integrableExpSet_gaussianReal :
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  exact Set.mem_univ _

/-- The first four moments of the standard Gaussian law on the line. -/
theorem gaussianReal_moments :
    (∫ x : ℝ, x ∂(gaussianReal 0 1) = 0) ∧ (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1) ∧
      (∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) = 0) ∧ (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3) := by
  have hd : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) →
      deriv (fun t ↦ f t * Real.exp (t ^ 2 / 2)) =
        fun t ↦ (f' t + t * f t) * Real.exp (t ^ 2 / 2) :=
    fun hf ↦ funext fun t ↦ (hasDerivAt_mul_exp_sq_half hf t).deriv
  have e0 : mgf id (gaussianReal 0 1) = fun t ↦ (1 : ℝ) * Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
    funext t
    rw [zero_mul, zero_add, NNReal.coe_one, one_mul, one_mul]
  have e1 : iteratedDeriv 1 (mgf id (gaussianReal 0 1)) =
      fun t ↦ t * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_one, e0,
      hd (f := fun _ ↦ 1) (f' := fun _ ↦ 0) fun t ↦ hasDerivAt_const t 1]
    funext t
    ring
  have e2 : iteratedDeriv 2 (mgf id (gaussianReal 0 1)) =
      fun t ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, e1, hd (f := fun t ↦ t) (f' := fun _ ↦ 1) fun t ↦ hasDerivAt_id t]
    funext t
    ring
  have e3 : iteratedDeriv 3 (mgf id (gaussianReal 0 1)) =
      fun t ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, e2, hd (f := fun t ↦ 1 + t ^ 2) (f' := fun t ↦ 2 * t) fun t ↦
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)]
    funext t
    ring
  have e4 : iteratedDeriv 4 (mgf id (gaussianReal 0 1)) =
      fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, e3,
      hd (f := fun t ↦ 3 * t + t ^ 3) (f' := fun t ↦ 3 + 3 * t ^ 2) fun t ↦
        (((hasDerivAt_id t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv (by norm_num)]
    funext t
    ring
  have hm : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂(gaussianReal 0 1) =
      iteratedDeriv n (mgf id (gaussianReal 0 1)) 0 := fun n ↦
    (iteratedDeriv_mgf_zero zero_mem_interior_integrableExpSet_gaussianReal n).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hm 1
    simp only [pow_one] at h
    rw [h, e1]
    simp
  · rw [hm 2, e2]
    simp
  · rw [hm 3, e3]
    simp
  · rw [hm 4, e4]
    simp

theorem integrable_pow_gaussianReal (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    zero_mem_interior_integrableExpSet_gaussianReal n

theorem memLp_quadratic_gaussianReal (c b : ℝ) :
    MemLp (fun x : ℝ ↦ c * x ^ 2 + b * x) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have h := ((integrable_pow_gaussianReal 4).const_mul (c ^ 2)).add
    (((integrable_pow_gaussianReal 3).const_mul (2 * c * b)).add
      ((integrable_pow_gaussianReal 2).const_mul (b ^ 2)))
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- The mean and the variance of `c * x ^ 2 + b * x` under the standard Gaussian law. -/
theorem quadratic_gaussianReal (c b : ℝ) :
    ∫ x, (c * x ^ 2 + b * x) ∂(gaussianReal 0 1) = c ∧
      Var[fun x : ℝ ↦ c * x ^ 2 + b * x; gaussianReal 0 1] = 2 * c ^ 2 + b ^ 2 := by
  obtain ⟨m1, m2, m3, m4⟩ := gaussianReal_moments
  have i1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa only [pow_one] using integrable_pow_gaussianReal 1
  have i2 := integrable_pow_gaussianReal 2
  have i3 := integrable_pow_gaussianReal 3
  have i4 := integrable_pow_gaussianReal 4
  have h1 : ∫ x, (c * x ^ 2 + b * x) ∂(gaussianReal 0 1) = c := by
    rw [integral_add (i2.const_mul c) (i1.const_mul b), integral_const_mul,
      integral_const_mul, m1, m2, mul_one, mul_zero, add_zero]
  refine ⟨h1, ?_⟩
  have h2 : ∫ x, ((fun x : ℝ ↦ c * x ^ 2 + b * x) ^ 2) x ∂(gaussianReal 0 1) =
      3 * c ^ 2 + b ^ 2 := by
    have e : ∀ x : ℝ, ((fun x : ℝ ↦ c * x ^ 2 + b * x) ^ 2) x =
        c ^ 2 * x ^ 4 + (2 * c * b * x ^ 3 + b ^ 2 * x ^ 2) := fun x ↦ by
      simp only [Pi.pow_apply]
      ring
    have i32 : Integrable (fun x : ℝ ↦ 2 * c * b * x ^ 3 + b ^ 2 * x ^ 2) (gaussianReal 0 1) :=
      (i3.const_mul _).add (i2.const_mul _)
    refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
    rw [integral_add (i4.const_mul _) i32, integral_add (i3.const_mul _) (i2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, m4, m3, m2]
    ring
  rw [variance_eq_sub (memLp_quadratic_gaussianReal c b), h1, h2]
  ring

/-! ## Section 2. A quadratic polynomial under the standard Gaussian law -/

section Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic polynomial `1 / 2 * x ⬝ K x + b ⬝ x`. -/
def quadPoly (K : Matrix ι ι ℝ) (b : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  1 / 2 * (x.ofLp ⬝ᵥ K *ᵥ x.ofLp) + b ⬝ᵥ x.ofLp

omit [DecidableEq ι] in
theorem continuous_quadPoly (K : Matrix ι ι ℝ) (b : ι → ℝ) : Continuous (quadPoly K b) := by
  have h : Continuous fun x : EuclideanSpace ℝ ι ↦ x.ofLp := PiLp.continuous_ofLp 2 _
  exact (continuous_const.mul (h.dotProduct (continuous_const.matrix_mulVec h))).add
    (continuous_const.dotProduct h)

theorem eigenvectorBasis_dotProduct {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (i j : ι) :
    (hK.eigenvectorBasis i).ofLp ⬝ᵥ (hK.eigenvectorBasis j).ofLp = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hK.eigenvectorBasis.orthonormal j i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

/-- In the basis of the eigenvectors of `K` the polynomial is a sum of polynomials of one
    variable. -/
theorem quadPoly_sum_eigenvectorBasis {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (b y : ι → ℝ) :
    quadPoly K b (∑ i, y i • hK.eigenvectorBasis i) =
      ∑ i, (hK.eigenvalues i / 2 * y i ^ 2 +
        (b ⬝ᵥ (hK.eigenvectorBasis i).ofLp) * y i) := by
  have hx : (∑ i, y i • hK.eigenvectorBasis i).ofLp =
      ∑ i, y i • (hK.eigenvectorBasis i).ofLp := by
    rw [ofLp_sum]
    rfl
  have hKx : K *ᵥ (∑ i, y i • (hK.eigenvectorBasis i).ofLp) =
      ∑ i, (y i * hK.eigenvalues i) • (hK.eigenvectorBasis i).ofLp := by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul, hK.mulVec_eigenvectorBasis, smul_smul]
  rw [quadPoly, hx, hKx, Finset.sum_add_distrib]
  congr 1
  · rw [sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [smul_dotProduct, dotProduct_smul, eigenvectorBasis_dotProduct, ite_eq_left rfl,
        smul_eq_mul, smul_eq_mul]
      ring
    · intro j _ hj
      rw [smul_dotProduct, dotProduct_smul, eigenvectorBasis_dotProduct,
        ite_eq_right (Ne.symm hj), smul_zero, smul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- The sum of the squares of the products of `b` with the eigenvectors is `b ⬝ b`. -/
theorem sum_sq_dotProduct_eigenvectorBasis {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (b : ι → ℝ) :
    ∑ i, (b ⬝ᵥ (hK.eigenvectorBasis i).ofLp) ^ 2 = b ⬝ᵥ b := by
  have h := hK.eigenvectorBasis.sum_inner_mul_inner (toLp 2 b) (toLp 2 b)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, dotProduct_comm (hK.eigenvectorBasis i).ofLp]

omit [DecidableEq ι] in
/-- **A QUADRATIC POLYNOMIAL UNDER THE STANDARD GAUSSIAN LAW**: its mean is `1 / 2 * tr K` and its
    variance `1 / 2 * tr (K * K) + b ⬝ b`. -/
theorem quadPoly_stdGaussian {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (b : ι → ℝ) :
    MemLp (quadPoly K b) 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
      ∫ x, quadPoly K b x ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1 / 2 * K.trace ∧
      Var[quadPoly K b; stdGaussian (EuclideanSpace ℝ ι)] =
        1 / 2 * (K * K).trace + b ⬝ᵥ b := by
  classical
  set X : ι → ℝ → ℝ := fun i x ↦ hK.eigenvalues i / 2 * x ^ 2 +
    (b ⬝ᵥ (hK.eigenvectorBasis i).ofLp) * x
  have hX : ∀ i, MemLp (X i) 2 (gaussianReal 0 1) := fun i ↦ memLp_quadratic_gaussianReal _ _
  have hpi : ∀ i, MemLp (fun y : ι → ℝ ↦ X i (y i)) 2
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := fun i ↦
    (hX i).comp_measurePreserving (measurePreserving_eval _ i)
  have hcomp : quadPoly K b ∘ (fun y : ι → ℝ ↦ ∑ i, y i • hK.eigenvectorBasis i) =
      ∑ i, fun y : ι → ℝ ↦ X i (y i) := by
    funext y
    rw [Function.comp_apply, quadPoly_sum_eigenvectorBasis, Finset.sum_apply]
  have hmeas : AEMeasurable (fun y : ι → ℝ ↦ ∑ i, y i • hK.eigenvectorBasis i)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const).measurable.aemeasurable
  have hq := continuous_quadPoly K b
  have ht1 : K.trace = ∑ i, hK.eigenvalues i := by
    have h := Aperanton.trace_pow_eq_sum_eigenvalues_pow K hK 1
    simpa only [pow_one] using h
  have ht2 : (K * K).trace = ∑ i, hK.eigenvalues i ^ 2 := by
    have h := Aperanton.trace_pow_eq_sum_eigenvalues_pow K hK 2
    rwa [pow_two] at h
  rw [stdGaussian_eq_map_pi_orthonormalBasis hK.eigenvectorBasis]
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_map_measure_iff hq.aestronglyMeasurable hmeas, hcomp]
    exact memLp_finsetSum' _ fun i _ ↦ hpi i
  · rw [integral_map hmeas hq.aestronglyMeasurable]
    simp only [quadPoly_sum_eigenvectorBasis]
    rw [integral_finsetSum _ fun i _ ↦ (hpi i).integrable one_le_two, ht1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i) (f := X i)
      (hX i).aestronglyMeasurable).trans ?_
    exact (quadratic_gaussianReal _ _).1.trans (by ring)
  · rw [variance_map hq.measurable.aemeasurable hmeas, hcomp, variance_sum_pi hX, ht2,
      ← sum_sq_dotProduct_eigenvectorBasis hK b, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (quadratic_gaussianReal _ _).2.trans (by ring)

/-! ## Section 3. A quadratic observable under any Gaussian law -/

/-- The quadratic observable `1 / 2 * x ⬝ A x`. -/
def quadObs (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  1 / 2 * (x.ofLp ⬝ᵥ A *ᵥ x.ofLp)

omit [DecidableEq ι] in
theorem dotProduct_mulVec_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v w : ι → ℝ) :
    v ⬝ᵥ A *ᵥ w = (A *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hA).eq]

/-- **A QUADRATIC OBSERVABLE UNDER THE GAUSSIAN LAW OF THE MEAN `h` AND THE COVARIANCE `S`**: its
    mean is `1 / 2 * tr (A S) + 1 / 2 * h ⬝ A h` and its variance
    `1 / 2 * tr ((A S) ^ 2) + (A h) ⬝ S (A h)`. -/
theorem quadObs_multivariateGaussian {A S : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hS : S.PosSemidef) (h : EuclideanSpace ℝ ι) :
    MemLp (quadObs A) 2 (multivariateGaussian h S) ∧
      ∫ x, quadObs A x ∂(multivariateGaussian h S) =
        1 / 2 * (A * S).trace + 1 / 2 * (h.ofLp ⬝ᵥ A *ᵥ h.ofLp) ∧
      Var[quadObs A; multivariateGaussian h S] =
        1 / 2 * (A * S * (A * S)).trace + (A *ᵥ h.ofLp) ⬝ᵥ S *ᵥ (A *ᵥ h.ofLp) := by
  set R := CFC.sqrt S with hR
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hRs : R.IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hK : (R * A * R).IsHermitian := by
    have e := isHermitian_conjTranspose_mul_mul R hA
    rwa [hRs.eq] at e
  have hmap : ∀ x : EuclideanSpace ℝ ι,
      quadObs A (h + toEuclideanCLM (𝕜 := ℝ) R x) =
        quadObs A h + quadPoly (R * A * R) (R *ᵥ (A *ᵥ h.ofLp)) x := by
    intro x
    have e1 : h.ofLp ⬝ᵥ A *ᵥ (R *ᵥ x.ofLp) = (R *ᵥ (A *ᵥ h.ofLp)) ⬝ᵥ x.ofLp := by
      rw [dotProduct_mulVec_symm hA, dotProduct_mulVec_symm hRs]
    have e2 : (R *ᵥ x.ofLp) ⬝ᵥ A *ᵥ h.ofLp = (R *ᵥ (A *ᵥ h.ofLp)) ⬝ᵥ x.ofLp := by
      rw [← dotProduct_mulVec_symm hRs, dotProduct_comm]
    have e3 : (R *ᵥ x.ofLp) ⬝ᵥ A *ᵥ (R *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (R * A * R) *ᵥ x.ofLp := by
      rw [← dotProduct_mulVec_symm hRs, mulVec_mulVec, mulVec_mulVec]
    rw [quadObs, quadObs, quadPoly, ofLp_add, ofLp_toEuclideanCLM, mulVec_add, add_dotProduct,
      dotProduct_add, dotProduct_add, e1, e2, e3]
    ring
  have hq : Continuous (quadObs A) := by
    have e : quadObs A = quadPoly A 0 := funext fun x ↦ by
      rw [quadObs, quadPoly, zero_dotProduct, add_zero]
    rw [e]
    exact continuous_quadPoly A 0
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ h + toEuclideanCLM (𝕜 := ℝ) R x)
      (stdGaussian (EuclideanSpace ℝ ι)) := by fun_prop
  obtain ⟨hL, hmean, hvar⟩ := quadPoly_stdGaussian hK (R *ᵥ (A *ᵥ h.ofLp))
  have hcomp : quadObs A ∘ (fun x : EuclideanSpace ℝ ι ↦ h + toEuclideanCLM (𝕜 := ℝ) R x) =
      fun x ↦ quadObs A h + quadPoly (R * A * R) (R *ᵥ (A *ᵥ h.ofLp)) x := funext hmap
  have ht1 : (R * A * R).trace = (A * S).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR, Matrix.trace_mul_comm]
  have ht2 : (R * A * R * (R * A * R)).trace = (A * S * (A * S)).trace := by
    have e : R * A * R * (R * A * R) = R * (A * S * A * R) := by
      simp only [Matrix.mul_assoc, ← hRR]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, ← hRR]
  have hb : (R *ᵥ (A *ᵥ h.ofLp)) ⬝ᵥ (R *ᵥ (A *ᵥ h.ofLp)) =
      (A *ᵥ h.ofLp) ⬝ᵥ S *ᵥ (A *ᵥ h.ofLp) := by
    rw [← dotProduct_mulVec_symm hRs, mulVec_mulVec, hRR]
  unfold multivariateGaussian
  rw [← hR]
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_map_measure_iff hq.aestronglyMeasurable hmeas, hcomp]
    exact (memLp_const _).add hL
  · rw [integral_map hmeas hq.aestronglyMeasurable]
    simp only [hmap]
    rw [integral_add (integrable_const _) (hL.integrable one_le_two), integral_const, hmean,
      ht1, probReal_univ, one_smul, quadObs, add_comm]
  · rw [variance_map hq.measurable.aemeasurable hmeas, hcomp,
      variance_const_add hL.aestronglyMeasurable, hvar, ht2, hb]

/-- **THE COVARIANCE OF TWO QUADRATIC OBSERVABLES** under the Gaussian law of the mean `h` and the
    covariance `S`: `1 / 2 * tr (A S B S) + (A h) ⬝ S (B h)`. -/
theorem covariance_quadObs_multivariateGaussian {A B S : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hS : S.PosSemidef) (h : EuclideanSpace ℝ ι) :
    cov[quadObs A, quadObs B; multivariateGaussian h S] =
      1 / 2 * (A * S * (B * S)).trace + (A *ᵥ h.ofLp) ⬝ᵥ S *ᵥ (B *ᵥ h.ofLp) := by
  obtain ⟨hLA, -, hvA⟩ := quadObs_multivariateGaussian hA hS h
  obtain ⟨hLB, -, hvB⟩ := quadObs_multivariateGaussian hB hS h
  obtain ⟨-, -, hvAB⟩ := quadObs_multivariateGaussian (hA.add hB) hS h
  have e : quadObs (A + B) = quadObs A + quadObs B := funext fun x ↦ by
    rw [Pi.add_apply, quadObs, quadObs, quadObs, add_mulVec, dotProduct_add, mul_add]
  have hs : (B *ᵥ h.ofLp) ⬝ᵥ S *ᵥ (A *ᵥ h.ofLp) = (A *ᵥ h.ofLp) ⬝ᵥ S *ᵥ (B *ᵥ h.ofLp) := by
    rw [dotProduct_mulVec_symm hS.isHermitian, dotProduct_comm]
  have ht : (B * S * (A * S)).trace = (A * S * (B * S)).trace := Matrix.trace_mul_comm _ _
  rw [e, variance_add hLA hLB, hvA, hvB, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, ht, add_mulVec,
    mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hs] at hvAB
  linarith

/-! ## Section 4. The free law is the mean of the pinned laws over the boundary field -/

/-- The sum of two independent Gaussian vectors with the covariances `E` and `D`. -/
theorem conv_multivariateGaussian {D E : Matrix ι ι ℝ} (hD : D.PosSemidef) (hE : E.PosSemidef) :
    multivariateGaussian 0 E ∗ multivariateGaussian 0 D = multivariateGaussian 0 (D + E) := by
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  rw [charFun_conv, charFun_multivariateGaussian hE, charFun_multivariateGaussian hD,
    charFun_multivariateGaussian (hD.add hE), ← Complex.exp_add, add_mulVec, dotProduct_add]
  congr 1
  push_cast
  rw [inner_zero_right]
  push_cast
  ring

theorem multivariateGaussian_eq_map_add (h : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ) :
    multivariateGaussian h D = (multivariateGaussian 0 D).map fun x ↦ h + x := by
  unfold multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [Function.comp_apply, zero_add]

/-- **THE FREE LAW IS THE MEAN OF THE PINNED LAWS.** The mean of `F` under the free law of the
    covariance `D + E` is the mean, over a boundary field `h` with the Gaussian law of the
    covariance `E`, of the mean of `F` under the pinned law of the mean `h` and the covariance
    `D`. -/
theorem integral_free_eq_integral_pinned {D E : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (hE : E.PosSemidef) {F : EuclideanSpace ℝ ι → ℝ} (hF : Continuous F)
    (hFi : Integrable F (multivariateGaussian 0 (D + E))) :
    ∫ x, F x ∂(multivariateGaussian 0 (D + E)) =
      ∫ h, ∫ x, F x ∂(multivariateGaussian h D) ∂(multivariateGaussian 0 E) := by
  rw [← conv_multivariateGaussian hD hE] at hFi ⊢
  rw [integral_conv hFi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  change ∫ x, F (h + x) ∂(multivariateGaussian 0 D) = ∫ x, F x ∂(multivariateGaussian h D)
  rw [multivariateGaussian_eq_map_add h D,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

/-! ## Section 5. The free law against the law pinned at the boundary -/

omit [DecidableEq ι] in
/-- With `A D A ≤ κ A` in the order of the quadratic forms: `tr (A D A E) ≤ κ * tr (A E)` for
    every positive semidefinite `E`. -/
theorem trace_mul_mul_le {A D E : Matrix ι ι ℝ} (hE : E.PosSemidef) {κ : ℝ}
    (hκ : (κ • A - A * D * A).PosSemidef) :
    (A * D * (A * E)).trace ≤ κ * (A * E).trace := by
  classical
  have h := Aperanton.WilsonCrossDirection.trace_product_nn hκ hE
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc (A * D)] at h
  linarith

omit [DecidableEq ι] in
/-- `tr ((A E) ^ 2) ≤ (tr (A E)) ^ 2` for two positive semidefinite matrices. -/
theorem trace_mul_sq_le {A E : Matrix ι ι ℝ} (hA : A.PosSemidef) (hE : E.PosSemidef) :
    (A * E * (A * E)).trace ≤ (A * E).trace ^ 2 := by
  classical
  set R := CFC.sqrt A
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hRs : R.IsHermitian := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hZ : (R * E * R).PosSemidef := by
    have h := hE.mul_mul_conjTranspose_same R
    rwa [hRs.eq] at h
  have h := Aperanton.CentreFluxSectorTrace4D.trace_mul_self_le_sq_trace hZ
  have e1 : (R * E * R).trace = (A * E).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR]
  have e2 : (R * E * R * (R * E * R)).trace = (A * E * (A * E)).trace := by
    have e : R * E * R * (R * E * R) = R * E * A * E * R := by
      simp only [Matrix.mul_assoc, ← hRR]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, ← hRR]
  rwa [e1, e2] at h

/-- **THE CASIMIR SHIFT**: the mean of the quadratic observable under the free law of the
    covariance `D + E`, less its mean under the law of the covariance `D` with the boundary field
    zero. -/
def casimirShift (A D E : Matrix ι ι ℝ) : ℝ :=
  ∫ x, quadObs A x ∂(multivariateGaussian 0 (D + E)) -
    ∫ x, quadObs A x ∂(multivariateGaussian 0 D)

theorem casimirShift_eq {A D E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hD : D.PosSemidef)
    (hE : E.PosSemidef) : casimirShift A D E = 1 / 2 * (A * E).trace := by
  rw [casimirShift, (quadObs_multivariateGaussian hA (hD.add hE) 0).2.1,
    (quadObs_multivariateGaussian hA hD 0).2.1, Matrix.mul_add, Matrix.trace_add]
  ring

theorem casimirShift_nonneg {A D E : Matrix ι ι ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef)
    (hE : E.PosSemidef) : 0 ≤ casimirShift A D E := by
  rw [casimirShift_eq hA.isHermitian hD hE]
  exact mul_nonneg (by norm_num) (Aperanton.WilsonCrossDirection.trace_product_nn hA hE)

/-- The variance under the law pinned at a boundary field is least at the boundary field zero. -/
theorem variance_pinned_zero_le {A D : Matrix ι ι ℝ} (hA : A.IsHermitian) (hD : D.PosSemidef)
    (h : EuclideanSpace ℝ ι) :
    Var[quadObs A; multivariateGaussian 0 D] ≤ Var[quadObs A; multivariateGaussian h D] := by
  rw [(quadObs_multivariateGaussian hA hD 0).2.2, (quadObs_multivariateGaussian hA hD h).2.2,
    ofLp_zero, mulVec_zero, zero_dotProduct, add_zero]
  have hn := hD.dotProduct_mulVec_nonneg (A *ᵥ h.ofLp)
  rw [star_trivial] at hn
  linarith

/-- **THE EXCESS VARIANCE IS BOUNDED BY THE CASIMIR SHIFT.** Let the free law have the covariance
    `D + E`, the pinned law the covariance `D` and any mean `h` (the harmonic extension of the
    boundary field), with `A`, `D`, `E` positive semidefinite and `A D A ≤ κ A`. The variance of
    `1 / 2 * x ⬝ A x` under the free law exceeds that under the pinned law by at most
    `2 κ c + 2 c ^ 2`, where `c` is the Casimir shift, at every boundary field. -/
theorem variance_free_sub_variance_pinned_le {A D E : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hD : D.PosSemidef) (hE : E.PosSemidef) {κ : ℝ} (hκ : (κ • A - A * D * A).PosSemidef)
    (h : EuclideanSpace ℝ ι) :
    Var[quadObs A; multivariateGaussian 0 (D + E)] -
      Var[quadObs A; multivariateGaussian h D] ≤
        2 * κ * casimirShift A D E + 2 * casimirShift A D E ^ 2 := by
  have h0 := variance_pinned_zero_le hA.isHermitian hD h
  have h1 := trace_mul_mul_le hE hκ
  have h2 := trace_mul_sq_le hA hE
  have e : (A * (D + E) * (A * (D + E))).trace =
      (A * D * (A * D)).trace + 2 * (A * D * (A * E)).trace + (A * E * (A * E)).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (A * E) (A * D)]
    ring
  rw [(quadObs_multivariateGaussian hA.isHermitian hD 0).2.2, ofLp_zero, mulVec_zero,
    zero_dotProduct, add_zero] at h0
  rw [(quadObs_multivariateGaussian hA.isHermitian (hD.add hE) 0).2.2, ofLp_zero, mulVec_zero,
    zero_dotProduct, add_zero, e, casimirShift_eq hA.isHermitian hD hE]
  nlinarith [h0, h1, h2]

end Quadratic

end

end Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift
