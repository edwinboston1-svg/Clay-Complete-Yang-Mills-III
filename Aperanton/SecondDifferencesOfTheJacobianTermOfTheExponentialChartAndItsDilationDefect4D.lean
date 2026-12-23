/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
import Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D
/-!
# Second differences of the Jacobian term of the exponential chart, and its dilation defect

Namespace
`Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D`.

## What it binds

`haarExpJacobian`, `jacEucl`, `jacMat`, `adIntegral`, `adKer`, `chartToLie`, `lieBasis`,
`jacEucl_eq_det`, `jacEucl_neg`, `haarExpJacobian_pos`, `inv_two_pow_le_haarExpJacobian` of
root 480; `smooth_exp`, `unit_interval_smooth`, `smooth_trace`, `smooth_real_det` of root 1682;
`IsQuadForm`, `SecondDiffLe` of root 2022; `mixedDiff`, `abs_mixedDiff_le_sqrt` of root 2031.

## What it proves

1. `exists_second_difference_bound_of_contDiffOn`: the second differences of a smooth function
   on a compact convex set inside an open set on which it is smooth are at most a multiple of
   the square of the norm of the step.
2. `contDiff_adIntegral_left`, `contDiff_det_jacMat`, `contDiff_jacEucl`: for every closed
   subgroup of a unitary group, the Jacobian of the exponential chart is smooth in the chart
   coordinates.
3. `negLogJac`, `jacFormConst`, `secondDiffLe_negLogJac`: on the ball of the radius `1 / 10`
   the second differences of the negative logarithm of the Jacobian are at most
   `jacFormConst |v| ^ 2`, in the format `SecondDiffLe` of root 2022;
   `negLogJac_eq_chartTerm`: on that ball it is the term of one link of the chart potentials.
4. `abs_mixedDiff_negLogJac_le`: its mixed differences over a parallelogram of the ball are at
   most `jacFormConst |u| |w|`; `abs_negLogJac_sub_le`: its change between two points of the
   ball is at most `jacFormConst / 2 |p + q| |p - q|` (the function is even).
5. `jacDefect`, `abs_jacDefect_le`: THE DILATION DEFECT OF THE TERM OF THE JACOBIAN IN A FRAME
   WITH THE CENTRE `c` IS OF THE FIRST ORDER IN `μ - 1`: for `1 ≤ μ` and the points `c + μ x`,
   `c + x` in the ball of a radius `ρ ≤ 1 / 10`,
   `|jacDefect c μ x| ≤ (μ - 1) (jacFormConst ρ |x|)`.
6. `abs_jacDefect_sub_le`: ITS CHANGE UNDER A STEP `v` OF THE CHART POINT:
   `|jacDefect c μ (x + v) - jacDefect c μ x| ≤ (μ - 1) (jacFormConst (|x| + ρ) |v|)`.

## The fields it works towards

The hypotheses `hsup` and `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root
2066). The term of the Jacobian of a chart potential reads the chart coordinates of one link
and no dial, so its centred dilation defect in a frame is `jacDefect`: statement 5 is its part
of `hsup`; statement 6 is its Lipschitz constant in the chart coordinates, which the
covariances `c₁` to `c₄` of `boxProbExpect_second_difference_moving_mean_cubic_le` (root 2048)
take through the constants `L_G`, `L_H` of `concentricFatBall_boxCov_core_outerBlock_le`
(root 1195). Statement 4 bounds the change of the term between two frames. The constant
`jacFormConst` is a constant of the group: it holds no lattice.

## Domain of the theorems

Every closed subgroup of every unitary group; the chart coordinates of one link in the ball of
the radius `1 / 10`, where the Jacobian is positive.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D

open Aperanton.LieExpHaarJacobian4D
open Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
open Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology
open Aperanton Aperanton.SimpleLieMatrixReduction4D
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
  (smooth_exp unit_interval_smooth smooth_trace smooth_real_det)

/-! ## Section 1. A smooth function on a compact convex set -/

/-- **The second differences of a smooth function on a compact convex set** inside an open set
    on which it is smooth are at most a multiple of the square of the norm of the step. -/
theorem exists_second_difference_bound_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : E, u + v ∈ K → u - v ∈ K →
      |f (u + v) + f (u - v) - 2 * f u| ≤ C * ‖v‖ ^ 2 := by
  have hfd : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hf1d : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx ↦
    (hf1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hf2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U :=
    hf1.fderiv_of_isOpen hU (m := ∞) (by simp)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f))
    (hf2.continuousOn.mono hKU)
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C₂ * ‖y - x‖ :=
    fun x hx y hy ↦ hKc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hf1d z (hKU hz)) hC₂ hx hy
  refine ⟨2 * |C₂|, by positivity, fun u v hp hm ↦ ?_⟩
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • v ∈ K ∧ u - t • v ∈ K := by
    intro t ht
    have e1 : u + t • v = ((1 + t) / 2) • (u + v) + ((1 - t) / 2) • (u - v) := by module
    have e2 : u - t • v = ((1 - t) / 2) • (u + v) + ((1 + t) / 2) • (u - v) := by module
    have ha : (0 : ℝ) ≤ (1 + t) / 2 := by linarith [ht.1]
    have hb : (0 : ℝ) ≤ (1 - t) / 2 := by linarith [ht.2]
    constructor
    · rw [e1]
      exact hKc hp hm ha hb (by ring)
    · rw [e2]
      exact hKc hp hm hb ha (by ring)
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ f (u + s • v) + f (u - s • v))
        (fderiv ℝ f (u + t • v) v + fderiv ℝ f (u - t • v) (-v)) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ u + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add u
    have h2 : HasDerivAt (fun s : ℝ ↦ u - s • v) (-v) t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_sub u
    have h3 := (hfd _ (hKU (hmem t ht).1)).hasFDerivAt.comp_hasDerivAt t h1
    have h4 := (hfd _ (hKU (hmem t ht).2)).hasFDerivAt.comp_hasDerivAt t h2
    exact (h3.add h4).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ f (u + t • v) v + fderiv ℝ f (u - t • v) (-v)‖ ≤ 2 * |C₂| * ‖v‖ ^ 2 := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have e : fderiv ℝ f (u + t • v) v + fderiv ℝ f (u - t • v) (-v) =
        (fderiv ℝ f (u + t • v) - fderiv ℝ f (u - t • v)) v := by
      rw [map_neg, _root_.sub_apply]
      ring
    rw [e]
    have h1 := (fderiv ℝ f (u + t • v) - fderiv ℝ f (u - t • v)).le_opNorm v
    have h2 := hlip _ (hmem t htI).2 _ (hmem t htI).1
    have e2 : u + t • v - (u - t • v) = (2 * t) • v := by module
    rw [e2, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * t by linarith)] at h2
    have hv := norm_nonneg v
    have hC : C₂ ≤ |C₂| := le_abs_self C₂
    have h4 : C₂ * t ≤ |C₂| :=
      calc C₂ * t ≤ |C₂| * t := mul_le_mul_of_nonneg_right hC ht0
        _ ≤ |C₂| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
        _ = |C₂| := mul_one _
    calc ‖(fderiv ℝ f (u + t • v) - fderiv ℝ f (u - t • v)) v‖
        ≤ ‖fderiv ℝ f (u + t • v) - fderiv ℝ f (u - t • v)‖ * ‖v‖ := h1
      _ ≤ C₂ * (2 * t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 hv
      _ = C₂ * t * (2 * ‖v‖ ^ 2) := by ring
      _ ≤ |C₂| * (2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 * |C₂| * ‖v‖ ^ 2 := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  simp only [one_smul, zero_smul, add_zero, sub_zero] at key
  rw [Real.norm_eq_abs] at key
  have e : f (u + v) + f (u - v) - 2 * f u = f (u + v) + f (u - v) - (f u + f u) := by ring
  rw [e]
  exact key

/-- A multiple of the square of the norm of an inner product space is a form of the second
    degree. -/
theorem isQuadForm_const_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ℝ} (hC : 0 ≤ C) : IsQuadForm (fun v : E ↦ C * ‖v‖ ^ 2) where
  nonneg v := mul_nonneg hC (sq_nonneg _)
  half v := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    ring
  para u w := by
    have h1 := norm_add_sq_real u w
    have h2 := norm_sub_sq_real u w
    linear_combination C * h1 + C * h2

/-! ## Section 2. The Jacobian of the exponential chart is smooth -/

/-- The adjoint integral is smooth in its first argument. -/
theorem contDiff_adIntegral_left {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) :
    ContDiff ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℂ ↦ adIntegral X Y) := by
  have h : ContDiff ℝ ∞ (fun p : Matrix (Fin d) (Fin d) ℂ × ℝ ↦ adKer p.1 Y p.2) :=
    ((smooth_exp.comp (contDiff_snd.smul contDiff_fst.neg)).mul
      (contDiff_const (c := Y))).mul (smooth_exp.comp (contDiff_snd.smul contDiff_fst))
  exact unit_interval_smooth h

/-- A linear combination of a family of matrices is smooth in its coefficients. -/
theorem contDiff_linComb {d m : ℕ} {W : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin m → W) : ContDiff ℝ ∞ (linComb e) := by
  change ContDiff ℝ ∞ (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i • (e i).1)
  exact ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).smul contDiff_const

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- The determinant of the matrix of the differential of the exponential in a family is smooth
    in the coefficients. -/
theorem contDiff_det_jacMat {m : ℕ} (e : Fin m → lieTangent H hClosed) :
    ContDiff ℝ ∞ (fun x : Fin m → ℝ ↦ (jacMat e x).det) := by
  refine smooth_real_det fun i j ↦ ?_
  exact smooth_trace ((contDiff_const (c := (e i).1ᴴ)).mul
    ((contDiff_adIntegral_left (e j).1).comp (contDiff_linComb e)))

/-- **The Jacobian of the exponential chart is smooth in the chart coordinates.** -/
theorem contDiff_jacEucl : ContDiff ℝ ∞ (jacEucl H hClosed) := by
  have heq : jacEucl H hClosed =
      fun x ↦ (jacMat (lieBasis H hClosed) ((EuclideanSpace.equiv _ ℝ) x)).det :=
    funext (jacEucl_eq_det H hClosed)
  rw [heq]
  have hE : ContDiff ℝ ∞ (EuclideanSpace.equiv (Fin (lieDimSubgroup H hClosed)) ℝ) :=
    (EuclideanSpace.equiv (Fin (lieDimSubgroup H hClosed)) ℝ).contDiff
  exact (contDiff_det_jacMat H hClosed (lieBasis H hClosed)).comp hE

/-! ## Section 3. The negative logarithm of the Jacobian and its second differences -/

/-- The negative logarithm of the Jacobian of the exponential chart, in the chart coordinates
    of one link. -/
def negLogJac (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) : ℝ :=
  -Real.log (jacEucl H hClosed x)

/-- The negative logarithm of the Jacobian is even. -/
theorem negLogJac_neg (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    negLogJac H hClosed (-x) = negLogJac H hClosed x := by
  unfold negLogJac
  rw [jacEucl_neg]

/-- On the ball of the radius `1 / 10` it is the term of one link of the chart potentials. -/
theorem negLogJac_eq_chartTerm {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx : ‖x‖ ≤ 1 / 10) :
    -Real.log (max ((1 / 2 : ℝ) ^ lieDimSubgroup H hClosed)
        (haarExpJacobian (chartToLie H hClosed x))) = negLogJac H hClosed x := by
  have h : frobNorm (chartToLie H hClosed x).1 ≤ 1 / 10 := by
    rw [frobNorm_chartToLie]
    exact hx
  rw [max_eq_right (inv_two_pow_le_haarExpJacobian h)]
  rfl

/-- **THE SECOND DIFFERENCES OF THE NEGATIVE LOGARITHM OF THE JACOBIAN** on the ball of the
    radius `1 / 10` are at most a multiple of the square of the step. -/
theorem exists_negLogJac_second_difference_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)),
      ‖u + v‖ ≤ 1 / 10 → ‖u - v‖ ≤ 1 / 10 →
      |negLogJac H hClosed (u + v) + negLogJac H hClosed (u - v) -
          2 * negLogJac H hClosed u| ≤ C * ‖v‖ ^ 2 := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) |
      0 < jacEucl H hClosed x} := isOpen_lt continuous_const (continuous_jacEucl H hClosed)
  have hsmooth : ContDiffOn ℝ ∞ (negLogJac H hClosed)
      {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) | 0 < jacEucl H hClosed x} :=
    ((contDiff_jacEucl H hClosed).contDiffOn.log
      fun x hx ↦ ne_of_gt (show 0 < jacEucl H hClosed x from hx)).neg
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))
      (1 / 10) ⊆ {x | 0 < jacEucl H hClosed x} := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have h : frobNorm (chartToLie H hClosed x).1 ≤ 1 / 10 := by
      rw [frobNorm_chartToLie]
      exact hx
    exact haarExpJacobian_pos h
  obtain ⟨C, hC0, hC⟩ := exists_second_difference_bound_of_contDiffOn hopen hsmooth
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) (1 / 10))
    (convex_closedBall _ _) hsub
  exact ⟨C, hC0, fun u v hp hm ↦
    hC u v (mem_closedBall_zero_iff.mpr hp) (mem_closedBall_zero_iff.mpr hm)⟩

/-- A constant of the second differences of the negative logarithm of the Jacobian. -/
def jacFormConst : ℝ := Classical.choose (exists_negLogJac_second_difference_bound H hClosed)

/-- The constant is nonnegative. -/
theorem jacFormConst_nonneg : 0 ≤ jacFormConst H hClosed :=
  (Classical.choose_spec (exists_negLogJac_second_difference_bound H hClosed)).1

/-- The second differences of the negative logarithm of the Jacobian with the constant. -/
theorem abs_negLogJac_second_difference_le
    {u v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))} (hp : ‖u + v‖ ≤ 1 / 10)
    (hm : ‖u - v‖ ≤ 1 / 10) :
    |negLogJac H hClosed (u + v) + negLogJac H hClosed (u - v) -
        2 * negLogJac H hClosed u| ≤ jacFormConst H hClosed * ‖v‖ ^ 2 :=
  (Classical.choose_spec (exists_negLogJac_second_difference_bound H hClosed)).2 u v hp hm

/-- **The second differences of the negative logarithm of the Jacobian are bounded by a
    form** on the ball of the radius `1 / 10`, in the format of root 2022. -/
theorem secondDiffLe_negLogJac :
    SecondDiffLe (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))
      (1 / 10)) (negLogJac H hClosed) (fun v ↦ jacFormConst H hClosed * ‖v‖ ^ 2) :=
  fun _ _ hp hm ↦ abs_negLogJac_second_difference_le H hClosed
    (mem_closedBall_zero_iff.mp hp) (mem_closedBall_zero_iff.mp hm)

/-- **The mixed differences of the negative logarithm of the Jacobian** over a parallelogram
    of the ball. -/
theorem abs_mixedDiff_negLogJac_le
    {b u w : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))} (h0 : ‖b‖ ≤ 1 / 10)
    (h1 : ‖b + u‖ ≤ 1 / 10) (h2 : ‖b + w‖ ≤ 1 / 10) (h3 : ‖b + u + w‖ ≤ 1 / 10) :
    |mixedDiff (negLogJac H hClosed) b u w| ≤ jacFormConst H hClosed * ‖u‖ * ‖w‖ := by
  have h := abs_mixedDiff_le_sqrt
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) (1 / 10))
    (isQuadForm_const_mul_norm_sq (jacFormConst_nonneg H hClosed))
    (secondDiffLe_negLogJac H hClosed) (mem_closedBall_zero_iff.mpr h0)
    (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2)
    (mem_closedBall_zero_iff.mpr h3)
  have h' : |mixedDiff (negLogJac H hClosed) b u w| ≤
      Real.sqrt (jacFormConst H hClosed * ‖u‖ ^ 2 * (jacFormConst H hClosed * ‖w‖ ^ 2)) := h
  have e : jacFormConst H hClosed * ‖u‖ ^ 2 * (jacFormConst H hClosed * ‖w‖ ^ 2) =
      (jacFormConst H hClosed * ‖u‖ * ‖w‖) ^ 2 := by ring
  have hnn : 0 ≤ jacFormConst H hClosed * ‖u‖ * ‖w‖ :=
    mul_nonneg (mul_nonneg (jacFormConst_nonneg H hClosed) (norm_nonneg _)) (norm_nonneg _)
  rw [e, Real.sqrt_sq hnn] at h'
  exact h'

/-- **The change of the negative logarithm of the Jacobian between two points of the ball** is
    at most half the constant times the norm of their sum times the norm of their difference:
    the function is even, so twice its change is a mixed difference over a parallelogram. -/
theorem abs_negLogJac_sub_le {p q : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hp : ‖p‖ ≤ 1 / 10) (hq : ‖q‖ ≤ 1 / 10) :
    |negLogJac H hClosed p - negLogJac H hClosed q| ≤
      jacFormConst H hClosed / 2 * ‖p + q‖ * ‖p - q‖ := by
  have e1 : -p + (p + q) = q := by abel
  have e2 : -p + (p - q) = -q := by abel
  have e3 : -p + (p + q) + (p - q) = p := by abel
  have h := abs_mixedDiff_negLogJac_le H hClosed (b := -p) (u := p + q) (w := p - q)
    (by rw [norm_neg]; exact hp) (by rw [e1]; exact hq)
    (by rw [e2, norm_neg]; exact hq) (by rw [e3]; exact hp)
  unfold mixedDiff at h
  rw [e3, e1, e2, negLogJac_neg, negLogJac_neg] at h
  have e : negLogJac H hClosed p - negLogJac H hClosed q - negLogJac H hClosed q +
      negLogJac H hClosed p = 2 * (negLogJac H hClosed p - negLogJac H hClosed q) := by ring
  rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h
  have e4 : jacFormConst H hClosed / 2 * ‖p + q‖ * ‖p - q‖ =
      jacFormConst H hClosed * ‖p + q‖ * ‖p - q‖ / 2 := by ring
  rw [e4]
  linarith

/-! ## Section 4. The dilation defect of the term of the Jacobian in a frame -/

/-- The dilation defect of the term of the Jacobian of one link in the frame with the centre
    `c`: the term has no dial, so the defect is the change of the term along the ray. -/
def jacDefect (c : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) : ℝ :=
  negLogJac H hClosed (c + μ • x) - negLogJac H hClosed (c + x)

/-- **THE DILATION DEFECT OF THE TERM OF THE JACOBIAN IS OF THE FIRST ORDER IN `μ - 1`.** For
    `1 ≤ μ` and the two points `c + μ x`, `c + x` in the ball of a radius `ρ ≤ 1 / 10`:
    `|jacDefect c μ x| ≤ (μ - 1) (jacFormConst ρ |x|)`. -/
theorem abs_jacDefect_le {c x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))} {μ ρ : ℝ}
    (hμ : 1 ≤ μ) (hρ : ρ ≤ 1 / 10) (h1 : ‖c + μ • x‖ ≤ ρ) (h2 : ‖c + x‖ ≤ ρ) :
    |jacDefect H hClosed c μ x| ≤ (μ - 1) * (jacFormConst H hClosed * ρ * ‖x‖) := by
  have h := abs_negLogJac_sub_le H hClosed (h1.trans hρ) (h2.trans hρ)
  have e : c + μ • x - (c + x) = (μ - 1) • x := by module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ)] at h
  have hs : ‖c + μ • x + (c + x)‖ ≤ 2 * ρ := (norm_add_le _ _).trans (by linarith)
  have hC := jacFormConst_nonneg H hClosed
  have hx := norm_nonneg x
  have hμ0 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
  unfold jacDefect
  calc |negLogJac H hClosed (c + μ • x) - negLogJac H hClosed (c + x)|
      ≤ jacFormConst H hClosed / 2 * ‖c + μ • x + (c + x)‖ * ((μ - 1) * ‖x‖) := h
    _ ≤ jacFormConst H hClosed / 2 * (2 * ρ) * ((μ - 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by linarith))
          (mul_nonneg hμ0 hx)
    _ = (μ - 1) * (jacFormConst H hClosed * ρ * ‖x‖) := by ring

/-- **THE CHANGE OF THE DILATION DEFECT OF THE TERM OF THE JACOBIAN UNDER A STEP OF THE CHART
    POINT** is of the first order in `μ - 1` and in the step. For `1 ≤ μ` and the five points
    `c + x`, `c + μ x`, `c + x + v`, `c + μ x + v`, `c + μ (x + v)` in the ball of a radius
    `ρ ≤ 1 / 10`: `|jacDefect c μ (x + v) - jacDefect c μ x| ≤
    (μ - 1) (jacFormConst (|x| + ρ) |v|)`. -/
theorem abs_jacDefect_sub_le {c x v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    {μ ρ : ℝ} (hμ : 1 ≤ μ) (hρ : ρ ≤ 1 / 10) (h1 : ‖c + x‖ ≤ ρ) (h2 : ‖c + μ • x‖ ≤ ρ)
    (h3 : ‖c + x + v‖ ≤ ρ) (h4 : ‖c + μ • x + v‖ ≤ ρ) (h5 : ‖c + μ • (x + v)‖ ≤ ρ) :
    |jacDefect H hClosed c μ (x + v) - jacDefect H hClosed c μ x| ≤
      (μ - 1) * (jacFormConst H hClosed * (‖x‖ + ρ) * ‖v‖) := by
  have eb1 : c + x + (μ - 1) • x = c + μ • x := by module
  have eb2 : c + x + (μ - 1) • x + v = c + μ • x + v := by rw [eb1]
  have hM := abs_mixedDiff_negLogJac_le H hClosed (b := c + x) (u := (μ - 1) • x) (w := v)
    (h1.trans hρ) (by rw [eb1]; exact h2.trans hρ) (h3.trans hρ)
    (by rw [eb2]; exact h4.trans hρ)
  unfold mixedDiff at hM
  rw [eb2, eb1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ)] at hM
  have hL := abs_negLogJac_sub_le H hClosed (h5.trans hρ) (h4.trans hρ)
  have e : c + μ • (x + v) - (c + μ • x + v) = (μ - 1) • v := by module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ)] at hL
  have hs : ‖c + μ • (x + v) + (c + μ • x + v)‖ ≤ 2 * ρ :=
    (norm_add_le _ _).trans (by linarith)
  have hC := jacFormConst_nonneg H hClosed
  have hv := norm_nonneg v
  have hμ0 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
  have hL' : |negLogJac H hClosed (c + μ • (x + v)) - negLogJac H hClosed (c + μ • x + v)| ≤
      jacFormConst H hClosed / 2 * (2 * ρ) * ((μ - 1) * ‖v‖) :=
    hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by linarith))
      (mul_nonneg hμ0 hv))
  have ea : c + (x + v) = c + x + v := (add_assoc c x v).symm
  unfold jacDefect
  rw [ea]
  have esplit : negLogJac H hClosed (c + μ • (x + v)) - negLogJac H hClosed (c + x + v) -
      (negLogJac H hClosed (c + μ • x) - negLogJac H hClosed (c + x)) =
      (negLogJac H hClosed (c + μ • (x + v)) - negLogJac H hClosed (c + μ • x + v)) +
        (negLogJac H hClosed (c + μ • x + v) - negLogJac H hClosed (c + μ • x) -
          negLogJac H hClosed (c + x + v) + negLogJac H hClosed (c + x)) := by ring
  rw [esplit]
  calc |(negLogJac H hClosed (c + μ • (x + v)) - negLogJac H hClosed (c + μ • x + v)) +
        (negLogJac H hClosed (c + μ • x + v) - negLogJac H hClosed (c + μ • x) -
          negLogJac H hClosed (c + x + v) + negLogJac H hClosed (c + x))|
      ≤ |negLogJac H hClosed (c + μ • (x + v)) - negLogJac H hClosed (c + μ • x + v)| +
        |negLogJac H hClosed (c + μ • x + v) - negLogJac H hClosed (c + μ • x) -
          negLogJac H hClosed (c + x + v) + negLogJac H hClosed (c + x)| := abs_add_le _ _
    _ ≤ jacFormConst H hClosed / 2 * (2 * ρ) * ((μ - 1) * ‖v‖) +
        jacFormConst H hClosed * ((μ - 1) * ‖x‖) * ‖v‖ := add_le_add hL' hM
    _ = (μ - 1) * (jacFormConst H hClosed * (‖x‖ + ρ) * ‖v‖) := by ring

end

end Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
