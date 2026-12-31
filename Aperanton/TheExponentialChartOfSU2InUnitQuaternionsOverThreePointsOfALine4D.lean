/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
import Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
import Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
/-!
# The exponential chart of SU(2) in unit quaternions, over three points of a line

Namespace `Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D`.

## What it binds

`chartE x` is the element of SU(2) with the coordinates `x` in the exponential chart round the
unit, read on the ball of the radius `1 / 10`. `quat` turns an element of SU(2) into a unit
quaternion, `mat` into its matrix, `frobNorm` is the Frobenius norm. `Mid g e` says of three
elements that the outer two are within `e` of the middle one and the second difference is at most
`e ^ 2`, `ends g` is the distance of the outer two. `negLogJac` is minus the logarithm of the
density of Haar measure in the chart.

## What it proves

1. `two_mul_dist_sq`, `two_mul_second_sq`: the squares of a distance and of a second difference of
   unit quaternions are half of those of the matrices in the Frobenius norm.
2. `dist_chartE_le`, `sq_dist_chartE_ge`, `dist_chartE_mul_le`: two points of the chart are at most
   `3 / 2 * ‖x - y‖` apart, and the square of their distance is at least `‖x - y‖ ^ 2 / 8`.
3. `mid_chartE`: THREE POINTS OF THE CHART ON A LINE, `x + v`, `x` and `x - v`, are a triple with
   the number `3 / 2 * ‖v‖`.
4. `sq_ends_chartE_ge`: the square of the distance of the outer two is at least `‖v‖ ^ 2 / 2`.
5. `abs_second_negLogJac_le`: the second difference of the density of Haar measure is at most a
   constant of the group times `‖v‖ ^ 2`.

## The proof

The deficit of the trace is half the square of the Frobenius distance, and the law of the
parallelogram carries this from distances to second differences. The second difference of the
matrix exponential is at most `2 exp ‖x‖ ‖v‖ ^ 2`.

## The row

The estimates of a block step are stated for triples of group elements. The second derivative of a
potential is read along lines of the chart, and this module turns such a line into a triple.

## The constants at the values the hypotheses force

`3 / 2`, `1 / 8`, `1 / 2`, on the ball of the radius `1 / 10`. AGAINST THE QUANTITY THEY STAND
BESIDE: near the unit the distance of two points is that of their coordinates divided by the root of
two; no power of a side or of a coupling enters.

## The controls

`v = 0`: all sides are zero. The forged claim asks the distance of two points with the factor
`1 / 4`: near the unit it is the distance of the coordinates divided by the root of two.

## The field it works towards

The gap and the fall of the Hessian of the potential of one block step in the charts, which the
exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of the
end theorem of SU(2) (root 2935).

## The names it supplies

`mat`; `mat_mul`; `two_mul_dist_sq`; `frobNorm_add_sq_add`; `two_mul_second_sq`; `Tangent2`;
`chartE`; `chartE_zero`; `dir3`; `add_dir3_zero`; `add_dir3_one`; `add_dir3_two`; `dist_chartE_le`;
`sq_dist_chartE_ge`; `dist_chartE_mul_le`; `mat_chartE_add`; `mat_chartE_sub`; `exp_tenth_le`;
`second_chartE_le`; `mid_chartE`; `sq_ends_chartE_ge`; `abs_second_negLogJac_le`.

## The domain of the statements

SU(2) with its exponential chart; points and lines inside the ball of the radius `1 / 10`.
-/

set_option autoImplicit false

namespace Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D



noncomputable section

open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg frobNorm_unitary_mul_right
  frobInner_self_eq_frobNorm_sq frobInner_add_left frobInner_add_right frobInner_sub_left
  frobInner_sub_right frobInner_symm unitaryDefect unitaryDefect_eq_half_frobNorm_sub_sq)
open Aperanton.LieExpHaarJacobian4D (lieDimSubgroup expEucl expEucl_zero chartToLie
  frobNorm_chartToLie expEucl_biLipschitz_tenth)
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
  (frobNorm_exp_second_diff_le_sq)
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (negLogJac jacFormConst abs_negLogJac_second_difference_le)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (norm_quat_sub_sq)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. Unit quaternions and matrices -/

section Matrices

/-- The matrix of an element of SU(2). -/
def mat (g : SU2Group) : Matrix (Fin 2) (Fin 2) ℂ := (g.1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem mat_mul (g h : SU2Group) : mat (g * h) = mat g * mat h := rfl

/-- **THE SQUARE OF THE DISTANCE OF TWO UNIT QUATERNIONS** is half that of the two matrices in the
Frobenius norm. -/
theorem two_mul_dist_sq (g h : SU2Group) :
    2 * ‖quat g - quat h‖ ^ 2 = frobNorm (mat g - mat h) ^ 2 := by
  have h1 : (2 : ℝ) - χ (g * h⁻¹) = 1 / 2 * frobNorm (1 - mat (g * h⁻¹)) ^ 2 := by
    have h2 := unitaryDefect_eq_half_frobNorm_sub_sq (g * h⁻¹).1
    unfold unitaryDefect at h2
    push_cast at h2
    exact h2
  have h3 : mat h - mat g = (1 - mat (g * h⁻¹)) * mat h := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← mat_mul, inv_mul_cancel_right]
  have h4 : frobNorm (mat h - mat g) = frobNorm (1 - mat (g * h⁻¹)) := by
    rw [h3]
    exact frobNorm_unitary_mul_right _ h.1
  have h5 : frobNorm (mat g - mat h) ^ 2 = frobNorm (mat h - mat g) ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq, frobInner_sub_left,
      frobInner_sub_right, frobInner_sub_right, frobInner_sub_left, frobInner_sub_right,
      frobInner_sub_right]
    ring
  rw [h5, h4, norm_quat_sub_sq]
  linarith only [h1]

theorem frobNorm_add_sq_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ^ 2 + frobNorm (A - B) ^ 2 = 2 * frobNorm A ^ 2 + 2 * frobNorm B ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
    ← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq, frobInner_add_left,
    frobInner_add_right, frobInner_add_right, frobInner_sub_left, frobInner_sub_right,
    frobInner_sub_right, frobInner_symm B A]
  ring

/-- The same for the second difference of three elements. -/
theorem two_mul_second_sq (g h k : SU2Group) :
    2 * ‖quat g + quat h - (quat k + quat k)‖ ^ 2 =
      frobNorm (mat g + mat h - (mat k + mat k)) ^ 2 := by
  have h1 := parallelogram_law_with_norm ℝ (quat g - quat k) (quat h - quat k)
  have h2 := frobNorm_add_sq_add (mat g - mat k) (mat h - mat k)
  have e1 : quat g - quat k + (quat h - quat k) = quat g + quat h - (quat k + quat k) := by abel
  have e2 : mat g - mat k + (mat h - mat k) = mat g + mat h - (mat k + mat k) := by abel
  rw [e1, sub_sub_sub_cancel_right] at h1
  rw [e2, sub_sub_sub_cancel_right, ← two_mul_dist_sq, ← two_mul_dist_sq, ← two_mul_dist_sq] at h2
  linarith only [h1, h2]

end Matrices

/-! ## 2. Three points of the exponential chart -/

section Chart

/-- The coordinates of the exponential chart of SU(2). -/
abbrev Tangent2 : Type := EuclideanSpace ℝ (Fin (lieDimSubgroup su2Subgroup isClosed_su2Subgroup))

/-- The exponential chart of SU(2) round the unit. -/
def chartE (x : Tangent2) : SU2Group := expEucl su2Subgroup isClosed_su2Subgroup x

theorem chartE_zero : chartE 0 = 1 := expEucl_zero su2Subgroup isClosed_su2Subgroup

/-- The three places of a second difference: one, zero and minus one. -/
def dir3 : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -1

theorem add_dir3_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) :
    x + dir3 0 • v = x + v := by
  change x + (1 : ℝ) • v = x + v
  rw [one_smul]

theorem add_dir3_one {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) :
    x + dir3 1 • v = x := by
  change x + (0 : ℝ) • v = x
  rw [zero_smul, add_zero]

theorem add_dir3_two {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) :
    x + dir3 2 • v = x - v := by
  change x + (-1 : ℝ) • v = x - v
  rw [neg_smul, one_smul, sub_eq_add_neg]

variable {x y v : Tangent2}

/-- Two points of the chart are at most `3 / 2` of their distance apart as unit quaternions. -/
theorem dist_chartE_le (hx : ‖x‖ ≤ 1 / 10) (hy : ‖y‖ ≤ 1 / 10) :
    ‖quat (chartE x) - quat (chartE y)‖ ≤ 3 / 2 * ‖x - y‖ := by
  have h1 := two_mul_dist_sq (chartE x) (chartE y)
  have h2 : frobNorm (mat (chartE x) - mat (chartE y)) ≤ 3 / 2 * ‖x - y‖ :=
    (expEucl_biLipschitz_tenth su2Subgroup isClosed_su2Subgroup hx hy).2
  have h3 := pow_le_pow_left₀ (frobNorm_nonneg _) h2 2
  rw [← h1] at h3
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [h3, sq_nonneg ‖quat (chartE x) - quat (chartE y)‖]

/-- Two points of the chart as unit quaternions, from below. -/
theorem sq_dist_chartE_ge (hx : ‖x‖ ≤ 1 / 10) (hy : ‖y‖ ≤ 1 / 10) :
    ‖x - y‖ ^ 2 / 8 ≤ ‖quat (chartE x) - quat (chartE y)‖ ^ 2 := by
  have h1 := two_mul_dist_sq (chartE x) (chartE y)
  have h2 : (1 / 2 : ℝ) * ‖x - y‖ ≤ frobNorm (mat (chartE x) - mat (chartE y)) :=
    (expEucl_biLipschitz_tenth su2Subgroup isClosed_su2Subgroup hx hy).1
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [← h1] at h3
  linarith only [h3]

/-- A point of the chart moves every element by at most `3 / 2` of its norm. -/
theorem dist_chartE_mul_le (hx : ‖x‖ ≤ 1 / 10) (p : SU2Group) :
    ‖quat (chartE x * p) - quat p‖ ≤ 3 / 2 * ‖x‖ := by
  have h0 : ‖(0 : Tangent2)‖ ≤ 1 / 10 := by
    rw [norm_zero]
    norm_num
  have h1 := dist_chartE_le hx h0
  rw [sub_zero, chartE_zero, quat_one] at h1
  have h2 : quat (chartE x * p) - quat p = (quat (chartE x) - 1) * quat p := by
    rw [quat_mul, sub_mul, one_mul]
  rw [h2, norm_mul, norm_quat, mul_one]
  exact h1

theorem mat_chartE_add (x v : Tangent2) : mat (chartE (x + v)) =
    NormedSpace.exp ((chartToLie su2Subgroup isClosed_su2Subgroup x).1 +
      (chartToLie su2Subgroup isClosed_su2Subgroup v).1) := by
  have e : (chartToLie su2Subgroup isClosed_su2Subgroup (x + v)).1 =
      (chartToLie su2Subgroup isClosed_su2Subgroup x).1 +
        (chartToLie su2Subgroup isClosed_su2Subgroup v).1 := by
    rw [map_add]
    rfl
  change NormedSpace.exp (chartToLie su2Subgroup isClosed_su2Subgroup (x + v)).1 = _
  rw [e]

theorem mat_chartE_sub (x v : Tangent2) : mat (chartE (x - v)) =
    NormedSpace.exp ((chartToLie su2Subgroup isClosed_su2Subgroup x).1 -
      (chartToLie su2Subgroup isClosed_su2Subgroup v).1) := by
  have e : (chartToLie su2Subgroup isClosed_su2Subgroup (x - v)).1 =
      (chartToLie su2Subgroup isClosed_su2Subgroup x).1 -
        (chartToLie su2Subgroup isClosed_su2Subgroup v).1 := by
    rw [map_sub]
    rfl
  change NormedSpace.exp (chartToLie su2Subgroup isClosed_su2Subgroup (x - v)).1 = _
  rw [e]

theorem exp_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have h1 := Real.add_one_le_exp (-(1 / 10) : ℝ)
  have h2 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 10)).le
  rw [h2] at h3
  linarith only [h3]

/-- The second difference of three points of the chart. -/
theorem second_chartE_le (h0 : ‖x‖ ≤ 1 / 10) (hv : ‖v‖ ≤ 1) :
    ‖quat (chartE (x + v)) + quat (chartE (x - v)) - (quat (chartE x) + quat (chartE x))‖ ≤
      (3 / 2 * ‖v‖) ^ 2 := by
  have h1 := two_mul_second_sq (chartE (x + v)) (chartE (x - v)) (chartE x)
  have h2 := frobNorm_exp_second_diff_le_sq (chartToLie su2Subgroup isClosed_su2Subgroup x).1
    (chartToLie su2Subgroup isClosed_su2Subgroup v).1 (by
      rw [frobNorm_chartToLie]
      exact hv)
  rw [frobNorm_chartToLie, frobNorm_chartToLie] at h2
  have h3 : frobNorm (mat (chartE (x + v)) + mat (chartE (x - v)) -
      (mat (chartE x) + mat (chartE x))) ≤ 2 * Real.exp ‖x‖ * ‖v‖ ^ 2 := by
    rw [mat_chartE_add, mat_chartE_sub]
    exact h2
  have h4 : Real.exp ‖x‖ ≤ 10 / 9 := (Real.exp_le_exp.mpr h0).trans exp_tenth_le
  have h5 : 2 * Real.exp ‖x‖ * ‖v‖ ^ 2 ≤ 20 / 9 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [h4]) (sq_nonneg _)
  have h6 := pow_le_pow_left₀ (frobNorm_nonneg _) (h3.trans h5) 2
  rw [← h1] at h6
  refine le_of_sq_le_sq ?_ (by positivity)
  have h7 : 0 ≤ ‖v‖ ^ 4 := by positivity
  linarith only [h6, h7]

/-- **THREE POINTS OF THE EXPONENTIAL CHART ON A LINE ARE A TRIPLE** with the number `3 / 2` times
the step. -/
theorem mid_chartE (h0 : ‖x‖ ≤ 1 / 10) (hp : ‖x + v‖ ≤ 1 / 10) (hm : ‖x - v‖ ≤ 1 / 10) :
    Mid (fun s ↦ chartE (x + dir3 s • v)) (3 / 2 * ‖v‖) := by
  have hv : ‖v‖ ≤ 1 := by
    have h1 := norm_sub_le (x + v) x
    rw [add_sub_cancel_left] at h1
    linarith only [h1, h0, hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_dir3_zero, add_dir3_one]
    have h1 := dist_chartE_le hp h0
    rwa [add_sub_cancel_left] at h1
  · rw [add_dir3_two, add_dir3_one]
    have h1 := dist_chartE_le hm h0
    have e : x - v - x = -v := by abel
    rwa [e, norm_neg] at h1
  · rw [add_dir3_zero, add_dir3_one, add_dir3_two]
    exact second_chartE_le h0 hv

/-- **THE ENDS OF SUCH A TRIPLE ARE APART** by at least a fixed part of the step. -/
theorem sq_ends_chartE_ge (hp : ‖x + v‖ ≤ 1 / 10) (hm : ‖x - v‖ ≤ 1 / 10) :
    ‖v‖ ^ 2 / 2 ≤ ends (fun s ↦ chartE (x + dir3 s • v)) ^ 2 := by
  have h1 := sq_dist_chartE_ge hp hm
  have e : x + v - (x - v) = (2 : ℝ) • v := by
    rw [two_smul]
    abel
  rw [e, norm_smul, Real.norm_of_nonneg zero_le_two] at h1
  change _ ≤ ‖quat (chartE (x + dir3 0 • v)) - quat (chartE (x + dir3 2 • v))‖ ^ 2
  rw [add_dir3_zero, add_dir3_two]
  linarith only [h1]

/-- The density of Haar measure in the chart: the second difference of minus its logarithm is at
most a constant of the group times the square of the step, with both signs. -/
theorem abs_second_negLogJac_le (hp : ‖x + v‖ ≤ 1 / 10) (hm : ‖x - v‖ ≤ 1 / 10) :
    |second fun s ↦ negLogJac su2Subgroup isClosed_su2Subgroup (x + dir3 s • v)| ≤
      jacFormConst su2Subgroup isClosed_su2Subgroup * ‖v‖ ^ 2 := by
  have h1 := abs_negLogJac_second_difference_le su2Subgroup isClosed_su2Subgroup hp hm
  have e : (second fun s ↦ negLogJac su2Subgroup isClosed_su2Subgroup (x + dir3 s • v)) =
      negLogJac su2Subgroup isClosed_su2Subgroup (x + v) +
        negLogJac su2Subgroup isClosed_su2Subgroup (x - v) -
          2 * negLogJac su2Subgroup isClosed_su2Subgroup x := by
    simp only [second]
    rw [add_dir3_zero, add_dir3_one, add_dir3_two]
    ring
  rw [e]
  exact h1

end Chart

end

end Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
