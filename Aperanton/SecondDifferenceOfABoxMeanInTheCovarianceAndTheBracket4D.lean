/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D

/-!
# The second difference of a box mean in the covariance and the bracket

Namespace `Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D`.

## What it binds

The box mean `boxProbExpect` with its additivity and homogeneity (root 865), the covariance
`boxCov` and the bracket `boxBracket` of the module before, the coefficients `boxCoeff` and the
expansion `boxProbExpect_sub_coeffs_le` of root 1977.

## What it proves

* `boxCov_add_right`, `boxCov_const_mul_right`: the covariance is additive and homogeneous of
  the degree `1` in its second function.
* `boxBracket_const_mul_right`: the bracket is homogeneous of the degree `2` in its second
  function.
* `boxProbExpect_second_difference_le`: THE SECOND DIFFERENCE. For continuous `Q`, `φ`, `W₊`,
  `W₋` with `|φ| ≤ a`, `|W₊| ≤ b`, `|W₋| ≤ b` on the box, `2 ≤ R` and `R b ≤ 1/4`:
  the sum of the box means of `φ` under `Q - W₊` and under `Q - W₋` minus twice the box mean
  under `Q` is, up to `12 a / R ^ 3`,
  `boxCov Q φ W₊ + boxCov Q φ W₋ + (boxBracket Q φ W₊ + boxBracket Q φ W₋) / 2`.
* `boxProbExpect_second_difference_scaled_le`: THE SAME AT THE SCALE `t`. If `W₊ = t U₊`,
  `W₋ = t U₋` and `U₊ + U₋ = t U₂` (the two changes cancel at the first order), with
  `|U₊|, |U₋| ≤ b` on the box, `0 ≤ t`, `2 ≤ R` and `R (t b) ≤ 1/4`: the second difference
  is, up to `12 a / R ^ 3`,
  `t² (boxCov Q φ U₂ + (boxBracket Q φ U₊ + boxBracket Q φ U₋) / 2)`.

## How it is used

A change of a coarse link by `exp (± t X)` changes the outer potential of the chart of a ring
group round a pickup by two terms `W₊`, `W₋` of the outermost shell, of the size `t`, whose
sum is of the size `t²`. The second difference of the pinned block in the coarse link is then
`t²` times a covariance and two brackets of terms of the outermost shell, which root 1988 and
the module before bound with the rate of the shells, plus a remainder of the order `t³`: the
second variation of the pinned block in a coarse link at the distance of `n` shells falls
geometrically in `n`.

## Its strength

Every dimension and every box; continuous functions with the bounds asked on the box.
-/

namespace Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D

set_option autoImplicit false

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-- The covariance is additive in its second function. -/
theorem boxCov_add_right {Q φ V₁ V₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hφ : Continuous φ) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂) :
    boxCov D lo hi Q φ (fun x ↦ V₁ x + V₂ x) =
      boxCov D lo hi Q φ V₁ + boxCov D lo hi Q φ V₂ := by
  have e : (fun x : Fin D → ℝ ↦ φ x * (V₁ x + V₂ x)) =
      fun x ↦ φ x * V₁ x + φ x * V₂ x := by
    funext x
    ring
  have h1 := boxProbExpect_add (D := D) (a := lo) (b := hi) (φ := fun x ↦ φ x * V₁ x)
    (ψ := fun x ↦ φ x * V₂ x) hQ (hφ.mul hV₁) (hφ.mul hV₂)
  have h2 := boxProbExpect_add (D := D) (a := lo) (b := hi) (φ := V₁) (ψ := V₂) hQ hV₁ hV₂
  unfold boxCov
  beta_reduce
  rw [e, h1, h2]
  ring

/-- The covariance is homogeneous of the degree `1` in its second function. -/
theorem boxCov_const_mul_right {Q φ V : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hφ : Continuous φ) (hV : Continuous V) (c : ℝ) :
    boxCov D lo hi Q φ (fun x ↦ c * V x) = c * boxCov D lo hi Q φ V := by
  have e : (fun x : Fin D → ℝ ↦ φ x * (c * V x)) = fun x ↦ c * (φ x * V x) := by
    funext x
    ring
  have h1 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := fun x ↦ φ x * V x) hQ
    (hφ.mul hV) c
  have h2 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := V) hQ hV c
  unfold boxCov
  beta_reduce
  rw [e, h1, h2]
  ring

/-- The bracket is homogeneous of the degree `2` in its second function. -/
theorem boxBracket_const_mul_right {Q φ V : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hφ : Continuous φ) (hV : Continuous V) (c : ℝ) :
    boxBracket D lo hi Q φ (fun x ↦ c * V x) = c ^ 2 * boxBracket D lo hi Q φ V := by
  have e1 : (fun x : Fin D → ℝ ↦ φ x * (c * V x) * (c * V x)) =
      fun x ↦ c ^ 2 * (φ x * V x * V x) := by
    funext x
    ring
  have e2 : (fun x : Fin D → ℝ ↦ φ x * (c * V x)) = fun x ↦ c * (φ x * V x) := by
    funext x
    ring
  have e3 : (fun x : Fin D → ℝ ↦ c * V x * (c * V x)) = fun x ↦ c ^ 2 * (V x * V x) := by
    funext x
    ring
  have h1 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi)
    (φ := fun x ↦ φ x * V x * V x) hQ ((hφ.mul hV).mul hV) (c ^ 2)
  have h2 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := fun x ↦ φ x * V x) hQ
    (hφ.mul hV) c
  have h3 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := V) hQ hV c
  have h4 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := fun x ↦ V x * V x) hQ
    (hV.mul hV) (c ^ 2)
  unfold boxBracket
  beta_reduce
  rw [e1, e2, e3, h1, h2, h3, h4]
  ring

/-- **The second difference of a box mean.** -/
theorem boxProbExpect_second_difference_le (h : lo < hi) {Q φ Wp Wm : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hφ : Continuous φ) (hWp : Continuous Wp) (hWm : Continuous Wm)
    {a b R : ℝ} (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hbp : ∀ x ∈ boxSet D lo hi, |Wp x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Wm x| ≤ b)
    (hR : 2 ≤ R) (hRb : R * b ≤ 1 / 4) :
    |boxProbExpect D lo hi (fun x ↦ Q x - Wp x) φ + boxProbExpect D lo hi (fun x ↦ Q x - Wm x) φ -
        2 * boxProbExpect D lo hi Q φ -
        (boxCov D lo hi Q φ Wp + boxCov D lo hi Q φ Wm +
          (boxBracket D lo hi Q φ Wp + boxBracket D lo hi Q φ Wm) / 2)| ≤ 12 * a / R ^ 3 := by
  have hp := boxProbExpect_sub_coeffs_le h hQ hWp hφ ha hbp hR hRb 3
  have hm := boxProbExpect_sub_coeffs_le h hQ hWm hφ ha hbm hR hRb 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hp hm
  rw [boxCoeff_zero h hQ hφ, boxCoeff_one_eq_boxCov h hQ hWp hφ ha hbp,
    boxCoeff_two_eq h hQ hWp hφ ha hbp] at hp
  rw [boxCoeff_zero h hQ hφ, boxCoeff_one_eq_boxCov h hQ hWm hφ ha hbm,
    boxCoeff_two_eq h hQ hWm hφ ha hbm] at hm
  have e : 12 * a / R ^ 3 = 6 * a / R ^ 3 + 6 * a / R ^ 3 := by ring
  rw [e]
  rw [abs_le] at hp hm ⊢
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]

/-- **The second difference at the scale `t`.** -/
theorem boxProbExpect_second_difference_scaled_le (h : lo < hi)
    {Q φ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂) {a b R t : ℝ}
    (ht : 0 ≤ t) (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hR : 2 ≤ R) (hRb : R * (t * b) ≤ 1 / 4) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) φ +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) φ - 2 * boxProbExpect D lo hi Q φ -
        t ^ 2 * (boxCov D lo hi Q φ U₂ +
          (boxBracket D lo hi Q φ Up + boxBracket D lo hi Q φ Um) / 2)| ≤ 12 * a / R ^ 3 := by
  have hWp : Continuous fun x ↦ t * Up x := continuous_const.mul hUp
  have hWm : Continuous fun x ↦ t * Um x := continuous_const.mul hUm
  have hbp' : ∀ x ∈ boxSet D lo hi, |t * Up x| ≤ t * b := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hbp x hx) ht
  have hbm' : ∀ x ∈ boxSet D lo hi, |t * Um x| ≤ t * b := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hbm x hx) ht
  have hmain := boxProbExpect_second_difference_le h hQ hφ hWp hWm ha hbp' hbm' hR hRb
  have c1 : boxCov D lo hi Q φ (fun x ↦ t * Up x) + boxCov D lo hi Q φ (fun x ↦ t * Um x) =
      t ^ 2 * boxCov D lo hi Q φ U₂ := by
    rw [boxCov_const_mul_right hQ hφ hUp t, boxCov_const_mul_right hQ hφ hUm t, ← mul_add,
      ← boxCov_add_right hQ hφ hUp hUm]
    have e : (fun x : Fin D → ℝ ↦ Up x + Um x) = fun x ↦ t * U₂ x := funext hsum
    rw [e, boxCov_const_mul_right hQ hφ hU₂ t]
    ring
  have c2 : boxBracket D lo hi Q φ (fun x ↦ t * Up x) +
      boxBracket D lo hi Q φ (fun x ↦ t * Um x) =
      t ^ 2 * (boxBracket D lo hi Q φ Up + boxBracket D lo hi Q φ Um) := by
    rw [boxBracket_const_mul_right hQ hφ hUp t, boxBracket_const_mul_right hQ hφ hUm t]
    ring
  have e : t ^ 2 * (boxCov D lo hi Q φ U₂ +
        (boxBracket D lo hi Q φ Up + boxBracket D lo hi Q φ Um) / 2) =
      boxCov D lo hi Q φ (fun x ↦ t * Up x) + boxCov D lo hi Q φ (fun x ↦ t * Um x) +
        (boxBracket D lo hi Q φ (fun x ↦ t * Up x) +
          boxBracket D lo hi Q φ (fun x ↦ t * Um x)) / 2 := by
    rw [c1, c2]
    ring
  rw [e]
  exact hmain

end

end Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
