/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D

/-!
# The second difference of a box mean from covariances with the changes and their squares

Namespace `Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D`.

## What it binds

The box mean `boxProbExpect` with its monotonicity (root 865), the covariance `boxCov` and the
bracket `boxBracket` of root 1990, and the second difference of a box mean at the scale `t` of
root 1991.

## What it proves

* `mem_boxSet_of_forall`: a vector with every coordinate in `[lo, hi]` is in the box.
* `abs_boxProbExpect_le_of_abs_le`: the box mean of a continuous function bounded by `B` on
  the box is bounded by `B`.
* `boxCov_comm`: the covariance is symmetric in its two functions.
* `boxBracket_eq_cov_sq`: THE BRACKET IN TWO COVARIANCES. The bracket of `φ` in `V` is the
  covariance of `φ` with `V²` minus twice the mean of `V` times the covariance of `φ` with `V`.
* `abs_boxBracket_le_of_cov`: with `|V| ≤ b` on the box, `|boxCov φ V| ≤ c₁` and
  `|boxCov φ V²| ≤ c₃`, the bracket is at most `c₃ + 2 b c₁`.
* `boxProbExpect_second_difference_of_cov_le`: THE SECOND DIFFERENCE FROM FIVE COVARIANCES. For
  continuous `Q`, `φ`, `U₊`, `U₋`, `U₂` with `|φ| ≤ a`, `|U₊|, |U₋| ≤ b` on the box,
  `U₊ + U₋ = t U₂`, `0 ≤ t`, `2 ≤ R` and `R t b ≤ 1/4`: if the covariances of `φ` with `U₂`
  are at most `c₂`, with `U₊` and `U₋` at most `c₁`, and with `U₊²` and `U₋²` at most `c₃`,
  the sum of the box means of `φ` under `Q - t U₊` and `Q - t U₋` minus twice its box mean under
  `Q` is at most `t² (c₂ + c₃ + 2 b c₁) + 12 a / R ^ 3`.

## How it is used

On the chart of a clean ball round a coarse link, the change of the link by `exp (± t X)`
changes the chart potential by `t` times two functions of the core, and a local term far from
the link is a function of the outer shells. Root 1195 bounds the covariance of a function of
the core with a function of the outer shells by the product of their Lipschitz constants times
a number that falls geometrically in the number of the shells between them. With this module
the second difference of the mean of the local term in the coarse link is `t²` times such a
number, up to the order `t³`.

## Its strength

Every dimension and every box; continuous functions with the bounds asked on the box.
-/

namespace Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D

set_option autoImplicit false

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-- A vector with every coordinate in `[lo, hi]` is in the box. -/
theorem mem_boxSet_of_forall {x : Fin D → ℝ} (hx : ∀ i, x i ∈ Set.Icc lo hi) :
    x ∈ boxSet D lo hi := by
  rw [boxSet_eq_boxSetOn]
  exact Set.mem_univ_pi.mpr hx

/-- The box mean of a function bounded by `B` on the box is bounded by `B`. -/
theorem abs_boxProbExpect_le_of_abs_le (h : lo < hi) {Q g : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hg : Continuous g) {B : ℝ}
    (hB : ∀ x ∈ boxSet D lo hi, |g x| ≤ B) : |boxProbExpect D lo hi Q g| ≤ B := by
  have hup := boxProbExpect_mono h hQ hg (continuous_const : Continuous fun _ : Fin D → ℝ ↦ B)
    (fun x hx ↦ (abs_le.mp (hB x (mem_boxSet_of_forall hx))).2)
  have hlow := boxProbExpect_mono h hQ (continuous_const : Continuous fun _ : Fin D → ℝ ↦ -B)
    hg (fun x hx ↦ (abs_le.mp (hB x (mem_boxSet_of_forall hx))).1)
  rw [boxProbExpect_const h hQ B] at hup
  rw [boxProbExpect_const h hQ (-B)] at hlow
  exact abs_le.mpr ⟨hlow, hup⟩

/-- The covariance is symmetric. -/
theorem boxCov_comm (Q φ V : (Fin D → ℝ) → ℝ) :
    boxCov D lo hi Q φ V = boxCov D lo hi Q V φ := by
  have e : (fun x : Fin D → ℝ ↦ φ x * V x) = fun x ↦ V x * φ x := by
    funext x
    ring
  unfold boxCov
  rw [e]
  ring

/-- **The bracket in two covariances.** -/
theorem boxBracket_eq_cov_sq (Q φ V : (Fin D → ℝ) → ℝ) :
    boxBracket D lo hi Q φ V =
      boxCov D lo hi Q φ (fun x ↦ V x * V x) -
        2 * boxProbExpect D lo hi Q V * boxCov D lo hi Q φ V := by
  have e : (fun x : Fin D → ℝ ↦ φ x * (V x * V x)) = fun x ↦ φ x * V x * V x := by
    funext x
    ring
  unfold boxBracket boxCov
  beta_reduce
  rw [e]
  ring

/-- The bracket from the covariances with `V` and with `V²`. -/
theorem abs_boxBracket_le_of_cov (h : lo < hi) {Q φ V : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) {b c₁ c₃ : ℝ}
    (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b)
    (h₁ : |boxCov D lo hi Q φ V| ≤ c₁)
    (h₃ : |boxCov D lo hi Q φ (fun x ↦ V x * V x)| ≤ c₃) :
    |boxBracket D lo hi Q φ V| ≤ c₃ + 2 * b * c₁ := by
  have hE := abs_boxProbExpect_le_of_abs_le h hQ hV hb
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hE
  have hprod : |2 * boxProbExpect D lo hi Q V * boxCov D lo hi Q φ V| ≤ 2 * b * c₁ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) h₁ (abs_nonneg _)
      (mul_nonneg (by norm_num) hb0)
  rw [boxBracket_eq_cov_sq, abs_le]
  rw [abs_le] at h₃ hprod
  constructor <;> linarith [h₃.1, h₃.2, hprod.1, hprod.2]

/-- **The second difference of a box mean from five covariances.** -/
theorem boxProbExpect_second_difference_of_cov_le (h : lo < hi)
    {Q φ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a b R t c₁ c₂ c₃ : ℝ}
    (ht : 0 ≤ t) (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hR : 2 ≤ R) (hRb : R * (t * b) ≤ 1 / 4)
    (h₂ : |boxCov D lo hi Q φ U₂| ≤ c₂)
    (hp₁ : |boxCov D lo hi Q φ Up| ≤ c₁) (hm₁ : |boxCov D lo hi Q φ Um| ≤ c₁)
    (hp₃ : |boxCov D lo hi Q φ (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov D lo hi Q φ (fun x ↦ Um x * Um x)| ≤ c₃) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) φ +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) φ - 2 * boxProbExpect D lo hi Q φ| ≤
      t ^ 2 * (c₂ + c₃ + 2 * b * c₁) + 12 * a / R ^ 3 := by
  have hsd := boxProbExpect_second_difference_scaled_le h hQ hφ hUp hUm hU₂ ht ha hbp hbm hsum
    hR hRb
  have hbrp := abs_boxBracket_le_of_cov h hQ hUp hbp hp₁ hp₃
  have hbrm := abs_boxBracket_le_of_cov h hQ hUm hbm hm₁ hm₃
  set S := boxCov D lo hi Q φ U₂ +
    (boxBracket D lo hi Q φ Up + boxBracket D lo hi Q φ Um) / 2 with hS
  have hSle : |S| ≤ c₂ + c₃ + 2 * b * c₁ := by
    rw [abs_le] at h₂ hbrp hbrm ⊢
    constructor <;> linarith [h₂.1, h₂.2, hbrp.1, hbrp.2, hbrm.1, hbrm.2]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have htS : |t ^ 2 * S| ≤ t ^ 2 * (c₂ + c₃ + 2 * b * c₁) := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hSle ht2
  rw [abs_le] at hsd htS ⊢
  constructor <;> linarith [hsd.1, hsd.2, htS.1, htS.2]

end

end Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
