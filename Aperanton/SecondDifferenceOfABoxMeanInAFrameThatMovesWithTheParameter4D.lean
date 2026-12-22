/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D

/-!
# The second difference of a box mean in a frame that moves with the parameter

Namespace `Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D`.

## What it binds

The second difference of a box mean under two changes of the potential from five covariances
(root 1995), the expansion of a box mean in a change of the potential with a remainder free of
the dimension (root 1977), and the linearity of the box mean in its function.

## What it proves

1. `boxProbExpect_second_difference_moving_le`: for a continuous potential `Q` on a box of any
   dimension, two changes `t Up`, `t Um` of the potential with `Up + Um = t U₂`, and a function
   that changes with the potential, `φ + t δp` and `φ + t δm` with `δp + δm = t φ₂`:
   `|E_(Q - t Up) [φ + t δp] + E_(Q - t Um) [φ + t δm] - 2 E_Q [φ]|` is at most
   `t ^ 2 (c₂ + c₃ + 2 b c₁ + m₂ + 2 c₄) + 12 a / R ^ 3 + 12 t a₁ / R ^ 2`, where `c₂`, `c₁`,
   `c₃` bound the covariances of `φ` with `U₂`, with the two changes and with their squares,
   `c₄` bounds the covariance of each change of the function with its change of the potential,
   `m₂` bounds the mean of `φ₂`, `a`, `a₁`, `b` bound `φ`, the changes of the function and the
   changes of the potential on the box, and `2 <= R`, `R t b <= 1 / 4`.
2. `boxProbExpect_second_difference_moving_cubic_le`: for `0 < t`, `0 < b`, `t b <= 1 / 8` the
   same second difference is at most
   `(c₂ + c₃ + 2 b c₁ + m₂ + 2 c₄) t ^ 2 + (768 a b ^ 3 + 192 a₁ b ^ 2) t ^ 3`: the form with a
   term of the third order that the subdivision of the step (root 2002) removes.

## The field it works towards

In the chart of a coarse field the change of the potential under a move of a coarse link has a
linear part of the size of the sharpness. In a chart that follows the minimiser of the fibre
energy the three potentials at the parameters `-t`, `0`, `t` differ by terms of the second order
in the chart coordinates, and a local term of the potential, read in that chart, changes with
the parameter. The statement is the second difference of the mean of such a term: the changes
of the function enter through one mean and two covariances. It works towards the dial share
errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the
rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension, every box `lo < hi`, continuous functions; no convexity and no size of the box
enters.
-/

namespace Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D

set_option autoImplicit false

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-- **The second difference of a box mean in a moving frame.** The function changes with the
    potential: its changes enter through the mean of their sum and through their covariances
    with the changes of the potential. -/
theorem boxProbExpect_second_difference_moving_le (h : lo < hi)
    {Q φ δp δm φ₂ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b R t c₁ c₂ c₃ c₄ m₂ : ℝ}
    (ht : 0 ≤ t) (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hap : ∀ x ∈ boxSet D lo hi, |δp x| ≤ a₁) (ham : ∀ x ∈ boxSet D lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (hR : 2 ≤ R) (hRb : R * (t * b) ≤ 1 / 4)
    (h₂ : |boxCov D lo hi Q φ U₂| ≤ c₂)
    (hp₁ : |boxCov D lo hi Q φ Up| ≤ c₁) (hm₁ : |boxCov D lo hi Q φ Um| ≤ c₁)
    (hp₃ : |boxCov D lo hi Q φ (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov D lo hi Q φ (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov D lo hi Q δp Up| ≤ c₄) (hm₄ : |boxCov D lo hi Q δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect D lo hi Q φ₂| ≤ m₂) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) (fun x ↦ φ x + t * δp x) +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) (fun x ↦ φ x + t * δm x) -
        2 * boxProbExpect D lo hi Q φ| ≤
      t ^ 2 * (c₂ + c₃ + 2 * b * c₁ + m₂ + 2 * c₄) + 12 * a / R ^ 3 +
        12 * t * a₁ / R ^ 2 := by
  have hWp : Continuous fun x ↦ t * Up x := continuous_const.mul hUp
  have hWm : Continuous fun x ↦ t * Um x := continuous_const.mul hUm
  have hQp : Continuous fun x ↦ Q x - t * Up x := hQ.sub hWp
  have hQm : Continuous fun x ↦ Q x - t * Um x := hQ.sub hWm
  have hbp' : ∀ x ∈ boxSet D lo hi, |t * Up x| ≤ t * b := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hbp x hx) ht
  have hbm' : ∀ x ∈ boxSet D lo hi, |t * Um x| ≤ t * b := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hbm x hx) ht
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  -- the function at the parameter `0` under the two changes of the potential
  have hfix := boxProbExpect_second_difference_of_cov_le h hQ hφ hUp hUm hU₂ ht ha hbp hbm
    hsum hR hRb h₂ hp₁ hm₁ hp₃ hm₃
  -- the split of the two moved functions
  have sp : boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) (fun x ↦ φ x + t * δp x) =
      boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) φ +
        t * boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) δp := by
    have h1 := boxProbExpect_add (D := D) (a := lo) (b := hi) (φ := φ)
      (ψ := fun x ↦ t * δp x) hQp hφ (continuous_const.mul hδp)
    have h2 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := δp) hQp hδp t
    rw [h1, h2]
  have sm : boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) (fun x ↦ φ x + t * δm x) =
      boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) φ +
        t * boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) δm := by
    have h1 := boxProbExpect_add (D := D) (a := lo) (b := hi) (φ := φ)
      (ψ := fun x ↦ t * δm x) hQm hφ (continuous_const.mul hδm)
    have h2 := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := δm) hQm hδm t
    rw [h1, h2]
  -- the means of the two changes of the function, to the first order
  have ep := boxProbExpect_sub_coeffs_le h hQ hWp hδp hap hbp' hR hRb 2
  have em := boxProbExpect_sub_coeffs_le h hQ hWm hδm ham hbm' hR hRb 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ep em
  rw [boxCoeff_zero h hQ hδp, boxCoeff_one_eq_boxCov h hQ hWp hδp hap hbp',
    boxCov_const_mul_right hQ hδp hUp t] at ep
  rw [boxCoeff_zero h hQ hδm, boxCoeff_one_eq_boxCov h hQ hWm hδm ham hbm',
    boxCov_const_mul_right hQ hδm hUm t] at em
  -- the mean of the sum of the two changes
  have hs : boxProbExpect D lo hi Q δp + boxProbExpect D lo hi Q δm =
      t * boxProbExpect D lo hi Q φ₂ := by
    have h1 := boxProbExpect_add (D := D) (a := lo) (b := hi) (φ := δp) (ψ := δm) hQ hδp hδm
    have e : (fun x : Fin D → ℝ ↦ δp x + δm x) = fun x ↦ t * φ₂ x := funext hδsum
    rw [← h1, e, boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := φ₂) hQ hφ₂ t]
  have hs' : t * (boxProbExpect D lo hi Q δp + boxProbExpect D lo hi Q δm) =
      t ^ 2 * boxProbExpect D lo hi Q φ₂ := by
    rw [hs]
    ring
  -- the products
  have q1 : |t * (boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) δp -
      (boxProbExpect D lo hi Q δp + t * boxCov D lo hi Q δp Up))| ≤
      t * (6 * a₁ / R ^ 2) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ep ht
  have q2 : |t * (boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) δm -
      (boxProbExpect D lo hi Q δm + t * boxCov D lo hi Q δm Um))| ≤
      t * (6 * a₁ / R ^ 2) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left em ht
  have q3 : |t ^ 2 * boxCov D lo hi Q δp Up| ≤ t ^ 2 * c₄ := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hp₄ ht2
  have q4 : |t ^ 2 * boxCov D lo hi Q δm Um| ≤ t ^ 2 * c₄ := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hm₄ ht2
  have q5 : |t ^ 2 * boxProbExpect D lo hi Q φ₂| ≤ t ^ 2 * m₂ := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hm₂ ht2
  have e12 : 12 * t * a₁ / R ^ 2 = t * (6 * a₁ / R ^ 2) + t * (6 * a₁ / R ^ 2) := by ring
  rw [sp, sm, e12]
  rw [abs_le] at hfix q1 q2 q3 q4 q5 ⊢
  constructor <;>
    linarith [hfix.1, hfix.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, hs']

/-- **The second difference in a moving frame with a term of the third order.** For
    `t b <= 1 / 8` the two remainders are of the third order in `t`. -/
theorem boxProbExpect_second_difference_moving_cubic_le (h : lo < hi)
    {Q φ δp δm φ₂ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b t c₁ c₂ c₃ c₄ m₂ : ℝ}
    (ht : 0 < t) (hb : 0 < b) (htb : t * b ≤ 1 / 8)
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hap : ∀ x ∈ boxSet D lo hi, |δp x| ≤ a₁) (ham : ∀ x ∈ boxSet D lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (h₂ : |boxCov D lo hi Q φ U₂| ≤ c₂)
    (hp₁ : |boxCov D lo hi Q φ Up| ≤ c₁) (hm₁ : |boxCov D lo hi Q φ Um| ≤ c₁)
    (hp₃ : |boxCov D lo hi Q φ (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov D lo hi Q φ (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov D lo hi Q δp Up| ≤ c₄) (hm₄ : |boxCov D lo hi Q δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect D lo hi Q φ₂| ≤ m₂) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) (fun x ↦ φ x + t * δp x) +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) (fun x ↦ φ x + t * δm x) -
        2 * boxProbExpect D lo hi Q φ| ≤
      (c₂ + c₃ + 2 * b * c₁ + m₂ + 2 * c₄) * t ^ 2 +
        (768 * a * b ^ 3 + 192 * a₁ * b ^ 2) * t ^ 3 := by
  have htb0 : 0 < t * b := mul_pos ht hb
  have hR2 : (2 : ℝ) ≤ 1 / (4 * (t * b)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hRb : 1 / (4 * (t * b)) * (t * b) ≤ 1 / 4 := by
    have e : 1 / (4 * (t * b)) * (t * b) = 1 / 4 := by
      field_simp
    exact e.le
  have hmain := boxProbExpect_second_difference_moving_le h hQ hφ hδp hδm hφ₂ hUp hUm hU₂
    ht.le ha hap ham hbp hbm hsum hδsum hR2 hRb h₂ hp₁ hm₁ hp₃ hm₃ hp₄ hm₄ hm₂
  have e3 : 12 * a / (1 / (4 * (t * b))) ^ 3 = 768 * a * b ^ 3 * t ^ 3 := by
    field_simp
    ring
  have e2 : 12 * t * a₁ / (1 / (4 * (t * b))) ^ 2 = 192 * a₁ * b ^ 2 * t ^ 3 := by
    field_simp
    ring
  rw [e3, e2] at hmain
  linarith

end

end Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
