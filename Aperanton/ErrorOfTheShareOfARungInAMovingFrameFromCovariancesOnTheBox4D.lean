/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
import Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
/-!
# The error of the share of a rung in a moving frame, from covariances on the box

Namespace
`Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D`.

## What it binds

The box mean `boxProbExpect`, the covariance `boxCov` and the bracket `boxBracket` of the chart
law of a box (roots 1977, 1990, 1991, 1995), the second difference of a box mean in a frame
that moves with the parameter (root 2021), and the excess energy of a box law by the virial
identity with its face terms (`virialDefect`, `faceDefect`, root 1982).

## What it proves

1. `abs_boxBracket_le_of_cov_mean`, `boxProbExpect_second_difference_of_cov_mean_le`,
   `boxProbExpect_second_difference_moving_mean_le`,
   `boxProbExpect_second_difference_moving_mean_cubic_le`: the statements of roots 1995 and
   2021 with a bound `e` of the MEANS of the two changes of the potential in the place of
   their supremum `b`: the term of the second order is `c₂ + c₃ + 2 e c₁ + m₂ + 2 c₄`, and
   `b` enters the term of the third order alone. A change of the potential that is a sum over
   a region has a supremum of the size of the region; its mean is set to zero by a constant.
2. `boxProbExpect_excess_energy`: THE EXCESS ENERGY AS A BOX MEAN. For `κ > 0`, under the box
   mean of the potential `κ w`, the mean of `w - m` is `((n + 1) - faceDefect) / (2 κ)` less
   half the mean of the virial defect about `c` with the level `m`.
3. `abs_excess_combination_le`, `excess_energy_second_difference_moving_le`: THE ERROR OF THE
   SHARE IN A MOVING FRAME. For three energies `wm`, `w₀`, `wp` on one box with one centre
   and their levels, potentials `κ` times the energies: the second difference of the mean
   excess energy `E[w - m]` is at most the second difference of the face defects over `2 κ`
   plus half of `(c₂ + c₃ + 2 e c₁ + m₂ + 2 c₄) t ^ 2 + (768 a b ^ 3 + 192 a₁ b ^ 2) t ^ 3`,
   where `t Up`, `t Um` are the changes of the potential, `t δp`, `t δm` the changes of the
   virial defect, `c₁` to `c₄` bound the covariances of the virial defect with `Up`, `Um`,
   their squares and `U₂`, and of `δp`, `δm` with `Up`, `Um`, and `m₂` bounds the mean of the
   second difference of the virial defect over `t ^ 2`.

## Its place

The mean energy of a fibre is the dial derivative of its free energy, so the second difference
in the coarse field of the mean excess energy is the difference between the dial derivative of
the stiffness of a rung and the second difference of the level (with the level the minimum of
the energy: the share at the order of the tree). Statement 3 is that difference in the frame of
three backgrounds, with the supremum of the changes of the potential out of the term of the
second order; root 2002 removes the term of the third order along a curve. What it asks is
asked of the chart potential: the covariances of local terms (roots 1195, 1996, 2004, 2006 for
their decay; roots 2022, 2028, 2031, 2035, 2042, 2046 for the forms of the local terms). It
works towards the dial share errors `hε` of `multiRung_dialShare_product_invSq_bounds`
(root 1010) and, through them, the rung terms of `RungMomentSignProductsUVWindowHyp`
(root 1180).

## Domain of the theorems

Every dimension and every box with `lo < hi`; continuous functions on the box; for statements
2 and 3 energies that are differentiable at every point with continuous derivatives, `κ > 0`.
-/

set_option autoImplicit false

namespace Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
open Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-! ## Section 1. The second difference of a box mean with a bound of the means of the changes -/

/-- The bracket from the covariances with `V` and with `V²` and a bound of the mean of `V`. -/
theorem abs_boxBracket_le_of_cov_mean {Q φ V : (Fin D → ℝ) → ℝ} {e c₁ c₃ : ℝ}
    (hE : |boxProbExpect D lo hi Q V| ≤ e) (h₁ : |boxCov D lo hi Q φ V| ≤ c₁)
    (h₃ : |boxCov D lo hi Q φ (fun x ↦ V x * V x)| ≤ c₃) :
    |boxBracket D lo hi Q φ V| ≤ c₃ + 2 * e * c₁ := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans hE
  have hprod : |2 * boxProbExpect D lo hi Q V * boxCov D lo hi Q φ V| ≤ 2 * e * c₁ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) h₁ (abs_nonneg _)
      (mul_nonneg (by norm_num) he0)
  rw [boxBracket_eq_cov_sq, abs_le]
  rw [abs_le] at h₃ hprod
  constructor <;> linarith [h₃.1, h₃.2, hprod.1, hprod.2]

/-- **The second difference of a box mean from five covariances and the means of the two
    changes.** The supremum `b` of the changes enters the remainder alone. -/
theorem boxProbExpect_second_difference_of_cov_mean_le (h : lo < hi)
    {Q φ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a b R t e c₁ c₂ c₃ : ℝ}
    (ht : 0 ≤ t) (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hR : 2 ≤ R) (hRb : R * (t * b) ≤ 1 / 4)
    (hep : |boxProbExpect D lo hi Q Up| ≤ e) (hem : |boxProbExpect D lo hi Q Um| ≤ e)
    (h₂ : |boxCov D lo hi Q φ U₂| ≤ c₂)
    (hp₁ : |boxCov D lo hi Q φ Up| ≤ c₁) (hm₁ : |boxCov D lo hi Q φ Um| ≤ c₁)
    (hp₃ : |boxCov D lo hi Q φ (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov D lo hi Q φ (fun x ↦ Um x * Um x)| ≤ c₃) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) φ +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) φ - 2 * boxProbExpect D lo hi Q φ| ≤
      t ^ 2 * (c₂ + c₃ + 2 * e * c₁) + 12 * a / R ^ 3 := by
  have hsd := boxProbExpect_second_difference_scaled_le h hQ hφ hUp hUm hU₂ ht ha hbp hbm hsum
    hR hRb
  have hbrp := abs_boxBracket_le_of_cov_mean hep hp₁ hp₃
  have hbrm := abs_boxBracket_le_of_cov_mean hem hm₁ hm₃
  set S := boxCov D lo hi Q φ U₂ +
    (boxBracket D lo hi Q φ Up + boxBracket D lo hi Q φ Um) / 2 with hS
  have hSle : |S| ≤ c₂ + c₃ + 2 * e * c₁ := by
    rw [abs_le] at h₂ hbrp hbrm ⊢
    constructor <;> linarith [h₂.1, h₂.2, hbrp.1, hbrp.2, hbrm.1, hbrm.2]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have htS : |t ^ 2 * S| ≤ t ^ 2 * (c₂ + c₃ + 2 * e * c₁) := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hSle ht2
  rw [abs_le] at hsd htS ⊢
  constructor <;> linarith [hsd.1, hsd.2, htS.1, htS.2]

/-- **The second difference of a box mean in a moving frame, with the means of the changes of
    the potential.** -/
theorem boxProbExpect_second_difference_moving_mean_le (h : lo < hi)
    {Q φ δp δm φ₂ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b R t e c₁ c₂ c₃ c₄ m₂ : ℝ}
    (ht : 0 ≤ t) (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hap : ∀ x ∈ boxSet D lo hi, |δp x| ≤ a₁) (ham : ∀ x ∈ boxSet D lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (hR : 2 ≤ R) (hRb : R * (t * b) ≤ 1 / 4)
    (hep : |boxProbExpect D lo hi Q Up| ≤ e) (hem : |boxProbExpect D lo hi Q Um| ≤ e)
    (h₂ : |boxCov D lo hi Q φ U₂| ≤ c₂)
    (hp₁ : |boxCov D lo hi Q φ Up| ≤ c₁) (hm₁ : |boxCov D lo hi Q φ Um| ≤ c₁)
    (hp₃ : |boxCov D lo hi Q φ (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov D lo hi Q φ (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov D lo hi Q δp Up| ≤ c₄) (hm₄ : |boxCov D lo hi Q δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect D lo hi Q φ₂| ≤ m₂) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) (fun x ↦ φ x + t * δp x) +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) (fun x ↦ φ x + t * δm x) -
        2 * boxProbExpect D lo hi Q φ| ≤
      t ^ 2 * (c₂ + c₃ + 2 * e * c₁ + m₂ + 2 * c₄) + 12 * a / R ^ 3 +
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
  have hfix := boxProbExpect_second_difference_of_cov_mean_le h hQ hφ hUp hUm hU₂ ht ha hbp
    hbm hsum hR hRb hep hem h₂ hp₁ hm₁ hp₃ hm₃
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
  have ep := boxProbExpect_sub_coeffs_le h hQ hWp hδp hap hbp' hR hRb 2
  have em := boxProbExpect_sub_coeffs_le h hQ hWm hδm ham hbm' hR hRb 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ep em
  rw [boxCoeff_zero h hQ hδp, boxCoeff_one_eq_boxCov h hQ hWp hδp hap hbp',
    boxCov_const_mul_right hQ hδp hUp t] at ep
  rw [boxCoeff_zero h hQ hδm, boxCoeff_one_eq_boxCov h hQ hWm hδm ham hbm',
    boxCov_const_mul_right hQ hδm hUm t] at em
  have hs : boxProbExpect D lo hi Q δp + boxProbExpect D lo hi Q δm =
      t * boxProbExpect D lo hi Q φ₂ := by
    have h1 := boxProbExpect_add (D := D) (a := lo) (b := hi) (φ := δp) (ψ := δm) hQ hδp hδm
    have e' : (fun x : Fin D → ℝ ↦ δp x + δm x) = fun x ↦ t * φ₂ x := funext hδsum
    rw [← h1, e', boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := φ₂) hQ hφ₂ t]
  have hs' : t * (boxProbExpect D lo hi Q δp + boxProbExpect D lo hi Q δm) =
      t ^ 2 * boxProbExpect D lo hi Q φ₂ := by
    rw [hs]
    ring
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

/-- **The same with a term of the third order.** For `t b <= 1 / 8` the two remainders are of
    the third order in `t`. -/
theorem boxProbExpect_second_difference_moving_mean_cubic_le (h : lo < hi)
    {Q φ δp δm φ₂ Up Um U₂ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ)
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b t e c₁ c₂ c₃ c₄ m₂ : ℝ}
    (ht : 0 < t) (hb : 0 < b) (htb : t * b ≤ 1 / 8)
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a)
    (hap : ∀ x ∈ boxSet D lo hi, |δp x| ≤ a₁) (ham : ∀ x ∈ boxSet D lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet D lo hi, |Up x| ≤ b) (hbm : ∀ x ∈ boxSet D lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (hep : |boxProbExpect D lo hi Q Up| ≤ e) (hem : |boxProbExpect D lo hi Q Um| ≤ e)
    (h₂ : |boxCov D lo hi Q φ U₂| ≤ c₂)
    (hp₁ : |boxCov D lo hi Q φ Up| ≤ c₁) (hm₁ : |boxCov D lo hi Q φ Um| ≤ c₁)
    (hp₃ : |boxCov D lo hi Q φ (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov D lo hi Q φ (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov D lo hi Q δp Up| ≤ c₄) (hm₄ : |boxCov D lo hi Q δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect D lo hi Q φ₂| ≤ m₂) :
    |boxProbExpect D lo hi (fun x ↦ Q x - t * Up x) (fun x ↦ φ x + t * δp x) +
        boxProbExpect D lo hi (fun x ↦ Q x - t * Um x) (fun x ↦ φ x + t * δm x) -
        2 * boxProbExpect D lo hi Q φ| ≤
      (c₂ + c₃ + 2 * e * c₁ + m₂ + 2 * c₄) * t ^ 2 +
        (768 * a * b ^ 3 + 192 * a₁ * b ^ 2) * t ^ 3 := by
  have htb0 : 0 < t * b := mul_pos ht hb
  have hR2 : (2 : ℝ) ≤ 1 / (4 * (t * b)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hRb : 1 / (4 * (t * b)) * (t * b) ≤ 1 / 4 := by
    have e' : 1 / (4 * (t * b)) * (t * b) = 1 / 4 := by
      field_simp
    exact e'.le
  have hmain := boxProbExpect_second_difference_moving_mean_le h hQ hφ hδp hδm hφ₂ hUp hUm
    hU₂ ht.le ha hap ham hbp hbm hsum hδsum hR2 hRb hep hem h₂ hp₁ hm₁ hp₃ hm₃ hp₄ hm₄ hm₂
  have e3 : 12 * a / (1 / (4 * (t * b))) ^ 3 = 768 * a * b ^ 3 * t ^ 3 := by
    field_simp
    ring
  have e2 : 12 * t * a₁ / (1 / (4 * (t * b))) ^ 2 = 192 * a₁ * b ^ 2 * t ^ 3 := by
    field_simp
    ring
  rw [e3, e2] at hmain
  linarith

/-! ## Section 2. The excess energy as a box mean -/

/-- **The excess energy of the box mean.** For `κ > 0`, under the box mean of the potential
    `κ w`: the mean of `w - m` is `((n + 1) - faceDefect) / (2 κ)` less half the mean of the
    virial defect about the centre `c` with the level `m`. -/
theorem boxProbExpect_excess_energy {n : ℕ} {κ : ℝ} (h : lo < hi) (hκ : 0 < κ)
    {w : (Fin (n + 1) → ℝ) → ℝ} {w' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hw : ∀ x, HasFDerivAt w (w' x) x) (hw' : Continuous w') (c : Fin (n + 1) → ℝ) (m : ℝ) :
    boxProbExpect (n + 1) lo hi (fun x ↦ κ * w x) (fun x ↦ w x - m) =
      ((n + 1 : ℝ) - faceDefect lo hi κ w c) / (2 * κ) -
        1 / 2 * boxProbExpect (n + 1) lo hi (fun x ↦ κ * w x) (virialDefect w w' c m) := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw x).continuousAt
  have hQ : Continuous fun x ↦ κ * w x := continuous_const.mul hwc
  have h1 : ∫ x, (w x - m) ∂(boxLaw (n + 1) lo hi (fun x ↦ κ * w x)) =
      boxProbExpect (n + 1) lo hi (fun x ↦ κ * w x) (fun x ↦ w x - m) :=
    integral_boxLaw h.le hQ (hwc.sub continuous_const) (fun _ _ ↦ rfl)
  have h2 : ∫ x, virialDefect w w' c m x ∂(boxLaw (n + 1) lo hi (fun x ↦ κ * w x)) =
      boxProbExpect (n + 1) lo hi (fun x ↦ κ * w x) (virialDefect w w' c m) :=
    integral_boxLaw h.le hQ (continuous_virialDefect hwc hw' c m) (fun _ _ ↦ rfl)
  have h3 := integral_boxLaw_excess_energy h hκ hw hw' c m
  rw [h1, h2] at h3
  exact h3

/-! ## Section 3. The error of the share in a moving frame -/

theorem abs_excess_combination_le {N κ fp fm f0 vp vm v0 B : ℝ} (hκ : 0 < κ)
    (hB : |vp + vm - 2 * v0| ≤ B) :
    |((N - fp) / (2 * κ) - 1 / 2 * vp) + ((N - fm) / (2 * κ) - 1 / 2 * vm) -
        2 * ((N - f0) / (2 * κ) - 1 / 2 * v0)| ≤ |fp + fm - 2 * f0| / (2 * κ) + B / 2 := by
  have hk : (0 : ℝ) < 2 * κ := by positivity
  have hid : ((N - fp) / (2 * κ) - 1 / 2 * vp) + ((N - fm) / (2 * κ) - 1 / 2 * vm) -
      2 * ((N - f0) / (2 * κ) - 1 / 2 * v0) =
      -((fp + fm - 2 * f0) / (2 * κ)) - (vp + vm - 2 * v0) / 2 := by ring
  have hF : |(fp + fm - 2 * f0) / (2 * κ)| = |fp + fm - 2 * f0| / (2 * κ) := by
    rw [abs_div, abs_of_pos hk]
  rw [hid, ← hF]
  have h1 := abs_le.mp hB
  have h2 := neg_abs_le ((fp + fm - 2 * f0) / (2 * κ))
  have h3 := le_abs_self ((fp + fm - 2 * f0) / (2 * κ))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The error of the share in a moving frame.** Three energies `wm`, `w₀`, `wp` on one box,
    with one centre `c` and the levels `mm`, `m₀`, `mp`; the potentials are `κ` times the
    energies. With `t Up`, `t Um` the changes of the potential and `t δp`, `t δm` the changes
    of the virial defect: the second difference of the mean excess energy `E[w - m]` is at most
    the second difference of the face defects over `2 κ`, plus half of the bound of the second
    difference of the mean of the virial defect, in the five covariances, the means of the
    changes and a term of the third order in `t`. -/
theorem excess_energy_second_difference_moving_le {n : ℕ} {κ : ℝ} (h : lo < hi) (hκ : 0 < κ)
    {w₀ wp wm : (Fin (n + 1) → ℝ) → ℝ}
    {w₀' wp' wm' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (h₀ : ∀ x, HasFDerivAt w₀ (w₀' x) x) (h₀' : Continuous w₀')
    (hp : ∀ x, HasFDerivAt wp (wp' x) x) (hp' : Continuous wp')
    (hm : ∀ x, HasFDerivAt wm (wm' x) x) (hm' : Continuous wm')
    (c : Fin (n + 1) → ℝ) (m₀ mp mm : ℝ)
    {δp δm φ₂ Up Um U₂ : (Fin (n + 1) → ℝ) → ℝ}
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b t e c₁ c₂ c₃ c₄ m₂ : ℝ} (ht : 0 < t) (hb : 0 < b) (htb : t * b ≤ 1 / 8)
    (hwp : ∀ x, κ * wp x = κ * w₀ x - t * Up x) (hwm : ∀ x, κ * wm x = κ * w₀ x - t * Um x)
    (hvp : ∀ x, virialDefect wp wp' c mp x = virialDefect w₀ w₀' c m₀ x + t * δp x)
    (hvm : ∀ x, virialDefect wm wm' c mm x = virialDefect w₀ w₀' c m₀ x + t * δm x)
    (ha : ∀ x ∈ boxSet (n + 1) lo hi, |virialDefect w₀ w₀' c m₀ x| ≤ a)
    (hap : ∀ x ∈ boxSet (n + 1) lo hi, |δp x| ≤ a₁)
    (ham : ∀ x ∈ boxSet (n + 1) lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet (n + 1) lo hi, |Up x| ≤ b)
    (hbm : ∀ x ∈ boxSet (n + 1) lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (hep : |boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) Up| ≤ e)
    (hem : |boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) Um| ≤ e)
    (h₂ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) U₂| ≤ c₂)
    (hp₁ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) Up| ≤ c₁)
    (hm₁ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) Um| ≤ c₁)
    (hp₃ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀)
      (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀)
      (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) δp Up| ≤ c₄)
    (hm₄ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) φ₂| ≤ m₂) :
    |boxProbExpect (n + 1) lo hi (fun x ↦ κ * wp x) (fun x ↦ wp x - mp) +
        boxProbExpect (n + 1) lo hi (fun x ↦ κ * wm x) (fun x ↦ wm x - mm) -
        2 * boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) (fun x ↦ w₀ x - m₀)| ≤
      |faceDefect lo hi κ wp c + faceDefect lo hi κ wm c - 2 * faceDefect lo hi κ w₀ c| /
          (2 * κ) +
        ((c₂ + c₃ + 2 * e * c₁ + m₂ + 2 * c₄) * t ^ 2 +
          (768 * a * b ^ 3 + 192 * a₁ * b ^ 2) * t ^ 3) / 2 := by
  have e0 := boxProbExpect_excess_energy h hκ h₀ h₀' c m₀
  have ep := boxProbExpect_excess_energy h hκ hp hp' c mp
  have em := boxProbExpect_excess_energy h hκ hm hm' c mm
  have hQp : (fun x ↦ κ * wp x) = fun x ↦ κ * w₀ x - t * Up x := funext hwp
  have hQm : (fun x ↦ κ * wm x) = fun x ↦ κ * w₀ x - t * Um x := funext hwm
  have hVp : virialDefect wp wp' c mp = fun x ↦ virialDefect w₀ w₀' c m₀ x + t * δp x :=
    funext hvp
  have hVm : virialDefect wm wm' c mm = fun x ↦ virialDefect w₀ w₀' c m₀ x + t * δm x :=
    funext hvm
  have hw₀c : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (h₀ x).continuousAt
  have hmain := boxProbExpect_second_difference_moving_mean_cubic_le h
    (Q := fun x ↦ κ * w₀ x) (φ := virialDefect w₀ w₀' c m₀) (continuous_const.mul hw₀c)
    (continuous_virialDefect hw₀c h₀' c m₀) hδp hδm hφ₂ hUp hUm hU₂ ht hb htb ha hap ham hbp
    hbm hsum hδsum hep hem h₂ hp₁ hm₁ hp₃ hm₃ hp₄ hm₄ hm₂
  rw [← hQp, ← hQm, ← hVp, ← hVm] at hmain
  rw [ep, em, e0]
  exact abs_excess_combination_le hκ hmain

end

end Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
