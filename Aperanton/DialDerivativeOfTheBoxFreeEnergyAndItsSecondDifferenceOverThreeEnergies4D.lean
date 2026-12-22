/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
/-!
# The dial derivative of the free energy of a box, and its second difference over three energies

Namespace
`Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D`.

## What it binds

The free energy `boxFreeEnergy` of a box (minus the logarithm of the box integral of
`exp (-W)`), the box mean `boxProbExpect`, the first variation of the effective potential of
a box in a parameter (root 983, `hasDerivAt_boxMarginalNegLog_of_continuous`), and the error
of the share in a moving frame (root 2051,
`excess_energy_second_difference_moving_centred_le`).

## What it proves

1. `hasDerivAt_boxFreeEnergy_tilt`, `hasDerivAt_boxFreeEnergy_dial`: the free energy of the box
   under `V + s R` has in `s` the derivative the box mean of `R`; under `k w` it has in the dial
   `k` the derivative the box mean of `w`.
2. `freeSecondDiff`, `excessSecondDiff`, `boxProbExpect_sub_level`,
   `mean_second_difference_eq_levels_add_excess`, `hasDerivAt_freeSecondDiff`: for three
   continuous energies `wm`, `w₀`, `wp` on one box and any three levels, the second difference
   of the free energies at the dial has in the dial the derivative the second difference of
   the levels plus the second difference of the mean excess energies.
3. `abs_increment_sub_mul_le_of_majorant`, `abs_increment_sub_mul_le_of_le`,
   `abs_increment_sub_mul_le_of_le_inv_sq`: a function on an interval whose derivative is
   within `g'` of a number `s` has its increment within the increment of `g` of `s` times the
   length; the cases `g' = e` and `g' = C / k ^ 2`.
4. `freeSecondDiff_affine_of_excess_le_inv_sq`, `freeSecondDiff_affine_of_excess_le`: THE
   SECOND DIFFERENCE OF THE FREE ENERGIES IS AFFINE IN THE DIAL. If the second difference of
   the mean excess energies is at most `C / k ^ 2` on `[κ₀, κ₁]`, `0 < κ₀`, the second
   difference of the free energies at `κ₁` less that at `κ₀` is `(κ₁ - κ₀)` times the second
   difference of the levels up to `C (1 / κ₀ - 1 / κ₁)`; with a bound `e` it is up to
   `e (κ₁ - κ₀)`. `exists_dial_share_error`: THE SHARE OF A RUNG. With the second difference
   `q` of the levels positive and the second difference of the mean excess energies at most
   `C / κ ^ 2` at the dial `κ`, the derivative in the dial of the second difference of the
   free energies is `q (1 + ε)` with `|ε| ≤ C / q / κ ^ 2`.
5. `abs_excessSecondDiff_le_of_moving_centred`: the error of the share of root 2051 is a
   bound of `excessSecondDiff`.

## Its place

The weight of the next level of a ladder is the free energy of the integrated box as a
function of the coarse field, and its stiffness along a line of the coarse field is the
second difference over three backgrounds. Statement 4 reads the error of the share as a
statement on that stiffness: it grows in the dial at the rate the second difference of the
levels (with the levels the least energies, the classical share), and what the error of the
share leaves is bounded on every interval of the dial; the constant of integration is the
stiffness at one dial. It works towards the premises `hlin` and `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension and every box with `lo < hi`; continuous energies; every real dial for
statements 1 and 2; an interval `[κ₀, κ₁]` for statements 3 and 4, with `0 < κ₀` for the bound
`C / k ^ 2`; statement 5 under the hypotheses of root 2051.
-/

set_option autoImplicit false

namespace Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D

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
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-! ## Section 1. The derivative of the free energy of a box in a tilt and in the dial -/

/-- **The free energy of a box along a tilt.** For continuous `V`, `R`: the free energy of the
    box under the potential `V + s R` has, in `s`, the derivative the box mean of `R`. -/
theorem hasDerivAt_boxFreeEnergy_tilt (h : lo < hi) {V R : (Fin D → ℝ) → ℝ}
    (hV : Continuous V) (hR : Continuous R) (l : ℝ) :
    HasDerivAt (fun s : ℝ ↦ boxFreeEnergy D lo hi (fun x ↦ V x + s * R x))
      (boxProbExpect D lo hi (fun x ↦ V x + l * R x) R) l := by
  have hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ V p.2 + p.1 * R p.2 :=
    (hV.comp continuous_snd).add (continuous_fst.mul (hR.comp continuous_snd))
  have hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ R p.2 := hR.comp continuous_snd
  have hd : ∀ (τ : ℝ) (x : Fin D → ℝ),
      HasDerivAt (fun σ : ℝ ↦ V x + σ * R x) (R x) τ := fun τ x ↦ by
    simpa using ((hasDerivAt_id τ).mul_const (R x)).const_add (V x)
  exact hasDerivAt_boxMarginalNegLog_of_continuous h D (Φ := fun σ x ↦ V x + σ * R x)
    (Φ₁ := fun _ x ↦ R x) hΦ hΦ₁ hd l

/-- **The free energy of a box in the dial.** For a continuous energy `w`: the free energy of
    the box under `k w` has, in the dial `k`, the derivative the box mean of `w`. -/
theorem hasDerivAt_boxFreeEnergy_dial (h : lo < hi) {w : (Fin D → ℝ) → ℝ} (hw : Continuous w)
    (κ : ℝ) :
    HasDerivAt (fun k : ℝ ↦ boxFreeEnergy D lo hi (fun x ↦ k * w x))
      (boxProbExpect D lo hi (fun x ↦ κ * w x) w) κ := by
  have hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ p.1 * w p.2 :=
    continuous_fst.mul (hw.comp continuous_snd)
  have hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ w p.2 := hw.comp continuous_snd
  have hd : ∀ (τ : ℝ) (x : Fin D → ℝ), HasDerivAt (fun σ : ℝ ↦ σ * w x) (w x) τ :=
    fun τ x ↦ by
      simpa using (hasDerivAt_id τ).mul_const (w x)
  exact hasDerivAt_boxMarginalNegLog_of_continuous h D (Φ := fun σ x ↦ σ * w x)
    (Φ₁ := fun _ x ↦ w x) hΦ hΦ₁ hd κ

/-! ## Section 2. Three energies on one box -/

/-- The second difference over three energies of the free energy of the box at the dial `k`. -/
def freeSecondDiff (D : ℕ) (lo hi : ℝ) (wm w₀ wp : (Fin D → ℝ) → ℝ) (k : ℝ) : ℝ :=
  boxFreeEnergy D lo hi (fun x ↦ k * wp x) + boxFreeEnergy D lo hi (fun x ↦ k * wm x) -
    2 * boxFreeEnergy D lo hi (fun x ↦ k * w₀ x)

/-- The second difference over three energies, with the levels `mm`, `m₀`, `mp`, of the mean
    excess energy at the dial `k`. -/
def excessSecondDiff (D : ℕ) (lo hi : ℝ) (wm w₀ wp : (Fin D → ℝ) → ℝ) (mm m₀ mp k : ℝ) : ℝ :=
  boxProbExpect D lo hi (fun x ↦ k * wp x) (fun x ↦ wp x - mp) +
    boxProbExpect D lo hi (fun x ↦ k * wm x) (fun x ↦ wm x - mm) -
      2 * boxProbExpect D lo hi (fun x ↦ k * w₀ x) (fun x ↦ w₀ x - m₀)

/-- The box mean of an energy less a level is the box mean of the energy less the level. -/
theorem boxProbExpect_sub_level (h : lo < hi) {w : (Fin D → ℝ) → ℝ} (hw : Continuous w)
    (k m : ℝ) :
    boxProbExpect D lo hi (fun x ↦ k * w x) (fun x ↦ w x - m) =
      boxProbExpect D lo hi (fun x ↦ k * w x) w - m := by
  have hQ : Continuous fun x : Fin D → ℝ ↦ k * w x := continuous_const.mul hw
  rw [boxProbExpect_sub hQ hw continuous_const, boxProbExpect_const h hQ m]

/-- **The mean energies of three energies in their levels and the excess.** The second
    difference of the mean energies at the dial is the second difference of the levels plus the
    second difference of the mean excess energies. -/
theorem mean_second_difference_eq_levels_add_excess (h : lo < hi)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp k : ℝ) :
    boxProbExpect D lo hi (fun x ↦ k * wp x) wp +
        boxProbExpect D lo hi (fun x ↦ k * wm x) wm -
        2 * boxProbExpect D lo hi (fun x ↦ k * w₀ x) w₀ =
      (mp + mm - 2 * m₀) + excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k := by
  unfold excessSecondDiff
  rw [boxProbExpect_sub_level h hwp k mp, boxProbExpect_sub_level h hwm k mm,
    boxProbExpect_sub_level h hw₀ k m₀]
  ring

/-- **The dial derivative of the second difference of the free energies.** For three
    continuous energies on one box and any three levels: the second difference of the free
    energies has, in the dial, the derivative the second difference of the levels plus the
    second difference of the mean excess energies. -/
theorem hasDerivAt_freeSecondDiff (h : lo < hi) {wm w₀ wp : (Fin D → ℝ) → ℝ}
    (hwm : Continuous wm) (hw₀ : Continuous w₀) (hwp : Continuous wp) (mm m₀ mp κ : ℝ) :
    HasDerivAt (freeSecondDiff D lo hi wm w₀ wp)
      ((mp + mm - 2 * m₀) + excessSecondDiff D lo hi wm w₀ wp mm m₀ mp κ) κ := by
  have h1 : HasDerivAt
      (fun k : ℝ ↦ boxFreeEnergy D lo hi (fun x ↦ k * wp x) +
        boxFreeEnergy D lo hi (fun x ↦ k * wm x) - 2 * boxFreeEnergy D lo hi (fun x ↦ k * w₀ x))
      (boxProbExpect D lo hi (fun x ↦ κ * wp x) wp +
        boxProbExpect D lo hi (fun x ↦ κ * wm x) wm -
        2 * boxProbExpect D lo hi (fun x ↦ κ * w₀ x) w₀) κ :=
    ((hasDerivAt_boxFreeEnergy_dial h hwp κ).add (hasDerivAt_boxFreeEnergy_dial h hwm κ)).sub
      ((hasDerivAt_boxFreeEnergy_dial h hw₀ κ).const_mul 2)
  exact h1.congr_deriv (mean_second_difference_eq_levels_add_excess h hwm hw₀ hwp mm m₀ mp κ)

/-! ## Section 3. From a bound of a derivative to a bound of an increment -/

/-- **An increment from a bound of the derivative by the derivative of a majorant.** On
    `[κ₀, κ₁]`, if `F` has the derivative `F'`, `g` has the derivative `g'` and
    `|F' k - s| ≤ g' k`, then `|F κ₁ - F κ₀ - s (κ₁ - κ₀)| ≤ g κ₁ - g κ₀`. -/
theorem abs_increment_sub_mul_le_of_majorant {F F' g g' : ℝ → ℝ} {κ₀ κ₁ s : ℝ}
    (h01 : κ₀ ≤ κ₁) (hF : ∀ k ∈ Set.Icc κ₀ κ₁, HasDerivAt F (F' k) k)
    (hg : ∀ k ∈ Set.Icc κ₀ κ₁, HasDerivAt g (g' k) k)
    (hb : ∀ k ∈ Set.Icc κ₀ κ₁, |F' k - s| ≤ g' k) :
    |F κ₁ - F κ₀ - s * (κ₁ - κ₀)| ≤ g κ₁ - g κ₀ := by
  have m0 : κ₀ ∈ Set.Icc κ₀ κ₁ := Set.left_mem_Icc.mpr h01
  have m1 : κ₁ ∈ Set.Icc κ₀ κ₁ := Set.right_mem_Icc.mpr h01
  have hlin : ∀ k : ℝ, HasDerivAt (fun y : ℝ ↦ s * y) s k := fun k ↦ by
    simpa using (hasDerivAt_id k).const_mul s
  have dup : ∀ k ∈ Set.Icc κ₀ κ₁,
      HasDerivAt (fun y : ℝ ↦ g y - (F y - s * y)) (g' k - (F' k - s)) k := fun k hk ↦
    (hg k hk).sub ((hF k hk).sub (hlin k))
  have ddn : ∀ k ∈ Set.Icc κ₀ κ₁,
      HasDerivAt (fun y : ℝ ↦ g y + (F y - s * y)) (g' k + (F' k - s)) k := fun k hk ↦
    (hg k hk).add ((hF k hk).sub (hlin k))
  have mup : MonotoneOn (fun y : ℝ ↦ g y - (F y - s * y)) (Set.Icc κ₀ κ₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc κ₀ κ₁)
      (fun k hk ↦ (dup k hk).continuousAt.continuousWithinAt)
      (fun k hk ↦ (dup k (interior_subset hk)).differentiableAt.differentiableWithinAt)
      (fun k hk ↦ by
        rw [(dup k (interior_subset hk)).deriv]
        have h2 := (abs_le.mp (hb k (interior_subset hk))).2
        linarith)
  have mdn : MonotoneOn (fun y : ℝ ↦ g y + (F y - s * y)) (Set.Icc κ₀ κ₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc κ₀ κ₁)
      (fun k hk ↦ (ddn k hk).continuousAt.continuousWithinAt)
      (fun k hk ↦ (ddn k (interior_subset hk)).differentiableAt.differentiableWithinAt)
      (fun k hk ↦ by
        rw [(ddn k (interior_subset hk)).deriv]
        have h2 := (abs_le.mp (hb k (interior_subset hk))).1
        linarith)
  have e1 : g κ₀ - (F κ₀ - s * κ₀) ≤ g κ₁ - (F κ₁ - s * κ₁) := mup m0 m1 h01
  have e2 : g κ₀ + (F κ₀ - s * κ₀) ≤ g κ₁ + (F κ₁ - s * κ₁) := mdn m0 m1 h01
  have e3 : s * (κ₁ - κ₀) = s * κ₁ - s * κ₀ := by ring
  rw [abs_le, e3]
  constructor <;> linarith

/-- **An increment from a uniform bound of the derivative.** -/
theorem abs_increment_sub_mul_le_of_le {F F' : ℝ → ℝ} {κ₀ κ₁ s e : ℝ} (h01 : κ₀ ≤ κ₁)
    (hF : ∀ k ∈ Set.Icc κ₀ κ₁, HasDerivAt F (F' k) k)
    (hb : ∀ k ∈ Set.Icc κ₀ κ₁, |F' k - s| ≤ e) :
    |F κ₁ - F κ₀ - s * (κ₁ - κ₀)| ≤ e * (κ₁ - κ₀) := by
  have hg : ∀ k ∈ Set.Icc κ₀ κ₁, HasDerivAt (fun y : ℝ ↦ e * y) e k := fun k _ ↦ by
    simpa using (hasDerivAt_id k).const_mul e
  have key : |F κ₁ - F κ₀ - s * (κ₁ - κ₀)| ≤ e * κ₁ - e * κ₀ :=
    abs_increment_sub_mul_le_of_majorant (g := fun y ↦ e * y) (g' := fun _ ↦ e) h01 hF hg hb
  have e3 : e * (κ₁ - κ₀) = e * κ₁ - e * κ₀ := by ring
  rw [e3]
  exact key

/-- **An increment from a bound of the derivative by `C / k ^ 2`.** On `[κ₀, κ₁]` with
    `0 < κ₀`: if `|F' k - s| ≤ C / k ^ 2`, then
    `|F κ₁ - F κ₀ - s (κ₁ - κ₀)| ≤ C (1 / κ₀ - 1 / κ₁)`. -/
theorem abs_increment_sub_mul_le_of_le_inv_sq {F F' : ℝ → ℝ} {κ₀ κ₁ s C : ℝ} (h0 : 0 < κ₀)
    (h01 : κ₀ ≤ κ₁) (hF : ∀ k ∈ Set.Icc κ₀ κ₁, HasDerivAt F (F' k) k)
    (hb : ∀ k ∈ Set.Icc κ₀ κ₁, |F' k - s| ≤ C / k ^ 2) :
    |F κ₁ - F κ₀ - s * (κ₁ - κ₀)| ≤ C * (1 / κ₀ - 1 / κ₁) := by
  have hg : ∀ k ∈ Set.Icc κ₀ κ₁, HasDerivAt (fun y : ℝ ↦ -(C * y⁻¹)) (C / k ^ 2) k :=
    fun k hk ↦ by
      have hk0 : k ≠ 0 := (lt_of_lt_of_le h0 hk.1).ne'
      have h1 := ((hasDerivAt_inv hk0).const_mul C).neg
      refine h1.congr_deriv ?_
      rw [div_eq_mul_inv]
      ring
  have key : |F κ₁ - F κ₀ - s * (κ₁ - κ₀)| ≤ -(C * κ₁⁻¹) - -(C * κ₀⁻¹) :=
    abs_increment_sub_mul_le_of_majorant (g := fun y ↦ -(C * y⁻¹))
      (g' := fun k ↦ C / k ^ 2) h01 hF hg hb
  have e3 : C * (1 / κ₀ - 1 / κ₁) = -(C * κ₁⁻¹) - -(C * κ₀⁻¹) := by
    rw [one_div, one_div]
    ring
  rw [e3]
  exact key

/-! ## Section 4. The second difference of the free energies is affine in the dial -/

/-- **THE SECOND DIFFERENCE OF THE FREE ENERGIES IS AFFINE IN THE DIAL, the error of the share
    at most `C / k ^ 2`.** For three continuous energies on one box and any three levels: if
    the second difference of the mean excess energies is at most `C / k ^ 2` at every dial `k`
    of `[κ₀, κ₁]`, `0 < κ₀`, then the second difference of the free energies at `κ₁` less that
    at `κ₀` is `(κ₁ - κ₀)` times the second difference of the levels, up to
    `C (1 / κ₀ - 1 / κ₁)`. -/
theorem freeSecondDiff_affine_of_excess_le_inv_sq (h : lo < hi)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp : ℝ) {κ₀ κ₁ C : ℝ} (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁)
    (hε : ∀ k ∈ Set.Icc κ₀ κ₁,
      |excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k| ≤ C / k ^ 2) :
    |freeSecondDiff D lo hi wm w₀ wp κ₁ - freeSecondDiff D lo hi wm w₀ wp κ₀ -
        (mp + mm - 2 * m₀) * (κ₁ - κ₀)| ≤ C * (1 / κ₀ - 1 / κ₁) := by
  refine abs_increment_sub_mul_le_of_le_inv_sq
    (F' := fun k ↦ (mp + mm - 2 * m₀) + excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k) h0 h01
    (fun k _ ↦ hasDerivAt_freeSecondDiff h hwm hw₀ hwp mm m₀ mp k) (fun k hk ↦ ?_)
  have e : (mp + mm - 2 * m₀) + excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k -
      (mp + mm - 2 * m₀) = excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k := by ring
  exact le_of_eq_of_le (congrArg (fun z : ℝ ↦ |z|) e) (hε k hk)

/-- **The second difference of the free energies is affine in the dial, the error of the share
    at most `e`.** -/
theorem freeSecondDiff_affine_of_excess_le (h : lo < hi)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp : ℝ) {κ₀ κ₁ e : ℝ} (h01 : κ₀ ≤ κ₁)
    (hε : ∀ k ∈ Set.Icc κ₀ κ₁, |excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k| ≤ e) :
    |freeSecondDiff D lo hi wm w₀ wp κ₁ - freeSecondDiff D lo hi wm w₀ wp κ₀ -
        (mp + mm - 2 * m₀) * (κ₁ - κ₀)| ≤ e * (κ₁ - κ₀) := by
  refine abs_increment_sub_mul_le_of_le
    (F' := fun k ↦ (mp + mm - 2 * m₀) + excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k) h01
    (fun k _ ↦ hasDerivAt_freeSecondDiff h hwm hw₀ hwp mm m₀ mp k) (fun k hk ↦ ?_)
  have e' : (mp + mm - 2 * m₀) + excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k -
      (mp + mm - 2 * m₀) = excessSecondDiff D lo hi wm w₀ wp mm m₀ mp k := by ring
  exact le_of_eq_of_le (congrArg (fun z : ℝ ↦ |z|) e') (hε k hk)

/-- **THE SHARE OF A RUNG IN THE DIAL.** For three continuous energies on one box and levels
    with `0 < mp + mm - 2 m₀`: if the second difference of the mean excess energies at the
    dial `κ` is at most `C / κ ^ 2`, the second difference of the free energies has in the dial
    the derivative `(mp + mm - 2 m₀) (1 + ε)` with `|ε| ≤ C / (mp + mm - 2 m₀) / κ ^ 2`. -/
theorem exists_dial_share_error (h : lo < hi) {wm w₀ wp : (Fin D → ℝ) → ℝ}
    (hwm : Continuous wm) (hw₀ : Continuous w₀) (hwp : Continuous wp) (mm m₀ mp : ℝ)
    {κ C : ℝ} (hq : 0 < mp + mm - 2 * m₀)
    (hε : |excessSecondDiff D lo hi wm w₀ wp mm m₀ mp κ| ≤ C / κ ^ 2) :
    ∃ ε : ℝ,
      HasDerivAt (freeSecondDiff D lo hi wm w₀ wp) ((mp + mm - 2 * m₀) * (1 + ε)) κ ∧
        |ε| ≤ C / (mp + mm - 2 * m₀) / κ ^ 2 := by
  refine ⟨excessSecondDiff D lo hi wm w₀ wp mm m₀ mp κ / (mp + mm - 2 * m₀), ?_, ?_⟩
  · refine (hasDerivAt_freeSecondDiff h hwm hw₀ hwp mm m₀ mp κ).congr_deriv ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ hq.ne']
  · rw [abs_div, abs_of_pos hq, div_right_comm]
    exact div_le_div_of_nonneg_right hε hq.le

/-! ## Section 5. The error of the share of root 2051 in the letters of this module -/

/-- **The error of the share in a moving frame (root 2051) as a bound of `excessSecondDiff`.**
    Under the hypotheses of `excess_energy_second_difference_moving_centred_le` the second
    difference of the mean excess energies at the dial `κ` is at most the second difference of
    the face defects over `2 κ` plus half of
    `(c₂ + c₃ + m₂ + 2 c₄) t ^ 2 + (768 a b ^ 3 + 192 a₁ b ^ 2) t ^ 3`. -/
theorem abs_excessSecondDiff_le_of_moving_centred {n : ℕ} {κ : ℝ} (h : lo < hi)
    (hκ : 0 < κ) {w₀ wp wm : (Fin (n + 1) → ℝ) → ℝ}
    {w₀' wp' wm' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (h₀ : ∀ x, HasFDerivAt w₀ (w₀' x) x) (h₀' : Continuous w₀')
    (hp : ∀ x, HasFDerivAt wp (wp' x) x) (hp' : Continuous wp')
    (hm : ∀ x, HasFDerivAt wm (wm' x) x) (hm' : Continuous wm')
    (c : Fin (n + 1) → ℝ) (m₀ mp mm kp km : ℝ)
    {δp δm φ₂ Up Um U₂ : (Fin (n + 1) → ℝ) → ℝ}
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b t c₂ c₃ c₄ m₂ : ℝ} (ht : 0 < t) (hb : 0 < b) (htb : t * b ≤ 1 / 8)
    (hwp : ∀ x, κ * wp x = κ * w₀ x - t * Up x + kp)
    (hwm : ∀ x, κ * wm x = κ * w₀ x - t * Um x + km)
    (hvp : ∀ x, virialDefect wp wp' c mp x = virialDefect w₀ w₀' c m₀ x + t * δp x)
    (hvm : ∀ x, virialDefect wm wm' c mm x = virialDefect w₀ w₀' c m₀ x + t * δm x)
    (ha : ∀ x ∈ boxSet (n + 1) lo hi, |virialDefect w₀ w₀' c m₀ x| ≤ a)
    (hap : ∀ x ∈ boxSet (n + 1) lo hi, |δp x| ≤ a₁)
    (ham : ∀ x ∈ boxSet (n + 1) lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet (n + 1) lo hi, |Up x| ≤ b)
    (hbm : ∀ x ∈ boxSet (n + 1) lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (hep : boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) Up = 0)
    (hem : boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) Um = 0)
    (h₂ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) U₂| ≤ c₂)
    (hp₃ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀)
      (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀)
      (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) δp Up| ≤ c₄)
    (hm₄ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) φ₂| ≤ m₂) :
    |excessSecondDiff (n + 1) lo hi wm w₀ wp mm m₀ mp κ| ≤
      |faceDefect lo hi κ wp c + faceDefect lo hi κ wm c - 2 * faceDefect lo hi κ w₀ c| /
          (2 * κ) +
        ((c₂ + c₃ + m₂ + 2 * c₄) * t ^ 2 + (768 * a * b ^ 3 + 192 * a₁ * b ^ 2) * t ^ 3) / 2 :=
  excess_energy_second_difference_moving_centred_le h hκ h₀ h₀' hp hp' hm hm' c m₀ mp mm kp km
    hδp hδm hφ₂ hUp hUm hU₂ ht hb htb hwp hwm hvp hvm ha hap ham
    hbp hbm hsum hδsum hep hem h₂ hp₃ hm₃ hp₄ hm₄ hm₂

end

end Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
