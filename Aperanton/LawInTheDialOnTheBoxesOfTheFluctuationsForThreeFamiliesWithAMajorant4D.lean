/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D
/-!
# The law in the dial on the boxes of the fluctuations for three families, with a majorant

Namespace `Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D`.

## What it binds

The second difference `freeSecondDiffFam` of the free energies of three families of potentials
in a dial and the second difference `meanSecondDiff3` of three box means (root 2057), the law
in the dial with no derivative for three pairs of potentials
(`abs_freeSecondDiff_dilation_sub_le`, root 2060), and the chain of small steps, the step
`dial_step_le` and the small tilt of a box law of root 2064.

## What it proves

1. `abs_sub_le_of_small_dilations_of_majorant`: A CHAIN OF SMALL DILATIONS WITH A MAJORANT. If
   `|g (μ ^ 2 κ) - g κ| ≤ Ψ κ - Ψ (μ ^ 2 κ) + (μ - 1) ^ 2 B` for every `1 ≤ μ ≤ μ₀` inside
   `[κ₀, κ₁]`, then `|g κ₁ - g κ₀| ≤ Ψ κ₀ - Ψ κ₁`. `sqrt_dial_step_le`: the step
   `(μ - 1) (A / sqrt κ)` is at most the difference of `μ₀ A / sqrt κ` at the two dials.
2. `famDefect`, `natFreeSecondDiffFam`, `abs_natFreeSecondDiffFam_step_le`: for a family `Φ`
   of potentials in a dial, the centred dilation defect
   `Φ κ (μ x) - Φ (μ ^ 2 κ) x - (Φ κ 0 - Φ (μ ^ 2 κ) 0)`, and `natFreeSecondDiffFam`, the
   second difference of the free energies of three families at the dial `κ` on the box of the
   radius `R / sqrt κ` less the second difference of their values at the centre. One dilation
   carries the dial `κ` to `μ ^ 2 κ` within a bound of the second difference of the box means
   of the three defects along the tilt.
3. `abs_natFreeSecondDiffFam_sub_le_of_chart_laws`: THE LAW IN THE DIAL FOR THREE FAMILIES FROM
   THE CHART LAWS ALONE. If at every dial of the chain the second difference of the box means
   of the three defects under the three laws `Φ (μ ^ 2 κ)` is at most
   `Ψ κ - Ψ (μ ^ 2 κ) + (μ - 1) ^ 2 B` and the defects are at most `(μ - 1) K` on the box, with
   `(μ₀ - 1) K ≤ 1 / 8`, then
   `|natFreeSecondDiffFam κ₁ - natFreeSecondDiffFam κ₀| ≤ Ψ κ₀ - Ψ κ₁`.
4. `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv`,
   `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt`: the same with the bounds
   `(μ - 1) (A / κ)` and `(μ - 1) (A / sqrt κ)` of the chart laws: the conclusions
   `μ₀ ^ 2 (A / 2) (1 / κ₀ - 1 / κ₁)` and `μ₀ A (1 / sqrt κ₀ - 1 / sqrt κ₁)`.
5. `abs_sub_le_of_tendsto_of_majorant`: if `|g κ₁ - g κ₀| ≤ Ψ κ₀ - Ψ κ₁` for every
   `κ₁ ≥ κ₀`, `Ψ` tends to zero and `g` tends to `G`, then `|G - g κ₀| ≤ Ψ κ₀`.

## Its place

Root 2064 holds the law for the potentials `κ w` of three fixed energies. The chart potential
of the stapled block step at a coupling is the coupling times the fibre energy plus the
logarithm of the normaliser of the kernel, which reads the coupling through the sharpness and
is not linear in it, plus the Jacobian of the chart, which does not read it: a family in the
dial. Here the law is for any three families, with the values at the centre of the chart in
the place of the levels, and with a majorant of any form: a bound of the chart laws of the
order `(μ - 1) / sqrt κ`, which bounds of covariances by Lipschitz constants give, has the
error of the share of the order `κ ^ (-3/2)`, whose sum over the rungs of a ladder is finite.
It works towards the premises `hlin` and `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension; `0 < κ₀ ≤ κ₁`, `1 < μ₀`, `R > 0`; families of continuous potentials.
-/

set_option autoImplicit false

namespace Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D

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
open Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D
open Aperanton.ChainOfSmallDilationsAndTheLawInTheDialFromTheChartLawsAlone4D

noncomputable section

variable {D : ℕ}

/-! ## Section 1. A chain of small dilations with a majorant -/

/-- **A chain of small dilations with a majorant.** If `|g (μ ^ 2 κ) - g κ|` is at most
    `Ψ κ - Ψ (μ ^ 2 κ) + (μ - 1) ^ 2 B` for every `1 ≤ μ ≤ μ₀` with `κ₀ ≤ κ` and
    `μ ^ 2 κ ≤ κ₁`, then `|g κ₁ - g κ₀| ≤ Ψ κ₀ - Ψ κ₁`. -/
theorem abs_sub_le_of_small_dilations_of_majorant {g Ψ : ℝ → ℝ} {κ₀ κ₁ μ₀ B : ℝ}
    (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hB : 0 ≤ B)
    (hstep : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |g (μ ^ 2 * κ) - g κ| ≤ Ψ κ - Ψ (μ ^ 2 * κ) + (μ - 1) ^ 2 * B) :
    |g κ₁ - g κ₀| ≤ Ψ κ₀ - Ψ κ₁ := by
  have h1 : 0 < κ₁ := lt_of_lt_of_le h0 h01
  have hlog : Real.log κ₀ / 2 ≤ Real.log κ₁ / 2 := by
    have h2 := Real.log_le_log h0 h01
    linarith
  have e0 : Real.exp (2 * (Real.log κ₀ / 2)) = κ₀ := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log h0]
  have e1 : Real.exp (2 * (Real.log κ₁ / 2)) = κ₁ := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log h1]
  have key : |g (Real.exp (2 * (Real.log κ₁ / 2))) - g (Real.exp (2 * (Real.log κ₀ / 2)))| ≤
      Ψ (Real.exp (2 * (Real.log κ₀ / 2))) - Ψ (Real.exp (2 * (Real.log κ₁ / 2))) := by
    refine abs_sub_le_of_small_steps (f := fun u ↦ g (Real.exp (2 * u)))
      (Φ := fun u ↦ Ψ (Real.exp (2 * u))) (B := μ₀ ^ 2 * B) hlog (Real.log_pos hμ₀) ?_
    intro u h hu hh hh0 hle
    have hκu : κ₀ ≤ Real.exp (2 * u) := by
      have h3 : Real.log κ₀ ≤ 2 * u := by linarith
      calc κ₀ = Real.exp (Real.log κ₀) := (Real.exp_log h0).symm
        _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr h3
    have hμ1 : 1 ≤ Real.exp h := Real.one_le_exp hh
    have hμ2 : Real.exp h ≤ μ₀ := by
      calc Real.exp h ≤ Real.exp (Real.log μ₀) := Real.exp_le_exp.mpr hh0
        _ = μ₀ := Real.exp_log (lt_trans one_pos hμ₀)
    have eμ : Real.exp h ^ 2 * Real.exp (2 * u) = Real.exp (2 * (u + h)) := by
      rw [← Real.exp_nat_mul h 2, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hκ1 : Real.exp h ^ 2 * Real.exp (2 * u) ≤ κ₁ := by
      rw [eμ]
      have h3 : 2 * (u + h) ≤ Real.log κ₁ := by linarith
      calc Real.exp (2 * (u + h)) ≤ Real.exp (Real.log κ₁) := Real.exp_le_exp.mpr h3
        _ = κ₁ := Real.exp_log h1
    have st := hstep (Real.exp (2 * u)) (Real.exp h) hκu hμ1 hμ2 hκ1
    rw [eμ] at st
    have hsub : Real.exp h - 1 ≤ h * μ₀ := by
      have a1 := Real.add_one_le_exp (-h)
      have a2 : Real.exp h * Real.exp (-h) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have a3 : Real.exp h * (-h + 1) ≤ 1 := by
        calc Real.exp h * (-h + 1) ≤ Real.exp h * Real.exp (-h) :=
              mul_le_mul_of_nonneg_left a1 (Real.exp_pos h).le
          _ = 1 := a2
      have a4 : h * Real.exp h ≤ h * μ₀ := mul_le_mul_of_nonneg_left hμ2 hh
      linarith
    have hsq : (Real.exp h - 1) ^ 2 ≤ (h * μ₀) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hμ1) hsub 2
    have hB2 : (Real.exp h - 1) ^ 2 * B ≤ h ^ 2 * (μ₀ ^ 2 * B) := by
      calc (Real.exp h - 1) ^ 2 * B ≤ (h * μ₀) ^ 2 * B := mul_le_mul_of_nonneg_right hsq hB
        _ = h ^ 2 * (μ₀ ^ 2 * B) := by ring
    linarith
  rw [e0, e1] at key
  exact key

/-- **One step of a dilation against the difference of the inverse roots of the dials.** -/
theorem sqrt_dial_step_le {μ μ₀ κ A : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hκ : 0 < κ)
    (hA : 0 ≤ A) :
    (μ - 1) * (A / Real.sqrt κ) ≤
      μ₀ * A / Real.sqrt κ - μ₀ * A / Real.sqrt (μ ^ 2 * κ) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsq : Real.sqrt (μ ^ 2 * κ) = μ * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ0.le]
  have hX : 0 ≤ A / Real.sqrt κ := div_nonneg hA hs.le
  have ht : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ0.ne'
  have ht1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have e : μ₀ * A / Real.sqrt κ - μ₀ * A / (μ * Real.sqrt κ) =
      A / Real.sqrt κ * (μ₀ * (1 - μ⁻¹)) := by ring
  rw [hsq, e, mul_comm (μ - 1) (A / Real.sqrt κ)]
  refine mul_le_mul_of_nonneg_left ?_ hX
  have h2 : μ * (1 - μ⁻¹) ≤ μ₀ * (1 - μ⁻¹) :=
    mul_le_mul_of_nonneg_right hμ₀ (sub_nonneg.mpr ht1)
  have h3 : μ * (1 - μ⁻¹) = μ - 1 := by
    have e2 : μ * (1 - μ⁻¹) = μ - μ⁻¹ * μ := by ring
    rw [e2, ht]
  rw [h3] at h2
  exact h2

/-! ## Section 2. Three families of potentials on the boxes of the fluctuations -/

/-- The centred dilation defect of a family `Φ` of potentials in a dial, at the dial `κ` and
    the dilation `μ`: `Φ κ (μ x) - Φ (μ ^ 2 κ) x`, less its value at the centre. -/
def famDefect (Φ : ℝ → (Fin D → ℝ) → ℝ) (κ μ : ℝ) (x : Fin D → ℝ) : ℝ :=
  Φ κ (μ • x) - Φ (μ ^ 2 * κ) x - (Φ κ 0 - Φ (μ ^ 2 * κ) 0)

/-- The centred dilation defect of a family of continuous potentials is continuous. -/
theorem continuous_famDefect {Φ : ℝ → (Fin D → ℝ) → ℝ} (hΦ : ∀ k, Continuous (Φ k))
    (κ μ : ℝ) : Continuous (famDefect Φ κ μ) := by
  change Continuous fun x : Fin D → ℝ ↦
    Φ κ (μ • x) - Φ (μ ^ 2 * κ) x - (Φ κ 0 - Φ (μ ^ 2 * κ) 0)
  exact (((hΦ κ).comp (continuous_const_smul μ)).sub (hΦ (μ ^ 2 * κ))).sub continuous_const

/-- The second difference of the free energies of three families at the dial `κ` on the box
    of the radius `R / sqrt κ`, less the second difference of their values at the centre. -/
def natFreeSecondDiffFam (D : ℕ) (R : ℝ) (Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ) (κ : ℝ) : ℝ :=
  freeSecondDiffFam D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) Φm Φ₀ Φp κ -
    (Φp κ 0 + Φm κ 0 - 2 * Φ₀ κ 0)

/-- **One dilation on the boxes of the fluctuations, for three families.** For `μ > 0`,
    `κ > 0`, `R > 0`: if at every `τ` of `[0, 1]` the second difference of the box means of the
    three centred dilation defects under the laws `Φ (μ ^ 2 κ) + τ (defect)` on the box of the
    radius `R / sqrt (μ ^ 2 κ)` is at most `e`, then `natFreeSecondDiffFam` at the dials
    `μ ^ 2 κ` and `κ` differ by at most `e`. -/
theorem abs_natFreeSecondDiffFam_step_le {μ κ R : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hR : 0 < R)
    {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} (hΦm : ∀ k, Continuous (Φm k))
    (hΦ₀ : ∀ k, Continuous (Φ₀ k)) (hΦp : ∀ k, Continuous (Φp k)) {e : ℝ}
    (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (fun x ↦ Φm (μ ^ 2 * κ) x + τ * famDefect Φm κ μ x)
        (fun x ↦ Φ₀ (μ ^ 2 * κ) x + τ * famDefect Φ₀ κ μ x)
        (fun x ↦ Φp (μ ^ 2 * κ) x + τ * famDefect Φp κ μ x)
        (famDefect Φm κ μ) (famDefect Φ₀ κ μ) (famDefect Φp κ μ)| ≤ e) :
    |natFreeSecondDiffFam D R Φm Φ₀ Φp (μ ^ 2 * κ) -
        natFreeSecondDiffFam D R Φm Φ₀ Φp κ| ≤ e := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsq : Real.sqrt (μ ^ 2 * κ) = μ * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) := by
    rw [hsq]
    exact div_pos hR (mul_pos hμ hs)
  have hμr : μ * (R / Real.sqrt (μ ^ 2 * κ)) = R / Real.sqrt κ := by
    rw [hsq, ← mul_div_assoc, mul_div_mul_left _ _ hμ.ne']
  have cL : ∀ {Φ : ℝ → (Fin D → ℝ) → ℝ}, (∀ k, Continuous (Φ k)) → ∀ τ : ℝ,
      Continuous fun x : Fin D → ℝ ↦ Φ (μ ^ 2 * κ) x + τ * famDefect Φ κ μ x :=
    fun hΦ τ ↦ (hΦ (μ ^ 2 * κ)).add (continuous_const.mul (continuous_famDefect hΦ κ μ))
  have key := abs_freeSecondDiff_dilation_sub_le (D := D) hμ hr (hΦm κ) (hΦ₀ κ) (hΦp κ)
    (hΦm (μ ^ 2 * κ)) (hΦ₀ (μ ^ 2 * κ)) (hΦp (μ ^ 2 * κ))
    (s := (Φp κ 0 - Φp (μ ^ 2 * κ) 0) + (Φm κ 0 - Φm (μ ^ 2 * κ) 0) -
      2 * (Φ₀ κ 0 - Φ₀ (μ ^ 2 * κ) 0)) (e := e) ?_
  · rw [hμr] at key
    unfold natFreeSecondDiffFam freeSecondDiffFam
    refine le_of_eq_of_le ?_ key
    rw [← abs_neg]
    congr 1
    ring
  · intro τ hτ
    have eL : ∀ Φ : ℝ → (Fin D → ℝ) → ℝ,
        (fun x : Fin D → ℝ ↦ Φ (μ ^ 2 * κ) x + τ * (Φ κ (μ • x) - Φ (μ ^ 2 * κ) x)) =
          fun x ↦ (Φ (μ ^ 2 * κ) x + τ * famDefect Φ κ μ x) +
            τ * (Φ κ 0 - Φ (μ ^ 2 * κ) 0) := fun Φ ↦ by
      funext x
      unfold famDefect
      ring
    have eT : ∀ Φ : ℝ → (Fin D → ℝ) → ℝ,
        (fun x : Fin D → ℝ ↦ Φ κ (μ • x) - Φ (μ ^ 2 * κ) x) =
          fun x ↦ famDefect Φ κ μ x + (Φ κ 0 - Φ (μ ^ 2 * κ) 0) := fun Φ ↦ by
      funext x
      unfold famDefect
      ring
    rw [eL Φm, eL Φ₀, eL Φp, eT Φm, eT Φ₀, eT Φp,
      meanSecondDiff3_shift (neg_lt_self hr) (cL hΦm τ) (cL hΦ₀ τ) (cL hΦp τ)
        (continuous_famDefect hΦm κ μ) (continuous_famDefect hΦ₀ κ μ)
        (continuous_famDefect hΦp κ μ)]
    refine le_of_eq_of_le (congrArg (fun z : ℝ ↦ |z|) ?_) (hε τ hτ)
    ring

/-! ## Section 3. The law in the dial for three families from the chart laws alone -/

/-- **THE LAW IN THE DIAL FOR THREE FAMILIES FROM THE CHART LAWS ALONE.** For `0 < κ₀ ≤ κ₁`,
    `1 < μ₀`, `R > 0`, `B ≥ 0`, `K ≥ 0` with `(μ₀ - 1) K ≤ 1 / 8` and three families of
    continuous potentials: if for every `κ₀ ≤ κ` and `1 ≤ μ ≤ μ₀` with `μ ^ 2 κ ≤ κ₁`, on the
    box of the radius `R / sqrt (μ ^ 2 κ)`, the second difference of the box means of the three
    centred dilation defects under the three laws `Φ (μ ^ 2 κ)` is at most
    `Ψ κ - Ψ (μ ^ 2 κ) + (μ - 1) ^ 2 B` and the three defects are at most `(μ - 1) K`, then
    `|natFreeSecondDiffFam κ₁ - natFreeSecondDiffFam κ₀| ≤ Ψ κ₀ - Ψ κ₁`. -/
theorem abs_natFreeSecondDiffFam_sub_le_of_chart_laws {Ψ : ℝ → ℝ} {κ₀ κ₁ μ₀ R B K : ℝ}
    (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hR : 0 < R) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hK8 : (μ₀ - 1) * K ≤ 1 / 8)
    {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} (hΦm : ∀ k, Continuous (Φm k))
    (hΦ₀ : ∀ k, Continuous (Φ₀ k)) (hΦp : ∀ k, Continuous (Φp k))
    (hchart : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (Φm (μ ^ 2 * κ)) (Φ₀ (μ ^ 2 * κ)) (Φp (μ ^ 2 * κ))
        (famDefect Φm κ μ) (famDefect Φ₀ κ μ) (famDefect Φp κ μ)| ≤
        Ψ κ - Ψ (μ ^ 2 * κ) + (μ - 1) ^ 2 * B)
    (hsup : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φm κ μ x| ≤ (μ - 1) * K ∧ |famDefect Φ₀ κ μ x| ≤ (μ - 1) * K ∧
          |famDefect Φp κ μ x| ≤ (μ - 1) * K) :
    |natFreeSecondDiffFam D R Φm Φ₀ Φp κ₁ - natFreeSecondDiffFam D R Φm Φ₀ Φp κ₀| ≤
      Ψ κ₀ - Ψ κ₁ := by
  have hK2 : (0 : ℝ) ≤ 96 * K ^ 2 := by positivity
  have hB' : (0 : ℝ) ≤ B + 96 * K ^ 2 := add_nonneg hB hK2
  refine abs_sub_le_of_small_dilations_of_majorant
    (g := natFreeSecondDiffFam D R Φm Φ₀ Φp) (B := B + 96 * K ^ 2) h0 h01 hμ₀ hB' ?_
  intro κ μ hκ hμ hμ' hle
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  have hκ0 : 0 < κ := lt_of_lt_of_le h0 hκ
  refine abs_natFreeSecondDiffFam_step_le hμ0 hκ0 hR hΦm hΦ₀ hΦp ?_
  intro τ hτ
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) :=
    div_pos hR (Real.sqrt_pos.mpr (mul_pos (pow_pos hμ0 2) hκ0))
  have hμμ : μ - 1 ≤ μ₀ - 1 := by linarith
  have hb8 : (μ - 1) * K ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hμμ hK).trans hK8
  have hs := hsup κ μ hκ hμ hμ' hle
  have tilt := abs_meanSecondDiff3_tilt_sub_le (D := D) (neg_lt_self hr)
    (Qm := Φm (μ ^ 2 * κ)) (Q₀ := Φ₀ (μ ^ 2 * κ)) (Qp := Φp (μ ^ 2 * κ))
    (hΦm (μ ^ 2 * κ)) (hΦ₀ (μ ^ 2 * κ)) (hΦp (μ ^ 2 * κ))
    (continuous_famDefect hΦm κ μ) (continuous_famDefect hΦ₀ κ μ)
    (continuous_famDefect hΦp κ μ) hτ (fun x hx ↦ (hs x hx).1)
    (fun x hx ↦ (hs x hx).2.1) (fun x hx ↦ (hs x hx).2.2) hb8
  have ch := hchart κ μ hκ hμ hμ' hle
  have e : 96 * ((μ - 1) * K) ^ 2 = (μ - 1) ^ 2 * (96 * K ^ 2) := by ring
  rw [e] at tilt
  rw [abs_le] at tilt ch ⊢
  constructor <;> linarith [tilt.1, tilt.2, ch.1, ch.2]

/-- **The law for three families with the bound `(μ - 1) (A / κ)` of the chart laws.** The
    conclusion is `μ₀ ^ 2 (A / 2) / κ₀ - μ₀ ^ 2 (A / 2) / κ₁`. -/
theorem abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv {κ₀ κ₁ μ₀ R A B K : ℝ}
    (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hK8 : (μ₀ - 1) * K ≤ 1 / 8)
    {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} (hΦm : ∀ k, Continuous (Φm k))
    (hΦ₀ : ∀ k, Continuous (Φ₀ k)) (hΦp : ∀ k, Continuous (Φp k))
    (hchart : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (Φm (μ ^ 2 * κ)) (Φ₀ (μ ^ 2 * κ)) (Φp (μ ^ 2 * κ))
        (famDefect Φm κ μ) (famDefect Φ₀ κ μ) (famDefect Φp κ μ)| ≤
        (μ - 1) * (A / κ) + (μ - 1) ^ 2 * B)
    (hsup : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φm κ μ x| ≤ (μ - 1) * K ∧ |famDefect Φ₀ κ μ x| ≤ (μ - 1) * K ∧
          |famDefect Φp κ μ x| ≤ (μ - 1) * K) :
    |natFreeSecondDiffFam D R Φm Φ₀ Φp κ₁ - natFreeSecondDiffFam D R Φm Φ₀ Φp κ₀| ≤
      μ₀ ^ 2 * (A / 2) / κ₀ - μ₀ ^ 2 * (A / 2) / κ₁ := by
  refine abs_natFreeSecondDiffFam_sub_le_of_chart_laws (Ψ := fun k ↦ μ₀ ^ 2 * (A / 2) / k)
    h0 h01 hμ₀ hR hB hK hK8 hΦm hΦ₀ hΦp ?_ hsup
  intro κ μ hκ hμ hμ' hle
  have d1 := dial_step_le hμ hμ' (lt_of_lt_of_le h0 hκ) hA
  have ch := hchart κ μ hκ hμ hμ' hle
  linarith

/-- **The law for three families with the bound `(μ - 1) (A / sqrt κ)` of the chart laws.**
    The conclusion is `μ₀ A / sqrt κ₀ - μ₀ A / sqrt κ₁`. -/
theorem abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt {κ₀ κ₁ μ₀ R A B K : ℝ}
    (h0 : 0 < κ₀) (h01 : κ₀ ≤ κ₁) (hμ₀ : 1 < μ₀) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hK8 : (μ₀ - 1) * K ≤ 1 / 8)
    {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} (hΦm : ∀ k, Continuous (Φm k))
    (hΦ₀ : ∀ k, Continuous (Φ₀ k)) (hΦp : ∀ k, Continuous (Φp k))
    (hchart : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      |meanSecondDiff3 D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
        (Φm (μ ^ 2 * κ)) (Φ₀ (μ ^ 2 * κ)) (Φp (μ ^ 2 * κ))
        (famDefect Φm κ μ) (famDefect Φ₀ κ μ) (famDefect Φp κ μ)| ≤
        (μ - 1) * (A / Real.sqrt κ) + (μ - 1) ^ 2 * B)
    (hsup : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ → μ ^ 2 * κ ≤ κ₁ →
      ∀ x ∈ boxSet D (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect Φm κ μ x| ≤ (μ - 1) * K ∧ |famDefect Φ₀ κ μ x| ≤ (μ - 1) * K ∧
          |famDefect Φp κ μ x| ≤ (μ - 1) * K) :
    |natFreeSecondDiffFam D R Φm Φ₀ Φp κ₁ - natFreeSecondDiffFam D R Φm Φ₀ Φp κ₀| ≤
      μ₀ * A / Real.sqrt κ₀ - μ₀ * A / Real.sqrt κ₁ := by
  refine abs_natFreeSecondDiffFam_sub_le_of_chart_laws (Ψ := fun k ↦ μ₀ * A / Real.sqrt k)
    h0 h01 hμ₀ hR hB hK hK8 hΦm hΦ₀ hΦp ?_ hsup
  intro κ μ hκ hμ hμ' hle
  have d1 := sqrt_dial_step_le hμ hμ' (lt_of_lt_of_le h0 hκ) hA
  have ch := hchart κ μ hκ hμ hμ' hle
  linarith

/-! ## Section 4. The limit of the chain -/

/-- **The limit of a chain with a majorant.** If `|g κ₁ - g κ₀| ≤ Ψ κ₀ - Ψ κ₁` for every
    `κ₁ ≥ κ₀`, `Ψ` tends to zero and `g` tends to `G` at infinity, then
    `|G - g κ₀| ≤ Ψ κ₀`. -/
theorem abs_sub_le_of_tendsto_of_majorant {g Ψ : ℝ → ℝ} {κ₀ G : ℝ}
    (hg : ∀ κ₁ : ℝ, κ₀ ≤ κ₁ → |g κ₁ - g κ₀| ≤ Ψ κ₀ - Ψ κ₁)
    (hΨ : Filter.Tendsto Ψ Filter.atTop (nhds 0))
    (hG : Filter.Tendsto g Filter.atTop (nhds G)) : |G - g κ₀| ≤ Ψ κ₀ := by
  have h1 : Filter.Tendsto (fun κ₁ ↦ |g κ₁ - g κ₀|) Filter.atTop (nhds |G - g κ₀|) :=
    (hG.sub_const (g κ₀)).abs
  have h2 : Filter.Tendsto (fun κ₁ ↦ Ψ κ₀ - Ψ κ₁) Filter.atTop (nhds (Ψ κ₀ - 0)) :=
    tendsto_const_nhds.sub hΨ
  rw [sub_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2
    ((Filter.eventually_ge_atTop κ₀).mono fun κ₁ hκ₁ ↦ hg κ₁ hκ₁)

end

end Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
