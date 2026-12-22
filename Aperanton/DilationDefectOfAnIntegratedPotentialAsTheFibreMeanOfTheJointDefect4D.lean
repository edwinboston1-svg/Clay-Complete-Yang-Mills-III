/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
/-!
# The dilation defect of an integrated potential is the fibre mean of the joint defect

Namespace `Aperanton.DilationDefectOfAnIntegratedPotentialAsTheFibreMeanOfTheJointDefect4D`.

## What it binds

The free energy `boxFreeEnergy` and the mean `boxProbExpect` of a box law, the derivative of
the free energy along a tilt (root 2054), the dilation of a box (root 2060), the small tilt of
a box law (root 2064) and the centred dilation defect `famDefect` of a family of potentials in
a dial (root 2066).

## What it proves

1. `abs_boxFreeEnergy_add_sub_sub_mean_le`: THE FREE ENERGY OF A BOX UNDER A SMALL TILT, TO THE
   FIRST ORDER. For continuous `Q`, `T` with `|T| ≤ b ≤ 1 / 8` on the box, the free energy of
   `Q + T` is that of `Q` plus the box mean of `T` under `Q`, up to `24 b ^ 2`.
2. `intPot`, `jointDefect`, `continuous_jointDefect`, `abs_intPot_dilation_sub_le`: THE DILATION
   OF AN INTEGRATED POTENTIAL. For a fibre potential `Ψ κ z x` (dial `κ`, fibre variable `z`,
   parameter `x`), `intPot` is the free energy in `z` at the dial `κ` on the box of the radius
   `R / sqrt κ`, a potential of `x`, and `jointDefect` is
   `Ψ κ (μ z) (μ x) - Ψ (μ ^ 2 κ) z x`. Then
   `intPot κ (μ x) - intPot (μ ^ 2 κ) x` is `- Dz log μ` plus the mean of the joint defect
   under the fibre law of `Ψ (μ ^ 2 κ) . x`, up to `24 b ^ 2`, `b ≤ 1 / 8` a bound of the joint
   defect on the fibre box.
3. `abs_famDefect_intPot_sub_le`, `abs_famDefect_intPot_le`: THE CENTRED DILATION DEFECT OF THE
   INTEGRATED POTENTIAL is the fibre mean of the joint defect at `x` less the one at the
   centre, up to `48 b ^ 2`; it is at most `2 b + 48 b ^ 2`.

## Its place

The weight of a level of a ladder of block steps below the top is the fibre integral of the
level above it: its chart potential holds an integrated potential. The law in the dial of
root 2066 asks of a family of potentials (a) a supremum of its centred dilation defect, of the
first order in `μ - 1`, and (b) a second difference of the means of that defect under the
chart laws. By statement 3 both pass through one integration: the defect of the integrated
potential is the fibre mean of the joint defect of the potential that was integrated, and the
error is the square of a supremum, which the chain of small dilations pays. So the
hypotheses of the law at a level below the top are statements on the joint dilation defect
of the explicit terms of the levels above it. It works towards the premises `hlin` and `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension of the fibre and of the parameter; `μ > 0`, `κ > 0`, `R > 0`; fibre potentials
continuous in the fibre variable.
-/

set_option autoImplicit false

namespace Aperanton.DilationDefectOfAnIntegratedPotentialAsTheFibreMeanOfTheJointDefect4D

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
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D

noncomputable section

variable {D Dz : ℕ}

/-! ## Section 1. The free energy of a box under a small tilt, to the first order -/

/-- **The free energy of a box under a small tilt, to the first order.** For continuous `Q`,
    `T` with `|T| ≤ b ≤ 1 / 8` on the box: the free energy of `Q + T` is that of `Q` plus the
    box mean of `T` under `Q`, up to `24 b ^ 2`. -/
theorem abs_boxFreeEnergy_add_sub_sub_mean_le {lo hi : ℝ} (h : lo < hi)
    {Q T : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hT : Continuous T) {b : ℝ}
    (hb : ∀ x ∈ boxSet D lo hi, |T x| ≤ b) (hb8 : b ≤ 1 / 8) :
    |boxFreeEnergy D lo hi (fun x ↦ Q x + T x) - boxFreeEnergy D lo hi Q -
        boxProbExpect D lo hi Q T| ≤ 24 * b ^ 2 := by
  have hF : ∀ k ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ boxFreeEnergy D lo hi (fun x ↦ Q x + s * T x))
        (boxProbExpect D lo hi (fun x ↦ Q x + k * T x) T) k := fun k _ ↦
    hasDerivAt_boxFreeEnergy_tilt h hQ hT k
  have hbd : ∀ k ∈ Set.Icc (0 : ℝ) 1,
      |boxProbExpect D lo hi (fun x ↦ Q x + k * T x) T - boxProbExpect D lo hi Q T| ≤
        24 * b ^ 2 := fun k hk ↦ by
    have h1 := abs_boxProbExpect_add_tilt_sub_le h hQ hT hT hk hb hb hb8
    have e : 24 * b * b = 24 * b ^ 2 := by ring
    rw [e] at h1
    exact h1
  have key : |boxFreeEnergy D lo hi (fun x ↦ Q x + (1 : ℝ) * T x) -
        boxFreeEnergy D lo hi (fun x ↦ Q x + (0 : ℝ) * T x) -
        boxProbExpect D lo hi Q T * (1 - 0)| ≤ 24 * b ^ 2 * (1 - 0) :=
    abs_increment_sub_mul_le_of_le
      (F := fun s : ℝ ↦ boxFreeEnergy D lo hi (fun x ↦ Q x + s * T x))
      (F' := fun k : ℝ ↦ boxProbExpect D lo hi (fun x ↦ Q x + k * T x) T) zero_le_one hF hbd
  have e1 : (fun x : Fin D → ℝ ↦ Q x + (1 : ℝ) * T x) = fun x ↦ Q x + T x := by
    funext x
    rw [one_mul]
  have e0 : (fun x : Fin D → ℝ ↦ Q x + (0 : ℝ) * T x) = Q := by
    funext x
    rw [zero_mul, add_zero]
  rw [e1, e0, sub_zero, mul_one, mul_one] at key
  exact key

/-! ## Section 2. The dilation of an integrated potential -/

/-- The potential of a parameter `x` that is left when the fibre variable `z` is integrated at
    the dial `κ` on the box of the radius `R / sqrt κ`. -/
def intPot (Dz : ℕ) (R : ℝ) (Ψ : ℝ → (Fin Dz → ℝ) → (Fin D → ℝ) → ℝ) (κ : ℝ)
    (x : Fin D → ℝ) : ℝ :=
  boxFreeEnergy Dz (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun z ↦ Ψ κ z x)

/-- The joint dilation defect of a fibre potential at the dial `κ` and the dilation `μ`:
    `Ψ κ (μ z) (μ x) - Ψ (μ ^ 2 κ) z x`. -/
def jointDefect (Ψ : ℝ → (Fin Dz → ℝ) → (Fin D → ℝ) → ℝ) (κ μ : ℝ) (x : Fin D → ℝ)
    (z : Fin Dz → ℝ) : ℝ :=
  Ψ κ (μ • z) (μ • x) - Ψ (μ ^ 2 * κ) z x

/-- The joint dilation defect is continuous in the fibre variable. -/
theorem continuous_jointDefect {Ψ : ℝ → (Fin Dz → ℝ) → (Fin D → ℝ) → ℝ}
    (hΨ : ∀ (k : ℝ) (x : Fin D → ℝ), Continuous fun z ↦ Ψ k z x) (κ μ : ℝ)
    (x : Fin D → ℝ) : Continuous (jointDefect Ψ κ μ x) := by
  change Continuous fun z : Fin Dz → ℝ ↦ Ψ κ (μ • z) (μ • x) - Ψ (μ ^ 2 * κ) z x
  exact ((hΨ κ (μ • x)).comp (continuous_const_smul μ)).sub (hΨ (μ ^ 2 * κ) x)

/-- **THE DILATION OF AN INTEGRATED POTENTIAL.** For `μ > 0`, `κ > 0`, `R > 0`, a fibre
    potential continuous in the fibre variable and a parameter `x`: if the joint dilation
    defect at `x` is at most `b ≤ 1 / 8` on the fibre box of the radius `R / sqrt (μ ^ 2 κ)`,
    then `intPot κ (μ x) - intPot (μ ^ 2 κ) x + Dz log μ` is the mean of the joint defect under
    the fibre law of `Ψ (μ ^ 2 κ) . x` on that box, up to `24 b ^ 2`. -/
theorem abs_intPot_dilation_sub_le {μ κ R : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hR : 0 < R)
    {Ψ : ℝ → (Fin Dz → ℝ) → (Fin D → ℝ) → ℝ}
    (hΨ : ∀ (k : ℝ) (x : Fin D → ℝ), Continuous fun z ↦ Ψ k z x) (x : Fin D → ℝ) {b : ℝ}
    (hb : ∀ z ∈ boxSet Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
      |jointDefect Ψ κ μ x z| ≤ b) (hb8 : b ≤ 1 / 8) :
    |intPot Dz R Ψ κ (μ • x) - intPot Dz R Ψ (μ ^ 2 * κ) x + (Dz : ℝ) * Real.log μ -
        boxProbExpect Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
          (fun z ↦ Ψ (μ ^ 2 * κ) z x) (jointDefect Ψ κ μ x)| ≤ 24 * b ^ 2 := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsq : Real.sqrt (μ ^ 2 * κ) = μ * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) := by
    rw [hsq]
    exact div_pos hR (mul_pos hμ hs)
  have hμr : μ * (R / Real.sqrt (μ ^ 2 * κ)) = R / Real.sqrt κ := by
    rw [hsq, ← mul_div_assoc, mul_div_mul_left _ _ hμ.ne']
  have key := abs_boxFreeEnergy_add_sub_sub_mean_le (D := Dz) (neg_lt_self hr)
    (hΨ (μ ^ 2 * κ) x) (continuous_jointDefect hΨ κ μ x) hb hb8
  have e : (fun z : Fin Dz → ℝ ↦ Ψ (μ ^ 2 * κ) z x + jointDefect Ψ κ μ x z) =
      fun z ↦ Ψ κ (μ • z) (μ • x) := by
    funext z
    unfold jointDefect
    ring
  have hc := boxFreeEnergy_comp_smul (D := Dz) hμ hr (hΨ κ (μ • x))
  rw [e, hc, hμr] at key
  unfold intPot
  refine le_of_eq_of_le (congrArg (fun y : ℝ ↦ |y|) ?_) key
  ring

/-! ## Section 3. The centred dilation defect of the integrated potential -/

/-- **THE CENTRED DILATION DEFECT OF AN INTEGRATED POTENTIAL IS THE FIBRE MEAN OF THE JOINT
    DEFECT.** If the joint dilation defects at `x` and at the centre are at most `b ≤ 1 / 8`
    on the fibre box, the centred dilation defect of `intPot` at `x` is the fibre mean of the
    joint defect at `x` less the one at the centre, up to `48 b ^ 2`. -/
theorem abs_famDefect_intPot_sub_le {μ κ R : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hR : 0 < R)
    {Ψ : ℝ → (Fin Dz → ℝ) → (Fin D → ℝ) → ℝ}
    (hΨ : ∀ (k : ℝ) (x : Fin D → ℝ), Continuous fun z ↦ Ψ k z x) (x : Fin D → ℝ) {b : ℝ}
    (hb : ∀ z ∈ boxSet Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
      |jointDefect Ψ κ μ x z| ≤ b)
    (hb0 : ∀ z ∈ boxSet Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
      |jointDefect Ψ κ μ 0 z| ≤ b) (hb8 : b ≤ 1 / 8) :
    |famDefect (intPot Dz R Ψ) κ μ x -
        (boxProbExpect Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
            (fun z ↦ Ψ (μ ^ 2 * κ) z x) (jointDefect Ψ κ μ x) -
          boxProbExpect Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
            (fun z ↦ Ψ (μ ^ 2 * κ) z 0) (jointDefect Ψ κ μ 0))| ≤ 48 * b ^ 2 := by
  have hx := abs_intPot_dilation_sub_le hμ hκ hR hΨ x hb hb8
  have h0 := abs_intPot_dilation_sub_le hμ hκ hR hΨ 0 hb0 hb8
  rw [smul_zero] at h0
  unfold famDefect
  rw [abs_le] at hx h0 ⊢
  constructor <;> linarith [hx.1, hx.2, h0.1, h0.2]

/-- **The supremum of the centred dilation defect passes through one integration.** Under the
    same hypotheses the centred dilation defect of `intPot` at `x` is at most
    `2 b + 48 b ^ 2`. -/
theorem abs_famDefect_intPot_le {μ κ R : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hR : 0 < R)
    {Ψ : ℝ → (Fin Dz → ℝ) → (Fin D → ℝ) → ℝ}
    (hΨ : ∀ (k : ℝ) (x : Fin D → ℝ), Continuous fun z ↦ Ψ k z x) (x : Fin D → ℝ) {b : ℝ}
    (hb : ∀ z ∈ boxSet Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
      |jointDefect Ψ κ μ x z| ≤ b)
    (hb0 : ∀ z ∈ boxSet Dz (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
      |jointDefect Ψ κ μ 0 z| ≤ b) (hb8 : b ≤ 1 / 8) :
    |famDefect (intPot Dz R Ψ) κ μ x| ≤ 2 * b + 48 * b ^ 2 := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsq : Real.sqrt (μ ^ 2 * κ) = μ * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) := by
    rw [hsq]
    exact div_pos hR (mul_pos hμ hs)
  have key := abs_famDefect_intPot_sub_le hμ hκ hR hΨ x hb hb0 hb8
  have mx := abs_boxProbExpect_le_of_abs_le (neg_lt_self hr) (hΨ (μ ^ 2 * κ) x)
    (continuous_jointDefect hΨ κ μ x) hb
  have m0 := abs_boxProbExpect_le_of_abs_le (neg_lt_self hr) (hΨ (μ ^ 2 * κ) 0)
    (continuous_jointDefect hΨ κ μ 0) hb0
  rw [abs_le] at key mx m0 ⊢
  constructor <;> linarith [key.1, key.2, mx.1, mx.2, m0.1, m0.2]

end

end Aperanton.DilationDefectOfAnIntegratedPotentialAsTheFibreMeanOfTheJointDefect4D
