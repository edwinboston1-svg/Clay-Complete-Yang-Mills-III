/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
import Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D

/-!
# The derivatives of the block of a function up to the third order at a nearly critical point

Namespace `Aperanton.DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D`.

## What it binds

The mean of a function under the weight `exp (-P (v, ·))` as a function of the parameter `v`, with
the covariance and the cumulants of the orders three and four (`paramMean`, `paramCov`,
`paramCumThree`, `paramCumFour`, root 2694); a rule of differentiation of the means along a field
of the parameter (`LiftRule`, root 2704); the `n`-th moment norm of a weight (`MomentLe`, the
module MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D); a function of small
mean (`SmallWeight`, root 2717); the configurations of a compact connected simple Lie group with a
set `S` of links at the unit, the lifts nearly exact at a point (`freeDirs`, `offDist`, `NearLift`,
`NearFlat`, `liftRule_right`, root 2759).

## What it holds

1. BY RULES (`liftRule_block_one`, `liftRule_block_two`, `liftRule_block_three`): the first, second
   and third derivative of the mean of a function `G`, exactly. The third is the mean of the third
   derivative along the lifts, less seven covariances, plus six third cumulants, less one fourth
   cumulant.
2. IN MOMENT NORMS (`NearMoment`: a function within `a` of a number in the `n`-th moment norm;
   `nearMoment_nonneg`, `nearMoment_of_nearTo`; `abs_paramCov_le`, `abs_paramCumThree_le`,
   `abs_paramCumFour_le`): `abs_block_one_sub_mean_le`, `abs_block_two_sub_mean_le`,
   `abs_block_three_sub_mean_le`: THE DERIVATIVE OF THE MEAN IS THE MEAN OF THE DERIVATIVE ALONG THE
   LIFTS, up to products of changes, each product with one factor of the function: `2 q₀ a₁` at
   the first order, `2 (q₁ a₂ + q₂ a₁ + q₀ b₁₂) + 6 q₀ a₁ a₂` at the second.
3. AT A POINT NEAR A MINIMUM OF THE POTENTIAL OF A STEP: the block of a function (`stepBlock`), the
   mean of the far configurations (`FarWeight`, `farWeight_mono`), a function near a number
   (`StepMoment`), a function with a small slope at the point (`NearSlope`,
   `nearSlope_of_nearLift`, `nearTo_slope`), the changes `flatSize`, `slopeSize` with
   `stepMoment_flat`, `stepMoment_slope`; `abs_stepBlock_sub_value_le`,
   `abs_stepBlock_sub_value_le_slope`: the block against the value at the point;
   `abs_first_block_sub_le`, `abs_second_block_sub_le`, `abs_third_block_sub_le`: 2 for the right
   moves of a compact connected simple Lie group, for every direction of the links off `S`;
   `abs_first_block_nearLift_le`, `abs_second_block_nearLift_le`: from the slopes and the bounds
   near the point: THE SECOND DERIVATIVE OF THE BLOCK IS THE SECOND DERIVATIVE OF THE FUNCTION AT
   THE POINT ALONG THE LIFTS, up to the named errors.

## From which hypotheses

1 and 2: a compact space with a second countable topology and a Borel probability law, a
continuous map, smooth `P` and `G`, rules of differentiation along each field; the moment norm of
the order `2`, `3`, `4` for the orders one, two, three. 3: a compact connected simple Lie group, a
finite set of links, a point of the group with `b` below the radius of the logarithm, `s ≤ b`, the
mean of the configurations farther than `s` at most `e ^ n`.

## The constants at the values the hypotheses force

At the sharpness `κ` with `s` of the order `√(log κ / κ)` and `e` a high inverse power of `κ`: a
lift with `ρ` of the order `√κ` and `K` of the order `κ` has a force that changes by a power of
`log κ`; the second function of the potential changes by `√κ` times such a power. For a function
with second derivatives of the size `g` and a slope of the order `g / √κ` at the point:
`slopeSize` is of the order `g / κ`, `flatSize` of its first derivatives of the order `g / √κ`,
and the errors of the second derivative of the block are of the order `g / √κ` up to powers of
`log κ`: smaller than the second derivative by the factor `1 / √κ`, whatever the size of `g`.

## The controls

`G` a constant: `q₀ = q₁ = q₂ = 0`, every error is zero and the block is the constant. `G = P` at
the first order: the derivative of the mean of `P` is the mean of the force less the covariance of
`P` and the force. Exact lifts of a quadratic potential: the forces do not change, `a₁ = a₂ = 0`,
`b₁₂ = 0`, and the derivatives of the block are the blocks of the derivatives.

## The row

Root 2704 holds the derivative of a covariance and of a third cumulant by a rule and the
derivatives of the free energy; root 2717 holds the first derivative of the mean of a function
from bounds on one event; root 2759 holds the second and the third derivative of the free energy
of a step at a point near a minimum. Here the function under the mean is any smooth function, up
to the third order, each function with its own size in a moment norm.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718): the block of
a cube field at a level of the ladder is, near the unit field, a number plus a quadratic form of the
curls, whose part that is not the marginal one stays small AGAINST the marginal one: every error
above carries one factor of the function, so the ratio of the two parts is what a step changes. And
the first derivative of the block along an exact lift, for the change of the weight of a level with
the coupling (`CarriesChange`, root 2792).

## The names it supplies

`liftRule_block_one`; `liftRule_block_two`; `liftRule_block_three`; `NearMoment`;
`nearMoment_nonneg`; `nearMoment_of_nearTo`; `abs_paramCov_le`; `abs_paramCumThree_le`;
`abs_paramCumFour_le`; `abs_block_one_sub_mean_le`; `abs_block_two_sub_mean_le`;
`abs_block_three_sub_mean_le`; `flatSize`; `slopeSize`; `stepBlock`; `FarWeight`; `StepMoment`;
`NearSlope`; `nearSlope_of_nearLift`; `farWeight_mono`; `nearTo_slope`; `stepMoment_flat`;
`stepMoment_slope`; `abs_stepBlock_sub_value_le`; `abs_stepBlock_sub_value_le_slope`;
`abs_first_block_sub_le`; `abs_second_block_sub_le`; `abs_third_block_sub_le`;
`abs_first_block_nearLift_le`; `abs_second_block_nearLift_le`.

## The domain of the statement

1 and 2: every two normed spaces, every compact space with a Borel probability law. 3: every compact
connected simple Lie group with its carrier, every finite set of links, every set `S` of links at
the unit, every finite-dimensional real normed algebra of parameters.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D

open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer rightDer rightDers contDiff_rightDer contDiff_rightDers)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D (fieldRoot)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D

noncomputable section

/-! ## Section 1. The derivatives of the mean of a function by rules of differentiation -/

section Rules

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {ι : Ω → F} {P G : E × F → ℝ}
  {B₁ B₂ B₃ : E →L[ℝ] E} {T₁ T₂ T₃ : (E × F → ℝ) → E × F → ℝ} {J₁ J₂ J₃ : E × F → ℝ}

/-- **(1) `liftRule_block_one`.** THE FIRST DERIVATIVE OF THE MEAN OF A FUNCTION by a rule: the
    mean of its derivative along the lift, less its covariance with the force. -/
theorem liftRule_block_one (h₁ : LiftRule μ ι P B₁ T₁ J₁) (hG : ContDiff ℝ ∞ G) (v : E) :
    linDer B₁ (paramMean μ ι P G) v = paramMean μ ι P (T₁ G) v - paramCov μ ι P G J₁ v :=
  (h₁.mean G hG v).2

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ]

/-- **(1) `liftRule_block_two`.** THE SECOND DERIVATIVE OF THE MEAN OF A FUNCTION by two rules. -/
theorem liftRule_block_two (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂) (hG : ContDiff ℝ ∞ G)
    (v : E) :
    linDer B₂ (linDer B₁ (paramMean μ ι P G)) v =
      paramMean μ ι P (T₂ (T₁ G)) v - paramCov μ ι P (T₁ G) J₂ v -
        (paramCov μ ι P (T₂ G) J₁ v + paramCov μ ι P G (T₂ J₁) v -
          paramCumThree μ ι P G J₁ J₂ v) := by
  have e : linDer B₁ (paramMean μ ι P G) =
      fun w ↦ paramMean μ ι P (T₁ G) w - paramCov μ ι P G J₁ w :=
    funext (liftRule_block_one h₁ hG)
  rw [e]
  exact (linDerIs_sub (h₂.mean _ (h₁.smooth _ hG) v)
    (liftRule_cov hι hP h₂ hG h₁.force v)).2

/-- **(1) `liftRule_block_three`.** THE THIRD DERIVATIVE OF THE MEAN OF A FUNCTION by three rules:
    the mean of its third derivative along the lifts, less seven covariances, plus six third
    cumulants, less one fourth cumulant. -/
theorem liftRule_block_three (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂)
    (h₃ : LiftRule μ ι P B₃ T₃ J₃) (hG : ContDiff ℝ ∞ G) (v : E) :
    linDer B₃ (linDer B₂ (linDer B₁ (paramMean μ ι P G))) v =
      (paramMean μ ι P (T₃ (T₂ (T₁ G))) v - paramCov μ ι P (T₂ (T₁ G)) J₃ v -
        (paramCov μ ι P (T₃ (T₁ G)) J₂ v + paramCov μ ι P (T₁ G) (T₃ J₂) v -
          paramCumThree μ ι P (T₁ G) J₂ J₃ v)) -
      ((paramCov μ ι P (T₃ (T₂ G)) J₁ v + paramCov μ ι P (T₂ G) (T₃ J₁) v -
            paramCumThree μ ι P (T₂ G) J₁ J₃ v) +
          (paramCov μ ι P (T₃ G) (T₂ J₁) v + paramCov μ ι P G (T₃ (T₂ J₁)) v -
            paramCumThree μ ι P G (T₂ J₁) J₃ v) -
        (paramCumThree μ ι P (T₃ G) J₁ J₂ v + paramCumThree μ ι P G (T₃ J₁) J₂ v +
          paramCumThree μ ι P G J₁ (T₃ J₂) v - paramCumFour μ ι P G J₁ J₂ J₃ v)) := by
  have g1 := h₁.smooth _ hG
  have g2 := h₂.smooth _ hG
  have j21 := h₂.smooth _ h₁.force
  have e := funext (liftRule_block_two hι hP h₁ h₂ hG)
  rw [e]
  exact (linDerIs_sub
    (linDerIs_sub (h₃.mean _ (h₂.smooth _ g1) v) (liftRule_cov hι hP h₃ g1 h₂.force v))
    (linDerIs_sub (linDerIs_add (liftRule_cov hι hP h₃ g2 h₁.force v)
        (liftRule_cov hι hP h₃ hG j21 v))
      (liftRule_cumThree hι hP h₃ hG h₁.force h₂.force v))).2

end Rules

/-! ## Section 2. The derivatives against the means of the derivatives along the lifts -/

section Bounds

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Type*} [MeasurableSpace Ω]

/-- **(2) `NearMoment`.** A function of the parameter and of the point is within `a` of a number in
    the `n`-th moment norm of the weight `exp (-P (v, ·))`. -/
def NearMoment (μ : Measure Ω) (ι : Ω → F) (P : E × F → ℝ) (v : E) (n : ℕ) (a : ℝ)
    (Q : E × F → ℝ) : Prop :=
  ∃ c : ℝ, MomentLe μ (fun ξ ↦ P (v, ι ξ)) n a fun ξ ↦ Q (v, ι ξ) - c

variable {μ : Measure Ω} {ι : Ω → F} {P G : E × F → ℝ} {v : E} {n : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem nearMoment_nonneg {a : ℝ} {Q : E × F → ℝ} (h : NearMoment μ ι P v n a Q) : 0 ≤ a := by
  obtain ⟨c, h⟩ := h
  exact h.nonneg

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Bounds near a number off a rare event give the moment norm. -/
theorem nearMoment_of_nearTo (hι : Continuous ι) (hP : Continuous P) {Q : E × F → ℝ}
    (hQ : Continuous Q) {b : Ω → ℝ} {e M a c : ℝ}
    (hb : SmallWeight μ (fun ξ ↦ P (v, ι ξ)) b e n) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (h : NearTo b M a c fun ξ ↦ Q (v, ι ξ)) : NearMoment μ ι P v n (a + e * M) Q :=
  ⟨c, momentLe_of_event μ (bddMeas_param hι hP v) hb ha hM
    (bddMeas_sub_const (bddMeas_param hι hQ v) c) h⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem abs_paramCov_le (hι : Continuous ι) (hP : Continuous P) (hn : 2 ≤ n)
    {Q R : E × F → ℝ} {q r : ℝ} (h : NearMoment μ ι P v n q Q) (h' : NearMoment μ ι P v n r R) :
    |paramCov μ ι P Q R v| ≤ 2 * (q * r) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  have k := abs_potCov_le_moment μ (bddMeas_param hι hP v) hn h h'
  exact k

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem abs_paramCumThree_le (hι : Continuous ι) (hP : Continuous P) (hn : 3 ≤ n)
    {Q R S : E × F → ℝ} {q r s : ℝ} (h : NearMoment μ ι P v n q Q)
    (h' : NearMoment μ ι P v n r R) (h'' : NearMoment μ ι P v n s S) :
    |paramCumThree μ ι P Q R S v| ≤ 6 * (q * r * s) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  obtain ⟨c'', h''⟩ := h''
  have k := abs_potCum3_le_moment μ (bddMeas_param hι hP v) hn h h' h''
  exact k

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem abs_paramCumFour_le (hι : Continuous ι) (hP : Continuous P) (hn : 4 ≤ n)
    {Q R S T : E × F → ℝ} {q r s t : ℝ} (h : NearMoment μ ι P v n q Q)
    (h' : NearMoment μ ι P v n r R) (h'' : NearMoment μ ι P v n s S)
    (h''' : NearMoment μ ι P v n t T) :
    |paramCumFour μ ι P Q R S T v| ≤ 26 * (q * r * s * t) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  obtain ⟨c'', h''⟩ := h''
  obtain ⟨c''', h'''⟩ := h'''
  have k := abs_potCumFour_le_moment μ (bddMeas_param hι hP v) hn h h' h'' h'''
  exact k

variable {B₁ B₂ B₃ : E →L[ℝ] E} {T₁ T₂ T₃ : (E × F → ℝ) → E × F → ℝ} {J₁ J₂ J₃ : E × F → ℝ}

/-- **(2) `abs_block_one_sub_mean_le`.** THE FIRST DERIVATIVE OF THE MEAN OF A FUNCTION is the mean
    of its derivative along the lift, up to twice the product of its own change and the change of
    the force. -/
theorem abs_block_one_sub_mean_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (hG : ContDiff ℝ ∞ G) (hn : 2 ≤ n) {q₀ a₁ : ℝ}
    (Q₀ : NearMoment μ ι P v n q₀ G) (A₁ : NearMoment μ ι P v n a₁ J₁) :
    |linDer B₁ (paramMean μ ι P G) v - paramMean μ ι P (T₁ G) v| ≤ 2 * (q₀ * a₁) := by
  rw [liftRule_block_one h₁ hG v, sub_sub_cancel_left, abs_neg]
  exact abs_paramCov_le hι hP.continuous hn Q₀ A₁

/-- **(2) `abs_block_two_sub_mean_le`.** THE SECOND DERIVATIVE OF THE MEAN OF A FUNCTION is the
    mean of its second derivative along the lifts, up to products of changes: `q₀`, `q₁`, `q₂`
    those of the function and of its first derivatives, `a₁`, `a₂` those of the forces, `b₁₂` that
    of the second function of the potential. -/
theorem abs_block_two_sub_mean_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂) (hG : ContDiff ℝ ∞ G)
    (hn : 3 ≤ n) {q₀ q₁ q₂ a₁ a₂ b₁₂ : ℝ} (Q₀ : NearMoment μ ι P v n q₀ G)
    (Q₁ : NearMoment μ ι P v n q₁ (T₁ G)) (Q₂ : NearMoment μ ι P v n q₂ (T₂ G))
    (A₁ : NearMoment μ ι P v n a₁ J₁) (A₂ : NearMoment μ ι P v n a₂ J₂)
    (A₁₂ : NearMoment μ ι P v n b₁₂ (T₂ J₁)) :
    |linDer B₂ (linDer B₁ (paramMean μ ι P G)) v - paramMean μ ι P (T₂ (T₁ G)) v| ≤
      2 * (q₁ * a₂ + q₂ * a₁ + q₀ * b₁₂) + 6 * (q₀ * a₁ * a₂) := by
  have hn2 : 2 ≤ n := by omega
  have k₁ := abs_paramCov_le hι hP.continuous hn2 Q₁ A₂
  have k₂ := abs_paramCov_le hι hP.continuous hn2 Q₂ A₁
  have k₃ := abs_paramCov_le hι hP.continuous hn2 Q₀ A₁₂
  have k₄ := abs_paramCumThree_le hι hP.continuous hn Q₀ A₁ A₂
  rw [liftRule_block_two hι hP h₁ h₂ hG v]
  rw [abs_le] at k₁ k₂ k₃ k₄ ⊢
  constructor <;> linarith [k₁.1, k₁.2, k₂.1, k₂.2, k₃.1, k₃.2, k₄.1, k₄.2]

/-- **(2) `abs_block_three_sub_mean_le`.** THE THIRD DERIVATIVE OF THE MEAN OF A FUNCTION is the
    mean of its third derivative along the lifts, up to products of changes; `q₁₂`, `q₁₃`, `q₂₃`
    those of its second derivatives, `c₁₂₃` that of the third function of the potential. -/
theorem abs_block_three_sub_mean_le (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂)
    (h₃ : LiftRule μ ι P B₃ T₃ J₃) (hG : ContDiff ℝ ∞ G) (hn : 4 ≤ n)
    {q₀ q₁ q₂ q₃ q₁₂ q₁₃ q₂₃ a₁ a₂ a₃ b₁₂ b₁₃ b₂₃ c₁₂₃ : ℝ} (Q₀ : NearMoment μ ι P v n q₀ G)
    (Q₁ : NearMoment μ ι P v n q₁ (T₁ G)) (Q₂ : NearMoment μ ι P v n q₂ (T₂ G))
    (Q₃ : NearMoment μ ι P v n q₃ (T₃ G)) (Q₁₂ : NearMoment μ ι P v n q₁₂ (T₂ (T₁ G)))
    (Q₁₃ : NearMoment μ ι P v n q₁₃ (T₃ (T₁ G))) (Q₂₃ : NearMoment μ ι P v n q₂₃ (T₃ (T₂ G)))
    (A₁ : NearMoment μ ι P v n a₁ J₁) (A₂ : NearMoment μ ι P v n a₂ J₂)
    (A₃ : NearMoment μ ι P v n a₃ J₃) (A₁₂ : NearMoment μ ι P v n b₁₂ (T₂ J₁))
    (A₁₃ : NearMoment μ ι P v n b₁₃ (T₃ J₁)) (A₂₃ : NearMoment μ ι P v n b₂₃ (T₃ J₂))
    (A₁₂₃ : NearMoment μ ι P v n c₁₂₃ (T₃ (T₂ J₁))) :
    |linDer B₃ (linDer B₂ (linDer B₁ (paramMean μ ι P G))) v -
        paramMean μ ι P (T₃ (T₂ (T₁ G))) v| ≤
      2 * (q₁₂ * a₃ + q₁₃ * a₂ + q₂₃ * a₁) + 2 * (q₁ * b₂₃ + q₂ * b₁₃ + q₃ * b₁₂) +
        2 * (q₀ * c₁₂₃) + 6 * (q₁ * a₂ * a₃ + q₂ * a₁ * a₃ + q₃ * a₁ * a₂) +
        6 * (q₀ * b₁₂ * a₃ + q₀ * b₁₃ * a₂ + q₀ * a₁ * b₂₃) + 26 * (q₀ * a₁ * a₂ * a₃) := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hP' := hP.continuous
  have k₁ := abs_paramCov_le hι hP' hn2 Q₁₂ A₃
  have k₂ := abs_paramCov_le hι hP' hn2 Q₁₃ A₂
  have k₃ := abs_paramCov_le hι hP' hn2 Q₁ A₂₃
  have k₄ := abs_paramCumThree_le hι hP' hn3 Q₁ A₂ A₃
  have k₅ := abs_paramCov_le hι hP' hn2 Q₂₃ A₁
  have k₆ := abs_paramCov_le hι hP' hn2 Q₂ A₁₃
  have k₇ := abs_paramCumThree_le hι hP' hn3 Q₂ A₁ A₃
  have k₈ := abs_paramCov_le hι hP' hn2 Q₃ A₁₂
  have k₉ := abs_paramCov_le hι hP' hn2 Q₀ A₁₂₃
  have l₁ := abs_paramCumThree_le hι hP' hn3 Q₀ A₁₂ A₃
  have l₂ := abs_paramCumThree_le hι hP' hn3 Q₃ A₁ A₂
  have l₃ := abs_paramCumThree_le hι hP' hn3 Q₀ A₁₃ A₂
  have l₄ := abs_paramCumThree_le hι hP' hn3 Q₀ A₁ A₂₃
  have l₅ := abs_paramCumFour_le hι hP' hn Q₀ A₁ A₂ A₃
  rw [liftRule_block_three hι hP h₁ h₂ h₃ hG v]
  rw [abs_le] at k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ l₁ l₂ l₃ l₄ l₅ ⊢
  constructor <;>
    linarith [k₁.1, k₁.2, k₂.1, k₂.2, k₃.1, k₃.2, k₄.1, k₄.2, k₅.1, k₅.2, k₆.1, k₆.2, k₇.1, k₇.2,
      k₈.1, k₈.2, k₉.1, k₉.2, l₁.1, l₁.2, l₂.1, l₂.2, l₃.1, l₃.2, l₄.1, l₄.2, l₅.1, l₅.2]

end Bounds

/-! ## Section 3. The block of a function at a point near a minimum of the potential of a step -/

section Point

/-- **(3) `flatSize`.** The change of a function with a first derivative at most `K` within `s` of
    the point and a bound `M` everywhere, the farther configurations of the mean `e ^ n`. -/
def flatSize (K M s e : ℝ) : ℝ := 2 * K * s + e * (2 * M)

/-- **(3) `slopeSize`.** The same with the slope `ρ` at the point and a second derivative at most
    `K`. -/
def slopeSize (ρ K M s e : ℝ) : ℝ := 2 * ρ * s + 2 * K * s ^ 2 + e * (2 * M)

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (L : IsCompactConnectedSimpleLieGroup H)
  {J : Type} [Fintype J] [DecidableEq J]
  {E : Type} [NormedRing E] [NormedAlgebra ℝ E]

/-- **(3) `stepBlock`.** THE BLOCK OF A FUNCTION UNDER A STEP: its mean over the links off `S`
    under the weight `exp (-P (v, ·))`, as a function of the parameter `v`. -/
def stepBlock (S : Finset J)
    (P G : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) : E → ℝ :=
  paramMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P G

/-- **(3) `FarWeight`.** THE FAR CONFIGURATIONS: those farther than `s` from `U₀` have a mean at
    most `e ^ n` under the weight `exp (-P (v, ·))`. -/
def FarWeight (S : Finset J) (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (v : E) (U₀ : J → carrierRange L) (s e : ℝ) (n : ℕ) : Prop :=
  SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
    (fun U ↦ P (v, unitOn S (matrixHom L) U))
    ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e n

/-- **(3) `StepMoment`.** A function of the pair is within `a` of a number in the `n`-th moment
    norm of the weight `exp (-P (v, ·))` over the links off `S`. -/
def StepMoment (S : Finset J) (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (v : E) (n : ℕ) (a : ℝ)
    (Q : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) : Prop :=
  NearMoment (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P v n
    a Q

/-- **(3) `NearSlope`.** A FUNCTION WITH A SMALL SLOPE AT THE POINT `(v, U₀)`: its derivative
    along every direction `x` of the free links is there at most `ρ` times the norm of `x`; near
    the point its second derivative is at most `K` times the square; its size is at most `M`
    everywhere. -/
structure NearSlope (S : Finset J) (T : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (v : E) (U₀ : J → carrierRange L) (b ρ K M : ℝ) : Prop where
  /-- the slope at the point -/
  slope : ∀ x ∈ freeDirs L S,
    |rightDer ((0 : E), x) T (v, unitOn S (matrixHom L) U₀)| ≤ ρ * fieldRoot x
  /-- the second derivative near the point -/
  near : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S,
      |rightDers [((0 : E), x), (0, x)] T (v, unitOn S (matrixHom L) V)| ≤ K * fieldRoot x ^ 2
  /-- the size everywhere -/
  crude : ∀ V : J → carrierRange L, |T (v, unitOn S (matrixHom L) V)| ≤ M

variable {L} {S : Finset J} {P G T : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {v : E} {U₀ : J → carrierRange L} {b s e : ℝ} {n : ℕ}

/-- The force of a lift nearly exact at the point has a small slope there. -/
theorem nearSlope_of_nearLift {ρ K M : ℝ} {X : E}
    {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (l : NearLift L S P v U₀ b ρ K M X Y) :
    NearSlope L S (rightDer (X, Y) P) v U₀ b ρ K M :=
  ⟨l.residual, l.near, l.crude⟩

omit [NormedRing E] [NormedAlgebra ℝ E] in
theorem farWeight_mono {m : ℕ} (hw : FarWeight L S P v U₀ s e n) (hm : m ≤ n) :
    FarWeight L S P v U₀ s e m :=
  smallWeight_mono hw hm

theorem nearTo_slope {ρ K M : ℝ} (hT : ContDiff ℝ ∞ T) (h : NearSlope L S T v U₀ b ρ K M)
    (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hs : 0 ≤ s) (hsb : s ≤ b) :
    NearTo ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) (2 * M)
      (2 * ρ * s + 2 * K * s ^ 2) (T (v, unitOn S (matrixHom L) U₀))
      fun U ↦ T (v, unitOn S (matrixHom L) U) :=
  nearTo_of_event (by positivity)
    (fun U hU ↦ slice_osc_two L S hT v hbL hρ hK hsb h.slope h.near hU)
    fun U ↦ abs_sub_le_twice (h.crude U) (h.crude U₀)

/-- **(3) `stepMoment_flat`.** A function with a bounded first derivative near the point, in the
    moment norm. -/
theorem stepMoment_flat {K M : ℝ} (hP : ContDiff ℝ ∞ P) (hT : ContDiff ℝ ∞ T)
    (h : NearFlat L S T v U₀ b K M) (hbL : b < expSurjDelta L) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hsb : s ≤ b) (hw : FarWeight L S P v U₀ s e n) :
    StepMoment L S P v n (flatSize K M s e) T :=
  nearMoment_of_nearTo (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP.continuous
    hT.continuous hw (mul_nonneg two_pos.le ((abs_nonneg _).trans (h.crude U₀)))
    (by positivity) (nearTo_flat L hT h hbL hK hs hsb)

/-- **(3) `stepMoment_slope`.** A function with a small slope at the point, in the moment norm. -/
theorem stepMoment_slope {ρ K M : ℝ} (hP : ContDiff ℝ ∞ P) (hT : ContDiff ℝ ∞ T)
    (h : NearSlope L S T v U₀ b ρ K M) (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hw : FarWeight L S P v U₀ s e n) :
    StepMoment L S P v n (slopeSize ρ K M s e) T :=
  nearMoment_of_nearTo (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP.continuous
    hT.continuous hw (mul_nonneg two_pos.le ((abs_nonneg _).trans (h.crude U₀)))
    (by positivity) (nearTo_slope hT h hbL hρ hK hs hsb)

/-- **(3) `abs_stepBlock_sub_value_le`.** THE BLOCK OF A FUNCTION AGAINST ITS VALUE AT THE POINT,
    for a function with a bounded first derivative near the point. -/
theorem abs_stepBlock_sub_value_le {K M : ℝ} (hP : ContDiff ℝ ∞ P) (hT : ContDiff ℝ ∞ T)
    (h : NearFlat L S T v U₀ b K M) (hbL : b < expSurjDelta L) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hsb : s ≤ b) (hw : FarWeight L S P v U₀ s e 1) :
    |stepBlock L S P T v - T (v, unitOn S (matrixHom L) U₀)| ≤ flatSize K M s e := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  exact abs_potMean_sub_le_of_nearTo (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
    (bddMeas_param hι hP.continuous v) (bddMeas_param hι hT.continuous v) hw
    (mul_nonneg two_pos.le ((abs_nonneg _).trans (h.crude U₀))) (by positivity)
    (nearTo_flat L hT h hbL hK hs hsb)

/-- **(3) `abs_stepBlock_sub_value_le_slope`.** The same for a function with a small slope at the
    point. -/
theorem abs_stepBlock_sub_value_le_slope {ρ K M : ℝ} (hP : ContDiff ℝ ∞ P) (hT : ContDiff ℝ ∞ T)
    (h : NearSlope L S T v U₀ b ρ K M) (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hw : FarWeight L S P v U₀ s e 1) :
    |stepBlock L S P T v - T (v, unitOn S (matrixHom L) U₀)| ≤ slopeSize ρ K M s e := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  exact abs_potMean_sub_le_of_nearTo (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
    (bddMeas_param hι hP.continuous v) (bddMeas_param hι hT.continuous v) hw
    (mul_nonneg two_pos.le ((abs_nonneg _).trans (h.crude U₀))) (by positivity)
    (nearTo_slope hT h hbL hρ hK hs hsb)

variable [FiniteDimensional ℝ E]

/-- **(3) `abs_first_block_sub_le`.** THE FIRST DERIVATIVE OF THE BLOCK OF A FUNCTION along a
    direction `X` of the parameter, against the block of the derivative of the function along the
    pair `(X, Y)`, for every direction `Y` of the links off `S`: twice the product of the change
    of the function and the change of the force. -/
theorem abs_first_block_sub_le (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G) (hn : 2 ≤ n) {X : E}
    {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (hY : Y ∈ freeDirs L S) {q₀ a₁ : ℝ}
    (Q₀ : StepMoment L S P v n q₀ G) (A₁ : StepMoment L S P v n a₁ (rightDer (X, Y) P)) :
    |rightDer X (stepBlock L S P G) v - stepBlock L S P (rightDer (X, Y) G) v| ≤
      2 * (q₀ * a₁) :=
  abs_block_one_sub_mean_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP
    (liftRule_right L S hP X hY) hG hn Q₀ A₁

/-- **(3) `abs_second_block_sub_le`.** THE SECOND DERIVATIVE OF THE BLOCK OF A FUNCTION against the
    block of its second derivative along two pairs. -/
theorem abs_second_block_sub_le (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G) (hn : 3 ≤ n)
    {X₁ X₂ : E} {Y₁ Y₂ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (hY₁ : Y₁ ∈ freeDirs L S)
    (hY₂ : Y₂ ∈ freeDirs L S) {q₀ q₁ q₂ a₁ a₂ b₁₂ : ℝ} (Q₀ : StepMoment L S P v n q₀ G)
    (Q₁ : StepMoment L S P v n q₁ (rightDer (X₁, Y₁) G))
    (Q₂ : StepMoment L S P v n q₂ (rightDer (X₂, Y₂) G))
    (A₁ : StepMoment L S P v n a₁ (rightDer (X₁, Y₁) P))
    (A₂ : StepMoment L S P v n a₂ (rightDer (X₂, Y₂) P))
    (A₁₂ : StepMoment L S P v n b₁₂ (rightDers [(X₂, Y₂), (X₁, Y₁)] P)) :
    |rightDers [X₂, X₁] (stepBlock L S P G) v -
        stepBlock L S P (rightDers [(X₂, Y₂), (X₁, Y₁)] G) v| ≤
      2 * (q₁ * a₂ + q₂ * a₁ + q₀ * b₁₂) + 6 * (q₀ * a₁ * a₂) :=
  abs_block_two_sub_mean_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP
    (liftRule_right L S hP X₁ hY₁) (liftRule_right L S hP X₂ hY₂) hG hn Q₀ Q₁ Q₂ A₁ A₂ A₁₂

/-- **(3) `abs_third_block_sub_le`.** THE THIRD DERIVATIVE OF THE BLOCK OF A FUNCTION against the
    block of its third derivative along three pairs. It reads the changes of the derivatives of
    the function up to the second order and of the potential up to the third. -/
theorem abs_third_block_sub_le (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G) (hn : 4 ≤ n)
    {X₁ X₂ X₃ : E} {Y₁ Y₂ Y₃ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hY₁ : Y₁ ∈ freeDirs L S) (hY₂ : Y₂ ∈ freeDirs L S) (hY₃ : Y₃ ∈ freeDirs L S)
    {q₀ q₁ q₂ q₃ q₁₂ q₁₃ q₂₃ a₁ a₂ a₃ b₁₂ b₁₃ b₂₃ c₁₂₃ : ℝ} (Q₀ : StepMoment L S P v n q₀ G)
    (Q₁ : StepMoment L S P v n q₁ (rightDer (X₁, Y₁) G))
    (Q₂ : StepMoment L S P v n q₂ (rightDer (X₂, Y₂) G))
    (Q₃ : StepMoment L S P v n q₃ (rightDer (X₃, Y₃) G))
    (Q₁₂ : StepMoment L S P v n q₁₂ (rightDers [(X₂, Y₂), (X₁, Y₁)] G))
    (Q₁₃ : StepMoment L S P v n q₁₃ (rightDers [(X₃, Y₃), (X₁, Y₁)] G))
    (Q₂₃ : StepMoment L S P v n q₂₃ (rightDers [(X₃, Y₃), (X₂, Y₂)] G))
    (A₁ : StepMoment L S P v n a₁ (rightDer (X₁, Y₁) P))
    (A₂ : StepMoment L S P v n a₂ (rightDer (X₂, Y₂) P))
    (A₃ : StepMoment L S P v n a₃ (rightDer (X₃, Y₃) P))
    (A₁₂ : StepMoment L S P v n b₁₂ (rightDers [(X₂, Y₂), (X₁, Y₁)] P))
    (A₁₃ : StepMoment L S P v n b₁₃ (rightDers [(X₃, Y₃), (X₁, Y₁)] P))
    (A₂₃ : StepMoment L S P v n b₂₃ (rightDers [(X₃, Y₃), (X₂, Y₂)] P))
    (A₁₂₃ : StepMoment L S P v n c₁₂₃ (rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] P)) :
    |rightDers [X₃, X₂, X₁] (stepBlock L S P G) v -
        stepBlock L S P (rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] G) v| ≤
      2 * (q₁₂ * a₃ + q₁₃ * a₂ + q₂₃ * a₁) + 2 * (q₁ * b₂₃ + q₂ * b₁₃ + q₃ * b₁₂) +
        2 * (q₀ * c₁₂₃) + 6 * (q₁ * a₂ * a₃ + q₂ * a₁ * a₃ + q₃ * a₁ * a₂) +
        6 * (q₀ * b₁₂ * a₃ + q₀ * b₁₃ * a₂ + q₀ * a₁ * b₂₃) + 26 * (q₀ * a₁ * a₂ * a₃) :=
  abs_block_three_sub_mean_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP
    (liftRule_right L S hP X₁ hY₁) (liftRule_right L S hP X₂ hY₂) (liftRule_right L S hP X₃ hY₃)
    hG hn Q₀ Q₁ Q₂ Q₃ Q₁₂ Q₁₃ Q₂₃ A₁ A₂ A₃ A₁₂ A₁₃ A₂₃ A₁₂₃

/-- **(3) `abs_first_block_nearLift_le`.** The first derivative of the block of a function at a
    point near a minimum, along a lift nearly exact there: from the slopes and the second
    derivatives of the function and of the force. -/
theorem abs_first_block_nearLift_le (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G)
    {ρ₀ K₀ M₀ ρ₁ K₁ M₁ : ℝ} (hbL : b < expSurjDelta L) (hρ₀ : 0 ≤ ρ₀) (hK₀ : 0 ≤ K₀)
    (hρ₁ : 0 ≤ ρ₁) (hK₁ : 0 ≤ K₁) (hs : 0 ≤ s) (hsb : s ≤ b) (hw : FarWeight L S P v U₀ s e 2)
    (g : NearSlope L S G v U₀ b ρ₀ K₀ M₀) {X : E}
    {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (l : NearLift L S P v U₀ b ρ₁ K₁ M₁ X Y) :
    |rightDer X (stepBlock L S P G) v - stepBlock L S P (rightDer (X, Y) G) v| ≤
      2 * (slopeSize ρ₀ K₀ M₀ s e * slopeSize ρ₁ K₁ M₁ s e) :=
  abs_first_block_sub_le hP hG le_rfl l.free (stepMoment_slope hP hG g hbL hρ₀ hK₀ hs hsb hw)
    (stepMoment_slope hP (contDiff_rightDer hP _) (nearSlope_of_nearLift l) hbL hρ₁ hK₁ hs hsb hw)

/-- **(3) `abs_second_block_nearLift_le`.** THE SECOND DERIVATIVE OF THE BLOCK OF A FUNCTION AT A
    POINT NEAR A MINIMUM IS THE SECOND DERIVATIVE OF THE FUNCTION AT THE POINT ALONG THE LIFTS, up
    to the change of that second derivative near the point (`K₁₂`, `N₁₂`) and products of changes:
    `C₁`, `C₂` bound the derivatives of the first derivatives of the function, `Λ` that of the
    second function of the potential. -/
theorem abs_second_block_nearLift_le (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G)
    {ρ₀ K₀ M₀ C₁ N₁ C₂ N₂ C₁₂ N₁₂ ρ₁ K₁ M₁ ρ₂ K₂ M₂ Λ M₁₂ : ℝ} (hbL : b < expSurjDelta L)
    (hρ₀ : 0 ≤ ρ₀) (hK₀ : 0 ≤ K₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₁₂ : 0 ≤ C₁₂) (hρ₁ : 0 ≤ ρ₁)
    (hK₁ : 0 ≤ K₁) (hρ₂ : 0 ≤ ρ₂) (hK₂ : 0 ≤ K₂) (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : FarWeight L S P v U₀ s e 3) (g : NearSlope L S G v U₀ b ρ₀ K₀ M₀) {X₁ X₂ : E}
    {Y₁ Y₂ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (g₁ : NearFlat L S (rightDer (X₁, Y₁) G) v U₀ b C₁ N₁)
    (g₂ : NearFlat L S (rightDer (X₂, Y₂) G) v U₀ b C₂ N₂)
    (g₁₂ : NearFlat L S (rightDers [(X₂, Y₂), (X₁, Y₁)] G) v U₀ b C₁₂ N₁₂)
    (l₁ : NearLift L S P v U₀ b ρ₁ K₁ M₁ X₁ Y₁) (l₂ : NearLift L S P v U₀ b ρ₂ K₂ M₂ X₂ Y₂)
    (t₁₂ : NearFlat L S (rightDers [(X₂, Y₂), (X₁, Y₁)] P) v U₀ b Λ M₁₂) :
    |rightDers [X₂, X₁] (stepBlock L S P G) v -
        rightDers [(X₂, Y₂), (X₁, Y₁)] G (v, unitOn S (matrixHom L) U₀)| ≤
      flatSize C₁₂ N₁₂ s e +
        (2 * (flatSize C₁ N₁ s e * slopeSize ρ₂ K₂ M₂ s e +
            flatSize C₂ N₂ s e * slopeSize ρ₁ K₁ M₁ s e +
            slopeSize ρ₀ K₀ M₀ s e * flatSize Λ M₁₂ s e) +
          6 * (slopeSize ρ₀ K₀ M₀ s e * slopeSize ρ₁ K₁ M₁ s e * slopeSize ρ₂ K₂ M₂ s e)) := by
  have k₁ := abs_second_block_sub_le hP hG le_rfl l₁.free l₂.free
    (stepMoment_slope hP hG g hbL hρ₀ hK₀ hs hsb hw)
    (stepMoment_flat hP (contDiff_rightDer hG _) g₁ hbL hC₁ hs hsb hw)
    (stepMoment_flat hP (contDiff_rightDer hG _) g₂ hbL hC₂ hs hsb hw)
    (stepMoment_slope hP (contDiff_rightDer hP _) (nearSlope_of_nearLift l₁) hbL hρ₁ hK₁ hs hsb hw)
    (stepMoment_slope hP (contDiff_rightDer hP _) (nearSlope_of_nearLift l₂) hbL hρ₂ hK₂ hs hsb hw)
    (stepMoment_flat hP (contDiff_rightDers hP _) t₁₂ hbL hΛ hs hsb hw)
  have k₂ := abs_stepBlock_sub_value_le hP (contDiff_rightDers hG _) g₁₂ hbL hC₁₂ hs hsb
    (farWeight_mono hw (by norm_num))
  have k₃ := (abs_sub_le _ _ _).trans (add_le_add k₁ k₂)
  rwa [add_comm] at k₃

end Point

end

end Aperanton.DerivativesOfTheMeanOfAFunctionUpToTheThirdOrderAtANearlyCriticalPoint4D
