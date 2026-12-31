/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D
/-!
# The third order of the next level with half its constant: the order of the constants of a step

Namespace
`Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`StepNumbers`, `abs_third_region_le` (the module of the third order of a level on a region): the
numbers of a step through `m` levels and the third order there; `BackDir` (the module of the
background of a coarse field); `TreeBounds`, `thirdMain`, `thirdRest`, `crudeSum`; `treeFactor`,
`treeRadius`, `treeLow`, `wholeNum`, `exists_treeFactor_le` (root 2804); `smoothNum`,
`exists_smoothNum_le`; `KernelBounds`, `exists_kernelBounds` (root 2794); `towerKernel` (root 2786).

## What it proves

1. `eventually_logPow_le`, `eventually_rates_le`, `exists_theta`, `exists_radius_le`,
   `thirdRest_le`, `crudeSum_le`, `eventually_fluctuation_sizes`, `eventually_fluctuation`: THE
   SIZES OF THE FLUCTUATION AGAINST THE SHARPNESS: for a number of free links and distances below a
   power of the logarithm of the sharpness, the rest of the third order is, from some sharpness on,
   at most the sharpness.
2. `stepWidth`, `stepSlope`, `stepNumbers_of_le`, `exists_stepNumbers`: THE NUMBERS OF A STEP EXIST,
   IN THIS ORDER: the number `m` of steps; the rate `θ` and the distance `D₀` of the cut; the
   constant `C₃` of the third order; the radius `r₀`; the sharpness.
3. `regionFree`, `regionFar`, `AtDepth`, `RegionStep`, `StepBack`: A REGION UNDER `m` BLOCK STEPS:
   the free energy of the finer fields above a coarse field with the frozen links at the unit, the
   mean of its far configurations, and the hypotheses on the finer level.
4. `exists_third_step`: THE THIRD ORDER COMES BACK WITH HALF ITS CONSTANT AFTER `m` BLOCK
   STEPS: if the finer level has the local bounds of a level with the constants `κ C₂` and
   `κ C₃`, `C₃ >= K₃ (C₂ + 1)`, within `r₀` of the unit, the form of the exact tower up to
   `κ θ`, and a crude bound `κ ^ p`, and if the mean of the configurations with a free link
   farther than `r₀ / 32` from the background is at most `(1 / κ ^ (p + 4)) ^ 3 / 2`, then the
   third derivative of the free energy at every coarse field within `r₀` of the unit is at
   most `κ (C₃ / 2)` times the tree form.

## The row

The module of the third order of a level on a region carries the inequalities between the
numbers of a step as hypotheses. Here they are fulfilled at one choice of the constants made
before the sharpness, for every box, every ladder, every depth and every region at once: the
same radius `r₀` and the same constant `C₃` below and above, so the statement can be used
again at the next `m` steps.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`qa_const.cjs` beside the module's text in the working folder): the
least `m` with `treeFactor <= 1 / 8` is `3765`, `smoothNum <= 1 / 16` holds from `289` on; at
`m = 3765` the kernels give `K₃` of the order `10 ^ 140271`, `θ` is of the order `10 ^ (-366652)`,
and `r₀` of the order `10 ^ (-506932)`. AGAINST THE QUANTITY THEY ARE USED WITH: `C₃ / 4` for the
contracted third order and `C₃ / 4` for all the rest, `C₃ / 2` in all; none of the numbers reads the
box, the depth or the sharpness, and the sharpness is chosen last.

## The controls

`C₂ = 0`: the constant of the third order is still at least `K₃`, the kernels. `p` large: the
mean of the far configurations is asked to be smaller, and the sharpness starts later.
`F = 0`: its form is zero, while `form` asks for the one of the tower up to `κ θ`, so the case
is outside.

## The field it works towards

The member `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.82 and 24.83) at every level by induction on the depth. With it the chart modulus of the
weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`exists_factor_le`; `eventually_logPow_le`; `eventually_rates_le`; `exists_theta`;
`exists_radius_le`; `thirdRest_le`; `crudeSum_le`; `eventually_fluctuation_sizes`;
`eventually_fluctuation`; `stepWidth`; `stepSlope`; `one_le_stepWidth`; `stepNumbers_of_le`;
`exists_stepNumbers`; `regionFree`; `regionFar`; `AtDepth`; `RegionStep`; `StepBack`;
`thirdMain_le`; `abs_third_le_half`; `exists_third_step`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every sequence of sharpnesses in
`[amin, amax]` times `κ`, `0 < amin`; every family of boxes whose sides double from level to
level and have quotients at most `Λ`; every region whose number of free links is at most a
power of the logarithm of the sharpness; the mean of the far configurations is a hypothesis
with its number.
-/

set_option autoImplicit false

namespace Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
open Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potMean)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn paramFree)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (smallBallConst smallBallConst_nonneg)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (chainConst)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (traceSize traceSize_nonneg)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (liftAmp liftAmp_pos liftRate liftRate_pos)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
  (crudeNum crudeNum_nonneg tailSum one_le_tailSum cubNum cubNum_nonneg)
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
open Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
  (supNum supNum_nonneg smoothNum exists_smoothNum_le)
open Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
open Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
open Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
open Aperanton.ThirdOrderOfALevelOnARegionFromTheLevelBelowAndTheMeanOfItsFarConfigurations4D

/-! ## Section 1. Small factors, and the powers of the logarithm of the sharpness -/

section Small

/-- A positive number, at most one, whose product with `K` is at most `w`. -/
theorem exists_factor_le {K w : ℝ} (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ K * θ ≤ w := by
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨min 1 (w / (K + 1)), lt_min one_pos (div_pos hw hK1), min_le_left _ _, ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans ?_
  have e1 : K * (w / (K + 1)) = w * (K / (K + 1)) := by ring
  rw [e1]
  exact mul_le_of_le_one_right hw.le ((div_le_one hK1).mpr (by linarith))

/-- A power of one plus the logarithm is, from some number on, below any multiple of the square
    root. -/
theorem eventually_logPow_le (A : ℕ) {K : ℝ} (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ κ : ℝ in Filter.atTop, K * (1 + Real.log κ) ^ A ≤ δ * Real.sqrt κ := by
  have hE : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  obtain ⟨c, hc0, -, hc⟩ := exists_factor_le
    (by positivity : 0 ≤ K * 2 ^ A * Real.sqrt (Real.exp 1)) hδ
  have ht : Filter.Tendsto (fun κ : ℝ ↦ Real.sqrt (Real.exp 1 * κ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.tendsto_id.const_mul_atTop (Real.exp_pos 1))
  filter_upwards [ht.eventually ((Real.isLittleO_pow_log_id_atTop (n := A)).def hc0),
    Filter.eventually_ge_atTop (1 : ℝ)] with κ h2 hκ
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have h3 : ‖Real.log (Real.sqrt (Real.exp 1 * κ)) ^ A‖ ≤ c * ‖Real.sqrt (Real.exp 1 * κ)‖ := h2
  have hl : 0 ≤ (1 + Real.log κ) / 2 := by linarith [Real.log_nonneg hκ]
  have e1 : Real.log (Real.sqrt (Real.exp 1 * κ)) = (1 + Real.log κ) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (Real.exp_pos 1).ne' hκ0.ne', Real.log_exp]
  rw [e1, Real.norm_of_nonneg (pow_nonneg hl A), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul (Real.exp_pos 1).le] at h3
  have e0 : 1 + Real.log κ = 2 * ((1 + Real.log κ) / 2) := by ring
  calc K * (1 + Real.log κ) ^ A = K * (2 * ((1 + Real.log κ) / 2)) ^ A := by rw [← e0]
    _ = K * 2 ^ A * ((1 + Real.log κ) / 2) ^ A := by rw [mul_pow, mul_assoc]
    _ ≤ K * 2 ^ A * (c * (Real.sqrt (Real.exp 1) * Real.sqrt κ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = K * 2 ^ A * Real.sqrt (Real.exp 1) * c * Real.sqrt κ := by ring
    _ ≤ δ * Real.sqrt κ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

/-- The rates of the kernels at the orders two and one are, from some sharpness on, a small part of
    it, for a small field. -/
theorem eventually_rates_le {C amax x θ z : ℝ} (hC : 0 ≤ C) (hamax : 0 < amax) (hθ : 0 < θ)
    (hz : 0 < z) (hx : C * (amax * (1921 * x)) ≤ θ / 2) :
    ∀ᶠ κ : ℝ in Filter.atTop,
      C * (κ * amax * (1921 * x) +
        Real.sqrt (κ * amax) * (1 + Real.log (κ * amax)) ^ 2) ≤ κ * θ ∧
      C * (1 + Real.log (κ * amax)) ≤ κ * z := by
  have ht : Filter.Tendsto (fun κ : ℝ ↦ κ * amax) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const hamax
  filter_upwards [
    ht.eventually (eventually_logPow_le 2 hC (by positivity : 0 < θ / (2 * amax))),
    ht.eventually (eventually_logPow_le 1 hC (by positivity : 0 < z / amax)),
    ht.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    Filter.eventually_gt_atTop (0 : ℝ)] with κ k1' k2' k3' hκ
  have k1 : C * (1 + Real.log (κ * amax)) ^ 2 ≤ θ / (2 * amax) * Real.sqrt (κ * amax) := k1'
  have k2 : C * (1 + Real.log (κ * amax)) ^ 1 ≤ z / amax * Real.sqrt (κ * amax) := k2'
  have k3 : 1 ≤ κ * amax := k3'
  have q1 : 1 ≤ Real.sqrt (κ * amax) := Real.one_le_sqrt.mpr k3
  have q2 : Real.sqrt (κ * amax) * Real.sqrt (κ * amax) = κ * amax :=
    Real.mul_self_sqrt (zero_le_one.trans k3)
  have q3 : Real.sqrt (κ * amax) ≤ κ * amax := by nlinarith
  constructor
  · have k4 := mul_le_mul_of_nonneg_left k1 (Real.sqrt_nonneg (κ * amax))
    have e1 : Real.sqrt (κ * amax) * (θ / (2 * amax) * Real.sqrt (κ * amax)) = κ * (θ / 2) := by
      calc Real.sqrt (κ * amax) * (θ / (2 * amax) * Real.sqrt (κ * amax)) =
          θ / (2 * amax) * (Real.sqrt (κ * amax) * Real.sqrt (κ * amax)) := by ring
        _ = κ * (θ / 2) * (amax / amax) := by rw [q2]; ring
        _ = κ * (θ / 2) := by rw [div_self hamax.ne', mul_one]
    rw [e1] at k4
    have k5 := mul_le_mul_of_nonneg_left hx hκ.le
    have e2 : C * (κ * amax * (1921 * x) +
        Real.sqrt (κ * amax) * (1 + Real.log (κ * amax)) ^ 2) =
        κ * (C * (amax * (1921 * x))) +
          Real.sqrt (κ * amax) * (C * (1 + Real.log (κ * amax)) ^ 2) := by ring
    rw [e2]
    have e3 : κ * (θ / 2) + κ * (θ / 2) = κ * θ := by ring
    linarith
  · rw [pow_one] at k2
    refine k2.trans ((mul_le_mul_of_nonneg_left q3 (by positivity)).trans (le_of_eq ?_))
    calc z / amax * (κ * amax) = κ * z * (amax / amax) := by ring
      _ = κ * z := by rw [div_self hamax.ne', mul_one]

/-- **One number for all the rates of a step.** -/
theorem exists_theta {T R G H Z Y q gp u : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hq : 0 ≤ q) (hgp : 0 < gp) (hu : 0 < u) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 88519680 * θ * q + θ * 128 ≤ gp ∧
      H * (Z * θ + θ * (2 ^ 20 * 256)) ≤ 1 / 2 ∧ ∀ E : ℝ, E ≤ θ →
        128 * (T * E) ≤ 1 / 32 ∧
        2 * H * (T * R * E + Y * θ + (Z * θ + θ * (2 ^ 20 * 256)) * T) + T * E ≤ u ∧
        ∀ r₀ z : ℝ, 0 ≤ r₀ → 96 * (G * (15361 * z)) ≤ r₀ / 2 →
          96 * (G * (15361 * z + 2 * r₀ * (128 * (T * R * E)) +
            15361 * (θ * (1921 * (2 * r₀ * (1 + 128 * T)))) +
            θ * 128 * (2 * r₀ * (1 + 128 * T)))) ≤ r₀ := by
  obtain ⟨k₁, h₁⟩ : ∃ k, k = 4096 * T := ⟨_, rfl⟩
  obtain ⟨k₂, h₂⟩ : ∃ k, k = 88519680 * q + 128 := ⟨_, rfl⟩
  obtain ⟨k₃, h₃⟩ : ∃ k, k = H * (Z + 2 ^ 20 * 256) := ⟨_, rfl⟩
  obtain ⟨k₄, h₄⟩ : ∃ k, k = 96 * (G * (256 * (T * R) +
    (15361 * 1921 + 128) * (2 * (1 + 128 * T)))) := ⟨_, rfl⟩
  obtain ⟨k₅, h₅⟩ : ∃ k, k = 2 * H * (T * R + Y + (Z + 2 ^ 20 * 256) * T) + T := ⟨_, rfl⟩
  have p₁ : 0 ≤ k₁ := by rw [h₁]; positivity
  have p₂ : 0 ≤ k₂ := by rw [h₂]; positivity
  have p₃ : 0 ≤ k₃ := by rw [h₃]; positivity
  have p₄ : 0 ≤ k₄ := by rw [h₄]; positivity
  have p₅ : 0 ≤ k₅ := by rw [h₅]; positivity
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_factor_le (K := k₁ + k₂ + k₃ + k₄ + k₅) (by positivity)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (lt_min hgp hu))
  have w1 := hθ.trans (min_le_left _ _)
  have w2 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have w3 := hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have t₁ : k₁ * θ ≤ (k₁ + k₂ + k₃ + k₄ + k₅) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) hθ0.le
  have t₂ : k₂ * θ ≤ (k₁ + k₂ + k₃ + k₄ + k₅) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) hθ0.le
  have t₃ : k₃ * θ ≤ (k₁ + k₂ + k₃ + k₄ + k₅) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) hθ0.le
  have t₄ : k₄ * θ ≤ (k₁ + k₂ + k₃ + k₄ + k₅) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) hθ0.le
  have t₅ : k₅ * θ ≤ (k₁ + k₂ + k₃ + k₄ + k₅) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) hθ0.le
  refine ⟨θ, hθ0, hθ1, ?_, ?_, fun E hE ↦ ⟨?_, ?_, fun r₀ z hr hz ↦ ?_⟩⟩
  · have e : 88519680 * θ * q + θ * 128 = k₂ * θ := by rw [h₂]; ring
    linarith
  · have e : H * (Z * θ + θ * (2 ^ 20 * 256)) = k₃ * θ := by rw [h₃]; ring
    linarith
  · have e : 128 * (T * θ) = k₁ * θ / 32 := by rw [h₁]; ring
    have a1 := mul_le_mul_of_nonneg_left hE hT
    linarith
  · have a1 := mul_le_mul_of_nonneg_left hE hT
    have a2 := mul_le_mul_of_nonneg_left hE (mul_nonneg hT hR)
    have a3 := mul_le_mul_of_nonneg_left a2 (mul_nonneg zero_le_two hH)
    have e : k₅ * θ = 2 * H * (T * R * θ) +
        2 * H * (Y * θ + (Z * θ + θ * (2 ^ 20 * 256)) * T) + T * θ := by rw [h₅]; ring
    have e' : 2 * H * (T * R * E + Y * θ + (Z * θ + θ * (2 ^ 20 * 256)) * T) + T * E =
        2 * H * (T * R * E) + 2 * H * (Y * θ + (Z * θ + θ * (2 ^ 20 * 256)) * T) + T * E := by
      ring
    rw [e']
    linarith
  · have a2 := mul_le_mul_of_nonneg_left hE (mul_nonneg hT hR)
    have a4 : 96 * (G * (256 * (T * R * E) +
        (15361 * 1921 + 128) * (θ * (2 * (1 + 128 * T))))) ≤ k₄ * θ := by
      have e : k₄ * θ = 96 * (G * (256 * (T * R * θ) +
          (15361 * 1921 + 128) * (θ * (2 * (1 + 128 * T))))) := by rw [h₄]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hG) (by norm_num)
      linarith
    have a5 := mul_le_mul_of_nonneg_left (a4.trans (t₄.trans w1)) hr
    have e : 96 * (G * (15361 * z + 2 * r₀ * (128 * (T * R * E)) +
        15361 * (θ * (1921 * (2 * r₀ * (1 + 128 * T)))) +
        θ * 128 * (2 * r₀ * (1 + 128 * T)))) =
        96 * (G * (15361 * z)) + r₀ * (96 * (G * (256 * (T * R * E) +
          (15361 * 1921 + 128) * (θ * (2 * (1 + 128 * T)))))) := by ring
    rw [e]
    linarith

/-- **One radius for all the sizes of a step.** -/
theorem exists_radius_le {P N C amax b₁ θ X : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hamax : 0 ≤ amax) (hb₁ : 0 < b₁) (hθ : 0 < θ) (hX : 0 < X) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ ∀ r₀ : ℝ, r₀ ≤ r₁ → r₀ * P ^ 2 ≤ 1 / 16 ∧
      1920 * (r₀ * P) ≤ b₁ ∧ r₀ < X ∧ r₀ * N ≤ θ / 2 ∧
      C * (amax * (1921 * (r₀ * P))) ≤ θ / 2 := by
  have c1 : 0 ≤ P ^ 2 := by positivity
  have c2 : 0 ≤ 1920 * P := by positivity
  have c4 : 0 ≤ C * (amax * (1921 * P)) := by positivity
  obtain ⟨K, hK⟩ : ∃ x, x = P ^ 2 + 1920 * P + N + C * (amax * (1921 * P)) := ⟨_, rfl⟩
  obtain ⟨θ₁, h0, h1, h2⟩ := exists_factor_le (by rw [hK]; positivity : 0 ≤ K)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 16) (lt_min hb₁ (half_pos hθ)))
  have w1 := h2.trans (min_le_left _ _)
  have w2 := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have w3 := h2.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min θ₁ (X / 2), lt_min h0 (half_pos hX), (min_le_left _ _).trans h1,
    fun r₀ hr1 ↦ ?_⟩
  have hr2 : r₀ ≤ θ₁ := hr1.trans (min_le_left _ _)
  have hr3 : r₀ ≤ X / 2 := hr1.trans (min_le_right _ _)
  have g : ∀ c : ℝ, 0 ≤ c → c ≤ K → r₀ * c ≤ K * θ₁ := fun c hc hc1 ↦
    (mul_le_mul hr2 hc1 hc h0.le).trans_eq (mul_comm _ _)
  refine ⟨(g _ c1 (by linarith)).trans w1, ?_, by linarith, (g N hN (by linarith)).trans w3, ?_⟩
  · have k := (g _ c2 (by linarith)).trans w2
    linarith
  · have k := (g _ c4 (by linarith)).trans w3
    have e : C * (amax * (1921 * (r₀ * P))) = r₀ * (C * (amax * (1921 * P))) := by ring
    rw [e]
    exact k

end Small

/-! ## Section 2. The fluctuation about the point of a step against the sharpness -/

section Fluctuation

/-- The rest of the third order in the letters of the root of the sharpness. -/
theorem thirdRest_le {T R M s e q ℓ Ka Kb : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (heM : e * M ≤ 1) (hT : 0 ≤ T) (hR : 0 ≤ R) (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ)
    (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (h1 : T * R ^ 2 * s ≤ Ka * (q * ℓ))
    (h2 : T * R * s ^ 2 ≤ Kb * ℓ) :
    thirdRest T R M s e ≤
      (1 + 6 * ((2 * Ka + 2) * (2 * Kb + 2)) + 6 * (2 * Kb + 2) ^ 3) * (q * ℓ ^ 3) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have eM0 : 0 ≤ e * M := mul_nonneg he hM
  obtain ⟨a, ha⟩ : ∃ x, x = 2 * (T * R ^ 2) * s + e * (2 * M) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x, x = 2 * (T * R) * s ^ 2 + e * (2 * M) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have qℓ : 1 ≤ q * ℓ := one_le_mul_of_one_le_of_one_le hq hℓ
  have a1 : a ≤ (2 * Ka + 2) * (q * ℓ) := by
    rw [ha]
    linarith [(by ring : (2 * Ka + 2) * (q * ℓ) = 2 * (Ka * (q * ℓ)) + 2 * (q * ℓ)),
      (by ring : 2 * (T * R ^ 2) * s + e * (2 * M) = 2 * (T * R ^ 2 * s) + 2 * (e * M))]
  have b1 : b ≤ (2 * Kb + 2) * ℓ := by
    rw [hb]
    linarith [(by ring : (2 * Kb + 2) * ℓ = 2 * (Kb * ℓ) + 2 * ℓ),
      (by ring : 2 * (T * R) * s ^ 2 + e * (2 * M) = 2 * (T * R * s ^ 2) + 2 * (e * M))]
  have m1 : M * e ^ 3 ≤ 1 := by
    have e1 : M * e ^ 3 = e * M * e ^ 2 := by ring
    rw [e1]
    exact (mul_le_mul heM (pow_le_one₀ he he1) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have l2 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
  have l3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  have x1 : 1 ≤ q * ℓ ^ 3 := one_le_mul_of_one_le_of_one_le hq l3
  have x2 : a * b ≤ (2 * Ka + 2) * (2 * Kb + 2) * (q * ℓ ^ 3) := by
    calc a * b ≤ (2 * Ka + 2) * (q * ℓ) * ((2 * Kb + 2) * ℓ) :=
          mul_le_mul a1 b1 hb0 (by positivity)
      _ = (2 * Ka + 2) * (2 * Kb + 2) * (q * ℓ ^ 2) := by ring
      _ ≤ (2 * Ka + 2) * (2 * Kb + 2) * (q * ℓ ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l2 hq0) (by positivity)
  have x3 : b ^ 3 ≤ (2 * Kb + 2) ^ 3 * (q * ℓ ^ 3) := by
    calc b ^ 3 ≤ ((2 * Kb + 2) * ℓ) ^ 3 := pow_le_pow_left₀ hb0 b1 3
      _ = (2 * Kb + 2) ^ 3 * (1 * ℓ ^ 3) := by ring
      _ ≤ (2 * Kb + 2) ^ 3 * (q * ℓ ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by positivity))
            (by positivity)
  have e2 : thirdRest T R M s e = M * e ^ 3 + (6 * (a * b) + 6 * b ^ 3) := by
    rw [ha, hb]
    rfl
  rw [e2]
  have e3 : (1 + 6 * ((2 * Ka + 2) * (2 * Kb + 2)) + 6 * (2 * Kb + 2) ^ 3) * (q * ℓ ^ 3) =
      q * ℓ ^ 3 + 6 * ((2 * Ka + 2) * (2 * Kb + 2) * (q * ℓ ^ 3)) +
        6 * ((2 * Kb + 2) ^ 3 * (q * ℓ ^ 3)) := by ring
  rw [e3]
  linarith

/-- The crude bound of the kernels is a power of the sharpness. -/
theorem crudeSum_le {κ a R KR : ℝ} (hκ : 1 ≤ κ) (ha : 0 ≤ a) (hR : 0 ≤ R) (hR1 : R ≤ KR) (p : ℕ) :
    crudeSum (κ * a) R (κ ^ p) ≤
      (2 * crudeNum a * (15361 * (1 + KR)) ^ 3 + (1 + KR) ^ 3) * κ ^ (p + 3) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have k1 : κ ≤ κ ^ 3 := le_self_pow₀ hκ (by norm_num)
  have k2 : κ ^ 2 ≤ κ ^ 3 := pow_le_pow_right₀ hκ (by norm_num)
  have k3 : κ ^ 3 ≤ κ ^ (p + 3) := pow_le_pow_right₀ hκ (by omega)
  have k4 : κ ^ p ≤ κ ^ (p + 3) := pow_le_pow_right₀ hκ (by omega)
  have c1 : crudeNum (κ * a) ≤ κ ^ 3 * crudeNum a := by
    unfold crudeNum
    have x1 := mul_le_mul_of_nonneg_right k1 ha
    have x2 := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ 3 * a ^ 2)
    calc κ * a + 3 * (κ * a) ^ 2 + 4 * (κ * a) ^ 3 =
        κ * a + κ ^ 2 * (3 * a ^ 2) + κ ^ 3 * (4 * a ^ 3) := by ring
      _ ≤ κ ^ 3 * a + κ ^ 3 * (3 * a ^ 2) + κ ^ 3 * (4 * a ^ 3) := by linarith
      _ = κ ^ 3 * (a + 3 * a ^ 2 + 4 * a ^ 3) := by ring
  have ca := crudeNum_nonneg ha
  have c2 : crudeNum (κ * a) ≤ κ ^ (p + 3) * crudeNum a :=
    c1.trans (mul_le_mul_of_nonneg_right k3 ca)
  have r1 : (15361 * (1 + R)) ^ 3 ≤ (15361 * (1 + KR)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have r2 : (1 + R) ^ 3 ≤ (1 + KR) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hKR : 0 ≤ KR := hR.trans hR1
  unfold crudeSum
  have y1 : crudeNum (κ * a) * (15361 * (1 + R)) ^ 3 ≤
      κ ^ (p + 3) * crudeNum a * (15361 * (1 + KR)) ^ 3 :=
    mul_le_mul c2 r1 (by positivity) (by positivity)
  have y2 : κ ^ p * (1 + R) ^ 3 ≤ κ ^ (p + 3) * (1 + KR) ^ 3 :=
    mul_le_mul k4 r2 (by positivity) (by positivity)
  calc 2 * crudeNum (κ * a) * (15361 * (1 + R)) ^ 3 + κ ^ p * (1 + R) ^ 3 =
      2 * (crudeNum (κ * a) * (15361 * (1 + R)) ^ 3) + κ ^ p * (1 + R) ^ 3 := by ring
    _ ≤ 2 * (κ ^ (p + 3) * crudeNum a * (15361 * (1 + KR)) ^ 3) +
        κ ^ (p + 3) * (1 + KR) ^ 3 := by linarith
    _ = (2 * crudeNum a * (15361 * (1 + KR)) ^ 3 + (1 + KR) ^ 3) * κ ^ (p + 3) := by ring

/-- **THE SIZES OF THE FLUCTUATION AGAINST THE SHARPNESS.** From some sharpness on, for a number of
    free links below a power of its logarithm: a radius `s` and a probability `e` that is a power
    of the sharpness for which the hypotheses of the concentration hold; on the event of the radius
    `s` the first order of a second derivative is at most the root of the sharpness times a power
    of its logarithm, and the first order of a force along an exact lift a power of the
    logarithm. -/
theorem eventually_fluctuation_sizes {Sb La f bl KT KR KM : ℝ} (hSb : 0 ≤ Sb) (hLa : 0 ≤ La)
    (hf : 0 < f) (hbl : 0 < bl) (hbl1 : bl ≤ 1) (hKT : 0 ≤ KT) (hKR : 0 ≤ KR) (p A : ℕ) :
    ∃ Ka Kb : ℝ, 0 ≤ Ka ∧ 0 ≤ Kb ∧ ∀ᶠ κ : ℝ in Filter.atTop, ∀ nf b₂ T R M : ℝ, 0 ≤ nf →
      nf ≤ (1 + Real.log κ) ^ A → bl ≤ b₂ → T ≤ κ * KT → 0 ≤ R → R ≤ KR → M ≤ KM * κ ^ p →
      ∃ e s W : ℝ, e = (κ ^ (p + 1))⁻¹ ∧ 0 < e ∧ e ≤ 1 ∧
        nf * (Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La) +
          ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W ∧ 0 ≤ s ∧ s ≤ b₂ ∧
        4 / (f * κ) * (W + 1 ^ 2 / f) ≤ s ^ 2 ∧ e * M ≤ 1 ∧
        T * R ^ 2 * s ≤ Ka * (Real.sqrt κ * (1 + Real.log κ) ^ (A + 1)) ∧
        T * R * s ^ 2 ≤ Kb * (1 + Real.log κ) ^ (A + 1) := by
  have hlb : 0 ≤ Real.log (1 / bl) := Real.log_nonneg (one_le_one_div hbl hbl1)
  obtain ⟨Y, hY⟩ : ∃ x, x = Sb * (1 + Real.log (1 / bl)) + 2 + 2 * La := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨KW, hKW⟩ : ∃ x, x = Y + 3 * (p + 1) + 1 := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  obtain ⟨Ks, hKs⟩ : ∃ x, x = 4 / f * (KW + 1 / f) := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by rw [hKs]; positivity
  obtain ⟨Ka, hKa⟩ : ∃ x, x = KT * KR ^ 2 * (Ks + 1) := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by rw [hKa]; positivity
  obtain ⟨Kb, hKb⟩ : ∃ x, x = KT * KR * Ks := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  refine ⟨Ka, Kb, hKa0, hKb0, ?_⟩
  filter_upwards [eventually_logPow_le (A + 1) (by positivity : 0 ≤ Ks + 1) hbl,
    Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop KM] with κ k1 hκ hκM
  intro nf b₂ T R M hnf hnf1 hb₂ hT1 hR hR1 hM1
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hlog := Real.log_nonneg hκ
  obtain ⟨g, hg⟩ : ∃ x, x = 1 + Real.log κ := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  rw [← hg] at k1 hnf1
  obtain ⟨q, hq⟩ : ∃ x, x = Real.sqrt κ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hκ
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqq : q ^ 2 = κ := by rw [hq]; exact Real.sq_sqrt hκ0.le
  rw [← hq] at k1
  obtain ⟨ℓ, hℓ⟩ : ∃ x, x = g ^ (A + 1) := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact one_le_pow₀ hg1
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
  have hgℓ : g ≤ ℓ := by rw [hℓ]; exact le_self_pow₀ hg1 (Nat.succ_ne_zero A)
  have hb₂0 : 0 < b₂ := hbl.trans_le hb₂
  obtain ⟨e, he⟩ : ∃ x, x = (κ ^ (p + 1))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hκ)
  have hle : Real.log (1 / e) = (p + 1) * Real.log κ := by
    rw [he, one_div, inv_inv, Real.log_pow]
    push_cast
    ring
  -- the number of the concentration
  have hx : Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La ≤ Y * g := by
    have x1 : Real.log (1 / b₂) ≤ Real.log (1 / bl) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hbl hb₂)
    have x2 : 1 + Real.log κ + Real.log (1 / b₂) ≤ g * (1 + Real.log (1 / bl)) := by
      have := mul_nonneg (sub_nonneg.mpr hg1) hlb
      linarith [(by ring : g * (1 + Real.log (1 / bl)) =
        g + Real.log (1 / bl) + (g - 1) * Real.log (1 / bl))]
    have x3 := mul_le_mul_of_nonneg_left x2 hSb
    have x4 := mul_nonneg hLa (sub_nonneg.mpr hg1)
    rw [hY]
    linarith [(by ring : (Sb * (1 + Real.log (1 / bl)) + 2 + 2 * La) * g =
      Sb * (g * (1 + Real.log (1 / bl))) + 2 * g + 2 * La + 2 * (La * (g - 1)))]
  have hW : nf * (Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La) +
      ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ KW * ℓ := by
    have x1 : nf * (Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La) ≤ Y * ℓ := by
      calc nf * (Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La) ≤ nf * (Y * g) :=
            mul_le_mul_of_nonneg_left hx hnf
        _ ≤ g ^ A * (Y * g) := mul_le_mul_of_nonneg_right hnf1 (by positivity)
        _ = Y * ℓ := by rw [hℓ, pow_succ]; ring
    have x2 : ((3 : ℕ) : ℝ) * Real.log (1 / e) ≤ 3 * (p + 1) * ℓ := by
      rw [hle]
      have x3 : Real.log κ ≤ ℓ := by linarith
      have x4 := mul_le_mul_of_nonneg_left x3 (by positivity : (0 : ℝ) ≤ 3 * (p + 1))
      push_cast
      linarith [(by ring : (3 : ℝ) * ((p + 1) * Real.log κ) = 3 * (p + 1) * Real.log κ)]
    have x3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [hKW]
    linarith [(by ring : (Y + 3 * ((p : ℝ) + 1) + 1) * ℓ = Y * ℓ + 3 * (p + 1) * ℓ + ℓ)]
  -- the radius of the concentration
  have hv0 : 0 ≤ 4 / (f * κ) * (KW * ℓ + 1 ^ 2 / f) := by positivity
  obtain ⟨s, hs⟩ : ∃ x, x = Real.sqrt (4 / (f * κ) * (KW * ℓ + 1 ^ 2 / f)) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hss : s ^ 2 = 4 / (f * κ) * (KW * ℓ + 1 ^ 2 / f) := by rw [hs]; exact Real.sq_sqrt hv0
  have hsκ : s ^ 2 * κ ≤ Ks * ℓ := by
    have x1 : s ^ 2 * κ = 4 / f * (KW * ℓ + 1 / f) * (κ / κ) := by rw [hss]; ring
    rw [x1, div_self hκ0.ne', mul_one, hKs]
    have x2 : 1 / f ≤ 1 / f * ℓ := le_mul_of_one_le_right (by positivity) hℓ1
    calc 4 / f * (KW * ℓ + 1 / f) ≤ 4 / f * (KW * ℓ + 1 / f * ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 / f * (KW + 1 / f) * ℓ := by ring
  have hsq : s * q ≤ (Ks + 1) * ℓ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have y1 : 1 ≤ (Ks + 1) * ℓ := one_le_mul_of_one_le_of_one_le (by linarith) hℓ1
    have y2 : (Ks + 1) * ℓ ≤ ((Ks + 1) * ℓ) ^ 2 := le_self_pow₀ y1 two_ne_zero
    rw [mul_pow, hqq]
    linarith [(by ring : (Ks + 1) * ℓ = Ks * ℓ + ℓ)]
  have hsb : s ≤ b₂ := by
    refine le_trans ?_ hb₂
    refine le_of_mul_le_mul_right (hsq.trans ?_) hq0
    rw [hℓ]
    exact k1
  -- the rest
  have h1 : T * R ^ 2 * s ≤ Ka * (q * ℓ) := by
    calc T * R ^ 2 * s ≤ κ * KT * KR ^ 2 * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul hT1 (pow_le_pow_left₀ hR hR1 2)
            (by positivity) (by positivity)) hs0
      _ = KT * KR ^ 2 * q * (s * q) := by rw [← hqq]; ring
      _ ≤ KT * KR ^ 2 * q * ((Ks + 1) * ℓ) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Ka * (q * ℓ) := by rw [hKa]; ring
  have h2 : T * R * s ^ 2 ≤ Kb * ℓ := by
    calc T * R * s ^ 2 ≤ κ * KT * KR * s ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hT1 hR1 hR (by positivity)) (by positivity)
      _ = KT * KR * (s ^ 2 * κ) := by ring
      _ ≤ KT * KR * (Ks * ℓ) := mul_le_mul_of_nonneg_left hsκ (by positivity)
      _ = Kb * ℓ := by rw [hKb]; ring
  have heM : e * M ≤ 1 := by
    have x1 : e * κ ^ (p + 1) = 1 := by
      rw [he]
      exact inv_mul_cancel₀ (pow_pos hκ0 _).ne'
    calc e * M ≤ e * (κ * κ ^ p) := mul_le_mul_of_nonneg_left
          (hM1.trans (mul_le_mul_of_nonneg_right hκM (by positivity))) he0.le
      _ = e * κ ^ (p + 1) := by rw [pow_succ]; ring
      _ = 1 := x1
  refine ⟨e, s, KW * ℓ, he, he0, he1, hW, hs0, hsb, hss.ge, heM, ?_, ?_⟩
  · rw [← hq, ← hg, ← hℓ]
    exact h1
  · rw [← hg, ← hℓ]
    exact h2

/-- **THE FLUCTUATION AGAINST THE SHARPNESS.** From some sharpness on, for a number of free links
    and distances below a power of its logarithm: a radius `s` and a probability `e` that is a
    power of the sharpness for which the hypotheses of the concentration hold and the rest of the
    third order, with the powers of the distances, is at most the sharpness. -/
theorem eventually_fluctuation {Sb La f bl KT KR KM : ℝ} (hSb : 0 ≤ Sb) (hLa : 0 ≤ La)
    (hf : 0 < f) (hbl : 0 < bl) (hbl1 : bl ≤ 1) (hKT : 0 ≤ KT) (hKR : 0 ≤ KR) (p A : ℕ) :
    ∀ᶠ κ : ℝ in Filter.atTop, ∀ nf b₂ T R M R₀ : ℝ, 0 ≤ nf → nf ≤ (1 + Real.log κ) ^ A →
      bl ≤ b₂ → 0 ≤ T → T ≤ κ * KT → 0 ≤ R → R ≤ KR → 0 ≤ M → M ≤ KM * κ ^ p → 0 ≤ 1 + R₀ →
      1 + R₀ ≤ (1 + Real.log κ) ^ A → ∃ e s W : ℝ, e = (κ ^ (p + 1))⁻¹ ∧ 0 < e ∧ e ≤ 1 ∧
        nf * (Sb * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 + 2 * La) +
          ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W ∧ 0 ≤ s ∧ s ≤ b₂ ∧
        4 / (f * κ) * (W + 1 ^ 2 / f) ≤ s ^ 2 ∧
        thirdRest T R M s e * (1 + R₀) ^ 40 ≤ κ := by
  obtain ⟨Ka, Kb, hKa0, hKb0, hev⟩ := eventually_fluctuation_sizes (Sb := Sb) (La := La)
    (KM := KM) hSb hLa hf hbl hbl1 hKT hKR p A
  obtain ⟨K₀, hK₀⟩ : ∃ x, x = 1 + 6 * ((2 * Ka + 2) * (2 * Kb + 2)) + 6 * (2 * Kb + 2) ^ 3 :=
    ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  filter_upwards [hev, eventually_logPow_le (3 * (A + 1) + 40 * A) hK₀0 one_pos,
    Filter.eventually_ge_atTop (1 : ℝ)] with κ hf' k2 hκ
  intro nf b₂ T R M R₀ hnf hnf1 hb₂ hT hT1 hR hR1 hM hM1 hR₀ hR₀1
  obtain ⟨e, s, W, he, he0, he1, hW, hs0, hsb, hs2, heM, h1, h2⟩ := hf' nf b₂ T R M hnf hnf1 hb₂
    hT1 hR hR1 hM1
  refine ⟨e, s, W, he, he0, he1, hW, hs0, hsb, hs2, ?_⟩
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hlog := Real.log_nonneg hκ
  obtain ⟨g, hg⟩ : ∃ x, x = 1 + Real.log κ := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  rw [← hg] at k2 hR₀1 h1 h2
  obtain ⟨q, hq⟩ : ∃ x, x = Real.sqrt κ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hκ
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqq : q ^ 2 = κ := by rw [hq]; exact Real.sq_sqrt hκ0.le
  rw [← hq] at k2 h1
  obtain ⟨ℓ, hℓ⟩ : ∃ x, x = g ^ (A + 1) := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact one_le_pow₀ hg1
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
  rw [← hℓ] at h1 h2
  have hrest := thirdRest_le hM he0.le he1 heM hT hR hq1 hℓ1 hKa0 hKb0 h1 h2
  rw [← hK₀] at hrest
  have hpow : (1 + R₀) ^ 40 ≤ (g ^ A) ^ 40 := pow_le_pow_left₀ hR₀ hR₀1 40
  have e1 : ℓ ^ 3 * (g ^ A) ^ 40 = g ^ (3 * (A + 1) + 40 * A) := by
    rw [hℓ, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  calc thirdRest T R M s e * (1 + R₀) ^ 40 ≤ K₀ * (q * ℓ ^ 3) * (g ^ A) ^ 40 :=
        mul_le_mul hrest hpow (by positivity) (by positivity)
    _ = q * (K₀ * (ℓ ^ 3 * (g ^ A) ^ 40)) := by ring
    _ = q * (K₀ * g ^ (3 * (A + 1) + 40 * A)) := by rw [e1]
    _ ≤ q * (1 * q) := mul_le_mul_of_nonneg_left k2 hq0.le
    _ = κ := by rw [← hqq]; ring

end Fluctuation

/-! ## Section 3. The numbers of a step, in the order in which they are chosen -/

section Numbers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

/-- The width of the background of a step through `m` levels, in units of the radius of the coarse
    field. -/
def stepWidth (amin amax : ℝ) (m : ℕ) : ℝ :=
  4 * siteNum √(chainConst amin amax) (liftRate amin amax) m +
    2 * (1 + 128 * tailNum amin amax m) + 1

/-- The slope of the potential at the background over the sharpness: `z` the first order of the
    kernels, `θ` the rates of the second order, `E` the cut at the frozen links. -/
def stepSlope (amin amax r₀ θ z E : ℝ) (m : ℕ) : ℝ :=
  15361 * z + 2 * r₀ * (128 * (tailNum amin amax m * chainRow amin amax m * E)) +
    15361 * (θ * (1921 * (2 * r₀ * (1 + 128 * tailNum amin amax m)))) +
    θ * 128 * (2 * r₀ * (1 + 128 * tailNum amin amax m))

theorem one_le_stepWidth {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) (m : ℕ) :
    1 ≤ stepWidth amin amax m := by
  have h1 := siteNum_nonneg (Real.sqrt_nonneg (chainConst amin amax)) (liftRate amin amax) m
  have h2 := tailNum_nonneg h0 h01 m
  unfold stepWidth
  linarith

/-- **THE NUMBERS OF A STEP FROM THE INEQUALITIES BETWEEN THEM.** The coarse field ranges in the
    ball of the radius `r₀`, the same as for the level below; the turned finest fields stay within
    `r₀ / 2`; `θ` bounds the rates of the second order, `z` the one of the first order, `E` the cut
    at the frozen links. -/
theorem stepNumbers_of_le {amin amax C b₁ a₀ : ℝ} (hK : KernelBounds L C b₁ a₀) (h0 : 0 < amin)
    (h01 : amin ≤ amax) {b : ℕ → ℝ} (hb : ∀ j, amin ≤ b j ∧ b j ≤ amax) {m : ℕ}
    {κ ε r₀ C₃ θ z E : ℝ} (hκ : 1 ≤ κ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hz : 0 ≤ z) (hE : 0 ≤ E) (haκ : a₀ ≤ κ * amin)
    (hsm : smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m ≤ 1 / 16)
    (h1 : 128 * (tailNum amin amax m * E) ≤ 1 / 32)
    (h2 : r₀ * stepWidth amin amax m ^ 2 ≤ 1 / 16)
    (h3 : 1920 * (r₀ * stepWidth amin amax m) ≤ b₁) (h4 : r₀ < expSurjDelta L)
    (h5 : ε + r₀ * (8 * siteNum √(chainConst amin amax) (liftRate amin amax) m *
      towerPow amin amax + C₃ * ((2 ^ 20 + 1) * 256)) ≤ θ)
    (h6 : C * (κ * amax * (1921 * (r₀ * stepWidth amin amax m)) +
      Real.sqrt (κ * amax) * (1 + Real.log (κ * amax)) ^ 2) ≤ κ * θ)
    (h7 : C * (1 + Real.log (κ * amax)) ≤ κ * z)
    (h8 : 88519680 * θ * 3 ^ m + θ * 128 ≤ chainGap amin amax m)
    (h9 : powGreen amin amax m * (sizeNum m * θ + θ * (2 ^ 20 * 256)) ≤ 1 / 2)
    (h10 : 96 * (greenNum amin amax m * stepSlope amin amax r₀ θ z E m) ≤ r₀) :
    StepNumbers L amin amax C b₁ a₀ κ ε r₀ (κ * C₃) b m
      (2 * r₀ * (1 + 128 * tailNum amin amax m))
      (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
      (2 * r₀ * (smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m +
        128 * (tailNum amin amax m * E)))
      (2 * r₀ * (128 * (tailNum amin amax m * chainRow amin amax m * E)))
      (r₀ * stepWidth amin amax m) (r₀ / 2) (r₀ / 8) (κ * θ) (κ * θ) (κ * z)
      (stepSlope amin amax r₀ θ z E m) (r₀ / 32)
      (r₀ / 32 + 2 * greenNum amin amax m * stepSlope amin amax r₀ θ z E m) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hamax : 0 < amax := h0.trans_le h01
  have hT := tailNum_nonneg h0 h01 m
  have hR := (chainRow_pos h0 h01 m).le
  have hS := siteNum_nonneg (Real.sqrt_nonneg (chainConst amin amax)) (liftRate amin amax) m
  have hG := greenNum_nonneg h0 h01 m
  have hP1 := one_le_stepWidth h0 h01 m
  have ht : 0 ≤ stepSlope amin amax r₀ θ z E m := by
    unfold stepSlope
    positivity
  have hGt := mul_nonneg hG ht
  have hp : ∀ j, 1 ≤ κ * b j := fun j ↦ hK.one_le.trans
    (haκ.trans (mul_le_mul_of_nonneg_left (hb j).1 hκ0.le))
  have hle : ∀ j, κ * b j ≤ κ * amax := fun j ↦ mul_le_mul_of_nonneg_left (hb j).2 hκ0.le
  have hlog : ∀ j, Real.log (κ * b j) ≤ Real.log (κ * amax) := fun j ↦
    Real.log_le_log (zero_lt_one.trans_le (hp j)) (hle j)
  obtain ⟨P, hP⟩ : ∃ x, x = stepWidth amin amax m := ⟨_, rfl⟩
  have hP' : P = 4 * siteNum √(chainConst amin amax) (liftRate amin amax) m +
      2 * (1 + 128 * tailNum amin amax m) + 1 := hP
  rw [← hP] at hP1 h2 h3 h6 ⊢
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hrP : 0 ≤ r₀ * P := mul_nonneg hr₀.le hP0
  have e1 : 2 * (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m) +
      2 * r₀ * (1 + 128 * tailNum amin amax m) = r₀ * (P - 1) := by
    rw [hP']
    ring
  have e2 : r₀ * P = r₀ * (P - 1) + r₀ := by ring
  have q0 : 0 ≤ r₀ * (P - 1) := mul_nonneg hr₀.le (by linarith)
  have q1 : (r₀ * P) ^ 2 ≤ r₀ / 16 := by
    calc (r₀ * P) ^ 2 = r₀ * (r₀ * P ^ 2) := by ring
      _ ≤ r₀ * (1 / 16) := mul_le_mul_of_nonneg_left h2 hr₀.le
      _ = r₀ / 16 := by ring
  have q2 : r₀ * P ≤ 1 / 2 := by
    refine (pow_le_pow_iff_left₀ hrP (by norm_num) two_ne_zero).mp ?_
    refine q1.trans ?_
    norm_num
    linarith
  have q3 : (r₀ * (P - 1)) ^ 2 ≤ r₀ / 16 :=
    (pow_le_pow_left₀ q0 (by linarith) 2).trans q1
  exact
    { kernel := hK
      sharp := fun j ↦ haκ.trans (mul_le_mul_of_nonneg_left (hb j).1 hκ0.le)
      small_dir := by
        rw [e1]
        linarith
      radius := h3
      delta_nonneg := by positivity
      size := by
        have := mul_nonneg hr₀.le hS
        have e3 : r₀ * P = 4 * (r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m) +
            2 * r₀ * (1 + 128 * tailNum amin amax m) + r₀ := by
          rw [hP']
          ring
        rw [e3]
        linarith
      moved := by
        rw [e1]
        have k1 : 2 * r₀ * (smoothNum √(chainConst amin amax) (liftRate amin amax)
            (supNum amin amax) m + 128 * (tailNum amin amax m * E)) ≤ 2 * r₀ * (3 / 32) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      moved_radius := by linarith
      moved_level := by linarith
      err_nonneg := hε
      err := by
        have e3 : nearNum κ ε (towerPow amin amax)
            (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m) (κ * C₃) (r₀ / 2) =
            κ * (ε + r₀ * (8 * siteNum √(chainConst amin amax) (liftRate amin amax) m *
              towerPow amin amax + C₃ * ((2 ^ 20 + 1) * 256))) := by
          unfold nearNum
          ring
        rw [e3]
        exact mul_le_mul_of_nonneg_left h5 hκ0.le
      second := fun j ↦ by
        change C * (κ * b j * (1921 * (r₀ * P)) +
          Real.sqrt (κ * b j) * (1 + Real.log (κ * b j)) ^ 2) ≤ κ * θ
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hK.nonneg) h6
        have l3 := Real.log_nonneg (hp j)
        have l2 := hlog j
        exact add_le_add (mul_le_mul_of_nonneg_right (hle j) (by positivity))
          (mul_le_mul (Real.sqrt_le_sqrt (hle j)) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (by positivity) (Real.sqrt_nonneg _))
      second_nonneg := by positivity
      first := fun j ↦ (mul_le_mul_of_nonneg_left (by linarith [hlog j]) hK.nonneg).trans h7
      gap := by
        have k1 := mul_le_mul_of_nonneg_left h8 hκ0.le
        linarith [(by ring : κ * (88519680 * θ * 3 ^ m + θ * 128) =
          88519680 * (κ * θ) * 3 ^ m + κ * θ * 128)]
      weight := by
        have e3 : powGreen amin amax m / κ * (sizeNum m * (κ * θ) + κ * θ * (2 ^ 20 * 256)) =
            powGreen amin amax m * (sizeNum m * θ + θ * (2 ^ 20 * 256)) * (κ / κ) := by ring
        rw [e3, div_self hκ0.ne', mul_one]
        exact h9
      slope_nonneg := ht
      slope := by
        refine le_of_eq ?_
        unfold stepSlope
        ring
      ball_pos := by positivity
      ball := rfl
      ball_delta := by linarith
      ball_radius := by linarith }

/-- **THE NUMBERS OF A STEP EXIST, IN THIS ORDER**: `m` levels with `smoothNum` at most `1/16`;
    then `θ` and the distance `D₀` of the cut; then the constant `C₃` of the third order; then the
    radius `r₀`; then the sharpness. At every later sharpness, for every ladder with sharpnesses in
    the interval and every error of the form at most `θ / 2`, the numbers of a step hold with the
    radius `r₀ / 32` for the ball of the cost, and the error of the lifts is at most `u`. -/
theorem exists_stepNumbers {amin amax C b₁ a₀ : ℝ} (hK : KernelBounds L C b₁ a₀)
    (h0 : 0 < amin) (h01 : amin ≤ amax) {m : ℕ}
    (hsm : smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m ≤ 1 / 16)
    {u : ℝ} (hu : 0 < u) :
    ∃ θ D₀ : ℝ, 0 < θ ∧ ∀ C₃ : ℝ, 0 ≤ C₃ → ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → r₀ < expSurjDelta L ∧ ∃ z : ℝ, ∀ᶠ κ : ℝ in Filter.atTop,
        ∀ b : ℕ → ℝ, (∀ j, amin ≤ b j ∧ b j ≤ amax) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ θ / 2 →
          ∀ D : ℝ, D₀ ≤ D → ∃ t b₂ : ℝ, b₂ ≤ r₀ / 16 ∧
            StepNumbers L amin amax C b₁ a₀ κ ε r₀ (κ * C₃) b m
              (2 * r₀ * (1 + 128 * tailNum amin amax m))
              (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
              (2 * r₀ * (smoothNum √(chainConst amin amax) (liftRate amin amax)
                (supNum amin amax) m +
                  128 * (tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)))))
              (2 * r₀ * (128 * (tailNum amin amax m * chainRow amin amax m *
                Real.exp (-(treeRate amin amax m * D)))))
              (r₀ * stepWidth amin amax m) (r₀ / 2) (r₀ / 8) (κ * θ) (κ * θ) (κ * z) t
              (r₀ / 32) b₂ ∧
            liftErr amin amax κ (κ * θ) (κ * θ * (2 ^ 20 * 256)) D m ≤ u := by
  have hamax : 0 < amax := h0.trans_le h01
  have hT := tailNum_nonneg h0 h01 m
  have hR := (chainRow_pos h0 h01 m).le
  have hS := siteNum_nonneg (Real.sqrt_nonneg (chainConst amin amax)) (liftRate amin amax) m
  have hG := greenNum_nonneg h0 h01 m
  have hP0 : 0 ≤ stepWidth amin amax m := zero_le_one.trans (one_le_stepWidth h0 h01 m)
  have hrt := treeRate_pos h0 h01 m
  have hY : 0 ≤ srcNum m := by
    unfold srcNum
    positivity
  have hQ := towerPow_nonneg h0 h01
  obtain ⟨θ, hθ0, -, t1, t2, t3⟩ := exists_theta hT hR hG (powGreen_nonneg h0 h01 m)
    (sizeNum_pos m).le hY (by positivity : (0 : ℝ) ≤ 3 ^ m) (chainGap_pos h0 h01 m) hu
  refine ⟨θ, -Real.log θ / treeRate amin amax m, hθ0, fun C₃ hC₃ ↦ ?_⟩
  obtain ⟨r₁, hr0, hr1, hr⟩ := exists_radius_le hP0
    (by positivity : 0 ≤ 8 * siteNum √(chainConst amin amax) (liftRate amin amax) m *
      towerPow amin amax + C₃ * ((2 ^ 20 + 1) * 256)) hK.nonneg hamax.le hK.radius_pos hθ0
        (expSurjDelta_pos L)
  refine ⟨r₁, hr0, hr1, fun r₀ hr₀ hr₀1 ↦ ?_⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := hr r₀ hr₀1
  have hG1 : 0 < greenNum amin amax m + 1 := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = r₀ / (192 * 15361) / (greenNum amin amax m + 1) := ⟨_, rfl⟩
  have hz0 : 0 < z := by
    rw [hz]
    positivity
  have hz1 : 96 * (greenNum amin amax m * (15361 * z)) ≤ r₀ / 2 := by
    have e : 96 * (greenNum amin amax m * (15361 * z)) =
        r₀ / 2 * (greenNum amin amax m / (greenNum amin amax m + 1)) := by
      rw [hz]
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hG1).mpr (by linarith))
  refine ⟨s3, z, ?_⟩
  filter_upwards [eventually_rates_le hK.nonneg hamax hθ0 hz0 s5,
    Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop (a₀ / amin)]
    with κ hrates hκ hκa
  intro b hb ε hε hε1 D hD
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  have hEθ : E ≤ θ := by
    have k1 : -Real.log θ ≤ treeRate amin amax m * D := by
      have := (div_le_iff₀ hrt).mp hD
      linarith [mul_comm D (treeRate amin amax m)]
    rw [hE, ← Real.exp_log hθ0]
    refine Real.exp_le_exp.mpr ?_
    linarith
  rw [← hE]
  obtain ⟨u1, u2, u3⟩ := t3 E hEθ
  have haκ : a₀ ≤ κ * amin := (div_le_iff₀ h0).mp hκa
  have h10 := u3 r₀ z hr₀.le hz1
  have hslope0 : 0 ≤ greenNum amin amax m * stepSlope amin amax r₀ θ z E m := by
    refine mul_nonneg hG ?_
    unfold stepSlope
    positivity
  refine ⟨stepSlope amin amax r₀ θ z E m,
    r₀ / 32 + 2 * greenNum amin amax m * stepSlope amin amax r₀ θ z E m, ?_,
    stepNumbers_of_le hK h0 h01 hb hκ hr₀ (hr₀1.trans hr1) hε hθ0.le hz0.le hE0 haκ hsm u1 s1 s2
      s3 (by linarith) hrates.1 hrates.2 t1 t2 h10, ?_⟩
  · have h10' : 96 * (greenNum amin amax m * stepSlope amin amax r₀ θ z E m) ≤ r₀ := h10
    linarith
  · have e : liftErr amin amax κ (κ * θ) (κ * θ * (2 ^ 20 * 256)) D m =
        2 * powGreen amin amax m * (tailNum amin amax m * chainRow amin amax m * E +
          srcNum m * θ + (sizeNum m * θ + θ * (2 ^ 20 * 256)) * tailNum amin amax m) * (κ / κ) +
          tailNum amin amax m * E := by
      rw [hE]
      unfold liftErr
      ring
    rw [e, div_self hκ0.ne', mul_one]
    exact u2

end Numbers

/-! ## Section 4. The third order of the next level with half its constant -/

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

section Region

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The free energy of the finer fields of `m` block steps above a coarse field, the links of the
    frozen set at the unit: the function of the level `k` from the function `F` of the level
    `k + m`. -/
def regionFree (κ : ℝ) (bSeq : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc)))
    (r k m : ℕ) (F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ) :
    (Link4D (scaleBox4D k Nc) → 𝓜) → ℝ :=
  paramFree
    (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦ probHaar (carrierRange L))
    (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L))
    (chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L)
      k m F)

/-- The mean of the configurations with a free link farther than `b` from the one of `U₀`, under
    the law of the finer fields above `V`. -/
def regionFar (κ : ℝ) (bSeq : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc)))
    (r k m : ℕ) (F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ)
    (V : Link4D (scaleBox4D k Nc) → carrierRange L)
    (U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L) (b : ℝ) : ℝ :=
  potMean
    (Measure.pi fun _ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m ↦ probHaar (carrierRange L))
    (fun U ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
      (matrixHom L) k m F (carrierMatField L V,
        unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U))
    ((freeBall L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) U₀ b)ᶜ.indicator fun _ ↦ (1 : ℝ))

/-- Every frozen link off the trees of the blocks is at the distance `D` or more from the place of
    the coarse link `ℓ₀`. -/
def AtDepth (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (k m : ℕ) (D : ℝ)
    (ℓ₀ : Link4D (scaleBox4D k Nc)) : Prop :=
  ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
    i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
      D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
        (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)

/-- **A REGION UNDER `m` BLOCK STEPS.** The sharpnesses of the ladder are `κ b` with `b` in
    `[amin, amax]`; the trees of the blocks are frozen; the function `F` of the level `k + m` has
    the local bounds of a level with the constants `κ C₂`, `κ C₃` within `r₀` of the unit and the
    crude bound `κ ^ p`; its second derivative at the unit field is `κ` times the kernel of the
    exact tower up to `κ ε` times the power weight; the sides of the box are at least `2 ^ m` and
    have quotients at most `Λ`; the number of the free links is at most a power of the logarithm of
    the sharpness. -/
structure RegionStep (Λ amin amax κ C₂ C₃ r₀ ε : ℝ) (p A : ℕ) (bSeq : ℕ → ℝ)
    (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (r k m : ℕ)
    (F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ) : Prop where
  sharp : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax
  tree : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1)
  depth : k + m ≤ r
  level : TreeBounds L F r₀ (κ * C₂) (κ * C₃) (κ ^ p)
  err_nonneg : 0 ≤ ε
  form : NearMat L F 1 κ (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
    fun i j ↦ κ * ε * pairPow 20 i.1 j.1
  sides : ∃ n₀ : ℝ, 1 ≤ n₀ ∧ ∀ μ, 2 ^ m * n₀ ≤ (scaleBox4D (k + m) Nc μ : ℝ) ∧
    (scaleBox4D (k + m) Nc μ : ℝ) ≤ Λ * (2 ^ m * n₀)
  free : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) ≤ (1 + Real.log κ) ^ A

/-- A background of the coarse field `V` in the ball of the radius `r₀` through `m` block steps,
    with the numbers of `exists_backDir`, which gives one for every such `V` whose links other than
    the unit are at the distance `D` of the frozen links off the trees. -/
abbrev StepBack (amin amax κ r₀ D : ℝ) (bSeq : ℕ → ℝ)
    (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (r k m : ℕ)
    (V : Link4D (scaleBox4D k Nc) → carrierRange L)
    (X : (Link4D (scaleBox4D k Nc) → 𝓜) × (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜))
    (ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜) : Prop :=
  BackDir L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
    (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
    (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) V X ψ
    (2 * r₀ * (1 + 128 * tailNum amin amax m))
    (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
    (2 * r₀ * (smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m +
      128 * (tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)))))
    (2 * r₀ * (128 * (tailNum amin amax m * chainRow amin amax m *
      Real.exp (-(treeRate amin amax m * D)))))

end Region

/-- **THE MAIN TERM OF THE THIRD ORDER AGAINST THE SHARPNESS**: a quarter of the constant of the
    third order of the level below, a number times the one of the second order, and a number. -/
theorem thirdMain_le {A S₁ G₁ γ Λ η σ T B C amax κ C₂ C₃ w : ℝ} {m : ℕ} (hS : 0 ≤ S₁)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hamax : 0 ≤ amax) (hC₃ : 0 ≤ C₃)
    (hfac : treeFactor A S₁ γ m ≤ 1 / 8) (hw : w ≤ 1)
    (hwe : 3 * (wholeNum S₁ γ m + 1) ^ 2 * (treeConv 20 * 2 ^ 40) * w ≤ 1 / 8) (hη : 0 ≤ η)
    (hη1 : η ≤ w / 2) (hσ : 0 ≤ σ) (hσ1 : 2 * σ * (wholeNum S₁ γ m + 1) ≤ w / 2)
    (hT : 0 ≤ T) (hB : B = 1 + T + η) :
    thirdMain A S₁ G₁ γ Λ η σ B (C * (κ * amax)) (κ * C₂) (κ * C₃) m ≤
      κ * (C₃ / 4 + treeLow A G₁ γ Λ m * C₂ + C * amax * (cubNum m * (2 + T) ^ 3) * 2 ^ 40) := by
  have hN := wholeNum_nonneg hS hγ m
  have hK := treeConv_pos 20
  obtain ⟨N, hNe⟩ : ∃ x, x = wholeNum S₁ γ m := ⟨_, rfl⟩
  rw [← hNe] at hwe hσ1 hN
  obtain ⟨K, hKe⟩ : ∃ x, x = treeConv 20 * 2 ^ 40 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKe]
    positivity
  rw [← hKe] at hwe
  obtain ⟨y, hy⟩ : ∃ x, x = η + 2 * σ * (N + η) := ⟨_, rfl⟩
  have hη2 : η ≤ 1 := by linarith
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have hy1 : y ≤ w := by
    have k1 : 2 * σ * (N + η) ≤ 2 * σ * (N + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have herr : treeErr S₁ γ y m ≤ 1 / 8 := by
    have e1 : treeErr S₁ γ y m = 3 * (N + y) ^ 2 * K * y := by
      rw [hNe, hKe]
      unfold treeErr
      ring
    rw [e1]
    refine le_trans ?_ hwe
    have k1 : (N + y) ^ 2 ≤ (N + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left k1 (by norm_num)) hK0) hy1 hy0 (by positivity)
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have hB1 : B ≤ 2 + T := by
    rw [hB]
    linarith
  have hB3 : B * (B * B) ≤ (2 + T) ^ 3 := by
    calc B * (B * B) = B ^ 3 := by ring
      _ ≤ (2 + T) ^ 3 := pow_le_pow_left₀ hB0 hB1 3
  have t1 := mul_le_mul_of_nonneg_right (add_le_add hfac herr) (mul_nonneg hκ hC₃)
  have t3 : C * (κ * amax) * (cubNum m * (B * (B * B))) * 2 ^ 40 ≤
      κ * (C * amax * (cubNum m * (2 + T) ^ 3) * 2 ^ 40) := by
    have k1 := mul_le_mul_of_nonneg_left hB3 (cubNum_nonneg m)
    calc C * (κ * amax) * (cubNum m * (B * (B * B))) * 2 ^ 40 =
        κ * (C * amax * (cubNum m * (B * (B * B))) * 2 ^ 40) := by ring
      _ ≤ κ * (C * amax * (cubNum m * (2 + T) ^ 3) * 2 ^ 40) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left k1 (mul_nonneg hC hamax)) (by positivity)) hκ
  have e : thirdMain A S₁ G₁ γ Λ η σ B (C * (κ * amax)) (κ * C₂) (κ * C₃) m =
      (treeFactor A S₁ γ m + treeErr S₁ γ y m) * (κ * C₃) + treeLow A G₁ γ Λ m * (κ * C₂) +
        C * (κ * amax) * (cubNum m * (B * (B * B))) * 2 ^ 40 := by
    rw [hy, hNe]
    rfl
  have t4 : (1 / 8 + 1 / 8) * (κ * C₃) = κ * (C₃ / 4) := by ring
  rw [t4] at t1
  rw [e]
  calc (treeFactor A S₁ γ m + treeErr S₁ γ y m) * (κ * C₃) + treeLow A G₁ γ Λ m * (κ * C₂) +
        C * (κ * amax) * (cubNum m * (B * (B * B))) * 2 ^ 40 ≤
      κ * (C₃ / 4) + treeLow A G₁ γ Λ m * (κ * C₂) +
        κ * (C * amax * (cubNum m * (2 + T) ^ 3) * 2 ^ 40) := add_le_add (add_le_add t1 le_rfl) t3
    _ = κ * (C₃ / 4 + treeLow A G₁ γ Λ m * C₂ +
        C * amax * (cubNum m * (2 + T) ^ 3) * 2 ^ 40) := by ring

variable {L}

/-- **The third order at one sharpness**, from the numbers of a step and those of the fluctuation:
    half of the constant of the level below. -/
theorem abs_third_le_half {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {amin amax Λ C b₁ a₀ κ C₂ C₃ r₀ ε θ z D t b₂ w e s W R₀ η B : ℝ} {p A m r k : ℕ}
    {bSeq : ℕ → ℝ} {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))}
    {F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ}
    {V : Link4D (scaleBox4D k Nc) → carrierRange L}
    {X : (Link4D (scaleBox4D k Nc) → 𝓜) × (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜)}
    {ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜} (h0 : 0 < amin) (h01 : amin ≤ amax) (hC : 0 ≤ C)
    (hm12 : 12 ≤ m) (hκ : 1 ≤ κ) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hθ : 0 ≤ θ) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1)
    (hrad : r₀ ≤ treeRadius (liftAmp amin amax) (√(chainConst amin amax) * (1 + 24 * m))
      (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ m)
    (hfac : treeFactor (liftAmp amin amax) (√(chainConst amin amax) * (1 + 24 * m))
      (liftRate amin amax) m ≤ 1 / 8) (hw : w ≤ 1)
    (hwe : 3 * (wholeNum (√(chainConst amin amax) * (1 + 24 * m)) (liftRate amin amax) m + 1) ^ 2 *
      (treeConv 20 * 2 ^ 40) * w ≤ 1 / 8)
    (hσw : 4 * siteNum √(chainConst amin amax) (liftRate amin amax) m *
      (wholeNum (√(chainConst amin amax) * (1 + 24 * m)) (liftRate amin amax) m + 1) * r₀ ≤ w / 2)
    (hhalf : treeLow (liftAmp amin amax)
        (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ m *
          C₂ + C * amax * (cubNum m * (2 + tailNum amin amax m) ^ 3) * 2 ^ 40 + 1 ≤ C₃ / 4)
    (H : RegionStep L Λ amin amax κ C₂ C₃ r₀ ε p A bSeq S r k m F)
    (hX : StepBack L amin amax κ r₀ D bSeq S r k m V X ψ) (hb₂ : b₂ ≤ r₀ / 16)
    (hn : StepNumbers L amin amax C b₁ a₀ κ ε r₀ (κ * C₃) (fun j ↦ bSeq (r - 1 - j)) m
      (2 * r₀ * (1 + 128 * tailNum amin amax m))
      (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
      (2 * r₀ * (smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m +
        128 * (tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)))))
      (2 * r₀ * (128 * (tailNum amin amax m * chainRow amin amax m *
        Real.exp (-(treeRate amin amax m * D)))))
      (r₀ * stepWidth amin amax m) (r₀ / 2) (r₀ / 8) (κ * θ) (κ * θ) (κ * z) t (r₀ / 32) b₂)
    (hη : η = liftErr amin amax κ (κ * θ) (κ * θ * (2 ^ 20 * 256)) D m) (hη1 : η ≤ w / 2)
    (hB : B = 1 + tailNum amin amax m + η) (he0 : 0 < e) (he1 : e ≤ 1)
    (hW : (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) *
        (smallBallConst L * (1 + Real.log κ + Real.log (1 / b₂)) + 2 * 1 +
          2 * (chainRow amin amax m + chainGap amin amax m)) +
      ((3 : ℕ) : ℝ) * Real.log (1 / e) + Real.log 2 ≤ W) (hs0 : 0 ≤ s) (hsb : s ≤ b₂)
    (hs2 : 4 / ((chainFloor amin amax m - chainGap amin amax m) * κ) *
      (W + 1 ^ 2 / (chainFloor amin amax m - chainGap amin amax m)) ≤ s ^ 2)
    (hrest : thirdRest (thirdNum C (κ * amax) (κ * C₃)) (B * tailSum m)
      (crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p)) s e * (1 + R₀) ^ 40 ≤ κ)
    (hfar : regionFar L κ bSeq S r k m F V (backPoint hX) (r₀ / 32) ≤ e ^ 3 / 2)
    {ℓ₁ ℓ₂ ℓ₃ : Link4D (scaleBox4D k Nc)} (hdep : ∀ ℓ₀ ∈ [ℓ₁, ℓ₂, ℓ₃], AtDepth S k m D ℓ₀)
    (f₂ : (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) ≤ R₀) (f₃ : (siteInfDist ℓ₁.1 ℓ₃.1 : ℝ) ≤ R₀)
    {c₁ c₂ c₃ : 𝓜} (hc₁ : c₁ ∈ 𝔤) (hc₂ : c₂ ∈ 𝔤) (hc₃ : c₃ ∈ 𝔤) (hn₁ : ‖c₁‖ ≤ 1)
    (hn₂ : ‖c₂‖ ≤ 1) (hn₃ : ‖c₃‖ ≤ 1) :
    |rightDers [atLink ℓ₁ c₁, atLink ℓ₂ c₂, atLink ℓ₃ c₃] (regionFree L κ bSeq S r k m F)
        (carrierMatField L V)| ≤ κ * (C₃ / 2) * treeW 20 ℓ₁.1 ℓ₂.1 ℓ₃.1 := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hamax : 0 ≤ amax := (h0.trans_le h01).le
  have hT := tailNum_nonneg h0 h01 m
  have hSN := siteNum_nonneg (Real.sqrt_nonneg (chainConst amin amax)) (liftRate amin amax) m
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact liftErr_nonneg h0 h01 hκ0 (by positivity) (by positivity) D m
  have hS1 : 0 ≤ √(chainConst amin amax) * (1 + 24 * (m : ℝ)) := by positivity
  obtain ⟨n₀, hn₀, hsides⟩ := H.sides
  refine (abs_third_region_le h0 H.sharp H.tree hm12 H.depth hκ H.level (mul_nonneg hκ0.le hC₂)
    (mul_nonneg hκ0.le hC₃) (pow_nonneg hκ0.le p) H.form hX hn (by linarith) hn₀
    (fun μ ↦ (hsides μ).1) (fun μ ↦ (hsides μ).2) hrad (liftAmp_pos h0 h01) he0 he1 hW hs0 hsb
    hs2 hfar hdep f₂ f₃ hc₁ hc₂ hc₃ hn₁ hn₂ hn₃ hη hB).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (treeW_pos 20 _ _ _).le
  have hσ1 : 2 * (2 * r₀ * siteNum √(chainConst amin amax) (liftRate amin amax) m) *
      (wholeNum (√(chainConst amin amax) * (1 + 24 * m)) (liftRate amin amax) m + 1) ≤ w / 2 := by
    refine le_trans (le_of_eq ?_) hσw
    ring
  have hmain := thirdMain_le
    (G₁ := liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (Λ := Λ) (C₂ := C₂) hS1
    (liftRate_pos h0 h01) hκ0.le hC hamax hC₃ hfac hw hwe hη0 hη1 (by positivity) hσ1 hT hB
  refine (add_le_add hmain hrest).trans ?_
  obtain ⟨tl, htl⟩ : ∃ x, x = treeLow (liftAmp amin amax)
    (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ m :=
      ⟨_, rfl⟩
  obtain ⟨kr, hkr⟩ : ∃ x, x = C * amax * (cubNum m * (2 + tailNum amin amax m) ^ 3) * 2 ^ 40 :=
    ⟨_, rfl⟩
  rw [← htl, ← hkr] at hhalf ⊢
  have k := mul_le_mul_of_nonneg_left hhalf hκ0.le
  linarith [(by ring : κ * (tl * C₂ + kr + 1) = κ * (C₃ / 4 + tl * C₂ + kr) + κ - κ * (C₃ / 4)),
    (by ring : κ * (C₃ / 2) = κ * (C₃ / 4) + κ * (C₃ / 4))]

variable (L)

/-- **THE THIRD ORDER COMES BACK WITH HALF ITS CONSTANT AFTER `m` BLOCK STEPS.** For a compact
    connected simple group and sharpnesses in an interval, the constants are chosen in this order:
    a number `m` of steps; the size `θ` of the error of the form, the depth `D₀` of the region and
    a number `K₃`; the constants `C₂` and `C₃ >= K₃ (C₂ + 1)` of the orders two and three; the
    radius `r₀`; the powers `p` and `A`; the sharpness `κ₀`. THEN at every sharpness from `κ₀` on,
    for every box, ladder, region and function `F` of the finer level in the sense of
    `RegionStep`, every coarse field `V` and every background of `V` in the sense of `StepBack`:
    if under the law of the finer fields above `V` the mean of the configurations with a free link
    farther than `r₀ / 32` from the background is at most half of the third power of
    `1 / κ ^ (p + 4)`, then at three coarse links at the depth `D` of the region, within a power of
    the logarithm of the sharpness of each other, the third derivative of the free energy of the
    finer fields at `V` is at most `κ (C₃ / 2)` times the tree form of the weight of the three
    places in the distances of the coarse lattice. -/
theorem exists_third_step {amin amax Λ : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) (hΛ : 0 ≤ Λ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ θ D₀ K₃ : ℝ, 0 < θ ∧ 0 ≤ K₃ ∧
      ∀ C₂ C₃ : ℝ, 0 ≤ C₂ → K₃ * (C₂ + 1) ≤ C₃ → ∃ r₁ : ℝ, 0 < r₁ ∧
        ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∀ p A : ℕ, ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
          ∀ ε : ℝ, ε ≤ θ → ∀ D : ℝ, D₀ ≤ D → ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
            (bSeq : ℕ → ℝ) (S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))) (r k : ℕ)
            (F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ),
            RegionStep L Λ amin amax κ C₂ C₃ r₀ ε p A bSeq S r k m F →
            ∀ (V : Link4D (scaleBox4D k Nc) → carrierRange L)
              (X : (Link4D (scaleBox4D k Nc) → 𝓜) ×
                (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜))
              (ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜)
              (hX : StepBack L amin amax κ r₀ D bSeq S r k m V X ψ),
              regionFar L κ bSeq S r k m F V (backPoint hX) (r₀ / 32) ≤
                ((κ ^ (p + 3 + 1))⁻¹) ^ 3 / 2 →
              ∀ (R₀ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : Link4D (scaleBox4D k Nc)),
                1 + R₀ ≤ (1 + Real.log κ) ^ A →
                (∀ ℓ₀ ∈ [ℓ₁, ℓ₂, ℓ₃], AtDepth S k m D ℓ₀) →
                (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) ≤ R₀ → (siteInfDist ℓ₁.1 ℓ₃.1 : ℝ) ≤ R₀ →
                ∀ c₁ ∈ 𝔤, ∀ c₂ ∈ 𝔤, ∀ c₃ ∈ 𝔤, ‖c₁‖ ≤ 1 → ‖c₂‖ ≤ 1 → ‖c₃‖ ≤ 1 →
                  |rightDers [atLink ℓ₁ c₁, atLink ℓ₂ c₂, atLink ℓ₃ c₃]
                      (regionFree L κ bSeq S r k m F) (carrierMatField L V)| ≤
                    κ * (C₃ / 2) * treeW 20 ℓ₁.1 ℓ₂.1 ℓ₃.1 := by
  have hCh : 0 ≤ √(chainConst amin amax) := Real.sqrt_nonneg _
  have hA := liftAmp_pos h0 h01
  have hγ := liftRate_pos h0 h01
  have hamax : 0 < amax := h0.trans_le h01
  obtain ⟨C, b₁, a₀, hK⟩ := exists_kernelBounds L
  have hC := hK.nonneg
  obtain ⟨m₁, hm₁⟩ := exists_treeFactor_le hA hCh hγ (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨m₂, hm₂⟩ := exists_smoothNum_le hCh hγ (supNum_nonneg h0 h01)
    (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨max 12 (max m₁ m₂), fun m hm ↦ ?_⟩
  obtain ⟨hm12, hm'⟩ := max_le_iff.mp hm
  obtain ⟨hmm₁, hmm₂⟩ := max_le_iff.mp hm'
  have hfac := hm₁ m hmm₁
  have hsm := hm₂ m hmm₂
  have hT := tailNum_nonneg h0 h01 m
  have hS1 : 0 ≤ √(chainConst amin amax) * (1 + 24 * (m : ℝ)) := by positivity
  have hG1 : 0 ≤ liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m := by
    unfold liftGaugeNum
    positivity
  have hWN := wholeNum_nonneg hS1 hγ m
  have hSN := siteNum_nonneg hCh (liftRate amin amax) m
  have hfl := chainFloor_pos h0 h01 m
  have hgap := chainGap_pos h0 h01 m
  have hgapf := chainGap_le_floor amin amax m
  have hrow := chainRow_pos h0 h01 m
  have htc := treeConv_pos 20
  have hcub := cubNum_nonneg m
  have hts : 0 ≤ tailSum m := zero_le_one.trans (one_le_tailSum m)
  have htr := traceSize_nonneg L
  obtain ⟨w, hw0, hw1, hwe⟩ := exists_factor_le (by positivity : 0 ≤
    3 * (wholeNum (√(chainConst amin amax) * (1 + 24 * m)) (liftRate amin amax) m + 1) ^ 2 *
      (treeConv 20 * 2 ^ 40)) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨θ, D₀, hθ, hstep⟩ := exists_stepNumbers hK h0 h01 hsm (half_pos hw0)
  obtain ⟨tl, htl⟩ : ∃ x, x = treeLow (liftAmp amin amax)
    (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ m :=
      ⟨_, rfl⟩
  have htl0 : 0 ≤ tl := by
    have k1 := treeLowNumber_nonneg (q := (1 / 2) ^ m) hA.le hG1 (by positivity) hΛ
    rw [htl]
    unfold treeLow
    positivity
  obtain ⟨kr, hkr⟩ : ∃ x, x = C * amax * (cubNum m * (2 + tailNum amin amax m) ^ 3) * 2 ^ 40 :=
    ⟨_, rfl⟩
  have hkr0 : 0 ≤ kr := by
    rw [hkr]
    positivity
  refine ⟨θ / 2, D₀, 4 * (tl + kr + 1), half_pos hθ, by positivity, fun C₂ C₃ hC₂ hC₃ ↦ ?_⟩
  have hhalf : tl * C₂ + kr + 1 ≤ C₃ / 4 := by
    have k1 := mul_nonneg hkr0 hC₂
    linarith [(by ring : 4 * (tl + kr + 1) * (C₂ + 1) =
      4 * (tl * C₂ + kr + 1) + 4 * (tl + kr * C₂ + C₂))]
  have hC₃0 : 0 ≤ C₃ := by linarith [mul_nonneg htl0 hC₂]
  obtain ⟨r₁, hr0, hr1, hr⟩ := hstep C₃ hC₃0
  have hrad := treeRadius_pos hA hΛ hG1 (√(chainConst amin amax) * (1 + 24 * m))
    (liftRate amin amax) m
  obtain ⟨r₂, h20, -, h2⟩ := exists_factor_le (by positivity : 0 ≤
    4 * siteNum √(chainConst amin amax) (liftRate amin amax) m *
      (wholeNum (√(chainConst amin amax) * (1 + 24 * m)) (liftRate amin amax) m + 1))
        (half_pos hw0)
  refine ⟨min r₁ (min r₂ (treeRadius (liftAmp amin amax) (√(chainConst amin amax) * (1 + 24 * m))
    (liftGaugeNum √(chainConst amin amax) (liftRate amin amax) m) (liftRate amin amax) Λ m)),
    lt_min hr0 (lt_min h20 hrad), fun r₀ hr₀ hle p A ↦ ?_⟩
  obtain ⟨hle1, hle'⟩ := le_min_iff.mp hle
  obtain ⟨hle2, hle3⟩ := le_min_iff.mp hle'
  obtain ⟨-, z, hz⟩ := hr r₀ hr₀ hle1
  obtain ⟨KR, hKR⟩ : ∃ x, x = (2 + tailNum amin amax m) * tailSum m := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by
    rw [hKR]
    positivity
  have hfluct := eventually_fluctuation (Sb := smallBallConst L)
    (La := chainRow amin amax m + chainGap amin amax m)
    (f := chainFloor amin amax m - chainGap amin amax m) (bl := r₀ / 32)
    (KT := C * amax * 7681 ^ 3 + 49152 * C₃) (KR := KR)
    (KM := 2 * crudeNum (traceSize L * amax) * (15361 * (1 + KR)) ^ 3 + (1 + KR) ^ 3)
    (smallBallConst_nonneg L) (by positivity) (by linarith) (by positivity)
    (by linarith) (by positivity) hKR0 (p + 3) A
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp (hz.and hfluct)
  refine ⟨max 1 κ₀, le_max_left _ _, ?_⟩
  intro κ hκ ε hε D hD Nc instNc bSeq S r k F H V X ψ hX hfar R₀ ℓ₁ ℓ₂ ℓ₃ hR₀ hdep f₂ f₃ c₁ hc₁
    c₂ hc₂ c₃ hc₃ hn₁ hn₂ hn₃
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.mp hκ
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  obtain ⟨hz', hfl'⟩ := hκ₀ κ hκ2
  obtain ⟨t, b₂, hb₂, hn, hlift⟩ := hz' (fun j ↦ bSeq (r - 1 - j)) (fun j ↦ H.sharp _) ε
    H.err_nonneg hε D hD
  have hbl : r₀ / 32 ≤ b₂ := by
    have k1 := mul_nonneg (mul_nonneg zero_le_two (greenNum_nonneg h0 h01 m)) hn.slope_nonneg
    linarith [hn.ball]
  obtain ⟨η, hη⟩ : ∃ x, x = liftErr amin amax κ (κ * θ) (κ * θ * (2 ^ 20 * 256)) D m := ⟨_, rfl⟩
  rw [← hη] at hlift
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact liftErr_nonneg h0 h01 hκ0 (by positivity) (by positivity) D m
  obtain ⟨B, hB⟩ : ∃ x, x = 1 + tailNum amin amax m + η := ⟨_, rfl⟩
  have hB0 : 0 ≤ B * tailSum m := by
    rw [hB]
    positivity
  have hB1 : B * tailSum m ≤ KR := by
    rw [hKR]
    refine mul_le_mul_of_nonneg_right ?_ hts
    rw [hB]
    linarith
  have hR₀0 : 0 ≤ 1 + R₀ := by
    have k1 : (0 : ℝ) ≤ (siteInfDist ℓ₁.1 ℓ₂.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hT1 : thirdNum C (κ * amax) (κ * C₃) = κ * (C * amax * 7681 ^ 3 + 49152 * C₃) := by
    unfold thirdNum
    ring
  have hM1 : crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p) ≤
      (2 * crudeNum (traceSize L * amax) * (15361 * (1 + KR)) ^ 3 + (1 + KR) ^ 3) *
        κ ^ (p + 3) := by
    have k1 : traceSize L * (κ * amax) = κ * (traceSize L * amax) := by ring
    rw [k1]
    exact crudeSum_le hκ1 (by positivity) hB0 hB1 p
  have hM0 : 0 ≤ crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p) := by
    have k1 := crudeNum_nonneg (by positivity : 0 ≤ traceSize L * (κ * amax))
    unfold crudeSum
    positivity
  obtain ⟨e, s, W, he, he0, he1, hW, hs0, hsb, hs2, hrest⟩ := hfl'
    (((chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)ᶜ).card : ℝ) b₂
    (thirdNum C (κ * amax) (κ * C₃)) (B * tailSum m)
    (crudeSum (traceSize L * (κ * amax)) (B * tailSum m) (κ ^ p)) R₀ (Nat.cast_nonneg _) H.free
    hbl (by rw [hT1]; positivity) hT1.le hB0 hB1 hM0 hM1 hR₀0 hR₀
  rw [htl, hkr] at hhalf
  rw [← he] at hfar
  exact abs_third_le_half h0 h01 hC hm12 hκ1 hC₂ hC₃0 hθ.le hr₀ (hle1.trans hr1) hle3 hfac hw1 hwe
    ((mul_le_mul_of_nonneg_left hle2 (by positivity)).trans h2) hhalf H hX hb₂ hn hη hlift hB he0
    he1 hW hs0 hsb hs2 hrest hfar hdep f₂ f₃ hc₁ hc₂ hc₃ hn₁ hn₂ hn₃

end Step

end

end Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
