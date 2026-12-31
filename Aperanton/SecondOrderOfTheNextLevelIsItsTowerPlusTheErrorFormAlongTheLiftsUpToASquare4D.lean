/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
import Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
import Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
/-!
# The second order of the next level: its tower plus the error form along the lifts, up to a square

Namespace
`Aperanton.SecondOrderOfTheNextLevelIsItsTowerPlusTheErrorFormAlongTheLiftsUpToASquare4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`chainPotential` (root 2762), `chainModel`, `chainErr`, `NearMat`, `NearUnit`, `secondRate`,
`abs_second_chainPotential_sub_le` (root 2794): the joint potential of a chain, its model and
the error of its second derivative; `towerKernel`, `matForm`, `chainFloor`, `chainRow` (root
2786); `kerForm` (root 2782): the form of a real kernel at two real fields; `TreeLift`,
`chainOf`, `chainDir`, `chainModel_treeLift`, `treeRate`, `tailNum` (root 2805): the lift of a
coarse link in the tree gauge and the model along it; `TailDir`, `dirSize` (the module of the
kernels of a chain in the tree form); `TurnedBase`, `LinkLift`, `thirdNum`, `crudeSum` (the
module of the third derivative of a chain); `abs_second_sub_mean_le` (root 2759).

## What it proves

1. `sum_pair_three_le`, `sum_pair_norm_le`, `abs_matForm_pair_le`, `matForm_smul_smul`,
   `kerForm_single`: the form of a kernel under the power weight at two fields under the power
   weights of two places falls with the distance of the places.
2. `errNum`, `chainErr_le_pairPow`: THE ERROR OF THE KERNELS OF A CHAIN ALONG TWO DIRECTIONS
   UNDER THE POWER WEIGHTS OF TWO PLACES FALLS WITH THE DISTANCE OF THE PLACES.
3. `chainModel_treeLift_treeLift`: THE MODEL ALONG THE LIFTS OF TWO COARSE LINKS IS THE KERNEL
   OF THE EXACT TOWER OF THE COARSE LEVEL. `chainModel_free_treeLift`,
   `chainModel_near_lifts`: the model vanishes between a field of the finer links and a lift,
   so along two directions near the lifts THE DISTANCE TO THE LIFTS ENTERS AT THE SECOND
   ORDER.
4. `formErr`, `abs_second_near_lifts_le`: THE SECOND DERIVATIVE OF THE JOINT POTENTIAL ALONG TWO
   DIRECTIONS NEAR THE LIFTS OF TWO COARSE LINKS is `κ` times the kernel of the exact tower of the
   coarse level plus the form of the error `E` of the finest level along the lifts, up to `formErr`:
   the square of the distance `η`, its product with the size `ε` of `E`, and the small rates.
5. `secondRest`, `abs_second_paramFree_sub_le`: THE SECOND DERIVATIVE OF THE FREE ENERGY OF A
   CHAIN IS THE ONE OF ITS POTENTIAL AT THE POINT ALONG EXACT LIFTS, up to the fluctuations.

## The row

Root 2794 compares the second derivative of the joint potential with its model at the first order
in the distance of the directions, and root 2782 reads the form of a kernel along two lifts. Joined
here: the exact lifts are critical for the model, so the error of the form at the next level is the
form of the old error along the lifts plus a square.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`qa_const.cjs` beside the module's text in the working folder): at
`m = 3765` steps `matNum = 10 ^ 24729`, `errNum = 10 ^ 45378`. AGAINST THE QUANTITIES THEY ARE USED
WITH: `matNum` stands before `η ^ 2`, with `η` of the order of the error `ε` of the form, so the
square is a small part of `ε` once `ε` is chosen below its inverse; `errNum` stands before the rate
of the kernels at the point, which is of the order of the root of the sharpness.

## The controls

`η = 0`, `n = 0` and the rate zero: `formErr = 0`, the kernel of the tower plus the form of `E`.
`E = 0`: the exact tower goes over into the exact tower. One level, `m = 0`, is outside the
hypothesis `1 ≤ m` of the form at the finest field. `s = 0` and `e = 0`: `secondRest = 0`.

## The field it works towards

The member `form` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.82 and 24.83): the error of the form at the next level. With it the chart modulus of the
weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_pair_three_le`; `sum_pair_norm_le`; `abs_matForm_pair_le`; `matForm_smul_smul`;
`kerForm_single`; `matForm_sub_left`; `matForm_sub_right`; `chainErr_eq_sum`; `errNum`;
`errNum_nonneg`; `chainErr_le_pairPow`; `pairPow_chainCorner`; `sum_chainPow_mul_le`;
`tailDir_of_near`; `chainDir_treeLift`; `matNum`; `matNum_nonneg`;
`sum_abs_towerChainMat_chainPow_le`; `abs_chainModel_free_le`; `chainModel_treeLift_treeLift`;
`chainModel_free_treeLift`; `chainModel_near_lifts`; `abs_errForm_near_le`; `abs_sub_form_le`;
`formErr`; `abs_second_near_lifts_le`; `secondRest`; `abs_second_paramFree_sub_le`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every family of boxes whose sides double from
level to level; every sequence of sharpnesses in an interval of positive numbers times `κ`; every
smooth function of the finest level whose second derivative at the finest field of the point is `κ`
times the kernel of the exact tower plus `E`, up to a kernel under the power weight.
-/

set_option autoImplicit false

namespace Aperanton.SecondOrderOfTheNextLevelIsItsTowerPlusTheErrorFormAlongTheLiftsUpToASquare4D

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
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (chainConst)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers contDiff_rightDers)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn continuous_unitOn paramFree paramMean bddMeas_param)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
  (SmallWeight smallWeight_mono abs_potMean_sub_le_of_nearTo)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne atLink_mem)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs offDist nearTo_flat abs_second_sub_mean_le)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential contDiff_chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (kernelSize traceSize traceSize_nonneg)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D (kerForm)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (powExpConst powExpConst_pos liftAmp liftRate)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_pos pairPow_symm sum_pair_conv_le)
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
  (thirdNum crudeSum TurnedBase sharp_pos_of_base LinkLift nearLift_of_lift nearFlat_of_lifts)
open Aperanton.ThirdDerivativeOfALevelAtThreeCoarseLinksFromTheLocalBoundsOfTheLevelBelow4D
  (norm_last_sub_le)
open Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
  (chainModel_comm)

/-! ## Section 1. Kernels and fields under the power weights of two places -/

section Weights

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The power weight summed against the power weights of two places. -/
theorem sum_pair_three_le (p p' : Site4D N) :
    ∑ i : Link4D N, ∑ j : Link4D N,
        pairPow 20 i.1 j.1 * (pairPow 20 i.1 p * pairPow 20 j.1 p') ≤
      (2 ^ 20 * 256) ^ 2 * pairPow 20 p p' := by
  have h1 : ∀ i : Link4D N, ∑ j : Link4D N,
      pairPow 20 i.1 j.1 * (pairPow 20 i.1 p * pairPow 20 j.1 p') ≤
        2 ^ 20 * 256 * (pairPow 20 i.1 p * pairPow 20 i.1 p') := fun i ↦ by
    have k1 := mul_le_mul_of_nonneg_left (sum_pair_conv_le (s := 20) (by norm_num) i.1 p')
      (pairPow_pos 20 i.1 p).le
    refine le_trans (le_of_eq ?_) (k1.trans (le_of_eq ?_))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pairPow_symm 20 i.1 j.1]
      ring
    · ring
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_pair_conv_le (s := 20) (by norm_num) p p')
    (by norm_num)).trans (le_of_eq ?_)
  ring

/-- **A kernel under the power weight at two fields under the power weights of two places.** -/
theorem sum_pair_norm_le {d : ℕ} {c X Y : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {x y : Link4D N → Matrix (Fin d) (Fin d) ℂ} {p p' : Site4D N}
    (hx : ∀ i, ‖x i‖ ≤ X * pairPow 20 i.1 p) (hy : ∀ j, ‖y j‖ ≤ Y * pairPow 20 j.1 p') :
    ∑ i : Link4D N, ∑ j : Link4D N, c * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) ≤
      c * (X * Y) * (2 ^ 20 * 256) ^ 2 * pairPow 20 p p' := by
  have h1 : ∀ i j : Link4D N, c * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) ≤
      c * (X * Y) * (pairPow 20 i.1 j.1 * (pairPow 20 i.1 p * pairPow 20 j.1 p')) :=
    fun i j ↦ by
      have k1 := mul_le_mul (hx i) (hy j) (norm_nonneg _) ((norm_nonneg _).trans (hx i))
      have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hc (pairPow_pos 20 i.1 j.1).le)
      exact k2.trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h1 i j).trans ?_
  have e : ∑ i : Link4D N, ∑ j : Link4D N,
      c * (X * Y) * (pairPow 20 i.1 j.1 * (pairPow 20 i.1 p * pairPow 20 j.1 p')) =
      c * (X * Y) * ∑ i : Link4D N, ∑ j : Link4D N,
        pairPow 20 i.1 j.1 * (pairPow 20 i.1 p * pairPow 20 j.1 p') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [e]
  refine (mul_le_mul_of_nonneg_left (sum_pair_three_le p p')
    (mul_nonneg hc (mul_nonneg hX hY))).trans (le_of_eq ?_)
  ring

/-- The form of a real matrix under the power weight at two such fields. -/
theorem abs_matForm_pair_le {d : ℕ} {E : Link4D N → Link4D N → ℝ} {c X Y : ℝ} (hc : 0 ≤ c)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hE : ∀ i j, |E i j| ≤ c * pairPow 20 i.1 j.1)
    {x y : Link4D N → Matrix (Fin d) (Fin d) ℂ} {p p' : Site4D N}
    (hx : ∀ i, ‖x i‖ ≤ X * pairPow 20 i.1 p) (hy : ∀ j, ‖y j‖ ≤ Y * pairPow 20 j.1 p') :
    |matForm (frobBil d) E x y| ≤ c * (X * Y) * (2 ^ 20 * 256) ^ 2 * pairPow 20 p p' := by
  refine (abs_matForm_frob_le E x y).trans (le_trans ?_ (sum_pair_norm_le hc hX hY hx hy))
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm]
  exact mul_le_mul_of_nonneg_right (hE i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The form of a real matrix along two real fields, each times one vector. -/
theorem matForm_smul_smul {d : ℕ} (E : Link4D N → Link4D N → ℝ) (X Y : Link4D N → ℝ)
    (a b : Matrix (Fin d) (Fin d) ℂ) :
    matForm (frobBil d) E (fun e ↦ X e • a) (fun e ↦ Y e • b) =
      kerForm E X Y * frobInner a b := by
  rw [matForm_smul_vec]
  unfold kerForm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobBil_apply, frobInner_smul_left]
  ring

/-- The form of a real matrix at the unit fields of two links is its entry. -/
theorem kerForm_single (q : Link4D N → Link4D N → ℝ) (e₁ e₂ : Link4D N) :
    kerForm q (Pi.single e₁ (1 : ℝ)) (Pi.single e₂ (1 : ℝ)) = q e₁ e₂ := by
  unfold kerForm
  have h1 : ∀ e, e ≠ e₁ → ∑ e' : Link4D N, q e e' * (Pi.single e₁ (1 : ℝ) : Link4D N → ℝ) e *
      (Pi.single e₂ (1 : ℝ) : Link4D N → ℝ) e' = 0 := fun e he ↦
    Finset.sum_eq_zero fun e' _ ↦ by rw [Pi.single_eq_of_ne he, mul_zero, zero_mul]
  have h2 : ∀ e', e' ≠ e₂ → q e₁ e' * (Pi.single e₁ (1 : ℝ) : Link4D N → ℝ) e₁ *
      (Pi.single e₂ (1 : ℝ) : Link4D N → ℝ) e' = 0 := fun e' he ↦ by
    rw [Pi.single_eq_of_ne he, mul_zero]
  rw [Fintype.sum_eq_single e₁ h1, Fintype.sum_eq_single e₂ h2, Pi.single_eq_same,
    Pi.single_eq_same, mul_one, mul_one]

/-- The form of a real matrix at the difference of two fields, in the first place. -/
theorem matForm_sub_left {d : ℕ} (E : Link4D N → Link4D N → ℝ)
    (x x' y : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    matForm (frobBil d) E (fun e ↦ x e - x' e) y =
      matForm (frobBil d) E x y - matForm (frobBil d) E x' y := by
  unfold matForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobBil_apply, frobBil_apply, frobBil_apply, frobInner_sub_left]
  ring

/-- The form of a real matrix at the difference of two fields, in the second place. -/
theorem matForm_sub_right {d : ℕ} (E : Link4D N → Link4D N → ℝ)
    (x y y' : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    matForm (frobBil d) E x (fun e ↦ y e - y' e) =
      matForm (frobBil d) E x y - matForm (frobBil d) E x y' := by
  unfold matForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobBil_apply, frobBil_apply, frobBil_apply, frobInner_sub_right]
  ring

end Weights

/-! ## Section 2. The kernels of the steps along two directions under the weights of two places -/

section Steps

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M]

/-- The sum of the products of the sizes of two directions, as one sum over the steps. -/
theorem chainErr_eq_sum (R : ℕ → ℝ) (k : ℕ) :
    ∀ (m : ℕ) (z w : (Link4D (N k) → M) × (ChainIdx N k m → M)), chainErr N R k m z w =
      ∑ p, rateOfStep N R k m p * (dirSize N k m z p * dirSize N k m w p) := by
  intro m
  induction m with
  | zero => exact fun z w ↦ (Finset.sum_eq_zero fun p _ ↦ Empty.elim p).symm
  | succ m ih =>
    intro z w
    refine Eq.trans ?_ (sum_stepLink_succ N k m _).symm
    change chainErr N R k m (initCLM N k m z) (initCLM N k m w) +
      R (k + m) * ∑ ℓ : Link4D (N (k + m)),
        kernelSize ℓ (stepCLM N k m z) * kernelSize ℓ (stepCLM N k m w) = _
    rw [ih, Finset.mul_sum]
    rfl

/-- The number of the products of two sizes under the power weights of two places. -/
def errNum (m : ℕ) : ℝ := (1921 * (4 * 2 ^ m : ℝ) ^ 20) ^ 2 * (m * (2 ^ 20 * 256))

theorem errNum_nonneg (m : ℕ) : 0 ≤ errNum m := by
  unfold errNum
  positivity

/-- **THE ERROR OF THE KERNELS OF A CHAIN ALONG TWO DIRECTIONS UNDER THE POWER WEIGHTS OF TWO PLACES
    FALLS WITH THE DISTANCE OF THE PLACES**, with a number of the number of the steps alone. -/
theorem chainErr_le_pairPow (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {R : ℕ → ℝ} {Rmax : ℝ}
    (hR : ∀ j, R j ≤ Rmax) (hR0 : 0 ≤ Rmax) (k m : ℕ)
    {z₁ z₂ : (Link4D (N k) → M) × (ChainIdx N k m → M)} {p₁ p₂ : Site4D (N (k + m))}
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (h₁ : TailDir N k m B₁ p₁ z₁)
    (h₂ : TailDir N k m B₂ p₂ z₂) :
    chainErr N R k m z₁ z₂ ≤ Rmax * (errNum m * (B₁ * B₂)) * pairPow 20 p₁ p₂ := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (4 * 2 ^ m) ^ 20 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    have h : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    exact one_le_pow₀ (by linarith)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hnear : ∀ p x y : Site4D (N (k + m)), siteInfDist x y + 1 ≤ 4 * 2 ^ m →
      pairPow 20 x p ≤ K * pairPow 20 y p := fun p x y h ↦ by
    have h1 := pairPow_le_of_near 20 p x y h
    rw [hKdef]
    exact_mod_cast h1
  have s₁ : ∀ p, dirSize N k m z₁ p ≤ 1921 * (K * (B₁ * pairPow 20 (stepCorner N k m p) p₁)) :=
    dirSize_le_weight N hN k hK1 hB₁ m (w := fun x ↦ pairPow 20 x p₁)
      (fun x ↦ (pairPow_pos 20 x p₁).le) (hnear p₁) z₁ h₁.coarse h₁.fine
  have s₂ : ∀ p, dirSize N k m z₂ p ≤ 1921 * (K * (B₂ * pairPow 20 (stepCorner N k m p) p₂)) :=
    dirSize_le_weight N hN k hK1 hB₂ m (w := fun x ↦ pairPow 20 x p₂)
      (fun x ↦ (pairPow_pos 20 x p₂).le) (hnear p₂) z₂ h₂.coarse h₂.fine
  have c0 : 0 ≤ Rmax * ((1921 * K) ^ 2 * (B₁ * B₂)) := by positivity
  rw [chainErr_eq_sum]
  have key : ∀ p, rateOfStep N R k m p * (dirSize N k m z₁ p * dirSize N k m z₂ p) ≤
      Rmax * ((1921 * K) ^ 2 * (B₁ * B₂)) *
        (pairPow 20 (stepCorner N k m p) p₁ * pairPow 20 (stepCorner N k m p) p₂) := by
    intro p
    have n₁ := dirSize_nonneg N k m z₁ p
    have n₂ := dirSize_nonneg N k m z₂ p
    have q₁ := (pairPow_pos 20 (stepCorner N k m p) p₁).le
    have g₁ : 0 ≤ 1921 * (K * (B₁ * pairPow 20 (stepCorner N k m p) p₁)) := by positivity
    have a1 := mul_le_mul (s₁ p) (s₂ p) n₂ g₁
    have a3 := mul_le_mul (rateOfStep_le N hR k m p) a1 (mul_nonneg n₁ n₂) hR0
    exact a3.trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun p _ ↦ key p).trans ?_
  rw [← Finset.mul_sum]
  have hs := (sum_stepCorner_le N hN k m (f := fun x ↦ pairPow 20 x p₁ * pairPow 20 x p₂)
    fun x ↦ (mul_pos (pairPow_pos 20 x p₁) (pairPow_pos 20 x p₂)).le).trans
      (mul_le_mul_of_nonneg_left (sum_pair_conv_le (s := 20) (by norm_num) p₁ p₂)
        (Nat.cast_nonneg m))
  refine (mul_le_mul_of_nonneg_left hs c0).trans (le_of_eq ?_)
  unfold errNum
  rw [← hKdef]
  ring

omit [∀ k μ, NeZero (N k μ)] in
theorem pairPow_chainCorner (k m : ℕ) (p : Site4D (N (k + m)))
    (i : ChainIdx N k m) : pairPow 20 (chainCorner N k m i) p = chainPow N k m p i := by
  unfold pairPow chainPow
  rw [siteInfDist_symm]

/-- The product of the power weights of two places over the links of a chain. -/
theorem sum_chainPow_mul_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (p₁ p₂ : Site4D (N (k + m))) :
    ∑ i, chainPow N k m p₁ i * chainPow N k m p₂ i ≤
      m * (2 ^ 20 * 256 * pairPow 20 p₁ p₂) := by
  have h1 := (sum_chainCorner_le N hN k m (f := fun x ↦ pairPow 20 x p₁ * pairPow 20 x p₂)
    fun x ↦ (mul_pos (pairPow_pos 20 x p₁) (pairPow_pos 20 x p₂)).le).trans
      (mul_le_mul_of_nonneg_left (sum_pair_conv_le (s := 20) (by norm_num) p₁ p₂)
        (Nat.cast_nonneg m))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h1
  rw [← pairPow_chainCorner, ← pairPow_chainCorner]

omit [StarRing M] in
/-- The norm of a direction near a multiple of a real field of the levels, under the power weight of
    its corner. -/
theorem tailDir_of_near {k m : ℕ} {ℓ₀ : Link4D (N k)} {w : ∀ i : ℕ, Link4D (N (k + i)) → ℝ}
    {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hsize : ∀ i, |chainOf N k w m i| ≤ T * chainPow N k m (topCorner N k m ℓ₀.1) i) {b : M}
    (hn : ‖b‖ ≤ 1) {Y : ChainIdx N k m → M}
    (hnear : ∀ j, ‖Y j - chainOf N k w m j • b‖ ≤
      η * chainPow N k m (topCorner N k m ℓ₀.1) j) :
    TailDir N k m (1 + T + η) (topCorner N k m ℓ₀.1) (atLink ℓ₀ b, Y) := by
  have hB : 0 ≤ 1 + T + η := by linarith
  refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
  · have hp := (pairPow_pos 20 (topCorner N k m ℓ.1) (topCorner N k m ℓ₀.1)).le
    change ‖atLink ℓ₀ b ℓ‖ ≤ _
    by_cases he : ℓ = ℓ₀
    · have e1 : pairPow 20 (topCorner N k m ℓ.1) (topCorner N k m ℓ₀.1) = 1 := by
        rw [he]
        unfold pairPow
        rw [siteInfDist_self, Nat.cast_zero, add_zero, one_pow, inv_one]
      rw [e1, he, atLink_same, mul_one]
      linarith
    · rw [atLink_ne he, norm_zero]
      exact mul_nonneg hB hp
  · have hp := (chainPow_pos N k m (topCorner N k m ℓ₀.1) i).le
    have k1 : ‖chainOf N k w m i • b‖ ≤ T * chainPow N k m (topCorner N k m ℓ₀.1) i := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans (hsize i)
    change ‖Y i‖ ≤ _
    rw [pairPow_chainCorner]
    have k2 := norm_add_le (chainOf N k w m i • b) (Y i - chainOf N k w m i • b)
    rw [add_sub_cancel] at k2
    have k3 := hnear i
    have k4 : (1 + T + η) * chainPow N k m (topCorner N k m ℓ₀.1) i =
        chainPow N k m (topCorner N k m ℓ₀.1) i + T * chainPow N k m (topCorner N k m ℓ₀.1) i +
          η * chainPow N k m (topCorner N k m ℓ₀.1) i := by ring
    rw [k4]
    linarith

omit [StarRing M] in
/-- The direction of a chain made of the lift of a coarse link in the tree gauge. -/
theorem chainDir_treeLift {k J : ℕ} {bSeq : ℕ → ℝ} {Amp S₀ γ : ℝ} {ℓ₀ : Link4D (N k)}
    {h v : ∀ i : ℕ, Link4D (N (k + i)) → ℝ} {χ : ∀ i : ℕ, Site4D (N (k + i)) → ℝ}
    {c : ∀ i : ℕ, Site4D (N (k + i))}
    (t : TreeLift (fun i ↦ N (k + i)) J bSeq Amp S₀ γ ℓ₀ h v χ c) (a : M) (m : ℕ) :
    chainDir N k (fun i ↦ v i + latticeGrad4D (χ i)) a m =
      (atLink ℓ₀ a, fun i ↦ chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i • a) := by
  refine Prod.ext (funext fun ℓ ↦ ?_) rfl
  have k1 : (v 0 + latticeGrad4D (χ 0)) ℓ = (Pi.single ℓ₀ (1 : ℝ) : Link4D (N k) → ℝ) ℓ :=
    congrFun t.start ℓ
  change (v 0 + latticeGrad4D (χ 0)) ℓ • a = atLink ℓ₀ a ℓ
  rw [k1]
  unfold atLink
  by_cases hℓ : ℓ = ℓ₀
  · rw [hℓ, Pi.single_eq_same, Pi.single_eq_same, one_smul]
  · rw [Pi.single_eq_of_ne hℓ, Pi.single_eq_of_ne hℓ, zero_smul]

end Steps

/-! ## Section 3. The model of a chain above the exact tower along two directions near lifts -/

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax κ : ℝ} {bSeq : ℕ → ℝ} {r k m : ℕ}

/-- The number of the model between two fields of the links under the power weights of two
    places. -/
def matNum (amin amax : ℝ) (m : ℕ) : ℝ :=
  powExpConst 20 (treeRate amin amax m) * chainRow amin amax m * (m * (2 ^ 20 * 256))

theorem matNum_nonneg (h0 : 0 < amin) (h01 : amin ≤ amax) (m : ℕ) : 0 ≤ matNum amin amax m := by
  have h1 := (powExpConst_pos 20 (treeRate_pos h0 h01 m)).le
  have h2 := (chainRow_pos h0 h01 m).le
  unfold matNum
  positivity

/-- The rows of the matrix of the model against the power weight of a place. -/
theorem sum_abs_towerChainMat_chainPow_le (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) (p : Site4D (scaleBox4D (k + m) Nc))
    (i : ChainIdx (fun j ↦ scaleBox4D j Nc) k m) :
    ∑ j, |towerChainMat Nc bSeq r k m i j| * chainPow (fun j ↦ scaleBox4D j Nc) k m p j ≤
      powExpConst 20 (treeRate amin amax m) * chainRow amin amax m *
        chainPow (fun j ↦ scaleBox4D j Nc) k m p i := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hα := treeRate_pos h0 h01 m
  have hP := (powExpConst_pos 20 hα).le
  have hi := chainPow_pos (fun j ↦ scaleBox4D j Nc) k m p i
  have k1 := sum_abs_towerChainMat_exp_le (Nc := Nc) h0 hb r k m hα.le (le_refl _) i
  have k2 : ∀ j, |towerChainMat Nc bSeq r k m i j| *
      chainPow (fun j ↦ scaleBox4D j Nc) k m p j ≤
      powExpConst 20 (treeRate amin amax m) * chainPow (fun j ↦ scaleBox4D j Nc) k m p i *
        (|towerChainMat Nc bSeq r k m i j| *
          Real.exp (treeRate amin amax m * chainDist (fun j ↦ scaleBox4D j Nc) k m i j)) :=
    fun j ↦ by
      have e1 := (div_le_iff₀ hi).mp
        (chainPow_div_le (fun j ↦ scaleBox4D j Nc) k m p hα i j)
      exact (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun j _ ↦ k2 j).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left k1 (mul_nonneg hP hi.le)).trans (le_of_eq (by ring))

/-- **The model between two fields of the links of the chain under the power weights of two
    places.** -/
theorem abs_chainModel_free_le (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hκ : 0 ≤ κ) {η : ℝ} {x y : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜}
    {p₁ p₂ : Site4D (scaleBox4D (k + m) Nc)}
    (hx : ∀ i, ‖x i‖ ≤ η * chainPow (fun j ↦ scaleBox4D j Nc) k m p₁ i)
    (hy : ∀ i, ‖y i‖ ≤ η * chainPow (fun j ↦ scaleBox4D j Nc) k m p₂ i) :
    |chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
        ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x) (0, y)| ≤
      κ * (matNum amin amax m * η ^ 2) * pairPow 20 p₁ p₂ := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hP := (powExpConst_pos 20 (treeRate_pos h0 h01 m)).le
  have hr0 := (chainRow_pos h0 h01 m).le
  rw [chainModel_zero_left]
  refine (abs_matForm_frob_le _ x y).trans ?_
  have k1 : ∀ i j, |κ * (chainMat (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
        (fun j ↦ bSeq (r - 1 - j)) k m i j + lowMat (fun j ↦ scaleBox4D j Nc) k m
          (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) i j)| *
        (frobNorm (x i) * frobNorm (y j)) ≤
      κ * η ^ 2 * chainPow (fun j ↦ scaleBox4D j Nc) k m p₁ i *
        (|towerChainMat Nc bSeq r k m i j| *
          chainPow (fun j ↦ scaleBox4D j Nc) k m p₂ j) := fun i j ↦ by
    have a1 := hx i
    have a2 := hy j
    rw [ringNorm_eq_frobNorm] at a1 a2
    have a3 := mul_le_mul a1 a2 (frobNorm_nonneg _) ((frobNorm_nonneg _).trans a1)
    have a4 : 0 ≤ κ * |towerChainMat Nc bSeq r k m i j| := mul_nonneg hκ (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg hκ]
    exact (mul_le_mul_of_nonneg_left a3 a4).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ k1 i j).trans ?_
  have k2 : ∀ i, ∑ j, κ * η ^ 2 * chainPow (fun j ↦ scaleBox4D j Nc) k m p₁ i *
      (|towerChainMat Nc bSeq r k m i j| * chainPow (fun j ↦ scaleBox4D j Nc) k m p₂ j) ≤
      κ * η ^ 2 * (powExpConst 20 (treeRate amin amax m) * chainRow amin amax m) *
        (chainPow (fun j ↦ scaleBox4D j Nc) k m p₁ i *
          chainPow (fun j ↦ scaleBox4D j Nc) k m p₂ i) := fun i ↦ by
    have c1 := (chainPow_pos (fun j ↦ scaleBox4D j Nc) k m p₁ i).le
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_abs_towerChainMat_chainPow_le h0 hb p₂ i)
      (by positivity)).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun i _ ↦ k2 i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_chainPow_mul_le (fun j ↦ scaleBox4D j Nc)
    (fun _ _ ↦ rfl) k m p₁ p₂) (by positivity)).trans (le_of_eq ?_)
  unfold matNum
  ring

variable {Amp S₀ γ : ℝ} {ℓ₁ ℓ₂ : Link4D (scaleBox4D k Nc)}
  {h₁ v₁ h₂ v₂ : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ}
  {χ₁ χ₂ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ}
  {c₁ c₂ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)}

/-- **THE MODEL ALONG THE LIFTS OF TWO COARSE LINKS IS THE KERNEL OF THE EXACT TOWER OF THE COARSE
    LEVEL.** -/
theorem chainModel_treeLift_treeLift
    (t₁ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₁ h₁ v₁ χ₁ c₁)
    (t₂ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₂ h₂ v₂ χ₂ c₂)
    (hkm : k + m ≤ r) (hb0 : ∀ j, bSeq j ≠ 0) (a₁ a₂ : 𝓜) :
    chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
        (chainDir (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) a₂ m)
        (chainDir (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) a₁ m) =
      κ * (towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ * frobInner a₂ a₁) := by
  have hJ : r - k - m = r - (k + m) := by omega
  have hmod := chainModel_treeLift L (fun j ↦ scaleBox4D j Nc) t₁ (m := m) (by omega)
    (b := fun j ↦ bSeq (r - 1 - j)) (fun j ↦ hb0 _) (fun i hi ↦ congrArg bSeq (by omega)) κ a₁
    (chainDir (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) a₂ m)
  rw [hJ] at hmod
  refine hmod.trans (congrArg (κ * ·) ?_)
  have h1 : ∀ ℓ : Link4D (scaleBox4D k Nc),
      h₁ 0 ℓ * frobInner ((chainDir (fun j ↦ scaleBox4D j Nc) k
        (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) a₂ m).1 ℓ) a₁ =
      frobInner a₂ a₁ *
        (h₁ 0 ℓ * (Pi.single ℓ₂ (1 : ℝ) : Link4D (scaleBox4D k Nc) → ℝ) ℓ) := fun ℓ ↦ by
    have e1 : (v₂ 0 + latticeGrad4D (χ₂ 0)) ℓ =
        (Pi.single ℓ₂ (1 : ℝ) : Link4D (scaleBox4D k Nc) → ℝ) ℓ := congrFun t₂.start ℓ
    change h₁ 0 ℓ * frobInner ((v₂ 0 + latticeGrad4D (χ₂ 0)) ℓ • a₂) a₁ = _
    rw [e1, frobInner_smul_left]
    ring
  have h2 := t₁.form 0 (Nat.zero_le _) (Pi.single ℓ₂ (1 : ℝ))
  rw [t₁.start] at h2
  have h3 : ∑ ℓ : Link4D (scaleBox4D k Nc),
      h₁ 0 ℓ * (Pi.single ℓ₂ (1 : ℝ) : Link4D (scaleBox4D k Nc) → ℝ) ℓ =
        towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ := h2.symm.trans (kerForm_single _ _ _)
  rw [Finset.sum_congr rfl fun ℓ _ ↦ h1 ℓ, ← Finset.mul_sum, h3]
  exact mul_comm _ _

/-- The model vanishes between a field of the links of the chain and a lift. -/
theorem chainModel_free_treeLift
    (t₁ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₁ h₁ v₁ χ₁ c₁)
    (hkm : k + m ≤ r) (hb0 : ∀ j, bSeq j ≠ 0) (a₁ : 𝓜)
    (x : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜) :
    chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
        ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x)
        (chainDir (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) a₁ m) = 0 := by
  have hJ : r - k - m = r - (k + m) := by omega
  have hmod := chainModel_treeLift L (fun j ↦ scaleBox4D j Nc) t₁ (m := m) (by omega)
    (b := fun j ↦ bSeq (r - 1 - j)) (fun j ↦ hb0 _) (fun i hi ↦ congrArg bSeq (by omega)) κ a₁
    ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x)
  rw [hJ] at hmod
  have h0 : ∀ ℓ : Link4D (scaleBox4D k Nc), h₁ 0 ℓ *
      frobInner (((0 : Link4D (scaleBox4D k Nc) → 𝓜), x).1 ℓ) a₁ = 0 := fun ℓ ↦ by
    change h₁ 0 ℓ * frobInner (0 : 𝓜) a₁ = 0
    rw [frobInner_zero_left, mul_zero]
  exact hmod.trans ((congrArg (κ * ·) (Finset.sum_eq_zero fun ℓ _ ↦ h0 ℓ)).trans (mul_zero κ))

/-- **THE MODEL ALONG TWO DIRECTIONS WITH THE COARSE PARTS OF TWO LIFTS IS ITS VALUE AT THE LIFTS
    PLUS ITS VALUE AT THE DIFFERENCES**: the mixed terms vanish, so the distance to the lifts enters
    at the second order. -/
theorem chainModel_near_lifts (hb0 : ∀ j, 0 < bSeq j)
    (t₁ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₁ h₁ v₁ χ₁ c₁)
    (t₂ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₂ h₂ v₂ χ₂ c₂)
    (hkm : k + m ≤ r) (a₁ a₂ : 𝓜) (Y₁ Y₂ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜) :
    chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) (atLink ℓ₂ a₂, Y₂)
        (atLink ℓ₁ a₁, Y₁) =
      κ * (towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ * frobInner a₂ a₁) +
        chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
          (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
          ((0 : Link4D (scaleBox4D k Nc) → 𝓜), fun j ↦ Y₂ j - chainOf (fun j ↦ scaleBox4D j Nc) k
            (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) m j • a₂)
          (0, fun j ↦ Y₁ j - chainOf (fun j ↦ scaleBox4D j Nc) k
            (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) m j • a₁) := by
  have hne : ∀ j, bSeq j ≠ 0 := fun j ↦ (hb0 j).ne'
  have d₁ := chainDir_treeLift (fun j ↦ scaleBox4D j Nc) t₁ a₁ m
  have d₂ := chainDir_treeLift (fun j ↦ scaleBox4D j Nc) t₂ a₂ m
  have m0 := chainModel_treeLift_treeLift L (κ := κ) t₁ t₂ hkm hne a₁ a₂
  have m1 := chainModel_free_treeLift L (κ := κ) t₁ hkm hne a₁ fun j ↦
    Y₂ j - chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) m j • a₂
  have m2 := chainModel_free_treeLift L (κ := κ) t₂ hkm hne a₂ fun j ↦
    Y₁ j - chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) m j • a₁
  rw [chainModel_comm L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
    (towerKernel_symm hb0 _ _)] at m2
  obtain ⟨Mo, hMo⟩ : ∃ Mo, Mo = chainModel L (fun j ↦ scaleBox4D j Nc) κ
    (fun j ↦ bSeq (r - 1 - j)) k m (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) :=
      ⟨_, rfl⟩
  rw [d₁, d₂] at m0
  rw [d₁] at m1
  rw [d₂] at m2
  rw [← hMo] at m0 m1 m2 ⊢
  have s : ∀ (ℓ : Link4D (scaleBox4D k Nc)) (a : 𝓜)
      (W Y : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜),
      ((atLink ℓ a, Y) : (Link4D (scaleBox4D k Nc) → 𝓜) ×
        (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜)) =
        (atLink ℓ a, W) + (0, fun j ↦ Y j - W j) := fun ℓ a W Y ↦
    Prod.ext (add_zero (atLink ℓ a)).symm (funext fun j ↦ (add_sub_cancel (W j) (Y j)).symm)
  have bil : ∀ A B C D, Mo (A + B) (C + D) = Mo A C + Mo B C + (Mo A D + Mo B D) :=
    fun A B C D ↦ by
      rw [(Mo (A + B)).map_add, Mo.map_add, LinearMap.add_apply, LinearMap.add_apply]
  rw [s ℓ₂ a₂ (fun j ↦ chainOf (fun j ↦ scaleBox4D j Nc) k
      (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) m j • a₂) Y₂,
    s ℓ₁ a₁ (fun j ↦ chainOf (fun j ↦ scaleBox4D j Nc) k
      (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) m j • a₁) Y₁, bil, m0, m1, m2]
  ring

end Model

/-! ## Section 4. The second derivative of the potential along two directions near lifts -/

section Potential

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **The form of the error of the finest level along two directions near lifts**: its value at the
    finest fields of the lifts, up to the first order in the distance to them. -/
theorem abs_errForm_near_le {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {k m : ℕ} (hm1 : 1 ≤ m)
    {E : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} {ε T η : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hη : 0 ≤ η) (hE : ∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1) {ℓ₁ ℓ₂ : Link4D (N k)}
    {w₁ w₂ : ∀ i : ℕ, Link4D (N (k + i)) → ℝ}
    (s₁ : ∀ i, |chainOf N k w₁ m i| ≤ T * chainPow N k m (topCorner N k m ℓ₁.1) i) {a₁ a₂ : 𝓜}
    (s₂ : ∀ i, |chainOf N k w₂ m i| ≤ T * chainPow N k m (topCorner N k m ℓ₂.1) i)
    (hn₁ : ‖a₁‖ ≤ 1) (hn₂ : ‖a₂‖ ≤ 1) {Y₁ Y₂ : ChainIdx N k m → 𝓜}
    (d₁ : ∀ j, ‖Y₁ j - chainOf N k w₁ m j • a₁‖ ≤ η * chainPow N k m (topCorner N k m ℓ₁.1) j)
    (d₂ : ∀ j, ‖Y₂ j - chainOf N k w₂ m j • a₂‖ ≤
      η * chainPow N k m (topCorner N k m ℓ₂.1) j) :
    |matForm (frobBil L.repDim) E (lastCLM N k m (atLink ℓ₂ a₂, Y₂))
          (lastCLM N k m (atLink ℓ₁ a₁, Y₁)) -
        kerForm E (w₂ m) (w₁ m) * frobInner a₂ a₁| ≤
      2 * (ε * (η * (1 + T + η))) * (2 ^ 20 * 256) ^ 2 *
        pairPow 20 (topCorner N k m ℓ₂.1) (topCorner N k m ℓ₁.1) := by
  have hB : 0 ≤ 1 + T + η := by linarith
  have q₂ := tailDir_last N (tailDir_of_near N hT hη s₂ hn₂ d₂)
  have q₁ : ∀ e : Link4D (N (k + m)), ‖w₁ m e • a₁‖ ≤
      (1 + T + η) * pairPow 20 e.1 (topCorner N k m ℓ₁.1) := fun e ↦ by
    have z0 : ∀ j, ‖chainOf N k w₁ m j • a₁ - chainOf N k w₁ m j • a₁‖ ≤
        0 * chainPow N k m (topCorner N k m ℓ₁.1) j := fun j ↦ by
      rw [sub_self, norm_zero, zero_mul]
    have k1 := tailDir_last N (tailDir_of_near N hT le_rfl s₁ hn₁
      (Y := fun j ↦ chainOf N k w₁ m j • a₁) z0) e
    have k2 : lastCLM N k m (atLink ℓ₁ a₁, fun j ↦ chainOf N k w₁ m j • a₁) e = w₁ m e • a₁ := by
      cases m with
      | zero => exact absurd hm1 (by norm_num)
      | succ m => rfl
    rw [k2] at k1
    refine k1.trans (mul_le_mul_of_nonneg_right (by linarith) (pairPow_pos 20 _ _).le)
  have g₁ := norm_last_sub_le (X := atLink ℓ₁ a₁) w₁ hm1 d₁
  have g₂ := norm_last_sub_le (X := atLink ℓ₂ a₂) w₂ hm1 d₂
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = lastCLM N k m (atLink ℓ₁ a₁, Y₁) := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = lastCLM N k m (atLink ℓ₂ a₂, Y₂) := ⟨_, rfl⟩
  rw [← hx₂] at q₂ g₂
  rw [← hx₁] at g₁
  rw [← hx₁, ← hx₂, ← matForm_smul_smul]
  have e1 : matForm (frobBil L.repDim) E x₂ x₁ -
      matForm (frobBil L.repDim) E (fun e ↦ w₂ m e • a₂) (fun e ↦ w₁ m e • a₁) =
      matForm (frobBil L.repDim) E (fun e ↦ x₂ e - w₂ m e • a₂) (fun e ↦ w₁ m e • a₁) +
        matForm (frobBil L.repDim) E x₂ fun e ↦ x₁ e - w₁ m e • a₁ := by
    rw [matForm_sub_left E x₂ (fun e ↦ w₂ m e • a₂) fun e ↦ w₁ m e • a₁,
      matForm_sub_right E x₂ x₁ fun e ↦ w₁ m e • a₁]
    ring
  rw [e1]
  have b1 := abs_matForm_pair_le hε hη hB hE g₂ q₁
  have b2 := abs_matForm_pair_le hε hB hη hE q₂ g₁
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax κ : ℝ} {bSeq : ℕ → ℝ} {r k m : ℕ}

/-- The sum of the errors of the kernels, of the finest level and of the model. -/
theorem abs_sub_form_le {D cB mT mE K tk kE fr cM x₁ x₂ x₄ x₅ y₁ y₂ : ℝ} (hK : 0 ≤ K)
    (h1 : |D - (cB + K * (mT + mE))| ≤ x₁ + x₂) (h5 : cB + K * mT = K * (tk * fr) + cM)
    (h4 : |mE - kE * fr| ≤ x₄) (h6 : |cM| ≤ x₅) (h2 : x₁ ≤ y₁) (h3 : x₂ ≤ y₂) :
    |D - K * ((tk + kE) * fr)| ≤ x₅ + K * x₄ + (y₁ + y₂) := by
  have e : D - K * ((tk + kE) * fr) =
      D - (cB + K * (mT + mE)) + cM + K * (mE - kE * fr) := by
    linear_combination h5
  have k4 : |K * (mE - kE * fr)| ≤ K * x₄ := by
    rw [abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left h4 hK
  have k1 := abs_add_le (D - (cB + K * (mT + mE)) + cM) (K * (mE - kE * fr))
  have k2 := abs_add_le (D - (cB + K * (mT + mE))) cM
  rw [e]
  linarith

/-- The number of the error of the second order at the next level: the square of the distance `η`
    of the lifts to the lifts of the exact tower against the model, its product with the size `ε`
    of the error form, the rate `Rm` of the kernels and the number `n` of the change of the finest
    second derivative. -/
def formErr (amin amax κ Rm n ε η B : ℝ) (m : ℕ) : ℝ :=
  κ * (matNum amin amax m * η ^ 2 + 2 * (ε * (η * B)) * (2 ^ 20 * 256) ^ 2) +
    (Rm * (errNum m * (B * B)) + n * (B * B) * (2 ^ 20 * 256) ^ 2)

/-- **THE SECOND DERIVATIVE OF THE POTENTIAL OF A CHAIN ALONG TWO DIRECTIONS NEAR THE LIFTS OF TWO
    COARSE LINKS IS THE KERNEL OF THE TOWER OF THE COARSE LEVEL PLUS THE ERROR FORM ALONG THE
    LIFTS**, up to `formErr` times the power weight of the two corners: the distance to the lifts
    enters at the second order. -/
theorem abs_second_near_lifts_le {C b₁ a₀ ϑ : ℝ} (hK : KernelBounds L C b₁ a₀) (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) (hkm : k + m ≤ r) (hm1 : 1 ≤ m) (hκ : 0 < κ)
    (ha : ∀ j, a₀ ≤ κ * bSeq (r - 1 - j)) (hϑ0 : 0 ≤ ϑ) (hϑ : 1920 * ϑ ≤ b₁)
    {S : Finset (ChainIdx (fun j ↦ scaleBox4D j Nc) k m)}
    {F : (Link4D (scaleBox4D (k + m) Nc) → 𝓜) → ℝ} (hF : ContDiff ℝ ∞ F)
    {V : Link4D (scaleBox4D k Nc) → carrierRange L}
    {U : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L}
    (hU : NearUnit L (fun j ↦ scaleBox4D j Nc) ϑ V (heldField L S U))
    {E : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ} {ε n Rm : ℝ}
    (hfine : NearMat L F (carrierMatField L
      (lastGroup L (fun j ↦ scaleBox4D j Nc) k m V (heldField L S U))) κ
      (fun i j ↦ towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc) i j + E i j)
      fun i j ↦ n * pairPow 20 i.1 j.1) (hε : 0 ≤ ε) (hn : 0 ≤ n)
    (hE : ∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1)
    (hR : ∀ j, secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rm) (hRm : 0 ≤ Rm)
    {Amp S₀ γ T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) {ℓ₁ ℓ₂ : Link4D (scaleBox4D k Nc)}
    {h₁ v₁ h₂ v₂ : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ}
    {χ₁ χ₂ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ}
    {c₁ c₂ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)}
    (t₁ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₁ h₁ v₁ χ₁ c₁)
    (t₂ : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq Amp S₀ γ ℓ₂ h₂ v₂ χ₂ c₂)
    (s₁ : ∀ i, |chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) m i| ≤
      T * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₁.1) i)
    (s₂ : ∀ i, |chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) m i| ≤
      T * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₂.1) i)
    {a₁ a₂ : 𝓜} (ha₁ : a₁ ∈ 𝔤) (ha₂ : a₂ ∈ 𝔤) (hn₁ : ‖a₁‖ ≤ 1) (hn₂ : ‖a₂‖ ≤ 1)
    {Y₁ Y₂ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜} (hY₁ : ∀ j, Y₁ j ∈ 𝔤)
    (hY₂ : ∀ j, Y₂ j ∈ 𝔤)
    (d₁ : ∀ j, ‖Y₁ j - chainOf (fun j ↦ scaleBox4D j Nc) k
        (fun i ↦ v₁ i + latticeGrad4D (χ₁ i)) m j • a₁‖ ≤
      η * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₁.1) j)
    (d₂ : ∀ j, ‖Y₂ j - chainOf (fun j ↦ scaleBox4D j Nc) k
        (fun i ↦ v₂ i + latticeGrad4D (χ₂ i)) m j • a₂‖ ≤
      η * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₂.1) j) :
    |rightDers [(atLink ℓ₂ a₂, Y₂), (atLink ℓ₁ a₁, Y₁)]
          (chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
            (matrixHom L) k m F) (carrierMatField L V, unitOn S (matrixHom L) U) -
        κ * ((towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ +
          kerForm E (v₂ m + latticeGrad4D (χ₂ m)) (v₁ m + latticeGrad4D (χ₁ m))) *
            frobInner a₂ a₁)| ≤
      formErr amin amax κ Rm n ε η (1 + T + η) m *
        pairPow 20 (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₂.1)
          (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₁.1) := by
  have hN : ∀ j μ, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ := fun _ _ ↦ rfl
  have hB : 0 ≤ 1 + T + η := by linarith
  have q₁ := tailDir_of_near (fun j ↦ scaleBox4D j Nc) hT hη s₁ hn₁ d₁
  have q₂ := tailDir_of_near (fun j ↦ scaleBox4D j Nc) hT hη s₂ hn₂ d₂
  have k1 := abs_second_chainPotential_sub_le hK ha hϑ0 hϑ hF hU hfine
    (z := (atLink ℓ₂ a₂, Y₂)) (w := (atLink ℓ₁ a₁, Y₁)) ⟨atLink_mem ℓ₂ ha₂, hY₂⟩
      ⟨atLink_mem ℓ₁ ha₁, hY₁⟩
  have k2 := chainErr_le_pairPow (fun j ↦ scaleBox4D j Nc) hN hR hRm k m hB hB q₂ q₁
  have k3 := sum_pair_norm_le hn hB hB (tailDir_last (fun j ↦ scaleBox4D j Nc) q₂)
    (tailDir_last (fun j ↦ scaleBox4D j Nc) q₁)
  simp only [ringNorm_eq_frobNorm] at k3
  have k4 := abs_errForm_near_le (L := L) (N := fun j ↦ scaleBox4D j Nc) hm1 hε hT hη hE s₁ s₂
    hn₁ hn₂ d₁ d₂
  have k5 := chainModel_near_lifts L (κ := κ) (fun j ↦ h0.trans_le (hb j).1) t₁ t₂ hkm a₁ a₂
    Y₁ Y₂
  have k6 := abs_chainModel_free_le L (r := r) h0 hb hκ.le d₂ d₁
  rw [chainModel_apply, matForm_add_mat] at k1
  rw [chainModel_apply] at k5
  rw [point_eq_chainPoint L (fun j ↦ scaleBox4D j Nc) k m V S U]
  refine (abs_sub_form_le hκ.le k1 k5 k4 k6 k2 k3).trans (le_of_eq ?_)
  unfold formErr
  ring

end Potential

/-! ## Section 5. The second derivative of the free energy against its value at the point -/

section Free

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- The number of the fluctuations at the second order: the covariance of the two forces and the
    change of the second derivative along the lifts, `T` the third order in square norms, `R` the
    size of the lifts, `M` the crude bound, `s` the radius of the event and `e` the root of the
    weight of its complement. -/
def secondRest (T R M s e : ℝ) : ℝ :=
  2 * (2 * (T * R) * s ^ 2 + e * (2 * M)) ^ 2 + (2 * (T * R ^ 2) * s + e * (2 * M))

/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY OF A CHAIN OF BLOCK STEPS IS THE ONE OF THE POTENTIAL
    AT THE POINT ALONG EXACT LIFTS**, up to `secondRest`. -/
theorem abs_second_paramFree_sub_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {C b₁ a₀ amax : ℝ}
    {a : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)} {F : (Link4D (N (k + m)) → 𝓜) → ℝ}
    {r₀ B₂ B₃ Mf : ℝ} {V : Link4D (N k) → carrierRange L}
    {U₁ : ChainIdx N k m → carrierRange L} {ϑ b σ : ℝ} {g : Site4D (N (k + m)) → carrierRange L}
    (h : TurnedBase L N C b₁ a₀ amax a k m S F r₀ B₂ B₃ Mf V U₁ ϑ b σ g) (hB₃ : 0 ≤ B₃)
    (hMf : 0 ≤ Mf) {A S₁ G₁ γ η B : ℝ} (hB : 0 ≤ B) {p₁ p₂ : Site4D (N (k + m))}
    {X₁ X₂ : Link4D (N k) → 𝓜} {Y₁ Y₂ : ChainIdx N k m → 𝓜}
    (l₁ : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p₁ X₁ Y₁)
    (l₂ : LinkLift L N a k m S F V U₁ A S₁ G₁ γ η B p₂ X₂ Y₂) (hbL : b < expSurjDelta L)
    {s e : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
      (fun U ↦ chainPotential N a Rt (matrixHom L) k m F
        (carrierMatField L V, unitOn S (matrixHom L) U))
      ({U : ChainIdx N k m → carrierRange L | offDist L S U₁ U ≤ s}ᶜ.indicator
        fun _ ↦ (1 : ℝ)) e 3) :
    |rightDers [X₂, X₁] (paramFree
        (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
          (chainPotential N a Rt (matrixHom L) k m F)) (carrierMatField L V) -
        rightDers [(X₂, Y₂), (X₁, Y₁)] (chainPotential N a Rt (matrixHom L) k m F)
          (carrierMatField L V, unitOn S (matrixHom L) U₁)| ≤
      secondRest (thirdNum C amax B₃) (B * tailSum m)
        (crudeSum (traceSize L * amax) (B * tailSum m) Mf) s e := by
  have hP : ContDiff ℝ ∞ (chainPotential N a Rt (matrixHom L) k m F) :=
    contDiff_chainPotential N a Rt (unitaryHom_matrixHom L).cont k m h.level.gauge.smooth
  have ham : 0 ≤ amax := (sharp_pos_of_base h 0).le.trans (h.sharp_le 0)
  have hCa := mul_nonneg h.kernel.nonneg ham
  have hT : 0 ≤ thirdNum C amax B₃ := by
    unfold thirdNum
    positivity
  have hR : 0 ≤ B * tailSum m := mul_nonneg hB (zero_le_one.trans (one_le_tailSum m))
  have hM : 0 ≤ crudeSum (traceSize L * amax) (B * tailSum m) Mf := by
    have := crudeNum_nonneg (mul_nonneg (traceSize_nonneg L) ham)
    unfold crudeSum
    positivity
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  -- the covariance of the two forces
  have k1 := abs_second_sub_mean_le L hP hbL le_rfl (mul_nonneg hT hR) hM hs hsb
    (smallWeight_mono hw (by norm_num)) (nearLift_of_lift hN h hB₃ hMf hB l₁)
    (nearLift_of_lift hN h hB₃ hMf hB l₂)
  -- the mean of the second derivative
  have k2 := nearTo_flat L (contDiff_rightDers hP [(X₂, Y₂), (X₁, Y₁)])
    (nearFlat_of_lifts hN h hB₃ hMf hB l₂ l₁) hbL (mul_nonneg hT (sq_nonneg _)) hs hsb
  have k3 := abs_potMean_sub_le_of_nearTo
    (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L))
    (bddMeas_param hι hP.continuous (carrierMatField L V))
    (bddMeas_param hι (contDiff_rightDers hP [(X₂, Y₂), (X₁, Y₁)]).continuous
      (carrierMatField L V)) (smallWeight_mono hw (by norm_num)) (mul_nonneg zero_le_two hM)
    (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hT (sq_nonneg _))) hs) k2
  have e0 : ∀ T' R' s' : ℝ, 2 * (0 : ℝ) * s' + 2 * (T' * R') * s' ^ 2 =
      2 * (T' * R') * s' ^ 2 := fun T' R' s' ↦ by ring
  rw [e0] at k1
  unfold secondRest
  refine (abs_sub_le _ (paramMean
    (Measure.pi fun _ : ChainIdx N k m ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L))
      (chainPotential N a Rt (matrixHom L) k m F)
      (rightDers [(X₂, Y₂), (X₁, Y₁)] (chainPotential N a Rt (matrixHom L) k m F))
      (carrierMatField L V)) _).trans (add_le_add k1 ?_)
  exact k3

end Free

end

end Aperanton.SecondOrderOfTheNextLevelIsItsTowerPlusTheErrorFormAlongTheLiftsUpToASquare4D
