/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
import Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
import Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
/-!
# The background of a coarse field through a chain of block steps and the slope of its potential

Namespace
`Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`TreeLift`, `exists_treeLift`, `tailNum`, `treeRate`, `treeSet` (root 2805): the lift of one
coarse link in the tree gauge through the levels of the exact tower; `smoothNum`, `supNum`
(the module of the smooth lift): its size at every link and its sum over the coarse links;
`chainPotential` (root 2762), `chainPoint`, `lastGroup`, `chainModel`, `chainErr`,
`KernelBounds`, `secondRate` (root 2794): the joint potential of a chain, its configurations
and its model; `ChainBase`, `heldField`, `chainFrozen` (roots 2798, 2762): a base point of a
chain with its frozen links; `expField`, `nearNum`, `nearMat_of_turn` (the module of the
second derivative near the unit field).

## What it proves

1. `norm_exp_three_sub_one_le`: a product of three exponentials whose exponents nearly cancel
   is near the unit, up to a square. `chainBil_comm`, `chainModel_comm`: the model of a chain
   is symmetric. `chainLin_le`, `dirSize_le_sup`, `chainErr_le`: the first order of the
   kernels and the errors of their second order along a direction of a given size.
2. `BackDir`: A DIRECTION OF A CHAIN WHOSE EXPONENTIAL IS A BACKGROUND OF A COARSE FIELD, with
   a field of directions at the sites of the finest level that turns its finest field close to
   the unit, and with the slope of the model along it. `norm_moved_path_sub_one_le`: the
   finest fields of the whole path from the unit field to the background are near the unit
   after the gauge change. `backPoint`, `backGauge`: the background and its gauge.
3. `norm_moved_sub_one_le`: THE FINEST FIELD OF EVERY CONFIGURATION WITHIN `δ` OF THE BACKGROUND IS
   CLOSE TO THE UNIT AFTER THE GAUGE CHANGE.
4. `abs_first_at_unit_le`, `abs_slope_backPoint_le`: THE SLOPE OF THE JOINT POTENTIAL AT THE
   BACKGROUND, along the free links: the slope at the unit field, of the order of the logarithm of
   the sharpness, the slope of the model, and the errors of the second order along the path.
   `chainBase_of_backDir`: the background is a base point of the chain, with this slope.
5. `siteNum`, `exists_backDir`: EVERY COARSE FIELD NEAR THE UNIT HAS A BACKGROUND THROUGH A CHAIN OF
   BLOCK STEPS: the sum over the coarse links of the lifts in the tree gauge times the logarithm of
   the coarse field, cut off at the frozen links, with numbers of the sharpnesses and of the length
   of the chain alone.

## The row

Root 2798 finds the nearly critical point of the joint potential of a chain near any base point with
a small slope, root 2805 the exact lift of one coarse link. Joined here: the base point itself, for
every coarse field near the unit, explicit, with its gauge and its slope; the turned finest field
falls with the length of the chain through `smoothNum`.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`qa_const.cjs` beside the module's text in the working folder): at
`m = 3765` steps `siteNum = 10 ^ 1197`, `tailNum = 10 ^ 24064`; `smoothNum <= 1 / 16` from `m = 289`
on. AGAINST THE QUANTITY THEY ARE USED WITH, the radius `r₀` of the local bounds of the level: the
background of a coarse field within `r₀` has a turned finest field within `r₀ / 8` up to the cut at
the frozen links, so the radius comes back; the sizes `2 r₀ siteNum`, `2 r₀ (1 + 128 tailNum)` enter
in squares, and `r₀` is chosen after `m`.

## The controls

`V = 1`: every direction is zero, the background is the unit field and the slope is the one at the
unit field. `D` large: the cut at the frozen links leaves the exponential `exp (- treeRate D)`.
`F = 0` and `q = 0`: the slope reads the kernels alone.

## The field it works towards

The members of the class of a level (`LevelBounds`, root 2727; the plan page of the wall, sections
24.80 to 24.83) at every level and at every coarse field near the unit: the point at which the
orders two and three of the free energy of a chain are read. With them the chart modulus of the
weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`norm_exp_three_sub_one_le`; `exp_pair`; `chainBil_comm`; `chainLin_le`; `dirSize_le_sup`;
`chainErr_le`; `chainModel_comm`; `BackDir`; `smul_mem_all`; `path_eq_chainPoint`;
`lastGroup_path_val`; `norm_last_le`; `norm_moved_path_sub_one_le`; `backPoint`; `backGauge`;
`backPoint_held`; `norm_backPoint_sub_one_le`; `norm_backGauge_sub_one_le`;
`expSites_backGauge`; `coarse_eq_expField`; `expField_congr`; `norm_moved_sub_one_le`;
`abs_first_at_unit_le`; `abs_slope_backPoint_le`; `chainBase_of_backDir`; `norm_sum_smul_le`;
`sum_chainPow_topCorner_le`; `siteNum`; `siteNum_nonneg`; `exists_backDir`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every family of lattices whose sides double
from level to level; every set of frozen links that holds the trees of the blocks; every sequence of
sharpnesses in an interval of positive numbers; every coarse field within `ρ` of the unit whose
links other than the unit are at the distance `D` of the frozen links off the trees.
-/

set_option autoImplicit false

namespace Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D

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
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
  (frobNorm_exp_sub_one_sub_self_le)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_symm)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDers hasDerivAt_rightMove rightDer_one_eq_zero)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun BoundThree atLink atLink_same atLink_ne sum_atLink)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet frobNorm_exp_sub_one_le_of_mem exists_log_of_near_unit
    perfectWith_carrier)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs rightDer_slice)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainKernel chainPotential contDiff_chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (liftAmp liftRate liftRate_pos liftRate_le)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (chainConst)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (kernelSize coarseSize_nonneg)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (heldField point_eq_chainPoint ChainBase chainPow chainPow_pos topCorner matForm_frob_comm)
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_symm pairPow_pos sum_pairPow_le treeW)
open Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
  (StepLink rateOfStep rateOfStep_le sum_stepLink_succ dirSize dirSize_nonneg dirSum sum_dirSize_le
    sum_last_le sum_topCorner_le)
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
  (ExpSites inv_val_of_exp)
open Aperanton.ASmoothLiftIsOfTheOrderOfTheSpacingAtEveryLinkAndItsSumOverTheCoarseLinks4D
open Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D

/-! ## Section 1. Three exponentials whose exponents nearly cancel -/

section Exponentials

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **The product of three exponentials of directions of the group** differs from the unit by the
    norm of the sum of the directions and twice the square of the sum of their norms. -/
theorem norm_exp_three_sub_one_le {a b c : 𝓜} (ha : a ∈ 𝔤) (hb : b ∈ 𝔤) (hc : c ∈ 𝔤)
    (h : ‖a‖ + ‖b‖ + ‖c‖ ≤ 1 / 2) :
    ‖NormedSpace.exp a * NormedSpace.exp b * NormedSpace.exp c - 1‖ ≤
      ‖a + b + c‖ + 2 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
  have na := norm_nonneg a
  have nb := norm_nonneg b
  have nc := norm_nonneg c
  have R : ∀ x : 𝓜, ‖x‖ ≤ 1 / 2 → ‖NormedSpace.exp x - 1 - x‖ ≤ 2 * ‖x‖ ^ 2 := fun x hx ↦ by
    rw [ringNorm_eq_frobNorm] at hx
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_exp_sub_one_sub_self_le hx
  have E : ∀ x ∈ 𝔤, ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ := fun x hx ↦ by
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact frobNorm_exp_sub_one_le_of_mem L hx
  have r1 := R a (by linarith)
  have r2 := R b (by linarith)
  have r3 := R c (by linarith)
  have e1 := E a ha
  have e2 := E b hb
  have e3 := E c hc
  obtain ⟨A, hA⟩ : ∃ A : 𝓜, A = NormedSpace.exp a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : 𝓜, B = NormedSpace.exp b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : 𝓜, D = NormedSpace.exp c := ⟨_, rfl⟩
  rw [← hA] at r1 e1 ⊢
  rw [← hB] at r2 e2 ⊢
  rw [← hD] at r3 e3 ⊢
  have p1 : ‖(A - 1) * (B - 1)‖ ≤ ‖a‖ * ‖b‖ :=
    (norm_mul_le _ _).trans (mul_le_mul e1 e2 (norm_nonneg _) na)
  have p2 : ‖(A - 1) * (D - 1)‖ ≤ ‖a‖ * ‖c‖ :=
    (norm_mul_le _ _).trans (mul_le_mul e1 e3 (norm_nonneg _) na)
  have p3 : ‖(B - 1) * (D - 1)‖ ≤ ‖b‖ * ‖c‖ :=
    (norm_mul_le _ _).trans (mul_le_mul e2 e3 (norm_nonneg _) nb)
  have p4 : ‖(A - 1) * (B - 1) * (D - 1)‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
    (norm_mul_le _ _).trans (mul_le_mul p1 e3 (norm_nonneg _) (mul_nonneg na nb))
  have e : A * B * D - 1 = (a + b + c) + (A - 1 - a) + (B - 1 - b) + (D - 1 - c) +
      (A - 1) * (B - 1) + (A - 1) * (D - 1) + (B - 1) * (D - 1) +
        (A - 1) * (B - 1) * (D - 1) := by noncomm_ring
  have t : ‖A * B * D - 1‖ ≤ ‖a + b + c‖ + ‖A - 1 - a‖ + ‖B - 1 - b‖ + ‖D - 1 - c‖ +
      ‖(A - 1) * (B - 1)‖ + ‖(A - 1) * (D - 1)‖ + ‖(B - 1) * (D - 1)‖ +
        ‖(A - 1) * (B - 1) * (D - 1)‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  have q1 : ‖a‖ * ‖b‖ * ‖c‖ ≤ ‖a‖ * ‖b‖ * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg na nb)
  have q2 := mul_nonneg na nb
  have q3 := mul_nonneg na nc
  have q4 := mul_nonneg nb nc
  have q5 : 2 * (‖a‖ + ‖b‖ + ‖c‖) ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 +
      4 * (‖a‖ * ‖b‖) + 4 * (‖a‖ * ‖c‖) + 4 * (‖b‖ * ‖c‖) := by ring
  rw [q5]
  linarith

/-- The exponential of a pair of fields is taken entry by entry. -/
theorem exp_pair {I J : Type*} [Finite I] [Finite J] (X : (I → 𝓜) × (J → 𝓜)) :
    NormedSpace.exp X =
      (fun i ↦ NormedSpace.exp (X.1 i), fun j ↦ NormedSpace.exp (X.2 j)) := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  let _ : NormedAlgebra ℚ 𝓜 := NormedAlgebra.restrictScalars ℚ ℝ _
  refine Prod.ext ?_ ?_
  · refine (Prod.fst_exp X).trans (funext fun i ↦ ?_)
    exact Pi.coe_exp X.1 i
  · refine (Prod.snd_exp X).trans (funext fun j ↦ ?_)
    exact Pi.coe_exp X.2 j

end Exponentials

/-! ## Section 2. The model is symmetric, and the sums over the steps of a chain -/

section Steps

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M] [NormedAlgebra ℝ M]

/-- The form of the kernels of a chain is symmetric. -/
theorem chainBil_comm {β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} (hβ : ∀ x y, β x y = β y x) (a : ℕ → ℝ) (k : ℕ) :
    ∀ (m : ℕ) (z w : (Link4D (N k) → M) × (ChainIdx N k m → M)),
      chainBil N β a k m z w = chainBil N β a k m w z := by
  intro m
  induction m with
  | zero => exact fun z w ↦ rfl
  | succ m ih =>
    intro z w
    rw [chainBil_succ, chainBil_succ, ih (initCLM N k m z)]
    exact congrArg (fun S ↦ chainBil N β a k m (initCLM N k m w) (initCLM N k m z) +
      a (k + m) * S) (Finset.sum_congr rfl fun ℓ _ ↦ hβ _ _)

variable [StarRing M]

/-- The first order of the kernels of a chain through the sizes at the coarse links of the steps. -/
theorem chainLin_le {R : ℕ → ℝ} {Rm : ℝ} (hR : ∀ j, R j ≤ Rm) (k : ℕ) :
    ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)),
      chainLin N R k m z ≤ Rm * ∑ p, dirSize N k m z p := by
  intro m
  induction m with
  | zero =>
    intro z
    exact le_of_eq (mul_eq_zero_of_right Rm (Finset.sum_eq_zero fun p _ ↦ Empty.elim p)).symm
  | succ m ih =>
    intro z
    have h1 := ih (initCLM N k m z)
    have h2 : 0 ≤ ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) :=
      Finset.sum_nonneg fun ℓ _ ↦ dirSize_nonneg N k (m + 1) z (Sum.inr ℓ)
    have h3 := mul_le_mul_of_nonneg_right (hR (k + m)) h2
    refine (add_le_add h1 h3).trans (le_of_eq ?_)
    rw [← mul_add]
    exact congrArg (Rm * ·) (sum_stepLink_succ N k m (dirSize N k (m + 1) z)).symm

/-- The sizes of a direction at the coarse links of the steps, for a direction at most `c`. -/
theorem dirSize_le_sup {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)), (∀ ℓ, ‖z.1 ℓ‖ ≤ c) →
      (∀ i, ‖z.2 i‖ ≤ c) → ∀ p, dirSize N k m z p ≤ 1921 * c := by
  intro m
  induction m with
  | zero => exact fun z _ _ p ↦ Empty.elim p
  | succ m ih =>
    rintro z h1 h2 (p | ℓ)
    · exact ih _ h1 (fun i ↦ h2 (Sum.inl i)) p
    · have k1 := coarseSize_le_mul hc (X := (stepCLM N k m z).2) (fun e ↦ h2 (Sum.inr e)) ℓ
      have k2 : ‖(stepCLM N k m z).1 ℓ‖ ≤ c := by
        cases m with
        | zero => exact h1 ℓ
        | succ m => exact h2 (Sum.inl (Sum.inr ℓ))
      refine (add_le_add k1 k2).trans (le_of_eq ?_)
      ring

/-- The error of the second order of the kernels of a chain along a direction at most `c`. -/
theorem chainErr_le {R : ℕ → ℝ} {Rm : ℝ} (hR : ∀ j, R j ≤ Rm) (hRm : 0 ≤ Rm) {c : ℝ} (k : ℕ) :
    ∀ (m : ℕ) (z w : (Link4D (N k) → M) × (ChainIdx N k m → M)),
      (∀ p, dirSize N k m z p ≤ c) →
      chainErr N R k m z w ≤ Rm * c * ∑ p, dirSize N k m w p := by
  intro m
  induction m with
  | zero =>
    intro z w _
    exact le_of_eq
      (mul_eq_zero_of_right (Rm * c) (Finset.sum_eq_zero fun p _ ↦ Empty.elim p)).symm
  | succ m ih =>
    intro z w hz
    have h1 := ih (initCLM N k m z) (initCLM N k m w) fun p ↦ hz (Sum.inl p)
    have h0 : ∀ ℓ : Link4D (N (k + m)), 0 ≤ kernelSize ℓ (stepCLM N k m z) *
        kernelSize ℓ (stepCLM N k m w) := fun ℓ ↦ mul_nonneg
      (dirSize_nonneg N k (m + 1) z (Sum.inr ℓ)) (dirSize_nonneg N k (m + 1) w (Sum.inr ℓ))
    have h2 : ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) *
        kernelSize ℓ (stepCLM N k m w) ≤
          c * ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hz (Sum.inr ℓ))
        (dirSize_nonneg N k (m + 1) w (Sum.inr ℓ))
    have h3 := (mul_le_mul_of_nonneg_right (hR (k + m)) (Finset.sum_nonneg fun ℓ _ ↦ h0 ℓ)).trans
      (mul_le_mul_of_nonneg_left h2 hRm)
    refine (add_le_add h1 h3).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_add]
    exact congrArg (Rm * c * ·) (sum_stepLink_succ N k m (dirSize N k (m + 1) w)).symm

end Steps

/-! ## Section 3. A direction of a chain whose exponential is a background, and the slope there -/

section Background

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- The model of a chain is symmetric for a symmetric matrix of its finest level. -/
theorem chainModel_comm (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ)
    {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} (hq : ∀ e e', q e e' = q e' e)
    (z w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) :
    chainModel L N κ b k m q z w = chainModel L N κ b k m q w z := by
  rw [chainModel_apply, chainModel_apply, matForm_frob_comm hq,
    chainBil_comm N (fun x y ↦ frobInner_symm x y) _ k m z w]

/-- **A DIRECTION OF A CHAIN WHOSE EXPONENTIAL IS A BACKGROUND**, with a field of directions `ψ` at
    the sites of the finest level that turns its finest field close to the unit:

    (dir, siteDir) they are fields of directions of the group;
    (coarse) the coarse field `V` is its exponential on the coarse links; (held) it vanishes on the
    frozen links; (size, site) its norms are at most `c`, those of `ψ` at most `σ`;
    (near) at every finest link the exponents of the turned field nearly cancel, up to `τ`;
    (model) along it the model has the slope at most `κ ν` at the free links. -/
structure BackDir (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ) (S : Finset (ChainIdx N k m))
    (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ) (V : Link4D (N k) → carrierRange L)
    (X : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) (ψ : Site4D (N (k + m)) → 𝓜)
    (c σ τ ν : ℝ) : Prop where
  dir : AlgDir L N X
  siteDir : ∀ x, ψ x ∈ 𝔤
  sizeNonneg : 0 ≤ c
  siteNonneg : 0 ≤ σ
  nearNonneg : 0 ≤ τ
  coarse : ∀ ℓ, (V ℓ).1.1 = NormedSpace.exp (X.1 ℓ)
  held : ∀ j ∈ S, X.2 j = 0
  sizeCoarse : ∀ ℓ, ‖X.1 ℓ‖ ≤ c
  sizeFine : ∀ j, ‖X.2 j‖ ≤ c
  site : ∀ x, ‖ψ x‖ ≤ σ
  near : ∀ e, ‖ψ e.1 + lastCLM N k m X e - ψ (shiftSite4D e.1 e.2)‖ ≤ τ
  model : ∀ y ∈ freeDirs L S, |chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), y) X| ≤
    κ * ν * ∑ j, ‖y j‖

variable {L N} {κ : ℝ} {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
  {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} {V : Link4D (N k) → carrierRange L}
  {X : (Link4D (N k) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (ChainIdx N k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
  {ψ : Site4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {c σ τ ν : ℝ}

theorem smul_mem_all {J : Type*} {Y : J → 𝓜} (hY : ∀ j, Y j ∈ 𝔤) (s : ℝ) :
    ∀ j, (s • Y) j ∈ 𝔤 := fun j ↦ Submodule.smul_mem _ s (hY j)

/-- The fields of the path from the unit to the background. -/
theorem path_eq_chainPoint (h : BackDir L N κ b k m S q V X ψ c σ τ ν) (s : ℝ) :
    (1 : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) * NormedSpace.exp (s • X) =
      chainPoint L N k m (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
        (expField L (s • X.2) (smul_mem_all h.dir.fine s)) := by
  rw [one_mul, exp_pair L (s • X)]
  rfl

/-- The finest field of the path is the exponential of the finest field of the direction. -/
theorem lastGroup_path_val (h : BackDir L N κ b k m S q V X ψ c σ τ ν) (s : ℝ)
    (e : Link4D (N (k + m))) :
    (lastGroup L N k m (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
      (expField L (s • X.2) (smul_mem_all h.dir.fine s)) e).1.1 =
        NormedSpace.exp (s • lastCLM N k m X e) := by
  cases m <;> rfl

theorem norm_last_le (h : BackDir L N κ b k m S q V X ψ c σ τ ν) (e : Link4D (N (k + m))) :
    ‖lastCLM N k m X e‖ ≤ c := by
  cases m with
  | zero => exact h.sizeCoarse e
  | succ m => exact h.sizeFine (Sum.inr e)

/-- **THE FINEST FIELD OF THE PATH IS CLOSE TO THE UNIT AFTER THE GAUGE CHANGE** by the
    exponentials of the site field. -/
theorem norm_moved_path_sub_one_le (h : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (hs : 2 * σ + c ≤ 1 / 2) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (e : Link4D (N (k + m))) :
    ‖(gaugeTransform4D (expField L (s • ψ) (smul_mem_all h.siteDir s))
      (lastGroup L N k m (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
        (expField L (s • X.2) (smul_mem_all h.dir.fine s))) e).1.1 - 1‖ ≤
      τ + 2 * (2 * σ + c) ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : 𝓜, A = s • ψ e.1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : 𝓜, B = s • lastCLM N k m X e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : 𝓜, D = -(s • ψ (shiftSite4D e.1 e.2)) := ⟨_, rfl⟩
  have hA' : A ∈ 𝔤 := by
    rw [hA]
    exact Submodule.smul_mem _ s (h.siteDir _)
  have hB' : B ∈ 𝔤 := by
    rw [hB]
    exact Submodule.smul_mem _ s (algDir_last h.dir e)
  have hD' : D ∈ 𝔤 := by
    rw [hD]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ s (h.siteDir _))
  have sm : ∀ {Y : 𝓜} {y : ℝ}, ‖Y‖ ≤ y → ‖s • Y‖ ≤ y := fun {Y y} hY ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hY
  have nA : ‖A‖ ≤ σ := by
    rw [hA]
    exact sm (h.site _)
  have nB : ‖B‖ ≤ c := by
    rw [hB]
    exact sm (norm_last_le h e)
  have nD : ‖D‖ ≤ σ := by
    rw [hD, norm_neg]
    exact sm (h.site _)
  have nS : ‖A + B + D‖ ≤ τ := by
    have e1 : A + B + D =
        s • (ψ e.1 + lastCLM N k m X e - ψ (shiftSite4D e.1 e.2)) := by
      rw [hA, hB, hD, smul_sub, smul_add, sub_eq_add_neg]
    rw [e1]
    exact sm (h.near e)
  have val : (gaugeTransform4D (expField L (s • ψ) (smul_mem_all h.siteDir s))
      (lastGroup L N k m (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
        (expField L (s • X.2) (smul_mem_all h.dir.fine s))) e).1.1 =
      NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp D := by
    have g1 : ((expField L (s • ψ) (smul_mem_all h.siteDir s) (shiftSite4D e.1 e.2))⁻¹).1.1 =
        NormedSpace.exp D := by
      rw [hD]
      exact inv_val_of_exp L (Submodule.smul_mem _ s (h.siteDir _)) rfl
    change (expField L (s • ψ) (smul_mem_all h.siteDir s) e.1).1.1 *
      (lastGroup L N k m (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
        (expField L (s • X.2) (smul_mem_all h.dir.fine s)) e).1.1 *
          ((expField L (s • ψ) (smul_mem_all h.siteDir s) (shiftSite4D e.1 e.2))⁻¹).1.1 = _
    rw [g1, lastGroup_path_val h s e, ← hB, hA]
    rfl
  rw [val]
  have hsum : ‖A‖ + ‖B‖ + ‖D‖ ≤ 2 * σ + c := by linarith
  have n0 : 0 ≤ ‖A‖ + ‖B‖ + ‖D‖ := by positivity
  refine (norm_exp_three_sub_one_le L hA' hB' hD' (hsum.trans hs)).trans (add_le_add nS ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n0 hsum 2) zero_le_two

/-- The background, as a configuration of the fields of a chain. -/
def backPoint (h : BackDir L N κ b k m S q V X ψ c σ τ ν) : ChainIdx N k m → carrierRange L :=
  expField L X.2 h.dir.fine

/-- The site field of the group that turns the background close to the unit. -/
def backGauge (h : BackDir L N κ b k m S q V X ψ c σ τ ν) :
    Site4D (N (k + m)) → carrierRange L := expField L ψ h.siteDir

theorem backPoint_held (h : BackDir L N κ b k m S q V X ψ c σ τ ν) :
    heldField L S (backPoint h) = backPoint h := by
  funext j
  unfold heldField
  split_ifs with hj
  · refine Subtype.ext (Subtype.ext ?_)
    change (1 : 𝓜) = NormedSpace.exp (X.2 j)
    rw [h.held j hj, NormedSpace.exp_zero]
  · rfl

theorem norm_backPoint_sub_one_le (h : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (j : ChainIdx N k m) : ‖(backPoint h j).1.1 - 1‖ ≤ c :=
  (norm_expField_sub_one_le L _ h.dir.fine j).trans (h.sizeFine j)

theorem norm_backGauge_sub_one_le (h : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (x : Site4D (N (k + m))) : ‖(backGauge h x).1.1 - 1‖ ≤ σ :=
  (norm_expField_sub_one_le L _ h.siteDir x).trans (h.site x)

theorem expSites_backGauge (h : BackDir L N κ b k m S q V X ψ c σ τ ν) :
    ExpSites L (backGauge h) := fun x ↦ ⟨ψ x, h.siteDir x, rfl⟩

theorem coarse_eq_expField (h : BackDir L N κ b k m S q V X ψ c σ τ ν) :
    V = expField L X.1 h.dir.coarse :=
  funext fun ℓ ↦ Subtype.ext (Subtype.ext (h.coarse ℓ))

/-- Fields of exponentials of equal directions are equal. -/
theorem expField_congr {J : Type*} {Y Z : J → 𝓜} (h : Y = Z) (hY : ∀ j, Y j ∈ 𝔤)
    (hZ : ∀ j, Z j ∈ 𝔤) : expField L Y hY = expField L Z hZ := by
  subst h
  rfl

/-- **THE FINEST FIELD OF EVERY CONFIGURATION WITHIN `δ` OF THE BACKGROUND IS CLOSE TO THE UNIT
    AFTER THE GAUGE CHANGE.** -/
theorem norm_moved_sub_one_le (h : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (hs : 2 * σ + c ≤ 1 / 2) {δ : ℝ} (hδ : 0 ≤ δ) {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (backPoint h j).1.1) ≤ δ) (e : Link4D (N (k + m))) :
    ‖(gaugeTransform4D (backGauge h) (lastGroup L N k m V (heldField L S U)) e).1.1 - 1‖ ≤
      τ + 2 * (2 * σ + c) ^ 2 + δ := by
  have h1 := norm_moved_path_sub_one_le h hs zero_le_one le_rfl e
  rw [expField_congr (one_smul ℝ ψ) _ h.siteDir, expField_congr (one_smul ℝ X.1) _ h.dir.coarse,
    expField_congr (one_smul ℝ X.2) _ h.dir.fine, ← coarse_eq_expField h] at h1
  have h2 : ‖(lastGroup L N k m V (heldField L S U) e).1.1 -
      (lastGroup L N k m V (backPoint h) e).1.1‖ ≤ δ := by
    cases m with
    | zero =>
      change ‖(V e).1.1 - (V e).1.1‖ ≤ δ
      rw [sub_self, norm_zero]
      exact hδ
    | succ m =>
      change ‖(heldField L S U (Sum.inr e)).1.1 - (backPoint h (Sum.inr e)).1.1‖ ≤ δ
      rw [← backPoint_held h]
      unfold heldField
      split_ifs with hj
      · rw [sub_self, norm_zero]
        exact hδ
      · rw [ringNorm_eq_frobNorm]
        exact hU _ hj
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : carrierRange L, g₁ = backGauge h e.1 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : carrierRange L, g₂ = (backGauge h (shiftSite4D e.1 e.2))⁻¹ :=
    ⟨_, rfl⟩
  have h3 : (gaugeTransform4D (backGauge h) (lastGroup L N k m V (heldField L S U)) e).1.1 - 1 =
      g₁.1.1 * ((lastGroup L N k m V (heldField L S U) e).1.1 -
        (lastGroup L N k m V (backPoint h) e).1.1) * g₂.1.1 +
      ((gaugeTransform4D (backGauge h) (lastGroup L N k m V (backPoint h)) e).1.1 - 1) := by
    have k1 : ∀ W : Link4D (N (k + m)) → carrierRange L,
        (gaugeTransform4D (backGauge h) W e).1.1 = g₁.1.1 * (W e).1.1 * g₂.1.1 := fun W ↦ by
      rw [hg₁, hg₂]
      rfl
    rw [k1, k1, mul_sub, sub_mul]
    abel
  have h4 : ‖g₁.1.1 * ((lastGroup L N k m V (heldField L S U) e).1.1 -
      (lastGroup L N k m V (backPoint h) e).1.1) * g₂.1.1‖ ≤ δ := by
    rw [ringNorm_eq_frobNorm, frobNorm_unitary_mul_right _ g₂.1, frobNorm_unitary_mul_left g₁.1,
      ← ringNorm_eq_frobNorm]
    exact h2
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add h4 h1).trans (le_of_eq ?_))
  ring

end Background

/-! ## Section 4. The slope of the joint potential at the background -/

section Slope

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **THE FIRST DERIVATIVE OF THE JOINT POTENTIAL OF A CHAIN AT THE UNIT FIELD**: the potential of
    the finest level is at rest there, and what is left are the kernels, at the order of one and the
    logarithm of their sharpnesses. -/
theorem abs_first_at_unit_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {C b₁ a₀ : ℝ}
    (hB : KernelBounds L C b₁ a₀) {a : ℕ → ℝ} (ha : ∀ j, a₀ ≤ a j) {k m : ℕ}
    {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤) {R₁ : ℝ}
    (hR₁ : ∀ j, C * (1 + Real.log (a j)) ≤ R₁)
    {Y : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)} (hY : AlgDir L N Y) :
    |rightDers [Y] (chainPotential N a Rt (matrixHom L) k m F) 1| ≤
      15361 * R₁ * dirSum N k m Y := by
  have hR0 : 0 ≤ R₁ := (mul_nonneg hB.nonneg (add_nonneg zero_le_one
    (Real.log_nonneg (hB.one_le.trans (ha 0))))).trans (hR₁ 0)
  have e1 := rightDers_chainPotential N a Rt (unitaryHom_matrixHom L).cont k m hF.smooth [Y] 1
  have hl : lastCLM N k m (1 : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) = 1 := by
    cases m <;> rfl
  have h2 : rightDers ([Y].map (lastCLM N k m)) F
      (lastCLM N k m (1 : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜))) = 0 := by
    rw [hl]
    change rightDer (lastCLM N k m Y) F 1 = 0
    refine rightDer_one_eq_zero hF.smooth (S₀ := carrierSet L) (T₀ := (𝔤 : Set 𝓜)) hF.move
      ⟨1, rfl⟩ (Submodule.zero_mem _) hF.inv (fun x hx ↦ ?_) (fun e ↦ algDir_last hY e)
    obtain ⟨n, u, w, huw, e, -⟩ := perfectWith_carrier L x hx
    rw [e]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.subset_span ⟨u j, (huw j).1, w j, (huw j).2, rfl⟩
  have hU : NearUnit L N 0 (1 : Link4D (N k) → carrierRange L)
      (1 : ChainIdx N k m → carrierRange L) := by
    constructor
    · intro ℓ
      change frobNorm ((1 : 𝓜) - 1) ≤ 0
      rw [sub_self, frobNorm_zero]
    · intro i
      change frobNorm ((1 : 𝓜) - 1) ≤ 0
      rw [sub_self, frobNorm_zero]
  have h1 := abs_first_chainKernel_le hB ha le_rfl
    (by rw [mul_zero]; exact hB.radius_pos.le) k m hU hY
  have h3 := chainLin_le N (R := firstRate C 0 a) (Rm := R₁) (fun j ↦ by
    unfold firstRate
    rw [mul_zero, mul_zero, zero_add]
    exact hR₁ j) k m Y
  have h4 := mul_le_mul_of_nonneg_left (sum_dirSize_le N hN k m Y) hR0
  rw [e1, h2, add_zero]
  refine (h1.trans (h3.trans h4)).trans (le_of_eq ?_)
  ring

variable {L N} {κ : ℝ} {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
  {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} {V : Link4D (N k) → carrierRange L}
  {X : (Link4D (N k) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (ChainIdx N k m → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)}
  {ψ : Site4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} {c σ τ ν : ℝ}

/-- **THE SLOPE OF THE JOINT POTENTIAL OF A CHAIN AT THE BACKGROUND**, along the free links: the
    slope at the unit field, the slope `κ ν` of the model along the direction of the background, and
    the errors of the second order along the path from the unit field times the size `c` of the
    direction. -/
theorem abs_slope_backPoint_le (h : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {C b₁ a₀ ϑ : ℝ} (hB : KernelBounds L C b₁ a₀)
    (ha : ∀ j, a₀ ≤ κ * b j) (hϑ : 1920 * ϑ ≤ b₁) (hcϑ : c ≤ ϑ)
    {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    (hq : ∀ i j, q i j = q j i) {e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
    (he0 : ∀ i j, 0 ≤ e i j) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ j, ∑ i, e i j ≤ E)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, NearMat L F (carrierMatField L (lastGroup L N k m
      (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
      (expField L (s • X.2) (smul_mem_all h.dir.fine s)))) κ q e) {R₁ R₂ : ℝ}
    (hR₁ : ∀ j, C * (1 + Real.log (κ * b j)) ≤ R₁)
    (hR₂ : ∀ j, secondRate C ϑ (fun j ↦ κ * b j) j ≤ R₂) (hR₂0 : 0 ≤ R₂)
    {y : ChainIdx N k m → 𝓜} (hy : y ∈ freeDirs L S) :
    |rightDer y (fun u ↦ chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F
        (carrierMatField L V, u)) (unitOn S (matrixHom L) (backPoint h))| ≤
      (15361 * R₁ + κ * ν + 15361 * (R₂ * (1921 * c)) + E * c) * ∑ j, ‖y j‖ := by
  have hc0 := h.sizeNonneg
  have hϑ0 : 0 ≤ ϑ := hc0.trans hcϑ
  obtain ⟨P, hP⟩ : ∃ P : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜) → ℝ,
    P = chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F := ⟨_, rfl⟩
  have hPs : ContDiff ℝ ∞ P := by
    rw [hP]
    exact contDiff_chainPotential N _ Rt (unitaryHom_matrixHom L).cont k m hF.smooth
  obtain ⟨Y, hYe⟩ : ∃ Y : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜), Y = (0, y) := ⟨_, rfl⟩
  have hY : AlgDir L N Y := by
    rw [hYe]
    exact ⟨fun _ ↦ Submodule.zero_mem _, hy.1⟩
  have hT0 : 0 ≤ ∑ j, ‖y j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hsum : dirSum N k m Y = ∑ j, ‖y j‖ := by
    rw [hYe]
    change ∑ ℓ : Link4D (N k), ‖(0 : 𝓜)‖ + ∑ j, ‖y j‖ = ∑ j, ‖y j‖
    rw [norm_zero, Finset.sum_const_zero, zero_add]
  have hsize := sum_dirSize_le N hN k m Y
  rw [hsum] at hsize
  have hlast := sum_last_le N k m Y
  rw [hsum] at hlast
  -- the slope is a derivative of the joint potential at the end of the path
  have e1 : (1 : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) * NormedSpace.exp ((1 : ℝ) • X) =
      chainPoint L N k m V (backPoint h) := by
    rw [one_smul, one_mul, exp_pair L X]
    exact Prod.ext (funext fun ℓ ↦ (h.coarse ℓ).symm) rfl
  have e0 : (1 : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) *
      NormedSpace.exp ((0 : ℝ) • X) = 1 := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  have hgoal : rightDer y (fun u ↦ chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F
      (carrierMatField L V, u)) (unitOn S (matrixHom L) (backPoint h)) =
        rightDers [Y] P (chainPoint L N k m V (backPoint h)) := by
    rw [← hP, rightDer_slice hPs (carrierMatField L V) y, hYe]
    change rightDer ((0 : Link4D (N k) → 𝓜), y) P
      (carrierMatField L V, unitOn S (matrixHom L) (backPoint h)) = _
    rw [point_eq_chainPoint L N k m V S (backPoint h), backPoint_held h]
    rfl
  -- the derivative along the path
  have key : ∀ s ∈ Set.Icc (0 : ℝ) 1, |rightDers [X, Y] P (chainPoint L N k m
      (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
      (expField L (s • X.2) (smul_mem_all h.dir.fine s)))| ≤
        (κ * ν + 15361 * (R₂ * (1921 * c)) + E * c) * ∑ j, ‖y j‖ := by
    intro s hs
    have sm : ∀ Z : 𝓜, ‖Z‖ ≤ c → ‖s • Z‖ ≤ c := fun Z hZ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hZ
    have hU : NearUnit L N ϑ (expField L (s • X.1) (smul_mem_all h.dir.coarse s))
        (expField L (s • X.2) (smul_mem_all h.dir.fine s)) := by
      constructor
      · intro ℓ
        rw [← ringNorm_eq_frobNorm]
        exact (norm_expField_sub_one_le L _ _ ℓ).trans ((sm _ (h.sizeCoarse ℓ)).trans hcϑ)
      · intro i
        rw [← ringNorm_eq_frobNorm]
        exact (norm_expField_sub_one_le L _ _ i).trans ((sm _ (h.sizeFine i)).trans hcϑ)
    have k1 := abs_second_chainPotential_sub_le hB ha hϑ0 hϑ hF.smooth hU (hnear s hs) h.dir hY
    rw [← hP] at k1
    have k2 : |chainModel L N κ b k m q X Y| ≤ κ * ν * ∑ j, ‖y j‖ := by
      rw [chainModel_comm L N κ b k m hq, hYe]
      exact h.model y hy
    have k3 : chainErr N (secondRate C ϑ fun j ↦ κ * b j) k m X Y ≤
        R₂ * (1921 * c) * (15361 * ∑ j, ‖y j‖) :=
      (chainErr_le N hR₂ hR₂0 k m X Y
        (dirSize_le_sup N hc0 k m X h.sizeCoarse h.sizeFine)).trans
          (mul_le_mul_of_nonneg_left hsize (by positivity))
    have k4 : ∑ i, ∑ j, e i j * (frobNorm (lastCLM N k m X i) * frobNorm (lastCLM N k m Y j)) ≤
        E * c * ∑ j, ‖y j‖ := by
      rw [Finset.sum_comm]
      have t1 : ∀ j, ∑ i, e i j * (frobNorm (lastCLM N k m X i) *
          frobNorm (lastCLM N k m Y j)) ≤ E * c * ‖lastCLM N k m Y j‖ := fun j ↦ by
        have t2 : ∀ i, e i j * (frobNorm (lastCLM N k m X i) * frobNorm (lastCLM N k m Y j)) ≤
            e i j * (c * ‖lastCLM N k m Y j‖) := fun i ↦ by
          rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_last_le h i) (norm_nonneg _)) (he0 i j)
        refine (Finset.sum_le_sum fun i _ ↦ t2 i).trans ?_
        rw [← Finset.sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hE j) (mul_nonneg hc0 (norm_nonneg _))
      refine (Finset.sum_le_sum fun j _ ↦ t1 j).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hlast (mul_nonneg hE0 hc0)
    have k5 := abs_le.mp (k1.trans (add_le_add k3 k4))
    have k6 := abs_le.mp k2
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [k5.1, k5.2, k6.1, k6.2]
  have hG := contDiff_rightDers hPs [Y]
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ ↦ rightDers [Y] P (1 * NormedSpace.exp (s • X)))
      (rightDer X (rightDers [Y] P) (1 * NormedSpace.exp (s • X))) (Set.Icc 0 1) s :=
    fun s _ ↦ (hasDerivAt_rightMove hG 1 X s).hasDerivWithinAt
  have hb : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖rightDer X (rightDers [Y] P) (1 * NormedSpace.exp (s • X))‖ ≤
        (κ * ν + 15361 * (R₂ * (1921 * c)) + E * c) * ∑ j, ‖y j‖ := fun s hs ↦ by
    rw [Real.norm_eq_abs, path_eq_chainPoint h s]
    exact key s (Set.Ico_subset_Icc_self hs)
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  beta_reduce at h1
  rw [e1, e0, Real.norm_eq_abs] at h1
  have h2 := abs_first_at_unit_le L N hN hB ha hF hR₁ hY
  rw [hsum, ← hP] at h2
  rw [hgoal]
  have t1 := abs_le.mp h1
  have t2 := abs_le.mp h2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- **THE BACKGROUND IS A BASE POINT OF THE CHAIN, AND ITS SLOPE**, from the local bounds of the
    level at the end of the chain: the third order in the tree form within `r₀` of the unit field,
    and the second order at the unit field against `κ` times a symmetric matrix `q` under the
    power weight. `ρ` bounds the turned field of the configurations within `δ` of the background. -/
theorem chainBase_of_backDir (h : BackDir L N κ b k m S q V X ψ c σ τ ν)
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hs : 2 * σ + c ≤ 1 / 2) {C b₁ a₀ ϑ δ : ℝ}
    (hB : KernelBounds L C b₁ a₀) (ha : ∀ j, a₀ ≤ κ * b j) (hϑ : 1920 * ϑ ≤ b₁) (hδ : 0 ≤ δ)
    (hcϑ : c + δ ≤ ϑ) {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    {r₀ B₃ ρ : ℝ} (h3 : ∀ U : Link4D (N (k + m)) → carrierRange L,
      (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀, BoundThree F 𝔤 (carrierMatField L U) e₀
        fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1) (hB₃ : 0 ≤ B₃)
    (hτρ : τ + 2 * (2 * σ + c) ^ 2 + δ ≤ ρ) (hρL : ρ < expSurjDelta L) (hr : 2 * ρ ≤ r₀)
    {Q ε : ℝ} (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hε : 0 ≤ ε)
    (hqQ : ∀ i j, |q i j| ≤ Q * pairPow 20 i.1 j.1)
    (hform : NearMat L F 1 κ q fun i j ↦ κ * ε * pairPow 20 i.1 j.1) :
    ChainBase L N C b₁ a₀ κ b k m S F q
        (fun i j ↦ nearNum κ ε Q σ B₃ ρ * pairPow 20 i.1 j.1) V (backPoint h) ϑ δ ∧
      ((∀ i j, q i j = q j i) → ∀ {R₁ R₂ : ℝ}, (∀ j, C * (1 + Real.log (κ * b j)) ≤ R₁) →
        (∀ j, secondRate C ϑ (fun j ↦ κ * b j) j ≤ R₂) → 0 ≤ R₂ → ∀ y ∈ freeDirs L S,
          |rightDer y (fun u ↦ chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F
              (carrierMatField L V, u)) (unitOn S (matrixHom L) (backPoint h))| ≤
            (15361 * R₁ + κ * ν + 15361 * (R₂ * (1921 * c)) +
              nearNum κ ε Q σ B₃ ρ * 128 * c) * ∑ j, ‖y j‖) := by
  have hc0 := h.sizeNonneg
  have hσ0 : 0 ≤ σ := h.siteNonneg
  have hτ0 : 0 ≤ τ := h.nearNonneg
  have hρ1 : τ + 2 * (2 * σ + c) ^ 2 ≤ ρ := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ1
  have hn0 := nearNum_nonneg (ρ := ρ) hκ hε hQ hσ0 hB₃ hρ0
  have hp0 : ∀ i j : Link4D (N (k + m)), 0 ≤ nearNum κ ε Q σ B₃ ρ * pairPow 20 i.1 j.1 :=
    fun i j ↦ mul_nonneg hn0 (pairPow_pos 20 _ _).le
  refine ⟨⟨hB, ha, by linarith, hϑ, hF.smooth, fun ℓ ↦ ?_, fun j _ ↦ ?_, hp0, fun U hU ↦ ?_⟩,
    fun hq R₁ R₂ hR₁ hR₂ hR₂0 y hy ↦ ?_⟩
  · have k1 := (norm_expField_sub_one_le L X.1 h.dir.coarse ℓ).trans (h.sizeCoarse ℓ)
    rw [← coarse_eq_expField h, ringNorm_eq_frobNorm] at k1
    linarith
  · have k1 := norm_backPoint_sub_one_le h j
    rw [ringNorm_eq_frobNorm] at k1
    linarith
  · exact nearMat_of_turn L hF h3 hB₃ hρ0 hρL hr hκ hQ hqQ hform (expSites_backGauge h)
      (norm_backGauge_sub_one_le h) fun e ↦ (norm_moved_sub_one_le h hs hδ hU e).trans hτρ
  · refine abs_slope_backPoint_le h hN hB ha hϑ (by linarith) hF hq hp0
      (mul_nonneg hn0 (by norm_num)) (fun j ↦ ?_) (fun s hs' ↦ ?_) hR₁ hR₂ hR₂0 hy
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pairPow_le (by norm_num) j.1) hn0
    · refine nearMat_of_turn L hF h3 hB₃ hρ0 hρL hr hκ hQ hqQ hform
        (g := expField L (s • ψ) (smul_mem_all h.siteDir s))
        (fun x ↦ ⟨(s • ψ) x, smul_mem_all h.siteDir s x, rfl⟩) (fun x ↦ ?_)
        fun e ↦ (norm_moved_path_sub_one_le h hs hs'.1 hs'.2 e).trans hρ1
      refine (norm_expField_sub_one_le L _ _ x).trans ?_
      change ‖s • ψ x‖ ≤ σ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs'.2).trans (h.site x)

end Slope

/-! ## Section 5. The background of a coarse field near the unit through the lifts of its links -/

section Existence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- A sum of real numbers times vectors, where the numbers are bounded at the vectors that are not
    zero. -/
theorem norm_sum_smul_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} {A : ι → 𝓜} {a Q : ℝ}
    (ha : 0 ≤ a) (hA : ∀ i, ‖A i‖ ≤ a) (hf : ∀ i, A i = 0 ∨ |f i| ≤ g i) (hg : ∀ i, 0 ≤ g i)
    (hQ : ∑ i, g i ≤ Q) : ‖∑ i, f i • A i‖ ≤ a * Q := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (((Finset.mul_sum _ _ _).symm).trans_le (mul_le_mul_of_nonneg_left hQ ha)))
  rcases hf i with h | h
  · rw [h, smul_zero, norm_zero]
    exact mul_nonneg ha (hg i)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm a]
    exact mul_le_mul h (hA i) (norm_nonneg _) (hg i)

/-- The power weights of the corners of all the coarse links at one link of a chain. -/
theorem sum_chainPow_topCorner_le (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ) (j : ChainIdx N k m) :
    ∑ ℓ₀ : Link4D (N k), chainPow N k m (topCorner N k m ℓ₀.1) j ≤ 128 :=
  (sum_topCorner_le N hN k m
    (f := fun x ↦ pairPow 20 x (chainCorner N k m j)) fun x ↦ (pairPow_pos 20 _ _).le).trans
      (sum_pairPow_le (by norm_num) _)

/-- The number of the sum of the gauge functions of the lifts over the coarse links. -/
def siteNum (S₀ γ : ℝ) (m : ℕ) : ℝ := 8 * S₀ * m * 2 ^ m * (12 * (16 / (4 * γ)) ^ 4)

theorem siteNum_nonneg {S₀ : ℝ} (hS : 0 ≤ S₀) (γ : ℝ) (m : ℕ) : 0 ≤ siteNum S₀ γ m := by
  unfold siteNum
  positivity

/-- **EVERY COARSE FIELD NEAR THE UNIT HAS A BACKGROUND THROUGH A CHAIN OF BLOCK STEPS.** `V` is
    within `ρ` of the unit, below the radius of the logarithm, and the links where it is not the
    unit have their corners at the distance `D` of the frozen links off the trees. The sum over the
    coarse links of the lifts of the links in the tree gauge times the logarithm of `V`, cut off at
    the frozen links, is a direction of the chain whose exponential is a background, with numbers of
    the sharpnesses and the length of the chain alone:

    the size is `2 ρ (1 + 128 tailNum)`, the one of the site field `2 ρ siteNum`; the turned field
    is within `2 ρ smoothNum` of the unit up to the cut, and `smoothNum` falls with the length of
    the chain; the slope of the model is `256 ρ tailNum chainRow exp (- treeRate D)`. -/
theorem exists_backDir {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {amin amax : ℝ} {bSeq : ℕ → ℝ}
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m : ℕ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) (hm : 1 ≤ m) (hkm : k + m ≤ r) {κ : ℝ}
    (hκ : 0 < κ) {V : Link4D (scaleBox4D k Nc) → carrierRange L} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < expSurjDelta L) (hV : ∀ ℓ, ‖(V ℓ).1.1 - 1‖ ≤ ρ) {D : ℝ}
    (hD : ∀ ℓ₀, V ℓ₀ ≠ 1 → ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
        D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)) :
    ∃ (X : (Link4D (scaleBox4D k Nc) → 𝓜) × (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜))
      (ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜),
      BackDir L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) V X ψ
        (2 * ρ * (1 + 128 * tailNum amin amax m))
        (2 * ρ * siteNum √(chainConst amin amax) (liftRate amin amax) m)
        (2 * ρ * (smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m +
          128 * (tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)))))
        (2 * ρ * (128 * (tailNum amin amax m * chainRow amin amax m *
          Real.exp (-(treeRate amin amax m * D))))) := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hT0 := tailNum_nonneg h0 h01 m
  have hr0 : 0 ≤ chainRow amin amax m := (chainRow_pos h0 h01 m).le
  have hS0 := Real.sqrt_nonneg (chainConst amin amax)
  have hγ := liftRate_pos h0 h01
  have hγ1 := liftRate_le h0 h01
  have hN : ∀ j μ, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ := fun _ _ ↦ rfl
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have ha0 : 0 ≤ 2 * ρ := mul_nonneg zero_le_two hρ0
  -- the logarithm of the coarse field
  obtain ⟨A, hA, hAρ, hA0, hAe⟩ := exists_log_of_near_unit L (U := V) (B := {ℓ | V ℓ ≠ 1}) hρ0 hρ
    (fun ℓ _ ↦ by
      rw [← ringNorm_eq_frobNorm]
      exact hV ℓ) fun ℓ hℓ ↦ by_contra fun hne ↦ hℓ hne
  have hAn : ∀ ℓ, ‖A ℓ‖ ≤ 2 * ρ := fun ℓ ↦ by
    rw [ringNorm_eq_frobNorm]
    exact hAρ ℓ
  have hA1 : ∀ ℓ, A ℓ ≠ 0 → V ℓ ≠ 1 := fun ℓ hℓ hv ↦ hℓ (hA0 ℓ fun hmem ↦ hmem hv)
  -- the lifts of the coarse links
  have ex := fun ℓ₀ : Link4D (scaleBox4D k Nc) ↦ exists_treeLift_sup (scaleBox4D_add Nc k)
    (J := r - k) (by omega) h0 hb ℓ₀
  choose hh v χ cc t hsup using ex
  have hcc : ∀ ℓ₀, cc ℓ₀ m = topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1 := fun ℓ₀ ↦
    corner_eq_topCorner (N := fun j ↦ scaleBox4D j Nc) (t ℓ₀) m
  obtain ⟨w, hw⟩ : ∃ w : Link4D (scaleBox4D k Nc) →
      ChainIdx (fun j ↦ scaleBox4D j Nc) k m → ℝ, w = fun ℓ₀ ↦
    chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v ℓ₀ i + latticeGrad4D (χ ℓ₀ i)) m := ⟨_, rfl⟩
  -- the bounds of the lifts on the links of the chain
  have w1 : ∀ ℓ₀ j, |w ℓ₀ j| ≤ tailNum amin amax m * chainPow (fun j ↦ scaleBox4D j Nc) k m
      (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun ℓ₀ j ↦ by
    rw [hw]
    exact (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ (t ℓ₀) (D := 0)
      (fun i _ _ ↦ Nat.cast_nonneg _) (A ℓ₀)).1 j
  have w2 : ∀ ℓ₀, A ℓ₀ ≠ 0 → ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, |w ℓ₀ j| ≤
      tailNum amin amax m * E * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun ℓ₀ hℓ j hj ↦ by
    rw [hw, hE]
    exact (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ (t ℓ₀)
      (hD ℓ₀ (hA1 ℓ₀ hℓ)) (A ℓ₀)).2.1 j hj
  have sumPow : ∀ (Q : ℝ), 0 ≤ Q → ∀ j, ∑ ℓ₀ : Link4D (scaleBox4D k Nc),
      Q * chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j ≤ 128 * Q := fun Q hQ j ↦ by
    rw [← Finset.mul_sum, mul_comm 128 Q]
    exact mul_le_mul_of_nonneg_left
      (sum_chainPow_topCorner_le (fun j ↦ scaleBox4D j Nc) hN k m j) hQ
  have pow0 : ∀ (ℓ₀ : Link4D (scaleBox4D k Nc)) j, 0 ≤ chainPow (fun j ↦ scaleBox4D j Nc) k m
      (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := fun ℓ₀ j ↦
    (chainPow_pos (fun j ↦ scaleBox4D j Nc) k m _ j).le
  -- the direction and the site field
  obtain ⟨Z, hZ⟩ : ∃ Z : Link4D (scaleBox4D k Nc) → ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
    Z = fun ℓ₀ j ↦ if j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m then 0 else
      w ℓ₀ j • A ℓ₀ := ⟨_, rfl⟩
  have Zin : ∀ ℓ₀, ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, Z ℓ₀ j = 0 :=
    fun ℓ₀ j hj ↦ by
      rw [hZ]
      change (if j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m then (0 : 𝓜) else
        w ℓ₀ j • A ℓ₀) = 0
      simp only [hj, ↓reduceIte]
  have Zout : ∀ ℓ₀, ∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, Z ℓ₀ j = w ℓ₀ j • A ℓ₀ :=
    fun ℓ₀ j hj ↦ by
      rw [hZ]
      change (if j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m then (0 : 𝓜) else
        w ℓ₀ j • A ℓ₀) = w ℓ₀ j • A ℓ₀
      simp only [hj, ↓reduceIte]
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
    X₂ = fun j ↦ ∑ ℓ₀, Z ℓ₀ j := ⟨_, rfl⟩
  have Xin : ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, X₂ j = 0 := fun j hj ↦ by
    rw [hX₂]
    exact Finset.sum_eq_zero fun ℓ₀ _ ↦ Zin ℓ₀ j hj
  have Xout : ∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      X₂ j = ∑ ℓ₀, w ℓ₀ j • A ℓ₀ := fun j hj ↦ by
    rw [hX₂]
    exact Finset.sum_congr rfl fun ℓ₀ _ ↦ Zout ℓ₀ j hj
  have hwA : ∀ j, ‖∑ ℓ₀, w ℓ₀ j • A ℓ₀‖ ≤ 2 * ρ * (128 * tailNum amin amax m) := fun j ↦
    norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ Or.inr (w1 ℓ₀ j))
      (fun ℓ₀ ↦ mul_nonneg hT0 (pow0 ℓ₀ j)) (sumPow _ hT0 j)
  have hcutA : ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      ‖∑ ℓ₀, w ℓ₀ j • A ℓ₀‖ ≤ 2 * ρ * (128 * (tailNum amin amax m * E)) := fun j hj ↦
    norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ by
      by_cases hℓ : A ℓ₀ = 0
      · exact Or.inl hℓ
      · exact Or.inr (w2 ℓ₀ hℓ j hj))
      (fun ℓ₀ ↦ mul_nonneg (mul_nonneg hT0 hE0.le) (pow0 ℓ₀ j))
      (sumPow _ (mul_nonneg hT0 hE0.le) j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Site4D (scaleBox4D (k + m) Nc) → 𝓜,
    ψ = fun y ↦ ∑ ℓ₀, χ ℓ₀ m y • A ℓ₀ := ⟨_, rfl⟩
  have hmJ : m ≤ r - k := by omega
  -- the sum of the smooth parts of the lifts
  have hsm : ∀ e : Link4D (scaleBox4D (k + m) Nc), ‖∑ ℓ₀, v ℓ₀ m e • A ℓ₀‖ ≤
      2 * ρ * smoothNum √(chainConst amin amax) (liftRate amin amax) (supNum amin amax) m :=
    fun e ↦ norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ Or.inr le_rfl) (fun ℓ₀ ↦ abs_nonneg _)
      (sum_abs_smooth_le (fun j ↦ scaleBox4D j Nc) hN hm hS0 hγ (supNum_nonneg h0 h01)
        (x := e.1) (fun ℓ₀ ↦ hsup ℓ₀ m hmJ e) fun ℓ₀ ↦ by
          have k1 := (t ℓ₀).tail m hmJ e
          rwa [hcc] at k1)
  -- the finest field of the direction against the sum of the lifts
  have hlast : ∀ e : Link4D (scaleBox4D (k + m) Nc),
      ‖lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂) e -
        ∑ ℓ₀, (v ℓ₀ m e + latticeGrad4D (χ ℓ₀ m) e) • A ℓ₀‖ ≤
          2 * ρ * (128 * (tailNum amin amax m * E)) := by
    clear hψ hsm hmJ Zin Zout hZ hX₂ w1 w2 sumPow pow0 hcc hwA
    cases m with
    | zero => exact absurd hm (by omega)
    | succ m =>
      intro e
      have k1 : ∑ ℓ₀, (v ℓ₀ (m + 1) e + latticeGrad4D (χ ℓ₀ (m + 1)) e) • A ℓ₀ =
          ∑ ℓ₀, w ℓ₀ (Sum.inr e) • A ℓ₀ := by
        rw [hw]
        rfl
      rw [k1]
      change ‖X₂ (Sum.inr e) - ∑ ℓ₀, w ℓ₀ (Sum.inr e) • A ℓ₀‖ ≤ _
      by_cases hj : (Sum.inr e : ChainIdx (fun j ↦ scaleBox4D j Nc) k (m + 1)) ∈
          chainFrozen (fun j ↦ scaleBox4D j Nc) S k (m + 1)
      · rw [Xin _ hj, zero_sub, norm_neg]
        exact hcutA _ hj
      · rw [Xout _ hj, sub_self, norm_zero]
        exact mul_nonneg ha0 (mul_nonneg (by norm_num) (mul_nonneg hT0 hE0.le))
  rw [← hE]
  refine ⟨(A, X₂), ψ, ?_⟩
  exact
    { dir := ⟨hA, fun j ↦ by
        by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
        · change X₂ j ∈ 𝔤
          rw [Xin j hj]
          exact Submodule.zero_mem _
        · change X₂ j ∈ 𝔤
          rw [Xout j hj]
          exact Submodule.sum_mem _ fun ℓ₀ _ ↦ Submodule.smul_mem _ _ (hA ℓ₀)⟩
      siteDir := fun x ↦ by
        rw [hψ]
        exact Submodule.sum_mem _ fun ℓ₀ _ ↦ Submodule.smul_mem _ _ (hA ℓ₀)
      sizeNonneg := by positivity
      siteNonneg := mul_nonneg ha0 (siteNum_nonneg hS0 _ m)
      nearNonneg := by
        have k1 := (norm_nonneg _).trans (hsm (Classical.arbitrary _))
        have k2 : 0 ≤ 2 * ρ * (128 * (tailNum amin amax m * E)) := by positivity
        rw [mul_add]
        exact add_nonneg k1 k2
      coarse := fun ℓ ↦ congrFun hAe ℓ
      held := Xin
      sizeCoarse := fun ℓ ↦ (hAn ℓ).trans (by
        have k1 : 0 ≤ 2 * ρ * (128 * tailNum amin amax m) := by positivity
        linarith)
      sizeFine := fun j ↦ by
        have k1 : 0 ≤ 2 * ρ * (128 * tailNum amin amax m) := by positivity
        change ‖X₂ j‖ ≤ _
        by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
        · rw [Xin j hj, norm_zero]
          linarith
        · rw [Xout j hj]
          linarith [hwA j]
      site := fun x ↦ by
        rw [hψ]
        refine norm_sum_smul_le L ha0 hAn (fun ℓ₀ ↦ Or.inr le_rfl) (fun ℓ₀ ↦ abs_nonneg _) ?_
        refine sum_abs_tail_le (fun j ↦ scaleBox4D j Nc) hN hγ hγ1 (by positivity) (x := x)
          fun ℓ₀ ↦ ?_
        have k1 := (t ℓ₀).gauge m hmJ x
        rwa [hcc] at k1
      near := fun e ↦ by
        have k1 : ψ e.1 + lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂) e -
            ψ (shiftSite4D e.1 e.2) = ∑ ℓ₀, v ℓ₀ m e • A ℓ₀ +
              (lastCLM (fun j ↦ scaleBox4D j Nc) k m (A, X₂) e -
                ∑ ℓ₀, (v ℓ₀ m e + latticeGrad4D (χ ℓ₀ m) e) • A ℓ₀) := by
          have k2 : ∑ ℓ₀, (v ℓ₀ m e + latticeGrad4D (χ ℓ₀ m) e) • A ℓ₀ =
              ∑ ℓ₀, v ℓ₀ m e • A ℓ₀ + (ψ (shiftSite4D e.1 e.2) - ψ e.1) := by
            rw [hψ]
            change _ = _ + (∑ ℓ₀, χ ℓ₀ m (shiftSite4D e.1 e.2) • A ℓ₀ -
              ∑ ℓ₀, χ ℓ₀ m e.1 • A ℓ₀)
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ℓ₀ _ ↦ ?_
            rw [add_smul, ← sub_smul]
            rfl
          rw [k2]
          abel
        rw [k1]
        refine (norm_add_le _ _).trans ((add_le_add (hsm e) (hlast e)).trans (le_of_eq ?_))
        ring
      model := fun y hy ↦ by
        have hX : ((A, X₂) : (Link4D (scaleBox4D k Nc) → 𝓜) ×
            (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜)) =
              ∑ ℓ₀, (atLink ℓ₀ (A ℓ₀), Z ℓ₀) := by
          refine Prod.ext ?_ ?_
          · rw [Prod.fst_sum]
            exact (sum_atLink A).symm
          · rw [Prod.snd_sum]
            funext j
            rw [Finset.sum_apply]
            change X₂ j = _
            rw [hX₂]
        rw [hX, map_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hQ0 : 0 ≤ κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ)) := by
          positivity
        have one : ∀ ℓ₀, |chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
            (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
            ((0 : Link4D (scaleBox4D k Nc) → 𝓜), y) (atLink ℓ₀ (A ℓ₀), Z ℓ₀)| ≤
              ∑ j, κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ)) *
                chainPow (fun j ↦ scaleBox4D j Nc) k m
                  (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j * ‖y j‖ := fun ℓ₀ ↦ by
          by_cases hℓ : A ℓ₀ = 0
          · have k1 : ((atLink ℓ₀ (A ℓ₀), Z ℓ₀) : (Link4D (scaleBox4D k Nc) → 𝓜) ×
                (ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜)) = 0 := by
              refine Prod.ext ?_ (funext fun j ↦ ?_)
              · rw [hℓ]
                exact Pi.single_zero ℓ₀
              · by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
                · exact Zin ℓ₀ j hj
                · refine (Zout ℓ₀ j hj).trans ?_
                  rw [hℓ, smul_zero]
                  rfl
            rw [k1, map_zero, abs_zero]
            exact Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg hQ0 (pow0 ℓ₀ j)) (norm_nonneg _)
          · have k1 := (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ (t ℓ₀)
              (hD ℓ₀ (hA1 ℓ₀ hℓ)) (A ℓ₀)).2.2 (Z ℓ₀) (Zin ℓ₀) (fun i hi ↦ by
                rw [Zout ℓ₀ i hi, hw]) y
            rw [← hE] at k1
            refine k1.trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAn ℓ₀) ?_) hκ.le)
                (pow0 ℓ₀ j)) (norm_nonneg _)
            positivity
        refine (Finset.sum_le_sum fun ℓ₀ _ ↦ one ℓ₀).trans ?_
        rw [Finset.sum_comm]
        have col : ∀ j, ∑ ℓ₀ : Link4D (scaleBox4D k Nc),
            κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ)) *
              chainPow (fun j ↦ scaleBox4D j Nc) k m
                (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j * ‖y j‖ ≤
                128 * (κ * (tailNum amin amax m * chainRow amin amax m * E * (2 * ρ))) *
                  ‖y j‖ := fun j ↦ by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sumPow _ hQ0 j) (norm_nonneg _)
        refine (Finset.sum_le_sum fun j _ ↦ col j).trans (le_of_eq ?_)
        rw [← Finset.mul_sum]
        ring }

end Existence

end

end Aperanton.BackgroundOfACoarseFieldThroughAChainOfBlockStepsAndTheSlopeOfItsPotential4D
