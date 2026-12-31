/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
import Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
/-!
# The kernels of a chain of block steps in square norms, in the tree form and at every field

Namespace
`Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`ChainIdx`, `chainKernel` (root 2762): the links of a chain of `m` block steps and the kernels of
its steps; `kernelLog`, `kernelSize` (root 2793): the logarithm of the kernel of one coarse link
and the size of a pair of directions at it; `chainCub`, `initCLM`, `stepCLM`, `lastCLM`,
`chainPoint` (root 2794): the products of three sizes over the steps and the parts of a direction;
`pairPow`, `treeW` (root 2804): the power weight of two places and the tree form of three;
`BoundThree` (root 2688): the local bound of the third order at one link.

## What it proves

1. `StepLink`, `dirSize`: the coarse links of the steps of a chain and THE SIZES OF A DIRECTION AT
   THEM, so that a product over the steps is one sum (`chainCub_eq_sum`).
   `sum_dirSize_sq_add_le`, `sum_dirSize_add_le`: with the field of the finest level counted twice
   and once more, the sum of the squares of the sizes at all the steps is at most `58982402` times
   the sum of the squares of the norms of the direction (`dirSq`), and the sum of the sizes at
   most `15361` times the sum of the norms (`dirSum`): both numbers are free of the number of the
   steps and of the box. `chainCub_le_roots`: the products of three sizes over the steps are at
   most `7681 ^ 3` times the three square norms.
2. `abs_rightDers_kernelLog_crude`, `abs_rightDers_chainKernel_crude`,
   `abs_rightDers_chainKernel_le_dirSum`: THE KERNELS OF A CHAIN AT EVERY FIELD OF THE GROUP: the
   derivatives of the orders one, two and three are at most `2 crudeNum A` times the products of
   the sizes, summed over the steps; `crudeNum A = A + 3 A ^ 2 + 4 A ^ 3`, `A` the number of the
   trace times the sharpness.
3. `TailDir N k m B p z`: a direction of a chain under the power weight of a place `p` of the finest
   lattice with the size `B`. `dirSum_le_of_tail`, `sqrt_dirSq_le_of_tail`: its two norms are at
   most `B tailSum m`, `tailSum m = 128 (m + 1)`. `dirSize_le_weight`: its size at a coarse link of
   a step under a weight that changes little over a block of `m` steps.
   `chainCub_le_treeW`: THE KERNELS OF A CHAIN ALONG THREE DIRECTIONS UNDER THE POWER WEIGHTS OF
   THREE PLACES READ THE TREE FORM OF THE PLACES, with the number `cubNum m` of the number of the
   steps alone.
4. `sum_treeW_mul_le_roots`, `abs_rightDers_three_le_sq`: THE TREE FORM SUMMED AGAINST THREE
   PROFILES IN SQUARE NORMS is at most `49152` times the three square norms, so a function with the
   local bound of the third order in the tree form has its third derivative bounded in square
   norms with a number free of the box.

## The row

Root 2794 holds the second derivative of the potential of a chain near the unit field against its
model; root 2759 takes, for the derivatives of a free energy near the minimum of its potential, a
bound of the third derivative of the potential in the square norms near the point and a bound at
every configuration. Here are both numbers for a chain of any number of steps: the square norms
count every fine link a number of times free of the depth, because a sum over all the steps counts
the field of one level by its own step and by the next one alone.

## The constants at the values the hypotheses force

`58982402 = 7680 ^ 2 + 2`, `7681 ^ 3 = 10 ^ 11.7`, `49152 = 3 · 128 ^ 2`: no hypothesis stands in
them. `cubNum m = (1921 (4 · 2 ^ m) ^ 20) ^ 3 (2 ^ 40 · 384 m)` (`pw_const.cjs` beside the module's
text in the working folder): `10 ^ 78.7` at `m = 1`, `10 ^ 278.4` at `m = 12`, `10 ^ 68067` at
`m = 3765`, the number of steps of root 2804. AGAINST THE QUANTITY IT IS USED WITH: it multiplies
the largest sharpness of the steps and the three sizes `B`, and is the additive part of the third
order of the next level in units of the sharpness; the number of steps is held fixed, so it is one
number for all the levels.

## The controls

`m = 0`: no step, every sum over `StepLink` is empty, and both sides of the statements on the sizes
read the coarse field alone. Three equal places in `chainCub_le_treeW`: `treeW = 3`. `A = 0`: the
kernels are constant and `crudeNum 0 = 0`.

## The field it works towards

The member `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
section 24.83) at every level, with constants free of the level: the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root
2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`StepLink`; `stepLinkFintype`; `rateOfStep`; `rateOfStep_le`; `sum_stepLink_succ`; `dirSize`;
`dirSize_nonneg`; `chainCub_eq_sum`; `coarseSize_sq_le`; `sum_coarseSize_sq_le`;
`sum_coarseSize_le`; `dirSq`; `dirSum`; `dirSq_nonneg`; `dirSum_nonneg`; `dirSq_succ`;
`dirSum_succ`; `sum_dirSize_sq_add_le`; `sum_dirSize_add_le`; `sum_last_sq_le`; `sum_last_le`;
`sum_dirSize_sq_le`; `sum_dirSize_le`; `sqrt_sum_dirSize_sq_le`; `dirSize_le_root`;
`chainCub_le_roots`; `crudeNum`; `crudeNum_nonneg`; `le_crudeNum`; `crudeNum_mono`;
`list_prod_nonneg_of`; `sum_list_prod_le`; `list_prod_le_of_le`; `prod_coarseSize_snd_le`;
`varSize_zero_right`; `abs_rightDers_linkFree_crude`; `abs_rightDers_linkFree_list`;
`abs_rightDers_kernelLog_crude`; `abs_rightDers_chainKernel_crude`;
`abs_rightDers_chainKernel_le_dirSum`; `stepCorner`; `sum_dbl_link_le`; `sum_stepCorner_le`;
`sum_chainCorner_le`; `sum_topCorner_le`; `TailDir`; `tailSum`; `one_le_tailSum`;
`tailDir_last`; `dirSum_le_of_tail`; `sqrt_dirSq_le_of_tail`; `dirSize_le_weight`;
`pairPow_le_of_near`; `cubNum`; `cubNum_nonneg`; `chainCub_le_treeW`;
`sum_sq_conv_pairPow_le`; `sum_tree_star_le`; `sum_treeW_mul_le_roots`;
`abs_rightDers_three_le_sq`.

## The domain of the statements

Every family of lattices whose sides double from level to level; every compact connected simple Lie
group of matrices, for the statements on the kernels; every number of steps and every sharpness.
-/

set_option autoImplicit false

namespace Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D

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
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_symm siteInfDist_triangle)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn continuous_unitOn)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (BoundThree)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (linkExponent joinCLM linkFree matrixHom unitaryHom_matrixHom abs_rightDers_paramFree_le)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainKernel)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (coarseSize coarseSize_nonneg kernelSize kernelSize_nonneg coarseSize_le_kernelSize kernelLog
    rightDers_kernelLog abs_rightDers_pairExponent_le linkFree_eq_paramFree varPot
    contDiff_varPot abs_rightDers_varPot_le varSize varSize_eq traceSize traceSize_nonneg)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (topCorner)
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_pos pairPow_symm treeW treeW_pos sum_pairPow_le star_le_treeW
    abs_rightDers_three_le_treeSum)

/-! ## Section 1. The coarse links of the steps of a chain, and the sizes of a direction there -/

section Steps

variable (N : ℕ → Fin 4 → ℕ)

/-- **The coarse links of the `m` steps of a chain below the level `k`**: the links of the levels
    `k, …, k + m - 1`, those of the last step last. -/
def StepLink (k : ℕ) : ℕ → Type
  | 0 => Empty
  | m + 1 => StepLink k m ⊕ Link4D (N (k + m))

/-- The weight of a step, read at its coarse links. -/
def rateOfStep (R : ℕ → ℝ) (k : ℕ) : (m : ℕ) → StepLink N k m → ℝ
  | 0 => fun p ↦ Empty.elim p
  | m + 1 => Sum.elim (rateOfStep R k m) fun _ ↦ R (k + m)

theorem rateOfStep_le {R : ℕ → ℝ} {Rmax : ℝ} (hR : ∀ j, R j ≤ Rmax) (k : ℕ) :
    ∀ (m : ℕ) (p : StepLink N k m), rateOfStep N R k m p ≤ Rmax := by
  intro m
  induction m with
  | zero => exact fun p ↦ Empty.elim p
  | succ m ih =>
    rintro (p | ℓ)
    · exact ih p
    · exact hR _

variable [∀ k μ, NeZero (N k μ)]

instance stepLinkFintype (k : ℕ) : (m : ℕ) → Fintype (StepLink N k m)
  | 0 => inferInstanceAs (Fintype Empty)
  | m + 1 =>
    letI := stepLinkFintype k m
    inferInstanceAs (Fintype (StepLink N k m ⊕ Link4D (N (k + m))))

/-- A sum over the coarse links of the steps, the last step apart. -/
theorem sum_stepLink_succ (k m : ℕ) (F : StepLink N k (m + 1) → ℝ) :
    ∑ p, F p = ∑ p : StepLink N k m, F (Sum.inl p) + ∑ ℓ : Link4D (N (k + m)), F (Sum.inr ℓ) :=
  Fintype.sum_sum_type F

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

/-- **The sizes of a direction of a chain at the coarse links of its steps.** -/
def dirSize (k : ℕ) : (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) → StepLink N k m → ℝ
  | 0 => fun _ p ↦ Empty.elim p
  | m + 1 => fun z ↦ Sum.elim (dirSize k m (initCLM N k m z)) fun ℓ ↦
      kernelSize ℓ (stepCLM N k m z)

theorem dirSize_nonneg (k : ℕ) :
    ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) (p : StepLink N k m),
      0 ≤ dirSize N k m z p := by
  intro m
  induction m with
  | zero => exact fun z p ↦ Empty.elim p
  | succ m ih =>
    rintro z (p | ℓ)
    · exact ih _ p
    · exact kernelSize_nonneg ℓ _

/-- The sum of the products of the sizes of three directions, as one sum over the steps. -/
theorem chainCub_eq_sum (R : ℕ → ℝ) (k : ℕ) :
    ∀ (m : ℕ) (z w v : (Link4D (N k) → M) × (ChainIdx N k m → M)), chainCub N R k m z w v =
      ∑ p, rateOfStep N R k m p *
        (dirSize N k m z p * (dirSize N k m w p * dirSize N k m v p)) := by
  intro m
  induction m with
  | zero => exact fun z w v ↦ (Finset.sum_eq_zero fun p _ ↦ Empty.elim p).symm
  | succ m ih =>
    intro z w v
    refine Eq.trans ?_ (sum_stepLink_succ N k m _).symm
    change chainCub N R k m (initCLM N k m z) (initCLM N k m w) (initCLM N k m v) +
      R (k + m) * ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) *
        (kernelSize ℓ (stepCLM N k m w) * kernelSize ℓ (stepCLM N k m v)) = _
    rw [ih, Finset.mul_sum]
    rfl

end Steps

/-! ## Section 2. The sizes in square norms -/

section Readings

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {M : Type*} [NormedRing M] [StarRing M]

/-- The square of the size of a fine field at a coarse link, through the squares of its norms at the
    readings of the paths. -/
theorem coarseSize_sq_le (X : Link4D Nf → M) (ℓ : Link4D Nc) :
    coarseSize X ℓ ^ 2 ≤ 1920 * ∑ e, pathCount M ℓ e * ‖X e‖ ^ 2 := by
  rw [coarseSize_eq_sum]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Link4D Nf))
    (r := fun e ↦ pathCount M ℓ e * ‖X e‖) (f := fun e ↦ pathCount M ℓ e)
    (g := fun e ↦ pathCount M ℓ e * ‖X e‖ ^ 2) (fun e _ ↦ pathCount_nonneg ℓ e)
    (fun e _ ↦ mul_nonneg (pathCount_nonneg ℓ e) (sq_nonneg _))
    (fun e _ ↦ le_of_eq (by ring))
  refine h.trans (mul_le_mul_of_nonneg_right (sum_pathCount_row_le ℓ) ?_)
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (pathCount_nonneg ℓ e) (sq_nonneg _)

variable [∀ μ, NeZero (Nc μ)]

/-- **The sizes of a fine field at the coarse links in the square norm.** -/
theorem sum_coarseSize_sq_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (X : Link4D Nf → M) :
    ∑ ℓ : Link4D Nc, coarseSize X ℓ ^ 2 ≤ 29491200 * ∑ e, ‖X e‖ ^ 2 := by
  refine (Finset.sum_le_sum fun ℓ _ ↦ coarseSize_sq_le X ℓ).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : ∑ e, ∑ ℓ : Link4D Nc, pathCount M ℓ e * ‖X e‖ ^ 2 ≤ 15360 * ∑ e, ‖X e‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_pathCount_col_le hNf e) (sq_nonneg _)
  linarith

/-- The sizes of a fine field at the coarse links in the sum of the norms. -/
theorem sum_coarseSize_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (X : Link4D Nf → M) :
    ∑ ℓ : Link4D Nc, coarseSize X ℓ ≤ 15360 * ∑ e, ‖X e‖ := by
  simp only [coarseSize_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_pathCount_col_le hNf e) (norm_nonneg _)

end Readings

section Squares

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M]

omit [NormedAlgebra ℝ M] [StarRing M] in
/-- **The sum of the squares of the norms of a direction of a chain.** -/
def dirSq (k m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) : ℝ :=
  ∑ ℓ, ‖z.1 ℓ‖ ^ 2 + ∑ i, ‖z.2 i‖ ^ 2

omit [NormedAlgebra ℝ M] [StarRing M] in
/-- **The sum of the norms of a direction of a chain.** -/
def dirSum (k m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) : ℝ :=
  ∑ ℓ, ‖z.1 ℓ‖ + ∑ i, ‖z.2 i‖

omit [NormedAlgebra ℝ M] [StarRing M] in
theorem dirSq_nonneg (k m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    0 ≤ dirSq N k m z :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [NormedAlgebra ℝ M] [StarRing M] in
theorem dirSum_nonneg (k m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    0 ≤ dirSum N k m z :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

omit [StarRing M] in
theorem dirSq_succ (k m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    dirSq N k (m + 1) z = dirSq N k m (initCLM N k m z) +
      ∑ e : Link4D (N (k + m + 1)), ‖z.2 (Sum.inr e)‖ ^ 2 :=
  (congrArg (∑ ℓ, ‖z.1 ℓ‖ ^ 2 + ·) (sum_chain_succ N k m fun i ↦ ‖z.2 i‖ ^ 2)).trans
    (add_assoc _ _ _).symm

omit [StarRing M] in
theorem dirSum_succ (k m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    dirSum N k (m + 1) z = dirSum N k m (initCLM N k m z) +
      ∑ e : Link4D (N (k + m + 1)), ‖z.2 (Sum.inr e)‖ :=
  (congrArg (∑ ℓ, ‖z.1 ℓ‖ + ·) (sum_chain_succ N k m fun i ↦ ‖z.2 i‖)).trans
    (add_assoc _ _ _).symm

/-- **THE SIZES OF A DIRECTION AT ALL THE STEPS IN THE SQUARE NORM**, with the field of the finest
    level counted twice: a number free of the steps and of the box. -/
theorem sum_dirSize_sq_add_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)),
      ∑ p, dirSize N k m z p ^ 2 + 2 * ∑ e, ‖lastCLM N k m z e‖ ^ 2 ≤ 58982402 * dirSq N k m z := by
  intro m
  induction m with
  | zero =>
    intro z
    have h1 : ∑ p, dirSize N k 0 z p ^ 2 = 0 := Finset.sum_eq_zero fun p _ ↦ Empty.elim p
    have h2 : dirSq N k 0 z = ∑ ℓ, ‖z.1 ℓ‖ ^ 2 :=
      (congrArg (∑ ℓ, ‖z.1 ℓ‖ ^ 2 + ·) (Finset.sum_eq_zero fun i _ ↦ Empty.elim i)).trans
        (add_zero _)
    have h3 : ∑ e, ‖lastCLM N k 0 z e‖ ^ 2 = ∑ ℓ, ‖z.1 ℓ‖ ^ 2 := rfl
    have h4 : 0 ≤ ∑ ℓ, ‖z.1 ℓ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [h1, h2, h3]
    linarith
  | succ m ih =>
    intro z
    have h1 := ih (initCLM N k m z)
    have h2 := sum_coarseSize_sq_le (hN (k + m)) fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)
    have h3 : ∑ p, dirSize N k (m + 1) z p ^ 2 = ∑ p, dirSize N k m (initCLM N k m z) p ^ 2 +
        ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) ^ 2 :=
      sum_stepLink_succ N k m _
    have h4 : ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) ^ 2 ≤
        2 * ∑ ℓ : Link4D (N (k + m)),
          coarseSize (fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)) ℓ ^ 2 +
        2 * ∑ ℓ, ‖lastCLM N k m (initCLM N k m z) ℓ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      change (coarseSize (fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)) ℓ +
        ‖lastCLM N k m (initCLM N k m z) ℓ‖) ^ 2 ≤ _
      nlinarith [sq_nonneg (coarseSize (fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)) ℓ -
        ‖lastCLM N k m (initCLM N k m z) ℓ‖)]
    have h5 : ∑ e, ‖lastCLM N k (m + 1) z e‖ ^ 2 =
        ∑ e : Link4D (N (k + m + 1)), ‖z.2 (Sum.inr e)‖ ^ 2 := rfl
    rw [h3, h5, dirSq_succ]
    linarith

/-- The same in the sum of the norms, with the field of the finest level counted once more. -/
theorem sum_dirSize_add_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)),
      ∑ p, dirSize N k m z p + ∑ e, ‖lastCLM N k m z e‖ ≤ 15361 * dirSum N k m z := by
  intro m
  induction m with
  | zero =>
    intro z
    have h1 : ∑ p, dirSize N k 0 z p = 0 := Finset.sum_eq_zero fun p _ ↦ Empty.elim p
    have h2 : dirSum N k 0 z = ∑ ℓ, ‖z.1 ℓ‖ :=
      (congrArg (∑ ℓ, ‖z.1 ℓ‖ + ·) (Finset.sum_eq_zero fun i _ ↦ Empty.elim i)).trans
        (add_zero _)
    have h3 : ∑ e, ‖lastCLM N k 0 z e‖ = ∑ ℓ, ‖z.1 ℓ‖ := rfl
    have h4 : 0 ≤ ∑ ℓ, ‖z.1 ℓ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [h1, h2, h3]
    linarith
  | succ m ih =>
    intro z
    have h1 := ih (initCLM N k m z)
    have h2 := sum_coarseSize_le (hN (k + m)) fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)
    have h3 : ∑ p, dirSize N k (m + 1) z p = ∑ p, dirSize N k m (initCLM N k m z) p +
        ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) := sum_stepLink_succ N k m _
    have h4 : ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) =
        ∑ ℓ : Link4D (N (k + m)),
          coarseSize (fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)) ℓ +
        ∑ ℓ, ‖lastCLM N k m (initCLM N k m z) ℓ‖ := Finset.sum_add_distrib
    have h5 : ∑ e, ‖lastCLM N k (m + 1) z e‖ =
        ∑ e : Link4D (N (k + m + 1)), ‖z.2 (Sum.inr e)‖ := rfl
    rw [h3, h4, h5, dirSum_succ]
    linarith

omit [StarRing M] in
/-- The field of the finest level of a direction in the square norm. -/
theorem sum_last_sq_le (k : ℕ) : ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)),
    ∑ e, ‖lastCLM N k m z e‖ ^ 2 ≤ dirSq N k m z := by
  intro m z
  cases m with
  | zero =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  | succ m =>
    rw [dirSq_succ]
    exact le_add_of_nonneg_left (dirSq_nonneg N k m _)

omit [StarRing M] in
/-- The field of the finest level of a direction in the sum of the norms. -/
theorem sum_last_le (k : ℕ) : ∀ (m : ℕ) (z : (Link4D (N k) → M) × (ChainIdx N k m → M)),
    ∑ e, ‖lastCLM N k m z e‖ ≤ dirSum N k m z := by
  intro m z
  cases m with
  | zero =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  | succ m =>
    rw [dirSum_succ]
    exact le_add_of_nonneg_left (dirSum_nonneg N k m _)

theorem sum_dirSize_sq_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    ∑ p, dirSize N k m z p ^ 2 ≤ 58982402 * dirSq N k m z := by
  have h1 := sum_dirSize_sq_add_le N hN k m z
  have h2 : 0 ≤ ∑ e, ‖lastCLM N k m z e‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

theorem sum_dirSize_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    ∑ p, dirSize N k m z p ≤ 15361 * dirSum N k m z := by
  have h1 := sum_dirSize_add_le N hN k m z
  have h2 : 0 ≤ ∑ e, ‖lastCLM N k m z e‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

/-- The root of the sum of the squares of the sizes. -/
theorem sqrt_sum_dirSize_sq_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    √(∑ p, dirSize N k m z p ^ 2) ≤ 7681 * √(dirSq N k m z) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (sum_dirSize_sq_le N hN k m z).trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (dirSq_nonneg N k m z)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (dirSq_nonneg N k m z)

theorem dirSize_le_root (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) (p : StepLink N k m) :
    dirSize N k m z p ≤ 7681 * √(dirSq N k m z) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (sqrt_sum_dirSize_sq_le N hN k m z)
  exact Finset.single_le_sum (f := fun p ↦ dirSize N k m z p ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ p)

/-- **THE PRODUCTS OF THE SIZES OF THREE DIRECTIONS OVER THE STEPS, IN SQUARE NORMS**: a number free
    of the steps and of the box. -/
theorem chainCub_le_roots (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {R : ℕ → ℝ} {Rmax : ℝ}
    (hR : ∀ j, R j ≤ Rmax) (hR0 : 0 ≤ Rmax) (k m : ℕ)
    (z w v : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    chainCub N R k m z w v ≤
      Rmax * (7681 ^ 3 * (√(dirSq N k m z) * (√(dirSq N k m w) * √(dirSq N k m v)))) := by
  rw [chainCub_eq_sum]
  have hz := dirSize_nonneg N k m z
  have hw := dirSize_nonneg N k m w
  have hv := dirSize_nonneg N k m v
  have h1 : ∀ p, rateOfStep N R k m p *
      (dirSize N k m z p * (dirSize N k m w p * dirSize N k m v p)) ≤
      Rmax * (7681 * √(dirSq N k m v)) * (dirSize N k m z p * dirSize N k m w p) := fun p ↦ by
    have a1 := mul_le_mul_of_nonneg_right (rateOfStep_le N hR k m p)
      (mul_nonneg (hz p) (mul_nonneg (hw p) (hv p)))
    have a2 := mul_le_mul_of_nonneg_left (dirSize_le_root N hN k m v p)
      (mul_nonneg hR0 (mul_nonneg (hz p) (hw p)))
    refine a1.trans (le_trans (le_of_eq ?_) (a2.trans (le_of_eq ?_))) <;> ring
  refine (Finset.sum_le_sum fun p _ ↦ h1 p).trans ?_
  rw [← Finset.mul_sum]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (dirSize N k m z) (dirSize N k m w)
  have h3 := mul_le_mul (sqrt_sum_dirSize_sq_le N hN k m z) (sqrt_sum_dirSize_sq_le N hN k m w)
    (Real.sqrt_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)).trans (le_of_eq ?_)
  ring

end Squares

/-! ## Section 3. The kernels of a chain at every field of the group -/

/-- The number of the bounds of the orders one, two and three at every field of the group: `A` is
    the number of the trace times the sharpness. -/
def crudeNum (A : ℝ) : ℝ := A + 3 * A ^ 2 + 4 * A ^ 3

theorem crudeNum_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ crudeNum A := by
  unfold crudeNum
  positivity

theorem le_crudeNum {A : ℝ} (hA : 0 ≤ A) : A ≤ crudeNum A := by
  have h : 0 ≤ 3 * A ^ 2 + 4 * A ^ 3 := by positivity
  unfold crudeNum
  linarith

theorem crudeNum_mono {A A' : ℝ} (hA : 0 ≤ A) (h : A ≤ A') : crudeNum A ≤ crudeNum A' := by
  have h2 := pow_le_pow_left₀ hA h 2
  have h3 := pow_le_pow_left₀ hA h 3
  unfold crudeNum
  linarith

section Lists

variable {P Z : Type*} [Fintype P]

theorem list_prod_nonneg_of (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) (l : List Z) :
    0 ≤ (l.map f).prod := by
  induction l with
  | nil => exact zero_le_one
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (hf z) ih

/-- A sum of products of nonnegative terms is at most the product of the sums. -/
theorem sum_list_prod_le (f : Z → P → ℝ) (hf : ∀ z p, 0 ≤ f z p) :
    ∀ l : List Z, l ≠ [] →
      ∑ p, (l.map fun z ↦ f z p).prod ≤ (l.map fun z ↦ ∑ p, f z p).prod := by
  intro l
  induction l with
  | nil => exact fun h ↦ absurd rfl h
  | cons z l ih =>
    intro _
    rcases l with _ | ⟨w, l⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, le_refl]
    · have h1 := ih (List.cons_ne_nil w l)
      have h2 : ∀ p, 0 ≤ ((w :: l).map fun z ↦ f z p).prod := fun p ↦
        list_prod_nonneg_of (fun z ↦ f z p) (fun z ↦ hf z p) (w :: l)
      have h3 : ∀ p, ((z :: w :: l).map fun z ↦ f z p).prod ≤
          f z p * ∑ q, ((w :: l).map fun z ↦ f z q).prod := fun p ↦ by
        rw [List.map_cons, List.prod_cons]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun q ↦ ((w :: l).map fun z ↦ f z q).prod) (fun q _ ↦ h2 q)
          (Finset.mem_univ p)) (hf z p)
      refine (Finset.sum_le_sum fun p _ ↦ h3 p).trans ?_
      rw [← Finset.sum_mul, List.map_cons, List.prod_cons]
      exact mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun p _ ↦ hf z p)

theorem list_prod_le_of_le (f g : Z → ℝ) (hf : ∀ z, 0 ≤ f z) (h : ∀ z, f z ≤ g z)
    (l : List Z) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact mul_le_mul (h z) ih (list_prod_nonneg_of f hf l) ((hf z).trans (h z))

/-- The sizes of the fine parts of a list of directions at a coarse link. -/
theorem prod_coarseSize_snd_le {Nc Nf : Fin 4 → ℕ} {M : Type*} [NormedRing M] [StarRing M]
    (ℓ : Link4D Nc) (l : List ((Link4D Nc → M) × (Link4D Nf → M))) :
    ((l.map Prod.snd).map fun W ↦ coarseSize W ℓ).prod ≤ (l.map (kernelSize ℓ)).prod ∧
      0 ≤ ((l.map Prod.snd).map fun W ↦ coarseSize W ℓ).prod := by
  have e1 : (l.map Prod.snd).map (fun W ↦ coarseSize W ℓ) =
      l.map fun z ↦ coarseSize z.2 ℓ := by
    rw [List.map_map]
    rfl
  rw [e1]
  constructor
  · exact list_prod_le_of_le (fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ coarseSize z.2 ℓ)
      (kernelSize ℓ) (fun z ↦ coarseSize_nonneg z.2 ℓ) (coarseSize_le_kernelSize ℓ) l
  · exact list_prod_nonneg_of (fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ coarseSize z.2 ℓ)
      (fun z ↦ coarseSize_nonneg z.2 ℓ) l

end Lists

section Crude

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "Rt" => reTraceCLM L.repDim

section OneLink

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem varSize_zero_right (ℓ : Link4D Nc) (X : Link4D Nf → 𝓜) :
    varSize ℓ (X, (0 : Unit → 𝓜)) = coarseSize X ℓ := by
  rw [varSize_eq]
  change coarseSize X ℓ + frobNorm (0 : 𝓜) = _
  rw [← ringNorm_eq_frobNorm, norm_zero, add_zero]

omit [∀ μ, NeZero (Nc μ)] in
/-- **THE NORMALISER OF ONE COARSE LINK AT EVERY FIELD OF THE GROUP**, orders one, two and three:
    from the zero lift, with the number `A` of the trace times the sharpness. -/
theorem abs_rightDers_linkFree_crude {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (U : Link4D Nf → carrierRange L) {A : ℝ} (hA : A = traceSize L * a)
    (X₁ X₂ X₃ : Link4D Nf → 𝓜) :
    |rightDers [X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
        A * coarseSize X₁ ℓ ∧
      |rightDers [X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
        (A + A ^ 2) * (coarseSize X₂ ℓ * coarseSize X₁ ℓ) ∧
      |rightDers [X₃, X₂, X₁] (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
        (A + 3 * A ^ 2 + 4 * A ^ 3) *
          (coarseSize X₃ ℓ * (coarseSize X₂ ℓ * coarseSize X₁ ℓ)) := by
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (traceSize_nonneg L) ha
  have hP : ContDiff ℝ ∞ (varPot (Nf := Nf) a Rt ℓ) := contDiff_varPot a Rt ℓ
  have hι := continuous_unitOn (∅ : Finset Unit) (unitaryHom_matrixHom L).cont
  have key : ∀ (l : List ((Link4D Nf → 𝓜) × (Unit → 𝓜))) (ξ : Unit → carrierRange L),
      |rightDers l (varPot a Rt ℓ) (carrierMatField L U, unitOn ∅ (matrixHom L) ξ)| ≤
        A * (l.map (varSize ℓ)).prod := fun l ξ ↦ by
    refine (abs_rightDers_varPot_le L ha ℓ l U ξ).trans (le_of_eq ?_)
    rw [hA, mul_assoc]
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = coarseSize X₁ ℓ := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = coarseSize X₂ ℓ := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s, s = coarseSize X₃ ℓ := ⟨_, rfl⟩
  have e₁ : varSize ℓ (X₁, (0 : Unit → 𝓜)) = s₁ := (varSize_zero_right L ℓ X₁).trans hs₁.symm
  have e₂ : varSize ℓ (X₂, (0 : Unit → 𝓜)) = s₂ := (varSize_zero_right L ℓ X₂).trans hs₂.symm
  have e₃ : varSize ℓ (X₃, (0 : Unit → 𝓜)) = s₃ := (varSize_zero_right L ℓ X₃).trans hs₃.symm
  have n₁ : 0 ≤ s₁ := by
    rw [hs₁]
    exact coarseSize_nonneg _ _
  have n₂ : 0 ≤ s₂ := by
    rw [hs₂]
    exact coarseSize_nonneg _ _
  have n₃ : 0 ≤ s₃ := by
    rw [hs₃]
    exact coarseSize_nonneg _ _
  have o1 : ∀ (X : Link4D Nf → 𝓜) (s : ℝ), varSize ℓ (X, (0 : Unit → 𝓜)) = s →
      ∀ ξ : Unit → carrierRange L, |rightDers [(X, (0 : Unit → 𝓜))] (varPot a Rt ℓ)
        (carrierMatField L U, unitOn ∅ (matrixHom L) ξ)| ≤ A * s := fun X s hs ξ ↦ by
    refine (key _ ξ).trans (le_of_eq ?_)
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hs, mul_one]
  have o2 : ∀ (X Y : Link4D Nf → 𝓜) (s t : ℝ), varSize ℓ (X, (0 : Unit → 𝓜)) = s →
      varSize ℓ (Y, (0 : Unit → 𝓜)) = t →
      ∀ ξ : Unit → carrierRange L, |rightDers [(X, (0 : Unit → 𝓜)), (Y, 0)] (varPot a Rt ℓ)
        (carrierMatField L U, unitOn ∅ (matrixHom L) ξ)| ≤ A * (s * t) :=
    fun X Y s t hs ht ξ ↦ by
      refine (key _ ξ).trans (le_of_eq ?_)
      rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
        List.prod_nil, hs, ht, mul_one]
  have o3 : ∀ ξ : Unit → carrierRange L,
      |rightDers [(X₃, (0 : Unit → 𝓜)), (X₂, 0), (X₁, 0)] (varPot a Rt ℓ)
        (carrierMatField L U, unitOn ∅ (matrixHom L) ξ)| ≤ A * (s₃ * (s₂ * s₁)) := fun ξ ↦ by
    refine (key _ ξ).trans (le_of_eq ?_)
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, e₁, e₂, e₃, mul_one]
  obtain ⟨k1, k2, k3⟩ := abs_rightDers_paramFree_le
    (Measure.pi fun _ : Unit ↦ probHaar (carrierRange L)) hι hP (carrierMatField L U) X₁ X₂ X₃
    (mul_nonneg hA0 n₁) (mul_nonneg hA0 n₂) (mul_nonneg hA0 n₃)
    (mul_nonneg hA0 (mul_nonneg n₂ n₁)) (mul_nonneg hA0 (mul_nonneg n₃ n₁))
    (mul_nonneg hA0 (mul_nonneg n₃ n₂)) (o1 X₁ s₁ e₁) (o1 X₂ s₂ e₂) (o1 X₃ s₃ e₃)
    (o2 X₂ X₁ s₂ s₁ e₂ e₁) (o2 X₃ X₁ s₃ s₁ e₃ e₁) (o2 X₃ X₂ s₃ s₂ e₃ e₂) o3
  rw [linkFree_eq_paramFree, ← hs₁, ← hs₂, ← hs₃]
  refine ⟨k1, k2.trans (le_of_eq ?_), k3.trans (le_of_eq ?_)⟩ <;> ring

omit [∀ μ, NeZero (Nc μ)] in
/-- The normaliser of one coarse link along a list of at most three directions. -/
theorem abs_rightDers_linkFree_list {a A : ℝ} (ha : 0 ≤ a) (hA : A = traceSize L * a)
    (hA0 : 0 ≤ A) (ℓ : Link4D Nc) (U : Link4D Nf → carrierRange L) :
    ∀ l : List (Link4D Nf → 𝓜), l ≠ [] → l.length ≤ 3 →
      |rightDers l (linkFree a Rt (matrixHom L) ℓ) (carrierMatField L U)| ≤
        crudeNum A * (l.map fun W ↦ coarseSize W ℓ).prod := by
  intro l hl0 hl3
  rcases l with _ | ⟨X, l⟩
  · exact absurd rfl hl0
  rcases l with _ | ⟨Y, l⟩
  · refine (abs_rightDers_linkFree_crude L ha ℓ U hA X X X).1.trans ?_
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_le_mul_of_nonneg_right (le_crudeNum hA0) (coarseSize_nonneg X ℓ)
  rcases l with _ | ⟨Z, l⟩
  · refine (abs_rightDers_linkFree_crude L ha ℓ U hA Y X X).2.1.trans ?_
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (coarseSize_nonneg X ℓ) (coarseSize_nonneg Y ℓ))
    have q2 : 0 ≤ A ^ 2 := sq_nonneg _
    have q3 : 0 ≤ A ^ 3 := pow_nonneg hA0 3
    unfold crudeNum
    linarith
  rcases l with _ | ⟨W, l⟩
  · refine (abs_rightDers_linkFree_crude L ha ℓ U hA Z Y X).2.2.trans ?_
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    exact le_rfl
  · simp only [List.length_cons] at hl3
    omega

/-- **THE LOGARITHM OF THE KERNEL OF ONE COARSE LINK AT EVERY FIELD OF THE GROUP**, orders one,
    two and three. -/
theorem abs_rightDers_kernelLog_crude {a A : ℝ} (ha : 0 ≤ a) (hA : traceSize L * a ≤ A)
    (ℓ : Link4D Nc) (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L)
    (l : List ((Link4D Nc → 𝓜) × (Link4D Nf → 𝓜))) (hl0 : l ≠ []) (hl3 : l.length ≤ 3) :
    |rightDers l (kernelLog a Rt (matrixHom L) ℓ) (carrierMatField L V, carrierMatField L U)| ≤
      2 * crudeNum A * (l.map (kernelSize ℓ)).prod := by
  obtain ⟨A', hA'⟩ : ∃ A', A' = traceSize L * a := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by
    rw [hA']
    exact mul_nonneg (traceSize_nonneg L) ha
  have hAA : A' ≤ A := by
    rw [hA']
    exact hA
  have hc := crudeNum_mono hA'0 hAA
  have hp := list_prod_nonneg_of (kernelSize ℓ) (kernelSize_nonneg ℓ) l
  have h1 := abs_rightDers_pairExponent_le L ha ℓ l V U
  have h1' : |rightDers (l.map joinCLM) (linkExponent a Rt Sum.inr (Sum.inl ℓ) ℓ)
      (joinCLM (carrierMatField L V, carrierMatField L U))| ≤
        crudeNum A * (l.map (kernelSize ℓ)).prod := by
    refine h1.trans ?_
    rw [← mul_assoc, ← hA']
    exact mul_le_mul_of_nonneg_right ((le_crudeNum hA'0).trans hc) hp
  have h2 : |rightDers (l.map Prod.snd) (linkFree a Rt (matrixHom L) ℓ)
      (carrierMatField L U)| ≤ crudeNum A * (l.map (kernelSize ℓ)).prod := by
    have h3 := abs_rightDers_linkFree_list L ha hA' hA'0 ℓ U (l.map Prod.snd)
      (fun h ↦ hl0 (List.map_eq_nil_iff.mp h)) (by rw [List.length_map]; exact hl3)
    have h4 := prod_coarseSize_snd_le ℓ l
    exact h3.trans (mul_le_mul hc h4.1 h4.2 (crudeNum_nonneg (hA'0.trans hAA)))
  rw [rightDers_kernelLog]
  refine (abs_add_le _ _).trans ((add_le_add h1' h2).trans (le_of_eq ?_))
  ring

end OneLink

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **THE KERNELS OF A CHAIN AT EVERY FIELD OF THE GROUP**, orders one, two and three: one sum
    over the coarse links of the steps. -/
theorem abs_rightDers_chainKernel_crude {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {A : ℝ}
    (hA : ∀ j, traceSize L * a j ≤ A) (k : ℕ) :
    ∀ (m : ℕ) (V : Link4D (N k) → carrierRange L) (U : ChainIdx N k m → carrierRange L)
      (l : List ((Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜))), l ≠ [] → l.length ≤ 3 →
      |rightDers l (chainKernel N a Rt (matrixHom L) k m) (chainPoint L N k m V U)| ≤
        2 * crudeNum A * ∑ p, (l.map fun z ↦ dirSize N k m z p).prod := by
  intro m
  induction m with
  | zero =>
    intro V U l _ _
    have h : rightDers l (chainKernel N a Rt (matrixHom L) k 0) (chainPoint L N k 0 V U) = 0 :=
      rightDers_zero_fun _ _
    have h2 : ∑ p, (l.map fun z ↦ dirSize N k 0 z p).prod = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Empty.elim p
    rw [h, h2, abs_zero, mul_zero]
  | succ m ih =>
    intro V U l hl0 hl3
    have h0 : l.map (initCLM N k m) ≠ [] := fun h ↦ hl0 (List.map_eq_nil_iff.mp h)
    have h0' : l.map (stepCLM N k m) ≠ [] := fun h ↦ hl0 (List.map_eq_nil_iff.mp h)
    have h1 := ih V (fun i ↦ U (Sum.inl i)) (l.map (initCLM N k m)) h0
      (by rw [List.length_map]; exact hl3)
    have h2 : ∀ ℓ : Link4D (N (k + m)),
        |rightDers (l.map (stepCLM N k m)) (kernelLog (a (k + m)) Rt (matrixHom L) ℓ)
          (stepCLM N k m (chainPoint L N k (m + 1) V U))| ≤
            2 * crudeNum A * ((l.map (stepCLM N k m)).map (kernelSize ℓ)).prod := fun ℓ ↦ by
      rw [stepCLM_chainPoint]
      exact abs_rightDers_kernelLog_crude L (ha _) (hA _) ℓ
        (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (fun e ↦ U (Sum.inr e)) _ h0'
        (by rw [List.length_map]; exact hl3)
    have e1 : ∀ p : StepLink N k m,
        ((l.map (initCLM N k m)).map fun z ↦ dirSize N k m z p).prod =
          (l.map fun z ↦ dirSize N k (m + 1) z (Sum.inl p)).prod := fun p ↦ by
      rw [List.map_map]
      rfl
    have e2 : ∀ ℓ : Link4D (N (k + m)), ((l.map (stepCLM N k m)).map (kernelSize ℓ)).prod =
        (l.map fun z ↦ dirSize N k (m + 1) z (Sum.inr ℓ)).prod := fun ℓ ↦ by
      rw [List.map_map]
      rfl
    have e3 := sum_stepLink_succ N k m fun p ↦ (l.map fun z ↦ dirSize N k (m + 1) z p).prod
    simp only [e1] at h1
    simp only [e2] at h2
    rw [rightDers_chainKernel_succ N a Rt (unitaryHom_matrixHom L).cont]
    refine (abs_sub _ _).trans ((add_le_add h1 ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ℓ _ ↦ h2 ℓ))).trans (le_of_eq ?_))
    rw [e3, mul_add, Finset.mul_sum (Finset.univ : Finset (Link4D (N (k + m))))]

/-- The same through the sums of the norms of the directions, with a number free of the steps. -/
theorem abs_rightDers_chainKernel_le_dirSum (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) {A : ℝ} (hA : ∀ j, traceSize L * a j ≤ A) (k m : ℕ)
    (V : Link4D (N k) → carrierRange L) (U : ChainIdx N k m → carrierRange L)
    (l : List ((Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜))) (hl0 : l ≠ []) (hl3 : l.length ≤ 3) :
    |rightDers l (chainKernel N a Rt (matrixHom L) k m) (chainPoint L N k m V U)| ≤
      2 * crudeNum A * (l.map fun z ↦ 15361 * dirSum N k m z).prod := by
  have hA0 : 0 ≤ A := (mul_nonneg (traceSize_nonneg L) (ha 0)).trans (hA 0)
  refine (abs_rightDers_chainKernel_crude L N ha hA k m V U l hl0 hl3).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (crudeNum_nonneg hA0))
  refine (sum_list_prod_le (fun z p ↦ dirSize N k m z p) (dirSize_nonneg N k m) l hl0).trans ?_
  exact list_prod_le_of_le _ _ (fun z ↦ Finset.sum_nonneg fun p _ ↦ dirSize_nonneg N k m z p)
    (fun z ↦ sum_dirSize_le N hN k m z) l

end Crude

/-! ## Section 4. The kernels of a chain along directions under the power weights of three places -/

section Corners

variable (N : ℕ → Fin 4 → ℕ)

/-- **The corner of a coarse link of a step on the finest lattice of the chain.** -/
def stepCorner (k : ℕ) : (m : ℕ) → StepLink N k m → Site4D (N (k + m))
  | 0 => fun p ↦ Empty.elim p
  | m + 1 => Sum.elim (fun p ↦ dblSite4D (Nf := N (k + m + 1)) (stepCorner k m p))
      fun ℓ : Link4D (N (k + m)) ↦ dblSite4D (Nf := N (k + m + 1)) ℓ.1

variable [∀ k μ, NeZero (N k μ)]

/-- The doubled sites are distinct: a sum over them is at most the sum over all links. -/
theorem sum_dbl_link_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : Site4D Nf → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ ℓ : Link4D Nc, f (dblSite4D ℓ.1) ≤ ∑ e : Link4D Nf, f e.1 := by
  have hinj : Function.Injective fun ℓ : Link4D Nc ↦
      ((dblSite4D (Nf := Nf) ℓ.1, ℓ.2) : Link4D Nf) := by
    intro ℓ ℓ' h
    have h0 : ((dblSite4D (Nf := Nf) ℓ.1, ℓ.2) : Link4D Nf) =
      (dblSite4D (Nf := Nf) ℓ'.1, ℓ'.2) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    have h3 := congrArg (fineBlock4D hNf) h1
    rw [fineBlock4D_dblSite4D hNf, fineBlock4D_dblSite4D hNf] at h3
    exact Prod.ext h3 h2
  have e : ∑ ℓ : Link4D Nc, f (dblSite4D ℓ.1) =
      ∑ e ∈ Finset.univ.image fun ℓ : Link4D Nc ↦
        ((dblSite4D (Nf := Nf) ℓ.1, ℓ.2) : Link4D Nf), f e.1 :=
    (Finset.sum_image (f := fun e : Link4D Nf ↦ f e.1) fun ℓ _ ℓ' _ h ↦ hinj h).symm
  rw [e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hf e.1

/-- **A sum over the corners of the coarse links of `m` steps is at most `m` times the sum over the
    links of the finest lattice.** -/
theorem sum_stepCorner_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) {f : Site4D (N (k + m)) → ℝ}, (∀ x, 0 ≤ f x) →
      ∑ p, f (stepCorner N k m p) ≤ m * ∑ e : Link4D (N (k + m)), f e.1 := by
  intro m
  induction m with
  | zero =>
    intro f _
    have h : ∑ p, f (stepCorner N k 0 p) = 0 := Finset.sum_eq_zero fun p _ ↦ Empty.elim p
    rw [h, Nat.cast_zero, zero_mul]
  | succ m ih =>
    intro f hf
    have h1 := ih (f := fun x ↦ f (dblSite4D x)) fun x ↦ hf _
    have h2 := sum_dbl_link_le (hN (k + m)) hf
    have h3 := sum_stepLink_succ N k m fun p ↦ f (stepCorner N k (m + 1) p)
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
    have h5 : ((m + 1 : ℕ) : ℝ) * ∑ e : Link4D (N (k + m + 1)), f e.1 =
        (m : ℝ) * ∑ e : Link4D (N (k + m + 1)), f e.1 + ∑ e : Link4D (N (k + m + 1)), f e.1 := by
      push_cast
      ring
    exact h3.le.trans ((add_le_add h1 h2).trans ((add_le_add h4 le_rfl).trans h5.symm.le))

/-- **A sum over the corners of the links of `m` levels is at most `m` times the sum over the links
    of the finest lattice.** -/
theorem sum_chainCorner_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) {f : Site4D (N (k + m)) → ℝ}, (∀ x, 0 ≤ f x) →
      ∑ i, f (chainCorner N k m i) ≤ m * ∑ e : Link4D (N (k + m)), f e.1 := by
  intro m
  induction m with
  | zero =>
    intro f _
    have h : ∑ i, f (chainCorner N k 0 i) = 0 := Finset.sum_eq_zero fun i _ ↦ Empty.elim i
    rw [h, Nat.cast_zero, zero_mul]
  | succ m ih =>
    intro f hf
    have h1 := ih (f := fun x ↦ f (dblSite4D x)) fun x ↦ hf _
    have h2 := sum_dbl_link_le (hN (k + m)) hf
    have h3 := sum_chain_succ N k m fun i ↦ f (chainCorner N k (m + 1) i)
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
    have h5 : ((m + 1 : ℕ) : ℝ) * ∑ e : Link4D (N (k + m + 1)), f e.1 =
        (m : ℝ) * ∑ e : Link4D (N (k + m + 1)), f e.1 + ∑ e : Link4D (N (k + m + 1)), f e.1 := by
      push_cast
      ring
    exact h3.le.trans ((add_le_add (h1.trans h4) le_rfl).trans h5.symm.le)

/-- The corners of the coarse links on the finest lattice are distinct. -/
theorem sum_topCorner_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) :
    ∀ (m : ℕ) {f : Site4D (N (k + m)) → ℝ}, (∀ x, 0 ≤ f x) →
      ∑ ℓ : Link4D (N k), f (topCorner N k m ℓ.1) ≤ ∑ e : Link4D (N (k + m)), f e.1 := by
  intro m
  induction m with
  | zero => exact fun _ ↦ le_rfl
  | succ m ih =>
    intro f hf
    exact (ih (f := fun x ↦ f (dblSite4D x)) fun x ↦ hf _).trans
      (sum_dbl_link_le (hN (k + m)) hf)

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

omit [NormedAlgebra ℝ M] [StarRing M] in
/-- **A DIRECTION OF A CHAIN UNDER THE POWER WEIGHT OF A PLACE `p` OF THE FINEST LATTICE**, with the
    size `B`: at every link its norm is at most `B` times the weight at the corner of the link. -/
structure TailDir (k m : ℕ) (B : ℝ) (p : Site4D (N (k + m)))
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) : Prop where
  coarse : ∀ ℓ, ‖z.1 ℓ‖ ≤ B * pairPow 20 (topCorner N k m ℓ.1) p
  fine : ∀ i, ‖z.2 i‖ ≤ B * pairPow 20 (chainCorner N k m i) p

/-- The number of the sums of a direction under a power weight. -/
def tailSum (m : ℕ) : ℝ := 128 * (m + 1)

theorem one_le_tailSum (m : ℕ) : 1 ≤ tailSum m := by
  have h : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold tailSum
  linarith

omit [StarRing M] in
/-- The field of the finest level of such a direction. -/
theorem tailDir_last {k m : ℕ} {B : ℝ} {p : Site4D (N (k + m))}
    {z : (Link4D (N k) → M) × (ChainIdx N k m → M)} (h : TailDir N k m B p z)
    (e : Link4D (N (k + m))) : ‖lastCLM N k m z e‖ ≤ B * pairPow 20 e.1 p := by
  cases m with
  | zero => exact h.coarse e
  | succ m => exact h.fine (Sum.inr e)

omit [NormedAlgebra ℝ M] [StarRing M] in
/-- The sum of the norms of a direction under a power weight. -/
theorem dirSum_le_of_tail (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {k m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {p : Site4D (N (k + m))} {z : (Link4D (N k) → M) × (ChainIdx N k m → M)}
    (h : TailDir N k m B p z) : dirSum N k m z ≤ B * tailSum m := by
  have hp := fun x ↦ (pairPow_pos 20 x p).le
  have h0 := sum_pairPow_le (s := 20) (by norm_num) p
  have h1 := (sum_topCorner_le N hN k m (f := fun x ↦ pairPow 20 x p) hp).trans h0
  have h2 := (sum_chainCorner_le N hN k m (f := fun x ↦ pairPow 20 x p) hp).trans
    (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg m))
  have k1 := (Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ h.coarse ℓ).trans
    (le_of_eq (Finset.mul_sum _ _ _).symm)
  have k2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h.fine i).trans
    (le_of_eq (Finset.mul_sum _ _ _).symm)
  have k3 := k1.trans (mul_le_mul_of_nonneg_left h1 hB)
  have k4 := k2.trans (mul_le_mul_of_nonneg_left h2 hB)
  unfold dirSum tailSum
  refine (add_le_add k3 k4).trans (le_of_eq ?_)
  ring

omit [NormedAlgebra ℝ M] [StarRing M] in
/-- The square norm of a direction under a power weight. -/
theorem sqrt_dirSq_le_of_tail (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {k m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) {p : Site4D (N (k + m))} {z : (Link4D (N k) → M) × (ChainIdx N k m → M)}
    (h : TailDir N k m B p z) : √(dirSq N k m z) ≤ B * tailSum m := by
  have h1 := dirSum_le_of_tail N hN hB h
  have h2 : dirSq N k m z ≤ dirSum N k m z ^ 2 := by
    have a1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun ℓ ↦ ‖z.1 ℓ‖)
      fun _ _ ↦ norm_nonneg _
    have a2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ ‖z.2 i‖)
      fun _ _ ↦ norm_nonneg _
    have a3 : 0 ≤ ∑ ℓ, ‖z.1 ℓ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have a4 : 0 ≤ ∑ i, ‖z.2 i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    unfold dirSq dirSum
    refine (add_le_add a1 a2).trans ?_
    nlinarith [mul_nonneg a3 a4]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hB (zero_le_one.trans (one_le_tailSum m)),
    h2.trans (pow_le_pow_left₀ (dirSum_nonneg N k m z) h1 2)⟩

/-- **THE SIZES OF A DIRECTION AT THE STEPS UNDER A WEIGHT OF THE FINEST LATTICE** that changes by
    the factor `K` at most over the distance `4 · 2 ^ m - 1`: at a coarse link of a step the size
    is at most `1921 K` times the weight at the corner of the link. -/
theorem dirSize_le_weight (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) {K B : ℝ} (hK : 1 ≤ K)
    (hB : 0 ≤ B) :
    ∀ (m : ℕ) {w : Site4D (N (k + m)) → ℝ}, (∀ x, 0 ≤ w x) →
      (∀ x y, siteInfDist x y + 1 ≤ 4 * 2 ^ m → w x ≤ K * w y) →
      ∀ z : (Link4D (N k) → M) × (ChainIdx N k m → M),
        (∀ ℓ, ‖z.1 ℓ‖ ≤ B * w (topCorner N k m ℓ.1)) →
        (∀ i, ‖z.2 i‖ ≤ B * w (chainCorner N k m i)) →
        ∀ p, dirSize N k m z p ≤ 1921 * (K * (B * w (stepCorner N k m p))) := by
  intro m
  induction m with
  | zero => exact fun _ _ _ _ _ p ↦ Empty.elim p
  | succ m ih =>
    intro w hw hK' z h1 h2 p
    rcases p with p | ℓ
    · refine ih (w := fun x ↦ w (dblSite4D x)) (fun x ↦ hw _) (fun x y hxy ↦ hK' _ _ ?_)
        (initCLM N k m z) h1 (fun i ↦ h2 (Sum.inl i)) p
      have h := siteInfDist_dbl_dbl_le (hN (k + m)) x y
      have e : 4 * 2 ^ (m + 1) = 2 * (4 * 2 ^ m) := by ring
      refine (Nat.add_le_add_right h 1).trans ?_
      omega
    · have hc := hw (dblSite4D (Nf := N (k + m + 1)) ℓ.1)
      obtain ⟨c, hcdef⟩ : ∃ c, c = w (dblSite4D (Nf := N (k + m + 1)) ℓ.1) := ⟨_, rfl⟩
      rw [← hcdef] at hc
      have hBc : 0 ≤ B * c := mul_nonneg hB hc
      have a1 : coarseSize (fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)) ℓ ≤
          1920 * (K * (B * c)) := by
        rw [coarseSize_eq_sum]
        have k1 : ∀ e : Link4D (N (k + m + 1)), pathCount M ℓ e * ‖z.2 (Sum.inr e)‖ ≤
            pathCount M ℓ e * (K * (B * c)) := fun e ↦ by
          by_cases h0 : pathCount M ℓ e = 0
          · rw [h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (pathCount_nonneg ℓ e)
            have h3 := siteInfDist_dbl_le_of_pathCount_ne_zero (hN (k + m)) h0
            have h4 : w e.1 ≤ K * c := by
              rw [hcdef]
              refine hK' _ _ ((Nat.add_le_add_right h3 1).trans ?_)
              have h5 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
              omega
            refine (h2 (Sum.inr e)).trans ((mul_le_mul_of_nonneg_left h4 hB).trans
              (le_of_eq ?_))
            ring
        refine (Finset.sum_le_sum fun e _ ↦ k1 e).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_pathCount_row_le ℓ)
          (mul_nonneg (zero_le_one.trans hK) hBc)
      have a2 : ‖lastCLM N k m (initCLM N k m z) ℓ‖ ≤ B * c := by
        rw [hcdef]
        cases m with
        | zero => exact h1 ℓ
        | succ m => exact h2 (Sum.inl (Sum.inr ℓ))
      have a3 : B * c ≤ K * (B * c) := le_mul_of_one_le_left hBc hK
      change coarseSize (fun e : Link4D (N (k + m + 1)) ↦ z.2 (Sum.inr e)) ℓ +
        ‖lastCLM N k m (initCLM N k m z) ℓ‖ ≤
          1921 * (K * (B * w (dblSite4D (Nf := N (k + m + 1)) ℓ.1)))
      rw [← hcdef]
      linarith

/-- The power weight of a place over a distance. -/
theorem pairPow_le_of_near {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] (s : ℕ) {D : ℕ}
    (p x y : Site4D N₀) (h : siteInfDist x y + 1 ≤ D) :
    pairPow s x p ≤ (D : ℝ) ^ s * pairPow s y p := by
  unfold pairPow
  have h1 : siteInfDist y p ≤ siteInfDist x y + siteInfDist x p := by
    have h2 := siteInfDist_triangle y x p
    rwa [siteInfDist_symm y x] at h2
  have h2 : (1 + (siteInfDist y p : ℝ)) ≤ D * (1 + (siteInfDist x p : ℝ)) := by
    have h3 : (siteInfDist y p : ℝ) ≤ siteInfDist x y + siteInfDist x p := by exact_mod_cast h1
    have h4 : (siteInfDist x y : ℝ) + 1 ≤ D := by exact_mod_cast h
    have h5 : (0 : ℝ) ≤ siteInfDist x p := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ siteInfDist x y := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) h5, mul_nonneg h6 h5]
  have hx : (0 : ℝ) < 1 + (siteInfDist x p : ℝ) := by positivity
  have hy : (0 : ℝ) < 1 + (siteInfDist y p : ℝ) := by positivity
  have h3 := pow_le_pow_left₀ hy.le h2 s
  rw [mul_pow] at h3
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hy s), inv_mul_le_iff₀ (pow_pos hx s)]
  exact h3.trans (le_of_eq (mul_comm _ _))

/-- The number of the products of three sizes under the power weights of three places. -/
def cubNum (m : ℕ) : ℝ :=
  (1921 * (4 * 2 ^ m : ℝ) ^ 20) ^ 3 * ((2 ^ 20) ^ 2 * (384 * m))

theorem cubNum_nonneg (m : ℕ) : 0 ≤ cubNum m := by
  unfold cubNum
  positivity

/-- **THE KERNELS OF A CHAIN ALONG THREE DIRECTIONS UNDER THE POWER WEIGHTS OF THREE PLACES READ THE
    TREE FORM OF THE PLACES**, with a number of the number of the steps alone. -/
theorem chainCub_le_treeW (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {R : ℕ → ℝ} {Rmax : ℝ}
    (hR : ∀ j, R j ≤ Rmax) (hR0 : 0 ≤ Rmax) (k m : ℕ)
    {z₁ z₂ z₃ : (Link4D (N k) → M) × (ChainIdx N k m → M)} {p₁ p₂ p₃ : Site4D (N (k + m))}
    {B₁ B₂ B₃ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (h₁ : TailDir N k m B₁ p₁ z₁)
    (h₂ : TailDir N k m B₂ p₂ z₂) (h₃ : TailDir N k m B₃ p₃ z₃) :
    chainCub N R k m z₁ z₂ z₃ ≤ Rmax * (cubNum m * (B₁ * (B₂ * B₃))) * treeW 20 p₁ p₂ p₃ := by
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
  have s₃ : ∀ p, dirSize N k m z₃ p ≤ 1921 * (K * (B₃ * pairPow 20 (stepCorner N k m p) p₃)) :=
    dirSize_le_weight N hN k hK1 hB₃ m (w := fun x ↦ pairPow 20 x p₃)
      (fun x ↦ (pairPow_pos 20 x p₃).le) (hnear p₃) z₃ h₃.coarse h₃.fine
  have t0 := (treeW_pos 20 p₁ p₂ p₃).le
  have c0 : 0 ≤ (1921 * K) ^ 3 * (B₁ * (B₂ * B₃)) := by positivity
  rw [chainCub_eq_sum]
  have key : ∀ p, rateOfStep N R k m p * (dirSize N k m z₁ p * (dirSize N k m z₂ p *
      dirSize N k m z₃ p)) ≤ Rmax * ((1921 * K) ^ 3 * (B₁ * (B₂ * B₃)) *
        ((2 ^ 20) ^ 2 * treeW 20 p₁ p₂ p₃)) * (pairPow 20 (stepCorner N k m p) p₁ +
          pairPow 20 (stepCorner N k m p) p₂ + pairPow 20 (stepCorner N k m p) p₃) := by
    intro p
    have n₁ := dirSize_nonneg N k m z₁ p
    have n₂ := dirSize_nonneg N k m z₂ p
    have n₃ := dirSize_nonneg N k m z₃ p
    have q₁ := (pairPow_pos 20 (stepCorner N k m p) p₁).le
    have q₂ := (pairPow_pos 20 (stepCorner N k m p) p₂).le
    have g₁ : 0 ≤ 1921 * (K * (B₁ * pairPow 20 (stepCorner N k m p) p₁)) := by positivity
    have g₂ : 0 ≤ 1921 * (K * (B₂ * pairPow 20 (stepCorner N k m p) p₂)) := by positivity
    have a1 := mul_le_mul (s₁ p) (mul_le_mul (s₂ p) (s₃ p) n₃ g₂) (mul_nonneg n₂ n₃) g₁
    have a2 := mul_le_mul_of_nonneg_left (star_le_treeW 20 (stepCorner N k m p) p₁ p₂ p₃) c0
    have a3 := mul_le_mul (rateOfStep_le N hR k m p) (a1.trans (le_trans (le_of_eq (by ring)) a2))
      (mul_nonneg n₁ (mul_nonneg n₂ n₃)) hR0
    exact a3.trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun p _ ↦ key p).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs : ∀ q : Site4D (N (k + m)), ∑ p, pairPow 20 (stepCorner N k m p) q ≤ m * 128 :=
    fun q ↦ (sum_stepCorner_le N hN k m (f := fun x ↦ pairPow 20 x q)
      fun x ↦ (pairPow_pos 20 x q).le).trans
        (mul_le_mul_of_nonneg_left (sum_pairPow_le (by norm_num) q) (Nat.cast_nonneg m))
  have hsum := add_le_add (add_le_add (hs p₁) (hs p₂)) (hs p₃)
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hR0 (mul_nonneg c0
    (mul_nonneg (by positivity) t0)))).trans (le_of_eq ?_)
  unfold cubNum
  rw [← hKdef]
  ring

end Corners

/-! ## Section 5. A local bound of the third order in the tree form, in square norms -/

section SquareNorms

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The square norm of a profile summed against the power weight. -/
theorem sum_sq_conv_pairPow_le {s : ℕ} (hs : 6 ≤ s) (f : Link4D N → ℝ) :
    ∑ e₀ : Link4D N, (∑ e : Link4D N, pairPow s e₀.1 e.1 * f e) ^ 2 ≤
      16384 * ∑ e, f e ^ 2 := by
  have hrow : ∀ e₀ : Link4D N, ∑ e : Link4D N, pairPow s e₀.1 e.1 ≤ 128 := fun e₀ ↦ by
    simp only [pairPow_symm s e₀.1]
    exact sum_pairPow_le hs e₀.1
  have h1 : ∀ e₀ : Link4D N, (∑ e : Link4D N, pairPow s e₀.1 e.1 * f e) ^ 2 ≤
      128 * ∑ e : Link4D N, pairPow s e₀.1 e.1 * f e ^ 2 := fun e₀ ↦ by
    have hp := fun e : Link4D N ↦ (pairPow_pos s e₀.1 e.1).le
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Link4D N))
      (r := fun e ↦ pairPow s e₀.1 e.1 * f e) (f := fun e ↦ pairPow s e₀.1 e.1)
      (g := fun e ↦ pairPow s e₀.1 e.1 * f e ^ 2) (fun e _ ↦ hp e)
      (fun e _ ↦ mul_nonneg (hp e) (sq_nonneg _)) (fun e _ ↦ le_of_eq (by ring))
    exact h.trans (mul_le_mul_of_nonneg_right (hrow e₀)
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hp e) (sq_nonneg _)))
  refine (Finset.sum_le_sum fun e₀ _ ↦ h1 e₀).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ e : Link4D N, ∑ e₀ : Link4D N, pairPow s e₀.1 e.1 * f e ^ 2 ≤
      128 * ∑ e, f e ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_pairPow_le hs e.1) (sq_nonneg _)
  linarith

/-- One tree in square norms: the first profile at the joint link. -/
theorem sum_tree_star_le {s : ℕ} (hs : 6 ≤ s) {f g h : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) (hh : ∀ e, 0 ≤ h e) :
    ∑ e₀ : Link4D N, f e₀ * ((∑ e : Link4D N, pairPow s e₀.1 e.1 * g e) *
      ∑ e : Link4D N, pairPow s e₀.1 e.1 * h e) ≤
        16384 * (√(∑ e, f e ^ 2) * (√(∑ e, g e ^ 2) * √(∑ e, h e ^ 2))) := by
  obtain ⟨Pg, hPg⟩ : ∃ P : Link4D N → ℝ,
      P = fun e₀ ↦ ∑ e : Link4D N, pairPow s e₀.1 e.1 * g e := ⟨_, rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ P : Link4D N → ℝ,
      P = fun e₀ ↦ ∑ e : Link4D N, pairPow s e₀.1 e.1 * h e := ⟨_, rfl⟩
  have ng : ∀ e₀, 0 ≤ Pg e₀ := fun e₀ ↦ by
    rw [hPg]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (pairPow_pos s e₀.1 e.1).le (hg e)
  have nh : ∀ e₀, 0 ≤ Ph e₀ := fun e₀ ↦ by
    rw [hPh]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (pairPow_pos s e₀.1 e.1).le (hh e)
  have hg2 : 0 ≤ ∑ e, g e ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hh2 : 0 ≤ ∑ e, h e ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have bg : √(∑ e₀, Pg e₀ ^ 2) ≤ 128 * √(∑ e, g e ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hg2, hPg]
    exact (sum_sq_conv_pairPow_le hs g).trans (le_of_eq (by norm_num))
  have bh : √(∑ e₀, Ph e₀ ^ 2) ≤ 128 * √(∑ e, h e ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hh2, hPh]
    exact (sum_sq_conv_pairPow_le hs h).trans (le_of_eq (by norm_num))
  have sup : ∀ e₀, Ph e₀ ≤ 128 * √(∑ e, h e ^ 2) := fun e₀ ↦
    (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun e ↦ Ph e ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e₀))).trans bh
  have k1 : ∀ e₀ : Link4D N, f e₀ * (Pg e₀ * Ph e₀) ≤
      128 * √(∑ e, h e ^ 2) * (f e₀ * Pg e₀) := fun e₀ ↦ by
    have k := mul_le_mul_of_nonneg_left (sup e₀) (mul_nonneg (hf e₀) (ng e₀))
    exact le_trans (le_of_eq (by ring)) (k.trans (le_of_eq (by ring)))
  have k2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f Pg
  have k3 := mul_le_mul_of_nonneg_left bg (Real.sqrt_nonneg (∑ e, f e ^ 2))
  have k4 : ∑ e₀ : Link4D N, f e₀ * (Pg e₀ * Ph e₀) ≤
      16384 * (√(∑ e, f e ^ 2) * (√(∑ e, g e ^ 2) * √(∑ e, h e ^ 2))) := by
    refine (Finset.sum_le_sum fun e₀ _ ↦ k1 e₀).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (k2.trans k3) (by positivity)).trans (le_of_eq ?_)
    ring
  rw [hPg, hPh] at k4
  exact k4

/-- **THE TREE FORM SUMMED AGAINST THREE PROFILES IN SQUARE NORMS**, with a number free of the
    box. -/
theorem sum_treeW_mul_le_roots {s : ℕ} (hs : 6 ≤ s) {f g h : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) (hh : ∀ e, 0 ≤ h e) :
    ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        treeW s e₀.1 e.1 e'.1 * (f e₀ * (g e * h e')) ≤
      49152 * (√(∑ e, f e ^ 2) * (√(∑ e, g e ^ 2) * √(∑ e, h e ^ 2))) := by
  have a1 := sum_tree_star_le hs hf hg hh
  have a2 := sum_tree_star_le hs hg hf hh
  have a3 := sum_tree_star_le hs hh hf hg
  have e1 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f e₀ * (g e * h e')) =
      ∑ e₀ : Link4D N, f e₀ * ((∑ e : Link4D N, pairPow s e₀.1 e.1 * g e) *
        ∑ e : Link4D N, pairPow s e₀.1 e.1 * h e) := by
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    ring
  have e2 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow s e₀.1 e.1 * pairPow s e.1 e'.1 * (f e₀ * (g e * h e')) =
      ∑ e : Link4D N, g e * ((∑ e₀ : Link4D N, pairPow s e.1 e₀.1 * f e₀) *
        ∑ e' : Link4D N, pairPow s e.1 e'.1 * h e') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [pairPow_symm s e₀.1 e.1]
    ring
  have e3 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 * (f e₀ * (g e * h e')) =
      ∑ e' : Link4D N, h e' * ((∑ e₀ : Link4D N, pairPow s e'.1 e₀.1 * f e₀) *
        ∑ e : Link4D N, pairPow s e'.1 e.1 * g e) := by
    have c1 : ∀ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 * (f e₀ * (g e * h e')) =
        ∑ e' : Link4D N, ∑ e : Link4D N,
          pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 * (f e₀ * (g e * h e')) :=
      fun e₀ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun e₀ _ ↦ c1 e₀, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pairPow_symm s e₀.1 e'.1, pairPow_symm s e.1 e'.1]
    ring
  have e4 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      treeW s e₀.1 e.1 e'.1 * (f e₀ * (g e * h e')) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f e₀ * (g e * h e')) +
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e.1 e'.1 * (f e₀ * (g e * h e')) +
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 * (f e₀ * (g e * h e')) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₀ _ ↦ Finset.sum_congr rfl fun e _ ↦
      Finset.sum_congr rfl fun e' _ ↦ ?_
    unfold treeW
    ring
  rw [e4, e1, e2, e3]
  refine (add_le_add (add_le_add a1 a2) a3).trans (le_of_eq ?_)
  ring

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **THE THIRD DERIVATIVE OF A FUNCTION WITH THE LOCAL BOUND OF THE THIRD ORDER IN THE TREE FORM,
    IN SQUARE NORMS.** -/
theorem abs_rightDers_three_le_sq {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {s : ℕ} (hs : 6 ≤ s) {B₃ : ℝ} (hB₃ : 0 ≤ B₃)
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW s e₀.1 e.1 e'.1)
    {W₁ W₂ W₃ : Link4D N → M} (hW₁ : ∀ e, W₁ e ∈ T₀) (hW₂ : ∀ e, W₂ e ∈ T₀)
    (hW₃ : ∀ e, W₃ e ∈ T₀) :
    |rightDers [W₁, W₂, W₃] F U| ≤ B₃ * (49152 * (√(∑ e, ‖W₁ e‖ ^ 2) *
      (√(∑ e, ‖W₂ e‖ ^ 2) * √(∑ e, ‖W₃ e‖ ^ 2)))) :=
  (abs_rightDers_three_le_treeSum hF hb3 hW₁ hW₂ hW₃).trans (mul_le_mul_of_nonneg_left
    (sum_treeW_mul_le_roots hs (fun e ↦ norm_nonneg (W₁ e)) (fun e ↦ norm_nonneg (W₂ e))
      fun e ↦ norm_nonneg (W₃ e)) hB₃)

end SquareNorms

end

end Aperanton.KernelsOfAChainOfBlockStepsInSquareNormsInTheTreeFormAndAtEveryFieldOfTheGroup4D
