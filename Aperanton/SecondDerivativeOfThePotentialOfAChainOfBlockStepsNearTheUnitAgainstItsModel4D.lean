/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
/-!
# The second derivative of the potential of a chain of block steps near the unit against its model

Namespace
`Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`chainKernel`, `chainPotential`, `ChainIdx`, `lastField` (root 2762): the kernels and the joint
potential of `m` block steps, whose free links are the links of all `m` finer levels together;
`exists_kernelLog_bounds` (root 2793): the logarithm of the kernel of one coarse link near the unit
field at the orders one, two and three; `matForm`, `chainMat`, `stapCoeff`, `lowMat`,
`ShortAverage`, `sum_abs_chainMat_exp_le` (root 2786): the model of a chain, the squares of the
differences to the stapled averages, as a matrix, and its rows under an exponential weight.

## What it proves

1. `letterCount`, `pathCount`: HOW OFTEN THE 192 STAPLED PATHS OF A COARSE LINK READ A FINE LINK:
   at most 1920 readings for a coarse link (`sum_pathCount_row_le`), at most 15360 for a fine link
   (`sum_pathCount_col_le`), from the two blocks of the coarse link alone (`pathCount_eq_zero`), so
   within three steps of the corner of its block (`siteInfDist_dbl_le_of_pathCount_ne_zero`);
   `shortAverage_pathCount`: the readings are a short average in the sense of root 2786.
2. `initCLM`, `lastCLM`, `stepCLM`, `rightDers_chainKernel_succ`, `rightDers_chainPotential`: the
   derivatives of the kernels of a chain step by step, and those of the joint potential: the finest
   potential at the finest field less the kernels.
3. `stepDiff`, `chainBil`: THE SQUARES OF THE DIFFERENCES TO THE STAPLED AVERAGES, coarse
   directions with them; `chainErr`, `chainLin`, `chainCub`: the products of the sizes of two, one
   and three directions over the steps. `sizeMat`, `srcOf`, `topPair`, `chainErr_eq`: the form of
   the sizes of two directions is a matrix form in the free links, two sources at the first step
   from the coarse part, and one number; `sum_sizeMat_exp_le`: THE ROWS OF THIS MATRIX UNDER AN
   EXPONENTIAL WEIGHT are at most `88519680 Rmax 3 ^ m`, free of the box.
4. `KernelBounds`, `exists_kernelBounds`: the statement of `exists_kernelLog_bounds` member by
   member, with three numbers `C`, `b₁`, `a₀` of the group alone. `chainPoint`, `NearUnit`,
   `AlgDir`: the matrices of the fields of a chain, fields within `ϑ` of the unit, directions with
   values in the Lie algebra.
   `abs_first_chainKernel_le`, `abs_second_chainKernel_sub_le`, `abs_third_chainKernel_le`: THE
   KERNELS OF A CHAIN NEAR THE UNIT FIELD AT THE ORDERS ONE, TWO AND THREE. The second derivative is
   the one of the squares of the differences up to the form of the sizes with the rate

       C (a 1921 ϑ + √a (1 + log a)²)     (`secondRate`)

   at a step of the sharpness `a`.
5. `errKer`, `sum_weight_errKer_row_le`, `sum_weight_errKer_col_le`: the kernel of the error in the
   free links, the matrix of the sizes and a kernel `e` of the finest level, with its rows and
   columns under any weight at most `K` times an exponential of the distance.
6. `NearMat`: the second derivative of a function of link fields at a field against `κ` times the
   form of a matrix `q`, up to the form of a kernel `e` at the norms. `chainModel`: the quadratic
   form of the model of a chain, coarse directions with it.
   `abs_second_chainPotential_sub_le`: THE SECOND DERIVATIVE OF THE JOINT POTENTIAL OF A CHAIN NEAR
   THE UNIT FIELD AGAINST ITS MODEL, coarse directions with it.
   `abs_second_free_sub_le`: along the free links, against `κ` times the matrix of root 2786, with
   the kernel of the error of 5.

## The row

Root 2786 holds the model of a chain, its floor on the fields that vanish on the trees and the
decay of its solutions; root 2793 holds one coarse link near the unit field against the square of
the difference to the stapled average; root 2762 holds a level of a ladder as one free energy of a
chain of `m` steps over the level `m` steps finer. This module puts the three together: the
potential of the chain itself, with the interacting weight of the finest level in it, stands
against the model, with an error in the shape that root 2760 takes for its point near a minimum and
its exact lifts (`he1`, `he2` of `exists_exact_lift`, `hε` of `exists_nearMinimum`).

## The constants at the values the hypotheses force

For SU(2) the numbers of root 2793 force `ϑ` at most `1.93 · 10 ^ (-6)` and the sharpnesses at
least `1.1 · 10 ^ 11`, with `C` at least `3.5 · 10 ^ 18`. AGAINST THE QUANTITY THEY ARE USED WITH,
the floor of the model (at `amin = 1 / 2`, `amax = 2`; `ps_const.cjs` beside the module's text in
the working folder): at `m = 1` the floor is `10 ^ (-11.6)`, the rows of the matrix of the sizes are
`10 ^ 8.4` times the rate, and the rows of the error are below a hundredth of `κ` times the floor
from `κ = 10 ^ 91` on with `ϑ` at most `10 ^ (-44.1)`; at `m = 3713`, the number of steps from which
the third order contracts by four (root 2780), from `κ = 10 ^ 19336` on with `ϑ` at most
`10 ^ (-9662)`. `m` is chosen first, then `ϑ`, then `κ`, and the statements hold at every box.

## The controls

`m = 0`: no kernel and no free link, both sides are the ones of the finest potential. A direction
constant along the coarse and the fine links, `z.1 = c` and `z.2 = c`: every difference to the
stapled average is zero and the model reads the finest form alone. One step: `chainBil` is the
square of the difference to the stapled average of root 2793, and `secondRate` its error.

## The field it works towards

The point near a minimum of the joint potential of a chain and the exact lifts of the coarse links
(root 2760), then the local bounds of a level at the next level (`LevelBounds`, root 2727; the plan
page of the wall, section 24.83): the chart modulus of the weight of every level (the ingredient
(iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`letterCount`; `letterCount_nonneg`; `letterCount_append`; `letterCount_starWord`;
`sum_letterCount_le`; `wordCount_eq_sum`; `length_starWord_eq`; `length_pathWord_le`;
`pathCount`; `pathCount_nonneg`; `coarseSize_eq_sum`; `sum_pathCount_row_le`; `pathCount_le`;
`coarseSize_le_mul`; `pathCount_eq_zero`; `sum_pathCount_col_le`;
`siteInfDist_dbl_le_of_pathCount_ne_zero`; `shortAverage_pathCount`; `initCLM`; `lastCLM`;
`stepCLM`; `initCLM_mul`; `lastCLM_mul`; `stepCLM_mul`; `rightDers_zero_fun`;
`contDiff_kernelLog`; `rightDers_chainKernel_succ`; `rightDers_chainPotential`; `stepDiff`;
`stepDiff_apply`; `chainBil`; `chainBil_succ`; `lastField_zero_left`; `chainBil_zero_left`;
`chainErr`; `chainLin`; `chainCub`; `topVal`; `srcOf`; `kernelSize_step`; `sizeMat`;
`matForm_sizeMat_succ`; `topPair`; `sum_topVal_step`; `chainErr_eq`; `sizeMat_nonneg`;
`sum_sizeMat_exp_le`; `KernelBounds`; `exists_kernelBounds`; `chainPoint`; `lastGroup`;
`lastCLM_chainPoint`; `stepCLM_chainPoint`; `NearUnit`; `AlgDir`; `nearUnit_last`;
`nearUnit_init`; `algDir_last`; `algDir_init`; `coarseSize_step_le`; `firstRate`; `secondRate`;
`abs_first_chainKernel_le`; `abs_second_chainKernel_sub_le`; `abs_third_chainKernel_le`;
`errKer`; `lowMat_nonneg`; `errKer_nonneg`; `sum_weight_sizeMat_le`; `sum_weight_errKer_row_le`;
`sum_weight_errKer_col_le`; `NearMat`; `chainModel`; `chainModel_apply`; `chainMat_mul`;
`chainModel_zero_left`; `abs_second_chainPotential_sub_le`; `sum_last_eq_lowMat`;
`abs_second_free_sub_le`.

## The domain of the statements

Every compact connected simple group, every chain of boxes with `N (j + 1) = 2 N j`, every number of
steps, a smooth finest potential, sharpnesses at least `a₀`, fields within `ϑ` of the unit with
`1920 ϑ ≤ b₁`, directions with values in the Lie algebra.
-/

set_option autoImplicit false

namespace Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D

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
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_shiftSite4D_le_one)
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
  (fineBlock4D_stepSites)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D (sum_shift_site_eq)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDers_cons contDiff_rightDer contDiff_rightDers rightDers_sub_fun
    linDer_zero_fun)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (FieldLetter wordCount wordCount_nonneg)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField fieldRoot)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (starLetter starWord stepWord fwdWord pathWord rightDers_comp_hom rightDers_add_fun
    rightDers_sum_fun pathTerms card_pathTerms contDiff_linkExponent_join linkFree
    contDiff_linkFree jointPotential contDiff_jointPotential matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D (freeDirs)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx lastField chainFrozen chainKernel chainPotential contDiff_lastField
    contDiff_chainInit contDiff_chainKernel contDiff_chainPotential)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
  (matForm frobBil frobBil_apply stapCoeff linStapledAvg_eq_sum_coeff finestVal ShortAverage
    chainMat matForm_chainMat_succ)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (wordSum wordSum_pathWord coarseSize coarseSize_nonneg linStapledAvg_eq_pathTerms traceSize
    traceSize_nonneg kernelLog jointPotential_eq_sub_kernelLog kernelSize kernelSize_nonneg
    exists_kernelLog_bounds)

/-! ## Section 1. How often the stapled paths of a coarse link read a fine link -/

section Letters

variable {J M : Type*} [DecidableEq J]

/-- The number of the letters of a word that read the variable `e`. -/
def letterCount (e : J) : List (FieldLetter J M) → ℝ
  | [] => 0
  | .link e' :: w => (if e' = e then 1 else 0) + letterCount e w
  | .starLink e' :: w => (if e' = e then 1 else 0) + letterCount e w
  | .fixed _ :: w => letterCount e w

theorem letterCount_nonneg (e : J) (w : List (FieldLetter J M)) : 0 ≤ letterCount e w := by
  have h : ∀ e' : J, (0 : ℝ) ≤ if e' = e then 1 else 0 := fun e' ↦ by
    by_cases h : e' = e
    · simp only [h, ↓reduceIte, zero_le_one]
    · simp only [h, ↓reduceIte, le_refl]
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    cases l with
    | link e' => exact add_nonneg (h e') ih
    | starLink e' => exact add_nonneg (h e') ih
    | fixed c => exact ih

theorem letterCount_append (e : J) (w w' : List (FieldLetter J M)) :
    letterCount e (w ++ w') = letterCount e w + letterCount e w' := by
  induction w with
  | nil => exact (zero_add _).symm
  | cons l w ih =>
    cases l with
    | link e' =>
      change (if e' = e then (1 : ℝ) else 0) + letterCount e (w ++ w') =
        (if e' = e then (1 : ℝ) else 0) + letterCount e w + letterCount e w'
      rw [ih, add_assoc]
    | starLink e' =>
      change (if e' = e then (1 : ℝ) else 0) + letterCount e (w ++ w') =
        (if e' = e then (1 : ℝ) else 0) + letterCount e w + letterCount e w'
      rw [ih, add_assoc]
    | fixed c => exact ih

theorem letterCount_starWord [NormedRing M] [StarRing M] (e : J) (w : List (FieldLetter J M)) :
    letterCount e (starWord w) = letterCount e w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change letterCount e (starWord w ++ [starLetter l]) = _
    rw [letterCount_append, ih]
    cases l with
    | link e' =>
      change letterCount e w + ((if e' = e then (1 : ℝ) else 0) + 0) =
        (if e' = e then (1 : ℝ) else 0) + letterCount e w
      rw [add_zero, add_comm]
    | starLink e' =>
      change letterCount e w + ((if e' = e then (1 : ℝ) else 0) + 0) =
        (if e' = e then (1 : ℝ) else 0) + letterCount e w
      rw [add_zero, add_comm]
    | fixed c => exact add_zero _

variable [Fintype J]

/-- The letters of a word that read some variable are at most its length. -/
theorem sum_letterCount_le (w : List (FieldLetter J M)) :
    ∑ e, letterCount e w ≤ (w.length : ℝ) := by
  have h1 : ∀ e' : J, ∑ e, (if e' = e then (1 : ℝ) else 0) = 1 := fun e' ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  induction w with
  | nil =>
    refine (Finset.sum_eq_zero fun e _ ↦ rfl).le.trans ?_
    exact Nat.cast_nonneg _
  | cons l w ih =>
    have hlen : (((l :: w).length : ℕ) : ℝ) = 1 + (w.length : ℝ) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen]
    cases l with
    | link e' =>
      change ∑ e, ((if e' = e then (1 : ℝ) else 0) + letterCount e w) ≤ _
      rw [Finset.sum_add_distrib, h1]
      exact add_le_add le_rfl ih
    | starLink e' =>
      change ∑ e, ((if e' = e then (1 : ℝ) else 0) + letterCount e w) ≤ _
      rw [Finset.sum_add_distrib, h1]
      exact add_le_add le_rfl ih
    | fixed c => exact ih.trans (le_add_of_nonneg_left zero_le_one)

/-- **The size of a direction along a word through the number of the readings of each variable.** -/
theorem wordCount_eq_sum [NormedRing M] (X : J → M) (w : List (FieldLetter J M)) :
    wordCount X w = ∑ e, letterCount e w * ‖X e‖ := by
  have h1 : ∀ e' : J, ∑ e, (if e' = e then (1 : ℝ) else 0) * ‖X e‖ = ‖X e'‖ := fun e' ↦ by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  induction w with
  | nil => exact (Finset.sum_eq_zero fun e _ ↦ zero_mul _).symm
  | cons l w ih =>
    cases l with
    | link e' =>
      change ‖X e'‖ + wordCount X w =
        ∑ e, ((if e' = e then (1 : ℝ) else 0) + letterCount e w) * ‖X e‖
      simp only [add_mul, Finset.sum_add_distrib]
      rw [h1, ih]
    | starLink e' =>
      change ‖X e'‖ + wordCount X w =
        ∑ e, ((if e' = e then (1 : ℝ) else 0) + letterCount e w) * ‖X e‖
      simp only [add_mul, Finset.sum_add_distrib]
      rw [h1, ih]
    | fixed c => exact ih

end Letters

section PathCounts

variable {Nc Nf : Fin 4 → ℕ} {M : Type*} [NormedRing M] [StarRing M]

theorem length_starWord_eq {J : Type*} (w : List (FieldLetter J M)) :
    (starWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (starWord w ++ [starLetter l]).length = _
    rw [List.length_append, ih]
    rfl

/-- The word of a stapled path has at most ten letters. -/
theorem length_pathWord_le {J : Type*} (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : (pathWord (M := M) j ℓ t).length ≤ 10 := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), (stepWord (M := M) j y ν b).length ≤ 1 :=
    fun y ν b ↦ by
      cases b with
      | false => exact Nat.zero_le _
      | true => exact le_rfl
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      (fwdWord (M := M) j z η σ).length ≤ 4 := fun z η σ ↦ by
    unfold fwdWord
    rw [List.length_append, List.length_append, List.length_append]
    have k0 := h1 z (σ 0) (η (σ 0))
    have k1 := h1 (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
    have k2 := h1 (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))
    have k3 := h1 (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))) (σ 3) (η (σ 3))
    omega
  unfold pathWord
  rw [List.length_append, List.length_append, length_starWord_eq]
  have k1 := h2 (dblSite4D ℓ.1) t.1 t.2
  have k2 := h2 (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) t.1 t.2
  have k3 : ([.link (j (blockSite4D ℓ.1 t.1, ℓ.2)),
      .link (j (shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2))] :
      List (FieldLetter J M)).length = 2 := rfl
  omega

variable (M) in
/-- **The number of times the 192 stapled paths of the coarse link `ℓ` read the fine link `e`.** -/
def pathCount (ℓ : Link4D Nc) (e : Link4D Nf) : ℝ :=
  ∑ t ∈ pathTerms ℓ.2, letterCount e (pathWord (M := M) id ℓ t)

theorem pathCount_nonneg (ℓ : Link4D Nc) (e : Link4D Nf) : 0 ≤ pathCount M ℓ e :=
  Finset.sum_nonneg fun _ _ ↦ letterCount_nonneg _ _

/-- The size of a fine field at a coarse link, through its norms at the fine links. -/
theorem coarseSize_eq_sum [∀ μ, NeZero (Nf μ)] (X : Link4D Nf → M) (ℓ : Link4D Nc) :
    coarseSize X ℓ = ∑ e, pathCount M ℓ e * ‖X e‖ := by
  unfold coarseSize pathCount
  simp only [wordCount_eq_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The paths of a coarse link read at most `1920` links. -/
theorem sum_pathCount_row_le [∀ μ, NeZero (Nf μ)] (ℓ : Link4D Nc) :
    ∑ e : Link4D Nf, pathCount M ℓ e ≤ 1920 := by
  unfold pathCount
  rw [Finset.sum_comm]
  have h : ∀ t ∈ pathTerms ℓ.2,
      ∑ e : Link4D Nf, letterCount e (pathWord (M := M) id ℓ t) ≤ 10 := fun t _ ↦
    (sum_letterCount_le _).trans (by exact_mod_cast length_pathWord_le (M := M) id ℓ t)
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_pathTerms]
  norm_num

theorem pathCount_le [∀ μ, NeZero (Nf μ)] (ℓ : Link4D Nc) (e : Link4D Nf) :
    pathCount M ℓ e ≤ 1920 :=
  (Finset.single_le_sum (f := fun e ↦ pathCount M ℓ e) (fun _ _ ↦ pathCount_nonneg _ _)
    (Finset.mem_univ e)).trans (sum_pathCount_row_le ℓ)

/-- A field at most `c` at every fine link has the size at most `1920 c` at a coarse link. -/
theorem coarseSize_le_mul [∀ μ, NeZero (Nf μ)] {X : Link4D Nf → M} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ e, ‖X e‖ ≤ c) (ℓ : Link4D Nc) : coarseSize X ℓ ≤ 1920 * c := by
  rw [coarseSize_eq_sum]
  refine (Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (hX e) (pathCount_nonneg ℓ e)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_pathCount_row_le ℓ) hc

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- The paths of a coarse link read the links of its two blocks alone. -/
theorem pathCount_eq_zero (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ℓ : Link4D Nc} {e : Link4D Nf}
    (h1 : fineBlock4D hNf e.1 ≠ ℓ.1) (h2 : fineBlock4D hNf e.1 ≠ shiftSite4D ℓ.1 ℓ.2) :
    pathCount M ℓ e = 0 := by
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hη : t.1 ℓ.2 = false := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2
  have hs : ∀ w : Site4D Nc, fineBlock4D hNf e.1 ≠ w →
      letterCount e (fwdWord (M := M) id (dblSite4D (Nf := Nf) w) t.1 t.2) = 0 := fun w hw ↦ by
    obtain ⟨n0, n1, n2, n3⟩ := fineBlock4D_stepSites hNf w t.1 t.2
    have k : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), fineBlock4D hNf y = w →
        letterCount e (stepWord (M := M) id y ν b) = 0 := fun y ν b hy ↦ by
      have hne : ((y, ν) : Link4D Nf) ≠ e := fun h ↦ hw (by rw [← h]; exact hy)
      cases b with
      | false => rfl
      | true =>
        change (if ((y, ν) : Link4D Nf) = e then (1 : ℝ) else 0) + 0 = 0
        simp only [hne, ↓reduceIte, add_zero]
    have k0 := k _ (t.2 0) (t.1 (t.2 0)) n0
    have k1 : letterCount e (stepWord (M := M) id (condStepSite (dblSite4D (Nf := Nf) w) (t.2 0)
      (t.1 (t.2 0))) (t.2 1) (t.1 (t.2 1))) = 0 := k _ _ _ n1
    have k2 : letterCount e (stepWord (M := M) id (condStepSite (condStepSite
      (dblSite4D (Nf := Nf) w) (t.2 0) (t.1 (t.2 0))) (t.2 1) (t.1 (t.2 1))) (t.2 2)
      (t.1 (t.2 2))) = 0 := k _ _ _ n2
    have k3 : letterCount e (stepWord (M := M) id (condStepSite (condStepSite (condStepSite
      (dblSite4D (Nf := Nf) w) (t.2 0) (t.1 (t.2 0))) (t.2 1) (t.1 (t.2 1))) (t.2 2)
      (t.1 (t.2 2))) (t.2 3) (t.1 (t.2 3))) = 0 := k _ _ _ n3
    unfold fwdWord
    rw [letterCount_append, letterCount_append, letterCount_append, k0, k1, k2, k3]
    norm_num
  have a1 : ((blockSite4D (Nf := Nf) ℓ.1 t.1, ℓ.2) : Link4D Nf) ≠ e := fun h ↦
    h1 (by rw [← h]; exact fineBlock4D_blockSite4D hNf ℓ.1 t.1)
  have a2 : ((shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 t.1) ℓ.2, ℓ.2) : Link4D Nf) ≠ e :=
    fun h ↦ h1 (by
      rw [← h]
      change fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 t.1) ℓ.2) = ℓ.1
      rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hη]
      exact fineBlock4D_blockSite4D hNf ℓ.1 _)
  have a3 : letterCount e ([.link (id (blockSite4D (Nf := Nf) ℓ.1 t.1, ℓ.2)),
      .link (id (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 t.1) ℓ.2, ℓ.2))] :
      List (FieldLetter (Link4D Nf) M)) = 0 := by
    change (if ((blockSite4D (Nf := Nf) ℓ.1 t.1, ℓ.2) : Link4D Nf) = e then (1 : ℝ) else 0) +
      ((if ((shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 t.1) ℓ.2, ℓ.2) : Link4D Nf) = e
        then (1 : ℝ) else 0) + 0) = 0
    simp only [a1, a2, ↓reduceIte, add_zero]
  unfold pathWord
  rw [letterCount_append, letterCount_append, letterCount_starWord, hs _ h1, hs _ h2, a3]
  norm_num

/-- A fine link is read by the paths of at most eight coarse links. -/
theorem sum_pathCount_col_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ∑ ℓ : Link4D Nc, pathCount M ℓ e ≤ 15360 := by
  obtain ⟨b, hb⟩ : ∃ b, b = fineBlock4D hNf e.1 := ⟨_, rfl⟩
  have hterm : ∀ (x : Site4D Nc) (μ : Fin 4), pathCount M (x, μ) e ≤
      (if x = b then (1920 : ℝ) else 0) + if shiftSite4D x μ = b then 1920 else 0 := by
    intro x μ
    by_cases h1 : x = b
    · simp only [h1, ↓reduceIte]
      have h2 : (0 : ℝ) ≤ if shiftSite4D b μ = b then 1920 else 0 := by split_ifs <;> norm_num
      linarith [pathCount_le (M := M) (b, μ) e]
    · by_cases h2 : shiftSite4D x μ = b
      · simp only [h1, h2, ↓reduceIte, zero_add]
        exact pathCount_le (x, μ) e
      · rw [pathCount_eq_zero hNf (ℓ := (x, μ)) (fun h ↦ h1 (h.symm.trans hb.symm))
          (fun h ↦ h2 (h.symm.trans hb.symm))]
        simp only [h1, h2, ↓reduceIte, add_zero, le_refl]
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc, pathCount M (x, μ) e ≤ 3840 := fun μ ↦ by
    refine (Finset.sum_le_sum fun x _ ↦ hterm x μ).trans ?_
    rw [Finset.sum_add_distrib, sum_shift_site_eq (fun x ↦ if x = b then (1920 : ℝ) else 0) μ]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun μ _ ↦ hμ μ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A fine link that the paths of `ℓ` read is within three steps of the corner of the block. -/
theorem siteInfDist_dbl_le_of_pathCount_ne_zero (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {ℓ : Link4D Nc} {e : Link4D Nf} (h : pathCount M ℓ e ≠ 0) :
    siteInfDist e.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3 := by
  have h1 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf e.1 (dblSite4D (Nf := Nf) ℓ.1)
  rw [fineBlock4D_dblSite4D hNf] at h1
  have h2 : siteInfDist (fineBlock4D hNf e.1) ℓ.1 ≤ 1 := by
    by_cases h3 : fineBlock4D hNf e.1 = ℓ.1
    · rw [h3, siteInfDist_self]
      exact zero_le_one
    · by_cases h4 : fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2
      · rw [h4, siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one _ _
      · exact absurd (pathCount_eq_zero hNf h3 h4) h
  omega

end PathCounts

/-- **THE READINGS OF THE PATHS ARE A SHORT AVERAGE IN THE SENSE OF ROOT 2786**, with the sign
    minus: rows at most `1920`, columns at most `15360`, range three. So the weighted rows of the
    matrix of a chain made of them are bounded by `sum_abs_chainMat_exp_le`. -/
theorem shortAverage_pathCount (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] (M : Type*)
    [NormedRing M] [StarRing M] (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) :
    ShortAverage N (fun _ ℓ e ↦ -pathCount M ℓ e) 1920 15360 := by
  refine ⟨by norm_num, by norm_num, fun j ℓ ↦ ?_, fun j e ↦ ?_, fun j ℓ e h ↦ ?_⟩
  · refine le_trans (Finset.sum_le_sum fun e _ ↦ le_of_eq ?_) (sum_pathCount_row_le (M := M) ℓ)
    rw [abs_neg, abs_of_nonneg (pathCount_nonneg _ _)]
  · refine le_trans (Finset.sum_le_sum fun ℓ _ ↦ le_of_eq ?_)
      (sum_pathCount_col_le (M := M) (hN j) e)
    rw [abs_neg, abs_of_nonneg (pathCount_nonneg _ _)]
  · exact siteInfDist_dbl_le_of_pathCount_ne_zero (M := M) (hN j) (neg_ne_zero.mp h)

/-! ## Section 2. The derivatives of the kernels of a chain, one step apart -/

section Maps

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M]

/-- The coarse field of a chain with the fields of all the levels but the finest. -/
def initCLM (k m : ℕ) : ((Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) →L[ℝ]
    (Link4D (N k) → M) × (ChainIdx N k m → M) where
  toFun z := (z.1, fun i ↦ z.2 (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_chainInit N k m).continuous

/-- The field of the finest level of a chain, as a linear map of the fields of the chain. -/
def lastCLM (k m : ℕ) : ((Link4D (N k) → M) × (ChainIdx N k m → M)) →L[ℝ]
    (Link4D (N (k + m)) → M) where
  toFun := lastField N k m
  map_add' _ _ := by cases m <;> rfl
  map_smul' _ _ := by cases m <;> rfl
  cont := (contDiff_lastField N k m).continuous

/-- The coarse and the fine field of the last step of a chain. -/
def stepCLM (k m : ℕ) : ((Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) →L[ℝ]
    (Link4D (N (k + m)) → M) × (Link4D (N (k + m + 1)) → M) :=
  ((lastCLM N k m).comp (initCLM N k m)).prod (lastCLM N k (m + 1))

theorem initCLM_mul (k m : ℕ) (x y : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    initCLM N k m (x * y) = initCLM N k m x * initCLM N k m y := rfl

theorem lastCLM_mul (k m : ℕ) (x y : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    lastCLM N k m (x * y) = lastCLM N k m x * lastCLM N k m y := by
  cases m <;> rfl

theorem stepCLM_mul (k m : ℕ) (x y : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    stepCLM N k m (x * y) = stepCLM N k m x * stepCLM N k m y :=
  Prod.ext (lastCLM_mul N k m (initCLM N k m x) (initCLM N k m y)) (lastCLM_mul N k (m + 1) x y)

omit [∀ k μ, NeZero (N k μ)] in
/-- The derivatives of the function zero. -/
theorem rightDers_zero_fun {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (l : List A) (U : A) :
    rightDers l (fun _ ↦ (0 : ℝ)) U = 0 := by
  induction l generalizing U with
  | nil => rfl
  | cons X l ih =>
    have h : rightDers l (fun _ : A ↦ (0 : ℝ)) = fun _ ↦ 0 := funext ih
    rw [rightDers_cons, h]
    exact linDer_zero_fun _ _

variable [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [∀ k μ, NeZero (N k μ)] in
theorem contDiff_kernelLog {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a : ℝ)
    (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ (kernelLog (Nf := Nf) a φ ρ ℓ) :=
  (contDiff_linkExponent_join a φ ℓ).add ((contDiff_linkFree hρ a φ ℓ).comp contDiff_snd)

/-- **THE DERIVATIVES OF THE KERNELS OF A CHAIN, ONE STEP APART**: those of the kernels of the
    coarser steps, less those of the logarithms of the kernels of the last step. -/
theorem rightDers_chainKernel_succ (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ)
    (k m : ℕ) (l : List ((Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)))
    (z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    rightDers l (chainKernel N a φ ρ k (m + 1)) z =
      rightDers (l.map (initCLM N k m)) (chainKernel N a φ ρ k m) (initCLM N k m z) -
        ∑ ℓ : Link4D (N (k + m)), rightDers (l.map (stepCLM N k m))
          (kernelLog (a (k + m)) φ ρ ℓ) (stepCLM N k m z) := by
  have c1 := contDiff_chainKernel N a φ hρ k m
  have c2 : ∀ ℓ : Link4D (N (k + m)),
      ContDiff ℝ ∞ (kernelLog (Nf := N (k + m + 1)) (a (k + m)) φ ρ ℓ) := fun ℓ ↦
    contDiff_kernelLog _ φ hρ ℓ
  have c3 : ∀ ℓ : Link4D (N (k + m)),
      ContDiff ℝ ∞ fun z ↦ kernelLog (a (k + m)) φ ρ ℓ (stepCLM N k m z) := fun ℓ ↦
    (c2 ℓ).comp (stepCLM (M := M) N k m).contDiff
  have h1 : ContDiff ℝ ∞ fun z ↦ chainKernel N a φ ρ k m (initCLM N k m z) :=
    c1.comp (initCLM (M := M) N k m).contDiff
  have h2 : ContDiff ℝ ∞ fun z ↦ ∑ ℓ : Link4D (N (k + m)),
      kernelLog (a (k + m)) φ ρ ℓ (stepCLM N k m z) := ContDiff.sum fun ℓ _ ↦ c3 ℓ
  have e : chainKernel N a φ ρ k (m + 1) = fun z ↦
      chainKernel N a φ ρ k m (initCLM N k m z) -
        ∑ ℓ : Link4D (N (k + m)), kernelLog (a (k + m)) φ ρ ℓ (stepCLM N k m z) :=
    funext fun z ↦ by
      change chainKernel N a φ ρ k m (initCLM N k m z) +
        jointPotential (a (k + m)) φ ρ (fun _ ↦ 0) (stepCLM N k m z) = _
      rw [jointPotential_eq_sub_kernelLog, zero_sub, sub_eq_add_neg]
  have e1 := congrFun (rightDers_sub_fun h1 h2 l) z
  have e2 := congrFun (rightDers_comp_hom c1 (initCLM N k m) (initCLM_mul N k m) l) z
  have e3 := congrFun (rightDers_sum_fun Finset.univ c3 l) z
  have e4 : ∀ ℓ : Link4D (N (k + m)), _ := fun ℓ ↦
    congrFun (rightDers_comp_hom (c2 ℓ) (stepCLM N k m) (stepCLM_mul N k m) l) z
  rw [e]
  refine e1.trans (congrArg₂ (· - ·) e2 (e3.trans ?_))
  exact Finset.sum_congr rfl fun ℓ _ ↦ e4 ℓ

/-- The derivatives of the joint potential of a chain: those of the kernels and those of the finest
    potential at the finest field. -/
theorem rightDers_chainPotential (a : ℕ → ℝ) (φ : M →L[ℝ] ℝ) {ρ : G →* M} (hρ : Continuous ρ)
    (k m : ℕ) {F : (Link4D (N (k + m)) → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (l : List ((Link4D (N k) → M) × (ChainIdx N k m → M)))
    (z : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    rightDers l (chainPotential N a φ ρ k m F) z =
      rightDers l (chainKernel N a φ ρ k m) z +
        rightDers (l.map (lastCLM N k m)) F (lastCLM N k m z) := by
  have c1 := contDiff_chainKernel N a φ hρ k m
  have c2 : ContDiff ℝ ∞ fun z ↦ F (lastCLM N k m z) := hF.comp (lastCLM (M := M) N k m).contDiff
  have e1 := congrFun (rightDers_add_fun c1 c2 l) z
  have e2 := congrFun (rightDers_comp_hom hF (lastCLM N k m) (lastCLM_mul N k m) l) z
  exact e1.trans (congrArg (_ + ·) e2)

end Maps

/-! ## Section 3. The form of the kernels of a chain and the sizes of a direction -/

section Forms

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M]

/-- The difference of the coarse value of a direction at a link of the last step of a chain to the
    stapled average of its finer values. -/
def stepDiff (k m : ℕ) (ℓ : Link4D (N (k + m))) :
    ((Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) →ₗ[ℝ] M :=
  (LinearMap.proj ℓ ∘ₗ LinearMap.fst ℝ (Link4D (N (k + m)) → M) (Link4D (N (k + m + 1)) → M) -
    avgAt M ℓ ∘ₗ LinearMap.snd ℝ (Link4D (N (k + m)) → M) (Link4D (N (k + m + 1)) → M)) ∘ₗ
      (stepCLM (M := M) N k m).toLinearMap

theorem stepDiff_apply (k m : ℕ) (ℓ : Link4D (N (k + m)))
    (z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    stepDiff N k m ℓ z = (stepCLM N k m z).1 ℓ - linStapledAvg (stepCLM N k m z).2 ℓ := rfl

/-- **THE FORM OF THE KERNELS OF A CHAIN** at a coarse field and the fields between: the sum over
    the steps of `a` times the squares of the differences to the stapled averages. -/
def chainBil (β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (a : ℕ → ℝ) (k : ℕ) : (m : ℕ) →
    ((Link4D (N k) → M) × (ChainIdx N k m → M)) →ₗ[ℝ]
      ((Link4D (N k) → M) × (ChainIdx N k m → M)) →ₗ[ℝ] ℝ
  | 0 => 0
  | m + 1 => (chainBil β a k m).compl₁₂ (initCLM (M := M) N k m).toLinearMap
      (initCLM (M := M) N k m).toLinearMap +
        a (k + m) • ∑ ℓ : Link4D (N (k + m)), β.compl₁₂ (stepDiff N k m ℓ) (stepDiff N k m ℓ)

theorem chainBil_succ (β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (a : ℕ → ℝ) (k m : ℕ)
    (z w : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    chainBil N β a k (m + 1) z w = chainBil N β a k m (initCLM N k m z) (initCLM N k m w) +
      a (k + m) * ∑ ℓ : Link4D (N (k + m)), β (stepDiff N k m ℓ z) (stepDiff N k m ℓ w) := by
  change (chainBil N β a k m).compl₁₂ (initCLM (M := M) N k m).toLinearMap
      (initCLM (M := M) N k m).toLinearMap z w +
        (a (k + m) • ∑ ℓ : Link4D (N (k + m)),
          β.compl₁₂ (stepDiff N k m ℓ) (stepDiff N k m ℓ)) z w = _
  refine congrArg₂ (· + ·) rfl ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
    LinearMap.sum_apply]
  rfl

omit [∀ k μ, NeZero (N k μ)] [NormedAlgebra ℝ M] in
/-- The field of the finest level above the coarse field zero. -/
theorem lastField_zero_left (k m : ℕ) (y : ChainIdx N k m → M) :
    lastField N k m ((0 : Link4D (N k) → M), y) = finestVal N k m y := by
  cases m <;> rfl

/-- Between directions with the coarse part zero the form of the kernels is the form of the matrix
    of the chain (root 2786). -/
theorem chainBil_zero_left (β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (a : ℕ → ℝ) (k m : ℕ)
    (x y : ChainIdx N k m → M) :
    chainBil N β a k m ((0 : Link4D (N k) → M), x) (0, y) =
      matForm β (chainMat N (fun _ ↦ stapCoeff) a k m) x y := by
  induction m with
  | zero => exact (Finset.sum_eq_zero fun i _ ↦ Empty.elim i).symm
  | succ m ih =>
    rw [chainBil_succ, matForm_chainMat_succ]
    refine congrArg₂ (· + ·) (ih _ _) (congrArg (a (k + m) * ·) ?_)
    have h : ∀ (v : ChainIdx N k (m + 1) → M) (ℓ : Link4D (N (k + m))),
        stepDiff N k m ℓ ((0 : Link4D (N k) → M), v) =
          finestVal N k m (fun i ↦ v (Sum.inl i)) ℓ -
            ∑ e : Link4D (N (k + m + 1)), stapCoeff ℓ e • v (Sum.inr e) := fun v ℓ ↦ by
      rw [stepDiff_apply]
      refine congrArg₂ (· - ·) (congrFun (lastField_zero_left N k m fun i ↦ v (Sum.inl i)) ℓ) ?_
      exact linStapledAvg_eq_sum_coeff _ ℓ
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h, h]

variable [StarRing M]

/-- **The sum of the products of the sizes of two directions over the coarse links of a chain**,
    with a weight for each step. -/
def chainErr (R : ℕ → ℝ) (k : ℕ) : (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) →
    (Link4D (N k) → M) × (ChainIdx N k m → M) → ℝ
  | 0 => fun _ _ ↦ 0
  | m + 1 => fun z w ↦ chainErr R k m (initCLM N k m z) (initCLM N k m w) +
      R (k + m) * ∑ ℓ : Link4D (N (k + m)),
        kernelSize ℓ (stepCLM N k m z) * kernelSize ℓ (stepCLM N k m w)

/-- The sum of the sizes of one direction over the coarse links of a chain. -/
def chainLin (R : ℕ → ℝ) (k : ℕ) : (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => fun z ↦ chainLin R k m (initCLM N k m z) +
      R (k + m) * ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z)

/-- The sum of the products of the sizes of three directions over the coarse links of a chain. -/
def chainCub (R : ℕ → ℝ) (k : ℕ) : (m : ℕ) → (Link4D (N k) → M) × (ChainIdx N k m → M) →
    (Link4D (N k) → M) × (ChainIdx N k m → M) → (Link4D (N k) → M) × (ChainIdx N k m → M) → ℝ
  | 0 => fun _ _ _ ↦ 0
  | m + 1 => fun z w v ↦ chainCub R k m (initCLM N k m z) (initCLM N k m w) (initCLM N k m v) +
      R (k + m) * ∑ ℓ : Link4D (N (k + m)), kernelSize ℓ (stepCLM N k m z) *
        (kernelSize ℓ (stepCLM N k m w) * kernelSize ℓ (stepCLM N k m v))

/-- The values of a coarse profile at the finest level of a chain: the profile for the empty chain,
    zero below it. -/
def topVal (k : ℕ) (p : Link4D (N k) → ℝ) : (m : ℕ) → Link4D (N (k + m)) → ℝ
  | 0 => p
  | _ + 1 => fun _ ↦ 0

variable (M) in
/-- **What a coarse profile puts on the links of a chain**: at a link of the first level below, the
    profile summed over the paths that read the link; zero at the finer levels. -/
def srcOf (k : ℕ) (p : Link4D (N k) → ℝ) : (m : ℕ) → ChainIdx N k m → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => Sum.elim (srcOf k p m) fun e : Link4D (N (k + m + 1)) ↦
      ∑ ℓ : Link4D (N (k + m)), topVal N k p m ℓ * pathCount M ℓ e

/-- The size of a direction at a link of the last step, through its norms: the ones of the finer
    field at the readings of the paths, the one of the coarser value. -/
theorem kernelSize_step (k m : ℕ) (ℓ : Link4D (N (k + m)))
    (z : (Link4D (N k) → M) × (ChainIdx N k (m + 1) → M)) :
    kernelSize ℓ (stepCLM N k m z) =
      (∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * ‖z.2 (Sum.inr e)‖ +
        finestVal N k m (fun i ↦ ‖z.2 (Sum.inl i)‖) ℓ) +
          topVal N k (fun ℓ ↦ ‖z.1 ℓ‖) m ℓ := by
  have h1 : coarseSize (stepCLM N k m z).2 ℓ =
      ∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * ‖z.2 (Sum.inr e)‖ := coarseSize_eq_sum _ ℓ
  have h2 : ‖(stepCLM N k m z).1 ℓ‖ = finestVal N k m (fun i ↦ ‖z.2 (Sum.inl i)‖) ℓ +
      topVal N k (fun ℓ ↦ ‖z.1 ℓ‖) m ℓ := by
    cases m with
    | zero => exact (zero_add _).symm
    | succ m => exact (add_zero _).symm
  unfold kernelSize
  rw [h1, h2]
  exact (add_assoc _ _ _).symm

end Forms

section Sizes

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M]

variable (M) in
/-- **The matrix of the sizes of a chain**: the matrix of a chain of root 2786 made of the
    readings of the paths in the place of the coefficients of the averages. -/
def sizeMat (R : ℕ → ℝ) (k m : ℕ) : ChainIdx N k m → ChainIdx N k m → ℝ :=
  chainMat N (fun _ ℓ e ↦ -pathCount M ℓ e) R k m

omit [NormedAlgebra ℝ M] in
/-- The form of the matrix of the sizes, one step apart. -/
theorem matForm_sizeMat_succ (R : ℕ → ℝ) (k m : ℕ) (p q : ChainIdx N k (m + 1) → ℝ) :
    matForm (LinearMap.mul ℝ ℝ) (sizeMat N M R k (m + 1)) p q =
      matForm (LinearMap.mul ℝ ℝ) (sizeMat N M R k m) (fun i ↦ p (Sum.inl i))
          (fun i ↦ q (Sum.inl i)) +
        R (k + m) * ∑ ℓ : Link4D (N (k + m)),
          (∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * p (Sum.inr e) +
              finestVal N k m (fun i ↦ p (Sum.inl i)) ℓ) *
            (∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * q (Sum.inr e) +
              finestVal N k m (fun i ↦ q (Sum.inl i)) ℓ) := by
  refine (matForm_chainMat_succ N (fun _ ℓ e ↦ -pathCount M ℓ e) (LinearMap.mul ℝ ℝ) R k m p
    q).trans (congrArg (_ + ·) (congrArg (R (k + m) * ·) ?_))
  have h : ∀ (v : ChainIdx N k (m + 1) → ℝ) (ℓ : Link4D (N (k + m))),
      finestVal N k m (fun i ↦ v (Sum.inl i)) ℓ -
          ∑ e : Link4D (N (k + m + 1)), -pathCount M ℓ e • v (Sum.inr e) =
        ∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * v (Sum.inr e) +
          finestVal N k m (fun i ↦ v (Sum.inl i)) ℓ := fun v ℓ ↦ by
    have e1 : ∑ e : Link4D (N (k + m + 1)), -pathCount M ℓ e • v (Sum.inr e) =
        -∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * v (Sum.inr e) :=
      (Finset.sum_congr rfl fun e _ ↦ neg_mul (pathCount M ℓ e) (v (Sum.inr e))).trans
        (Finset.sum_neg_distrib _)
    have key : ∀ A T : ℝ, A - -T = T + A := fun A T ↦ by ring
    exact (congrArg (finestVal N k m (fun i ↦ v (Sum.inl i)) ℓ - ·) e1).trans (key _ _)
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h, h, LinearMap.mul_apply']

/-- The part of the products of the sizes with both coarse values: at the first step alone. -/
def topPair (R : ℕ → ℝ) (k : ℕ) (p q : Link4D (N k) → ℝ) : ℕ → ℝ
  | 0 => 0
  | _ + 1 => R k * ∑ ℓ : Link4D (N k), p ℓ * q ℓ

omit [NormedAlgebra ℝ M] in
/-- What the coarse profiles add at one step. -/
theorem sum_topVal_step (R : ℕ → ℝ) (k m : ℕ) (p q : Link4D (N k) → ℝ)
    (u v : ChainIdx N k (m + 1) → ℝ) :
    R (k + m) * ∑ ℓ : Link4D (N (k + m)),
        ((∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * u (Sum.inr e) +
              finestVal N k m (fun i ↦ u (Sum.inl i)) ℓ) + topVal N k p m ℓ) *
          ((∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * v (Sum.inr e) +
              finestVal N k m (fun i ↦ v (Sum.inl i)) ℓ) + topVal N k q m ℓ) +
      topPair N R k p q m =
    R (k + m) * ∑ ℓ : Link4D (N (k + m)),
        (∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * u (Sum.inr e) +
              finestVal N k m (fun i ↦ u (Sum.inl i)) ℓ) *
          (∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * v (Sum.inr e) +
              finestVal N k m (fun i ↦ v (Sum.inl i)) ℓ) +
      ∑ e : Link4D (N (k + m + 1)),
        (∑ ℓ : Link4D (N (k + m)), topVal N k (fun ℓ ↦ R k * p ℓ) m ℓ * pathCount M ℓ e) *
          v (Sum.inr e) +
      ∑ e : Link4D (N (k + m + 1)),
        (∑ ℓ : Link4D (N (k + m)), topVal N k (fun ℓ ↦ R k * q ℓ) m ℓ * pathCount M ℓ e) *
          u (Sum.inr e) + topPair N R k p q (m + 1) := by
  have swap : ∀ (r : Link4D (N (k + m)) → ℝ) (w : Link4D (N (k + m + 1)) → ℝ),
      ∑ e : Link4D (N (k + m + 1)), (∑ ℓ : Link4D (N (k + m)), r ℓ * pathCount M ℓ e) * w e =
        ∑ ℓ : Link4D (N (k + m)), r ℓ * ∑ e : Link4D (N (k + m + 1)), pathCount M ℓ e * w e :=
    fun r w ↦ by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun e _ ↦ mul_assoc _ _ _
  rw [swap, swap]
  cases m with
  | zero =>
    change R k * ∑ ℓ : Link4D (N k),
        ((∑ e : Link4D (N (k + 1)), pathCount M ℓ e * u (Sum.inr e) + 0) + p ℓ) *
          ((∑ e : Link4D (N (k + 1)), pathCount M ℓ e * v (Sum.inr e) + 0) + q ℓ) + 0 =
      R k * ∑ ℓ : Link4D (N k), (∑ e : Link4D (N (k + 1)), pathCount M ℓ e * u (Sum.inr e) + 0) *
          (∑ e : Link4D (N (k + 1)), pathCount M ℓ e * v (Sum.inr e) + 0) +
        ∑ ℓ : Link4D (N k), R k * p ℓ * ∑ e : Link4D (N (k + 1)), pathCount M ℓ e * v (Sum.inr e) +
        ∑ ℓ : Link4D (N k), R k * q ℓ * ∑ e : Link4D (N (k + 1)), pathCount M ℓ e * u (Sum.inr e) +
        R k * ∑ ℓ : Link4D (N k), p ℓ * q ℓ
    simp only [add_zero, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [← Finset.mul_sum]
    ring
  | succ m =>
    simp only [topVal, topPair, zero_mul, Finset.sum_const_zero, add_zero]

/-- **THE SIZES OF TWO DIRECTIONS OF A CHAIN THROUGH THE MATRIX OF THE SIZES**: the form of that
    matrix at the norms of the finer values, with what the coarse values put on the links. -/
theorem chainErr_eq (R : ℕ → ℝ) (k m : ℕ) (z w : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    chainErr N R k m z w =
      matForm (LinearMap.mul ℝ ℝ) (sizeMat N M R k m) (fun i ↦ ‖z.2 i‖) (fun i ↦ ‖w.2 i‖) +
        ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖z.1 ℓ‖) m i * ‖w.2 i‖ +
        ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖w.1 ℓ‖) m i * ‖z.2 i‖ +
        topPair N R k (fun ℓ ↦ ‖z.1 ℓ‖) (fun ℓ ↦ ‖w.1 ℓ‖) m := by
  induction m with
  | zero =>
    have h : ∀ f : ChainIdx N k 0 → ℝ, ∑ i, f i = 0 := fun f ↦
      Finset.sum_eq_zero fun i _ ↦ Empty.elim i
    unfold matForm
    rw [h, h, h]
    change (0 : ℝ) = 0 + 0 + 0 + 0
    norm_num
  | succ m ih =>
    have e1 := ih (initCLM N k m z) (initCLM N k m w)
    have e2 := matForm_sizeMat_succ N (M := M) R k m (fun i ↦ ‖z.2 i‖) fun i ↦ ‖w.2 i‖
    have e3 : ∀ (r : Link4D (N k) → ℝ) (v : ChainIdx N k (m + 1) → ℝ),
        ∑ i, srcOf N M k r (m + 1) i * v i =
          ∑ i, srcOf N M k r m i * v (Sum.inl i) + ∑ e : Link4D (N (k + m + 1)),
            (∑ ℓ : Link4D (N (k + m)), topVal N k r m ℓ * pathCount M ℓ e) * v (Sum.inr e) :=
      fun r v ↦ sum_chain_succ N k m _
    have e4 := sum_topVal_step N (M := M) R k m (fun ℓ ↦ ‖z.1 ℓ‖) (fun ℓ ↦ ‖w.1 ℓ‖)
      (fun i ↦ ‖z.2 i‖) fun i ↦ ‖w.2 i‖
    have e5 : chainErr N R k (m + 1) z w = chainErr N R k m (initCLM N k m z) (initCLM N k m w) +
        R (k + m) * ∑ ℓ : Link4D (N (k + m)),
          kernelSize ℓ (stepCLM N k m z) * kernelSize ℓ (stepCLM N k m w) := rfl
    simp only [kernelSize_step] at e5
    rw [e5, e1, e2, e3, e3]
    change matForm (LinearMap.mul ℝ ℝ) (sizeMat N M R k m) (fun i ↦ ‖z.2 (Sum.inl i)‖)
        (fun i ↦ ‖w.2 (Sum.inl i)‖) +
        ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖z.1 ℓ‖) m i * ‖w.2 (Sum.inl i)‖ +
        ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖w.1 ℓ‖) m i * ‖z.2 (Sum.inl i)‖ +
        topPair N R k (fun ℓ ↦ ‖z.1 ℓ‖) (fun ℓ ↦ ‖w.1 ℓ‖) m + _ = _
    linarith

omit [NormedAlgebra ℝ M] in
theorem sizeMat_nonneg {R : ℕ → ℝ} (hR : ∀ j, 0 ≤ R j) (k m : ℕ) (i j : ChainIdx N k m) :
    0 ≤ sizeMat N M R k m i j := by
  unfold sizeMat
  induction m with
  | zero => exact Empty.elim i
  | succ m ih =>
    have hrow : ∀ (ℓ : Link4D (N (k + m))) (i : ChainIdx N k (m + 1)),
        0 ≤ stepRow N (fun _ ℓ e ↦ -pathCount M ℓ e) k m ℓ i := fun ℓ i ↦ by
      rcases i with i | e
      · change 0 ≤ finestCoeff N k m ℓ i
        cases m with
        | zero => exact Empty.elim i
        | succ m =>
          rcases i with i | e
          · exact le_rfl
          · change 0 ≤ (Pi.single ℓ (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) e
            by_cases h : e = ℓ
            · rw [h, Pi.single_eq_same]
              exact zero_le_one
            · rw [Pi.single_eq_of_ne h]
      · change 0 ≤ - -pathCount M ℓ e
        rw [neg_neg]
        exact pathCount_nonneg ℓ e
    refine add_nonneg ?_ (mul_nonneg (hR _) (Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (hrow ℓ i) (hrow ℓ j)))
    rcases i with i | e
    · rcases j with j | e'
      · exact ih i j
      · exact le_rfl
    · exact le_rfl

omit [NormedAlgebra ℝ M] in
/-- **THE WEIGHTED ROWS OF THE MATRIX OF THE SIZES.** -/
theorem sum_sizeMat_exp_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {R : ℕ → ℝ} {Rmax : ℝ}
    (hR0 : ∀ j, 0 ≤ R j) (hR : ∀ j, R j ≤ Rmax) (k m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hα1 : α * 2 ^ m ≤ 1 / 3) (i : ChainIdx N k m) :
    ∑ j, sizeMat N M R k m i j * Real.exp (α * chainDist N k m i j) ≤
      88519680 * Rmax * 3 ^ m := by
  have h := sum_abs_chainMat_exp_le N (fun _ ℓ e ↦ -pathCount M ℓ e) hN
    (shortAverage_pathCount N M hN) hR0 hR k m hα hα1 i
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (h.trans (le_of_eq (by ring)))
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le

end Sizes

/-! ## Section 4. The kernels of a chain near the unit field -/

section Near

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **The bounds of the kernel of one coarse link near the unit field** with three numbers: the
    statement of `exists_kernelLog_bounds`, member by member. -/
structure KernelBounds (C b₁ a₀ : ℝ) : Prop where
  nonneg : 0 ≤ C
  radius_pos : 0 < b₁
  one_le : 1 ≤ a₀
  first : ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a : ℝ), a₀ ≤ a →
    ∀ (ℓ : Link4D Nc) (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L),
    coarseSize (carrierMatField L U - 1) ℓ ≤ b₁ →
    ∀ z : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜), (∀ e, z.1 e ∈ 𝔤) → (∀ e, z.2 e ∈ 𝔤) →
      |rightDers [z] (kernelLog a Rt (matrixHom L) ℓ)
          (carrierMatField L V, carrierMatField L U)| ≤
        C * (a * (coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ℓ).1.1 - 1)) +
          (1 + Real.log a)) * kernelSize ℓ z
  second : ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a : ℝ), a₀ ≤ a →
    ∀ (ℓ : Link4D Nc) (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L),
    coarseSize (carrierMatField L U - 1) ℓ ≤ b₁ →
    ∀ z₂ z₁ : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜), (∀ e, z₂.1 e ∈ 𝔤) → (∀ e, z₂.2 e ∈ 𝔤) →
      (∀ e, z₁.1 e ∈ 𝔤) → (∀ e, z₁.2 e ∈ 𝔤) →
      |rightDers [z₂, z₁] (kernelLog a Rt (matrixHom L) ℓ)
            (carrierMatField L V, carrierMatField L U) +
          a * frobInner (z₂.1 ℓ - linStapledAvg z₂.2 ℓ) (z₁.1 ℓ - linStapledAvg z₁.2 ℓ)| ≤
        C * (a * (coarseSize (carrierMatField L U - 1) ℓ + frobNorm ((V ℓ).1.1 - 1)) +
          Real.sqrt a * (1 + Real.log a) ^ 2) * (kernelSize ℓ z₂ * kernelSize ℓ z₁)
  third : ∀ (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a : ℝ), a₀ ≤ a →
    ∀ (ℓ : Link4D Nc) (V : Link4D Nc → carrierRange L) (U : Link4D Nf → carrierRange L),
    coarseSize (carrierMatField L U - 1) ℓ ≤ b₁ →
    ∀ z₃ z₂ z₁ : (Link4D Nc → 𝓜) × (Link4D Nf → 𝓜), (∀ e, z₃.2 e ∈ 𝔤) → (∀ e, z₂.2 e ∈ 𝔤) →
      (∀ e, z₁.2 e ∈ 𝔤) →
      |rightDers [z₃, z₂, z₁] (kernelLog a Rt (matrixHom L) ℓ)
          (carrierMatField L V, carrierMatField L U)| ≤
        C * a * (kernelSize ℓ z₃ * (kernelSize ℓ z₂ * kernelSize ℓ z₁))

/-- Three numbers of the group alone have these bounds. -/
theorem exists_kernelBounds : ∃ C b₁ a₀ : ℝ, KernelBounds L C b₁ a₀ := by
  obtain ⟨C, b₁, a₀, h1, h2, h3, h⟩ := exists_kernelLog_bounds L
  exact ⟨C, b₁, a₀, h1, h2, h3, fun Nc Nf _ _ a ha ℓ V U hU ↦ (h Nc Nf a ha ℓ V U hU).1,
    fun Nc Nf _ _ a ha ℓ V U hU ↦ (h Nc Nf a ha ℓ V U hU).2.1,
    fun Nc Nf _ _ a ha ℓ V U hU ↦ (h Nc Nf a ha ℓ V U hU).2.2⟩

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- The matrices of a coarse field and of the fields of a chain. -/
def chainPoint (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k m → carrierRange L) : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜) :=
  (carrierMatField L V, fun i ↦ (U i).1.1)

/-- The field of the finest level of a chain, with values in the group. -/
def lastGroup (k : ℕ) : (m : ℕ) → (Link4D (N k) → carrierRange L) →
    (ChainIdx N k m → carrierRange L) → Link4D (N (k + m)) → carrierRange L
  | 0 => fun V _ ↦ V
  | _ + 1 => fun _ U e ↦ U (Sum.inr e)

theorem lastCLM_chainPoint (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k m → carrierRange L) :
    lastCLM N k m (chainPoint L N k m V U) = carrierMatField L (lastGroup L N k m V U) := by
  cases m <;> rfl

theorem stepCLM_chainPoint (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k (m + 1) → carrierRange L) :
    stepCLM N k m (chainPoint L N k (m + 1) V U) =
      (carrierMatField L (lastGroup L N k m V fun i ↦ U (Sum.inl i)),
        carrierMatField L fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e)) :=
  Prod.ext (lastCLM_chainPoint L N k m V fun i ↦ U (Sum.inl i)) rfl

/-- A coarse field and the fields of a chain within `ϑ` of the unit at every link. -/
structure NearUnit (ϑ : ℝ) {k m : ℕ} (V : Link4D (N k) → carrierRange L)
    (U : ChainIdx N k m → carrierRange L) : Prop where
  coarse : ∀ ℓ, frobNorm ((V ℓ).1.1 - 1) ≤ ϑ
  fine : ∀ i, frobNorm ((U i).1.1 - 1) ≤ ϑ

/-- A direction of a chain with values in the Lie algebra. -/
structure AlgDir {k m : ℕ} (z : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) : Prop where
  coarse : ∀ ℓ, z.1 ℓ ∈ 𝔤
  fine : ∀ i, z.2 i ∈ 𝔤

variable {L N}

omit [∀ k μ, NeZero (N k μ)] in
theorem nearUnit_last {ϑ : ℝ} {k m : ℕ} {V : Link4D (N k) → carrierRange L}
    {U : ChainIdx N k m → carrierRange L} (h : NearUnit L N ϑ V U) (ℓ : Link4D (N (k + m))) :
    frobNorm ((lastGroup L N k m V U ℓ).1.1 - 1) ≤ ϑ := by
  cases m with
  | zero => exact h.coarse ℓ
  | succ m => exact h.fine (Sum.inr ℓ)

omit [∀ k μ, NeZero (N k μ)] in
theorem nearUnit_init {ϑ : ℝ} {k m : ℕ} {V : Link4D (N k) → carrierRange L}
    {U : ChainIdx N k (m + 1) → carrierRange L} (h : NearUnit L N ϑ V U) :
    NearUnit L N ϑ V fun i ↦ U (Sum.inl i) := ⟨h.coarse, fun i ↦ h.fine (Sum.inl i)⟩

theorem algDir_last {k m : ℕ} {z : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)}
    (h : AlgDir L N z) (ℓ : Link4D (N (k + m))) : lastCLM N k m z ℓ ∈ 𝔤 := by
  cases m with
  | zero => exact h.coarse ℓ
  | succ m => exact h.fine (Sum.inr ℓ)

theorem algDir_init {k m : ℕ} {z : (Link4D (N k) → 𝓜) × (ChainIdx N k (m + 1) → 𝓜)}
    (h : AlgDir L N z) : AlgDir L N (initCLM N k m z) := ⟨h.coarse, fun i ↦ h.fine (Sum.inl i)⟩

/-- The size of the finer field of a step less the unit. -/
theorem coarseSize_step_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {k m : ℕ} {V : Link4D (N k) → carrierRange L}
    {U : ChainIdx N k (m + 1) → carrierRange L} (h : NearUnit L N ϑ V U)
    (ℓ : Link4D (N (k + m))) :
    coarseSize (carrierMatField L (fun e : Link4D (N (k + m + 1)) ↦ U (Sum.inr e)) - 1) ℓ ≤
      1920 * ϑ :=
  coarseSize_le_mul hϑ (fun e ↦ by
    rw [ringNorm_eq_frobNorm]
    exact h.fine (Sum.inr e)) ℓ

/-- The rate of the first order at the step `j`. -/
def firstRate (C ϑ : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  C * (a j * (1921 * ϑ) + (1 + Real.log (a j)))

/-- The rate of the error of the second order at the step `j`. -/
def secondRate (C ϑ : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  C * (a j * (1921 * ϑ) + Real.sqrt (a j) * (1 + Real.log (a j)) ^ 2)

variable {C b₁ a₀ : ℝ}

/-- **THE FIRST DERIVATIVE OF THE KERNELS OF A CHAIN NEAR THE UNIT FIELD.** -/
theorem abs_first_chainKernel_le (hB : KernelBounds L C b₁ a₀) {a : ℕ → ℝ} (ha : ∀ j, a₀ ≤ a j)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : 1920 * ϑ ≤ b₁) (k : ℕ) :
    ∀ (m : ℕ) {V : Link4D (N k) → carrierRange L} {U : ChainIdx N k m → carrierRange L}
      {z : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)}, NearUnit L N ϑ V U → AlgDir L N z →
      |rightDers [z] (chainKernel N a Rt (matrixHom L) k m) (chainPoint L N k m V U)| ≤
        chainLin N (firstRate C ϑ a) k m z := by
  intro m
  induction m with
  | zero =>
    intro V U z _ _
    have h : rightDers [z] (chainKernel N a Rt (matrixHom L) k 0) (chainPoint L N k 0 V U) = 0 :=
      rightDers_zero_fun _ _
    rw [h, abs_zero]
    exact le_rfl
  | succ m ih =>
    intro V U z hV hz
    have h1 := ih (nearUnit_init hV) (algDir_init hz)
    rw [rightDers_chainKernel_succ N a Rt (unitaryHom_matrixHom L).cont]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hD := coarseSize_step_le hϑ0 hV ℓ
    have hd := nearUnit_last (nearUnit_init hV) ℓ
    have k1 := hB.first (N (k + m)) (N (k + m + 1)) (a (k + m)) (ha _) ℓ
      (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (fun e ↦ U (Sum.inr e)) (hD.trans hϑ)
      (stepCLM N k m z) (algDir_last (algDir_init hz)) (fun e ↦ hz.fine (Sum.inr e))
    rw [stepCLM_chainPoint]
    refine k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB.nonneg)
      (kernelSize_nonneg _ _))
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) ?_) le_rfl
    linarith [ha (k + m), hB.one_le]

/-- **THE SECOND DERIVATIVE OF THE KERNELS OF A CHAIN NEAR THE UNIT FIELD AGAINST ITS FORM**: the
    form of the squares of the differences to the stapled averages, up to the sum over the steps
    of the products of the sizes with the rate `C (a · 1921 ϑ + √a (1 + log a)²)`. -/
theorem abs_second_chainKernel_sub_le (hB : KernelBounds L C b₁ a₀) {a : ℕ → ℝ}
    (ha : ∀ j, a₀ ≤ a j) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : 1920 * ϑ ≤ b₁) (k : ℕ) :
    ∀ (m : ℕ) {V : Link4D (N k) → carrierRange L} {U : ChainIdx N k m → carrierRange L}
      {z w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)}, NearUnit L N ϑ V U →
      AlgDir L N z → AlgDir L N w →
      |rightDers [z, w] (chainKernel N a Rt (matrixHom L) k m) (chainPoint L N k m V U) -
          chainBil N (frobBil L.repDim) a k m z w| ≤
        chainErr N (secondRate C ϑ a) k m z w := by
  intro m
  induction m with
  | zero =>
    intro V U z w _ _ _
    have h : rightDers [z, w] (chainKernel N a Rt (matrixHom L) k 0) (chainPoint L N k 0 V U) =
      0 := rightDers_zero_fun _ _
    rw [h]
    change |(0 : ℝ) - 0| ≤ 0
    rw [sub_zero, abs_zero]
  | succ m ih =>
    intro V U z w hV hz hw
    have h1 := ih (nearUnit_init hV) (algDir_init hz) (algDir_init hw)
    rw [rightDers_chainKernel_succ N a Rt (unitaryHom_matrixHom L).cont, chainBil_succ]
    have e1 : ∀ A B D E : ℝ, A - B - (D + E) = (A - D) - (B + E) := fun A B D E ↦ by ring
    rw [e1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hD := coarseSize_step_le hϑ0 hV ℓ
    have hd := nearUnit_last (nearUnit_init hV) ℓ
    have k1 := hB.second (N (k + m)) (N (k + m + 1)) (a (k + m)) (ha _) ℓ
      (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (fun e ↦ U (Sum.inr e)) (hD.trans hϑ)
      (stepCLM N k m z) (stepCLM N k m w) (algDir_last (algDir_init hz))
      (fun e ↦ hz.fine (Sum.inr e)) (algDir_last (algDir_init hw)) (fun e ↦ hw.fine (Sum.inr e))
    rw [stepCLM_chainPoint, frobBil_apply, stepDiff_apply, stepDiff_apply]
    refine k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB.nonneg)
      (mul_nonneg (kernelSize_nonneg _ _) (kernelSize_nonneg _ _)))
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) ?_) le_rfl
    linarith [ha (k + m), hB.one_le]

/-- **THE THIRD DERIVATIVE OF THE KERNELS OF A CHAIN NEAR THE UNIT FIELD.** -/
theorem abs_third_chainKernel_le (hB : KernelBounds L C b₁ a₀) {a : ℕ → ℝ} (ha : ∀ j, a₀ ≤ a j)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : 1920 * ϑ ≤ b₁) (k : ℕ) :
    ∀ (m : ℕ) {V : Link4D (N k) → carrierRange L} {U : ChainIdx N k m → carrierRange L}
      {z w v : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)}, NearUnit L N ϑ V U →
      AlgDir L N z → AlgDir L N w → AlgDir L N v →
      |rightDers [z, w, v] (chainKernel N a Rt (matrixHom L) k m) (chainPoint L N k m V U)| ≤
        chainCub N (fun j ↦ C * a j) k m z w v := by
  intro m
  induction m with
  | zero =>
    intro V U z w v _ _ _ _
    have h : rightDers [z, w, v] (chainKernel N a Rt (matrixHom L) k 0)
      (chainPoint L N k 0 V U) = 0 := rightDers_zero_fun _ _
    rw [h, abs_zero]
    exact le_rfl
  | succ m ih =>
    intro V U z w v hV hz hw hv
    have h1 := ih (nearUnit_init hV) (algDir_init hz) (algDir_init hw) (algDir_init hv)
    rw [rightDers_chainKernel_succ N a Rt (unitaryHom_matrixHom L).cont]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hD := coarseSize_step_le hϑ0 hV ℓ
    rw [stepCLM_chainPoint]
    exact hB.third (N (k + m)) (N (k + m + 1)) (a (k + m)) (ha _) ℓ
      (lastGroup L N k m V fun i ↦ U (Sum.inl i)) (fun e ↦ U (Sum.inr e)) (hD.trans hϑ)
      (stepCLM N k m z) (stepCLM N k m w) (stepCLM N k m v) (fun e ↦ hz.fine (Sum.inr e))
      (fun e ↦ hw.fine (Sum.inr e)) (fun e ↦ hv.fine (Sum.inr e))

end Near

/-! ## Section 5. The joint potential of a chain near the unit field against its model -/

section ErrorKernel

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] (M : Type) [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M]

/-- **The kernel of the error of a chain**: the matrix of the sizes with the rates `R`, and a kernel
    `e` of the finest level. -/
def errKer (R : ℕ → ℝ) (k m : ℕ) (e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ)
    (i j : ChainIdx N k m) : ℝ := sizeMat N M R k m i j + lowMat N k m e i j

variable {N} {R : ℕ → ℝ} {k m : ℕ} {e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}

omit [∀ k μ, NeZero (N k μ)] in
theorem lowMat_nonneg (he : ∀ i j, 0 ≤ e i j) (i j : ChainIdx N k m) :
    0 ≤ lowMat N k m e i j := by
  cases m with
  | zero => exact Empty.elim i
  | succ m =>
    rcases i with i | i
    · exact le_rfl
    · rcases j with j | j
      · exact le_rfl
      · exact he i j

omit [NormedAlgebra ℝ M] in
theorem errKer_nonneg (hR : ∀ j, 0 ≤ R j) (he : ∀ i j, 0 ≤ e i j) (i j : ChainIdx N k m) :
    0 ≤ errKer N M R k m e i j :=
  add_nonneg (sizeMat_nonneg N hR k m i j) (lowMat_nonneg he i j)

omit [NormedAlgebra ℝ M] in
/-- A row of the matrix of the sizes under a weight at most `K` times an exponential of the
    distance. -/
theorem sum_weight_sizeMat_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {Rmax K α : ℝ}
    (hR0 : ∀ j, 0 ≤ R j) (hR : ∀ j, R j ≤ Rmax) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hα1 : α * 2 ^ m ≤ 1 / 3) (i : ChainIdx N k m) {ρ : ChainIdx N k m → ℝ}
    (hρ : ∀ j, ρ j ≤ K * Real.exp (α * chainDist N k m i j)) :
    ∑ j, ρ j * sizeMat N M R k m i j ≤ K * (88519680 * Rmax * 3 ^ m) := by
  have h1 := sum_sizeMat_exp_le N (M := M) hN hR0 hR k m hα hα1 i
  have h2 : ∀ j, ρ j * sizeMat N M R k m i j ≤
      K * (sizeMat N M R k m i j * Real.exp (α * chainDist N k m i j)) := fun j ↦
    (mul_le_mul_of_nonneg_right (hρ j) (sizeMat_nonneg N hR0 k m i j)).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun j _ ↦ h2 j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h1 hK

omit [NormedAlgebra ℝ M] in
/-- **THE WEIGHTED ROWS OF THE KERNEL OF THE ERROR**, from those of the kernel of the finest
    level. -/
theorem sum_weight_errKer_row_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {Rmax K α E : ℝ}
    (hR0 : ∀ j, 0 ≤ R j) (hR : ∀ j, R j ≤ Rmax) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hα1 : α * 2 ^ m ≤ 1 / 3) (i : ChainIdx N k m) {ρ : ChainIdx N k m → ℝ}
    (hρ : ∀ j, ρ j ≤ K * Real.exp (α * chainDist N k m i j))
    (hE : ∑ j, ρ j * lowMat N k m e i j ≤ E) :
    ∑ j, ρ j * errKer N M R k m e i j ≤ K * (88519680 * Rmax * 3 ^ m) + E := by
  have h : ∑ j, ρ j * errKer N M R k m e i j =
      ∑ j, ρ j * sizeMat N M R k m i j + ∑ j, ρ j * lowMat N k m e i j := by
    unfold errKer
    simp only [mul_add, Finset.sum_add_distrib]
  rw [h]
  exact add_le_add (sum_weight_sizeMat_le M hN hR0 hR hK hα hα1 i hρ) hE

omit [NormedAlgebra ℝ M] in
/-- **THE WEIGHTED COLUMNS OF THE KERNEL OF THE ERROR.** -/
theorem sum_weight_errKer_col_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {Rmax K α E : ℝ}
    (hR0 : ∀ j, 0 ≤ R j) (hR : ∀ j, R j ≤ Rmax) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hα1 : α * 2 ^ m ≤ 1 / 3) (j : ChainIdx N k m) {ρ : ChainIdx N k m → ℝ}
    (hρ : ∀ i, ρ i ≤ K * Real.exp (α * chainDist N k m j i))
    (hE : ∑ i, ρ i * lowMat N k m e i j ≤ E) :
    ∑ i, ρ i * errKer N M R k m e i j ≤ K * (88519680 * Rmax * 3 ^ m) + E := by
  have h : ∑ i, ρ i * errKer N M R k m e i j =
      ∑ i, ρ i * sizeMat N M R k m j i + ∑ i, ρ i * lowMat N k m e i j := by
    unfold errKer
    simp only [mul_add, Finset.sum_add_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ congrArg (ρ i * ·) ?_)
    exact chainMat_symm N _ R k m i j
  rw [h]
  exact add_le_add (sum_weight_sizeMat_le M hN hR0 hR hK hα hα1 j hρ) hE

end ErrorKernel

section Potential

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **The second derivative of a function of link fields at the field `W` against `κ` times the form
    of a matrix `q` of the links**: the difference is at most the form of the kernel `e` at the
    norms. -/
def NearMat {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] (F : (Link4D N₀ → 𝓜) → ℝ)
    (W : Link4D N₀ → 𝓜) (κ : ℝ) (q e : Link4D N₀ → Link4D N₀ → ℝ) : Prop :=
  ∀ x y : Link4D N₀ → 𝓜, (∀ i, x i ∈ 𝔤) → (∀ i, y i ∈ 𝔤) →
    |rightDers [x, y] F W - κ * matForm (frobBil L.repDim) q x y| ≤
      ∑ i, ∑ j, e i j * (frobNorm (x i) * frobNorm (y j))

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **THE MODEL OF THE SECOND DERIVATIVE OF THE POTENTIAL OF A CHAIN**, the coarse directions with
    it: the kernels of the steps with the sharpnesses `κ b j`, and `κ` times the matrix `q` at the
    finest field. -/
def chainModel (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ)
    (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ) :
    ((Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) →ₗ[ℝ]
      ((Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) →ₗ[ℝ] ℝ :=
  chainBil N (frobBil L.repDim) (fun j ↦ κ * b j) k m +
    κ • (matBil (frobBil L.repDim) q).compl₁₂ (lastCLM (M := 𝓜) N k m).toLinearMap
      (lastCLM (M := 𝓜) N k m).toLinearMap

theorem chainModel_apply (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ)
    (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ)
    (z w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) :
    chainModel L N κ b k m q z w = chainBil N (frobBil L.repDim) (fun j ↦ κ * b j) k m z w +
      κ * matForm (frobBil L.repDim) q (lastCLM N k m z) (lastCLM N k m w) := by
  change chainBil N (frobBil L.repDim) (fun j ↦ κ * b j) k m z w +
    κ • matBil (frobBil L.repDim) q (lastCLM N k m z) (lastCLM N k m w) = _
  rw [matBil_apply, smul_eq_mul]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The matrix of a chain with all the sharpnesses multiplied by one number. -/
theorem chainMat_mul (c : (j : ℕ) → Link4D (N j) → Link4D (N (j + 1)) → ℝ) (κ : ℝ) (b : ℕ → ℝ)
    (k m : ℕ) (i j : ChainIdx N k m) :
    chainMat N c (fun j ↦ κ * b j) k m i j = κ * chainMat N c b k m i j := by
  induction m with
  | zero => exact (mul_zero _).symm
  | succ m ih =>
    change extMat (B := Link4D (N (k + m + 1))) (chainMat N c (fun j ↦ κ * b j) k m) i j +
        κ * b (k + m) * ∑ ℓ : Link4D (N (k + m)), stepRow N c k m ℓ i * stepRow N c k m ℓ j =
      κ * (extMat (B := Link4D (N (k + m + 1))) (chainMat N c b k m) i j +
        b (k + m) * ∑ ℓ : Link4D (N (k + m)), stepRow N c k m ℓ i * stepRow N c k m ℓ j)
    have h : extMat (B := Link4D (N (k + m + 1))) (chainMat N c (fun j ↦ κ * b j) k m) i j =
        κ * extMat (B := Link4D (N (k + m + 1))) (chainMat N c b k m) i j := by
      rcases i with i | i
      · rcases j with j | j
        · exact ih i j
        · exact (mul_zero _).symm
      · exact (mul_zero _).symm
    rw [h]
    ring

/-- **Between directions with the coarse part zero the model is the form of `κ` times the matrix of
    the chain with `q` at its finest level**: for the matrix of the exact tower this is the model of
    root 2786 (`towerChainMat`, `towerChain_model`). -/
theorem chainModel_zero_left (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ)
    (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ) (x y : ChainIdx N k m → 𝓜) :
    chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x) (0, y) =
      matForm (frobBil L.repDim) (fun i j ↦ κ *
        (chainMat N (fun _ ↦ stapCoeff) b k m i j + lowMat N k m q i j)) x y := by
  have e1 : lastCLM N k m ((0 : Link4D (N k) → 𝓜), x) = finestVal N k m x :=
    lastField_zero_left N k m x
  have e2 : lastCLM N k m ((0 : Link4D (N k) → 𝓜), y) = finestVal N k m y :=
    lastField_zero_left N k m y
  rw [chainModel_apply, chainBil_zero_left, e1, e2, matForm_smul_mat, matForm_add_mat,
    matForm_lowMat, mul_add]
  refine congrArg (· + _) ?_
  rw [← matForm_smul_mat]
  exact congrArg (fun K ↦ matForm (frobBil L.repDim) K x y)
    (funext fun i ↦ funext fun j ↦ chainMat_mul N _ κ b k m i j)

variable {L N} {C b₁ a₀ : ℝ}

/-- **THE SECOND DERIVATIVE OF THE JOINT POTENTIAL OF A CHAIN NEAR THE UNIT FIELD AGAINST ITS
    MODEL**, coarse directions with it: up to the products of the sizes over the steps, and the
    error of the finest potential at the finest field. -/
theorem abs_second_chainPotential_sub_le (hB : KernelBounds L C b₁ a₀) {κ : ℝ} {b : ℕ → ℝ}
    (ha : ∀ j, a₀ ≤ κ * b j) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : 1920 * ϑ ≤ b₁) {k m : ℕ}
    {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : ContDiff ℝ ∞ F)
    {q e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} {V : Link4D (N k) → carrierRange L}
    {U : ChainIdx N k m → carrierRange L} (hV : NearUnit L N ϑ V U)
    (hq : NearMat L F (carrierMatField L (lastGroup L N k m V U)) κ q e)
    {z w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)} (hz : AlgDir L N z)
    (hw : AlgDir L N w) :
    |rightDers [z, w] (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F)
          (chainPoint L N k m V U) - chainModel L N κ b k m q z w| ≤
      chainErr N (secondRate C ϑ fun j ↦ κ * b j) k m z w +
        ∑ i, ∑ j, e i j * (frobNorm (lastCLM N k m z i) * frobNorm (lastCLM N k m w j)) := by
  have h1 := abs_second_chainKernel_sub_le hB ha hϑ0 hϑ k m hV hz hw
  have h2 := hq (lastCLM N k m z) (lastCLM N k m w) (algDir_last hz) (algDir_last hw)
  rw [rightDers_chainPotential N _ Rt (unitaryHom_matrixHom L).cont k m hF, chainModel_apply,
    lastCLM_chainPoint]
  have e1 : ∀ A B D E : ℝ, A + B - (D + E) = (A - D) + (B - E) := fun A B D E ↦ by ring
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The error of the finest level through the matrix of the finest level, the coarse part zero or
    one step at least. -/
theorem sum_last_eq_lowMat {k m : ℕ} (e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ)
    (x y : ChainIdx N k m → 𝓜) :
    ∑ i, ∑ j, e i j * (frobNorm (finestVal N k m x i) * frobNorm (finestVal N k m y j)) =
      ∑ i, ∑ j, lowMat N k m e i j * (frobNorm (x i) * frobNorm (y j)) := by
  have h := matForm_lowMat N (LinearMap.mul ℝ ℝ) k m e (fun i ↦ frobNorm (x i))
    fun i ↦ frobNorm (y i)
  have e1 : ∀ v : ChainIdx N k m → 𝓜, finestVal N k m (fun i ↦ frobNorm (v i)) =
      fun i ↦ frobNorm (finestVal N k m v i) := fun v ↦ by
    cases m with
    | zero => exact funext fun _ ↦ frobNorm_zero.symm
    | succ m => rfl
  rw [e1, e1] at h
  exact h.symm

/-- **THE SECOND DERIVATIVE ALONG THE FREE LINKS NEAR THE UNIT FIELD AGAINST THE MODEL**: the kernel
    of the error is `errKer`, whose weighted rows and columns are bounded by
    `sum_weight_errKer_row_le` and `sum_weight_errKer_col_le`. -/
theorem abs_second_free_sub_le (hB : KernelBounds L C b₁ a₀) {κ : ℝ} {b : ℕ → ℝ}
    (ha : ∀ j, a₀ ≤ κ * b j) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : 1920 * ϑ ≤ b₁) {k m : ℕ}
    {F : (Link4D (N (k + m)) → 𝓜) → ℝ} (hF : ContDiff ℝ ∞ F)
    {q e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ} {V : Link4D (N k) → carrierRange L}
    {U : ChainIdx N k m → carrierRange L} (hV : NearUnit L N ϑ V U)
    (hq : NearMat L F (carrierMatField L (lastGroup L N k m V U)) κ q e)
    {x y : ChainIdx N k m → 𝓜} (hx : ∀ i, x i ∈ 𝔤) (hy : ∀ i, y i ∈ 𝔤) :
    |rightDers [((0 : Link4D (N k) → 𝓜), x), (0, y)]
          (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F) (chainPoint L N k m V U) -
        matForm (frobBil L.repDim) (fun i j ↦ κ *
          (chainMat N (fun _ ↦ stapCoeff) b k m i j + lowMat N k m q i j)) x y| ≤
      ∑ i, ∑ j, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i j *
        (frobNorm (x i) * frobNorm (y j)) := by
  have hz : ∀ ℓ, (0 : Link4D (N k) → 𝓜) ℓ ∈ 𝔤 := fun _ ↦ Submodule.zero_mem _
  have h := abs_second_chainPotential_sub_le hB ha hϑ0 hϑ hF hV hq (z := (0, x)) (w := (0, y))
    ⟨hz, hx⟩ ⟨hz, hy⟩
  rw [chainModel_zero_left] at h
  refine h.trans (le_of_eq ?_)
  have e1 : ∀ v : ChainIdx N k m → 𝓜,
      lastCLM N k m ((0 : Link4D (N k) → 𝓜), v) = finestVal N k m v :=
    fun v ↦ lastField_zero_left N k m v
  have e2 := chainErr_eq N (M := 𝓜) (secondRate C ϑ fun j ↦ κ * b j) k m (0, x) (0, y)
  have e3 : ∀ R : ℝ, (fun ℓ : Link4D (N k) ↦ R * ‖(0 : Link4D (N k) → 𝓜) ℓ‖) = fun _ ↦ 0 :=
    fun R ↦ funext fun ℓ ↦ by rw [Pi.zero_apply, norm_zero, mul_zero]
  have e4 : ∀ (n : ℕ) (i : ChainIdx N k n), srcOf N 𝓜 k (fun _ ↦ 0) n i = 0 := fun n ↦ by
    induction n with
    | zero => exact fun i ↦ rfl
    | succ n ih =>
      rintro (i | i)
      · exact ih i
      · refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        cases n with
        | zero => exact zero_mul _
        | succ n => exact zero_mul _
  have e5 : topPair N (secondRate C ϑ fun j ↦ κ * b j) k
      (fun ℓ ↦ ‖(0 : Link4D (N k) → 𝓜) ℓ‖) (fun ℓ ↦ ‖(0 : Link4D (N k) → 𝓜) ℓ‖) m = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      refine (congrArg (_ * ·) (Finset.sum_eq_zero fun ℓ _ ↦ ?_)).trans (mul_zero _)
      have h0 : ‖(0 : Link4D (N k) → 𝓜) ℓ‖ = 0 := norm_zero
      change ‖(0 : Link4D (N k) → 𝓜) ℓ‖ * ‖(0 : Link4D (N k) → 𝓜) ℓ‖ = 0
      rw [h0, mul_zero]
  simp only [e3, e4, e5, zero_mul, Finset.sum_const_zero, add_zero] at e2
  rw [e2, e1, e1, sum_last_eq_lowMat]
  unfold matForm errKer
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.mul_apply']
  change _ * (‖x i‖ * ‖y j‖) + _ = _
  rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm, add_mul]

end Potential

end

end Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
