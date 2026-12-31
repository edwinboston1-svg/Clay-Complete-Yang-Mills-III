/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ObstructionsAAndBFrontier4D
import Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
import Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
import Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
/-!
# The model of a chain of block steps and the exponential decay of its solutions

Namespace `Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`ChainIdx`, `chainFrozen` (root 2762): the free links of `m` block steps, one level after the
other, and the links held at the unit; `ModelForm`, `freeDirs` (roots 2760, 2759): a model of the
second derivative of a potential along the free links, with a kernel for its solutions;
`iterBlockSchurForm4D`, `linStapledAvg`: the quadratic form of `J` block steps and the stapled
average; `iterBlockSchurForm4D_ge_curl` (root 2486): the form from below by the curl form at every
depth; `abs_polarOf_iterBlockSchurForm4D_singleLink_le` (root 2775): the decay of its polar on
single links; `sharpNonTree_plaq_stapled_sum_le`: a field that vanishes on the trees of the blocks
from its average and its curl; `combes_thomas_exp_decay` (root 1362).

## What it proves

1. `matForm`, `matForm_rows`, `matForm_pull`, `matForm_extMat`, `matForm_frob_ge`: the form of a
   real matrix on fields with values in any real space, and its bound from below on matrix fields
   from the one on real fields.
2. `modelForm_kernelModel`, `modelForm_of_weighted_rows`: A SYMMETRIC MATRIX THAT IS AT LEAST `c₀`
   ON THE FIELDS THAT VANISH ON `S`, WITH ROWS OF A WEIGHTED SUM AT MOST `R`, IS A MODEL WHOSE
   SOLUTIONS FALL EXPONENTIALLY in the distance, at the rate `min 1 (c₀ / (2 R)) α₀` with the size
   `2 / (κ c₀)`, for `κ` times the matrix and every `κ > 0`.
3. `towerKernel`, `iterBlockSchurForm4D_eq_kerForm`, `abs_towerKernel_le`,
   `sum_abs_towerKernel_exp_le`: THE FORM OF THE EXACT TOWER AS A KERNEL ON THE LINKS, with entries
   that fall exponentially at every depth, the depth zero among them, and weighted sums of the rows
   that are numbers of the sharpnesses alone.
4. `stapCoeff`, `linStapledAvg_eq_sum_coeff`: the stapled average through its coefficients: rows sum
   to at most ten, columns to at most eighty, and a link that is read is within three steps of the
   corner of the block.
5. `ShortAverage`: ANY FAMILY OF AVERAGES WITH ROWS, COLUMNS AND RANGE BOUNDED, the stapled one
   among them (`shortAverage_stapled`). `chainMat`: the matrix of a chain of block steps with such
   averages; `matForm_chainMat_succ`: its form, one step apart; `sum_abs_chainMat_exp_le`: its
   weighted rows; `chainCorner`, `chainDist`: the places of the links of all the levels on the
   finest lattice; `sum_chain_exp_le`: the sum over a chain of an exponential of the distance.
6. `chain_coercive`: THE FORM OF A CHAIN FROM BELOW IN THE GAUGE OF THE TREES, for any averages and
   any forms of the levels that lose at a step at most the square of the difference to the average.
7. `towerChainMat`, `towerChainMat_ge`, `towerChain_model`: THE MODEL OF THE FINITE PROBLEM: the
   kernels of the levels `k, …, k + m - 1` with the exact tower at the level `k + m`, `κ` times, is
   a model on the directions of the Lie algebra that vanish on the trees, with solutions bounded by
   `2 / (κ chainFloor)` times the exponential of `chainRate` times the distance;
   `sum_towerChain_green_le`: the rows of that kernel sum to a number of `m`, `amin`, `amax` over
   `κ`. The floor, the rate and the sums are functions of `m`, `amin` and `amax` alone, one for
   every torus, every level `k` and every depth of the tower.

## The row

Root 2760 makes a point near a minimum and exact lifts from a model of the second derivative with a
bound of the kernel of its solutions; root 2762 writes every level of a ladder as one free energy
over the `m` levels below. This module has the model of that free energy, with its kernel.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2`: `slopeCap = 1.1 · 10 ^ (-11)`, `towerSize = 2.3 · 10 ^ 8`,
`curlFloor = 1.3 · 10 ^ (-7)`. The floor, the rows and the rate of the model are about
`10 ^ (-11.6)`, `10 ^ 60` and `10 ^ (-83.7)` at `m = 1`, and `10 ^ (-7858)`, `10 ^ 1775` and
`10 ^ (-10763)` at `m = 3713`, the number of steps from which the third order contracts by four
(root 2780); the rows of the kernel of the solutions then sum to at most `10 ^ 50922 / κ`
(`pq_const.cjs` beside the module's text in the working folder). AGAINST THE QUANTITY THEY ARE USED
WITH: root 2760 takes the row sums as `γ` with `γ ε ≤ 1 / 2`, `ε` the size of the difference of the
second derivative from the model, `κ` times a small number that is chosen after `m`; `κ` is chosen
last.

## The controls

`m = 0`: no free link, the matrix is empty. `m = 1`: the matrix is `a` times the square of the
average plus the form of the exact tower one level finer. A gradient that vanishes at the corners
of the blocks has the form zero: the floor is on the fields that vanish on the trees, where such a
gradient is zero. `κ` doubled: the kernel of the solutions is halved at the same rate.

## The field it works towards

The point near a minimum and the exact lifts of the potential of a chain (`exists_nearMinimum`,
`exists_exact_lift`, root 2760), for the local bounds of a level at the next level (`LevelBounds`,
root 2727; the plan page of the wall, section 24.83, point 8): the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights`
(root 2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise
of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`matForm`; `bil_sum_smul`; `matForm_add_mat`; `matForm_smul_mat`; `matForm_rows`;
`matForm_pull`; `extMat`; `matForm_extMat`; `matBil`; `matBil_apply`; `frobBil`;
`frobBil_apply`; `sum_four_comm`; `matForm_frob_ge`; `abs_matForm_frob_le`; `kernelModel`;
`kernelModel_apply`; `sum_off`; `sum_off_le`; `modelForm_kernelModel`; `exp_mul_sub_one_le`;
`modelForm_of_weighted_rows`; `towerKernel`; `polarOf_tower_eq_kerForm`;
`iterBlockSchurForm4D_eq_kerForm`; `towerKernel_symm`; `towerKernel_zero`; `curlKer_eq_zero`;
`abs_curlKer_le_number`; `towerSize`; `towerSize_pos`; `abs_towerKernel_le`;
`sum_abs_towerKernel_exp_le`; `stapCoeff`; `avgAt`; `linStapledAvg_eq_sum_coeff`;
`abs_add_four_le_four`; `abs_linStapledAvg_le_ten`; `abs_stapCoeff_le`;
`sum_abs_stapCoeff_row_le`; `stapCoeff_eq_zero`; `sum_abs_stapCoeff_col_le`;
`siteInfDist_dbl_le_of_stapCoeff_ne_zero`; `finestVal`; `finestCoeff`; `sum_chain_succ`;
`finestVal_eq_sum`; `ShortAverage`; `shortAverage_stapled`; `stepRow`; `sum_stepRow_smul`;
`chainMat`; `lowMat`; `matForm_chainMat_succ`; `matForm_lowMat`; `lowMat_symm`; `chainMat_symm`;
`chainCorner`; `chainDist`; `chainDist_self`; `chainDist_symm`; `chainDist_triangle`;
`chainDist_nonneg`; `siteInfDist_dbl_dbl_le`; `chainCorner_eq_of_finestCoeff_ne_zero`;
`siteInfDist_le_of_stepRow_ne_zero`; `sum_abs_finestCoeff_row_le`; `sum_abs_finestCoeff_col_le`;
`sum_abs_stepRow_row_le`; `sum_abs_stepRow_col_le`; `sum_abs_chainMat_exp_le`;
`sum_abs_lowMat_exp_le`; `sum_chain_exp_le`; `sum_sq_le_of_zero_on_trees`;
`coarseCurl_real_nonneg`; `chainForm_nonneg`; `sum_finestVal_sq_le`; `chain_coercive`;
`curlFloor`; `curlFloor_pos`; `tower_ge_curl`; `tower_step_le`; `sum_stapCoeff_mul`;
`chainFloor`; `chainRow`; `chainRate`; `chainFloor_pos`; `chainRow_pos`; `chainRate_pos`;
`chainRate_le_one`; `towerChainMat`; `towerChainMat_symm`; `matForm_towerChainMat`;
`towerChainMat_ge`; `sum_abs_towerChainMat_exp_le`; `towerChain_model`;
`sum_towerChain_green_le`.

## The domain of the statements

Sections 1 and 2: any finite set of links with a distance, every compact connected simple Lie group.
Sections 3 and 4: every four-dimensional torus and its double, every depth, sharpnesses in
`[amin, amax]` with `0 < amin`. Sections 5 and 6: every sequence of tori with doubled sides, every
number of steps. Section 7: the boxes `scaleBox4D j Nc`, `k + m ≤ r`, every `κ > 0`, every set of
held links that contains the trees of the blocks.
-/

set_option autoImplicit false

namespace Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D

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

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.ObstructionsAAndBFrontier4D (combes_thomas_exp_decay)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D (freeDirs)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx lastField chainFrozen)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D (sum_shift_site_eq)
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
  (linStapledAvg_map_lin)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (stapAvg_eq_zero_of_two_blocks)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg stapAvg_add)
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
  (stapContracts_real)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
  (iterBlockSchurForm4D_ge_curl)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair IsPotential blockSchurStepForm4D_stapAvg_add_le iterBlockSchurForm4D_succ_eq)
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
  (polarOf polarOf_eq_linkPair_of_isPotential paraLaw_iterBlockSchurForm4D)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (slopeCap slopeCap_pos slopeCap_le chainConst)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum linkPair_single_one exists_linear_levelChain exists_isPotential_of_levelChain
    singleLink_one_eq_single abs_polarOf_iterBlockSchurForm4D_singleLink_le)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (sum_links_exp_le)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
  (kerForm linear_eq_sum_single sqKer abs_sum_mul_le_of_sq single_far_eq_zero curlFun curlKer
    coarseCurlForm_single_le)

/-! ## Section 1. The form of a real matrix on fields with values in a real space -/

section MatForm

variable {J E : Type*} [Fintype J] [AddCommGroup E] [Module ℝ E]

/-- The form of a real matrix `K` on two fields, through a bilinear form `β` of the values. -/
def matForm (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : J → J → ℝ) (x y : J → E) : ℝ :=
  ∑ i, ∑ j, K i j * β (x i) (y j)

omit [Fintype J] in
theorem bil_sum_smul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (r : ι → ℝ) (p : κ → ℝ) (x : ι → E) (y : κ → E) :
    β (∑ i ∈ s, r i • x i) (∑ j ∈ t, p j • y j) =
      ∑ i ∈ s, ∑ j ∈ t, r i * p j * β (x i) (y j) := by
  rw [map_sum β (fun i ↦ r i • x i) s, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul β, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem matForm_add_mat (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K K' : J → J → ℝ) (x y : J → E) :
    matForm β (fun i j ↦ K i j + K' i j) x y = matForm β K x y + matForm β K' x y := by
  unfold matForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _

theorem matForm_smul_mat (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : ℝ) (K : J → J → ℝ) (x y : J → E) :
    matForm β (fun i j ↦ c * K i j) x y = c * matForm β K x y := by
  unfold matForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- The form of a sum of products of rows is the sum of the products of the values of the rows. -/
theorem matForm_rows {Λ : Type*} [Fintype Λ] (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r p : Λ → J → ℝ)
    (x y : J → E) :
    matForm β (fun i j ↦ ∑ ℓ, r ℓ i * p ℓ j) x y =
      ∑ ℓ, β (∑ i, r ℓ i • x i) (∑ j, p ℓ j • y j) := by
  unfold matForm
  simp only [bil_sum_smul, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- The form of a matrix read through rows is the form of the matrix at the values of the rows. -/
theorem matForm_pull {Λ : Type*} [Fintype Λ] (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : Λ → Λ → ℝ)
    (r : Λ → J → ℝ) (x y : J → E) :
    matForm β (fun i j ↦ ∑ ℓ, ∑ ℓ', q ℓ ℓ' * (r ℓ i * r ℓ' j)) x y =
      matForm β q (fun ℓ ↦ ∑ i, r ℓ i • x i) fun ℓ ↦ ∑ j, r ℓ j • y j := by
  have e : (fun i j ↦ ∑ ℓ, ∑ ℓ', q ℓ ℓ' * (r ℓ i * r ℓ' j)) =
      fun i j ↦ ∑ p : Λ × Λ, q p.1 p.2 * r p.1 i * r p.2 j := by
    funext i j
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦
      (mul_assoc _ _ _).symm
  rw [e, matForm_rows β (fun (p : Λ × Λ) i ↦ q p.1 p.2 * r p.1 i) (fun (p : Λ × Λ) j ↦ r p.2 j),
    Fintype.sum_prod_type]
  unfold matForm
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  have h : ∑ i, (q ℓ ℓ' * r ℓ i) • x i = q ℓ ℓ' • ∑ i, r ℓ i • x i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
  rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The extension of a matrix by zero to a larger set of indices. -/
def extMat {A B : Type*} (K : A → A → ℝ) : A ⊕ B → A ⊕ B → ℝ :=
  Sum.elim (fun i ↦ Sum.elim (K i) fun _ ↦ 0) fun _ _ ↦ 0

omit [Fintype J] in
theorem matForm_extMat {A B : Type*} [Fintype A] [Fintype B] (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (K : A → A → ℝ) (x y : A ⊕ B → E) :
    matForm β (extMat K) x y =
      matForm β K (fun i ↦ x (Sum.inl i)) fun i ↦ y (Sum.inl i) := by
  unfold matForm
  rw [Fintype.sum_sum_type]
  have h : ∑ b : B, ∑ j, extMat (B := B) K (Sum.inr b) j * β (x (Sum.inr b)) (y j) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ zero_mul _
  rw [h, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sum_type]
  have h' : ∑ b : B, extMat (B := B) K (Sum.inl i) (Sum.inr b) *
      β (x (Sum.inl i)) (y (Sum.inr b)) = 0 := Finset.sum_eq_zero fun b _ ↦ zero_mul _
  rw [h', add_zero]
  rfl

/-- The form of a real matrix as a bilinear map. -/
def matBil (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : J → J → ℝ) : (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, K i j • β.compl₁₂ (LinearMap.proj i : (J → E) →ₗ[ℝ] E) (LinearMap.proj j)

theorem matBil_apply (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : J → J → ℝ) (x y : J → E) :
    matBil β K x y = matForm β K x y := by
  unfold matBil matForm
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- The real inner product of two matrices as a bilinear form. -/
def frobBil (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ frobInner
    (fun A B C ↦ by
      rw [frobInner_symm, frobInner_add_right, frobInner_symm C A, frobInner_symm C B])
    (fun c A B ↦ by
      rw [frobInner_symm, frobInner_smul_right, frobInner_symm B A, smul_eq_mul])
    (fun A B C ↦ frobInner_add_right A B C)
    (fun c A B ↦ by rw [frobInner_smul_right, smul_eq_mul])

theorem frobBil_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobBil d A B = frobInner A B := rfl

omit [Fintype J] in
theorem sum_four_comm {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid M] (F : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- **THE FORM OF A REAL MATRIX ON MATRIX FIELDS FROM BELOW**, by its bound from below on real
    fields: the entries of the matrices are real fields. -/
theorem matForm_frob_ge {d : ℕ} {S : Finset J} {K : J → J → ℝ} {c : ℝ}
    (hcoer : ∀ v : J → ℝ, (∀ j ∈ S, v j = 0) →
      c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, K i j * (v i * v j))
    {x : J → Matrix (Fin d) (Fin d) ℂ} (hx : ∀ j ∈ S, x j = 0) :
    c * ∑ j, frobNorm (x j) ^ 2 ≤ matForm (frobBil d) K x x := by
  have e1 : matForm (frobBil d) K x x = ∑ p : Fin d, ∑ q : Fin d,
      (∑ i, ∑ j, K i j * ((x i p q).re * (x j p q).re) +
        ∑ i, ∑ j, K i j * ((x i p q).im * (x j p q).im)) := by
    have h : ∀ i j, K i j * frobBil d (x i) (x j) = ∑ p : Fin d, ∑ q : Fin d,
        (K i j * ((x i p q).re * (x j p q).re) + K i j * ((x i p q).im * (x j p q).im)) := by
      intro i j
      rw [frobBil_apply, frobInner_apply_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ mul_add _ _ _
    unfold matForm
    simp only [h]
    rw [sum_four_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.sum_add_distrib]
  have e2 : c * ∑ j, frobNorm (x j) ^ 2 = ∑ p : Fin d, ∑ q : Fin d,
      (c * ∑ j, (x j p q).re ^ 2 + c * ∑ j, (x j p q).im ^ 2) := by
    have h : ∀ j, frobNorm (x j) ^ 2 =
        ∑ p : Fin d, ∑ q : Fin d, ((x j p q).re ^ 2 + (x j p q).im ^ 2) := fun j ↦ by
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    simp only [h]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_add_distrib, mul_add]
  rw [e1, e2]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ add_le_add ?_ ?_
  · exact hcoer (fun j ↦ (x j p q).re) fun j hj ↦ by rw [hx j hj]; rfl
  · exact hcoer (fun j ↦ (x j p q).im) fun j hj ↦ by rw [hx j hj]; rfl

theorem abs_matForm_frob_le {d : ℕ} (K : J → J → ℝ) (x y : J → Matrix (Fin d) (Fin d) ℂ) :
    |matForm (frobBil d) K x y| ≤
      ∑ i, ∑ j, |K i j| * (frobNorm (x i) * frobNorm (y j)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_frobInner_le_frobNorm_mul _ _) (abs_nonneg _)

end MatForm

/-! ## Section 2. A coercive matrix with falling entries is a model of the second derivative -/

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J] [DecidableEq J]

/-- **The form of a real matrix on the directions of the links off `S`.** -/
def kernelModel (S : Finset J) (K : J → J → ℝ) : freeDirs L S →ₗ[ℝ] freeDirs L S →ₗ[ℝ] ℝ :=
  (matBil (frobBil L.repDim) K).domRestrict₁₂ (freeDirs L S) (freeDirs L S)

omit [DecidableEq J] in
theorem kernelModel_apply (S : Finset J) (K : J → J → ℝ) (z y : freeDirs L S) :
    kernelModel L S K z y = matForm (frobBil L.repDim) K z.1 y.1 :=
  matBil_apply _ _ _ _

/-- The sum over all the links of a function that vanishes on `S` is its sum over the others. -/
theorem sum_off {M : Type*} [AddCommMonoid M] (S : Finset J) {F : J → M}
    (hF : ∀ j ∈ S, F j = 0) : ∑ j, F j = ∑ a : {j // j ∉ S}, F a.1 := by
  refine (Fintype.sum_subtype_add_sum_subtype (fun j ↦ j ∈ S) F).symm.trans ?_
  exact (congrArg (· + _) (Finset.sum_eq_zero fun a _ ↦ hF a.1 a.2)).trans (zero_add _)

theorem sum_off_le (S : Finset J) {F : J → ℝ} (hF : ∀ j, 0 ≤ F j) :
    ∑ a : {j // j ∉ S}, F a.1 ≤ ∑ j, F j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ j ∈ S) F]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun a _ ↦ hF a.1)

omit [DecidableEq J] in
/-- **A COERCIVE SYMMETRIC MATRIX WHOSE ENTRIES FALL IN A DISTANCE IS A MODEL WHOSE SOLUTIONS FALL
    EXPONENTIALLY.** On the fields that vanish on `S` the matrix is at least `c`; the weighted sums
    of its rows less the sums of its rows are at most `c / 2`. Then a direction `z` off `S` with
    `|H z y| ≤ ∑ l j |y j|` at every `y` has `|z j| ≤ ∑ (2 / c) exp (- α d j i) l i`. -/
theorem modelForm_kernelModel {S : Finset J} {K : J → J → ℝ} (hK : ∀ i j, K i j = K j i)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : J → ℝ, (∀ j ∈ S, v j = 0) →
      c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, K i j * (v i * v j))
    {dst : J → J → ℝ} (h0 : ∀ i, dst i i = 0) (hs : ∀ i j, dst i j = dst j i)
    (ht : ∀ i j k, dst i k ≤ dst i j + dst j k) {α : ℝ} (hα : 0 ≤ α)
    (hhop : ∀ i, ∑ j, |K i j| * (Real.exp (α * dst i j) - 1) ≤ c / 2) :
    ModelForm L S (kernelModel L S K) fun i j ↦ 2 / c * Real.exp (-(α * dst i j)) := by
  classical
  have hnn : ∀ i j, 0 ≤ dst i j := fun i j ↦ by
    have h := ht i j i
    rw [h0, hs j i] at h
    linarith
  have hexp : ∀ i j, 0 ≤ Real.exp (α * dst i j) - 1 := fun i j ↦
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα (hnn i j)))
  have hg : ∀ i j, 0 ≤ 2 / c * Real.exp (-(α * dst i j)) := fun i j ↦ by positivity
  let Kr : Matrix {j // j ∉ S} {j // j ∉ S} ℝ := Matrix.of fun a b ↦ K a.1 b.1
  have hKr : ∀ a b, Kr a b = K a.1 b.1 := fun _ _ ↦ rfl
  have hsymm : Kr.IsSymm := Matrix.IsSymm.ext fun a b ↦ by rw [hKr, hKr, hK]
  have hco : ∀ v : {j // j ∉ S} → ℝ, c * dotProduct v v ≤ dotProduct v (Kr.mulVec v) := by
    intro v
    let w : J → ℝ := fun j ↦ if hj : j ∈ S then 0 else v ⟨j, hj⟩
    have hw : ∀ j ∈ S, w j = 0 := fun j hj ↦ dite_eq_left hj
    have hwa : ∀ a : {j // j ∉ S}, w a.1 = v a := fun a ↦ dite_eq_right a.2
    have h := hcoer w hw
    rw [sum_off S (F := fun j ↦ w j ^ 2) (fun j hj ↦ by rw [hw j hj]; ring),
      sum_off S (F := fun i ↦ ∑ j, K i j * (w i * w j)) (fun i hi ↦
        Finset.sum_eq_zero fun j _ ↦ by rw [hw i hi]; ring)] at h
    have e1 : dotProduct v v = ∑ a : {j // j ∉ S}, w a.1 ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hwa a]; ring
    have e2 : dotProduct v (Kr.mulVec v) =
        ∑ a : {j // j ∉ S}, ∑ j, K a.1 j * (w a.1 * w j) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_off S (F := fun j ↦ K a.1 j * (w a.1 * w j)) (fun j hj ↦ by rw [hw j hj]; ring)]
      change v a * ∑ b, K a.1 b.1 * v b = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hwa a, hwa b]; ring
    rw [e1, e2]
    exact h
  have hhop' : ∀ a : {j // j ∉ S},
      ∑ b, |Kr a b| * (Real.exp (α * dst a.1 b.1) - 1) ≤ c / 2 := fun a ↦
    (sum_off_le S (F := fun j ↦ |K a.1 j| * (Real.exp (α * dst a.1 j) - 1)) fun j ↦
      mul_nonneg (abs_nonneg _) (hexp _ _)).trans (hhop a.1)
  obtain ⟨hdet, hdec⟩ := combes_thomas_exp_decay hsymm hc hco (fun a b ↦ dst a.1 b.1)
    (fun a ↦ h0 _) (fun a b ↦ hs _ _) (fun a b d ↦ ht _ _ _) hα hhop'
  refine ⟨hg, fun z l hl hz j ↦ ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : {j // j ∉ S} → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      ∀ b, h b = ∑ a : {j // j ∉ S}, K a.1 b.1 • z.1 a.1 := ⟨_, fun _ ↦ rfl⟩
  have hmem : ∀ b, h b ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := fun b ↦ by
    rw [hh b]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (z.2.1 a.1)
  have hle : ∀ b : {j // j ∉ S}, frobNorm (h b) ≤ l b.1 := fun b ↦ by
    have hy : (Pi.single b.1 (h b) : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ∈
        freeDirs L S := by
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjb : j = b.1
        · rw [hjb, Pi.single_eq_same]
          exact hmem b
        · rw [Pi.single_eq_of_ne hjb]
          exact Submodule.zero_mem _
      · exact Pi.single_eq_of_ne (fun hjb : j = b.1 ↦ b.2 (by rw [← hjb]; exact hj)) _
    have h1 := hz ⟨_, hy⟩
    have h2 : kernelModel L S K z ⟨_, hy⟩ = frobNorm (h b) ^ 2 := by
      rw [kernelModel_apply, ← frobInner_self_eq_frobNorm_sq]
      unfold matForm
      have e1 : ∀ i, ∑ j, K i j * frobBil L.repDim (z.1 i)
          ((Pi.single b.1 (h b) : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) j) =
          K i b.1 * frobBil L.repDim (z.1 i) (h b) := fun i ↦ by
        rw [Finset.sum_eq_single b.1 (fun j _ hj ↦ by
          rw [Pi.single_eq_of_ne hj, map_zero, mul_zero])
          (fun hn ↦ absurd (Finset.mem_univ _) hn), Pi.single_eq_same]
      simp only [e1]
      rw [sum_off S (fun i hi ↦ by rw [z.2.2 i hi, map_zero, LinearMap.zero_apply, mul_zero])]
      have e2 : frobBil L.repDim (h b) (h b) =
          ∑ a : {j // j ∉ S}, K a.1 b.1 * frobBil L.repDim (z.1 a.1) (h b) := by
        calc frobBil L.repDim (h b) (h b)
            = frobBil L.repDim (∑ a : {j // j ∉ S}, K a.1 b.1 • z.1 a.1) (h b) := by
              rw [← hh b]
          _ = _ := by
              rw [map_sum, LinearMap.sum_apply]
              exact Finset.sum_congr rfl fun a _ ↦ by
                rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact e2.symm
    have h3 : ∑ j, l j * frobNorm
        ((Pi.single b.1 (h b) : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) j) =
        l b.1 * frobNorm (h b) := by
      rw [Finset.sum_eq_single b.1 (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne hj, frobNorm_zero, mul_zero])
        (fun hn ↦ absurd (Finset.mem_univ _) hn), Pi.single_eq_same]
    rw [h2, h3, abs_of_nonneg (sq_nonneg _)] at h1
    by_contra hcon
    have h4 := not_le.mp hcon
    have h5 : 0 < frobNorm (h b) := (hl _).trans_lt h4
    have h6 := mul_lt_mul_of_pos_right h4 h5
    rw [sq] at h1
    linarith
  by_cases hj : j ∈ S
  · rw [z.2.2 j hj, frobNorm_zero]
    exact rowVal_nonneg hg hl j
  have hinv : Kr⁻¹ * Kr = 1 := Matrix.nonsing_inv_mul Kr (isUnit_iff_ne_zero.mpr hdet)
  have hza : z.1 j = ∑ b, Kr⁻¹ ⟨j, hj⟩ b • h b := by
    symm
    calc ∑ b, Kr⁻¹ ⟨j, hj⟩ b • h b
        = ∑ b, ∑ a, (Kr⁻¹ ⟨j, hj⟩ b * Kr b a) • z.1 a.1 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hh b, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul, hK a.1 b.1, hKr]
      _ = ∑ a, (Kr⁻¹ * Kr) ⟨j, hj⟩ a • z.1 a.1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
      _ = z.1 j := by
          rw [hinv, Finset.sum_eq_single (⟨j, hj⟩ : {j // j ∉ S}) (fun b _ hb ↦ by
            rw [Matrix.one_apply_ne (Ne.symm hb), zero_smul])
            (fun hn ↦ absurd (Finset.mem_univ _) hn), Matrix.one_apply_eq, one_smul]
  rw [hza]
  refine (frobNorm_sum_le _ _).trans ?_
  have k1 : ∀ b : {j // j ∉ S}, frobNorm (Kr⁻¹ ⟨j, hj⟩ b • h b) ≤
      2 / c * Real.exp (-(α * dst j b.1)) * l b.1 := fun b ↦ by
    rw [frobNorm_smul]
    exact mul_le_mul (hdec ⟨j, hj⟩ b) (hle b) (frobNorm_nonneg _) (hg _ _)
  refine (Finset.sum_le_sum fun b _ ↦ k1 b).trans ?_
  exact sum_off_le S (F := fun i ↦ 2 / c * Real.exp (-(α * dst j i)) * l i) fun i ↦
    mul_nonneg (hg _ _) (hl i)

theorem exp_mul_sub_one_le {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (s * x) - 1 ≤ s * (Real.exp x - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) (sub_nonneg.mpr hs1) hs0
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  linarith

omit [DecidableEq J] in
/-- **THE SAME FROM ONE WEIGHTED SUM OF THE ROWS.** On the fields that vanish on `S` the symmetric
    matrix `K` is at least `c₀`, and its rows, weighted by the exponential of `α₀` times the
    distance, sum to at most `R`. Then `κ K` is a model whose solutions fall at the rate
    `min 1 (c₀ / (2 R)) α₀`, whatever `κ > 0`. -/
theorem modelForm_of_weighted_rows {S : Finset J} {K : J → J → ℝ} (hK : ∀ i j, K i j = K j i)
    {c₀ R κ α₀ : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) (hκ : 0 < κ) (hα₀ : 0 ≤ α₀)
    (hcoer : ∀ v : J → ℝ, (∀ j ∈ S, v j = 0) →
      c₀ * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, K i j * (v i * v j))
    {dst : J → J → ℝ} (h0 : ∀ i, dst i i = 0) (hs : ∀ i j, dst i j = dst j i)
    (ht : ∀ i j k, dst i k ≤ dst i j + dst j k)
    (hrow : ∀ i, ∑ j, |K i j| * Real.exp (α₀ * dst i j) ≤ R) :
    ModelForm L S (kernelModel L S fun i j ↦ κ * K i j) fun i j ↦
      2 / (κ * c₀) * Real.exp (-(min 1 (c₀ / (2 * R)) * α₀ * dst i j)) := by
  obtain ⟨s, hs'⟩ : ∃ s, s = min 1 (c₀ / (2 * R)) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs']
    exact le_min zero_le_one (by positivity)
  have hs1 : s ≤ 1 := by
    rw [hs']
    exact min_le_left _ _
  have hs2 : s * R ≤ c₀ / 2 := by
    have h1 : s ≤ c₀ / (2 * R) := by
      rw [hs']
      exact min_le_right _ _
    refine (mul_le_mul_of_nonneg_right h1 hR.le).trans (le_of_eq ?_)
    have := hR.ne'
    field_simp
  rw [← hs']
  refine modelForm_kernelModel L (fun i j ↦ by rw [hK]) (mul_pos hκ hc₀) (fun v hv ↦ ?_) h0 hs ht
    (mul_nonneg hs0 hα₀) fun i ↦ ?_
  · have h1 := mul_le_mul_of_nonneg_left (hcoer v hv) hκ.le
    rw [← mul_assoc] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  · have h2 : ∀ j, |κ * K i j| * (Real.exp (s * α₀ * dst i j) - 1) ≤
        κ * s * (|K i j| * Real.exp (α₀ * dst i j)) := fun j ↦ by
      have h3 : Real.exp (s * α₀ * dst i j) - 1 ≤ s * Real.exp (α₀ * dst i j) := by
        rw [mul_assoc]
        refine (exp_mul_sub_one_le hs0 hs1).trans (mul_le_mul_of_nonneg_left ?_ hs0)
        linarith
      rw [abs_mul, abs_of_pos hκ]
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ.le (abs_nonneg (K i j)))
      refine h5.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun j _ ↦ h2 j).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hκ.le hs0)).trans ?_
    have h6 := mul_le_mul_of_nonneg_left hs2 hκ.le
    linarith

end Model

/-! ## Section 3. The kernel of the form of the exact tower -/

section Tower

/-- **The kernel of the form of `J` block steps**: the polar of the form at two single links. -/
def towerKernel (aSeq : ℕ → ℝ) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (e e' : Link4D Nc) : ℝ :=
  polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) (Pi.single e (1 : ℝ)) (Pi.single e' (1 : ℝ))

/-- The polar of the form of `J` block steps is the form of its kernel. -/
theorem polarOf_tower_eq_kerForm {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (X Y : Link4D Nc → ℝ) :
    polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) X Y = kerForm (towerKernel aSeq J Nc) X Y := by
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun i ↦ aSeq (J - 1 - i))
    (fun i ↦ ha _) J
  have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (ha k).le) J Nc
  obtain ⟨T, hT⟩ : ∃ T : (Link4D Nc → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ), T = H 0 := ⟨H 0, rfl⟩
  have key : ∀ X Y : Link4D Nc → ℝ, polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) X Y =
      linkPair (T X) Y := fun X Y ↦ by
    obtain ⟨hU0, hc⟩ := hHU X
    obtain ⟨d, hd⟩ := exists_isPotential_of_levelChain (bSeq := aSeq) hc (fun i _ ↦ rfl) ha
      (r := J) (m := 0) (Nat.zero_add J)
    have hd' : IsPotential (iterBlockSchurForm4D ℝ aSeq J Nc) (T X) X d := by
      have h2 := hd
      rw [hU0] at h2
      rw [hT]
      exact h2
    exact polarOf_eq_linkPair_of_isPotential
      (paraLaw_iterBlockSchurForm4D (fun k ↦ (ha k).le) J Nc) hprops.2.2.1 hd' Y
  have h1 : ∀ e', T X e' = ∑ e, X e * T (Pi.single e (1 : ℝ)) e' := fun e' ↦
    linear_eq_sum_single ((LinearMap.proj e' : (Link4D Nc → ℝ) →ₗ[ℝ] ℝ) ∘ₗ T) X
  have h2 : ∀ e e', T (Pi.single e (1 : ℝ)) e' = towerKernel aSeq J Nc e e' := fun e e' ↦ by
    unfold towerKernel
    rw [key]
    exact (linkPair_single_one _ _).symm
  rw [key X Y, linkPair_eq_sum]
  unfold kerForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [h1 e', Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [h2 e e']; ring

/-- **THE FORM OF `J` BLOCK STEPS IS THE FORM OF ITS KERNEL.** -/
theorem iterBlockSchurForm4D_eq_kerForm {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → ℝ) :
    iterBlockSchurForm4D ℝ aSeq J Nc Y = kerForm (towerKernel aSeq J Nc) Y Y := by
  rw [← polarOf_tower_eq_kerForm ha]
  have hhom := (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (ha k).le) J Nc).2.2.1
  unfold polarOf
  have e1 : Y + Y = (2 : ℝ) • Y := (two_smul ℝ Y).symm
  have e2 : Y - Y = (0 : ℝ) • Y := by rw [sub_self, zero_smul]
  rw [e1, e2, hhom, hhom]
  ring

theorem towerKernel_symm {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (e e' : Link4D Nc) :
    towerKernel aSeq J Nc e e' = towerKernel aSeq J Nc e' e := by
  have hhom := (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (ha k).le) J Nc).2.2.1
  unfold towerKernel polarOf
  have e1 : (Pi.single e (1 : ℝ) : Link4D Nc → ℝ) + Pi.single e' (1 : ℝ) =
      Pi.single e' (1 : ℝ) + Pi.single e (1 : ℝ) := add_comm _ _
  have e2 : (Pi.single e (1 : ℝ) : Link4D Nc → ℝ) - Pi.single e' (1 : ℝ) =
      (-1 : ℝ) • (Pi.single e' (1 : ℝ) - Pi.single e (1 : ℝ)) := by
    rw [neg_smul, one_smul, neg_sub]
  rw [e1, e2, hhom]
  ring

/-- At the depth zero the kernel is the kernel of the curl form. -/
theorem towerKernel_zero (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (e e' : Link4D Nc) : towerKernel aSeq 0 Nc e e' = curlKer e e' := by
  have h : ∀ Y : Link4D Nc → ℝ, iterBlockSchurForm4D ℝ aSeq 0 Nc Y =
      ∑ P : Plaquette4D Nc, curlFun P Y ^ 2 := fun Y ↦ by
    change ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 = _
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  unfold towerKernel polarOf curlKer sqKer
  rw [h, h, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [map_add, map_sub]
  ring

/-- The kernel of the curl form has the range two. -/
theorem curlKer_eq_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {e e' : Link4D N}
    (h : 2 < siteInfDist e.1 e'.1) : curlKer e e' = 0 := by
  have hz : ∀ (P : Plaquette4D N) (e : Link4D N), 1 < siteInfDist P.1 e.1 →
      curlFun P (Pi.single e 1) = 0 := fun P e he ↦ by
    change (Pi.single e (1 : ℝ) : Link4D N → ℝ) (P.1, P.2.1.1) +
        (Pi.single e (1 : ℝ) : Link4D N → ℝ) (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
        (Pi.single e (1 : ℝ) : Link4D N → ℝ) (shiftSite4D P.1 P.2.1.2, P.2.1.1) -
        (Pi.single e (1 : ℝ) : Link4D N → ℝ) (P.1, P.2.1.2) = 0
    rw [single_far_eq_zero he ((siteInfDist_self P.1).le.trans zero_le_one),
      single_far_eq_zero he ((siteInfDist_self P.1).le.trans zero_le_one),
      single_far_eq_zero he (siteInfDist_shiftSite4D_le_one P.1 _),
      single_far_eq_zero he (siteInfDist_shiftSite4D_le_one P.1 _)]
    ring
  unfold curlKer sqKer
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  by_cases h1 : 1 < siteInfDist P.1 e.1
  · rw [hz P e h1, zero_mul]
  · have h2 : 1 < siteInfDist P.1 e'.1 := by
      have t := siteInfDist_triangle e.1 P.1 e'.1
      rw [siteInfDist_symm e.1 P.1] at t
      omega
    rw [hz P e' h2, mul_zero]

theorem abs_curlKer_le_number {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e e' : Link4D N) :
    |curlKer e e'| ≤ 24 := by
  have h : ∀ e : Link4D N, ∑ P : Plaquette4D N, curlFun P (Pi.single e 1) ^ 2 ≤ 24 := fun e ↦ by
    refine le_trans (le_of_eq ?_) (coarseCurlForm_single_le e)
    unfold coarseCurlForm
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  exact abs_sum_mul_le_of_sq (by norm_num) (h e) (h e')

/-- The size of the entries of the kernel of the exact tower. -/
def towerSize (amin amax : ℝ) : ℝ := √(chainConst amin amax) + 72

theorem towerSize_pos (amin amax : ℝ) : 0 < towerSize amin amax := by
  unfold towerSize
  positivity

/-- **THE KERNEL OF THE EXACT TOWER FALLS EXPONENTIALLY AT EVERY DEPTH**, the depth zero among
    them, with a rate and a size that are numbers of the sharpnesses alone. -/
theorem abs_towerKernel_le {aSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k ∧ aSeq k ≤ amax) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (e e' : Link4D Nc) :
    |towerKernel aSeq J Nc e e'| ≤ towerSize amin amax *
      Real.exp (-(slopeCap amin amax / 2 * (siteInfDist e.1 e'.1 : ℝ))) := by
  have ha01 : amin ≤ amax := (ha 0).1.trans (ha 0).2
  have hγ0 := slopeCap_pos h0 ha01
  have hγ1 := slopeCap_le h0 ha01
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    rw [towerKernel_zero]
    by_cases hd : 2 < siteInfDist e.1 e'.1
    · rw [curlKer_eq_zero hd, abs_zero]
      exact mul_nonneg (towerSize_pos _ _).le (Real.exp_pos _).le
    · have hd2 : (siteInfDist e.1 e'.1 : ℝ) ≤ 2 := by exact_mod_cast not_lt.mp hd
      have h1 : -1 ≤ -(slopeCap amin amax / 2 * (siteInfDist e.1 e'.1 : ℝ)) := by
        nlinarith
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-(slopeCap amin amax / 2 *
          (siteInfDist e.1 e'.1 : ℝ))) := by
        refine le_trans ?_ (Real.exp_le_exp.mpr h1)
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      have h3 : (72 : ℝ) ≤ towerSize amin amax := le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have h4 := mul_le_mul h3 h2 (by norm_num) (towerSize_pos amin amax).le
      linarith [abs_curlKer_le_number e e']
  · have h1 := abs_polarOf_iterBlockSchurForm4D_singleLink_le Nc hJ h0 ha e e'
    rw [singleLink_one_eq_single, singleLink_one_eq_single] at h1
    refine h1.trans ?_
    have e1 : slopeCap amin amax * (siteInfDist e'.1 e.1 : ℝ) / 2 =
        slopeCap amin amax / 2 * (siteInfDist e.1 e'.1 : ℝ) := by
      rw [siteInfDist_symm]
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_add_of_nonneg_right (by norm_num)

/-- The weighted sums of the rows of the kernel of the exact tower. -/
theorem sum_abs_towerKernel_exp_le {aSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k ∧ aSeq k ≤ amax) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {α : ℝ} (hα : α ≤ slopeCap amin amax / 4) (e : Link4D Nc) :
    ∑ e', |towerKernel aSeq J Nc e e'| * Real.exp (α * (siteInfDist e.1 e'.1 : ℝ)) ≤
      towerSize amin amax * (4 * (64 / slopeCap amin amax) ^ 4) := by
  have ha01 : amin ≤ amax := (ha 0).1.trans (ha 0).2
  have hγ0 := slopeCap_pos h0 ha01
  have hγ1 := slopeCap_le h0 ha01
  have h1 : ∀ e', |towerKernel aSeq J Nc e e'| * Real.exp (α * (siteInfDist e.1 e'.1 : ℝ)) ≤
      towerSize amin amax *
        Real.exp (-(slopeCap amin amax / 4 * ((siteInfDist e'.1 e.1 : ℝ) / 1))) := fun e' ↦ by
    refine (mul_le_mul_of_nonneg_right (abs_towerKernel_le h0 ha J Nc e e')
      (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (towerSize_pos _ _).le
    have hd : (0 : ℝ) ≤ siteInfDist e.1 e'.1 := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hα hd
    rw [siteInfDist_symm e'.1 e.1, div_one]
    linarith
  refine (Finset.sum_le_sum fun e' _ ↦ h1 e').trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (towerSize_pos _ _).le
  refine (sum_links_exp_le (γ := slopeCap amin amax / 4) (by positivity) (by linarith) le_rfl
    e.1).trans (le_of_eq ?_)
  have hne : slopeCap amin amax ≠ 0 := hγ0.ne'
  congr 2
  field_simp
  norm_num

end Tower

/-! ## Section 4. The coefficients of the stapled average -/

section Coeff

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
/-- The coefficient of the fine link `e` in the stapled average at the coarse link `ℓ`. -/
def stapCoeff (ℓ : Link4D Nc) (e : Link4D Nf) : ℝ :=
  linStapledAvg (Pi.single e (1 : ℝ)) ℓ

/-- The stapled average at a coarse link as a linear function of the fine field. -/
def avgAt (E : Type*) [AddCommGroup E] [Module ℝ E] (ℓ : Link4D Nc) :
    (Link4D Nf → E) →ₗ[ℝ] E where
  toFun A := linStapledAvg A ℓ
  map_add' A B := congrFun (stapAvg_add (Nc := Nc) A B) ℓ
  map_smul' c A := linStapledAvg_map_lin (LinearMap.lsmul ℝ E c) A ℓ

omit [∀ μ, NeZero (Nc μ)] in
/-- **THE STAPLED AVERAGE THROUGH ITS COEFFICIENTS**, for fields with values in any real space. -/
theorem linStapledAvg_eq_sum_coeff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg A ℓ = ∑ e, stapCoeff ℓ e • A e := by
  have h : ∀ e, linStapledAvg (Pi.single e (A e)) ℓ = stapCoeff ℓ e • A e := fun e ↦ by
    have e1 : (Pi.single e (A e) : Link4D Nf → E) = fun e' ↦
        LinearMap.toSpanSingleton ℝ E (A e) ((Pi.single e (1 : ℝ) : Link4D Nf → ℝ) e') := by
      funext e'
      by_cases he : e' = e
      · subst he
        rw [Pi.single_eq_same, Pi.single_eq_same, LinearMap.toSpanSingleton_apply, one_smul]
      · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]
    rw [e1, linStapledAvg_map_lin]
    rfl
  calc linStapledAvg A ℓ = avgAt E ℓ (∑ e, Pi.single e (A e)) := by
        rw [Finset.univ_sum_single]
        rfl
    _ = ∑ e, stapCoeff ℓ e • A e := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun e _ ↦ h e

theorem abs_add_four_le_four {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hd : |d| ≤ 1) : |a + b + c + d| ≤ 4 := by
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
/-- The average of a field with values of absolute value at most one is at most ten. -/
theorem abs_linStapledAvg_le_ten {A : Link4D Nf → ℝ} (hA : ∀ e, |A e| ≤ 1) (ℓ : Link4D Nc) :
    |linStapledAvg A ℓ| ≤ 10 := by
  have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), |linCondStep A y ν b| ≤ 1 := by
    intro y ν b
    cases b
    · change |(0 : ℝ)| ≤ 1
      rw [abs_zero]
      exact zero_le_one
    · exact hA _
  have hfwd : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      |linFwdTrans A z η σ| ≤ 4 := by
    intro z η σ
    unfold linFwdTrans
    exact abs_add_four_le_four (hstep _ _ _) (hstep _ _ _) (hstep _ _ _) (hstep _ _ _)
  have hpath : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)), |linStapledPath A ℓ η σ| ≤ 10 := by
    intro η σ
    unfold linStapledPath linLongTwoStep
    have h1 := abs_le.mp (hfwd (dblSite4D ℓ.1) η σ)
    have h2 := abs_le.mp (hfwd (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)
    have h3 := abs_le.mp (hA (blockSite4D ℓ.1 η, ℓ.2))
    have h4 := abs_le.mp (hA (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  unfold linStapledAvg
  rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
  have h : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), linStapledPath A ℓ η σ| ≤
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), (10 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hpath η σ))
  have hc : ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 : ℝ) = 1920 := by
    rw [Finset.sum_const, Finset.sum_const, card_faceOffsets4D, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  linarith

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] in
theorem abs_stapCoeff_le (ℓ : Link4D Nc) (e : Link4D Nf) : |stapCoeff ℓ e| ≤ 10 := by
  refine abs_linStapledAvg_le_ten (fun e' ↦ ?_) ℓ
  by_cases h : e' = e
  · rw [h, Pi.single_eq_same, abs_one]
  · rw [Pi.single_eq_of_ne h, abs_zero]
    exact zero_le_one

omit [∀ μ, NeZero (Nc μ)] in
/-- The sum of the absolute values of a row of coefficients. -/
theorem sum_abs_stapCoeff_row_le (ℓ : Link4D Nc) :
    ∑ e : Link4D Nf, |stapCoeff ℓ e| ≤ 10 := by
  have h := abs_linStapledAvg_le_ten (A := fun e : Link4D Nf ↦
    if 0 ≤ stapCoeff ℓ e then (1 : ℝ) else -1) (fun e ↦ by
      by_cases he : 0 ≤ stapCoeff ℓ e
      · simp only [he, ↓reduceIte, abs_one, le_refl]
      · simp only [he, ↓reduceIte, abs_neg, abs_one, le_refl]) ℓ
  rw [linStapledAvg_eq_sum_coeff] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : 0 ≤ stapCoeff ℓ e
  · simp only [he, ↓reduceIte, smul_eq_mul, mul_one, abs_of_nonneg]
  · simp only [he, ↓reduceIte, smul_eq_mul, mul_neg, mul_one, abs_of_neg (not_le.mp he)]

/-- The average at a coarse link reads the two blocks of the link alone. -/
theorem stapCoeff_eq_zero (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ℓ : Link4D Nc} {e : Link4D Nf}
    (h1 : fineBlock4D hNf e.1 ≠ ℓ.1) (h2 : fineBlock4D hNf e.1 ≠ shiftSite4D ℓ.1 ℓ.2) :
    stapCoeff ℓ e = 0 := by
  refine stapAvg_eq_zero_of_two_blocks hNf (Pi.single e (1 : ℝ)) ℓ fun e' he' ↦ ?_
  refine Pi.single_eq_of_ne (fun h ↦ ?_) _
  rw [h] at he'
  exact he'.elim h1 h2

/-- The sum of the absolute values of a column of coefficients. -/
theorem sum_abs_stapCoeff_col_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ∑ ℓ : Link4D Nc, |stapCoeff ℓ e| ≤ 80 := by
  obtain ⟨b, hb⟩ : ∃ b, b = fineBlock4D hNf e.1 := ⟨_, rfl⟩
  have hterm : ∀ (x : Site4D Nc) (μ : Fin 4), |stapCoeff (x, μ) e| ≤
      (if x = b then (10 : ℝ) else 0) + if shiftSite4D x μ = b then 10 else 0 := by
    intro x μ
    by_cases h1 : x = b
    · simp only [h1, ↓reduceIte]
      have h2 : (0 : ℝ) ≤ if shiftSite4D b μ = b then 10 else 0 := by split_ifs <;> norm_num
      linarith [abs_stapCoeff_le (b, μ) e]
    · by_cases h2 : shiftSite4D x μ = b
      · simp only [h1, h2, ↓reduceIte, zero_add]
        exact abs_stapCoeff_le (x, μ) e
      · rw [stapCoeff_eq_zero hNf (ℓ := (x, μ)) (fun h ↦ h1 (h.symm.trans hb.symm))
          (fun h ↦ h2 (h.symm.trans hb.symm)), abs_zero]
        simp only [h1, h2, ↓reduceIte, add_zero, le_refl]
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc, |stapCoeff (x, μ) e| ≤ 20 := fun μ ↦ by
    refine (Finset.sum_le_sum fun x _ ↦ hterm x μ).trans ?_
    rw [Finset.sum_add_distrib, sum_shift_site_eq (fun x ↦ if x = b then (10 : ℝ) else 0) μ]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun μ _ ↦ hμ μ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A fine link that the average at `ℓ` reads is within three steps of the corner of the block. -/
theorem siteInfDist_dbl_le_of_stapCoeff_ne_zero (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {ℓ : Link4D Nc} {e : Link4D Nf} (h : stapCoeff ℓ e ≠ 0) :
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
      · exact absurd (stapCoeff_eq_zero hNf h3 h4) h
  omega

end Coeff

/-! ## Section 5. The matrix of a chain of block steps -/

section ChainMatrix

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- The values of a field on a chain at the finest level, above the coarse field zero. -/
def finestVal {E : Type*} [Zero E] (k : ℕ) :
    (m : ℕ) → (ChainIdx N k m → E) → Link4D (N (k + m)) → E
  | 0 => fun _ _ ↦ 0
  | _ + 1 => fun y e ↦ y (Sum.inr e)

/-- The coefficients of the value at a link of the finest level. -/
def finestCoeff (k : ℕ) : (m : ℕ) → Link4D (N (k + m)) → ChainIdx N k m → ℝ
  | 0 => fun _ _ ↦ 0
  | _ + 1 => fun ℓ ↦ Sum.elim (fun _ ↦ 0) (Pi.single ℓ 1)

/-- A sum over the links of a chain, the finest level apart. -/
theorem sum_chain_succ {M : Type*} [AddCommMonoid M] (k m : ℕ) (F : ChainIdx N k (m + 1) → M) :
    ∑ i, F i = ∑ i : ChainIdx N k m, F (Sum.inl i) +
      ∑ e : Link4D (N (k + m + 1)), F (Sum.inr e) :=
  Fintype.sum_sum_type F

theorem finestVal_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (k m : ℕ)
    (y : ChainIdx N k m → E) (ℓ : Link4D (N (k + m))) :
    finestVal N k m y ℓ = ∑ i, finestCoeff N k m ℓ i • y i := by
  cases m with
  | zero => exact (Finset.sum_eq_zero fun i _ ↦ zero_smul ℝ (y i)).symm
  | succ m =>
    symm
    refine (sum_chain_succ N k m _).trans ?_
    have h1 : ∑ i : ChainIdx N k m, finestCoeff N k (m + 1) ℓ (Sum.inl i) • y (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ zero_smul ℝ _
    have h2 : ∑ e : Link4D (N (k + m + 1)), finestCoeff N k (m + 1) ℓ (Sum.inr e) •
        y (Sum.inr e) = y (Sum.inr ℓ) := by
      refine (Finset.sum_eq_single (ℓ : Link4D (N (k + m + 1))) (fun e _ he ↦ ?_)
        fun hn ↦ absurd (Finset.mem_univ _) hn).trans ?_
      · change (Pi.single ℓ (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) e • y (Sum.inr e) = 0
        rw [Pi.single_eq_of_ne he, zero_smul]
      · change (Pi.single ℓ (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) ℓ • y (Sum.inr ℓ) = _
        rw [Pi.single_eq_same, one_smul]
    exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)

/-- **SHORT AVERAGES OF A LADDER, THROUGH THEIR COEFFICIENTS.** The average of the step from the
    level `j + 1` to the level `j` has the value `∑ c j ℓ e A e` at the coarse link `ℓ`; the rows
    of the coefficients sum to at most `ρ`, their columns to at most `ρ'`, and a fine link that is
    read at `ℓ` is within three steps of the corner of the block of `ℓ`. Every average over paths
    with the ends of the coarse link inside its two blocks is of this kind. -/
structure ShortAverage (c : (j : ℕ) → Link4D (N j) → Link4D (N (j + 1)) → ℝ) (ρ ρ' : ℝ) :
    Prop where
  row_nonneg : 0 ≤ ρ
  one_le_col : 1 ≤ ρ'
  row : ∀ j ℓ, ∑ e, |c j ℓ e| ≤ ρ
  col : ∀ j e, ∑ ℓ, |c j ℓ e| ≤ ρ'
  near : ∀ j ℓ e, c j ℓ e ≠ 0 → siteInfDist e.1 (dblSite4D (Nf := N (j + 1)) ℓ.1) ≤ 3

/-- The stapled averages are short: rows at most ten, columns at most eighty. -/
theorem shortAverage_stapled (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) :
    ShortAverage N (fun _ ↦ stapCoeff) 10 80 :=
  ⟨by norm_num, by norm_num, fun _ ℓ ↦ sum_abs_stapCoeff_row_le ℓ,
    fun j e ↦ sum_abs_stapCoeff_col_le (hN j) e,
    fun j _ _ h ↦ siteInfDist_dbl_le_of_stapCoeff_ne_zero (hN j) h⟩

variable (c : (j : ℕ) → Link4D (N j) → Link4D (N (j + 1)) → ℝ)

omit [∀ k μ, NeZero (N k μ)] in
/-- The row of a block step: the value at the coarse link less the average of the finer field. -/
def stepRow (k m : ℕ) (ℓ : Link4D (N (k + m))) : ChainIdx N k (m + 1) → ℝ :=
  Sum.elim (finestCoeff N k m ℓ) fun e : Link4D (N (k + m + 1)) ↦ -c (k + m) ℓ e

theorem sum_stepRow_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (k m : ℕ)
    (ℓ : Link4D (N (k + m))) (x : ChainIdx N k (m + 1) → E) :
    ∑ i, stepRow N c k m ℓ i • x i = finestVal N k m (fun i ↦ x (Sum.inl i)) ℓ -
      ∑ e : Link4D (N (k + m + 1)), c (k + m) ℓ e • x (Sum.inr e) := by
  refine (sum_chain_succ N k m _).trans ?_
  rw [finestVal_eq_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun e _ ↦ neg_smul _ _)

/-- **The matrix of a chain of block steps** with the coefficients `c` of the averages and the
    sharpnesses `a`: the sum over the steps of the squares of the differences of a field and the
    average of the next finer one. -/
def chainMat (a : ℕ → ℝ) (k : ℕ) : (m : ℕ) → ChainIdx N k m → ChainIdx N k m → ℝ
  | 0 => fun _ _ ↦ 0
  | m + 1 => fun i j ↦ extMat (B := Link4D (N (k + m + 1))) (chainMat a k m) i j +
      a (k + m) * ∑ ℓ : Link4D (N (k + m)), stepRow N c k m ℓ i * stepRow N c k m ℓ j

/-- A matrix of the finest level as a matrix of the chain. -/
def lowMat (k : ℕ) : (m : ℕ) → (Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ) →
    ChainIdx N k m → ChainIdx N k m → ℝ
  | 0 => fun _ _ _ ↦ 0
  | _ + 1 => fun q ↦ Sum.elim (fun _ _ ↦ 0) fun e ↦ Sum.elim (fun _ ↦ 0) (q e)

section Forms

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **THE FORM OF A CHAIN, ONE STEP APART.** -/
theorem matForm_chainMat_succ (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a : ℕ → ℝ) (k m : ℕ)
    (x y : ChainIdx N k (m + 1) → E) :
    matForm β (chainMat N c a k (m + 1)) x y =
      matForm β (chainMat N c a k m) (fun i ↦ x (Sum.inl i)) (fun i ↦ y (Sum.inl i)) +
        a (k + m) * ∑ ℓ : Link4D (N (k + m)),
          β (finestVal N k m (fun i ↦ x (Sum.inl i)) ℓ -
              ∑ e : Link4D (N (k + m + 1)), c (k + m) ℓ e • x (Sum.inr e))
            (finestVal N k m (fun i ↦ y (Sum.inl i)) ℓ -
              ∑ e : Link4D (N (k + m + 1)), c (k + m) ℓ e • y (Sum.inr e)) := by
  refine (matForm_add_mat β
    (fun i j ↦ extMat (B := Link4D (N (k + m + 1))) (chainMat N c a k m) i j)
    (fun i j ↦ a (k + m) * ∑ ℓ : Link4D (N (k + m)), stepRow N c k m ℓ i * stepRow N c k m ℓ j)
    x y).trans ?_
  refine congrArg₂ (· + ·) (matForm_extMat β (chainMat N c a k m) x y) ?_
  refine (matForm_smul_mat β (a (k + m)) _ x y).trans (congrArg (a (k + m) * ·) ?_)
  refine (matForm_rows β (stepRow N c k m) (stepRow N c k m) x y).trans ?_
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [sum_stepRow_smul, sum_stepRow_smul]

theorem matForm_lowMat (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (k m : ℕ)
    (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ) (x y : ChainIdx N k m → E) :
    matForm β (lowMat N k m q) x y = matForm β q (finestVal N k m x) (finestVal N k m y) := by
  unfold matForm
  cases m with
  | zero =>
    have h1 : ∑ i, ∑ j, lowMat N k 0 q i j * β (x i) (y j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ zero_mul _
    have h2 : ∑ e, ∑ e', q e e' * β (finestVal N k 0 x e) (finestVal N k 0 y e') = 0 :=
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun e' _ ↦ by
        change q e e' * β 0 0 = 0
        rw [map_zero, mul_zero]
    exact h1.trans h2.symm
  | succ m =>
    refine (sum_chain_succ N k m _).trans ?_
    have h1 : ∑ i : ChainIdx N k m, ∑ j, lowMat N k (m + 1) q (Sum.inl i) j *
        β (x (Sum.inl i)) (y j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ zero_mul _
    refine (congrArg (· + _) h1).trans ((zero_add _).trans ?_)
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    refine (sum_chain_succ N k m _).trans ?_
    have h2 : ∑ j : ChainIdx N k m, lowMat N k (m + 1) q (Sum.inr e) (Sum.inl j) *
        β (x (Sum.inr e)) (y (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ zero_mul _
    exact (congrArg (· + _) h2).trans (zero_add _)

end Forms

omit [∀ k μ, NeZero (N k μ)] in
theorem lowMat_symm (k m : ℕ) {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
    (hq : ∀ e e', q e e' = q e' e) (i j : ChainIdx N k m) :
    lowMat N k m q i j = lowMat N k m q j i := by
  cases m with
  | zero => rfl
  | succ m =>
    rcases i with i | e <;> rcases j with j | e'
    · rfl
    · rfl
    · rfl
    · exact hq e e'

theorem chainMat_symm (a : ℕ → ℝ) (k m : ℕ) (i j : ChainIdx N k m) :
    chainMat N c a k m i j = chainMat N c a k m j i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine congrArg₂ (· + ·) ?_ (congrArg (a (k + m) * ·)
      (Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _))
    rcases i with i | e <;> rcases j with j | e'
    · exact ih i j
    · rfl
    · rfl
    · rfl

/-! ### The place of a link of a chain on the finest lattice -/

/-- The corner of a link of a chain on the finest lattice. -/
def chainCorner (k : ℕ) : (m : ℕ) → ChainIdx N k m → Site4D (N (k + m))
  | 0 => fun i ↦ Empty.elim i
  | m + 1 => Sum.elim (fun i ↦ dblSite4D (Nf := N (k + m + 1)) (chainCorner k m i))
      fun e : Link4D (N (k + m + 1)) ↦ e.1

/-- The distance of two links of a chain, in the unit of the finest lattice. -/
def chainDist (k m : ℕ) (i j : ChainIdx N k m) : ℝ :=
  (siteInfDist (chainCorner N k m i) (chainCorner N k m j) : ℝ)

theorem chainDist_self (k m : ℕ) (i : ChainIdx N k m) : chainDist N k m i i = 0 := by
  unfold chainDist
  rw [siteInfDist_self, Nat.cast_zero]

omit [∀ k μ, NeZero (N k μ)] in
theorem chainDist_symm (k m : ℕ) (i j : ChainIdx N k m) :
    chainDist N k m i j = chainDist N k m j i := by
  unfold chainDist
  rw [siteInfDist_symm]

theorem chainDist_triangle (k m : ℕ) (i j l : ChainIdx N k m) :
    chainDist N k m i l ≤ chainDist N k m i j + chainDist N k m j l := by
  unfold chainDist
  exact_mod_cast siteInfDist_triangle _ _ _

omit [∀ k μ, NeZero (N k μ)] in
theorem chainDist_nonneg (k m : ℕ) (i j : ChainIdx N k m) : 0 ≤ chainDist N k m i j :=
  Nat.cast_nonneg _

omit [∀ k μ, NeZero (N k μ)] in
theorem siteInfDist_dbl_dbl_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (p p' : Site4D Nc) :
    siteInfDist (dblSite4D (Nf := Nf) p) (dblSite4D (Nf := Nf) p') ≤
      2 * siteInfDist p p' + 1 := by
  have h := siteInfDist_le_two_mul_fineBlock4D_add_one hNf (dblSite4D (Nf := Nf) p)
    (dblSite4D (Nf := Nf) p')
  rwa [fineBlock4D_dblSite4D hNf, fineBlock4D_dblSite4D hNf] at h

omit [∀ k μ, NeZero (N k μ)] in
theorem chainCorner_eq_of_finestCoeff_ne_zero {k m : ℕ} {ℓ : Link4D (N (k + m))}
    {i : ChainIdx N k m}
    (h : finestCoeff N k m ℓ i ≠ 0) : chainCorner N k m i = ℓ.1 := by
  cases m with
  | zero => exact absurd rfl h
  | succ m =>
    rcases i with i | e
    · exact absurd rfl h
    · by_cases he : e = ℓ
      · exact congrArg Prod.fst he
      · exact absurd (Pi.single_eq_of_ne (M := fun _ : Link4D (N (k + m + 1)) ↦ ℝ) he 1) h

/-- The links that the row of a step reads are within three steps of the corner of its block. -/
theorem siteInfDist_le_of_stepRow_ne_zero {ρ ρ' : ℝ} (hc : ShortAverage N c ρ ρ') {k m : ℕ}
    {ℓ : Link4D (N (k + m))} {j : ChainIdx N k (m + 1)} (h : stepRow N c k m ℓ j ≠ 0) :
    siteInfDist (chainCorner N k (m + 1) j) (dblSite4D (Nf := N (k + m + 1)) ℓ.1) ≤ 3 := by
  rcases j with j | e
  · have h1 := chainCorner_eq_of_finestCoeff_ne_zero N (i := j) h
    change siteInfDist (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m j)) _ ≤ 3
    rw [h1, siteInfDist_self]
    exact Nat.zero_le _
  · exact hc.near (k + m) ℓ e (neg_ne_zero.mp h)

theorem sum_abs_finestCoeff_row_le (k m : ℕ) (ℓ : Link4D (N (k + m))) :
    ∑ i, |finestCoeff N k m ℓ i| ≤ 1 := by
  cases m with
  | zero =>
    exact (Finset.sum_eq_zero fun i _ ↦ abs_zero).le.trans zero_le_one
  | succ m =>
    refine (sum_chain_succ N k m _).le.trans ?_
    have h1 : ∑ i : ChainIdx N k m, |finestCoeff N k (m + 1) ℓ (Sum.inl i)| = 0 :=
      Finset.sum_eq_zero fun i _ ↦ abs_zero
    have h2 : ∑ e : Link4D (N (k + m + 1)), |finestCoeff N k (m + 1) ℓ (Sum.inr e)| = 1 := by
      refine (Finset.sum_eq_single (ℓ : Link4D (N (k + m + 1))) (fun e _ he ↦ ?_)
        fun hn ↦ absurd (Finset.mem_univ _) hn).trans ?_
      · change |(Pi.single ℓ (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) e| = 0
        rw [Pi.single_eq_of_ne he, abs_zero]
      · change |(Pi.single ℓ (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) ℓ| = 1
        rw [Pi.single_eq_same, abs_one]
    exact ((congrArg₂ (· + ·) h1 h2).trans (zero_add _)).le

theorem sum_abs_finestCoeff_col_le (k m : ℕ) (i : ChainIdx N k m) :
    ∑ ℓ, |finestCoeff N k m ℓ i| ≤ 1 := by
  cases m with
  | zero => exact Empty.elim i
  | succ m =>
    rcases i with i | e
    · exact (Finset.sum_eq_zero fun ℓ _ ↦ abs_zero).le.trans zero_le_one
    · refine le_of_eq ((Finset.sum_eq_single (e : Link4D (N (k + m + 1))) (fun ℓ _ hℓ ↦ ?_)
        fun hn ↦ absurd (Finset.mem_univ _) hn).trans ?_)
      · change |(Pi.single ℓ (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) e| = 0
        rw [Pi.single_eq_of_ne (Ne.symm hℓ), abs_zero]
      · change |(Pi.single e (1 : ℝ) : Link4D (N (k + m + 1)) → ℝ) e| = 1
        rw [Pi.single_eq_same, abs_one]

theorem sum_abs_stepRow_row_le {ρ ρ' : ℝ} (hc : ShortAverage N c ρ ρ') (k m : ℕ)
    (ℓ : Link4D (N (k + m))) : ∑ i, |stepRow N c k m ℓ i| ≤ 1 + ρ := by
  refine (sum_chain_succ N k m _).le.trans ?_
  have h2 : ∑ e : Link4D (N (k + m + 1)), |stepRow N c k m ℓ (Sum.inr e)| ≤ ρ := by
    refine le_trans (Finset.sum_le_sum fun e _ ↦ (abs_neg (c (k + m) ℓ e)).le) ?_
    exact hc.row (k + m) ℓ
  exact add_le_add (sum_abs_finestCoeff_row_le N k m ℓ) h2

theorem sum_abs_stepRow_col_le {ρ ρ' : ℝ} (hc : ShortAverage N c ρ ρ') (k m : ℕ)
    (i : ChainIdx N k (m + 1)) : ∑ ℓ : Link4D (N (k + m)), |stepRow N c k m ℓ i| ≤ ρ' := by
  rcases i with i | e
  · exact (sum_abs_finestCoeff_col_le N k m i).trans hc.one_le_col
  · refine le_trans (Finset.sum_le_sum fun ℓ _ ↦ (abs_neg (c (k + m) ℓ e)).le) ?_
    exact hc.col (k + m) e

/-- **THE WEIGHTED SUMS OF THE ROWS OF THE MATRIX OF A CHAIN**, with a weight exponential in the
    distance on the finest lattice, at a rate at most `2 ^ (- m) / 3`. -/
theorem sum_abs_chainMat_exp_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {ρ ρ' : ℝ}
    (hc : ShortAverage N c ρ ρ') {a : ℕ → ℝ} {amax : ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j, a j ≤ amax) (k : ℕ) :
    ∀ (m : ℕ) {α : ℝ}, 0 ≤ α → α * 2 ^ m ≤ 1 / 3 → ∀ i : ChainIdx N k m,
      ∑ j, |chainMat N c a k m i j| * Real.exp (α * chainDist N k m i j) ≤
        3 * (1 + ρ) * ρ' * amax * 3 ^ m := by
  have hamax : 0 ≤ amax := (ha0 0).trans (ha 0)
  have hρ := hc.row_nonneg
  have hρ' : 0 ≤ ρ' := zero_le_one.trans hc.one_le_col
  intro m
  induction m with
  | zero => exact fun _ _ i ↦ Empty.elim i
  | succ m ih =>
    intro α hα hα1 i
    have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hp3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have hα6 : α ≤ 1 / 6 := by
      rw [pow_succ] at hα1
      nlinarith
    have hexp3 : Real.exp (α * 6) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith : α * 6 ≤ 1)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hexp2 : Real.exp α ≤ 2 := by
      have h1 : Real.exp α ≤ Real.exp (1 / 6) := Real.exp_le_exp.mpr hα6
      have h2 : Real.exp (1 / 6) ≤ 1 / (1 - 1 / 6) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      exact h1.trans (h2.trans (by norm_num))
    have hA : ∑ j, |extMat (B := Link4D (N (k + m + 1))) (chainMat N c a k m) i j| *
        Real.exp (α * chainDist N k (m + 1) i j) ≤ 2 * (3 * (1 + ρ) * ρ' * amax * 3 ^ m) := by
      rcases i with i | e
      · refine (sum_chain_succ N k m _).le.trans ?_
        have h0 : ∑ e : Link4D (N (k + m + 1)),
            |extMat (B := Link4D (N (k + m + 1))) (chainMat N c a k m) (Sum.inl i) (Sum.inr e)| *
              Real.exp (α * chainDist N k (m + 1) (Sum.inl i) (Sum.inr e)) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            change |(0 : ℝ)| * _ = 0
            rw [abs_zero, zero_mul]
        have h1 : ∑ j : ChainIdx N k m,
            |extMat (B := Link4D (N (k + m + 1))) (chainMat N c a k m) (Sum.inl i) (Sum.inl j)| *
              Real.exp (α * chainDist N k (m + 1) (Sum.inl i) (Sum.inl j)) ≤
            2 * (3 * (1 + ρ) * ρ' * amax * 3 ^ m) := by
          have h2 : ∀ j : ChainIdx N k m,
              |extMat (B := Link4D (N (k + m + 1))) (chainMat N c a k m) (Sum.inl i) (Sum.inl j)| *
                Real.exp (α * chainDist N k (m + 1) (Sum.inl i) (Sum.inl j)) ≤
              2 * (|chainMat N c a k m i j| * Real.exp (2 * α * chainDist N k m i j)) := by
            intro j
            have h3 : chainDist N k (m + 1) (Sum.inl i) (Sum.inl j) ≤
                2 * chainDist N k m i j + 1 := by
              have h4 := siteInfDist_dbl_dbl_le (hN (k + m)) (chainCorner N k m i)
                (chainCorner N k m j)
              change (siteInfDist (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m i))
                (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m j)) : ℝ) ≤ _
              unfold chainDist
              exact_mod_cast h4
            have h5 : Real.exp (α * chainDist N k (m + 1) (Sum.inl i) (Sum.inl j)) ≤
                2 * Real.exp (2 * α * chainDist N k m i j) := by
              have h6 : α * chainDist N k (m + 1) (Sum.inl i) (Sum.inl j) ≤
                  α + 2 * α * chainDist N k m i j := by
                have h7 := mul_le_mul_of_nonneg_left h3 hα
                linarith
              refine (Real.exp_le_exp.mpr h6).trans ?_
              rw [Real.exp_add]
              exact mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
            have h8 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (chainMat N c a k m i j))
            calc |chainMat N c a k m i j| *
                  Real.exp (α * chainDist N k (m + 1) (Sum.inl i) (Sum.inl j))
                ≤ |chainMat N c a k m i j| * (2 * Real.exp (2 * α * chainDist N k m i j)) := h8
              _ = _ := by ring
          refine (Finset.sum_le_sum fun j _ ↦ h2 j).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (ih (by linarith) ?_ i) (by norm_num)
          rw [pow_succ] at hα1
          linarith
        exact (add_le_add h1 h0.le).trans (add_zero _).le
      · refine (Finset.sum_eq_zero fun j _ ↦ ?_).le.trans (by positivity)
        change |(0 : ℝ)| * _ = 0
        rw [abs_zero, zero_mul]
    have hB : ∑ j, |a (k + m) * ∑ ℓ : Link4D (N (k + m)),
        stepRow N c k m ℓ i * stepRow N c k m ℓ j| * Real.exp (α * chainDist N k (m + 1) i j) ≤
          3 * (1 + ρ) * ρ' * amax := by
      have h0 : ∀ (ℓ : Link4D (N (k + m))) (j : ChainIdx N k (m + 1)),
          |stepRow N c k m ℓ i * stepRow N c k m ℓ j| * Real.exp (α * chainDist N k (m + 1) i j) ≤
            |stepRow N c k m ℓ i| * (3 * |stepRow N c k m ℓ j|) := by
        intro ℓ j
        rw [abs_mul, mul_assoc]
        by_cases hi : stepRow N c k m ℓ i = 0
        · rw [hi, abs_zero, zero_mul, zero_mul]
        by_cases hj : stepRow N c k m ℓ j = 0
        · rw [hj, abs_zero, zero_mul, mul_zero, mul_zero, mul_zero]
        have d1 := siteInfDist_le_of_stepRow_ne_zero N c hc hi
        have d2 := siteInfDist_le_of_stepRow_ne_zero N c hc hj
        have d3 := siteInfDist_triangle (chainCorner N k (m + 1) i)
          (dblSite4D (Nf := N (k + m + 1)) ℓ.1) (chainCorner N k (m + 1) j)
        rw [siteInfDist_symm (dblSite4D (Nf := N (k + m + 1)) ℓ.1)] at d3
        have d4 : siteInfDist (chainCorner N k (m + 1) i) (chainCorner N k (m + 1) j) ≤ 6 :=
          d3.trans (add_le_add d1 d2)
        have d5 : chainDist N k (m + 1) i j ≤ 6 := by
          unfold chainDist
          exact_mod_cast d4
        have d6 : Real.exp (α * chainDist N k (m + 1) i j) ≤ 3 :=
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left d5 hα)).trans hexp3
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right d6 (abs_nonneg _)
      have h1 : ∀ j, |a (k + m) * ∑ ℓ : Link4D (N (k + m)),
          stepRow N c k m ℓ i * stepRow N c k m ℓ j| *
          Real.exp (α * chainDist N k (m + 1) i j) ≤
          ∑ ℓ : Link4D (N (k + m)),
            amax * (|stepRow N c k m ℓ i| * (3 * |stepRow N c k m ℓ j|)) := by
        intro j
        rw [abs_mul, abs_of_nonneg (ha0 _), ← Finset.mul_sum, mul_assoc]
        refine mul_le_mul (ha _) ?_ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hamax
        refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (Real.exp_pos _).le).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun ℓ _ ↦ h0 ℓ j
      have h2 : ∀ ℓ : Link4D (N (k + m)),
          ∑ j, amax * (|stepRow N c k m ℓ i| * (3 * |stepRow N c k m ℓ j|)) ≤
            amax * (3 * (1 + ρ)) * |stepRow N c k m ℓ i| := by
        intro ℓ
        have e1 : ∑ j, amax * (|stepRow N c k m ℓ i| * (3 * |stepRow N c k m ℓ j|)) =
            amax * |stepRow N c k m ℓ i| * 3 * ∑ j, |stepRow N c k m ℓ j| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [e1]
        have e2 := mul_le_mul_of_nonneg_left (sum_abs_stepRow_row_le N c hc k m ℓ)
          (by positivity : 0 ≤ amax * |stepRow N c k m ℓ i| * 3)
        linarith
      calc ∑ j, |a (k + m) * ∑ ℓ : Link4D (N (k + m)),
              stepRow N c k m ℓ i * stepRow N c k m ℓ j| *
            Real.exp (α * chainDist N k (m + 1) i j)
          ≤ ∑ j, ∑ ℓ : Link4D (N (k + m)),
              amax * (|stepRow N c k m ℓ i| * (3 * |stepRow N c k m ℓ j|)) :=
            Finset.sum_le_sum fun j _ ↦ h1 j
        _ = ∑ ℓ : Link4D (N (k + m)), ∑ j,
              amax * (|stepRow N c k m ℓ i| * (3 * |stepRow N c k m ℓ j|)) := Finset.sum_comm
        _ ≤ ∑ ℓ : Link4D (N (k + m)), amax * (3 * (1 + ρ)) * |stepRow N c k m ℓ i| :=
            Finset.sum_le_sum fun ℓ _ ↦ h2 ℓ
        _ = amax * (3 * (1 + ρ)) * ∑ ℓ : Link4D (N (k + m)), |stepRow N c k m ℓ i| :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ amax * (3 * (1 + ρ)) * ρ' :=
            mul_le_mul_of_nonneg_left (sum_abs_stepRow_col_le N c hc k m i) (by positivity)
        _ = 3 * (1 + ρ) * ρ' * amax := by ring
    have hsum : ∀ j, |chainMat N c a k (m + 1) i j| * Real.exp (α * chainDist N k (m + 1) i j) ≤
        |extMat (B := Link4D (N (k + m + 1))) (chainMat N c a k m) i j| *
            Real.exp (α * chainDist N k (m + 1) i j) +
          |a (k + m) * ∑ ℓ : Link4D (N (k + m)), stepRow N c k m ℓ i * stepRow N c k m ℓ j| *
            Real.exp (α * chainDist N k (m + 1) i j) := fun j ↦ by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun j _ ↦ hsum j).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add hA hB).trans ?_
    have h9 : 3 * (1 + ρ) * ρ' * amax ≤ 3 * (1 + ρ) * ρ' * amax * 3 ^ m :=
      le_mul_of_one_le_right (by positivity) hp3
    rw [pow_succ]
    linarith

theorem sum_abs_lowMat_exp_le (k m : ℕ) {q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
    {α R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ e, ∑ e', |q e e'| * Real.exp (α * (siteInfDist e.1 e'.1 : ℝ)) ≤ R)
    (i : ChainIdx N k m) :
    ∑ j, |lowMat N k m q i j| * Real.exp (α * chainDist N k m i j) ≤ R := by
  cases m with
  | zero => exact Empty.elim i
  | succ m =>
    rcases i with i | e
    · refine (Finset.sum_eq_zero fun j _ ↦ ?_).le.trans hR
      change |(0 : ℝ)| * _ = 0
      rw [abs_zero, zero_mul]
    · refine (sum_chain_succ N k m _).le.trans ?_
      have h0 : ∑ j : ChainIdx N k m, |lowMat N k (m + 1) q (Sum.inr e) (Sum.inl j)| *
          Real.exp (α * chainDist N k (m + 1) (Sum.inr e) (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          change |(0 : ℝ)| * _ = 0
          rw [abs_zero, zero_mul]
      exact ((congrArg (· + _) h0).trans (zero_add _)).le.trans (hq e)

/-- **The sum over a chain of an exponential of the distance to one finest point.** -/
theorem sum_chain_exp_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) : ∀ (m : ℕ) (p : Site4D (N (k + m))),
      ∑ j, Real.exp (-(α * (siteInfDist p (chainCorner N k m j) : ℝ))) ≤
        m * (4 * (16 / α) ^ 4) := by
  intro m
  induction m with
  | zero =>
    intro p
    refine (Finset.sum_eq_zero fun j _ ↦ Empty.elim j).le.trans ?_
    rw [Nat.cast_zero, zero_mul]
  | succ m ih =>
    intro p
    refine (sum_chain_succ N k m _).le.trans ?_
    have h1 : ∑ j : ChainIdx N k m,
        Real.exp (-(α * (siteInfDist p (chainCorner N k (m + 1) (Sum.inl j)) : ℝ))) ≤
          m * (4 * (16 / α) ^ 4) := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (ih (fineBlock4D (hN (k + m)) p))
      have h2 := siteInfDist_fineBlock4D_le_half_add_one (hN (k + m)) p
        (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m j))
      rw [fineBlock4D_dblSite4D (hN (k + m))] at h2
      have h3 : siteInfDist (fineBlock4D (hN (k + m)) p) (chainCorner N k m j) ≤
          siteInfDist p (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m j)) := by omega
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hα.le))
      exact_mod_cast h3
    have h4 : ∑ e : Link4D (N (k + m + 1)),
        Real.exp (-(α * (siteInfDist p (chainCorner N k (m + 1) (Sum.inr e)) : ℝ))) ≤
          4 * (16 / α) ^ 4 := by
      have h5 := sum_links_exp_le hα hα1 (le_refl (1 : ℝ)) p
      rw [mul_one] at h5
      refine le_trans (Finset.sum_le_sum fun e _ ↦ le_of_eq ?_) h5
      change Real.exp (-(α * (siteInfDist p e.1 : ℝ))) = _
      rw [siteInfDist_symm p e.1, div_one]
    refine (add_le_add h1 h4).trans (le_of_eq ?_)
    push_cast
    ring

end ChainMatrix

/-! ## Section 6. The matrix of a chain from below on the fields that vanish on the trees -/

section Coercive

/-- A real field that vanishes on the trees of the blocks is bounded in the square norm by its
    average and its curl. -/
theorem sum_sq_le_of_zero_on_trees {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {y : Link4D Nf → ℝ}
    (hy : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), y e = 0) :
    ∑ e, y e ^ 2 ≤ 64 * ∑ ℓ : Link4D Nc, linStapledAvg y ℓ ^ 2 + 364 * coarseCurlForm y := by
  obtain ⟨W, hW⟩ : ∃ W : NonTreeLink4D Nc Nf → ℝ, W = fun w ↦ y w.1 := ⟨_, rfl⟩
  have hext : extendTreeZero W = y := by
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [extendTreeZero_mem_tree W he, hy e he]
    · refine (extendTreeZero_nonTree W ⟨e, he⟩).trans ?_
      rw [hW]
  have h := sharpNonTree_plaq_stapled_sum_le hNf W
  rw [← sum_norm_sq_extendTreeZero W, hext] at h
  have h1 : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  unfold coarseCurlForm
  simpa only [h1] using h

theorem coarseCurl_real_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (Y : Link4D M → ℝ) :
    0 ≤ coarseCurlForm Y := by
  unfold coarseCurlForm
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]
  (c : (j : ℕ) → Link4D (N j) → Link4D (N (j + 1)) → ℝ)

/-- The form of a chain on real fields is a sum of squares. -/
theorem chainForm_nonneg {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (k m : ℕ) (v : ChainIdx N k m → ℝ) :
    0 ≤ matForm (LinearMap.mul ℝ ℝ) (chainMat N c a k m) v v := by
  induction m with
  | zero => exact (Finset.sum_eq_zero fun i _ ↦ Empty.elim i).ge
  | succ m ih =>
    rw [matForm_chainMat_succ]
    exact add_nonneg (ih _) (mul_nonneg (ha0 _) (Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _))

theorem sum_finestVal_sq_le (k m : ℕ) (v : ChainIdx N k m → ℝ) :
    ∑ ℓ, finestVal N k m v ℓ ^ 2 ≤ ∑ i, v i ^ 2 := by
  cases m with
  | zero =>
    refine (Finset.sum_eq_zero fun ℓ _ ↦ ?_).le.trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change (0 : ℝ) ^ 2 = 0
    norm_num
  | succ m =>
    refine le_trans ?_ (sum_chain_succ N k m _).ge
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **THE FORM OF A CHAIN FROM BELOW IN THE GAUGE OF THE TREES.** A field that vanishes on `S` is
    bounded by its average and its curl with the numbers `A₁`, `A₂`; the forms `q j` of the levels
    are at least `c₁` times the curl form and lose at a step at most the square of the difference to
    the average. Then on every real field of a chain that vanishes on `S` at every level the form of
    the kernels with the form of the finest level is at least a number of `m`, `amin`, `c₁`, `A₁`,
    `A₂` times the square norm. -/
theorem chain_coercive {a : ℕ → ℝ} {amin c₁ A₁ A₂ : ℝ} (hamin : 0 < amin) (hc₁ : 0 < c₁)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha : ∀ j, amin ≤ a j)
    {S : (j : ℕ) → Finset (Link4D (N j))}
    (htree : ∀ (j : ℕ) (y : Link4D (N (j + 1)) → ℝ), (∀ e ∈ S (j + 1), y e = 0) →
      ∑ e, y e ^ 2 ≤ A₁ * ∑ ℓ, (∑ e, c j ℓ e * y e) ^ 2 + A₂ * coarseCurlForm y)
    {q : (j : ℕ) → (Link4D (N j) → ℝ) → ℝ} (k : ℕ) {r : ℕ}
    (h1 : ∀ j < r, ∀ (Y : Link4D (N j) → ℝ) (X : Link4D (N (j + 1)) → ℝ),
      q j Y ≤ a j * ∑ ℓ, (Y ℓ - ∑ e, c j ℓ e * X e) ^ 2 + q (j + 1) X)
    (h2 : ∀ (j : ℕ) (Y : Link4D (N j) → ℝ), c₁ * coarseCurlForm Y ≤ q j Y) :
    ∀ m : ℕ, k + m ≤ r → ∀ v : ChainIdx N k m → ℝ, (∀ i ∈ chainFrozen N S k m, v i = 0) →
      ∑ i, v i ^ 2 ≤ (2 * A₁ / amin + A₂ / c₁) * (2 * A₁ + 2) ^ m *
        (matForm (LinearMap.mul ℝ ℝ) (chainMat N c a k m) v v +
          q (k + m) (finestVal N k m v)) := by
  have hB : 0 ≤ 2 * A₁ / amin + A₂ / c₁ := by positivity
  have hq0 : ∀ (j : ℕ) (Y : Link4D (N j) → ℝ), 0 ≤ q j Y := fun j Y ↦
    (mul_nonneg hc₁.le (coarseCurl_real_nonneg Y)).trans (h2 j Y)
  intro m
  induction m with
  | zero =>
    intro _ v _
    have e1 : ∑ i, v i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ Empty.elim i
    rw [e1]
    exact mul_nonneg (by positivity)
      (add_nonneg (chainForm_nonneg N c (fun j ↦ hamin.le.trans (ha j)) k 0 v) (hq0 _ _))
  | succ m ih =>
    intro hm v hv
    obtain ⟨v', hv'⟩ : ∃ v' : ChainIdx N k m → ℝ, v' = fun i ↦ v (Sum.inl i) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Link4D (N (k + m + 1)) → ℝ, y = fun e ↦ v (Sum.inr e) := ⟨_, rfl⟩
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : Link4D (N (k + m)) → ℝ, Λ = finestVal N k m v' := ⟨_, rfl⟩
    obtain ⟨av, hav⟩ : ∃ av : Link4D (N (k + m)) → ℝ, av = fun ℓ ↦ ∑ e, c (k + m) ℓ e * y e :=
      ⟨_, rfl⟩
    have hz' : ∀ i ∈ chainFrozen N S k m, v' i = 0 := fun i hi ↦ by
      rw [hv']
      exact hv (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi)
    have hzy : ∀ e ∈ S (k + m + 1), y e = 0 := fun e he ↦ by
      rw [hy]
      exact hv (Sum.inr e) (Finset.inr_mem_disjSum.mpr he)
    have i1 := ih (by omega) v' hz'
    have i2 : ∑ e, y e ^ 2 ≤ A₁ * ∑ ℓ, av ℓ ^ 2 + A₂ * coarseCurlForm y := by
      rw [hav]
      exact htree (k + m) y hzy
    have i3 : q (k + m) Λ ≤ a (k + m) * ∑ ℓ, (Λ ℓ - av ℓ) ^ 2 + q (k + m + 1) y := by
      rw [hav]
      exact h1 (k + m) (by omega) Λ y
    have i4 := h2 (k + m + 1) y
    have i5 := chainForm_nonneg N c (fun j ↦ hamin.le.trans (ha j)) k m v'
    have i6 := sum_finestVal_sq_le N k m v'
    have e1 : ∑ i, v i ^ 2 = ∑ i, v' i ^ 2 + ∑ e, y e ^ 2 := by
      rw [hv', hy]
      exact sum_chain_succ N k m _
    have e2 : matForm (LinearMap.mul ℝ ℝ) (chainMat N c a k (m + 1)) v v =
        matForm (LinearMap.mul ℝ ℝ) (chainMat N c a k m) v' v' +
          a (k + m) * ∑ ℓ : Link4D (N (k + m)), (Λ ℓ - av ℓ) ^ 2 := by
      rw [hav, hΛ, hv', hy]
      refine (matForm_chainMat_succ N c _ a k m v v).trans ?_
      exact congrArg (fun s ↦ _ + a (k + m) * s) (Finset.sum_congr rfl fun ℓ _ ↦ (sq _).symm)
    have e3 : q (k + (m + 1)) (finestVal N k (m + 1) v) = q (k + m + 1) y := by
      rw [hy]
      rfl
    have i7 : ∑ ℓ : Link4D (N (k + m)), av ℓ ^ 2 ≤
        2 * ∑ ℓ, Λ ℓ ^ 2 + 2 * ∑ ℓ, (Λ ℓ - av ℓ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      nlinarith [sq_nonneg (2 * Λ ℓ - av ℓ)]
    rw [← hΛ] at i1 i6
    rw [e1, e2, e3]
    have hp : (1 : ℝ) ≤ (2 * A₁ + 2) ^ m := one_le_pow₀ (by linarith)
    have hq1 := hq0 (k + m + 1) y
    have hD0 : 0 ≤ ∑ ℓ : Link4D (N (k + m)), (Λ ℓ - av ℓ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcu0 := coarseCurl_real_nonneg y
    generalize matForm (LinearMap.mul ℝ ℝ) (chainMat N c a k m) v' v' = P at i1 i5 ⊢
    generalize ∑ ℓ : Link4D (N (k + m)), (Λ ℓ - av ℓ) ^ 2 = D at i3 i7 hD0 ⊢
    generalize ∑ ℓ : Link4D (N (k + m)), av ℓ ^ 2 = Av at i2 i7
    generalize ∑ ℓ, Λ ℓ ^ 2 = La at i6 i7
    generalize q (k + m) Λ = Q0 at i1 i3
    generalize q (k + m + 1) y = Q1 at i3 i4 hq1 ⊢
    generalize coarseCurlForm y = Cu at i2 i4 hcu0
    generalize ∑ i, v' i ^ 2 = V2 at i1 i6 ⊢
    generalize ∑ e, y e ^ 2 = Y2 at i2 ⊢
    have haD : amin * D ≤ a (k + m) * D := mul_le_mul_of_nonneg_right (ha _) hD0
    generalize a (k + m) * D = aD at i3 haD ⊢
    obtain ⟨T, hT⟩ : ∃ T, T = P + aD + Q1 := ⟨_, rfl⟩
    have haD0 : 0 ≤ aD := (mul_nonneg hamin.le hD0).trans haD
    have hT0 : 0 ≤ T := by linarith
    have hD : D ≤ T / amin := (le_div_iff₀ hamin).mpr (by linarith)
    have hCu : Cu ≤ T / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
    obtain ⟨C, hC⟩ : ∃ C, C = (2 * A₁ / amin + A₂ / c₁) * (2 * A₁ + 2) ^ m := ⟨_, rfl⟩
    have hBC : 2 * A₁ / amin + A₂ / c₁ ≤ C := by
      rw [hC]
      exact le_mul_of_one_le_right hB hp
    have hC0 : 0 ≤ C := hB.trans hBC
    rw [← hC] at i1
    have j1 : V2 ≤ C * T := i1.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    have j2 : (2 * A₁ / amin + A₂ / c₁) * T ≤ C * T := mul_le_mul_of_nonneg_right hBC hT0
    have j3 : (2 * A₁ / amin + A₂ / c₁) * T = A₁ * (2 * (T / amin)) + A₂ * (T / c₁) := by ring
    have j4 : (2 * A₁ / amin + A₂ / c₁) * (2 * A₁ + 2) ^ (m + 1) * T =
        2 * (C * T) + A₁ * (2 * (C * T)) := by
      rw [hC, pow_succ]
      ring
    have j5 : A₁ * Av ≤ A₁ * (2 * (C * T) + 2 * (T / amin)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA₁
    have j6 : A₂ * Cu ≤ A₂ * (T / c₁) := mul_le_mul_of_nonneg_left hCu hA₂
    rw [mul_add] at j5
    rw [← hT, j4]
    linarith

end Coercive

/-! ## Section 7. The model of a chain above the exact tower -/

section TowerChain

/-- The number of the curl form under the form of the exact tower, at every depth. -/
def curlFloor (amin amax : ℝ) : ℝ :=
  min (1 / 4) (amin * (19 / 36) / (1 + 21066 * amax) / 48)

theorem curlFloor_pos {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) :
    0 < curlFloor amin amax := by
  have h2 : 0 < amax := h0.trans_le h1
  unfold curlFloor
  exact lt_min (by norm_num) (by positivity)

/-- **The form of the exact tower is at least one number times the curl form, at every depth.** -/
theorem tower_ge_curl {aSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k ∧ aSeq k ≤ amax) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Y : Link4D Nc → ℝ) :
    curlFloor amin amax * coarseCurlForm Y ≤ iterBlockSchurForm4D ℝ aSeq J Nc Y := by
  have h1 : 0 < amax := h0.trans_le ((ha 0).1.trans (ha 0).2)
  have e1 : 10533 * amax / (21066 * amax) = 1 / 2 := by
    field_simp
    norm_num
  have h := iterBlockSchurForm4D_ge_curl (E := ℝ) (b := 17 / 36) (θ := 1 / 2) (Mc := 10533)
    (t := 21066 * amax) (aSeq := aSeq) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun M _ ↦ stapContracts_real fun _ ↦ rfl) h0 (fun k ↦ (ha k).1)
    (fun k ↦ (ha k).2) (by positivity) (by rw [e1]; norm_num) J Nc Y
  rw [e1] at h
  have e2 : (1 - 1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have e3 : (1 - 17 / 36 : ℝ) = 19 / 36 := by norm_num
  rw [e2, e3] at h
  exact h

/-- **The form of the exact tower loses at one step at most the square of the difference to the
    average.** -/
theorem tower_step_le {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → ℝ) (X : Link4D (scaleBox4D 1 Nc) → ℝ) :
    iterBlockSchurForm4D ℝ aSeq (J + 1) Nc Y ≤
      aSeq J * ∑ ℓ, (Y ℓ - linStapledAvg X ℓ) ^ 2 +
        iterBlockSchurForm4D ℝ aSeq J (scaleBox4D 1 Nc) X := by
  have hp := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
    (fun k ↦ (ha k).le) J (scaleBox4D 1 Nc)
  have h := blockSchurStepForm4D_stapAvg_add_le (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
    (ha J) hp.2.1 hp.2.2.2.1 (aSeq J • (Y - stapAvg (Nc := Nc) X)) X
  rw [inv_smul_smul₀ (ha J).ne', add_sub_cancel] at h
  have e1 : linkNormSq (aSeq J • (Y - stapAvg (Nc := Nc) X)) / aSeq J =
      aSeq J * ∑ ℓ, (Y ℓ - linStapledAvg X ℓ) ^ 2 := by
    unfold linkNormSq
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change ‖aSeq J * (Y ℓ - linStapledAvg X ℓ)‖ ^ 2 / aSeq J = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq (aSeq J)]
    have := (ha J).ne'
    field_simp
  rw [iterBlockSchurForm4D_succ_eq]
  rw [e1] at h
  linarith

theorem sum_stapCoeff_mul {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (X : Link4D Nf → ℝ)
    (ℓ : Link4D Nc) : ∑ e, stapCoeff ℓ e * X e = linStapledAvg X ℓ :=
  (linStapledAvg_eq_sum_coeff X ℓ).symm

/-- The number of the square norm under the model of a chain of `m` steps. -/
def chainFloor (amin amax : ℝ) (m : ℕ) : ℝ :=
  ((128 / amin + 364 / curlFloor amin amax) * 130 ^ m)⁻¹

/-- The weighted sums of the rows of the model of a chain of `m` steps. -/
def chainRow (amin amax : ℝ) (m : ℕ) : ℝ :=
  2640 * amax * 3 ^ m + towerSize amin amax * (4 * (64 / slopeCap amin amax) ^ 4)

/-- The rate, in the unit of the finest lattice, at which the solutions of the model fall. -/
def chainRate (amin amax : ℝ) (m : ℕ) : ℝ :=
  min 1 (chainFloor amin amax m / (2 * chainRow amin amax m)) *
    (slopeCap amin amax / 4 / 2 ^ m)

theorem chainFloor_pos {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 < chainFloor amin amax m := by
  have h2 := curlFloor_pos h0 h1
  unfold chainFloor
  positivity

theorem chainRow_pos {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 < chainRow amin amax m := by
  have h2 := slopeCap_pos h0 h1
  have h3 := towerSize_pos amin amax
  have h4 : 0 < amax := h0.trans_le h1
  unfold chainRow
  positivity

theorem chainRate_pos {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 < chainRate amin amax m := by
  have h2 := slopeCap_pos h0 h1
  have h3 := chainFloor_pos h0 h1 m
  have h4 := chainRow_pos h0 h1 m
  unfold chainRate
  exact mul_pos (lt_min one_pos (by positivity)) (by positivity)

theorem chainRate_le_one {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    chainRate amin amax m ≤ 1 := by
  have h2 := slopeCap_pos h0 h1
  have h3 := slopeCap_le h0 h1
  have h4 : slopeCap amin amax / 4 / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (by linarith : slopeCap amin amax / 4 ≤ 1).trans (one_le_pow₀ (by norm_num))
  unfold chainRate
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    ((one_mul _).le.trans h4)

/-- **The matrix of the model**: the block steps of the levels `k, …, k + m - 1` with the
    sharpnesses of the exact tower of the depth `r`, and the form of the exact tower at the level
    `k + m`. -/
def towerChainMat (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (bSeq : ℕ → ℝ) (r k m : ℕ)
    (i j : ChainIdx (fun j ↦ scaleBox4D j Nc) k m) : ℝ :=
  chainMat (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff) (fun j ↦ bSeq (r - 1 - j)) k m i j +
    lowMat (fun j ↦ scaleBox4D j Nc) k m
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) i j

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {bSeq : ℕ → ℝ}

theorem towerChainMat_symm (hb : ∀ j, 0 < bSeq j) (r k m : ℕ)
    (i j : ChainIdx (fun j ↦ scaleBox4D j Nc) k m) :
    towerChainMat Nc bSeq r k m i j = towerChainMat Nc bSeq r k m j i :=
  congrArg₂ (· + ·) (chainMat_symm _ _ _ _ _ _ _)
    (lowMat_symm _ _ _ (fun e e' ↦ towerKernel_symm hb _ _ e e') _ _)

/-- The form of the model: the form of the kernels and the form of the exact tower at the values on
    the finest level. -/
theorem matForm_towerChainMat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r k m : ℕ) (x y : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → E) :
    matForm β (towerChainMat Nc bSeq r k m) x y =
      matForm β (chainMat (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
          (fun j ↦ bSeq (r - 1 - j)) k m) x y +
        matForm β (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
          (finestVal (fun j ↦ scaleBox4D j Nc) k m x) (finestVal (fun j ↦ scaleBox4D j Nc) k m y) :=
  (matForm_add_mat β _ _ x y).trans (congrArg (_ + ·) (matForm_lowMat _ β k m _ x y))

/-- **THE MODEL FROM BELOW**: on the real fields that vanish on the trees of the blocks of every
    level, with one number for every depth, every level and every torus. -/
theorem towerChainMat_ge {amin amax : ℝ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))}
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    {r k m : ℕ} (hkm : k + m ≤ r) {v : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → ℝ}
    (hv : ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, v i = 0) :
    chainFloor amin amax m * ∑ i, v i ^ 2 ≤
      ∑ i, ∑ j, towerChainMat Nc bSeq r k m i j * (v i * v j) := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hb0 : ∀ j, 0 < bSeq j := fun j ↦ h0.trans_le (hb j).1
  have hc₁ := curlFloor_pos h0 h01
  have h := chain_coercive (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
    (a := fun j ↦ bSeq (r - 1 - j)) (A₁ := 64) (A₂ := 364) h0 hc₁ (by norm_num) (by norm_num)
    (fun j ↦ (hb _).1) (S := S)
    (fun j y hy ↦ by
      simp only [sum_stapCoeff_mul]
      exact sum_sq_le_of_zero_on_trees (fun _ ↦ rfl) fun e he ↦ hy e (hS j he))
    (q := fun j ↦ iterBlockSchurForm4D ℝ bSeq (r - j) (scaleBox4D j Nc)) k (r := r)
    (fun j hj Y X ↦ by
      have e1 : r - j = (r - (j + 1)) + 1 := by omega
      have e2 : r - 1 - j = r - (j + 1) := by omega
      simp only [sum_stapCoeff_mul]
      rw [e1, e2]
      exact tower_step_le hb0 (r - (j + 1)) (scaleBox4D j Nc) Y X)
    (fun j Y ↦ tower_ge_curl h0 hb (r - j) (scaleBox4D j Nc) Y) m hkm v hv
  have e : ∑ i, ∑ j, towerChainMat Nc bSeq r k m i j * (v i * v j) =
      matForm (LinearMap.mul ℝ ℝ) (chainMat (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
        (fun j ↦ bSeq (r - 1 - j)) k m) v v +
      iterBlockSchurForm4D ℝ bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)
        (finestVal (fun j ↦ scaleBox4D j Nc) k m v) := by
    refine (matForm_towerChainMat (LinearMap.mul ℝ ℝ) r k m v v).trans (congrArg (_ + ·) ?_)
    rw [iterBlockSchurForm4D_eq_kerForm hb0]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ (mul_assoc _ _ _).symm
  have e4 : chainFloor amin amax m =
      ((2 * 64 / amin + 364 / curlFloor amin amax) * (2 * 64 + 2) ^ m)⁻¹ := by
    unfold chainFloor
    norm_num
  rw [e, e4, inv_mul_le_iff₀ (by positivity)]
  exact h

/-- **THE WEIGHTED SUMS OF THE ROWS OF THE MODEL.** -/
theorem sum_abs_towerChainMat_exp_le {amin amax : ℝ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) (r k m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hα1 : α ≤ slopeCap amin amax / 4 / 2 ^ m) (i : ChainIdx (fun j ↦ scaleBox4D j Nc) k m) :
    ∑ j, |towerChainMat Nc bSeq r k m i j| *
        Real.exp (α * chainDist (fun j ↦ scaleBox4D j Nc) k m i j) ≤ chainRow amin amax m := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hγ0 := slopeCap_pos h0 h01
  have hγ1 := slopeCap_le h0 h01
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h1 := sum_abs_chainMat_exp_le (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
    (fun _ _ ↦ rfl) (shortAverage_stapled (fun j ↦ scaleBox4D j Nc) fun _ _ ↦ rfl)
    (a := fun j ↦ bSeq (r - 1 - j)) (amax := amax) (fun j ↦ h0.le.trans (hb _).1)
    (fun j ↦ (hb _).2) k m hα (by
      have h2 := (le_div_iff₀ (by positivity)).mp hα1
      linarith) i
  have h2 := sum_abs_lowMat_exp_le (fun j ↦ scaleBox4D j Nc) k m
    (q := towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) (α := α)
    (R := towerSize amin amax * (4 * (64 / slopeCap amin amax) ^ 4))
    (by have := towerSize_pos amin amax; positivity)
    (fun e ↦ sum_abs_towerKernel_exp_le h0 hb _ _
      (hα1.trans (div_le_self (by positivity) hp)) e) i
  have h3 : ∑ j, |towerChainMat Nc bSeq r k m i j| *
      Real.exp (α * chainDist (fun j ↦ scaleBox4D j Nc) k m i j) ≤
      ∑ j, (|chainMat (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
          (fun j ↦ bSeq (r - 1 - j)) k m i j| *
          Real.exp (α * chainDist (fun j ↦ scaleBox4D j Nc) k m i j) +
        |lowMat (fun j ↦ scaleBox4D j Nc) k m
          (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) i j| *
          Real.exp (α * chainDist (fun j ↦ scaleBox4D j Nc) k m i j)) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  rw [Finset.sum_add_distrib] at h3
  refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold chainRow
  norm_num

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- **THE MODEL OF A CHAIN OF BLOCK STEPS, WITH SOLUTIONS THAT FALL EXPONENTIALLY.** On the
    directions of the Lie algebra that vanish on the trees of the blocks of every level, the form
    `κ` times the kernels of the levels `k, …, k + m - 1` with the exact tower at the level `k + m`
    is a model whose solutions are bounded by `2 / (κ chainFloor)` times the exponential of
    `chainRate` times the distance: the floor and the rate are numbers of `m`, `amin` and `amax`,
    free of the torus, of the level, of the depth of the tower and of `κ`. -/
theorem towerChain_model {amin amax : ℝ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))}
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    {r k m : ℕ} (hkm : k + m ≤ r) {κ : ℝ} (hκ : 0 < κ) :
    ModelForm L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
      (kernelModel L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
        fun i j ↦ κ * towerChainMat Nc bSeq r k m i j)
      fun i j ↦ 2 / (κ * chainFloor amin amax m) *
        Real.exp (-(chainRate amin amax m * chainDist (fun j ↦ scaleBox4D j Nc) k m i j)) := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hγ0 := slopeCap_pos h0 h01
  exact modelForm_of_weighted_rows L
    (towerChainMat_symm (fun j ↦ h0.trans_le (hb j).1) r k m) (chainFloor_pos h0 h01 m)
    (chainRow_pos h0 h01 m) hκ (by positivity : 0 ≤ slopeCap amin amax / 4 / 2 ^ m)
    (fun v hv ↦ towerChainMat_ge h0 hb hS hkm hv) (chainDist_self _ k m) (chainDist_symm _ k m)
    (chainDist_triangle _ k m)
    fun i ↦ sum_abs_towerChainMat_exp_le h0 hb r k m (by positivity) le_rfl i

/-- **The sums of the rows of the kernel of the solutions**: at most a number of `m`, `amin` and
    `amax` over `κ`. -/
theorem sum_towerChain_green_le {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) (k m : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (i : ChainIdx (fun j ↦ scaleBox4D j Nc) k m) :
    ∑ j, 2 / (κ * chainFloor amin amax m) *
        Real.exp (-(chainRate amin amax m * chainDist (fun j ↦ scaleBox4D j Nc) k m i j)) ≤
      2 / (κ * chainFloor amin amax m) * (m * (4 * (16 / chainRate amin amax m) ^ 4)) := by
  have hfl := chainFloor_pos h0 h01 m
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_chain_exp_le (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k
    (chainRate_pos h0 h01 m) (chainRate_le_one h0 h01 m) m _) (by positivity)

end TowerChain

end

end Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
