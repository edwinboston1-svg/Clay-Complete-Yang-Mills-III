/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
import Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
/-!
# The exact lift of one coarse link through a chain is the smooth lift in the tree gauge

Namespace
`Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`LevelChain`, `gaugedPot`, `tailedLift_gaugedPot`, `liftAmp`, `liftRate` (roots 2773, 2780):
the chain of potentials of one coarse link through all the levels of the exact tower, in the
gauge of the lifts, with its curl, current and link norms and its tails;
`cellTreePotential4D`, `treeLinkFinset`: the potential of a field along the trees of the
blocks; `towerKernel`, `chainModel` (roots 2786, 2794): the form of the exact tower and the
model of a chain; `ChainBase`, `exists_chain_exactLift`, `chainPow`, `topCorner` (root 2798):
a base point of a chain and the exact lift of one coarse link there against a field nearly
exact for the model.

## What it proves

1. `treeSeq v`, `treedLift v`: THE SITE FUNCTIONS THAT BRING THE LIFTS OF EVERY LEVEL TO ZERO ON THE
   TREES OF THE BLOCKS, equal at a doubled site to the function of the coarser level.
   `levelChain_add_grad`: with them a chain of potentials stays a chain of potentials, with the same
   currents. `abs_treeSeq_le`, `abs_treedLift_le`: the tails of the function and of the field in the
   tree gauge, at the rate of the lift.
2. `TreeLift`: THE LIFT OF ONE COARSE LINK IN THE TREE GAUGE at every level of a ladder: the
   currents `h i`, the smooth fields `v i`, the gauge functions `χ i`, the corners `c i`; the
   pull of the currents, the relation of two levels, the form of the exact tower at
   `v i + grad χ i`, zero on the trees, the norms and the tails. `treeLift_of_levelChain`,
   `exists_treeLift`: every coarse link of a box has one, with `liftAmp`, `√chainConst`,
   `liftRate`, numbers of the sharpnesses alone.
3. `chainOf`, `chainDir`, `chainModel_treeLift`: THE MODEL OF A CHAIN ABOVE THE EXACT TOWER IS ZERO
   AT THIS LIFT ALONG EVERY DIRECTION OF THE LINKS OF THE CHAIN, and along a coarse direction it is
   the pairing with the current `h 0`: the lift in the tree gauge is the exact lift of the model,
   through any number of steps.
4. `treeRate`, `treeSize`, `tailNum`, `abs_chainOf_le`: the values of the lift on the links of the
   chain are at most `tailNum` times the power weight of the corner of the coarse link.
5. `abs_chainModel_cutLift_le`: THE LIFT CUT TO THE FREE LINKS OF A REGION whose frozen links
   off the trees stand at the distance `D` or more from the corner: the slope of the model
   there is at most `κ tailNum chainRow exp (- treeRate D)` times the power weight.
6. `liftErr`, `exists_lift_near_treeLift`: AT EVERY CONFIGURATION NEAR THE BASE POINT OF A
   CHAIN WITH THE INTERACTING WEIGHT OF ITS FINEST LEVEL, every direction `a` at a coarse link
   has an exact lift `Y` along the free links, and `Y j - (v + grad χ) j a` is at most
   `liftErr |a|` times the power weight of the corner.

## The row

Root 2780 holds the chain of potentials of one coarse link in the gauge of the lifts, with its norms
and tails; root 2798 the exact lift of the joint potential against any field that is
nearly exact for the model. The frozen links of a step are the trees of the blocks, on which the
exact lift is zero: here the chain of potentials is brought into the gauge in which it vanishes
there, is shown to solve the model exactly, and becomes that field. So the exact lift of the
interacting chain is a smooth lift plus the gradient of a gauge function, up to `liftErr`.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`pv_const.cjs` beside the module's text in the working folder;
logarithms to the base ten): at `m = 1`: `tailNum = 10 ^ 266`, `treeRate = 10 ^ (-12)`, and
`liftErr` is at most `10 ^ (-3)` once `treeRate D` is at least `5500` and `Rmax / κ` at most
`10 ^ (-2357)`. At `m = 3765`, from which the third order contracts by eight in the tree form:
`tailNum = 10 ^ 24064`, and `liftErr` is at most `10 ^ (-48161)`, the size that step reads, once
`treeRate D` is at least `8 · 10 ^ 5`, that is, `D` is at least `10 ^ 18` coarse spacings, and
`Rmax / κ` is at most `10 ^ (-366652)`. AGAINST THE QUANTITY IT IS USED WITH: the values of the
lift itself, at most `tailNum`. `Rmax / κ` falls like `κ ^ (-1/2)` times a power of `log κ` with
`ϑ`, so the order is `m`, then `ϑ`, `D`, then `κ`.

## The controls

`a = 0`: the exact lift is zero. No frozen link off the trees, no error of the finest level
and the kernels replaced by their model: `D` is free, `Rmax = 0`, `E' = 0`, and the exact lift
is the lift in the tree gauge. `m = 0`: the lift is the coarse link itself.

## The field it works towards

The premise on the lifts of the third and the second derivative of a level (the closeness `η` of the
third order in the tree form; `NearLift`, `NearFlat`, root 2759), for the local bounds of a level at
the next level (`LevelBounds`, root 2727; the plan page of the wall, section 24.83): the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp`
(root 2371), the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`treeSeq`; `treedLift`; `treeSeq_dbl`; `treedLift_zero`; `treedLift_tree`;
`levelChain_add_grad`; `exp_near_le`; `abs_treeSeq_le`; `abs_treedLift_le`; `TreeLift`;
`kerForm_tower_comm`; `treeLift_of_levelChain`; `exists_treeLift`; `scaleBox4D_add`; `chainOf`;
`chainDir`; `lastCLM_chainDir`; `chainBil_chainDir`; `matForm_smul_vec`; `corner_eq_topCorner`;
`abs_chainOf_le`; `treeRate`; `treeSize`; `tailNum`; `treeRate_pos`; `treeSize_nonneg`;
`tailNum_nonneg`; `exp_tail_le`; `exp_le_powExpConst_mul`; `chainModel_treeLift`;
`exists_cutDir`; `treeSet`; `chainOf_eq_zero_of_tree`; `liftErr`; `abs_chainModel_cutLift_le`;
`exists_lift_near_treeLift`.

## The domain of the statements

The boxes `scaleBox4D j Nc` of a ladder, sharpnesses `bSeq` between `amin` and `amax`; sections 1 to
4: real fields, every depth; sections 5 and 6: every compact connected simple group, a region whose
frozen links hold the links of the trees, the hypotheses of the exact lift of root 2798.
-/

set_option autoImplicit false

namespace Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D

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
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
  (latticeGrad4D cellTreePotential4D projectNonTreeGauge4D
    projectNonTreeGauge4D_preserves_curl_and_stapledAvg)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg stapAvg_add stapAvg_latticeGrad)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
  (gaugedPot gaugeSeq gaugeSeq_dbl gaugedPot_zero)
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
  (linStapledAvg_map_lin)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D (cornerSeq)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (LevelChain chainConst slopeCap slopeCap_pos)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum linkPair_single_one exists_linear_levelChain exists_isPotential_of_levelChain)
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D (FieldSizes)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (TailedLift tailedLift_gaugedPot liftAmp liftRate liftRate_pos liftRate_le powExpConst
    powExpConst_pos one_add_pow_le_exp)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
  (polarOf_eq_linkPair_of_isPotential paraLaw_iterBlockSchurForm4D)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D (kerForm)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDers)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D (freeDirs)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
open private linPlaqCurl_add_grad_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open private fineBlock4D_shift_eq_of_mem_treeLinkFinset norm_cellTreePotential4D_local_le
  from Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

/-! ## Section 1. The fields of the levels in the tree gauge -/

section TreeGauge

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **THE GAUGE FUNCTIONS THAT TAKE THE FIELDS OF THE LEVELS OFF THE TREES OF THE BLOCKS**: zero at
    the coarsest level; at the next level the function of the level before at the block of the site,
    less the potential of the field along the tree of the block. -/
def treeSeq (v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) :
    ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ
  | 0 => fun _ ↦ 0
  | i + 1 => fun y ↦
      treeSeq v i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) y) -
      cellTreePotential4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) (v (i + 1)) y

/-- The fields of the levels in the tree gauge. -/
def treedLift (v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ) :
    Link4D (scaleBox4D i Nc) → ℝ := v i + latticeGrad4D (treeSeq v i)

/-- The gauge function of a level reads the one of the level before at the corners. -/
theorem treeSeq_dbl (v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ)
    (x : Site4D (scaleBox4D i Nc)) :
    treeSeq v (i + 1) (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x) = treeSeq v i x := by
  have h1 := (projectNonTreeGauge4D_preserves_curl_and_stapledAvg (Nc := scaleBox4D i Nc)
    (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (v (i + 1))).2.1 x
  have h2 := fineBlock4D_dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
    (fun _ ↦ rfl) x
  change treeSeq v i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (dblSite4D x)) - cellTreePotential4D (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (v (i + 1)) (dblSite4D x) = _
  rw [h1, h2, sub_zero]

theorem treedLift_zero (v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) : treedLift v 0 = v 0 := by
  funext e
  change v 0 e + ((0 : ℝ) - 0) = v 0 e
  rw [sub_zero, add_zero]

/-- **The fields in the tree gauge vanish on the trees of the blocks.** -/
theorem treedLift_tree (v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (i : ℕ)
    {e : Link4D (scaleBox4D (i + 1) Nc)}
    (he : e ∈ treeLinkFinset (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)) :
    treedLift v (i + 1) e = 0 := by
  have h1 := congrFun (projectNonTreeGauge4D_preserves_curl_and_stapledAvg
    (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (v (i + 1))).1 e
  rw [extendTreeZero_mem_tree _ he] at h1
  have h2 := fineBlock4D_shift_eq_of_mem_treeLinkFinset (Nc := scaleBox4D i Nc)
    (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) he
  have h3 : (0 : ℝ) = v (i + 1) e - (cellTreePotential4D (Nc := scaleBox4D i Nc)
      (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (v (i + 1)) (shiftSite4D e.1 e.2) -
        cellTreePotential4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
          (fun _ ↦ rfl) (v (i + 1)) e.1) := h1
  have h4 : treedLift v (i + 1) e = v (i + 1) e +
      ((treeSeq v i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
          (fun _ ↦ rfl) (shiftSite4D e.1 e.2)) -
        cellTreePotential4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
          (fun _ ↦ rfl) (v (i + 1)) (shiftSite4D e.1 e.2)) -
       (treeSeq v i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
          (fun _ ↦ rfl) e.1) -
        cellTreePotential4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
          (fun _ ↦ rfl) (v (i + 1)) e.1)) := rfl
  rw [h4, h2]
  linarith

/-- **A CHAIN STAYS A CHAIN WHEN ITS POTENTIALS MOVE BY GRADIENTS** of functions that read the level
    before at the corners of the blocks. -/
theorem levelChain_add_grad {J : ℕ} {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) {ζ : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hζ : ∀ (i : ℕ) (x : Site4D (scaleBox4D i Nc)),
      ζ (i + 1) (dblSite4D (Nf := scaleBox4D (i + 1) Nc) x) = ζ i x) :
    LevelChain Nc J aSeq h fun i ↦ u i + latticeGrad4D (ζ i) where
  null := hc.null
  pull := hc.pull
  rel i hi := by
    have h1 : stapAvg (Nc := scaleBox4D i Nc) (u (i + 1) + latticeGrad4D (ζ (i + 1))) =
        stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + latticeGrad4D (ζ i) := by
      rw [stapAvg_add, stapAvg_latticeGrad (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (ζ (i + 1))]
      exact congrArg (fun φ ↦ stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + latticeGrad4D φ)
        (funext fun x ↦ hζ i x)
    have h2 := hc.rel i hi
    change u i + latticeGrad4D (ζ i) = stapAvg (Nc := scaleBox4D i Nc)
      (u (i + 1) + latticeGrad4D (ζ (i + 1))) + (aSeq i)⁻¹ • h i
    rw [h1, h2]
    abel
  top Y := by
    refine (hc.top Y).trans ?_
    unfold curlPair
    rw [linPlaqCurl_add_grad_msfc]

/-- An exponential of a distance read one step away. -/
theorem exp_near_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 64) {d d' Λ : ℝ} (hΛ : 1 ≤ Λ)
    (h : d ≤ d' + 1) :
    Real.exp (-(4 * γ * (d' / Λ))) ≤ 2 * Real.exp (-(4 * γ * (d / Λ))) := by
  have hΛ0 : 0 < Λ := by linarith
  have h2 : d / Λ ≤ d' / Λ + 1 := by
    rw [div_le_iff₀ hΛ0, add_mul, div_mul_cancel₀ _ hΛ0.ne', one_mul]
    linarith
  have h1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 4 * γ)
  have h3 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
    have h4 := Real.add_one_le_exp (-(1 / 16) : ℝ)
    have h5 : Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 16) : ℝ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 16 : ℝ)]
  calc Real.exp (-(4 * γ * (d' / Λ))) ≤ Real.exp (1 / 16 + -(4 * γ * (d / Λ))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (1 / 16) * Real.exp (-(4 * γ * (d / Λ))) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (-(4 * γ * (d / Λ))) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- **THE GAUGE FUNCTIONS OF FIELDS THAT FALL EXPONENTIALLY FALL EXPONENTIALLY**, with a number of
    the level. -/
theorem abs_treeSeq_le {m : ℕ} {S₀ γ : ℝ} (hS : 0 ≤ S₀) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 64)
    {p : Site4D Nc} {v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hv : ∀ i, i ≤ m → ∀ ℓ, |v i ℓ| ≤ 2 ^ i * S₀ *
      Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (cornerSeq Nc p i) : ℝ) / 2 ^ i)))) (i : ℕ) :
    i ≤ m → ∀ y, |treeSeq v i y| ≤ 8 * S₀ * i * 2 ^ i *
      Real.exp (-(4 * γ * ((siteInfDist y (cornerSeq Nc p i) : ℝ) / 2 ^ i))) := by
  induction i with
  | zero =>
    intro _ y
    have e1 : treeSeq v 0 y = 0 := rfl
    rw [e1, abs_zero, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  | succ i ih =>
    intro hi y
    obtain ⟨b, hb⟩ : ∃ b, b = fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) y := ⟨_, rfl⟩
    have hL : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ one_le_two
    have hcor : fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        (cornerSeq Nc p (i + 1)) = cornerSeq Nc p i := fineBlock4D_dblSite4D _ _
    have hd : (siteInfDist y (cornerSeq Nc p (i + 1)) : ℝ) ≤
        2 * (siteInfDist b (cornerSeq Nc p i) : ℝ) + 1 := by
      have h := siteInfDist_le_two_mul_fineBlock4D_add_one (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y (cornerSeq Nc p (i + 1))
      rw [hcor, ← hb] at h
      exact_mod_cast h
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-(4 * γ *
      ((siteInfDist y (cornerSeq Nc p (i + 1)) : ℝ) / 2 ^ (i + 1)))) := ⟨_, rfl⟩
    have hX0 : 0 < X := by
      rw [hX]
      exact Real.exp_pos _
    have hp0 : (0 : ℝ) < 2 ^ i := by positivity
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have k1 : |treeSeq v i b| ≤ 8 * S₀ * i * 2 ^ i * (2 * X) := by
      refine (ih (by omega) b).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have e1 : (siteInfDist b (cornerSeq Nc p i) : ℝ) / 2 ^ i =
          2 * (siteInfDist b (cornerSeq Nc p i) : ℝ) / 2 ^ (i + 1) := by
        rw [pow_succ, mul_comm (2 : ℝ), mul_div_mul_right _ _ two_ne_zero]
      rw [e1, hX]
      exact exp_near_le hγ hγ1 hL hd
    have k2 : |cellTreePotential4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) (v (i + 1)) y| ≤ 4 * (2 ^ (i + 1) * S₀ * (2 * X)) := by
      refine norm_cellTreePotential4D_local_le (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (S := v (i + 1)) (by positivity) (z := b)
        (fun ℓ hℓ ↦ ?_) hb.symm
      refine (hv (i + 1) hi ℓ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hX]
      refine exp_near_le hγ hγ1 hL ?_
      have h1 := siteInfDist_le_two_mul_fineBlock4D_add_one (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) y ℓ.1
      rw [hℓ, ← hb, siteInfDist_self] at h1
      have h2 := siteInfDist_triangle y ℓ.1 (cornerSeq Nc p (i + 1))
      have h3 : siteInfDist y (cornerSeq Nc p (i + 1)) ≤
          siteInfDist ℓ.1 (cornerSeq Nc p (i + 1)) + 1 := by omega
      exact_mod_cast h3
    have e2 : treeSeq v (i + 1) y = treeSeq v i b - cellTreePotential4D (Nc := scaleBox4D i Nc)
        (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (v (i + 1)) y := by
      rw [hb]
      rfl
    rw [e2, ← hX]
    refine (abs_sub _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
    push_cast
    rw [pow_succ]
    ring

/-- **THE FIELDS OF THE LEVELS IN THE TREE GAUGE FALL EXPONENTIALLY.** -/
theorem abs_treedLift_le {m : ℕ} {S₀ γ : ℝ} (hS : 0 ≤ S₀) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 64)
    {p : Site4D Nc} {v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hv : ∀ i, i ≤ m → ∀ ℓ, |v i ℓ| ≤ 2 ^ i * S₀ *
      Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (cornerSeq Nc p i) : ℝ) / 2 ^ i)))) {i : ℕ}
    (hi : i ≤ m) (ℓ : Link4D (scaleBox4D i Nc)) :
    |treedLift v i ℓ| ≤ S₀ * (1 + 24 * i) * 2 ^ i *
      Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (cornerSeq Nc p i) : ℝ) / 2 ^ i))) := by
  have hL : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-(4 * γ *
    ((siteInfDist ℓ.1 (cornerSeq Nc p i) : ℝ) / 2 ^ i))) := ⟨_, rfl⟩
  have k1 : |v i ℓ| ≤ 2 ^ i * S₀ * X := by
    rw [hX]
    exact hv i hi ℓ
  have k2 : |treeSeq v i ℓ.1| ≤ 8 * S₀ * i * 2 ^ i * X := by
    rw [hX]
    exact abs_treeSeq_le hS hγ hγ1 hv i hi ℓ.1
  have k3 : |treeSeq v i (shiftSite4D ℓ.1 ℓ.2)| ≤ 8 * S₀ * i * 2 ^ i * (2 * X) := by
    refine (abs_treeSeq_le hS hγ hγ1 hv i hi _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hX]
    refine exp_near_le hγ hγ1 hL ?_
    have h1 := siteInfDist_triangle ℓ.1 (shiftSite4D ℓ.1 ℓ.2) (cornerSeq Nc p i)
    have h2 := siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
    have h3 : siteInfDist ℓ.1 (cornerSeq Nc p i) ≤
        siteInfDist (shiftSite4D ℓ.1 ℓ.2) (cornerSeq Nc p i) + 1 := by omega
    exact_mod_cast h3
  have e1 : treedLift v i ℓ = v i ℓ +
      (treeSeq v i (shiftSite4D ℓ.1 ℓ.2) - treeSeq v i ℓ.1) := rfl
  rw [e1, ← hX]
  refine (abs_add_le _ _).trans ((add_le_add k1 ((abs_sub _ _).trans (add_le_add k3 k2))).trans
    (le_of_eq ?_))
  ring

end TreeGauge

/-! ## Section 2. The lift of one coarse link in the tree gauge, on any family of boxes -/

/-- **THE LIFT OF ONE COARSE LINK THROUGH THE BLOCK STEPS IN THE TREE GAUGE**, on the boxes `A i`,
    `A 0` the coarsest one: currents `h i`, smooth potentials `v i`, gauge functions `χ i` and the
    corners `c i` above the link `e₀`. The fields `v i + grad χ i` start at the value one of the
    link `e₀`, vanish on the trees of the blocks, and are the potentials of the currents under the
    form of the block steps below their level. `v i` has the three square norms of a lift; `v i`,
    `χ i` and their sum fall exponentially in the distance to the corner, in the unit `2 ^ i`. -/
structure TreeLift (A : ℕ → Fin 4 → ℕ) [∀ i μ, NeZero (A i μ)] (J : ℕ) (bSeq : ℕ → ℝ)
    (Amp S₀ γ : ℝ) (e₀ : Link4D (A 0)) (h v : ∀ i : ℕ, Link4D (A i) → ℝ)
    (χ : ∀ i : ℕ, Site4D (A i) → ℝ) (c : ∀ i : ℕ, Site4D (A i)) : Prop where
  corner_zero : c 0 = e₀.1
  corner_succ : ∀ i, c (i + 1) = dblSite4D (Nf := A (i + 1)) (c i)
  start : v 0 + latticeGrad4D (χ 0) = Pi.single e₀ (1 : ℝ)
  pull : ∀ i, i < J → ∀ Y : Link4D (A (i + 1)) → ℝ,
    ∑ e, h (i + 1) e * Y e = ∑ ℓ : Link4D (A i), h i ℓ * linStapledAvg Y ℓ
  rel : ∀ i, i < J → ∀ ℓ : Link4D (A i), (v i + latticeGrad4D (χ i)) ℓ =
    linStapledAvg (v (i + 1) + latticeGrad4D (χ (i + 1))) ℓ + (bSeq (J - 1 - i))⁻¹ * h i ℓ
  form : ∀ i, i ≤ J → ∀ Y : Link4D (A i) → ℝ,
    kerForm (towerKernel bSeq (J - i) (A i)) Y (v i + latticeGrad4D (χ i)) = ∑ ℓ, h i ℓ * Y ℓ
  tree : ∀ i, ∀ e ∈ treeLinkFinset (Nc := A i) (Nf := A (i + 1)),
    (v (i + 1) + latticeGrad4D (χ (i + 1))) e = 0
  size : ∀ i, i ≤ J → FieldSizes (v i) Amp (Amp * (1 / 2) ^ i) (Amp / (1 / 2) ^ i)
  tail : ∀ i, i ≤ J → ∀ ℓ, |v i ℓ| ≤ 2 ^ i * S₀ *
    Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (c i) : ℝ) / 2 ^ i)))
  gauge : ∀ i, i ≤ J → ∀ y, |χ i y| ≤ 8 * S₀ * i * 2 ^ i *
    Real.exp (-(4 * γ * ((siteInfDist y (c i) : ℝ) / 2 ^ i)))
  whole : ∀ i, i ≤ J → ∀ ℓ, |(v i + latticeGrad4D (χ i)) ℓ| ≤ S₀ * (1 + 24 * i) * 2 ^ i *
    Real.exp (-(4 * γ * ((siteInfDist ℓ.1 (c i) : ℝ) / 2 ^ i)))

/-- The form of the kernel of a tower is symmetric. -/
theorem kerForm_tower_comm {bSeq : ℕ → ℝ} (hb : ∀ j, 0 < bSeq j) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (X Y : Link4D Nc → ℝ) :
    kerForm (towerKernel bSeq J Nc) X Y = kerForm (towerKernel bSeq J Nc) Y X := by
  unfold kerForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [towerKernel_symm hb J Nc e' e]
  ring

/-- **THE LIFT OF A CHAIN OF POTENTIALS IN THE TREE GAUGE**: for the potentials `u` of a chain of
    the levels whose coarsest one is the unit field of one link, the potentials in the gauge of the
    lifts and the gauge functions of the trees have the sizes of `TreeLift`, with numbers of the
    sharpnesses alone. -/
theorem treeLift_of_levelChain (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} (hJ : 1 ≤ J)
    {bSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (e₀ : Link4D Nc) {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J (fun i ↦ bSeq (J - 1 - i)) h u) (hu0 : u 0 = Pi.single e₀ (1 : ℝ)) :
    TreeLift (fun i ↦ scaleBox4D i Nc) J bSeq (liftAmp amin amax) √(chainConst amin amax)
      (liftRate amin amax) e₀ h (gaugedPot Nc u) (treeSeq (gaugedPot Nc u))
        (cornerSeq Nc e₀.1) := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hb0 : ∀ j, 0 < bSeq j := fun j ↦ h0.trans_le (hb j).1
  have hS : 0 ≤ √(chainConst amin amax) := Real.sqrt_nonneg _
  have hγ := (liftRate_pos h0 h01).le
  have hγ1 := liftRate_le h0 h01
  obtain ⟨v, hv⟩ : ∃ v : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ, v = gaugedPot Nc u := ⟨_, rfl⟩
  have hcv : LevelChain Nc J (fun i ↦ bSeq (J - 1 - i)) h v := by
    rw [hv]
    exact levelChain_add_grad hc (gaugeSeq_dbl Nc u)
  have hcw : LevelChain Nc J (fun i ↦ bSeq (J - 1 - i)) h
      (fun i ↦ v i + latticeGrad4D (treeSeq v i)) := levelChain_add_grad hcv (treeSeq_dbl v)
  have ht : ∀ i, i ≤ J → TailedLift Nc i (liftAmp amin amax) √(chainConst amin amax)
      (liftRate amin amax) e₀ (v i) := fun i hi ↦ by
    rw [hv]
    exact tailedLift_gaugedPot Nc hJ hc h0 (fun j _ ↦ hb _) hi hu0
  have hv0 : v 0 = Pi.single e₀ (1 : ℝ) := by
    rw [hv]
    exact (gaugedPot_zero Nc u).trans hu0
  rw [← hv]
  exact
    { corner_zero := rfl
      corner_succ := fun _ ↦ rfl
      start := (treedLift_zero v).trans hv0
      pull := fun i hi Y ↦ by
        have h1 := hcw.pull i hi Y
        rw [linkPair_eq_sum, linkPair_eq_sum] at h1
        exact h1
      rel := fun i hi ℓ ↦ congrFun (hcw.rel i hi) ℓ
      form := fun i hi Y ↦ by
        have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ)
          (fun k ↦ (hb0 k).le) (J - i) (scaleBox4D i Nc)
        obtain ⟨d, hd⟩ := exists_isPotential_of_levelChain (bSeq := bSeq) hcw (fun _ _ ↦ rfl) hb0
          (r := J - i) (m := i) (by omega)
        have h1 := polarOf_eq_linkPair_of_isPotential
          (paraLaw_iterBlockSchurForm4D (fun k ↦ (hb0 k).le) (J - i) (scaleBox4D i Nc))
          hprops.2.2.1 hd Y
        rw [polarOf_tower_eq_kerForm hb0, linkPair_eq_sum] at h1
        exact (kerForm_tower_comm hb0 (J - i) (scaleBox4D i Nc) _ _).trans h1
      tree := fun i e he ↦ treedLift_tree v i he
      size := fun i hi ↦ (ht i hi).size
      tail := fun i hi ↦ (ht i hi).tail
      gauge := fun i hi ↦ abs_treeSeq_le hS hγ hγ1 (fun j hj ↦ (ht j hj).tail) i hi
      whole := fun i hi ↦ abs_treedLift_le hS hγ hγ1 (fun j hj ↦ (ht j hj).tail) hi }

/-- **THE LIFT EXISTS, WITH NUMBERS OF THE SHARPNESSES ALONE, AT EVERY DEPTH OF THE STEPS BELOW**:
    for every family `A` of boxes that doubles from `A 0` on. -/
theorem exists_treeLift {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A : ℕ → Fin 4 → ℕ}
    [∀ i μ, NeZero (A i μ)] (hA : A = fun i ↦ scaleBox4D i Nc) {J : ℕ} (hJ : 1 ≤ J)
    {bSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (e₀ : Link4D (A 0)) :
    ∃ (h v : ∀ i : ℕ, Link4D (A i) → ℝ) (χ : ∀ i : ℕ, Site4D (A i) → ℝ)
      (c : ∀ i : ℕ, Site4D (A i)),
      TreeLift A J bSeq (liftAmp amin amax) √(chainConst amin amax) (liftRate amin amax) e₀
        h v χ c := by
  subst hA
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun i ↦ bSeq (J - 1 - i))
    (fun i ↦ h0.trans_le (hb _).1) J
  obtain ⟨hu0, hc⟩ := hHU (Pi.single e₀ (1 : ℝ))
  exact ⟨_, _, _, _, treeLift_of_levelChain Nc hJ h0 hb e₀ hc hu0⟩

/-- The boxes of a ladder above the level `k` are the doublings of the box of the level `k`. -/
theorem scaleBox4D_add (Nc : Fin 4 → ℕ) (k : ℕ) :
    (fun i ↦ scaleBox4D (k + i) Nc) = fun i ↦ scaleBox4D i (scaleBox4D k Nc) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    change (fun μ ↦ 2 * scaleBox4D (k + i) Nc μ) = fun μ ↦ 2 * scaleBox4D i (scaleBox4D k Nc) μ
    rw [ih]

/-! ## Section 3. The lift solves the equation of the model of a chain exactly -/

section ModelEquation

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- The field on the links of a chain made of fields of its levels. -/
def chainOf (k : ℕ) (w : ∀ i : ℕ, Link4D (N (k + i)) → ℝ) : (m : ℕ) → ChainIdx N k m → ℝ
  | 0 => fun i ↦ Empty.elim i
  | m + 1 => Sum.elim (chainOf k w m) (w (m + 1))

/-- **The direction of a chain made of real fields of its levels and one vector**: `w 0` on the
    coarse links and `w i` at the level `i`, times the vector `a`. -/
def chainDir {M : Type*} [SMul ℝ M] (k : ℕ) (w : ∀ i : ℕ, Link4D (N (k + i)) → ℝ) (a : M)
    (m : ℕ) : (Link4D (N k) → M) × (ChainIdx N k m → M) :=
  (fun ℓ ↦ w 0 ℓ • a, fun i ↦ chainOf N k w m i • a)

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M]

theorem lastCLM_chainDir (k m : ℕ) (w : ∀ i : ℕ, Link4D (N (k + i)) → ℝ) (a : M) :
    lastCLM N k m (chainDir N k w a m) = fun e ↦ w m e • a := by
  cases m <;> rfl

/-- **THE FORM OF THE KERNELS ALONG THE FIELDS OF A CHAIN OF CURRENTS AND POTENTIALS TELESCOPES**:
    the difference of the field of a level to the stapled average of the next one is the current of
    the level over the sharpness, so what is left are the currents at the two ends. -/
theorem chainBil_chainDir (β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) {κ : ℝ} {b : ℕ → ℝ} (hb : ∀ j, b j ≠ 0) (k : ℕ)
    {h w : ∀ i : ℕ, Link4D (N (k + i)) → ℝ} (a : M) (m : ℕ) :
    (∀ i, i < m → ∀ Y : Link4D (N (k + (i + 1))) → ℝ,
      ∑ e, h (i + 1) e * Y e = ∑ ℓ : Link4D (N (k + i)), h i ℓ * linStapledAvg Y ℓ) →
    (∀ i, i < m → ∀ ℓ : Link4D (N (k + i)),
      w i ℓ = linStapledAvg (w (i + 1)) ℓ + (b (k + i))⁻¹ * h i ℓ) →
    ∀ z : (Link4D (N k) → M) × (ChainIdx N k m → M),
      chainBil N β (fun j ↦ κ * b j) k m z (chainDir N k w a m) =
        κ * (∑ ℓ : Link4D (N k), h 0 ℓ * β (z.1 ℓ) a -
          ∑ e, h m e * β (lastCLM N k m z e) a) := by
  induction m with
  | zero =>
    intro _ _ z
    have e1 : ∀ S : ℝ, κ * (S - S) = 0 := fun S ↦ by rw [sub_self, mul_zero]
    exact (e1 _).symm
  | succ m ih =>
    intro hpull hrel z
    have h1 := ih (fun i hi ↦ hpull i (by omega)) (fun i hi ↦ hrel i (by omega)) (initCLM N k m z)
    have h2 : initCLM N k m (chainDir N k w a (m + 1)) = chainDir N k w a m := rfl
    have h3 : ∀ ℓ : Link4D (N (k + m)), stepDiff N k m ℓ (chainDir N k w a (m + 1)) =
        ((b (k + m))⁻¹ * h m ℓ) • a := fun ℓ ↦ by
      have e1 : stepDiff N k m ℓ (chainDir N k w a (m + 1)) =
          lastCLM N k m (chainDir N k w a m) ℓ -
            linStapledAvg (fun e : Link4D (N (k + (m + 1))) ↦ w (m + 1) e • a) ℓ := rfl
      have e2 : linStapledAvg (fun e : Link4D (N (k + (m + 1))) ↦ w (m + 1) e • a) ℓ =
          linStapledAvg (w (m + 1)) ℓ • a :=
        linStapledAvg_map_lin (LinearMap.toSpanSingleton ℝ M a) (w (m + 1)) ℓ
      rw [e1, e2, lastCLM_chainDir, ← sub_smul, hrel m (Nat.lt_succ_self m) ℓ, add_sub_cancel_left]
    have h4 : ∀ ℓ : Link4D (N (k + m)), β (stepDiff N k m ℓ z)
        (stepDiff N k m ℓ (chainDir N k w a (m + 1))) =
        (b (k + m))⁻¹ * (h m ℓ * β (lastCLM N k m (initCLM N k m z) ℓ) a -
          h m ℓ * linStapledAvg (fun e ↦ β (lastCLM N k (m + 1) z e) a) ℓ) := fun ℓ ↦ by
      have e1 : stepDiff N k m ℓ z = lastCLM N k m (initCLM N k m z) ℓ -
          linStapledAvg (lastCLM N k (m + 1) z) ℓ := rfl
      have e2 : linStapledAvg (fun e ↦ β (lastCLM N k (m + 1) z e) a) ℓ =
          β (linStapledAvg (lastCLM N k (m + 1) z) ℓ) a :=
        linStapledAvg_map_lin (β.flip a) (lastCLM N k (m + 1) z) ℓ
      rw [h3, map_smul, smul_eq_mul, e1, map_sub, LinearMap.sub_apply, e2]
      ring
    have h5 : ∑ ℓ : Link4D (N (k + m)), β (stepDiff N k m ℓ z)
        (stepDiff N k m ℓ (chainDir N k w a (m + 1))) =
        (b (k + m))⁻¹ * (∑ ℓ, h m ℓ * β (lastCLM N k m (initCLM N k m z) ℓ) a -
          ∑ e, h (m + 1) e * β (lastCLM N k (m + 1) z e) a) := by
      rw [hpull m (Nat.lt_succ_self m) fun e ↦ β (lastCLM N k (m + 1) z e) a,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ h4 ℓ
    have h6 : ∀ S : ℝ, κ * b (k + m) * ((b (k + m))⁻¹ * S) = κ * S := fun S ↦ by
      rw [mul_assoc, mul_inv_cancel_left₀ (hb _)]
    rw [chainBil_succ, h2, h1, h5, h6]
    have e3 : (initCLM N k m z).1 = z.1 := rfl
    rw [e3]
    ring

/-- The form of a real matrix along a field times a vector. -/
theorem matForm_smul_vec {J : Type*} [Fintype J] (β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (q : J → J → ℝ)
    (x : J → M) (w : J → ℝ) (a : M) :
    matForm β q x (fun j ↦ w j • a) = ∑ i, ∑ j, q i j * β (x i) a * w j := by
  unfold matForm
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

end ModelEquation

/-! ## Section 4. The sizes of the lift on a chain, under the power weight of its corner -/

section Sizes

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {k J : ℕ} {bSeq : ℕ → ℝ} {Amp S₀ γ : ℝ}
  {e₀ : Link4D (N (k + 0))} {h v : ∀ i : ℕ, Link4D (N (k + i)) → ℝ}
  {χ : ∀ i : ℕ, Site4D (N (k + i)) → ℝ} {c : ∀ i : ℕ, Site4D (N (k + i))}

/-- The corners of the lift are the corners of the chain above the coarse link. -/
theorem corner_eq_topCorner (t : TreeLift (fun i ↦ N (k + i)) J bSeq Amp S₀ γ e₀ h v χ c)
    (m : ℕ) : c m = topCorner N k m e₀.1 := by
  induction m with
  | zero => exact t.corner_zero
  | succ m ih =>
    have h1 : c (m + 1) = dblSite4D (Nf := N (k + m + 1)) (c m) := t.corner_succ m
    rw [h1, ih]
    rfl

/-- **THE LIFT ON THE LINKS OF A CHAIN FALLS EXPONENTIALLY ON THE FINEST LATTICE.** -/
theorem abs_chainOf_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hS : 0 ≤ S₀) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 64) (t : TreeLift (fun i ↦ N (k + i)) J bSeq Amp S₀ γ e₀ h v χ c) (m : ℕ) :
    m ≤ J → ∀ i : ChainIdx N k m,
      |chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i| ≤
        2 * (S₀ * (1 + 24 * m) * 2 ^ m) *
          Real.exp (-(4 * γ * (((siteInfDist (chainCorner N k m i) (c m) : ℝ) + 1) / 2 ^ m))) := by
  induction m with
  | zero => exact fun _ i ↦ Empty.elim i
  | succ m ih =>
    intro hm i
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hp0 : (0 : ℝ) < 2 ^ m := by positivity
    rcases i with i | e
    · have h1 := ih (by omega) i
      have h2 := siteInfDist_dbl_dbl_le (hN (k + m)) (chainCorner N k m i) (c m)
      have h3 : c (m + 1) = dblSite4D (Nf := N (k + m + 1)) (c m) := t.corner_succ m
      have h4 : chainCorner N k (m + 1) (Sum.inl i) =
          dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m i) := rfl
      have h5 : chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) (m + 1) (Sum.inl i) =
          chainOf N k (fun i ↦ v i + latticeGrad4D (χ i)) m i := rfl
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (siteInfDist (chainCorner N k m i) (c m) : ℝ) := ⟨_, rfl⟩
      obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' =
          (siteInfDist (chainCorner N k (m + 1) (Sum.inl i)) (c (m + 1)) : ℝ) := ⟨_, rfl⟩
      have h6 : d' ≤ 2 * d + 1 := by
        rw [hd, hd', h3, h4]
        exact_mod_cast h2
      rw [← hd] at h1
      rw [h5, ← hd']
      refine h1.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le
        (by positivity))
      · refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hS)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) hp0.le (by positivity)) zero_le_two
        push_cast
        linarith
      · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have e1 : (d + 1) / 2 ^ m = 2 * (d + 1) / 2 ^ (m + 1) := by
          rw [pow_succ, mul_comm (2 : ℝ), mul_div_mul_right _ _ two_ne_zero]
        rw [e1]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have h1 := t.whole (m + 1) hm e
      have h2 := exp_near_le hγ hγ1 (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ (m + 1))
        (d' := (siteInfDist e.1 (c (m + 1)) : ℝ)) (le_refl _)
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
      change _ = 2 * (S₀ * (1 + 24 * ((m + 1 : ℕ) : ℝ)) * 2 ^ (m + 1)) *
        Real.exp (-(4 * γ * (((siteInfDist e.1 (c (m + 1)) : ℝ) + 1) / 2 ^ (m + 1))))
      ring

end Sizes

/-- **The rate of the lift on the finest lattice**, half of the rate of its tail. -/
def treeRate (amin amax : ℝ) (m : ℕ) : ℝ := slopeCap amin amax / 4 / 2 ^ m

/-- The size of the lift on a chain of `m` steps. -/
def treeSize (amin amax : ℝ) (m : ℕ) : ℝ := 2 * (√(chainConst amin amax) * (1 + 24 * m) * 2 ^ m)

/-- **The size of the lift on a chain of `m` steps under the power weight.** -/
def tailNum (amin amax : ℝ) (m : ℕ) : ℝ :=
  treeSize amin amax m * powExpConst 20 (treeRate amin amax m)

theorem treeRate_pos {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 < treeRate amin amax m := by
  have h := slopeCap_pos h0 h1
  unfold treeRate
  positivity

theorem treeSize_nonneg (amin amax : ℝ) (m : ℕ) : 0 ≤ treeSize amin amax m := by
  have h := Real.sqrt_nonneg (chainConst amin amax)
  unfold treeSize
  positivity

theorem tailNum_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 ≤ tailNum amin amax m :=
  mul_nonneg (treeSize_nonneg amin amax m) (powExpConst_pos 20 (treeRate_pos h0 h1 m)).le

/-- The tail of the lift as the square of an exponential at the rate `treeRate`. -/
theorem exp_tail_le {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) (d : ℝ) :
    Real.exp (-(4 * liftRate amin amax * ((d + 1) / 2 ^ m))) ≤
      Real.exp (-(treeRate amin amax m * d)) * Real.exp (-(treeRate amin amax m * d)) := by
  have h2 := treeRate_pos h0 h1 m
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have e : 4 * liftRate amin amax * ((d + 1) / 2 ^ m) = 2 * treeRate amin amax m * (d + 1) := by
    unfold liftRate treeRate
    ring
  rw [e]
  linarith

/-- An exponential of a distance against the inverse power of one plus the distance. -/
theorem exp_le_powExpConst_mul {α d : ℝ} (hα : 0 < α) (hd : 0 ≤ d) :
    Real.exp (-(α * d)) ≤ powExpConst 20 α * ((1 + d) ^ 20)⁻¹ := by
  have h1 := one_add_pow_le_exp 20 hα hd
  have h2 : 0 < (1 + d) ^ 20 := by positivity
  have h3 : Real.exp (-(α * d)) * Real.exp (α * d) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← div_eq_mul_inv, le_div_iff₀ h2]
  calc Real.exp (-(α * d)) * (1 + d) ^ 20 ≤
        Real.exp (-(α * d)) * (powExpConst 20 α * Real.exp (α * d)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = powExpConst 20 α * (Real.exp (-(α * d)) * Real.exp (α * d)) := by ring
    _ = powExpConst 20 α := by rw [h3, mul_one]

/-! ## Section 5. The exact lift of a chain against the lift in the tree gauge -/

section Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

/-- **THE LIFT IN THE TREE GAUGE SOLVES THE MODEL OF A CHAIN EXACTLY**: along the lift times a
    vector the form of the model reads the coarse part of the other direction alone. -/
theorem chainModel_treeLift (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {k J : ℕ}
    {bSeq : ℕ → ℝ} {Amp S₀ γ : ℝ} {e₀ : Link4D (N (k + 0))}
    {h v : ∀ i : ℕ, Link4D (N (k + i)) → ℝ} {χ : ∀ i : ℕ, Site4D (N (k + i)) → ℝ}
    {c : ∀ i : ℕ, Site4D (N (k + i))}
    (t : TreeLift (fun i ↦ N (k + i)) J bSeq Amp S₀ γ e₀ h v χ c) {m : ℕ} (hm : m ≤ J)
    {b : ℕ → ℝ} (hb : ∀ j, b j ≠ 0) (hbJ : ∀ i, i < m → b (k + i) = bSeq (J - 1 - i)) (κ : ℝ)
    (a : 𝓜) (z : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) :
    chainModel L N κ b k m (towerKernel bSeq (J - m) (N (k + m))) z
        (chainDir N k (fun i ↦ v i + latticeGrad4D (χ i)) a m) =
      κ * ∑ ℓ : Link4D (N k), h 0 ℓ * frobInner (z.1 ℓ) a := by
  have h1 := chainBil_chainDir N (frobBil L.repDim) (κ := κ) hb k
    (w := fun i ↦ v i + latticeGrad4D (χ i)) a m
    (fun i hi Y ↦ t.pull i (by omega) Y)
    (fun i hi ℓ ↦ by
      rw [hbJ i hi]
      exact t.rel i (by omega) ℓ) z
  have h2 := t.form m hm fun e ↦ frobInner (lastCLM N k m z e) a
  have h3 : matForm (frobBil L.repDim) (towerKernel bSeq (J - m) (N (k + m))) (lastCLM N k m z)
      (lastCLM N k m (chainDir N k (fun i ↦ v i + latticeGrad4D (χ i)) a m)) =
      ∑ e, h m e * frobInner (lastCLM N k m z e) a := by
    rw [lastCLM_chainDir, matForm_smul_vec]
    exact h2
  rw [chainModel_apply, h1, h3]
  have h4 : ∀ A B : ℝ, κ * (A - B) + κ * B = κ * A := fun A B ↦ by ring
  exact h4 _ _

/-- A real field times a vector, cut off at a set of links, as a direction of the free links. -/
theorem exists_cutDir {J : Type*} (S : Finset J) (W : J → ℝ) {a : 𝓜} (ha : a ∈ 𝔤) :
    ∃ Z : freeDirs L S, (∀ i ∈ S, Z.1 i = 0) ∧ ∀ i ∉ S, Z.1 i = W i • a := by
  classical
  have hmem : (fun i ↦ if i ∈ S then (0 : 𝓜) else W i • a) ∈ freeDirs L S := by
    have h1 : (∀ i, (if i ∈ S then (0 : 𝓜) else W i • a) ∈ 𝔤) ∧
        ∀ i ∈ S, (if i ∈ S then (0 : 𝓜) else W i • a) = 0 := by
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
      · split_ifs
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ ha
      · simp only [hi, ↓reduceIte]
    exact h1
  refine ⟨⟨_, hmem⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · change (if i ∈ S then (0 : 𝓜) else W i • a) = 0
    simp only [hi, ↓reduceIte]
  · change (if i ∈ S then (0 : 𝓜) else W i • a) = W i • a
    simp only [hi, ↓reduceIte]

variable {L} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

variable (Nc) in
/-- The links of the trees of the blocks at every level of a ladder. -/
def treeSet : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))
  | 0 => ∅
  | j + 1 => treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)

/-- The lift vanishes on the trees of the blocks. -/
theorem chainOf_eq_zero_of_tree {k J : ℕ} {bSeq : ℕ → ℝ} {Amp S₀ γ : ℝ}
    {e₀ : Link4D (scaleBox4D (k + 0) Nc)}
    {h v : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ}
    {χ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ} {c : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)}
    (t : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) J bSeq Amp S₀ γ e₀ h v χ c) (m : ℕ) :
    ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m,
      chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m i = 0 := by
  induction m with
  | zero => exact fun i ↦ Empty.elim i
  | succ m ih =>
    rintro (i | e) hi
    · exact ih i (Finset.inl_mem_disjSum.mp hi)
    · exact t.tree m e (Finset.inr_mem_disjSum.mp hi)

/-- The number that bounds the difference of the exact lift to the lift in the tree gauge, for a
    region whose frozen links off the trees are at the distance `D` of the corner. -/
def liftErr (amin amax κ Rmax E' D : ℝ) (m : ℕ) : ℝ :=
  2 * (powGreen amin amax m / κ) *
      (κ * (tailNum amin amax m * chainRow amin amax m *
          Real.exp (-(treeRate amin amax m * D))) + srcNum m * Rmax +
        (sizeNum m * Rmax + E') * tailNum amin amax m) +
    tailNum amin amax m * Real.exp (-(treeRate amin amax m * D))

variable {amin amax : ℝ} {bSeq : ℕ → ℝ} {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))}
  {r k m : ℕ} {C b₁ a₀ κ : ℝ}
  {F : (Link4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {e : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ}
  {V : Link4D (scaleBox4D k Nc) → carrierRange L}
  {U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L} {ϑ δ : ℝ}

/-- **THE SLOPE OF THE MODEL AT THE LIFT CUT OFF AT THE FROZEN LINKS.** The lift in the tree gauge,
    set to zero on the frozen links of a region, solves the model up to a slope that falls
    exponentially in the distance `D` of the frozen links off the trees to the corner. -/
theorem abs_chainModel_cutLift_le (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hkm : k + m ≤ r) (hκ : 0 < κ) {ℓ₀ : Link4D (scaleBox4D k Nc)}
    {h v : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ}
    {χ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ} {c : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)}
    (t : TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq (liftAmp amin amax)
      √(chainConst amin amax) (liftRate amin amax) ℓ₀ h v χ c) {D : ℝ}
    (hD : ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
        D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)) (a : 𝓜) :
    (∀ i, |chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m i| ≤
        tailNum amin amax m * chainPow (fun j ↦ scaleBox4D j Nc) k m
          (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) i) ∧
      (∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
        |chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m i| ≤
          tailNum amin amax m * Real.exp (-(treeRate amin amax m * D)) *
            chainPow (fun j ↦ scaleBox4D j Nc) k m
              (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) i) ∧
      ∀ (Z : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜),
        (∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, Z i = 0) →
        (∀ i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, Z i =
          chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m i • a) →
        ∀ x : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
          |chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
              (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
              ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x) (atLink ℓ₀ a, Z)| ≤
            ∑ j, κ * (tailNum amin amax m * chainRow amin amax m *
              Real.exp (-(treeRate amin amax m * D)) * frobNorm a) *
              chainPow (fun j ↦ scaleBox4D j Nc) k m
                (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j * frobNorm (x j) := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hb0 : ∀ j, 0 < bSeq j := fun j ↦ h0.trans_le (hb j).1
  have hα := treeRate_pos h0 h01 m
  have hP := powExpConst_pos 20 hα
  have hK := treeSize_nonneg amin amax m
  obtain ⟨W, hW⟩ : ∃ W : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → ℝ, W =
    chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Site4D (scaleBox4D (k + m) Nc),
    p = topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1 := ⟨_, rfl⟩
  have hcp : c m = p := by
    rw [hp]
    exact corner_eq_topCorner (N := fun j ↦ scaleBox4D j Nc) t m
  obtain ⟨dd, hdd⟩ : ∃ dd : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → ℝ, dd = fun i ↦
    (siteInfDist p (chainCorner (fun j ↦ scaleBox4D j Nc) k m i) : ℝ) := ⟨_, rfl⟩
  have hd0 : ∀ i, 0 ≤ dd i := fun i ↦ by
    rw [hdd]
    exact Nat.cast_nonneg _
  have hpow : ∀ i, chainPow (fun j ↦ scaleBox4D j Nc) k m p i = ((1 + dd i) ^ 20)⁻¹ := fun i ↦ by
    rw [hdd]
    rfl
  -- the lift at the rate `treeRate`, twice
  have hW2 : ∀ i, |W i| ≤ treeSize amin amax m *
      (Real.exp (-(treeRate amin amax m * dd i)) * Real.exp (-(treeRate amin amax m * dd i))) :=
    fun i ↦ by
      have k1 := abs_chainOf_le (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl)
        (Real.sqrt_nonneg _) (liftRate_pos h0 h01).le (liftRate_le h0 h01) t m (by omega) i
      rw [← hW, hcp, siteInfDist_symm] at k1
      refine k1.trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [hdd]
      exact exp_tail_le h0 h01 m _
  have hexp1 : ∀ i, Real.exp (-(treeRate amin amax m * dd i)) ≤ 1 := fun i ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le (hd0 i)))
  have hexpP : ∀ i, Real.exp (-(treeRate amin amax m * dd i)) ≤
      powExpConst 20 (treeRate amin amax m) *
        chainPow (fun j ↦ scaleBox4D j Nc) k m p i := fun i ↦ by
    rw [hpow]
    exact exp_le_powExpConst_mul hα (hd0 i)
  have hcp0 := chainPow_pos (fun j ↦ scaleBox4D j Nc) k m p
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]
    exact Real.exp_pos _
  -- on the frozen links one of the two exponentials is the one of `D`
  have hcut : ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, |W i| ≤
      treeSize amin amax m * X * Real.exp (-(treeRate amin amax m * dd i)) := fun i hi ↦ by
    by_cases htr : i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m
    · have k1 : W i = 0 := by
        rw [hW]
        exact chainOf_eq_zero_of_tree t m i htr
      rw [k1, abs_zero]
      positivity
    · have k1 : D ≤ dd i := by
        rw [hdd, hp]
        exact hD i hi htr
      have k2 : Real.exp (-(treeRate amin amax m * dd i)) ≤ X := by
        rw [hX]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left k1 hα.le))
      refine (hW2 i).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k2 (Real.exp_pos _).le) hK
  rw [← hp, ← hW, ← hX]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun Z hZ0 hZ x ↦ ?_⟩
  · refine (hW2 i).trans ?_
    have k1 : Real.exp (-(treeRate amin amax m * dd i)) *
        Real.exp (-(treeRate amin amax m * dd i)) ≤ powExpConst 20 (treeRate amin amax m) *
          chainPow (fun j ↦ scaleBox4D j Nc) k m p i :=
      (mul_le_of_le_one_left (Real.exp_pos _).le (hexp1 i)).trans (hexpP i)
    refine (mul_le_mul_of_nonneg_left k1 hK).trans (le_of_eq ?_)
    unfold tailNum
    ring
  · refine (hcut i hi).trans ((mul_le_mul_of_nonneg_left (hexpP i) (by positivity)).trans
      (le_of_eq ?_))
    unfold tailNum
    ring
  · -- the part of the lift on the frozen links
    obtain ⟨R, hR⟩ : ∃ R : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜,
      R = fun i ↦ W i • a - Z i := ⟨_, rfl⟩
    have hRb : ∀ i, frobNorm (R i) ≤ treeSize amin amax m * X *
        Real.exp (-(treeRate amin amax m * dd i)) * frobNorm a := fun i ↦ by
      by_cases hi : i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
      · have k1 : R i = W i • a := by
          rw [hR]
          change W i • a - Z i = W i • a
          rw [hZ0 i hi, sub_zero]
        rw [k1, frobNorm_smul]
        exact mul_le_mul_of_nonneg_right (hcut i hi) (frobNorm_nonneg a)
      · have k1 : R i = 0 := by
          rw [hR]
          change W i • a - Z i = 0
          rw [hZ i hi, sub_self]
        rw [k1, frobNorm_zero]
        have := frobNorm_nonneg a
        positivity
    have hdir : chainDir (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) a m =
        (atLink ℓ₀ a, fun i ↦ W i • a) := by
      refine Prod.ext (funext fun ℓ ↦ ?_) (by rw [hW]; rfl)
      have k1 : (v 0 + latticeGrad4D (χ 0)) ℓ =
          (Pi.single ℓ₀ (1 : ℝ) : Link4D (scaleBox4D k Nc) → ℝ) ℓ := congrFun t.start ℓ
      change (v 0 + latticeGrad4D (χ 0)) ℓ • a = atLink ℓ₀ a ℓ
      rw [k1]
      unfold atLink
      by_cases hℓ : ℓ = ℓ₀
      · rw [hℓ, Pi.single_eq_same, Pi.single_eq_same, one_smul]
      · rw [Pi.single_eq_of_ne hℓ, Pi.single_eq_of_ne hℓ, zero_smul]
    have hJ : r - k - m = r - (k + m) := by omega
    have hmod := chainModel_treeLift L (fun j ↦ scaleBox4D j Nc) t (m := m) (by omega)
      (b := fun j ↦ bSeq (r - 1 - j)) (fun j ↦ (hb0 _).ne')
      (fun i hi ↦ congrArg bSeq (by omega)) κ a ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x)
    rw [hdir, hJ] at hmod
    have hz : κ * ∑ ℓ : Link4D (scaleBox4D k Nc),
        h 0 ℓ * frobInner ((0 : Link4D (scaleBox4D k Nc) → 𝓜) ℓ) a = 0 := by
      rw [Finset.sum_eq_zero fun ℓ _ ↦ ?_, mul_zero]
      rw [Pi.zero_apply, frobInner_zero_left, mul_zero]
    have hmod0 : chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
        ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x) (atLink ℓ₀ a, fun i ↦ W i • a) = 0 :=
      hmod.trans hz
    have hsplit : chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
        (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
        ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x) (atLink ℓ₀ a, Z) =
        chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
          (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
          ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x) (atLink ℓ₀ a, fun i ↦ W i • a) -
        chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
          (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
          ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x) (0, R) := by
      rw [← map_sub]
      refine congrArg _ (Prod.ext (sub_zero (atLink ℓ₀ a)).symm (funext fun i ↦ ?_))
      rw [hR]
      exact (sub_sub_cancel (W i • a) (Z i)).symm
    rw [hsplit, hmod0, zero_sub, abs_neg, chainModel_zero_left]
    have hrow : ∀ i, ∑ j, |towerChainMat Nc bSeq r k m i j| *
        Real.exp (-(treeRate amin amax m * dd j)) ≤
          chainRow amin amax m * Real.exp (-(treeRate amin amax m * dd i)) := fun i ↦ by
      have k1 := sum_abs_towerChainMat_exp_le (Nc := Nc) h0 hb r k m hα.le (le_refl _) i
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (((Finset.sum_mul _ _ _).symm).trans_le
        (mul_le_mul_of_nonneg_right k1 (Real.exp_pos (-(treeRate amin amax m * dd i))).le))
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have k2 : dd i ≤ dd j + chainDist (fun j ↦ scaleBox4D j Nc) k m i j := by
        rw [hdd]
        unfold chainDist
        have k3 := siteInfDist_triangle p (chainCorner (fun j ↦ scaleBox4D j Nc) k m j)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)
        rw [siteInfDist_symm (chainCorner (fun j ↦ scaleBox4D j Nc) k m j)] at k3
        beta_reduce
        exact_mod_cast k3
      have k4 := mul_le_mul_of_nonneg_left k2 hα.le
      linarith
    unfold matForm
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j, |κ * (chainMat (fun j ↦ scaleBox4D j Nc) (fun _ ↦ stapCoeff)
          (fun j ↦ bSeq (r - 1 - j)) k m i j + lowMat (fun j ↦ scaleBox4D j Nc) k m
            (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) i j) *
          frobBil L.repDim (x i) (R j)| ≤
        κ * (treeSize amin amax m * X * frobNorm a) * frobNorm (x i) *
          (|towerChainMat Nc bSeq r k m i j| *
            Real.exp (-(treeRate amin amax m * dd j))) := fun j ↦ by
      have k1 : |frobBil L.repDim (x i) (R j)| ≤ frobNorm (x i) * frobNorm (R j) :=
        abs_frobInner_le_frobNorm_mul _ _
      have k2 := mul_le_mul_of_nonneg_left (hRb j) (frobNorm_nonneg (x i))
      have k3 : 0 ≤ κ * |towerChainMat Nc bSeq r k m i j| := mul_nonneg hκ.le (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos hκ]
      refine (mul_le_mul_of_nonneg_left (k1.trans k2) k3).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← Finset.mul_sum]
    have ha0 := frobNorm_nonneg a
    have hx0 := frobNorm_nonneg (x i)
    refine (mul_le_mul_of_nonneg_left (hrow i) (by positivity)).trans ?_
    have hr0 : 0 ≤ chainRow amin amax m := (chainRow_pos h0 h01 m).le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexpP i) hr0)
      (by positivity)).trans (le_of_eq ?_)
    unfold tailNum
    ring

/-- **THE EXACT LIFT OF ONE COARSE LINK THROUGH A CHAIN IS THE LIFT IN THE TREE GAUGE UP TO A SMALL
    ERROR UNDER THE POWER WEIGHT.** At a base point of a chain above the exact tower (the letters
    of `exists_chain_exactLift`), for a region whose frozen links off the trees are at the distance
    `D` of the corner of `ℓ₀`: there are real fields `v i`, `χ i` of the levels, a `TreeLift` with
    numbers of the sharpnesses alone, such that at every configuration within `δ` of the base point
    every direction `a` at `ℓ₀` has an exact lift `Y` along the free links, and
    `Y j - (v + grad χ) j a` is at most `liftErr |a|` times the power weight of the corner. -/
theorem exists_lift_near_treeLift (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hkm : k + m ≤ r) (hkr : k < r) (hκ : 0 < κ)
    (hB : ChainBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) e V U₀ ϑ δ) {Rmax E E' : ℝ}
    (hR : ∀ j, secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rmax)
    (hE1 : ∀ i, ∑ j, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hsmall : 88519680 * Rmax * 3 ^ m + E ≤ chainGap amin amax m * κ) (hE'0 : 0 ≤ E')
    (hE' : ∀ p i, ∑ l, lowMat (fun j ↦ scaleBox4D j Nc) k m e i l *
      chainPow (fun j ↦ scaleBox4D j Nc) k m p l ≤
        E' * chainPow (fun j ↦ scaleBox4D j Nc) k m p i)
    (hsmall' : powGreen amin amax m / κ * (sizeNum m * Rmax + E') ≤ 1 / 2)
    (ℓ₀ : Link4D (scaleBox4D k Nc)) {D : ℝ}
    (hD : ∀ i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      i ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) (treeSet Nc) k m →
        D ≤ siteInfDist (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
          (chainCorner (fun j ↦ scaleBox4D j Nc) k m i)) :
    ∃ (h v : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ)
      (χ : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc) → ℝ)
      (c : ∀ i : ℕ, Site4D (scaleBox4D (k + i) Nc)),
      TreeLift (fun i ↦ scaleBox4D (k + i) Nc) (r - k) bSeq (liftAmp amin amax)
        √(chainConst amin amax) (liftRate amin amax) ℓ₀ h v χ c ∧
      (∀ i, |chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m i| ≤
        tailNum amin amax m * chainPow (fun j ↦ scaleBox4D j Nc) k m
          (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) i) ∧
      ∀ {U : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L},
        (∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
          frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) → ∀ {a : 𝓜}, a ∈ 𝔤 →
        ∃ Y : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
          (∀ x : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
            rightDers [((0 : Link4D (scaleBox4D k Nc) → 𝓜), x.1), (atLink ℓ₀ a, Y.1)]
              (chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
                (matrixHom L) k m F)
              (carrierMatField L V,
                unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U) = 0) ∧
          ∀ j, frobNorm (Y.1 j - chainOf (fun j ↦ scaleBox4D j Nc) k
              (fun i ↦ v i + latticeGrad4D (χ i)) m j • a) ≤
            liftErr amin amax κ Rmax E' D m * frobNorm a *
              chainPow (fun j ↦ scaleBox4D j Nc) k m
                (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  obtain ⟨h, v, χ, c, t⟩ := exists_treeLift (scaleBox4D_add Nc k) (J := r - k) (by omega) h0 hb ℓ₀
  refine ⟨h, v, χ, c, t, ?_, fun {U} hU {a} ha ↦ ?_⟩
  · exact (abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ t hD 0).1
  obtain ⟨g1, g2, g3⟩ := abs_chainModel_cutLift_le (L := L) (S := S) h0 hb hkm hκ t hD a
  obtain ⟨Y, hY1, hY2⟩ := exists_chain_exactLift L h0 hb hS hkm hκ hB hR hE1 hsmall hE'0
    hE'
    hsmall' hU ℓ₀ ha
  refine ⟨Y, hY1, fun j ↦ ?_⟩
  obtain ⟨W, hW⟩ : ∃ W : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → ℝ, W =
    chainOf (fun j ↦ scaleBox4D j Nc) k (fun i ↦ v i + latticeGrad4D (χ i)) m := ⟨_, rfl⟩
  rw [← hW] at g1 g2 g3 ⊢
  have ha0 := frobNorm_nonneg a
  have hσ := chainPow_pos (fun j ↦ scaleBox4D j Nc) k m
    (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
  have hT0 := tailNum_nonneg h0 h01 m
  have hr0 : 0 ≤ chainRow amin amax m := (chainRow_pos h0 h01 m).le
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-(treeRate amin amax m * D)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]
    exact Real.exp_pos _
  rw [← hX] at g2 g3
  obtain ⟨Z, hZin, hZout⟩ := exists_cutDir L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) W ha
  have k1 := hY2 Z (T := tailNum amin amax m * chainRow amin amax m * X * frobNorm a)
    (B := tailNum amin amax m * frobNorm a) (by positivity) (by positivity)
    (fun x ↦ g3 Z.1 hZin hZout x.1)
    (fun i ↦ by
      by_cases hi : i ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
      · rw [hZin i hi, frobNorm_zero]
        have := hσ i
        positivity
      · rw [hZout i hi, frobNorm_smul]
        refine (mul_le_mul_of_nonneg_right (g1 i) ha0).trans (le_of_eq ?_)
        ring) j
  have k2 : frobNorm (Z.1 j - W j • a) ≤ tailNum amin amax m * X * frobNorm a *
      chainPow (fun j ↦ scaleBox4D j Nc) k m
        (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := by
    by_cases hj : j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m
    · rw [hZin j hj, zero_sub, frobNorm_neg, frobNorm_smul]
      refine (mul_le_mul_of_nonneg_right (g2 j hj) ha0).trans (le_of_eq ?_)
      ring
    · rw [hZout j hj, sub_self, frobNorm_zero]
      have := hσ j
      positivity
  have k3 : Y.1 j - W j • a = (Y.1 j - Z.1 j) + (Z.1 j - W j • a) := by abel
  rw [k3]
  refine (frobNorm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  unfold liftErr
  rw [← hX]
  ring

end Comparison

end

end Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
