/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
import Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
/-!
# The shift and the curvature of the regional chart free energy along a right move of the
coarse field

Namespace
`Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regStapledChartNegLogDensity` (root 852), the chart potential of a region at one exterior and
one coarse field; `regChartField` (root 2113), the fine field of a chart point;
`OneParamRegular` and `simpleGroupOneParamRegular` (root 1048); the moved coarse field with
its exponent and its forces, `rayExpAt`, `weightedForceAt`, `hasDerivAt_rayExpAt`,
`hasDerivAt_weightedForceAt`, `stapledBlockKer_eq_mul_exp_sum_at` (root 1205);
`continuous_stapledLinkAct_pair` (root 2253); the two variations of the marginal of a family
of potentials on a box, `hasDerivAt_boxMarginalNegLog_of_continuous` and
`hasDerivAt_boxProbExpect_potentialDeriv` (root 983).

## What it proves

1. `log_stapledBlockKer_sub_eq`: the logarithms of the block kernel at two coarse fields
   differ by the sum over the coarse links of the differences of the link actions.
   `regStapledChartNegLogDensity_change`: the chart potential of a region at `V'` is the chart
   potential at `V` minus that sum at the fine field of the chart point (root 2001 holds the
   case of two fields that differ at one link). `regStapledChartNegLogDensity_congr_carrier`:
   the chart potential reads a coarse field through its carrier matrices.
   `regStapledChartNegLogDensity_rightMove`: if the carrier matrices of `V'` are those of `V`
   moved to the right along the one-parameter subgroups of the links by `B ℓ τ`, the chart
   potential at `V'` is the chart potential at `V` minus the exponent of the move.
2. `regMoveForce`, `regMoveStiff`: the force and the stiffness of the move at a parameter and
   a chart point. `hasDerivAt_regStapledChartNegLogDensity_rightMove`,
   `hasDerivAt_regMoveForce`: along a curve of coarse fields with the moved carrier matrices
   the chart potential has in the parameter the derivative the force, and the force the
   derivative the stiffness, at every parameter and every chart point.
3. `continuous_regStapledChartNegLogDensity_rightMove`, `continuous_regMoveForce`,
   `continuous_regMoveStiff`: the three are continuous in the pair of the parameter and the
   chart point, for continuous one-parameter subgroups.
4. `hasDerivAt_regBoxFreeEnergy_rightMove`: THE SHIFT. The negative logarithm of the box
   integral of the regional chart density along the move has the derivative the box mean of
   the force. `hasDerivAt_regBoxShift_rightMove`: THE CURVATURE IS A MEAN LESS A VARIANCE. The
   box mean of the force has the derivative the box mean of the stiffness less the box
   variance of the force.
5. `continuous_oneParam_time`, `continuous_simpleGroupOneParam`, `exists_rightMoveCurve`: on
   every compact connected simple group the one-parameter subgroup of every tangent vector is
   continuous, and for every coarse field, regular subgroups and weights a curve of coarse
   fields with the moved carrier matrices exists.

## The row

Root 1205 holds the first and the second derivative of the integrated slice along a right move
of the coarse field on the whole lattice under Wilson's weight. The move of the setting (root
1498) is a comparison with its first derivative, the shift, and its second derivative, the
curvature, which is a difference of variances along a path of weights. Here the three objects
stand on the chart of a region at one exterior: the chart free energy of the region along a
right move of the coarse field at all its links, its shift, and its curvature. The curvature
is exact: it is the box mean of the stiffness less the box variance of the force, and no
constant stands in front of the variance.

## The constants at the values the hypotheses force

No constant: every statement is an equality, a derivative or a continuity.

## The controls

With `B = 0` the carrier matrices do not move, the force and the stiffness are zero at every
parameter, and the shift and the curvature are zero. At the parameter `0` the exponent of the
move is zero (`rayExpAt_zero`, root 1205) and the chart potential along the move is the chart
potential at `V`. By `regStapledChartNegLogDensity_congr_carrier` no statement depends on the
choice of the curve of coarse fields beyond its carrier matrices.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): a lower
bound of the curvature at the parameters of `[-1, 1]` is a midpoint inequality of the chart
free energy of the region at the three coarse fields of the move, and its loss is the box
variance of the force at each parameter with no factor in front of it.

## The names it supplies

`log_stapledBlockKer_sub_eq`; `regStapledChartNegLogDensity_change`;
`regStapledChartNegLogDensity_congr_carrier`; `regStapledChartNegLogDensity_rightMove`;
`regMoveForce`; `regMoveStiff`; `hasDerivAt_regStapledChartNegLogDensity_rightMove`;
`hasDerivAt_regMoveForce`; `continuous_stapledLinkAct_rightMove`;
`continuous_rayExpAt_joint`; `continuous_weightedForceAt_joint`;
`continuous_regStapledChartNegLogDensity_rightMove`; `continuous_regMoveForce`;
`continuous_regMoveStiff`; `hasDerivAt_regBoxFreeEnergy_rightMove`;
`hasDerivAt_regBoxShift_rightMove`; `continuous_oneParam_time`;
`continuous_simpleGroupOneParam`; `exists_rightMoveCurve`.

## The proofs

(1) The block kernel at two coarse fields is one kernel times the exponential of the summed
differences of the link actions (root 1205), and the chart potential holds the coarse field in
the logarithm of the block kernel alone. (2) The derivatives of the exponent and of the
weighted force of root 1205 at the fine field of the chart point. (3) The link action is
continuous in the pair of the fine field and the coarse value (root 2253); the fine field of
the chart is continuous in the chart point (root 2113). (4) The two variations of root 983 with
(2) and (3). (5) The matrix exponential is continuous, and the map onto the carrier range is
onto.
-/

set_option autoImplicit false

namespace Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D
open Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

noncomputable section

/-! ## Section 1. The block kernel and the chart potential at two coarse fields -/

/-- **The logarithms of the block kernel at two coarse fields** differ by the sum over the
    coarse links of the differences of the link actions at the two values. -/
theorem log_stapledBlockKer_sub_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V V' : Link4D Nc → G) :
    Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V') -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
      ∑ ℓ : Link4D Nc, (stapledLinkAct s a U ℓ (V' ℓ) - stapledLinkAct s a U ℓ (V ℓ)) := by
  rw [stapledBlockKer_eq_mul_exp_sum_at G hs a U V V',
    Real.log_mul (stapledBlockKer_pos G hs a U V).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **THE REGIONAL CHART POTENTIAL AT TWO COARSE FIELDS.** The chart potential of a region at
    the coarse field `V'` is the chart potential at `V` minus the sum over the coarse links of
    the differences of the link actions at the two values, at the fine field of the chart
    point. -/
theorem regStapledChartNegLogDensity_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V V' : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V' x =
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x -
        ∑ ℓ : Link4D Nc,
          (stapledLinkAct (matrixPlaq L) a (regChartField L hNf Λ W_bg W_out x) ℓ
              (carrierOnto L (V' ℓ)) -
            stapledLinkAct (matrixPlaq L) a (regChartField L hNf Λ W_bg W_out x) ℓ
              (carrierOnto L (V ℓ))) := by
  have hlog := log_stapledBlockKer_sub_eq (carrierRange L) (Nf := Nf) (Nc := Nc)
    (continuous_matrixPlaq L) a
    (blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
      (embedRegChartVec L hNf Λ x))
    (fun ℓ ↦ carrierOnto L (V ℓ)) (fun ℓ ↦ carrierOnto L (V' ℓ))
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity regChartField
  dsimp only
  linarith [hlog]

/-- The regional chart potential reads the coarse field through its carrier matrices. -/
theorem regStapledChartNegLogDensity_congr_carrier
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V V' : Link4D Nc → G) (hV' : ∀ ℓ : Link4D Nc, carrierOnto L (V' ℓ) = carrierOnto L (V ℓ))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V' x =
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x := by
  rw [regStapledChartNegLogDensity_change L hNf Λ a β W_bg W_out V V' x]
  simp only [hV', sub_self, Finset.sum_const_zero, sub_zero]

/-- **THE REGIONAL CHART POTENTIAL ALONG A RIGHT MOVE OF THE COARSE FIELD.** If the carrier
    matrices of `V'` are those of `V` moved to the right along the one-parameter subgroups of
    the links by the parameters `B ℓ τ`, the chart potential at `V'` is the chart potential at
    `V` minus the exponent of the move (`rayExpAt`, root 1205) at the fine field of the chart
    point. -/
theorem regStapledChartNegLogDensity_rightMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L)) (B : Link4D Nc → ℝ)
    (V V' : Link4D Nc → G) (τ : ℝ)
    (hV' : ∀ ℓ : Link4D Nc, carrierOnto L (V' ℓ) =
      carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V' x =
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x -
        rayExpAt a R (fun ℓ ↦ carrierOnto L (V ℓ)) B τ
          (regChartField L hNf Λ W_bg W_out x) := by
  rw [regStapledChartNegLogDensity_change L hNf Λ a β W_bg W_out V V' x]
  unfold rayExpAt
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hV' ℓ]

/-! ## Section 2. The force and the stiffness of a right move on the chart of a region -/

/-- **The force of a right move on the chart of a region.** At the parameter `τ` and the chart
    point `x`: minus the sum over the coarse links, with the weights `B`, of the link actions
    of the first derivative functions at the moved coarse field and the fine field of the
    chart point. It is the derivative in the parameter of the chart potential along the
    move. -/
def regMoveForce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L)) (B : Link4D Nc → ℝ)
    (V : Link4D Nc → G) (τ : ℝ) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  -weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R (fun ℓ ↦ carrierOnto L (V ℓ)) B B τ
    (regChartField L hNf Λ W_bg W_out x)

/-- **The stiffness of a right move on the chart of a region.** Minus the sum over the coarse
    links, with the weights `B ℓ ^ 2`, of the link actions of the second derivative functions
    at the moved coarse field. It is the derivative in the parameter of the force of the
    move. -/
def regMoveStiff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L)) (B : Link4D Nc → ℝ)
    (V : Link4D Nc → G) (τ : ℝ) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  -weightedForceAt (fun ℓ ↦ (R ℓ).s₂) a R (fun ℓ ↦ carrierOnto L (V ℓ)) B
    (fun ℓ ↦ B ℓ * B ℓ) τ (regChartField L hNf Λ W_bg W_out x)

/-- **THE FIRST DERIVATIVE.** Along a curve of coarse fields whose carrier matrices are those
    of `V` moved to the right by the parameters `B ℓ τ`, the chart potential of a region at a
    chart point has the derivative the force of the move. -/
theorem hasDerivAt_regStapledChartNegLogDensity_rightMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L)) (B : Link4D Nc → ℝ)
    (V : Link4D Nc → G) (Vc : ℝ → Link4D Nc → G)
    (hVc : ∀ (τ : ℝ) (ℓ : Link4D Nc), carrierOnto L (Vc τ ℓ) =
      carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc τ) x)
      (regMoveForce L hNf Λ a W_bg W_out R B V t x) t := by
  have e : (fun τ : ℝ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc τ) x) =
      fun τ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x -
        rayExpAt a R (fun ℓ ↦ carrierOnto L (V ℓ)) B τ
          (regChartField L hNf Λ W_bg W_out x) :=
    funext fun τ ↦ regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out R B V
      (Vc τ) τ (hVc τ) x
  rw [e]
  exact (hasDerivAt_rayExpAt a R (fun ℓ ↦ carrierOnto L (V ℓ)) B
    (regChartField L hNf Λ W_bg W_out x) t).const_sub _

/-- **THE SECOND DERIVATIVE.** The force of the move has in the parameter the derivative the
    stiffness of the move. -/
theorem hasDerivAt_regMoveForce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L)) (B : Link4D Nc → ℝ)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ regMoveForce L hNf Λ a W_bg W_out R B V τ x)
      (regMoveStiff L hNf Λ a W_bg W_out R B V t x) t :=
  (hasDerivAt_weightedForceAt a R (fun ℓ ↦ carrierOnto L (V ℓ)) B B
    (regChartField L hNf Λ W_bg W_out x) t).neg

/-! ## Section 3. Continuity in the pair of the parameter and the fine field -/

/-- The link action at a coarse value moved along a continuous one-parameter subgroup is
    continuous in the pair of the parameter and the fine field. -/
theorem continuous_stapledLinkAct_rightMove (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} {r : G → ℝ} (hr : Continuous r) (a : ℝ)
    (ℓ : Link4D Nc) (φ : Multiplicative ℝ →* G)
    (hφ : Continuous fun ε : ℝ ↦ φ (Multiplicative.ofAdd ε)) (v : G) (c : ℝ) :
    Continuous fun p : ℝ × (Link4D Nf → G) ↦
      stapledLinkAct r a p.2 ℓ (v * φ (Multiplicative.ofAdd (c * p.1))) := by
  have h1 : Continuous fun p : ℝ × (Link4D Nf → G) ↦
      ((p.2, v * φ (Multiplicative.ofAdd (c * p.1))) : (Link4D Nf → G) × G) :=
    continuous_snd.prodMk (continuous_const.mul
      (hφ.comp (continuous_const.mul continuous_fst)))
  exact (continuous_stapledLinkAct_pair G hr a ℓ).comp h1

/-- The exponent of a right move is continuous in the pair of the parameter and the fine
    field. -/
theorem continuous_rayExpAt_joint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (R : Link4D Nc → OneParamRegular G s)
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (V : Link4D Nc → G) (B : Link4D Nc → ℝ) :
    Continuous fun p : ℝ × (Link4D Nf → G) ↦ rayExpAt a R V B p.1 p.2 := by
  unfold rayExpAt
  exact continuous_finsetSum _ fun ℓ _ ↦
    (continuous_stapledLinkAct_rightMove G hs a ℓ (R ℓ).φ (hφ ℓ) (V ℓ) (B ℓ)).sub
      ((continuous_stapledLinkAct_fineField hs a ℓ (V ℓ)).comp continuous_snd)

/-- The weighted force along a right move is continuous in the pair of the parameter and the
    fine field. -/
theorem continuous_weightedForceAt_joint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    {r : Link4D Nc → G → ℝ} (hr : ∀ ℓ : Link4D Nc, Continuous (r ℓ)) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s)
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (V : Link4D Nc → G) (B X : Link4D Nc → ℝ) :
    Continuous fun p : ℝ × (Link4D Nf → G) ↦ weightedForceAt r a R V B X p.1 p.2 := by
  unfold weightedForceAt
  exact continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul
      (continuous_stapledLinkAct_rightMove G (hr ℓ) a ℓ (R ℓ).φ (hφ ℓ) (V ℓ) (B ℓ))

/-- **The chart potential along the move is continuous in the pair of the parameter and the
    chart point.** -/
theorem continuous_regStapledChartNegLogDensity_rightMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L))
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (B : Link4D Nc → ℝ) (V : Link4D Nc → G)
    (hcont : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V))
    (Vc : ℝ → Link4D Nc → G)
    (hVc : ∀ (τ : ℝ) (ℓ : Link4D Nc), carrierOnto L (Vc τ ℓ) =
      carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ))) :
    Continuous fun p : ℝ × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc p.1) p.2 := by
  have e : (fun p : ℝ × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc p.1) p.2) =
      fun p ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V p.2 -
        rayExpAt a R (fun ℓ ↦ carrierOnto L (V ℓ)) B p.1
          (regChartField L hNf Λ W_bg W_out p.2) :=
    funext fun p ↦ regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out R B V
      (Vc p.1) p.1 (hVc p.1) p.2
  rw [e]
  exact (hcont.comp continuous_snd).sub
    ((continuous_rayExpAt_joint (carrierRange L) (continuous_matrixPlaq L) a R hφ
        (fun ℓ ↦ carrierOnto L (V ℓ)) B).comp
      (continuous_fst.prodMk
        ((continuous_regChartField L hNf Λ W_bg W_out).comp continuous_snd)))

/-- The force of the move is continuous in the pair of the parameter and the chart point. -/
theorem continuous_regMoveForce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L))
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (B : Link4D Nc → ℝ) (V : Link4D Nc → G) :
    Continuous fun p : ℝ × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      regMoveForce L hNf Λ a W_bg W_out R B V p.1 p.2 := by
  unfold regMoveForce
  exact ((continuous_weightedForceAt_joint (carrierRange L) (fun ℓ ↦ (R ℓ).cont_s₁) a R hφ
      (fun ℓ ↦ carrierOnto L (V ℓ)) B B).comp
    (continuous_fst.prodMk
      ((continuous_regChartField L hNf Λ W_bg W_out).comp continuous_snd))).neg

/-- The stiffness of the move is continuous in the pair of the parameter and the chart
    point. -/
theorem continuous_regMoveStiff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L))
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (B : Link4D Nc → ℝ) (V : Link4D Nc → G) :
    Continuous fun p : ℝ × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      regMoveStiff L hNf Λ a W_bg W_out R B V p.1 p.2 := by
  unfold regMoveStiff
  exact ((continuous_weightedForceAt_joint (carrierRange L) (fun ℓ ↦ (R ℓ).cont_s₂) a R hφ
      (fun ℓ ↦ carrierOnto L (V ℓ)) B (fun ℓ ↦ B ℓ * B ℓ)).comp
    (continuous_fst.prodMk
      ((continuous_regChartField L hNf Λ W_bg W_out).comp continuous_snd))).neg

/-! ## Section 4. The shift and the curvature of the chart free energy along the move -/

/-- **THE SHIFT ALONG THE MOVE.** The negative logarithm of the box integral of the regional
    chart density along a right move of the coarse field has in the parameter the derivative
    the box mean of the force of the move. -/
theorem hasDerivAt_regBoxFreeEnergy_rightMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a β r_sf : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L))
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (B : Link4D Nc → ℝ) (V : Link4D Nc → G) (Vc : ℝ → Link4D Nc → G)
    (hVc : ∀ (τ : ℝ) (ℓ : Link4D Nc), carrierOnto L (Vc τ ℓ) =
      carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)))
    (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) τ)
      (boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
        (regMoveForce L hNf Λ a W_bg W_out R B V t)) t := by
  obtain ⟨-, -, hc, -⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg hr_pos hr_lt
  exact hasDerivAt_boxMarginalNegLog_of_continuous (by linarith only [hr_pos])
    (regBlockFibreDim L hNf Λ)
    (Φ := fun σ x ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x)
    (Φ₁ := fun σ x ↦ regMoveForce L hNf Λ a W_bg W_out R B V σ x)
    (continuous_regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out R hφ B V
      (hc W_out V).2 Vc hVc)
    (continuous_regMoveForce L hNf Λ a W_bg W_out R hφ B V)
    (fun τ x ↦ hasDerivAt_regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out
      R B V Vc hVc x τ) t

/-- **THE CURVATURE ALONG THE MOVE IS A MEAN LESS A VARIANCE.** The box mean of the force of
    the move, under the regional chart density at the moved coarse field, has in the parameter
    the derivative the box mean of the stiffness of the move less the box variance of the
    force of the move. -/
theorem hasDerivAt_regBoxShift_rightMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a β r_sf : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L))
    (hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦ (R ℓ).φ (Multiplicative.ofAdd ε))
    (B : Link4D Nc → ℝ) (V : Link4D Nc → G) (Vc : ℝ → Link4D Nc → G)
    (hVc : ∀ (τ : ℝ) (ℓ : Link4D Nc), carrierOnto L (Vc τ ℓ) =
      carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)))
    (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc τ))
        (regMoveForce L hNf Λ a W_bg W_out R B V τ))
      (boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
          (regMoveStiff L hNf Λ a W_bg W_out R B V t) -
        (boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
            (fun x ↦ regMoveForce L hNf Λ a W_bg W_out R B V t x ^ 2) -
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
            (regMoveForce L hNf Λ a W_bg W_out R B V t) ^ 2)) t := by
  obtain ⟨-, -, hc, -⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg hr_pos hr_lt
  exact hasDerivAt_boxProbExpect_potentialDeriv (by linarith only [hr_pos])
    (regBlockFibreDim L hNf Λ)
    (Φ := fun σ x ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x)
    (Φ₁ := fun σ x ↦ regMoveForce L hNf Λ a W_bg W_out R B V σ x)
    (Φ₂ := fun σ x ↦ regMoveStiff L hNf Λ a W_bg W_out R B V σ x)
    (continuous_regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out R hφ B V
      (hc W_out V).2 Vc hVc)
    (continuous_regMoveForce L hNf Λ a W_bg W_out R hφ B V)
    (continuous_regMoveStiff L hNf Λ a W_bg W_out R hφ B V)
    (fun τ x ↦ hasDerivAt_regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out
      R B V Vc hVc x τ)
    (fun τ x ↦ hasDerivAt_regMoveForce L hNf Λ a W_bg W_out R B V x τ) t

/-! ## Section 5. The moves exist on every simple group of the target -/

/-- The one-parameter subgroup of a tangent vector is continuous in its parameter. -/
theorem continuous_oneParam_time
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent L) :
    Continuous fun t : ℝ ↦ oneParam L X t := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
  change Continuous fun t : ℝ ↦ NormedSpace.exp (t • X.1)
  have hsm : Continuous fun t : ℝ ↦ t • X.1 :=
    (continuous_id : Continuous fun t : ℝ ↦ t).smul continuous_const
  exact continuous_matrix_exp.comp hsm

/-- The subgroup of the regular data of a tangent vector (root 1048) is continuous. -/
theorem continuous_simpleGroupOneParam
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent L) :
    Continuous fun ε : ℝ ↦ (simpleGroupOneParamRegular L X).φ (Multiplicative.ofAdd ε) := by
  change Continuous fun ε : ℝ ↦ oneParam L X ε
  exact continuous_oneParam_time L X

/-- **A curve of coarse fields with the moved carrier matrices exists**, for every coarse
    field, every choice of regular one-parameter subgroups at the links and every weights. -/
theorem exists_rightMoveCurve
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (R : Link4D Nc → OneParamRegular (carrierRange L) (matrixPlaq L)) (B : Link4D Nc → ℝ)
    (V : Link4D Nc → G) :
    ∃ Vc : ℝ → Link4D Nc → G, ∀ (τ : ℝ) (ℓ : Link4D Nc),
      carrierOnto L (Vc τ ℓ) =
        carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)) :=
  ⟨fun τ ℓ ↦ Function.surjInv (surjective_carrierOnto L)
      (carrierOnto L (V ℓ) * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ))),
    fun _ _ ↦ Function.surjInv_eq (surjective_carrierOnto L) _⟩

end

end Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D
