/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfTheMeansOfThePlaquetteSumOfSU2OverThreeExactFramesInTheDial4D
import Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D

/-!
# The fibre means of plaquette sums of SU(2) over three frames against the frames, in the dial

Namespace `Aperanton.FibreMeansOfPlaquetteSumsOfSU2OverThreeFramesAgainstTheFramesInTheDial4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The conditional mean of a region at a fixed exterior `regTreeGaugeCondExpect` (root 898) and
its second difference over three coarse fields `regMeanSecondDiff` (root 2253); the weight
`regOffChartRatio` of the complement of the chart event and the join of a conditional mean with
the mean on the chart box (root 911); the tail of a box law outside a smaller box (root 2230);
the point of minimum up to `su2FrameEta` of a chart potential at a frame (root 2231); the
centred plaquette function `plaqCentred`, its local data along a curve of exact frames and the
constant `su2PlaqMeanConst` (root 2260); the second difference of three means from the local
data of a step (root 2164); `FrameCurve` (root 2205).

## What it proves

1. `abs_div_sub_div_add_le`, `abs_boxProbExpect_small_sub_le`: A BOX MEAN ON A BOX AND ON A
   SMALLER BOX INSIDE IT. For a continuous potential that on the box of the radius `r` is
   strongly midpoint convex with the modulus `κ` and has the centre a point of minimum up to
   `η`, a continuous `f` with `|f| ≤ B` on that box, `0 < ρ ≤ r` and
   `2 ^ D exp (η - κ ρ ^ 2 / 4) ≤ δ`: the means of `f` on the two boxes differ by at most
   `2 B δ`.
2. `setPlaqSum` (the sum over a set `S` of plaquettes of a plaquette function of a field),
   `framePlaqSum` (the same at a carrier field), `carrierPlaqCentred`, `setPlaqCentred` (the sum
   over `S` of the centred plaquette functions on the regional chart), with their continuity,
   the bound `card S (2 d)` and the two identities that carry one to the other
   (`carrierPlaqCentred_carrierOnto`, `setPlaqCentred_eq_carrier`).
3. `regTreeGaugeCondExpect_const`, `regTreeGaugeCondExpect_sub_const`: the conditional mean of
   a region of a constant is the constant, and of `F - c` is the mean of `F` less `c`.
4. `abs_regCondMean_setPlaqSum_sub_boxMean_le`: THE CONDITIONAL MEAN OF A PLAQUETTE SUM OF A
   REGION AGAINST THE MEAN ON A BOX OF ITS CHART, every compact connected simple Lie group of
   the library. At a background `W_bg`, under the hypotheses of 1 on the chart potential of the
   region on the chart box of the radius `r`: the conditional mean of `setPlaqSum S`, less the
   plaquette sum of the background, less the mean on the box of the radius `ρ` of the centred
   plaquette sum, is at most `2 card S (2 d) (δ + regOffChartRatio)` in absolute value.
5. `shellTerms_subset`, `su2_localStepData_setPlaqValue_of_frameCurve`,
   `su2_abs_meanSecondDiff3_setPlaqSum_le`: root 2260 for the plaquettes of ANY subset `S` of
   the plaquettes of the ring, with the same constant `su2PlaqMeanConst`.
6. `su2_abs_fibreMeanSecondDiff_setPlaqSum_le`: THE SECOND DIFFERENCE OVER THREE FRAMES OF THE
   CONDITIONAL MEANS OF A PLAQUETTE SUM OF SU(2), ON THE FIBRE INTEGRAL OF THE LATTICE. For a
   curve of exact frames of SU(2) under the hypotheses of the stiffness of the fibre integral
   of root 2236 (the chart box of a radius `rb`, the tail number `δ` of the two boxes, the
   weight `ε` of the complement of the chart event at the three frames), every set `S` of
   plaquettes of the ring and every dial `κ ≥ κ₀`:
   `|regMeanSecondDiff (setPlaqSum S) - (the second difference of framePlaqSum S at the frames
   -t, 0, t)| ≤ su2PlaqMeanConst t ^ 2 / sqrt κ + 16 card S d (δ + ε)`.

## The constant at the values its hypotheses force

`su2PlaqMeanConst` is the constant of root 2260 (of the order `10 ^ 31 / a_ker ^ 3` over the
fifth power of the fading rate, times the squares of the constants of the moves); it holds no
dial and no size of `S`. The second term holds `card S d` (the range of the plaquette sum over
two) times `δ + ε`. `δ` bounds `2 ^ D exp (su2FrameEta - a_ker R ^ 2 / (64 10 ^ 8))`, `D` the
dimension of the chart of the region: it is below one only for
`R ^ 2 ≥ 64 10 ^ 8 (D log 2 + su2FrameEta) / a_ker`, and with `c sqrt m R ≤ 1 / 161280` and
`8 ≤ c sqrt κ₀` the first dial `κ₀` is then at least `5 10 ^ 12 R ^ 2`: the first dial grows
with the dimension of the region. `ε` is a hypothesis on the weight of the complement of the
chart event of the radius `rb` (root 911), as in root 2236.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the level blocks of the plaquette sums of cells (roots 971, 2213): the level
block of a block sum at the top rung is a mean over the exteriors of the conditional means of
this module, and its answer to the coarse field is, by statement 6, the answer of the plaquette
sum of the classical frame up to `su2PlaqMeanConst t ^ 2 / sqrt κ` and the two tails. With root
2253 the left side is minus the derivative in the coupling, at a fixed sharpness of the kernel,
of the second difference of the free energy of the fibre integral.

## Domain of the theorems

1: every dimension. 2 to 4: every compact connected simple Lie group of the library (3: every
compact second countable Hausdorff group), every pair of lattices `Nf = 2 Nc`, every region.
5, 6: SU(2), every punctured ring group (6: with the outer radius `n + 1`).
-/

set_option autoImplicit false

namespace Aperanton.FibreMeansOfPlaquetteSumsOfSU2OverThreeFramesAgainstTheFramesInTheDial4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
open Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D
open Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D
open Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D
open Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D
open Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D
open Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
open Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
open Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
open Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
open Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D
open Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D
open Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D
open Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D
open Aperanton.LawAndStiffnessInTheDialOfSU2WithAConstantFreeOfTheFirstDial4D
open MeasureTheory Metric Filter Topology
open Aperanton.SecondDifferenceOfTheMeansOfThePlaquetteSumOfSU2OverThreeExactFramesInTheDial4D
open scoped BigOperators Matrix Pointwise
open MeasureTheory Set
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
open Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
open scoped Pointwise
open Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D
open Aperanton.TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D
open Filter Topology
open Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D
open scoped BigOperators
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D

/-! ## Section 1. A box mean on a box and on a smaller box inside it -/

/-- Two ratios whose numerators and denominators differ by parts bounded by a common weight. -/
theorem abs_div_sub_div_add_le {Nρ Zρ NT T B δ : ℝ} (hZρ : 0 < Zρ) (hT0 : 0 ≤ T)
    (hB : 0 ≤ B) (hNρ : |Nρ| ≤ B * Zρ) (hNT : |NT| ≤ B * T) (hT : T ≤ δ * (Zρ + T)) :
    |Nρ / Zρ - (Nρ + NT) / (Zρ + T)| ≤ 2 * B * δ := by
  have hZr : 0 < Zρ + T := by linarith only [hZρ, hT0]
  have h1 : |Nρ / Zρ| ≤ B := by
    rw [abs_div, abs_of_pos hZρ, div_le_iff₀ hZρ]
    exact hNρ
  have key : ∀ x y : ℝ, x * Zρ = Nρ → y * (Zρ + T) = Nρ + NT →
      (x - y) * (Zρ + T) = x * T - NT := by
    intro x y hx hy
    have e1 : (x - y) * (Zρ + T) = x * Zρ + x * T - y * (Zρ + T) := by ring
    rw [e1, hx, hy]
    ring
  have hk := key (Nρ / Zρ) ((Nρ + NT) / (Zρ + T)) (div_mul_cancel₀ Nρ hZρ.ne')
    (div_mul_cancel₀ (Nρ + NT) hZr.ne')
  have h2 : |Nρ / Zρ * T| ≤ B * T := by
    rw [abs_mul, abs_of_nonneg hT0]
    exact mul_le_mul_of_nonneg_right h1 hT0
  have h2' := abs_le.mp h2
  have hNT' := abs_le.mp hNT
  have hBT : B * T ≤ B * (δ * (Zρ + T)) := mul_le_mul_of_nonneg_left hT hB
  have h3 : |(Nρ / Zρ - (Nρ + NT) / (Zρ + T)) * (Zρ + T)| ≤ 2 * B * δ * (Zρ + T) := by
    rw [hk, abs_le]
    constructor
    · linarith only [h2'.1, hNT'.2, hBT]
    · linarith only [h2'.2, hNT'.1, hBT]
  rw [abs_mul, abs_of_pos hZr] at h3
  exact le_of_mul_le_mul_right h3 hZr

/-- **A BOX MEAN ON A BOX AND ON A SMALLER BOX INSIDE IT.** For a continuous potential that on
    the box `[-r, r] ^ D` is strongly midpoint convex with the modulus `κ ≥ 0` and has
    `W 0 - η ≤ W x`, a continuous function `f` with `|f| ≤ B` on that box, `0 < ρ ≤ r` and
    `2 ^ D exp (η - κ ρ ^ 2 / 4) ≤ δ`: the means of `f` under the law of `W` on the box of the
    radius `ρ` and on the box of the radius `r` differ by at most `2 B δ`. -/
theorem abs_boxProbExpect_small_sub_le {D : ℕ} {W f : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hf : Continuous f) {r κ η ρ δ B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hmin : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → W 0 - η ≤ W x)
    (hδ : 2 ^ D * Real.exp (η - κ * ρ ^ 2 / 4) ≤ δ)
    (hB : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |f x| ≤ B) :
    |boxProbExpect D (-ρ) ρ W f - boxProbExpect D (-r) r W f| ≤ 2 * B * δ := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hlt_r : -r < r := by linarith only [hr]
  have hlt_ρ : -ρ < ρ := by linarith only [hρ]
  have hfe : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) :=
    Real.continuous_exp.comp hW.neg
  have hfn : Continuous fun x : Fin D → ℝ ↦ f x * Real.exp (-W x) := hf.mul hfe
  have hZρ : 0 < boxIterIntegral D (-ρ) ρ (fun x ↦ Real.exp (-W x)) :=
    boxPartition_pos hlt_ρ hW
  have zr_eq : boxIterIntegral D (-r) r (fun x ↦ Real.exp (-W x)) =
      ∫ x in boxSet D (-r) r, Real.exp (-W x) := boxIterIntegral_eq_setIntegral hlt_r.le D hfe
  have zρ_eq : boxIterIntegral D (-ρ) ρ (fun x ↦ Real.exp (-W x)) =
      ∫ x in boxSet D (-ρ) ρ, Real.exp (-W x) := boxIterIntegral_eq_setIntegral hlt_ρ.le D hfe
  have nr_eq : boxIterIntegral D (-r) r (fun x ↦ f x * Real.exp (-W x)) =
      ∫ x in boxSet D (-r) r, f x * Real.exp (-W x) :=
    boxIterIntegral_eq_setIntegral hlt_r.le D hfn
  have nρ_eq : boxIterIntegral D (-ρ) ρ (fun x ↦ f x * Real.exp (-W x)) =
      ∫ x in boxSet D (-ρ) ρ, f x * Real.exp (-W x) :=
    boxIterIntegral_eq_setIntegral hlt_ρ.le D hfn
  have hBm : ∀ a b : ℝ, MeasurableSet (boxSet D a b) := fun a b ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hBc : IsCompact (boxSet D (-r) r) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint : IntegrableOn (fun x : Fin D → ℝ ↦ Real.exp (-W x)) (boxSet D (-r) r) :=
    hfe.continuousOn.integrableOn_compact hBc
  have hintN : IntegrableOn (fun x : Fin D → ℝ ↦ f x * Real.exp (-W x)) (boxSet D (-r) r) :=
    hfn.continuousOn.integrableOn_compact hBc
  have hsubB : boxSet D (-ρ) ρ ⊆ boxSet D (-r) r := by
    intro x hx
    have hx' : ∀ i, x i ∈ Set.Icc (-ρ) ρ := Set.mem_univ_pi.mp hx
    refine Set.mem_univ_pi.mpr fun i ↦ ?_
    have h := hx' i
    rw [Set.mem_Icc] at h ⊢
    constructor
    · linarith only [h.1, hρr]
    · linarith only [h.2, hρr]
  have hdm : MeasurableSet (boxSet D (-r) r \ boxSet D (-ρ) ρ) := (hBm _ _).diff (hBm _ _)
  have hunionZ : ∫ x in boxSet D (-r) r, Real.exp (-W x) =
      (∫ x in boxSet D (-ρ) ρ, Real.exp (-W x)) +
        ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) := by
    have h := MeasureTheory.setIntegral_union
      (disjoint_sdiff_self_right (x := boxSet D (-ρ) ρ) (y := boxSet D (-r) r))
      hdm (hint.mono_set hsubB) (hint.mono_set Set.sdiff_subset)
    rw [Set.union_sdiff_cancel hsubB] at h
    exact h
  have hunionN : ∫ x in boxSet D (-r) r, f x * Real.exp (-W x) =
      (∫ x in boxSet D (-ρ) ρ, f x * Real.exp (-W x)) +
        ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, f x * Real.exp (-W x) := by
    have h := MeasureTheory.setIntegral_union
      (disjoint_sdiff_self_right (x := boxSet D (-ρ) ρ) (y := boxSet D (-r) r))
      hdm (hintN.mono_set hsubB) (hintN.mono_set Set.sdiff_subset)
    rw [Set.union_sdiff_cancel hsubB] at h
    exact h
  have hZr' : 0 ≤ ∫ x in boxSet D (-r) r, Real.exp (-W x) :=
    MeasureTheory.setIntegral_nonneg (hBm _ _) fun x _ ↦ (Real.exp_pos (-W x)).le
  have hT0 : 0 ≤ ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) :=
    MeasureTheory.setIntegral_nonneg hdm fun x _ ↦ (Real.exp_pos (-W x)).le
  have htail : ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) ≤
      δ * ((∫ x in boxSet D (-ρ) ρ, Real.exp (-W x)) +
        ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x)) := by
    have h1 := setIntegral_diff_box_le hW hκ hr.le hρ.le hsc hmin
    have h2 : 2 ^ D * (Real.exp (η - κ * ρ ^ 2 / 4) *
        ∫ x in boxSet D (-r) r, Real.exp (-W x)) ≤
        δ * ∫ x in boxSet D (-r) r, Real.exp (-W x) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ hZr'
    rw [← hunionZ]
    exact h1.trans h2
  have hB0 : 0 ≤ B :=
    (abs_nonneg (f 0)).trans (hB 0 fun _ ↦ ⟨by simpa using hr.le, by simpa using hr.le⟩)
  have hbd : ∀ A : Set (Fin D → ℝ), MeasurableSet A → A ⊆ boxSet D (-r) r →
      |∫ x in A, f x * Real.exp (-W x)| ≤ B * ∫ x in A, Real.exp (-W x) := by
    intro A hAm hA
    have h1 : |∫ x in A, f x * Real.exp (-W x)| ≤ ∫ x in A, |f x * Real.exp (-W x)| :=
      MeasureTheory.abs_integral_le_integral_abs
    have h2 : ∫ x in A, |f x * Real.exp (-W x)| ≤ ∫ x in A, B * Real.exp (-W x) :=
      MeasureTheory.setIntegral_mono_on (MeasureTheory.Integrable.abs (hintN.mono_set hA))
        ((hint.mono_set hA).const_mul B) hAm fun x hx ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hB x (Set.mem_univ_pi.mp (hA hx)))
            (Real.exp_pos _).le
    rw [MeasureTheory.integral_const_mul] at h2
    exact h1.trans h2
  have hZρ' : 0 < ∫ x in boxSet D (-ρ) ρ, Real.exp (-W x) := by
    rw [← zρ_eq]
    exact hZρ
  unfold boxProbExpect
  rw [zr_eq, zρ_eq, nr_eq, nρ_eq, hunionZ, hunionN]
  exact abs_div_sub_div_add_le hZρ' hT0 hB0 (hbd _ (hBm (-ρ) ρ) hsubB)
    (hbd _ hdm Set.sdiff_subset) htail

/-! ## Section 2. The plaquette sum of a set of plaquettes, and the conditional mean of a
region of a function less a constant -/

/-- The sum over a set of plaquettes of a plaquette function of a field. -/
def setPlaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} (s : G → ℝ)
    (S : Finset (Plaquette4D N)) (U : Link4D N → G) : ℝ :=
  ∑ p ∈ S, s (plaquetteHolonomy4D U p)

theorem continuous_setPlaqSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (S : Finset (Plaquette4D N)) : Continuous (setPlaqSum s S) := by
  change Continuous fun U : Link4D N → G ↦ ∑ p ∈ S, s (plaquetteHolonomy4D U p)
  exact continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)

/-- The conditional mean of a region of a constant is the constant. -/
theorem regTreeGaugeCondExpect_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β c : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β (fun _ ↦ c) Vc W_out = c := by
  have hZ := (regTreeGaugePartition_pos G hNf Λ hs a β Vc W_out).ne'
  unfold regTreeGaugeCondExpect
  rw [MeasureTheory.integral_mul_const]
  unfold regTreeGaugePartition at hZ ⊢
  exact mul_div_cancel_left₀ c hZ

/-- The conditional mean of a region of a continuous function less a constant. -/
theorem regTreeGaugeCondExpect_sub_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) (c : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β (fun U ↦ F U - c) Vc W_out =
      regTreeGaugeCondExpect G hNf Λ s a β F Vc W_out - c := by
  have h := regTreeGaugeCondExpect_add_mul G hNf Λ hs a β 1 (-c) hF
    (continuous_const : Continuous fun _ : Link4D Nf → G ↦ (1 : ℝ)) Vc W_out
  beta_reduce at h
  rw [regTreeGaugeCondExpect_const G hNf Λ hs a β 1 Vc W_out] at h
  have e : (fun U : Link4D Nf → G ↦ F U - c) = fun U ↦ 1 * F U + -c * 1 := by
    funext U
    ring
  rw [e, h]
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 3. The plaquette sums of a carrier field and of the regional chart -/

/-- The sum over a set of plaquettes of the plaquette function of a carrier field. -/
def framePlaqSum (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (S : Finset (Plaquette4D N)) (V₀ : Link4D N → carrierRange L) : ℝ :=
  ∑ p ∈ S, matrixPlaq L (plaquetteHolonomy4D V₀ p)

/-- The sum over a set of plaquettes of the plaquette function of a carrier field, less its
    value at a centre field. -/
def carrierPlaqCentred (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (S : Finset (Plaquette4D N)) (V₀ U_H : Link4D N → carrierRange L) : ℝ :=
  ∑ p ∈ S, (matrixPlaq L (plaquetteHolonomy4D U_H p) -
    matrixPlaq L (plaquetteHolonomy4D V₀ p))

theorem continuous_carrierPlaqCentred (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (S : Finset (Plaquette4D N)) (V₀ : Link4D N → carrierRange L) :
    Continuous (carrierPlaqCentred L S V₀) := by
  change Continuous fun U_H : Link4D N → carrierRange L ↦
    ∑ p ∈ S, (matrixPlaq L (plaquetteHolonomy4D U_H p) -
      matrixPlaq L (plaquetteHolonomy4D V₀ p))
  exact continuous_finsetSum _ fun p _ ↦
    ((continuous_matrixPlaq L).comp
      (continuous_plaquetteHolonomy4D (carrierRange L) p)).sub continuous_const

/-- The centred plaquette sum of a set of plaquettes is at most `card S (2 d)`. -/
theorem abs_carrierPlaqCentred_le (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (S : Finset (Plaquette4D N)) (V₀ U_H : Link4D N → carrierRange L) :
    |carrierPlaqCentred L S V₀ U_H| ≤ (S.card : ℝ) * (2 * (L.repDim : ℝ)) := by
  have hb : ∀ u : carrierRange L, |matrixPlaq L u| ≤ (L.repDim : ℝ) := fun u ↦
    abs_charPlaq_le_dim (carrierRange L) (carrierRangeRep L) u
  unfold carrierPlaqCentred
  calc |∑ p ∈ S, (matrixPlaq L (plaquetteHolonomy4D U_H p) -
          matrixPlaq L (plaquetteHolonomy4D V₀ p))|
      ≤ ∑ p ∈ S, |matrixPlaq L (plaquetteHolonomy4D U_H p) -
          matrixPlaq L (plaquetteHolonomy4D V₀ p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, 2 * (L.repDim : ℝ) := Finset.sum_le_sum fun p _ ↦ by
        have h1 := abs_le.mp (hb (plaquetteHolonomy4D U_H p))
        have h2 := abs_le.mp (hb (plaquetteHolonomy4D V₀ p))
        rw [abs_le]
        constructor
        · linarith only [h1.1, h2.2]
        · linarith only [h1.2, h2.1]
    _ = (S.card : ℝ) * (2 * (L.repDim : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- At the carrier values of a field of the group the centred plaquette sum is the plaquette
    sum of the field less the plaquette sum of the centre. -/
theorem carrierPlaqCentred_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (S : Finset (Plaquette4D N)) (V₀ : Link4D N → carrierRange L)
    (U : Link4D N → G) :
    carrierPlaqCentred L S V₀ (fun e ↦ carrierOnto L (U e)) =
      setPlaqSum L.carrier.wilsonPlaq S U - framePlaqSum L S V₀ := by
  unfold carrierPlaqCentred setPlaqSum framePlaqSum
  rw [Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_carrierOnto L U p]
  rfl

/-- At the chart field of a centre the centred plaquette sum is the sum of the centred
    plaquette functions of the chart. -/
theorem carrierPlaqCentred_chart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Finset (Plaquette4D Nf))
    (V₀ : Link4D Nf → carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    carrierPlaqCentred L S V₀ (blockFibreGroupField L Nc Nf V₀ y) =
      ∑ p ∈ S, plaqCentred L Nc Nf V₀ p y := by
  unfold carrierPlaqCentred plaqCentred
  rw [blockFibreGroupField_zero L hNf]

/-- On the regional chart: the sum over a set of plaquettes of the centred plaquette
    functions. -/
def setPlaqCentred (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (S : Finset (Plaquette4D Nf))
    (V₀ : Link4D Nf → carrierRange L) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  ∑ p ∈ S, plaqCentred L Nc Nf V₀ p (embedRegChartVec L hNf Λ x)

theorem continuous_setPlaqCentred (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Finset (Plaquette4D Nf)) (V₀ : Link4D Nf → carrierRange L) :
    Continuous (setPlaqCentred L hNf Λ S V₀) := by
  change Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
    ∑ p ∈ S, plaqCentred L Nc Nf V₀ p (embedRegChartVec L hNf Λ x)
  exact continuous_finsetSum _ fun p _ ↦ continuous_plaqCentred_embed L hNf Λ V₀ p

theorem setPlaqCentred_eq_carrier (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Finset (Plaquette4D Nf)) (V₀ : Link4D Nf → carrierRange L)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    setPlaqCentred L hNf Λ S V₀ x =
      carrierPlaqCentred L S V₀
        (blockFibreGroupField L Nc Nf V₀ (embedRegChartVec L hNf Λ x)) :=
  (carrierPlaqCentred_chart L hNf S V₀ _).symm

theorem abs_setPlaqCentred_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Finset (Plaquette4D Nf)) (V₀ : Link4D Nf → carrierRange L)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    |setPlaqCentred L hNf Λ S V₀ x| ≤ (S.card : ℝ) * (2 * (L.repDim : ℝ)) := by
  rw [setPlaqCentred_eq_carrier]
  exact abs_carrierPlaqCentred_le L S V₀ _

/-! ## Section 4. The conditional mean of a plaquette sum of a region against the mean on a
box of its chart -/

/-- **THE CONDITIONAL MEAN OF A PLAQUETTE SUM OF A REGION AGAINST THE MEAN ON A BOX OF ITS
    CHART.** At a background `W_bg`, for a chart potential that on the chart box of the radius
    `r` is continuous, strongly midpoint convex with the modulus `κm ≥ 0` and has the centre a
    point of minimum up to `η`, `0 < ρ ≤ r` and `2 ^ D exp (η - κm ρ ^ 2 / 4) ≤ δ`: the
    conditional mean of the plaquette sum of a set `S` of plaquettes, less the plaquette sum of
    the background, less the mean on the box of the radius `ρ` of the centred plaquette sum of
    the chart, is at most `2 card S (2 d)` times `δ` plus the weight of the complement of the
    chart event of the radius `r`. -/
theorem abs_regCondMean_setPlaqSum_sub_boxMean_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (S : Finset (Plaquette4D Nf)) {r ρ κm η δ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hκm : 0 ≤ κm)
    (hcont : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V))
    (hsc : ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      (∀ i, y i ∈ Set.Icc (-r) r) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V (fun i ↦ (x i + y i) / 2) ≤
        (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x +
          regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V y) / 2 -
          (κm / 8) * ∑ i : Fin (regBlockFibreDim L hNf Λ), (x i - y i) ^ 2)
    (hmin : ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V 0 - η ≤
        regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x)
    (hδ : 2 ^ (regBlockFibreDim L hNf Λ) * Real.exp (η - κm * ρ ^ 2 / 4) ≤ δ) :
    |regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
          (setPlaqSum L.carrier.wilsonPlaq S) V W_out -
        framePlaqSum L S (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) -
        boxProbExpect (regBlockFibreDim L hNf Λ) (-ρ) ρ
          (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V)
          (setPlaqCentred L hNf Λ S
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)))| ≤
      2 * ((S.card : ℝ) * (2 * (L.repDim : ℝ))) *
        (δ + regOffChartRatio L hNf Λ a β W_bg r V W_out) := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hBG0 : (0 : ℝ) ≤ (S.card : ℝ) * (2 * (L.repDim : ℝ)) := by positivity
  have hi := regTreeGaugeCondExpect_sub_boxProbExpect_le_offChartRatio L hNf Λ a β W_bg hr
    hr_lt hBG0
    (continuous_carrierPlaqCentred L S
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)))
    (abs_carrierPlaqCentred_le L S
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)))
    V W_out
  have e1 : (fun U : Link4D Nf → G ↦ carrierPlaqCentred L S
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (fun e ↦ carrierOnto L (U e))) =
      fun U ↦ setPlaqSum L.carrier.wilsonPlaq S U -
        framePlaqSum L S (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) :=
    funext fun U ↦ carrierPlaqCentred_carrierOnto L S _ U
  have e2 : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ carrierPlaqCentred L S
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
          (embedRegChartVec L hNf Λ x))) =
      setPlaqCentred L hNf Λ S (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) :=
    funext fun x ↦ (setPlaqCentred_eq_carrier L hNf Λ S _ x).symm
  rw [e1, e2, regTreeGaugeCondExpect_sub_const G hNf Λ hs_c a β
    (continuous_setPlaqSum hs_c S) _ V W_out] at hi
  have hii := abs_boxProbExpect_small_sub_le hcont
    (continuous_setPlaqCentred L hNf Λ S
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)))
    hκm hρ hρr hsc hmin hδ (fun x _ ↦ abs_setPlaqCentred_le L hNf Λ S _ x)
  have hi' := abs_le.mp hi
  have hii' := abs_le.mp hii
  rw [abs_le]
  constructor
  · linarith only [hi'.1, hi'.2, hii'.1, hii'.2]
  · linarith only [hi'.1, hi'.2, hii'.1, hii'.2]

/-! ## Section 5. The local data of a step for the plaquettes of a subset of the ring -/

/-- A family of local terms on a subset of the index set is a family of local terms with the
    same count and power. -/
theorem shellTerms_subset (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {w : ℕ} {ι : Type*} {S S' : Finset ι} {d : ι → ℕ}
    {g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {N : ℝ} {P : ℕ} (hS : S' ⊆ S) (h : ShellTerms L hNf z₀ r_in M H w S d g N P) :
    ShellTerms L hNf z₀ r_in M H w S' d g N P := by
  unfold ShellTerms at h ⊢
  exact ⟨fun p hp ↦ h.1 p (hS hp), fun k ↦
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hS))).trans (h.2 k)⟩

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

set_option maxHeartbeats 800000 in
-- The statement joins the potential side of a step with the plaquette side at every index;
-- the elaboration at the three frames exceeds the default limit.
/-- **THE LOCAL DATA OF A STEP OF A CURVE OF EXACT FRAMES OF SU(2) FOR THE CENTRED PLAQUETTE
    SUM OF A SUBSET OF THE PLAQUETTES OF THE RING.** The statement of root 2260 with a subset
    `S` of the plaquettes of the ring in the place of all of them, and the same constants. -/
theorem su2_localStepData_setPlaqValue_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker β r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lg Lu Lu₂ bu Lδ m₂ s τ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    {S : Finset (Plaquette4D Nf)} (hS : S ⊆ ringPlaquettes hNf z₀ r_in M)
    (hβ : 0 < β) (haβ : 1 ≤ a_ker * β) (hr : 0 < r) (hRr : 2 ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hτ : 0 < τ) (hsτ : |s| + τ ≤ t)
    (hu1 : stepUP (plaqDblBound su2L) β bP Rr r ≤ Lu)
    (hu2 : stepUL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL e₁ Rr r ≤ Lu)
    (hb1 : stepBP (plaqDblBound su2L) β bP Rr ≤ bu)
    (hb2 : stepBL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL e₁ Rr ≤ bu)
    (hv1 : stepU2P (plaqDblBound su2L) β bP b₂P Rr r ≤ Lu₂)
    (hv2 : stepU2L (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL b₂L e₁ e₂ Rr r ≤
        Lu₂)
    (hLg : plaqDblBound su2L / Rr / (2 * r) ≤ Lg) (hLδ0 : 0 ≤ Lδ)
    (hLδ : 4 * plaqDblBound su2L * bP / (Rr * r) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
      shellConst 4 ϑ ≤ Lδ)
    (hm₂ : (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr *
      (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ ≤ m₂) :
    LocalStepData su2L hNf z₀ r_in M H r 2 S (potIndex hNf z₀ r_in M H)
      (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
        (a_ker * β) β (Bg s') W_out (Vc s'))
      (fun s' ↦ setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S
        (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s'))
      s τ Lg Lu Lu₂ bu Lδ
      (Lδ * (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        r)) m₂ ϑ (96 * (2 * (r_in : ℝ) + 3) ^ 4) (100 * (2 * (r_in : ℝ) + 3) ^ 4) 4 4 := by
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hPd := plaqDblBound_nonneg su2L
  have hRr0 : 0 < Rr := by linarith only [hRr]
  have hbox4 : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 4 := by
    rw [hr0e] at hbox
    linarith only [hbox]
  obtain ⟨hQ0, hQp, hQm, hT, hTL⟩ := su2_potential_step_of_frameCurve hNf z₀ r_in M H Bg W_out
    Vc hF hβ haβ hr hRr hbox hra0 hra hϑ0 hϑ1.le hbP hbL hb₂P hb₂L he₁ hsm1 hsm2 hsm3 hsm4 hτ
    hsτ hu1 hu2 hb1 hb2 hv1 hv2
  have hkey := plaqValue_step_of_frameCurve su2L hNf z₀ r_in M H Bg W_out Vc hF hr hRr hbox4
    hϑ0 hϑ1.le hbP hb₂P hsm1 hsm2 hτ hsτ
  have hcardS : ∀ k : ℕ, ((S.filter fun p ↦ plaqShell hNf z₀ r_in p = k).card : ℝ) ≤
      96 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := fun k ↦
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hS))).trans
      (card_ringPlaquettes_shell_le hNf z₀ r_in M k)
  have hcδ0 : 0 ≤ 4 * plaqDblBound su2L * bP / (Rr * r) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPd) hbP.le) (mul_pos hRr0 hr).le
  have hmδ0 : 0 ≤ (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPd) hb₂P.le)
      (mul_nonneg (mul_nonneg (by norm_num) hPd) (sq_nonneg bP))) hRr0.le
  have hδsum : ∑ p ∈ S,
      4 * plaqDblBound su2L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p ≤ Lδ :=
    (sum_shell_weights_le S (plaqShell hNf z₀ r_in)
      (fun p ↦ 4 * plaqDblBound su2L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p) hcδ0
      (by positivity) hϑ0.le hϑ1 (fun p _ ↦ le_rfl) hcardS).trans hLδ
  have h2sum : ∑ p ∈ S,
      (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr *
        ϑ ^ plaqShell hNf z₀ r_in p ≤ m₂ :=
    (sum_shell_weights_le S (plaqShell hNf z₀ r_in)
      (fun p ↦ (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr *
        ϑ ^ plaqShell hNf z₀ r_in p) hmδ0
      (by positivity) hϑ0.le hϑ1 (fun p _ ↦ le_rfl) hcardS).trans hm₂
  exact localStepData_of_frame_terms su2L hNf z₀ r_in M H S
    (potIndex hNf z₀ r_in M H)
    (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (a_ker * β) β (Bg s') W_out (Vc s'))
    (fun s' ↦ setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S
      (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s'))
    hτ hr.le (plaqShell hNf z₀ r_in) (potShell hNf z₀ r_in)
    (fun p x ↦ plaqCentred su2L Nc Nf
      (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s) p
      (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x))
    (fun p x ↦ plaqCentred su2L Nc Nf
      (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ)) p
      (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x))
    (fun p x ↦ plaqCentred su2L Nc Nf
      (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ)) p
      (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x))
    _ _ _ _ _ _ _
    (fun p ↦ 4 * plaqDblBound su2L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p)
    (fun p ↦ (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr *
      ϑ ^ plaqShell hNf z₀ r_in p)
    (shellTerms_subset su2L hNf z₀ r_in M H hS (shellTerms_plaqCentred su2L hNf z₀ r_in M H _))
    (fun p _ ↦ LipOnBox.mono
      (lipOnBox_plaqCentred_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p hRr hr hbox4)
      hLg)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hQ0 hQp hQm hT
    (card_potIndex_shell_le hNf z₀ r_in M H) hTL
    (fun p _ ↦ ⟨continuous_plaqCentred_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p,
      continuous_plaqCentred_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p⟩)
    (fun p _ ↦ ⟨(hkey p).1, (hkey p).2.1⟩) hδsum hLδ0
    (fun p _ ↦ ⟨(plaqCentred_embed_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p).trans
        (plaqCentred_embed_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p).symm,
      (plaqCentred_embed_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p).trans
        (plaqCentred_embed_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ p).symm⟩)
    (fun p _ ↦ (hkey p).2.2) h2sum

end SU2

section Main

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

set_option maxHeartbeats 1600000 in
-- The statement of the second difference of three means of root 2164 is unified with the
-- local data at the index sets of SU(2) mapped into the natural numbers; the elaboration
-- exceeds the default limit.
/-- **THE SECOND DIFFERENCE OVER THREE EXACT FRAMES OF THE BOX MEANS OF THE CENTRED PLAQUETTE
    SUM OF A SUBSET OF THE PLAQUETTES OF THE RING, SU(2), IN THE DIAL.** The statement of root
    2260 with a subset `S` of the plaquettes of the ring in the place of all of them: under
    the same hypotheses, at every dial `κ ≥ κ₀`, on the box of the radius `R / sqrt κ`, the
    second difference of the means of `setPlaqCentred S` at the frames `-t`, `0`, `t` under
    the chart laws at `-t`, `0`, `t` is at most `su2PlaqMeanConst t ^ 2 / sqrt κ`. -/
theorem su2_abs_meanSecondDiff3_setPlaqSum_le :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group) (S : Finset (Plaquette4D Nf)),
        S ⊆ ringPlaquettes hNf z₀ r_in M →
        FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 0 < R →
        0 ≤ t → 0 ≤ rp → 0 ≤ ra → 0 < ϑ → ϑ < 1 →
        0 < bP → 0 < bL → 0 < b₂P → 0 < b₂L → 0 ≤ e₁ → 0 ≤ e₂ →
        16 * (t * bP) ≤ 1 → 8 * (t ^ 2 * b₂P) ≤ 1 →
        8 * (t * bL) ≤ radBallDbl su2d → 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d →
        0 < c → 8 ≤ c * Real.sqrt κ₀ →
        c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) + rp + ra ≤
          a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤
          cleanCollarPathRadius su2L →
        ∀ κ : ℝ, κ₀ ≤ κ →
          |meanSecondDiff3 (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
              (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
              (regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
                (a_ker * κ) κ (Bg (-t)) W_out (Vc (-t)))
              (regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
                (a_ker * κ) κ (Bg 0) W_out (Vc 0))
              (regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
                (a_ker * κ) κ (Bg t) W_out (Vc t))
              (setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S
                (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (-t)))
              (setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S
                (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out 0))
              (setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S
                (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out t))| ≤
            su2PlaqMeanConst a_ker c R ϑ bP bL e₁ b₂P b₂L e₂ r_in * t ^ 2 / Real.sqrt κ := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hmain⟩ :=
    abs_meanSecondDiff3_le_of_localStepData (ι := ℕ) (ι' := ℕ) su2L su2_sharpChartConvexity
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc S hS
    hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8
    hcR hc1 hc2 hc3 κ hκ
  -- the dial
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hκ₀4 : 4 ≤ κ₀ := by
    have h1 : a_ker * κ₀ ≤ 1 * κ₀ := mul_le_mul_of_nonneg_right ha1 hκ₀0.le
    linarith only [h1, h4]
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀0 hκ
  have hσ2 : κ = Real.sqrt κ ^ 2 := (Real.sq_sqrt hκ0.le).symm
  have hσ1 : 1 ≤ Real.sqrt κ := by
    rw [Real.one_le_sqrt]
    linarith only [hκ₀4, hκ]
  have hσ0 : 0 < Real.sqrt κ := lt_of_lt_of_le one_pos hσ1
  have hσne : Real.sqrt κ ≠ 0 := hσ0.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hRne : R ≠ 0 := hR.ne'
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
  have hs₀s : Real.sqrt κ₀ ≤ Real.sqrt κ := Real.sqrt_le_sqrt hκ
  have hr : 0 < R / Real.sqrt κ := div_pos hR hσ0
  have hrr : R / Real.sqrt κ ≤ R / Real.sqrt κ₀ := div_le_div_of_nonneg_left hR.le hs₀ hs₀s
  have hRr8 : 8 ≤ c * Real.sqrt κ := by
    have h := mul_le_mul_of_nonneg_left hs₀s hc.le
    linarith only [h, hc8]
  have hRr2 : 2 ≤ c * Real.sqrt κ := by linarith only [hRr8]
  have hboxe : c * Real.sqrt κ *
      (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ))) =
        20 * (c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R)) := by
    field_simp
  have hboxR : c * Real.sqrt κ *
      (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ))) ≤
        radBallDbl su2d / 2 := by
    rw [hboxe, radBallDbl_su2]
    linarith only [hcR]
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have haκ₀ : a_ker * κ₀ ≤ a_ker * κ := mul_le_mul_of_nonneg_left hκ ha0.le
  have haκ : 1 ≤ a_ker * κ := by linarith only [haκ₀, h4]
  have h4κ : 4 ≤ a_ker * κ := by linarith only [haκ₀, h4]
  have hra4 : ra ≤ 1 / 4 := by
    have h18 : a_ker / 10 ^ 18 ≤ 1 / 4 :=
      (div_le_div_of_nonneg_right ha1 (by positivity)).trans (by norm_num)
    have hm0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) := by
      positivity
    linarith only [h18, hm0, hc2, hrp]
  -- the constants of the group
  have hT : 0 ≤ traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖) :=
    mul_nonneg (traceNorm_nonneg _) (by positivity)
  have hPd := plaqDblBound_nonneg su2L
  have hM := radDblBound_nonneg su2d
  have hMl := logRadDblBound_nonneg su2d
  have hr₀ : 0 < radBallDbl su2d := by
    rw [radBallDbl_su2]
    norm_num
  have hLb := linkActBound_nonneg su2L a_ker
  have hpd := pathDblBound_nonneg su2L
  have hJ : 0 ≤ jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L) :=
    jacFormConst_nonneg _ _
  have hnP : (0 : ℝ) ≤ 96 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hnL : (0 : ℝ) ≤ 4 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hS1 : 1 ≤ shellConst 4 ϑ := one_le_shellConst 4 hϑ0.le hϑ1
  have hSc : 0 ≤ shellConst 4 ϑ := zero_le_one.trans hS1
  -- the bounds of the potential side of a step
  obtain ⟨-, -, -, u1, u2, b1, b2, v1, v2, -, -⟩ :=
    step_constants_in_the_dial (μ := 1) hσ2 hσ2 hT hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd
      hJ hm ha0 le_rfl (show (1 : ℝ) ≤ 2 by norm_num) hc hR hσ1 le_rfl
      (by linarith only [hσ0]) hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂ hnP hnL hSc
  obtain ⟨-, hU, hU₂, hB, -, -⟩ :=
    su2RayDial_signs r_in ha0 hc hR hϑ0.le hϑ1 hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂
  -- the modulus, the cross constant and the rate of the fading
  have hkR := killingRatio_pos su2L
  have hk := su2ModulusRate_pos ha0
  have hl := su2CrossRate_pos ha0
  have hκs_eq : kappaSharpChart su2L a_ker κ =
      su2ModulusRate a_ker * κ + killingRatio su2L / 48 := by
    unfold kappaSharpChart su2ModulusRate
    ring
  have hκs0 : 0 < kappaSharpChart su2L a_ker κ := by
    rw [hκs_eq]
    positivity
  have hκs : su2ModulusRate a_ker * Real.sqrt κ ^ 2 ≤ kappaSharpChart su2L a_ker κ := by
    rw [← hσ2, hκs_eq]
    linarith only [hkR]
  have hℓ_eq : annulusCleanCrossConst su2L (a_ker * κ) κ = su2CrossRate a_ker * κ := by
    unfold annulusCleanCrossConst su2CrossRate
    ring
  have hℓ0 : 0 ≤ annulusCleanCrossConst su2L (a_ker * κ) κ := by
    rw [hℓ_eq]
    positivity
  have hℓ : annulusCleanCrossConst su2L (a_ker * κ) κ / kappaSharpChart su2L a_ker κ ≤
      su2CrossRate a_ker / su2ModulusRate a_ker := by
    rw [div_le_div_iff₀ hκs0 hk, hℓ_eq, hκs_eq]
    have h : 0 ≤ su2CrossRate a_ker * (killingRatio su2L / 48) := by positivity
    linarith only [h]
  have hθ0 : 0 < su2FadingRate a_ker := sqrt_ratio_pos (div_pos hl hk)
  have hθ1 : su2FadingRate a_ker < 1 := sqrt_ratio_lt_one _
  have hθθ : Real.sqrt (annulusCleanCrossConst su2L (a_ker * κ) κ ^ 2 /
      (annulusCleanCrossConst su2L (a_ker * κ) κ ^ 2 +
        kappaSharpChart su2L a_ker κ ^ 2)) ≤ su2FadingRate a_ker :=
    sqrt_ratio_le hℓ0 hκs0 ((div_le_iff₀ hκs0).mp hℓ)
  -- the constants of the plaquette functions
  have hcR0 : 0 < c * R := mul_pos hc hR
  have hG0 : 0 ≤ plaqDblBound su2L / (2 * (c * R)) :=
    div_nonneg hPd (by linarith only [hcR0])
  have hGpos : 0 < plaqDblBound su2L / (2 * (c * R)) + 1 := by linarith only [hG0]
  have hD0 : 0 ≤ 4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
      shellConst 4 ϑ :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPd) hbP.le)
      hcR0.le) hnP) hSc
  have hDpos : 0 < 4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
      shellConst 4 ϑ + 1 := by linarith only [hD0]
  have hLg : plaqDblBound su2L / (c * Real.sqrt κ) / (2 * (R / Real.sqrt κ)) ≤
      plaqDblBound su2L / (2 * (c * R)) + 1 := by
    have e : plaqDblBound su2L / (c * Real.sqrt κ) / (2 * (R / Real.sqrt κ)) =
        plaqDblBound su2L / (2 * (c * R)) := by
      field_simp
    rw [e]
    linarith only [hG0]
  have hLδ : 4 * plaqDblBound su2L * bP / (c * Real.sqrt κ * (R / Real.sqrt κ)) *
      (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ ≤
      4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ + 1 := by
    have e : c * Real.sqrt κ * (R / Real.sqrt κ) = c * R := by
      field_simp
    rw [e]
    linarith only [hD0]
  have hm₂ : (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) /
        (c * Real.sqrt κ) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ ≤
      (Real.sqrt κ)⁻¹ * ((16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) /
        c * (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ) :=
    le_of_eq (by ring)
  -- the constant of the step
  have hLS := localStepConst_dial_le (θ := su2FadingRate a_ker) (ϑ := ϑ)
    (G := plaqDblBound su2L / (2 * (c * R)) + 1)
    (D := 4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
      shellConst 4 ϑ + 1)
    (Mc := (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / c *
      (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ)
    (N := 96 * (2 * (r_in : ℝ) + 3) ^ 4) (N' := 100 * (2 * (r_in : ℝ) + 3) ^ 4) (μ := 2)
    2 4 4 hk hκs hℓ0 hℓ hθ0 hθ1 hϑ0.le hϑ1 hGpos.le hU.le hU₂.le hB.le hDpos.le hnP
    (by positivity) hσ0 le_rfl (by norm_num)
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hLS
  -- the local data at the index sets mapped into the natural numbers
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Plaquette4D Nf)
  obtain ⟨e', he'⟩ := Countable.exists_injective_nat (Plaquette4D Nf ⊕ Link4D Nc)
  have key := hmain (r_plaq := rp) (r_align := ra) (w := 2) (P := 4) (P' := 4)
    (a_ker := a_ker) (β := κ) (r_sf := R / Real.sqrt κ) (θ := su2FadingRate a_ker) (ϑ := ϑ)
    (Lg := plaqDblBound su2L / (2 * (c * R)) + 1)
    (Lu := Real.sqrt κ * su2RayDialU a_ker c R bP bL e₁)
    (Lu₂ := Real.sqrt κ * su2RayDialU2 a_ker c R bP bL b₂P b₂L e₁ e₂)
    (bu := su2RayDialB a_ker c bP bL e₁)
    (Lδ := 4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
      shellConst 4 ϑ + 1)
    (a := (S.card : ℝ) * (2 * (su2d : ℝ)))
    (a₁ := (4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ + 1) *
      (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        (R / Real.sqrt κ)))
    (m₂ := (Real.sqrt κ)⁻¹ * ((16 * plaqDblBound su2L * b₂P +
      512 * plaqDblBound su2L * bP ^ 2) / c * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ))
    (N := 96 * (2 * (r_in : ℝ) + 3) ^ 4) (N' := 100 * (2 * (r_in : ℝ) + 3) ^ 4) (t := t)
    hNf z₀ r_in M H Bg W_out Vc
    (fun s' ↦ setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S
      (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s'))
    (S.map ⟨e, he⟩) ((potIndex hNf z₀ r_in M H).map ⟨e', he'⟩)
    ht
    (fun s' hs' ↦ frameCurve_cleanSharpExterior su2L hNf z₀ r_in M H Bg W_out Vc hF ha0 ha1
      h4κ hr hrr hrp hra hc1 hc2 hc3 hs')
    hθ0 hθ1 hθθ hϑ0 hϑ1 hGpos (mul_pos hσ0 hU) (mul_pos hσ0 hU₂) hB hDpos hnP
    (by positivity)
    (fun s' ↦ continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
      (Bg s') W_out (Vc s') κ)
    (fun s' ↦ continuous_setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in M H) S _)
    (fun s' _ x _ ↦ abs_setPlaqCentred_le su2L hNf (puncturedAnnulus4D z₀ r_in M H) S _ x)
    (fun s' τ hτ _ hsτ ↦ localStepData_map su2L hNf z₀ r_in M H ⟨e, he⟩ ⟨e', he'⟩
      (su2_localStepData_setPlaqValue_of_frameCurve hNf z₀ r_in M H Bg W_out Vc hF hS hκ0 haκ
        hr hRr2 hboxR hra hra4 hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ hsm1 hsm2 hsm3 hsm4 hτ hsτ u1 u2
        b1 b2 v1 v2 hLg hDpos.le hLδ hm₂))
  refine key.trans ((mul_le_mul_of_nonneg_right hLS (sq_nonneg t)).trans (le_of_eq ?_))
  unfold su2PlaqMeanConst
  ring

set_option maxHeartbeats 1600000 in
-- The statement of the box means above, the convexity statement of root 2132 and the point of
-- minimum of root 2231 are unified at the three frames; the elaboration exceeds the default
-- limit.
/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF THE CONDITIONAL MEANS OF A PLAQUETTE SUM OF
    SU(2), ON THE FIBRE INTEGRAL OF THE LATTICE.** There is one `r_0 > 0`, below the radius of
    the Haar chart and at most `1 / 4032`, such that for every pair of lattices, every
    punctured ring group with the outer radius `n + 1`, every curve of exact frames with moves
    of the first order under the hypotheses of the stiffness of the fibre integral of root
    2236 (the chart box of a radius `rb ≥ R / sqrt κ₀` with a clean exterior, the tail number
    `δ` of the two boxes, the weight of the complement of the chart event of the radius `rb`
    at most `ε` at the three frames at every dial) and every set `S` of plaquettes of the
    ring: at every dial `κ ≥ κ₀` the second difference over the coarse fields `Vc (-t)`,
    `Vc 0`, `Vc t` of the conditional means of the plaquette sum of `S`, at the coupling `κ`
    and the sharpness `a_ker κ`, is the second difference of the plaquette sums of `S` at the
    three frames up to `su2PlaqMeanConst t ^ 2 / sqrt κ + 16 card S d (δ + ε)`. -/
theorem su2_abs_fibreMeanSecondDiff_setPlaqSum_le :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group) (S : Finset (Plaquette4D Nf)),
        S ⊆ ringPlaquettes hNf z₀ r_in (n + 1) →
        FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L
          e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 0 < R →
        0 ≤ t → 0 ≤ rp → 0 ≤ ra → 0 < ϑ → ϑ < 1 →
        0 < bP → 0 < bL → 0 < b₂P → 0 < b₂L → 0 ≤ e₁ → 0 ≤ e₂ →
        16 * (t * bP) ≤ 1 → 8 * (t ^ 2 * b₂P) ≤ 1 →
        8 * (t * bL) ≤ radBallDbl su2d → 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d →
        0 < c → 8 ≤ c * Real.sqrt κ₀ →
        c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 →
        R / Real.sqrt κ₀ ≤ rb →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤
          cleanCollarPathRadius su2L →
        (2 : ℝ) ^ (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) *
            Real.exp (su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) -
              su2ModulusRate a_ker * R ^ 2 / 4) ≤ δ →
        (∀ κ : ℝ, κ₀ ≤ κ → ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s)
            rb (Vc s) W_out ≤ ε) →
        ∀ κ : ℝ, κ₀ ≤ κ →
          |regMeanSecondDiff SU2Group hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                (su2L).carrier.wilsonPlaq (a_ker * κ) κ
                (setPlaqSum (su2L).carrier.wilsonPlaq S)
                (setPlaqSum (su2L).carrier.wilsonPlaq S)
                (setPlaqSum (su2L).carrier.wilsonPlaq S) (Vc (-t)) (Vc 0) (Vc t) W_out -
              (framePlaqSum su2L S
                  (frameField su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) Bg W_out t) +
                framePlaqSum su2L S
                  (frameField su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) Bg W_out (-t)) -
                2 * framePlaqSum su2L S
                  (frameField su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) Bg W_out 0))| ≤
            su2PlaqMeanConst a_ker c R ϑ bP bL e₁ b₂P b₂L e₂ r_in * t ^ 2 / Real.sqrt κ +
              16 * ((S.card : ℝ) * (su2d : ℝ)) * (δ + ε) := by
  obtain ⟨r1, hr1, hr1lt, -, hbox⟩ := su2_abs_meanSecondDiff3_setPlaqSum_le
  obtain ⟨r2, hr2, -, -, hconv⟩ := su2_sharpChartConvexity
  obtain ⟨r3, hr3, hr3le, hminA⟩ := su2_frame_approx_min
  refine ⟨min r1 (min r2 r3), lt_min hr1 (lt_min hr2 hr3), (min_le_left _ _).trans_lt hr1lt,
    ((min_le_right _ _).trans (min_le_right _ _)).trans hr3le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc
    S hS hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc
    hc8 hcR hRrb hc1 hc2 hc3 hδ hεs κ hκ
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have hrb : 0 < rb := lt_of_lt_of_le (div_pos hR hs₀) hRrb
  have hra4 : ra ≤ 1 / 4 := by
    have h18 : a_ker / 10 ^ 18 ≤ 1 / 4 :=
      (div_le_div_of_nonneg_right ha1 (by positivity)).trans (by norm_num)
    have hm0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb := by positivity
    linarith only [h18, hm0, hc2, hrp]
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀0 hκ
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hρ : 0 < R / Real.sqrt κ := div_pos hR hsκ
  have hρr : R / Real.sqrt κ ≤ rb :=
    (div_le_div_of_nonneg_left hR.le hs₀ (Real.sqrt_le_sqrt hκ)).trans hRrb
  have h4κ : 4 ≤ a_ker * κ := by
    have h := mul_le_mul_of_nonneg_left hκ ha0.le
    linarith only [h, h4]
  have hδκ : (2 : ℝ) ^ (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) *
      Real.exp (su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) -
        kappaSharpChart su2L a_ker κ * (R / Real.sqrt κ) ^ 2 / 4) ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hδ
    have hkR := killingRatio_pos su2L
    have e : (R / Real.sqrt κ) ^ 2 = R ^ 2 / κ := by rw [div_pow, Real.sq_sqrt hκ0.le]
    have hk : su2ModulusRate a_ker * κ ≤ kappaSharpChart su2L a_ker κ := by
      unfold kappaSharpChart su2ModulusRate
      linarith only [hkR]
    have h1 : su2ModulusRate a_ker * R ^ 2 ≤ kappaSharpChart su2L a_ker κ * (R ^ 2 / κ) := by
      have h := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ R ^ 2 / κ)
      have e2 : su2ModulusRate a_ker * κ * (R ^ 2 / κ) = su2ModulusRate a_ker * R ^ 2 := by
        field_simp
      rw [e2] at h
      exact h
    rw [e]
    linarith only [h1]
  have l1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤ r1 :=
    ((mul_le_mul_of_nonneg_left hRrb hm).trans hc1).trans (min_le_left _ _)
  have l2 : 2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) + rp + ra ≤
      a_ker / 10 ^ 18 := by
    have h := mul_le_mul_of_nonneg_left hRrb
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (blockFibreLieDim su2L : ℝ))
    linarith only [h, hc2]
  have l3 : 2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤
      cleanCollarPathRadius su2L := by
    have h := mul_le_mul_of_nonneg_left hRrb
      (by positivity : (0 : ℝ) ≤ 15 * Real.sqrt (blockFibreLieDim su2L : ℝ))
    linarith only [h, hc3]
  have habs3 : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → |s| ≤ t := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [abs_neg, abs_of_nonneg ht]
    · rw [abs_zero]
      exact ht
    · rw [abs_of_nonneg ht]
  have hrlt : Real.sqrt (blockFibreLieDim su2L : ℝ) * rb <
      haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) :=
    lt_of_le_of_lt (hc1.trans (min_le_left _ _)) hr1lt
  have hframe : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
      |regTreeGaugeCondExpect SU2Group hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
            (su2L).carrier.wilsonPlaq (a_ker * κ) κ (setPlaqSum (su2L).carrier.wilsonPlaq S)
            (Vc s) W_out -
          framePlaqSum su2L S
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) Bg W_out s) -
          boxProbExpect (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H))
            (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
            (regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
              (a_ker * κ) κ (Bg s) W_out (Vc s))
            (setPlaqCentred su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) S
              (frameField su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) Bg W_out s))| ≤
        2 * ((S.card : ℝ) * (2 * (su2d : ℝ))) * (δ + ε) := by
    intro s hs3
    have hs := habs3 s hs3
    have hfr := hconv hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (Bg s) W_out (Vc s) ha0 ha1
      h4κ hrb.le hrp hra (hc1.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hF.collar s hs) (hF.aligned s hs) hc2
    have hmn := hminA hNf z₀ r_in n H Bg W_out Vc hF ha0 ha1 (by linarith only [h4κ]) hκ0.le
      hrb hrp hra hra4 (hc1.trans ((min_le_right _ _).trans (min_le_right _ _))) hc2 hc3 hs
    have h1 := abs_regCondMean_setPlaqSum_sub_boxMean_le su2L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s) W_out (Vc s) S hρ hρr hrlt
      hfr.1.le hfr.2.1 hfr.2.2 hmn hδκ
    have hoff := hεs κ hκ s hs3
    have hBG0 : (0 : ℝ) ≤ 2 * ((S.card : ℝ) * (2 * (su2d : ℝ))) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hoff]) hBG0)
  have hIII := hbox hNf z₀ r_in (n + 1) H Bg W_out Vc S hS hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1
    hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR l1 l2 l3 κ hκ
  have hp := abs_le.mp (hframe t (Or.inr (Or.inr rfl)))
  have hm' := abs_le.mp (hframe (-t) (Or.inl rfl))
  have h0 := abs_le.mp (hframe 0 (Or.inr (Or.inl rfl)))
  have hB := abs_le.mp hIII
  unfold meanSecondDiff3 at hB
  unfold regMeanSecondDiff
  rw [abs_le]
  constructor
  · linarith only [hp.1, hp.2, hm'.1, hm'.2, h0.1, h0.2, hB.1, hB.2]
  · linarith only [hp.1, hp.2, hm'.1, hm'.2, h0.1, h0.2, hB.1, hB.2]

end Main

end

end Aperanton.FibreMeansOfPlaquetteSumsOfSU2OverThreeFramesAgainstTheFramesInTheDial4D
