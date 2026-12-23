/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D

/-!
# The slope in the dial of the stiffness of the fibre integral of the stapled step of SU(2)

Namespace
`Aperanton.SlopeInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The stiffness `su2FibreStiffness` of the fibre integral of the stapled step (root 2236), the
stiffness `su2BoxStiffness` of the chart boxes of the radius `R / sqrt κ` and its slope between
two dials (root 2228), the join of the two boxes (root 2231).

## What it proves

1. `su2_abs_fibreStiffness_sub_boxStiffness_le`: at every dial `κ ≥ κ₀`, under the hypotheses
   of root 2236, the stiffness of the fibre integral and the stiffness of the chart boxes of
   the radius `R / sqrt κ` differ by at most `2 (-log (1 - δ)) + 2 (-log (1 - ε))`.
2. `su2_fibreStiffness_slope_in_the_dial`: THE SLOPE BETWEEN TWO DIALS. For `κ₀ ≤ κ ≤ κ₁`:
   `su2FibreStiffness - (κ su2ClassicalStiffness - su2PeakSecondDiff κ)` moves between the
   two dials by at most
   `su2RayLawConst (κ₁ - κ) / (κ sqrt κ) + 4 (-log (1 - δ)) + 4 (-log (1 - ε))`.

## The field it works towards

The integrated form of the law on means: the difference quotient in the dial of the stiffness
of the lattice's fibre integral is the classical stiffness up to the order `κ ^ (-3/2)` and
the two tails over the step of the dial. The share of a rung (root 2057) and the moment clause
of `CoverSpanningCutSetLayer2AHyp` (root 626) read it.

## Domain of the theorems

SU(2), every pair of lattices with `Nf = 2 Nc`, every punctured ring group of an outer index
`n + 1`, every curve of exact frames with moves of the first order.
-/

set_option autoImplicit false

namespace Aperanton.SlopeInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D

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

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

set_option maxHeartbeats 800000 in
-- The join of the two boxes and the identity of the partition integral are unified at the
-- three frames; the elaboration exceeds the default limit.
/-- **THE STIFFNESS OF THE FIBRE INTEGRAL AND THE STIFFNESS OF THE CHART BOXES OF THE RADIUS
    `R / sqrt κ` AT ONE DIAL.** With the clean exterior on the chart box of a radius
    `rb ≥ R / sqrt κ₀`, `2 ^ D exp (su2FrameEta - su2ModulusRate R ^ 2 / 4) ≤ δ < 1` and the
    weight of the complement of the chart event at the three frames at most `ε < 1` at the
    dial `κ ≥ κ₀`: the two stiffnesses differ by at most
    `2 (-log (1 - δ)) + 2 (-log (1 - ε))`. -/
theorem su2_abs_fibreStiffness_sub_boxStiffness_le :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ R rb δ ε t rp ra bP bL e₁ b₂P b₂L e₂ ϑ κ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L
          e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 0 < R → 0 ≤ t → 0 ≤ rp → 0 ≤ ra →
        R / Real.sqrt κ₀ ≤ rb →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤ r_0 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb <
          haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤
          cleanCollarPathRadius su2L →
        (2 : ℝ) ^ (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) *
            Real.exp (su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) -
              su2ModulusRate a_ker * R ^ 2 / 4) ≤ δ →
        δ < 1 → ε < 1 →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s)
            rb (Vc s) W_out ≤ ε) →
        κ₀ ≤ κ →
        |su2FibreStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ t Vc W_out -
            su2BoxStiffness hNf z₀ r_in (n + 1) H a_ker R t Bg W_out Vc κ| ≤
          2 * (-Real.log (1 - δ)) + 2 * (-Real.log (1 - ε)) := by
  obtain ⟨r2, hr2, hr2le, hjoin⟩ := su2_wholeBox_join
  refine ⟨r2, hr2, hr2le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ R rb δ ε t rp ra bP bL e₁ b₂P b₂L e₂ ϑ κ Bg W_out
    Vc hF ha0 ha1 h4 hR ht hrp hra hRrb hc1 hlt hc2 hc3 hδ hδ1 hε1 hεs hκ
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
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
  have hJ := abs_le.mp (hjoin hNf z₀ r_in n H Bg W_out Vc hF ha0 ha1 h4κ ht hρ hρr hrp hra
    hra4 hc1 hc2 hc3 hδκ hδ1)
  have hfib : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
      su2FibreFreeEnergy hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ (Vc s) W_out =
        boxFreeEnergy (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H))
            (-rb) rb
            (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg s)
              W_out (Vc s) κ) +
          Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
            (a_ker * κ) κ (Bg s) rb (Vc s) W_out) -
          (Fintype.card (NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) : ℝ) *
            Real.log (haarChartConst (carrierRange su2L) (isClosed_carrierRange su2L)) :=
    fun s hs ↦ neg_log_regTreeGaugePartition_eq su2L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s) hrb hlt W_out (Vc s)
      (continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
        (Bg s) W_out (Vc s) κ)
      (lt_of_le_of_lt (hεs s hs) hε1)
  have hlog : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
      Real.log (1 - ε) ≤
          Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
            (a_ker * κ) κ (Bg s) rb (Vc s) W_out) ∧
        Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * κ) κ (Bg s) rb (Vc s) W_out) ≤ 0 := by
    intro s hs
    have ho0 := (regChartBoxWeight_add_regOffChartRatio_eq_one su2L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s) hrb hlt (Vc s) W_out).2.1
    have ho1 := hεs s hs
    constructor
    · exact Real.log_le_log (by linarith only [hε1]) (by linarith only [ho1])
    · exact Real.log_nonpos (by linarith only [ho1, hε1]) (by linarith only [ho0])
  have hm := hlog (-t) (Or.inl rfl)
  have h0 := hlog 0 (Or.inr (Or.inl rfl))
  have hp := hlog t (Or.inr (Or.inr rfl))
  unfold freeSecondDiffFam at hJ
  unfold su2FibreStiffness su2BoxStiffness freeSecondDiffFam
  rw [hfib t (Or.inr (Or.inr rfl)), hfib (-t) (Or.inl rfl), hfib 0 (Or.inr (Or.inl rfl)),
    abs_le]
  constructor
  · linarith only [hJ.1, hJ.2, hm.1, hm.2, h0.1, h0.2, hp.1, hp.2]
  · linarith only [hJ.1, hJ.2, hm.1, hm.2, h0.1, h0.2, hp.1, hp.2]

set_option maxHeartbeats 800000 in
-- The slope of root 2228 and the statement above are unified with the hypotheses of this
-- statement; the elaboration exceeds the default limit.
/-- **THE SLOPE IN THE DIAL OF THE STIFFNESS OF THE FIBRE INTEGRAL OF THE STAPLED STEP OF
    SU(2).** Under the hypotheses of the stiffness of the fibre integral of root 2236: for
    `κ₀ ≤ κ ≤ κ₁` the difference
    `su2FibreStiffness - (κ su2ClassicalStiffness - su2PeakSecondDiff κ)` moves between the
    two dials by at most
    `su2RayLawConst (κ₁ - κ) / (κ sqrt κ) + 4 (-log (1 - δ)) + 4 (-log (1 - ε))`. -/
theorem su2_fibreStiffness_slope_in_the_dial :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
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
        δ < 1 →
        (∀ s : ℝ, ∀ ℓ ∈ (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))ᶜ,
          Vc s ℓ = Vc 0 ℓ) →
        ε < 1 →
        (∀ κ : ℝ, κ₀ ≤ κ → ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s)
            rb (Vc s) W_out ≤ ε) →
        ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ →
          |su2FibreStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ₁ t Vc W_out -
                (κ₁ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg
                    W_out Vc t -
                  su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ₁ Bg W_out
                    t) -
              (su2FibreStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ t Vc W_out -
                (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg
                    W_out Vc t -
                  su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ Bg W_out
                    t))| ≤
            su2RayLawConst a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in * (κ₁ - κ) /
                (κ * Real.sqrt κ) +
              4 * (-Real.log (1 - δ)) + 4 * (-Real.log (1 - ε)) := by
  obtain ⟨r1, hr1, hr1lt, -, hlaw⟩ := su2_boxStiffness_in_the_dial_ray
  obtain ⟨r2, hr2, hr2le, hdist⟩ := su2_abs_fibreStiffness_sub_boxStiffness_le
  refine ⟨min r1 r2, lt_min hr1 hr2, (min_le_left _ _).trans_lt hr1lt,
    (min_le_right _ _).trans hr2le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out
    Vc hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc
    hc8 hcR hRrb hc1 hc2 hc3 hδ hδ1 hoff hε1 hεs κ κ₁ hκ hκ₁
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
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
  obtain ⟨_, -, hslope⟩ := hlaw hNf z₀ r_in (n + 1) H Bg W_out Vc hF ha0 ha1 h4 hR ht hrp hra
    hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR l1 l2 l3 hoff
  have hrlt : Real.sqrt (blockFibreLieDim su2L : ℝ) * rb <
      haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) :=
    lt_of_le_of_lt (hc1.trans (min_le_left _ _)) hr1lt
  have hd := fun (k : ℝ) (hk : κ₀ ≤ k) ↦ abs_le.mp (hdist hNf z₀ r_in n H Bg W_out Vc hF ha0
    ha1 h4 hR ht hrp hra hRrb (hc1.trans (min_le_right _ _)) hrlt hc2 hc3 hδ hδ1 hε1
    (hεs k hk) hk)
  have h1 := hd κ hκ
  have h2 := hd κ₁ (hκ.trans hκ₁)
  have h3 := abs_le.mp (hslope κ κ₁ hκ hκ₁)
  rw [abs_le]
  constructor
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end SU2

end

end Aperanton.SlopeInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
