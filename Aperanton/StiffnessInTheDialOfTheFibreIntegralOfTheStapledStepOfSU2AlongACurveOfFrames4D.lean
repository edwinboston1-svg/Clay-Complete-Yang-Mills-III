/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
import Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D

/-!
# The stiffness in the dial of the fibre integral of the stapled step of SU(2)

Namespace
`Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The partition integral `regTreeGaugePartition` of the stapled step on a region at a coarse
field and an exterior (root 898's object: the Haar integral over the links of the region of the
stapled kernel times Wilson's weight), the weight `regChartBoxWeight` of the chart event and
the weight `regOffChartRatio` of its complement under the lattice's conditional law (roots 901,
911), and the stiffness of the whole chart boxes of SU(2) in the dial (root 2231).

## What it proves

1. `neg_log_regTreeGaugePartition_eq` (every compact connected simple group, every region):
   where the weight of the complement of the chart event is below one, minus the logarithm of
   the partition integral of the region is the free energy of the chart box, plus the logarithm
   of one minus that weight, minus the number of the links of the region times the logarithm
   of the chart constant.
2. `su2FibreFreeEnergy`, `su2FibreStiffness`: minus the logarithm of the partition integral
   at the dial `κ` (coupling `κ`, sharpness `a_ker κ`), and its second difference over the
   coarse fields `Vc (-t)`, `Vc 0`, `Vc t`. They hold no frame and no chart.
3. `su2_fibreStiffness_in_the_dial`: THE STIFFNESS OF THE LATTICE'S OWN FIBRE INTEGRAL. Under
   the hypotheses of the stiffness of the whole chart boxes, and if at every dial `κ ≥ κ₀` the
   weight of the complement of the chart event of the radius `rb` at the three frames is at
   most `ε < 1`: there is a number `Gl` such that at every dial `κ ≥ κ₀`
   `su2FibreStiffness κ` is `κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl` up to
   `2 su2RayLawConst / sqrt κ + 2 (-log (1 - δ)) + 2 (-log (1 - ε))`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626): the law in the dial as a
statement on the lattice's fibre integral of the stapled step. The weight of the complement of
the chart event is the one hypothesis it takes from the theory of the pockets.

## Domain of the theorems

Statement 1: every compact connected simple group, every region, every sharpness and
coupling. The others: SU(2), every pair of lattices with `Nf = 2 Nc`, every punctured ring
group of an outer index `n + 1`, every curve of exact frames with moves of the first order.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D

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

/-! ## Section 1. The partition integral of a region and the free energy of its chart box -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE PARTITION INTEGRAL OF A REGION AND THE FREE ENERGY OF ITS CHART BOX.** Where the
    weight of the complement of the chart event of a radius `r` is below one: minus the
    logarithm of the partition integral of the stapled step on the region is the free energy
    of the chart box, plus the logarithm of one minus that weight, minus the number of the
    links of the region times the logarithm of the chart constant. -/
theorem neg_log_regTreeGaugePartition_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (hcont : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V))
    (hoff : regOffChartRatio L hNf Λ a β W_bg r V W_out < 1) :
    -Real.log (regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β V W_out) =
      boxFreeEnergy (regBlockFibreDim L hNf Λ) (-r) r
          (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V) +
        Real.log (1 - regOffChartRatio L hNf Λ a β W_bg r V W_out) -
        (Fintype.card (NonTreeIn4D Nc Nf hNf Λ) : ℝ) *
          Real.log (haarChartConst (carrierRange L) (isClosed_carrierRange L)) := by
  have hsum := regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ a β W_bg hr_pos hr_lt V
    W_out
  have hw := regChartBoxWeight_eq L hNf Λ a β W_bg hr_pos hr_lt W_out V
  have hc := haarChartConst_pos (H := carrierRange L) (hClosed := isClosed_carrierRange L)
  have hlt : -r < r := by linarith only [hr_pos]
  have hZb : 0 < boxIterIntegral (regBlockFibreDim L hNf Λ) (-r) r
      (fun x ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x)) :=
    boxPartition_pos hlt hcont
  have hwpos : 0 < regChartBoxWeight L hNf Λ a β W_bg r V W_out := by
    linarith only [hsum.2.2, hoff]
  have hnum : 0 < haarChartConst (carrierRange L) (isClosed_carrierRange L) ^
        Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
      boxIterIntegral (regBlockFibreDim L hNf Λ) (-r) r
        (fun x ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg W_out V x)) :=
    mul_pos (pow_pos hc _) hZb
  have hZl : 0 < regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β V W_out := by
    have h := hwpos
    rw [hw] at h
    rcases div_pos_iff.mp h with h' | h'
    · exact h'.2
    · exact absurd h'.1 (not_lt.mpr hnum.le)
  have e1 : (1 : ℝ) - regOffChartRatio L hNf Λ a β W_bg r V W_out =
      regChartBoxWeight L hNf Λ a β W_bg r V W_out := by
    linarith only [hsum.2.2]
  unfold boxFreeEnergy
  rw [e1, hw, Real.log_div hnum.ne' hZl.ne', Real.log_mul (pow_pos hc _).ne' hZb.ne',
    Real.log_pow]
  ring

end General

/-! ## Section 2. SU(2): the stiffness of the fibre integral in the dial -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

/-- Minus the logarithm of the partition integral of the stapled step of SU(2) on a region at
    the dial `κ` (coupling `κ`, sharpness `a_ker κ`), a coarse field and an exterior. -/
def su2FibreFreeEnergy {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker κ : ℝ)
    (V : Link4D Nc → SU2Group) (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) : ℝ :=
  -Real.log (regTreeGaugePartition SU2Group hNf Λ
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (a_ker * κ) κ V
    W_out)

/-- The second difference of `su2FibreFreeEnergy` over the coarse fields at `-t`, `0`, `t`
    of a curve: the stiffness of the fibre integral. It holds no frame and no chart. -/
def su2FibreStiffness {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker κ t : ℝ)
    (Vc : ℝ → Link4D Nc → SU2Group) (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) : ℝ :=
  su2FibreFreeEnergy hNf Λ a_ker κ (Vc t) W_out +
    su2FibreFreeEnergy hNf Λ a_ker κ (Vc (-t)) W_out -
    2 * su2FibreFreeEnergy hNf Λ a_ker κ (Vc 0) W_out

set_option maxHeartbeats 800000 in
-- The statement of the stiffness of the whole chart boxes is unified with the hypotheses of
-- this statement; the elaboration exceeds the default limit.
/-- **THE STIFFNESS IN THE DIAL OF THE FIBRE INTEGRAL OF THE STAPLED STEP OF SU(2).** Under the
    hypotheses of the stiffness of the whole chart boxes of the radius `rb`, and if at every
    dial `κ ≥ κ₀` the weight `regOffChartRatio` of the complement of the chart event of the
    radius `rb` at the three frames `-t`, `0`, `t` is at most `ε < 1`: there is a number `Gl`
    such that at every dial `κ ≥ κ₀` the second difference `su2FibreStiffness` of minus the
    logarithms of the partition integrals at the coarse fields `Vc (-t)`, `Vc 0`, `Vc t` is
    `κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl` up to
    `2 su2RayLawConst / sqrt κ + 2 (-log (1 - δ)) + 2 (-log (1 - ε))`. -/
theorem su2_fibreStiffness_in_the_dial :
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
        ∃ Gl : ℝ, ∀ κ : ℝ, κ₀ ≤ κ →
          |su2FibreStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ t Vc W_out -
              (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg
                  W_out Vc t -
                su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ Bg W_out
                  t + Gl)| ≤
            2 * su2RayLawConst a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ +
              2 * (-Real.log (1 - δ)) + 2 * (-Real.log (1 - ε)) := by
  obtain ⟨r_0, hr0, hr0lt, hr0le, hC⟩ := su2_wholeBoxStiffness_in_the_dial
  refine ⟨r_0, hr0, hr0lt, hr0le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out
    Vc hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc
    hc8 hcR hRrb hc1 hc2 hc3 hδ hδ1 hoff hε1 hεs
  obtain ⟨Gl, hGl⟩ := hC hNf z₀ r_in n H Bg W_out Vc hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP
    hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR hRrb hc1 hc2 hc3 hδ hδ1 hoff
  refine ⟨Gl, fun κ hκ ↦ ?_⟩
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hrb : 0 < rb := lt_of_lt_of_le (div_pos hR (Real.sqrt_pos.mpr hκ₀0)) hRrb
  have hrlt : Real.sqrt (blockFibreLieDim su2L : ℝ) * rb <
      haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) :=
    lt_of_le_of_lt hc1 hr0lt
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
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s) hrb hrlt W_out (Vc s)
      (continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
        (Bg s) W_out (Vc s) κ)
      (lt_of_le_of_lt (hεs κ hκ s hs) hε1)
  have hlog : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
      Real.log (1 - ε) ≤
          Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
            (a_ker * κ) κ (Bg s) rb (Vc s) W_out) ∧
        Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * κ) κ (Bg s) rb (Vc s) W_out) ≤ 0 := by
    intro s hs
    have ho0 := (regChartBoxWeight_add_regOffChartRatio_eq_one su2L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s) hrb hrlt (Vc s) W_out).2.1
    have ho1 := hεs κ hκ s hs
    constructor
    · exact Real.log_le_log (by linarith only [hε1]) (by linarith only [ho1])
    · exact Real.log_nonpos (by linarith only [ho1, hε1]) (by linarith only [ho0])
  have hS := abs_le.mp (hGl κ hκ)
  have hm := hlog (-t) (Or.inl rfl)
  have h0 := hlog 0 (Or.inr (Or.inl rfl))
  have hp := hlog t (Or.inr (Or.inr rfl))
  unfold freeSecondDiffFam at hS
  unfold su2FibreStiffness
  rw [hfib t (Or.inr (Or.inr rfl)), hfib (-t) (Or.inl rfl), hfib 0 (Or.inr (Or.inl rfl)),
    abs_le]
  constructor
  · linarith only [hS.1, hm.1, hm.2, h0.1, h0.2, hp.1, hp.2]
  · linarith only [hS.2, hm.1, hm.2, h0.1, h0.2, hp.1, hp.2]

end SU2

end

end Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
