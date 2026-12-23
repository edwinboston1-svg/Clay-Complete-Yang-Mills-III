/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D
import Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D
/-!
# The classical stiffness of SU(2) along a curve of a region is at most the kernel's

Namespace
`Aperanton.ClassicalStiffnessOfSU2AlongACurveOfARegionIsAtMostTheStiffnessOfTheKernel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`su2ClassicalLevel`, `su2ClassicalStiffness`, `frameLevel` (root 2226); `frameClassical`,
`kernelStiffConst`, `frameCurve_of_regionCurve_kernel` (root 2264); `chartPathRadius`,
`blockFibreGroupField_zero`; `su2_sharpChartConvexity`, `su2_radiusNormaliserLaw`.

## What it proves

1. `su2ClassicalLevel_eq_frameClassical`: the classical level of a frame of SU(2) (the level
   of the frame plus `2 a_ker` times the radii of the paths) is `frameClassical`, the
   classical field of the coarse field at the background field of the frame.
   `su2ClassicalStiffness_eq_frameClassical`: the classical stiffness of a curve of frames is
   the second difference of `frameClassical` at the frames at `t`, `-t`, `0`.
2. `su2_frameCurve_of_regionCurve_kernel`: THE CLASSICAL STIFFNESS OF SU(2) ALONG A CURVE
   THAT MOVES THE LINKS OF A REGION IS AT MOST THE STIFFNESS OF THE KERNEL. There is
   `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that under the hypotheses of `frameCurve_of_regionCurve`
   at SU(2) there is a curve of backgrounds `Bg` with `FrameCurve` (the constants of
   root 2256) such that for every centre `s` and step `τ > 0` with `|s| + τ ≤ t`:
   `su2ClassicalLevel (Bg (s + τ)) (Vc (s + τ)) + su2ClassicalLevel (Bg (s - τ)) (Vc (s - τ))
   - 2 su2ClassicalLevel (Bg s) (Vc s) ≤ kernelStiffConst τ ^ 2 Σ_ℓ |X ℓ| ^ 2`, and for
   `t > 0`: `su2ClassicalStiffness Bg Vc t ≤ kernelStiffConst t ^ 2 Σ_ℓ |X ℓ| ^ 2`.

## The field it works towards

`su2ClassicalStiffness` is the classical term of the laws in the dial of SU(2) along a curve
of exact frames: the stiffness of the integrated chart boxes (root 2226), of the whole chart
boxes (root 2231), of the fibre integral of the stapled step (root 2236) and its slope
between two dials (root 2240) are `κ su2ClassicalStiffness` less the second difference of
the peaks up to their errors. With 2, along the curve of frames of every curve of coarse
fields that moves the links of a region, that term is at most
`κ kernelStiffConst t ^ 2 Σ_ℓ |X ℓ| ^ 2`: the stiffness of the integrated slice of SU(2) is
at most the kernel's in every direction of the coarse chart of a region, the upper half of
part (d1) of the rung, in the objects of the laws.

## The constant at the values its hypotheses force

`kernelStiffConst su2L a_ker = 8 sqrt 2 * 2 ^ 10 |a_ker|`, about `1.16 * 10 ^ 4 |a_ker|`; at
`a_ker = 1 / (4 * 10 ^ 17)` about `2.9 * 10 ^ -14`. No constant of the frames, no number of
shells, no side of the lattice and no coupling enters.

## Domain of the theorems

SU(2); 1: every region and every frame; 2: the hypotheses of `frameCurve_of_regionCurve`.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalStiffnessOfSU2AlongACurveOfARegionIsAtMostTheStiffnessOfTheKernel4D

open Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D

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
open Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
open Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D
open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D
open Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D
open Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

/-! ## Section 1. The classical level of a frame of SU(2) -/

/-- **The classical level of a frame of SU(2) is the classical field of the coarse field at the
    background field of the frame.** -/
theorem su2ClassicalLevel_eq_frameClassical {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (V : Link4D Nc → SU2Group) :
    su2ClassicalLevel hNf Λ a_ker W_bg W_out V =
      frameClassical su2L hNf Λ a_ker W_bg W_out V := by
  have e : ∀ (f k : Link4D Nc → ℝ) (S : Finset (Link4D Nc)) (w c : ℝ),
      w - ∑ ℓ ∈ S, f ℓ + c * ∑ ℓ ∈ S, k ℓ = w - ∑ ℓ ∈ S, (f ℓ - c * k ℓ) := by
    intro f k S w c
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  unfold su2ClassicalLevel frameLevel frameClassical classicalField chartPathRadius
  rw [blockFibreGroupField_zero su2L hNf]
  exact e _ _ _ _ _

/-- **The classical stiffness of a curve of frames of SU(2) is the second difference of the
    classical levels of its frames at `t`, `-t`, `0`.** -/
theorem su2ClassicalStiffness_eq_frameClassical {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker : ℝ) (Bg : ℝ → NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (Vc : ℝ → Link4D Nc → SU2Group) (t : ℝ) :
    su2ClassicalStiffness hNf Λ a_ker Bg W_out Vc t =
      frameClassical su2L hNf Λ a_ker (Bg t) W_out (Vc t) +
        frameClassical su2L hNf Λ a_ker (Bg (-t)) W_out (Vc (-t)) -
        2 * frameClassical su2L hNf Λ a_ker (Bg 0) W_out (Vc 0) := by
  unfold su2ClassicalStiffness
  simp only [su2ClassicalLevel_eq_frameClassical]

/-! ## Section 2. The classical stiffness of SU(2) along a curve that moves the links of a
region -/

set_option maxHeartbeats 800000 in
-- The statement of the general group is taken at SU(2) and unified with the hypotheses of
-- this statement; the elaboration exceeds the default limit.
/-- **THE CLASSICAL STIFFNESS OF SU(2) ALONG A CURVE THAT MOVES THE LINKS OF A REGION IS AT MOST
    THE STIFFNESS OF THE KERNEL.** There is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that under the
    hypotheses of `frameCurve_of_regionCurve` at SU(2) there is a curve of backgrounds `Bg`
    that is a `FrameCurve` with the constants of that statement, such that for every centre
    `s` and every step `τ > 0` with `|s| + τ ≤ t` the classical levels `su2ClassicalLevel` of
    the frames at `s + τ`, `s - τ`, `s` have a second difference at most
    `kernelStiffConst τ ^ 2` times the sum over the active coarse links of the squares of the
    speeds, and for `t > 0` the classical stiffness `su2ClassicalStiffness` of the curve is at
    most `kernelStiffConst t ^ 2` times that sum. -/
theorem su2_frameCurve_of_regionCurve_kernel :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t E Ew C₂ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (v : Link4D Nc → carrierRange su2L) (X : Link4D Nc → rangeTangent su2L)
        (Vc : ℝ → Link4D Nc → SU2Group) (ρ : ℕ),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → 0 ≤ E → (∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) → t * E ≤ 1 / 4 →
        r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        r_align + E * t ≤ r_al →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * (2 * r_s) ≤ radBall su2d / 24 →
        6 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * r_sf + r_plaq + r_al ≤ a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * r_sf ≤
          cleanCollarPathRadius su2L →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r')) +
            (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * r_s ≤ cleanCollarPathRadius su2L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField su2L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField su2L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto su2L (Vc 0 ℓ)).1.1) - 1) ≤ 2 * r_align) →
        IsRegionCurve su2L v X Vc →
        (∀ ℓ : Link4D Nc, ρ < linkShell z₀ r_in ℓ → frobNorm (X ℓ).1 = 0) →
        (∀ z : Fin (flatDim (puncturedShellDim4D su2L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain su2L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D su2L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain su2L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          regionSpeed su2L z₀ r_in n H X r ≤ Ew →
          2 * linkForceConst su2L a_ker * Ew * t /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹)) ≤ r' →
          0 ≤ C₂ →
          regionCurveSecondConst su2L a_ker E Ew
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹)) r ≤ C₂ →
          ∃ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group,
            FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t
              (r_plaq + 3 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r'))
              (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r')) r⁻¹
              (8 * linkForceConst su2L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹)))
              (2 * linkForceConst su2L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹)))
              (2 * E * r ^ ρ)
              (4 * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹)))
              (C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹)))
              (4 * E ^ 2 * r ^ ρ) ∧
            (∀ s τ : ℝ, 0 < τ → |s| + τ ≤ t →
              su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg (s + τ)) W_out (Vc (s + τ)) +
                su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg (s - τ)) W_out (Vc (s - τ)) -
                2 * su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg s) W_out (Vc s) ≤
                kernelStiffConst su2L a_ker * τ ^ 2 *
                  ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
                    frobNorm (X ℓ).1 ^ 2) ∧
            (0 < t →
              su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg W_out
                  Vc t ≤
                kernelStiffConst su2L a_ker * t ^ 2 *
                  ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
                    frobNorm (X ℓ).1 ^ 2) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hk⟩ :=
    frameCurve_of_regionCurve_kernel su2L su2_sharpChartConvexity su2_radiusNormaliserLaw
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t E Ew C₂ W_bg W_out
    v X Vc ρ ha_pos ha_max ht0 hEE hEX htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s
    hrad h6sf h6s hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hsupp hzero r hr hδ hEw hr'
    hC₂0 hC₂
  obtain ⟨Bg, hF, hK⟩ := hk hNf z₀ r_in n H W_bg W_out v X Vc ρ ha_pos ha_max ht0 hEE hEX
    htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s hrad h6sf h6s hcap1 hcol1 hcap2 hcol2
    hplaq_col halign0 hc hsupp hzero r hr hδ hEw hr' hC₂0 hC₂
  refine ⟨Bg, hF, fun s τ hτ hsτ ↦ ?_, fun ht ↦ ?_⟩
  · simp only [su2ClassicalLevel_eq_frameClassical]
    exact hK s τ hτ hsτ
  · have h := hK 0 t ht (by rw [abs_zero, zero_add])
    rw [zero_add, zero_sub] at h
    unfold su2ClassicalStiffness
    simp only [su2ClassicalLevel_eq_frameClassical]
    exact h

end SU2

end

end Aperanton.ClassicalStiffnessOfSU2AlongACurveOfARegionIsAtMostTheStiffnessOfTheKernel4D
