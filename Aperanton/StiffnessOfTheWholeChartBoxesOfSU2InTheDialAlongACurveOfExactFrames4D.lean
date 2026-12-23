/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawAndStiffnessInTheDialOfSU2WithAConstantFreeOfTheFirstDial4D
import Aperanton.TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D
import Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
import Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D

/-!
# The stiffness of the whole chart boxes of SU(2) in the dial along a curve of exact frames

Namespace
`Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The stiffness of the integrated chart boxes of the radius `R / sqrt κ` (root 2228), the tail of
a box law outside a smaller box (root 2230), the convexity of the chart potential of SU(2) at
the sharpness one (root 2132), the comparison of the centred chart potential with its
classical part (root 2113), the convexity of the classical chain (root 2150) and the growth
from a local point of minimum (root 2120).

## What it proves

1. `su2FrameEta`, `su2_frame_approx_min`: AT A FRAME OF A CURVE OF EXACT FRAMES THE CENTRE OF
   THE CHART IS A POINT OF MINIMUM OF THE CHART POTENTIAL UP TO A NUMBER THAT HOLDS NO DIAL:
   on the chart box of a radius `rb` with a clean exterior,
   `regPotentialFam κ 0 - su2FrameEta ≤ regPotentialFam κ x`, `su2FrameEta` the number of the
   active coarse links times `21 / 2 + 11 / 32` plus `49 |Λ| m log 2`.
2. `su2_wholeBox_join`: THE JOIN OF THE TWO BOXES. At a dial `κ` with `a_ker κ ≥ 4`, for
   `0 < ρ ≤ rb` and `2 ^ D exp (su2FrameEta - kappaSharpChart κ ρ ^ 2 / 4) ≤ δ < 1`: the
   second differences of the free energies of the three chart potentials on the boxes of the
   radius `ρ` and of the radius `rb` differ by at most `2 (-log (1 - δ))`.
3. `su2_wholeBoxStiffness_in_the_dial`: THE STIFFNESS OF THE WHOLE CHART BOXES. Under the
   hypotheses of the stiffness of root 2228 with the clean exterior at a radius
   `rb ≥ R / sqrt κ₀`, and `2 ^ D exp (su2FrameEta - su2ModulusRate R ^ 2 / 4) ≤ δ < 1`: at
   every dial `κ ≥ κ₀` the second difference of the free energies of the three chart boxes of
   the FIXED radius `rb` is `κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl` up to
   `2 su2RayLawConst / sqrt κ + 2 (-log (1 - δ))`. The number `δ` holds no dial.

## The field it works towards

The first statement that the moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626)
takes from the law in the dial: the law on boxes that do not move with the dial, which the
lattice's chart event of a fixed radius reads.

## Domain of the theorems

SU(2), every pair of lattices with `Nf = 2 Nc`, every punctured ring group of an outer index
`n + 1`, every curve of exact frames with moves of the first order.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D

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

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

/-- The bound of the centred chart potential of SU(2) against the dial times its centred
    classical part: the number of the active coarse links times `21 / 2 + 11 / 32`, plus
    `49 |Λ| m log 2`. It holds no dial. -/
def su2FrameEta (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Λ : Finset (Site4D Nc)) : ℝ :=
  ((regActiveCoarseLinks Nc Λ).card : ℝ) * (21 / 2 + 11 / 32) +
    ((49 * Λ.card * blockFibreLieDim su2L : ℕ) : ℝ) * Real.log 2

/-! ## Section 1. The centre of the chart is a point of minimum up to `su2FrameEta` -/

set_option maxHeartbeats 800000 in
-- The statements of roots 2113 and 2150 are unified at a frame of the curve; the elaboration
-- exceeds the default limit.
/-- **AT A FRAME OF A CURVE OF EXACT FRAMES THE CENTRE OF THE CHART IS A POINT OF MINIMUM OF
    THE CHART POTENTIAL UP TO `su2FrameEta`.** There is `r_0 > 0`, at most `1 / 4032`, such
    that at every frame of a curve of exact frames of SU(2), at every dial `κ ≥ 0` with
    `a_ker κ ≥ 2`, on the chart box of a radius `rb` with a clean exterior
    (`sqrt m rb ≤ r_0` and the two inequalities of the collar):
    `regPotentialFam κ 0 - su2FrameEta ≤ regPotentialFam κ x`. -/
theorem su2_frame_approx_min :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ rb t rp ra ϑ bP bL e₁ b₂P b₂L e₂ s : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L
          e₂ →
        0 < a_ker → a_ker ≤ 1 → 2 ≤ a_ker * κ → 0 ≤ κ → 0 < rb → 0 ≤ rp → 0 ≤ ra →
        ra ≤ 1 / 4 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤
          cleanCollarPathRadius su2L →
        |s| ≤ t →
        ∀ x : Fin (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-rb) rb) →
          regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg s) W_out
                (Vc s) κ 0 -
              su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) ≤
            regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg s) W_out
              (Vc s) κ x := by
  obtain ⟨r_0, hr0, -, hr0le, hmid⟩ :=
    midConvexOn_classicalChain_sharp su2L su2_sharpChartConvexity su2_radiusNormaliserLaw
  refine ⟨r_0, hr0, hr0le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ rb t rp ra ϑ bP bL e₁ b₂P b₂L e₂ s Bg W_out Vc hF
    ha0 ha1 ha2 hκ hrb hrp hra hra4 hc1 hc2 hc3 hs x hx
  have hM := hmid hNf z₀ r_in n H (Bg s) W_out (Vc s) ha0 ha1 hrb hrp hra hc1 hc2 hc3
    (hF.collar s hs) (hF.aligned s hs)
  have hbg := frameCurve_pairMean su2L hNf z₀ r_in (n + 1) H Bg W_out Vc hF hra hra4 hs
  have hbox2 : 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rb) ≤ 1 / 2016 := by
    linarith only [hc1, hr0le]
  have hcomp := abs_regStapledChartNegLogDensity_centred_sub_le su2L hNf
    (puncturedAnnulus4D z₀ r_in (n + 1) H)
    (radiusTerm su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg s) W_out) (Bg s)
    W_out (Vc s) x
    (fun ℓ hℓ ↦ regional_normaliser_law su2L su2_radiusNormaliserLaw hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (Bg s) W_out ℓ (hbg ℓ hℓ) hrb.le hbox2 ha2 x hx)
  have hz : ∀ j, x ((puncturedChartEquivFlatDim su2L hNf z₀ r_in (n + 1) H).symm j) ∈
      Set.Icc (-rb) rb := fun j ↦ hx _
  have hmin0 := isMinOn_box_of_isLocalMin hM (by positivity) (neg_nonpos.mpr hrb.le) hrb.le
    (hF.locmin s hs)
    (z := fun j ↦ x ((puncturedChartEquivFlatDim su2L hNf z₀ r_in (n + 1) H).symm j)) hz
  rw [classicalChain_zero] at hmin0
  have e1 : classicalChain su2L hNf z₀ r_in (n + 1) H a_ker (Bg s) W_out (Vc s)
        (fun j ↦ x ((puncturedChartEquivFlatDim su2L hNf z₀ r_in (n + 1) H).symm j)) =
      classicalChart su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
          (radiusTerm su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg s) W_out)
          (Bg s) W_out (Vc s) x -
        classicalChart su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
          (radiusTerm su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg s) W_out)
          (Bg s) W_out (Vc s) 0 := by
    unfold classicalChain
    simp only [Equiv.symm_apply_apply]
  rw [e1] at hmin0
  have hprod := mul_nonneg hκ hmin0
  have hc := (abs_le.mp hcomp).1
  have key : regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
        (a_ker * κ) κ (Bg s) W_out (Vc s) 0 -
        su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) ≤
      regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
        (a_ker * κ) κ (Bg s) W_out (Vc s) x := by
    unfold su2FrameEta
    linarith only [hc, hprod]
  exact key

/-! ## Section 2. The join of the two boxes -/

set_option maxHeartbeats 800000 in
-- The convexity statement of root 2132 is unified at the three frames; the elaboration
-- exceeds the default limit.
/-- **THE JOIN OF THE BOX OF A RADIUS `ρ` WITH THE CHART BOX OF A RADIUS `rb`, AT THE THREE
    FRAMES OF A CURVE OF EXACT FRAMES.** There is `r_0 > 0`, at most `1 / 4032`, such that at
    a dial `κ` with `a_ker κ ≥ 4`, on the chart box of a radius `rb` with a clean exterior,
    for `0 < ρ ≤ rb` and `2 ^ D exp (su2FrameEta - kappaSharpChart κ ρ ^ 2 / 4) ≤ δ < 1`: the
    second differences of the free energies of the three chart potentials at the frames
    `-t`, `0`, `t` on the two boxes differ by at most `2 (-log (1 - δ))`. -/
theorem su2_wholeBox_join :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ rb ρ δ t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L
          e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ → 0 ≤ t → 0 < ρ → ρ ≤ rb → 0 ≤ rp → 0 ≤ ra →
        ra ≤ 1 / 4 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤
          cleanCollarPathRadius su2L →
        (2 : ℝ) ^ (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) *
            Real.exp (su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) -
              kappaSharpChart su2L a_ker κ * ρ ^ 2 / 4) ≤ δ →
        δ < 1 →
        |freeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H))
              (-ρ) ρ
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                (Bg t) W_out (Vc t)) κ -
            freeSecondDiffFam
              (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) (-rb) rb
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                (Bg t) W_out (Vc t)) κ| ≤
          2 * (-Real.log (1 - δ)) := by
  obtain ⟨r1, hr1, -, -, hconv⟩ := su2_sharpChartConvexity
  obtain ⟨r2, hr2, hr2le, hminA⟩ := su2_frame_approx_min
  refine ⟨min r1 r2, lt_min hr1 hr2, (min_le_right _ _).trans hr2le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ rb ρ δ t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc hF
    ha0 ha1 h4 ht hρ hρr hrp hra hra4 hc1 hc2 hc3 hδ hδ1
  have hrb : 0 < rb := lt_of_lt_of_le hρ hρr
  have hκ0 : 0 ≤ κ := by
    by_contra hneg
    have h1 : a_ker * κ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_le.mp hneg).le ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have habs3 : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → |s| ≤ t := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [abs_neg, abs_of_nonneg ht]
    · rw [abs_zero]
      exact ht
    · rw [abs_of_nonneg ht]
  have hfr := fun (s : ℝ) (hs : |s| ≤ t) ↦ hconv hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
    (Bg s) W_out (Vc s) ha0 ha1 h4 hrb.le hrp hra (hc1.trans (min_le_left _ _))
    (hF.collar s hs) (hF.aligned s hs) hc2
  have hmn := fun (s : ℝ) (hs : |s| ≤ t) ↦ hminA hNf z₀ r_in n H Bg W_out Vc hF ha0 ha1
    (by linarith only [h4]) hκ0 hrb hrp hra hra4 (hc1.trans (min_le_right _ _)) hc2 hc3 hs
  have hm := habs3 (-t) (Or.inl rfl)
  have h0 := habs3 0 (Or.inr (Or.inl rfl))
  have hp := habs3 t (Or.inr (Or.inr rfl))
  refine abs_freeSecondDiffFam_small_sub_le (hfr 0 h0).1.le hρ hρr ?_ ?_ ?_ hδ hδ1
  · rintro Φ (rfl | rfl | rfl)
    · exact (hfr (-t) hm).2.1
    · exact (hfr 0 h0).2.1
    · exact (hfr t hp).2.1
  · rintro Φ (rfl | rfl | rfl)
    · exact (hfr (-t) hm).2.2
    · exact (hfr 0 h0).2.2
    · exact (hfr t hp).2.2
  · rintro Φ (rfl | rfl | rfl)
    · exact hmn (-t) hm
    · exact hmn 0 h0
    · exact hmn t hp

/-! ## Section 3. The stiffness of the whole chart boxes in the dial -/

set_option maxHeartbeats 800000 in
-- The statements of root 2228 and of the join above are unified with the hypotheses of this
-- statement; the elaboration exceeds the default limit.
/-- **THE STIFFNESS OF THE WHOLE CHART BOXES OF SU(2) IN THE DIAL.** There is `r_0 > 0`, at
    most `1 / 4032`, such that under the hypotheses of the stiffness in the dial of root 2228
    with the clean exterior on the chart box of a radius `rb ≥ R / sqrt κ₀`, and for
    `2 ^ D exp (su2FrameEta - su2ModulusRate R ^ 2 / 4) ≤ δ < 1`: there is a number `Gl` such
    that at every dial `κ ≥ κ₀` the second difference of the free energies of the three chart
    boxes of the radius `rb` is `κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl` up to
    `2 su2RayLawConst / sqrt κ + 2 (-log (1 - δ))`. -/
theorem su2_wholeBoxStiffness_in_the_dial :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ c R rb δ t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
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
        ∃ Gl : ℝ, ∀ κ : ℝ, κ₀ ≤ κ →
          |freeSecondDiffFam
                (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) (-rb) rb
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg (-t)) W_out (Vc (-t)))
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg 0) W_out (Vc 0))
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg t) W_out (Vc t)) κ -
              (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg
                  W_out Vc t -
                su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ Bg W_out
                  t + Gl)| ≤
            2 * su2RayLawConst a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ +
              2 * (-Real.log (1 - δ)) := by
  obtain ⟨r1, hr1, hr1lt, -, hlaw⟩ := su2_boxStiffness_in_the_dial_ray
  obtain ⟨r2, hr2, hr2le, hjoin⟩ := su2_wholeBox_join
  refine ⟨min r1 r2, lt_min hr1 hr2, (min_le_left _ _).trans_lt hr1lt,
    (min_le_right _ _).trans hr2le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ c R rb δ t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc
    hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8
    hcR hRrb hc1 hc2 hc3 hδ hδ1 hoff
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
  obtain ⟨Gl, hGl, -⟩ := hlaw hNf z₀ r_in (n + 1) H Bg W_out Vc hF ha0 ha1 h4 hR ht hrp hra
    hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR l1 l2 l3 hoff
  refine ⟨Gl, fun κ hκ ↦ ?_⟩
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
    hra4 (hc1.trans (min_le_right _ _)) hc2 hc3 hδκ hδ1)
  have hS := hGl κ hκ
  unfold su2BoxStiffness at hS
  have hS' := abs_le.mp hS
  rw [abs_le]
  constructor
  · linarith only [hJ.1, hJ.2, hS'.1, hS'.2]
  · linarith only [hJ.1, hJ.2, hS'.1, hS'.2]

end SU2

end

end Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D
