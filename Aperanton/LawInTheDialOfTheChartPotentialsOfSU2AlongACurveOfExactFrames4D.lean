/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
import Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D
import Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D

/-!
# The law in the dial of the chart potentials of SU(2) along a curve of exact frames

Namespace `Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

A curve of exact frames `FrameCurve` (root 2205) of a punctured ring group for SU(2); the
regional potential families `regPotentialFam` of the frames at `-t`, `0`, `t` and their second
difference `natFreeSecondDiffFam` in the dial (root 2066); the local step data of root 2214;
the law in the dial with one radius of root 2216; the constants in the dial of root 2221.

## What it proves

1. `frameCurve_cleanSharpExterior` (every group): every frame of a curve of exact frames has
   a clean exterior `CleanSharpExterior` at a sharpness `a_ker β ≥ 4` on a box of a radius
   under `r₁`, from three inequalities at `r₁`. `localStepConst_nonneg`, `dialM_nonneg`.
2. `su2_lipOnBox_defTerm_of_frameCurve`, `su2_abs_famDefect_le_of_frameCurve`: at a frame of
   the curve the terms of the dilation defect are Lipschitz on the box, and the defect is at
   most the number of its terms times `Lg (sqrt D r)` on the box.
3. `su2ModulusRate`, `su2CrossRate`, `su2FadingRate`, `su2DialG`, `su2DialU`, `su2DialU2`,
   `su2DialB`, `su2DialD`, `su2DialM`, `su2StepLawConst` (the constant of the law) with
   `su2Dial_signs`, `su2StepLawConst_nonneg`.
4. `su2_stepData_in_the_dial`: at every dial `κ ≥ κ₀` and every dilation `1 < μ ≤ 2` the
   hypotheses that the law in the dial asks of a curve (the clean exterior, the rate of the
   fading, the supremum of the defect, the local step data at every base point and step, the
   bound of the constant of the step law by `(μ - 1) su2StepLawConst / sqrt κ`).
5. `su2_lawInTheDial_of_frameCurve`: THE LAW IN THE DIAL. There is one `r_0 > 0` such that
   for every pair of lattices, every punctured ring group and every curve of exact frames of
   SU(2) with moves of the first order, under the smallness of the step `t`, of the box `R`
   against `sqrt κ₀` and of the collar, and a bound `K` of the constant `dialSupConst` at the
   three frames with `(μ₀ - 1) K ≤ 1 / 8`: the second difference in the dial of the three
   potential families has a limit, within `μ₀ su2StepLawConst / sqrt κ` of its value at every
   `κ ≥ κ₀`, with the same bound between two dials.
6. `su2_lawInTheDial_of_frameCurve_rate_two`: THE SAME LAW WITH NO HYPOTHESIS ON
   `dialSupConst` AND NO DILATION IN THE STATEMENT: the limit is within
   `2 su2StepLawConst / sqrt κ` of the value at every `κ ≥ κ₀`.

## The field it works towards

`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066) for the chart
potentials of SU(2) at the frames of a curve of root 2205.

## Domain of the theorems

Section 1: every compact connected simple group. The other sections: SU(2), every pair of
lattices with `Nf = 2 Nc`, every punctured ring group, every curve of exact frames.
-/

set_option autoImplicit false

namespace Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D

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

/-! ## Section 1. A clean exterior along a curve, and two signs -/

theorem localStepConst_nonneg {κ ℓ θ ϑ Lg Lu Lu₂ bu Lδ m₂ N N' : ℝ} (w P P' : ℕ) (hκ : 0 < κ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hLg : 0 ≤ Lg) (hLu : 0 ≤ Lu)
    (hLu₂ : 0 ≤ Lu₂) (hbu : 0 ≤ bu) (hLδ : 0 ≤ Lδ) (hm₂ : 0 ≤ m₂) (hN : 0 ≤ N)
    (hN' : 0 ≤ N') : 0 ≤ localStepConst κ ℓ θ ϑ Lg Lu Lu₂ bu Lδ m₂ N N' w P P' := by
  have hSθ : 0 ≤ shellConst P θ := zero_le_one.trans (one_le_shellConst P hθ.le hθ1)
  have hS1 : 0 ≤ shellConst (P + P') ϑ := zero_le_one.trans (one_le_shellConst _ hϑ0 hϑ1)
  have hS2 : 0 ≤ shellConst (P + 1 + P') ϑ := zero_le_one.trans (one_le_shellConst _ hϑ0 hϑ1)
  have hS3 : 0 ≤ shellConst P' ϑ := zero_le_one.trans (one_le_shellConst _ hϑ0 hϑ1)
  unfold localStepConst
  positivity

theorem dialM_nonneg {Pd M Ml r₀ Lb A pd ak μ₀ bP bL b₂P b₂L e₁ e₂ c nP nL S : ℝ}
    (hPd : 0 ≤ Pd) (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A)
    (hpd : 0 ≤ pd) (hak : 0 < ak) (hμ₀ : 1 ≤ μ₀) (hbL : 0 ≤ bL) (hb₂P : 0 ≤ b₂P)
    (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hc : 0 < c) (hnP : 0 ≤ nP) (hnL : 0 ≤ nL)
    (hS : 0 ≤ S) : 0 ≤ dialM Pd M Ml r₀ Lb A pd ak μ₀ bP bL b₂P b₂L e₁ e₂ c nP nL S := by
  have hB := bracketSecondSup_nonneg hM hMl hr₀.le hak.le hbL hb₂L hμ₀ hc.le
  have hμ₀0 : 0 < μ₀ := lt_of_lt_of_le one_pos hμ₀
  unfold dialM
  positivity

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A CLEAN EXTERIOR AT EVERY FRAME OF A CURVE OF EXACT FRAMES**, at a sharpness
    `a_ker β ≥ 4` on a box of a radius `r ≤ r₁`, from the three inequalities of a clean
    exterior at the radius `r₁`. -/
theorem frameCurve_cleanSharpExterior (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {a_ker t rp ra ϑ bP bL e₁ b₂P b₂L e₂ β r r₁ r_0 : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (Vc : ℝ → Link4D Nc → G)
    (hF : FrameCurve L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * β) (hr : 0 < r) (hrr : r ≤ r₁)
    (hrp : 0 ≤ rp) (hra : 0 ≤ ra)
    (hc1 : Real.sqrt (blockFibreLieDim L : ℝ) * r₁ ≤ r_0)
    (hc2 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r₁ + rp + ra ≤ a_ker / 10 ^ 18)
    (hc3 : 2 * ra + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r₁ ≤ cleanCollarPathRadius L)
    {s : ℝ} (hs : |s| ≤ t) :
    CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r rp ra r_0 (Bg s) W_out
      (Vc s) := by
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r₁ := mul_le_mul_of_nonneg_left hrr hm
  refine ⟨ha0, ha1, h4, hr, hrp, hra, h1.trans hc1, ?_, ?_, hF.collar s hs, hF.aligned s hs⟩
  · have h2 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r₁ :=
      mul_le_mul_of_nonneg_left hrr (by positivity)
    linarith only [h2, hc2]
  · have h3 : 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤
        15 * Real.sqrt (blockFibreLieDim L : ℝ) * r₁ :=
      mul_le_mul_of_nonneg_left hrr (by positivity)
    linarith only [h3, hc3]

end General

/-! ## Section 2. SU(2): the defect at a frame of the curve -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **The terms of the dilation defect at a frame of a curve of exact frames of SU(2) are
    Lipschitz on the box** with a constant that dominates `stepGP`, `stepGL`, `stepGJ`. -/
theorem su2_lipOnBox_defTerm_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ μ μ₀ r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lg s : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hκ : 0 < κ) (haκ : 1 ≤ a_ker * κ) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hr : 0 < r)
    (hRr : 4 * μ₀ ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) (hs : |s| ≤ t)
    (hg1 : stepGP (traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖)) κ μ μ₀
      Rr r ≤ Lg)
    (hg2 : stepGL (radDblBound su2d) (logRadDblBound su2d) (linkActBound su2L a_ker)
      (a_ker * κ) κ μ μ₀ Rr r ≤ Lg)
    (hg3 : stepGJ (jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L))
      (Real.sqrt (blockFibreLieDim su2L : ℝ)) μ μ₀ r ≤ Lg) :
    ∀ q ∈ defIndex hNf z₀ r_in M H,
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            (Bg s) W_out)) (fun ℓ ↦ carrierOnto su2L (Vc s ℓ)) q) Lg := by
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hRr0 : 0 ≤ Rr := by linarith only [hRr, hμ₀1]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hb5r : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hb5h : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 2 := by
    have h := hb5r
    rw [hr0e] at h
    linarith only [h]
  have hjac : (μ₀ + 2) * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 10 := by
    have h1 : (μ₀ + 2) * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤
        Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) :=
      mul_le_mul_of_nonneg_right (by linarith only [hRr, hμ₀1]) hm0
    have h2 : Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤
        Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0
    have h3 : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 8064 := by
      have h := hbox
      rw [hr0e] at h
      linarith only [h]
    linarith only [h1, h2, h3]
  have hbg := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs
  intro q hq
  unfold defIndex at hq
  rcases q with p | ℓ | w
  · have h4 := lipOnBox_plaqDefectTerm_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg s) W_out)) p hμ hμ₀ hRr hr hb5h
    have hc4 : |-κ| * ((μ - 1) * (2 * (traceNorm su2d *
        (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖)) * μ₀ ^ 2 / Rr ^ 3) / (2 * r)) ≤
          Lg := by
      rw [abs_neg, abs_of_pos hκ]
      exact hg1
    exact LipOnBox.mono (LipOnBox.const_mul h4 (-κ)) hc4
  · have hℓ := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)
    have hbg' : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf
        (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          (Bg s) W_out)) 0) ℓ := by
      rw [blockFibreGroupField_zero su2L hNf]
      exact hbg ℓ hℓ
    have hN4 := su2_lipOnBox_bracketT_embed hNf (puncturedAnnulus4D z₀ r_in M H)
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg s) W_out)) ℓ hbg' haκ hμ hμ₀ hRr hr hb5r
    have hA4 := lipOnBox_linkActDefect_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg s) W_out)) a_ker ℓ (carrierOnto su2L (Vc s ℓ)) hμ hμ₀ hRr hr hb5h
    have hc4 : (μ - 1) * bracketLip (radDblBound su2d) (logRadDblBound su2d) (a_ker * κ) μ₀ Rr
          r +
        |κ| * ((μ - 1) * (2 * linkActBound su2L a_ker * μ₀ ^ 2 / Rr ^ 3) / (2 * r)) ≤ Lg := by
      rw [abs_of_pos hκ]
      exact hg2
    exact LipOnBox.mono (LipOnBox.sub hN4 (LipOnBox.const_mul hA4 κ)) hc4
  · exact LipOnBox.mono (lipOnBox_jacTerm_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (nonTreeIndexEquiv Nc Nf w) hμ hμ₀ hr.le hjac) hg3

/-- **The dilation defect at a frame of a curve of exact frames of SU(2) on the box** is at
    most the number of its terms times `Lg (sqrt D r)`. -/
theorem su2_abs_famDefect_le_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ μ μ₀ r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lg s : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hκ : 0 < κ) (haκ : 1 ≤ a_ker * κ) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hr : 0 < r)
    (hRr : 4 * μ₀ ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) (hs : |s| ≤ t)
    (hg1 : stepGP (traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖)) κ μ μ₀
      Rr r ≤ Lg)
    (hg2 : stepGL (radDblBound su2d) (logRadDblBound su2d) (linkActBound su2L a_ker)
      (a_ker * κ) κ μ μ₀ Rr r ≤ Lg)
    (hg3 : stepGJ (jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L))
      (Real.sqrt (blockFibreLieDim su2L : ℝ)) μ μ₀ r ≤ Lg)
    (hLg : 0 ≤ Lg) :
    ∀ x ∈ boxSet (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r) r,
      |famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s)
          W_out (Vc s)) κ μ x| ≤
        ((defIndex hNf z₀ r_in M H).card : ℝ) *
          (Lg * (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) :
            ℝ) * r)) := by
  intro x hx
  have hx' : ∀ i, x i ∈ Set.Icc (-r) r := Set.mem_univ_pi.mp hx
  have hlip := su2_lipOnBox_defTerm_of_frameCurve hNf z₀ r_in M H Bg W_out Vc hF hκ haκ hμ hμ₀
    hr hRr hbox hra0 hra hs hg1 hg2 hg3
  rw [famDefect_eq_sum_defTerm su2L hNf z₀ r_in M H a_ker κ μ (Bg s) W_out (Vc s) x
    (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ q ∈ defIndex hNf z₀ r_in M H,
      |defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            (Bg s) W_out)) (fun ℓ ↦ carrierOnto su2L (Vc s ℓ)) q x| ≤
        Lg * (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) :
          ℝ) * r) := by
    intro q hq
    have h := LipOnBox.abs_sub_zero_le (hlip q hq) hr.le hLg x hx'
    rw [defTerm_zero, sub_zero] at h
    exact h
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Section 3. SU(2): the constants of the law -/

/-- The rate of the modulus of the chart potential of SU(2) in the coupling. -/
def su2ModulusRate (a_ker : ℝ) : ℝ := a_ker / (16 * 10 ^ 8)

/-- The rate of the cross constant of a clean ring group of SU(2) in the coupling. -/
def su2CrossRate (a_ker : ℝ) : ℝ :=
  54 * Real.sqrt (su2d : ℝ) + 18 * cleanStapledKerCrossConst su2L * a_ker

/-- The rate of the fading through the shells of a clean ring group of SU(2). -/
def su2FadingRate (a_ker : ℝ) : ℝ :=
  Real.sqrt ((su2CrossRate a_ker / su2ModulusRate a_ker) ^ 2 /
    ((su2CrossRate a_ker / su2ModulusRate a_ker) ^ 2 + 1))

/-- The constant of the terms of the defect of SU(2) at the dial one. -/
def su2DialG (a_ker κ₀ R : ℝ) : ℝ :=
  dialG (traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖))
    (radDblBound su2d) (logRadDblBound su2d) (linkActBound su2L a_ker)
    (jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L))
    (Real.sqrt (blockFibreLieDim su2L : ℝ)) a_ker 2 (8 / Real.sqrt κ₀) R

/-- The Lipschitz constant of the changes of the terms of the potential of SU(2) at the
    coupling one. -/
def su2DialU (a_ker κ₀ R bP bL e₁ : ℝ) : ℝ :=
  dialU (plaqDblBound su2L) (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
    (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) a_ker bP bL e₁ (8 / Real.sqrt κ₀) R

/-- The Lipschitz constant of the second differences of the terms of the potential of SU(2)
    at the coupling one. -/
def su2DialU2 (a_ker κ₀ R bP bL b₂P b₂L e₁ e₂ : ℝ) : ℝ :=
  dialU2 (plaqDblBound su2L) (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
    (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) a_ker bP bL b₂P b₂L e₁ e₂
    (8 / Real.sqrt κ₀) R

/-- The supremum of the changes of the terms of the potential of SU(2) at the coupling
    one. -/
def su2DialB (a_ker κ₀ bP bL e₁ : ℝ) : ℝ :=
  dialB (plaqDblBound su2L) (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
    (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) a_ker bP bL e₁ (8 / Real.sqrt κ₀)

/-- The constant of the changes of the terms of the defect of SU(2) at the dial one, summed
    over the shells. -/
def su2DialD (a_ker κ₀ R ϑ bP bL e₁ : ℝ) (r_in : ℕ) : ℝ :=
  dialD (plaqDblBound su2L) (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
    (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) a_ker 2 bP bL e₁ (8 / Real.sqrt κ₀)
    R (96 * (2 * (r_in : ℝ) + 3) ^ 4) (4 * (2 * (r_in : ℝ) + 3) ^ 4) (shellConst 4 ϑ)

/-- The constant of the second differences of the terms of the defect of SU(2) at the dial
    one, summed over the shells. -/
def su2DialM (a_ker κ₀ ϑ bP bL b₂P b₂L e₁ e₂ : ℝ) (r_in : ℕ) : ℝ :=
  dialM (plaqDblBound su2L) (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
    (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) a_ker 2 bP bL b₂P b₂L e₁ e₂
    (8 / Real.sqrt κ₀) (96 * (2 * (r_in : ℝ) + 3) ^ 4) (4 * (2 * (r_in : ℝ) + 3) ^ 4)
    (shellConst 4 ϑ)

/-- **The constant of the law in the dial of a curve of exact frames of SU(2)**: the square of
    the half length `t` of the curve times the constant of the step law at the constants of
    the dial one. It holds the sharpness `a_ker`, the dial `κ₀`, the box `R`, the gauges of
    the moves and the inner radius; it holds no dial `κ ≥ κ₀`, no dilation, no number of
    shells and no side of a lattice. -/
def su2StepLawConst (a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ : ℝ) (r_in : ℕ) : ℝ :=
  t ^ 2 * localStepConst (su2ModulusRate a_ker) (su2CrossRate a_ker) (su2FadingRate a_ker) ϑ
    (su2DialG a_ker κ₀ R) (su2DialU a_ker κ₀ R bP bL e₁)
    (su2DialU2 a_ker κ₀ R bP bL b₂P b₂L e₁ e₂) (su2DialB a_ker κ₀ bP bL e₁)
    (su2DialD a_ker κ₀ R ϑ bP bL e₁ r_in) (su2DialM a_ker κ₀ ϑ bP bL b₂P b₂L e₁ e₂ r_in)
    (164 * (2 * (r_in : ℝ) + 3) ^ 4) (100 * (2 * (r_in : ℝ) + 3) ^ 4) 2 4 4

theorem su2ModulusRate_pos {a_ker : ℝ} (ha0 : 0 < a_ker) : 0 < su2ModulusRate a_ker := by
  unfold su2ModulusRate
  positivity

theorem su2CrossRate_pos {a_ker : ℝ} (ha0 : 0 < a_ker) : 0 < su2CrossRate a_ker := by
  have hcc := cleanStapledKerCrossConst_pos su2L
  unfold su2CrossRate
  positivity

/-- The signs of the constants of SU(2) at the dial one. -/
theorem su2Dial_signs {a_ker κ₀ R ϑ bP bL e₁ b₂P b₂L e₂ : ℝ} (r_in : ℕ) (ha0 : 0 < a_ker)
    (hκ₀ : 0 < κ₀) (hR : 0 < R) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hbP : 0 ≤ bP) (hbL : 0 ≤ bL)
    (hb₂P : 0 ≤ b₂P) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    0 < su2DialG a_ker κ₀ R ∧ 0 < su2DialU a_ker κ₀ R bP bL e₁ ∧
      0 < su2DialU2 a_ker κ₀ R bP bL b₂P b₂L e₁ e₂ ∧ 0 < su2DialB a_ker κ₀ bP bL e₁ ∧
      0 < su2DialD a_ker κ₀ R ϑ bP bL e₁ r_in ∧
      0 ≤ su2DialM a_ker κ₀ ϑ bP bL b₂P b₂L e₁ e₂ r_in := by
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
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀
  have hc : 0 < 8 / Real.sqrt κ₀ := by positivity
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have hnP : (0 : ℝ) ≤ 96 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hnL : (0 : ℝ) ≤ 4 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hS : 0 ≤ shellConst 4 ϑ := zero_le_one.trans (one_le_shellConst 4 hϑ0 hϑ1)
  exact ⟨dialG_pos hT hM hMl hLb hJ hm ha0 h2 hc hR,
    dialU_pos hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd ha0 hbP hbL he₁ hc hR,
    dialU2_pos hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd ha0 hbL hb₂P hb₂L he₁ he₂ hc hR,
    dialB_pos hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd ha0 hbP hbL he₁ hc,
    dialD_pos hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd ha0 h2 hbP hbL he₁ hc hR hnP hnL hS,
    dialM_nonneg hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd ha0 h2 hbL hb₂P hb₂L he₁ he₂ hc
      hnP hnL hS⟩

theorem su2StepLawConst_nonneg {a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ : ℝ} (r_in : ℕ)
    (ha0 : 0 < a_ker) (hκ₀ : 0 < κ₀) (hR : 0 < R) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hbP : 0 ≤ bP)
    (hbL : 0 ≤ bL) (hb₂P : 0 ≤ b₂P) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    0 ≤ su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in := by
  obtain ⟨hG, hU, hU₂, hB, hD, hMc⟩ :=
    su2Dial_signs r_in ha0 hκ₀ hR hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂
  have hk := su2ModulusRate_pos ha0
  have hl := su2CrossRate_pos ha0
  have hθ0 : 0 < su2FadingRate a_ker := sqrt_ratio_pos (div_pos hl hk)
  have hθ1 : su2FadingRate a_ker < 1 := sqrt_ratio_lt_one _
  unfold su2StepLawConst
  exact mul_nonneg (sq_nonneg t) (localStepConst_nonneg 2 4 4 hk hθ0 hθ1 hϑ0 hϑ1 hG.le hU.le
    hU₂.le hB.le hD.le hMc (by positivity) (by positivity))

/-! ## Section 4. SU(2): the step data in the dial, and the law -/

set_option maxHeartbeats 800000 in
-- The statement holds the whole hypothesis of the law in the dial at one dial and one
-- dilation; the elaboration of its fifteen parts exceeds the default limit.
/-- **THE HYPOTHESES OF THE LAW IN THE DIAL ALONG A CURVE OF EXACT FRAMES OF SU(2), AT ONE DIAL
    AND ONE DILATION.** For `κ ≥ κ₀` and `1 < μ ≤ 2`: a clean exterior at every frame at the
    coupling `μ ^ 2 κ` on the box `R / sqrt (μ ^ 2 κ)`; the rate `su2FadingRate` of the fading;
    the supremum of the dilation defect on the box; the local step data at every base point
    and step inside the curve; and the bound of the constant of the step law by
    `(μ - 1) su2StepLawConst / sqrt κ`. -/
theorem su2_stepData_in_the_dial (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ₀ R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ r_0 κ μ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * κ₀) (hR : 0 < R)
    (hrp : 0 ≤ rp) (hra : 0 ≤ ra) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hbox : 8 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 * Real.sqrt κ₀)
    (hc1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤ r_0)
    (hc2 : 2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) + rp + ra ≤
      a_ker / 10 ^ 18)
    (hc3 : 2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤
      cleanCollarPathRadius su2L)
    (hκ : κ₀ ≤ κ) (hμ : 1 < μ) (hμ2 : μ ≤ 2) :
    ∃ θ ϑ' Lg Lu Lu₂ bu Lδ a a₁ m₂ N N' : ℝ,
      (∀ s : ℝ, |s| ≤ t → CleanSharpExterior su2L hNf (puncturedAnnulus4D z₀ r_in M H)
        a_ker (μ ^ 2 * κ) (R / Real.sqrt (μ ^ 2 * κ)) rp ra r_0 (Bg s) W_out (Vc s)) ∧
      0 < θ ∧ θ < 1 ∧
      Real.sqrt (annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 /
        (annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 +
          kappaSharpChart su2L a_ker (μ ^ 2 * κ) ^ 2)) ≤ θ ∧
      0 < ϑ' ∧ ϑ' < 1 ∧ 0 < Lg ∧ 0 < Lu ∧ 0 < Lu₂ ∧ 0 < bu ∧ 0 < Lδ ∧ 0 ≤ N ∧ 0 < N' ∧
      (∀ s : ℝ, |s| ≤ t →
        ∀ x ∈ boxSet (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
            (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
          |famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg s) W_out (Vc s)) κ μ x| ≤ a) ∧
      (∀ s τ : ℝ, 0 < τ → τ ≤ 1 / (8 * (bu * N' * shellConst 4 ϑ')) → |s| + τ ≤ t →
        LocalStepData su2L hNf z₀ r_in M H (R / Real.sqrt (μ ^ 2 * κ)) 2
          (defIndex hNf z₀ r_in M H) (potIndex hNf z₀ r_in M H)
          (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) (Bg s') W_out (Vc s'))
          (fun s' ↦ famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H)
            a_ker (Bg s') W_out (Vc s')) κ μ)
          s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ' N N' 4 4) ∧
      localStepConst (kappaSharpChart su2L a_ker (μ ^ 2 * κ))
          (annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ)) θ ϑ' Lg Lu Lu₂ bu Lδ
          m₂ N N' 2 4 4 * t ^ 2 ≤
        (μ - 1) * (su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ) +
          (μ - 1) ^ 2 * 0 := by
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
  have hμ0 : 0 < μ := by linarith only [hμ]
  have hβ0 : 0 < μ ^ 2 * κ := by positivity
  have hσ2 : κ = Real.sqrt κ ^ 2 := (Real.sq_sqrt hκ0.le).symm
  have hs2 : μ ^ 2 * κ = Real.sqrt (μ ^ 2 * κ) ^ 2 := (Real.sq_sqrt hβ0.le).symm
  have hsμσ : Real.sqrt (μ ^ 2 * κ) = μ * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ0.le]
  have hσ1 : 1 ≤ Real.sqrt κ := by
    rw [Real.one_le_sqrt]
    linarith only [hκ₀4, hκ]
  have hσ0 : 0 < Real.sqrt κ := lt_of_lt_of_le one_pos hσ1
  have hσs : Real.sqrt κ ≤ Real.sqrt (μ ^ 2 * κ) := by
    rw [hsμσ]
    have h := mul_le_mul_of_nonneg_right hμ.le hσ0.le
    linarith only [h]
  have hs2σ : Real.sqrt (μ ^ 2 * κ) ≤ 2 * Real.sqrt κ := by
    rw [hsμσ]
    exact mul_le_mul_of_nonneg_right hμ2 hσ0.le
  have hs1 : 1 ≤ Real.sqrt (μ ^ 2 * κ) := hσ1.trans hσs
  have hs0 : 0 < Real.sqrt (μ ^ 2 * κ) := lt_of_lt_of_le one_pos hs1
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
  have hs₀s : Real.sqrt κ₀ ≤ Real.sqrt (μ ^ 2 * κ) := (Real.sqrt_le_sqrt hκ).trans hσs
  have hc : 0 < 8 / Real.sqrt κ₀ := by positivity
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) := by positivity
  have hrr : R / Real.sqrt (μ ^ 2 * κ) ≤ R / Real.sqrt κ₀ :=
    div_le_div_of_nonneg_left hR.le hs₀ hs₀s
  have hRr8 : 4 * 2 ≤ 8 / Real.sqrt κ₀ * Real.sqrt (μ ^ 2 * κ) := by
    have h : 1 ≤ Real.sqrt (μ ^ 2 * κ) / Real.sqrt κ₀ := (one_le_div hs₀).mpr hs₀s
    have e : 8 / Real.sqrt κ₀ * Real.sqrt (μ ^ 2 * κ) =
        8 * (Real.sqrt (μ ^ 2 * κ) / Real.sqrt κ₀) := by ring
    rw [e]
    linarith only [h]
  have hboxR : 8 / Real.sqrt κ₀ * Real.sqrt (μ ^ 2 * κ) *
      (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt (μ ^ 2 * κ)))) ≤
        radBallDbl su2d / 2 := by
    have e : 8 / Real.sqrt κ₀ * Real.sqrt (μ ^ 2 * κ) *
        (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt (μ ^ 2 * κ)))) =
          20 * (8 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R)) / Real.sqrt κ₀ := by
      field_simp
    rw [e, radBallDbl_su2, div_le_iff₀ hs₀]
    linarith only [hbox]
  have haκ₀ : a_ker * κ₀ ≤ a_ker * κ := mul_le_mul_of_nonneg_left hκ ha0.le
  have haκ : 1 ≤ a_ker * κ := by linarith only [haκ₀, h4]
  have h4β : 4 ≤ a_ker * (μ ^ 2 * κ) := by
    have hμ2' : 1 ≤ μ ^ 2 := one_le_pow₀ hμ.le
    have h1 : a_ker * κ * 1 ≤ a_ker * κ * μ ^ 2 :=
      mul_le_mul_of_nonneg_left hμ2' (by positivity)
    have e : a_ker * (μ ^ 2 * κ) = a_ker * κ * μ ^ 2 := by ring
    rw [e]
    linarith only [h1, haκ₀, h4]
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
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have hnP : (0 : ℝ) ≤ 96 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hnL : (0 : ℝ) ≤ 4 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hS : 0 ≤ shellConst 4 ϑ := zero_le_one.trans (one_le_shellConst 4 hϑ0.le hϑ1)
  -- the eleven bounds of a step
  obtain ⟨g1, g2, g3, u1, u2, b1, b2, v1, v2, hd, hmm⟩ :=
    step_constants_in_the_dial hσ2 hs2 hT hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd hJ hm ha0
      hμ.le (show (1 : ℝ) ≤ 2 by norm_num) hc hR hσ1 hσs hs2σ hbP.le hbL.le hb₂P.le hb₂L.le he₁
      he₂ hnP hnL hS
  obtain ⟨hG, hU, hU₂, hB, hD, -⟩ :=
    su2Dial_signs r_in ha0 hκ₀0 hR hϑ0.le hϑ1 hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂
  have hμ1 : 0 ≤ μ - 1 := by linarith only [hμ]
  have hμ1' : 0 < μ - 1 := by linarith only [hμ]
  -- the modulus, the cross constant and the rate of the fading
  have hkR := killingRatio_pos su2L
  have hk := su2ModulusRate_pos ha0
  have hl := su2CrossRate_pos ha0
  have hκs_eq : kappaSharpChart su2L a_ker (μ ^ 2 * κ) =
      su2ModulusRate a_ker * (μ ^ 2 * κ) + killingRatio su2L / 48 := by
    unfold kappaSharpChart su2ModulusRate
    ring
  have hκs0 : 0 < kappaSharpChart su2L a_ker (μ ^ 2 * κ) := by
    rw [hκs_eq]
    positivity
  have hκs : su2ModulusRate a_ker * Real.sqrt (μ ^ 2 * κ) ^ 2 ≤
      kappaSharpChart su2L a_ker (μ ^ 2 * κ) := by
    rw [← hs2, hκs_eq]
    linarith only [hkR]
  have hℓ_eq : annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) =
      su2CrossRate a_ker * (μ ^ 2 * κ) := by
    unfold annulusCleanCrossConst su2CrossRate
    ring
  have hℓ0 : 0 ≤ annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) := by
    rw [hℓ_eq]
    positivity
  have hℓ : annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) /
        kappaSharpChart su2L a_ker (μ ^ 2 * κ) ≤
      su2CrossRate a_ker / su2ModulusRate a_ker := by
    rw [div_le_div_iff₀ hκs0 hk, hℓ_eq, hκs_eq]
    have h : 0 ≤ su2CrossRate a_ker * (killingRatio su2L / 48) := by positivity
    linarith only [h]
  have hθ0 : 0 < su2FadingRate a_ker := sqrt_ratio_pos (div_pos hl hk)
  have hθ1 : su2FadingRate a_ker < 1 := sqrt_ratio_lt_one _
  have hθθ : Real.sqrt (annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 /
      (annulusCleanCrossConst su2L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 +
        kappaSharpChart su2L a_ker (μ ^ 2 * κ) ^ 2)) ≤ su2FadingRate a_ker :=
    sqrt_ratio_le hℓ0 hκs0 ((div_le_iff₀ hκs0).mp hℓ)
  -- the constant of the step law
  have hLS := localStepConst_dial_le (θ := su2FadingRate a_ker) (ϑ := ϑ)
    (Mc := su2DialM a_ker κ₀ ϑ bP bL b₂P b₂L e₁ e₂ r_in)
    (N := 164 * (2 * (r_in : ℝ) + 3) ^ 4) (N' := 100 * (2 * (r_in : ℝ) + 3) ^ 4) 2 4 4 hk hκs
    hℓ0 hℓ hθ0 hθ1 hϑ0.le hϑ1 hG.le hU.le hU₂.le hB.le hD.le (by positivity) (by positivity)
    hσ0 hσs hμ.le
  refine ⟨su2FadingRate a_ker, ϑ, (μ - 1) * su2DialG a_ker κ₀ R,
    Real.sqrt (μ ^ 2 * κ) * su2DialU a_ker κ₀ R bP bL e₁,
    Real.sqrt (μ ^ 2 * κ) * su2DialU2 a_ker κ₀ R bP bL b₂P b₂L e₁ e₂,
    su2DialB a_ker κ₀ bP bL e₁, (μ - 1) * su2DialD a_ker κ₀ R ϑ bP bL e₁ r_in,
    ((defIndex hNf z₀ r_in M H).card : ℝ) * ((μ - 1) * su2DialG a_ker κ₀ R *
      (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        (R / Real.sqrt (μ ^ 2 * κ)))),
    (μ - 1) * su2DialD a_ker κ₀ R ϑ bP bL e₁ r_in *
      (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        (R / Real.sqrt (μ ^ 2 * κ))),
    (μ - 1) * ((Real.sqrt κ)⁻¹ * su2DialM a_ker κ₀ ϑ bP bL b₂P b₂L e₁ e₂ r_in),
    164 * (2 * (r_in : ℝ) + 3) ^ 4, 100 * (2 * (r_in : ℝ) + 3) ^ 4,
    fun s' hs' ↦ frameCurve_cleanSharpExterior su2L hNf z₀ r_in M H Bg W_out Vc hF ha0 ha1 h4β
      hr hrr hrp hra hc1 hc2 hc3 hs',
    hθ0, hθ1, hθθ, hϑ0, hϑ1, mul_pos hμ1' hG, mul_pos hs0 hU, mul_pos hs0 hU₂, hB,
    mul_pos hμ1' hD, by positivity, by positivity,
    fun s' hs' ↦ su2_abs_famDefect_le_of_frameCurve hNf z₀ r_in M H Bg W_out Vc hF hκ0 haκ
      hμ.le hμ2 hr hRr8 hboxR hra hra4 hs' g1 g2 g3 (mul_nonneg hμ1 hG.le),
    fun s' τ hτ _ hsτ ↦ su2_localStepData_of_frameCurve hNf z₀ r_in M H Bg W_out Vc hF hκ0
      haκ hμ.le hμ2 hr hRr8 hboxR hra hra4 hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3
      hsm4 hτ hsτ g1 g2 g3 u1 u2 b1 b2 v1 v2 (mul_nonneg hμ1 hD.le) hd hmm, ?_⟩
  refine (mul_le_mul_of_nonneg_right hLS (sq_nonneg t)).trans (le_of_eq ?_)
  unfold su2StepLawConst
  ring

set_option maxHeartbeats 800000 in
-- The statement of the law in the dial of root 2216 is unified with the statement at the
-- index sets of the terms of SU(2); the elaboration exceeds the default limit.
/-- **THE LAW IN THE DIAL OF THE CHART POTENTIALS OF SU(2) ALONG A CURVE OF EXACT FRAMES.**
    There is one `r_0 > 0`, below the radius of the Haar chart and at most `1 / 100`, such
    that for every pair of lattices, every punctured ring group and every curve of exact
    frames with moves of the first order (`FrameCurve`): if `0 < a_ker ≤ 1`, `a_ker κ₀ ≥ 4`,
    the gauges of the moves over the half length `t` are small, the box `R` satisfies
    `8 sqrt m R ≤ sqrt κ₀ / 161280` and the three inequalities of a clean exterior at the
    radius `R / sqrt κ₀`, and the constant `dialSupConst` at the three frames `-t`, `0`, `t`
    is at most `K` with `(μ₀ - 1) K ≤ 1 / 8` for a dilation `1 < μ₀ ≤ 2`, then the second
    difference in the dial of the three regional potential families at `-t`, `0`, `t` has a
    limit, within `μ₀ su2StepLawConst / sqrt κ` of its value at every `κ ≥ κ₀`, with the same
    bound between two dials. -/
theorem su2_lawInTheDial_of_frameCurve :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ μ₀ R K t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 1 < μ₀ → μ₀ ≤ 2 → 0 < R → 0 ≤ K →
        (μ₀ - 1) * K ≤ 1 / 8 → 0 ≤ t → 0 ≤ rp → 0 ≤ ra → 0 < ϑ → ϑ < 1 →
        0 < bP → 0 < bL → 0 < b₂P → 0 < b₂L → 0 ≤ e₁ → 0 ≤ e₂ →
        16 * (t * bP) ≤ 1 → 8 * (t ^ 2 * b₂P) ≤ 1 →
        8 * (t * bL) ≤ radBallDbl su2d → 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d →
        8 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 * Real.sqrt κ₀ →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) + rp + ra ≤
          a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤
          cleanCollarPathRadius su2L →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          dialSupConst su2L Nc Nf
            (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
              (Bg s) W_out))
            (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
            (fun ℓ ↦ carrierOnto su2L (Vc s ℓ)) a_ker su2BracketConst κ₀
            (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) (1 / 161280) ≤ K) →
        (∃ Gl : ℝ,
          Filter.Tendsto
            (natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
              R
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t))) Filter.atTop (nhds Gl) ∧
          ∀ κ : ℝ, κ₀ ≤ κ →
            |Gl - natFreeSecondDiffFam
                (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg (-t)) W_out (Vc (-t)))
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg 0) W_out (Vc 0))
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg t) W_out (Vc t)) κ| ≤
              μ₀ * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ) ∧
        ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ →
          |natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ₁ -
            natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
              R
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ| ≤
            μ₀ * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ -
              μ₀ * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in /
                Real.sqrt κ₁ := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hmain⟩ :=
    lawInTheDial_of_localStepData_countable su2L su2_sharpChartConvexity su2_dialBracketLaw
      su2BracketConst_nonneg
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ μ₀ R K t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc hF
    ha0 ha1 h4 hμ₀ hμ₀2 hR hK hK8 ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3
    hsm4 hbox hc1 hc2 hc3 hKs
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have habs3 : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → |s| ≤ t := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [abs_neg, abs_of_nonneg ht]
    · rw [abs_zero]
      exact ht
    · rw [abs_of_nonneg ht]
  have hrb : (1 / 161280 : ℝ) ≤ radBall su2d := by
    rw [radBall_su2]
    norm_num
  exact hmain (A := su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in) (B := 0)
    (c₀ := 1 / 161280) (r_plaq := rp) (r_align := ra) (w := 2) (P := 4) (P' := 4) hNf z₀ r_in
    M H Bg W_out Vc (defIndex hNf z₀ r_in M H) (potIndex hNf z₀ r_in M H) hκ₀0 hμ₀ hμ₀2 hR
    (su2StepLawConst_nonneg r_in ha0 hκ₀0 hR hϑ0.le hϑ1 hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂)
    le_rfl hK hK8 ht (by norm_num) (by norm_num) hrb hbox
    (fun s hs ↦ hF.locmin s (habs3 s hs)) hKs
    (fun κ μ hκ hμ hμ' ↦ su2_stepData_in_the_dial hNf z₀ r_in M H Bg W_out Vc hF ha0 ha1 h4
      hR hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hbox hc1 hc2 hc3 hκ hμ
      (hμ'.trans hμ₀2))

set_option maxHeartbeats 800000 in
-- The statement of the law above is unified at a dilation chosen in the proof; the
-- elaboration exceeds the default limit.
/-- **THE LAW IN THE DIAL OF THE CHART POTENTIALS OF SU(2) ALONG A CURVE OF EXACT FRAMES, WITH
    NO HYPOTHESIS ON THE SUPREMUM OF THE DEFECT.** Under the hypotheses of
    `su2_lawInTheDial_of_frameCurve` on the curve, the gauges of the moves, the box and the
    collar: the second difference in the dial of the three regional potential families at
    `-t`, `0`, `t` has a limit, within `2 su2StepLawConst / sqrt κ` of its value at every
    `κ ≥ κ₀`, with the same bound between two dials. In the proof the bound `K` of
    `dialSupConst` is the greatest of zero and its three values and the dilation is
    `1 + 1 / (8 (K + 1))`: they do not enter the rate. -/
theorem su2_lawInTheDial_of_frameCurve_rate_two :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 0 < R →
        0 ≤ t → 0 ≤ rp → 0 ≤ ra → 0 < ϑ → ϑ < 1 →
        0 < bP → 0 < bL → 0 < b₂P → 0 < b₂L → 0 ≤ e₁ → 0 ≤ e₂ →
        16 * (t * bP) ≤ 1 → 8 * (t ^ 2 * b₂P) ≤ 1 →
        8 * (t * bL) ≤ radBallDbl su2d → 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d →
        8 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 * Real.sqrt κ₀ →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) + rp + ra ≤
          a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤
          cleanCollarPathRadius su2L →
        (∃ Gl : ℝ,
          Filter.Tendsto
            (natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
              R
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t))) Filter.atTop (nhds Gl) ∧
          ∀ κ : ℝ, κ₀ ≤ κ →
            |Gl - natFreeSecondDiffFam
                (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg (-t)) W_out (Vc (-t)))
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg 0) W_out (Vc 0))
                (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg t) W_out (Vc t)) κ| ≤
              2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ) ∧
        ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ →
          |natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ₁ -
            natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
              R
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ| ≤
            2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ -
              2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in /
                Real.sqrt κ₁ := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hmain⟩ := su2_lawInTheDial_of_frameCurve
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc hF ha0
    ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hbox hc1 hc2
    hc3
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, ∀ s : ℝ, d s =
      dialSupConst su2L Nc Nf
        (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          (Bg s) W_out))
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
        (fun ℓ ↦ carrierOnto su2L (Vc s ℓ)) a_ker su2BracketConst κ₀
        (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) (1 / 161280) :=
    ⟨fun s ↦ dialSupConst su2L Nc Nf
        (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          (Bg s) W_out))
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
        (fun ℓ ↦ carrierOnto su2L (Vc s ℓ)) a_ker su2BracketConst κ₀
        (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) (1 / 161280), fun _ ↦ rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max 0 (max (d (-t)) (max (d 0) (d t))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact le_max_left _ _
  have hK1 : 0 < 8 * (K + 1) := by linarith only [hK0]
  have hp : 0 < 1 / (8 * (K + 1)) := one_div_pos.mpr hK1
  have hμ₀ : 1 < 1 + 1 / (8 * (K + 1)) := by linarith only [hp]
  have hμ₀2 : 1 + 1 / (8 * (K + 1)) ≤ 2 := by
    have h : 1 / (8 * (K + 1)) ≤ 1 := by
      rw [div_le_one hK1]
      linarith only [hK0]
    linarith only [h]
  have hK8 : (1 + 1 / (8 * (K + 1)) - 1) * K ≤ 1 / 8 := by
    have e : (1 + 1 / (8 * (K + 1)) - 1) * K = K / (8 * (K + 1)) := by ring
    rw [e, div_le_iff₀ hK1]
    linarith only [hK0]
  obtain ⟨⟨Gl, hlim, hrate⟩, hcauchy⟩ := hmain hNf z₀ r_in M H
    (μ₀ := 1 + 1 / (8 * (K + 1))) (K := K) Bg W_out Vc hF ha0 ha1 h4 hμ₀ hμ₀2 hR hK0 hK8 ht hrp
    hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hbox hc1 hc2 hc3
    (fun s hs ↦ by
      rw [← hd s, hKdef]
      rcases hs with h | h | h
      · rw [h]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [h]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · rw [h]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := su2StepLawConst_nonneg (t := t) r_in ha0 hκ₀0 hR hϑ0.le hϑ1 hbP.le hbL.le hb₂P.le
    hb₂L.le he₁ he₂
  refine ⟨⟨Gl, hlim, fun κ hκ ↦ (hrate κ hκ).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hμ₀2 hA) (Real.sqrt_nonneg κ))⟩,
    fun κ κ₁ hκ hκ₁ ↦ (hcauchy κ κ₁ hκ hκ₁).trans ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀0 hκ
  have h1 : 1 / Real.sqrt κ₁ ≤ 1 / Real.sqrt κ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hκ0) (Real.sqrt_le_sqrt hκ₁)
  have e : ∀ c : ℝ,
      c * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ -
        c * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ₁ =
      c * (su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in *
        (1 / Real.sqrt κ - 1 / Real.sqrt κ₁)) := fun c ↦ by ring
  rw [e, e]
  exact mul_le_mul_of_nonneg_right hμ₀2 (mul_nonneg hA (sub_nonneg.mpr h1))

end SU2

end

end Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
