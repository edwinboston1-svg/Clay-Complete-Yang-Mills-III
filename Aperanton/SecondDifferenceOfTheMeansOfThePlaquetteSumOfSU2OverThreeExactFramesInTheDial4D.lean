/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawAndStiffnessInTheDialOfSU2WithAConstantFreeOfTheFirstDial4D

/-!
# The second difference of the means of the plaquette sum of SU(2) over three exact frames

Namespace
`Aperanton.SecondDifferenceOfTheMeansOfThePlaquetteSumOfSU2OverThreeExactFramesInTheDial4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The plaquette function of the chart field as the real part of the trace of a word of the
complex chart (root 2170) and its doubled word over frames (roots 2170, 2173); the local data
of a step of a curve from the terms of three frames (root 2200); the potential side of a step
of a curve of exact frames of SU(2) (root 2214); the second difference of three means from the
local data of a step (root 2164); the scaling of the constants of a step in the dial (root
2221); `FrameCurve` (root 2205); the constants of the dial one of root 2228.

## What it proves

1. `plaqCentred`: the plaquette function at the chart field less its value at the centre of
   the chart. `plaqCentred_eq_re`, `plaqCentred_moved_sub`, `plaqCentred_moved_add_sub_two`:
   it is the real part of the trace of the word less its value at the centre; its change
   between two frames and its second difference over three frames are the same functional of
   the first and second differences over frames of the doubled word.
2. `abs_plaqCentred_line`, `abs_plaqCentred_moved_sub_line`,
   `abs_plaqCentred_moved_add_sub_two_le`, and on the regional chart
   `lipOnBox_plaqCentred_embed` (constant `plaqDblBound / R / (2 r)`),
   `lipOnBox_plaqCentred_moved_sub_embed` (`8 plaqDblBound a / R / (2 r)`),
   `abs_plaqCentred_moved_add_sub_two_embed_le`
   (`2 (8 plaqDblBound a₂ + 256 plaqDblBound a ^ 2) / R`).
3. `plaq_val_move`, `plaqValue_step_of_frameCurve`: along a curve of exact frames the changes
   of the centred plaquette functions are Lipschitz with `τ` times a weight that falls with the
   shell, and their second differences are at most `τ ^ 2` times such a weight on the box.
4. `ringPlaqCentred` (the sum over the plaquettes of the ring), `shellTerms_plaqCentred`,
   `su2_localStepData_plaqValue_of_frameCurve`: THE LOCAL DATA OF A STEP for the chart
   potentials of SU(2) and the centred plaquette sum of the ring.
5. `su2PlaqMeanConst`, `su2_abs_meanSecondDiff3_plaqSum_le`: THE SECOND DIFFERENCE OVER THREE
   EXACT FRAMES OF THE BOX MEANS OF THE CENTRED PLAQUETTE SUM. There is one `r_0` such that for
   every curve of exact frames of SU(2) under the hypotheses of the law in the dial of root
   2228 and every dial `κ ≥ κ₀`, on the box of the radius `R / sqrt κ`:
   `|meanSecondDiff3 … | ≤ su2PlaqMeanConst t ^ 2 / sqrt κ`. The means of the plaquette sums
   at the three frames therefore have a second difference within that bound of the second
   difference of the plaquette sums of the three frames themselves.

## The constant at the values its hypotheses force

`su2PlaqMeanConst` is `localStepConst` at the rates `su2ModulusRate`, `su2CrossRate`,
`su2FadingRate`, the Lipschitz constant `plaqDblBound / (2 c R) + 1` of a plaquette term, the
constants of the dial one of the potential (`su2RayDialU`, `su2RayDialU2`, `su2RayDialB`) and
the two sums over the shells of the weights of the moves. It holds no dial and no number of
shells. Its leading part is `(1 + q ^ 2) / (su2ModulusRate θ ^ 5)` with `q` the ratio of the
cross rate to the modulus rate: of the order `10 ^ 31 / a_ker ^ 3` over `θ ^ 5`, the same
factor as in `su2RayLawConst`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the answer of the plaquette sum of a region to the coarse field at a fixed
width of the kernel (the stiff clause of root 971; part (b) of the rung theorem): statement 5
is that answer on the boxes of the fluctuations, the fine classical value up to
`su2PlaqMeanConst t ^ 2 / sqrt κ`. With root 2253 (the slope along the ray is the slope in the
coupling less `a_ker` times the second difference of the mean of the dial observable of the
kernel) it bounds the answer by the classical stiffness of the whole exponent as soon as the
strain of the kernel at the frames has a second difference above that bound.

## Domain of the theorems

1 to 4 (but the potential side): every compact connected simple Lie group of the library,
every pair of lattices `Nf = 2 Nc`, every punctured ring group. 4 (the local data), 5: SU(2).
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheMeansOfThePlaquetteSumOfSU2OverThreeExactFramesInTheDial4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The centred plaquette function over frames -/

/-- The plaquette function at the chart field less its value at the centre of the chart. -/
def plaqCentred (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) -
    matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p)

theorem plaqCentred_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) : plaqCentred L Nc Nf V_bg p 0 = 0 := by
  unfold plaqCentred
  exact sub_self _

/-- The centred plaquette function is the real part of the trace of the word of the plaquette
    less its value at the centre of the chart. -/
theorem plaqCentred_eq_re (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqCentred L Nc Nf V_bg p x =
      (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ)) -
        chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).re := by
  have w2 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg x p
  have w3 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg 0 p
  rw [ofReal_zero_chart] at w3
  unfold plaqCentred
  rw [Complex.sub_re, w2, w3]

/-- The centred plaquette function reads the slices of the four links of the plaquette. -/
theorem plaqCentred_congr_of_slices (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : ∀ w : NonTreeLink4D Nc Nf, OnPlaquette p w.1 →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    plaqCentred L Nc Nf V_bg p y = plaqCentred L Nc Nf V_bg p y' := by
  unfold plaqCentred
  rw [plaquetteHolonomy4D_chartField_congr L Nc Nf V_bg p y y' h]

/-- **The change between two frames of the centred plaquette function.** -/
theorem plaqCentred_moved_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p x -
        plaqCentred L Nc Nf V_bg p x =
      (frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dv i : ℂ))
          (fun i ↦ (x i : ℂ)) -
        frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dv i : ℂ))
          0).re := by
  rw [plaqCentred_eq_re, plaqCentred_eq_re]
  unfold frameDiff
  rw [chartWordTrace_plaqLetters_moved, chartWordTrace_plaqLetters_moved,
    chartWordTrace_dblPlaqLetters_zero, chartWordTrace_dblPlaqLetters_zero]
  simp only [Complex.sub_re]
  ring

/-- **The second difference over three frames of the centred plaquette function.** -/
theorem plaqCentred_moved_add_sub_two (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dp dm x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p x +
        plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p x -
        2 * plaqCentred L Nc Nf V_bg p x =
      (frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dp i : ℂ))
          (fun i ↦ (dm i : ℂ)) (fun i ↦ (x i : ℂ)) -
        frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dp i : ℂ))
          (fun i ↦ (dm i : ℂ)) 0).re := by
  have e2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z ↦ by
    have e3 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [e3, Complex.re_ofReal_mul]
  rw [plaqCentred_eq_re, plaqCentred_eq_re, plaqCentred_eq_re]
  unfold frameDiff2
  rw [chartWordTrace_plaqLetters_moved, chartWordTrace_plaqLetters_moved,
    chartWordTrace_plaqLetters_moved, chartWordTrace_plaqLetters_moved,
    chartWordTrace_dblPlaqLetters_zero, chartWordTrace_dblPlaqLetters_zero]
  simp only [Complex.sub_re, Complex.add_re, e2]
  ring

/-- The trace of the word of a plaquette is a term on the ball `plaqGauge ≤ 1 / 2`, at most
    `plaqDblBound`. -/
theorem plaqTrace_ball (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) :
    (∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p y ≤ 1 / 2 →
        DifferentiableAt ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) y) ∧
      ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p y ≤ 1 / 2 →
        ‖chartWordTrace (plaqLetters L Nc Nf V_bg p) y‖ ≤ plaqDblBound L := by
  refine ⟨fun y _ ↦ (differentiable_chartWordTrace _) y, fun y hy ↦ ?_⟩
  rw [← chartWordTrace_dblPlaqLetters_zero L Nc Nf V_bg p y]
  exact norm_dblPlaqTrace_le L Nc Nf V_bg p 0 y
    (by rw [gauge_zero (plaqGauge_smul L Nc Nf p), zero_add]; exact hy)

/-! ## Section 2. The bounds along lines and on the boxes -/

/-- **The real part of a term along a line of real chart vectors.** For a term differentiable
    and at most `M` on the ball `plaqGauge ≤ r₁`: the change of its real part along a line of
    two boxes is at most `2 (M / R) / ρ`. -/
theorem abs_re_sub_line_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf)
    {F : (Fin (blockFibreDim L Nc Nf) → ℂ) → ℂ} {r₁ M R ρ r s : ℝ}
    (hF : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p y ≤ r₁ →
      DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p y ≤ r₁ → ‖F y‖ ≤ M)
    (hR : 1 ≤ R) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ r₁)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(F (fun i ↦ (((x + u) i : ℝ) : ℂ)) - F (fun i ↦ (x i : ℂ))).re| ≤ 2 * (M / R) / ρ := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hρ0 : 0 ≤ ρ := by linarith only [hρ]
  have hgx := plaqGauge_ofReal_le L Nc Nf p hr0 x hx
  have hgu := plaqGauge_ofReal_le L Nc Nf p hs0 u hu
  have hA0 : 0 ≤ 4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hr0)
  have h1 : R * ρ * plaqGauge L Nc Nf p (fun i ↦ (u i : ℂ)) ≤
      R * ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) :=
    mul_le_mul_of_nonneg_left hgu (mul_nonneg hR0 hρ0)
  have h2 : 4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤
      R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) := le_mul_of_one_le_left hA0 hR
  have hxu : plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) +
      R * ρ * plaqGauge L Nc Nf p (fun i ↦ (u i : ℂ)) ≤ r₁ := by
    have e : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
        ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) =
        R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) +
          R * ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) := by ring
    rw [e] at hRr
    linarith only [hgx, h1, h2, hRr]
  have hρ' : 2 ≤ R * ρ := by nlinarith only [hR, hρ]
  have key := norm_sub_le_of_gauge (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p)
    (plaqGauge_add_le L Nc Nf p) hF hM hρ' (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ)) hxu
  rw [ofReal_add_chart]
  refine (Complex.abs_re_le_norm _).trans (key.trans (le_of_eq ?_))
  rw [mul_div_assoc', div_div]

/-- **The centred plaquette function along a line.** -/
theorem abs_plaqCentred_line (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) {R ρ r s : ℝ} (hR : 1 ≤ R) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 4)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |plaqCentred L Nc Nf V_bg p (x + u) - plaqCentred L Nc Nf V_bg p x| ≤
      2 * (plaqDblBound L / R) / ρ := by
  obtain ⟨hF, hM⟩ := plaqTrace_ball L Nc Nf V_bg p
  have key := abs_re_sub_line_le L Nc Nf p hF hM hR hρ hr0 hs0
    (hRr.trans (by norm_num)) x u hx hu
  rw [plaqCentred_eq_re, plaqCentred_eq_re, ← Complex.sub_re, sub_sub_sub_cancel_right]
  exact key

/-- **The change between two frames of the centred plaquette function along a line.** -/
theorem abs_plaqCentred_moved_sub_line (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a R ρ r s : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hR : 1 ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 4)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p (x + u) -
          plaqCentred L Nc Nf V_bg p (x + u)) -
        (plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p x -
          plaqCentred L Nc Nf V_bg p x)| ≤
      2 * (8 * plaqDblBound L * a / R) / ρ := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff_ball L Nc Nf V_bg p ha ha8 dv hd
  have key := abs_re_sub_line_le L Nc Nf p hF hM hR hρ hr0 hs0 hRr x u hx hu
  rw [plaqCentred_moved_sub, plaqCentred_moved_sub, ← Complex.sub_re,
    sub_sub_sub_cancel_right]
  exact key

/-- **The second difference over three frames of the centred plaquette function at a point of
    the box.** -/
theorem abs_plaqCentred_moved_add_sub_two_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a a₂ R r : ℝ} (ha : 0 < a)
    (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂) (ha₂8 : 8 * a₂ ≤ 1)
    (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hR : 2 ≤ R)
    (hr0 : 0 ≤ r) (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p x +
          plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p x -
        2 * plaqCentred L Nc Nf V_bg p x| ≤
      2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) / R := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff2_ball L Nc Nf V_bg p ha ha16 ha₂ ha₂8 dp dm hdp hdm hsum
  have hgx := plaqGauge_ofReal_le L Nc Nf p hr0 x hx
  have hxv : plaqGauge L Nc Nf p (0 : Fin (blockFibreDim L Nc Nf) → ℂ) +
      R * plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) ≤ 1 / 4 := by
    rw [gauge_zero (plaqGauge_smul L Nc Nf p), zero_add]
    exact (mul_le_mul_of_nonneg_left hgx (by linarith only [hR])).trans hRr
  have key := norm_sub_le_of_gauge (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p)
    (plaqGauge_add_le L Nc Nf p) hF hM hR 0 (fun i ↦ (x i : ℂ)) hxv
  rw [zero_add] at key
  rw [plaqCentred_moved_add_sub_two]
  exact (Complex.abs_re_le_norm _).trans key

/-- The centred plaquette function at the centre of the regional chart is zero. -/
theorem plaqCentred_embed_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    plaqCentred L Nc Nf V_bg p
      (embedRegChartVec L hNf Λ (0 : Fin (regBlockFibreDim L hNf Λ) → ℝ)) = 0 := by
  have h0 : embedRegChartVec L hNf Λ (0 : Fin (regBlockFibreDim L hNf Λ) → ℝ) = 0 := by
    obtain ⟨-, -, hsmul, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
    have h1 := hsmul 0 0
    rw [zero_smul, zero_smul] at h1
    exact h1
  rw [h0, plaqCentred_zero]

/-- The centred plaquette function is continuous on the regional chart. -/
theorem continuous_plaqCentred_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      plaqCentred L Nc Nf V_bg p (embedRegChartVec L hNf Λ x) := by
  obtain ⟨hemb, -, -, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hWc := (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p)).continuous
  have hc : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      (fun i ↦ (y i : ℂ) : Fin (blockFibreDim L Nc Nf) → ℂ) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hreal : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      plaqCentred L Nc Nf V_bg p y := by
    have e : (fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦ plaqCentred L Nc Nf V_bg p y) =
        fun y ↦ (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (y i : ℂ)) -
          chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).re := by
      funext y
      exact plaqCentred_eq_re L Nc Nf V_bg p y
    rw [e]
    exact Complex.continuous_re.comp ((hWc.comp hc).sub continuous_const)
  exact hreal.comp hemb

/-- On the regional chart of a punctured ring group the centred plaquette function reads the
    three shells from the shell of the plaquette on. -/
theorem readsShells_plaqCentred (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    ReadsShells L hNf z₀ r_in M H (plaqShell hNf z₀ r_in p) (plaqShell hNf z₀ r_in p + 2)
      (fun x ↦ plaqCentred L Nc Nf V_bg p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  intro x x' h
  refine regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H)
    (plaqCentred L Nc Nf V_bg p) (fun w ↦ OnPlaquette p w.1)
    (fun y y' hy ↦ plaqCentred_congr_of_slices L Nc Nf V_bg p y y' hy) x x'
    fun u hu r ↦ ?_
  obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
  have hnear := onPlaquette_blockDist_near hNf z₀ p u.1.1 hu
  refine h u ?_ ?_ r
  · unfold plaqShell
    omega
  · unfold plaqShell
    omega

/-- **THE LIPSCHITZ CONSTANT OF THE CENTRED PLAQUETTE FUNCTION ON THE REGIONAL BOX.** -/
theorem lipOnBox_plaqCentred_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {R r : ℝ} (hR : 2 ≤ R)
    (hr : 0 < r) (hRr : R * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ plaqCentred L Nc Nf V_bg p (embedRegChartVec L hNf Λ x))
      (plaqDblBound L / R / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  exact lipOnBox_embed_of_line_bound L hNf Λ hr (div_nonneg (plaqDblBound_nonneg L) hR0)
    (τ := fun y ↦ plaqCentred L Nc Nf V_bg p y)
    fun ρ s hρ hs hρs y v hy hv _ ↦
      abs_plaqCentred_line L Nc Nf V_bg p (by linarith only [hR]) hρ hr.le hs
        (plaq_line_radius_le (Real.sqrt_nonneg _) hR0 hρs hRr) y v hy hv

/-- **THE LIPSCHITZ CONSTANT OF THE CHANGE OF THE CENTRED PLAQUETTE FUNCTION BETWEEN TWO
    FRAMES.** -/
theorem lipOnBox_plaqCentred_moved_sub_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a R r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hR : 2 ≤ R) (hr : 0 < r)
    (hRr : R * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p
          (embedRegChartVec L hNf Λ x) -
        plaqCentred L Nc Nf V_bg p (embedRegChartVec L hNf Λ x))
      (8 * plaqDblBound L * a / R / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hBd : 0 ≤ 8 * plaqDblBound L * a / R :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (plaqDblBound_nonneg L)) ha.le) hR0
  exact lipOnBox_embed_of_line_bound L hNf Λ hr hBd
    (τ := fun y ↦ plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p y -
      plaqCentred L Nc Nf V_bg p y)
    fun ρ s hρ hs hρs y v hy hv _ ↦
      abs_plaqCentred_moved_sub_line L Nc Nf V_bg p ha ha8 dv hd (by linarith only [hR]) hρ
        hr.le hs (plaq_line_radius_le (Real.sqrt_nonneg _) hR0 hρs hRr) y v hy hv

/-- **The second difference over three frames of the centred plaquette function on the
    regional box.** -/
theorem abs_plaqCentred_moved_add_sub_two_embed_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a a₂ R r : ℝ} (ha : 0 < a)
    (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂) (ha₂8 : 8 * a₂ ≤ 1)
    (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hR : 2 ≤ R)
    (hr0 : 0 ≤ r) (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p
            (embedRegChartVec L hNf Λ x) +
          plaqCentred L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p
            (embedRegChartVec L hNf Λ x) -
        2 * plaqCentred L Nc Nf V_bg p (embedRegChartVec L hNf Λ x)| ≤
      2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) / R := by
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  exact abs_plaqCentred_moved_add_sub_two_le L Nc Nf V_bg p ha ha16 ha₂ ha₂8 dp dm hdp hdm
    hsum hR hr0 hRr _ fun j ↦ abs_le.mpr (hbox hr0 x hx j)

/-- The centred plaquette function is at most `2 plaqDblBound` on the regional box. -/
theorem abs_plaqCentred_embed_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : 4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |plaqCentred L Nc Nf V_bg p (embedRegChartVec L hNf Λ x)| ≤ 2 * plaqDblBound L := by
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  obtain ⟨-, hM⟩ := plaqTrace_ball L Nc Nf V_bg p
  have hg := plaqGauge_ofReal_le L Nc Nf p hr0 (embedRegChartVec L hNf Λ x)
    (fun j ↦ abs_le.mpr (hbox hr0 x hx j))
  have h1 := hM _ (hg.trans hr)
  have h0 := hM 0 (by rw [gauge_zero (plaqGauge_smul L Nc Nf p)]; norm_num)
  rw [plaqCentred_eq_re]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  linarith only [h1, h0]

/-! ## Section 3. The centred plaquette functions over the frames of a move -/

/-- **THE CENTRED PLAQUETTE FUNCTION OVER THE FRAMES OF A MOVE.** For fields `Vp`, `Vm` that
    are the chart fields of `V` at chart vectors `dp`, `dm` whose plaquette gauges at `p` are
    at most `τ (bP θ)`, with a sum of at most `τ ^ 2 (b₂P θ)`: the changes of the centred
    plaquette function are Lipschitz with `τ (4 plaqDblBound bP / (Rr r) θ)`, and its second
    difference is at most `τ ^ 2 ((16 plaqDblBound b₂P + 512 plaqDblBound bP ^ 2) / Rr θ)`
    on the box. -/
theorem plaq_val_move (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V Vp Vm : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    {τ θ bP b₂P Rr r : ℝ} (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hVp : Vp = blockFibreGroupField L Nc Nf V dp)
    (hVm : Vm = blockFibreGroupField L Nc Nf V dm)
    (hτ : 0 < τ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hbP : 0 < bP) (hb₂P : 0 < b₂P)
    (hsm1 : 16 * (τ * bP) ≤ 1) (hsm2 : 8 * (τ ^ 2 * b₂P) ≤ 1)
    (hp : plaqGauge L Nc Nf p (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ τ * (bP * θ))
    (hm : plaqGauge L Nc Nf p (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ τ * (bP * θ))
    (h2 : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ τ ^ 2 * (b₂P * θ))
    (hRr : 2 ≤ Rr) (hr : 0 < r)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ plaqCentred L Nc Nf Vp p (embedRegChartVec L hNf Λ x) -
          plaqCentred L Nc Nf V p (embedRegChartVec L hNf Λ x))
        (τ * (4 * plaqDblBound L * bP / (Rr * r) * θ)) ∧
      LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ plaqCentred L Nc Nf Vm p (embedRegChartVec L hNf Λ x) -
          plaqCentred L Nc Nf V p (embedRegChartVec L hNf Λ x))
        (τ * (4 * plaqDblBound L * bP / (Rr * r) * θ)) ∧
      ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |plaqCentred L Nc Nf Vp p (embedRegChartVec L hNf Λ x) +
            plaqCentred L Nc Nf Vm p (embedRegChartVec L hNf Λ x) -
          2 * plaqCentred L Nc Nf V p (embedRegChartVec L hNf Λ x)| ≤
          τ ^ 2 * ((16 * plaqDblBound L * b₂P + 512 * plaqDblBound L * bP ^ 2) / Rr * θ) := by
  subst hVp hVm
  have hPd := plaqDblBound_nonneg L
  have hθτ : τ * (bP * θ) ≤ τ * bP :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hbP.le hθ1) hτ.le
  have hθτ2 : τ ^ 2 * (b₂P * θ) ≤ τ ^ 2 * b₂P :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb₂P.le hθ1) (sq_nonneg τ)
  have ha : 0 < τ * (bP * θ) := mul_pos hτ (mul_pos hbP hθ0)
  have ha₂ : 0 < τ ^ 2 * (b₂P * θ) := mul_pos (pow_pos hτ 2) (mul_pos hb₂P hθ0)
  have ha16 : 16 * (τ * (bP * θ)) ≤ 1 := by linarith only [hθτ, hsm1]
  have ha8 : 8 * (τ * (bP * θ)) ≤ 1 := by linarith only [ha16, ha]
  have ha₂8 : 8 * (τ ^ 2 * (b₂P * θ)) ≤ 1 := by linarith only [hθτ2, hsm2]
  have hRr0 : 0 < Rr := by linarith only [hRr]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hbox4 : Rr * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0.le).trans hbox
  have hc1 : 8 * plaqDblBound L * (τ * (bP * θ)) / Rr / (2 * r) =
      τ * (4 * plaqDblBound L * bP / (Rr * r) * θ) := by ring
  have h1 := lipOnBox_plaqCentred_moved_sub_embed L hNf Λ V p ha ha8 dp hp hRr hr hbox
  have h1m := lipOnBox_plaqCentred_moved_sub_embed L hNf Λ V p ha ha8 dm hm hRr hr hbox
  refine ⟨LipOnBox.mono h1 (le_of_eq hc1), LipOnBox.mono h1m (le_of_eq hc1), fun x hx ↦ ?_⟩
  have h3 := abs_plaqCentred_moved_add_sub_two_embed_le L hNf Λ V p ha ha16 ha₂ ha₂8 dp dm hp
    hm h2 hRr hr.le hbox4 x hx
  refine h3.trans ?_
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith only [hθ0, hθ1]
  have h5 : 512 * plaqDblBound L * bP ^ 2 * τ ^ 2 * θ ^ 2 ≤
      512 * plaqDblBound L * bP ^ 2 * τ ^ 2 * θ :=
    mul_le_mul_of_nonneg_left hθ2
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPd) (sq_nonneg bP)) (sq_nonneg τ))
  have hstep : 2 * (8 * plaqDblBound L * (τ ^ 2 * (b₂P * θ)) +
      256 * plaqDblBound L * (τ * (bP * θ)) ^ 2) ≤
      τ ^ 2 * ((16 * plaqDblBound L * b₂P + 512 * plaqDblBound L * bP ^ 2) * θ) := by
    nlinarith only [h5]
  calc 2 * (8 * plaqDblBound L * (τ ^ 2 * (b₂P * θ)) +
        256 * plaqDblBound L * (τ * (bP * θ)) ^ 2) / Rr
      ≤ τ ^ 2 * ((16 * plaqDblBound L * b₂P + 512 * plaqDblBound L * bP ^ 2) * θ) / Rr :=
        div_le_div_of_nonneg_right hstep hRr0.le
    _ = τ ^ 2 * ((16 * plaqDblBound L * b₂P + 512 * plaqDblBound L * bP ^ 2) / Rr * θ) := by
        ring

/-- **THE CENTRED PLAQUETTE FUNCTIONS ALONG A STEP OF A CURVE OF EXACT FRAMES.** At a base
    point `s` and a step `τ > 0` with `|s| + τ ≤ t`, at every plaquette. -/
theorem plaqValue_step_of_frameCurve (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {a_ker r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ s τ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (Vc : ℝ → Link4D Nc → G)
    (hF : FrameCurve L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hr : 0 < r) (hRr : 2 ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hbP : 0 < bP) (hb₂P : 0 < b₂P)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hτ : 0 < τ) (hsτ : |s| + τ ≤ t) (p : Plaquette4D Nf) :
    LipOnBox (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ)) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
            plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
        (τ * (4 * plaqDblBound L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p)) ∧
      LipOnBox (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ)) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
            plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
        (τ * (4 * plaqDblBound L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p)) ∧
      ∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r) r) →
        |plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ)) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) +
            plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ)) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
          2 * plaqCentred L Nc Nf
              (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s) p
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)| ≤
          τ ^ 2 * ((16 * plaqDblBound L * b₂P + 512 * plaqDblBound L * bP ^ 2) / Rr *
            ϑ ^ plaqShell hNf z₀ r_in p) := by
  obtain ⟨dp, dm, eVp, eVm, hPp, hPm, hP2, -⟩ := hF.moves s τ hτ hsτ
  have hτt : τ ≤ t := by
    have h := abs_nonneg s
    linarith only [hsτ, h]
  have h1 : 16 * (τ * bP) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτt hbP.le
    linarith only [h, hsm1]
  have h2 : 8 * (τ ^ 2 * b₂P) ≤ 1 := by
    have hsq : τ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hτ.le hτt 2
    have h := mul_le_mul_of_nonneg_right hsq hb₂P.le
    linarith only [h, hsm2]
  exact plaq_val_move L hNf (puncturedAnnulus4D z₀ r_in M H)
    (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
    (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
    (frameField L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ)) p dp dm eVp eVm hτ
    (pow_pos hϑ0 _) (pow_le_one₀ hϑ0.le hϑ1) hbP hb₂P h1 h2 (hPp p) (hPm p) (hP2 p) hRr hr
    hbox

/-! ## Section 4. The centred plaquette sum of the ring and its family of terms -/

/-- The plaquette sum of the ring at the chart field, less its value at the centre of the
    chart. -/
def ringPlaqCentred (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    (V₀ : Link4D Nf → carrierRange L)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) : ℝ :=
  ∑ p ∈ ringPlaquettes hNf z₀ r_in M,
    plaqCentred L Nc Nf V₀ p (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)

theorem continuous_ringPlaqCentred (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V₀ : Link4D Nf → carrierRange L) :
    Continuous (ringPlaqCentred L hNf z₀ r_in M H V₀) := by
  change Continuous fun x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ ↦
    ∑ p ∈ ringPlaquettes hNf z₀ r_in M,
      plaqCentred L Nc Nf V₀ p (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)
  exact continuous_finsetSum _ fun p _ ↦
    continuous_plaqCentred_embed L hNf (puncturedAnnulus4D z₀ r_in M H) V₀ p

theorem abs_ringPlaqCentred_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V₀ : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : 4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 2)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |ringPlaqCentred L hNf z₀ r_in M H V₀ x| ≤
      ((ringPlaquettes hNf z₀ r_in M).card : ℝ) * (2 * plaqDblBound L) := by
  unfold ringPlaqCentred
  calc |∑ p ∈ ringPlaquettes hNf z₀ r_in M, plaqCentred L Nc Nf V₀ p
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)|
      ≤ ∑ p ∈ ringPlaquettes hNf z₀ r_in M, |plaqCentred L Nc Nf V₀ p
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ ringPlaquettes hNf z₀ r_in M, 2 * plaqDblBound L :=
        Finset.sum_le_sum fun p _ ↦
          abs_plaqCentred_embed_le L hNf (puncturedAnnulus4D z₀ r_in M H) V₀ p hr0 hr x hx
    _ = ((ringPlaquettes hNf z₀ r_in M).card : ℝ) * (2 * plaqDblBound L) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **THE CENTRED PLAQUETTE FUNCTIONS OF THE RING ARE A FAMILY OF LOCAL TERMS**, with the
    window `2`, the count `96 (2 r_in + 3) ^ 4` and the power `4`. -/
theorem shellTerms_plaqCentred (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V₀ : Link4D Nf → carrierRange L) :
    ShellTerms L hNf z₀ r_in M H 2 (ringPlaquettes hNf z₀ r_in M) (plaqShell hNf z₀ r_in)
      (fun p x ↦ plaqCentred L Nc Nf V₀ p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
      (96 * (2 * (r_in : ℝ) + 3) ^ 4) 4 := by
  refine ⟨fun p hp ↦ ⟨?_, continuous_plaqCentred_embed L hNf _ V₀ p,
    readsShells_plaqCentred L hNf z₀ r_in M H V₀ p⟩,
    fun k ↦ card_ringPlaquettes_shell_le hNf z₀ r_in M k⟩
  unfold ringPlaquettes at hp
  obtain ⟨-, -, h2⟩ := Finset.mem_filter.mp hp
  unfold plaqShell
  omega

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

set_option maxHeartbeats 800000 in
-- The statement joins the potential side of a step with the plaquette side at every index;
-- the elaboration at the three frames exceeds the default limit.
/-- **THE LOCAL DATA OF A STEP OF A CURVE OF EXACT FRAMES OF SU(2) FOR THE CENTRED PLAQUETTE
    SUM OF THE RING.** At a base point `s` and a step `τ > 0` with `|s| + τ ≤ t`, at the
    coupling `β` on the box of the radius `r`, with the constants of the potential `Lu`, `Lu₂`,
    `bu` and the constants `Lg`, `Lδ`, `m₂` of the plaquette functions. -/
theorem su2_localStepData_plaqValue_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker β r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lg Lu Lu₂ bu Lδ m₂ s τ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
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
    LocalStepData su2L hNf z₀ r_in M H r 2 (ringPlaquettes hNf z₀ r_in M)
      (potIndex hNf z₀ r_in M H)
      (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
        (a_ker * β) β (Bg s') W_out (Vc s'))
      (fun s' ↦ ringPlaqCentred su2L hNf z₀ r_in M H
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
  have hcδ0 : 0 ≤ 4 * plaqDblBound su2L * bP / (Rr * r) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPd) hbP.le) (mul_pos hRr0 hr).le
  have hmδ0 : 0 ≤ (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPd) hb₂P.le)
      (mul_nonneg (mul_nonneg (by norm_num) hPd) (sq_nonneg bP))) hRr0.le
  have hδsum : ∑ p ∈ ringPlaquettes hNf z₀ r_in M,
      4 * plaqDblBound su2L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p ≤ Lδ :=
    (sum_shell_weights_le (ringPlaquettes hNf z₀ r_in M) (plaqShell hNf z₀ r_in)
      (fun p ↦ 4 * plaqDblBound su2L * bP / (Rr * r) * ϑ ^ plaqShell hNf z₀ r_in p) hcδ0
      (by positivity) hϑ0.le hϑ1 (fun p _ ↦ le_rfl)
      (fun k ↦ card_ringPlaquettes_shell_le hNf z₀ r_in M k)).trans hLδ
  have h2sum : ∑ p ∈ ringPlaquettes hNf z₀ r_in M,
      (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr *
        ϑ ^ plaqShell hNf z₀ r_in p ≤ m₂ :=
    (sum_shell_weights_le (ringPlaquettes hNf z₀ r_in M) (plaqShell hNf z₀ r_in)
      (fun p ↦ (16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / Rr *
        ϑ ^ plaqShell hNf z₀ r_in p) hmδ0
      (by positivity) hϑ0.le hϑ1 (fun p _ ↦ le_rfl)
      (fun k ↦ card_ringPlaquettes_shell_le hNf z₀ r_in M k)).trans hm₂
  exact localStepData_of_frame_terms su2L hNf z₀ r_in M H (ringPlaquettes hNf z₀ r_in M)
    (potIndex hNf z₀ r_in M H)
    (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (a_ker * β) β (Bg s') W_out (Vc s'))
    (fun s' ↦ ringPlaqCentred su2L hNf z₀ r_in M H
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
    (shellTerms_plaqCentred su2L hNf z₀ r_in M H _)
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

/-- **The constant of the second difference of the means of the centred plaquette sum of
    SU(2)**: the constant of a step at the rates of SU(2), the Lipschitz constant of a
    plaquette function, the constants of the dial one of the potential and the two sums over
    the shells of the weights of the moves. It holds no dial and no number of shells. -/
def su2PlaqMeanConst (a_ker c R ϑ bP bL e₁ b₂P b₂L e₂ : ℝ) (r_in : ℕ) : ℝ :=
  localStepConst (su2ModulusRate a_ker) (su2CrossRate a_ker) (su2FadingRate a_ker) ϑ
    (plaqDblBound su2L / (2 * (c * R)) + 1)
    (su2RayDialU a_ker c R bP bL e₁) (su2RayDialU2 a_ker c R bP bL b₂P b₂L e₁ e₂)
    (su2RayDialB a_ker c bP bL e₁)
    (4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
      shellConst 4 ϑ + 1)
    ((16 * plaqDblBound su2L * b₂P + 512 * plaqDblBound su2L * bP ^ 2) / c *
      (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ)
    (96 * (2 * (r_in : ℝ) + 3) ^ 4) (100 * (2 * (r_in : ℝ) + 3) ^ 4) 2 4 4

end SU2

section Main

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

set_option maxHeartbeats 1600000 in
-- The statement of the second difference of three means of root 2164 is unified with the
-- local data at the index sets of SU(2) mapped into the natural numbers; the elaboration
-- exceeds the default limit.
/-- **THE SECOND DIFFERENCE OVER THREE EXACT FRAMES OF THE BOX MEANS OF THE CENTRED PLAQUETTE
    SUM OF SU(2), IN THE DIAL.** There is one `r_0 > 0`, below the radius of the Haar chart
    and at most `1 / 100`, such that for every pair of lattices, every punctured ring group
    and every curve of exact frames with moves of the first order (`FrameCurve`) under the
    hypotheses of the law in the dial of root 2228: at every dial `κ ≥ κ₀`, on the box of the
    radius `R / sqrt κ`, the second difference of the means of the centred plaquette sums of
    the ring at the frames `-t`, `0`, `t` under the chart laws at `-t`, `0`, `t` is at most
    `su2PlaqMeanConst t ^ 2 / sqrt κ`. -/
theorem su2_abs_meanSecondDiff3_plaqSum_le :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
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
              (ringPlaqCentred su2L hNf z₀ r_in M H
                (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (-t)))
              (ringPlaqCentred su2L hNf z₀ r_in M H
                (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out 0))
              (ringPlaqCentred su2L hNf z₀ r_in M H
                (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out t))| ≤
            su2PlaqMeanConst a_ker c R ϑ bP bL e₁ b₂P b₂L e₂ r_in * t ^ 2 / Real.sqrt κ := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hmain⟩ :=
    abs_meanSecondDiff3_le_of_localStepData (ι := ℕ) (ι' := ℕ) su2L su2_sharpChartConvexity
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc hF
    ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR
    hc1 hc2 hc3 κ hκ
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
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ) :=
    mul_nonneg hm hr.le
  have hsmall : 4 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ)) ≤ 1 / 2 := by
    have h1 : 20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ)) ≤
        c * Real.sqrt κ *
          (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ))) :=
      le_mul_of_one_le_left (by linarith only [hmr0]) (by linarith only [hRr8])
    rw [hboxe] at h1
    linarith only [h1, hcR, hmr0]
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
  have hS : 0 ≤ shellConst 4 ϑ := zero_le_one.trans hS1
  -- the bounds of the potential side of a step
  obtain ⟨-, -, -, u1, u2, b1, b2, v1, v2, -, -⟩ :=
    step_constants_in_the_dial (μ := 1) hσ2 hσ2 hT hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd
      hJ hm ha0 le_rfl (show (1 : ℝ) ≤ 2 by norm_num) hc hR hσ1 le_rfl
      (by linarith only [hσ0]) hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂ hnP hnL hS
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
      hcR0.le) hnP) hS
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
    (a := ((ringPlaquettes hNf z₀ r_in M).card : ℝ) * (2 * plaqDblBound su2L))
    (a₁ := (4 * plaqDblBound su2L * bP / (c * R) * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ + 1) *
      (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        (R / Real.sqrt κ)))
    (m₂ := (Real.sqrt κ)⁻¹ * ((16 * plaqDblBound su2L * b₂P +
      512 * plaqDblBound su2L * bP ^ 2) / c * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ))
    (N := 96 * (2 * (r_in : ℝ) + 3) ^ 4) (N' := 100 * (2 * (r_in : ℝ) + 3) ^ 4) (t := t)
    hNf z₀ r_in M H Bg W_out Vc
    (fun s' ↦ ringPlaqCentred su2L hNf z₀ r_in M H
      (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s'))
    ((ringPlaquettes hNf z₀ r_in M).map ⟨e, he⟩) ((potIndex hNf z₀ r_in M H).map ⟨e', he'⟩)
    ht
    (fun s' hs' ↦ frameCurve_cleanSharpExterior su2L hNf z₀ r_in M H Bg W_out Vc hF ha0 ha1
      h4κ hr hrr hrp hra hc1 hc2 hc3 hs')
    hθ0 hθ1 hθθ hϑ0 hϑ1 hGpos (mul_pos hσ0 hU) (mul_pos hσ0 hU₂) hB hDpos hnP
    (by positivity)
    (fun s' ↦ continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
      (Bg s') W_out (Vc s') κ)
    (fun s' ↦ continuous_ringPlaqCentred su2L hNf z₀ r_in M H _)
    (fun s' _ x hx ↦ abs_ringPlaqCentred_le su2L hNf z₀ r_in M H _ hr.le hsmall x
      (fun i ↦ hx i (Set.mem_univ i)))
    (fun s' τ hτ _ hsτ ↦ localStepData_map su2L hNf z₀ r_in M H ⟨e, he⟩ ⟨e', he'⟩
      (su2_localStepData_plaqValue_of_frameCurve hNf z₀ r_in M H Bg W_out Vc hF hκ0 haκ hr
        hRr2 hboxR hra hra4 hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ hsm1 hsm2 hsm3 hsm4 hτ hsτ u1 u2 b1
        b2 v1 v2 hLg hDpos.le hLδ hm₂))
  refine key.trans ((mul_le_mul_of_nonneg_right hLS (sq_nonneg t)).trans (le_of_eq ?_))
  unfold su2PlaqMeanConst
  ring

end Main

end

end Aperanton.SecondDifferenceOfTheMeansOfThePlaquetteSumOfSU2OverThreeExactFramesInTheDial4D
