/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D

/-!
# The free energy of the fibre integral of SU(2) between two dials at one exact frame

Namespace `Aperanton.FreeEnergyOfTheFibreIntegralOfSU2BetweenTwoDialsAtOneExactFrame4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The box free energy `boxFreeEnergy`, its dilation `boxFreeEnergy_comp_smul` (root 2060) and
its tilt bound `boxFreeEnergy_sub_le`; the centred dilation defect `famDefect` of a family of
potentials and its supremum at a frame of a curve of exact frames of SU(2) as a sum of the
terms of the region (`su2_abs_famDefect_le_of_frameCurve`, root 2223); the constant
`su2RayDialG` of a term at the dial one and the scaling of the constants of a step in the dial
(roots 2221, 2228); the value of the chart potential of SU(2) at the centre of the chart in
closed form (`su2_regPotentialFam_zero`, root 2226); the partition integral of a region as the
free energy of its chart box (`neg_log_regTreeGaugePartition_eq`, root 2236), `regOffChartRatio`
(root 911), `su2FibreFreeEnergy` (root 2236), `FrameCurve` (root 2205).

## What it proves

1. `abs_boxFreeEnergy_add_sub_sub_le`: a tilt of a box potential by a function within `a` of
   a constant `c₀` on the box moves the free energy by `c₀` up to `a`.
   `abs_boxFreeEnergy_dilation_sub_le`: THE LAW IN THE DIAL OF ONE FAMILY WITH NO DERIVATIVE.
   For a family of continuous potentials whose centred dilation defect is at most `a` on the
   box of the radius `r`: the free energy at the dial `μ ^ 2 κ` on that box, less the free
   energy at the dial `κ` on the box of the radius `μ r`, is `D log μ` plus the change of the
   value of the potential at the centre, up to `a`.
2. `su2OneFrameConst`, `su2_abs_boxFreeEnergy_two_dials_sub_le`: SU(2), ONE FRAME OF A CURVE
   OF EXACT FRAMES. For `κ ≥ κ₀` and `1 ≤ μ ≤ 2`: the free energy of the chart box of the
   radius `R / sqrt (μ ^ 2 κ)` at the dial `μ ^ 2 κ` less that of the chart box of the radius
   `R / sqrt κ` at the dial `κ` is `D log μ` plus the change of the chart potential at the
   centre, up to `(μ - 1) su2OneFrameConst / sqrt κ`.
3. `su2_abs_fibreFreeEnergy_two_dials_sub_le`: THE SAME FOR THE FIBRE INTEGRAL OF THE LATTICE.
   If at every dial `κ' ≥ κ₀` the weight of the complement of the chart event of the radius
   `R / sqrt κ'` is at most `ε < 1`: `su2FibreFreeEnergy` at `μ ^ 2 κ` less at `κ` is
   `D log μ` plus the change of the chart potential at the centre, up to
   `(μ - 1) su2OneFrameConst / sqrt κ - log (1 - ε)`.
4. `su2_abs_fibreFreeEnergy_two_dials_sub_closed_le`: statement 3 with the change of the chart
   potential at the centre in closed form: `(μ ^ 2 - 1) κ` times the classical level of the
   frame, less the change of the sum of the peaks, less the change of the kernels of the
   coarse links that are not active.

## The constant at the values its hypotheses force

`su2OneFrameConst` is the number of the terms of the defect of the region (the plaquettes of
the ring, the active coarse links and the links of the chart) times `su2RayDialG a_ker c R`
times `sqrt D R`: a constant of the region; it holds no dial and no step of a curve. With
`c sqrt m R ≤ 1 / 161280` and `8 ≤ c sqrt κ₀` it is used at dials `κ ≥ 5 10 ^ 12 R ^ 2`. The
tail `- log (1 - ε)` is a value: it is not multiplied by `μ - 1`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the rung statements of the level blocks (roots 971, 2213) in the form of the
dial of the whole exponent: by root 2253 the derivative in the dial of `su2FibreFreeEnergy` is
minus the conditional mean of `a_ker kernelDial + plaqSum`; statement 4 is the law of that
free energy at ONE coarse field, with an error of the order `(μ - 1) / sqrt κ` and no step of
a curve of coarse fields. Roots 2236 and 2240 hold the law for second differences over three
coarse fields.

## Domain of the theorems

1: every dimension, every family of continuous potentials. 2 to 4: SU(2), every pair of
lattices `Nf = 2 Nc`, every punctured ring group, every frame of a curve of exact frames.
-/

set_option autoImplicit false

namespace Aperanton.FreeEnergyOfTheFibreIntegralOfSU2BetweenTwoDialsAtOneExactFrame4D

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

/-! ## Section 1. The law in the dial of one family of potentials with no derivative -/

/-- A tilt of a box potential by a function within `a` of a constant `c₀` on the box moves the
    free energy by `c₀` up to `a`. -/
theorem abs_boxFreeEnergy_add_sub_sub_le {D : ℕ} {lo hi : ℝ} (h : lo < hi)
    {Q T : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hT : Continuous T) {c₀ a : ℝ}
    (hTa : ∀ x ∈ boxSet D lo hi, |T x - c₀| ≤ a) :
    |boxFreeEnergy D lo hi (fun x ↦ Q x + T x) - boxFreeEnergy D lo hi Q - c₀| ≤ a := by
  have hQT : Continuous fun x : Fin D → ℝ ↦ Q x + T x := hQ.add hT
  have h1 : boxFreeEnergy D lo hi (fun x ↦ Q x + T x) - boxFreeEnergy D lo hi Q ≤
      boxProbExpect D lo hi Q (fun x ↦ Q x + T x - Q x) := boxFreeEnergy_sub_le h hQ hQT
  have h2 : boxFreeEnergy D lo hi Q - boxFreeEnergy D lo hi (fun x ↦ Q x + T x) ≤
      boxProbExpect D lo hi (fun x ↦ Q x + T x) (fun x ↦ Q x - (Q x + T x)) :=
    boxFreeEnergy_sub_le h hQT hQ
  have m1 : boxProbExpect D lo hi Q (fun x ↦ Q x + T x - Q x) ≤ c₀ + a := by
    have hm := boxProbExpect_mono h hQ (hQT.sub hQ)
      (continuous_const : Continuous fun _ : Fin D → ℝ ↦ c₀ + a)
      (fun x hx ↦ by
        have hb := abs_le.mp (hTa x (mem_boxSet_of_forall hx))
        change Q x + T x - Q x ≤ c₀ + a
        linarith only [hb.2])
    rwa [boxProbExpect_const h hQ (c₀ + a)] at hm
  have m2 : boxProbExpect D lo hi (fun x ↦ Q x + T x) (fun x ↦ Q x - (Q x + T x)) ≤
      -c₀ + a := by
    have hm := boxProbExpect_mono h hQT (hQ.sub hQT)
      (continuous_const : Continuous fun _ : Fin D → ℝ ↦ -c₀ + a)
      (fun x hx ↦ by
        have hb := abs_le.mp (hTa x (mem_boxSet_of_forall hx))
        change Q x - (Q x + T x) ≤ -c₀ + a
        linarith only [hb.1])
    rwa [boxProbExpect_const h hQT (-c₀ + a)] at hm
  rw [abs_le]
  constructor
  · linarith only [h2, m2]
  · linarith only [h1, m1]

/-- **THE LAW IN THE DIAL OF ONE FAMILY OF POTENTIALS WITH NO DERIVATIVE.** For a family of
    continuous potentials, `μ > 0` and `r > 0`: if the centred dilation defect `famDefect` at
    the dials `κ`, `μ` is at most `a` on the box of the radius `r`, the free energy at the
    dial `μ ^ 2 κ` on that box, less the free energy at the dial `κ` on the box of the radius
    `μ r`, less `D log μ`, plus the value at the centre at `κ` less the value at the centre at
    `μ ^ 2 κ`, is at most `a` in absolute value. -/
theorem abs_boxFreeEnergy_dilation_sub_le {D : ℕ} {Φ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : ∀ k, Continuous (Φ k)) {κ μ r a : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (ha : ∀ x ∈ boxSet D (-r) r, |famDefect Φ κ μ x| ≤ a) :
    |boxFreeEnergy D (-r) r (Φ (μ ^ 2 * κ)) - boxFreeEnergy D (-(μ * r)) (μ * r) (Φ κ) -
        (D : ℝ) * Real.log μ + (Φ κ 0 - Φ (μ ^ 2 * κ) 0)| ≤ a := by
  have hlt : -r < r := by linarith only [hr]
  have hsm := boxFreeEnergy_comp_smul (D := D) hμ hr (hΦ κ)
  have hT : Continuous fun x : Fin D → ℝ ↦
      famDefect Φ κ μ x + (Φ κ 0 - Φ (μ ^ 2 * κ) 0) :=
    (continuous_famDefect hΦ κ μ).add continuous_const
  have e : (fun x : Fin D → ℝ ↦ Φ κ (μ • x)) =
      fun x ↦ Φ (μ ^ 2 * κ) x + (famDefect Φ κ μ x + (Φ κ 0 - Φ (μ ^ 2 * κ) 0)) := by
    funext x
    unfold famDefect
    ring
  have ht : |boxFreeEnergy D (-r) r
        (fun x ↦ Φ (μ ^ 2 * κ) x + (famDefect Φ κ μ x + (Φ κ 0 - Φ (μ ^ 2 * κ) 0))) -
      boxFreeEnergy D (-r) r (Φ (μ ^ 2 * κ)) - (Φ κ 0 - Φ (μ ^ 2 * κ) 0)| ≤ a :=
    abs_boxFreeEnergy_add_sub_sub_le hlt (hΦ (μ ^ 2 * κ)) hT (fun x hx ↦ by
      have h := ha x hx
      have e2 : famDefect Φ κ μ x + (Φ κ 0 - Φ (μ ^ 2 * κ) 0) - (Φ κ 0 - Φ (μ ^ 2 * κ) 0) =
          famDefect Φ κ μ x := by ring
      rw [e2]
      exact h)
  rw [e] at hsm
  have ht' := abs_le.mp ht
  rw [abs_le]
  constructor
  · linarith only [hsm, ht'.1, ht'.2]
  · linarith only [hsm, ht'.1, ht'.2]

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-! ## Section 2. SU(2): the chart boxes of one frame at two dials -/

/-- The constant of the law of one frame: the number of the terms of the defect of the region
    times the constant of a term at the dial one, times `sqrt D R`. It holds no dial. -/
def su2OneFrameConst (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (a_ker c R : ℝ) : ℝ :=
  ((defIndex hNf z₀ r_in M H).card : ℝ) * (su2RayDialG a_ker c R *
    (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) * R))

set_option maxHeartbeats 800000 in
-- The supremum of the defect of root 2223 is unified with the dilation law at the frame; the
-- elaboration exceeds the default limit.
/-- **THE CHART BOXES OF ONE FRAME OF SU(2) AT TWO DIALS.** At a frame of a curve of exact
    frames, for `0 < a_ker ≤ 1`, `a_ker κ₀ ≥ 4`, `8 ≤ c sqrt κ₀`, `c sqrt m R ≤ 1 / 161280`,
    the alignment radius below `1 / 4`, `κ ≥ κ₀` and `1 ≤ μ ≤ 2`: the free energy of the chart
    box of the radius `R / sqrt (μ ^ 2 κ)` at the dial `μ ^ 2 κ`, less that of the chart box
    of the radius `R / sqrt κ` at the dial `κ`, is `D log μ` plus the change of the chart
    potential at the centre of the chart, up to `(μ - 1) su2OneFrameConst / sqrt κ`. -/
theorem su2_abs_boxFreeEnergy_two_dials_sub_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ κ μ s : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * κ₀) (hR : 0 < R)
    (hra : 0 ≤ ra) (hra4 : ra ≤ 1 / 4) (hc : 0 < c) (hc8 : 8 ≤ c * Real.sqrt κ₀)
    (hcR : c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280)
    (hκ : κ₀ ≤ κ) (hμ : 1 ≤ μ) (hμ2 : μ ≤ 2) (hs : |s| ≤ t) :
    |boxFreeEnergy (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
          (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) (μ ^ 2 * κ)) -
        boxFreeEnergy (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
          (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) κ) -
        ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) * Real.log μ +
        (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) κ 0 -
          regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) (μ ^ 2 * κ) 0)| ≤
      (μ - 1) * (su2OneFrameConst hNf z₀ r_in M H a_ker c R / Real.sqrt κ) := by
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
    have h := mul_le_mul_of_nonneg_right hμ hσ0.le
    linarith only [h]
  have hs2σ : Real.sqrt (μ ^ 2 * κ) ≤ 2 * Real.sqrt κ := by
    rw [hsμσ]
    exact mul_le_mul_of_nonneg_right hμ2 hσ0.le
  have hs0 : 0 < Real.sqrt (μ ^ 2 * κ) := lt_of_lt_of_le hσ0 hσs
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
  have hs₀s : Real.sqrt κ₀ ≤ Real.sqrt (μ ^ 2 * κ) := (Real.sqrt_le_sqrt hκ).trans hσs
  have hr : 0 < R / Real.sqrt (μ ^ 2 * κ) := div_pos hR hs0
  have hRr8 : 4 * 2 ≤ c * Real.sqrt (μ ^ 2 * κ) := by
    have h := mul_le_mul_of_nonneg_left hs₀s hc.le
    linarith only [h, hc8]
  have hboxR : c * Real.sqrt (μ ^ 2 * κ) *
      (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt (μ ^ 2 * κ)))) ≤
        radBallDbl su2d / 2 := by
    have e : c * Real.sqrt (μ ^ 2 * κ) *
        (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt (μ ^ 2 * κ)))) =
          20 * (c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R)) := by
      field_simp
    rw [e, radBallDbl_su2]
    linarith only [hcR]
  have haκ₀ : a_ker * κ₀ ≤ a_ker * κ := mul_le_mul_of_nonneg_left hκ ha0.le
  have haκ : 1 ≤ a_ker * κ := by linarith only [haκ₀, h4]
  -- the constants of the group
  have hT : 0 ≤ traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖) :=
    mul_nonneg (traceNorm_nonneg _) (by positivity)
  have hM := radDblBound_nonneg su2d
  have hMl := logRadDblBound_nonneg su2d
  have hLb := linkActBound_nonneg su2L a_ker
  have hJ : 0 ≤ jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L) :=
    jacFormConst_nonneg _ _
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  -- the three bounds of the terms of the defect
  obtain ⟨g1, g2, g3, -⟩ :=
    step_constants_in_the_dial (Pd := 0) (r₀ := 1) (A := 0) (pd := 0) (bP := 0) (bL := 0)
      (b₂P := 0) (b₂L := 0) (e₁ := 0) (e₂ := 0) (nP := 0) (nL := 0) (S := 0) hσ2 hs2 hT
      le_rfl hM hMl one_pos hLb le_rfl le_rfl hJ hm ha0 hμ (show (1 : ℝ) ≤ 2 by norm_num) hc
      hR hσ1 hσs hs2σ le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  obtain ⟨hG, -⟩ :=
    su2RayDial_signs (ϑ := 0) (bP := 0) (bL := 0) (e₁ := 0) (b₂P := 0) (b₂L := 0) (e₂ := 0)
      r_in ha0 hc hR le_rfl zero_lt_one le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  have hμ1 : 0 ≤ μ - 1 := by linarith only [hμ]
  have hsup := su2_abs_famDefect_le_of_frameCurve hNf z₀ r_in M H Bg W_out Vc hF hκ0 haκ hμ
    hμ2 hr hRr8 hboxR hra hra4 hs g1 g2 g3 (mul_nonneg hμ1 hG.le)
  have hlaw := abs_boxFreeEnergy_dilation_sub_le
    (Φ := regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out (Vc s))
    (fun k ↦ continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
      (Bg s) W_out (Vc s) k) hμ0 hr hsup
  have eμr : μ * (R / Real.sqrt (μ ^ 2 * κ)) = R / Real.sqrt κ := by
    rw [hsμσ]
    field_simp
  rw [eμr] at hlaw
  refine hlaw.trans ?_
  have hrle : R / Real.sqrt (μ ^ 2 * κ) ≤ R / Real.sqrt κ :=
    div_le_div_of_nonneg_left hR.le hσ0 hσs
  have hK0 : 0 ≤ ((defIndex hNf z₀ r_in M H).card : ℝ) * ((μ - 1) * su2RayDialG a_ker c R *
      Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hμ1 hG.le) (Real.sqrt_nonneg _))
  calc ((defIndex hNf z₀ r_in M H).card : ℝ) * ((μ - 1) * su2RayDialG a_ker c R *
        (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
          (R / Real.sqrt (μ ^ 2 * κ))))
      = ((defIndex hNf z₀ r_in M H).card : ℝ) * ((μ - 1) * su2RayDialG a_ker c R *
          Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ)) *
          (R / Real.sqrt (μ ^ 2 * κ)) := by ring
    _ ≤ ((defIndex hNf z₀ r_in M H).card : ℝ) * ((μ - 1) * su2RayDialG a_ker c R *
          Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ)) *
          (R / Real.sqrt κ) := mul_le_mul_of_nonneg_left hrle hK0
    _ = (μ - 1) * (su2OneFrameConst hNf z₀ r_in M H a_ker c R / Real.sqrt κ) := by
        unfold su2OneFrameConst
        ring

/-! ## Section 3. SU(2): the fibre integral of the lattice at one coarse field at two dials -/

set_option maxHeartbeats 800000 in
-- The statement of the chart boxes above is unified with the partition integrals of the
-- region at the two dials; the elaboration exceeds the default limit.
/-- **THE FREE ENERGY OF THE FIBRE INTEGRAL OF SU(2) AT ONE COARSE FIELD BETWEEN TWO DIALS.**
    At a frame of a curve of exact frames, under the hypotheses of the chart boxes at two
    dials, with the chart box of the radius `R / sqrt κ₀` inside the Haar chart: if at every
    dial `κ' ≥ κ₀` the weight of the complement of the chart event of the radius
    `R / sqrt κ'` is at most `ε < 1`, then for `κ ≥ κ₀` and `1 ≤ μ ≤ 2` the free energy
    `su2FibreFreeEnergy` at the dial `μ ^ 2 κ` less at the dial `κ` is `D log μ` plus the
    change of the chart potential at the centre of the chart, up to
    `(μ - 1) su2OneFrameConst / sqrt κ - log (1 - ε)`. -/
theorem su2_abs_fibreFreeEnergy_two_dials_sub_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ ε κ μ s : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * κ₀) (hR : 0 < R)
    (hra : 0 ≤ ra) (hra4 : ra ≤ 1 / 4) (hc : 0 < c) (hc8 : 8 ≤ c * Real.sqrt κ₀)
    (hcR : c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280)
    (hc1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) <
      haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L))
    (hε1 : ε < 1)
    (hεs : ∀ κ' : ℝ, κ₀ ≤ κ' →
      regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * κ') κ' (Bg s)
        (R / Real.sqrt κ') (Vc s) W_out ≤ ε)
    (hκ : κ₀ ≤ κ) (hμ : 1 ≤ μ) (hμ2 : μ ≤ 2) (hs : |s| ≤ t) :
    |su2FibreFreeEnergy hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (μ ^ 2 * κ) (Vc s) W_out -
        su2FibreFreeEnergy hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ (Vc s) W_out -
        ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) * Real.log μ -
        (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) (μ ^ 2 * κ) 0 -
          regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) κ 0)| ≤
      (μ - 1) * (su2OneFrameConst hNf z₀ r_in M H a_ker c R / Real.sqrt κ) +
        -Real.log (1 - ε) := by
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀0 hκ
  have hκ' : κ₀ ≤ μ ^ 2 * κ := by
    have hμ2' : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
    have h := mul_le_mul_of_nonneg_right hμ2' hκ0.le
    linarith only [h, hκ]
  have hfib : ∀ k : ℝ, κ₀ ≤ k →
      su2FibreFreeEnergy hNf (puncturedAnnulus4D z₀ r_in M H) a_ker k (Vc s) W_out =
        boxFreeEnergy (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
            (-(R / Real.sqrt k)) (R / Real.sqrt k)
            (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
              (Vc s) k) +
          Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * k) k (Bg s) (R / Real.sqrt k) (Vc s) W_out) -
          (Fintype.card (NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H)) : ℝ) *
            Real.log (haarChartConst (carrierRange su2L) (isClosed_carrierRange su2L)) := by
    intro k hk
    have hk0 : 0 < k := lt_of_lt_of_le hκ₀0 hk
    have hrk : 0 < R / Real.sqrt k := div_pos hR (Real.sqrt_pos.mpr hk0)
    have hrle : R / Real.sqrt k ≤ R / Real.sqrt κ₀ :=
      div_le_div_of_nonneg_left hR.le hs₀ (Real.sqrt_le_sqrt hk)
    have hrlt : Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt k) <
        haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrle hm) hc1
    exact neg_log_regTreeGaugePartition_eq su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (a_ker * k) k (Bg s) hrk hrlt W_out (Vc s)
      (continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s)
        W_out (Vc s) k)
      (lt_of_le_of_lt (hεs k hk) hε1)
  have hlog : ∀ k : ℝ, κ₀ ≤ k →
      Real.log (1 - ε) ≤
          Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in M H)
            (a_ker * k) k (Bg s) (R / Real.sqrt k) (Vc s) W_out) ∧
        Real.log (1 - regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in M H)
          (a_ker * k) k (Bg s) (R / Real.sqrt k) (Vc s) W_out) ≤ 0 := by
    intro k hk
    have hk0 : 0 < k := lt_of_lt_of_le hκ₀0 hk
    have hrk : 0 < R / Real.sqrt k := div_pos hR (Real.sqrt_pos.mpr hk0)
    have hrle : R / Real.sqrt k ≤ R / Real.sqrt κ₀ :=
      div_le_div_of_nonneg_left hR.le hs₀ (Real.sqrt_le_sqrt hk)
    have hrlt : Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt k) <
        haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrle hm) hc1
    have ho0 := (regChartBoxWeight_add_regOffChartRatio_eq_one su2L hNf
      (puncturedAnnulus4D z₀ r_in M H) (a_ker * k) k (Bg s) hrk hrlt (Vc s) W_out).2.1
    have ho1 := hεs k hk
    constructor
    · exact Real.log_le_log (by linarith only [hε1]) (by linarith only [ho1])
    · exact Real.log_nonpos (by linarith only [ho1, hε1]) (by linarith only [ho0])
  have hbox := abs_le.mp (su2_abs_boxFreeEnergy_two_dials_sub_le hNf z₀ r_in M H Bg W_out Vc
    hF ha0 ha1 h4 hR hra hra4 hc hc8 hcR hκ hμ hμ2 hs)
  have l1 := hlog κ hκ
  have l2 := hlog (μ ^ 2 * κ) hκ'
  rw [hfib κ hκ, hfib (μ ^ 2 * κ) hκ', abs_le]
  constructor
  · linarith only [hbox.1, hbox.2, l1.1, l1.2, l2.1, l2.2]
  · linarith only [hbox.1, hbox.2, l1.1, l1.2, l2.1, l2.2]

set_option maxHeartbeats 800000 in
-- The closed form of root 2226 is unified with the statement above at the two dials; the
-- elaboration exceeds the default limit.
/-- **THE SAME WITH THE CHART POTENTIAL AT THE CENTRE IN CLOSED FORM.** Under the hypotheses of
    `su2_abs_fibreFreeEnergy_two_dials_sub_le`: `su2FibreFreeEnergy` at `μ ^ 2 κ` less at `κ`
    is `D log μ`, plus `(μ ^ 2 - 1) κ` times the classical level of the frame, less the change
    of the sum of the peaks, less the change of the kernels of the coarse links that are not
    active, up to `(μ - 1) su2OneFrameConst / sqrt κ - log (1 - ε)`. -/
theorem su2_abs_fibreFreeEnergy_two_dials_sub_closed_le
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ ε κ μ s : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * κ₀) (hR : 0 < R)
    (hra : 0 ≤ ra) (hra4 : ra ≤ 1 / 4) (hc : 0 < c) (hc8 : 8 ≤ c * Real.sqrt κ₀)
    (hcR : c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280)
    (hc1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) <
      haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L))
    (hε1 : ε < 1)
    (hεs : ∀ κ' : ℝ, κ₀ ≤ κ' →
      regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * κ') κ' (Bg s)
        (R / Real.sqrt κ') (Vc s) W_out ≤ ε)
    (hκ : κ₀ ≤ κ) (hμ : 1 ≤ μ) (hμ2 : μ ≤ 2) (hs : |s| ≤ t) :
    |su2FibreFreeEnergy hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (μ ^ 2 * κ) (Vc s) W_out -
        su2FibreFreeEnergy hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ (Vc s) W_out -
        ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) * Real.log μ -
        ((μ ^ 2 - 1) * κ * su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg s) W_out (Vc s) -
          (su2PeakSum hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (μ ^ 2 * κ) (Bg s) W_out -
            su2PeakSum hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ (Bg s) W_out) -
          (offKernelSum su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * (μ ^ 2 * κ))
              (Bg s) W_out (Vc s) -
            offKernelSum su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * κ) (Bg s) W_out
              (Vc s)))| ≤
      (μ - 1) * (su2OneFrameConst hNf z₀ r_in M H a_ker c R / Real.sqrt κ) +
        -Real.log (1 - ε) := by
  have hbg := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra hra4 hs
  have h0 := su2_regPotentialFam_zero hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ (Bg s)
    W_out (Vc s) hbg
  have h1 := su2_regPotentialFam_zero hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (μ ^ 2 * κ)
    (Bg s) W_out (Vc s) hbg
  have hmain := su2_abs_fibreFreeEnergy_two_dials_sub_le hNf z₀ r_in M H Bg W_out Vc hF ha0
    ha1 h4 hR hra hra4 hc hc8 hcR hc1 hε1 hεs hκ hμ hμ2 hs
  rw [h0, h1] at hmain
  have e : (μ ^ 2 - 1) * κ * su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
          (Bg s) W_out (Vc s) -
        (su2PeakSum hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (μ ^ 2 * κ) (Bg s) W_out -
          su2PeakSum hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ (Bg s) W_out) -
        (offKernelSum su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * (μ ^ 2 * κ))
            (Bg s) W_out (Vc s) -
          offKernelSum su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * κ) (Bg s) W_out
            (Vc s)) =
      μ ^ 2 * κ * su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) -
          su2PeakSum hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (μ ^ 2 * κ) (Bg s) W_out -
          offKernelSum su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * (μ ^ 2 * κ))
            (Bg s) W_out (Vc s) -
          haarJacobianChartSum su2L Nc Nf 0 -
        (κ * su2ClassicalLevel hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
            (Vc s) -
          su2PeakSum hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ (Bg s) W_out -
          offKernelSum su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * κ) (Bg s) W_out
            (Vc s) -
          haarJacobianChartSum su2L Nc Nf 0) := by
    ring
  rw [e]
  exact hmain

end SU2

end

end Aperanton.FreeEnergyOfTheFibreIntegralOfSU2BetweenTwoDialsAtOneExactFrame4D
