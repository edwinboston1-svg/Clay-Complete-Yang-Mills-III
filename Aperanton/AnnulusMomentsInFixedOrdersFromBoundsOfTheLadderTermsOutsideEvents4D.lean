/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PinOfALadderLevelFromTwoSidedRatiosAcrossCleanScreensInTheLaddersOwnLetters4D

/-!
# The moments of the annulus mean, in fixed orders, from bounds of the ladder's terms outside
events

Namespace `Aperanton.AnnulusMomentsInFixedOrdersFromBoundsOfTheLadderTermsOutsideEvents4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`ymExpect4D`, `annulusCondCentred` (Wilson's weight and the centred annulus mean);
`iterTowerExpect4D`, `pyrMeanOfPair`, `towerMeanOfPair`, `pyrCondExpect` (the ladder and its
pyramid); `pinnedBlock`, `levelBlock`, `levelDiffOfPair`, `levelTerm`, `consBound` (roots 2206,
2213); `ladder_moment_of_level_functions` and
`ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect` (root 2455);
`iterTowerExpect4D_le_const_add_mul_indicator` and
`levelDiff_scaled_moment_of_screened_comparison` (root 2467); `pyrAbovePred` (root 2467) and
`abs_levelBlock_comparison_le_two_mul` (the module of the pin of a level).

## What it states

Root 2455 takes the pinned block of a ladder through a bound of its oscillation at EVERY pair of
coarsest fields. Here every term of the ladder is asked outside an event.

1. `iterTowerExpect4D_abs_div_pow_coarsest_le_of_event`: THE TERM OF A FUNCTION OF THE COARSEST
   FIELD. For a continuous `g` of the coarsest field, a number `c`, a measurable set `E₀` of the
   ladder's points of weight at most `w₀`: if `|g - c| ≤ K₀` at the points outside `E₀` and
   `|g - c| ≤ B₀` at every field, then the ladder's mean of
   `(|pyramid mean of g - ladder's mean of g| / θ₀) ^ q` is at most
   `((2 K₀ + B₀ w₀) / θ₀) ^ q + ((K₀ + B₀ + B₀ w₀) / θ₀) ^ q w₀`.
2. `ladder_moment_of_pinnedBlock_and_level_differences_outside_events`: THE LADDER BOUND IN A
   FIXED ORDER: with the pinned block of `ψ` within `K₀` of a number outside `E₀` and within `B₀`
   of it everywhere, and the moments `Mb (k + 1)` of the level differences, the ladder's mean of
   `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most
   `θ 0 (((2 K₀ + B₀ w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ w₀) / θ 0) ^ q w₀) +
   Σ_{k < r} θ (k + 1) Mb (k + 1)`.
3. `annulus_moment_of_pinnedBlock_and_level_differences_outside_events`: the same bound for
   Wilson's mean of `|annulusCondCentred R ψ 0| ^ (n + 2)` on the box `cube4 M'` equal to the
   finest box of a ladder of `r + 1` block steps over `cube4 M`, when
   `2 ^ (r + 1) (R' + 1) ≤ R + 1`.
4. `annulus_moment_of_bounds_outside_events`: THE ANNULUS MOMENT FROM BOUNDS OUTSIDE EVENTS AT
   EVERY LEVEL. For `|ψ 0| ≤ B`: if the pinned block is within `K₀` of a number outside `E₀`
   and within `B₀` of it everywhere, and at every level `k < r + 1` the comparison of root 2467
   (the conditional mean of the level block at `k + 1` over the links of the pyramid at the
   levels from `k` on, less the level block at `k`) is at most `ε k` at the points outside a
   measurable set `E k` of weight at most `w k`, then Wilson's mean of
   `|annulusCondCentred R ψ 0| ^ (n + 2)` is at most
   `θ 0 (((2 K₀ + B₀ w₀) / θ 0) ^ (n + 2) + ((K₀ + B₀ + B₀ w₀) / θ 0) ^ (n + 2) w₀) +
   Σ_{k < r + 1} θ (k + 1) ((θ (k + 1) ^ (n + 2))⁻¹
   (ε k ^ (n + 2) + (ε k + 2 B) ^ (n + 2) w k))`.

## The controls

For `E₀` empty and `w₀ = 0` the statement 1 is `(2 K₀ / θ₀) ^ q`, the bound of root 2455 for
the oscillation `2 K₀`. For every `E k` empty and `w k = 0` the statement 4 is the bound from
the terms at every point.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorem in the form of root 2374. After this module that clause for a field `ψ` stands on, at
each level of a ladder: a bound of one term outside an event, and the ladder's weight of the
event. The bounds outside the events and the weights are hypotheses.

## The names it supplies

`iterTowerExpect4D_abs_div_pow_coarsest_le_of_event`;
`ladder_moment_of_pinnedBlock_and_level_differences_outside_events`;
`annulus_moment_of_pinnedBlock_and_level_differences_outside_events`;
`annulus_moment_of_bounds_outside_events`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentsInFixedOrdersFromBoundsOfTheLadderTermsOutsideEvents4D

noncomputable section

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
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D
open Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D
open Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
open Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
open Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
open Aperanton.MatchingFinishLineOnTheTwoLadderBoundsAndTheRungForms4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FinishLineOnTheStepLawOfTheLastColdCouplingAndTheNamedStatements4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
open Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D
open Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D
open Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D
open Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D
open Filter Topology MeasureTheory
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open MeasureTheory Filter
open Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
open Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
open Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D
open Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (decay_by_selection Pin)
open Aperanton.Peristrophe (abs_wilsonPlaq_le wilsonPlaq_one_pos)
open Aperanton.ContinuumO4Restoration4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
open Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D
open Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D
open Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D
open Aperanton.LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D
open Aperanton.PinOfALadderLevelFromTwoSidedRatiosAcrossCleanScreensInTheLaddersOwnLetters4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The term of a function of the coarsest field, outside an event -/

/-- **(1) `iterTowerExpect4D_abs_div_pow_coarsest_le_of_event`.** THE TERM OF A FUNCTION OF THE
    COARSEST FIELD, IN A FIXED ORDER, FROM A BOUND OUTSIDE AN EVENT. For a continuous `g` of the
    coarsest field, a number `c` and a measurable set `E₀` of the ladder's points of weight at
    most `w₀`: if `|g - c| ≤ K₀` at the points outside `E₀` and `|g - c| ≤ B₀` at every field,
    the ladder's mean of `(|pyramid mean of g - ladder's mean of g| / θ₀) ^ q` is at most
    `((2 K₀ + B₀ w₀) / θ₀) ^ q + ((K₀ + B₀ + B₀ w₀) / θ₀) ^ q w₀`. -/
theorem iterTowerExpect4D_abs_div_pow_coarsest_le_of_event {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {g : (Link4D (cube4 M) → G) → ℝ} (hg : Continuous g) {c K₀ B₀ w₀ θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hK₀ : 0 ≤ K₀) (hB₀ : 0 ≤ B₀) (hw₀nn : 0 ≤ w₀)
    {E₀ : Set (ScaleTower4D G (cube4 M) r)} (hE₀ : MeasurableSet E₀)
    (hout : ∀ tr : ScaleTower4D G (cube4 M) r, tr ∉ E₀ →
      |g (towerToTrajHomeomorph G (cube4 M) r tr).1 - c| ≤ K₀)
    (hall : ∀ V : Link4D (cube4 M) → G, |g V - c| ≤ B₀)
    (hw₀ : iterTowerExpect4D G s aSeq β₀ (cube4 M) r (E₀.indicator fun _ ↦ (1 : ℝ)) ≤ w₀)
    (q : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
            towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| / θ₀) ^ q) ≤
      ((2 * K₀ + B₀ * w₀) / θ₀) ^ q + ((K₀ + B₀ + B₀ * w₀) / θ₀) ^ q * w₀ := by
  have hgc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      g (towerToTrajHomeomorph G (cube4 M) r tr).1) :=
    hg.comp (continuous_fst.comp (towerToTrajHomeomorph G (cube4 M) r).continuous)
  have hmean : towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ g (towerToTrajHomeomorph G (cube4 M) r tr).1) := by
    unfold towerMeanOfPair
    rfl
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = iterTowerExpect4D G s aSeq β₀ (cube4 M) r
      (fun tr ↦ g (towerToTrajHomeomorph G (cube4 M) r tr).1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r (E₀.indicator fun _ ↦ (1 : ℝ)) := ⟨_, rfl⟩
  have hPw : P ≤ w₀ := by
    rw [hP]
    exact hw₀
  -- the ladder's mean of `g` from above
  have hptu : ∀ tr : ScaleTower4D G (cube4 M) r,
      g (towerToTrajHomeomorph G (cube4 M) r tr).1 ≤
        c + K₀ + B₀ * E₀.indicator (fun _ ↦ (1 : ℝ)) tr := by
    intro tr
    by_cases htr : tr ∈ E₀
    · have hind : E₀.indicator (fun _ ↦ (1 : ℝ)) tr = 1 := Set.indicator_of_mem htr _
      rw [hind, mul_one]
      have h1 := (abs_le.mp (hall (towerToTrajHomeomorph G (cube4 M) r tr).1)).2
      linarith only [h1, hK₀]
    · have hind : E₀.indicator (fun _ ↦ (1 : ℝ)) tr = 0 := Set.indicator_of_notMem htr _
      rw [hind, mul_zero, add_zero]
      have h1 := (abs_le.mp (hout tr htr)).2
      linarith only [h1]
  have hup0 := iterTowerExpect4D_le_const_add_mul_indicator hs aSeq β₀ (cube4 M) r hgc hE₀ hptu
  have hup : μ ≤ c + K₀ + B₀ * P := by
    rw [hμ, hP]
    exact hup0
  -- the ladder's mean of `g` from below
  have hneg : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      (0 : ℝ) + (-1) * g (towerToTrajHomeomorph G (cube4 M) r tr).1) :=
    continuous_const.add (continuous_const.mul hgc)
  have hptl : ∀ tr : ScaleTower4D G (cube4 M) r,
      (0 : ℝ) + (-1) * g (towerToTrajHomeomorph G (cube4 M) r tr).1 ≤
        K₀ - c + B₀ * E₀.indicator (fun _ ↦ (1 : ℝ)) tr := by
    intro tr
    by_cases htr : tr ∈ E₀
    · have hind : E₀.indicator (fun _ ↦ (1 : ℝ)) tr = 1 := Set.indicator_of_mem htr _
      rw [hind, mul_one]
      have h1 := (abs_le.mp (hall (towerToTrajHomeomorph G (cube4 M) r tr).1)).1
      linarith only [h1, hK₀]
    · have hind : E₀.indicator (fun _ ↦ (1 : ℝ)) tr = 0 := Set.indicator_of_notMem htr _
      rw [hind, mul_zero, add_zero]
      have h1 := (abs_le.mp (hout tr htr)).1
      linarith only [h1]
  have hlo0 := iterTowerExpect4D_le_const_add_mul_indicator hs aSeq β₀ (cube4 M) r hneg hE₀ hptl
  have hscale := iterTowerExpect4D_add_const_mul G hs aSeq β₀ (cube4 M) r
    (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦ (0 : ℝ)) hgc (-1)
  rw [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r 0, zero_add] at hscale
  rw [hscale] at hlo0
  have hlo : -1 * μ ≤ K₀ - c + B₀ * P := by
    rw [hμ, hP]
    exact hlo0
  have hBP : B₀ * P ≤ B₀ * w₀ := mul_le_mul_of_nonneg_left hPw hB₀
  have hμc : |μ - c| ≤ K₀ + B₀ * w₀ :=
    abs_le.mpr ⟨by linarith only [hlo, hBP], by linarith only [hup, hBP]⟩
  -- the bound at every point of the ladder
  have hBw : 0 ≤ B₀ * w₀ := mul_nonneg hB₀ hw₀nn
  have hA : 0 ≤ (2 * K₀ + B₀ * w₀) / θ₀ := div_nonneg (by linarith only [hK₀, hBw]) hθ₀.le
  have hpm : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr) :=
    continuous_pyrMeanOfPair hs aSeq β₀ M r R z (hg.comp continuous_fst)
  have hint : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      (|pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
        towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| / θ₀) ^ q) :=
    ((((hpm.sub continuous_const).abs).div_const θ₀)).pow q
  have hpt : ∀ tr : ScaleTower4D G (cube4 M) r,
      (|pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
          towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| / θ₀) ^ q ≤
        ((2 * K₀ + B₀ * w₀) / θ₀) ^ q +
          ((K₀ + B₀ + B₀ * w₀) / θ₀) ^ q * E₀.indicator (fun _ ↦ (1 : ℝ)) tr := by
    intro tr
    rw [pyrMeanOfPair_of_coarsest hs aSeq β₀ M r R z g tr, hmean, ← hμ]
    have htri : |g (towerToTrajHomeomorph G (cube4 M) r tr).1 - μ| ≤
        |g (towerToTrajHomeomorph G (cube4 M) r tr).1 - c| + |μ - c| := by
      have h1 := abs_sub_le (g (towerToTrajHomeomorph G (cube4 M) r tr).1) c μ
      rw [abs_sub_comm c μ] at h1
      exact h1
    by_cases htr : tr ∈ E₀
    · have hind : E₀.indicator (fun _ ↦ (1 : ℝ)) tr = 1 := Set.indicator_of_mem htr _
      rw [hind, mul_one]
      have h1 := hall (towerToTrajHomeomorph G (cube4 M) r tr).1
      have h2 : |g (towerToTrajHomeomorph G (cube4 M) r tr).1 - μ| / θ₀ ≤
          (K₀ + B₀ + B₀ * w₀) / θ₀ :=
        div_le_div_of_nonneg_right (by linarith only [htri, h1, hμc]) hθ₀.le
      have h3 := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hθ₀.le) h2 q
      have h4 : (0 : ℝ) ≤ ((2 * K₀ + B₀ * w₀) / θ₀) ^ q := pow_nonneg hA q
      linarith only [h3, h4]
    · have hind : E₀.indicator (fun _ ↦ (1 : ℝ)) tr = 0 := Set.indicator_of_notMem htr _
      rw [hind, mul_zero, add_zero]
      have h1 := hout tr htr
      have h2 : |g (towerToTrajHomeomorph G (cube4 M) r tr).1 - μ| / θ₀ ≤
          (2 * K₀ + B₀ * w₀) / θ₀ :=
        div_le_div_of_nonneg_right (by linarith only [htri, h1, hμc]) hθ₀.le
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hθ₀.le) h2 q
  have h6 := iterTowerExpect4D_le_const_add_mul_indicator hs aSeq β₀ (cube4 M) r hint hE₀ hpt
  have hA' : 0 ≤ ((K₀ + B₀ + B₀ * w₀) / θ₀) ^ q :=
    pow_nonneg (div_nonneg (by linarith only [hK₀, hB₀, hBw]) hθ₀.le) q
  have h7 := mul_le_mul_of_nonneg_left hw₀ hA'
  linarith only [h6, h7]

/-! ## Section 2. The ladder bound with every term outside an event -/

/-- **(2) `ladder_moment_of_pinnedBlock_and_level_differences_outside_events`.** THE LADDER
    BOUND IN A FIXED ORDER WITH THE PINNED BLOCK ASKED OUTSIDE AN EVENT. For a ladder of `r`
    rungs, a pyramid and a continuous `ψ` of the configurations of a lattice `N₂` equal to the
    finest lattice of the ladder: if the pinned block of `ψ` is within `K₀` of a number `c` at
    the points outside a measurable set `E₀` of weight at most `w₀` and within `B₀` of `c`
    everywhere, and the moments of the level differences are at most `Mb (k + 1)`, then the
    ladder's mean of `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most
    `θ 0 (((2 K₀ + B₀ w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ w₀) / θ 0) ^ q w₀) +
    Σ_{k < r} θ (k + 1) Mb (k + 1)`. -/
theorem ladder_moment_of_pinnedBlock_and_level_differences_outside_events {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ)
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {c K₀ B₀ w₀ : ℝ} (hK₀ : 0 ≤ K₀) (hB₀ : 0 ≤ B₀) (hw₀nn : 0 ≤ w₀)
    {E₀ : Set (ScaleTower4D G (cube4 M) r)} (hE₀ : MeasurableSet E₀)
    (hout : ∀ tr : ScaleTower4D G (cube4 M) r, tr ∉ E₀ →
      |pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U))
          (towerToTrajHomeomorph G (cube4 M) r tr).1 - c| ≤ K₀)
    (hall : ∀ V : Link4D (cube4 M) → G,
      |pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) V - c| ≤ B₀)
    (hw₀ : iterTowerExpect4D G s aSeq β₀ (cube4 M) r (E₀.indicator fun _ ↦ (1 : ℝ)) ≤ w₀)
    (q : ℕ)
    (hmom : ∀ k < r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z
              (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k) tr -
            towerMeanOfPair s aSeq β₀ M r
              (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k)| /
            θ (k + 1)) ^ q) ≤ Mb (k + 1)) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ| ^ q) ≤
      θ 0 * (((2 * K₀ + B₀ * w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ q * w₀) +
        ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) := by
  have hc := continuous_castCfg (G := G) h
  have hF : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ ψ (castCfg h U)) :=
    hψ.comp hc
  have hθ0 : 0 < θ 0 := hθ 0 (Nat.succ_pos r)
  have e0 : levelTerm (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)))
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) r 0 =
      fun p ↦ pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) p.1 := by
    funext p
    change shareProd (fun _ ↦ (1 : ℝ)) 0 r *
      levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) 0 p = _
    rw [shareProd_one, one_mul]
    exact levelBlockOfPair_zero hs aSeq β₀ M r hF p
  have ek : ∀ k : ℕ, levelTerm (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)))
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) r (k + 1) =
      levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k := by
    intro k
    funext p
    change shareProd (fun _ ↦ (1 : ℝ)) (k + 1) r *
      (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) (k + 1) p - 0 -
        1 * levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k p) =
      levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) (k + 1) p -
        levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k p
    rw [shareProd_one]
    ring
  have key := ladder_moment_of_level_functions hs aSeq β₀ M r R z h hψ r
    (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)))
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) θ
    (consBound
      (((2 * K₀ + B₀ * w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ q * w₀) Mb)
    (fun k _ ↦ continuous_levelBlockOfPair hs aSeq β₀ M r hF k)
    (fun p ↦ levelBlockOfPair_top hs aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) p)
    hθ hsum q
    (fun i hi ↦ by
      rcases i with _ | k
      · rw [e0]
        exact iterTowerExpect4D_abs_div_pow_coarsest_le_of_event hs aSeq β₀ M r R z
          (continuous_pinnedBlock_coarsest hs aSeq β₀ M r hF) hθ0 hK₀ hB₀ hw₀nn hE₀ hout hall
          hw₀ q
      · rw [ek k]
        exact hmom k (Nat.lt_of_succ_lt_succ hi))
  have hS : ∑ i ∈ Finset.range (r + 1), θ i * consBound
        (((2 * K₀ + B₀ * w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ q * w₀) Mb i =
      θ 0 * (((2 * K₀ + B₀ * w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ q * w₀) +
        ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) := by
    rw [Finset.sum_range_succ']
    change (∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1)) +
      θ 0 * (((2 * K₀ + B₀ * w₀) / θ 0) ^ q + ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ q * w₀) = _
    ring
  rw [hS] at key
  exact key

/-! ## Section 3. The annulus mean -/

/-- **(3) `annulus_moment_of_pinnedBlock_and_level_differences_outside_events`.** THE MOMENTS OF
    THE ANNULUS MEAN WITH THE PINNED BLOCK ASKED OUTSIDE AN EVENT. On the box `cube4 M'` equal to
    the finest box of a ladder of `r + 1` block steps over `cube4 M`, with
    `2 ^ (r + 1) (R' + 1) ≤ R + 1`: the bound of statement 2 holds for Wilson's mean of
    `|annulusCondCentred R ψ 0| ^ (n + 2)`. -/
theorem annulus_moment_of_pinnedBlock_and_level_differences_outside_events {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1 + 1, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1)
    {c K₀ B₀ w₀ : ℝ} (hK₀ : 0 ≤ K₀) (hB₀ : 0 ≤ B₀) (hw₀nn : 0 ≤ w₀)
    {E₀ : Set (ScaleTower4D G (cube4 M) (r + 1))} (hE₀ : MeasurableSet E₀)
    (hout : ∀ tr : ScaleTower4D G (cube4 M) (r + 1), tr ∉ E₀ →
      |pinnedBlock s aSeq β₀ (cube4 M) (r + 1) (fun U ↦ ψ 0 (castCfg h U))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1 - c| ≤ K₀)
    (hall : ∀ V : Link4D (cube4 M) → G,
      |pinnedBlock s aSeq β₀ (cube4 M) (r + 1) (fun U ↦ ψ 0 (castCfg h U)) V - c| ≤ B₀)
    (hw₀ : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (E₀.indicator fun _ ↦ (1 : ℝ)) ≤ w₀)
    (n : ℕ)
    (hmom : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
              (levelDiffOfPair s aSeq β₀ M (r + 1) (fun U ↦ ψ 0 (castCfg h U)) k) tr -
            towerMeanOfPair s aSeq β₀ M (r + 1)
              (levelDiffOfPair s aSeq β₀ M (r + 1) (fun U ↦ ψ 0 (castCfg h U)) k)| /
            θ (k + 1)) ^ (n + 2)) ≤ Mb (k + 1)) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ 0 U| ^ (n + 2)) ≤
      θ 0 * (((2 * K₀ + B₀ * w₀) / θ 0) ^ (n + 2) +
          ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ (n + 2) * w₀) +
        ∑ k ∈ Finset.range (r + 1), θ (k + 1) * Mb (k + 1) :=
  (ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect hs aSeq β₀ h hR hρ
    hψ n).trans
    (ladder_moment_of_pinnedBlock_and_level_differences_outside_events hs aSeq β₀ M (r + 1) R'
      (0 : Site4D (cube4 M)) h hψ θ Mb hθ hsum hK₀ hB₀ hw₀nn hE₀ hout hall hw₀ (n + 2) hmom)

/-- **(4) `annulus_moment_of_bounds_outside_events`.** THE MOMENTS OF THE ANNULUS MEAN FROM
    BOUNDS OF THE LADDER'S TERMS OUTSIDE EVENTS AT EVERY LEVEL. For `|ψ 0| ≤ B`: if the pinned
    block is within `K₀` of a number outside `E₀` and within `B₀` of it everywhere, and at every
    level `k < r + 1` the comparison of root 2467 is at most `ε k` at the points outside a
    measurable set `E k` of weight at most `w k`, then Wilson's mean of
    `|annulusCondCentred R ψ 0| ^ (n + 2)` is at most the bound of the pinned block plus
    `Σ_{k < r + 1} θ (k + 1) ((θ (k + 1) ^ (n + 2))⁻¹
    (ε k ^ (n + 2) + (ε k + 2 B) ^ (n + 2) w k))`. -/
theorem annulus_moment_of_bounds_outside_events {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {B : ℝ} (hB : ∀ U, |ψ 0 U| ≤ B) (hB0 : 0 ≤ B)
    (θ : ℕ → ℝ) (hθ : ∀ i < r + 1 + 1, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1)
    {c K₀ B₀ w₀ : ℝ} (hK₀ : 0 ≤ K₀) (hB₀ : 0 ≤ B₀) (hw₀nn : 0 ≤ w₀)
    {E₀ : Set (ScaleTower4D G (cube4 M) (r + 1))} (hE₀ : MeasurableSet E₀)
    (hout : ∀ tr : ScaleTower4D G (cube4 M) (r + 1), tr ∉ E₀ →
      |pinnedBlock s aSeq β₀ (cube4 M) (r + 1) (fun U ↦ ψ 0 (castCfg h U))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1 - c| ≤ K₀)
    (hall : ∀ V : Link4D (cube4 M) → G,
      |pinnedBlock s aSeq β₀ (cube4 M) (r + 1) (fun U ↦ ψ 0 (castCfg h U)) V - c| ≤ B₀)
    (hw₀ : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (E₀.indicator fun _ ↦ (1 : ℝ)) ≤ w₀)
    (E : ℕ → Set (ScaleTower4D G (cube4 M) (r + 1)))
    (hE : ∀ k < r + 1, MeasurableSet (E k))
    (ε w : ℕ → ℝ) (hε : ∀ k < r + 1, 0 ≤ ε k)
    (hcmp : ∀ k < r + 1, ∀ tr : ScaleTower4D G (cube4 M) (r + 1), tr ∉ E k →
      |trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (pyrAbovePred M (r + 1) R' 0 k)
            (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) (r + 1) (k + 1)
              (fun U ↦ ψ 0 (castCfg h U))
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1 ω')
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
          levelBlock s aSeq β₀ (cube4 M) (r + 1) k (fun U ↦ ψ 0 (castCfg h U))
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2| ≤ ε k)
    (hw : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      ((E k).indicator fun _ ↦ (1 : ℝ)) ≤ w k)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ 0 U| ^ (n + 2)) ≤
      θ 0 * (((2 * K₀ + B₀ * w₀) / θ 0) ^ (n + 2) +
          ((K₀ + B₀ + B₀ * w₀) / θ 0) ^ (n + 2) * w₀) +
        ∑ k ∈ Finset.range (r + 1), θ (k + 1) * ((θ (k + 1) ^ (n + 2))⁻¹ *
          (ε k ^ (n + 2) + (ε k + 2 * B) ^ (n + 2) * w k)) := by
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℕ → ℝ, ∀ k : ℕ, Mb (k + 1) =
      (θ (k + 1) ^ (n + 2))⁻¹ * (ε k ^ (n + 2) + (ε k + 2 * B) ^ (n + 2) * w k) :=
    ⟨fun i ↦ (θ i ^ (n + 2))⁻¹ *
      (ε (i - 1) ^ (n + 2) + (ε (i - 1) + 2 * B) ^ (n + 2) * w (i - 1)),
      fun k ↦ by simp only [Nat.add_sub_cancel]⟩
  have hF : Continuous
      (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦ ψ 0 (castCfg h U)) :=
    hψ.comp (continuous_castCfg (G := G) h)
  have hmom : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
            (levelDiffOfPair s aSeq β₀ M (r + 1) (fun U ↦ ψ 0 (castCfg h U)) k) tr -
          towerMeanOfPair s aSeq β₀ M (r + 1)
            (levelDiffOfPair s aSeq β₀ M (r + 1) (fun U ↦ ψ 0 (castCfg h U)) k)| /
          θ (k + 1)) ^ (n + 2)) ≤ Mb (k + 1) := by
    intro k hk
    rw [hMb k]
    refine levelDiff_scaled_moment_of_screened_comparison hs aSeq β₀ M (r + 1) R'
      (0 : Site4D (cube4 M)) hF k (hE k hk) (hε k hk) (C := 2 * B)
      (by linarith only [hB0]) (fun tr ↦ ?_) (hw k hk) (hθ (k + 1) (Nat.succ_lt_succ hk)) n
    by_cases htr : tr ∈ E k
    · have hind : (E k).indicator (fun _ ↦ (1 : ℝ)) tr = 1 := Set.indicator_of_mem htr _
      rw [hind, mul_one]
      have h2 := abs_levelBlock_comparison_le_two_mul hs aSeq β₀ M (r + 1) R'
        (0 : Site4D (cube4 M)) hF (fun U ↦ hB (castCfg h U)) k
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2
      linarith only [h2, hε k hk]
    · have hind : (E k).indicator (fun _ ↦ (1 : ℝ)) tr = 0 := Set.indicator_of_notMem htr _
      rw [hind, mul_zero, add_zero]
      exact hcmp k hk tr htr
  have key := annulus_moment_of_pinnedBlock_and_level_differences_outside_events hs aSeq β₀ h
    hR hρ hψ θ Mb hθ hsum hK₀ hB₀ hw₀nn hE₀ hout hall hw₀ n hmom
  have hS : ∑ k ∈ Finset.range (r + 1), θ (k + 1) * Mb (k + 1) =
      ∑ k ∈ Finset.range (r + 1), θ (k + 1) * ((θ (k + 1) ^ (n + 2))⁻¹ *
        (ε k ^ (n + 2) + (ε k + 2 * B) ^ (n + 2) * w k)) :=
    Finset.sum_congr rfl (fun k _ ↦ by rw [hMb k])
  rw [hS] at key
  exact key

end

end Aperanton.AnnulusMomentsInFixedOrdersFromBoundsOfTheLadderTermsOutsideEvents4D
