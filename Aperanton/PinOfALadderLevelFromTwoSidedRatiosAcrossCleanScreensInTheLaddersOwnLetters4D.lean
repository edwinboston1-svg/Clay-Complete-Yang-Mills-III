/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D
import Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-!
# The pin of a ladder level from two-sided ratios across clean screens, in the ladder's own
letters

Namespace
`Aperanton.PinOfALadderLevelFromTwoSidedRatiosAcrossCleanScreensInTheLaddersOwnLetters4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`trajCondExpect`, the conditional mean over a set of the ladder's links, with its rules for
continuous functions (`trajCondExpect_const`, `trajCondExpect_tower`, `continuous_trajCondExpect`,
`trajCondExpect_congr_on_patches`, `trajCondExpect_congr_pred`, `trajCondExpect_le_of_fibre_le`);
the tower of conditional means on a class of functions `ClassCondExpectTower` (root 912)
with its contraction in product form `classTower_product_contraction_abs` (root 1202);
`levelBlock`, `levelAbovePred` (root 971); the tower rule of the level blocks (root 981);
`pyrAbovePred` and `levelDiff_moment_of_screened_comparison` (root 2467); `iterTowerExpect4D`.

## What it states

For a ladder of `r` block steps over a box `Nc`, a coarsest field `V`, a set `Lk` of the
ladder's links (the links that vary) and a base configuration `ω₀`:

1. `basePatch`: the configuration that is `u` on `Lk` and `ω₀` off `Lk`; `capSet`: an
   increasing family of sets of links cut at an index `N`, with a top set beyond it.
2. `ladderClassTower`: the conditional means over an increasing family of sets of links inside
   `Lk`, at the configurations that agree with `ω₀` off `Lk`, are a tower on the continuous
   functions (`ClassCondExpectTower`).
3. `ladder_pin_of_ratios_and_clean_weights`: THE PIN OF A LEVEL. For an increasing family
   `S m` of sets of links inside a set `Stop` inside `Lk`, levels `lev 0 ≤ lev 1 ≤ ...`, a
   continuous `Φ` with `|Φ| ≤ B` and continuous cutoffs `χ i` with values in `[0, 1]`: if, at
   every configuration that agrees with `ω₀` off `Lk`, (a) the mean over `S (lev (i + 1))` of
   `(mean over S (lev i) of Φ - lo) χ i` lies between `exp (-δ) μ` and `exp δ μ` times the mean
   of `χ i` over `S (lev (i + 1))`, for a number `μ ≥ 0` free of the configuration, and (b) the
   mean of `χ i` over `S (lev (i + 1))` is at least `1 - p`, for `i < J`, then the mean of `Φ`
   over `Stop` at any two such configurations differs by at most
   `2 B (exp (2 δ) - 1 + 2 p) ^ J`.
4. `abs_trajCondExpect_sub_le_of_pin`: a bound `K` of the differences of the mean over `Stop`
   between the configurations that agree with `ω₀` off `Lk` and `ω₀` is a bound of the mean
   over `Stop` less the mean over `Lk`, at `ω₀`.
5. `abs_levelBlock_comparison_le_of_pin`: for the level `k` of a ladder over `cube4 M` and the
   pyramid of the radius `R` at `z`: the pin of the level block of `F` at `k + 1` over the
   links of the pyramid at the levels from `k` on gives the comparison of root 2467 at that
   point: the conditional mean of the level block at `k + 1` over those links differs from the
   level block at `k` by at most `K`. `abs_levelBlock_comparison_le_two_mul`: at every point
   that difference is at most `2 B` for `|F| ≤ B`.
6. `levelDiff_moment_of_comparison_outside_an_event`: THE LEVEL DIFFERENCE `k` IN FIXED ORDERS
   FROM THE COMPARISON OUTSIDE AN EVENT: if the comparison holds with `ε` at every point of the
   ladder outside a measurable set `E`, then the ladder's mean of
   `|pyramid mean of the level difference k - its ladder mean| ^ (m + 2)` is at most
   `ε ^ (m + 2) + (ε + 2 B) ^ (m + 2)` times the ladder's weight of `E`.

## The class of the cutoffs

The rules of `trajCondExpect` on file are rules for continuous functions, so the tower is a
tower on the continuous functions and the cutoffs `χ i` are continuous. The tower of one block
step of root 914 is a tower on the bounded measurable functions; its cutoffs are indicators.

## The controls

At `J = 0` the statement 3 is the bound `2 B` of the difference of two means of a function
below `B`. For `Stop = Lk` the statement 4 is `0 ≤ K`. For `E` empty the statement 6 is the
bound `ε ^ (m + 2)`.

## The field it works towards

The hypothesis `hmom` of root 2455 at a level `k` below the top, in the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end theorem in the form
of root 2374. With root 2467 and this module `hmom` at a level stands on the two-sided ratios
across clean screens of that level, the weights of the clean cutoffs, and the ladder's weight
of the set of points with too few such screens. The ratios and the weights are hypotheses.

## The names it supplies

`basePatch`; `basePatch_of_pos`; `basePatch_of_neg`; `basePatch_eq_self`;
`continuous_basePatch`; `patchTraj_eq_base_off`; `ladderSets_nested_of_succ`; `capSet`;
`capSet_iff_of_le`; `capSet_iff_of_lt`; `capSet_mono`; `capSet_sub_top`; `ladderClassTower`;
`ladder_pin_of_ratios_and_clean_weights`; `abs_trajCondExpect_sub_le_of_pin`;
`abs_levelBlock_comparison_le_of_pin`; `abs_levelBlock_comparison_le_two_mul`;
`levelDiff_moment_of_comparison_outside_an_event`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and sets of links.
-/

set_option autoImplicit false

namespace Aperanton.PinOfALadderLevelFromTwoSidedRatiosAcrossCleanScreensInTheLaddersOwnLetters4D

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

/-! ## Section 1. The patch onto a base configuration and the cut family of sets -/

/-- **(1) `basePatch`.** The configuration that is `u` on the links of `Lk` and the base
    configuration `ω₀` off them. -/
def basePatch {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (Lk : TrajLink4D Nc r → Prop)
    [DecidablePred Lk] (ω₀ u : TrajLink4D Nc r → G) : TrajLink4D Nc r → G :=
  fun q ↦ if Lk q then u q else ω₀ q

/-- On a link of `Lk` the patch is `u`. -/
theorem basePatch_of_pos {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (Lk : TrajLink4D Nc r → Prop)
    [DecidablePred Lk] (ω₀ u : TrajLink4D Nc r → G) {q : TrajLink4D Nc r} (h : Lk q) :
    basePatch Lk ω₀ u q = u q := by
  change (if Lk q then u q else ω₀ q) = u q
  exact ite_eq_left h

/-- Off the links of `Lk` the patch is the base configuration. -/
theorem basePatch_of_neg {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (Lk : TrajLink4D Nc r → Prop)
    [DecidablePred Lk] (ω₀ u : TrajLink4D Nc r → G) {q : TrajLink4D Nc r} (h : ¬ Lk q) :
    basePatch Lk ω₀ u q = ω₀ q := by
  change (if Lk q then u q else ω₀ q) = ω₀ q
  exact ite_eq_right h

/-- A configuration that agrees with the base configuration off `Lk` is its own patch. -/
theorem basePatch_eq_self {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ} (Lk : TrajLink4D Nc r → Prop)
    [DecidablePred Lk] (ω₀ : TrajLink4D Nc r → G) {w : TrajLink4D Nc r → G}
    (h : ∀ q, ¬ Lk q → w q = ω₀ q) : basePatch Lk ω₀ w = w := by
  funext q
  by_cases hq : Lk q
  · exact basePatch_of_pos Lk ω₀ w hq
  · rw [basePatch_of_neg Lk ω₀ w hq]
    exact (h q hq).symm

/-- The patch is continuous in the patched configuration. -/
theorem continuous_basePatch {G : Type*} [TopologicalSpace G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (Lk : TrajLink4D Nc r → Prop) [DecidablePred Lk] (ω₀ : TrajLink4D Nc r → G) :
    Continuous (basePatch Lk ω₀) := by
  refine continuous_pi fun q ↦ ?_
  by_cases hq : Lk q
  · have e : (fun u : TrajLink4D Nc r → G ↦ basePatch Lk ω₀ u q) = fun u ↦ u q := by
      funext u
      exact basePatch_of_pos Lk ω₀ u hq
    rw [e]
    exact continuous_apply q
  · have e : (fun u : TrajLink4D Nc r → G ↦ basePatch Lk ω₀ u q) = fun _ ↦ ω₀ q := by
      funext u
      exact basePatch_of_neg Lk ω₀ u hq
    rw [e]
    exact continuous_const

/-- A patch over a set of links inside `Lk` of a configuration that agrees with the base
    configuration off `Lk` agrees with it off `Lk`. -/
theorem patchTraj_eq_base_off {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ}
    (Lk P : TrajLink4D Nc r → Prop) [DecidablePred P] (hPL : ∀ q, P q → Lk q)
    (ω₀ : TrajLink4D Nc r → G) (x : Subtype P → G) {w : TrajLink4D Nc r → G}
    (h : ∀ q, ¬ Lk q → w q = ω₀ q) : ∀ q, ¬ Lk q → patchTraj P x w q = ω₀ q :=
  fun q hq ↦ (patchTraj_of_neg P x w (fun hp ↦ hq (hPL q hp))).trans (h q hq)

/-- A family of sets that grows at each index grows along `≤`. -/
theorem ladderSets_nested_of_succ {α : Type*} (S : ℕ → α → Prop)
    (hmono : ∀ (m : ℕ) (q : α), S m q → S (m + 1) q) {m M : ℕ} (hmM : m ≤ M) (q : α)
    (hq : S m q) : S M q := by
  induction M, hmM using Nat.le_induction with
  | base => exact hq
  | succ k _ ih => exact hmono k q ih

/-- **(1) `capSet`.** The family `S` up to the index `N` and the set `Stop` beyond it. -/
def capSet {Nc : Fin 4 → ℕ} {r : ℕ} (N : ℕ) (S : ℕ → TrajLink4D Nc r → Prop)
    (Stop : TrajLink4D Nc r → Prop) (m : ℕ) (q : TrajLink4D Nc r) : Prop :=
  (m ≤ N ∧ S m q) ∨ (N < m ∧ Stop q)

instance instDecidablePredCapSet {Nc : Fin 4 → ℕ} {r : ℕ} (N : ℕ)
    (S : ℕ → TrajLink4D Nc r → Prop) [∀ m, DecidablePred (S m)]
    (Stop : TrajLink4D Nc r → Prop) [DecidablePred Stop] (m : ℕ) :
    DecidablePred (capSet N S Stop m) :=
  fun q ↦ inferInstanceAs (Decidable ((m ≤ N ∧ S m q) ∨ (N < m ∧ Stop q)))

/-- Up to the index `N` the cut family is `S`. -/
theorem capSet_iff_of_le {Nc : Fin 4 → ℕ} {r : ℕ} {N : ℕ} (S : ℕ → TrajLink4D Nc r → Prop)
    (Stop : TrajLink4D Nc r → Prop) {m : ℕ} (hm : m ≤ N) (q : TrajLink4D Nc r) :
    capSet N S Stop m q ↔ S m q :=
  ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd hm (Nat.not_le.mpr h2.1)),
    fun h ↦ Or.inl ⟨hm, h⟩⟩

/-- Beyond the index `N` the cut family is `Stop`. -/
theorem capSet_iff_of_lt {Nc : Fin 4 → ℕ} {r : ℕ} {N : ℕ} (S : ℕ → TrajLink4D Nc r → Prop)
    (Stop : TrajLink4D Nc r → Prop) {m : ℕ} (hm : N < m) (q : TrajLink4D Nc r) :
    capSet N S Stop m q ↔ Stop q :=
  ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 (Nat.not_le.mpr hm)) (fun h2 ↦ h2.2),
    fun h ↦ Or.inr ⟨hm, h⟩⟩

/-- The cut family grows at each index. -/
theorem capSet_mono {Nc : Fin 4 → ℕ} {r : ℕ} {N : ℕ} {S : ℕ → TrajLink4D Nc r → Prop}
    {Stop : TrajLink4D Nc r → Prop}
    (hmono : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → S (m + 1) q)
    (htop : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → Stop q)
    (m : ℕ) (q : TrajLink4D Nc r) (h : capSet N S Stop m q) : capSet N S Stop (m + 1) q := by
  rcases h with ⟨_, hS⟩ | ⟨hm, hT⟩
  · by_cases h1 : m + 1 ≤ N
    · exact Or.inl ⟨h1, hmono m q hS⟩
    · exact Or.inr ⟨Nat.lt_of_not_le h1, htop m q hS⟩
  · exact Or.inr ⟨Nat.lt_succ_of_lt hm, hT⟩

/-- The sets of the cut family lie in `Stop`. -/
theorem capSet_sub_top {Nc : Fin 4 → ℕ} {r : ℕ} {N : ℕ} {S : ℕ → TrajLink4D Nc r → Prop}
    {Stop : TrajLink4D Nc r → Prop} (htop : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → Stop q)
    (m : ℕ) (q : TrajLink4D Nc r) (h : capSet N S Stop m q) : Stop q :=
  h.elim (fun h1 ↦ htop m q h1.2) (fun h2 ↦ h2.2)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The tower of the conditional means of a ladder over nested sets of links -/

/-- **(2) `ladderClassTower`.** THE CONDITIONAL MEANS OF A LADDER OVER AN INCREASING FAMILY OF
    SETS OF LINKS INSIDE `Lk`, AT THE CONFIGURATIONS THAT AGREE WITH `ω₀` OFF `Lk`, AS A TOWER ON
    THE CONTINUOUS FUNCTIONS. The mean of the level `m` at `u` is the conditional mean over
    `S m` at the patch of `u` onto `ω₀`; the mean of the tower is the conditional mean over
    `Stop` at `ω₀`. -/
def ladderClassTower {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (Lk : TrajLink4D Nc r → Prop) [DecidablePred Lk] (ω₀ : TrajLink4D Nc r → G)
    (S : ℕ → TrajLink4D Nc r → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → S (m + 1) q)
    (Stop : TrajLink4D Nc r → Prop) [DecidablePred Stop]
    (htop : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → Stop q)
    (hStopL : ∀ q : TrajLink4D Nc r, Stop q → Lk q) :
    ClassCondExpectTower (TrajLink4D Nc r → G) where
  Adm := fun f ↦ Continuous f
  E := fun m f u ↦ trajCondExpect G s aSeq β₀ Nc r (S m) f V (basePatch Lk ω₀ u)
  globalE := fun f ↦ trajCondExpect G s aSeq β₀ Nc r Stop f V ω₀
  adm_const := fun _ ↦ continuous_const
  adm_add := fun {f g} hf hg ↦ hf.add hg
  adm_mul := fun {f g} hf hg ↦ hf.mul hg
  adm_E := fun m {f} hf ↦
    (continuous_trajCondExpect G hs aSeq β₀ Nc r (S m) V hf).2.comp (continuous_basePatch Lk ω₀)
  E_const := fun m c u ↦ trajCondExpect_const G hs aSeq β₀ Nc r (S m) V (basePatch Lk ω₀ u) c
  globalE_const := fun c ↦ trajCondExpect_const G hs aSeq β₀ Nc r Stop V ω₀ c
  E_add := fun m {f g} hf hg u ↦
    WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
      G hs aSeq β₀ Nc r (S m) V hf hg (basePatch Lk ω₀ u)
  globalE_add := fun {f g} hf hg ↦
    WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
      G hs aSeq β₀ Nc r Stop V hf hg ω₀
  E_smul := fun m c {f} _ u ↦
    WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_const_mul
      G s aSeq β₀ Nc r (S m) f V (basePatch Lk ω₀ u) c
  globalE_smul := fun c {f} _ ↦
    WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_const_mul
      G s aSeq β₀ Nc r Stop f V ω₀ c
  E_mono := fun m {f g} hf hg hle u ↦
    trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r (S m) V hf hg (basePatch Lk ω₀ u)
      (fun _ ↦ hle _)
  globalE_mono := fun {f g} hf hg hle ↦
    trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r Stop V hf hg ω₀ (fun _ ↦ hle _)
  E_tower := fun {m M} hmM {f} hf u ↦ by
    have hsub : ∀ q : TrajLink4D Nc r, S m q → S M q :=
      fun q hq ↦ ladderSets_nested_of_succ S hmono hmM q hq
    have hcg := trajCondExpect_congr_on_patches G s aSeq β₀ Nc r (S M) V (basePatch Lk ω₀ u)
      (Ψ₁ := fun w ↦ trajCondExpect G s aSeq β₀ Nc r (S m) f V (basePatch Lk ω₀ w))
      (Ψ₂ := trajCondExpect G s aSeq β₀ Nc r (S m) f V)
      (fun x ↦ congrArg (trajCondExpect G s aSeq β₀ Nc r (S m) f V)
        (basePatch_eq_self Lk ω₀
          (patchTraj_eq_base_off Lk (S M) (fun q hq ↦ hStopL q (htop M q hq)) ω₀ x
            (fun q hq ↦ basePatch_of_neg Lk ω₀ u hq))))
    exact hcg.trans
      (trajCondExpect_tower G hs aSeq β₀ Nc r (S m) (S M) hsub V hf (basePatch Lk ω₀ u))
  globalE_tower := fun m {f} hf ↦ by
    have hcg := trajCondExpect_congr_on_patches G s aSeq β₀ Nc r Stop V ω₀
      (Ψ₁ := fun w ↦ trajCondExpect G s aSeq β₀ Nc r (S m) f V (basePatch Lk ω₀ w))
      (Ψ₂ := trajCondExpect G s aSeq β₀ Nc r (S m) f V)
      (fun x ↦ congrArg (trajCondExpect G s aSeq β₀ Nc r (S m) f V)
        (basePatch_eq_self Lk ω₀
          (patchTraj_eq_base_off Lk Stop hStopL ω₀ x (fun _ _ ↦ rfl))))
    exact hcg.trans (trajCondExpect_tower G hs aSeq β₀ Nc r (S m) Stop (htop m) V hf ω₀)

/-! ## Section 3. The pin of a level -/

/-- **(3) `ladder_pin_of_ratios_and_clean_weights`.** THE PIN OF A LEVEL OF A LADDER FROM
    TWO-SIDED RATIOS ACROSS CLEAN SCREENS. For an increasing family `S m` of sets of the ladder's
    links inside a set `Stop` inside `Lk`, levels `lev i` that do not decrease, a continuous `Φ`
    with `|Φ| ≤ B` and continuous cutoffs `χ i` with values in `[0, 1]`: if at every
    configuration that agrees with `ω₀` off `Lk` the two-sided ratios hold with `δ` and the
    cutoffs have the conditional weight at least `1 - p`, for `i < J`, then the conditional mean
    of `Φ` over `Stop` at such a configuration differs from its value at `ω₀` by at most
    `2 B (exp (2 δ) - 1 + 2 p) ^ J`. -/
theorem ladder_pin_of_ratios_and_clean_weights {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (Lk : TrajLink4D Nc r → Prop) (ω₀ : TrajLink4D Nc r → G)
    (S : ℕ → TrajLink4D Nc r → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → S (m + 1) q)
    (Stop : TrajLink4D Nc r → Prop) [DecidablePred Stop]
    (htop : ∀ (m : ℕ) (q : TrajLink4D Nc r), S m q → Stop q)
    (hStopL : ∀ q : TrajLink4D Nc r, Stop q → Lk q)
    (lev : ℕ → ℕ) (hlev : ∀ i, lev i ≤ lev (i + 1)) (J : ℕ)
    {Φ : (TrajLink4D Nc r → G) → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ ω, |Φ ω| ≤ B)
    {χ : ℕ → (TrajLink4D Nc r → G) → ℝ} (hχc : ∀ i < J, Continuous (χ i))
    (hχ : ∀ i < J, ∀ ω, 0 ≤ χ i ω ∧ χ i ω ≤ 1)
    {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hrat : ∀ i < J, ∀ lo : ℝ,
      (∀ ω : TrajLink4D Nc r → G, (∀ q, ¬ Lk q → ω q = ω₀ q) →
        lo ≤ trajCondExpect G s aSeq β₀ Nc r (S (lev i)) Φ V ω) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ ω : TrajLink4D Nc r → G, (∀ q, ¬ Lk q → ω q = ω₀ q) →
        Real.exp (-δ) * μ * trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1))) (χ i) V ω ≤
            trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1)))
              (fun ω' ↦ (trajCondExpect G s aSeq β₀ Nc r (S (lev i)) Φ V ω' - lo) * χ i ω')
              V ω ∧
          trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1)))
              (fun ω' ↦ (trajCondExpect G s aSeq β₀ Nc r (S (lev i)) Φ V ω' - lo) * χ i ω')
              V ω ≤
            Real.exp δ * μ * trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1))) (χ i) V ω)
    (hclean : ∀ i < J, ∀ ω : TrajLink4D Nc r → G, (∀ q, ¬ Lk q → ω q = ω₀ q) →
      1 - p ≤ trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1))) (χ i) V ω)
    (ω : TrajLink4D Nc r → G) (hω : ∀ q, ¬ Lk q → ω q = ω₀ q) :
    |trajCondExpect G s aSeq β₀ Nc r Stop Φ V ω -
        trajCondExpect G s aSeq β₀ Nc r Stop Φ V ω₀| ≤
      2 * B * (Real.exp (2 * δ) - 1 + 2 * p) ^ J := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = lev J := ⟨_, rfl⟩
  have hlevmono : ∀ i j : ℕ, i ≤ j → lev i ≤ lev j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hlev k)
  let T := ladderClassTower hs aSeq β₀ Nc r V Lk ω₀ (capSet N S Stop)
    (capSet_mono hmono htop) Stop (capSet_sub_top htop) hStopL
  have hTE_low : ∀ m : ℕ, m ≤ N →
      ∀ (f : (TrajLink4D Nc r → G) → ℝ) (u : TrajLink4D Nc r → G),
      T.E m f u = trajCondExpect G s aSeq β₀ Nc r (S m) f V (basePatch Lk ω₀ u) :=
    fun m hm f u ↦ trajCondExpect_congr_pred G s aSeq β₀ Nc r (capSet N S Stop m) (S m)
      (capSet_iff_of_le S Stop hm) f V (basePatch Lk ω₀ u)
  have hTE_top : ∀ (f : (TrajLink4D Nc r → G) → ℝ) (u : TrajLink4D Nc r → G),
      T.E (N + 1) f u = trajCondExpect G s aSeq β₀ Nc r Stop f V (basePatch Lk ω₀ u) :=
    fun f u ↦ trajCondExpect_congr_pred G s aSeq β₀ Nc r (capSet N S Stop (N + 1)) Stop
      (capSet_iff_of_lt S Stop (Nat.lt_succ_self N)) f V (basePatch Lk ω₀ u)
  have hoff : ∀ (u : TrajLink4D Nc r → G) (q : TrajLink4D Nc r), ¬ Lk q →
      basePatch Lk ω₀ u q = ω₀ q := fun u q hq ↦ basePatch_of_neg Lk ω₀ u hq
  have hpt : ∀ m : ℕ, m ≤ N →
      ∀ (f : (TrajLink4D Nc r → G) → ℝ) (w : TrajLink4D Nc r → G),
      (∀ q, ¬ Lk q → w q = ω₀ q) →
      T.E m f w = trajCondExpect G s aSeq β₀ Nc r (S m) f V w := by
    intro m hm f w hw
    rw [hTE_low m hm f w, basePatch_eq_self Lk ω₀ hw]
  have hΦa : T.Adm Φ := hΦ
  have hχa : ∀ i < J, T.Adm (χ i) := hχc
  have hratT : ∀ i < J, ∀ lo : ℝ, (∀ u, lo ≤ T.E (lev i) Φ u) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ u,
        Real.exp (-δ) * μ * T.E (lev (i + 1)) (χ i) u ≤
            T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') u ∧
          T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') u ≤
            Real.exp δ * μ * T.E (lev (i + 1)) (χ i) u := by
    intro i hi lo hlo
    have hli : lev i ≤ N := by
      rw [hN]
      exact hlevmono i J hi.le
    have hli1 : lev (i + 1) ≤ N := by
      rw [hN]
      exact hlevmono (i + 1) J (Nat.succ_le_of_lt hi)
    obtain ⟨μ, hμ, hμb⟩ := hrat i hi lo (fun w hw ↦ by
      have h := hlo w
      rw [hpt (lev i) hli Φ w hw] at h
      exact h)
    refine ⟨μ, hμ, fun u ↦ ?_⟩
    have hb := hμb (basePatch Lk ω₀ u) (hoff u)
    have e1 : T.E (lev (i + 1)) (χ i) u =
        trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1))) (χ i) V (basePatch Lk ω₀ u) :=
      hTE_low (lev (i + 1)) hli1 (χ i) u
    have e2 : T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') u =
        trajCondExpect G s aSeq β₀ Nc r (S (lev (i + 1)))
          (fun ω' ↦ (trajCondExpect G s aSeq β₀ Nc r (S (lev i)) Φ V ω' - lo) * χ i ω') V
          (basePatch Lk ω₀ u) := by
      rw [hTE_low (lev (i + 1)) hli1 _ u]
      refine trajCondExpect_congr_on_patches G s aSeq β₀ Nc r (S (lev (i + 1))) V
        (basePatch Lk ω₀ u) (fun x ↦ ?_)
      have h := hpt (lev i) hli Φ (patchTraj (S (lev (i + 1))) x (basePatch Lk ω₀ u))
        (patchTraj_eq_base_off Lk (S (lev (i + 1))) (fun q hq ↦ hStopL q (htop _ q hq)) ω₀ x
          (hoff u))
      exact congrArg
        (fun t : ℝ ↦ (t - lo) * χ i (patchTraj (S (lev (i + 1))) x (basePatch Lk ω₀ u))) h
    rw [e1, e2]
    exact hb
  have hcleanT : ∀ i < J, ∀ u, 1 - p ≤ T.E (lev (i + 1)) (χ i) u := by
    intro i hi u
    have hli1 : lev (i + 1) ≤ N := by
      rw [hN]
      exact hlevmono (i + 1) J (Nat.succ_le_of_lt hi)
    rw [hTE_low (lev (i + 1)) hli1 (χ i) u]
    exact hclean i hi (basePatch Lk ω₀ u) (hoff u)
  have hM : lev J ≤ N + 1 := by
    rw [hN]
    exact Nat.le_succ (lev J)
  have hfin :=
    OneRungShieldInProductFormAcrossCleanStrideGroups4D.classTower_product_contraction_abs
      T lev hlev J hδ hp hp1 hΦa hB hχa hχ hratT hcleanT (N + 1) hM ω
  rw [hTE_top Φ ω, basePatch_eq_self Lk ω₀ hω] at hfin
  exact hfin

/-- **(4) `abs_trajCondExpect_sub_le_of_pin`.** A bound `K` of the differences of the
    conditional mean over `Stop` between the configurations that agree with `ω₀` off `Lk` and
    `ω₀` bounds the conditional mean over `Stop` less the conditional mean over `Lk`, at `ω₀`. -/
theorem abs_trajCondExpect_sub_le_of_pin {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (Lk Stop : TrajLink4D Nc r → Prop) [DecidablePred Lk] [DecidablePred Stop]
    (hStopL : ∀ q : TrajLink4D Nc r, Stop q → Lk q)
    {Φ : (TrajLink4D Nc r → G) → ℝ} (hΦ : Continuous Φ) (ω₀ : TrajLink4D Nc r → G) {K : ℝ}
    (hpin : ∀ ω : TrajLink4D Nc r → G, (∀ q, ¬ Lk q → ω q = ω₀ q) →
      |trajCondExpect G s aSeq β₀ Nc r Stop Φ V ω -
        trajCondExpect G s aSeq β₀ Nc r Stop Φ V ω₀| ≤ K) :
    |trajCondExpect G s aSeq β₀ Nc r Stop Φ V ω₀ -
        trajCondExpect G s aSeq β₀ Nc r Lk Φ V ω₀| ≤ K := by
  have hg : Continuous (trajCondExpect G s aSeq β₀ Nc r Stop Φ V) :=
    (continuous_trajCondExpect G hs aSeq β₀ Nc r Stop V hΦ).2
  have htow := trajCondExpect_tower G hs aSeq β₀ Nc r Stop Lk hStopL V hΦ ω₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = trajCondExpect G s aSeq β₀ Nc r Stop Φ V ω₀ := ⟨_, rfl⟩
  have hfib : ∀ x : Subtype Lk → G,
      |trajCondExpect G s aSeq β₀ Nc r Stop Φ V (patchTraj Lk x ω₀) - c₀| ≤ K := by
    intro x
    rw [hc₀]
    exact hpin (patchTraj Lk x ω₀) (fun q hq ↦ patchTraj_of_neg Lk x ω₀ hq)
  have hup := trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r Lk V hg
    (continuous_const : Continuous fun _ : TrajLink4D Nc r → G ↦ c₀ + K) ω₀
    (fun x ↦ by
      have h := (abs_le.mp (hfib x)).2
      linarith only [h])
  have hlo := trajCondExpect_le_of_fibre_le G hs aSeq β₀ Nc r Lk V
    (continuous_const : Continuous fun _ : TrajLink4D Nc r → G ↦ c₀ - K) hg ω₀
    (fun x ↦ by
      have h := (abs_le.mp (hfib x)).1
      linarith only [h])
  rw [trajCondExpect_const G hs aSeq β₀ Nc r Lk V ω₀ (c₀ + K), htow] at hup
  rw [trajCondExpect_const G hs aSeq β₀ Nc r Lk V ω₀ (c₀ - K), htow] at hlo
  rw [← hc₀]
  exact abs_le.mpr ⟨by linarith only [hup], by linarith only [hlo]⟩

/-! ## Section 4. The comparison of root 2467 from the pin, and the level difference -/

/-- **(5) `abs_levelBlock_comparison_le_of_pin`.** For the level `k` of a ladder over `cube4 M`
    and the pyramid of the radius `R` at `z`: a pin `K` of the level block of `F` at `k + 1`
    over the links of the pyramid at the levels from `k` on gives the comparison of root 2467
    at that point with the bound `K`. -/
theorem abs_levelBlock_comparison_le_of_pin {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (k : ℕ)
    (V : Link4D (cube4 M) → G) (ω₀ : TrajLink4D (cube4 M) r → G) {K : ℝ}
    (hpin : ∀ ω : TrajLink4D (cube4 M) r → G,
      (∀ q, ¬ levelAbovePred (cube4 M) r k q → ω q = ω₀ q) →
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
            (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F V ω') V ω -
          trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
            (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F V ω') V ω₀| ≤ K) :
    |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F V ω') V ω₀ -
        levelBlock s aSeq β₀ (cube4 M) r k F V ω₀| ≤ K := by
  have e :=
    DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D.levelBlock_eq_trajCondExpect_succ
      hs aSeq β₀ (cube4 M) r k hF V ω₀
  rw [e]
  exact abs_trajCondExpect_sub_le_of_pin hs aSeq β₀ (cube4 M) r V
    (levelAbovePred (cube4 M) r k) (pyrAbovePred M r R z k) (fun _ hq ↦ hq.2)
    (continuous_levelBlock hs aSeq β₀ (cube4 M) r (k + 1) hF V) ω₀ hpin

/-- **(5) `abs_levelBlock_comparison_le_two_mul`.** At every point the comparison of root 2467
    is at most `2 B` for `|F| ≤ B`. -/
theorem abs_levelBlock_comparison_le_two_mul {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ U, |F U| ≤ B) (k : ℕ)
    (V : Link4D (cube4 M) → G) (ω₀ : TrajLink4D (cube4 M) r → G) :
    |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F V ω') V ω₀ -
        levelBlock s aSeq β₀ (cube4 M) r k F V ω₀| ≤ 2 * B := by
  have hb : ∀ (j : ℕ) (ω : TrajLink4D (cube4 M) r → G),
      |levelBlock s aSeq β₀ (cube4 M) r j F V ω| ≤ B := fun j ω ↦
    WalshRungTermsAndThePyramidMeanAtEveryExterior4D.abs_trajCondExpect_le_of_abs_le
      G hs aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r j) V
      (hF.comp (continuous_trajTopConfig G V)) (fun _ ↦ hB _) ω
  have h1 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.abs_trajCondExpect_le_of_abs_le
    G hs aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k) V
    (continuous_levelBlock hs aSeq β₀ (cube4 M) r (k + 1) hF V) (hb (k + 1)) ω₀
  have h2 := hb k ω₀
  calc |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F V ω') V ω₀ -
        levelBlock s aSeq β₀ (cube4 M) r k F V ω₀|
      ≤ |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F V ω') V ω₀| +
        |levelBlock s aSeq β₀ (cube4 M) r k F V ω₀| := abs_sub _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

/-- **(6) `levelDiff_moment_of_comparison_outside_an_event`.** THE LEVEL DIFFERENCE `k` OF A
    LADDER IN FIXED ORDERS FROM THE COMPARISON OUTSIDE AN EVENT. If the comparison of root 2467
    holds with `ε` at every point of the ladder outside a measurable set `E`, then for
    `|F| ≤ B` the ladder's mean of
    `|pyramid mean of the level difference k - its ladder mean| ^ (m + 2)` is at most
    `ε ^ (m + 2) + (ε + 2 B) ^ (m + 2)` times the ladder's weight of `E`. -/
theorem levelDiff_moment_of_comparison_outside_an_event {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ U, |F U| ≤ B) (k : ℕ)
    {E : Set (ScaleTower4D G (cube4 M) r)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 ≤ ε)
    (hout : ∀ tr : ScaleTower4D G (cube4 M) r, tr ∉ E →
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
            (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 ω')
            (towerToTrajHomeomorph G (cube4 M) r tr).1
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
          levelBlock s aSeq β₀ (cube4 M) r k F
            (towerToTrajHomeomorph G (cube4 M) r tr).1
            (towerToTrajHomeomorph G (cube4 M) r tr).2| ≤ ε)
    (m : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrMeanOfPair s aSeq β₀ M r R z (levelDiffOfPair s aSeq β₀ M r F k) tr -
          towerMeanOfPair s aSeq β₀ M r (levelDiffOfPair s aSeq β₀ M r F k)| ^ (m + 2)) ≤
      ε ^ (m + 2) + (ε + 2 * B) ^ (m + 2) *
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r (E.indicator fun _ ↦ (1 : ℝ)) := by
  refine levelDiff_moment_of_screened_comparison hs aSeq β₀ M r R z hF k hE hε (C := 2 * B)
    (fun tr ↦ ?_) m
  by_cases htr : tr ∈ E
  · have hind : E.indicator (fun _ ↦ (1 : ℝ)) tr = 1 := Set.indicator_of_mem htr _
    rw [hind, mul_one]
    have h := abs_levelBlock_comparison_le_two_mul hs aSeq β₀ M r R z hF hB k
      (towerToTrajHomeomorph G (cube4 M) r tr).1 (towerToTrajHomeomorph G (cube4 M) r tr).2
    linarith only [h, hε]
  · have hind : E.indicator (fun _ ↦ (1 : ℝ)) tr = 0 := Set.indicator_of_notMem htr _
    rw [hind, mul_zero, add_zero]
    exact hout tr htr

end

end Aperanton.PinOfALadderLevelFromTwoSidedRatiosAcrossCleanScreensInTheLaddersOwnLetters4D
