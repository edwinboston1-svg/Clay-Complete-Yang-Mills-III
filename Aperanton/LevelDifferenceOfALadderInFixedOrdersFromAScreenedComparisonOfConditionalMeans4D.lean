/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D
import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

/-!
# The level difference of a ladder at every level, in fixed orders, from a screened comparison
of two conditional means

Namespace
`Aperanton.LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`iterTowerExpect4D`, `iterTowerBoltzmann4D`, `towerHaar4D` (the ladder and its mean);
`pyrMeanOfPair`, `towerMeanOfPair` (root 2206); `levelBlock`, `levelAbovePred` (root 971);
`levelDiffOfPair` (root 2213); the tower rule of the level blocks
(`levelBlock_eq_trajCondExpect_succ`, root 981); the conditional mean over a set of the
ladder's links `trajCondExpect` with `continuous_trajCondExpect_joint` and
`iterTowerExpect4D_mul_trajCondExpect_eq` (root 899); the statements of the module of the top
rung: `iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice`,
`trajCondExpect_sub_of_patch_invariant`, `levelBlock_patchTraj_of_level`; Wilson's weight
through the ladder.

## What it states

For a ladder of `r` block steps over the box `cube4 M`, a pyramid of the radius `R` at `z`, a
continuous function `F` of the finest configuration and a level `k`: the level difference
`levelDiffOfPair F k` is the level block of `F` at `k + 1` less the level block at `k`.

1. `iterTowerExpect4D_le_const_add_mul_indicator`: a continuous function of the ladder below
   `c₁ + c₂ 1_E`, `E` a measurable set of the ladder's points, has its ladder mean at most
   `c₁ + c₂` times the ladder's weight of `E` (every number of rungs, every sharpness).
2. `iterTowerExpect4D_abs_div_pow_le`: a bound `T` of the ladder's mean of `|X| ^ q` gives the
   bound `(θ ^ q)⁻¹ T` of the ladder's mean of `(|X| / θ) ^ q`.
3. `towerMeanOfPair_levelDiffOfPair_eq_zero`: the ladder's mean of every level difference is
   zero.
4. `pyrAbovePred`: the links of the pyramid at the levels from `k` on;
   `trajCondExpect_pyrAbovePred_levelDiff_eq`: the conditional mean of the level difference
   `k` over those links is the conditional mean of the level block at `k + 1` over them less
   the level block at `k`.
5. `levelDiff_moment_of_screened_comparison`: THE LEVEL DIFFERENCE `k` IN FIXED ORDERS. If at
   every point of the ladder the conditional mean of the level block at `k + 1` over the links
   of the pyramid at the levels from `k` on differs from the level block at `k` (its
   conditional mean over ALL links at the levels from `k` on) by at most `ε + C 1_E`, `E` a
   measurable set of the ladder's points, then the ladder's mean of
   `|pyramid mean of the level difference k - its ladder mean| ^ (m + 2)` is at most
   `ε ^ (m + 2) + (ε + C) ^ (m + 2)` times the ladder's weight of `E`.
6. `levelDiff_scaled_moment_of_screened_comparison`: the same bound in the form of the
   hypothesis `hmom` of root 2455: the ladder's mean of
   `(|pyramid mean of the level difference k - its ladder mean| / θ) ^ (m + 2)` is at most
   `(θ ^ (m + 2))⁻¹ (ε ^ (m + 2) + (ε + C) ^ (m + 2) W)` for every bound `W` of the ladder's
   weight of `E`.

## The constants at the values the hypotheses force

At the top level of a ladder of `r + 1` block steps the comparison holds with
`ε = 4 B (1 / 2) ^ J`, `C = 4 B` and `E` the coarse fields of the level `r` with fewer than
`3 J + 1` smooth screens (the module of the top rung, with the pin of root 1696 for Wilson's
weight); the bound of 5 is then that of the top rung with `(4 B (1 / 2) ^ J + 4 B) ^ (m + 2)`
in the place of `(8 B) ^ (m + 2)`.

## The controls

For `E` empty the statement 5 is the bound `ε ^ (m + 2)` of a function below `ε`. For a
constant `F` every level difference is zero and the comparison holds with `ε = 0`, `C = 0`. At
`c₂ = 0` the statement 1 is the bound of a mean by a bound of the function.

## The field it works towards

The hypothesis `hmom` of root 2455 at the levels below the top (the moments of the level
differences `k < r`), in the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
second premise of the end theorem in the form of root 2374. After this module `hmom` at a level
`k` stands on two statements at that level: the comparison of the two conditional means at
every point of the ladder outside an event, and the ladder's weight of the event.

## The names it supplies

`iterTowerExpect4D_le_const_add_mul_indicator`; `iterTowerExpect4D_abs_div_pow_le`;
`towerMeanOfPair_levelDiffOfPair_eq_zero`; `pyrAbovePred`;
`trajCondExpect_pyrAbovePred_levelDiff_eq`; `levelDiff_moment_of_screened_comparison`;
`levelDiff_scaled_moment_of_screened_comparison`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder, pyramid and level.
-/

set_option autoImplicit false

namespace Aperanton.LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D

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

/-- **(4) `pyrAbovePred`.** The links of the pyramid of the radius `R` at `z` at the levels from
    `k` on. -/
def pyrAbovePred (M r R : ℕ) (z : Site4D (cube4 M)) (k : ℕ) (q : TrajLink4D (cube4 M) r) :
    Prop :=
  pyrLinkPred M r R z q ∧ levelAbovePred (cube4 M) r k q

instance instDecidablePredPyrAbovePred (M r R : ℕ) (z : Site4D (cube4 M)) (k : ℕ) :
    DecidablePred (pyrAbovePred M r R z k) :=
  fun q ↦ inferInstanceAs
    (Decidable (pyrLinkPred M r R z q ∧ levelAbovePred (cube4 M) r k q))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The ladder's mean of a function below a constant plus an indicator -/

/-- **(1) `iterTowerExpect4D_le_const_add_mul_indicator`.** Under the ladder of `r` block steps,
    a continuous function `Φ` of the ladder's points that is at most `c₁` plus `c₂` times the
    indicator of a measurable set `E` has its mean at most `c₁` plus `c₂` times the weight of
    `E`. -/
theorem iterTowerExpect4D_le_const_add_mul_indicator
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Φ : ScaleTower4D G Nc r → ℝ} (hΦ : Continuous Φ)
    {E : Set (ScaleTower4D G Nc r)} (hE : MeasurableSet E) {c₁ c₂ : ℝ}
    (hle : ∀ tr : ScaleTower4D G Nc r, Φ tr ≤ c₁ + c₂ * E.indicator (fun _ ↦ (1 : ℝ)) tr) :
    iterTowerExpect4D G s aSeq β₀ Nc r Φ ≤
      c₁ + c₂ * iterTowerExpect4D G s aSeq β₀ Nc r (E.indicator fun _ ↦ (1 : ℝ)) := by
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc r) :=
    (continuous_iterTowerKerProd G hs aSeq Nc r).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig r))
  have : IsProbabilityMeasure (towerHaar4D G Nc r) := instIsProbTowerHaar4D G Nc r
  have hint_B : Integrable (iterTowerBoltzmann4D G s aSeq β₀ Nc r) (towerHaar4D G Nc r) :=
    hB_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Φ : Integrable (fun tr : ScaleTower4D G Nc r ↦
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * Φ tr) (towerHaar4D G Nc r) :=
    (hB_c.mul hΦ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (fun tr : ScaleTower4D G Nc r ↦
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * E.indicator (fun _ ↦ (1 : ℝ)) tr)
      (towerHaar4D G Nc r) := by
    have heq : (fun tr : ScaleTower4D G Nc r ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * E.indicator (fun _ ↦ (1 : ℝ)) tr) =
        E.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc r) := by
      funext tr
      by_cases h : tr ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact hint_B.indicator hE
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G Nc r,
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    exact wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
  have hsum_int : Integrable (fun tr : ScaleTower4D G Nc r ↦
      c₁ * iterTowerBoltzmann4D G s aSeq β₀ Nc r tr +
        c₂ * (iterTowerBoltzmann4D G s aSeq β₀ Nc r tr *
          E.indicator (fun _ ↦ (1 : ℝ)) tr)) (towerHaar4D G Nc r) :=
    (hint_B.const_mul c₁).add (hint_ind.const_mul c₂)
  have hpt : ∀ tr : ScaleTower4D G Nc r,
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * Φ tr ≤
        c₁ * iterTowerBoltzmann4D G s aSeq β₀ Nc r tr +
          c₂ * (iterTowerBoltzmann4D G s aSeq β₀ Nc r tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr) := by
    intro tr
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc r tr :=
      (mul_pos (iterTowerKerProd_pos G hs aSeq Nc r tr) (Real.exp_pos _)).le
    have hm := mul_le_mul_of_nonneg_left (hle tr) hB_nn
    have e : iterTowerBoltzmann4D G s aSeq β₀ Nc r tr *
          (c₁ + c₂ * E.indicator (fun _ ↦ (1 : ℝ)) tr) =
        c₁ * iterTowerBoltzmann4D G s aSeq β₀ Nc r tr +
          c₂ * (iterTowerBoltzmann4D G s aSeq β₀ Nc r tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr) := by
      ring
    rw [e] at hm
    exact hm
  have h1 := MeasureTheory.integral_mono hint_Φ hsum_int hpt
  have h2 : (∫ tr : ScaleTower4D G Nc r,
        (c₁ * iterTowerBoltzmann4D G s aSeq β₀ Nc r tr +
          c₂ * (iterTowerBoltzmann4D G s aSeq β₀ Nc r tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr)) ∂(towerHaar4D G Nc r)) =
      c₁ * (∫ tr : ScaleTower4D G Nc r,
          iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r)) +
        c₂ * (∫ tr : ScaleTower4D G Nc r,
          iterTowerBoltzmann4D G s aSeq β₀ Nc r tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr ∂(towerHaar4D G Nc r)) := by
    rw [MeasureTheory.integral_add (hint_B.const_mul c₁) (hint_ind.const_mul c₂),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [h2] at h1
  unfold iterTowerExpect4D
  exact div_le_const_add_mul_div hZ_pos h1

/-- **(2) `iterTowerExpect4D_abs_div_pow_le`.** A bound `T` of the ladder's mean of `|X| ^ q`
    gives the bound `(θ ^ q)⁻¹ T` of the ladder's mean of `(|X| / θ) ^ q`, for `θ > 0`. -/
theorem iterTowerExpect4D_abs_div_pow_le
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {X : ScaleTower4D G Nc r → ℝ} (hX : Continuous X) {θ T : ℝ} (hθ : 0 < θ) (q : ℕ)
    (h : iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ |X tr| ^ q) ≤ T) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ (|X tr| / θ) ^ q) ≤ (θ ^ q)⁻¹ * T := by
  have hXc : Continuous (fun tr : ScaleTower4D G Nc r ↦ |X tr| ^ q) := (hX.abs).pow _
  have hscale := iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r
    (continuous_const : Continuous fun _ : ScaleTower4D G Nc r ↦ (0 : ℝ)) hXc ((θ ^ q)⁻¹)
  rw [iterTowerExpect4D_const G hs aSeq β₀ Nc r 0, zero_add] at hscale
  have hc0 : (0 : ℝ) ≤ (θ ^ q)⁻¹ := inv_nonneg.mpr (pow_nonneg hθ.le _)
  have hfun : (fun tr : ScaleTower4D G Nc r ↦ (|X tr| / θ) ^ q) =
      fun tr ↦ (0 : ℝ) + (θ ^ q)⁻¹ * |X tr| ^ q := by
    funext tr
    rw [div_pow]
    ring
  rw [hfun, hscale]
  exact mul_le_mul_of_nonneg_left h hc0

/-! ## Section 2. The level differences -/

/-- **(3) `towerMeanOfPair_levelDiffOfPair_eq_zero`.** The ladder's mean of the level difference
    of a continuous function at every level is zero. -/
theorem towerMeanOfPair_levelDiffOfPair_eq_zero {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (k : ℕ) :
    towerMeanOfPair s aSeq β₀ M r (levelDiffOfPair s aSeq β₀ M r F k) = 0 := by
  have hΦc := continuous_levelDiffOfPair hs aSeq β₀ M r hF k
  have h := iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ (cube4 M) r
    (levelAbovePred (cube4 M) r k)
    (G_ext := fun _ : TrajLink4D (cube4 M) r → G ↦ (1 : ℝ))
    (Φ := levelDiffOfPair s aSeq β₀ M r F k) continuous_const hΦc (fun _ _ _ ↦ rfl)
  have hin : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      trajCondExpect G s aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r k)
        (fun ω' ↦ levelDiffOfPair s aSeq β₀ M r F k (p.1, ω')) p.1 p.2 = 0 := by
    intro p
    have hfun : (fun ω' : TrajLink4D (cube4 M) r → G ↦
          levelDiffOfPair s aSeq β₀ M r F k (p.1, ω')) =
        fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F p.1 ω' -
          levelBlock s aSeq β₀ (cube4 M) r k F p.1 ω' := by
      funext ω'
      rfl
    have hsub := trajCondExpect_sub_of_patch_invariant hs aSeq β₀ (cube4 M) r
      (levelAbovePred (cube4 M) r k) p.1
      (continuous_levelBlock hs aSeq β₀ (cube4 M) r (k + 1) hF p.1)
      (continuous_levelBlock hs aSeq β₀ (cube4 M) r k hF p.1)
      (fun u_in ω ↦ levelBlock_patchTraj_of_level s aSeq β₀ (cube4 M) r k
        (levelAbovePred (cube4 M) r k) (fun _ hq ↦ hq) F p.1 u_in ω) p.2
    have e :=
      DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D.levelBlock_eq_trajCondExpect_succ
        hs aSeq β₀ (cube4 M) r k hF p.1 p.2
    rw [hfun, hsub]
    exact sub_eq_zero.mpr e.symm
  have e1 : (fun tr : ScaleTower4D G (cube4 M) r ↦
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
      fun tr ↦ (1 : ℝ) * levelDiffOfPair s aSeq β₀ M r F k
        (towerToTrajHomeomorph G (cube4 M) r tr) := by
    funext tr
    exact (one_mul _).symm
  have e2 : (fun tr : ScaleTower4D G (cube4 M) r ↦
        (1 : ℝ) * trajCondExpect G s aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r k)
          (fun ω' ↦ levelDiffOfPair s aSeq β₀ M r F k
            ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2) =
      fun _ ↦ (0 : ℝ) := by
    funext tr
    rw [hin (towerToTrajHomeomorph G (cube4 M) r tr)]
    exact mul_zero _
  unfold towerMeanOfPair
  rw [e1, h, e2]
  exact iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r 0

/-- **(4) `trajCondExpect_pyrAbovePred_levelDiff_eq`.** The conditional mean of the level
    difference `k` over the links of the pyramid at the levels from `k` on is the conditional
    mean of the level block at `k + 1` over those links less the level block at `k`. -/
theorem trajCondExpect_pyrAbovePred_levelDiff_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (k : ℕ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) :
    trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
        (fun ω' ↦ levelDiffOfPair s aSeq β₀ M r F k (p.1, ω')) p.1 p.2 =
      trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F p.1 ω') p.1 p.2 -
        levelBlock s aSeq β₀ (cube4 M) r k F p.1 p.2 := by
  have hfun : (fun ω' : TrajLink4D (cube4 M) r → G ↦
        levelDiffOfPair s aSeq β₀ M r F k (p.1, ω')) =
      fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F p.1 ω' -
        levelBlock s aSeq β₀ (cube4 M) r k F p.1 ω' := by
    funext ω'
    rfl
  rw [hfun]
  exact trajCondExpect_sub_of_patch_invariant hs aSeq β₀ (cube4 M) r
    (pyrAbovePred M r R z k) p.1
    (continuous_levelBlock hs aSeq β₀ (cube4 M) r (k + 1) hF p.1)
    (continuous_levelBlock hs aSeq β₀ (cube4 M) r k hF p.1)
    (fun u_in ω ↦ levelBlock_patchTraj_of_level s aSeq β₀ (cube4 M) r k
      (pyrAbovePred M r R z k) (fun _ hq ↦ hq.2) F p.1 u_in ω) p.2

/-! ## Section 3. The level difference in fixed orders -/

/-- **(5) `levelDiff_moment_of_screened_comparison`.** THE LEVEL DIFFERENCE `k` OF A LADDER IN
    FIXED ORDERS FROM A SCREENED COMPARISON. For a ladder of `r` block steps over the box
    `cube4 M`, a pyramid of the radius `R` at `z`, a continuous function `F` of the finest
    configuration, a level `k` and a measurable set `E` of the ladder's points: if at every
    point of the ladder the conditional mean of the level block of `F` at `k + 1` over the
    links of the pyramid at the levels from `k` on differs from the level block at `k` by at
    most `ε + C 1_E`, then the ladder's mean of
    `|pyramid mean of the level difference k - its ladder mean| ^ (m + 2)` is at most
    `ε ^ (m + 2) + (ε + C) ^ (m + 2)` times the ladder's weight of `E`. -/
theorem levelDiff_moment_of_screened_comparison {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (k : ℕ)
    {E : Set (ScaleTower4D G (cube4 M) r)} (hE : MeasurableSet E) {ε C : ℝ} (hε : 0 ≤ ε)
    (hcmp : ∀ tr : ScaleTower4D G (cube4 M) r,
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
            (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 ω')
            (towerToTrajHomeomorph G (cube4 M) r tr).1
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
          levelBlock s aSeq β₀ (cube4 M) r k F
            (towerToTrajHomeomorph G (cube4 M) r tr).1
            (towerToTrajHomeomorph G (cube4 M) r tr).2| ≤
        ε + C * E.indicator (fun _ ↦ (1 : ℝ)) tr)
    (m : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrMeanOfPair s aSeq β₀ M r R z (levelDiffOfPair s aSeq β₀ M r F k) tr -
          towerMeanOfPair s aSeq β₀ M r (levelDiffOfPair s aSeq β₀ M r F k)| ^ (m + 2)) ≤
      ε ^ (m + 2) + (ε + C) ^ (m + 2) *
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r (E.indicator fun _ ↦ (1 : ℝ)) := by
  -- the ladder's mean of the level difference is zero
  have htm := towerMeanOfPair_levelDiffOfPair_eq_zero hs aSeq β₀ M r hF k
  have hL : (fun tr : ScaleTower4D G (cube4 M) r ↦
        |pyrMeanOfPair s aSeq β₀ M r R z (levelDiffOfPair s aSeq β₀ M r F k) tr -
          towerMeanOfPair s aSeq β₀ M r (levelDiffOfPair s aSeq β₀ M r F k)| ^ (m + 2)) =
      fun tr ↦ |pyrMeanOfPair s aSeq β₀ M r R z
        (levelDiffOfPair s aSeq β₀ M r F k) tr| ^ (m + 2) := by
    funext tr
    rw [htm, sub_zero]
  rw [hL]
  -- the pyramid's mean against the slice over the links of the pyramid from the level k on
  have h8 := iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice hs aSeq β₀ M r R z
    (pyrAbovePred M r R z k) (fun _ hq ↦ hq.1)
    (Φ := levelDiffOfPair s aSeq β₀ M r F k)
    (continuous_levelDiffOfPair hs aSeq β₀ M r hF k) m
  -- the bound at every point of the ladder
  have hpt : ∀ tr : ScaleTower4D G (cube4 M) r,
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelDiffOfPair s aSeq β₀ M r F k
            ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2| ^ (m + 2) ≤
        ε ^ (m + 2) + (ε + C) ^ (m + 2) * E.indicator (fun _ ↦ (1 : ℝ)) tr := by
    intro tr
    rw [trajCondExpect_pyrAbovePred_levelDiff_eq hs aSeq β₀ M r R z hF k
      (towerToTrajHomeomorph G (cube4 M) r tr)]
    have hd := hcmp tr
    by_cases htr : tr ∈ E
    · have hind : E.indicator (fun _ ↦ (1 : ℝ)) tr = 1 := Set.indicator_of_mem htr _
      rw [hind, mul_one] at hd
      rw [hind, mul_one]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hd (m + 2)
      have h2 : (0 : ℝ) ≤ ε ^ (m + 2) := pow_nonneg hε _
      linarith only [h1, h2]
    · have hind : E.indicator (fun _ ↦ (1 : ℝ)) tr = 0 := Set.indicator_of_notMem htr _
      rw [hind, mul_zero, add_zero] at hd
      rw [hind, mul_zero, add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) hd (m + 2)
  have hΦc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
          (fun ω' ↦ levelDiffOfPair s aSeq β₀ M r F k
            ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2| ^ (m + 2)) :=
    ((((continuous_trajCondExpect_joint G hs aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
      (continuous_levelDiffOfPair hs aSeq β₀ M r hF k)).comp
        (towerToTrajHomeomorph G (cube4 M) r).continuous).abs).pow _)
  have h6 := iterTowerExpect4D_le_const_add_mul_indicator hs aSeq β₀ (cube4 M) r hΦc hE hpt
  exact h8.trans h6

/-- **(6) `levelDiff_scaled_moment_of_screened_comparison`.** The bound of
    `levelDiff_moment_of_screened_comparison` in the form of the hypothesis `hmom` of root
    2455: for `θ > 0` and a bound `W` of the ladder's weight of `E`, the ladder's mean of
    `(|pyramid mean of the level difference k - its ladder mean| / θ) ^ (m + 2)` is at most
    `(θ ^ (m + 2))⁻¹ (ε ^ (m + 2) + (ε + C) ^ (m + 2) W)`. -/
theorem levelDiff_scaled_moment_of_screened_comparison {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (k : ℕ)
    {E : Set (ScaleTower4D G (cube4 M) r)} (hE : MeasurableSet E) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C)
    (hcmp : ∀ tr : ScaleTower4D G (cube4 M) r,
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrAbovePred M r R z k)
            (fun ω' ↦ levelBlock s aSeq β₀ (cube4 M) r (k + 1) F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 ω')
            (towerToTrajHomeomorph G (cube4 M) r tr).1
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
          levelBlock s aSeq β₀ (cube4 M) r k F
            (towerToTrajHomeomorph G (cube4 M) r tr).1
            (towerToTrajHomeomorph G (cube4 M) r tr).2| ≤
        ε + C * E.indicator (fun _ ↦ (1 : ℝ)) tr)
    {W : ℝ}
    (hW : iterTowerExpect4D G s aSeq β₀ (cube4 M) r (E.indicator fun _ ↦ (1 : ℝ)) ≤ W)
    {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (levelDiffOfPair s aSeq β₀ M r F k) tr -
          towerMeanOfPair s aSeq β₀ M r (levelDiffOfPair s aSeq β₀ M r F k)| / θ) ^
            (m + 2)) ≤
      (θ ^ (m + 2))⁻¹ * (ε ^ (m + 2) + (ε + C) ^ (m + 2) * W) := by
  have h5 := levelDiff_moment_of_screened_comparison hs aSeq β₀ M r R z hF k hE hε hcmp m
  have hc2 : (0 : ℝ) ≤ (ε + C) ^ (m + 2) := pow_nonneg (add_nonneg hε hC) _
  have h7 := mul_le_mul_of_nonneg_left hW hc2
  have hT : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
      (fun tr ↦ |pyrMeanOfPair s aSeq β₀ M r R z (levelDiffOfPair s aSeq β₀ M r F k) tr -
        towerMeanOfPair s aSeq β₀ M r (levelDiffOfPair s aSeq β₀ M r F k)| ^ (m + 2)) ≤
      ε ^ (m + 2) + (ε + C) ^ (m + 2) * W := h5.trans (add_le_add le_rfl h7)
  exact iterTowerExpect4D_abs_div_pow_le hs aSeq β₀ (cube4 M) r
    ((continuous_pyrMeanOfPair hs aSeq β₀ M r R z
      (continuous_levelDiffOfPair hs aSeq β₀ M r hF k)).sub continuous_const) hθ (m + 2) hT

end

end Aperanton.LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D
