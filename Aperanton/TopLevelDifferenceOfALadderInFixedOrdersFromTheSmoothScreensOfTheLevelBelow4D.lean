/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
import Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D

/-!
# The top level difference of a ladder, in fixed orders, from the smooth screens of the level
below the finest

Namespace
`Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`iterTowerExpect4D`, `pyrMeanOfPair`, `towerMeanOfPair` (roots 890, 2206); `levelBlock`,
`levelDiffOfPair` (roots 971, 2213); the conditional mean over a set of the ladder's links
`trajCondExpect` with its rules (`trajCondExpect_le_of_le`, `trajCondExpect_const`,
`trajCondExpect_congr_off`, `trajCondExpect_of_patch_invariant`, the two linear rules of the
module of the Walsh rung terms); the slice rule and the tower rule of the pyramid's mean
(`pyrMeanOfPair_slice`, `iterTowerExpect4D_pyrMeanOfPair`, root 2206); the one-rung mean over a
set of links `stepSetCondExpect` and the two rules that read a conditional mean over links of
the finest level as a one-rung mean (roots 894, 899); the ladder's law of the top pair
(`iterTowerExpect4D_topStep_bddMeasurable_eq`, root 911); the decay by selected screens
(`decay_by_selection`, root 1696) with `manySmoothScreens`; the weight of the coarse fields with
few smooth screens under the ladder of one block step (`oneRung_fewSmoothScreens_le`, root
2375); the tangent line of a power (`abs_pow_tangent`, root 2455); Wilson's weight through the
ladder.

## What it states

For a ladder of `r + 1` block steps over the box `cube4 M` and a continuous function `F` of the
finest configuration, the level difference at the top is `F` less its conditional mean over all
links of the finest level. The module bounds the moments of the pyramid's mean of that
difference, the term `k = r` of the hypothesis `hmom` of root 2455.

1. `abs_pow_trajCondExpect_le`, `abs_pow_pyrMeanOfPair_le`: Jensen's inequality of the power
   `|x| ^ (n + 2)` for a conditional mean over a set of the ladder's links and for the pyramid's
   mean.
2. `iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice`: for a set `S` of links inside the
   pyramid, the ladder's mean of `|pyramid mean of Φ| ^ (n + 2)` is at most the ladder's mean of
   `|conditional mean of Φ over S| ^ (n + 2)`.
3. `trajCondExpect_sub_of_patch_invariant`, `levelBlock_patchTraj_of_level`,
   `levelDiffOfPair_top_apply`, `trajCondExpect_ladderFinestSet_levelDiff_eq`: the conditional
   mean of the top level difference over a set `S` of links of the finest level is the one-rung
   mean of `F` over `S` less the one-rung mean of `F` over all links of the finest level, at the
   configuration of the level below the finest and the finest configuration.
4. `topStepDiff`, `continuous_topStepDiff`,
   `trajCondExpect_ladderFinestSet_levelDiff_eq_topStepDiff`: that difference, for `S` the
   links of the finest level in the pyramid, as a function of the pair of the top step.
5. `towerMeanOfPair_levelDiffOfPair_top`: the ladder's mean of the top level difference is
   zero.
6. `abs_stepSetCondExpect_sub_stepSetCondExpect_le_of_screens`: with the constants of
   `decay_by_selection`, for two sets of fine links that both hold the links off the tree of
   the blocks within `ρ_c` of a block `z₀`, and a measurable function `F` with `|F| ≤ B` that
   reads the tree gauge of the blocks within three steps of `z₀`: at EVERY coarse field and
   every fine field the two one-rung means of `F` differ by at most `4 B (1 / 2) ^ J` plus
   `4 B` times the indicator of the coarse fields with fewer than `3 J + 1` smooth screens.
7. `div_le_const_add_mul_div`, `oneRung_le_const_add_mul_indicator`,
   `oneRung_le_const_add_mul_indicator_fst`: under the ladder of one block step, a continuous
   function below a constant plus a multiple of the indicator of a measurable set has its mean
   below the constant plus the multiple of the weight of the set.
8. `topLevelDiff_moment_of_screens`: THE TOP RUNG IN FIXED ORDERS. For a ladder whose top step
   has the sharpness `a_ker β₀` of the screens, a pyramid whose links of the finest level hold
   the links off the tree of the blocks within `ρ_c` of `z₀`, and `F` continuous with `|F| ≤ B`
   that reads the tree gauge of the blocks within three steps of `z₀`: the ladder's mean of
   `|pyramid mean of the top level difference - its ladder mean| ^ (m + 2)` is at most
   `(4 B (1 / 2) ^ J) ^ (m + 2)` plus `(8 B) ^ (m + 2)` times the bound of the weight of the
   coarse fields with fewer than `3 J + 1` smooth screens among `Q₀`.

## The constants at the values the hypotheses force

With `J` of the order `4 log₂ R` the first term of 8 is of the order `(4 B) ^ q R ^ (-4 q)`, the
form of the first clause of the annulus orders; the second term is
`(8 B) ^ q (card Q₀ g' C_bad exp (-(c_bad β₀))) ^ (card Q₀ - 3 J)`, small in the coupling at a
fixed number of screens. The number of screens the radius admits is of the order
`ρ_c / ((D₀ + 2) (n + 9))`.

## The controls

For `F` constant the top level difference is zero and both sides of 8 are consistent with
`B = |F|`. For two equal sets of links the left side of 6 is zero. In 7 with `c₂ = 0` the
statement is the bound of a mean by a bound of the function. At `y = x` the tangent line used in
1 is an equality.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorem in the form of root 2374 (`complete_of_cold_schedule_and_annulus_orders`), through
`annulus_moment_of_rung_contractions_and_level_differences` of root 2455: this module is the
term `k = r` of its hypothesis `hmom` for a ladder of `r + 1` block steps. The contractions at
the rungs (`hrung`) and the moments of the level differences below the top stay hypotheses of
root 2455.

## The names it supplies

`abs_pow_trajCondExpect_le`; `abs_pow_pyrMeanOfPair_le`;
`iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice`; `trajCondExpect_sub_of_patch_invariant`;
`levelBlock_patchTraj_of_level`; `levelDiffOfPair_top_apply`;
`trajCondExpect_ladderFinestSet_levelDiff_eq`; `topStepDiff`; `continuous_topStepDiff`;
`trajCondExpect_ladderFinestSet_levelDiff_eq_topStepDiff`;
`towerMeanOfPair_levelDiffOfPair_top`;
`abs_stepSetCondExpect_sub_stepSetCondExpect_le_of_screens`; `div_le_const_add_mul_div`;
`oneRung_le_const_add_mul_indicator`; `oneRung_le_const_add_mul_indicator_fst`;
`topLevelDiff_moment_of_screens`.

## The domain of the statements

1 to 5 and 7: every compact second countable Hausdorff group, every continuous `s`, every
sharpness sequence, coupling, ladder and pyramid. 6 and 8: every compact connected simple Lie
group with Wilson's weight of its carrier, the sharpness `a_ker β` with
`0 < a_ker ≤ 1 / (10 ^ 17 d ^ 2)`, the couplings `β ≥ β_c` of `decay_by_selection`.
-/

set_option autoImplicit false

namespace Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. Jensen's inequality of a power for a conditional mean over ladder links -/

/-- **(1) `abs_pow_trajCondExpect_le`.** Jensen's inequality of the power `|x| ^ (n + 2)` for
    the conditional mean over a set of the ladder's links: for a continuous `Y`,
    `|E Y| ^ (n + 2) ≤ E |Y| ^ (n + 2)`. -/
theorem abs_pow_trajCondExpect_le {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Y : (TrajLink4D Nc r → G) → ℝ} (hY : Continuous Y) (n : ℕ)
    (ω : TrajLink4D Nc r → G) :
    |trajCondExpect G s aSeq β₀ Nc r P Y V ω| ^ (n + 2) ≤
      trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ |Y ω'| ^ (n + 2)) V ω := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = trajCondExpect G s aSeq β₀ Nc r P Y V ω := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((n : ℝ) + 2) * (x * |x| ^ n) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |x| ^ (n + 2) - c * x := ⟨_, rfl⟩
  have hYp : Continuous (fun ω' : TrajLink4D Nc r → G ↦ |Y ω'| ^ (n + 2)) := (hY.abs).pow _
  have hc1 : Continuous (fun _ : TrajLink4D Nc r → G ↦ K) := continuous_const
  have hc2 : Continuous (fun ω' : TrajLink4D Nc r → G ↦ c * Y ω') := continuous_const.mul hY
  have hc3 : Continuous (fun ω' : TrajLink4D Nc r → G ↦ K + c * Y ω') := hc1.add hc2
  have hc4 : Continuous (fun ω' : TrajLink4D Nc r → G ↦ (-1 : ℝ) * |Y ω'| ^ (n + 2)) :=
    continuous_const.mul hYp
  have hc5 : Continuous (fun ω' : TrajLink4D Nc r → G ↦
      (K + c * Y ω') + (-1 : ℝ) * |Y ω'| ^ (n + 2)) := hc3.add hc4
  have hle0 : ∀ ω' : TrajLink4D Nc r → G,
      (K + c * Y ω') + (-1 : ℝ) * |Y ω'| ^ (n + 2) ≤ 0 := by
    intro ω'
    have ht := abs_pow_tangent x (Y ω') n
    rw [← hc] at ht
    have e : (K + c * Y ω') + (-1 : ℝ) * |Y ω'| ^ (n + 2) =
        (|x| ^ (n + 2) + c * (Y ω' - x)) - |Y ω'| ^ (n + 2) := by
      rw [hK]
      ring
    rw [e]
    exact sub_nonpos.mpr ht
  have hle := trajCondExpect_le_of_le hs aSeq β₀ Nc r P V hc5 hle0 ω
  have hadd1 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
    G hs aSeq β₀ Nc r P V hc3 hc4 ω
  have hadd2 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
    G hs aSeq β₀ Nc r P V hc1 hc2 ω
  have hconst := trajCondExpect_const G hs aSeq β₀ Nc r P V ω K
  have hmul1 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_const_mul
    G s aSeq β₀ Nc r P Y V ω c
  have hmul2 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_const_mul
    G s aSeq β₀ Nc r P (fun ω' ↦ |Y ω'| ^ (n + 2)) V ω (-1)
  rw [hadd1, hadd2, hconst, hmul1, hmul2, ← hx, hK] at hle
  rw [← hx]
  linarith only [hle]

/-- **(1) `abs_pow_pyrMeanOfPair_le`.** Jensen's inequality of the power `|x| ^ (n + 2)` for the
    pyramid's mean of a continuous function of the coarsest field and the trajectory. -/
theorem abs_pow_pyrMeanOfPair_le {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ} (hΦ : Continuous Φ)
    (n : ℕ) (tr : ScaleTower4D G (cube4 M) r) :
    |pyrMeanOfPair s aSeq β₀ M r R z Φ tr| ^ (n + 2) ≤
      pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ |Φ p| ^ (n + 2)) tr := by
  unfold pyrMeanOfPair
  exact abs_pow_trajCondExpect_le hs aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
    (towerToTrajHomeomorph G (cube4 M) r tr).1
    (Y := fun ω' ↦ Φ ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
    (hΦ.comp (continuous_const.prodMk continuous_id)) n
    (towerToTrajHomeomorph G (cube4 M) r tr).2

/-! ## Section 2. The moments of the pyramid's mean against those of a slice mean -/

/-- **(2) `iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice`.** For a set `S` of the ladder's
    links inside the pyramid and a continuous `Φ`: the ladder's mean of
    `|pyramid mean of Φ| ^ (n + 2)` is at most the ladder's mean of
    `|conditional mean of Φ over S| ^ (n + 2)`. -/
theorem iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (S : TrajLink4D (cube4 M) r → Prop) [DecidablePred S]
    (hsub : ∀ q : TrajLink4D (cube4 M) r, S q → pyrLinkPred M r R z q)
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ} (hΦ : Continuous Φ)
    (n : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrMeanOfPair s aSeq β₀ M r R z Φ tr| ^ (n + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |trajCondExpect G s aSeq β₀ (cube4 M) r S
          (fun ω' ↦ Φ ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2| ^ (n + 2)) := by
  have hSl : Continuous (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      trajCondExpect G s aSeq β₀ (cube4 M) r S (fun ω' ↦ Φ (p.1, ω')) p.1 p.2) :=
    continuous_trajCondExpect_joint G hs aSeq β₀ (cube4 M) r S hΦ
  have hPow : Continuous (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      |trajCondExpect G s aSeq β₀ (cube4 M) r S (fun ω' ↦ Φ (p.1, ω')) p.1 p.2| ^ (n + 2)) :=
    (hSl.abs).pow _
  have hLc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      |pyrMeanOfPair s aSeq β₀ M r R z Φ tr| ^ (n + 2)) :=
    ((continuous_pyrMeanOfPair hs aSeq β₀ M r R z hΦ).abs).pow _
  have hRc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrMeanOfPair s aSeq β₀ M r R z
        (fun p ↦ |trajCondExpect G s aSeq β₀ (cube4 M) r S (fun ω' ↦ Φ (p.1, ω')) p.1 p.2| ^
          (n + 2)) tr) :=
    continuous_pyrMeanOfPair hs aSeq β₀ M r R z hPow
  have hpw : ∀ tr : ScaleTower4D G (cube4 M) r,
      |pyrMeanOfPair s aSeq β₀ M r R z Φ tr| ^ (n + 2) ≤
        pyrMeanOfPair s aSeq β₀ M r R z
          (fun p ↦ |trajCondExpect G s aSeq β₀ (cube4 M) r S (fun ω' ↦ Φ (p.1, ω')) p.1 p.2| ^
            (n + 2)) tr := by
    intro tr
    rw [← pyrMeanOfPair_slice hs aSeq β₀ M r R z S hsub hΦ tr]
    exact abs_pow_pyrMeanOfPair_le hs aSeq β₀ M r R z hSl n tr
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hLc hRc hpw
  rw [iterTowerExpect4D_pyrMeanOfPair hs aSeq β₀ M r R z hPow] at hmono
  exact hmono

/-! ## Section 3. The conditional mean of the top level difference over links of the finest
level -/

/-- **(3) `trajCondExpect_sub_of_patch_invariant`.** The conditional mean over a set `P` of the
    ladder's links of `A - B`, for continuous `A`, `B` with `B` unchanged under every change of
    the links of `P`, is the conditional mean of `A` less `B`. -/
theorem trajCondExpect_sub_of_patch_invariant {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {A B : (TrajLink4D Nc r → G) → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hinv : ∀ (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G),
      B (patchTraj P u_in ω) = B ω)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ A ω' - B ω') V ω =
      trajCondExpect G s aSeq β₀ Nc r P A V ω - B ω := by
  have hfun : (fun ω' : TrajLink4D Nc r → G ↦ A ω' - B ω') =
      fun ω' ↦ A ω' + (-1 : ℝ) * B ω' := by
    funext ω'
    ring
  have hc2 : Continuous (fun ω' : TrajLink4D Nc r → G ↦ (-1 : ℝ) * B ω') :=
    continuous_const.mul hB
  have hadd := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
    G hs aSeq β₀ Nc r P V hA hc2 ω
  have hmul := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_const_mul
    G s aSeq β₀ Nc r P B V ω (-1)
  have hpi := trajCondExpect_of_patch_invariant G hs aSeq β₀ Nc r P V hinv ω
  rw [hfun, hadd, hmul, hpi]
  ring

omit [T2Space G] [SecondCountableTopology G] in
/-- **(3) `levelBlock_patchTraj_of_level`.** The level block at the level `j` is unchanged under
    every change of links of the levels from `j` on. -/
theorem levelBlock_patchTraj_of_level (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    (hP : ∀ q : TrajLink4D Nc r, P q → j ≤ q.1.1)
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G)
    (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G) :
    levelBlock s aSeq β₀ Nc r j F V (patchTraj P u_in ω) =
      levelBlock s aSeq β₀ Nc r j F V ω := by
  unfold levelBlock
  exact trajCondExpect_congr_off G s aSeq β₀ Nc r (levelAbovePred Nc r j)
    (fun ω' ↦ F (trajTopConfig V ω')) V
    (fun q hq ↦ patchTraj_of_neg P u_in ω (fun hPq ↦ hq (hP q hPq)))

/-- **(3) `levelDiffOfPair_top_apply`.** In a ladder of `r + 1` block steps the level difference
    at the top is the function of the finest configuration less the level block at the level
    `r`. -/
theorem levelDiffOfPair_top_apply {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r : ℕ) [NeZero M] (F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ)
    (V : Link4D (cube4 M) → G) (ω' : TrajLink4D (cube4 M) (r + 1) → G) :
    levelDiffOfPair s aSeq β₀ M (r + 1) F r (V, ω') =
      F (trajTopConfig V ω') - levelBlock s aSeq β₀ (cube4 M) (r + 1) r F V ω' := by
  have h1 := levelBlockOfPair_top hs aSeq β₀ M (r + 1) F (V, ω')
  have h2 : levelDiffOfPair s aSeq β₀ M (r + 1) F r (V, ω') =
      levelBlockOfPair s aSeq β₀ M (r + 1) F (r + 1) (V, ω') -
        levelBlockOfPair s aSeq β₀ M (r + 1) F r (V, ω') := rfl
  exact h2.trans
    (congrArg (fun t : ℝ ↦ t - levelBlockOfPair s aSeq β₀ M (r + 1) F r (V, ω')) h1)

/-- **(3) `trajCondExpect_ladderFinestSet_levelDiff_eq`.** The conditional mean of the top level
    difference over a set `S` of links of the finest level is the one-rung mean of `F` over `S`
    less the one-rung mean of `F` over all links of the finest level, both at the configuration
    of the level below the finest and the finest configuration of the trajectory. -/
theorem trajCondExpect_ladderFinestSet_levelDiff_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (S : Link4D (scaleBox4D (r + 1) (cube4 M)) → Prop) [DecidablePred S]
    {F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G)) :
    trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (ladderFinestSet r S)
        (fun ω' ↦ levelDiffOfPair s aSeq β₀ M (r + 1) F r (p.1, ω')) p.1 p.2 =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M)) (Nc := scaleBox4D r (cube4 M))
          s (aSeq r) β₀ S F (trajLevelConfig p.1 p.2 r (Nat.le_succ r))
          (trajTopConfig p.1 p.2) -
        stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M))
          (Nc := scaleBox4D r (cube4 M)) s (aSeq r) β₀
          (finestLinkSet (levelAbovePred (cube4 M) (r + 1) r)) F
          (trajLevelConfig p.1 p.2 r (Nat.le_succ r)) (trajTopConfig p.1 p.2) := by
  have hfun : (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
        levelDiffOfPair s aSeq β₀ M (r + 1) F r (p.1, ω')) =
      fun ω' ↦ F (trajTopConfig p.1 ω') -
        levelBlock s aSeq β₀ (cube4 M) (r + 1) r F p.1 ω' := by
    funext ω'
    exact levelDiffOfPair_top_apply hs aSeq β₀ M r F p.1 ω'
  have hA : Continuous (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
      F (trajTopConfig p.1 ω')) := hF.comp (continuous_trajTopConfig G p.1)
  have hB : Continuous (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
      levelBlock s aSeq β₀ (cube4 M) (r + 1) r F p.1 ω') :=
    continuous_levelBlock hs aSeq β₀ (cube4 M) (r + 1) r hF p.1
  have hsub := trajCondExpect_sub_of_patch_invariant hs aSeq β₀ (cube4 M) (r + 1)
    (ladderFinestSet r S) p.1 hA hB
    (fun u_in ω ↦ levelBlock_patchTraj_of_level s aSeq β₀ (cube4 M) (r + 1) r
      (ladderFinestSet r S)
      (fun q hq ↦ le_of_eq (ladderFinestSet_level r S q hq).symm) F p.1 u_in ω) p.2
  have h1 := trajCondExpect_ladderFinestSet_eq_stepSetCondExpect G hs aSeq β₀ (cube4 M) r
    S F p.1 p.2
  have h2 : levelBlock s aSeq β₀ (cube4 M) (r + 1) r F p.1 p.2 =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M))
        (Nc := scaleBox4D r (cube4 M)) s (aSeq r) β₀
        (finestLinkSet (levelAbovePred (cube4 M) (r + 1) r)) F
        (trajLevelConfig p.1 p.2 r (Nat.le_succ r)) (trajTopConfig p.1 p.2) := by
    unfold levelBlock
    exact trajCondExpect_finestLevel_eq_stepSetCondExpect G hs aSeq β₀ (cube4 M) r
      (levelAbovePred (cube4 M) (r + 1) r)
      (fun q hq ↦ Nat.le_antisymm (Nat.le_of_lt_succ q.1.2) hq) F p.1 p.2
  rw [hfun, hsub, h1, h2]

/-! ## Section 4. The slice of the top level difference as a function of the pair of the top
step -/

/-- **(4) `topStepDiff`.** For the pair `p` of the top step (the configuration of the level `r`,
    the finest configuration): the one-rung mean of `F` over the links of the finest level in
    the pyramid less the one-rung mean of `F` over all links of the finest level. -/
def topStepDiff (s : G → ℝ) (a β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ)
    (p : ScaleTower4D G (scaleBox4D r (cube4 M)) 1) : ℝ :=
  stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M)) (Nc := scaleBox4D r (cube4 M))
      s a β₀ (finestLinkSet (pyrLinkPred M (r + 1) R z)) F p.1 p.2 -
    stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M)) (Nc := scaleBox4D r (cube4 M))
      s a β₀ (finestLinkSet (levelAbovePred (cube4 M) (r + 1) r)) F p.1 p.2

/-- **(4) `continuous_topStepDiff`.** For a continuous `F` the function `topStepDiff` is
    continuous in the pair of the top step. -/
theorem continuous_topStepDiff {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ) (M r R : ℕ)
    [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (hF : Continuous F) :
    Continuous (fun p : ScaleTower4D G (scaleBox4D r (cube4 M)) 1 ↦
      topStepDiff s a β₀ M r R z F p) := by
  unfold topStepDiff
  exact (continuous_stepSetCondExpect_pair G (Nf := scaleBox4D (r + 1) (cube4 M))
      (Nc := scaleBox4D r (cube4 M)) hs a β₀ (finestLinkSet (pyrLinkPred M (r + 1) R z))
      hF).sub
    (continuous_stepSetCondExpect_pair G (Nf := scaleBox4D (r + 1) (cube4 M))
      (Nc := scaleBox4D r (cube4 M)) hs a β₀
      (finestLinkSet (levelAbovePred (cube4 M) (r + 1) r)) hF)

/-- **(4) `trajCondExpect_ladderFinestSet_levelDiff_eq_topStepDiff`.** Along the ladder, the
    conditional mean of the top level difference over the links of the finest level in the
    pyramid is `topStepDiff` at the pair of the top step. -/
theorem trajCondExpect_ladderFinestSet_levelDiff_eq_topStepDiff {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (tr : ScaleTower4D G (cube4 M) (r + 1)) :
    trajCondExpect G s aSeq β₀ (cube4 M) (r + 1)
        (ladderFinestSet r (finestLinkSet (pyrLinkPred M (r + 1) R z)))
        (fun ω' ↦ levelDiffOfPair s aSeq β₀ M (r + 1) F r
          ((towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1, ω'))
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 =
      topStepDiff s (aSeq r) β₀ M r R z F (topStepPairOfTower r tr) := by
  rw [topStepPairOfTower_eq_traj G (cube4 M) r tr]
  exact trajCondExpect_ladderFinestSet_levelDiff_eq hs aSeq β₀ M r
    (finestLinkSet (pyrLinkPred M (r + 1) R z)) hF
    (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)

/-! ## Section 5. The ladder's mean of the top level difference -/

/-- **(5) `towerMeanOfPair_levelDiffOfPair_top`.** The ladder's mean of the top level difference
    of a continuous function is zero. -/
theorem towerMeanOfPair_levelDiffOfPair_top {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r : ℕ) [NeZero M]
    {F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (hF : Continuous F) :
    towerMeanOfPair s aSeq β₀ M (r + 1) (levelDiffOfPair s aSeq β₀ M (r + 1) F r) = 0 := by
  have hΦc := continuous_levelDiffOfPair hs aSeq β₀ M (r + 1) hF r
  have h := iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ (cube4 M) (r + 1)
    (levelAbovePred (cube4 M) (r + 1) r)
    (G_ext := fun _ : TrajLink4D (cube4 M) (r + 1) → G ↦ (1 : ℝ))
    (Φ := levelDiffOfPair s aSeq β₀ M (r + 1) F r) continuous_const hΦc (fun _ _ _ ↦ rfl)
  have hin : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (levelAbovePred (cube4 M) (r + 1) r)
        (fun ω' ↦ levelDiffOfPair s aSeq β₀ M (r + 1) F r (p.1, ω')) p.1 p.2 = 0 := by
    intro p
    have hfun : (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
          levelDiffOfPair s aSeq β₀ M (r + 1) F r (p.1, ω')) =
        fun ω' ↦ F (trajTopConfig p.1 ω') -
          levelBlock s aSeq β₀ (cube4 M) (r + 1) r F p.1 ω' := by
      funext ω'
      exact levelDiffOfPair_top_apply hs aSeq β₀ M r F p.1 ω'
    have hA : Continuous (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
        F (trajTopConfig p.1 ω')) := hF.comp (continuous_trajTopConfig G p.1)
    have hB : Continuous (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
        levelBlock s aSeq β₀ (cube4 M) (r + 1) r F p.1 ω') :=
      continuous_levelBlock hs aSeq β₀ (cube4 M) (r + 1) r hF p.1
    have hsub := trajCondExpect_sub_of_patch_invariant hs aSeq β₀ (cube4 M) (r + 1)
      (levelAbovePred (cube4 M) (r + 1) r) p.1 hA hB
      (fun u_in ω ↦ levelBlock_patchTraj_of_level s aSeq β₀ (cube4 M) (r + 1) r
        (levelAbovePred (cube4 M) (r + 1) r) (fun _ hq ↦ hq) F p.1 u_in ω) p.2
    have e : levelBlock s aSeq β₀ (cube4 M) (r + 1) r F p.1 p.2 =
        trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (levelAbovePred (cube4 M) (r + 1) r)
          (fun ω' ↦ F (trajTopConfig p.1 ω')) p.1 p.2 := rfl
    rw [hfun, hsub, e]
    exact sub_self _
  have e1 : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
        levelDiffOfPair s aSeq β₀ M (r + 1) F r
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
      fun tr ↦ (1 : ℝ) * levelDiffOfPair s aSeq β₀ M (r + 1) F r
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr) := by
    funext tr
    exact (one_mul _).symm
  have e2 : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
        (1 : ℝ) * trajCondExpect G s aSeq β₀ (cube4 M) (r + 1)
          (levelAbovePred (cube4 M) (r + 1) r)
          (fun ω' ↦ levelDiffOfPair s aSeq β₀ M (r + 1) F r
            ((towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) =
      fun _ ↦ (0 : ℝ) := by
    funext tr
    rw [hin (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)]
    exact mul_zero _
  unfold towerMeanOfPair
  rw [e1, h, e2]
  exact iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) (r + 1) 0

/-! ## Section 6. Two one-rung means of one function at every coarse field -/

/-- **(6) `abs_stepSetCondExpect_sub_stepSetCondExpect_le_of_screens`.** With the constants of
    `decay_by_selection` (root 1696): for two sets `P₁`, `P₂` of fine links that hold the links
    off the tree of the blocks within `ρ_c` of the block `z₀`, and a measurable `F` with
    `|F| ≤ B` that reads the tree gauge of the blocks within three steps of `z₀`, at EVERY
    coarse field `V` and every fine field `U` the one-rung means of `F` over `P₁` and over `P₂`
    differ by at most `4 B (1 / 2) ^ J` plus `4 B` times the indicator of the coarse fields
    with fewer than `3 J + 1` smooth screens among `Q₀`. -/
theorem abs_stepSetCondExpect_sub_stepSetCondExpect_le_of_screens
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r₀ c_gain T_c β_c : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r₀ ∧ r₀ < 1 ∧ 0 < c_gain ∧ 0 < T_c ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) {β : ℝ} (_hβ : β_c ≤ β)
        (n J ρ_c : ℕ) (Q₀ : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q₀, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q')
        (_hρ : ∀ q ∈ Q₀, q * (n + 9) + n + 4 ≤ ρ_c)
        (_hcap : ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (_hmaster : A * β * ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * r₀ ^ n ≤ 1 / 16)
        (P₁ P₂ : Link4D Nf → Prop) [DecidablePred P₁] [DecidablePred P₂]
        (_h₁ : ∀ e : Link4D Nf,
          regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c) e → P₁ e)
        (_h₂ : ∀ e : Link4D Nf,
          regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c) e → P₂ e)
        {F : (Link4D Nf → G) → ℝ} (_hF : Measurable F) {B : ℝ} (_hB : ∀ U, |F U| ≤ B)
        (_hread : ReadsTreeGaugeOn hNf (concentricBlockBall4D z₀ 3) F)
        (V : Link4D Nc → G) (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              P₁ F V U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              P₂ F V U| ≤
          4 * B * (1 / 2 : ℝ) ^ J +
            4 * B * (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
              (fun _ ↦ (1 : ℝ)) V := by
  obtain ⟨D₀, A, r₀, c_gain, T_c, β_c, hD₀, hA, hr₀, hr₀1, hc_gain, hT_pos, hβ_c, hpin⟩ :=
    decay_by_selection L ha_pos ha_max
  refine ⟨D₀, A, r₀, c_gain, T_c, β_c, hD₀, hA, hr₀, hr₀1, hc_gain, hT_pos, hβ_c, ?_⟩
  intro Nc Nf _ _ hNf z₀ β hβ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster P₁ P₂ _ _ h₁ h₂ F hF B hB
    hread V U
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB U)
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = B * (1 / 2 : ℝ) ^ J := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact mul_nonneg hB0 hpow
  have e4 : 4 * B * (1 / 2 : ℝ) ^ J = 4 * η := by
    rw [hη]
    ring
  have e2 : 2 * B * (1 / 2 : ℝ) ^ J = 2 * η := by
    rw [hη]
    ring
  have hE₁ := stepSetCondExpect_mem_Icc G (Nf := Nf) (Nc := Nc) hs (a_ker * β) β P₁ hF
    (fun U' ↦ abs_le.mp (hB U')) V U
  have hE₂ := stepSetCondExpect_mem_Icc G (Nf := Nf) (Nc := Nc) hs (a_ker * β) β P₂ hF
    (fun U' ↦ abs_le.mp (hB U')) V U
  rw [e4]
  by_cases hV : V ∈ manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1)
  · have hind : (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
        (fun _ ↦ (1 : ℝ)) V = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV) _
    rw [hind, mul_zero, add_zero]
    obtain ⟨Q, hQs, hQc, hQ⟩ := hV
    obtain ⟨qf, hqf0, hqfstep, hqfmem⟩ := exists_screenFamily D₀ Q
      (fun q hq ↦ hQ0 q (hQs hq)) (fun q hq q' hq' h ↦ hQsep q (hQs hq) q' (hQs hq') h)
    have hmemQ : ∀ i < 3 * J + 1, qf i ∈ Q := fun i hi ↦ hqfmem i (by omega)
    have hpinV := hpin hNf z₀ hβ n ρ_c J qf
      (by omega) (fun j' ↦ by have := hqfstep j'; omega)
      (fun i hi ↦ hρ (qf i) (hQs (hmemQ i hi))) hcap hmaster V
      (fun i hi p hp ↦
        pairDeficit_le_of_mem_smoothScreenSet L (hQ (qf i) (hmemQ i hi)) p hp)
      0 (Nat.zero_le _)
    have h₀ : ∀ U' : Link4D Nf → G,
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c)) F V U' -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c)) F V
            (fun _ ↦ (1 : G))| ≤ 2 * η := by
      intro U'
      have h := hpinV (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c))
        (fun e he ↦ he) F hF hB hread U' (fun _ ↦ (1 : G))
      rw [e2] at h
      exact h
    have hd₁ := abs_stepSetCondExpect_sub_le_of_subset G hs (a_ker * β) β
      (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c)) P₁ h₁ hF hB V h₀ U
    have hd₂ := abs_stepSetCondExpect_sub_le_of_subset G hs (a_ker * β) β
      (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ρ_c)) P₂ h₂ hF hB V h₀ U
    have a₁ := abs_le.mp hd₁
    have a₂ := abs_le.mp hd₂
    rw [abs_le]
    constructor <;> linarith only [a₁.1, a₁.2, a₂.1, a₂.2]
  · have hind : (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
        (fun _ ↦ (1 : ℝ)) V = 1 :=
      Set.indicator_of_mem (Set.mem_compl hV) _
    rw [hind, mul_one, abs_le]
    constructor <;> linarith only [hE₁.1, hE₁.2, hE₂.1, hE₂.2, hη0, hB0]

/-! ## Section 7. The ladder of one block step on a function below a constant plus an
indicator -/

/-- **(7) `div_le_const_add_mul_div`.** For `Z > 0` and `X ≤ c₁ Z + c₂ Y`:
    `X / Z ≤ c₁ + c₂ (Y / Z)`. -/
theorem div_le_const_add_mul_div {X Y Z c₁ c₂ : ℝ} (hZ : 0 < Z) (h : X ≤ c₁ * Z + c₂ * Y) :
    X / Z ≤ c₁ + c₂ * (Y / Z) := by
  have hZne : Z ≠ 0 := hZ.ne'
  have h2 := div_le_div_of_nonneg_right h hZ.le
  have e : (c₁ * Z + c₂ * Y) / Z = c₁ + c₂ * (Y / Z) := by
    rw [add_div, mul_div_assoc, mul_div_assoc, div_self hZne, mul_one]
  rw [e] at h2
  exact h2

/-- **(7) `oneRung_le_const_add_mul_indicator`.** Under the ladder of one block step of
    sharpness `a`, a continuous function `Φ` of the pair that is at most `c₁` plus `c₂` times
    the indicator of a measurable set `E` of pairs has its mean at most `c₁` plus `c₂` times the
    weight of `E`. -/
theorem oneRung_le_const_add_mul_indicator
    {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {Φ : ScaleTower4D G N 1 → ℝ} (hΦ : Continuous Φ)
    {E : Set ((Link4D N → G) × (Link4D (scaleBox4D 1 N) → G))} (hE : MeasurableSet E)
    {c₁ c₂ : ℝ}
    (hle : ∀ p : ScaleTower4D G N 1, Φ p ≤ c₁ + c₂ * E.indicator (fun _ ↦ (1 : ℝ)) p) :
    iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1 Φ ≤
      c₁ + c₂ * iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1 (E.indicator fun _ ↦ (1 : ℝ)) := by
  have hB_c : Continuous (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1) :=
    (continuous_iterTowerKerProd G hs (fun _ ↦ a) N 1).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G N 1) := instIsProbTowerHaar4D G N 1
  have hint_B : Integrable (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1)
      (towerHaar4D G N 1) :=
    hB_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Φ : Integrable (fun tr : ScaleTower4D G N 1 ↦
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr * Φ tr) (towerHaar4D G N 1) :=
    (hB_c.mul hΦ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (fun tr : ScaleTower4D G N 1 ↦
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr * E.indicator (fun _ ↦ (1 : ℝ)) tr)
      (towerHaar4D G N 1) := by
    have heq : (fun tr : ScaleTower4D G N 1 ↦
          iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr * E.indicator (fun _ ↦ (1 : ℝ)) tr) =
        E.indicator (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1) := by
      funext tr
      by_cases h : tr ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact hint_B.indicator hE
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G N 1,
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr ∂(towerHaar4D G N 1) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ a) β₀ N 1]
    exact wilsonPartition4D_pos G hs β₀ (scaleBox4D 1 N)
  have hsum_int : Integrable (fun tr : ScaleTower4D G N 1 ↦
      c₁ * iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr +
        c₂ * (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
          E.indicator (fun _ ↦ (1 : ℝ)) tr)) (towerHaar4D G N 1) :=
    (hint_B.const_mul c₁).add (hint_ind.const_mul c₂)
  have hpt : ∀ tr : ScaleTower4D G N 1,
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr * Φ tr ≤
        c₁ * iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr +
          c₂ * (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr) := by
    intro tr
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr :=
      (mul_pos (iterTowerKerProd_pos G hs (fun _ ↦ a) N 1 tr) (Real.exp_pos _)).le
    have hm := mul_le_mul_of_nonneg_left (hle tr) hB_nn
    have e : iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
          (c₁ + c₂ * E.indicator (fun _ ↦ (1 : ℝ)) tr) =
        c₁ * iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr +
          c₂ * (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr) := by
      ring
    rw [e] at hm
    exact hm
  have h1 := MeasureTheory.integral_mono hint_Φ hsum_int hpt
  have h2 : (∫ tr : ScaleTower4D G N 1,
        (c₁ * iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr +
          c₂ * (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr)) ∂(towerHaar4D G N 1)) =
      c₁ * (∫ tr : ScaleTower4D G N 1,
          iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr ∂(towerHaar4D G N 1)) +
        c₂ * (∫ tr : ScaleTower4D G N 1,
          iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
            E.indicator (fun _ ↦ (1 : ℝ)) tr ∂(towerHaar4D G N 1)) := by
    rw [MeasureTheory.integral_add (hint_B.const_mul c₁) (hint_ind.const_mul c₂),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [h2] at h1
  unfold iterTowerExpect4D
  exact div_le_const_add_mul_div hZ_pos h1

/-- **(7) `oneRung_le_const_add_mul_indicator_fst`.** The statement of
    `oneRung_le_const_add_mul_indicator` for a measurable set `S` of coarse configurations: a
    continuous `Φ` with `Φ p ≤ c₁ + c₂ 1_S (p.1)` has its mean under the ladder of one block
    step at most `c₁` plus `c₂` times the weight of the coarse configurations of `S`. -/
theorem oneRung_le_const_add_mul_indicator_fst
    {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {Φ : ScaleTower4D G N 1 → ℝ} (hΦ : Continuous Φ)
    {S : Set (Link4D N → G)} (hS : MeasurableSet S) {c₁ c₂ : ℝ}
    (hle : ∀ p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G),
      Φ p ≤ c₁ + c₂ * S.indicator (fun _ ↦ (1 : ℝ)) p.1) :
    iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1 Φ ≤
      c₁ + c₂ * iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1
        (fun p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) ↦
          S.indicator (fun _ ↦ (1 : ℝ)) p.1) := by
  have hpt : ∀ p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G),
      (Prod.fst ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) p =
        S.indicator (fun _ ↦ (1 : ℝ)) p.1 := by
    intro p
    by_cases hp : p.1 ∈ S
    · have h1 : p ∈ Prod.fst ⁻¹' S := hp
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hp]
    · have h1 : p ∉ Prod.fst ⁻¹' S := hp
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hp]
  have hfun : (fun p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) p.1) =
      (Prod.fst ⁻¹' S).indicator fun _ ↦ (1 : ℝ) :=
    funext fun p ↦ (hpt p).symm
  rw [hfun]
  exact oneRung_le_const_add_mul_indicator hs a β₀ N hΦ (measurable_fst hS)
    (fun p ↦ by
      rw [hpt p]
      exact hle p)

/-! ## Section 8. The top rung in fixed orders -/

/-- **(8) `topLevelDiff_moment_of_screens`.** THE TOP RUNG OF A LADDER IN FIXED ORDERS. With the
    constants of `decay_by_selection` (root 1696) and of the weight of the coarse fields with
    few smooth screens (root 2375): for a ladder of `r + 1` block steps over the box `cube4 M`
    whose top step has the sharpness `a_ker β₀`, a pyramid whose links of the finest level hold
    the links off the tree of the blocks within `ρ_c` of the block `z₀` of the level `r`, and a
    continuous `F` of the finest configuration with `|F| ≤ B` that reads the tree gauge of the
    blocks within three steps of `z₀`: the ladder's mean of
    `|pyramid mean of the top level difference of F - its ladder mean| ^ (m + 2)` is at most
    `(4 B (1 / 2) ^ J) ^ (m + 2)` plus `(8 B) ^ (m + 2)` times the bound of the weight of the
    coarse fields with fewer than `3 J + 1` smooth screens among `Q₀`. -/
theorem topLevelDiff_moment_of_screens
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r₀ c_gain β_c C_bad c_bad : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r₀ ∧ r₀ < 1 ∧ 0 < c_gain ∧ 1 ≤ β_c ∧ 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (aSeq : ℕ → ℝ) {β₀ : ℝ} (_hβ : β_c ≤ β₀) (M r R : ℕ) [NeZero M]
        (z : Site4D (cube4 M)) (_ha : aSeq r = a_ker * β₀)
        (n' : Fin 4 → ℕ) (_hn' : ∀ μ, scaleBox4D r (cube4 M) μ = 2 * n' μ)
        (z₀ : Site4D (scaleBox4D r (cube4 M)))
        (n J ρ_c : ℕ) (Q₀ : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q₀, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q')
        (_hρ : ∀ q ∈ Q₀, q * (n + 9) + n + 4 ≤ ρ_c)
        (_hcap : ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β₀ / 4)) ≤ 1 / 16)
        (_hmaster : A * β₀ * ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * r₀ ^ n ≤ 1 / 16)
        {g' : ℕ} (_hg' : ∀ q ∈ Q₀, (screenCells z₀ n D₀ q).card ≤ g')
        (_hpyr : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
          regNonTreeLinkSet (ladderDouble r (cube4 M)) (concentricBlockBall4D z₀ ρ_c) e →
            finestLinkSet (pyrLinkPred M (r + 1) R z) e)
        {F : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ} (_hF : Continuous F)
        {B : ℝ} (_hB : ∀ U, |F U| ≤ B)
        (_hread : ReadsTreeGaugeOn (ladderDouble r (cube4 M)) (concentricBlockBall4D z₀ 3) F)
        (m : ℕ),
        iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
            (fun tr ↦ |pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R z
                (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r) tr -
              towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r)| ^ (m + 2)) ≤
          (4 * B * (1 / 2 : ℝ) ^ J) ^ (m + 2) + (8 * B) ^ (m + 2) *
            (((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - (3 * J + 1)) *
              (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - (3 * J + 1))) := by
  obtain ⟨D₀, A, r₀, c_gain, T_c, β_c, hD₀, hA, hr₀, hr₀1, hc_gain, hT_pos, hβ_c, hstep⟩ :=
    abs_stepSetCondExpect_sub_stepSetCondExpect_le_of_screens L ha_pos ha_max
  have hδw : (0 : ℝ) < T_c / 25 := by positivity
  have hδf : (0 : ℝ) < T_c / 25 / 512 := by positivity
  have h512 : 512 * (T_c / 25 / 512) ≤ T_c / 25 := le_of_eq (by ring)
  have hT : 64 * (T_c / 25 / 512) + 24 * (T_c / 25) ≤ T_c := by
    have h0 : 64 * (T_c / 25 / 512) + 24 * (T_c / 25) = T_c * (193 / 200) := by ring
    rw [h0]
    linarith
  obtain ⟨C_bad, c_bad, hC_bad, hc_bad, hweight⟩ :=
    oneRung_fewSmoothScreens_le L ha_pos hδf hδw h512
  refine ⟨D₀, A, r₀, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr₀, hr₀1, hc_gain, hβ_c, hC_bad,
    hc_bad, ?_⟩
  intro aSeq β₀ hβ M r R _ z ha n' hn' z₀ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster g' hg' hpyr
    F hF B hB hread m
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ ↦ (1 : G)))
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hpow1 : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- the ladder's mean of the top level difference is zero
  have htm := towerMeanOfPair_levelDiffOfPair_top hs aSeq β₀ M r hF
  have hL : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
        |pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R z
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r) tr -
          towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r)| ^ (m + 2)) =
      fun tr ↦ |pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R z
        (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r) tr| ^ (m + 2) := by
    funext tr
    rw [htm, sub_zero]
  rw [hL]
  -- the pyramid's mean against the slice over the links of the finest level in the pyramid
  have hsub : ∀ q : TrajLink4D (cube4 M) (r + 1),
      ladderFinestSet r (finestLinkSet (pyrLinkPred M (r + 1) R z)) q →
        pyrLinkPred M (r + 1) R z q := by
    rintro q ⟨e, hS, rfl⟩
    exact hS
  have h8 := iterTowerExpect4D_abs_pow_pyrMeanOfPair_le_slice hs aSeq β₀ M (r + 1) R z
    (ladderFinestSet r (finestLinkSet (pyrLinkPred M (r + 1) R z))) hsub
    (Φ := levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r)
    (continuous_levelDiffOfPair hs aSeq β₀ M (r + 1) hF r) m
  -- the slice as a function of the pair of the top step
  have hfun : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
        |trajCondExpect G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
          (ladderFinestSet r (finestLinkSet (pyrLinkPred M (r + 1) R z)))
          (fun ω' ↦ levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) F r
            ((towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2| ^ (m + 2)) =
      fun tr ↦ |topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F
        (topStepPairOfTower r tr)| ^ (m + 2) := by
    funext tr
    have h9 := trajCondExpect_ladderFinestSet_levelDiff_eq_topStepDiff hs aSeq β₀ M r R z hF tr
    rw [ha] at h9
    rw [h9]
  rw [hfun] at h8
  -- the ladder's law of the pair of the top step
  have hΦc : Continuous (fun p : ScaleTower4D G (scaleBox4D r (cube4 M)) 1 ↦
      |topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F p| ^ (m + 2)) :=
    ((continuous_topStepDiff hs (a_ker * β₀) β₀ M r R z hF).abs).pow _
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΦc.continuousOn
  have hΦb : ∀ p : ScaleTower4D G (scaleBox4D r (cube4 M)) 1,
      abs (|topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F p| ^ (m + 2)) ≤ C :=
    fun p ↦ by
      have h1 := hC p (Set.mem_univ p)
      rwa [Real.norm_eq_abs] at h1
  have htop := iterTowerExpect4D_topStep_bddMeasurable_eq G hs aSeq β₀ (cube4 M) r
    (Φ := fun p : ScaleTower4D G (scaleBox4D r (cube4 M)) 1 ↦
      |topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F p| ^ (m + 2))
    hΦc.measurable hΦb
  rw [ha] at htop
  rw [htop] at h8
  -- the bound at every pair
  have hc1 : (0 : ℝ) ≤ (4 * B * (1 / 2 : ℝ) ^ J) ^ (m + 2) :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) hpow) _
  have hc2 : (0 : ℝ) ≤ (8 * B) ^ (m + 2) := pow_nonneg (mul_nonneg (by norm_num) hB0) _
  have hpt : ∀ p : ScaleTower4D G (scaleBox4D r (cube4 M)) 1,
      |topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F p| ^ (m + 2) ≤
        (4 * B * (1 / 2 : ℝ) ^ J) ^ (m + 2) + (8 * B) ^ (m + 2) *
          (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
            (fun _ ↦ (1 : ℝ)) p.1 := by
    intro p
    have hd : |topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F p| ≤
        4 * B * (1 / 2 : ℝ) ^ J + 4 * B *
          (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
            (fun _ ↦ (1 : ℝ)) p.1 :=
      hstep (ladderDouble r (cube4 M)) z₀ hβ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster
        (finestLinkSet (pyrLinkPred M (r + 1) R z))
        (finestLinkSet (levelAbovePred (cube4 M) (r + 1) r)) hpyr
        (fun _ _ ↦ show r ≤ (Fin.last r).1 from le_of_eq (Fin.val_last r).symm)
        hF.measurable hB hread p.1 p.2
    by_cases hV : p.1 ∈ manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1)
    · have hind : (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
          (fun _ ↦ (1 : ℝ)) p.1 = 0 :=
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV) _
      rw [hind, mul_zero, add_zero] at hd
      rw [hind, mul_zero, add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) hd (m + 2)
    · have hind : (manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1))ᶜ.indicator
          (fun _ ↦ (1 : ℝ)) p.1 = 1 :=
        Set.indicator_of_mem (Set.mem_compl hV) _
      rw [hind, mul_one] at hd
      rw [hind, mul_one]
      have h4 : 4 * B * (1 / 2 : ℝ) ^ J ≤ 4 * B * 1 :=
        mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (by norm_num) hB0)
      have h8B : |topStepDiff L.carrier.wilsonPlaq (a_ker * β₀) β₀ M r R z F p| ≤ 8 * B := by
        linarith only [hd, h4]
      have h9 := pow_le_pow_left₀ (abs_nonneg _) h8B (m + 2)
      linarith only [h9, hc1]
  have h6 := oneRung_le_const_add_mul_indicator_fst hs (a_ker * β₀) β₀
    (scaleBox4D r (cube4 M)) hΦc
    (measurableSet_manySmoothScreens L z₀ n D₀ T_c Q₀ (3 * J + 1)).compl hpt
  -- the weight of the coarse fields with few smooth screens
  have hwt := hweight (scaleBox4D r (cube4 M)) n' hn' (hβ_c.trans hβ) hT z₀ n D₀ Q₀ hQsep hg'
    (3 * J + 1)
  have h7 := mul_le_mul_of_nonneg_left hwt hc2
  exact h8.trans (h6.trans (add_le_add le_rfl h7))

end

end Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D
