/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LevelDifferenceOfALadderInFixedOrdersFromAScreenedComparisonOfConditionalMeans4D

/-!
# The moments of the annulus mean with the top level supplied, from the moments of the ladder's
terms below it

Namespace
`Aperanton.AnnulusMomentsWithTheTopLevelSuppliedFromMomentsOfTheLadderTermsBelow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`ymExpect4D`, `annulusCondCentred` (Wilson's weight and the centred annulus mean);
`iterTowerExpect4D`, `pyrCondExpect`, `pyrMeanOfPair`, `towerMeanOfPair`, `pinnedBlock`,
`levelDiffOfPair` (the ladder, its pyramid mean, its pinned block and its level differences);
`ladder_moment_of_level_functions` and
`ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect` (root 2455);
`topLevelDiff_moment_of_screens` (root 2465); `iterTowerExpect4D_abs_div_pow_le` (root 2467).

## What it states

1. `ladder_moment_of_moments_of_the_level_terms`: THE LADDER BOUND IN A FIXED ORDER FROM MEANS
   ALONE. For a ladder of `r` rungs, a pyramid, a continuous `ψ` of the finest configuration
   and shares `θ i > 0` of sum one: if the ladder's mean of
   `(|pyramid mean of the pinned block of ψ - its ladder mean| / θ 0) ^ q` is at most `Mb 0`,
   and for every level `k < r` the ladder's mean of
   `(|pyramid mean of the level difference k - its ladder mean| / θ (k + 1)) ^ q` is at most
   `Mb (k + 1)`, then the ladder's mean of `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at
   most `Σ_{i < r + 1} θ i Mb i`.
2. `annulus_moment_with_top_level_from_moments_below`: THE MOMENTS OF THE ANNULUS MEAN WITH THE
   TOP LEVEL SUPPLIED. With the constants of root 2465: on the box `cube4 M'` equal to the
   finest box of a ladder of `r + 1` block steps over `cube4 M` whose top step has the
   sharpness `a_ker β₀`, with `2 ^ (r + 1) (R' + 1) ≤ R + 1`, for a field `ψ` with `|ψ 0| ≤ B`
   whose reading on the finest lattice of the ladder reads the tree gauge of the blocks within
   three steps of a block `z₀`, and a pyramid whose links of the finest level hold the links
   off the tree of the blocks within `ρ_c` of `z₀`: if the moment of the pinned block is at
   most `Mb 0` and the moments of the level differences `k < r` are at most `Mb (k + 1)`, then
   Wilson's mean of `|annulusCondCentred R ψ 0| ^ (m + 2)` is at most
   `Σ_{i < r + 1} θ i Mb i + θ (r + 1) ((θ (r + 1) ^ (m + 2))⁻¹ ((4 B (1 / 2) ^ J) ^ (m + 2) +
   (8 B) ^ (m + 2) (card Q₀ g') ^ k₁ (C_bad exp (-c_bad β₀)) ^ k₁))`,
   `k₁ = card Q₀ + 1 - (3 J + 1)`.

## The row

Roots 2455 and 2468 ask the pinned block through contractions of its oscillation at every
pair of coarsest fields, and root 2483 asks it within a number outside an event and within a
bound at every coarsest field. Here every term of the ladder below the top level is asked as
a MEAN under the ladder's law, the form in which the split of root 2455
(`ladder_moment_of_level_functions`) consumes it, and no statement at every field is asked.
The top level is supplied by root 2465 for every compact connected simple group and every
bounded continuous field that reads the tree gauge near a block. The count behind the form:
the clause of the second premise asks the term of the pinned block below a power of
`16 ^ -(r + 1)`, and at the far end of the window the weight of a rough cell of the coarsest
field is a constant in the radius; so a bound outside an event with the event's weight cannot
close the term, and the mean is the form that can.

## The constants at the values the hypotheses force

With `θ 0 = 1 / 2`, `θ (k + 1) = (1 / 2) ^ (k + 2)` for `k < r` and
`θ (r + 1) = (1 / 2) ^ (r + 1)` (sum one): the top term is
`2 ^ ((r + 1) (m + 1)) ((4 B (1 / 2) ^ J) ^ (m + 2) + (8 B) ^ (m + 2) W)`, `W` the weight of the
coarse fields with few smooth screens. With `J ≥ (r + 1) + 4 (r + 1) + 2` screens the first part
is at most `(4 B) ^ (m + 2) (1 / 32) ^ ((r + 1) (m + 2)) 2 ^ ((r + 1) (m + 1))`, below
`(4 B / 16 ^ (r + 1)) ^ (m + 2)`.

## The controls

With `r = 0` the sum has the one term `θ 0 Mb 0` of the pinned block of a ladder of one step.
With `Mb 0 = (K₀ / θ 0) ^ (m + 2)` from an oscillation `K₀` of the pinned block and the moments
of the level differences from contractions, the bound is the one of root 2468.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorem in the form of root 2374. After this module that clause for such a field stands
on the means, under the ladder's law, of the pinned block and of the level differences below
the top level: the clauses of the class of a level that give them are hypotheses here.

## The names it supplies

`ladder_moment_of_moments_of_the_level_terms`;
`annulus_moment_with_top_level_from_moments_below`.

## The domain of the statements

Statement 1: every compact second countable Hausdorff group and every continuous `s`.
Statement 2: every compact connected simple Lie group `(G, L)` with Wilson's weight of its
carrier.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentsWithTheTopLevelSuppliedFromMomentsOfTheLadderTermsBelow4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The ladder bound from means alone -/

/-- **(1) `ladder_moment_of_moments_of_the_level_terms`.** THE LADDER BOUND IN A FIXED ORDER FROM
    MEANS ALONE. For a ladder of `r` rungs, a pyramid and a continuous `ψ` of the configurations
    of a lattice `N₂` equal to the finest lattice of the ladder: if the moment of the pinned
    block of `ψ` is at most `Mb 0` and the moments of the level differences `k < r` are at most
    `Mb (k + 1)`, each scaled by its share, then the ladder's mean of
    `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most `Σ_{i < r + 1} θ i Mb i`. -/
theorem ladder_moment_of_moments_of_the_level_terms {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ)
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    (q : ℕ)
    (hpin : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z
              (fun p ↦ pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) p.1) tr -
            towerMeanOfPair s aSeq β₀ M r
              (fun p ↦ pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) p.1)| /
            θ 0) ^ q) ≤ Mb 0)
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
      ∑ i ∈ Finset.range (r + 1), θ i * Mb i := by
  have hc := continuous_castCfg (G := G) h
  have hF : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ ψ (castCfg h U)) :=
    hψ.comp hc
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
  exact ladder_moment_of_level_functions hs aSeq β₀ M r R z h hψ r
    (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)))
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) θ Mb
    (fun k _ ↦ continuous_levelBlockOfPair hs aSeq β₀ M r hF k)
    (fun p ↦ levelBlockOfPair_top hs aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) p)
    hθ hsum q
    (fun i hi ↦ by
      rcases i with _ | k
      · rw [e0]
        exact hpin
      · rw [ek k]
        exact hmom k (Nat.lt_of_succ_lt_succ hi))

/-! ## Section 2. The annulus mean with the top level supplied -/

/-- **(2) `annulus_moment_with_top_level_from_moments_below`.** THE MOMENTS OF THE ANNULUS MEAN
    WITH THE TOP LEVEL SUPPLIED, FROM THE MOMENTS OF THE LADDER'S TERMS BELOW IT. With the
    constants of root 2465: for a field `ψ` with `|ψ 0| ≤ B` whose reading on the finest lattice
    of the ladder reads the tree gauge of the blocks within three steps of `z₀`: if the moment
    of the pinned block is at most `Mb 0` and the moments of the level differences `k < r` are
    at most `Mb (k + 1)`, then Wilson's mean of `|annulusCondCentred R ψ 0| ^ (m + 2)` is at
    most `Σ_{i < r + 1} θ i Mb i` plus the term of the top level. -/
theorem annulus_moment_with_top_level_from_moments_below
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r₀ c_gain β_c C_bad c_bad : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r₀ ∧ r₀ < 1 ∧ 0 < c_gain ∧ 1 ≤ β_c ∧ 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (aSeq : ℕ → ℝ) {β₀ : ℝ} (_hβ : β_c ≤ β₀) {M r R' M' R : ℕ} [NeZero M] [NeZero M']
        (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (_hR : 1 ≤ R)
        (_hRR : 2 ^ (r + 1) * (R' + 1) ≤ R + 1) (_ha : aSeq r = a_ker * β₀)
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
            finestLinkSet (pyrLinkPred M (r + 1) R' 0) e)
        {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (_hψ : Continuous (ψ 0))
        {B : ℝ} (_hB : ∀ U, |ψ 0 U| ≤ B)
        (_hread : ReadsTreeGaugeOn (ladderDouble r (cube4 M)) (concentricBlockBall4D z₀ 3)
          (fun U ↦ ψ 0 (castCfg h U)))
        (θ Mb : ℕ → ℝ) (_hθ : ∀ i < r + 1 + 1, 0 < θ i)
        (_hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1) (m : ℕ)
        (_hpin : iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
                (fun p ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
                  (fun U ↦ ψ 0 (castCfg h U)) p.1) tr -
              towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (fun p ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
                  (fun U ↦ ψ 0 (castCfg h U)) p.1)| /
              θ 0) ^ (m + 2)) ≤ Mb 0)
        (_hmom : ∀ k < r, iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
                (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                  (fun U ↦ ψ 0 (castCfg h U)) k) tr -
              towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                  (fun U ↦ ψ 0 (castCfg h U)) k)| /
              θ (k + 1)) ^ (m + 2)) ≤ Mb (k + 1)),
        ymExpect4D G L.carrier.wilsonPlaq β₀ (cube4 M')
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq β₀ M' R ψ 0 U| ^ (m + 2)) ≤
          ∑ i ∈ Finset.range (r + 1), θ i * Mb i +
            θ (r + 1) * ((θ (r + 1) ^ (m + 2))⁻¹ *
              ((4 * B * (1 / 2 : ℝ) ^ J) ^ (m + 2) + (8 * B) ^ (m + 2) *
                (((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - (3 * J + 1)) *
                  (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - (3 * J + 1))))) := by
  obtain ⟨D₀, A, r₀, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr₀, hr₀1, hc_gain, hβ_c, hC_bad,
    hc_bad, htop⟩ := topLevelDiff_moment_of_screens L ha_pos ha_max
  refine ⟨D₀, A, r₀, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr₀, hr₀1, hc_gain, hβ_c, hC_bad,
    hc_bad, ?_⟩
  intro aSeq β₀ hβ M r R' M' R _ _ h hR hRR ha n' hn' z₀ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster
    g' hg' hpyr ψ hψ B hB hread θ Mb hθ hsum m hpin hmom
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hF : Continuous
      (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦ ψ 0 (castCfg h U)) :=
    hψ.comp (continuous_castCfg (G := G) h)
  have hFb : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G, |ψ 0 (castCfg h U)| ≤ B :=
    fun U ↦ hB (castCfg h U)
  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt =
      (4 * B * (1 / 2 : ℝ) ^ J) ^ (m + 2) + (8 * B) ^ (m + 2) *
        (((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - (3 * J + 1)) *
          (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - (3 * J + 1))) := ⟨_, rfl⟩
  -- the top level, in the scale of its share
  have htopm : iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ |pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ ψ 0 (castCfg h U)) r) tr -
          towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ ψ 0 (castCfg h U)) r)| ^ (m + 2)) ≤ Wt := by
    rw [hWt]
    exact htop aSeq hβ M r R' (0 : Site4D (cube4 M)) ha n' hn' z₀ n J ρ_c Q₀ hQ0 hQsep hρ hcap
      hmaster hg' hpyr hF hFb hread m
  have hθr : 0 < θ (r + 1) := hθ (r + 1) (by omega)
  have htops := iterTowerExpect4D_abs_div_pow_le hs aSeq β₀ (cube4 M) (r + 1)
    ((continuous_pyrMeanOfPair hs aSeq β₀ M (r + 1) R' (0 : Site4D (cube4 M))
      (continuous_levelDiffOfPair hs aSeq β₀ M (r + 1) hF r)).sub continuous_const)
    hθr (m + 2) htopm
  -- the bounds of the terms with the top level in the last place
  obtain ⟨Mb', hMb'lt, hMb'r⟩ : ∃ Mb' : ℕ → ℝ,
      (∀ i, i < r + 1 → Mb' i = Mb i) ∧ Mb' (r + 1) = (θ (r + 1) ^ (m + 2))⁻¹ * Wt :=
    ⟨fun i ↦ if i < r + 1 then Mb i else (θ (r + 1) ^ (m + 2))⁻¹ * Wt,
      (fun i hi ↦ by
        change (if i < r + 1 then Mb i else (θ (r + 1) ^ (m + 2))⁻¹ * Wt) = Mb i
        exact ite_eq_left hi),
      (by
        change (if r + 1 < r + 1 then Mb (r + 1) else (θ (r + 1) ^ (m + 2))⁻¹ * Wt) =
          (θ (r + 1) ^ (m + 2))⁻¹ * Wt
        exact ite_eq_right (lt_irrefl (r + 1)))⟩
  have hpin' : iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
            (fun p ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
              (fun U ↦ ψ 0 (castCfg h U)) p.1) tr -
          towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (fun p ↦ pinnedBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
              (fun U ↦ ψ 0 (castCfg h U)) p.1)| /
          θ 0) ^ (m + 2)) ≤ Mb' 0 := by
    rw [hMb'lt 0 (Nat.succ_pos r)]
    exact hpin
  have hmom' : ∀ k < r + 1, iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ ψ 0 (castCfg h U)) k) tr -
          towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ ψ 0 (castCfg h U)) k)| /
          θ (k + 1)) ^ (m + 2)) ≤ Mb' (k + 1) := by
    intro k hk
    by_cases hkr : k < r
    · rw [hMb'lt (k + 1) (by omega)]
      exact hmom k hkr
    · have hk' : k = r := by omega
      rw [hk', hMb'r]
      exact htops
  have key := ladder_moment_of_moments_of_the_level_terms hs aSeq β₀ M (r + 1) R'
    (0 : Site4D (cube4 M)) h hψ θ Mb' hθ hsum (m + 2) hpin' hmom'
  have hS : ∑ i ∈ Finset.range (r + 1 + 1), θ i * Mb' i =
      ∑ i ∈ Finset.range (r + 1), θ i * Mb i +
        θ (r + 1) * ((θ (r + 1) ^ (m + 2))⁻¹ * Wt) := by
    rw [Finset.sum_range_succ, hMb'r]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [hMb'lt i (Finset.mem_range.mp hi)])
  rw [hS, hWt] at key
  exact (ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect hs aSeq β₀ h
    hR hRR hψ m).trans key

end

end Aperanton.AnnulusMomentsWithTheTopLevelSuppliedFromMomentsOfTheLadderTermsBelow4D
