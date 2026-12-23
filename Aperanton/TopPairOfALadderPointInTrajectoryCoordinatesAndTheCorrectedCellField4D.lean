/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D

/-!
# The top pair of a ladder point in trajectory coordinates, and the corrected cell field

Namespace
`Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The homeomorphism `towerToTrajHomeomorph` of the points of a ladder onto the pairs of the
coarsest field and the trajectory, with its identity on the bottom and the top configuration
(root 852); the level configurations `trajLevelConfig` and `trajTopConfig` of a trajectory;
the top pair `topStepPairOfTower` of a ladder point (root 911); the dial corrected cell field
`correctedCellField` (root 2286).

## What it proves

1. `trajLevelConfig_towerToTraj_below_top`: for a point `tr` of a ladder of `r + 1` rungs, the
   configuration of the level `r` of its trajectory is the top configuration of the ladder
   point of `r` rungs below it.
2. `topStepPairOfTower_eq_traj`: THE TOP PAIR IN TRAJECTORY COORDINATES: the top pair of `tr`
   is the pair of the level `r` and the top configuration of its trajectory.
3. `correctedCellField_apply`: THE CORRECTED CELL FIELD AT A PAIR: at every pair `q` of a
   coarsest field and a trajectory it is the cell field at the top configuration of `q` plus
   the dial correction at the pair of the level `r` and the top configuration of `q`.

## The constant at the values its hypotheses force

The statements are identities; they hold no constant.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the level differences of the corrected cell field (root 2286): a conditional
mean over links of the finest level patches the top configuration and leaves the level `r`
(root 894), so by statement 3 such a mean of the corrected field is a one-rung mean of a
function of the fine field at a fixed coarse field.

## The controls

At `c₀ = 0` statement 3 reads the cell field at the top configuration.

## Domain of the theorems

Every compact topological group with its Borel sigma algebra, every ladder.
-/

set_option autoImplicit false

namespace Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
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
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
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
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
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
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D
open Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D

open private trajSplitHomeomorph_lbrc trajLevelConfig_split_lower_lbrc from
  Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-- For a point of a ladder of `r + 1` rungs, the configuration of the level `r` of its
    trajectory is the top configuration of the ladder point of `r` rungs below it. -/
theorem trajLevelConfig_towerToTraj_below_top (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (tr : ScaleTower4D G Nc (r + 1)) :
    trajLevelConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 r (Nat.le_succ r) =
      towerTopConfig r tr.1 := by
  obtain ⟨tr₁, U⟩ := tr
  have hfst : (towerToTrajHomeomorph G Nc (r + 1) (tr₁, U)).1 =
      (towerToTrajHomeomorph G Nc r tr₁).1 := rfl
  have hsnd : (towerToTrajHomeomorph G Nc (r + 1) (tr₁, U)).2 =
      trajSplitHomeomorph_lbrc G Nc r (U, (towerToTrajHomeomorph G Nc r tr₁).2) := rfl
  rw [hfst, hsnd, trajLevelConfig_split_lower_lbrc _ U _ r le_rfl]
  exact (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G (fun _ ↦ 0) (fun _ ↦ 0) 0 Nc r
    tr₁).2.1

/-- **THE TOP PAIR IN TRAJECTORY COORDINATES.** The top pair of a ladder point is the pair of
    the level `r` and the top configuration of its trajectory. -/
theorem topStepPairOfTower_eq_traj (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (tr : ScaleTower4D G Nc (r + 1)) :
    topStepPairOfTower r tr =
      (trajLevelConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
          (towerToTrajHomeomorph G Nc (r + 1) tr).2 r (Nat.le_succ r),
        trajTopConfig (Nc := Nc) (r := r + 1) (towerToTrajHomeomorph G Nc (r + 1) tr).1
          (towerToTrajHomeomorph G Nc (r + 1) tr).2) := by
  rw [trajLevelConfig_towerToTraj_below_top G Nc r tr,
    (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G (fun _ ↦ 0) (fun _ ↦ 0) 0 Nc (r + 1)
      tr).2.1]
  rfl

/-- **THE CORRECTED CELL FIELD AT A PAIR.** At every pair of a coarsest field and a trajectory
    the dial corrected cell field is the cell field at the top configuration plus the dial
    correction at the pair of the level `r` and the top configuration. -/
theorem correctedCellField_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) {M r M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ)
    (q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G)) :
    correctedCellField s aSeq h ψ S c c₀ q =
      ψ 0 (castCfg h (trajTopConfig q.1 q.2)) +
        dialCorrection G s (aSeq r) S c c₀
          (trajLevelConfig q.1 q.2 r (Nat.le_succ r),
            trajTopConfig (Nc := cube4 M) (r := r + 1) q.1 q.2) := by
  obtain ⟨tr, rfl⟩ := (towerToTrajHomeomorph G (cube4 M) (r + 1)).surjective q
  unfold correctedCellField
  rw [towerFnOnPair_apply, topStepPairOfTower_eq_traj G (cube4 M) r tr,
    (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G (fun _ ↦ 0) (fun _ ↦ 0) 0 (cube4 M)
      (r + 1) tr).2.1]
  rfl

end

end Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D
