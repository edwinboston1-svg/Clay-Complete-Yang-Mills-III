/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D

/-!
# The conditional means of the corrected cell field over the finest level are one-rung means

Namespace
`Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The conditional mean over a set of the ladder's links `trajCondExpect` (root 893), the
one-rung conditional mean `stepSetCondExpect` and the identity of a conditional mean over
links of the finest level with a one-rung mean, for a function of the finest configuration
(root 894); the patch rule of the coarser levels (root 894); the corrected cell field at a
pair (the module of the set 1223wj); the level means of a function of the pair (root 2286).

## What it proves

1. `trajCondExpect_congr_on_patches`: two functions of the trajectory with the same values at
   every patch of a trajectory `ω` on the links of `P` have the same conditional mean over
   `P` at `ω`.
2. `trajCondExpect_finestLevel_pair_eq_stepSetCondExpect`: THE SLICE IS ONE RUNG, FOR A
   FUNCTION OF THE LEVEL BELOW THE FINEST AND THE FINEST CONFIGURATION. For a set `P` of the
   ladder's links in the finest level and a function `F₂` of the pair (configuration of the
   level `r`, finest configuration): the conditional mean over `P` of
   `F₂ (level r, top)` is the one-rung mean over the fine links of `P` of `F₂ (Vr, ·)`, at
   the coarse field `Vr` of the level `r` and the finest configuration of the trajectory.
3. `correctedOneRungField` (the cell field plus the dial correction at a fixed coarse field,
   as a function of the fine field);
   `trajCondExpect_finestLevel_correctedCellField`: THE CONDITIONAL MEAN OF THE CORRECTED CELL
   FIELD OVER LINKS OF THE FINEST LEVEL IS A ONE-RUNG MEAN of `correctedOneRungField` at the
   level `r` of the trajectory;
   `pairLevelMean_top_rung_correctedCellField`: the level mean of the corrected cell field at
   the level `r` is the one-rung mean over all the fine links.

## The constant at the values its hypotheses force

The statements are identities; they hold no constant.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the top level difference of the corrected cell field (roots 2286 and the
module of the set 1223wi): its pyramid mean is the pyramid mean of the difference of two
one-rung means of `correctedOneRungField`, over the fine links inside the pyramid and over
all the fine links, at the same coarse field.

## The controls

For a function `F₂` that does not read the level `r`, statement 2 is root 894's identity. At
`c₀ = 0` the corrected one-rung field is the cell field.

## Domain of the theorems

Every compact Hausdorff second countable topological group with its Borel sigma algebra,
every continuous plaquette function, every ladder of `r + 1` rungs.
-/

set_option autoImplicit false

namespace Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D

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
open Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D

/-- Two functions of the trajectory with the same values at every patch of `ω` on the links
    of `P` have the same conditional mean over `P` at `ω`. -/
theorem trajCondExpect_congr_on_patches (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n : ℕ)
    (P : TrajLink4D Nc n → Prop) [DecidablePred P]
    {Ψ₁ Ψ₂ : (TrajLink4D Nc n → G) → ℝ} (V : Link4D Nc → G) (ω : TrajLink4D Nc n → G)
    (h : ∀ u_in : Subtype P → G, Ψ₁ (patchTraj P u_in ω) = Ψ₂ (patchTraj P u_in ω)) :
    trajCondExpect G s aSeq β₀ Nc n P Ψ₁ V ω = trajCondExpect G s aSeq β₀ Nc n P Ψ₂ V ω := by
  unfold trajCondExpect
  simp_rw [h]

/-- **THE SLICE IS ONE RUNG, FOR A FUNCTION OF THE LEVEL BELOW THE FINEST AND THE FINEST
    CONFIGURATION.** -/
theorem trajCondExpect_finestLevel_pair_eq_stepSetCondExpect (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (F₂ : (Link4D (scaleBox4D r Nc) → G) → (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondExpect G s aSeq β₀ Nc (r + 1) P
        (fun ω' ↦ F₂ (trajLevelConfig V ω' r (Nat.le_succ r)) (trajTopConfig V ω')) V ω =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) β₀ (finestLinkSet P) (F₂ (trajLevelConfig V ω r (Nat.le_succ r)))
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) := by
  rw [← trajCondExpect_finestLevel_eq_stepSetCondExpect G hs aSeq β₀ Nc r P hP
    (F₂ (trajLevelConfig V ω r (Nat.le_succ r))) V ω]
  refine trajCondExpect_congr_on_patches G s aSeq β₀ Nc (r + 1) P V ω fun u_in ↦ ?_
  rw [trajLevelConfig_patchTraj_of_le P hP V u_in ω r (Nat.le_succ r) le_rfl]

/-- **The corrected one-rung field**: the cell field plus the dial correction at a fixed
    coarse field, as a function of the fine field. -/
def correctedOneRungField {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) {M r M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ)
    (Vr : Link4D (scaleBox4D r (cube4 M)) → G)
    (U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G) : ℝ :=
  ψ 0 (castCfg h U) + dialCorrection G s (aSeq r) S c c₀ (Vr, U)

/-- **THE CONDITIONAL MEAN OF THE CORRECTED CELL FIELD OVER LINKS OF THE FINEST LEVEL IS A
    ONE-RUNG MEAN.** -/
theorem trajCondExpect_finestLevel_correctedCellField (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r M' : ℕ} [NeZero M]
    [NeZero M'] (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ)
    (P : TrajLink4D (cube4 M) (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D (cube4 M) (r + 1), P p → p.1.1 = r)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) (r + 1) → G) :
    trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) P
        (fun ω' ↦ correctedCellField s aSeq h ψ S c c₀ (V, ω')) V ω =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M))
        (Nc := scaleBox4D r (cube4 M)) s (aSeq r) β₀ (finestLinkSet P)
        (correctedOneRungField s aSeq h ψ S c c₀ (trajLevelConfig V ω r (Nat.le_succ r)))
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) := by
  have e : (fun ω' : TrajLink4D (cube4 M) (r + 1) → G ↦
      correctedCellField s aSeq h ψ S c c₀ (V, ω')) =
      fun ω' ↦ correctedOneRungField s aSeq h ψ S c c₀
        (trajLevelConfig V ω' r (Nat.le_succ r)) (trajTopConfig V ω') := by
    funext ω'
    exact correctedCellField_apply s aSeq h ψ S c c₀ (V, ω')
  rw [e]
  exact trajCondExpect_finestLevel_pair_eq_stepSetCondExpect G hs aSeq β₀ (cube4 M) r P hP
    (correctedOneRungField s aSeq h ψ S c c₀) V ω

/-- The level mean of the corrected cell field at the level `r` is the one-rung mean of the
    corrected one-rung field over the fine links of the finest level. -/
theorem pairLevelMean_top_rung_correctedCellField (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r M' : ℕ} [NeZero M]
    [NeZero M'] (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ)
    (q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G)) :
    pairLevelMean s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) r q =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M))
        (Nc := scaleBox4D r (cube4 M)) s (aSeq r) β₀
        (finestLinkSet (levelAbovePred (cube4 M) (r + 1) r))
        (correctedOneRungField s aSeq h ψ S c c₀
          (trajLevelConfig q.1 q.2 r (Nat.le_succ r)))
        (trajLevelConfig q.1 q.2 r (Nat.le_succ r)) (trajTopConfig q.1 q.2) := by
  unfold pairLevelMean
  exact trajCondExpect_finestLevel_correctedCellField G hs aSeq β₀ h ψ S c c₀
    (levelAbovePred (cube4 M) (r + 1) r)
    (fun p (hp : r ≤ p.1.1) ↦ Nat.le_antisymm (Nat.le_of_lt_succ p.1.2) hp) q.1 q.2

end

end Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D
