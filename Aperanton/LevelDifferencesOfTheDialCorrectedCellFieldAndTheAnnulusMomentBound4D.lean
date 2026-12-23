/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
import Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D

/-!
# The level differences of the dial corrected cell field and the annulus moment bound

Namespace `Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The conditional mean over a set of the ladder's links `trajCondExpect` with its tower rule
under the ladder's mean (root 899), the links of the levels above a level `levelAbovePred`
(root 971), the pyramid's mean and the ladder's mean of a function of the pair (root 2206),
the term of a function of the coarsest field (root 2213), the ladder bound along a
decomposition of a function of the pair and the dial correction (root 2281), the top law of
a field corrected at the top step and the annulus moment bound from its two ladder means
(root 2276).

## What it proves

1. `pairLevelMean` (THE LEVEL MEAN OF A FUNCTION OF THE PAIR: its conditional mean over the
   ladder's links of the levels above `j`), `pairLevelDiff` (the difference of the level means
   at `k + 1` and `k`), `coarsestMean` (the level mean at the level zero as a function of the
   coarsest field); their continuity; `pairLevelMean_top` (at the finest level the level mean
   is the function), `pairLevelMean_zero_eq_coarsestMean`.
2. `levelTermOfPair`, `sum_levelTermOfPair`: a function of the pair is the coarsest mean plus
   the sum of its level differences.
3. `towerMeanOfPair_coarsestMean`: the ladder's mean of the coarsest mean is the ladder's
   mean of the function.
4. `ladder_bound_of_coarsestMean_osc_and_pair_level_differences`: THE LADDER BOUND FROM THE
   OSCILLATION OF THE COARSEST MEAN AND THE LEVEL DIFFERENCES, FOR A FUNCTION OF THE PAIR. For
   a ladder of `n` rungs, a continuous `Φ` of the pair, a continuous cutoff with values in
   `[0, 1]`, positive `θ 0, …, θ n` of sum one and a real `t`: if the coarsest mean of `Φ` has
   values at any two coarsest fields that differ by at most `K₀`, and for every `k < n` the
   ladder's mean of the cutoff times `exp ((t / θ (k + 1)) (pyramid mean of the level
   difference k))` is at most `Mb (k + 1)`, then the ladder's mean of the cutoff times
   `exp (t (pyramid mean of Φ - ladder's mean of Φ))` is at most
   `θ 0 exp ((|t| / θ 0) K₀) + Σ_{k < n} θ (k + 1) Mb (k + 1)`.
5. `correctedCellField`, `continuous_correctedCellField`,
   `towerMeanOfPair_correctedCellField`: the cell field at the top plus the dial correction at
   the top pair, as a function of the pair; its ladder's mean is the mean of the cell field.
6. `annulusCondCentred_mgf_and_compl_of_dialCorrected_level_differences`: THE ANNULUS MOMENT
   BOUND FROM THE LEVEL DIFFERENCES OF THE DIAL CORRECTED CELL FIELD. Under the hypotheses of
   4 at `t = a` and `t = -a` for the corrected cell field on the ladder of `r + 1` rungs: the
   exponential moment of `a` times the annulus mean of the cell field on the soft event is at
   most `e (2 M₁ + 1)` with `M₁ = θ 0 exp ((a / θ 0) K₀) + Σ θ (k + 1) Mb (k + 1)`, and the
   complement of the event weighs at most `R (a B + 1)` times the weight of `1 - χ`.

## The constant at the values its hypotheses force

`M₁` holds `exp ((a / θ 0) K₀)`: with `a` of the order `16 ^ (r + 1) R' ^ 4 / (c_R C_ann₀)`
the oscillation `K₀` of the coarsest mean is asked of the order `θ 0 / a`. The level
difference `k` is asked at the parameter `a / θ (k + 1)`. No number of the lattice enters.

## The field it works towards

`hpyr_large` of root 966, whose conclusion is the moment clause of
`CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root 1594). Root 2213 holds
statement 4 for a function of the finest configuration; here it is held for a function of the
pair, which the cell field corrected by the dial observables of the top step is. What is left
of the two ladder bounds of the corrected field: `hosc` (the oscillation of its coarsest mean)
and the two ladder means of each of its level differences.

## The controls

With `c₀ = 0` the corrected field is the cell field at the top and statement 6 is root 2213
joined to root 892. At `n = 0` statement 4 has no level difference and reads the term of a
function of the coarsest field.

## Domain of the theorems

Every compact Hausdorff second countable topological group with its Borel sigma algebra,
every continuous plaquette function, every ladder.
-/

set_option autoImplicit false

namespace Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The level means of a function of the pair -/

/-- **The level mean of a function of the pair** at the level `j`: its conditional mean over
    the ladder's links of the levels above `j`. -/
def pairLevelMean (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ) (j : ℕ)
    (q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G)) : ℝ :=
  trajCondExpect G s aSeq β₀ (cube4 M) n (levelAbovePred (cube4 M) n j)
    (fun ω' ↦ Φ (q.1, ω')) q.1 q.2

/-- The difference of the level means at the levels `k + 1` and `k`. -/
def pairLevelDiff (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ) (k : ℕ)
    (q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G)) : ℝ :=
  pairLevelMean s aSeq β₀ M n Φ (k + 1) q - pairLevelMean s aSeq β₀ M n Φ k q

/-- The level mean at the level zero, as a function of the coarsest field. -/
def coarsestMean (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ)
    (V : Link4D (cube4 M) → G) : ℝ :=
  pairLevelMean s aSeq β₀ M n Φ 0 (V, fun _ ↦ 1)

/-- The level mean of a continuous function of the pair is continuous. -/
theorem continuous_pairLevelMean {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M n : ℕ) [NeZero M]
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ} (hΦ : Continuous Φ)
    (j : ℕ) :
    Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) ↦
      pairLevelMean s aSeq β₀ M n Φ j q) := by
  unfold pairLevelMean
  exact continuous_trajCondExpect_joint G hs aSeq β₀ (cube4 M) n
    (levelAbovePred (cube4 M) n j) hΦ

/-- At the finest level the level mean is the function. -/
theorem pairLevelMean_top {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G)) :
    pairLevelMean s aSeq β₀ M n Φ n p = Φ p := by
  unfold pairLevelMean
  exact LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D.trajCondExpect_of_empty
    G hs aSeq β₀ (cube4 M) n (levelAbovePred (cube4 M) n n) p.1
    (fun q (hq : n ≤ q.1.1) ↦ absurd q.1.2 (not_lt.mpr hq))
    (fun ω' ↦ Φ (p.1, ω')) p.2

omit [T2Space G] [SecondCountableTopology G] in
/-- At the level zero the level mean does not read the trajectory. -/
theorem pairLevelMean_zero_congr (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ)
    (V : Link4D (cube4 M) → G) (ω ω' : TrajLink4D (cube4 M) n → G) :
    pairLevelMean s aSeq β₀ M n Φ 0 (V, ω) = pairLevelMean s aSeq β₀ M n Φ 0 (V, ω') := by
  unfold pairLevelMean
  exact trajCondExpect_congr_off G s aSeq β₀ (cube4 M) n (levelAbovePred (cube4 M) n 0) _ V
    (fun q hq ↦ absurd (Nat.zero_le q.1.1) hq)

omit [T2Space G] [SecondCountableTopology G] in
/-- At the level zero the level mean is the coarsest mean at the coarsest field. -/
theorem pairLevelMean_zero_eq_coarsestMean (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n : ℕ)
    [NeZero M] (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G)) :
    pairLevelMean s aSeq β₀ M n Φ 0 p = coarsestMean s aSeq β₀ M n Φ p.1 := by
  unfold coarsestMean
  exact pairLevelMean_zero_congr s aSeq β₀ M n Φ p.1 p.2 (fun _ ↦ 1)

/-- The coarsest mean of a continuous function of the pair is continuous. -/
theorem continuous_coarsestMean {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M n : ℕ) [NeZero M]
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun V : Link4D (cube4 M) → G ↦ coarsestMean s aSeq β₀ M n Φ V) := by
  unfold coarsestMean
  exact (continuous_pairLevelMean hs aSeq β₀ M n hΦ 0).comp
    (continuous_id.prodMk continuous_const)

/-! ## Section 2. A function of the pair as its coarsest mean plus its level differences -/

/-- The terms of the decomposition along the levels: the coarsest mean, then the level
    differences. -/
def levelTermOfPair (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ) :
    ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ
  | 0 => fun p ↦ coarsestMean s aSeq β₀ M n Φ p.1
  | k + 1 => pairLevelDiff s aSeq β₀ M n Φ k

/-- The terms are continuous. -/
theorem continuous_levelTermOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M n : ℕ) [NeZero M]
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ} (hΦ : Continuous Φ) :
    ∀ i : ℕ, Continuous (levelTermOfPair s aSeq β₀ M n Φ i)
  | 0 => (continuous_coarsestMean hs aSeq β₀ M n hΦ).comp continuous_fst
  | k + 1 => (continuous_pairLevelMean hs aSeq β₀ M n hΦ (k + 1)).sub
      (continuous_pairLevelMean hs aSeq β₀ M n hΦ k)

/-- **A FUNCTION OF THE PAIR IS ITS COARSEST MEAN PLUS THE SUM OF ITS LEVEL DIFFERENCES.** -/
theorem sum_levelTermOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M n : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G)) :
    ∑ i ∈ Finset.range (n + 1), levelTermOfPair s aSeq β₀ M n Φ i p = Φ p := by
  rw [Finset.sum_range_succ']
  have h1 : ∑ k ∈ Finset.range n, levelTermOfPair s aSeq β₀ M n Φ (k + 1) p =
      pairLevelMean s aSeq β₀ M n Φ n p - pairLevelMean s aSeq β₀ M n Φ 0 p := by
    have e : ∀ k ∈ Finset.range n, levelTermOfPair s aSeq β₀ M n Φ (k + 1) p =
        pairLevelMean s aSeq β₀ M n Φ (k + 1) p - pairLevelMean s aSeq β₀ M n Φ k p :=
      fun k _ ↦ rfl
    rw [Finset.sum_congr rfl e]
    exact Finset.sum_range_sub (fun k ↦ pairLevelMean s aSeq β₀ M n Φ k p) n
  rw [h1, pairLevelMean_top hs aSeq β₀ M n Φ p]
  change Φ p - pairLevelMean s aSeq β₀ M n Φ 0 p + coarsestMean s aSeq β₀ M n Φ p.1 = Φ p
  rw [pairLevelMean_zero_eq_coarsestMean]
  ring

/-- The ladder's mean of the coarsest mean is the ladder's mean of the function. -/
theorem towerMeanOfPair_coarsestMean {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M n : ℕ) [NeZero M]
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ} (hΦ : Continuous Φ) :
    towerMeanOfPair s aSeq β₀ M n (fun p ↦ coarsestMean s aSeq β₀ M n Φ p.1) =
      towerMeanOfPair s aSeq β₀ M n Φ := by
  have h := iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ (cube4 M) n
    (levelAbovePred (cube4 M) n 0) (G_ext := fun _ ↦ (1 : ℝ)) (Φ := Φ) continuous_const hΦ
    (fun _ _ _ ↦ rfl)
  simp only [one_mul] at h
  unfold towerMeanOfPair
  refine Eq.trans ?_ h.symm
  refine congrArg _ (funext fun tr ↦ ?_)
  exact (pairLevelMean_zero_eq_coarsestMean s aSeq β₀ M n Φ
    (towerToTrajHomeomorph G (cube4 M) n tr)).symm

/-! ## Section 3. The ladder bound from the coarsest mean and the level differences -/

/-- **THE LADDER BOUND FROM THE OSCILLATION OF THE COARSEST MEAN AND THE LEVEL DIFFERENCES, FOR
    A FUNCTION OF THE PAIR.** -/
theorem ladder_bound_of_coarsestMean_osc_and_pair_level_differences {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M n R : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) n → G) → ℝ} (hΦ : Continuous Φ)
    {χ : (Link4D (scaleBox4D n (cube4 M)) → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < n + 1, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range (n + 1), θ i = 1) {K₀ : ℝ}
    (hosc : ∀ V V' : Link4D (cube4 M) → G,
      coarsestMean s aSeq β₀ M n Φ V - coarsestMean s aSeq β₀ M n Φ V' ≤ K₀)
    (t : ℝ)
    (hdiff : ∀ k < n, iterTowerExpect4D G s aSeq β₀ (cube4 M) n
        (fun tr ↦ χ (towerTopConfig n tr) *
          Real.exp (t / θ (k + 1) *
            pyrMeanOfPair s aSeq β₀ M n R z (pairLevelDiff s aSeq β₀ M n Φ k) tr)) ≤
        Mb (k + 1)) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) n
        (fun tr ↦ χ (towerTopConfig n tr) *
          Real.exp (t * (pyrMeanOfPair s aSeq β₀ M n R z Φ tr -
            towerMeanOfPair s aSeq β₀ M n Φ))) ≤
      θ 0 * Real.exp (|t| / θ 0 * K₀) + ∑ k ∈ Finset.range n, θ (k + 1) * Mb (k + 1) := by
  have hθ0 : 0 < θ 0 := hθ 0 (Nat.succ_pos n)
  have hW : Continuous (fun tr : ScaleTower4D G (cube4 M) n ↦ χ (towerTopConfig n tr)) :=
    hχ.comp (continuous_towerTopConfig n)
  have hW0 : ∀ tr : ScaleTower4D G (cube4 M) n, 0 ≤ χ (towerTopConfig n tr) := fun tr ↦ hχ0 _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = towerMeanOfPair s aSeq β₀ M n
      (fun p ↦ coarsestMean s aSeq β₀ M n Φ p.1) := ⟨_, rfl⟩
  have hm₀' : m₀ = towerMeanOfPair s aSeq β₀ M n Φ :=
    hm₀.trans (towerMeanOfPair_coarsestMean hs aSeq β₀ M n hΦ)
  have hcs : (0 : ℝ) + ∑ i ∈ Finset.range (n + 1), consBound m₀ (fun _ ↦ (0 : ℝ)) i =
      towerMeanOfPair s aSeq β₀ M n Φ := by
    rw [Finset.sum_range_succ', zero_add,
      Finset.sum_eq_zero (fun k _ ↦ (rfl : consBound m₀ (fun _ ↦ (0 : ℝ)) (k + 1) = 0)),
      zero_add]
    exact hm₀'
  have hb := ladder_bound_of_pair_decomposition hs aSeq β₀ M n R z (Φ := Φ) hW hW0 (n + 1) θ 0
    (levelTermOfPair s aSeq β₀ M n Φ)
    (fun i _ ↦ continuous_levelTermOfPair hs aSeq β₀ M n hΦ i) hθ hsum
    (fun p ↦ by rw [zero_add]; exact (sum_levelTermOfPair hs aSeq β₀ M n Φ p).symm) t
    (consBound m₀ (fun _ ↦ (0 : ℝ)))
  rw [hcs] at hb
  have hterm : ∀ i < n + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) n
      (fun tr ↦ χ (towerTopConfig n tr) * Real.exp (t / θ i *
        (pyrMeanOfPair s aSeq β₀ M n R z (levelTermOfPair s aSeq β₀ M n Φ i) tr -
          consBound m₀ (fun _ ↦ (0 : ℝ)) i))) ≤
      consBound (Real.exp (|t| / θ 0 * K₀)) Mb i := by
    intro i hi
    cases i with
    | zero =>
      have h0 := iterTowerExpect4D_cutoff_mul_exp_coarsest_le hs aSeq β₀ M n R z
        (continuous_coarsestMean hs aSeq β₀ M n hΦ) hχ hχ1 hosc (t / θ 0)
      rw [abs_div, abs_of_pos hθ0, ← hm₀] at h0
      exact h0
    | succ k =>
      have hk := hdiff k (Nat.lt_of_succ_lt_succ hi)
      have e : (fun tr : ScaleTower4D G (cube4 M) n ↦ χ (towerTopConfig n tr) *
          Real.exp (t / θ (k + 1) *
            (pyrMeanOfPair s aSeq β₀ M n R z (levelTermOfPair s aSeq β₀ M n Φ (k + 1)) tr -
              consBound m₀ (fun _ ↦ (0 : ℝ)) (k + 1)))) =
          fun tr ↦ χ (towerTopConfig n tr) * Real.exp (t / θ (k + 1) *
            pyrMeanOfPair s aSeq β₀ M n R z (pairLevelDiff s aSeq β₀ M n Φ k) tr) := by
        funext tr
        change χ (towerTopConfig n tr) * Real.exp (t / θ (k + 1) *
          (pyrMeanOfPair s aSeq β₀ M n R z (pairLevelDiff s aSeq β₀ M n Φ k) tr - 0)) = _
        rw [sub_zero]
      rw [e]
      exact hk
  refine hb.trans ?_
  have hle : ∑ i ∈ Finset.range (n + 1), θ i *
      iterTowerExpect4D G s aSeq β₀ (cube4 M) n
        (fun tr ↦ χ (towerTopConfig n tr) * Real.exp (t / θ i *
          (pyrMeanOfPair s aSeq β₀ M n R z (levelTermOfPair s aSeq β₀ M n Φ i) tr -
            consBound m₀ (fun _ ↦ (0 : ℝ)) i))) ≤
      ∑ i ∈ Finset.range (n + 1), θ i * consBound (Real.exp (|t| / θ 0 * K₀)) Mb i :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hterm i (Finset.mem_range.mp hi))
        (hθ i (Finset.mem_range.mp hi)).le
  refine hle.trans (le_of_eq ?_)
  rw [Finset.sum_range_succ', add_comm]
  rfl

/-! ## Section 4. The dial corrected cell field -/

/-- **The dial corrected cell field**: the cell field at the top plus the dial correction at
    the top pair, as a function of the coarsest field and the trajectory. -/
def correctedCellField (s : G → ℝ) (aSeq : ℕ → ℝ) {M r M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ) :
    (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ :=
  towerFnOnPair G (cube4 M) (r + 1)
    (fun tr' ↦ ψ 0 (castCfg h (towerTopConfig (r + 1) tr')) +
      dialCorrection G s (aSeq r) S c c₀ (topStepPairOfTower r tr'))

omit [T2Space G] in
/-- The dial corrected cell field is continuous. -/
theorem continuous_correctedCellField {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    {M r M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ) :
    Continuous (correctedCellField s aSeq h ψ S c c₀) := by
  unfold correctedCellField
  refine continuous_towerFnOnPair G (cube4 M) (r + 1) ?_
  exact ((hψ.comp (continuous_castCfg h)).comp (continuous_towerTopConfig (r + 1))).add
    ((continuous_dialCorrection G hs (aSeq r) S c c₀).comp
      (continuous_topStepPairOfTower G (cube4 M) r))

/-- The ladder's mean of the dial corrected cell field is the mean of the cell field. -/
theorem towerMeanOfPair_correctedCellField {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) {M r M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ) :
    towerMeanOfPair s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) =
      fieldMean s β₀ (cube4 M') ψ := by
  have hψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ψ 0 (castCfg h U)) := hψ.comp (continuous_castCfg h)
  have h1 := topLaw_of_topPair_correction G hs aSeq β₀ (cube4 M) r
    (ψ' := fun U ↦ ψ 0 (castCfg h U)) hψc
    (continuous_dialCorrection G hs (aSeq r) S c c₀)
    (integral_stapledBlockKer_mul_dialCorrection G hs (aSeq r) S c c₀)
    (g := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_mul] at h1
  have h2 := iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) (r + 1)
    (F := fun U ↦ ψ 0 (castCfg h U)) hψc
  have h3 := ymExpect4D_castCfg G s β₀ h (ψ 0)
  exact h1.trans (h2.trans h3)

/-! ## Section 5. The annulus moment bound from the level differences -/

/-- **THE ANNULUS MOMENT BOUND FROM THE LEVEL DIFFERENCES OF THE DIAL CORRECTED CELL FIELD.**
    If the coarsest mean of the dial corrected cell field has values at any two coarsest
    fields that differ by at most `K₀`, and for every `k < r + 1` the two ladder means of the
    cutoff times `exp (± (a / θ (k + 1)) (pyramid mean of its level difference k))` are at
    most `Mb (k + 1)`, with positive `θ 0, …, θ (r + 1)` of sum one, then the exponential
    moment of `a` times the annulus mean of the cell field on the soft event is at most
    `e (2 M₁ + 1)`, `M₁ = θ 0 exp ((a / θ 0) K₀) + Σ θ (k + 1) Mb (k + 1)`, and the complement
    of the event weighs at most `R (a B + 1)` times the weight of `1 - χ`. -/
theorem annulusCondCentred_mgf_and_compl_of_dialCorrected_level_differences
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {a B : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ)
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1 + 1, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1) {K₀ : ℝ}
    (hosc : ∀ V V' : Link4D (cube4 M) → G,
      coarsestMean s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) V -
        coarsestMean s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) V' ≤ K₀)
    (hpos : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a / θ (k + 1) *
            pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
              (pairLevelDiff s aSeq β₀ M (r + 1)
                (correctedCellField s aSeq h ψ S c c₀) k) tr)) ≤ Mb (k + 1))
    (hneg : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a / θ (k + 1) *
            pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
              (pairLevelDiff s aSeq β₀ M (r + 1)
                (correctedCellField s aSeq h ψ S c c₀) k) tr)) ≤ Mb (k + 1)) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * (θ 0 * Real.exp (a / θ 0 * K₀) +
        ∑ k ∈ Finset.range (r + 1), θ (k + 1) * Mb (k + 1)) + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  have hc := continuous_castCfg (G := G) h
  have hχ' : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ (castCfg h U)) := hχ.comp hc
  have hΦ := continuous_correctedCellField hs aSeq h hψ S c c₀
  have hmean := towerMeanOfPair_correctedCellField hs aSeq β₀ h hψ S c c₀
  have hp := ladder_bound_of_coarsestMean_osc_and_pair_level_differences hs aSeq β₀ M (r + 1)
    R' 0 hΦ hχ' (fun U ↦ hχ0 _) (fun U ↦ hχ1 _) θ Mb hθ hsum hosc a hpos
  have hn := ladder_bound_of_coarsestMean_osc_and_pair_level_differences hs aSeq β₀ M (r + 1)
    R' 0 hΦ hχ' (fun U ↦ hχ0 _) (fun U ↦ hχ1 _) θ Mb hθ hsum hosc (-a) hneg
  rw [hmean] at hp hn
  rw [abs_of_nonneg ha] at hp
  rw [abs_neg, abs_of_nonneg ha] at hn
  exact annulusCondCentred_mgf_and_compl_of_pyramid_topPairCorrection G hs aSeq β₀ h hR hρ hψ
    ha hB hχ hχ0 hχ1 hχ_ext (continuous_dialCorrection G hs (aSeq r) S c c₀)
    (integral_stapledBlockKer_mul_dialCorrection G hs (aSeq r) S c c₀) hp hn

end

end Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D
