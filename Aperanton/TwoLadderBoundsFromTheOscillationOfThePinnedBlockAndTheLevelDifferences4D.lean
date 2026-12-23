/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
import Aperanton.PinnedBlockOscillationAlongTheRungs4D
/-!
# The two ladder bounds from the oscillation of the pinned block and the level differences

Namespace
`Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`levelBlock`, `levelAbovePred`, `pinnedBlock_eq_levelBlock_zero` (root 971); `pinnedBlock`
(root 970); `trajCondExpect_of_empty` (root 1143); `trajCondExpect_const` (root 893);
`continuous_trajCondExpect_joint` (root 899); `iterTowerExpect4D_mono` (root 890);
`iterTowerExpect4D_const` (root 1156); `shareProd` (root 2198); `pyrMeanOfPair`,
`towerMeanOfPair`, `continuous_pyrMeanOfPair`, `levelTerm`,
`two_ladder_bounds_of_level_functions` (root 2206).

## What it proves

1. `levelBlockOfPair` (the level block at the level `j` of a function of the finest
   configuration, as a function of the coarsest field and the trajectory), `levelDiffOfPair`
   (the level block at `k + 1` less the level block at `k`); `continuous_levelBlockOfPair`,
   `continuous_levelDiffOfPair`; `levelBlockOfPair_top` (at the finest level it is the
   function), `levelBlockOfPair_zero` (at the level zero it is the pinned block);
   `continuous_pinnedBlock_coarsest`.
2. `pyrMeanOfPair_of_coarsest` (the pyramid's mean of a function of the coarsest field is the
   function); `iterTowerExpect4D_cutoff_mul_exp_coarsest_le`: THE TERM OF A FUNCTION OF THE
   COARSEST FIELD. If the values of `g` at any two coarsest fields differ by at most `K₀`, the
   ladder's mean of a cutoff `χ ≤ 1` times
   `exp (t (pyramid mean of g - ladder's mean of g))` is at most `exp (|t| K₀)`.
3. `shareProd_one`, `consBound`;
   `two_ladder_bounds_of_pinnedBlock_osc_and_level_differences`: THE TWO LADDER BOUNDS. For a
   ladder of `r` rungs, a pyramid, a continuous `ψ` and a continuous cutoff with values in
   `[0, 1]` on a lattice equal to the finest one: if the pinned block of `ψ` has values at any
   two coarsest fields that differ by at most `K₀`, and for `k < r` the two ladder means of the
   cutoff times
   `exp (± (a / θ (k + 1)) (pyramid mean of the level difference k - its ladder's mean))` are
   at most `Mb (k + 1)`, with positive `θ 0, …, θ r` of sum one: the two means of the cutoff
   times `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most
   `θ 0 exp ((|a| / θ 0) K₀) + Σ_{k < r} θ (k + 1) Mb (k + 1)`.

## The field it works towards

`hpyr_large` of `coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements` (root 966)
and of `bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid` (root 965), the two
means at one ladder of the cutoff times `exp (± a (pyrCondExpect of the cell field - fieldMean))`.
The hypothesis on the pinned block is the conclusion of `pinnedBlock_oscLe_of_level` (root 981)
and of `levelBlock_oscLe_of_rungs` (root 971) read through `pinnedBlock_eq_levelBlock_zero`:
the oscillation of the level blocks along the rungs. The level differences are the level
block at `k + 1` less its conditional mean over the levels above `k`
(`levelBlock_eq_trajCondExpect_succ`, root 981); their pyramid's means read the exterior of
the pyramid alone. Wilson's weight enters through `iterTowerExpect4D`, `trajCondExpect` and
`pinnedBlock` at every continuous `s` and every coupling.

## The constant at the values its hypotheses force

The first term is `θ 0 exp ((|a| / θ 0) K₀)`: with a ladder of `n` rungs and
`a ≤ 16 ^ n (R' + 2) ^ 4 / (c_R C_ann₀)` the exponent is
`16 ^ n K₀ (R' + 2) ^ 4 / (c_R C_ann₀ θ 0)`, of the order one where the oscillation `K₀` of the
pinned block of the cell is of the order `16 ^ -n`. The term `k + 1` is asked at the parameter
`a / θ (k + 1)` for the level difference `k`. No number of the lattice enters.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid.
-/

set_option autoImplicit false

namespace Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D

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
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The level blocks as functions of the coarsest field and the trajectory -/

/-- The level block at the level `j` of a function of the finest configuration, as a function
    of the coarsest field and the trajectory. -/
def levelBlockOfPair (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (j : ℕ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) : ℝ :=
  levelBlock s aSeq β₀ (cube4 M) r j F p.1 p.2

/-- The difference of the level blocks at the levels `k + 1` and `k`. -/
def levelDiffOfPair (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (k : ℕ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) : ℝ :=
  levelBlockOfPair s aSeq β₀ M r F (k + 1) p - levelBlockOfPair s aSeq β₀ M r F k p

/-- The level block of a continuous function is continuous in the coarsest field and the
    trajectory together. -/
theorem continuous_levelBlockOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r : ℕ) [NeZero M] {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (j : ℕ) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      levelBlockOfPair s aSeq β₀ M r F j p) := by
  unfold levelBlockOfPair levelBlock
  exact continuous_trajCondExpect_joint G hs aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r j)
    (Φ := fun q ↦ F (trajTopConfig q.1 q.2))
    (hF.comp (continuous_trajTopConfig_joint G (cube4 M) r))

/-- At the finest level the level block is the function of the finest configuration. -/
theorem levelBlockOfPair_top {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r : ℕ) [NeZero M] (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) :
    levelBlockOfPair s aSeq β₀ M r F r p = F (trajTopConfig p.1 p.2) := by
  unfold levelBlockOfPair levelBlock
  exact LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D.trajCondExpect_of_empty
    G hs aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r r) p.1
    (fun q (hq : r ≤ q.1.1) ↦ absurd q.1.2 (not_lt.mpr hq))
    (fun ω' ↦ F (trajTopConfig p.1 ω')) p.2

/-- At the level zero the level block is the pinned block at the coarsest field. -/
theorem levelBlockOfPair_zero {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r : ℕ) [NeZero M] {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) :
    levelBlockOfPair s aSeq β₀ M r F 0 p = pinnedBlock s aSeq β₀ (cube4 M) r F p.1 := by
  unfold levelBlockOfPair
  exact (pinnedBlock_eq_levelBlock_zero hs aSeq β₀ (cube4 M) r hF p.1 p.2).symm

/-- The pinned block of a continuous function is continuous in the coarsest field. -/
theorem continuous_pinnedBlock_coarsest {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r : ℕ) [NeZero M] {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hF : Continuous F) :
    Continuous (fun V : Link4D (cube4 M) → G ↦ pinnedBlock s aSeq β₀ (cube4 M) r F V) := by
  have h := (continuous_levelBlockOfPair hs aSeq β₀ M r hF 0).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦
      (fun _ : TrajLink4D (cube4 M) r ↦ (1 : G))))
  have e : (fun V : Link4D (cube4 M) → G ↦ pinnedBlock s aSeq β₀ (cube4 M) r F V) =
      (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
        levelBlockOfPair s aSeq β₀ M r F 0 p) ∘
      fun V ↦ (V, fun _ ↦ (1 : G)) := by
    funext V
    exact (levelBlockOfPair_zero hs aSeq β₀ M r hF (V, fun _ ↦ 1)).symm
  rw [e]
  exact h

/-- The level differences of a continuous function are continuous. -/
theorem continuous_levelDiffOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r : ℕ) [NeZero M] {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (k : ℕ) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      levelDiffOfPair s aSeq β₀ M r F k p) := by
  unfold levelDiffOfPair
  exact (continuous_levelBlockOfPair hs aSeq β₀ M r hF (k + 1)).sub
    (continuous_levelBlockOfPair hs aSeq β₀ M r hF k)

/-! ## Section 2. The term of a function of the coarsest field -/

/-- The pyramid's mean of a function of the coarsest field is the function. -/
theorem pyrMeanOfPair_of_coarsest {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M)) (g : (Link4D (cube4 M) → G) → ℝ)
    (tr : ScaleTower4D G (cube4 M) r) :
    pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr =
      g (towerToTrajHomeomorph G (cube4 M) r tr).1 := by
  unfold pyrMeanOfPair
  exact trajCondExpect_const G hs aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
    (towerToTrajHomeomorph G (cube4 M) r tr).1 (towerToTrajHomeomorph G (cube4 M) r tr).2
    (g (towerToTrajHomeomorph G (cube4 M) r tr).1)

/-- **THE TERM OF A FUNCTION OF THE COARSEST FIELD.** For a continuous function `g` of the
    coarsest field whose values at any two fields differ by at most `K₀`, a continuous cutoff
    with values at most `1` and every real `t`: the ladder's mean of the cutoff times
    `exp (t (pyramid mean of g - ladder's mean of g))` is at most `exp (|t| K₀)`. -/
theorem iterTowerExpect4D_cutoff_mul_exp_coarsest_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {g : (Link4D (cube4 M) → G) → ℝ} (hg : Continuous g)
    {χ : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ U, χ U ≤ 1) {K₀ : ℝ}
    (hosc : ∀ V V' : Link4D (cube4 M) → G, g V - g V' ≤ K₀) (t : ℝ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (towerTopConfig r tr) *
          Real.exp (t * (pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
            towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)))) ≤
      Real.exp (|t| * K₀) := by
  have hgc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      g (towerToTrajHomeomorph G (cube4 M) r tr).1) :=
    hg.comp (continuous_fst.comp (towerToTrajHomeomorph G (cube4 M) r).continuous)
  have hm : ∀ V : Link4D (cube4 M) → G,
      |g V - towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| ≤ K₀ := by
    intro V
    have hup := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hgc
      (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦ g V + K₀)
      (fun tr ↦ by
        have h1 := hosc (towerToTrajHomeomorph G (cube4 M) r tr).1 V
        linarith)
    have hlo := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r
      (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦ g V - K₀) hgc
      (fun tr ↦ by
        have h1 := hosc V (towerToTrajHomeomorph G (cube4 M) r tr).1
        linarith)
    rw [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r] at hup hlo
    unfold towerMeanOfPair
    rw [abs_le]
    constructor <;> linarith
  have hpm : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr) :=
    continuous_pyrMeanOfPair hs aSeq β₀ M r R z (hg.comp continuous_fst)
  have hint : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ χ (towerTopConfig r tr) *
      Real.exp (t * (pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
        towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)))) :=
    (hχ.comp (continuous_towerTopConfig r)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hpm.sub continuous_const)))
  have hle := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hint
    (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦
      Real.exp (|t| * K₀))
    (fun tr ↦ by
      rw [pyrMeanOfPair_of_coarsest hs aSeq β₀ M r R z g tr]
      have h3 := hm (towerToTrajHomeomorph G (cube4 M) r tr).1
      have h4 : t * (g (towerToTrajHomeomorph G (cube4 M) r tr).1 -
          towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)) ≤ |t| * K₀ :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h3 (abs_nonneg t))
      have h5 := Real.exp_le_exp.mpr h4
      have h6 := mul_le_mul_of_nonneg_right (hχ1 (towerTopConfig r tr))
        (Real.exp_pos (t * (g (towerToTrajHomeomorph G (cube4 M) r tr).1 -
          towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)))).le
      rw [one_mul] at h6
      exact h6.trans h5)
  rwa [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r] at hle

/-! ## Section 3. The two ladder bounds -/

/-- The product of shares all equal to one is one. -/
theorem shareProd_one (k n : ℕ) : shareProd (fun _ ↦ (1 : ℝ)) k n = 1 := by
  unfold shareProd
  exact Finset.prod_const_one

/-- A first bound followed by the bounds of a sequence. -/
def consBound (E : ℝ) (Mb : ℕ → ℝ) : ℕ → ℝ
  | 0 => E
  | k + 1 => Mb (k + 1)

/-- **THE TWO LADDER BOUNDS FROM THE OSCILLATION OF THE PINNED BLOCK AND THE LEVEL
    DIFFERENCES.** For a ladder of `r` rungs, a pyramid, a continuous function `ψ` and a
    continuous cutoff `χ` with values in `[0, 1]` of the configurations of a lattice `N₂` equal
    to the finest lattice of the ladder: if the pinned block of `ψ` has values at any two
    coarsest fields that differ by at most `K₀`, and for every `k < r` the two ladder means of
    the cutoff times
    `exp (± (a / θ (k + 1)) (pyramid mean of the level difference k - its ladder's mean))` are
    at most `Mb (k + 1)`, with positive `θ 0, …, θ r` of sum one, then the two means of the
    cutoff times `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most
    `θ 0 exp ((|a| / θ 0) K₀) + Σ_{k < r} θ (k + 1) Mb (k + 1)`. -/
theorem two_ladder_bounds_of_pinnedBlock_osc_and_level_differences {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ χ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {K₀ : ℝ}
    (hosc : ∀ V V' : Link4D (cube4 M) → G,
      pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) V -
        pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) V' ≤ K₀)
    (a : ℝ)
    (hpos : ∀ k < r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a / θ (k + 1) *
            (pyrMeanOfPair s aSeq β₀ M r R z
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k) tr -
              towerMeanOfPair s aSeq β₀ M r
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k)))) ≤ Mb (k + 1))
    (hneg : ∀ k < r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a / θ (k + 1) *
            (pyrMeanOfPair s aSeq β₀ M r R z
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k) tr -
              towerMeanOfPair s aSeq β₀ M r
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k)))) ≤ Mb (k + 1)) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        θ 0 * Real.exp (|a| / θ 0 * K₀) + ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) ∧
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        θ 0 * Real.exp (|a| / θ 0 * K₀) + ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) := by
  have hc := continuous_castCfg (G := G) h
  have hF : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ ψ (castCfg h U)) :=
    hψ.comp hc
  have hχ' : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ χ (castCfg h U)) :=
    hχ.comp hc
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
  have habs : |a / θ 0| = |a| / θ 0 := by rw [abs_div, abs_of_pos hθ0]
  have habs' : |-a / θ 0| = |a| / θ 0 := by rw [abs_div, abs_neg, abs_of_pos hθ0]
  have key := two_ladder_bounds_of_level_functions hs aSeq β₀ M r R z h hψ hχ hχ0 r
    (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)))
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) θ
    (consBound (Real.exp (|a| / θ 0 * K₀)) Mb)
    (fun k _ ↦ continuous_levelBlockOfPair hs aSeq β₀ M r hF k)
    (fun p ↦ levelBlockOfPair_top hs aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) p)
    hθ hsum a
    (fun i hi ↦ by
      rcases i with _ | k
      · rw [e0]
        have h0 := iterTowerExpect4D_cutoff_mul_exp_coarsest_le hs aSeq β₀ M r R z
          (continuous_pinnedBlock_coarsest hs aSeq β₀ M r hF) hχ'
          (fun U ↦ hχ1 _) hosc (a / θ 0)
        rw [habs] at h0
        exact h0
      · rw [ek k]
        exact hpos k (Nat.lt_of_succ_lt_succ hi))
    (fun i hi ↦ by
      rcases i with _ | k
      · rw [e0]
        have h0 := iterTowerExpect4D_cutoff_mul_exp_coarsest_le hs aSeq β₀ M r R z
          (continuous_pinnedBlock_coarsest hs aSeq β₀ M r hF) hχ'
          (fun U ↦ hχ1 _) hosc (-a / θ 0)
        rw [habs'] at h0
        exact h0
      · rw [ek k]
        exact hneg k (Nat.lt_of_succ_lt_succ hi))
  have hS : ∑ i ∈ Finset.range (r + 1), θ i * consBound (Real.exp (|a| / θ 0 * K₀)) Mb i =
      θ 0 * Real.exp (|a| / θ 0 * K₀) + ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) := by
    rw [Finset.sum_range_succ']
    change (∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1)) + θ 0 * Real.exp (|a| / θ 0 * K₀) = _
    ring
  rw [hS] at key
  exact key

end

end Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
