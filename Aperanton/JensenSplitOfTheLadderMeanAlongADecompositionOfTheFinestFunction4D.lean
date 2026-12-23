/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
/-!
# The split of the ladder's exponential moment along a decomposition of the finest function

Namespace `Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`iterTowerExpect4D` (root 845) with `iterTowerExpect4D_mono`, `iterTowerExpect4D_add_const_mul`,
`iterTowerExpect4D_topConfig_eq_ymExpect4D` (root 890) and `iterTowerExpect4D_const`
(root 1156); `trajCondExpect`, `trajCondExpect_const`, `trajCondExpect_tower`,
`pyrCondExpect_eq_trajCondExpect` (root 893); `trajCondExpect_add` (root 1034);
`continuous_trajCondExpect_joint`, `iterTowerExpect4D_mul_trajCondExpect_eq` (root 899);
`pyrCondExpect`, `pyrLinkPred` (root 566); `towerToTrajHomeomorph_bot_top_and_boltzmann_eq`
(root 852); `ymExpect4D_castCfg`, `continuous_castCfg` (root 892); `shareProd` (root 2198).

## What it proves

1. `iterTowerExpect4D_sum_range`, `iterTowerExpect4D_const_add_sum_range`,
   `trajCondExpect_const_add_sum_range`: the ladder's mean and the conditional mean over a set
   of the ladder's links of a constant plus a finite sum of continuous functions.
2. `iterTowerExpect4D_weight_mul_exp_sum_le`: THE SPLIT OF THE EXPONENTIAL OF A SUM. For a
   continuous weight `W ≥ 0` of the ladder, continuous `x 0, …, x (N - 1)` and positive `θ i`
   of sum one, the ladder's mean of `W exp (Σ x i)` is at most `Σ θ i` times the ladder's mean
   of `W exp (x i / θ i)`.
3. `pyrMeanOfPair` (the pyramid's conditional mean of a function of the coarsest field and
   the trajectory, read at a point of the ladder), `towerMeanOfPair` (its ladder's mean);
   `continuous_pyrMeanOfPair`; `pyrMeanOfPair_slice` (the pyramid's mean of the conditional
   mean over a set of the pyramid's links is the pyramid's mean);
   `iterTowerExpect4D_pyrMeanOfPair` (the ladder's mean of the pyramid's mean is the ladder's
   mean).
4. `ladder_bound_of_decomposition`: THE LADDER BOUND ALONG A DECOMPOSITION. If a continuous
   function `F` of the finest configuration is a constant plus the sum of continuous functions
   `Z 0, …, Z (N - 1)` of the coarsest field and the trajectory, then for a continuous cutoff
   `χ ≥ 0`, positive `θ i` of sum one and every real `a` the ladder's mean of `χ` times
   `exp (a (pyramid mean of F - Wilson's mean of F))` is at most the sum over `i` of `θ i`
   times the ladder's mean of `χ` times
   `exp ((a / θ i) (pyramid mean of Z i - ladder's mean of Z i))`.
   `two_ladder_bounds_of_decomposition`: the same at a function `ψ` and a cutoff `χ` of the
   configurations of a lattice `N₂` equal to the finest lattice of the ladder, read through
   `castCfg`, at the two signs of the parameter, with bounds `Mb i` of the means of the terms:
   both means are at most `Σ θ i Mb i`.
5. `telescope_shareProd` (a sequence `u` is `shareProd lam 0 n` times `u 0` plus the sum of
   `shareProd lam (k + 1) n` times `u (k + 1) - lam k u k`); `levelTerm`,
   `top_eq_const_add_sum_levelTerm`, `continuous_levelTerm`;
   `two_ladder_bounds_of_level_functions`: THE TWO LADDER BOUNDS FROM LEVEL FUNCTIONS. For
   continuous functions `O 0, …, O n` of the coarsest field and the trajectory with `O n` the
   function `ψ` of the finest configuration, constants `c k` and shares `lam k`, the terms are
   `shareProd lam 0 n` times `O 0` and `shareProd lam (k + 1) n` times
   `O (k + 1) - c k - lam k O k`.

## The field it works towards

`hpyr_large` of `coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements` (root 966)
and of `bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid` (root 965), the
conclusion of `largeRadius_pyramid_bounds_of_rungMomentSignProducts` (root 1180): the two
means, at one ladder, of the cutoff `bottleneckSpanBump4D` times
`exp (± a (pyrCondExpect of the cell field - fieldMean))`, `a = R ^ 4 / (c_R C_ann₀)`.
`two_ladder_bounds_of_level_functions` at `ψ = plaqCubeCellField s 0`, `χ` that cutoff,
`N₂ = cube4 N` gives them with the bound `Σ θ i Mb i`. The hypotheses are means under the
ladder against the cutoff: no bound at every coarsest field and every trajectory is asked.
Wilson's weight enters through `iterTowerExpect4D` at every continuous `s` and every coupling.

## The constant at the values its hypotheses force

The bound `Σ θ i Mb i` is a mean of the `Mb i`. The term `k + 1` is asked at the parameter
`a / θ (k + 1)` for `shareProd lam (k + 1) n` times `O (k + 1) - c k - lam k O k`: with
`n = r + 1` rungs, shares of the order `1 / 16` and `a ≤ 16 ^ (r + 1) (R' + 2) ^ 4 / (c_R C_ann₀)`
the pyramid's mean of `O (k + 1) - c k - lam k O k` enters with a factor of the order
`16 ^ (k + 1) (R' + 2) ^ 4 / (c_R C_ann₀ θ (k + 1))`; the `θ i` sum to one over `r + 2` terms.
No number of the lattice enters.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid; every number of terms.
-/

set_option autoImplicit false

namespace Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The ladder's mean and the conditional mean of a finite sum -/

/-- The ladder's mean of a finite weighted sum of continuous functions. -/
theorem iterTowerExpect4D_sum_range {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (θ : ℕ → ℝ) (F : ℕ → ScaleTower4D G Nc r → ℝ) :
    ∀ N : ℕ, (∀ i < N, Continuous (F i)) →
      iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ ∑ i ∈ Finset.range N, θ i * F i tr) =
        ∑ i ∈ Finset.range N, θ i * iterTowerExpect4D G s aSeq β₀ Nc r (F i)
  | 0, _ => by
    have h0 : (fun tr : ScaleTower4D G Nc r ↦ ∑ i ∈ Finset.range 0, θ i * F i tr) =
        fun _ ↦ (0 : ℝ) := by
      funext tr
      rw [Finset.range_zero, Finset.sum_empty]
    rw [h0, Finset.range_zero, Finset.sum_empty]
    exact iterTowerExpect4D_const G hs aSeq β₀ Nc r 0
  | N + 1, hF => by
    have ih := iterTowerExpect4D_sum_range hs aSeq β₀ Nc r θ F N
      (fun i hi ↦ hF i (Nat.lt_succ_of_lt hi))
    have hc : Continuous (fun tr : ScaleTower4D G Nc r ↦
        ∑ i ∈ Finset.range N, θ i * F i tr) :=
      continuous_finsetSum _ (fun i hi ↦ continuous_const.mul
        (hF i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    have h := iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r hc
      (hF N (Nat.lt_succ_self N)) (θ N)
    have hfun : (fun tr : ScaleTower4D G Nc r ↦
        ∑ i ∈ Finset.range (N + 1), θ i * F i tr) =
        fun tr ↦ (∑ i ∈ Finset.range N, θ i * F i tr) + θ N * F N tr := by
      funext tr
      exact Finset.sum_range_succ _ N
    rw [hfun, h, ih, Finset.sum_range_succ]

/-- The ladder's mean of a constant plus a finite sum of continuous functions. -/
theorem iterTowerExpect4D_const_add_sum_range {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (K : ℝ)
    (F : ℕ → ScaleTower4D G Nc r → ℝ) (N : ℕ) (hF : ∀ i < N, Continuous (F i)) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ K + ∑ i ∈ Finset.range N, F i tr) =
      K + ∑ i ∈ Finset.range N, iterTowerExpect4D G s aSeq β₀ Nc r (F i) := by
  have hc : Continuous (fun tr : ScaleTower4D G Nc r ↦ ∑ i ∈ Finset.range N, F i tr) :=
    continuous_finsetSum _ (fun i hi ↦ hF i (Finset.mem_range.mp hi))
  have h := iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r
    (continuous_const : Continuous fun _ : ScaleTower4D G Nc r ↦ K) hc 1
  have hs1 := iterTowerExpect4D_sum_range hs aSeq β₀ Nc r (fun _ ↦ (1 : ℝ)) F N hF
  simp only [one_mul] at h hs1
  rw [h, iterTowerExpect4D_const G hs aSeq β₀ Nc r K, hs1]

/-- The conditional mean over a set of the ladder's links of a constant plus a finite sum of
    continuous functions. -/
theorem trajCondExpect_const_add_sum_range {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G) (K : ℝ)
    (Ψ : ℕ → (TrajLink4D Nc r → G) → ℝ) :
    ∀ N : ℕ, (∀ i < N, Continuous (Ψ i)) → ∀ ω : TrajLink4D Nc r → G,
      trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ K + ∑ i ∈ Finset.range N, Ψ i ω') V ω =
        K + ∑ i ∈ Finset.range N, trajCondExpect G s aSeq β₀ Nc r P (Ψ i) V ω
  | 0, _, ω => by
    have h0 : (fun ω' : TrajLink4D Nc r → G ↦ K + ∑ i ∈ Finset.range 0, Ψ i ω') =
        fun _ ↦ K := by
      funext ω'
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [h0, Finset.range_zero, Finset.sum_empty, add_zero]
    exact trajCondExpect_const G hs aSeq β₀ Nc r P V ω K
  | N + 1, hΨ, ω => by
    have ih := trajCondExpect_const_add_sum_range hs aSeq β₀ Nc r P V K Ψ N
      (fun i hi ↦ hΨ i (Nat.lt_succ_of_lt hi)) ω
    have hc : Continuous (fun ω' : TrajLink4D Nc r → G ↦
        K + ∑ i ∈ Finset.range N, Ψ i ω') :=
      continuous_const.add (continuous_finsetSum _ (fun i hi ↦
        hΨ i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    have hadd := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
      G hs aSeq β₀ Nc r P V hc (hΨ N (Nat.lt_succ_self N)) ω
    have hfun : (fun ω' : TrajLink4D Nc r → G ↦
        K + ∑ i ∈ Finset.range (N + 1), Ψ i ω') =
        fun ω' ↦ (K + ∑ i ∈ Finset.range N, Ψ i ω') + Ψ N ω' := by
      funext ω'
      rw [Finset.sum_range_succ, add_assoc]
    rw [hfun, hadd, ih, Finset.sum_range_succ, add_assoc]

/-! ## Section 2. The split of the exponential of a sum under the ladder's mean -/

/-- **THE SPLIT OF THE EXPONENTIAL OF A SUM.** For a continuous weight `W ≥ 0` of the ladder,
    continuous functions `x 0, …, x (N - 1)` and positive numbers `θ i` of sum one: the
    ladder's mean of `W exp (Σ x i)` is at most the sum over `i` of `θ i` times the ladder's
    mean of `W exp (x i / θ i)`. -/
theorem iterTowerExpect4D_weight_mul_exp_sum_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {W : ScaleTower4D G Nc r → ℝ} (hW : Continuous W) (hW0 : ∀ tr, 0 ≤ W tr)
    (N : ℕ) (θ : ℕ → ℝ) (x : ℕ → ScaleTower4D G Nc r → ℝ)
    (hx : ∀ i < N, Continuous (x i)) (hθ : ∀ i < N, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range N, θ i = 1) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ W tr * Real.exp (∑ i ∈ Finset.range N, x i tr)) ≤
      ∑ i ∈ Finset.range N, θ i *
        iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ W tr * Real.exp (x i tr / θ i)) := by
  have hpt : ∀ tr : ScaleTower4D G Nc r,
      W tr * Real.exp (∑ i ∈ Finset.range N, x i tr) ≤
        ∑ i ∈ Finset.range N, θ i * (W tr * Real.exp (x i tr / θ i)) := by
    intro tr
    have hconv := convexOn_exp.map_sum_le (t := Finset.range N) (w := θ)
      (p := fun i ↦ x i tr / θ i)
      (fun i hi ↦ (hθ i (Finset.mem_range.mp hi)).le) hsum (fun i _ ↦ Set.mem_univ _)
    have he : ∑ i ∈ Finset.range N, θ i • (x i tr / θ i) = ∑ i ∈ Finset.range N, x i tr := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : θ i ≠ 0 := (hθ i (Finset.mem_range.mp hi)).ne'
      rw [smul_eq_mul]
      field_simp
    rw [he] at hconv
    have h2 := mul_le_mul_of_nonneg_left hconv (hW0 tr)
    rw [Finset.mul_sum] at h2
    refine h2.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul]
    ring
  have hL : Continuous (fun tr : ScaleTower4D G Nc r ↦
      W tr * Real.exp (∑ i ∈ Finset.range N, x i tr)) :=
    hW.mul (Real.continuous_exp.comp
      (continuous_finsetSum _ (fun i hi ↦ hx i (Finset.mem_range.mp hi))))
  have hFi : ∀ i < N, Continuous (fun tr : ScaleTower4D G Nc r ↦
      W tr * Real.exp (x i tr / θ i)) :=
    fun i hi ↦ hW.mul (Real.continuous_exp.comp ((hx i hi).div_const _))
  have hR : Continuous (fun tr : ScaleTower4D G Nc r ↦
      ∑ i ∈ Finset.range N, θ i * (W tr * Real.exp (x i tr / θ i))) :=
    continuous_finsetSum _ (fun i hi ↦ continuous_const.mul
      (hFi i (Finset.mem_range.mp hi)))
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ Nc r hL hR hpt
  rw [iterTowerExpect4D_sum_range hs aSeq β₀ Nc r θ
    (fun i tr ↦ W tr * Real.exp (x i tr / θ i)) N hFi] at hmono
  exact hmono

/-! ## Section 3. The pyramid's mean and the ladder's mean of a function of the pair -/

/-- The pyramid's conditional mean of a function of the coarsest field and the trajectory,
    read at a point of the ladder. -/
def pyrMeanOfPair (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (tr : ScaleTower4D G (cube4 M) r) : ℝ :=
  trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
    (fun ω' ↦ Φ ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
    (towerToTrajHomeomorph G (cube4 M) r tr).1 (towerToTrajHomeomorph G (cube4 M) r tr).2

/-- The ladder's mean of a function of the coarsest field and the trajectory. -/
def towerMeanOfPair (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ) : ℝ :=
  iterTowerExpect4D G s aSeq β₀ (cube4 M) r
    (fun tr ↦ Φ (towerToTrajHomeomorph G (cube4 M) r tr))

/-- The pyramid's mean of a continuous function of the pair is continuous along the ladder. -/
theorem continuous_pyrMeanOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrMeanOfPair s aSeq β₀ M r R z Φ tr) := by
  unfold pyrMeanOfPair
  exact (continuous_trajCondExpect_joint G hs aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
    hΦ).comp (towerToTrajHomeomorph G (cube4 M) r).continuous

/-- **The pyramid's mean of the conditional mean over a set of its links.** For a set `S` of
    links of the pyramid, the pyramid's mean of the conditional mean over `S` of a continuous
    function of the pair is the pyramid's mean of the function. -/
theorem pyrMeanOfPair_slice {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (S : TrajLink4D (cube4 M) r → Prop) [DecidablePred S]
    (hsub : ∀ q : TrajLink4D (cube4 M) r, S q → pyrLinkPred M r R z q)
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ} (hΦ : Continuous Φ)
    (tr : ScaleTower4D G (cube4 M) r) :
    pyrMeanOfPair s aSeq β₀ M r R z
        (fun p ↦ trajCondExpect G s aSeq β₀ (cube4 M) r S (fun ω' ↦ Φ (p.1, ω')) p.1 p.2) tr =
      pyrMeanOfPair s aSeq β₀ M r R z Φ tr := by
  unfold pyrMeanOfPair
  exact trajCondExpect_tower G hs aSeq β₀ (cube4 M) r S (pyrLinkPred M r R z) hsub
    (towerToTrajHomeomorph G (cube4 M) r tr).1
    (hΦ.comp (continuous_const.prodMk continuous_id))
    (towerToTrajHomeomorph G (cube4 M) r tr).2

/-- The ladder's mean of the pyramid's mean of a continuous function of the pair is the
    ladder's mean of the function. -/
theorem iterTowerExpect4D_pyrMeanOfPair {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ} (hΦ : Continuous Φ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ pyrMeanOfPair s aSeq β₀ M r R z Φ tr) =
      towerMeanOfPair s aSeq β₀ M r Φ := by
  have h := iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ (cube4 M) r
    (pyrLinkPred M r R z) (G_ext := fun _ ↦ (1 : ℝ)) (Φ := Φ) continuous_const hΦ
    (fun _ _ _ ↦ rfl)
  simp only [one_mul] at h
  unfold pyrMeanOfPair towerMeanOfPair
  exact h.symm

/-! ## Section 4. The ladder bound along a decomposition of the finest function -/

/-- **THE LADDER BOUND ALONG A DECOMPOSITION.** For a ladder, a pyramid, a continuous
    function `F` of the finest configuration and a continuous cutoff `χ ≥ 0`: if `F` of the
    finest configuration is a constant plus the sum of continuous functions `Z 0, …, Z (N - 1)`
    of the coarsest field and the trajectory, then for positive numbers `θ i` of sum one and
    every real `a` the ladder's mean of `χ` times
    `exp (a (pyramid mean of F - Wilson's mean of F))` is at most the sum over `i` of `θ i`
    times the ladder's mean of `χ` times
    `exp ((a / θ i) (pyramid mean of Z i - ladder's mean of Z i))`. -/
theorem ladder_bound_of_decomposition {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F χ : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (N : ℕ) (θ : ℕ → ℝ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      F (trajTopConfig p.1 p.2) = K + ∑ i ∈ Finset.range N, Z i p)
    (a : ℝ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (towerTopConfig r tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F))) ≤
      ∑ i ∈ Finset.range N, θ i *
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ χ (towerTopConfig r tr) *
            Real.exp (a / θ i * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
              towerMeanOfPair s aSeq β₀ M r (Z i)))) := by
  have hid := towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r
  have hpyr : ∀ tr : ScaleTower4D G (cube4 M) r,
      pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2 =
        K + ∑ i ∈ Finset.range N, pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr := by
    intro tr
    rw [pyrCondExpect_eq_trajCondExpect, ← (hid tr).1]
    have hfun : (fun ω' : TrajLink4D (cube4 M) r → G ↦
        F (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1 ω')) =
        fun ω' ↦ K + ∑ i ∈ Finset.range N,
          Z i ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω') := by
      funext ω'
      exact hdec ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω')
    rw [hfun]
    exact trajCondExpect_const_add_sum_range hs aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
      (towerToTrajHomeomorph G (cube4 M) r tr).1 K
      (fun i ω' ↦ Z i ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω')) N
      (fun i hi ↦ (hZ i hi).comp (continuous_const.prodMk continuous_id))
      (towerToTrajHomeomorph G (cube4 M) r tr).2
  have hym : ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F =
      K + ∑ i ∈ Finset.range N, towerMeanOfPair s aSeq β₀ M r (Z i) := by
    rw [← iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) r hF]
    have hfun : (fun tr : ScaleTower4D G (cube4 M) r ↦ F (towerTopConfig r tr)) =
        fun tr ↦ K + ∑ i ∈ Finset.range N,
          Z i (towerToTrajHomeomorph G (cube4 M) r tr) := by
      funext tr
      rw [← (hid tr).2.1]
      exact hdec (towerToTrajHomeomorph G (cube4 M) r tr)
    rw [hfun]
    exact iterTowerExpect4D_const_add_sum_range hs aSeq β₀ (cube4 M) r K
      (fun i tr ↦ Z i (towerToTrajHomeomorph G (cube4 M) r tr)) N
      (fun i hi ↦ (hZ i hi).comp (towerToTrajHomeomorph G (cube4 M) r).continuous)
  have hW : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ χ (towerTopConfig r tr)) :=
    hχ.comp (continuous_towerTopConfig r)
  have hx : ∀ i < N, Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
        towerMeanOfPair s aSeq β₀ M r (Z i))) :=
    fun i hi ↦ continuous_const.mul
      ((continuous_pyrMeanOfPair hs aSeq β₀ M r R z (hZ i hi)).sub continuous_const)
  have key := iterTowerExpect4D_weight_mul_exp_sum_le hs aSeq β₀ (cube4 M) r hW
    (fun tr ↦ hχ0 (towerTopConfig r tr)) N θ
    (fun i tr ↦ a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
      towerMeanOfPair s aSeq β₀ M r (Z i))) hx hθ hsum
  have hL : (fun tr : ScaleTower4D G (cube4 M) r ↦ χ (towerTopConfig r tr) *
      Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2 -
          ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F))) =
      fun tr ↦ χ (towerTopConfig r tr) * Real.exp (∑ i ∈ Finset.range N,
        a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i))) := by
    funext tr
    have he : a * (K + ∑ i ∈ Finset.range N, pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          (K + ∑ i ∈ Finset.range N, towerMeanOfPair s aSeq β₀ M r (Z i))) =
        ∑ i ∈ Finset.range N, a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [hpyr tr, hym, he]
  rw [hL]
  refine key.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  congr 1
  funext tr
  congr 1
  congr 1
  exact mul_div_right_comm _ _ _

/-- **THE TWO LADDER BOUNDS ALONG A DECOMPOSITION, IN THE FORM OF THE MOMENT CLAUSE.** The
    statement of `ladder_bound_of_decomposition` at a function `ψ` and a cutoff `χ` of the
    configurations of a lattice `N₂` equal to the finest lattice of the ladder, read through
    the transport of the configurations, at the two signs of the parameter: if for every `i`
    the two ladder means of `χ` times
    `exp (± (a / θ i) (pyramid mean of Z i - ladder's mean of Z i))` are at most `Mb i`, the
    two means of the cutoff times `exp (± a (pyramid mean of ψ - Wilson's mean of ψ on N₂))`
    are at most `Σ θ i Mb i`. -/
theorem two_ladder_bounds_of_decomposition {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ χ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (N : ℕ) (θ Mb : ℕ → ℝ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      ψ (castCfg h (trajTopConfig p.1 p.2)) = K + ∑ i ∈ Finset.range N, Z i p)
    (a : ℝ)
    (hpos : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a / θ i * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
            towerMeanOfPair s aSeq β₀ M r (Z i)))) ≤ Mb i)
    (hneg : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a / θ i * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
            towerMeanOfPair s aSeq β₀ M r (Z i)))) ≤ Mb i) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        ∑ i ∈ Finset.range N, θ i * Mb i ∧
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        ∑ i ∈ Finset.range N, θ i * Mb i := by
  have hc := continuous_castCfg (G := G) h
  have key := ladder_bound_of_decomposition hs aSeq β₀ M r R z
    (F := fun U ↦ ψ (castCfg h U)) (χ := fun U ↦ χ (castCfg h U)) (hψ.comp hc) (hχ.comp hc)
    (fun U ↦ hχ0 _) N θ K Z hZ hθ hsum hdec
  have e := ymExpect4D_castCfg G s β₀ h ψ
  refine ⟨?_, ?_⟩
  · have k1 := key a
    rw [e] at k1
    exact k1.trans (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (hpos i (Finset.mem_range.mp hi)) (hθ i (Finset.mem_range.mp hi)).le)
  · have k2 := key (-a)
    rw [e] at k2
    exact k2.trans (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (hneg i (Finset.mem_range.mp hi)) (hθ i (Finset.mem_range.mp hi)).le)

/-! ## Section 5. The decomposition of the top of a sequence of level functions -/

/-- **The telescope of a sequence along its shares.** -/
theorem telescope_shareProd (lam u : ℕ → ℝ) :
    ∀ n : ℕ, u n = shareProd lam 0 n * u 0 +
      ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (u (k + 1) - lam k * u k)
  | 0 => by
    rw [shareProd_self, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
  | n + 1 => by
    have ih := telescope_shareProd lam u n
    have hsum : ∑ k ∈ Finset.range n, shareProd lam (k + 1) (n + 1) *
          (u (k + 1) - lam k * u k) =
        lam n * ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
          (u (k + 1) - lam k * u k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [shareProd_succ_top lam (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
      ring
    have e : lam n * u n = lam n * (shareProd lam 0 n * u 0 +
        ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (u (k + 1) - lam k * u k)) := by
      rw [← ih]
    rw [Finset.sum_range_succ, shareProd_self, one_mul,
      shareProd_succ_top lam (Nat.zero_le n), hsum]
    linarith [e]

/-- The terms of the decomposition of the top of a sequence of level functions `O 0, …, O n`
    with constants `c k` and shares `lam k`: the term `0` is the product of the shares times
    `O 0`; the term `k + 1` is the product of the shares above `k` times
    `O (k + 1) - c k - lam k O k`. -/
def levelTerm {α : Type*} (O : ℕ → α → ℝ) (c lam : ℕ → ℝ) (n : ℕ) : ℕ → α → ℝ
  | 0, p => shareProd lam 0 n * O 0 p
  | k + 1, p => shareProd lam (k + 1) n * (O (k + 1) p - c k - lam k * O k p)

/-- **The top level function is a constant plus the sum of the level terms.** -/
theorem top_eq_const_add_sum_levelTerm {α : Type*} (O : ℕ → α → ℝ) (c lam : ℕ → ℝ) (n : ℕ)
    (p : α) :
    O n p = (∑ k ∈ Finset.range n, shareProd lam (k + 1) n * c k) +
      ∑ i ∈ Finset.range (n + 1), levelTerm O c lam n i p := by
  have ht := telescope_shareProd lam (fun k ↦ O k p) n
  have hs : ∑ i ∈ Finset.range (n + 1), levelTerm O c lam n i p =
      (∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (O (k + 1) p - c k - lam k * O k p)) +
        shareProd lam 0 n * O 0 p := Finset.sum_range_succ' _ n
  have hd : ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (O (k + 1) p - lam k * O k p) =
      (∑ k ∈ Finset.range n, shareProd lam (k + 1) n * c k) +
        ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
          (O (k + 1) p - c k - lam k * O k p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hs]
  linarith [ht, hd]

/-- The level terms of continuous level functions are continuous. -/
theorem continuous_levelTerm {α : Type*} [TopologicalSpace α] (O : ℕ → α → ℝ)
    (c lam : ℕ → ℝ) (n : ℕ) (hO : ∀ k ≤ n, Continuous (O k)) :
    ∀ i < n + 1, Continuous (levelTerm O c lam n i)
  | 0, _ => by
    have h : levelTerm O c lam n 0 = fun p ↦ shareProd lam 0 n * O 0 p := by
      funext p
      rfl
    rw [h]
    exact continuous_const.mul (hO 0 (Nat.zero_le n))
  | k + 1, hk => by
    have h : levelTerm O c lam n (k + 1) =
        fun p ↦ shareProd lam (k + 1) n * (O (k + 1) p - c k - lam k * O k p) := by
      funext p
      rfl
    rw [h]
    have hk' : k + 1 ≤ n := Nat.lt_succ_iff.mp hk
    exact continuous_const.mul (((hO (k + 1) hk').sub continuous_const).sub
      (continuous_const.mul (hO k (Nat.le_of_succ_le hk'))))

/-- **THE TWO LADDER BOUNDS FROM LEVEL FUNCTIONS.** For continuous functions `O 0, …, O n` of
    the coarsest field and the trajectory with `O n` the function `ψ` of the finest
    configuration, constants `c k` and shares `lam k`: if for every `i ≤ n` the two ladder
    means of the cutoff times
    `exp (± (a / θ i) (pyramid mean of the level term i - its ladder's mean))` are at most
    `Mb i`, the two means of the cutoff times
    `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most `Σ θ i Mb i`. -/
theorem two_ladder_bounds_of_level_functions {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ χ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (n : ℕ)
    (O : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (c lam θ Mb : ℕ → ℝ)
    (hO : ∀ k ≤ n, Continuous (O k))
    (htop : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      O n p = ψ (castCfg h (trajTopConfig p.1 p.2)))
    (hθ : ∀ i < n + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (n + 1), θ i = 1)
    (a : ℝ)
    (hpos : ∀ i < n + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a / θ i * (pyrMeanOfPair s aSeq β₀ M r R z (levelTerm O c lam n i) tr -
            towerMeanOfPair s aSeq β₀ M r (levelTerm O c lam n i)))) ≤ Mb i)
    (hneg : ∀ i < n + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a / θ i * (pyrMeanOfPair s aSeq β₀ M r R z (levelTerm O c lam n i) tr -
            towerMeanOfPair s aSeq β₀ M r (levelTerm O c lam n i)))) ≤ Mb i) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        ∑ i ∈ Finset.range (n + 1), θ i * Mb i ∧
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        ∑ i ∈ Finset.range (n + 1), θ i * Mb i :=
  two_ladder_bounds_of_decomposition hs aSeq β₀ M r R z h hψ hχ hχ0 (n + 1) θ Mb
    (∑ k ∈ Finset.range n, shareProd lam (k + 1) n * c k) (levelTerm O c lam n)
    (continuous_levelTerm O c lam n hO) hθ hsum
    (fun p ↦ (htop p).symm.trans (top_eq_const_add_sum_levelTerm O c lam n p)) a hpos hneg

end

end Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
