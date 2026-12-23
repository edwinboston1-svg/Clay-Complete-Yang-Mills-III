/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
import Aperanton.WalshRungTermsAndThePyramidMeanAtEveryExterior4D
/-!
# The telescope of the pyramid's mean down the levels, and the two ladder bounds

Namespace
`Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`trajCondExpect`, `trajCondExpect_tower`, `trajCondExpect_const`,
`pyrCondExpect_eq_trajCondExpect` (root 893); `trajCondExpect_add`, `trajCondExpect_const_mul`
(root 1034); `pyrCondExpect`, `pyrLinkPred` (root 566); `iterTowerExpect4D` (root 845);
`iterTowerExpect4D_mul_trajCondExpect_eq` (root 899);
`iterTowerExpect4D_topConfig_eq_ymExpect4D`, `iterTowerExpect4D_mono`,
`continuous_pyrCondExpect_joint`, `continuous_trajTopConfig_joint` (root 890);
`iterTowerExpect4D_const` (root 1156); `towerToTrajHomeomorph_bot_top_and_boltzmann_eq`
(root 852); `ymExpect4D_castCfg`, `continuous_castCfg` (root 892).

## What it proves

1. `shareProd lam k n`, the product of the shares `lam k, …, lam (n - 1)`; `shareProd_self`,
   `shareProd_succ_top`. `trajCondExpect_telescope`: THE TELESCOPE DOWN THE LEVELS. For sets
   `S k` of the ladder's links inside a set `P₀`, continuous functions `O 0, …, O n` and
   `J 0, …, J (n - 1)` of the trajectory: if for every `k < n` the conditional mean over `S k`
   of `O (k + 1)` is `c k + lam k O k + J k`, then the conditional mean over `P₀` of `O n` is
   `shareProd lam 0 n` times the conditional mean over `P₀` of `O 0`, plus the sum over
   `k < n` of `shareProd lam (k + 1) n` times `c k` plus the conditional mean over `P₀` of
   `J k`.
2. `abs_trajCondExpect_sub_le_of_telescope`: if the conditional mean over `P₀` of `O 0` is
   within `B₀` of `o₀` and that of `J k` within `b k` of `j k`, the conditional mean over `P₀`
   of `O n` is within `|Λ 0| B₀ + Σ |Λ (k + 1)| b k` of one constant, `Λ k = shareProd lam k n`.
3. `iterTowerExpect4D_pyrCondExpect_eq_ymExpect4D`: the ladder's mean of the pyramid's
   conditional mean of a continuous function of the finest configuration is Wilson's mean.
   `iterTowerExpect4D_cutoff_mul_exp_pyrCondExpect_le`: if the pyramid's mean of `F` is within
   `T` of one constant at every coarsest field and every trajectory, then for a continuous
   cutoff `χ ≤ 1` and every real `a` the ladder's mean of `χ` times
   `exp (a (pyramid mean - Wilson's mean of F))` is at most `exp (|a| (2 T))`.
4. `ladder_bound_of_rung_identities`: THE LADDER BOUND FROM THE RUNG IDENTITIES, the three
   statements above joined for a pyramid and sets `S k` of its links.
   `two_ladder_bounds_of_rung_identities`: the same at a function `ψ` and a cutoff `χ` of the
   configurations of a lattice `N₂` equal to the finest lattice of the ladder, read through
   `castCfg`, at the two signs of the parameter.

## The field it works towards

`hpyr_large` of `coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements` (root 966)
and of `bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid` (root 965), the
conclusion of `largeRadius_pyramid_bounds_of_rungMomentSignProducts` (root 1180): the two
means, at one ladder, of the cutoff `bottleneckSpanBump4D` times
`exp (± a (pyrCondExpect of the cell field - fieldMean))`, `a = R ^ 4 / (c_R C_ann₀)`.
`two_ladder_bounds_of_rung_identities` at `ψ = plaqCubeCellField s 0`, `χ` that cutoff,
`N₂ = cube4 N` gives them with the bound `exp (|a| (2 T))`: `fieldMean` is `ymExpect4D` of the
cell field at the site zero by definition. Wilson's weight enters through `iterTowerExpect4D`
at every continuous `s` and every coupling.

## The constant at the values its hypotheses force

`T = |Λ 0| B₀ + Σ |Λ (k + 1)| b k`. With `n = r + 1` rungs, shares `lam k` of the order `1 / 16`
(`|Λ k|` of the order `16 ^ -(r + 1 - k)`), `B₀ ≤ 1` for the cell field and
`a ≤ 16 ^ (r + 1) (R' + 2) ^ 4 / (c_R C_ann₀)`: `|a| |Λ 0| B₀` is of the order
`(R' + 2) ^ 4 / (c_R C_ann₀)`, and `|a| |Λ (k + 1)| b k` of the order
`16 ^ (k + 1) b k (R' + 2) ^ 4 / (c_R C_ann₀)`: the exponent is bounded where the `b k` fall
like `16 ^ -(k + 1)` times a summable sequence. No number of the lattice enters.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid; in statement 4 every family of sets of the pyramid's
links and every number of rungs.
-/

set_option autoImplicit false

namespace Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The telescope of a conditional mean over a set of the ladder's links -/

/-- The product of the shares of the levels `k, …, n - 1`. -/
def shareProd (lam : ℕ → ℝ) (k n : ℕ) : ℝ := ∏ i ∈ Finset.Ico k n, lam i

theorem shareProd_self (lam : ℕ → ℝ) (n : ℕ) : shareProd lam n n = 1 := by
  unfold shareProd
  rw [Finset.Ico_self, Finset.prod_empty]

theorem shareProd_succ_top (lam : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    shareProd lam k (n + 1) = shareProd lam k n * lam n := by
  unfold shareProd
  exact Finset.prod_Ico_succ_top h lam

/-- **THE TELESCOPE DOWN THE LEVELS.** For sets `S k` of the ladder's links inside a set `P₀`,
    functions `O 0, …, O n` and `J 0, …, J (n - 1)` of the trajectory and numbers `c k`,
    `lam k`: if the conditional mean over `S k` of `O (k + 1)` is `c k + lam k O k + J k` for
    every `k < n`, then the conditional mean over `P₀` of `O n` is the product of the shares
    times the conditional mean over `P₀` of `O 0`, plus the sum over `k` of the product of
    the shares above `k` times `c k` plus the conditional mean over `P₀` of `J k`. -/
theorem trajCondExpect_telescope {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P₀ : TrajLink4D Nc r → Prop) [DecidablePred P₀]
    (S : ℕ → TrajLink4D Nc r → Prop) [∀ k, DecidablePred (S k)]
    (hsub : ∀ (k : ℕ) (q : TrajLink4D Nc r), S k q → P₀ q)
    (V : Link4D Nc → G) (O J : ℕ → (TrajLink4D Nc r → G) → ℝ) (c lam : ℕ → ℝ) :
    ∀ n : ℕ, (∀ k ≤ n, Continuous (O k)) → (∀ k < n, Continuous (J k)) →
      (∀ k < n, ∀ ω : TrajLink4D Nc r → G,
        trajCondExpect G s aSeq β₀ Nc r (S k) (O (k + 1)) V ω =
          c k + lam k * O k ω + J k ω) →
      ∀ ω : TrajLink4D Nc r → G,
        trajCondExpect G s aSeq β₀ Nc r P₀ (O n) V ω =
          shareProd lam 0 n * trajCondExpect G s aSeq β₀ Nc r P₀ (O 0) V ω +
            ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
              (c k + trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω)
  | 0, _, _, _, ω => by
    rw [shareProd_self, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
  | n + 1, hO, hJ, hrung, ω => by
    have ih := trajCondExpect_telescope hs aSeq β₀ Nc r P₀ S hsub V O J c lam n
      (fun k hk ↦ hO k (Nat.le_succ_of_le hk)) (fun k hk ↦ hJ k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hrung k (Nat.lt_succ_of_lt hk)) ω
    have hOn : Continuous (O n) := hO n (Nat.le_succ n)
    have hJn : Continuous (J n) := hJ n (Nat.lt_succ_self n)
    have htow := trajCondExpect_tower G hs aSeq β₀ Nc r (S n) P₀ (hsub n) V
      (hO (n + 1) le_rfl) ω
    have hfun : trajCondExpect G s aSeq β₀ Nc r (S n) (O (n + 1)) V =
        fun ω' ↦ c n + lam n * O n ω' + J n ω' := by
      funext ω'
      exact hrung n (Nat.lt_succ_self n) ω'
    have hlin : Continuous fun ω' : TrajLink4D Nc r → G ↦ c n + lam n * O n ω' :=
      continuous_const.add (continuous_const.mul hOn)
    have e1 : trajCondExpect G s aSeq β₀ Nc r P₀
        (fun ω' ↦ c n + lam n * O n ω' + J n ω') V ω =
        c n + lam n * trajCondExpect G s aSeq β₀ Nc r P₀ (O n) V ω +
          trajCondExpect G s aSeq β₀ Nc r P₀ (J n) V ω := by
      have a1 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
        G hs aSeq β₀ Nc r P₀ V hlin hJn ω
      have a2 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_add
        G hs aSeq β₀ Nc r P₀ V (Ψ₁ := fun _ ↦ c n) (Ψ₂ := fun ω' ↦ lam n * O n ω')
        continuous_const (continuous_const.mul hOn) ω
      have a3 := trajCondExpect_const G hs aSeq β₀ Nc r P₀ V ω (c n)
      have a4 := WalshRungTermsAndThePyramidMeanAtEveryExterior4D.trajCondExpect_const_mul
        G s aSeq β₀ Nc r P₀ (O n) V ω (lam n)
      rw [a3, a4] at a2
      exact a1.trans (congrArg (· + trajCondExpect G s aSeq β₀ Nc r P₀ (J n) V ω) a2)
    have htow' : trajCondExpect G s aSeq β₀ Nc r P₀ (O (n + 1)) V ω =
        c n + lam n * trajCondExpect G s aSeq β₀ Nc r P₀ (O n) V ω +
          trajCondExpect G s aSeq β₀ Nc r P₀ (J n) V ω := by
      rw [← htow, hfun]
      exact e1
    have hsum : ∑ k ∈ Finset.range n, shareProd lam (k + 1) (n + 1) *
          (c k + trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω) =
        lam n * ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
          (c k + trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [shareProd_succ_top lam (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
      ring
    rw [htow', ih, Finset.sum_range_succ, shareProd_self, one_mul,
      shareProd_succ_top lam (Nat.zero_le n), hsum]
    ring

/-! ## Section 2. The conditional mean within a bound of a constant -/

/-- **The conditional mean of the top function within the telescoped bound of a constant.**
    Under the rung identities of the telescope: if the conditional mean over `P₀` of `O 0` is
    within `B₀` of `o₀` and that of `J k` within `b k` of `j k`, the conditional mean over
    `P₀` of `O n` is within `|Λ 0| B₀ + Σ |Λ (k + 1)| b k` of
    `Λ 0 o₀ + Σ Λ (k + 1) (c k + j k)`, `Λ k` the product of the shares `lam k, …, lam (n - 1)`. -/
theorem abs_trajCondExpect_sub_le_of_telescope {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P₀ : TrajLink4D Nc r → Prop) [DecidablePred P₀]
    (S : ℕ → TrajLink4D Nc r → Prop) [∀ k, DecidablePred (S k)]
    (hsub : ∀ (k : ℕ) (q : TrajLink4D Nc r), S k q → P₀ q)
    (V : Link4D Nc → G) (O J : ℕ → (TrajLink4D Nc r → G) → ℝ) (c lam j b : ℕ → ℝ)
    (n : ℕ) {o₀ B₀ : ℝ}
    (hO : ∀ k ≤ n, Continuous (O k)) (hJ : ∀ k < n, Continuous (J k))
    (hrung : ∀ k < n, ∀ ω : TrajLink4D Nc r → G,
      trajCondExpect G s aSeq β₀ Nc r (S k) (O (k + 1)) V ω = c k + lam k * O k ω + J k ω)
    (hO0 : ∀ ω : TrajLink4D Nc r → G,
      |trajCondExpect G s aSeq β₀ Nc r P₀ (O 0) V ω - o₀| ≤ B₀)
    (hJb : ∀ k < n, ∀ ω : TrajLink4D Nc r → G,
      |trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω - j k| ≤ b k)
    (ω : TrajLink4D Nc r → G) :
    |trajCondExpect G s aSeq β₀ Nc r P₀ (O n) V ω -
        (shareProd lam 0 n * o₀ +
          ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (c k + j k))| ≤
      |shareProd lam 0 n| * B₀ + ∑ k ∈ Finset.range n, |shareProd lam (k + 1) n| * b k := by
  rw [trajCondExpect_telescope hs aSeq β₀ Nc r P₀ S hsub V O J c lam n hO hJ hrung ω]
  have hs' : ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
        (trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω - j k) =
      ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
          (c k + trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω) -
        ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (c k + j k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have e : shareProd lam 0 n * trajCondExpect G s aSeq β₀ Nc r P₀ (O 0) V ω +
        ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
          (c k + trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω) -
      (shareProd lam 0 n * o₀ +
        ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (c k + j k)) =
      shareProd lam 0 n * (trajCondExpect G s aSeq β₀ Nc r P₀ (O 0) V ω - o₀) +
        ∑ k ∈ Finset.range n, shareProd lam (k + 1) n *
          (trajCondExpect G s aSeq β₀ Nc r P₀ (J k) V ω - j k) := by
    rw [hs']
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hO0 ω) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hJb k (Finset.mem_range.mp hk) ω) (abs_nonneg _)

/-! ## Section 3. The ladder's mean of the pyramid's mean, and the two ladder bounds -/

/-- **The ladder's mean of the pyramid's conditional mean is Wilson's mean.** For a continuous
    function of the finest configuration. -/
theorem iterTowerExpect4D_pyrCondExpect_eq_ymExpect4D {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2) =
      ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F := by
  have hΦ : Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      F (trajTopConfig q.1 q.2)) := hF.comp (continuous_trajTopConfig_joint G (cube4 M) r)
  have h := iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ (cube4 M) r
    (pyrLinkPred M r R z) (G_ext := fun _ ↦ (1 : ℝ))
    (Φ := fun q ↦ F (trajTopConfig q.1 q.2)) continuous_const hΦ (fun _ _ _ ↦ rfl)
  have hid := towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r
  have hL : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
      (fun tr ↦ (fun _ : TrajLink4D (cube4 M) r → G ↦ (1 : ℝ))
          (towerToTrajHomeomorph G (cube4 M) r tr).2 *
        (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
          F (trajTopConfig q.1 q.2)) (towerToTrajHomeomorph G (cube4 M) r tr)) =
      ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F := by
    rw [← iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) r hF]
    congr 1
    funext tr
    change (1 : ℝ) * F (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1
      (towerToTrajHomeomorph G (cube4 M) r tr).2) = F (towerTopConfig r tr)
    rw [one_mul, (hid tr).2.1]
  have hR : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
      (fun tr ↦ (fun _ : TrajLink4D (cube4 M) r → G ↦ (1 : ℝ))
          (towerToTrajHomeomorph G (cube4 M) r tr).2 *
        trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
          (fun ω' ↦ (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
            F (trajTopConfig q.1 q.2)) ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2) := by
    congr 1
    funext tr
    change (1 : ℝ) * trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
        (fun ω' ↦ F (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1 ω'))
        (towerToTrajHomeomorph G (cube4 M) r tr).1
        (towerToTrajHomeomorph G (cube4 M) r tr).2 =
      pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2
    rw [one_mul, pyrCondExpect_eq_trajCondExpect, (hid tr).1]
  exact hR.symm.trans (h.symm.trans hL)

/-- **THE LADDER BOUND FROM A POINTWISE BOUND OF THE PYRAMID'S MEAN.** If the pyramid's
    conditional mean of `F` is within `T` of one constant at every coarsest field and every
    trajectory, then for every continuous cutoff `χ ≤ 1` and every real `a` the ladder's mean
    of `χ` times `exp (a (pyramid mean - Wilson's mean of F))` is at most `exp (|a| (2 T))`. -/
theorem iterTowerExpect4D_cutoff_mul_exp_pyrCondExpect_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F χ : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (hχ : Continuous χ)
    (hχ1 : ∀ U, χ U ≤ 1) {K T : ℝ}
    (hpt : ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      |pyrCondExpect G s aSeq β₀ M r R z F V ω - K| ≤ T) (a : ℝ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (towerTopConfig r tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F))) ≤
      Real.exp (|a| * (2 * T)) := by
  have hid := towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r
  have hpc₀ : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrCondExpect G s aSeq β₀ M r R z F (towerToTrajHomeomorph G (cube4 M) r tr).1
        (towerToTrajHomeomorph G (cube4 M) r tr).2) :=
    (continuous_pyrCondExpect_joint G hs aSeq β₀ M r R z hF).comp
      (towerToTrajHomeomorph G (cube4 M) r).continuous
  have hpe : (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2) =
      fun tr ↦ pyrCondExpect G s aSeq β₀ M r R z F
        (towerToTrajHomeomorph G (cube4 M) r tr).1
        (towerToTrajHomeomorph G (cube4 M) r tr).2 := by
    funext tr
    rw [(hid tr).1]
  have hpc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2) := by
    rw [hpe]
    exact hpc₀
  have hm : |ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F - K| ≤ T := by
    rw [← iterTowerExpect4D_pyrCondExpect_eq_ymExpect4D hs aSeq β₀ M r R z hF]
    have hup := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hpc
      (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦ K + T)
      (fun tr ↦ by
        have h := (abs_le.mp (hpt (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2)).2
        linarith)
    have hlo := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r
      (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦ K - T) hpc
      (fun tr ↦ by
        have h := (abs_le.mp (hpt (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2)).1
        linarith)
    rw [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r] at hup hlo
    rw [abs_le]
    constructor <;> linarith
  have hint : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ χ (towerTopConfig r tr) *
      Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2 -
          ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F))) :=
    (hχ.comp (continuous_towerTopConfig r)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hpc.sub continuous_const)))
  have hle := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hint
    (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦
      Real.exp (|a| * (2 * T)))
    (fun tr ↦ by
      have h1 := abs_le.mp (hpt (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2)
      have h2 := abs_le.mp hm
      have h3 : |pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2 -
            ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F| ≤ 2 * T := by
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2 -
            ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F) ≤ |a| * (2 * T) :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h3 (abs_nonneg a))
      have h5 := Real.exp_le_exp.mpr h4
      have h6 := mul_le_mul_of_nonneg_right (hχ1 (towerTopConfig r tr))
        (Real.exp_pos (a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2 -
            ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F))).le
      rw [one_mul] at h6
      exact h6.trans h5)
  rwa [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r] at hle

/-! ## Section 4. The two ladder bounds from the rung identities -/

/-- **THE LADDER BOUND FROM THE RUNG IDENTITIES.** For a ladder, a pyramid, sets `S k` of its
    links, a continuous function `F` of the finest configuration, functions `O k`, `J k` of
    the coarsest field and the trajectory with `O n = F` of the finest configuration: if the
    conditional mean over `S k` of `O (k + 1)` is `c k + lam k O k + J k` for `k < n`, the
    pyramid's mean of `O 0` is within `B₀` of `o₀` and the pyramid's mean of `J k` within `b k`
    of `j k`, at every coarsest field and every trajectory, then for every continuous cutoff
    `χ ≤ 1` and every real `a` the ladder's mean of `χ` times
    `exp (a (pyramid mean of F - Wilson's mean of F))` is at most
    `exp (|a| (2 (|Λ 0| B₀ + Σ |Λ (k + 1)| b k)))`. -/
theorem ladder_bound_of_rung_identities {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (S : ℕ → TrajLink4D (cube4 M) r → Prop) [∀ k, DecidablePred (S k)]
    (hsub : ∀ (k : ℕ) (q : TrajLink4D (cube4 M) r), S k q → pyrLinkPred M r R z q)
    {F χ : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) (hχ : Continuous χ)
    (hχ1 : ∀ U, χ U ≤ 1) (n : ℕ)
    (O J : ℕ → (Link4D (cube4 M) → G) → (TrajLink4D (cube4 M) r → G) → ℝ)
    (c lam j b : ℕ → ℝ) {o₀ B₀ : ℝ}
    (hO : ∀ k ≤ n, ∀ V : Link4D (cube4 M) → G, Continuous (O k V))
    (hJ : ∀ k < n, ∀ V : Link4D (cube4 M) → G, Continuous (J k V))
    (htop : ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      O n V ω = F (trajTopConfig V ω))
    (hrung : ∀ k < n, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      trajCondExpect G s aSeq β₀ (cube4 M) r (S k) (O (k + 1) V) V ω =
        c k + lam k * O k V ω + J k V ω)
    (hO0 : ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z) (O 0 V) V ω - o₀| ≤ B₀)
    (hJb : ∀ k < n, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z) (J k V) V ω - j k| ≤ b k)
    (a : ℝ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (towerTopConfig r tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F))) ≤
      Real.exp (|a| * (2 * (|shareProd lam 0 n| * B₀ +
        ∑ k ∈ Finset.range n, |shareProd lam (k + 1) n| * b k))) := by
  refine iterTowerExpect4D_cutoff_mul_exp_pyrCondExpect_le hs aSeq β₀ M r R z hF hχ hχ1
    (K := shareProd lam 0 n * o₀ +
      ∑ k ∈ Finset.range n, shareProd lam (k + 1) n * (c k + j k))
    (fun V ω ↦ ?_) a
  rw [pyrCondExpect_eq_trajCondExpect]
  have hfun : (fun ω' : TrajLink4D (cube4 M) r → G ↦ F (trajTopConfig V ω')) = O n V := by
    funext ω'
    exact (htop V ω').symm
  rw [hfun]
  exact abs_trajCondExpect_sub_le_of_telescope hs aSeq β₀ (cube4 M) r (pyrLinkPred M r R z) S
    hsub V (fun k ↦ O k V) (fun k ↦ J k V) c lam j b n (fun k hk ↦ hO k hk V)
    (fun k hk ↦ hJ k hk V) (fun k hk ω' ↦ hrung k hk V ω') (fun ω' ↦ hO0 V ω')
    (fun k hk ω' ↦ hJb k hk V ω') ω

/-- **THE TWO LADDER BOUNDS ON A CUBE, IN THE FORM OF THE MOMENT CLAUSE.** The statement of
    `ladder_bound_of_rung_identities` at a function `ψ` and a cutoff `χ` of the configurations
    of a lattice `N₂` equal to the finest lattice of the ladder, read through the transport
    of the configurations, at the two signs of the parameter: the two means of the cutoff
    times `exp (± a (pyramid mean of ψ - Wilson's mean of ψ on N₂))` are at most
    `exp (|a| (2 (|Λ 0| B₀ + Σ |Λ (k + 1)| b k)))`. -/
theorem two_ladder_bounds_of_rung_identities {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    (S : ℕ → TrajLink4D (cube4 M) r → Prop) [∀ k, DecidablePred (S k)]
    (hsub : ∀ (k : ℕ) (q : TrajLink4D (cube4 M) r), S k q → pyrLinkPred M r R z q)
    {ψ χ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hχ1 : ∀ U, χ U ≤ 1) (n : ℕ)
    (O J : ℕ → (Link4D (cube4 M) → G) → (TrajLink4D (cube4 M) r → G) → ℝ)
    (c lam j b : ℕ → ℝ) {o₀ B₀ : ℝ}
    (hO : ∀ k ≤ n, ∀ V : Link4D (cube4 M) → G, Continuous (O k V))
    (hJ : ∀ k < n, ∀ V : Link4D (cube4 M) → G, Continuous (J k V))
    (htop : ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      O n V ω = ψ (castCfg h (trajTopConfig V ω)))
    (hrung : ∀ k < n, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      trajCondExpect G s aSeq β₀ (cube4 M) r (S k) (O (k + 1) V) V ω =
        c k + lam k * O k V ω + J k V ω)
    (hO0 : ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z) (O 0 V) V ω - o₀| ≤ B₀)
    (hJb : ∀ k < n, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G),
      |trajCondExpect G s aSeq β₀ (cube4 M) r (pyrLinkPred M r R z) (J k V) V ω - j k| ≤ b k)
    (a : ℝ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        Real.exp (|a| * (2 * (|shareProd lam 0 n| * B₀ +
          ∑ k ∈ Finset.range n, |shareProd lam (k + 1) n| * b k))) ∧
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        Real.exp (|a| * (2 * (|shareProd lam 0 n| * B₀ +
          ∑ k ∈ Finset.range n, |shareProd lam (k + 1) n| * b k))) := by
  have hc := continuous_castCfg (G := G) h
  have key := ladder_bound_of_rung_identities hs aSeq β₀ M r R z S hsub
    (F := fun U ↦ ψ (castCfg h U)) (χ := fun U ↦ χ (castCfg h U)) (hψ.comp hc) (hχ.comp hc)
    (fun U ↦ hχ1 _) n O J c lam j b hO hJ htop hrung hO0 hJb
  have e := ymExpect4D_castCfg G s β₀ h ψ
  refine ⟨?_, ?_⟩
  · have k1 := key a
    rw [e] at k1
    exact k1
  · have k2 := key (-a)
    rw [e, abs_neg] at k2
    exact k2

end

end Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
