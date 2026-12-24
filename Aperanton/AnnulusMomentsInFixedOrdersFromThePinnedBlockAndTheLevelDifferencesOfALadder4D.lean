/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D

/-!
# The moments of the annulus mean, in fixed orders, from the pinned block and the level
differences of a ladder

Namespace
`Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`iterTowerExpect4D`, `pyrCondExpect`, `towerTopConfig`, `towerBotConfig` (the ladder and its
pyramid); the law of the pyramid under the ladder
(`iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect`) and the rules of the ladder's
mean of root 890 (`iterTowerExpect4D_mono`, `iterTowerExpect4D_add_const_mul`,
`iterTowerExpect4D_topConfig_eq_ymExpect4D`); the transport of the box of root 892 (`castCfg`,
`castSite`, `ymExpect4D_castCfg`); the moments of the annulus mean from those of the ball's
conditional mean (`ymExpect4D_abs_pow_annulusCondCentred_le`, root 647); `pyrMeanOfPair`,
`towerMeanOfPair`, `levelTerm`, `iterTowerExpect4D_sum_range` (root 2206); `levelBlockOfPair`,
`levelDiffOfPair`, `consBound` (root 2213); `pinnedBlock_sub_le_of_rung_contractions` (root
2215); Wilson's weight through `ymExpect4D` and `annulusCondCentred`.

## What it proves

1. `pow_tangent_nonneg`, `abs_pow_tangent`: the tangent line of the power `|x| ^ (n + 2)`:
   `|x| ^ (n + 2) + (n + 2) (x |x| ^ n) (y - x) ≤ |y| ^ (n + 2)` for all real `x`, `y`.
2. `ymExpect4D_abs_pow_exteriorMean_le_iterTowerExpect4D_pyrCondExpect`: THE MOMENTS OF AN
   EXTERIOR MEAN UNDER WILSON'S WEIGHT ARE AT MOST THOSE OF THE PYRAMID'S MEAN UNDER THE LADDER.
   For a function `b` of the finest configuration that reads only the links outside a set
   `P_top` holding the top of the pyramid and has the law of the conditional mean of `ψ`
   against every such function: `E |b - c| ^ (n + 2)` is at most the ladder's mean of
   `|pyrCondExpect ψ - c| ^ (n + 2)`, for every real `c` and every `n`.
3. `ymExpect4D_abs_pow_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect`: the same for the
   conditional mean over a ball of the cube, with `2 ^ (r + 1) (R' + 1) ≤ ρ + 1`.
   `ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect`: THE ANNULUS MEAN:
   `E |annulusCondCentred R ψ 0| ^ (n + 2)` is at most the ladder's mean of
   `|pyrCondExpect (ψ 0) - Wilson's mean of ψ 0| ^ (n + 2)` when
   `2 ^ (r + 1) (R' + 1) ≤ R + 1`.
4. `ladder_moment_of_decomposition`: THE SPLIT IN A FIXED ORDER. If a continuous function `F` of
   the finest configuration is a constant plus the sum of continuous functions
   `Z 0, …, Z (N - 1)` of the coarsest field and the trajectory, then for positive `θ i` of sum
   one and every `q` the ladder's mean of `|pyramid mean of F - Wilson's mean of F| ^ q` is at
   most the sum over `i` of `θ i` times the ladder's mean of
   `(|pyramid mean of Z i - ladder's mean of Z i| / θ i) ^ q`.
   `ladder_moment_of_decomposition_cast`, `ladder_moment_of_level_functions`: the same on a
   lattice equal to the finest one, and along level functions with shares.
5. `iterTowerExpect4D_abs_div_pow_coarsest_le`: the term of a function of the coarsest field
   whose values at any two fields differ by at most `K₀` is at most `(K₀ / θ₀) ^ q`.
6. `ladder_moment_of_pinnedBlock_osc_and_level_differences`,
   `ladder_moment_of_rung_contractions_and_level_differences`: THE LADDER BOUND IN A FIXED
   ORDER. From a bound `K₀` of the oscillation of the pinned block (from the contractions
   `Θ j` at the rungs: `K₀ = (Mx - m) ∏ Θ j`) and, for `k < r`, bounds `Mb (k + 1)` of the
   ladder's means of
   `(|pyramid mean of the level difference k - its ladder's mean| / θ (k + 1)) ^ q`:
   the ladder's mean of `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most
   `θ 0 (K₀ / θ 0) ^ q + Σ_{k < r} θ (k + 1) Mb (k + 1)`.
7. `annulus_moment_of_rung_contractions_and_level_differences`: THE ANNULUS MEAN FROM THE
   LADDER, IN A FIXED ORDER: for a ladder of `r + 1` rungs with `2 ^ (r + 1) (R' + 1) ≤ R + 1`,
   `E |annulusCondCentred R ψ 0| ^ (n + 2)` is at most the bound of 6 at `q = n + 2`.

## The row

Roots 2213 and 2215 hold the two ladder bounds of the exponential moments: the split of the
exponential of a sum by weights, a cutoff, and the tie of the ball to the pyramid by the
convexity of the exponential (roots 890, 892). There the weight of the complement of a good
event of the level below the top enters multiplied by the parameter of the rung, of the order
`16 ^ n`, and a bound of that weight at every exterior of the support of the cutoff is asked.
Here the same ladder is read in a fixed order: the split is the convexity of the power, the
tie is the tangent line of the power with the law of the pyramid, and no cutoff enters. In a
fixed order the complement of a good event enters by its weight under the ladder alone, since
the `q`-th power of a number of `[0, 1]` is at most the number. Root 2371 states the second
premise of the end theorem in fixed orders and root 2374 takes it.

## The constants at the values the hypotheses force

With `θ i = 2 ^ -(i + 1)` (and the last weight doubled) the bound of 6 is
`2 ^ (q - 1) K₀ ^ q + Σ 2 ^ ((k + 2) (q - 1)) E |level difference k| ^ q`: a level difference
of the size `ε λ ^ k` with `2 λ < 1` gives a sum free of the number of rungs. With
`K₀ = (Mx - m) ∏ Θ j` and `Θ j = (1 / 16) (1 + ε j)`, `r + 1` rungs and
`2 ^ (r + 1) (R' + 1) ≤ R + 1`: `K₀` is of the order `16 ^ -(r + 1)`, that is `R ^ -4`, and the
first term of 7 is of the order `(C R ^ -4) ^ (n + 2)`, the size of the first term of the
moment clause of root 2371.

## The controls

At `N = 1`, `θ 0 = 1` the split of 4 is an equality of the two sides' integrands. For a
function `g` of the coarsest field with `K₀ = 0` (a constant) the term of 5 is zero. At
`y = x` the tangent line of 1 is an equality. For `b = ψ` and `P_top` empty the statement 2 is
Jensen's inequality for the pyramid's mean.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorem in the form of root 2374 (`complete_of_cold_schedule_and_annulus_orders`): the
moments
`E |annulusCondCentred| ^ k ≤ (c_R C_ann) ^ k k! R ^ (-4 k) + C_span exp (-(κ R))` at each fixed
order. After this module the clause stands on the contractions at the rungs (`hrung` of root
2215) and on the moments, in a fixed order and with no cutoff, of the level differences.

## The names it supplies

`pow_tangent_nonneg`; `abs_pow_tangent`;
`ymExpect4D_abs_pow_exteriorMean_le_iterTowerExpect4D_pyrCondExpect`;
`ymExpect4D_abs_pow_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect`;
`ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect`;
`ladder_moment_of_decomposition`; `ladder_moment_of_decomposition_cast`;
`ladder_moment_of_level_functions`; `iterTowerExpect4D_abs_div_pow_coarsest_le`;
`ladder_moment_of_pinnedBlock_osc_and_level_differences`;
`ladder_moment_of_rung_contractions_and_level_differences`;
`annulus_moment_of_rung_contractions_and_level_differences`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid; the orders `n + 2` in the statements 2, 3 and 7, every
order `q` in the statements 4 to 6.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D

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
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D
open Aperanton.NestedBallConditionalTowerLaw4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The tangent line of a power -/

/-- The tangent line of a power at a point of the half line: for `a, b ≥ 0`,
    `a ^ (n + 2) + (n + 2) a ^ (n + 1) (b - a) ≤ b ^ (n + 2)`. -/
theorem pow_tangent_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n + 2) + ((n : ℝ) + 2) * a ^ (n + 1) * (b - a) ≤ b ^ (n + 2) := by
  induction n with
  | zero =>
    change a ^ 2 + (((0 : ℕ) : ℝ) + 2) * a ^ 1 * (b - a) ≤ b ^ 2
    rw [Nat.cast_zero]
    nlinarith [sq_nonneg (b - a)]
  | succ n ih =>
    have hb' := mul_le_mul_of_nonneg_left ih hb
    have e1 : b * b ^ (n + 2) = b ^ (n + 1 + 2) := by ring
    have e2 : b * (a ^ (n + 2) + ((n : ℝ) + 2) * a ^ (n + 1) * (b - a)) =
        a ^ (n + 1 + 2) + ((n : ℝ) + 1 + 2) * a ^ (n + 1 + 1) * (b - a) +
          ((n : ℝ) + 2) * a ^ (n + 1) * (b - a) ^ 2 := by ring
    have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    have h3 : 0 ≤ ((n : ℝ) + 2) * a ^ (n + 1) * (b - a) ^ 2 :=
      mul_nonneg (mul_nonneg hn2 (pow_nonneg ha _)) (sq_nonneg _)
    push_cast
    linarith only [hb', e1, e2, h3]

/-- **The tangent line of the power `|x| ^ (n + 2)`.** For all real `x`, `y`:
    `|x| ^ (n + 2) + (n + 2) (x |x| ^ n) (y - x) ≤ |y| ^ (n + 2)`. -/
theorem abs_pow_tangent (x y : ℝ) (n : ℕ) :
    |x| ^ (n + 2) + ((n : ℝ) + 2) * (x * |x| ^ n) * (y - x) ≤ |y| ^ (n + 2) := by
  have ht := pow_tangent_nonneg (abs_nonneg x) (abs_nonneg y) n
  have h1 : x * y ≤ |x| * |y| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hp : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
  have h2 := mul_le_mul_of_nonneg_left h1 hp
  have h3 : x * x = |x| * |x| := (abs_mul_abs_self x).symm
  have h4 : |x| ^ n * (x * x) = |x| ^ n * (|x| * |x|) := by rw [h3]
  have hkey : (x * |x| ^ n) * (y - x) ≤ |x| ^ (n + 1) * (|y| - |x|) := by
    have e : (x * |x| ^ n) * (y - x) = |x| ^ n * (x * y) - |x| ^ n * (x * x) := by ring
    have e' : |x| ^ (n + 1) * (|y| - |x|) =
        |x| ^ n * (|x| * |y|) - |x| ^ n * (|x| * |x|) := by ring
    rw [e, e']
    linarith only [h2, h4]
  have hc : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hkey hc
  have e3 : ((n : ℝ) + 2) * (x * |x| ^ n) * (y - x) =
      ((n : ℝ) + 2) * ((x * |x| ^ n) * (y - x)) := by ring
  have e4 : ((n : ℝ) + 2) * |x| ^ (n + 1) * (|y| - |x|) =
      ((n : ℝ) + 2) * (|x| ^ (n + 1) * (|y| - |x|)) := by ring
  rw [e3]
  rw [e4] at ht
  linarith only [ht, hm]

/-! ## Section 2. The moments of an exterior mean and of the pyramid's mean -/

/-- **THE MOMENTS OF AN EXTERIOR MEAN UNDER WILSON'S WEIGHT ARE AT MOST THOSE OF THE PYRAMID'S
    MEAN UNDER THE LADDER.** Let `P_top` be a set of links of the finest box that holds the top
    of the pyramid, `b` a continuous function of the finest configuration that reads only the
    links outside `P_top`, and let `b` have the law of the conditional mean of `ψ`: for every
    continuous `G_ext` that reads only the links outside `P_top`, Wilson's means of `G_ext ψ`
    and of `G_ext b` are equal. Then for every real `c` and every `n` Wilson's mean of
    `|b - c| ^ (n + 2)` is at most the ladder's mean of `|pyrCondExpect ψ - c| ^ (n + 2)`. -/
theorem ymExpect4D_abs_pow_exteriorMean_le_iterTowerExpect4D_pyrCondExpect
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    (P_top : Link4D (scaleBox4D (r + 1) (cube4 M)) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M z (coarseProjSite (r + 1) e.1) ≤ R' → P_top e)
    {ψ b : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * b U))
    (c : ℝ) (n : ℕ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ |b U - c| ^ (n + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c| ^ (n + 2)) := by
  -- the exterior weight: the slope of the power at the exterior mean
  obtain ⟨Gx, hGx⟩ : ∃ Gx : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ,
      Gx = fun U ↦ ((n : ℝ) + 2) * ((b U - c) * |b U - c| ^ n) := ⟨_, rfl⟩
  have hGx_apply : ∀ U, Gx U = ((n : ℝ) + 2) * ((b U - c) * |b U - c| ^ n) :=
    fun U ↦ by rw [hGx]
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦ b U - c) :=
    hb.sub continuous_const
  have hGxc : Continuous Gx := by
    rw [hGx]
    exact continuous_const.mul (hbc.mul (hbc.abs.pow n))
  have hGx_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → Gx U₁ = Gx U₂ := by
    intro U₁ U₂ hag
    rw [hGx_apply U₁, hGx_apply U₂, hb_ext U₁ U₂ hag]
  -- continuity on the ladder
  have htopc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      towerTopConfig (r + 1) tr) := continuous_towerTopConfig (r + 1)
  have hpc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    (continuous_pyrCondExpect_joint G hs aSeq β₀ M (r + 1) R' z hψ).comp
      ((continuous_towerBotConfig (r + 1)).prodMk
        (continuous_snd.comp (towerToTrajHomeomorph G (cube4 M) (r + 1)).continuous))
  -- the finest configuration of the trajectory
  have htop : ∀ tr : ScaleTower4D G (cube4 M) (r + 1),
      trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 = towerTopConfig (r + 1) tr :=
    fun tr ↦
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) (r + 1) tr).2.1
  have hGextc : Continuous (fun ω : TrajLink4D (cube4 M) (r + 1) → G ↦
      Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω)) :=
    hGxc.comp (continuous_trajTopConfig G (fun _ : Link4D (cube4 M) ↦ (1 : G)))
  have hGext_ext : ∀ ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G,
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ pyrLinkPred M (r + 1) R' z q → ω₁ q = ω₂ q) →
      Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω₁) =
        Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω₂) := by
    intro ω₁ ω₂ hag
    refine hGx_ext _ _ fun e he ↦ ?_
    exact hag ⟨⟨r, Nat.lt_succ_self r⟩, e⟩ fun hq ↦ he (hgeo e hq)
  -- the ladder's law of the pyramid, for the exterior weight
  have hT2 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (1 : ℝ) *
          Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
          ψ (towerTopConfig (r + 1) tr)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (1 : ℝ) *
          Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
          pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect G hs aSeq β₀).2 z
      (H_coarse := fun _ ↦ (1 : ℝ))
      (G_ext := fun ω ↦ Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω))
      (F := ψ) continuous_const hGextc hψ hGext_ext
  have hL : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦ (1 : ℝ) *
        Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
        ψ (towerTopConfig (r + 1) tr)) =
      fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr) := by
    funext tr
    rw [htop tr, one_mul]
  have hR : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦ (1 : ℝ) *
        Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
        pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) =
      fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
        pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 := by
    funext tr
    rw [htop tr, one_mul]
  rw [hL, hR] at hT2
  -- the pieces
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ,
      H₁ = fun U ↦ |b U - c| ^ (n + 2) - Gx U * b U := ⟨_, rfl⟩
  have hH₁_apply : ∀ U, H₁ U = |b U - c| ^ (n + 2) - Gx U * b U := fun U ↦ by rw [hH₁]
  have hH₁c : Continuous H₁ := by
    rw [hH₁]
    exact (hbc.abs.pow (n + 2)).sub (hGxc.mul hb)
  have hGψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      Gx U * ψ U) := hGxc.mul hψ
  have hGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      Gx U * b U) := hGxc.mul hb
  have hA : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      H₁ (towerTopConfig (r + 1) tr)) := hH₁c.comp htopc
  have hBc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) *
        pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    (hGxc.comp htopc).mul hpc
  have hF₁c : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      H₁ (towerTopConfig (r + 1) tr) +
        1 * (Gx (towerTopConfig (r + 1) tr) *
          pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2)) :=
    hA.add (continuous_const.mul hBc)
  have hF₂c : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      |pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c| ^ (n + 2)) :=
    ((hpc.sub continuous_const).abs).pow (n + 2)
  -- the tangent line of the power, at every point of the ladder
  have hpw : ∀ tr : ScaleTower4D G (cube4 M) (r + 1),
      H₁ (towerTopConfig (r + 1) tr) +
          1 * (Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) ≤
        |pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c| ^ (n + 2) := by
    intro tr
    obtain ⟨pt, hpt⟩ : ∃ pt : ℝ, pt = pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
        (towerBotConfig (r + 1) tr) (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 :=
      ⟨_, rfl⟩
    obtain ⟨bt, hbt⟩ : ∃ bt : ℝ, bt = b (towerTopConfig (r + 1) tr) := ⟨_, rfl⟩
    rw [← hpt, hH₁_apply (towerTopConfig (r + 1) tr),
      hGx_apply (towerTopConfig (r + 1) tr), ← hbt]
    have h1 := abs_pow_tangent (bt - c) (pt - c) n
    have e : |bt - c| ^ (n + 2) - ((n : ℝ) + 2) * ((bt - c) * |bt - c| ^ n) * bt +
          1 * (((n : ℝ) + 2) * ((bt - c) * |bt - c| ^ n) * pt) =
        |bt - c| ^ (n + 2) +
          ((n : ℝ) + 2) * ((bt - c) * |bt - c| ^ n) * ((pt - c) - (bt - c)) := by ring
    rw [e]
    exact h1
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) (r + 1) hF₁c hF₂c hpw
  -- the left side is Wilson's mean of the power of the exterior mean
  have hsplit : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ H₁ (towerTopConfig (r + 1) tr) +
          1 * (Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ H₁ (towerTopConfig (r + 1) tr)) +
        1 * iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    iterTowerExpect4D_add_const_mul G hs aSeq β₀ (cube4 M) (r + 1) hA hBc 1
  have e1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ H₁ (towerTopConfig (r + 1) tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) H₁ :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) (r + 1) hH₁c
  have e2 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * ψ U) :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) (r + 1) hGψc
  have e3 : ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * ψ U) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * b U) :=
    hlaw Gx hGxc hGx_ext
  have hB_eq : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * b U) :=
    hT2.symm.trans (e2.trans e3)
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ H₁ U + Gx U * b U) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) H₁ +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * b U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) (cube4 M))
      hH₁c hGbc
  have hfun : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        H₁ U + Gx U * b U) = fun U ↦ |b U - c| ^ (n + 2) := by
    funext U
    rw [hH₁_apply U]
    ring
  have hE : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ H₁ (towerTopConfig (r + 1) tr) +
          1 * (Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ |b U - c| ^ (n + 2)) := by
    rw [hsplit, e1, hB_eq, one_mul, ← hadd, hfun]
  exact (le_of_eq hE.symm).trans hmono

/-- **The moments of the conditional mean over a ball and of the pyramid's mean.** Let
    `h : scaleBox4D (r + 1) (cube4 M) = cube4 M'`, `z_f` a site of the finest box and
    `2 ^ (r + 1) (R' + 1) ≤ ρ + 1`. For a continuous `ψ'` on the cube, every real `c` and
    every `n`: Wilson's mean of `|ballCondExpect ρ ψ' - c| ^ (n + 2)` is at most the ladder's
    mean of `|pyrCondExpect ψ' - c| ^ (n + 2)`, the pyramid being the one of the coarse radius
    `R'` around `coarseProjSite (r + 1) z_f`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' ρ : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M)))
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ ρ + 1)
    {ψ' : (Link4D (cube4 M') → G) → ℝ} (hψ' : Continuous ψ') (c : ℝ) (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c| ^ (n + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M (r + 1) R'
            (coarseProjSite (r + 1) z_f) (fun U ↦ ψ' (castCfg h U))
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c| ^ (n + 2)) := by
  have hcast : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have hψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ψ' (castCfg h U)) := hψ'.comp hcast
  have hbc' : Continuous (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ') :=
    (continuous_ballCondExpect G hs β₀ M' ρ (castSite h z_f) hψ').2
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := hbc'.comp hcast
  -- the pyramid's finest links lie in the ball
  have hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e.1) ≤ R' →
      ballLinkPred M' ρ (castSite h z_f) (castLink h e) := by
    intro e he
    change torusInfDist M' (castSite h z_f) (castLink h e).1 ≤ ρ
    rw [castLink_fst]
    have h1 : torusInfDist M' (castSite h z_f) (castSite h e.1) = siteInfDist z_f e.1 :=
      siteInfDist_castSite h z_f e.1
    rw [h1]
    have h2 := siteInfDist_add_one_le_two_pow_mul_coarseProjSite (r + 1) z_f e.1
    have h3 : siteInfDist (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e.1) ≤ R' := he
    have h4 := Nat.mul_le_mul_left (2 ^ (r + 1)) (Nat.add_le_add_right h3 1)
    exact Nat.le_of_add_le_add_right (h2.trans (h4.trans hρ))
  -- the law of the ball's conditional mean, transported
  have hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ ballLinkPred M' ρ (castSite h z_f) (castLink h e) → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U * ψ' (castCfg h U)) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U *
            ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := by
    intro G_ext hGc hGext
    have hGx'c : Continuous (fun U' : Link4D (cube4 M') → G ↦
        G_ext (castCfg h.symm U')) := hGc.comp (continuous_castCfg h.symm)
    have hGx'_ext : ∀ U₁' U₂' : Link4D (cube4 M') → G,
        (∀ e' : Link4D (cube4 M'), ¬ ballLinkPred M' ρ (castSite h z_f) e' →
          U₁' e' = U₂' e') →
        G_ext (castCfg h.symm U₁') = G_ext (castCfg h.symm U₂') := fun U₁' U₂' hag ↦
      hGext _ _ (castCfg_symm_agree_of_agree h hag)
    have hlib := ymExpect4D_mul_ballCondExpect_eq G hs β₀ (r := ρ) (castSite h z_f)
      hGx'c hψ' hGx'_ext
    have t1 := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ G_ext (castCfg h.symm U') * ψ' U')
    have t2 := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ G_ext (castCfg h.symm U') *
        ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U')
    have e1 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
          G_ext U * ψ' (castCfg h U)) =
        fun U ↦ G_ext (castCfg h.symm (castCfg h U)) * ψ' (castCfg h U) := by
      funext U
      rw [castCfg_symm_castCfg]
    have e2 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
          G_ext U * ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) =
        fun U ↦ G_ext (castCfg h.symm (castCfg h U)) *
          ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U) := by
      funext U
      rw [castCfg_symm_castCfg]
    rw [e1, e2]
    exact t1.trans (hlib.trans t2.symm)
  have hstep := ymExpect4D_abs_pow_exteriorMean_le_iterTowerExpect4D_pyrCondExpect hs
    aSeq β₀ (R' := R') (coarseProjSite (r + 1) z_f)
    (fun e ↦ ballLinkPred M' ρ (castSite h z_f) (castLink h e)) hgeo hψc hbc
    (fun U₁ U₂ hag ↦ ballCondExpect_congr_exterior G s β₀ (castSite h z_f) ψ'
      (castCfg_agree_of_agree h hag))
    hlaw c n
  have hleft := ymExpect4D_castCfg G s β₀ h
    (fun U' ↦ |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U' - c| ^ (n + 2))
  exact (le_of_eq hleft.symm).trans hstep

/-- **THE MOMENTS OF THE ANNULUS MEAN AND OF THE PYRAMID'S MEAN.** Let
    `h : scaleBox4D (r + 1) (cube4 M) = cube4 M'`, `R ≥ 1` and `2 ^ (r + 1) (R' + 1) ≤ R + 1`.
    For a site field `ψ` with a continuous value at the origin and every `n`: Wilson's mean of
    `|annulusCondCentred R ψ 0| ^ (n + 2)` is at most the ladder's mean of
    `|pyrCondExpect (ψ 0) - Wilson's mean of ψ 0| ^ (n + 2)`, the pyramid being the one of the
    coarse radius `R'` around the origin of the coarsest box. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0)) (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ 0 U| ^ (n + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              ymExpect4D G s β₀ (cube4 M') (ψ 0)| ^ (n + 2)) := by
  have h1 : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ 0 U| ^ (n + 2)) ≤
      ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' R 0 (ψ 0) U -
          ymExpect4D G s β₀ (cube4 M') (ψ 0)| ^ (n + 2)) :=
    ymExpect4D_abs_pow_annulusCondCentred_le G hs β₀ hR (ψ := ψ) 0 hψ (n + 2)
  have hz : castSite h (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) = 0 := castSite_zero h
  have h2 := ymExpect4D_abs_pow_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect hs aSeq β₀
    h (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) hρ hψ
    (ymExpect4D G s β₀ (cube4 M') (ψ 0)) n
  rw [hz, coarseProjSite_zero] at h2
  exact h1.trans h2

/-! ## Section 3. The split of the ladder's mean in a fixed order -/

/-- **THE SPLIT IN A FIXED ORDER ALONG A DECOMPOSITION.** For a ladder, a pyramid and a
    continuous function `F` of the finest configuration: if `F` of the finest configuration is
    a constant plus the sum of continuous functions `Z 0, …, Z (N - 1)` of the coarsest field
    and the trajectory, then for positive numbers `θ i` of sum one and every `q` the ladder's
    mean of `|pyramid mean of F - Wilson's mean of F| ^ q` is at most the sum over `i` of `θ i`
    times the ladder's mean of `(|pyramid mean of Z i - ladder's mean of Z i| / θ i) ^ q`. -/
theorem ladder_moment_of_decomposition {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F)
    (N : ℕ) (θ : ℕ → ℝ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      F (trajTopConfig p.1 p.2) = K + ∑ i ∈ Finset.range N, Z i p)
    (q : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
            (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F| ^ q) ≤
      ∑ i ∈ Finset.range N, θ i *
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
              towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) ^ q) := by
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
  -- the centred terms
  have hXc : ∀ i < N, Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - towerMeanOfPair s aSeq β₀ M r (Z i)) :=
    fun i hi ↦ (continuous_pyrMeanOfPair hs aSeq β₀ M r R z (hZ i hi)).sub continuous_const
  have hdiff : ∀ tr : ScaleTower4D G (cube4 M) r,
      pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2 -
            ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F =
        ∑ i ∈ Finset.range N, (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i)) := by
    intro tr
    rw [hpyr tr, hym, Finset.sum_sub_distrib]
    ring
  -- the bound at every point of the ladder
  have hpw : ∀ tr : ScaleTower4D G (cube4 M) r,
      |∑ i ∈ Finset.range N, (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i))| ^ q ≤
        ∑ i ∈ Finset.range N, θ i * (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) ^ q := by
    intro tr
    have h1 : |∑ i ∈ Finset.range N, (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i))| ≤
        ∑ i ∈ Finset.range N, |pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i)| := Finset.abs_sum_le_sum_abs _ _
    have e2 : ∑ i ∈ Finset.range N, |pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i)| =
        ∑ i ∈ Finset.range N, θ i * (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : θ i ≠ 0 := (hθ i (Finset.mem_range.mp hi)).ne'
      field_simp
    rw [e2] at h1
    have h3 := Real.pow_arith_mean_le_arith_mean_pow (Finset.range N) θ
      (fun i ↦ |pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
        towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i)
      (fun i hi ↦ (hθ i (Finset.mem_range.mp hi)).le) hsum
      (fun i hi ↦ div_nonneg (abs_nonneg _) (hθ i (Finset.mem_range.mp hi)).le) q
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 q).trans h3
  -- continuity
  have hLc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      |∑ i ∈ Finset.range N, (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
        towerMeanOfPair s aSeq β₀ M r (Z i))| ^ q) :=
    ((continuous_finsetSum _ (fun i hi ↦ hXc i (Finset.mem_range.mp hi))).abs).pow q
  have hFi : ∀ i < N, Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
        towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) ^ q) :=
    fun i hi ↦ (((hXc i hi).abs).div_const (θ i)).pow q
  have hRc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      ∑ i ∈ Finset.range N, θ i * (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
        towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) ^ q) :=
    continuous_finsetSum _ (fun i hi ↦ continuous_const.mul
      (hFi i (Finset.mem_range.mp hi)))
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hLc hRc hpw
  rw [iterTowerExpect4D_sum_range hs aSeq β₀ (cube4 M) r θ
    (fun i tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
      towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) ^ q) N hFi] at hmono
  have hLfun : (fun tr : ScaleTower4D G (cube4 M) r ↦
        |pyrCondExpect G s aSeq β₀ M r R z F (towerBotConfig r tr)
          (towerToTrajHomeomorph G (cube4 M) r tr).2 -
            ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) F| ^ q) =
      fun tr ↦ |∑ i ∈ Finset.range N, (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
        towerMeanOfPair s aSeq β₀ M r (Z i))| ^ q := by
    funext tr
    rw [hdiff tr]
  rw [hLfun]
  exact hmono

/-- **The split in a fixed order on a lattice equal to the finest one.** The statement of
    `ladder_moment_of_decomposition` at a function `ψ` of the configurations of a lattice `N₂`
    equal to the finest lattice of the ladder, read through the transport of the
    configurations, with bounds `Mb i` of the means of the terms: the ladder's mean of
    `|pyramid mean of ψ - Wilson's mean of ψ on N₂| ^ q` is at most `Σ θ i Mb i`. -/
theorem ladder_moment_of_decomposition_cast {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (N : ℕ) (θ Mb : ℕ → ℝ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      ψ (castCfg h (trajTopConfig p.1 p.2)) = K + ∑ i ∈ Finset.range N, Z i p)
    (q : ℕ)
    (hmom : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
            towerMeanOfPair s aSeq β₀ M r (Z i)| / θ i) ^ q) ≤ Mb i) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ| ^ q) ≤
      ∑ i ∈ Finset.range N, θ i * Mb i := by
  have hc := continuous_castCfg (G := G) h
  have key := ladder_moment_of_decomposition hs aSeq β₀ M r R z
    (F := fun U ↦ ψ (castCfg h U)) (hψ.comp hc) N θ K Z hZ hθ hsum hdec q
  have e := ymExpect4D_castCfg G s β₀ h ψ
  rw [e] at key
  exact key.trans (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (hmom i (Finset.mem_range.mp hi)) (hθ i (Finset.mem_range.mp hi)).le)

/-- **The split in a fixed order along level functions.** For continuous functions
    `O 0, …, O n` of the coarsest field and the trajectory with `O n` the function `ψ` of the
    finest configuration, constants `c k` and shares `lam k`: if for every `i ≤ n` the ladder's
    mean of `(|pyramid mean of the level term i - its ladder's mean| / θ i) ^ q` is at most
    `Mb i`, the ladder's mean of `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most
    `Σ θ i Mb i`. -/
theorem ladder_moment_of_level_functions {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (n : ℕ)
    (O : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (c lam θ Mb : ℕ → ℝ)
    (hO : ∀ k ≤ n, Continuous (O k))
    (htop : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      O n p = ψ (castCfg h (trajTopConfig p.1 p.2)))
    (hθ : ∀ i < n + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (n + 1), θ i = 1)
    (q : ℕ)
    (hmom : ∀ i < n + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (levelTerm O c lam n i) tr -
            towerMeanOfPair s aSeq β₀ M r (levelTerm O c lam n i)| / θ i) ^ q) ≤ Mb i) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ| ^ q) ≤
      ∑ i ∈ Finset.range (n + 1), θ i * Mb i :=
  ladder_moment_of_decomposition_cast hs aSeq β₀ M r R z h hψ (n + 1) θ Mb
    (∑ k ∈ Finset.range n, shareProd lam (k + 1) n * c k) (levelTerm O c lam n)
    (continuous_levelTerm O c lam n hO) hθ hsum
    (fun p ↦ (htop p).symm.trans (top_eq_const_add_sum_levelTerm O c lam n p)) q hmom

/-! ## Section 4. The term of a function of the coarsest field -/

/-- **The term of a function of the coarsest field, in a fixed order.** For a continuous
    function `g` of the coarsest field whose values at any two fields differ by at most `K₀`,
    a number `θ₀ > 0` and every `q`: the ladder's mean of
    `(|pyramid mean of g - ladder's mean of g| / θ₀) ^ q` is at most `(K₀ / θ₀) ^ q`. -/
theorem iterTowerExpect4D_abs_div_pow_coarsest_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {g : (Link4D (cube4 M) → G) → ℝ} (hg : Continuous g) {K₀ θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hosc : ∀ V V' : Link4D (cube4 M) → G, g V - g V' ≤ K₀) (q : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
            towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| / θ₀) ^ q) ≤
      (K₀ / θ₀) ^ q := by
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
  have hint : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      (|pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ g p.1) tr -
        towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| / θ₀) ^ q) :=
    ((((hpm.sub continuous_const).abs).div_const θ₀)).pow q
  have hle := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hint
    (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) r ↦ (K₀ / θ₀) ^ q)
    (fun tr ↦ by
      rw [pyrMeanOfPair_of_coarsest hs aSeq β₀ M r R z g tr]
      have h3 := hm (towerToTrajHomeomorph G (cube4 M) r tr).1
      have h4 : |g (towerToTrajHomeomorph G (cube4 M) r tr).1 -
          towerMeanOfPair s aSeq β₀ M r (fun p ↦ g p.1)| / θ₀ ≤ K₀ / θ₀ :=
        div_le_div_of_nonneg_right h3 hθ₀.le
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hθ₀.le) h4 q)
  rwa [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) r] at hle

/-! ## Section 5. The ladder bound in a fixed order -/

/-- **THE LADDER BOUND IN A FIXED ORDER FROM THE OSCILLATION OF THE PINNED BLOCK AND THE LEVEL
    DIFFERENCES.** For a ladder of `r` rungs, a pyramid and a continuous function `ψ` of the
    configurations of a lattice `N₂` equal to the finest lattice of the ladder: if the pinned
    block of `ψ` has values at any two coarsest fields that differ by at most `K₀`, and for
    `k < r` the ladder's mean of
    `(|pyramid mean of the level difference k - its ladder's mean| / θ (k + 1)) ^ q` is at most
    `Mb (k + 1)`, with positive `θ 0, …, θ r` of sum one: the ladder's mean of
    `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most
    `θ 0 (K₀ / θ 0) ^ q + Σ_{k < r} θ (k + 1) Mb (k + 1)`. -/
theorem ladder_moment_of_pinnedBlock_osc_and_level_differences {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ)
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {K₀ : ℝ}
    (hosc : ∀ V V' : Link4D (cube4 M) → G,
      pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) V -
        pinnedBlock s aSeq β₀ (cube4 M) r (fun U ↦ ψ (castCfg h U)) V' ≤ K₀)
    (q : ℕ)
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
      θ 0 * (K₀ / θ 0) ^ q + ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) := by
  have hc := continuous_castCfg (G := G) h
  have hF : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ ψ (castCfg h U)) :=
    hψ.comp hc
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
  have key := ladder_moment_of_level_functions hs aSeq β₀ M r R z h hψ r
    (levelBlockOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)))
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) θ
    (consBound ((K₀ / θ 0) ^ q) Mb)
    (fun k _ ↦ continuous_levelBlockOfPair hs aSeq β₀ M r hF k)
    (fun p ↦ levelBlockOfPair_top hs aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) p)
    hθ hsum q
    (fun i hi ↦ by
      rcases i with _ | k
      · rw [e0]
        exact iterTowerExpect4D_abs_div_pow_coarsest_le hs aSeq β₀ M r R z
          (continuous_pinnedBlock_coarsest hs aSeq β₀ M r hF) hθ0 hosc q
      · rw [ek k]
        exact hmom k (Nat.lt_of_succ_lt_succ hi))
  have hS : ∑ i ∈ Finset.range (r + 1), θ i * consBound ((K₀ / θ 0) ^ q) Mb i =
      θ 0 * (K₀ / θ 0) ^ q + ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) := by
    rw [Finset.sum_range_succ']
    change (∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1)) + θ 0 * (K₀ / θ 0) ^ q = _
    ring
  rw [hS] at key
  exact key

/-- **THE LADDER BOUND IN A FIXED ORDER FROM CONTRACTIONS AT THE RUNGS AND THE LEVEL
    DIFFERENCES.** For a ladder of `r` rungs, a pyramid and a continuous function `ψ` with
    values in `[m, Mx]` of the configurations of a lattice `N₂` equal to the finest lattice of
    the ladder: if at every rung `j < r` a bound `K` of the oscillation of the level block of
    `ψ` at the level `j + 1` gives the bound `Θ j K` at the level `j`, and for every `k < r`
    the ladder's mean of
    `(|pyramid mean of the level difference k - its ladder's mean| / θ (k + 1)) ^ q` is at most
    `Mb (k + 1)`, with positive `θ 0, …, θ r` of sum one, then the ladder's mean of
    `|pyramid mean of ψ - Wilson's mean of ψ| ^ q` is at most
    `θ 0 (((Mx - m) ∏ Θ j) / θ 0) ^ q + Σ_{k < r} θ (k + 1) Mb (k + 1)`. -/
theorem ladder_moment_of_rung_contractions_and_level_differences {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) {m Mx : ℝ}
    (hrange : ∀ U, m ≤ ψ U ∧ ψ U ≤ Mx) (Θ : ℕ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j)
    (hrung : ∀ j, j < r → ∀ K : ℝ, 0 ≤ K →
      OscLe (levelBlock s aSeq β₀ (cube4 M) r (j + 1) (fun U ↦ ψ (castCfg h U))) K →
      OscLe (levelBlock s aSeq β₀ (cube4 M) r j (fun U ↦ ψ (castCfg h U))) (Θ j * K))
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    (q : ℕ)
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
      θ 0 * (((Mx - m) * ∏ j ∈ Finset.range r, Θ j) / θ 0) ^ q +
        ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) :=
  ladder_moment_of_pinnedBlock_osc_and_level_differences hs aSeq β₀ M r R z h hψ θ Mb hθ hsum
    (fun V V' ↦ pinnedBlock_sub_le_of_rung_contractions hs aSeq β₀ (cube4 M) r
      (hψ.comp (continuous_castCfg (G := G) h)) (fun U ↦ hrange (castCfg h U)) Θ hΘ hrung V V')
    q hmom

/-! ## Section 6. The annulus mean from the ladder, in a fixed order -/

/-- **THE MOMENTS OF THE ANNULUS MEAN FROM CONTRACTIONS AT THE RUNGS AND THE LEVEL DIFFERENCES
    OF A LADDER.** Let `h : scaleBox4D (r + 1) (cube4 M) = cube4 M'`, `R ≥ 1` and
    `2 ^ (r + 1) (R' + 1) ≤ R + 1`. For a site field `ψ` whose value at the origin is
    continuous with values in `[m, Mx]`: if at every rung `j < r + 1` a bound `K` of the
    oscillation of the level block of `ψ 0` at the level `j + 1` gives the bound `Θ j K` at the
    level `j`, and for every `k < r + 1` the ladder's mean of
    `(|pyramid mean of the level difference k - its ladder's mean| / θ (k + 1)) ^ (n + 2)` is
    at most `Mb (k + 1)`, with positive `θ 0, …, θ (r + 1)` of sum one, then Wilson's mean of
    `|annulusCondCentred R ψ 0| ^ (n + 2)` is at most
    `θ 0 (((Mx - m) ∏ Θ j) / θ 0) ^ (n + 2) + Σ_{k < r + 1} θ (k + 1) Mb (k + 1)`. -/
theorem annulus_moment_of_rung_contractions_and_level_differences {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {m Mx : ℝ} (hrange : ∀ U, m ≤ ψ 0 U ∧ ψ 0 U ≤ Mx) (Θ : ℕ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j)
    (hrung : ∀ j, j < r + 1 → ∀ K : ℝ, 0 ≤ K →
      OscLe (levelBlock s aSeq β₀ (cube4 M) (r + 1) (j + 1) (fun U ↦ ψ 0 (castCfg h U))) K →
      OscLe (levelBlock s aSeq β₀ (cube4 M) (r + 1) j (fun U ↦ ψ 0 (castCfg h U)))
        (Θ j * K))
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1 + 1, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1) (n : ℕ)
    (hmom : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (|pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
              (levelDiffOfPair s aSeq β₀ M (r + 1) (fun U ↦ ψ 0 (castCfg h U)) k) tr -
            towerMeanOfPair s aSeq β₀ M (r + 1)
              (levelDiffOfPair s aSeq β₀ M (r + 1) (fun U ↦ ψ 0 (castCfg h U)) k)| /
            θ (k + 1)) ^ (n + 2)) ≤ Mb (k + 1)) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ 0 U| ^ (n + 2)) ≤
      θ 0 * (((Mx - m) * ∏ j ∈ Finset.range (r + 1), Θ j) / θ 0) ^ (n + 2) +
        ∑ k ∈ Finset.range (r + 1), θ (k + 1) * Mb (k + 1) :=
  (ymExpect4D_abs_pow_annulusCondCentred_le_iterTowerExpect4D_pyrCondExpect hs aSeq β₀ h hR hρ
    hψ n).trans
    (ladder_moment_of_rung_contractions_and_level_differences hs aSeq β₀ M (r + 1) R'
      (0 : Site4D (cube4 M)) h hψ hrange Θ hΘ hrung θ Mb hθ hsum (n + 2) hmom)

end

end Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D
