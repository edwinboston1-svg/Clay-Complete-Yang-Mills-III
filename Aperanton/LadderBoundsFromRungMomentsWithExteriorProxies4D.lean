/-
  Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
  The two ladder bounds from conditional moments of the rung terms whose bounds are functions
  of the exterior: the exponential supermartingale of the ladder, its halving inequality, the
  third statement in the form of the rung proxies, and the weld of the four finish-line
  structures on it.
-/
import Aperanton.FinishLineFromRungTermsOfThePyramid4D
import Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D

set_option linter.style.header false

/-!
# The two ladder bounds from rung moments with proxies that read the exterior

## What it binds
The ladder's expectation `iterTowerExpect4D`, the conditional mean `trajCondExpect` over a set
of the ladder's links, the pyramid's conditional mean `pyrCondExpect` of the cell field
`plaqCubeCellField`, the cutoff `bottleneckSpanBump4D`, the telescope lemma
`iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le`, the statement S3′ at one schedule
`RungTermsUVWindowHyp` with its theorem `largeRadius_pyramid_bounds_of_rungTerms`, and the
weld `clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules` of the four
finish-line structures on the two ladder bounds.

## What it proves
* `RPX0` (`exp_half_add_le`, `iterTowerExpect4D_const`). The exponential at a midpoint is at
  most the mean of the two exponentials; the ladder's expectation of a constant is the constant.
* `RPX1` (`iterTowerExpect4D_exp_sub_proxies_le`). THE EXPONENTIAL SUPERMARTINGALE OF THE
  LADDER. Let `Q` be nested sets of the ladder's links, `d j` continuous rung terms that do not
  read `Q j`, and `w j` continuous functions that do not read `Q (j + 1)` with, at every
  coarsest field and every trajectory, the conditional mean over `Q (j + 1)` of `exp (t d j)` at
  most `exp (w j)`. Then for every continuous weight `G_ext ≥ 0` that does not read `Q J`:
  the ladder's expectation of `G_ext * exp (t Σ d j - Σ w j)` is at most that of `G_ext`.
* `RPX2` (`iterTowerExpect4D_exp_le_half_of_proxies`). THE HALVING INEQUALITY. With the
  conditional moments asked at the parameter `2 t`: the expectation of
  `G_ext * exp (t Σ d j)` is at most half the sum of the expectation of `G_ext` and the
  expectation of `G_ext * exp (Σ w j)`.
* `RPX3` (`iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies`). For a cutoff with values in
  `[0, 1]` that does not read the last set, and rung terms that telescope the pyramid's centred
  mean: the expectation of the cutoff times `exp (sgn (pyramid mean - mean))` is at most
  `(1 + M_W) / 2`, where `M_W` bounds the expectation of the cutoff times `exp (Σ w j)`.
* `RPX4` (`RungProxiesUVWindowHyp`, `largeRadius_pyramid_bounds_of_rungProxies`). THE THIRD
  STATEMENT IN THE FORM OF THE RUNG PROXIES, AND THE TWO LADDER BOUNDS FROM IT.
  `RungProxiesUVWindowHyp` asks, eventually along the schedule and at every radius of the
  window above `R_small`: a ladder with `2 ^ (r + 1) * (R' + 1) ≤ R + 1`, nested link sets,
  rung terms that telescope the pyramid's centred mean of the cell field, proxies `w j` that do
  not read `Q (j + 1)` and bound the logarithms of the two conditional moments of the rung term
  at the parameter `2 a`, `a = (c_R C_ann₀)⁻¹ R ^ 4`, and ONE NUMBER: a bound `M_W` of the
  ladder's expectation of the cutoff times `exp (Σ w j)`. From it: the two ladder bounds, with
  the constant `(1 + M_W) / 2`.
* `RPX5` (`rungProxiesUVWindow_of_rungTerms`). S3′ IS THE CASE OF CONSTANT PROXIES: the
  statement `RungTermsUVWindowHyp` with the constant `C_ann₀` gives `RungProxiesUVWindowHyp`
  with the constant `2 C_ann₀`, the proxies `w j = a C_step (1/16)^(r+1-j) ρ_pad^(j+1)` and
  `M_W = exp (C_step (2 M_base + 3)^4 / (c_R C_ann₀))`.
* `RPX6` (`RungProxiesAlongReadSchedulesHyp`, `rungProxiesAlongReadSchedules_of_rungTerms`,
  `clayComplete4D_of_rungProxies_and_named_statements`). THE WELD: the four finish-line
  structures from S1, the inequality of S2 on one box, the third statement in the form of the
  rung proxies at every read schedule, S4, S5, S6 and S7.

## How it meets the other roots
S3′ (`RungTermsUVWindowHyp`) asks each rung's two conditional moments within a budget that is
one number at every coarsest field and every trajectory, and linear in the parameter. The
theorem that consumes it uses the two ladder bounds only: expectations weighted by the cutoff.
`RPX4` reaches the same two bounds from conditional moments whose bounds are functions of the
exterior, with no budget per rung: the dependence on the exterior is collected in the one
expectation `M_W`. A bound of a conditional moment that is quadratic in the parameter, with a
range or a variance that reads the exterior, is a proxy of this kind; no passage to a budget
linear in the parameter is asked. `RPX5` shows that nothing is lost against S3′.

## Its strength
`RPX0` to `RPX3` take no named hypothesis. `RPX4` takes `RungProxiesUVWindowHyp` and `RPX6`
takes it at every read schedule together with S1, the inequality of S2, S4, S5, S6, S7; no
statement of the module derives one of them. The count read from the finish line of the named
statements stays seven.

## The domain of the theorems
`RPX0` to `RPX3`: every compact second-countable Hausdorff group, every continuous plaquette
function, every box and height. `RPX4`, `RPX5`: every such group with a faithful carrier,
every schedule. `RPX6`: simply connected compact connected simple Lie groups whose carrier is
faithful, `ℓ_conf > 0`, base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D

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
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D

noncomputable section

/-! ## Section 0 (`RPX0`). Two elementary facts -/

/-- **`RPX0` (`exp_half_add_le`).** The exponential at a midpoint is at most the mean of the
    two exponentials. -/
theorem exp_half_add_le (u v : ℝ) :
    Real.exp ((u + v) / 2) ≤ (Real.exp u + Real.exp v) / 2 := by
  have h1 : Real.exp ((u + v) / 2) = Real.exp (u / 2) * Real.exp (v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (u / 2) - Real.exp (v / 2))]

/-- **`RPX0` (`iterTowerExpect4D_const`).** The ladder's expectation of a constant is the
    constant. -/
theorem iterTowerExpect4D_const
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (c : ℝ) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun _ ↦ c) = c := by
  unfold iterTowerExpect4D
  rw [integral_mul_const, iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
  exact mul_div_cancel_left₀ c (wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)).ne'

/-! ## Section 1 (`RPX1`). The exponential supermartingale of the ladder -/

/-- **`RPX1` (`iterTowerExpect4D_exp_sub_proxies_le`).** THE EXPONENTIAL SUPERMARTINGALE OF THE
    LADDER: if the conditional mean over `Q (j + 1)` of `exp (t d j)` is at most `exp (w j)` at
    every coarsest field and every trajectory, with `w j` a continuous function that does not
    read `Q (j + 1)`, then the ladder's expectation of `G_ext * exp (t Σ d j - Σ w j)` is at
    most that of `G_ext`, for every continuous weight `G_ext ≥ 0` that does not read `Q J`. -/
theorem iterTowerExpect4D_exp_sub_proxies_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (Q j)]
    (hQ : ∀ (j : ℕ) (q : TrajLink4D Nc r), Q j q → Q (j + 1) q)
    (J : ℕ) (t : ℝ)
    (d w : ℕ → (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ)
    (hd_cont : ∀ j < J, Continuous (d j))
    (hd_off : ∀ j < J, ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q j q → ω₁ q = ω₂ q) → d j (V, ω₁) = d j (V, ω₂))
    (hw_cont : ∀ j < J, Continuous (w j))
    (hw_off : ∀ j < J, ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q (j + 1) q → ω₁ q = ω₂ q) → w j (V, ω₁) = w j (V, ω₂))
    (hstep : ∀ j < J, ∀ (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G),
      trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
        (fun ω' ↦ Real.exp (t * d j (V, ω'))) V ω ≤ Real.exp (w j (V, ω)))
    {G_ext : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ}
    (hG_cont : Continuous G_ext) (hG_nn : ∀ p, 0 ≤ G_ext p)
    (hG_off : ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q J q → ω₁ q = ω₂ q) → G_ext (V, ω₁) = G_ext (V, ω₂)) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦
          let p := towerToTrajHomeomorph G Nc r tr
          G_ext p * Real.exp (t * ∑ j ∈ Finset.range J, d j p -
            ∑ j ∈ Finset.range J, w j p)) ≤
      iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr)) := by
  have htel := iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le G hs aSeq β₀ Nc r Q hQ J 1
    (fun j p ↦ t * d j p - w j p) (fun _ ↦ 0)
    (fun j hj ↦ (continuous_const.mul (hd_cont j hj)).sub (hw_cont j hj))
    (fun j hj V ω₁ ω₂ hoff ↦ by
      rw [hd_off j hj V ω₁ ω₂ hoff,
        hw_off j hj V ω₁ ω₂ (fun q hq ↦ hoff q (fun hqj ↦ hq (hQ j q hqj)))])
    (fun j hj V ω ↦ by
      have hinv : ∀ (u_in : Subtype (Q (j + 1)) → G) (ω₀ : TrajLink4D Nc r → G),
          Real.exp (-(w j (V, patchTraj (Q (j + 1)) u_in ω₀))) =
            Real.exp (-(w j (V, ω₀))) := fun u_in ω₀ ↦ by
        rw [hw_off j hj V (patchTraj (Q (j + 1)) u_in ω₀) ω₀
          (fun q hq ↦ patchTraj_of_neg (Q (j + 1)) u_in ω₀ hq)]
      have hrew : (fun ω' : TrajLink4D Nc r → G ↦
            Real.exp (1 * (t * d j (V, ω') - w j (V, ω')))) =
          fun ω' ↦ Real.exp (-(w j (V, ω'))) * Real.exp (t * d j (V, ω')) := by
        funext ω'
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew, trajCondExpect_mul_of_patch_invariant G aSeq β₀ Nc r (Q (j + 1)) V
        (g := fun ω' ↦ Real.exp (-(w j (V, ω')))) hinv
        (fun ω' ↦ Real.exp (t * d j (V, ω'))) ω]
      calc Real.exp (-(w j (V, ω))) *
            trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
              (fun ω' ↦ Real.exp (t * d j (V, ω'))) V ω
          ≤ Real.exp (-(w j (V, ω))) * Real.exp (w j (V, ω)) :=
            mul_le_mul_of_nonneg_left (hstep j hj V ω) (Real.exp_pos _).le
        _ = Real.exp 0 := by
            rw [← Real.exp_add]
            congr 1
            ring)
    hG_cont hG_nn hG_off
  have hfun : (fun tr : ScaleTower4D G Nc r ↦
        let p := towerToTrajHomeomorph G Nc r tr
        G_ext p * Real.exp (t * ∑ j ∈ Finset.range J, d j p -
          ∑ j ∈ Finset.range J, w j p)) =
      fun tr ↦
        let p := towerToTrajHomeomorph G Nc r tr
        G_ext p * Real.exp (1 * ∑ j ∈ Finset.range J, (t * d j p - w j p)) := by
    funext tr
    dsimp only
    rw [one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hfun]
  refine htel.trans ?_
  rw [Finset.sum_const_zero, Real.exp_zero, one_mul]

/-! ## Section 2 (`RPX2`). The halving inequality -/

/-- **`RPX2` (`iterTowerExpect4D_exp_le_half_of_proxies`).** THE HALVING INEQUALITY: with the
    conditional moments of the rung terms asked at the parameter `2 t`, the ladder's
    expectation of `G_ext * exp (t Σ d j)` is at most half the sum of the expectation of `G_ext`
    and the expectation of `G_ext * exp (Σ w j)`. -/
theorem iterTowerExpect4D_exp_le_half_of_proxies
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Q : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (Q j)]
    (hQ : ∀ (j : ℕ) (q : TrajLink4D Nc r), Q j q → Q (j + 1) q)
    (J : ℕ) (t : ℝ)
    (d w : ℕ → (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ)
    (hd_cont : ∀ j < J, Continuous (d j))
    (hd_off : ∀ j < J, ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q j q → ω₁ q = ω₂ q) → d j (V, ω₁) = d j (V, ω₂))
    (hw_cont : ∀ j < J, Continuous (w j))
    (hw_off : ∀ j < J, ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q (j + 1) q → ω₁ q = ω₂ q) → w j (V, ω₁) = w j (V, ω₂))
    (hstep : ∀ j < J, ∀ (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G),
      trajCondExpect G s aSeq β₀ Nc r (Q (j + 1))
        (fun ω' ↦ Real.exp ((2 * t) * d j (V, ω'))) V ω ≤ Real.exp (w j (V, ω)))
    {G_ext : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ}
    (hG_cont : Continuous G_ext) (hG_nn : ∀ p, 0 ≤ G_ext p)
    (hG_off : ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ Q J q → ω₁ q = ω₂ q) → G_ext (V, ω₁) = G_ext (V, ω₂)) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦
          let p := towerToTrajHomeomorph G Nc r tr
          G_ext p * Real.exp (t * ∑ j ∈ Finset.range J, d j p)) ≤
      (iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr)) +
        iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦
            let p := towerToTrajHomeomorph G Nc r tr
            G_ext p * Real.exp (∑ j ∈ Finset.range J, w j p))) / 2 := by
  have hth_c : Continuous (towerToTrajHomeomorph G Nc r) :=
    (towerToTrajHomeomorph G Nc r).continuous
  have hD_c : Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      ∑ j ∈ Finset.range J, d j p) :=
    continuous_finsetSum _ fun j hj ↦ hd_cont j (Finset.mem_range.mp hj)
  have hW_c : Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      ∑ j ∈ Finset.range J, w j p) :=
    continuous_finsetSum _ fun j hj ↦ hw_cont j (Finset.mem_range.mp hj)
  let F : ScaleTower4D G Nc r → ℝ := fun tr ↦
    G_ext (towerToTrajHomeomorph G Nc r tr) *
      Real.exp (t * ∑ j ∈ Finset.range J, d j (towerToTrajHomeomorph G Nc r tr))
  let A : ScaleTower4D G Nc r → ℝ := fun tr ↦
    G_ext (towerToTrajHomeomorph G Nc r tr) *
      Real.exp ((2 * t) * ∑ j ∈ Finset.range J, d j (towerToTrajHomeomorph G Nc r tr) -
        ∑ j ∈ Finset.range J, w j (towerToTrajHomeomorph G Nc r tr))
  let B : ScaleTower4D G Nc r → ℝ := fun tr ↦
    G_ext (towerToTrajHomeomorph G Nc r tr) *
      Real.exp (∑ j ∈ Finset.range J, w j (towerToTrajHomeomorph G Nc r tr))
  have hF_c : Continuous F :=
    (hG_cont.comp hth_c).mul
      (Real.continuous_exp.comp (continuous_const.mul (hD_c.comp hth_c)))
  have hA_c : Continuous A :=
    (hG_cont.comp hth_c).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (hD_c.comp hth_c)).sub (hW_c.comp hth_c)))
  have hB_c : Continuous B :=
    (hG_cont.comp hth_c).mul (Real.continuous_exp.comp (hW_c.comp hth_c))
  have hpt : ∀ tr, F tr + 1 * F tr ≤ A tr + 1 * B tr := fun tr ↦ by
    have hg := hG_nn (towerToTrajHomeomorph G Nc r tr)
    have hx := exp_half_add_le
      ((2 * t) * ∑ j ∈ Finset.range J, d j (towerToTrajHomeomorph G Nc r tr) -
        ∑ j ∈ Finset.range J, w j (towerToTrajHomeomorph G Nc r tr))
      (∑ j ∈ Finset.range J, w j (towerToTrajHomeomorph G Nc r tr))
    have he : ((2 * t) * ∑ j ∈ Finset.range J, d j (towerToTrajHomeomorph G Nc r tr) -
          ∑ j ∈ Finset.range J, w j (towerToTrajHomeomorph G Nc r tr) +
        ∑ j ∈ Finset.range J, w j (towerToTrajHomeomorph G Nc r tr)) / 2 =
        t * ∑ j ∈ Finset.range J, d j (towerToTrajHomeomorph G Nc r tr) := by ring
    rw [he] at hx
    have hm := mul_le_mul_of_nonneg_left hx hg
    dsimp only [F, A, B]
    linarith [hm]
  have h1 := iterTowerExpect4D_mono G hs aSeq β₀ Nc r
    (F₁ := fun tr ↦ F tr + 1 * F tr) (F₂ := fun tr ↦ A tr + 1 * B tr)
    (hF_c.add (continuous_const.mul hF_c)) (hA_c.add (continuous_const.mul hB_c)) hpt
  rw [iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r hF_c hF_c 1,
    iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r hA_c hB_c 1] at h1
  have hA : iterTowerExpect4D G s aSeq β₀ Nc r A ≤
      iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr)) :=
    iterTowerExpect4D_exp_sub_proxies_le G hs aSeq β₀ Nc r Q hQ J (2 * t) d w hd_cont hd_off
      hw_cont hw_off hstep hG_cont hG_nn hG_off
  change iterTowerExpect4D G s aSeq β₀ Nc r F ≤
    (iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr)) +
      iterTowerExpect4D G s aSeq β₀ Nc r B) / 2
  linarith [h1, hA]

/-! ## Section 3 (`RPX3`). The pyramid's centred mean under a cutoff -/

/-- **`RPX3` (`iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies`).** For a cutoff `χ` with
    values in `[0, 1]` that does not read `Q (r + 1)`, rung terms that telescope the pyramid's
    centred mean, and proxies `w j` that do not read `Q (j + 1)` and bound the logarithm of the
    conditional moment of `d j` at the parameter `2 sgn`: the ladder's expectation of
    `χ * exp (sgn (pyramid mean - mean))` is at most `(1 + M_W) / 2`, where `M_W` bounds the
    expectation of `χ * exp (Σ w j)`. -/
theorem iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R' M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ}
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (d w : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hd_cont : ∀ j < r + 1, Continuous (d j))
    (hd_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
      d j (V, ω₁) = d j (V, ω₂))
    (hw_cont : ∀ j < r + 1, Continuous (w j))
    (hw_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
      w j (V, ω₁) = w j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁)))) =
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂)))))
    (htel_eq : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      pyrCondExpect G s aSeq β₀ M (r + 1) R' 0 (fun U ↦ ψ 0 (castCfg h U)) p.1 p.2 -
        fieldMean s β₀ (cube4 M') ψ =
      ∑ j ∈ Finset.range (r + 1), d j p)
    (sgn : ℝ)
    (hstep : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp ((2 * sgn) * d j (V, ω'))) V ω ≤ Real.exp (w j (V, ω)))
    {M_W : ℝ}
    (hW : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (∑ j ∈ Finset.range (r + 1),
            w j (towerToTrajHomeomorph G (cube4 M) (r + 1) tr))) ≤ M_W) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ (1 + M_W) / 2 := by
  let G_ext : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ :=
    fun p ↦ χ (castCfg h (towerTopConfig (r + 1)
      ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm p)))
  have hcast_c : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have htop_c : Continuous (towerTopConfig (G := G) (Nc := cube4 M) (r + 1)) := continuous_snd
  have hG_cont : Continuous G_ext :=
    hχ.comp (hcast_c.comp (htop_c.comp
      (towerToTrajHomeomorph G (cube4 M) (r + 1)).symm.continuous))
  have hG_nn : ∀ p, 0 ≤ G_ext p := fun _ ↦ hχ0 _
  have hbot_eq : ∀ (k : ℕ) (tr : ScaleTower4D G (cube4 M) k),
      (towerToTrajHomeomorph G (cube4 M) k tr).1 = towerBotConfig k tr := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ n ih => intro p; exact ih p.1
  have hhalf := iterTowerExpect4D_exp_le_half_of_proxies G hs aSeq β₀ (cube4 M) (r + 1) Q hQ
    (r + 1) sgn d w hd_cont hd_off hw_cont hw_off hstep hG_cont hG_nn hχ_off_top
  have hfn_eq : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
        χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) =
      fun tr ↦
        let p := towerToTrajHomeomorph G (cube4 M) (r + 1) tr
        G_ext p * Real.exp (sgn * ∑ j ∈ Finset.range (r + 1), d j p) := by
    funext tr
    dsimp only [G_ext]
    rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr,
      ← hbot_eq (r + 1) tr, htel_eq (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)]
  have hG1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) ≤ 1 := by
    have hmono := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) (r + 1)
      (F₁ := fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr))
      (F₂ := fun _ ↦ (1 : ℝ))
      (hG_cont.comp (towerToTrajHomeomorph G (cube4 M) (r + 1)).continuous) continuous_const
      (fun tr ↦ hχ1 _)
    rwa [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) (r + 1) 1] at hmono
  have hW_eq : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
        let p := towerToTrajHomeomorph G (cube4 M) (r + 1) tr
        G_ext p * Real.exp (∑ j ∈ Finset.range (r + 1), w j p)) =
      fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
        Real.exp (∑ j ∈ Finset.range (r + 1),
          w j (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) := by
    funext tr
    dsimp only [G_ext]
    rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr]
  rw [hfn_eq]
  rw [hW_eq] at hhalf
  refine hhalf.trans ?_
  linarith [hG1, hW]

/-! ## Section 4 (`RPX4`). The third statement in the form of the rung proxies -/

/-- **`RPX4` (`RungProxiesUVWindowHyp`).** THE THIRD STATEMENT IN THE FORM OF THE RUNG PROXIES,
    AT ONE SCHEDULE: eventually along the schedule, for every radius of the short-distance
    window above `R_small`, a ladder with `2 ^ (r + 1) * (R' + 1) ≤ R + 1`, the telescope of the
    pyramid's centred mean of the cell field into rung terms `d j` along nested sets `Q` of the
    ladder's links, proxies `w j` that do not read `Q (j + 1)` and bound the logarithms of the
    two conditional moments of `d j` at the parameter `2 a`, `a = (c_R C_ann₀)⁻¹ R ^ 4`, and a
    bound `M_W` of the ladder's expectation of the cutoff times `exp (Σ w j)`. -/
def RungProxiesUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_W δ_uv ε₀ : ℝ) (R_small : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ M_W ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
        (Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : ∀ k, DecidablePred (Q k))
        (d w : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        (∀ k : ℕ, ∀ q : TrajLink4D (cube4 M_c) (r + 1), Q k q → Q (k + 1) q) ∧
        (∀ j < r + 1, Continuous (d j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
          d j (V, ω₁) = d j (V, ω₂)) ∧
        (∀ j < r + 1, Continuous (w j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω₁ q = ω₂ q) →
          w j (V, ω₁) = w j (V, ω₂)) ∧
        (∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₁)))) =
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₂))))) ∧
        (∀ p : (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U)) p.1 p.2 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq) =
          ∑ j ∈ Finset.range (r + 1), d j p) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
            (fun ω' ↦ Real.exp ((2 * ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) * d j (V, ω')))
            V ω ≤ Real.exp (w j (V, ω))) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
            (fun ω' ↦ Real.exp ((2 * -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) * d j (V, ω')))
            V ω ≤ Real.exp (w j (V, ω))) ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (∑ j ∈ Finset.range (r + 1),
              w j (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr))) ≤ M_W

/-- **`RPX4` (`largeRadius_pyramid_bounds_of_rungProxies`).** THE TWO LADDER BOUNDS FROM THE
    RUNG PROXIES: `RungProxiesUVWindowHyp` gives the hypothesis `hpyr_large` of the weld on the
    two ladder bounds, with `M₁_pyr = (1 + M_W) / 2`. -/
theorem largeRadius_pyramid_bounds_of_rungProxies
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
      1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
      0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
          (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
          2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
          iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
                (castCfg h (towerTopConfig (r + 1) tr)) *
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
          iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
                (castCfg h (towerTopConfig (r + 1) tr)) *
              Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr := by
  obtain ⟨C_ann₀, M_W, δ_uv, ε₀, R_small, hC₀, hC_small, hMW, huv_pos, huv_le1, hε₀, hev⟩ :=
    hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨C_ann₀, (1 + M_W) / 2, δ_uv, ε₀, R_small, hC₀, hC_small, by positivity, huv_pos,
    huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, w, hρ_lo, hQ, hd_cont, hd_off, hw_cont,
    hw_off, hχ_off, htel, hstep_pos, hstep_neg, hW⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  obtain ⟨hχ_c, hχ_bd, -, -, -⟩ :=
    bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
  exact ⟨M_c, r, R', hMc_nz, aSeq, hsc, hρ_lo,
    iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies G_sc hs aSeq (β_sc m) hsc
      (ψ := plaqCubeCellField F_sc.wilsonPlaq) hχ_c (fun U ↦ (hχ_bd U).1)
      (fun U ↦ (hχ_bd U).2) Q hQ d w hd_cont hd_off hw_cont hw_off hχ_off htel
      ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) hstep_pos hW,
    iterTowerExpect4D_bump_mul_exp_pyramid_le_of_proxies G_sc hs aSeq (β_sc m) hsc
      (ψ := plaqCubeCellField F_sc.wilsonPlaq) hχ_c (fun U ↦ (hχ_bd U).1)
      (fun U ↦ (hχ_bd U).2) Q hQ d w hd_cont hd_off hw_cont hw_off hχ_off htel
      (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) hstep_neg hW⟩

/-! ## Section 5 (`RPX5`). S3′ is the case of constant proxies -/

/-- **`RPX5` (`rungProxiesUVWindow_of_rungTerms`).** S3′ IS THE CASE OF CONSTANT PROXIES: the
    statement `RungTermsUVWindowHyp` with the constant `C_ann₀` gives `RungProxiesUVWindowHyp`
    with the constant `2 C_ann₀`, the constant proxies
    `w j = a C_step (1 / 16) ^ (r + 1 - j) ρ_pad ^ (j + 1)`, `a = (c_R C_ann₀)⁻¹ R ^ 4`, and
    `M_W = exp (C_step (2 M_base + 3) ^ 4 / (c_R C_ann₀))`. -/
theorem rungProxiesUVWindow_of_rungTerms
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hrung : RungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, C_step, ρ_pad, δ_uv, ε₀, R_small, M_base, hC₀, hC_small, hC, hρ0, hρ32,
    huv_pos, huv_le1, hε₀, hev⟩ := hrung
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  refine ⟨2 * C_ann₀,
    Real.exp (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (F_sc.c_R * C_ann₀)), δ_uv, ε₀,
    R_small, by linarith, by linarith, (Real.exp_pos _).le, huv_pos, huv_le1, hε₀, ?_⟩
  filter_upwards [hev] with m hm R hgt huv
  obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hρ_hi, hRp, hQ, hd_cont, hd_off,
    hχ_off, htel, hstep_pos, hstep_neg⟩ := hm R hgt huv
  have : NeZero M_c := hMc_nz
  let _instQ : ∀ k, DecidablePred (Q k) := hQdec
  have ha2 : 2 * ((F_sc.c_R * (2 * C_ann₀))⁻¹ * (R : ℝ) ^ 4) =
      (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 := by
    field_simp
  have ha2n : 2 * -((F_sc.c_R * (2 * C_ann₀))⁻¹ * (R : ℝ) ^ 4) =
      -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) := by
    rw [← ha2]
    ring
  refine ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d,
    fun j _ ↦ ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
      (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)),
    hρ_lo, hQ, hd_cont, hd_off, fun j _ ↦ continuous_const, fun j _ V ω₁ ω₂ _ ↦ rfl, hχ_off,
    htel, ?_, ?_, ?_⟩
  · intro j hj V ω
    rw [ha2]
    exact hstep_pos j hj V ω
  · intro j hj V ω
    rw [ha2n]
    exact hstep_neg j hj V ω
  · obtain ⟨hχ_c, hχ_bd, -, -, -⟩ :=
      bottleneckSpanBump4D_laws F_sc hε₀ (twoLoopTorusSide M₁ K m) R
    have htop_c : Continuous (towerTopConfig (G := G_sc) (Nc := cube4 M_c) (r + 1)) :=
      continuous_snd
    have hmono := iterTowerExpect4D_mono G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1)
      (F₁ := fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
          (castCfg hsc (towerTopConfig (r + 1) tr)) *
        Real.exp (∑ j ∈ Finset.range (r + 1),
          ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))
      (F₂ := fun _ ↦ Real.exp (∑ j ∈ Finset.range (r + 1),
          ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))
      ((hχ_c.comp ((continuous_castCfg hsc).comp htop_c)).mul continuous_const)
      continuous_const
      (fun tr ↦ by
        have h1 := (hχ_bd (castCfg hsc (towerTopConfig (r + 1) tr))).2
        have h2 : 0 ≤ Real.exp (∑ j ∈ Finset.range (r + 1),
            ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))) :=
          (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_right h1 h2).trans_eq (one_mul _))
    rw [iterTowerExpect4D_const G_sc hs aSeq (β_sc m) (cube4 M_c) (r + 1)] at hmono
    refine hmono.trans (Real.exp_le_exp.mpr ?_)
    have hgeom := geom_sixteenth_rung_sum_mul_quartic_le_allIntegers (M_base := M_base) hρ_hi
      hRp hC hρ0 hρ32
    have hinv_nn : 0 ≤ (F_sc.c_R * C_ann₀)⁻¹ := inv_nonneg.mpr (mul_pos hcR_pos hC_pos).le
    calc ∑ j ∈ Finset.range (r + 1), ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
        = (F_sc.c_R * C_ann₀)⁻¹ *
            ((R : ℝ) ^ 4 * ∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (F_sc.c_R * C_ann₀)⁻¹ * (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hgeom hinv_nn
      _ = C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (F_sc.c_R * C_ann₀) := by
          rw [inv_mul_eq_div]

/-! ## Section 6 (`RPX6`). The weld with the third statement in the form of the rung proxies -/

/-- **`RPX6` (`RungProxiesAlongReadSchedulesHyp`).** The third statement in the form of the
    rung proxies: `RungProxiesUVWindowHyp` at every read schedule, for every torus exponent
    that tends to infinity. -/
def RungProxiesAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    RungProxiesUVWindowHyp F_sc ℓ_conf M₁ K β_sc

/-- **`RPX6` (`rungProxiesAlongReadSchedules_of_rungTerms`).** S3′ at every read schedule
    gives the third statement in the form of the rung proxies at every read schedule. -/
theorem rungProxiesAlongReadSchedules_of_rungTerms
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ}
    (hrung : RungTermsAlongReadSchedulesHyp L F_sc ℓ_conf M₀) :
    RungProxiesAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  intro M₁ _ K β_sc hK_top hread
  exact rungProxiesUVWindow_of_rungTerms F_sc (hrung (M₁ := M₁) K β_sc hK_top hread)

/-- **`RPX6` (`clayComplete4D_of_rungProxies_and_named_statements`).** THE WELD OF THE FOUR
    STRUCTURES WITH THE THIRD STATEMENT IN THE FORM OF THE RUNG PROXIES. For a simply connected
    compact connected simple Lie group whose carrier is faithful: from S1 (the sandwich above
    `β_uv`), S2 as one inequality on one box, the rung proxies at every read schedule, S4, S5,
    S6 at every read schedule, and S7 at every two-loop schedule of the group whose dyadic
    boxes are cold and at the last cold schedule: the four finish-line structures are
    inhabited. -/
theorem clayComplete4D_of_rungProxies_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hrung :
      RungProxiesAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  unfold RungProxiesAlongReadSchedulesHyp at hrung
  refine clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules L hfaith hℓ
    hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl
    hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungProxies _ (hrung (M₁ := M₁) K β_sc hK_top hread)

end

end Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
