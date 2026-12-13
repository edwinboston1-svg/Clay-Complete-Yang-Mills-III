/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
import Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

/-!
# Outer-Annulus Bottleneck Scoreboard Pyramid Weld, Curved-Reference Chart Per-Link Equipartition,
# Chart-to-Remainder Passage, and Fixed-Size Pocket Asymptotic Budget Decay

## What this file proves

* PRSB1 (`prsbSiteRoughRamp4D`, `prsbBottleneckReachDP`, `prsbBottleneckSpanBump4D`,
  `prsbBottleneckSpanBump4D_congr_outside_radius`, `prsbBottleneckSpanBump4D_laws_and_one_on_half`,
  `ballCondExpect_one_sub_prsbBottleneck_eq_zero_on_spanningCutSet`,
  `spanningCutSet_outer_subset_softGoodExterior_prsbBottleneck`,
  `uvWindowGoodEvent_of_root892_pyramid_and_named_statements`,
  `clayCompleteCorrelator_of_root892_pyramid_and_named_statements`,
  `uvWindow_pyramid_height_le_sub_octave`):
  constructs the outer-annulus dynamic-programming bottleneck spanning-cut-set bump on integrated
  library imports alone, proves invariance under patching any ball of radius r with
  r + 2 <= 2 * (R + 1) (covering all R annulus balls R + j for j < R), proves identical
  vanishing of the conditional expectation of 1 - chi on the outer spanning-cut-set good event
  yielding exact inclusion into the soft good-exterior event, welds Root 892's two pyramid bounds
  at large ultraviolet-window radii directly into the good-event ultraviolet-window hypothesis and
  correlator finish-line structure, and bounds the pyramid height by m - s_UV.
* PRSB2 (`chartBox_coord_mean_and_secondMoment_le_of_almostEven`,
  `chartBox_curvedRef_perLink_pairDeficit_le`,
  `restDensity_perLink_le_of_chartEvent_and_collarShare`):
  proves the dimension-free mean-knob displacement and beta-scaled second-moment bound on symmetric
  chart boxes under midpoint-convex densities with odd asymmetry slope, deduces the curved
  reference per-link pair-deficit expectation bound whose thermal variance term cancels beta
  identically, and proves the two-event Fubini passage from a local punctured chart-box event and
  good exterior collar event to Root 957's global remainder-density per-link inequality.
* PRSB3 (`lps4_theta_one_budget_and_q0_exp_decay_of_invBeta_perLink`):
  proves that under O(1 / beta) coarse curvature and O(1 / beta) per-link mean deficit, Root 957's
  unit-parameter cell-by-cell budget is bounded by a beta-independent constant, and above an
  explicit coupling threshold the fixed-size pocket base decays exponentially and discharges
  Root 957's fixed-size connected-pocket bound.

## Domain of the theorems

Section 1 holds for all compact connected simple Lie groups and faithful gauge carriers across
four-dimensional periodic cubes and divergent schedules (simply connected for the correlator
scoreboard weld). Section 2 holds on symmetric boxes across all finite dimensions and unitary
matrix dimensions, and on all compact second-countable groups over doubled four-dimensional tori
for the remainder-density passage. Section 3 holds for every compact connected simple Lie group.
GRADE AT ENTRY (2026-12-09, the desk; root 969; the text read has the digest
4018694033 91325).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the cubes of the two-loop torus tower, the
spanning-cut-set event spanningCutSetGoodEvent4D, the ball conditional mean ballCondExpect
and the soft good exterior event softGoodExteriorEvent, the ladder's expectation
iterTowerExpect4D with the conditional mean over the pyramid pyrCondExpect, root 883's
short-distance bundle CoverUVWindowGoodEventTwoLoopLayer2AHyp, root 941's step row on the
last cold schedule and the correlator structure ClayCompleteCorrelatorYangMills4D; the mean
on a chart box boxProbExpect under a midpoint convex density; root 944's weight of the rest
restDensity; root 957's named statement PocketPerLinkMeanDistanceAtSizeHyp and the bad-cell
event cellBadStepEvent.

WHAT IT PROVES.
(1) PRSB1 (prsbSiteRoughRamp4D, prsbBottleneckReachDP, prsbBottleneckSpanBump4D,
    prsbBottleneckSpanBump4D_congr_outside_radius,
    prsbBottleneckSpanBump4D_laws_and_one_on_half,
    ballCondExpect_one_sub_prsbBottleneck_eq_zero_on_spanningCutSet,
    spanningCutSet_outer_subset_softGoodExterior_prsbBottleneck,
    uvWindowGoodEvent_of_root892_pyramid_and_named_statements,
    clayCompleteCorrelator_of_root892_pyramid_and_named_statements,
    uvWindow_pyramid_height_le_sub_octave): THE CUTOFF ON THE OUTER RING AND THE CORRELATOR
    WELD ON THE TWO LADDER BOUNDS. The cutoff prsbBottleneckSpanBump4D F eps_0 M' R is
    continuous with values in [0, 1], does not read the links of the ball of radius r for
    r + 2 <= 2 (R + 1) (so not the ball of radius R, nor the balls of radius R + j, j < R),
    and is 1 on the spanning-cut-set event at eps_0 / 2 and radius 2 (R + 1). At every
    configuration of the spanning-cut-set event at eps_0 and radius 2 (R + 1) and every
    j < R the conditional mean over the ball of radius R + j of 1 minus the cutoff at
    2 eps_0 is 0; so that event lies in the soft good exterior event of the cutoff at
    2 eps_0 for every t >= 0. Along a schedule that tends to infinity, FROM hpyr_large (the
    two ladder bounds for the cutoff at the radii above R_small of the window, with
    2^(r+1) (R' + 1) <= R + 1) and S4, S5, S6 at the schedule: root 883's bundle with a
    family of good events. For a simply connected compact connected simple Lie group with a
    faithful carrier, FROM hstep (root 941's step row), hpyr (the same two ladder bounds at
    the last cold schedule of the base), and S4, S5, S6, S7 at the last cold schedule: the
    correlator structure is inhabited. With delta_uv <= 16 l_conf / 2^s_UV, s_UV <= m,
    0 < M_1 <= R', R in the window and 2^(r+1) (R' + 1) <= R + 1: r + 1 <= m - s_UV.
(2) PRSB2 (chartBox_coord_mean_and_secondMoment_le_of_almostEven,
    chartBox_curvedRef_perLink_pairDeficit_le,
    restDensity_perLink_le_of_chartEvent_and_collarShare): THE PER-LINK MEAN ON A CHART BOX
    AT A CURVED REFERENCE, AND ITS PASSAGE TO THE WEIGHT OF THE REST. On the box
    [-r, r]^D, for a continuous W that is midpoint convex with modulus c_kappa beta and
    whose odd part has slope at most 2 l_asym: each coordinate has |mean| <=
    l_asym / (c_kappa beta) and second moment <= 1 / (c_kappa beta) +
    (l_asym / (c_kappa beta))^2, free of D. For a continuous map Q of the box into the
    unitary group with d - Re tr Q(x) <= (C_exp^2 / 2) (sum over a set E_e of coordinates
    of x_a^2) + C_rem r^4: the mean of d - Re tr Q is at most (C_exp^2 / 2) |E_e| times
    that second-moment bound plus C_rem r^4 (beta times the first term is free of beta at
    l_asym = 0). FROM hbad_ext (the weight of the rest off a measurable exterior event at
    most q_ext of the whole), hoff_chart (at each exterior configuration of the event the
    local weight off a chart event at most q_offChart of the local integral) and hbox (on
    the chart event the local mean of the pair deficit at e_0 at most eta_box times the
    local integral): the per-link mean under restDensity at e_0 is at most
    (eta_box + 2 d q_offChart + 2 d q_ext) times the integral of restDensity.
(3) PRSB3 (lps4_theta_one_budget_and_q0_exp_decay_of_invBeta_perLink): with the kernel's
    sharpness a_0 beta, a_0 > 0, delta_f > 0, 256 delta_f < delta_w, c_gain =
    min(delta_f, a_0 (delta_w / 2 - 128 delta_f)) > 0 and C_1max = 4 T_0max +
    4 (24576 + 114688 a_0) C_eta + 2: above an explicit beta_pkt, for t_0 <= T_0max and
    0 <= eta <= C_eta / beta, FROM PocketPerLinkMeanDistanceAtSizeHyp at (t_0, eta): root
    957's budget at theta = tau = 1 is at most C_1max (free of the dial), and the one-rung
    weight that a connected pocket of k bad cells meets the seed is at most
    |seed| ((2K + 1)^8 exp(-(c_gain beta / 4)))^k.

HOW IT MEETS THE OTHER ROOTS. THE CUTOFF OF (1) IS ROOT 965'S CUTOFF: the three definitions
have the defining text of root 965's siteRoughRamp4D, bottleneckReachDP and
bottleneckSpanBump4D, and prsbBottleneckSpanBump4D F eps_0 M' R = bottleneckSpanBump4D F
eps_0 M' R is proved in the kernel at entry (unify/agy/land/ctl_r969/
CutoffIsRoot965sCutoffBed). So hpyr of the weld of (1) is root 966's hpyr_large at the last
cold schedule, the statement that S3' of root 967 gives; the weld of (1) is root 941's
correlator scoreboard with the clause hmgf replaced by it. THE BED OF THE WELD AT ENTRY
(kernel, unify/agy/land/ctl_r969/WeldFromTheReadScheduleFormsBed): the weld applies with
S4, S5, S6 typed as root 961 types them (at every read schedule) and S7 as root 961 types
it at the last cold schedule, since the last cold schedule is a read schedule; its list is
root 961's list at one of its schedules, with hstep and hpyr; root 960's fast-cool schedule
is not among its schedules. The finish line of the plan of the seven statements reads root
967's weld (all four structures); the weld of (1) reaches the fourth structure by root
941's step row. (2) and (3) belong to part (c) of the rung tool (Task A2): (2) is the mean
of the pair deficit of one link in the chart at a curved reference with its passage to the
weight of the rest by two events, beside root 968's passage by one event; (3) is root 957's
pocket bound when the reference cost is bounded and the per-link mean is of order 1 / beta,
beside root 966's form with budgets linear in the dial. The count read from root 961 stays
seven.

ITS STRENGTH. The laws of the cutoff, the height bound and the two chart-box statements
have no hypothesis beyond the ones they name (the midpoint convexity of W, the slope of its
odd part, the quadratic bound of Q). The two welds take hpyr_large or hpyr, S4, S5, S6 (and
hstep, S7) as hypotheses; the passage takes hbad_ext, hoff_chart and hbox; (3) takes
PocketPerLinkMeanDistanceAtSizeHyp; no statement of the module derives one of them.

THE DOMAIN OF ITS THEOREMS. (1): every topological group with a faithful carrier for the
cutoff and its laws (compact second countable Hausdorff groups for the conditional means); compact
connected simple Lie groups and schedules that tend to infinity for the bundle; simply
connected groups whose carrier is faithful, l_conf > 0, base side M_0 > 0 for the weld.
(2): every dimension D of the box and d of the matrices; every compact second countable
Hausdorff group on doubled 4D tori for the passage. (3): every compact connected simple
Lie group, every doubled 4D torus.

THE CONTROL WORKS: the false claim (the cutoff is 0 at the flat configuration on the cube of
side 20 at R = 2 for SU(2)) is rejected with a type mismatch at the claim, LEAN_RC=1, after
the known answer (it is 1 there) is proved from the module's law
prsbBottleneckSpanBump4D_laws_and_one_on_half; run here at entry (unify/agy/land/ctl_r969).
Its probe has 17 axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.UnboundedCold
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

noncomputable section

private lemma prsb_integrable_of_continuous_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

local instance prsbTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1 (PRSB1): Outer-Annulus Bottleneck Inclusion into Soft Good-Exterior Event
   and Direct Scoreboard Weld to Root 892's Two Pyramid Bounds
-/

/-- Continuous `[0, 1]` site roughness ramp on `cube4 M'`: vanishes when every positive plaquette
    at `x` has deficit `< ε₀ / 2` and equals `1` when some positive plaquette has deficit `≥ ε₀`. -/
def prsbSiteRoughRamp4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M' : ℕ}
    (U : Link4D (cube4 M') → G) (x : Site4D (cube4 M')) : ℝ :=
  min (1 : ℝ) (∑ pl : PlaqPlane4D,
    max (0 : ℝ)
      ((((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl))) - ε₀ / 2) / (ε₀ / 2)))

/-- Dynamic-programming reachability across `{2 * (R + 1) ≤ torusInfDist M' 0 x ≤ 4 * (R + 1)}`. -/
def prsbBottleneckReachDP {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M' R : ℕ) [NeZero M'] :
    ℕ → (Link4D (cube4 M') → G) → Site4D (cube4 M') → ℝ
  | 0, U, x =>
      if torusInfDist M' 0 x = 2 * (R + 1) then prsbSiteRoughRamp4D F ε₀ U x else 0
  | k + 1, U, x =>
      if 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1) then
        max (prsbBottleneckReachDP F ε₀ M' R k U x)
          (min (prsbSiteRoughRamp4D F ε₀ U x)
            (∑ y ∈ Finset.univ.filter (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
              prsbBottleneckReachDP F ε₀ M' R k U y))
      else 0

/-- Continuous `[0, 1]` exterior bottleneck bump across `[2 * (R + 1), 4 * (R + 1)]`. -/
def prsbBottleneckSpanBump4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M' R : ℕ) [NeZero M']
    (U : Link4D (cube4 M') → G) : ℝ :=
  max (0 : ℝ) (1 - ∑ x ∈ Finset.univ.filter
      (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
    prsbBottleneckReachDP F ε₀ M' R ((8 * (R + 1) + 1) ^ 4) U x)

private lemma continuous_plaquetteHolonomy4D_prsb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Continuous (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

private lemma prsbSiteRoughRamp4D_props {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {M' : ℕ} (x : Site4D (cube4 M')) :
    Continuous (fun U : Link4D (cube4 M') → G ↦ prsbSiteRoughRamp4D F ε₀ U x) ∧
    (∀ U, 0 ≤ prsbSiteRoughRamp4D F ε₀ U x ∧ prsbSiteRoughRamp4D F ε₀ U x ≤ 1) ∧
    (∀ U, 0 < prsbSiteRoughRamp4D F ε₀ U x → isRoughSite4D F (ε₀ / 2) U x) := by
  have hs : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  refine ⟨continuous_const.min (continuous_finsetSum _ fun pl _ ↦
      continuous_const.max
        (((continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D_prsb G (x, pl)))).sub
          continuous_const).div_const _)),
    fun U ↦ ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _),
      min_le_left _ _⟩,
    fun U hpos ↦ ?_⟩
  by_contra hnot
  unfold isRoughSite4D at hnot
  have hsum0 : (∑ pl : PlaqPlane4D,
      max (0 : ℝ)
        ((((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl))) - ε₀ / 2) /
          (ε₀ / 2))) = 0 := by
    refine Finset.sum_eq_zero fun pl _ ↦ ?_
    have hlt : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl)) < ε₀ / 2 := by
      by_contra hge
      exact hnot ⟨pl, not_lt.mp hge⟩
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  unfold prsbSiteRoughRamp4D at hpos
  rw [hsum0, min_eq_right zero_le_one] at hpos
  exact lt_irrefl 0 hpos

private lemma prsbSiteRoughRamp4D_congr_outside_radius {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M' R r : ℕ} [NeZero M']
    (hr : r + 2 ≤ 2 * (R + 1))
    {x : Site4D (cube4 M')} (hx : 2 * (R + 1) ≤ torusInfDist M' 0 x)
    {U₁ U₂ : Link4D (cube4 M') → G}
    (hext : ∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' r 0 e → U₁ e = U₂ e) :
    prsbSiteRoughRamp4D F ε₀ U₁ x = prsbSiteRoughRamp4D F ε₀ U₂ x := by
  have hx_ge : 2 * (R + 1) ≤ siteInfDist (0 : Site4D (cube4 M')) x := by
    rwa [siteInfDist_cube4]
  have hsh_out2 : ∀ μ ν : Fin 4, ¬ ballLinkPred M' r 0 (shiftSite4D x μ, ν) := by
    intro μ ν hball
    unfold ballLinkPred at hball
    dsimp only at hball
    rw [← siteInfDist_cube4] at hball
    have htri := siteInfDist_triangle (0 : Site4D (cube4 M')) (shiftSite4D x μ) x
    rw [siteInfDist_symm (shiftSite4D x μ) x] at htri
    have h1 := siteInfDist_shiftSite4D_le_one x μ
    omega
  have hx_out : ∀ ν : Fin 4, ¬ ballLinkPred M' r 0 (x, ν) := fun ν hball ↦ by
    unfold ballLinkPred at hball
    dsimp only at hball
    omega
  unfold prsbSiteRoughRamp4D
  congr 1
  refine Finset.sum_congr rfl fun pl _ ↦ ?_
  have hhol : plaquetteHolonomy4D U₁ (x, pl) = plaquetteHolonomy4D U₂ (x, pl) := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hext _ (hx_out pl.1.1), hext _ (hsh_out2 pl.1.1 pl.1.2),
      hext _ (hsh_out2 pl.1.2 pl.1.1), hext _ (hx_out pl.1.2)]
  rw [hhol]

private lemma prsbBottleneckReachDP_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] :
    ∀ k : ℕ,
      (∀ x : Site4D (cube4 M'), Continuous (fun U ↦ prsbBottleneckReachDP F ε₀ M' R k U x)) ∧
      (∀ U x,
        0 ≤ prsbBottleneckReachDP F ε₀ M' R k U x ∧ prsbBottleneckReachDP F ε₀ M' R k U x ≤ 1) ∧
      (∀ {r : ℕ}, r + 2 ≤ 2 * (R + 1) → ∀ {U₁ U₂ : Link4D (cube4 M') → G},
        (∀ e, ¬ ballLinkPred M' r 0 e → U₁ e = U₂ e) →
        ∀ x, prsbBottleneckReachDP F ε₀ M' R k U₁ x = prsbBottleneckReachDP F ε₀ M' R k U₂ x)
  | 0 => by
      refine ⟨fun x ↦ ?_, fun U x ↦ ?_, fun {r} hr {U₁ U₂} hext x ↦ ?_⟩
      · simp only [prsbBottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · simp only [h, ↓reduceIte]; exact (prsbSiteRoughRamp4D_props F hε₀ x).1
        · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [prsbBottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · simp only [h, ↓reduceIte]; exact (prsbSiteRoughRamp4D_props F hε₀ x).2.1 U
        · simp only [h, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
      · simp only [prsbBottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · simp only [h, ↓reduceIte]
          exact prsbSiteRoughRamp4D_congr_outside_radius F ε₀ hr (by omega) hext
        · simp only [h, ↓reduceIte]
  | k + 1 => by
      obtain ⟨hcont_k, hbd_k, hcongr_k⟩ := prsbBottleneckReachDP_props F hε₀ M' R k
      refine ⟨fun x ↦ ?_, fun U x ↦ ?_, fun {r} hr {U₁ U₂} hext x ↦ ?_⟩
      · simp only [prsbBottleneckReachDP]
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]
          exact (hcont_k x).max ((prsbSiteRoughRamp4D_props F hε₀ x).1.min
            (continuous_finsetSum _ fun y _ ↦ hcont_k y))
        · simp only [hband, ↓reduceIte]; exact continuous_const
      · simp only [prsbBottleneckReachDP]
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]
          have h0 := (hbd_k U x).1
          have h1 := (hbd_k U x).2
          have hr1 := ((prsbSiteRoughRamp4D_props F hε₀ x).2.1 U).2
          exact ⟨le_trans h0 (le_max_left _ _), max_le h1 ((min_le_left _ _).trans hr1)⟩
        · simp only [hband, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
      · simp only [prsbBottleneckReachDP]
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]
          rw [hcongr_k hr hext x,
            prsbSiteRoughRamp4D_congr_outside_radius F ε₀ hr hband.1 hext]
          congr 2
          exact Finset.sum_congr rfl fun y _ ↦ hcongr_k hr hext y
        · simp only [hband, ↓reduceIte]

/-- **`PRSB1` (`prsbBottleneckSpanBump4D_congr_outside_radius`).**
    `prsbBottleneckSpanBump4D F ε₀ M' R` ignores every link inside `ballLinkPred M' r 0` for ANY
    ball radius `r` with `r + 2 ≤ 2 * (R + 1)` (in particular `r = R + j.1` for all `j : Fin R`). -/
theorem prsbBottleneckSpanBump4D_congr_outside_radius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {M' R r : ℕ} [NeZero M'] (hr : r + 2 ≤ 2 * (R + 1))
    {U₁ U₂ : Link4D (cube4 M') → G}
    (hext : ∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' r 0 e → U₁ e = U₂ e) :
    prsbBottleneckSpanBump4D F ε₀ M' R U₁ = prsbBottleneckSpanBump4D F ε₀ M' R U₂ := by
  unfold prsbBottleneckSpanBump4D
  congr 2
  exact Finset.sum_congr rfl fun x _ ↦
    (prsbBottleneckReachDP_props F hε₀ M' R ((8 * (R + 1) + 1) ^ 4)).2.2 hr hext x

private lemma isLInfPath4D_snoc_prsb {M' : ℕ} {γ : List (Site4D (cube4 M'))}
    (hne : γ ≠ []) (hpath : IsLInfPath4D M' γ) {x : Site4D (cube4 M')}
    (hstep : torusInfDist M' (γ.getLast hne) x ≤ 1) :
    IsLInfPath4D M' (γ ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < γ.length
  · have h1 : (γ ++ [x])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
        γ[i]'(Nat.lt_of_succ_lt hlt) := List.getElem_append_left (Nat.lt_of_succ_lt hlt)
    have h2 : (γ ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) =
        γ[i + 1]'hlt := List.getElem_append_left hlt
    rw [h1, h2]
    exact hpath i hlt
  · have h1 : (γ ++ [x])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
        γ.getLast hne := by
      rw [List.getElem_append_left (by omega : i < γ.length), List.getLast_eq_getElem]
      congr 1; omega
    have h2 : (γ ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) =
        x := by
      rw [List.getElem_append_right (by omega : γ.length ≤ i + 1)]
      have h0 : i + 1 - γ.length = 0 := by omega
      simp [h0]
    rw [h1, h2]
    exact hstep

private lemma exists_roughPath_of_prsbBottleneckReachDP_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] (U : Link4D (cube4 M') → G) :
    ∀ (k : ℕ) (x : Site4D (cube4 M')),
      0 < prsbBottleneckReachDP F ε₀ M' R k U x →
      ∃ (γ : List (Site4D (cube4 M'))) (hne : γ ≠ []),
        IsLInfPath4D M' γ ∧
        (∀ z ∈ γ, isRoughSite4D F (ε₀ / 2) U z ∧
          2 * (R + 1) ≤ torusInfDist M' 0 z ∧ torusInfDist M' 0 z ≤ 4 * (R + 1)) ∧
        torusInfDist M' 0 (γ.head hne) = 2 * (R + 1) ∧
        γ.getLast hne = x
  | 0, x, hpos => by
      simp only [prsbBottleneckReachDP] at hpos
      by_cases hd : torusInfDist M' 0 x = 2 * (R + 1)
      · simp only [hd, ↓reduceIte] at hpos
        have hrough := (prsbSiteRoughRamp4D_props F hε₀ x).2.2 U hpos
        refine ⟨[x], List.cons_ne_nil _ _, fun i hi ↦ by simp at hi, fun z hz ↦ ?_, hd, rfl⟩
        simp only [List.mem_singleton] at hz
        subst hz
        exact ⟨hrough, by omega, by omega⟩
      · simp only [hd, ↓reduceIte] at hpos
        exact absurd hpos (lt_irrefl 0)
  | k + 1, x, hpos => by
      simp only [prsbBottleneckReachDP] at hpos
      by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
      · simp only [hband, and_self, ↓reduceIte] at hpos
        rcases lt_max_iff.mp hpos with hk_pos | hmin_pos
        · exact exists_roughPath_of_prsbBottleneckReachDP_pos F hε₀ M' R U k x hk_pos
        · have hramp_pos : 0 < prsbSiteRoughRamp4D F ε₀ U x :=
            lt_of_lt_of_le hmin_pos (min_le_left _ _)
          have hsum_pos : 0 < ∑ y ∈ Finset.univ.filter
              (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
              prsbBottleneckReachDP F ε₀ M' R k U y :=
            lt_of_lt_of_le hmin_pos (min_le_right _ _)
          have hex_y : ∃ y ∈ Finset.univ.filter
              (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
              0 < prsbBottleneckReachDP F ε₀ M' R k U y := by
            by_contra hall
            have h0 : (∑ y ∈ Finset.univ.filter
                (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
                prsbBottleneckReachDP F ε₀ M' R k U y) = 0 := by
              refine Finset.sum_eq_zero fun y hy ↦ ?_
              have hle0 : prsbBottleneckReachDP F ε₀ M' R k U y ≤ 0 :=
                not_lt.mp fun hp ↦ hall ⟨y, hy, hp⟩
              have hge0 := ((prsbBottleneckReachDP_props F hε₀ M' R k).2.1 U y).1
              linarith
            linarith
          obtain ⟨y, hy_mem, hy_pos⟩ := hex_y
          have hyx : torusInfDist M' y x ≤ 1 := (Finset.mem_filter.mp hy_mem).2
          obtain ⟨γ, hne, hpath, hnodes, hhead, hlast⟩ :=
            exists_roughPath_of_prsbBottleneckReachDP_pos F hε₀ M' R U k y hy_pos
          have hne' : γ ++ [x] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [x]
          have hrough_x := (prsbSiteRoughRamp4D_props F hε₀ x).2.2 U hramp_pos
          refine ⟨γ ++ [x], hne',
            isLInfPath4D_snoc_prsb hne hpath (hlast.symm ▸ hyx),
            fun z hz ↦ ?_,
            by rw [List.head_append_of_ne_nil hne]; exact hhead,
            by simp only [List.getLast_append_singleton]⟩
          rcases List.mem_append.mp hz with hzγ | hzx
          · exact hnodes z hzγ
          · simp only [List.mem_singleton] at hzx
            subst hzx
            exact ⟨hrough_x, hband.1, hband.2⟩
      · simp only [hband, ↓reduceIte] at hpos
        exact absurd hpos (lt_irrefl 0)

/-- **`PRSB1` (`prsbBottleneckSpanBump4D_laws_and_one_on_half`).**
    Continuity, `[0, 1]` range, `ballLinkPred M' R 0` exterior locality, and exact value `1` on
    `spanningCutSetGoodEvent4D F (ε₀ / 2) M' (2 * (R + 1))`. -/
theorem prsbBottleneckSpanBump4D_laws_and_one_on_half
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] :
    let χ := prsbBottleneckSpanBump4D F ε₀ M' R
    Continuous χ ∧
    (∀ U, 0 ≤ χ U ∧ χ U ≤ 1) ∧
    (∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂) ∧
    (∀ U ∈ spanningCutSetGoodEvent4D F (ε₀ / 2) M' (2 * (R + 1)), χ U = 1) := by
  intro χ
  set K_dp : ℕ := (8 * (R + 1) + 1) ^ 4
  obtain ⟨hcont_K, hbd_K, _⟩ := prsbBottleneckReachDP_props F hε₀ M' R K_dp
  refine ⟨continuous_const.max
      (continuous_const.sub (continuous_finsetSum _ fun x _ ↦ hcont_K x)),
    fun U ↦ ?_,
    fun U₁ U₂ hext ↦ prsbBottleneckSpanBump4D_congr_outside_radius F hε₀ (by omega) hext,
    fun U hgood ↦ ?_⟩
  · dsimp only [χ, prsbBottleneckSpanBump4D]
    have hsum_nn : 0 ≤ ∑ x ∈ Finset.univ.filter
        (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
        prsbBottleneckReachDP F ε₀ M' R K_dp U x :=
      Finset.sum_nonneg fun x _ ↦ (hbd_K U x).1
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  · dsimp only [χ, prsbBottleneckSpanBump4D]
    have hsum0 : (∑ x ∈ Finset.univ.filter
        (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
        prsbBottleneckReachDP F ε₀ M' R K_dp U x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_contra hne0
      have hpos : 0 < prsbBottleneckReachDP F ε₀ M' R K_dp U x :=
        lt_of_le_of_ne (hbd_K U x).1 (Ne.symm hne0)
      obtain ⟨γ, hne, hpath, hnodes, hhead, hlast⟩ :=
        exists_roughPath_of_prsbBottleneckReachDP_pos F hε₀ M' R U K_dp x hpos
      have hx_out : torusInfDist M' 0 x = 4 * (R + 1) := (Finset.mem_filter.mp hx).2
      apply hgood
      refine ⟨γ, hne, hpath, fun z hz ↦ ?_, hhead, ?_⟩
      · obtain ⟨hr, h1, h2⟩ := hnodes z hz
        exact ⟨hr, h1, by omega⟩
      · rw [hlast, hx_out]; ring
    rw [hsum0, sub_zero, max_eq_right zero_le_one]

/-- **`PRSB1` (`ballCondExpect_one_sub_prsbBottleneck_eq_zero_on_spanningCutSet`).**
    At every configuration `U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M' (2 * (R + 1))` and every
    `j : Fin R`, `ballCondExpect` over `ballLinkPred M' (R + j.1) 0` of
    `1 - prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R` vanishes identically. -/
theorem ballCondExpect_one_sub_prsbBottleneck_eq_zero_on_spanningCutSet
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (β : ℝ) {M' R : ℕ} [NeZero M']
    {U : Link4D (cube4 M') → G_sc}
    (hU : U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M' (2 * (R + 1)))
    (j : Fin R) :
    ballCondExpect G_sc F_sc.wilsonPlaq β M' (R + j.1) 0
      (fun U' ↦ 1 - prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R U') U = 0 := by
  have h2ε : 0 < 2 * ε₀ := by linarith
  have hone : prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R U = 1 := by
    have hU' : U ∈ spanningCutSetGoodEvent4D F_sc ((2 * ε₀) / 2) M' (2 * (R + 1)) := by
      convert hU using 2
      ring
    exact (prsbBottleneckSpanBump4D_laws_and_one_on_half F_sc h2ε M' R).2.2.2 U hU'
  have hr : (R + j.1) + 2 ≤ 2 * (R + 1) := by
    have hj := j.2
    omega
  unfold ballCondExpect
  have hzero : (fun u_in : Subtype (ballLinkPred M' (R + j.1) 0) → G_sc ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq β (patchBallLinks M' (R + j.1) 0 u_in U) *
        (1 - prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R
          (patchBallLinks M' (R + j.1) 0 u_in U))) = fun _ ↦ 0 := by
    funext u_in
    have hcongr : prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R
        (patchBallLinks M' (R + j.1) 0 u_in U) =
        prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R U :=
      prsbBottleneckSpanBump4D_congr_outside_radius F_sc h2ε hr fun e he ↦ by
        unfold patchBallLinks
        simp only [he, ↓reduceDIte]
    rw [hcongr, hone, sub_self, mul_zero]
  rw [hzero, integral_zero, zero_div]

/-- **`PRSB1` (`spanningCutSet_outer_subset_softGoodExterior_prsbBottleneck`).**
    Exact inclusion of `spanningCutSetGoodEvent4D F_sc ε₀ M' (2 * (R + 1))` into
    `softGoodExteriorEvent` for `prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R` at every `t ≥ 0`. -/
theorem spanningCutSet_outer_subset_softGoodExterior_prsbBottleneck
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (β : ℝ) {M' R : ℕ} [NeZero M']
    {t : ℝ} (ht : 0 ≤ t) :
    spanningCutSetGoodEvent4D F_sc ε₀ M' (2 * (R + 1)) ⊆
      softGoodExteriorEvent G_sc F_sc.wilsonPlaq β M' R 0
        (prsbBottleneckSpanBump4D F_sc (2 * ε₀) M' R) t := by
  intro U hU j
  rw [ballCondExpect_one_sub_prsbBottleneck_eq_zero_on_spanningCutSet F_sc hε₀ β hU j]
  exact ht

private lemma faithful_ballCondExpect_sub_fieldMean_le_two_prsb
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (β : ℝ) {M' : ℕ} [NeZero M'] (r : ℕ) (z : Site4D (cube4 M'))
    (U : Link4D (cube4 M') → G_sc) :
    |ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
        (plaqCubeCellField F_sc.wilsonPlaq z) U -
      fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 2 := by
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hd_pos : 0 < d_sc := lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim
  have hcell : ∀ (x : Site4D (cube4 M')) (W : Link4D (cube4 M') → G_sc),
      |plaqCubeCellField F_sc.wilsonPlaq x W| ≤ 1 := fun x W ↦ by
    refine abs_plaqCubeCellField_le F_sc.wilsonPlaq (fun u ↦ ?_) ?_ x W
    · change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
      rw [charPlaq_one_dim F_sc.rep]
      exact abs_charPlaq_le_dim G_sc F_sc.rep u
    · change 0 < charPlaq G_sc F_sc.rep 1
      rw [charPlaq_one_dim F_sc.rep]
      exact Nat.cast_pos.mpr hd_pos
  have hψz : Continuous (plaqCubeCellField F_sc.wilsonPlaq z) :=
    continuous_plaqCubeCellField hs z
  have hball_le1 : |ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
      (plaqCubeCellField F_sc.wilsonPlaq z) U| ≤ 1 := by
    refine (abs_ballCondExpect_le_ballCondExpect_abs G_sc hs β z hψz U).trans ?_
    have hm := ballCondExpect_mono G_sc hs β (r := r) z hψz.abs
      (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (1 : ℝ))
      (fun W ↦ hcell z W) U
    have hc1 : ballCondExpect G_sc F_sc.wilsonPlaq β M' r z (fun _ ↦ (1 : ℝ)) U = 1 := by
      simpa using ballCondExpect_affine G_sc hs β (r := r) z
        (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (0 : ℝ)) 1 0 U
    exact hm.trans_eq hc1
  have hmean_le1 :
      |fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean ymExpect4D
    have hZ_pos := wilsonPartition4D_pos G_sc hs β (cube4 M')
    have hW_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M') hs β
    have hψ0 := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M'))
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc |∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq 0 W ∂(linkHaar4D G_sc (cube4 M'))|
        ≤ ∫ W, |wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq 0 W| ∂(linkHaar4D G_sc (cube4 M')) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun W : Link4D (cube4 M') → G_sc ↦
              wilsonBoltzmann4D F_sc.wilsonPlaq β W * plaqCubeCellField F_sc.wilsonPlaq 0 W)
      _ ≤ ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W ∂(linkHaar4D G_sc (cube4 M')) := by
          refine integral_mono
            (((hW_c.mul hψ0).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hW_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun W ↦ ?_
          rw [abs_mul, abs_of_pos (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β W)]
          exact mul_le_of_le_one_right (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β W).le (hcell 0 W)
      _ = wilsonPartition4D G_sc F_sc.wilsonPlaq β (cube4 M') := rfl
  exact (abs_sub _ _).trans (by linarith [hball_le1, hmean_le1])

private lemma prsb_smallRadius_annulusCondCentred_exp_le
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (β : ℝ) {M' R R_small : ℕ} [NeZero M'] (hR1 : 1 ≤ R) (hR_le : R ≤ R_small)
    {C_ann₀ : ℝ} (hC_pos : 0 < C_ann₀)
    (hC_small : 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀)
    {G_ev : Set (Link4D (cube4 M') → G_sc)} (hG_meas : MeasurableSet G_ev) :
    ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M')
      (G_ev.indicator (fun U ↦
        Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hpt : ∀ U : Link4D (cube4 M') → G_sc,
      Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
          (plaqCubeCellField F_sc.wilsonPlaq) 0 U|) ≤ Real.exp 1 := fun U ↦ by
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hw1 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    have hann_le2 : |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤ 2 := by
      unfold annulusCondCentred
      rw [abs_mul, abs_of_nonneg hw1]
      calc (1 / (R : ℝ)) * |∑ j : Fin R,
              (ballCondExpect G_sc F_sc.wilsonPlaq β M' (R + j.1) 0
                (plaqCubeCellField F_sc.wilsonPlaq 0) U -
              fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq))|
          ≤ (1 / (R : ℝ)) * ∑ j : Fin R,
              |ballCondExpect G_sc F_sc.wilsonPlaq β M' (R + j.1) 0
                (plaqCubeCellField F_sc.wilsonPlaq 0) U -
              fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw1
        _ ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              faithful_ballCondExpect_sub_fieldMean_le_two_prsb F_sc β (R + j.1) 0 U) hw1
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hRpos.ne']
    refine Real.exp_le_exp.mpr ?_
    have hR4_le : (R : ℝ) ^ 4 ≤ (R_small : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) (by exact_mod_cast hR_le) 4
    have hmul_c : 2 * (R_small : ℝ) ^ 4 ≤ F_sc.c_R * C_ann₀ := by
      have h1 := (div_le_iff₀ hcR_pos).mp hC_small
      linarith
    have hprod_pos : 0 < F_sc.c_R * C_ann₀ := mul_pos hcR_pos hC_pos
    calc ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|
        ≤ ((F_sc.c_R * C_ann₀)⁻¹ * (R_small : ℝ) ^ 4) * 2 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hR4_le (inv_nonneg.mpr hprod_pos.le))
            hann_le2 (abs_nonneg _) (by positivity)
      _ = (2 * (R_small : ℝ) ^ 4) / (F_sc.c_R * C_ann₀) := by ring
      _ ≤ 1 := (div_le_one hprod_pos).mpr hmul_c
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hψ0 : Continuous (plaqCubeCellField F_sc.wilsonPlaq (0 : Site4D (cube4 M'))) :=
    continuous_plaqCubeCellField hs 0
  have hAnn_c : Continuous (fun U : Link4D (cube4 M') → G_sc ↦
      annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_ballCondExpect G_sc hs β M' (R + j.1) 0 hψ0).2.sub continuous_const)
  have hexp_c : Continuous (fun U : Link4D (cube4 M') → G_sc ↦
      Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
          (plaqCubeCellField F_sc.wilsonPlaq) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hAnn_c.abs)
  have hmono := ymExpect4D_indicator_mono G_sc hs β (cube4 M') hG_meas MeasurableSet.univ
    (Set.subset_univ _) hexp_c continuous_const
    (fun _ _ ↦ (Real.exp_pos 1).le) (fun U _ ↦ hpt U)
  rw [Set.indicator_univ,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs β (cube4 M') (Real.exp 1)] at hmono
  exact hmono

private lemma prsbBottleneck_softGoodExterior_compl_uvWindow_le
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ε₀ C_ann₀ : ℝ} (hε₀ : 0 < ε₀) (hC₀ : 1 ≤ C_ann₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∃ C_lf_bottle : ℝ, 0 < C_lf_bottle ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
        let N_m := twoLoopTorusSide M₁ K m
        let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
        let χ := prsbBottleneckSpanBump4D F_sc ε₀ N_m R
        (R : ℝ) * (a * 2 + 1) *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (fun U ↦ 1 - χ U) ≤
          C_lf_bottle * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  set C_univ : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hCu_pos : 0 < C_univ := by
    dsimp only [C_univ]
    have hlp : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  set C_poly : ℝ := (2 * (F_sc.c_R)⁻¹ + 1) * ((Nat.factorial 5 : ℝ) / kappaBanachUV ^ 5)
  have hCp_pos : 0 < C_poly := by
    dsimp only [C_poly]
    have hf5 : (0 : ℝ) < (Nat.factorial 5 : ℝ) := by exact_mod_cast Nat.factorial_pos 5
    positivity
  refine ⟨C_poly * C_univ, mul_pos hCp_pos hCu_pos, ?_⟩
  filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc (half_pos hε₀) hβ_top]
    with m hhlf R hR1
  set N_m := twoLoopTorusSide M₁ K m
  set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  set χ := prsbBottleneckSpanBump4D F_sc ε₀ N_m R
  obtain ⟨hχ_c, hχ_bd, _, hχ_one⟩ := prsbBottleneckSpanBump4D_laws_and_one_on_half F_sc hε₀ N_m R
  have hpt : ∀ U : Link4D (cube4 N_m) → G_sc,
      1 - χ U ≤ ((spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ).indicator
        (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    by_cases hU : U ∈ spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1))
    · have hUc : U ∉ (spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ :=
        fun hc ↦ hc hU
      dsimp only [χ]
      rw [hχ_one U hU, sub_self, Set.indicator_of_notMem hUc]
    · have hUc : U ∈ (spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ := hU
      rw [Set.indicator_of_mem hUc]
      linarith [(hχ_bd U).1]
  have hs_c : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hW_c : Continuous (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) (N := cube4 N_m)) :=
    continuous_wilsonBoltzmann4D G_sc hs_c (β_sc m)
  have hE_meas : MeasurableSet ((spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ) :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc (ε₀ / 2)).2.1.compl
  have hexp_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (fun U ↦ 1 - χ U) ≤
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        (((spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ).indicator
          fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    have hZ_pos : 0 < wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) :=
      wilsonPartition4D_pos G_sc hs_c (β_sc m) (cube4 N_m)
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hRHS_eq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          ((spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ).indicator
            (fun _ ↦ (1 : ℝ)) U) =
        ((spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ).indicator
          (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * (1 : ℝ)) := by
      funext U
      by_cases hU : U ∈ (spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
    refine integral_mono
      ((hW_c.mul (continuous_const.sub hχ_c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hRHS_eq ▸ ((hW_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hE_meas)
      fun U ↦ mul_le_mul_of_nonneg_left (hpt U) (Real.exp_pos _).le
  have hspan_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (((spanningCutSetGoodEvent4D F_sc (ε₀ / 2) N_m (2 * (R + 1)))ᶜ).indicator
        fun _ ↦ (1 : ℝ)) ≤
      C_univ * Real.exp (-(kappaBanachUV * ((2 * (R + 1) : ℕ) : ℝ))) :=
    hhlf N_m (2 ^ K m * dyadicConfBase M₁ m) (2 * (R + 1)) rfl (by omega)
  have hexp_split : Real.exp (-(kappaBanachUV * ((2 * (R + 1) : ℕ) : ℝ))) ≤
      Real.exp (-(kappaBanachUV * (R : ℝ))) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith [hκ_pos]
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have ha_le : (R : ℝ) * (a * 2 + 1) ≤ (2 * (F_sc.c_R)⁻¹ + 1) * (R : ℝ) ^ 5 := by
    dsimp only [a]
    have hinv_le : (F_sc.c_R * C_ann₀)⁻¹ ≤ (F_sc.c_R)⁻¹ :=
      inv_anti₀ hcR_pos (le_mul_of_one_le_right hcR_pos.le hC₀)
    have hR5 : (R : ℝ) ≤ (R : ℝ) ^ 5 := by
      have hp : (1 : ℝ) ^ 4 ≤ (R : ℝ) ^ 4 := pow_le_pow_left₀ zero_le_one hR_ge1 4
      nlinarith
    have hm : (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 ≤ (F_sc.c_R)⁻¹ * (R : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hinv_le (by positivity)
    nlinarith
  have hR5_exp : (R : ℝ) ^ 5 * Real.exp (-(kappaBanachUV * (R : ℝ))) ≤
      (Nat.factorial 5 : ℝ) / kappaBanachUV ^ 5 := by
    have harg_pos : 0 < kappaBanachUV * (R : ℝ) := mul_pos hκ_pos (by positivity)
    have hf5_pos : (0 : ℝ) < (Nat.factorial 5 : ℝ) := by exact_mod_cast Nat.factorial_pos 5
    have hexp_ge := Real.pow_div_factorial_le_exp (kappaBanachUV * (R : ℝ)) harg_pos.le 5
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hκ_pos 5)]
    have h1 : (kappaBanachUV * (R : ℝ)) ^ 5 ≤
        (Nat.factorial 5 : ℝ) * Real.exp (kappaBanachUV * (R : ℝ)) :=
      ((div_le_iff₀ hf5_pos).mp hexp_ge).trans_eq (mul_comm _ _)
    have h2 : ((R : ℝ) ^ 5 * (Real.exp (kappaBanachUV * (R : ℝ)))⁻¹) * kappaBanachUV ^ 5 =
        (kappaBanachUV * (R : ℝ)) ^ 5 * (Real.exp (kappaBanachUV * (R : ℝ)))⁻¹ := by ring
    rw [h2, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact h1
  have h1mχ_nn : 0 ≤ ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (fun U ↦ 1 - χ U) := by
    unfold ymExpect4D
    exact div_nonneg (integral_nonneg fun U ↦
      mul_nonneg (Real.exp_pos _).le (by linarith [(hχ_bd U).2]))
      (wilsonPartition4D_pos G_sc hs_c (β_sc m) (cube4 N_m)).le
  calc (R : ℝ) * (a * 2 + 1) *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (fun U ↦ 1 - χ U)
      ≤ ((2 * (F_sc.c_R)⁻¹ + 1) * (R : ℝ) ^ 5) *
          (C_univ * (Real.exp (-(kappaBanachUV * (R : ℝ))) *
            Real.exp (-(kappaBanachUV * (R : ℝ))))) := by
        refine mul_le_mul ha_le (hexp_le.trans (hspan_le.trans
          (mul_le_mul_of_nonneg_left hexp_split hCu_pos.le))) h1mχ_nn (by positivity)
    _ = (2 * (F_sc.c_R)⁻¹ + 1) * ((R : ℝ) ^ 5 * Real.exp (-(kappaBanachUV * (R : ℝ)))) *
          C_univ * Real.exp (-(kappaBanachUV * (R : ℝ))) := by ring
    _ ≤ (2 * (F_sc.c_R)⁻¹ + 1) * ((Nat.factorial 5 : ℝ) / kappaBanachUV ^ 5) *
          C_univ * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR5_exp (by positivity)) hCu_pos.le)
          (Real.exp_pos _).le
    _ = (C_poly * C_univ) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
        dsimp only [C_poly]

/-- **`PRSB1` (`uvWindowGoodEvent_of_root892_pyramid_and_named_statements`).**
    Welds Root 892's two pyramid bounds (`BCT5`, asked at large UV-window radii `R_small < R`,
    `R * a_m ≤ δ_uv / 16` only, with `1 ≤ R ≤ R_small` discharged unconditionally) and the three
    named short-distance statements `(S4, S5, S6)` directly into
    `CoverUVWindowGoodEventTwoLoopLayer2AHyp`. -/
theorem uvWindowGoodEvent_of_root892_pyramid_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {C_ann₀ M₁_pyr δ_uv ε₀ : ℝ} (R_small : ℕ)
    (hC₀ : 1 ≤ C_ann₀) (hC_small : 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀)
    (hM_nn : 0 ≤ M₁_pyr) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hpyr_large : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let N_m := twoLoopTorusSide M₁ K m
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      let χ := prsbBottleneckSpanBump4D F_sc ε₀ N_m R
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
        iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (-a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr)
    (hUrsHyp : SpanningCutSetCondPlanarSquareBoxHyp L F_sc hℓ M₁ K β_sc)
    (hmidHyp : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmatchHyp : SpanningCutSetLogSubgridTwoLoopCoarseHyp L F_sc ℓ_conf M₁ K β_sc) :
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  obtain ⟨C_lf_bottle, _, htail_ev⟩ :=
    prsbBottleneck_softGoodExterior_compl_uvWindow_le F_sc hε₀ hC₀ (M₁ := M₁) K hβ_top
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top hUrsHyp
  have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top hmidHyp
  obtain ⟨c_AF, Λ_YM, mdl₂, hc_AF, hΛ, hcont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_of_spanningCutSet_logSubgrid L F_sc hplaq hℓ M₁ K hβ_top hmatchHyp
  let G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :=
    fun m R ↦
      let N_m := twoLoopTorusSide M₁ K m
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      softGoodExteriorEvent G F_sc.wilsonPlaq (β_sc m) N_m R 0
        (prsbBottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1))
  have hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R) := fun m R ↦
    measurableSet_softGoodExteriorEvent G hs (β_sc m) R 0
      (prsbBottleneckSpanBump4D_laws_and_one_on_half F_sc hε₀
        (twoLoopTorusSide M₁ K m) R).1 _
  have h1_le_M : 1 ≤ Real.exp 1 * (2 * M₁_pyr + 1) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [hM_nn]
  refine ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_bottle, δ_uv, c_AF, Λ_YM, G_good,
    mdl₂, T₀, δ4, hC₀, h1_le_M, huv_pos, huv_le1, hc_AF, hΛ, hδ4, hG_meas, ?_, ?_,
    hmid, hcont, hmdl_eq, hmatch, hUrs⟩
  · filter_upwards [hpyr_large] with m hpyr R hR1 huv
    set N_m := twoLoopTorusSide M₁ K m
    by_cases hle : R ≤ R_small
    · have hsm := prsb_smallRadius_annulusCondCentred_exp_le F_sc (β_sc m) hR1 hle hC_pos hC_small
        (hG_meas m R)
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [hM_nn]
    · have hgt : R_small < R := not_le.mp hle
      obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, hρ, hp_pos, hp_neg⟩ := hpyr R hgt huv
      have : NeZero M_c := hMc_nz
      set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
        (pow_nonneg (Nat.cast_nonneg R) 4)
      obtain ⟨hχ_c, hχ_bd, hχ_ext, _⟩ :=
        prsbBottleneckSpanBump4D_laws_and_one_on_half F_sc hε₀ N_m R
      exact (ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid G hs aSeq (β_sc m)
        hsc hR1 hρ (continuous_plaqCubeCellField hs 0) ha
        (fun U ↦ faithful_ballCondExpect_sub_fieldMean_le_two_prsb F_sc (β_sc m) R 0 U)
        hχ_c (fun U ↦ (hχ_bd U).1) (fun U ↦ (hχ_bd U).2) hχ_ext hp_pos hp_neg).2.1
  · filter_upwards [htail_ev] with m htail R hR1 _huv
    set N_m := twoLoopTorusSide M₁ K m
    set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
      (pow_nonneg (Nat.cast_nonneg R) 4)
    have ht_pos : 0 < 1 / (a * 2 + 1) := div_pos zero_lt_one (by linarith [ha])
    obtain ⟨hχ_c, hχ_bd, _, _⟩ :=
      prsbBottleneckSpanBump4D_laws_and_one_on_half F_sc hε₀ N_m R
    have hcompl := ymExpect4D_indicator_compl_softGoodExteriorEvent_le G hs (β_sc m) R 0
      hχ_c (fun U ↦ (hχ_bd U).2) ht_pos
    have hdiv_eq : (R : ℝ) / (1 / (a * 2 + 1)) = (R : ℝ) * (a * 2 + 1) := by
      rw [div_eq_mul_inv, one_div, inv_inv]
    exact (hcompl.trans_eq (by rw [hdiv_eq])).trans (htail R hR1)

/-- **`PRSB1` (`clayCompleteCorrelator_of_root892_pyramid_and_named_statements`).**
    Upgrades Root 941's scoreboard (`SCB2`): derives
    `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`
    directly from `(hstep, Root 892's two BCT5 pyramid bounds at R_small < R, S4, S5, S6, S7)`
    along `dyadicLastColdSchedule`, without requiring `hmgf` on `spanningCutSetGoodEvent4D`. -/
theorem clayCompleteCorrelator_of_root892_pyramid_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ} (hM : 0 < M)
    (hstep : ∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75)
    (hpyr : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
      let β_sc := dyadicLastColdSchedule G L M₀
      ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
        1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
        0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
          let N_m := twoLoopTorusSide M₀ K m
          let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
          let χ := prsbBottleneckSpanBump4D F_sc ε₀ N_m R
          ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
            (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m),
            2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
            iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
              (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
                Real.exp (a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
            iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
              (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
                Real.exp (-a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr)
    (hUrsHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hmidHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hmatchHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hfb3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hU := (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep
  have hβ_top := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU
  refine clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget L
    hfaith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    (dyadicLastColdSchedule_cold G L hM₀)
    (fun K hK_top hKm ↦ ?_)
    (fun K hK_top hKm ↦ latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl F_faith hℓ
      (dyadicLastColdSchedule_pos G L hM₀) hβ_top hK_top hKm
      (dyadicLastColdSchedule_cold G L hM₀)
      (Or.inl (primitiveAtLatticeLimit_of_freeBaseTowerClass L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl F_faith hℓ M₀ hK_top
        (dyadicLastColdSchedule G L M₀) (hfb3B K hK_top hKm))))
  obtain ⟨C_ann₀, M₁_pyr, δ_uv, ε₀, R_small, hC₀, hC_sm, hM_nn, huv, huv1, hε₀, hpyr'⟩ :=
    hpyr K hK_top hKm
  exact uvWindowGoodEvent_of_root892_pyramid_and_named_statements L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ M₀ K hβ_top R_small hC₀ hC_sm
    hM_nn huv huv1 hε₀ hpyr' (hUrsHyp K hK_top hKm) (hmidHyp K hK_top hKm)
    (hmatchHyp K hK_top hKm)

/-- **`PRSB1` (`uvWindow_pyramid_height_le_sub_octave`).**
    Whenever `δ_uv ≤ 16 * ℓ_conf / (2 : ℝ) ^ s_UV` (`s_UV ≤ m`), `M₁ ≤ R'`, and `R` lies in the
    UV window `(R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * 2 ^ m)) ≤ δ_uv / 16`, every pyramid height `r + 1`
    satisfying `2 ^ (r + 1) * (R' + 1) ≤ R + 1` satisfies `r + 1 ≤ m - s_UV`, keeping the coarsest
    bottom rung `j = 0` at least `s_UV` dyadic octaves inside the perturbative UV regime. -/
theorem uvWindow_pyramid_height_le_sub_octave
    {M₁ s_UV m R' R r : ℕ} {ℓ_conf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hM₁ : 0 < M₁) (hMR' : M₁ ≤ R') (hsm : s_UV ≤ m)
    (hδ_cap : δ_uv ≤ 16 * ℓ_conf / (2 : ℝ) ^ s_UV)
    (hwin : (R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m)) ≤ δ_uv / 16)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1) :
    r + 1 ≤ m - s_UV := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s_UV := by positivity
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hR_le : (R : ℝ) ≤ (M₁ : ℝ) * (2 : ℝ) ^ (m - s_UV) := by
    have h1 : (R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m)) ≤
        ℓ_conf / (2 : ℝ) ^ s_UV := by
      have hd16 : δ_uv / 16 ≤ ℓ_conf / (2 : ℝ) ^ s_UV := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
        calc δ_uv ≤ 16 * ℓ_conf / (2 : ℝ) ^ s_UV := hδ_cap
          _ = (ℓ_conf / (2 : ℝ) ^ s_UV) * 16 := by ring
      exact hwin.trans hd16
    have h2 : (R : ℝ) ≤ ((M₁ : ℝ) * (2 : ℝ) ^ m) / (2 : ℝ) ^ s_UV := by
      have hm := mul_le_mul_of_nonneg_right h1
        (div_nonneg (mul_pos hM₁_pos h2m_pos).le hℓ.le)
      have hl : ((R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m))) *
          (((M₁ : ℝ) * (2 : ℝ) ^ m) / ℓ_conf) = (R : ℝ) := by
        field_simp [hℓ.ne', hM₁_pos.ne', h2m_pos.ne']
      have hr : (ℓ_conf / (2 : ℝ) ^ s_UV) * (((M₁ : ℝ) * (2 : ℝ) ^ m) / ℓ_conf) =
          ((M₁ : ℝ) * (2 : ℝ) ^ m) / (2 : ℝ) ^ s_UV := by
        field_simp [hℓ.ne', h2s_pos.ne']
      rwa [hl, hr] at hm
    have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - s_UV) * (2 : ℝ) ^ s_UV := by
      rw [← pow_add, Nat.sub_add_cancel hsm]
    rw [hpow_split] at h2
    have hcancel : ((M₁ : ℝ) * ((2 : ℝ) ^ (m - s_UV) * (2 : ℝ) ^ s_UV)) / (2 : ℝ) ^ s_UV =
        (M₁ : ℝ) * (2 : ℝ) ^ (m - s_UV) := by
      field_simp [h2s_pos.ne']
    rwa [hcancel] at h2
  have hR_nat : R ≤ M₁ * 2 ^ (m - s_UV) := by
    exact_mod_cast hR_le
  by_contra hgt
  have hge : m - s_UV + 1 ≤ r + 1 := by omega
  have hpow_ge : 2 ^ (m - s_UV + 1) ≤ 2 ^ (r + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hge
  have hR'1 : M₁ + 1 ≤ R' + 1 := Nat.add_le_add_right hMR' 1
  have hprod : 2 ^ (m - s_UV + 1) * (M₁ + 1) ≤ 2 ^ (r + 1) * (R' + 1) :=
    Nat.mul_le_mul hpow_ge hR'1
  have hexpand : 2 ^ (m - s_UV + 1) * (M₁ + 1) =
      2 * (M₁ * 2 ^ (m - s_UV)) + 2 * 2 ^ (m - s_UV) := by
    rw [pow_succ]; ring
  have h2pos : 1 ≤ 2 ^ (m - s_UV) := Nat.one_le_pow _ 2 (by decide)
  omega

/-!
## Section 2 (PRSB2): Curved-Reference Chart Mean-Knob Shift, Per-Link Pair-Deficit
   Equipartition, and Chart-Event-to-Remainder-Density Passage
-/

private lemma boxProbExpect_finsetSum_prsb {D : ℕ} {r : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hr : 0 < r) (hW_c : Continuous W) {ι : Type*} (J : Finset ι)
    {g : ι → (Fin D → ℝ) → ℝ} (hg_c : ∀ i ∈ J, Continuous (g i)) :
    boxProbExpect D (-r) r W (fun x ↦ ∑ i ∈ J, g i x) =
      ∑ i ∈ J, boxProbExpect D (-r) r W (g i) := by
  classical
  have hlt : -r < r := by linarith
  induction J using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact boxProbExpect_const hlt hW_c 0
  | @insert k s hk ih =>
      have hk_c : Continuous (g k) := hg_c k (Finset.mem_insert_self k s)
      have hs_c : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg_c i (Finset.mem_insert_of_mem hi)
      have hsum_c : Continuous (fun x ↦ ∑ i ∈ s, g i x) :=
        continuous_finsetSum s fun i hi ↦ hs_c i hi
      have hfn : (fun x ↦ ∑ i ∈ insert k s, g i x) = fun x ↦ g k x + ∑ i ∈ s, g i x :=
        funext fun _ ↦ Finset.sum_insert hk
      have had := boxProbExpect_add (a := -r) (b := r)
        (φ := g k) (ψ := fun x ↦ ∑ i ∈ s, g i x) hW_c hk_c hsum_c
      rw [hfn, had, ih hs_c, Finset.sum_insert hk]

/-- **`PRSB2` (`chartBox_coord_mean_and_secondMoment_le_of_almostEven`).**
    Under any `(c_κ * β)`-strongly midpoint-convex chart negative log-density `W` on `[-r, r]^D`
    with odd asymmetry slope `2 * ℓ_asym`, each coordinate satisfies
    `|E_W[x i]| ≤ ℓ_asym / (c_κ * β)` (vanishing at `ℓ_asym = 0` by parity) and
    `E_W[(x i)^2] ≤ 1 / (c_κ * β) + (ℓ_asym / (c_κ * β))^2`, free of total box dimension `D`. -/
theorem chartBox_coord_mean_and_secondMoment_le_of_almostEven
    {D : ℕ} {r c_κ β ℓ_asym : ℝ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β) (hℓ : 0 ≤ ℓ_asym)
    {W : (Fin D → ℝ) → ℝ} (hW_c : Continuous W)
    (hW_sc : MidConvexOn D (-r) r W (c_κ * β))
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2))
    (i : Fin D) :
    |boxProbExpect D (-r) r W (fun x ↦ x i)| ≤ ℓ_asym / (c_κ * β) ∧
    boxProbExpect D (-r) r W (fun x ↦ (x i) ^ 2) ≤
      1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2 := by
  have hlt : -r < r := by linarith
  have hκ : 0 < c_κ * β := mul_pos hcκ hβ
  have hxi_c : Continuous (fun x : Fin D → ℝ ↦ x i) := continuous_apply i
  have hxi_odd : ∀ x : Fin D → ℝ, (-x) i = -(x i) := fun _ ↦ rfl
  have hxi_lip : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |x i - y i| ≤ (1 : ℝ) * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2) := fun x y _ _ ↦ by
    rw [one_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin D ↦ (x j - y j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hmean := boxProbExpect_oddLinear_le_of_almostEven hr hκ zero_le_one hℓ
    hW_c hxi_c hW_sc hW_asym hxi_odd hxi_lip
  rw [one_mul] at hmean
  have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ zero_le_one hW_c hxi_c
    hW_sc hxi_lip
  have hmean_sq : (boxProbExpect D (-r) r W (fun x ↦ x i)) ^ 2 ≤
      (ℓ_asym / (c_κ * β)) ^ 2 := by
    rw [← sq_abs (boxProbExpect D (-r) r W (fun x ↦ x i))]
    exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
  rw [one_pow] at hvar
  exact ⟨hmean, by linarith⟩

/-- **`PRSB2` (`chartBox_curvedRef_perLink_pairDeficit_le`).**
    For any unitary link-chart map `Q : (Fin D → ℝ) → unitaryGroup (Fin d) ℂ` around a curved
    smooth reference (`Q 0 = 1`) controlled on `[-r, r]^D` by `(C_exp^2 / 2) * ∑_{a ∈ E_e} (x a)^2
    + C_rem * r^4`, the chart-box mean deficit satisfies
    `E_W[d - Re tr(Q x)] ≤ (C_exp^2 / 2) * |E_e| * (1 / (c_κ * β) + (ℓ_asym / (c_κ * β))^2)
     + C_rem * r^4`, so multiplying by `β` cancels `β` in the thermal variance term. -/
theorem chartBox_curvedRef_perLink_pairDeficit_le
    {d D : ℕ} {r c_κ β ℓ_asym C_exp C_rem : ℝ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β) (hℓ : 0 ≤ ℓ_asym)
    {W : (Fin D → ℝ) → ℝ} (hW_c : Continuous W)
    (hW_sc : MidConvexOn D (-r) r W (c_κ * β))
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2))
    (Q : (Fin D → ℝ) → Matrix.unitaryGroup (Fin d) ℂ)
    (hQ_c : Continuous (fun x ↦ (Q x).1))
    (E_e : Finset (Fin D))
    (hQ_quad : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
      (d : ℝ) - (Matrix.trace (Q x).1).re ≤
        (C_exp ^ 2 / 2) * (∑ a ∈ E_e, (x a) ^ 2) + C_rem * r ^ 4) :
    boxProbExpect D (-r) r W (fun x ↦ (d : ℝ) - (Matrix.trace (Q x).1).re) ≤
      (C_exp ^ 2 / 2) * (E_e.card : ℝ) *
        (1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2) + C_rem * r ^ 4 := by
  have hlt : -r < r := by linarith
  have hg_c : Continuous (fun x : Fin D → ℝ ↦ (d : ℝ) - (Matrix.trace (Q x).1).re) :=
    continuous_const.sub (Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hQ_c)))
  have hmaj_c : Continuous (fun x : Fin D → ℝ ↦
      (C_exp ^ 2 / 2) * (∑ a ∈ E_e, (x a) ^ 2) + C_rem * r ^ 4) :=
    (continuous_const.mul (continuous_finsetSum E_e fun a _ ↦ (continuous_apply a).pow 2)).add
      continuous_const
  have hmono := boxProbExpect_mono hlt hW_c hg_c hmaj_c hQ_quad
  have hlin1 := boxProbExpect_add (a := -r) (b := r)
    (φ := fun x ↦ (C_exp ^ 2 / 2) * ∑ a ∈ E_e, (x a) ^ 2)
    (ψ := fun _ ↦ C_rem * r ^ 4) hW_c
    (continuous_const.mul (continuous_finsetSum E_e fun a _ ↦ (continuous_apply a).pow 2))
    continuous_const
  have hlin2 := boxProbExpect_const_mul (D := D) (a := -r) (b := r)
    (φ := fun x ↦ ∑ a ∈ E_e, (x a) ^ 2) hW_c
    (continuous_finsetSum E_e fun a _ ↦ (continuous_apply a).pow 2) (C_exp ^ 2 / 2)
  have hsum := boxProbExpect_finsetSum_prsb hr hW_c E_e
    (g := fun a x ↦ (x a) ^ 2) (fun a _ ↦ (continuous_apply a).pow 2)
  have hconst := boxProbExpect_const hlt hW_c (C_rem * r ^ 4)
  rw [hlin1, hlin2, hsum, hconst] at hmono
  have hterm : ∑ a ∈ E_e, boxProbExpect D (-r) r W (fun x ↦ (x a) ^ 2) ≤
      (E_e.card : ℝ) * (1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2) := by
    calc ∑ a ∈ E_e, boxProbExpect D (-r) r W (fun x ↦ (x a) ^ 2)
        ≤ ∑ _a ∈ E_e, (1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦
            (chartBox_coord_mean_and_secondMoment_le_of_almostEven hr hcκ hβ hℓ
              hW_c hW_sc hW_asym a).2
      _ = (E_e.card : ℝ) * (1 / (c_κ * β) + (ℓ_asym / (c_κ * β)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ C_exp ^ 2 / 2)
  linarith

/-- **`PRSB2` (`restDensity_perLink_le_of_chartEvent_and_collarShare`).**
    Two-event Fubini passage (`16.40`) from a local punctured chart-box event `E_chart` on `L_loc`
    and a good exterior collar event `Gd_ext` on `¬ L_loc` to Root 957's global `restDensity`
    per-link inequality `∫ restDensity * pairDeficit ≤ (η_box + 2 d q_offChart + 2 d q_ext) *
    ∫ restDensity`. -/
theorem restDensity_perLink_le_of_chartEvent_and_collarShare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U W : Link4D Nf → G)
    (L_loc : {e : Subtype S // ¬ touchHole hNf Λ S e} → Prop) [DecidablePred L_loc]
    (e₀ : Link4D Nf)
    {E_chart : Set ({i // L_loc i} → G)} (hEc_m : MeasurableSet E_chart)
    {Gd_ext : Set ({i // ¬ L_loc i} → G)} (hGd_m : MeasurableSet Gd_ext)
    {η_box q_offChart q_ext : ℝ} (hη_nn : 0 ≤ η_box) (hq_off_nn : 0 ≤ q_offChart)
    (hbad_ext :
      ∫ y_ext, Gd_extᶜ.indicator
          (fun z ↦ ∫ y_loc,
            restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, z))
              ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G)) y_ext
        ∂(Measure.pi fun _ : {i // ¬ L_loc i} ↦ probHaar G) ≤
      q_ext * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G))
    (hoff_chart : ∀ y_ext ∈ Gd_ext,
      ∫ y_loc, E_chartᶜ.indicator
          (fun u ↦ restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (u, y_ext))) y_loc
        ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G) ≤
      q_offChart * ∫ y_loc, restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, y_ext))
        ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G))
    (hbox : ∀ y_ext ∈ Gd_ext,
      ∫ y_loc, E_chart.indicator
          (fun u ↦ restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (u, y_ext)) *
            pairDeficit R (W e₀)
              (touchPatch hNf Λ S U
                (holeRestriction hNf Λ S W, glueSplit L_loc (u, y_ext)) e₀)) y_loc
        ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G) ≤
      η_box * ∫ y_loc, restDensity G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, y_ext))
        ∂(Measure.pi fun _ : {i // L_loc i} ↦ probHaar G)) :
    ∫ y, restDensity G R hNf a β Λ S Vc U y *
        pairDeficit R (W e₀) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e₀)
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
    (η_box + 2 * (d : ℝ) * q_offChart + 2 * (d : ℝ) * q_ext) *
      ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  set μ_rest := Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G
  set μ_loc := Measure.pi fun _ : {i // L_loc i} ↦ probHaar G
  set μ_ext := Measure.pi fun _ : {i // ¬ L_loc i} ↦ probHaar G
  set ρ := restDensity G R hNf a β Λ S Vc U
  set f : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ :=
    fun y ↦ pairDeficit R (W e₀) (touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e₀)
  have hρ_c : Continuous ρ := continuous_restDensity G R hNf a β Λ S Vc U
  have hf_c : Continuous f := by
    dsimp only [f]; unfold pairDeficit
    exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_const.mul
      ((continuous_apply e₀).comp ((continuous_touchPatch hNf Λ S U).comp
        (continuous_const.prodMk continuous_id)))))
  have hf_le : ∀ y, f y ≤ 2 * (d : ℝ) := fun y ↦ by
    dsimp only [f]; unfold pairDeficit
    have h := (abs_le.mp (abs_charPlaq_le_dim G R
      ((W e₀)⁻¹ * touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e₀))).1
    linarith
  have hmp : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ G) L_loc)
      μ_rest (μ_loc.prod μ_ext) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) L_loc
  have hF_c : Continuous (fun z : ({i // L_loc i} → G) × ({i // ¬ L_loc i} → G) ↦
      ρ (glueSplit L_loc z) * f (glueSplit L_loc z)) :=
    (hρ_c.comp (continuous_glueSplit L_loc)).mul (hf_c.comp (continuous_glueSplit L_loc))
  have hG_c : Continuous (fun z : ({i // L_loc i} → G) × ({i // ¬ L_loc i} → G) ↦
      ρ (glueSplit L_loc z)) := hρ_c.comp (continuous_glueSplit L_loc)
  have hF_int : Integrable (fun z ↦ ρ (glueSplit L_loc z) * f (glueSplit L_loc z))
      (μ_loc.prod μ_ext) := prsb_integrable_of_continuous_compact hF_c
  have hG_int : Integrable (fun z ↦ ρ (glueSplit L_loc z)) (μ_loc.prod μ_ext) :=
    prsb_integrable_of_continuous_compact hG_c
  have hglue_id : ∀ y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G,
      glueSplit L_loc (MeasurableEquiv.piEquivPiSubtypeProd _ L_loc y) = y := fun y ↦ by
    funext i; unfold glueSplit; by_cases hi : L_loc i <;>
      simp [hi, MeasurableEquiv.piEquivPiSubtypeProd]
  have hrew : ∫ y, ρ y * f y ∂μ_rest =
      ∫ y_ext, (∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
        f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc) ∂μ_ext := by
    have heq : (fun y ↦ ρ y * f y) = fun y ↦
        (fun z ↦ ρ (glueSplit L_loc z) * f (glueSplit L_loc z))
          (MeasurableEquiv.piEquivPiSubtypeProd _ L_loc y) :=
      funext fun y ↦ by dsimp only; rw [hglue_id y]
    rw [heq]
    exact (hmp.integral_comp'
      (fun z ↦ ρ (glueSplit L_loc z) * f (glueSplit L_loc z))).trans
      (MeasureTheory.integral_prod_symm _ hF_int)
  have hZ_rew : ∫ y, ρ y ∂μ_rest =
      ∫ y_ext, (∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc) ∂μ_ext := by
    have heq : ρ = fun y ↦ (fun z ↦ ρ (glueSplit L_loc z))
        (MeasurableEquiv.piEquivPiSubtypeProd _ L_loc y) :=
      funext fun y ↦ by dsimp only; rw [hglue_id y]
    conv_lhs => rw [heq]
    exact (hmp.integral_comp' (fun z ↦ ρ (glueSplit L_loc z))).trans
      (MeasureTheory.integral_prod_symm _ hG_int)
  set Z_loc : ({i // ¬ L_loc i} → G) → ℝ :=
    fun y_ext ↦ ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc
  have hZloc_int : Integrable Z_loc μ_ext := hG_int.integral_prod_right
  set η_tot := η_box + 2 * (d : ℝ) * q_offChart
  have hη_tot_nn : 0 ≤ η_tot := by dsimp only [η_tot]; positivity
  have hloc_good : ∀ y_ext ∈ Gd_ext,
      ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc ≤ η_tot * Z_loc y_ext := by
    intro y_ext hy
    have hslice_F : Integrable (fun y_loc ↦ ρ (glueSplit L_loc (y_loc, y_ext)) *
        f (glueSplit L_loc (y_loc, y_ext))) μ_loc :=
      prsb_integrable_of_continuous_compact (hF_c.comp (continuous_id.prodMk continuous_const))
    have hslice_G : Integrable (fun y_loc ↦ ρ (glueSplit L_loc (y_loc, y_ext))) μ_loc :=
      prsb_integrable_of_continuous_compact (hG_c.comp (continuous_id.prodMk continuous_const))
    have hpt_loc : ∀ y_loc : {i // L_loc i} → G,
        ρ (glueSplit L_loc (y_loc, y_ext)) * f (glueSplit L_loc (y_loc, y_ext)) ≤
          E_chart.indicator (fun u ↦ ρ (glueSplit L_loc (u, y_ext)) *
            f (glueSplit L_loc (u, y_ext))) y_loc +
          (2 * (d : ℝ)) * E_chartᶜ.indicator
            (fun u ↦ ρ (glueSplit L_loc (u, y_ext))) y_loc := fun y_loc ↦ by
      by_cases hc : y_loc ∈ E_chart
      · have hnot : y_loc ∉ E_chartᶜ := fun h ↦ h hc
        rw [Set.indicator_of_mem hc, Set.indicator_of_notMem hnot, mul_zero, add_zero]
      · have hmem : y_loc ∈ E_chartᶜ := hc
        rw [Set.indicator_of_notMem hc, zero_add, Set.indicator_of_mem hmem]
        have hρ_nn := (restDensity_pos G R hNf a β Λ S Vc U (glueSplit L_loc (y_loc, y_ext))).le
        calc ρ (glueSplit L_loc (y_loc, y_ext)) * f (glueSplit L_loc (y_loc, y_ext))
            ≤ ρ (glueSplit L_loc (y_loc, y_ext)) * (2 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (hf_le _) hρ_nn
          _ = (2 * (d : ℝ)) * ρ (glueSplit L_loc (y_loc, y_ext)) := mul_comm _ _
    have hI1 : Integrable (E_chart.indicator fun u ↦ ρ (glueSplit L_loc (u, y_ext)) *
        f (glueSplit L_loc (u, y_ext))) μ_loc := hslice_F.indicator hEc_m
    have hInt2 : Integrable (fun y_loc ↦ (2 * (d : ℝ)) * E_chartᶜ.indicator
        (fun u ↦ ρ (glueSplit L_loc (u, y_ext))) y_loc) μ_loc :=
      (hslice_G.indicator hEc_m.compl).const_mul (2 * (d : ℝ))
    have hm : ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc ≤
        ∫ y_loc, (E_chart.indicator (fun u ↦ ρ (glueSplit L_loc (u, y_ext)) *
            f (glueSplit L_loc (u, y_ext))) y_loc +
          (2 * (d : ℝ)) * E_chartᶜ.indicator
            (fun u ↦ ρ (glueSplit L_loc (u, y_ext))) y_loc) ∂μ_loc :=
      integral_mono hslice_F (hI1.add hInt2) hpt_loc
    have hadd_eq : ∫ y_loc,
          (E_chart.indicator (fun u ↦ ρ (glueSplit L_loc (u, y_ext)) *
              f (glueSplit L_loc (u, y_ext))) y_loc +
            (2 * (d : ℝ)) * E_chartᶜ.indicator
              (fun u ↦ ρ (glueSplit L_loc (u, y_ext))) y_loc) ∂μ_loc =
        (∫ y_loc, E_chart.indicator (fun u ↦ ρ (glueSplit L_loc (u, y_ext)) *
            f (glueSplit L_loc (u, y_ext))) y_loc ∂μ_loc) +
        (2 * (d : ℝ)) * ∫ y_loc, E_chartᶜ.indicator
            (fun u ↦ ρ (glueSplit L_loc (u, y_ext))) y_loc ∂μ_loc := by
      rw [integral_add hI1 hInt2, integral_const_mul]
    rw [hadd_eq] at hm
    have hb1 := hbox y_ext hy
    have hb2 := mul_le_mul_of_nonneg_left (hoff_chart y_ext hy) (by positivity : (0 : ℝ) ≤ 2 * d)
    dsimp only [η_tot, Z_loc] at hb1 hb2 ⊢
    linarith
  have hpt_ext : ∀ y_ext : {i // ¬ L_loc i} → G,
      ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc ≤
        η_tot * Z_loc y_ext + (2 * (d : ℝ)) * Gd_extᶜ.indicator Z_loc y_ext := by
    intro y_ext
    have hZ_nn : 0 ≤ Z_loc y_ext :=
      integral_nonneg fun y_loc ↦ (restDensity_pos G R hNf a β Λ S Vc U _).le
    by_cases hy : y_ext ∈ Gd_ext
    · have hnot : y_ext ∉ Gd_extᶜ := fun hc ↦ hc hy
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact hloc_good y_ext hy
    · have hmem : y_ext ∈ Gd_extᶜ := hy
      rw [Set.indicator_of_mem hmem]
      have hslice_F : Integrable (fun y_loc ↦ ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext))) μ_loc :=
        prsb_integrable_of_continuous_compact (hF_c.comp (continuous_id.prodMk continuous_const))
      have hslice_G : Integrable (fun y_loc ↦ ρ (glueSplit L_loc (y_loc, y_ext))) μ_loc :=
        prsb_integrable_of_continuous_compact (hG_c.comp (continuous_id.prodMk continuous_const))
      have hcrude : ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
            f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc ≤
          (2 * (d : ℝ)) * Z_loc y_ext := by
        calc ∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
              f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc
            ≤ ∫ y_loc, (2 * (d : ℝ)) * ρ (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc :=
              integral_mono hslice_F (hslice_G.const_mul (2 * (d : ℝ))) fun y_loc ↦ by
                have hρ_nn := (restDensity_pos G R hNf a β Λ S Vc U
                  (glueSplit L_loc (y_loc, y_ext))).le
                calc ρ (glueSplit L_loc (y_loc, y_ext)) * f (glueSplit L_loc (y_loc, y_ext))
                    ≤ ρ (glueSplit L_loc (y_loc, y_ext)) * (2 * (d : ℝ)) :=
                      mul_le_mul_of_nonneg_left (hf_le _) hρ_nn
                  _ = (2 * (d : ℝ)) * ρ (glueSplit L_loc (y_loc, y_ext)) := mul_comm _ _
          _ = (2 * (d : ℝ)) * Z_loc y_ext := integral_const_mul _ _
      have hηZ_nn : 0 ≤ η_tot * Z_loc y_ext := mul_nonneg hη_tot_nn hZ_nn
      linarith
  have hI_ind : Integrable (Gd_extᶜ.indicator Z_loc) μ_ext := hZloc_int.indicator hGd_m.compl
  have hmono : ∫ y_ext, (∫ y_loc, ρ (glueSplit L_loc (y_loc, y_ext)) *
          f (glueSplit L_loc (y_loc, y_ext)) ∂μ_loc) ∂μ_ext ≤
        ∫ y_ext, (η_tot * Z_loc y_ext + (2 * (d : ℝ)) * Gd_extᶜ.indicator Z_loc y_ext) ∂μ_ext :=
    integral_mono hF_int.integral_prod_right
      ((hZloc_int.const_mul η_tot).add (hI_ind.const_mul (2 * (d : ℝ)))) hpt_ext
  rw [integral_add (hZloc_int.const_mul η_tot) (hI_ind.const_mul (2 * (d : ℝ))),
    integral_const_mul, integral_const_mul] at hmono
  rw [hrew]
  have hZ_eq : ∫ y_ext, Z_loc y_ext ∂μ_ext = ∫ y, ρ y ∂μ_rest := hZ_rew.symm
  rw [hZ_eq] at hmono
  have hbad2 := mul_le_mul_of_nonneg_left hbad_ext (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
  dsimp only [η_tot] at hmono
  linarith

/-!
## Section 3 (PRSB3): Root 957 Unit-Parameter Asymptotic Budget and Exponential Decay of
   Fixed-Size Connected Bad Pockets
-/

set_option maxHeartbeats 600000 in
-- Root 957 connected-pocket exponent algebraic reduction
/-- **`PRSB3` (`lps4_theta_one_budget_and_q0_exp_decay_of_invBeta_perLink`).**
    Under `O(1)` reference cost `t₀ ≤ T₀_max` and `O(1 / β)` per-link mean deficit
    `η ≤ C_η / β` (`a = a₀ * β`, `0 < a₀`, `0 < δ_f`, `256 * δ_f < δ_w / 2`), Root 957's
    `θ = τ = 1` cell-by-cell budget `C₁_max = 4 * T₀_max + 4 * (24576 + 114688 * a₀) * C_η + 2`
    is independent of `β`, and above an explicit threshold `β_pkt > 0` the fixed-size `k`
    connected-pocket conditional weight of `LPS5` decays exponentially as
    `|Ω_seed| * ((2 K + 1)^8 * exp(-(c_gain * β / 4))) ^ k`. -/
theorem lps4_theta_one_budget_and_q0_exp_decay_of_invBeta_perLink
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a₀ δ_f δ_w T₀_max C_η : ℝ}
    (ha₀ : 0 < a₀) (hδf : 0 < δ_f) (hgap_strict : 256 * δ_f < δ_w)
    (_hT₀ : 0 ≤ T₀_max) (_hCη : 0 ≤ C_η) :
    let c_gain := min δ_f (a₀ * (δ_w / 2 - 128 * δ_f))
    let C₁_max := 4 * T₀_max + 4 * ((24576 + 114688 * a₀) * C_η) + 2
    0 < c_gain ∧
    ∃ β_pkt : ℝ, 0 < β_pkt ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β t₀ η : ℝ} (_hβ : β_pkt ≤ β) (_ht₀ : t₀ ≤ T₀_max) (_hη0 : 0 ≤ η)
        (_hη : η ≤ C_η / β)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (Vc : Link4D Nc → G) (U : Link4D Nf → G)
        (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {k : ℕ} (_hk : 1 ≤ k),
        PocketPerLinkMeanDistanceAtSizeHyp L hNf (a₀ * β) β S Vc U K Ω_seed k t₀ η →
        2 * ((1 + 1) * t₀ + (1 + 1) * ((24576 * β + 114688 * (a₀ * β)) * η) + 1) ≤ C₁_max ∧
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a₀ * β) β S
            ((existsConnectedBadPocketSection
              (fun z ↦ {U' : Link4D Nf → G |
                (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
              K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
          (Ω_seed.card : ℝ) *
            ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * Real.exp (-(c_gain * β / 4))) ^ k := by
  intro c_gain C₁_max
  have hcg_pos : 0 < c_gain := by
    dsimp only [c_gain]
    refine lt_min hδf (mul_pos ha₀ (by linarith))
  have hd_ge1 : 1 ≤ L.repDim := le_trans (by decide : 1 ≤ 2) L.carrier.two_le_dim
  set ε : ℝ := c_gain / (8 * (6144 + 896 * a₀))
  have hε_pos : 0 < ε := by
    dsimp only [ε]; positivity
  set M : ℕ := Nat.ceil (2 * (L.repDim : ℝ) / Real.sqrt ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hM_gt : 2 * (L.repDim : ℝ) / Real.sqrt ε < (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [Nat.le_ceil (2 * (L.repDim : ℝ) / Real.sqrt ε)]
    have hmul : 2 * (L.repDim : ℝ) < Real.sqrt ε * (M : ℝ) := by
      have h1 := (div_lt_iff₀ hsqrt_pos).mp hM_gt
      linarith
    have hsq := pow_lt_pow_left₀ hmul (by positivity) (by decide : 2 ≠ 0)
    calc 4 * (L.repDim : ℝ) ^ 2
        = (2 * (L.repDim : ℝ)) ^ 2 := by ring
      _ < (Real.sqrt ε * (M : ℝ)) ^ 2 := hsq
      _ = (Real.sqrt ε) ^ 2 * (M : ℝ) ^ 2 := by ring
      _ = ε * (M : ℝ) ^ 2 := by rw [Real.sq_sqrt hε_pos.le]
  set E_deg : ℕ := 8 * (L.repDim * (L.repDim * 2))
  set C_const : ℝ :=
    Real.log 2 + 8 +
      (E_deg : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) +
      (128 * (L.repDim * (L.repDim * 2)) : ℝ) * Real.log (M : ℝ) +
      2 * C₁_max
  set β_pkt : ℝ :=
    max 1 (max ((4 / c_gain) * (|C_const| + 1))
      (((8 * (E_deg : ℝ) / c_gain) ^ 2) + 1))
  have hβpkt_pos : 0 < β_pkt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hcg_pos, β_pkt, hβpkt_pos, ?_⟩
  intro Nc Nf _ _ hNf β t₀ η hβ ht₀ hη0 hη S _ Vc U K Ω_seed k hk hPL
  have hβ_ge1 : 1 ≤ β := (le_max_left 1 _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
  have hC1_le :
      2 * ((1 + 1) * t₀ + (1 + 1) * ((24576 * β + 114688 * (a₀ * β)) * η) + 1) ≤ C₁_max := by
    have hη_mul : (24576 * β + 114688 * (a₀ * β)) * η ≤ (24576 + 114688 * a₀) * C_η := by
      have hfac : 24576 * β + 114688 * (a₀ * β) = (24576 + 114688 * a₀) * β := by ring
      rw [hfac]
      calc ((24576 + 114688 * a₀) * β) * η
          ≤ ((24576 + 114688 * a₀) * β) * (C_η / β) :=
            mul_le_mul_of_nonneg_left hη (by positivity)
        _ = (24576 + 114688 * a₀) * C_η := by field_simp [hβ_pos.ne']
    dsimp only [C₁_max]
    linarith
  refine ⟨hC1_le, ?_⟩
  have hlps := stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize
    L hNf (mul_nonneg ha₀.le hβ_pos.le) hβ_pos.le hδf.le hgap_strict.le hM_pos hMε
    (θ := 1) (τ := 1) zero_lt_one (mul_one 1) S Vc U K Ω_seed hη0 zero_lt_one hC1_le hk hPL
  refine hlps.trans ?_
  set q_full : ℝ := 2 *
    ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
      Real.exp ((1 + 1) * ((16 * β * 384 + 112 * (a₀ * β) * 8) * ε) + (1 + 1) * C₁_max -
        min (β * δ_f) ((a₀ * β) * (δ_w / 2 - 128 * δ_f))) *
      ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)
  have hq_pos : 0 < q_full := by dsimp only [q_full]; positivity
  have hq_le : q_full ≤ Real.exp (-(c_gain * β / 4)) := by
    rw [← Real.log_le_iff_le_exp hq_pos]
    have h1a : 1 + a₀ * β ≤ (1 + a₀) * β := by nlinarith [hβ_ge1, ha₀]
    have hbase_pos : 0 < 4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β) := by positivity
    have hbase_le : 4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β) ≤
        (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) * β := by
      have hm := mul_le_mul_of_nonneg_left h1a (by positivity : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 3)
      linarith
    have hmin_eq : min (β * δ_f) ((a₀ * β) * (δ_w / 2 - 128 * δ_f)) = β * c_gain := by
      dsimp only [c_gain]
      have hrw : (a₀ * β) * (δ_w / 2 - 128 * δ_f) = β * (a₀ * (δ_w / 2 - 128 * δ_f)) := by ring
      rw [hrw, ← mul_min_of_nonneg _ _ hβ_pos.le]
    have heps_eq : (1 + 1) * ((16 * β * 384 + 112 * (a₀ * β) * 8) * ε) =
        (c_gain * β) / 4 := by
      dsimp only [ε]
      have hne : (6144 + 896 * a₀ : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hlog_q : Real.log q_full ≤
        C_const + (E_deg : ℝ) * Real.log β - (3 / 4 : ℝ) * (c_gain * β) := by
      dsimp only [q_full]
      rw [Real.log_mul two_ne_zero (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp, Real.log_pow, Real.log_pow,
        hmin_eq, heps_eq]
      have hlog_b : Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) ≤
          Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) + Real.log β := by
        calc Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β))
            ≤ Real.log ((4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) * β) :=
              Real.log_le_log hbase_pos hbase_le
          _ = Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) + Real.log β :=
              Real.log_mul (by positivity) hβ_pos.ne'
      have hEd : (8 : ℝ) * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2)) = (E_deg : ℝ) := by
        dsimp only [E_deg]; push_cast; ring
      have hE_mul := mul_le_mul_of_nonneg_left hlog_b (Nat.cast_nonneg E_deg)
      dsimp only [C_const]
      push_cast
      have hdist1 : (8 : ℝ) * (1 + (L.repDim : ℝ) * ((L.repDim : ℝ) * 2) *
            Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β))) =
          8 + (E_deg : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) := by
        calc (8 : ℝ) * (1 + (L.repDim : ℝ) * ((L.repDim : ℝ) * 2) *
              Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)))
            = 8 + ((8 : ℝ) * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2))) *
                Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) := by ring
          _ = 8 + (E_deg : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) := by rw [hEd]
      have hdist2 : (128 : ℝ) * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2) * Real.log (M : ℝ)) =
          128 * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2)) * Real.log (M : ℝ) := by ring
      rw [hdist1, hdist2]
      linarith
    -- Bound `(E_deg : ℝ) * Real.log β ≤ (c_gain * β) / 4` and `C_const ≤ (c_gain * β) / 4`
    have hlog_sqrt : Real.log β ≤ 2 * Real.sqrt β := by
      have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
      have hle := Real.log_le_sub_one_of_pos hs_pos
      have hlog_sq : Real.log (Real.sqrt β) = Real.log β / 2 := by
        have h2 : Real.log ((Real.sqrt β) ^ 2) = 2 * Real.log (Real.sqrt β) :=
          Real.log_pow (Real.sqrt β) 2
        rw [Real.sq_sqrt hβ_pos.le] at h2
        linarith
      linarith
    have hβ_ge3 : (8 * (E_deg : ℝ) / c_gain) ^ 2 ≤ β := by
      have hm := (le_max_right _ _).trans ((le_max_right 1 _).trans hβ)
      linarith
    have hsqrt_ge : 8 * (E_deg : ℝ) / c_gain ≤ Real.sqrt β := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * (E_deg : ℝ) / c_gain)]
      exact Real.sqrt_le_sqrt hβ_ge3
    have hElog_le : (E_deg : ℝ) * Real.log β ≤ (c_gain * β) / 4 := by
      have h1 : 8 * (E_deg : ℝ) * Real.sqrt β ≤ c_gain * β := by
        have hm := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hcg_pos).mp hsqrt_ge) (Real.sqrt_nonneg β)
        calc 8 * (E_deg : ℝ) * Real.sqrt β
            ≤ (Real.sqrt β * c_gain) * Real.sqrt β := by linarith
          _ = c_gain * (Real.sqrt β) ^ 2 := by ring
          _ = c_gain * β := by rw [Real.sq_sqrt hβ_pos.le]
      have h2 := mul_le_mul_of_nonneg_left hlog_sqrt (Nat.cast_nonneg E_deg)
      linarith
    have hC_le : C_const ≤ (c_gain * β) / 4 := by
      have hβ_ge2 : (4 / c_gain) * (|C_const| + 1) ≤ β :=
        (le_max_left _ _).trans ((le_max_right 1 _).trans hβ)
      have hm := mul_le_mul_of_nonneg_left hβ_ge2 hcg_pos.le
      have hc_abs : C_const ≤ |C_const| := le_abs_self C_const
      have hcancel : c_gain * ((4 / c_gain) * (|C_const| + 1)) = 4 * (|C_const| + 1) := by
        field_simp [hcg_pos.ne']
      rw [hcancel] at hm
      linarith
    linarith
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg _)

end

end Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D
