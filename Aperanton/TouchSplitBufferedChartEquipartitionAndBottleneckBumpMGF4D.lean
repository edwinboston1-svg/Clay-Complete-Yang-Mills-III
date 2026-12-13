/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TouchSplitPocketWeightByRemovalInequality4D
import Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Dynamic-Programming Bottleneck Spanning-Cut-Set Bump, Collar-Split Touch-Split Equipartition,
# Maximal Clean-Collar Pocket Sum, and Small-Radius + Pyramid UV-Window MGF Synthesis

## What this file proves

* TBCE1 (`siteRoughRamp4D`, `bottleneckReachDP`, `bottleneckSpanBump4D`,
  `bottleneckSpanBump4D_laws`, `bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le`):
  constructs the continuous dynamic-programming bottleneck spanning-cut-set bump across the
  outer annulus from twice radius plus two to four times radius plus four, proving unit range,
  exact exterior link locality outside the inner ball link set, unit value on the half-threshold
  spanning-cut-set good event, zero value off the full-threshold spanning-cut-set good event,
  and torus-volume-free exponential complement decay along every divergent coupling schedule.
* TBCE2 (`restWeight_gluingCost_le_of_collarSplit`,
  `touchSplit_stepSetCondExpect_indicator_mul_le`):
  splits the non-touching remainder link space of Root 944 into a local collar subset and an
  exterior remainder via product Haar Fubini equivalence, reducing Root 944's global remainder
  gluing-cost inequality to the local collar conditional mean at fixed clean outer collar links,
  and bounds the one-rung conditional weight of any bad-cell event multiplied by an off-touch
  collar indicator independently of slice size.
* TBCE3 (`exists_maximal_stepConnected_badPocket_of_no_escape`, `outerCollarGoodIndicator`,
  `outerCollarGoodIndicator_congr_off_touch`,
  `wideSlice_nonEscaping_cellBad_stepSetCondExpect_le`):
  proves that every bad cell whose step-connected bad component stays inside a finite core has
  a maximal step-connected bad pocket surrounded by a clean exterior step-collar, proves that
  the outer collar goodness indicator off the three-collar of the pocket reads zero fine links
  touching the pocket's two-collar, and sums Root 944's touch-split bound over Root 878's
  connected-pocket family to obtain a slice-size-free single-cell bad weight.
* TBCE4 (`smallRadius_annulusCondCentred_exp_le`,
  `bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid`):
  discharges the ultraviolet-window exponential moment bound directly at bounded lattice radii
  without a pyramid and combines `bottleneckSpanBump4D` with Root 892's pyramid theorem across
  all positive window radii to produce both the exponential-moment and exponentially decaying
  complement-tail clauses on the soft good exterior event.

## Domain of the theorems

Sections 1 and 4 hold for all compact connected simple Lie groups and faithful gauge carriers
across arbitrary four-dimensional periodic cubes and divergent schedules. Sections 2 and 3 hold
for all compact second-countable topological groups with normalized Haar measure and continuous
unitary representations of positive dimension across all doubled four-dimensional tori and
arbitrary decidable fine-link slices.
GRADE AT ENTRY (2026-12-08, the desk; root 965; the text read has the digest
2477505943 104884).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the cubes of the two-loop torus tower along
a schedule, the spanning-cut-set event at two thresholds, root 892's soft good exterior
event and its pyramid theorem, the annulus mean annulusCondCentred of the cell field, the
ladder's expectation iterTowerExpect4D with the conditional mean over the pyramid
pyrCondExpect; the touch split of root 944 (restWeight, gluingCost, touchHole), the one-rung
conditional mean stepSetCondExpect over a set of fine links, the bad cells at a pair of
thresholds, the connected pockets of root 878.

WHAT IT PROVES.
(1) siteRoughRamp4D, bottleneckReachDP, bottleneckSpanBump4D, bottleneckSpanBump4D_laws,
    bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le: A CONTINUOUS CUTOFF FOR THE
    SPANNING-CUT-SET EVENT. A function of the fine field with values in [0, 1], continuous,
    reading only the links outside the ball of radius R, equal to 1 where no path of sites
    rough at eps_0 / 2 crosses the annulus from 2 (R + 1) to 4 (R + 1), and equal to 0 where a
    path of sites rough at eps_0 crosses it (a reachability value computed step by step, with
    a horizon free of the side of the torus). Along every schedule that tends to infinity:
    R ((2 a + 1)) times Wilson's mean of 1 minus the cutoff, a = (c_R C_ann0)^(-1) R^4, is at
    most C_lf e^(-kappaBanachUV R) for every R >= 1, eventually, free of the side.
(2) restWeight_gluingCost_le_of_collarSplit, touchSplit_stepSetCondExpect_indicator_mul_le:
    THE MEAN OF THE GLUING COST FROM A LOCAL COLLAR. FROM a factorization of root 944's weight
    of the rest into a factor of the collar links and the far links times a factor of the far
    links, and the inequality (inner integral of the first factor times the gluing cost at
    most cbar times the inner integral of the first factor) at every value of the far links:
    root 944's inequality on the whole rest. FROM that inequality with a measurable function
    g with values in [0, 1] that does not read the links touching the region: the one-rung
    mean of g on the event that every cell of B is bad is at most CK^|active|
    exp((1 + tau)(16 beta |touch| + 112 a |active|) eps + (1 + theta) cbar - |B| min(beta
    delta_f, a (delta_w / 2 - 128 delta_f))) (M^(2 d^2))^|hole|, free of the size of the set.
(3) exists_maximal_stepConnected_badPocket_of_no_escape, outerCollarGoodIndicator,
    outerCollarGoodIndicator_congr_off_touch,
    wideSlice_nonEscaping_cellBad_stepSetCondExpect_le: THE SUM OVER THE CLOSED POCKETS WITH
    A CLEAN OUTER COLLAR. A bad cell whose connected sets of bad cells stay inside a core has
    a connected pocket of bad cells through it whose K-collar holds no bad cell. The
    indicator that every cell at distance 4 to K from a pocket is good is measurable, has
    values in [0, 1] and does not read the links touching the 2-collar of the pocket. FROM
    hpocket (for every connected pocket B through z_0 inside the core, the one-rung mean of
    that indicator on the event that every cell of B is bad is at most q^|B|) and
    (2K + 1)^8 q <= 1/2: the one-rung mean of the event that z_0 is bad and no connected set
    of bad cells through it leaves the core is at most 2 (2K + 1)^8 q.
(4) smallRadius_annulusCondCentred_exp_le,
    bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid: S3 FROM THE TWO BOUNDS
    ON THE LADDER AT LARGE RADII. For 1 <= R <= R_small and 2 R_small^4 / c_R <= C_ann0 the
    function exp((c_R C_ann0)^(-1) R^4 |annulus mean|) is at most e at every configuration
    (the annulus mean is at most 2 in absolute value), so its mean on every event is at most
    e at every dial value. Along a schedule that tends to infinity: FROM hpyr_large
    (eventually, for every R above R_small in the window, a ladder of r + 1 rungs over a
    coarse cube with 2^(r+1) (R' + 1) <= R + 1 on which the two exponential moments of the
    cutoff times exp(+a and -a times the centred conditional mean over the pyramid) are at
    most M_pyr): a family of measurable good events (the soft good exterior events of the
    cutoff) on which the mean of exp(a |annulus mean|) is at most e (2 M_pyr + 1) for every
    R of the window, and whose complements weigh at most C_lf e^(-kappaBanachUV R) at every
    R >= 1.

HOW IT MEETS THE OTHER ROOTS. (4) is the passage from root 892 to the first two clauses of
root 883's short-distance bundle with a good event (the bound of the exponential moment and
the tail of the complement): the statement S3 of the finish line, in the form with a family
of good events, is reached FROM hpyr_large alone, and the small radii need no ladder. So
what S3 asks of the rung theorem is hpyr_large: the two bounds on the ladder for the radii
above R_small. Root 961 states S3 on the spanning-cut-set event itself; the weld of the
finish line with S3 in the form of (4) goes through root 883's bundle and is the next weld
on this line. (2) and (3) are a further form of part (c) (the closed pockets with a clean
outer collar and the mean of the gluing cost from a local collar): their hypotheses hcol_eq
and hpocket are the local mean of the gluing cost, the statement that roots 956 and 957 ask
link by link. (1) has no hypothesis: the cutoff and its tail are in the library for every
carrier.

ITS STRENGTH. (1), the first three statements of (3) and the first statement of (4) have no
hypothesis beyond the ones they name; (1) and (4) bind Wilson's weight. The first statement
of (2) takes the factorization and hcol_eq, the second takes hcost, the last of (3) takes
hpocket, and the last of (4) takes hpyr_large; no statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1), (4): every compact second countable Hausdorff group with a
faithful carrier, every cube, every schedule that tends to infinity, eps_0 > 0, C_ann0 >= 1.
(2), (3): every compact second countable Hausdorff group with a continuous unitary
representation of dimension d >= 1, every doubled 4D torus, every decidable set of fine
links.

THE CONTROL WORKS: the false claim (the cutoff is 0 at the flat configuration of SU(2) on
the cube of side 16 at R = 1, eps_0 = 1; the module's laws give 1) is rejected with a type
mismatch at the claim, LEAN_RC=1, in the control run here with the value 1 PROVED from the
module's laws before the claim is compared (records in unify/agy/land/ctl_r965). The control
as staged at 22:40 (a copy and its record are kept in the same folder) takes the value 1 as
a hypothesis of its own and is rejected the same way. Every one of the thirteen names of the
module's header is a declaration of the module; its probe has sixteen axiom statements,
every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

noncomputable section

local instance tbceTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1 (TBCE1): Dynamic-Programming Bottleneck Spanning-Cut-Set Bump and
   Torus-Volume-Free Pyramid Complement Tail
-/

/-- **`TBCE1` (`siteRoughRamp4D`).**
    Continuous `[0, 1]` site roughness ramp on `cube4 M'`: vanishes when every positive plaquette
    at `x` has deficit `< ε₀ / 2` and equals `1` when some positive plaquette at `x` has deficit
    `≥ ε₀`. -/
def siteRoughRamp4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M' : ℕ}
    (U : Link4D (cube4 M') → G) (x : Site4D (cube4 M')) : ℝ :=
  min (1 : ℝ) (∑ pl : PlaqPlane4D,
    max (0 : ℝ) ((((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl))) - ε₀ / 2) / (ε₀ / 2)))

/-- **`TBCE1` (`bottleneckReachDP`).**
    Dynamic-programming reachability value across the outer annulus
    `2 * (R + 1) ≤ torusInfDist M' 0 x ≤ 4 * (R + 1)` after `k` nearest-neighbor `ℓ∞` steps. -/
def bottleneckReachDP {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M' R : ℕ) [NeZero M'] :
    ℕ → (Link4D (cube4 M') → G) → Site4D (cube4 M') → ℝ
  | 0, U, x =>
      if torusInfDist M' 0 x = 2 * (R + 1) then siteRoughRamp4D F ε₀ U x else 0
  | k + 1, U, x =>
      if 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1) then
        max (bottleneckReachDP F ε₀ M' R k U x)
          (min (siteRoughRamp4D F ε₀ U x)
            (∑ y ∈ Finset.univ.filter (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
              bottleneckReachDP F ε₀ M' R k U y))
      else 0

/-- **`TBCE1` (`bottleneckSpanBump4D`).**
    Continuous `[0, 1]` exterior bottleneck bump across `[2 * (R + 1), 4 * (R + 1)]`, with
    dynamic-programming horizon `(8 * (R + 1) + 1) ^ 4` independent of torus side `M'`. -/
def bottleneckSpanBump4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M' R : ℕ) [NeZero M']
    (U : Link4D (cube4 M') → G) : ℝ :=
  max (0 : ℝ) (1 - ∑ x ∈ Finset.univ.filter
      (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
    bottleneckReachDP F ε₀ M' R ((8 * (R + 1) + 1) ^ 4) U x)

private lemma continuous_plaquetteHolonomy4D_tbce (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Continuous (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

private lemma siteRoughRamp4D_props {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {M' : ℕ} (x : Site4D (cube4 M')) :
    Continuous (fun U : Link4D (cube4 M') → G ↦ siteRoughRamp4D F ε₀ U x) ∧
    (∀ U, 0 ≤ siteRoughRamp4D F ε₀ U x ∧ siteRoughRamp4D F ε₀ U x ≤ 1) ∧
    (∀ U, 0 < siteRoughRamp4D F ε₀ U x → isRoughSite4D F (ε₀ / 2) U x) ∧
    (∀ U, isRoughSite4D F ε₀ U x → siteRoughRamp4D F ε₀ U x = 1) := by
  have hs : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  refine ⟨continuous_const.min (continuous_finsetSum _ fun pl _ ↦
      continuous_const.max
        (((continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D_tbce G (x, pl)))).sub
          continuous_const).div_const _)),
    fun U ↦ ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _),
      min_le_left _ _⟩,
    fun U hpos ↦ ?_,
    fun U ⟨pl₀, hpl₀⟩ ↦ ?_⟩
  · by_contra hnot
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
    unfold siteRoughRamp4D at hpos
    rw [hsum0, min_eq_right zero_le_one] at hpos
    exact lt_irrefl 0 hpos
  · unfold siteRoughRamp4D
    refine min_eq_left ?_
    have h1 : (1 : ℝ) ≤ max (0 : ℝ)
        ((((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl₀))) - ε₀ / 2) / (ε₀ / 2)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < ε₀ / 2)]
      linarith
    exact h1.trans (Finset.single_le_sum
      (f := fun pl : PlaqPlane4D ↦ max (0 : ℝ)
        ((((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pl))) - ε₀ / 2) / (ε₀ / 2)))
      (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ pl₀))

private lemma siteRoughRamp4D_congr_outside_ball {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M' R : ℕ} [NeZero M']
    {x : Site4D (cube4 M')} (hx : 2 * (R + 1) ≤ torusInfDist M' 0 x)
    {U₁ U₂ : Link4D (cube4 M') → G}
    (hext : ∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) :
    siteRoughRamp4D F ε₀ U₁ x = siteRoughRamp4D F ε₀ U₂ x := by
  have hx_ge : 2 * (R + 1) ≤ siteInfDist (0 : Site4D (cube4 M')) x := by
    rwa [siteInfDist_cube4]
  have hsh_out2 : ∀ μ ν : Fin 4, ¬ ballLinkPred M' R 0 (shiftSite4D x μ, ν) := by
    intro μ ν hball
    unfold ballLinkPred at hball
    dsimp only at hball
    rw [← siteInfDist_cube4] at hball
    have htri := siteInfDist_triangle (0 : Site4D (cube4 M')) (shiftSite4D x μ) x
    rw [siteInfDist_symm (shiftSite4D x μ) x] at htri
    have h1 := siteInfDist_shiftSite4D_le_one x μ
    omega
  have hx_out : ∀ ν : Fin 4, ¬ ballLinkPred M' R 0 (x, ν) := fun ν hball ↦ by
    unfold ballLinkPred at hball
    dsimp only at hball
    omega
  unfold siteRoughRamp4D
  congr 1
  refine Finset.sum_congr rfl fun pl _ ↦ ?_
  have hhol : plaquetteHolonomy4D U₁ (x, pl) = plaquetteHolonomy4D U₂ (x, pl) := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hext _ (hx_out pl.1.1), hext _ (hsh_out2 pl.1.1 pl.1.2),
      hext _ (hsh_out2 pl.1.2 pl.1.1), hext _ (hx_out pl.1.2)]
  rw [hhol]

private lemma bottleneckReachDP_cont_nonneg_mono_congr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] :
    ∀ k : ℕ,
      (∀ x : Site4D (cube4 M'), Continuous (fun U ↦ bottleneckReachDP F ε₀ M' R k U x)) ∧
      (∀ U x, 0 ≤ bottleneckReachDP F ε₀ M' R k U x ∧ bottleneckReachDP F ε₀ M' R k U x ≤ 1) ∧
      (∀ U x, bottleneckReachDP F ε₀ M' R k U x ≤ bottleneckReachDP F ε₀ M' R (k + 1) U x) ∧
      (∀ {U₁ U₂ : Link4D (cube4 M') → G},
        (∀ e, ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) →
        ∀ x, bottleneckReachDP F ε₀ M' R k U₁ x = bottleneckReachDP F ε₀ M' R k U₂ x)
  | 0 => by
      refine ⟨fun x ↦ ?_, fun U x ↦ ?_, fun U x ↦ ?_, fun {U₁ U₂} hext x ↦ ?_⟩
      · simp only [bottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · simp only [h, ↓reduceIte]; exact (siteRoughRamp4D_props F hε₀ x).1
        · simp only [h, ↓reduceIte]; exact continuous_const
      · simp only [bottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · simp only [h, ↓reduceIte]; exact (siteRoughRamp4D_props F hε₀ x).2.1 U
        · simp only [h, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
      · simp only [bottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · have hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧
              torusInfDist M' 0 x ≤ 4 * (R + 1) := ⟨by omega, by omega⟩
          simp only [hband, and_self, ↓reduceIte]
          simp only [h, ↓reduceIte]
          exact le_max_left _ _
        · simp only [h, ↓reduceIte]
          by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
          · simp only [hband, and_self, ↓reduceIte]; exact le_max_left _ _
          · simp only [hband, ↓reduceIte]; exact le_rfl
      · simp only [bottleneckReachDP]
        by_cases h : torusInfDist M' 0 x = 2 * (R + 1)
        · simp only [h, ↓reduceIte]
          exact siteRoughRamp4D_congr_outside_ball F ε₀ (by omega) hext
        · simp only [h, ↓reduceIte]
  | k + 1 => by
      obtain ⟨hcont_k, hbd_k, _, hcongr_k⟩ :=
        bottleneckReachDP_cont_nonneg_mono_congr F hε₀ M' R k
      refine ⟨fun x ↦ ?_, fun U x ↦ ?_, fun U x ↦ ?_, fun {U₁ U₂} hext x ↦ ?_⟩
      · simp only [bottleneckReachDP]
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]
          exact (hcont_k x).max ((siteRoughRamp4D_props F hε₀ x).1.min
            (continuous_finsetSum _ fun y _ ↦ hcont_k y))
        · simp only [hband, ↓reduceIte]; exact continuous_const
      · simp only [bottleneckReachDP]
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]
          have h0 := (hbd_k U x).1
          have h1 := (hbd_k U x).2
          have hr1 := ((siteRoughRamp4D_props F hε₀ x).2.1 U).2
          exact ⟨le_trans h0 (le_max_left _ _),
            max_le h1 ((min_le_left _ _).trans hr1)⟩
        · simp only [hband, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
      · conv_rhs => unfold bottleneckReachDP
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]; exact le_max_left _ _
        · unfold bottleneckReachDP; simp only [hband, ↓reduceIte]; exact le_rfl
      · simp only [bottleneckReachDP]
        by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
        · simp only [hband, and_self, ↓reduceIte]
          rw [hcongr_k hext x, siteRoughRamp4D_congr_outside_ball F ε₀ hband.1 hext]
          congr 2
          exact Finset.sum_congr rfl fun y _ ↦ hcongr_k hext y
        · simp only [hband, ↓reduceIte]

private lemma isLInfPath4D_snoc_tbce {M' : ℕ} {γ : List (Site4D (cube4 M'))}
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
  · have hpos : 0 < γ.length := List.length_pos_iff.mpr hne
    have h1 : (γ ++ [x])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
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

private lemma exists_roughPath_of_bottleneckReachDP_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] (U : Link4D (cube4 M') → G) :
    ∀ (k : ℕ) (x : Site4D (cube4 M')),
      0 < bottleneckReachDP F ε₀ M' R k U x →
      ∃ (γ : List (Site4D (cube4 M'))) (hne : γ ≠ []),
        IsLInfPath4D M' γ ∧
        (∀ z ∈ γ, isRoughSite4D F (ε₀ / 2) U z ∧
          2 * (R + 1) ≤ torusInfDist M' 0 z ∧ torusInfDist M' 0 z ≤ 4 * (R + 1)) ∧
        torusInfDist M' 0 (γ.head hne) = 2 * (R + 1) ∧
        γ.getLast hne = x
  | 0, x, hpos => by
      simp only [bottleneckReachDP] at hpos
      by_cases hd : torusInfDist M' 0 x = 2 * (R + 1)
      · simp only [hd, ↓reduceIte] at hpos
        have hrough := (siteRoughRamp4D_props F hε₀ x).2.2.1 U hpos
        refine ⟨[x], List.cons_ne_nil _ _, fun i hi ↦ by simp at hi, fun z hz ↦ ?_, hd, rfl⟩
        simp only [List.mem_singleton] at hz
        subst hz
        exact ⟨hrough, by omega, by omega⟩
      · simp only [hd, ↓reduceIte] at hpos
        exact absurd hpos (lt_irrefl 0)
  | k + 1, x, hpos => by
      simp only [bottleneckReachDP] at hpos
      by_cases hband : 2 * (R + 1) ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 4 * (R + 1)
      · simp only [hband, and_self, ↓reduceIte] at hpos
        rcases lt_max_iff.mp hpos with hk_pos | hmin_pos
        · exact exists_roughPath_of_bottleneckReachDP_pos F hε₀ M' R U k x hk_pos
        · have hramp_pos : 0 < siteRoughRamp4D F ε₀ U x :=
            lt_of_lt_of_le hmin_pos (min_le_left _ _)
          have hsum_pos : 0 < ∑ y ∈ Finset.univ.filter
              (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
              bottleneckReachDP F ε₀ M' R k U y :=
            lt_of_lt_of_le hmin_pos (min_le_right _ _)
          have hex_y : ∃ y ∈ Finset.univ.filter
              (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
              0 < bottleneckReachDP F ε₀ M' R k U y := by
            by_contra hall
            have h0 : (∑ y ∈ Finset.univ.filter
                (fun y : Site4D (cube4 M') ↦ torusInfDist M' y x ≤ 1),
                bottleneckReachDP F ε₀ M' R k U y) = 0 := by
              refine Finset.sum_eq_zero fun y hy ↦ ?_
              have hle0 : bottleneckReachDP F ε₀ M' R k U y ≤ 0 :=
                not_lt.mp fun hp ↦ hall ⟨y, hy, hp⟩
              have hge0 := ((bottleneckReachDP_cont_nonneg_mono_congr F hε₀ M' R k).2.1 U y).1
              linarith
            linarith
          obtain ⟨y, hy_mem, hy_pos⟩ := hex_y
          have hyx : torusInfDist M' y x ≤ 1 := (Finset.mem_filter.mp hy_mem).2
          obtain ⟨γ, hne, hpath, hnodes, hhead, hlast⟩ :=
            exists_roughPath_of_bottleneckReachDP_pos F hε₀ M' R U k y hy_pos
          have hne' : γ ++ [x] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [x]
          have hrough_x := (siteRoughRamp4D_props F hε₀ x).2.2.1 U hramp_pos
          refine ⟨γ ++ [x], hne',
            isLInfPath4D_snoc_tbce hne hpath (hlast.symm ▸ hyx),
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

private lemma exists_nodup_spanning_tbce {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) {M' r₀ : ℕ}
    {U : Link4D (cube4 M') → G} {γ₀ : List (Site4D (cube4 M'))}
    (hγ₀ : IsSpanningRoughPath4D F ε₀ M' r₀ U γ₀) :
    ∃ γ : List (Site4D (cube4 M')), γ.Nodup ∧ IsSpanningRoughPath4D F ε₀ M' r₀ U γ := by
  classical
  have haux : ∀ n : ℕ, ∀ γ : List (Site4D (cube4 M')), γ.length ≤ n →
      IsSpanningRoughPath4D F ε₀ M' r₀ U γ →
      ∃ γ' : List (Site4D (cube4 M')), γ'.Nodup ∧ IsSpanningRoughPath4D F ε₀ M' r₀ U γ' := by
    intro n
    induction n with
    | zero =>
        intro γ hlen ⟨hne, _⟩
        exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne
    | succ m ih =>
        intro γ hlen hsp
        by_cases hnd : γ.Nodup
        · exact ⟨γ, hnd, hsp⟩
        · obtain ⟨hne, hpath, hmem, hhead, hlast⟩ := hsp
          -- Find duplicate index pair `i < j` with `γ[i] = γ[j]` and splice out the loop
          have hex_dup : ∃ (i j : ℕ) (hij : i < j) (hj : j < γ.length),
              γ[i]'(Nat.lt_trans hij hj) = γ[j]'hj := by
            by_contra hno
            apply hnd
            rw [List.nodup_iff_injective_getElem]
            intro ⟨i, hi⟩ ⟨j, hj⟩ hij
            rcases lt_trichotomy i j with hlt | heq | hgt
            · exfalso; exact hno ⟨i, j, hlt, hj, hij⟩
            · exact Fin.ext heq
            · exfalso; exact hno ⟨j, i, hgt, hi, hij.symm⟩
          obtain ⟨i, j, hij, hj, heq_ij⟩ := hex_dup
          have hi : i < γ.length := Nat.lt_trans hij hj
          let γ₁ := γ.take (i + 1) ++ γ.drop (j + 1)
          have hlen₁ : γ₁.length ≤ m := by
            dsimp only [γ₁]
            rw [List.length_append, List.length_take, List.length_drop]
            omega
          have hpos₁ : 0 < γ₁.length := by
            dsimp only [γ₁]
            rw [List.length_append, List.length_take, List.length_drop]
            omega
          have hne₁ : γ₁ ≠ [] := List.ne_nil_of_length_pos hpos₁
          have hmem₁ : ∀ x ∈ γ₁, isRoughSite4D F ε₀ U x ∧
              r₀ ≤ torusInfDist M' 0 x ∧ torusInfDist M' 0 x ≤ 2 * r₀ := fun x hx ↦ by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hmem x (List.mem_of_mem_take h1)
            · exact hmem x (List.mem_of_mem_drop h2)
          have hhead₁ : torusInfDist M' 0 (γ₁.head hne₁) = r₀ := by
            have h0 : γ₁[0]'hpos₁ = γ[0]'(List.length_pos_iff.mpr hne) := by
              dsimp only [γ₁]
              rw [List.getElem_append_left (by rw [List.length_take]; omega),
                List.getElem_take]
            rw [List.head_eq_getElem_zero, h0, ← List.head_eq_getElem_zero]
            exact hhead
          have hlast₁ : torusInfDist M' 0 (γ₁.getLast hne₁) = 2 * r₀ := by
            have hL : γ₁.getLast hne₁ = γ.getLast hne := by
              by_cases hje : j + 1 = γ.length
              · have hdrop : γ.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
                dsimp only [γ₁]
                simp only [hdrop, List.append_nil]
                rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                simp only [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ γ.length),
                  Nat.add_sub_cancel, List.getElem_take]
                have hjl : γ.length - 1 = j := by omega
                simp only [hjl]
                exact heq_ij
              · have hlt_j : j + 1 < γ.length := by omega
                rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                have hge : (γ.take (i + 1)).length ≤ γ₁.length - 1 := by
                  dsimp only [γ₁]
                  rw [List.length_append, List.length_take, List.length_drop]
                  omega
                dsimp only [γ₁]
                rw [List.getElem_append_right hge, List.getElem_drop]
                congr 1
                rw [List.length_append, List.length_take, List.length_drop]
                omega
            rw [hL]; exact hlast
          have hpath₁ : IsLInfPath4D M' γ₁ := by
            intro k hk
            dsimp only [γ₁] at hk ⊢
            have htk : (γ.take (i + 1)).length = i + 1 :=
              List.length_take_of_le (by omega)
            rw [List.length_append, htk, List.length_drop] at hk
            by_cases hk_lt : k < i
            · rw [List.getElem_append_left (by rw [htk]; omega),
                List.getElem_append_left (by rw [htk]; omega),
                List.getElem_take, List.getElem_take]
              exact hpath k (by omega)
            · by_cases hk_eq : k = i
              · subst hk_eq
                have hleft : (γ.take (k + 1) ++ γ.drop (j + 1))[k]'(by
                    rw [List.length_append, htk, List.length_drop]; omega) = γ[j]'hj := by
                  rw [List.getElem_append_left (by rw [htk]; omega), List.getElem_take]
                  exact heq_ij
                have hright : (γ.take (k + 1) ++ γ.drop (j + 1))[k + 1]'(by
                    rw [List.length_append, htk, List.length_drop]; omega) =
                    γ[j + 1]'(by omega) := by
                  rw [List.getElem_append_right (by rw [htk]), List.getElem_drop]
                  congr 1; omega
                rw [hleft, hright]
                exact hpath j (by omega)
              · have hgt : i + 1 ≤ k := by omega
                have hleft : (γ.take (i + 1) ++ γ.drop (j + 1))[k]'(by
                    rw [List.length_append, htk, List.length_drop]; omega) =
                    γ[j + 1 + (k - (i + 1))]'(by omega) := by
                  rw [List.getElem_append_right (by rw [htk]; exact hgt), List.getElem_drop]
                  congr 1; omega
                have hright : (γ.take (i + 1) ++ γ.drop (j + 1))[k + 1]'(by
                    rw [List.length_append, htk, List.length_drop]; omega) =
                    γ[j + 1 + (k - (i + 1)) + 1]'(by omega) := by
                  rw [List.getElem_append_right (by rw [htk]; omega), List.getElem_drop]
                  congr 1; omega
                rw [hleft, hright]
                exact hpath (j + 1 + (k - (i + 1))) (by omega)
          exact ih γ₁ hlen₁ ⟨hne₁, hpath₁, hmem₁, hhead₁, hlast₁⟩
  exact haux γ₀.length γ₀ le_rfl hγ₀

private lemma bottleneckReachDP_mono_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] (U : Link4D (cube4 M') → G) (x : Site4D (cube4 M'))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    bottleneckReachDP F ε₀ M' R k₁ U x ≤ bottleneckReachDP F ε₀ M' R k₂ U x := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
      exact ih.trans ((bottleneckReachDP_cont_nonneg_mono_congr F hε₀ M' R m).2.2.1 U x)

private lemma bottleneckReachDP_eq_one_along_roughPath
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] {U : Link4D (cube4 M') → G}
    {γ : List (Site4D (cube4 M'))}
    (hγ : IsSpanningRoughPath4D F ε₀ M' (2 * (R + 1)) U γ) :
    ∀ (i : ℕ) (hi : i < γ.length),
      bottleneckReachDP F ε₀ M' R i U (γ[i]'hi) = 1 := by
  obtain ⟨hne, hpath, hmem, hhead, _⟩ := hγ
  intro i
  induction i with
  | zero =>
      intro hi
      have hd0 : torusInfDist M' 0 (γ[0]'hi) = 2 * (R + 1) := by
        rw [← List.head_eq_getElem_zero hne]; exact hhead
      have hm0 := hmem (γ[0]'hi) (List.getElem_mem hi)
      simp only [bottleneckReachDP, hd0, ↓reduceIte]
      exact (siteRoughRamp4D_props F hε₀ _).2.2.2 U hm0.1
  | succ m ih =>
      intro hi
      have hm_lt : m < γ.length := Nat.lt_of_succ_lt hi
      have ihm := ih hm_lt
      have hnode := hmem (γ[m + 1]'hi) (List.getElem_mem hi)
      have hband : 2 * (R + 1) ≤ torusInfDist M' 0 (γ[m + 1]'hi) ∧
          torusInfDist M' 0 (γ[m + 1]'hi) ≤ 4 * (R + 1) :=
        ⟨hnode.2.1, by linarith [hnode.2.2]⟩
      have hupper := ((bottleneckReachDP_cont_nonneg_mono_congr F hε₀ M' R (m + 1)).2.1 U
        (γ[m + 1]'hi)).2
      refine le_antisymm hupper ?_
      simp only [bottleneckReachDP, hband, and_self, ↓reduceIte]
      refine le_trans ?_ (le_max_right _ _)
      have hr1 := (siteRoughRamp4D_props F hε₀ (γ[m + 1]'hi)).2.2.2 U hnode.1
      rw [hr1]
      refine le_min le_rfl ?_
      have hstep : torusInfDist M' (γ[m]'hm_lt) (γ[m + 1]'hi) ≤ 1 := hpath m hi
      have hmem_nb : (γ[m]'hm_lt) ∈ Finset.univ.filter
          (fun y : Site4D (cube4 M') ↦ torusInfDist M' y (γ[m + 1]'hi) ≤ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩
      have hle_sum := Finset.single_le_sum
        (f := fun y : Site4D (cube4 M') ↦ bottleneckReachDP F ε₀ M' R m U y)
        (fun y _ ↦ ((bottleneckReachDP_cont_nonneg_mono_congr F hε₀ M' R m).2.1 U y).1) hmem_nb
      linarith

/-- **`TBCE1` (`bottleneckSpanBump4D_laws`).**
    Continuity, `[0, 1]` range, `ballLinkPred M' R 0` exterior locality across all `R : ℕ`,
    exact value `1` on `spanningCutSetGoodEvent4D F (ε₀ / 2) M' (2 * (R + 1))`, and exact value
    `0` off `spanningCutSetGoodEvent4D F ε₀ M' (2 * (R + 1))`. -/
theorem bottleneckSpanBump4D_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (M' R : ℕ) [NeZero M'] :
    let χ := bottleneckSpanBump4D F ε₀ M' R
    Continuous χ ∧
    (∀ U, 0 ≤ χ U ∧ χ U ≤ 1) ∧
    (∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂) ∧
    (∀ U ∈ spanningCutSetGoodEvent4D F (ε₀ / 2) M' (2 * (R + 1)), χ U = 1) ∧
    (∀ U, U ∉ spanningCutSetGoodEvent4D F ε₀ M' (2 * (R + 1)) → χ U = 0) := by
  intro χ
  set K_dp : ℕ := (8 * (R + 1) + 1) ^ 4
  obtain ⟨hcont_K, hbd_K, _, hcongr_K⟩ :=
    bottleneckReachDP_cont_nonneg_mono_congr F hε₀ M' R K_dp
  refine ⟨by
      dsimp only [χ, bottleneckSpanBump4D]
      exact continuous_const.max
        (continuous_const.sub (continuous_finsetSum _ fun x _ ↦ hcont_K x)),
    fun U ↦ ?_,
    fun U₁ U₂ hext ↦ ?_,
    fun U hgood ↦ ?_,
    fun U hbad ↦ ?_⟩
  · dsimp only [χ, bottleneckSpanBump4D]
    have hsum_nn : 0 ≤ ∑ x ∈ Finset.univ.filter
        (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
        bottleneckReachDP F ε₀ M' R K_dp U x :=
      Finset.sum_nonneg fun x _ ↦ (hbd_K U x).1
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  · dsimp only [χ, bottleneckSpanBump4D]
    congr 2
    exact Finset.sum_congr rfl fun x _ ↦ hcongr_K hext x
  · dsimp only [χ, bottleneckSpanBump4D]
    have hsum0 : (∑ x ∈ Finset.univ.filter
        (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
        bottleneckReachDP F ε₀ M' R K_dp U x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_contra hne0
      have hpos : 0 < bottleneckReachDP F ε₀ M' R K_dp U x :=
        lt_of_le_of_ne (hbd_K U x).1 (Ne.symm hne0)
      obtain ⟨γ, hne, hpath, hnodes, hhead, hlast⟩ :=
        exists_roughPath_of_bottleneckReachDP_pos F hε₀ M' R U K_dp x hpos
      have hx_out : torusInfDist M' 0 x = 4 * (R + 1) := (Finset.mem_filter.mp hx).2
      apply hgood
      refine ⟨γ, hne, hpath, fun z hz ↦ ?_, hhead, ?_⟩
      · obtain ⟨hr, h1, h2⟩ := hnodes z hz
        exact ⟨hr, h1, by omega⟩
      · rw [hlast, hx_out]; ring
    rw [hsum0, sub_zero, max_eq_right zero_le_one]
  · dsimp only [χ, bottleneckSpanBump4D]
    have hex : ∃ γ₀, IsSpanningRoughPath4D F ε₀ M' (2 * (R + 1)) U γ₀ := by
      by_contra hno
      exact hbad hno
    obtain ⟨γ₀, hγ₀⟩ := hex
    obtain ⟨γ, hnd, hγ⟩ := exists_nodup_spanning_tbce F ε₀ hγ₀
    have ⟨hne, _, hmem, _, hlast⟩ := hγ
    have hlen_pos : 0 < γ.length := List.length_pos_iff.mpr hne
    have hsub_ball : γ.toFinset ⊆ siteInfBall (cube4 M') (4 * (R + 1)) 0 := fun z hz ↦ by
      rw [List.mem_toFinset] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [siteInfDist_cube4]
      linarith [(hmem z hz).2.2]
    have hlen_le : γ.length ≤ K_dp := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub_ball).trans
        ((card_siteInfBall_le (cube4 M') (4 * (R + 1)) (0 : Site4D (cube4 M'))).trans_eq
          (by dsimp only [K_dp]; ring))
    have hidx_lt : γ.length - 1 < γ.length := by omega
    have h1 := bottleneckReachDP_eq_one_along_roughPath F hε₀ M' R hγ (γ.length - 1) hidx_lt
    have hmono := bottleneckReachDP_mono_steps F hε₀ M' R U (γ[γ.length - 1]'hidx_lt)
      (by omega : γ.length - 1 ≤ K_dp)
    have hlast_eq : γ[γ.length - 1]'hidx_lt = γ.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    have hmem_out : γ.getLast hne ∈ Finset.univ.filter
        (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linarith
    have hsum_ge1 : (1 : ℝ) ≤ ∑ x ∈ Finset.univ.filter
        (fun x : Site4D (cube4 M') ↦ torusInfDist M' 0 x = 4 * (R + 1)),
        bottleneckReachDP F ε₀ M' R K_dp U x := by
      have hge1 : 1 ≤ bottleneckReachDP F ε₀ M' R K_dp U (γ.getLast hne) := by
        rw [← hlast_eq]; linarith
      exact hge1.trans (Finset.single_le_sum
        (f := fun x : Site4D (cube4 M') ↦ bottleneckReachDP F ε₀ M' R K_dp U x)
        (fun x _ ↦ (hbd_K U x).1) hmem_out)
    exact max_eq_left (by linarith)

/-- **`TBCE1` (`bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le`).**
    Torus-volume-free exponential complement tail for Root 892's `BCT5` using
    `bottleneckSpanBump4D`: along any divergent schedule `Tendsto β_sc atTop atTop`,
    `(R : ℝ) * (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * 2 + 1) * E_Wilson[1 - χ_span]` is
    bounded across all `1 ≤ R` (eventually in `m`, uniformly in `K m` and `R`) by an explicit
    group-intrinsic constant times `Real.exp (-(kappaBanachUV * (R : ℝ)))`. -/
theorem bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le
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
        let χ := bottleneckSpanBump4D F_sc ε₀ N_m R
        haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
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
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  set χ := bottleneckSpanBump4D F_sc ε₀ N_m R
  obtain ⟨hχ_c, hχ_bd, _, hχ_one, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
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

/-!
## Section 2 (TBCE2): Fubini Collar-Split Factorization of Root 944's Gluing-Cost Mean
   and Slice-Size-Free Conditional Weight Bound
-/

/-- **`TBCE2` (`restWeight_gluingCost_le_of_collarSplit`).**
    Fubini collar-split reduction for Root 944's `(EQ)` premise: for any decidable collar subset
    `P_col` of the non-touching remainder links `{e : Subtype S // ¬ touchHole hNf Λ S e}`, if
    `restWeight = ψ_in(y_in, y_out) * ψ_out(y_out)` with `0 ≤ ψ_out` and at every `y_out` with
    `0 < ψ_out y_out` the inner `P_col`-collar integral of `ψ_in * gluingCost` is at most
    `cbar` times the inner `P_col`-collar integral of `ψ_in`, then Root 944's global remainder
    inequality `∫ restWeight * gluingCost ≤ cbar * ∫ restWeight` holds identically across `S`. -/
theorem restWeight_gluingCost_le_of_collarSplit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : {e : Subtype S // touchHole hNf Λ S e} → G)
    {g : (Link4D Nf → G) → ℝ} (_hg_m : Measurable g)
    (_hg_nn : ∀ U', 0 ≤ g U') (_hg_b : ∀ U', g U' ≤ 1)
    (P_col : {e : Subtype S // ¬ touchHole hNf Λ S e} → Prop) [DecidablePred P_col]
    {ψ_in : ({i // P_col i} → G) × ({i // ¬ P_col i} → G) → ℝ}
    {ψ_out : ({i // ¬ P_col i} → G) → ℝ}
    (hψin_m : Measurable ψ_in) (hψout_m : Measurable ψ_out)
    (hψin_nn : ∀ z, 0 ≤ ψ_in z) (hψout_nn : ∀ y_out, 0 ≤ ψ_out y_out)
    {B_in B_out : ℝ} (hψin_b : ∀ z, ψ_in z ≤ B_in) (hψout_b : ∀ y_out, ψ_out y_out ≤ B_out)
    (hfac : ∀ z : ({i // P_col i} → G) × ({i // ¬ P_col i} → G),
      restWeight G R hNf a β Λ S Vc U c g (glueSplit P_col z) = ψ_in z * ψ_out z.2)
    {cbar : ℝ}
    (hcol_eq : ∀ y_out : {i // ¬ P_col i} → G, 0 < ψ_out y_out →
      ∫ y_in, ψ_in (y_in, y_out) * gluingCost R hNf a β Λ S Vc U c (glueSplit P_col (y_in, y_out))
        ∂(Measure.pi fun _ : {i // P_col i} ↦ probHaar G) ≤
      cbar * ∫ y_in, ψ_in (y_in, y_out)
        ∂(Measure.pi fun _ : {i // P_col i} ↦ probHaar G)) :
    ∫ y, restWeight G R hNf a β Λ S Vc U c g y * gluingCost R hNf a β Λ S Vc U c y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
    cbar * ∫ y, restWeight G R hNf a β Λ S Vc U c g y
      ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  let Y_idx := {e : Subtype S // ¬ touchHole hNf Λ S e}
  let μ_in := Measure.pi (fun _ : {i : Y_idx // P_col i} ↦ probHaar G)
  let μ_out := Measure.pi (fun _ : {i : Y_idx // ¬ P_col i} ↦ probHaar G)
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Y_idx ↦ G) P_col
  have hmp : MeasurePreserving eqv
      (Measure.pi fun _ : Y_idx ↦ probHaar G) (μ_in.prod μ_out) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Y_idx ↦ probHaar G) P_col
  have hgc_c : Continuous (gluingCost R hNf a β Λ S Vc U c) := by
    unfold gluingCost
    exact (continuous_touchCost G R hNf a β Λ Vc).comp
      ((continuous_touchPatch hNf Λ S U).comp (continuous_const.prodMk continuous_id))
  obtain ⟨B_gc, hB_gc⟩ := isCompact_univ.exists_bound_of_continuousOn hgc_c.continuousOn
  let F_num : (({i : Y_idx // P_col i} → G) × ({i : Y_idx // ¬ P_col i} → G)) → ℝ :=
    fun z ↦ (ψ_in z * gluingCost R hNf a β Λ S Vc U c (glueSplit P_col z)) * ψ_out z.2
  let F_den : (({i : Y_idx // P_col i} → G) × ({i : Y_idx // ¬ P_col i} → G)) → ℝ :=
    fun z ↦ ψ_in z * ψ_out z.2
  have hgs_c : Continuous (glueSplit (Ω := G) P_col) := continuous_glueSplit P_col
  have hFnum_m : Measurable F_num :=
    (hψin_m.mul (hgc_c.comp hgs_c).measurable).mul (hψout_m.comp measurable_snd)
  have hFden_m : Measurable F_den := hψin_m.mul (hψout_m.comp measurable_snd)
  have hBin_pos : 0 ≤ max 0 B_in := le_max_left 0 B_in
  have hBout_pos : 0 ≤ max 0 B_out := le_max_left 0 B_out
  have hBgc_pos : 0 ≤ max 0 B_gc := le_max_left 0 B_gc
  have hFden_int : Integrable F_den (μ_in.prod μ_out) := by
    refine Integrable.mono' (integrable_const ((max 0 B_in) * (max 0 B_out)))
      hFden_m.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hψin_nn z) (hψout_nn z.2))]
    exact mul_le_mul ((hψin_b z).trans (le_max_right 0 B_in))
      ((hψout_b z.2).trans (le_max_right 0 B_out)) (hψout_nn z.2) hBin_pos
  have hFnum_int : Integrable F_num (μ_in.prod μ_out) := by
    refine Integrable.mono' (integrable_const (((max 0 B_in) * (max 0 B_gc)) * (max 0 B_out)))
      hFnum_m.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F_num]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hψin_nn z),
      abs_of_nonneg (hψout_nn z.2)]
    have hgc_le : |gluingCost R hNf a β Λ S Vc U c (glueSplit P_col z)| ≤ max 0 B_gc := by
      have h := hB_gc (glueSplit P_col z) (Set.mem_univ _)
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_right 0 B_gc)
    exact mul_le_mul
      (mul_le_mul ((hψin_b z).trans (le_max_right 0 B_in)) hgc_le (abs_nonneg _) hBin_pos)
      ((hψout_b z.2).trans (le_max_right 0 B_out)) (hψout_nn z.2)
      (mul_nonneg hBin_pos hBgc_pos)
  have hlhs_eq : (∫ y : Y_idx → G,
        restWeight G R hNf a β Λ S Vc U c g y * gluingCost R hNf a β Λ S Vc U c y
        ∂(Measure.pi fun _ : Y_idx ↦ probHaar G)) =
      ∫ z, F_num z ∂(μ_in.prod μ_out) := by
    rw [← hmp.integral_comp' F_num]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, F_num]
    have h1 := hfac (eqv y)
    rw [glueSplit_piEquivPiSubtypeProd P_col y] at h1 ⊢
    rw [h1]; ring
  have hrhs_eq : (∫ y : Y_idx → G,
        restWeight G R hNf a β Λ S Vc U c g y
        ∂(Measure.pi fun _ : Y_idx ↦ probHaar G)) =
      ∫ z, F_den z ∂(μ_in.prod μ_out) := by
    rw [← hmp.integral_comp' F_den]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, F_den]
    have h1 := hfac (eqv y)
    rw [glueSplit_piEquivPiSubtypeProd P_col y] at h1
    exact h1
  rw [hlhs_eq, hrhs_eq, integral_prod_symm F_num hFnum_int, integral_prod_symm F_den hFden_int,
    ← integral_const_mul]
  have h1_int : Integrable (fun y_out ↦ ∫ y_in, F_num (y_in, y_out) ∂μ_in) μ_out :=
    hFnum_int.integral_prod_right
  have h2_int : Integrable (fun y_out ↦ cbar * ∫ y_in, F_den (y_in, y_out) ∂μ_in) μ_out :=
    hFden_int.integral_prod_right.const_mul cbar
  refine integral_mono_ae h1_int h2_int (Eventually.of_forall fun y_out ↦ ?_)
  dsimp only [F_num, F_den]
  rw [integral_mul_const, integral_mul_const]
  by_cases hpos : 0 < ψ_out y_out
  · calc (∫ y_in, ψ_in (y_in, y_out) *
            gluingCost R hNf a β Λ S Vc U c (glueSplit P_col (y_in, y_out)) ∂μ_in) * ψ_out y_out
        ≤ (cbar * ∫ y_in, ψ_in (y_in, y_out) ∂μ_in) * ψ_out y_out :=
          mul_le_mul_of_nonneg_right (hcol_eq y_out hpos) hpos.le
      _ = cbar * ((∫ y_in, ψ_in (y_in, y_out) ∂μ_in) * ψ_out y_out) := by ring
  · have hzero : ψ_out y_out = 0 := le_antisymm (not_lt.mp hpos) (hψout_nn y_out)
    rw [hzero, mul_zero, mul_zero, mul_zero]

/-- **`TBCE2` (`touchSplit_stepSetCondExpect_indicator_mul_le`).**
    Divides Root 944's `touchSplit_removal_stepSetIntegral_le` by `stepSetPartition` for any
    measurable `[0, 1]`-valued off-touch indicator `g` (`g ≤ 1` implies
    `stepSetIntegral g ≤ stepSetPartition`), yielding a slice-size-free one-rung conditional
    weight bound on `stepSetCondExpect ... (A.indicator g)` from the `g`-restricted
    `restWeight * gluingCost` bound alone. -/
theorem touchSplit_stepSetCondExpect_indicator_mul_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c : {e : Subtype S // touchHole hNf Λ S e} → G)
    {g : (Link4D Nf → G) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ U', 0 ≤ g U')
    (hg_b : ∀ U', g U' ≤ 1)
    (hg_loc : ∀ U₁ U₂ : Link4D Nf → G,
      (∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e) → g U₁ = g U₂)
    {cbar : ℝ}
    (hcost :
      ∫ y, restWeight G R hNf a β Λ S Vc U c g y * gluingCost R hNf a β Λ S Vc U c y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, restWeight G R hNf a β Λ S Vc U c g y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S (A.indicator g) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (d * (d * 2))) ^
          Fintype.card {e : Subtype S // touchHole hNf Λ S e} := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
    linarith
  have hmain := touchSplit_removal_stepSetIntegral_le G R hd hNf ha hβ Λ B hB hδf hgap hθ hθτ
    hε S hA Vc U hAbad c hg_m hg_nn hg_b hg_loc hcost
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hg_le_Z : stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S g Vc U ≤
      stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := by
    rw [stepSetPartition_eq_stepSetIntegral]
    unfold stepSetIntegral
    have hp_c : Continuous (fun u : Subtype S → G ↦ patchLinks S u U) :=
      (continuous_patchLinks_pair G S).comp (continuous_const.prodMk continuous_id)
    have hker_c : Continuous (fun u : Subtype S → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U)) :=
      ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).comp hp_c).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp hp_c)
    have hZ_int : Integrable (fun u : Subtype S → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) * (1 : ℝ))
        (Measure.pi fun _ : Subtype S ↦ probHaar G) :=
      (hker_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun u : Subtype S → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) * g (patchLinks S u U))
        (Measure.pi fun _ : Subtype S ↦ probHaar G) := by
      refine Integrable.mono' hZ_int
        (hker_c.measurable.mul (hg_m.comp hp_c.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      have hpos : 0 ≤ stapledBlockKer G (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) :=
        mul_nonneg (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos _ β _).le
      rw [Real.norm_of_nonneg (mul_nonneg hpos (hg_nn _))]
      exact mul_le_mul_of_nonneg_left (hg_b _) hpos
    refine integral_mono hg_int hZ_int fun u ↦ ?_
    refine mul_le_mul_of_nonneg_left (hg_b _) ?_
    exact mul_nonneg (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos _ β _).le
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc U
  have hmass := pi_ball_mass_ge G R hM hMε c
  set Kx : ℝ :=
    (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
        (regActiveCoarseLinks Nc Λ).card *
      Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
            112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
          (1 + θ) * cbar -
          (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))
  have hKx0 : 0 ≤ Kx := by dsimp only [Kx]; positivity
  set Q : ℝ := ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card {e : Subtype S // touchHole hNf Λ S e}
  have hQpos : 0 < Q := pow_pos (pow_pos (Nat.cast_pos.mpr hM) _) _
  have hmass' : Q⁻¹ ≤
      (Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G).real
        {x | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε} := by
    dsimp only [Q]
    rw [← inv_pow]
    exact hmass
  have hI₁0 : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
      (A.indicator g) Vc U := by
    unfold stepSetIntegral
    exact integral_nonneg fun u ↦ mul_nonneg (mul_nonneg
      (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos _ β _).le)
      (Set.indicator_nonneg (fun U' _ ↦ hg_nn U') _)
  have hchain : Q⁻¹ * stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (A.indicator g) Vc U ≤
      Kx * stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U :=
    (mul_le_mul_of_nonneg_right hmass' hI₁0).trans
      (hmain.trans (mul_le_mul_of_nonneg_left hg_le_Z hKx0))
  rw [stepSetCondExpect_eq_div, div_le_iff₀ hZ]
  have hmul := mul_le_mul_of_nonneg_left hchain hQpos.le
  have hL : Q * (Q⁻¹ * stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
      (A.indicator g) Vc U) =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S (A.indicator g) Vc U := by
    field_simp [hQpos.ne']
  rw [hL] at hmul
  exact hmul.trans_eq (by ring)

/-!
## Section 3 (TBCE3): Maximal Step-Connected Bad-Pocket Partition, Off-Touch Clean-Collar
   Indicator, and Root 878 + Root 944 Slice-Size-Free Single-Cell Peierls Weld
-/

private lemma isStepWalk4D_append_tbce {Nc : Fin 4 → ℕ} {K_step : ℕ} :
    ∀ {γ₁ γ₂ : List (Site4D Nc)} (hne₁ : γ₁ ≠ []) (hne₂ : γ₂ ≠ []),
      IsStepWalk4D K_step γ₁ → IsStepWalk4D K_step γ₂ →
      siteInfDist (γ₁.getLast hne₁) (γ₂.head hne₂) ≤ K_step →
      IsStepWalk4D K_step (γ₁ ++ γ₂)
  | [], _, hne₁, _, _, _, _ => absurd rfl hne₁
  | _, [], _, hne₂, _, _, _ => absurd rfl hne₂
  | [_], _ :: _, _, _, _, hw₂, hlink => ⟨hlink, hw₂⟩
  | _ :: b :: xs, _γ₂, _, hne₂, ⟨hab, hw₁⟩, hw₂, hlink =>
      ⟨hab, isStepWalk4D_append_tbce (List.cons_ne_nil b xs) hne₂ hw₁ hw₂ hlink⟩

private lemma isStepConnected4D_insert_tbce {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {K_step : ℕ} {B : Finset (Site4D Nc)} (hconn : IsStepConnected4D K_step B)
    {z₀ w : Site4D Nc} (hz₀ : z₀ ∈ B) (hzw : siteInfDist z₀ w ≤ K_step) :
    IsStepConnected4D K_step (insert w B) := by
  intro x hx y hy
  have hmem_sub : ∀ {u}, u ∈ B → u ∈ insert w B := fun hu ↦ Finset.mem_insert_of_mem hu
  rcases Finset.mem_insert.mp hx with hxw | hxB <;>
    rcases Finset.mem_insert.mp hy with hyw | hyB
  · rw [hxw, hyw]
    exact ⟨[w], List.cons_ne_nil _ _, trivial,
      fun u hu ↦ by rw [List.mem_singleton.mp hu]; exact Finset.mem_insert_self _ _, rfl, rfl⟩
  · rw [hxw]
    obtain ⟨γ, hne, hw_γ, hsub_γ, hhead, hlast⟩ := hconn z₀ hz₀ y hyB
    have hne' : w :: γ ≠ [] := List.cons_ne_nil _ _
    refine ⟨w :: γ, hne', ?_, fun u hu ↦ ?_, rfl, (List.getLast_cons hne).trans hlast⟩
    · have hlink : siteInfDist w (γ.head hne) ≤ K_step := by
        rw [hhead, siteInfDist_symm]; exact hzw
      simpa using isStepWalk4D_append_tbce (List.cons_ne_nil w []) hne trivial hw_γ hlink
    · rcases List.mem_cons.mp hu with rfl | huγ
      · exact Finset.mem_insert_self _ _
      · exact hmem_sub (hsub_γ u huγ)
  · rw [hyw]
    obtain ⟨γ, hne, hw_γ, hsub_γ, hhead, hlast⟩ := hconn x hxB z₀ hz₀
    have hne' : γ ++ [w] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [w]
    refine ⟨γ ++ [w], hne', ?_, fun u hu ↦ ?_,
      by rw [List.head_append_of_ne_nil hne]; exact hhead,
      by simp only [List.getLast_append_singleton]⟩
    · have hlink : siteInfDist (γ.getLast hne) w ≤ K_step := by
        rw [hlast]; exact hzw
      exact isStepWalk4D_append_tbce hne (List.cons_ne_nil w []) hw_γ trivial hlink
    · rcases List.mem_append.mp hu with huγ | huw
      · exact hmem_sub (hsub_γ u huγ)
      · rw [List.mem_singleton.mp huw]; exact Finset.mem_insert_self _ _
  · obtain ⟨γ, hne, hw_γ, hsub_γ, hhead, hlast⟩ := hconn x hxB y hyB
    exact ⟨γ, hne, hw_γ, fun u hu ↦ hmem_sub (hsub_γ u hu), hhead, hlast⟩

/-- **`TBCE3` (`exists_maximal_stepConnected_badPocket_of_no_escape`).**
    If `z₀ ∈ Bad` (`Bad ⊆ Site4D Nc`) and no `K_step`-connected subset of `Bad` containing `z₀`
    escapes `Ω_core`, then there exists a `K_step`-connected bad pocket `B ⊆ Ω_core` containing
    `z₀` (`1 ≤ B.card`) whose entire exterior `K_step`-collar is free of `Bad`. -/
theorem exists_maximal_stepConnected_badPocket_of_no_escape
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (K_step : ℕ) (Ω_core Bad : Finset (Site4D Nc)) {z₀ : Site4D Nc}
    (hz₀_bad : z₀ ∈ Bad)
    (hno_esc : ∀ P : Finset (Site4D Nc),
      z₀ ∈ P → P ⊆ Bad → IsStepConnected4D K_step P → P ⊆ Ω_core) :
    ∃ B : Finset (Site4D Nc),
      z₀ ∈ B ∧ 1 ≤ B.card ∧ B ⊆ Ω_core ∧ B ⊆ Bad ∧ IsStepConnected4D K_step B ∧
      ∀ w : Site4D Nc, w ∉ B → (∃ z ∈ B, siteInfDist z w ≤ K_step) → w ∉ Bad := by
  classical
  let Fam : Finset (Finset (Site4D Nc)) :=
    Finset.univ.filter fun P ↦ z₀ ∈ P ∧ P ⊆ Bad ∧ IsStepConnected4D K_step P
  have hsing_conn : IsStepConnected4D K_step ({z₀} : Finset (Site4D Nc)) := by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    rw [hx, hy]
    exact ⟨[z₀], List.cons_ne_nil _ _, trivial,
      fun u hu ↦ by rw [List.mem_singleton.mp hu]; exact Finset.mem_singleton_self _, rfl, rfl⟩
  have hne : Fam.Nonempty := ⟨{z₀}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self z₀,
      Finset.singleton_subset_iff.mpr hz₀_bad, hsing_conn⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image Fam Finset.card hne
  obtain ⟨_, hz₀B, hB_bad, hB_conn⟩ := Finset.mem_filter.mp hB_mem
  have hB_core : B ⊆ Ω_core := hno_esc B hz₀B hB_bad hB_conn
  refine ⟨B, hz₀B, Finset.card_pos.mpr ⟨z₀, hz₀B⟩, hB_core, hB_bad, hB_conn,
    fun w hw_not ⟨z, hzB, hzw⟩ hw_bad ↦ ?_⟩
  have hins_conn : IsStepConnected4D K_step (insert w B) :=
    isStepConnected4D_insert_tbce hB_conn hzB hzw
  have hins_bad : insert w B ⊆ Bad := Finset.insert_subset_iff.mpr ⟨hw_bad, hB_bad⟩
  have hins_mem : insert w B ∈ Fam := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hz₀B, hins_bad, hins_conn⟩
  have hle := hB_max (insert w B) hins_mem
  rw [Finset.card_insert_of_notMem hw_not] at hle
  omega

/-- **`TBCE3` (`outerCollarGoodIndicator`).**
    `[0, 1]`-valued indicator requiring every cell `w ∈ regCollarBlocks Nc K_step B` outside
    `regCollarBlocks Nc 3 B` (`4 ≤ dist(w, B) ≤ K_step`) to be `(δ_f, δ_w)`-good at `Vc`. -/
def outerCollarGoodIndicator {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (K_step : ℕ) (B : Finset (Site4D Nc))
    (δ_f δ_w : ℝ) (Vc : Link4D Nc → G) (U' : Link4D Nf → G) : ℝ :=
  ({W : Link4D Nf → G |
    ∀ w ∈ regCollarBlocks Nc K_step B \ regCollarBlocks Nc 3 B,
      (∀ q ∈ cellPlaqFinset (Nf := Nf) w,
        (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q) < δ_f) ∧
      (∀ μ : Fin 4,
        (d : ℝ) - charPlaq G R ((longTwoStep W (dblSite4D w) μ)⁻¹ * Vc (w, μ)) < δ_w)}).indicator
    (fun _ ↦ (1 : ℝ)) U'

/-- **`TBCE3` (`outerCollarGoodIndicator_congr_off_touch`).**
    For `Λ := regCollarBlocks Nc 2 B`, `outerCollarGoodIndicator` is measurable, `[0, 1]`-valued,
    and reads zero fine links touching `Λ` (`¬ linkTouchesRegion hNf Λ e`). -/
theorem outerCollarGoodIndicator_congr_off_touch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (K_step : ℕ) (B : Finset (Site4D Nc))
    (δ_f δ_w : ℝ) (Vc : Link4D Nc → G) :
    let Λ := regCollarBlocks Nc 2 B
    let g := outerCollarGoodIndicator R hNf K_step B δ_f δ_w Vc
    Measurable g ∧
    (∀ U', 0 ≤ g U' ∧ g U' ≤ 1) ∧
    (∀ U₁ U₂ : Link4D Nf → G,
      (∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e) → g U₁ = g U₂) := by
  intro Λ g
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  let E_col : Set (Link4D Nf → G) :=
    {W : Link4D Nf → G |
      ∀ w ∈ regCollarBlocks Nc K_step B \ regCollarBlocks Nc 3 B,
        (∀ q ∈ cellPlaqFinset (Nf := Nf) w,
          (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q) < δ_f) ∧
        (∀ μ : Fin 4,
          (d : ℝ) - charPlaq G R ((longTwoStep W (dblSite4D w) μ)⁻¹ * Vc (w, μ)) < δ_w)}
  have hE_meas : MeasurableSet E_col := by
    have hEq : E_col =
      ⋂ w ∈ (regCollarBlocks Nc K_step B \ regCollarBlocks Nc 3 B : Set (Site4D Nc)),
        ((⋂ q ∈ (cellPlaqFinset (Nf := Nf) w : Set (Plaquette4D Nf)),
            {W : Link4D Nf → G | (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q) < δ_f}) ∩
          (⋂ μ : Fin 4,
            {W : Link4D Nf → G |
              (d : ℝ) - charPlaq G R ((longTwoStep W (dblSite4D w) μ)⁻¹ * Vc (w, μ)) < δ_w})) := by
      ext W; simp [E_col]
    rw [hEq]
    refine MeasurableSet.biInter (Set.toFinite _).countable fun w _ ↦ MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.biInter (Set.toFinite _).countable fun q _ ↦ ?_
      exact isOpen_lt (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D_tbce G q)))
        continuous_const |>.measurableSet
    · refine MeasurableSet.iInter fun μ ↦ ?_
      have hlong_c : Continuous (fun W : Link4D Nf → G ↦ longTwoStep W (dblSite4D w) μ) := by
        unfold longTwoStep
        exact (continuous_apply _).mul (continuous_apply _)
      exact isOpen_lt (continuous_const.sub (hs.comp (hlong_c.inv.mul continuous_const)))
        continuous_const |>.measurableSet
  refine ⟨measurable_const.indicator hE_meas,
    fun U' ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U', by
      change E_col.indicator (fun _ ↦ (1 : ℝ)) U' ≤ 1
      by_cases h : U' ∈ E_col
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact zero_le_one⟩,
    fun U₁ U₂ hext ↦ ?_⟩
  -- Every site at `siteInfDist ≤ 1` from `w ∉ regCollarBlocks Nc 3 B` lies outside `Λ`!
  have hnot_Λ : ∀ {w u : Site4D Nc},
      w ∉ regCollarBlocks Nc 3 B → siteInfDist w u ≤ 1 → u ∉ Λ := by
    intro w u hw hwu huΛ
    apply hw
    obtain ⟨b, hbB, hub⟩ := (Finset.mem_filter.mp huΛ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbB, ?_⟩
    have htri := siteInfDist_triangle w u b
    omega
  have hshift_block_not_Λ : ∀ {w : Site4D Nc} (hw : w ∉ regCollarBlocks Nc 3 B)
      {y : Site4D Nf} (hy : fineBlock4D hNf y = w) (α : Fin 4),
      fineBlock4D hNf (shiftSite4D y α) ∉ Λ := by
    intro w hw y hy α
    rcases fineBlock4D_shiftSite4D_eq_or_shift hNf y α with heq | hsh
    · rw [heq, hy]; exact hnot_Λ hw (by rw [siteInfDist_self]; exact Nat.zero_le 1)
    · rw [hsh, hy]; exact hnot_Λ hw (siteInfDist_shiftSite4D_le_one w α)
  have hshift2_ne_block_not_Λ : ∀ {w : Site4D Nc} (hw : w ∉ regCollarBlocks Nc 3 B)
      {y : Site4D Nf} (hy : fineBlock4D hNf y = w) {α β_ax : Fin 4} (hne : α ≠ β_ax),
      fineBlock4D hNf (shiftSite4D (shiftSite4D y α) β_ax) ∉ Λ := by
    intro w hw y hy α β_ax hne
    rcases fineBlock4D_shiftSite4D_eq_or_shift hNf (shiftSite4D y α) β_ax with heq1 | hsh1
    · rw [heq1]; exact hshift_block_not_Λ hw hy α
    · rcases fineBlock4D_shiftSite4D_eq_or_shift hNf y α with heq2 | hsh2
      · rw [hsh1, heq2, hy]; exact hnot_Λ hw (siteInfDist_shiftSite4D_le_one w β_ax)
      · rw [hsh1, hsh2, hy]
        refine hnot_Λ hw ?_
        have h1 : siteInfDist w (shiftSite4D w α) ≤ 1 := siteInfDist_shiftSite4D_le_one w α
        have h2 : siteInfDist w (shiftSite4D w β_ax) ≤ 1 := siteInfDist_shiftSite4D_le_one w β_ax
        unfold siteInfDist
        refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρ : ρ = β_ax
        · subst hρ
          have hup1 : shiftSite4D (shiftSite4D w α) ρ ρ = shiftSite4D w α ρ + 1 := by
            unfold shiftSite4D; rw [Function.update_self]
          have hup2 : shiftSite4D w α ρ = w ρ := Function.update_of_ne hne.symm _ _
          have hup3 : shiftSite4D w ρ ρ = w ρ + 1 := by
            unfold shiftSite4D; rw [Function.update_self]
          rw [hup1, hup2, ← hup3]
          exact (Finset.le_sup
            (f := fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (w ν) (shiftSite4D w ρ ν))
            (Finset.mem_univ ρ)).trans h2
        · have hup1 : shiftSite4D (shiftSite4D w α) β_ax ρ = shiftSite4D w α ρ :=
            Function.update_of_ne hρ _ _
          rw [hup1]
          exact (Finset.le_sup
            (f := fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (w ν) (shiftSite4D w α ν))
            (Finset.mem_univ ρ)).trans h1
  have himp : ∀ {V₁ V₂ : Link4D Nf → G},
      (∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → V₁ e = V₂ e) →
      V₁ ∈ E_col → V₂ ∈ E_col := by
    intro V₁ V₂ hV h1 w hw_mem
    have hw : w ∉ regCollarBlocks Nc 3 B := (Finset.mem_sdiff.mp hw_mem).2
    have hw_not_Λ : w ∉ Λ := hnot_Λ hw (by rw [siteInfDist_self]; exact Nat.zero_le 1)
    refine ⟨fun q hq ↦ ?_, fun μ ↦ ?_⟩
    · obtain ⟨⟨ξ, pl⟩, _, rfl⟩ := Finset.mem_image.mp hq
      have hq1 : fineBlock4D hNf (blockSite4D (Nf := Nf) w ξ) = w :=
        fineBlock4D_blockSite4D hNf w ξ
      have hq_not : (blockSite4D (Nf := Nf) w ξ, pl) ∉ plaqTouchesRegion hNf Λ := by
        intro hmem
        rcases (Finset.mem_filter.mp hmem).2 with h | h | h | h
        · exact hw_not_Λ (hq1 ▸ h)
        · exact hshift_block_not_Λ hw hq1 pl.1.1 h
        · exact hshift_block_not_Λ hw hq1 pl.1.2 h
        · exact hshift2_ne_block_not_Λ hw hq1 (ne_of_lt pl.2) h
      rw [← plaquetteHolonomy4D_congr_off_touch hNf Λ hV hq_not]
      exact (h1 w hw_mem).1 _ hq
    · have hdbl : fineBlock4D hNf (dblSite4D (Nf := Nf) w) = w := by
        rw [← blockSite4D_zeroParity w]
        exact fineBlock4D_blockSite4D hNf w _
      have hmid_eq : shiftSite4D (dblSite4D (Nf := Nf) w) μ =
          blockSite4D (Nf := Nf) w (Function.update (fun _ ↦ false) μ true) := by
        funext ρ
        by_cases hρ : ρ = μ
        · subst hρ
          unfold shiftSite4D blockSite4D fineOffset boolStep
          simp
        · unfold shiftSite4D blockSite4D fineOffset boolStep
          rw [Function.update_of_ne hρ, Pi.add_apply, Function.update_of_ne hρ]
          simp
      have hmid : fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) w) μ) = w := by
        rw [hmid_eq]
        exact fineBlock4D_blockSite4D hNf w _
      have he1 : ¬ linkTouchesRegion hNf Λ (dblSite4D w, μ) := by
        rintro (h | h)
        · exact hw_not_Λ (hdbl ▸ h)
        · exact hw_not_Λ (hmid ▸ h)
      have he2 : ¬ linkTouchesRegion hNf Λ (shiftSite4D (dblSite4D w) μ, μ) := by
        rintro (h | h)
        · exact hw_not_Λ (hmid ▸ h)
        · exact hshift_block_not_Λ hw hmid μ h
      have hlong : longTwoStep V₁ (dblSite4D w) μ = longTwoStep V₂ (dblSite4D w) μ := by
        unfold longTwoStep
        rw [hV _ he1, hV _ he2]
      rw [← hlong]
      exact (h1 w hw_mem).2 μ
  change E_col.indicator (fun _ ↦ (1 : ℝ)) U₁ = E_col.indicator (fun _ ↦ (1 : ℝ)) U₂
  by_cases h1 : U₁ ∈ E_col
  · have h2 : U₂ ∈ E_col := himp hext h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h2 : U₂ ∉ E_col := fun hc ↦ h1 (himp (fun e he ↦ (hext e he).symm) hc)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma geom_Icc_one_le_two_mul_tbce {r : ℝ} (hr0 : 0 ≤ r) (hr_half : r ≤ 1 / 2)
    (N_max : ℕ) :
    (∑ k ∈ Finset.Icc 1 N_max, r ^ k) ≤ 2 * r := by
  have hrange : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, r ^ (1 + j)) + 2 * r ^ (1 + m) ≤ 2 * r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : r ^ (1 + m + 1) ≤ r ^ (1 + m) * (1 / 2) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left hr_half (pow_nonneg hr0 _)
        have hadd : 1 + (m + 1) = 1 + m + 1 := by omega
        rw [hadd]
        linarith
  have hsub : Finset.Icc 1 N_max ⊆ (Finset.range (N_max + 1)).image (fun j ↦ 1 + j) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hle1 : (∑ k ∈ Finset.Icc 1 N_max, r ^ k) ≤
      ∑ k ∈ (Finset.range (N_max + 1)).image (fun j ↦ 1 + j), r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
  rw [Finset.sum_image (fun a _ b _ h ↦ Nat.add_left_cancel h)] at hle1
  have h2 := hrange (N_max + 1)
  have htail_nn : 0 ≤ 2 * r ^ (1 + (N_max + 1)) := by positivity
  linarith

/-- **`TBCE3` (`wideSlice_nonEscaping_cellBad_stepSetCondExpect_le`).**
    Sums the clean-collar one-rung conditional pocket bounds over all `K_step`-connected pockets
    `B ⊆ Ω_core` containing `z₀` (using Root 878's `card_stepConnectedPocketsOfSize_le` and
    deterministic `outerCollarGoodIndicator = 1` on the maximal bad pocket), yielding a
    slice-size-free and torus-volume-free single-cell conditional bad-weight bound
    `2 * (((2 * K_step + 1) ^ 8 : ℝ) * q)` (at `Ω_core = Finset.univ`, `noEscEvent = bad z₀`). -/
theorem wideSlice_nonEscaping_cellBad_stepSetCondExpect_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β δ_f δ_w : ℝ)
    (K_step : ℕ) (Ω_core : Finset (Site4D Nc)) (z₀ : Site4D Nc)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    {q : ℝ} (hq0 : 0 ≤ q) (hq_half : (((2 * K_step + 1) ^ 8 : ℕ) : ℝ) * q ≤ 1 / 2)
    (hpocket : ∀ B : Finset (Site4D Nc),
      z₀ ∈ B → B ⊆ Ω_core → IsStepConnected4D K_step B →
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (({W : Link4D Nf → G | ∀ z ∈ B,
            (∃ q_p ∈ cellPlaqFinset (Nf := Nf) z,
              δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q_p)) ∨
            (∃ μ : Fin 4,
              δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep W (dblSite4D z) μ)⁻¹ * Vc (z, μ)))
          }).indicator (outerCollarGoodIndicator R hNf K_step B δ_f δ_w Vc)) Vc U ≤
        q ^ B.card) :
    let bad : Site4D Nc → Set (Link4D Nf → G) := fun z ↦
      {W | (∃ q_p ∈ cellPlaqFinset (Nf := Nf) z,
            δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q_p)) ∨
          (∃ μ : Fin 4,
            δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep W (dblSite4D z) μ)⁻¹ * Vc (z, μ)))}
    let noEscEvent : Set (Link4D Nf → G) :=
      {W | W ∈ bad z₀ ∧ ∀ P : Finset (Site4D Nc),
        z₀ ∈ P → (∀ z ∈ P, W ∈ bad z) → IsStepConnected4D K_step P → P ⊆ Ω_core}
    MeasurableSet noEscEvent ∧
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (noEscEvent.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      2 * ((((2 * K_step + 1) ^ 8 : ℕ) : ℝ) * q) := by
  classical
  intro bad noEscEvent
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hbad_m : ∀ z : Site4D Nc, MeasurableSet (bad z) := fun z ↦ by
    have hEq : bad z =
        (⋃ q_p ∈ (cellPlaqFinset (Nf := Nf) z : Set (Plaquette4D Nf)),
          {W : Link4D Nf → G | δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D W q_p)}) ∪
        (⋃ μ : Fin 4,
          {W : Link4D Nf → G |
            δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep W (dblSite4D z) μ)⁻¹ * Vc (z, μ))}) := by
      ext W; simp [bad]
    rw [hEq]
    refine MeasurableSet.union ?_ ?_
    · refine MeasurableSet.biUnion (Finset.countable_toSet _) fun q_p _ ↦ ?_
      exact (isClosed_le continuous_const
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D_tbce G q_p)))).measurableSet
    · refine MeasurableSet.iUnion fun μ ↦ ?_
      have hlong_c : Continuous (fun W : Link4D Nf → G ↦ longTwoStep W (dblSite4D z) μ) := by
        unfold longTwoStep
        exact (continuous_apply _).mul (continuous_apply _)
      exact (isClosed_le continuous_const
        (continuous_const.sub (hs.comp (hlong_c.inv.mul continuous_const)))).measurableSet
  have hnoEsc_m : MeasurableSet noEscEvent := by
    have hEq : noEscEvent = bad z₀ ∩
        ⋂ P : Finset (Site4D Nc),
          {W : Link4D Nf → G |
            z₀ ∈ P → (∀ z ∈ P, W ∈ bad z) → IsStepConnected4D K_step P → P ⊆ Ω_core} := by
      ext W; simp [noEscEvent]
    rw [hEq]
    refine (hbad_m z₀).inter (MeasurableSet.iInter fun P ↦ ?_)
    by_cases hP : z₀ ∈ P ∧ IsStepConnected4D K_step P ∧ ¬ P ⊆ Ω_core
    · have hEq2 : {W : Link4D Nf → G |
          z₀ ∈ P → (∀ z ∈ P, W ∈ bad z) → IsStepConnected4D K_step P → P ⊆ Ω_core} =
          (⋂ z ∈ P, bad z)ᶜ := by
        ext W
        constructor
        · intro h hall
          rw [Set.mem_iInter₂] at hall
          exact hP.2.2 (h hP.1 hall hP.2.1)
        · intro hnot _ hall _
          exfalso
          apply hnot
          rwa [Set.mem_iInter₂]
      rw [hEq2]
      exact (Finset.measurableSet_biInter P fun z _ ↦ hbad_m z).compl
    · have hEq2 : {W : Link4D Nf → G |
          z₀ ∈ P → (∀ z ∈ P, W ∈ bad z) → IsStepConnected4D K_step P → P ⊆ Ω_core} =
          Set.univ := by
        ext W
        constructor
        · intro _; exact Set.mem_univ W
        · intro _ hzP _ hconn
          by_contra hnsub
          exact hP ⟨hzP, hconn, hnsub⟩
      rw [hEq2]
      exact MeasurableSet.univ
  refine ⟨hnoEsc_m, ?_⟩
  let N_max := Fintype.card (Site4D Nc)
  let Fam_k : ℕ → Finset (Finset (Site4D Nc)) := fun k ↦
    (stepConnectedPocketsOfSize ({z₀} : Finset (Site4D Nc)) K_step k).filter (fun B ↦ B ⊆ Ω_core)
  let Fam : Finset (Finset (Site4D Nc)) := (Finset.Icc 1 N_max).biUnion Fam_k
  let A_bad : Finset (Site4D Nc) → Set (Link4D Nf → G) :=
    fun B ↦ {W : Link4D Nf → G | ∀ z ∈ B, W ∈ bad z}
  let term : Finset (Site4D Nc) → (Link4D Nf → G) → ℝ :=
    fun B ↦ (A_bad B).indicator (outerCollarGoodIndicator R hNf K_step B δ_f δ_w Vc)
  have hA_m : ∀ B : Finset (Site4D Nc), MeasurableSet (A_bad B) := fun B ↦ by
    have hEq : A_bad B = ⋂ z ∈ B, bad z := by ext W; simp [A_bad]
    rw [hEq]
    exact Finset.measurableSet_biInter B fun z _ ↦ hbad_m z
  have hterm_m : ∀ B : Finset (Site4D Nc), Measurable (term B) := fun B ↦
    (outerCollarGoodIndicator_congr_off_touch R hNf K_step B δ_f δ_w Vc).1.indicator (hA_m B)
  have hterm_nn : ∀ (B : Finset (Site4D Nc)) (W : Link4D Nf → G),
      0 ≤ term B W ∧ term B W ≤ 1 := fun B W ↦ by
    have hg := (outerCollarGoodIndicator_congr_off_touch R hNf K_step B δ_f δ_w Vc).2.1 W
    by_cases hW : W ∈ A_bad B
    · simp only [term, Set.indicator_of_mem hW]; exact hg
    · simp only [term, Set.indicator_of_notMem hW]; exact ⟨le_rfl, zero_le_one⟩
  have hterm_b : ∀ (B : Finset (Site4D Nc)) (W : Link4D Nf → G), |term B W| ≤ 1 := fun B W ↦ by
    rw [abs_of_nonneg (hterm_nn B W).1]; exact (hterm_nn B W).2
  have hpt : ∀ W : Link4D Nf → G,
      noEscEvent.indicator (fun _ ↦ (1 : ℝ)) W ≤ ∑ B ∈ Fam, term B W := fun W ↦ by
    by_cases hW : W ∈ noEscEvent
    · rw [Set.indicator_of_mem hW]
      let BadW : Finset (Site4D Nc) := Finset.univ.filter fun z ↦ W ∈ bad z
      have hz₀_BadW : z₀ ∈ BadW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW.1⟩
      have hno_escW : ∀ P : Finset (Site4D Nc),
          z₀ ∈ P → P ⊆ BadW → IsStepConnected4D K_step P → P ⊆ Ω_core :=
        fun P hzP hPB hPc ↦ hW.2 P hzP (fun z hz ↦ (Finset.mem_filter.mp (hPB hz)).2) hPc
      obtain ⟨B, hz₀B, hB1, hB_core, hB_BadW, hB_conn, hB_clean⟩ :=
        exists_maximal_stepConnected_badPocket_of_no_escape K_step Ω_core BadW hz₀_BadW hno_escW
      have hB_Fam : B ∈ Fam := by
        refine Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_Icc.mpr ⟨hB1, Finset.card_le_univ B⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hB_conn, ?_⟩,
          hB_core⟩
        exact ⟨z₀, Finset.mem_inter.mpr ⟨hz₀B, Finset.mem_singleton_self z₀⟩⟩
      have hW_AB : W ∈ A_bad B := fun z hz ↦ (Finset.mem_filter.mp (hB_BadW hz)).2
      have hW_col : outerCollarGoodIndicator R hNf K_step B δ_f δ_w Vc W = 1 := by
        unfold outerCollarGoodIndicator
        refine Set.indicator_of_mem (f := fun _ : Link4D Nf → G ↦ (1 : ℝ)) ?_
        intro w hw_mem
        obtain ⟨hwK, hw3⟩ := Finset.mem_sdiff.mp hw_mem
        have hw_notB : w ∉ B := fun hwB ↦ hw3 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, w, hwB, by rw [siteInfDist_self]; exact Nat.zero_le 3⟩)
        obtain ⟨b, hbB, hwb⟩ := (Finset.mem_filter.mp hwK).2
        have hbw : siteInfDist b w ≤ K_step := by rwa [siteInfDist_symm]
        have hw_not_bad : W ∉ bad w := fun hw_bad ↦
          hB_clean w hw_notB ⟨b, hbB, hbw⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_bad⟩)
        have hnor := not_or.mp hw_not_bad
        refine ⟨fun q_p hq ↦ ?_, fun μ ↦ ?_⟩
        · by_contra hge
          exact hnor.1 ⟨q_p, hq, not_lt.mp hge⟩
        · by_contra hge
          exact hnor.2 ⟨μ, not_lt.mp hge⟩
      have hterm1 : term B W = 1 := by
        dsimp only [term]
        rw [Set.indicator_of_mem hW_AB, hW_col]
      rw [← hterm1]
      exact Finset.single_le_sum (fun P _ ↦ (hterm_nn P W).1) hB_Fam
    · rw [Set.indicator_of_notMem hW]
      exact Finset.sum_nonneg fun P _ ↦ (hterm_nn P W).1
  have hmono := stepSetCondExpect_mono G hs a β S
    (measurable_const.indicator hnoEsc_m)
    (Finset.measurable_sum Fam fun B _ ↦ hterm_m B)
    (B₁ := 1) (fun W ↦ by
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)]
      by_cases h : W ∈ noEscEvent <;> simp [h])
    (B₂ := (Fam.card : ℝ)) (fun W ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun B _ ↦ hterm_b B W).trans ?_
      simp)
    hpt Vc U
  rw [stepSetCondExpect_finset_sum G hs a β S Fam term hterm_m (fun _ ↦ 1) hterm_b Vc U] at hmono
  have hdisj : ((Finset.Icc 1 N_max : Finset ℕ) : Set ℕ).PairwiseDisjoint Fam_k := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun B h1 h2 ↦ hne ?_
    have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
    have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    exact hc1.symm.trans hc2
  have hterm_le : ∀ B ∈ Fam,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S (term B) Vc U ≤
        q ^ B.card := by
    intro B hB
    obtain ⟨k, _, hBk⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨hBs, hB_core⟩ := Finset.mem_filter.mp hBk
    obtain ⟨_, _, hB_conn, z, hz⟩ := Finset.mem_filter.mp hBs
    obtain ⟨hzB, hzz₀⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton] at hzz₀
    subst hzz₀
    exact hpocket B hzB hB_core hB_conn
  set D8 : ℝ := (((2 * K_step + 1) ^ 8 : ℕ) : ℝ)
  have hD8_nn : 0 ≤ D8 := Nat.cast_nonneg _
  have hsize : ∀ k ∈ Finset.Icc 1 N_max,
      (∑ B ∈ Fam_k k, q ^ B.card) ≤ (D8 * q) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hconst : (∑ B ∈ Fam_k k, q ^ B.card) = ∑ _B ∈ Fam_k k, q ^ k :=
      Finset.sum_congr rfl fun B hB ↦ by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1]
    have hcard_le : ((Fam_k k).card : ℝ) ≤ D8 ^ k := by
      have hsub : (Fam_k k).card ≤
          (stepConnectedPocketsOfSize ({z₀} : Finset (Site4D Nc)) K_step k).card :=
        Finset.card_filter_le _ _
      have hnat := hsub.trans
        (card_stepConnectedPocketsOfSize_le ({z₀} : Finset (Site4D Nc)) K_step hk1).2
      rw [Finset.card_singleton, one_mul] at hnat
      dsimp only [D8]
      exact_mod_cast hnat
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hq0 k)
  calc stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
          (noEscEvent.indicator fun _ ↦ (1 : ℝ)) Vc U
      ≤ ∑ B ∈ Fam,
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S (term B) Vc U := hmono
    _ ≤ ∑ B ∈ Fam, q ^ B.card := Finset.sum_le_sum hterm_le
    _ = ∑ k ∈ Finset.Icc 1 N_max, ∑ B ∈ Fam_k k, q ^ B.card := Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.Icc 1 N_max, (D8 * q) ^ k := Finset.sum_le_sum hsize
    _ ≤ 2 * (D8 * q) := geom_Icc_one_le_two_mul_tbce (mul_nonneg hD8_nn hq0) hq_half N_max

/-!
## Section 4 (TBCE4): Small-Radius Direct UV-Window MGF and Bottleneck-Bump Pyramid Weld
-/

private lemma faithful_ballCondExpect_sub_fieldMean_le_two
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
      |plaqCubeCellField F_sc.wilsonPlaq x W| ≤ 1 := by
    intro x W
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
    have hc1 : ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
        (fun _ ↦ (1 : ℝ)) U = 1 := by
      have ha := ballCondExpect_affine G_sc hs β (r := r) z
        (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (0 : ℝ)) 1 0 U
      simpa using ha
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
  have habs_sub : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦ by
    simpa [sub_eq_add_neg] using abs_add_le u (-v)
  exact (habs_sub _ _).trans (by linarith [hball_le1, hmean_le1])

/-- **`TBCE4` (`smallRadius_annulusCondCentred_exp_le`).**
    Direct small-radius UV-window MGF bound without a pyramid: whenever `1 ≤ R ≤ R_small` and
    `2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀` (`0 < C_ann₀`), `|annulusCondCentred ...| ≤ 2`
    gives `exp(((F_sc.c_R * C_ann₀)⁻¹ * R^4) * |annulusCondCentred ...|) ≤ Real.exp 1` pointwise
    and in expectation on every measurable event `G_ev` at every coupling `β`. -/
theorem smallRadius_annulusCondCentred_exp_le
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (β : ℝ) {M' R R_small : ℕ} [NeZero M'] (hR1 : 1 ≤ R) (hR_le : R ≤ R_small)
    {C_ann₀ : ℝ} (hC_pos : 0 < C_ann₀)
    (hC_small : 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀)
    {G_ev : Set (Link4D (cube4 M') → G_sc)} (hG_meas : MeasurableSet G_ev) :
    (∀ U : Link4D (cube4 M') → G_sc,
      Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
          (plaqCubeCellField F_sc.wilsonPlaq) 0 U|) ≤ Real.exp 1) ∧
    ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M')
      (G_ev.indicator (fun U ↦
        Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have ha_nn : 0 ≤ (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 := by positivity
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
              faithful_ballCondExpect_sub_fieldMean_le_two F_sc β (R + j.1) 0 U) hw1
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
  refine ⟨hpt, ?_⟩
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

/-- **`TBCE4` (`bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid`).**
    Complete UV-window `hmgf` + `hlf` synthesis via `bottleneckSpanBump4D` and Root 892 `BCT5`:
    along any divergent schedule `Tendsto β_sc atTop atTop`, taking
    `G_good m R := softGoodExteriorEvent ... (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (2 a + 1))`
    and discharging `1 ≤ R ≤ R_small` directly by `smallRadius_annulusCondCentred_exp_le`, the
    pyramid exponential-moment bound at large window radii `R_small < R` (`R * a_m ≤ δ_uv / 16`)
    alone establishes both the UV-window `hmgf` bound `Real.exp 1 * (2 * M₁_pyr + 1)` and the
    torus-volume-free `C_lf_bottle * Real.exp (-(kappaBanachUV * (R : ℝ)))` complement tail. -/
theorem bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ε₀ C_ann₀ M₁_pyr ℓ_conf δ_uv : ℝ} (hε₀ : 0 < ε₀) (hC₀ : 1 ≤ C_ann₀)
    (hM_nn : 0 ≤ M₁_pyr)
    (R_small : ℕ) (hC_small : 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hpyr_large : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let N_m := twoLoopTorusSide M₁ K m
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      let χ := bottleneckSpanBump4D F_sc ε₀ N_m R
      haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (a * (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (-a * (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr) :
    ∃ (C_lf_bottle : ℝ)
      (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)),
      0 < C_lf_bottle ∧
      1 ≤ Real.exp 1 * (2 * M₁_pyr + 1) ∧
      (∀ (m R : ℕ), MeasurableSet (G_good m R)) ∧
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R)
            (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤
          Real.exp 1 * (2 * M₁_pyr + 1)) ∧
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
          C_lf_bottle * Real.exp (-(kappaBanachUV * (R : ℝ)))) := by
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  obtain ⟨C_lf_bottle, hClf_pos, htail_ev⟩ :=
    bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le F_sc hε₀ hC₀ (M₁ := M₁) K hβ_top
  let G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) :=
    fun m R ↦
      let N_m := twoLoopTorusSide M₁ K m
      haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      softGoodExteriorEvent G_sc F_sc.wilsonPlaq (β_sc m) N_m R 0
        (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1))
  have hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R) := fun m R ↦ by
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    exact measurableSet_softGoodExteriorEvent G_sc hs (β_sc m) R 0
      (bottleneckSpanBump4D_laws F_sc hε₀ N_m R).1 _
  have h1_le_M : 1 ≤ Real.exp 1 * (2 * M₁_pyr + 1) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [hM_nn]
  refine ⟨C_lf_bottle, G_good, hClf_pos, h1_le_M, hG_meas, ?_, ?_⟩
  · filter_upwards [hpyr_large] with m hpyr R hR1 huv
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    by_cases hle : R ≤ R_small
    · have hsm := (smallRadius_annulusCondCentred_exp_le F_sc (β_sc m) hR1 hle hC_pos hC_small
        (hG_meas m R)).2
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [hM_nn]
    · have hgt : R_small < R := not_le.mp hle
      obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, hρ, hp_pos, hp_neg⟩ := hpyr R hgt huv
      have : NeZero M_c := hMc_nz
      set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
        (pow_nonneg (Nat.cast_nonneg R) 4)
      obtain ⟨hχ_c, hχ_bd, hχ_ext, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
      exact (ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid G_sc hs aSeq (β_sc m)
        hsc hR1 hρ (continuous_plaqCubeCellField hs 0) ha
        (fun U ↦ faithful_ballCondExpect_sub_fieldMean_le_two F_sc (β_sc m) R 0 U)
        hχ_c (fun U ↦ (hχ_bd U).1) (fun U ↦ (hχ_bd U).2) hχ_ext hp_pos hp_neg).2.1
  · filter_upwards [htail_ev] with m htail R hR1
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
      (pow_nonneg (Nat.cast_nonneg R) 4)
    have ht_pos : 0 < 1 / (a * 2 + 1) := div_pos zero_lt_one (by linarith [ha])
    obtain ⟨hχ_c, hχ_bd, _, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
    have hcompl := ymExpect4D_indicator_compl_softGoodExteriorEvent_le G_sc hs (β_sc m) R 0
      hχ_c (fun U ↦ (hχ_bd U).2) ht_pos
    have hdiv_eq : (R : ℝ) / (1 / (a * 2 + 1)) = (R : ℝ) * (a * 2 + 1) := by
      rw [div_eq_mul_inv, one_div, inv_inv]
    change ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      ((softGoodExteriorEvent G_sc F_sc.wilsonPlaq (β_sc m) N_m R 0
        (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1)))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤
      C_lf_bottle * Real.exp (-(kappaBanachUV * (R : ℝ)))
    exact (hcompl.trans_eq (by rw [hdiv_eq])).trans (htail R hR1)

end

end Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
