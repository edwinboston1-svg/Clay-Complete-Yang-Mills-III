/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

/-!
# Regional Chart Two-Loop Step Coefficient, Named-Amplitude Seam Weld, and Local Equipartition

## What this file proves

1. **Named-amplitude scoreboard seam closure
   (`hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid`
   and `uvWindowSpanningCutSet_and_J0_of_S6_and_clauses`)**:
   Constructs the continuum-cut two-loop radial model and weighted lattice two-point matching
   directly at the named amplitude of the cube field from the conditioned log-subgrid two-loop
   hypothesis along any divergent coupling schedule, and welds the four short-distance clauses
   directly into both two-loop target bundles and the spanning-cut-set Layer-2A target bundle.

2. **Volume-free weighted virial and Brascamp-Lieb plaquette equipartition on stiff chart boxes
   (`boxProbExpect_coord_virial_le_one`, `boxProbExpect_weighted_virial_le_sum`,
   `exists_isMinOn_boxSet_coord_variational_nonneg`, `banded_weighted_quadratic_coercive`,
   `weighted_virial_second_moment_le`, `torus4D_exp_siteInfDist_sum_le`, and
   `midConvex_chart_plaqDeficit_equipartition_le`)**:
   Proves coordinate-wise integration-by-parts virial bounds on symmetric chart boxes, coordinate
   first-order variational nonnegativity at compact-box minimizers, banded weighted quadratic
   stiffness preservation, dimension-free weighted second-moment bounds, four-dimensional torus
   exponential shell-sum ceilings free of torus side lengths, and midpoint-convex local plaquette
   deficit variance bounds.

3. **Symmetric finite-box parity cumulant expansion and universal two-loop step-to-model
   transmutation (`boxProbExpect_even_odd_eq_zero`, `boxProbExpect_parity_twoLoop_logRatio_le`,
   `hasenfratzStepInvariant`, `hasenfratzStepInvariant_cauchy_and_limit_of_twoLoopSandwich`,
   `twoLoopMatchWeight_stepCoupling_tendsto_zero`, and
   `twoLoopMatchWeight_wrongRatio_diverges_foil`)**:
   Proves exact parity cancellation of odd and half-integer perturbative moments on symmetric
   finite boxes leaving an inverse-square remainder, Cauchy convergence of the Hasenfratz step
   invariant along any Caswell-Jones dyadic coupling sandwich at the universal ratio 51 / 121,
   weighted convergence of the effective step-coupling two-point profile to the two-loop radial
   model, and divergence under any mismatched two-loop ratio.

## Domain of the theorems

Section 1 holds for all compact connected simple Lie groups and carrier-matched faithful matrix
carriers on four-dimensional dyadic tori along divergent coupling schedules. Section 2 holds on
symmetric boxes across all finite dimensions, all four-dimensional torus side lengths, and all
unitary matrix dimensions. Section 3 holds on all symmetric finite boxes and all compact connected
simple Lie groups.
GRADE AT ENTRY (2026-12-08, the desk; root 954; the text read has the digest
1285305449 164823).

WHAT IT BINDS. Section 1: Wilson's expectation ymExpect4D and the site correlators on the
cubes of the two-loop torus tower along a coupling schedule that tends to infinity, the
spanning-cut-set good event, the rescaled cube field, root 935's named statement
SpanningCutSetLogSubgridTwoLoopCoarseHyp (the finish line's S6), the two-loop radial model
twoLoopModelRadial at the amplitude cAFCube with the weight twoLoopMatchWeight, and the
three Layer-2A bundles (CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp,
CoverUVWindowGoodEventTwoLoopLayer2AHyp, root 626's CoverSpanningCutSetLayer2AHyp).
Section 2: the chart-box mean boxProbExpect on a symmetric box and the site distance of the
4D torus. Section 3: the box mean, the one-loop slope oneLoopBetaSlope4D and the two-loop
ratio twoLoopRatio4D of the group (51/121).

WHAT IT PROVES.
(1) hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid,
    uvWindowSpanningCutSet_and_J0_of_S6_and_clauses: THE TWO-POINT MATCHING AT THE NAMED
    AMPLITUDE. FROM S6's named statement along a coupling schedule that tends to infinity:
    a scale Lambda_YM > 0 and a model, continuous on the positive half line, that near 0
    equals the two-loop radial model AT THE AMPLITUDE cAFCube(d, Killing ratio, dimension
    of the group), with the lattice two-point matching of the rescaled cube field in the
    two-loop weight. And FROM the four clauses hmgf, hmid, S6 and hUrs, for a carrier whose
    plaquette function is the group's and whose c_R is the Killing ratio: the three
    Layer-2A bundles, root 626's among them.
(2) boxProbExpect_coord_virial_le_one, boxProbExpect_weighted_virial_le_sum,
    exists_isMinOn_boxSet_coord_variational_nonneg, banded_weighted_quadratic_coercive,
    weighted_virial_second_moment_le, torus4D_exp_siteInfDist_sum_le,
    midConvex_chart_plaqDeficit_equipartition_le: EQUIPARTITION ON A STIFF CHART BOX, FREE
    OF THE DIMENSION. Under exp(-H) on a symmetric box the mean of (x_i - c) d_i H is at
    most 1 for every coordinate i and every c in the interval, and the weighted sum over
    the coordinates is at most the sum of the weights; a continuous H has a minimizer on
    the box with the first-order sign condition in every coordinate; a matrix that is
    c_kappa-coercive in the plain sum of squares and has weighted row and column distortion
    at most d_off is (c_kappa - d_off)-coercive in the weighted form. FROM the weighted
    strong monotonicity of the gradient with modulus c_w beta: beta times the mean of the
    weighted sum of squares is at most (2 / c_w) sum of w_i
    + (2 / (c_w^2 beta)) sum of w_i (d_i H(0))^2. The sum over the 4D torus of
    exp(-gamma dist(x0, y)) is at most (2 / (1 - e^(-gamma/4)))^4 at every side. For a
    (c_kappa beta)-strongly midpoint convex H and a plaquette holonomy whose Frobenius
    deviation is L_p-Lipschitz: beta times the mean deficit is at most L_p^2 / (2 c_kappa)
    + (beta / 2) (mean of the Frobenius deviation)^2.
(3) boxProbExpect_even_odd_eq_zero, boxProbExpect_parity_twoLoop_logRatio_le,
    hasenfratzStepInvariant, hasenfratzStepInvariant_cauchy_and_limit_of_twoLoopSandwich,
    twoLoopMatchWeight_stepCoupling_tendsto_zero,
    twoLoopMatchWeight_wrongRatio_diverges_foil: THE TWO-LOOP COEFFICIENT OF THE STEP AND
    OF THE MODEL IS ONE NUMBER. An odd observable has mean 0 under an even action on a
    symmetric box. With an odd term V3 / sqrt(beta) and an even term V4 / beta, bounded by
    M3 and M4 on the box, and beta >= max(1, 4 (M3 + M4 + 1)^4 e^(M3 + M4)): the logarithm
    of the ratio of the two partition functions is ((1/2) E0[V3^2] - E0[V4]) / beta up to
    5 (M3 + M4 + 1)^4 e^(M3 + M4) / beta^2. For a sequence b(s) with
    |b(s+1) - b(s) - c1 log 2 - kappa c1^2 log 2 / b(s)| <= C_rem / b(s)^2, c1 the one-loop
    slope, kappa = 51/121, b(0) >= c1 and 2 C_rem <= c1 log 2 b(0)^2:
    b(s) >= b(0) + s c1 log 2 / 2, the quantity
    I(s) = b(s) / c1 - s log 2 - kappa log(b(s) / c1) is a Cauchy sequence, and it has a
    limit I_inf with |I(s) - I_inf| <= C_tail / b(s). FROM an effective coupling u_eff(r)
    within C_log log(log(1/(Lambda r))) / log(1/(Lambda r)) of the two-loop logarithm near
    0: the two-loop weight times |c_AF / (r^8 u_eff(r)^2) - the two-loop radial model|
    tends to 0. And for every kappa' >= 0 other than 51/121 and every scale Lambda' > 0 the
    two-loop weight times the difference of the two radial models tends to plus infinity.

HOW IT MEETS THE OTHER ROOTS. (1) closes the seam recorded on the proof line at 16.39 and
in the scoreboard's header (root 941): root 935's theorem gave the matching with its
amplitude under an existential quantifier, and root 626's bundle (the one root 936's weld
and the structure ClayCompleteYangMills4D ask) needs the amplitude cAFCube. Here it is
named, and the three bundles are reached from the same four clauses that the scoreboard
takes. (2) is the chart-box form of the equipartition that part (c) of the rung theorem
asks at the links next to a pocket (the proof line's 16.44 and 16.45): a bound of beta
times a mean deficit by a constant free of the dimension. (3) serves part (d) of the rung
theorem (the two-loop coefficient of the step, the same number in S1's increment and in
S6's model): FROM the two-loop step sandwich at the ratio 51/121 the step invariant has a
limit, which fixes the scale of the sequence; an effective coupling that tracks the
two-loop logarithm is matched by the radial model at the same ratio in the two-loop
weight; a radial model at any other ratio is not matched at any scale. The box statement
shows the mechanism of the coefficient: the half-integer powers cancel by parity and the
term of order 1 / beta is (1/2) E0[V3^2] - E0[V4].

ITS STRENGTH. (1) takes S6's named statement (and, for the three bundles, hmgf, hmid and
hUrs) as hypotheses; no statement of the module derives them. (2) and the two box
statements of (3) have no hypothesis beyond the ones they name; they are on chart boxes
and bind no lattice weight. The step-invariant statement takes the two-loop step sandwich
of the sequence b as a hypothesis, and twoLoopMatchWeight_stepCoupling_tendsto_zero takes
the tracking bound of u_eff; the foil has no hypothesis beyond its domain.

THE DOMAIN OF ITS THEOREMS. (1): every compact connected simple Lie group, every faithful
matrix carrier whose plaquette function is the group's, a positive confinement scale, a
nonzero base side, every coupling schedule that tends to infinity. (2): symmetric boxes of
every dimension, r > 0; every side of the 4D torus, gamma > 0; unitary matrices of every
dimension, c_kappa > 0, beta > 0. (3): symmetric boxes of every dimension; every compact
connected simple Lie group for the step invariant, the limit and the foil, c_AF > 0,
Lambda_YM > 0.

THE CONTROL WORKS: the false claim (the mean of the odd observable x under the even action
x^2 on the interval from -1 to 1 is 1; the module proves 0) is rejected with a type
mismatch at the claim, LEAN_RC=1, in the control run here with its evenness argument
proved by simp only with Pi.neg_apply and ring (records in unify/agy/land/ctl_r954; the
same argument with the true value 0 compiles, LEAN_RC=0). The control as staged at 20:40
(its evenness argument written dsimp only and ring; a copy and its record are kept in the
same folder) ends LEAN_RC=1 on that tactic line, before the claim is compared; the other
session has prepared the same repair for the staging folder.

Every one of the fifteen names of the module's header is a declaration of the module; its
probe has sixteen axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

noncomputable section

/-! ## Section 1. Named-amplitude scoreboard seam closure for S6 and Layer-2A J0 weld -/

private lemma euclidNorm4_add_le_rctlc (a b : Spacetime4) :
    euclidNorm4 (a + b) ≤ euclidNorm4 a + euclidNorm4 b := by
  have ha : 0 ≤ euclidNormSq4 a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ euclidNormSq4 b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤
      euclidNormSq4 a * euclidNormSq4 b := by
    have hlag : euclidNormSq4 a * euclidNormSq4 b -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
        (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by
      rw [euclidNormSq4_eq, euclidNormSq4_eq]; ring
    have hnn : 0 ≤
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
        (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by positivity
    linarith
  have hprod : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤
      Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b) := by
    have hsq_rt : (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) ^ 2 =
        euclidNormSq4 a * euclidNormSq4 b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [← hsq_rt] at hcs
    exact (abs_le_of_sq_le_sq' hcs (by positivity)).2
  unfold euclidNorm4
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (Real.sqrt (euclidNormSq4 a) + Real.sqrt (euclidNormSq4 b)) ^ 2 =
      euclidNormSq4 a + euclidNormSq4 b +
        2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by
    calc (Real.sqrt (euclidNormSq4 a) + Real.sqrt (euclidNormSq4 b)) ^ 2
        = (Real.sqrt (euclidNormSq4 a)) ^ 2 + (Real.sqrt (euclidNormSq4 b)) ^ 2 +
            2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by ring
      _ = euclidNormSq4 a + euclidNormSq4 b +
            2 * (Real.sqrt (euclidNormSq4 a) * Real.sqrt (euclidNormSq4 b)) := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h2 : euclidNormSq4 (a + b) =
      euclidNormSq4 a + euclidNormSq4 b +
        2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]; ring
  rw [h1, h2]
  linarith

private lemma ymExpect4D_indicator_excision_rctlc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hf_bd : ∀ U, |f U| ≤ M) :
    |ymExpect4D G s β N f| ≤ M ∧
    |ymExpect4D G s β N f - condExpectMatch4D G s β N E f| ≤
      4 * M * ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) := by
  set p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)))
  set P_E := ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))
  set μ := linkHaar4D G N
  set Z := wilsonPartition4D G s β N
  have hZ_pos : 0 < Z := wilsonPartition4D_pos G hs β N
  have hB_cont : Continuous (wilsonBoltzmann4D s β (N := N)) :=
    continuous_wilsonBoltzmann4D G hs β
  have hB_nn : ∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U :=
    fun _ ↦ (Real.exp_pos _).le
  have h1_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * f U) μ :=
    (hB_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_mul : ∀ (A : Set (Link4D N → G)) (g : (Link4D N → G) → ℝ),
      (fun U ↦ wilsonBoltzmann4D s β U * Set.indicator A g U) =
        Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * g U) := fun A g ↦ by
    funext U
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
  have hsplit_any : ∀ (g : (Link4D N → G) → ℝ), Continuous g →
      ymExpect4D G s β N g =
        ymExpect4D G s β N (Set.indicator E g) + ymExpect4D G s β N (Set.indicator Eᶜ g) := by
    intro g hg
    have hg_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * g U) μ :=
      (hB_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [← add_div, hind_mul E g, hind_mul Eᶜ g,
      ← integral_add (hg_int.indicator hE) (hg_int.indicator hE.compl)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E
    · have hUc : U ∉ Eᶜ := fun hc ↦ hc hU
      dsimp only
      rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hUc, add_zero]
    · have hUc : U ∈ Eᶜ := hU
      dsimp only
      rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hUc, zero_add]
  have hsum1 : P_E + p_bad = 1 := by
    have h1 := hsplit_any (fun _ ↦ (1 : ℝ)) continuous_const
    have hconst1 : ymExpect4D G s β N (fun _ ↦ (1 : ℝ)) = 1 := by
      unfold ymExpect4D
      simp only [mul_one]
      exact div_self hZ_pos.ne'
    linarith
  have hp_nn : 0 ≤ p_bad := by
    dsimp only [p_bad]
    unfold ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
    rw [congrFun (hind_mul Eᶜ (fun _ ↦ (1 : ℝ))) U]
    exact Set.indicator_nonneg (fun V _ ↦ by rw [mul_one]; exact hB_nn V) U
  have hPE_half : 1 / 2 ≤ P_E := by linarith
  have hPE_pos : 0 < P_E := by linarith
  have hbd_ind : ∀ (A : Set (Link4D N → G)), MeasurableSet A →
      |ymExpect4D G s β N (Set.indicator A f)| ≤
        M * ymExpect4D G s β N (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
    intro A hA
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc, hind_mul A f,
      hind_mul A (fun _ ↦ (1 : ℝ))]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    calc |∫ U, Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U ∂μ|
        ≤ ∫ U, |Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, M * Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) U ∂μ := by
          refine integral_mono (hf_int.indicator hA).abs ((h1_int.indicator hA).const_mul M)
            fun U ↦ ?_
          by_cases hU : U ∈ A
          · simp only [Set.indicator_of_mem hU, abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, abs_zero, mul_zero]
  have hbd_full : |ymExpect4D G s β N f| ≤ M := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ U, wilsonBoltzmann4D s β U * f U ∂μ|
        ≤ ∫ U, |wilsonBoltzmann4D s β U * f U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ U, M * (wilsonBoltzmann4D s β U * (1 : ℝ)) ∂μ :=
          integral_mono hf_int.abs (h1_int.const_mul M) fun U ↦ by
            rw [abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
      _ = M * Z := by rw [integral_const_mul]; simp only [mul_one]; rfl
  refine ⟨hbd_full, ?_⟩
  have hsplit_f := hsplit_any f hf_cont
  have hrew : ymExpect4D G s β N f - condExpectMatch4D G s β N E f =
      (ymExpect4D G s β N (Set.indicator Eᶜ f) - p_bad * ymExpect4D G s β N f) / P_E := by
    change ymExpect4D G s β N f - ymExpect4D G s β N (Set.indicator E f) / P_E = _
    have hE_eq : ymExpect4D G s β N (Set.indicator E f) =
        ymExpect4D G s β N f - ymExpect4D G s β N (Set.indicator Eᶜ f) := by linarith
    have hP_eq : P_E = 1 - p_bad := by linarith
    rw [hE_eq]
    field_simp [hPE_pos.ne']
    rw [hP_eq]
    ring
  rw [hrew, abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
  have hnum : |ymExpect4D G s β N (Set.indicator Eᶜ f) - p_bad * ymExpect4D G s β N f| ≤
      2 * M * p_bad := by
    have h1 := hbd_ind Eᶜ hE.compl
    have h2 : |p_bad * ymExpect4D G s β N f| ≤ p_bad * M := by
      rw [abs_mul, abs_of_nonneg hp_nn]
      exact mul_le_mul_of_nonneg_left hbd_full hp_nn
    have htri := abs_sub (ymExpect4D G s β N (Set.indicator Eᶜ f))
      (p_bad * ymExpect4D G s β N f)
    linarith
  have hden : 2 * M * p_bad ≤ (4 * M * p_bad) * P_E := by
    have hmp_nn : 0 ≤ M * p_bad := mul_nonneg _hM hp_nn
    calc 2 * M * p_bad = (4 * (M * p_bad)) * (1 / 2) := by ring
      _ ≤ (4 * (M * p_bad)) * P_E :=
          mul_le_mul_of_nonneg_left hPE_half (mul_nonneg (by norm_num) hmp_nn)
      _ = (4 * M * p_bad) * P_E := by ring
  exact hnum.trans hden

private lemma spanningCutSet_siteCorr2_excision_tendsto_zero_rctlc
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf ε₀ : ℝ} (hℓ : 0 < ℓ_conf) (hε₀ : 0 < ε₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∃ ε_exc : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_exc m) ∧
      Tendsto ε_exc atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        let N_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
        let φ_m := rescaledCubeField L_sc.carrier Z_m (β_sc m) (cube4 N_m)
        let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
        ∀ x : SpacetimeN 2,
          |siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m 2 x -
            condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m E_m
              φ_m x| ≤ ε_exc m := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hcR : 0 < killingRatio L_sc := killingRatio_pos L_sc
  have hκ : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  set C_lf : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hClf_pos : 0 < C_lf := by
    dsimp only [C_lf]
    have hlog_pos : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  let p_tail : ℕ → ℝ := fun m ↦
    C_lf * Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ)))
  let ε_exc : ℕ → ℝ := fun m ↦
    16 * (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) ^ 2 * p_tail m
  have hZ_pos : ∀ m : ℕ, 0 < canonicalCubeScale (killingRatio L_sc)
      (twoLoopSpacing ℓ_conf M₁) m := by
    intro m
    have ha := (twoLoopSpacing_properties hℓ hM₁).1 m
    unfold canonicalCubeScale
    positivity
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_exc m := fun m ↦ by
    dsimp only [ε_exc, p_tail]
    have hZ := hZ_pos m
    positivity
  have hp_zero : Tendsto p_tail atTop (𝓝 0) := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have harg_top : Tendsto (fun m : ℕ ↦ kappaBanachUV * (dyadicConfBase M₁ m : ℝ))
        atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hκ hM₁R) h2_top
      refine h1.congr fun m ↦ ?_
      unfold dyadicConfBase
      push_cast
      ring
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_top)
    simpa only [p_tail, mul_zero] using hexp0.const_mul C_lf
  have hε_zero : Tendsto ε_exc atTop (𝓝 0) := by
    let C₀ : ℝ := (killingRatio L_sc)⁻¹ * ((M₁ : ℝ) / ℓ_conf) ^ 4
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 9
    let A_c : ℝ := 16 * C₀ ^ 2 * C_lf * (Nat.factorial 9 : ℝ) /
      (kappaBanachUV * (M₁ : ℝ)) ^ 9
    have hmaj_zero : Tendsto (fun m : ℕ ↦ A_c * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A_c
    refine squeeze_zero hε_nn (fun m ↦ ?_) hmaj_zero
    have ha_eq : twoLoopSpacing ℓ_conf M₁ m = ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m) := by
      have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 m
      unfold dyadicConfBase at h1
      have hden : (M₁ : ℝ) * (2 : ℝ) ^ m ≠ 0 := by positivity
      push_cast at h1
      field_simp [hden] at h1 ⊢
      linarith
    have hZ_eq : canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m =
        C₀ * ((2 : ℝ) ^ m) ^ 4 := by
      unfold canonicalCubeScale
      rw [ha_eq, inv_div, div_pow, mul_pow]
      dsimp only [C₀]
      field_simp [hℓ.ne']
    have hR_eq : (dyadicConfBase M₁ m : ℝ) = (M₁ : ℝ) * (2 : ℝ) ^ m := by
      unfold dyadicConfBase
      push_cast
      ring
    have harg_pos : 0 < kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m) := by positivity
    have hexp_ge := Real.pow_div_factorial_le_exp
      (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) harg_pos.le 9
    have hexp_inv : Real.exp (-(kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m))) ≤
        (Nat.factorial 9 : ℝ) / (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) ^ 9 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos harg_pos 9), inv_mul_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith
    dsimp only [ε_exc, p_tail]
    rw [hZ_eq, hR_eq, mul_pow, ← pow_mul]
    calc 16 * (C₀ ^ 2 * ((2 : ℝ) ^ m) ^ 8) *
            (C_lf * Real.exp (-(kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m))))
        ≤ 16 * (C₀ ^ 2 * ((2 : ℝ) ^ m) ^ 8) *
            (C_lf * ((Nat.factorial 9 : ℝ) /
              (kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m)) ^ 9)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_inv hClf_pos.le) (by positivity)
      _ = A_c * (1 / 2 : ℝ) ^ m := by
          dsimp only [A_c]
          have hne8 : ((2 : ℝ) ^ m) ^ 8 ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hneκ : (kappaBanachUV * (M₁ : ℝ)) ^ 9 ≠ 0 := by positivity
          rw [show kappaBanachUV * ((M₁ : ℝ) * (2 : ℝ) ^ m) =
            (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m by ring,
            mul_pow (kappaBanachUV * (M₁ : ℝ)) ((2 : ℝ) ^ m) 9,
            pow_succ ((2 : ℝ) ^ m) 8, one_div, inv_pow]
          field_simp [hne8, hne2, hneκ]
  have hs_cont : Continuous L_sc.carrier.wilsonPlaq := L_sc.carrier.continuous_wilsonPlaq
  have habs_s : ∀ u : G_sc, |L_sc.carrier.wilsonPlaq u| ≤ L_sc.carrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le L_sc.carrier
  have hs1_pos : 0 < L_sc.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L_sc.carrier
  refine ⟨ε_exc, hε_nn, hε_zero, ?_⟩
  filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top,
    hp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hhlf hp_le
  set N_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
  set φ_m := rescaledCubeField L_sc.carrier Z_m (β_sc m) (cube4 N_m)
  set E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
  have hR1 : 1 ≤ dyadicConfBase M₁ m := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hM₁
  have hbad_le : ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
      (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_tail m := by
    rw [← hplaq]
    exact hhlf N_m (2 ^ K m * dyadicConfBase M₁ m) (dyadicConfBase M₁ m) rfl hR1
  have hbad_half : ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
      (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 1 / 2 :=
    hbad_le.trans hp_le
  have hE_meas : MeasurableSet E_m :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  have hφ_cont : ∀ z : Site4D (cube4 N_m), Continuous (φ_m z) :=
    fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hmean_bd : |fieldMean L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
      (plaqCubeCellField L_sc.carrier.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean
    exact (ymExpect4D_indicator_excision_rctlc hs_cont (β_sc m) (cube4 N_m) hE_meas hbad_half
      (continuous_plaqCubeCellField hs_cont 0) zero_le_one
      (fun U ↦ abs_plaqCubeCellField_le L_sc.carrier.wilsonPlaq habs_s hs1_pos 0 U)).1
  have hZ_nn : 0 ≤ Z_m := (hZ_pos m).le
  have hφ_bd : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      |φ_m z U| ≤ 2 * Z_m := by
    intro z U
    dsimp only [φ_m]
    unfold rescaledCubeField aff
    rw [abs_mul, abs_of_nonneg hZ_nn]
    have hcz : |plaqCubeCellField L_sc.carrier.wilsonPlaq z U -
        fieldMean L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
          (plaqCubeCellField L_sc.carrier.wilsonPlaq)| ≤ 2 := by
      calc |plaqCubeCellField L_sc.carrier.wilsonPlaq z U -
              fieldMean L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
                (plaqCubeCellField L_sc.carrier.wilsonPlaq)|
          ≤ |plaqCubeCellField L_sc.carrier.wilsonPlaq z U| +
              |fieldMean L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
                (plaqCubeCellField L_sc.carrier.wilsonPlaq)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (abs_plaqCubeCellField_le L_sc.carrier.wilsonPlaq habs_s hs1_pos z U) hmean_bd
        _ = 2 := by norm_num
    calc 2 * Z_m ≥ Z_m * |plaqCubeCellField L_sc.carrier.wilsonPlaq z U -
            fieldMean L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
              (plaqCubeCellField L_sc.carrier.wilsonPlaq)| := by
          have := mul_le_mul_of_nonneg_left hcz hZ_nn
          linarith
      _ = _ := rfl
  dsimp only
  intro x
  set f_x : (Link4D (cube4 N_m) → G_sc) → ℝ :=
    fun U ↦ ∏ i : Fin 2, φ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x i)) U
  have hfx_cont : Continuous f_x :=
    continuous_finsetProd _ fun i _ ↦ hφ_cont (idxSite (cube4 N_m) (cellIdx a_m 2 x i))
  have hfx_bd : ∀ U, |f_x U| ≤ 4 * Z_m ^ 2 := by
    intro U
    dsimp only [f_x]
    rw [Fin.prod_univ_two, abs_mul]
    have b0 := hφ_bd (idxSite (cube4 N_m) (cellIdx a_m 2 x 0)) U
    have b1 := hφ_bd (idxSite (cube4 N_m) (cellIdx a_m 2 x 1)) U
    have hm := mul_le_mul b0 b1 (abs_nonneg _) (by positivity)
    calc |φ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x 0)) U| *
            |φ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x 1)) U|
        ≤ (2 * Z_m) * (2 * Z_m) := hm
      _ = 4 * Z_m ^ 2 := by ring
  have hexc := (ymExpect4D_indicator_excision_rctlc hs_cont (β_sc m) (cube4 N_m) hE_meas
    hbad_half hfx_cont (by positivity) hfx_bd).2
  have h16 : 4 * (4 * Z_m ^ 2) *
      ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
        (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 16 * Z_m ^ 2 * p_tail m := by
    have hmul := mul_le_mul_of_nonneg_left hbad_le (show 0 ≤ 16 * Z_m ^ 2 by positivity)
    linarith
  exact hexc.trans h16

/-- Closes the Root-935 existential-amplitude seam by exporting two-loop lattice two-point
    matching directly at the named cube-field amplitude
    `cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)`. -/
theorem hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hcoarse : SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    ∃ (Λ_YM : ℝ) (mdl₂ : ℝ → ℝ),
      0 < Λ_YM ∧
      ContinuousOn mdl₂ (Set.Ioi 0) ∧
      (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        mdl₂ r = twoLoopModelRadial
          (cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc))
          (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
      LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
        (twoLoopSpacing ℓ_conf M₁) β_sc
        (fun m ↦ rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
        (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ := by
  obtain ⟨ε₀, Λ_YM, hε₀, hΛ, hcond_match⟩ := hcoarse
  set c_AF : ℝ := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
  have hκ_nn : 0 ≤ twoLoopRatio4D G_sc L_sc := by
    rw [twoLoopRatio4D_eq G_sc L_sc]
    norm_num
  set r_cut : ℝ := Real.exp (-1) / Λ_YM
  have hrcut_pos : 0 < r_cut := div_pos (Real.exp_pos (-1)) hΛ
  let mdl₂ : ℝ → ℝ := twoLoopModelCut c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r_cut
  have hmdl_cont : ContinuousOn mdl₂ (Set.Ioi 0) :=
    continuousOn_twoLoopModelCut c_AF hκ_nn hΛ
  have hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r :=
    twoLoopModelCut_eventuallyEq c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM hrcut_pos
  obtain ⟨ε_exc, _, hε_zero, hev_exc⟩ :=
    spanningCutSet_siteCorr2_excision_tendsto_zero_rctlc (M₁ := M₁) L_sc F_sc hplaq hℓ hε₀ K
      hβ_top
  refine ⟨Λ_YM, mdl₂, hΛ, hmdl_cont, hmdl_eq, ?_⟩
  intro ε hε
  obtain ⟨r₁, hr₁_pos, hr₁_cond⟩ := hcond_match (ε / 2) (half_pos hε)
  refine ⟨min r₁ ((2 / 3 : ℝ) * r_cut), lt_min hr₁_pos (by positivity),
    fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  have hr_le1 : r ≤ r₁ := hr_le.trans (min_le_left _ _)
  have hr_lerc : r ≤ (2 / 3 : ℝ) * r_cut := hr_le.trans (min_le_right _ _)
  set wt_r : ℝ := twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM r
  have hwt_nn : 0 ≤ wt_r := twoLoopMatchWeight_nonneg _ _ _
  set η_r : ℝ := (ε / 2) / (wt_r + 1)
  have hη_pos : 0 < η_r := div_pos (half_pos hε) (by linarith)
  filter_upwards [eventually_ge_atTop (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r),
    hr₁_cond r hr_pos hr_le1 hδ h4δ, hev_exc,
    hε_zero.eventually (Iic_mem_nhds hη_pos)] with m hsm hm_cond hm_exc hm_η x hx0 hx1
  have hdx_hi : euclidNorm4 (x 0 - x 1) ≤ r_cut := by
    have hu : euclidNorm4 (x 0) ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ.le, hx0⟩
    have hw : euclidNorm4 (x 1 - ![r, 0, 0, 0]) ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ.le, hx1⟩
    have hax : euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r := by
      unfold euclidNorm4
      have hsq : euclidNormSq4 (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
        rw [euclidNormSq4_eq]
        simp
      rw [hsq, Real.sqrt_sq hr_pos.le]
    have hneg_norm : ∀ v : Spacetime4, euclidNorm4 (-v) = euclidNorm4 v := by
      intro v
      unfold euclidNorm4
      rw [euclidNormSq4_eq, euclidNormSq4_eq]
      simp
    have hdec : x 0 - x 1 =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(![r, 0, 0, 0] : Spacetime4) := by abel
    have ht1 := euclidNorm4_add_le_rctlc
      (x 0 + -(x 1 - ![r, 0, 0, 0])) (-(![r, 0, 0, 0] : Spacetime4))
    have ht2 := euclidNorm4_add_le_rctlc (x 0) (-(x 1 - ![r, 0, 0, 0]))
    rw [← hdec, hneg_norm, hax] at ht1
    rw [hneg_norm] at ht2
    linarith
  have hmdl_dx : mdl₂ (euclidNorm4 (x 0 - x 1)) =
      twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1)) := by
    dsimp only [mdl₂]
    unfold twoLoopModelCut
    rw [min_eq_left hdx_hi]
  rw [hmdl_dx]
  have h1 := hm_cond hsm x hx0 hx1
  dsimp only at h1
  have h2 : wt_r *
      |siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
        condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) x| ≤ ε / 2 := by
    calc wt_r * |_ - _|
        ≤ wt_r * η_r := mul_le_mul_of_nonneg_left ((hm_exc x).trans hm_η) hwt_nn
      _ ≤ (wt_r + 1) * η_r := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) (by linarith : wt_r + 1 ≠ 0)
  have htri := abs_add_le
    (siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ_conf M₁ m)
        (rescaledCubeField L_sc.carrier
           (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
           (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
      condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) x)
    (condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) x -
      twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1)))
  rw [sub_add_sub_cancel] at htri
  have hmul_tri := mul_le_mul_of_nonneg_left htri hwt_nn
  linarith

/-- Direct seam-free weld from `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (S6) together with
    `hmgf`, `hmid`, and `hUrs` into all three Layer-2A target bundles including Root 626's
    `CoverSpanningCutSetLayer2AHyp`. -/
theorem uvWindowSpanningCutSet_and_J0_of_S6_and_clauses
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hmid : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦
              schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k,
              euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
              ε_mid m))
    (hS6 : SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc)
    {T₀ : SeparatedTestQuadruple4D} {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrs : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖) :
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨Λ_YM, mdl₂, hΛ, hmdl_cont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid L_sc F_sc hplaq hℓ M₁ K hβ_top hS6
  exact uvWindowSpanningCutSet_and_goodEvent_of_clauses L_sc F_sc hplaq hcR hβ_top
    hC₀ hM_mgf huv_pos huv_le1 hε₀ hmgf hmid hΛ hmdl_cont hmdl_eq hmatch hδ4 hUrs

/-! ## Section 2. Volume-free weighted virial and Brascamp-Lieb plaquette equipartition -/

private lemma intervalIntegral_virial_le {r c : ℝ} (hr : 0 < r) (hc : c ∈ Set.Icc (-r) r)
    {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g (g' t) t) :
    ∫ t in (-r)..r, (t - c) * g' t * Real.exp (-g t) ≤
      ∫ t in (-r)..r, Real.exp (-g t) := by
  have hle : -r ≤ r := by linarith
  let φ : ℝ → ℝ := fun t ↦ (t - c) * Real.exp (-g t)
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-g t) - (t - c) * g' t * Real.exp (-g t)
  have hφ_deriv : ∀ t ∈ Set.uIcc (-r) r, HasDerivAt φ (ψ t) t := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-g s)) (Real.exp (-g t) * (-g' t)) t := by
      have hd := ((hderiv t ht).neg).exp
      exact hd
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    dsimp only [ψ]
    ring
  have hexp_cont : Continuous fun t : ℝ ↦ Real.exp (-g t) := Real.continuous_exp.comp hg.neg
  have hvir_cont : Continuous fun t : ℝ ↦ (t - c) * g' t * Real.exp (-g t) :=
    ((continuous_id.sub continuous_const).mul hg').mul hexp_cont
  have hψ_int : IntervalIntegrable ψ (volume : Measure ℝ) (-r) r :=
    (hexp_cont.sub hvir_cont).intervalIntegrable (μ := (volume : Measure ℝ)) (-r) r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hψ_int
  have hbnd_nn : 0 ≤ φ r - φ (-r) := by
    dsimp only [φ]
    have hrc1 : 0 ≤ r - c := by linarith [hc.2]
    have hrc2 : 0 ≤ r + c := by linarith [hc.1]
    have he1 : 0 ≤ (r - c) * Real.exp (-g r) := mul_nonneg hrc1 (Real.exp_pos _).le
    have he2 : 0 ≤ (r + c) * Real.exp (-g (-r)) := mul_nonneg hrc2 (Real.exp_pos _).le
    have hrew : (r - c) * Real.exp (-g r) - (-r - c) * Real.exp (-g (-r)) =
        (r - c) * Real.exp (-g r) + (r + c) * Real.exp (-g (-r)) := by ring
    linarith
  have hsub := intervalIntegral.integral_sub
    (hexp_cont.intervalIntegrable (μ := (volume : Measure ℝ)) (-r) r)
    (hvir_cont.intervalIntegrable (μ := (volume : Measure ℝ)) (-r) r)
  dsimp only [ψ] at hftc
  linarith

private lemma update_finCons_zero {D : ℕ} (x₀ : ℝ) (xs : Fin D → ℝ) (t : ℝ) :
    Function.update (@Fin.cons D (fun _ ↦ ℝ) x₀ xs) 0 t =
      @Fin.cons D (fun _ ↦ ℝ) t xs := by
  funext k
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · simp only [Function.update_self, Fin.cons_zero]
  · have hne : m.succ ≠ 0 := Fin.succ_ne_zero m
    simp only [Function.update_of_ne hne, Fin.cons_succ]

private lemma update_finCons_succ {D : ℕ} (x₀ : ℝ) (xs : Fin D → ℝ) (j : Fin D) (t : ℝ) :
    Function.update (@Fin.cons D (fun _ ↦ ℝ) x₀ xs) j.succ t =
      @Fin.cons D (fun _ ↦ ℝ) x₀ (Function.update xs j t) := by
  funext k
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · have hne : (0 : Fin (D + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [Function.update_of_ne hne, Fin.cons_zero]
  · by_cases h : m = j
    · subst h
      simp only [Function.update_self, Fin.cons_succ]
    · have hne : m.succ ≠ j.succ := fun hs ↦ h (Fin.succ_injective D hs)
      simp only [Function.update_of_ne hne, Fin.cons_succ, Function.update_of_ne h]

private lemma continuous_finCons_joint (D : ℕ) :
    Continuous (fun p : (Fin 1 → ℝ) × (Fin D → ℝ) ↦
      @Fin.cons D (fun _ ↦ ℝ) (p.1 0) p.2) := by
  refine continuous_pi fun k ↦ ?_
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · exact (continuous_apply (0 : Fin 1)).comp continuous_fst
  · exact (continuous_apply m).comp continuous_snd

private lemma boxIterIntegral_coord_virial_le :
    ∀ (D : ℕ) {r c : ℝ}, 0 < r → c ∈ Set.Icc (-r) r →
    ∀ {H : (Fin D → ℝ) → ℝ} {dH : Fin D → (Fin D → ℝ) → ℝ},
      Continuous H → (∀ j : Fin D, Continuous (dH j)) →
      (∀ (j : Fin D) (x : Fin D → ℝ), (∀ k : Fin D, x k ∈ Set.Icc (-r) r) →
        ∀ t ∈ Set.Icc (-r) r,
          HasDerivAt (fun s : ℝ ↦ H (Function.update x j s))
            (dH j (Function.update x j t)) t) →
      ∀ i : Fin D,
        boxIterIntegral D (-r) r (fun x ↦ (x i - c) * dH i x * Real.exp (-H x)) ≤
          boxIterIntegral D (-r) r (fun x ↦ Real.exp (-H x))
  | 0, _, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | D + 1, r, c, hr, hc, H, dH, hH, hdH, hderiv, i => by
      have hle : -r ≤ r := by linarith
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · -- Coordinate 0: exchange outer 1D integral and inner D-dim boxIterIntegral.
        let K₁ : (Fin 1 → ℝ) → (Fin D → ℝ) → ℝ := fun y xs ↦
          (y 0 - c) * dH 0 (@Fin.cons D (fun _ ↦ ℝ) (y 0) xs) *
            Real.exp (-H (@Fin.cons D (fun _ ↦ ℝ) (y 0) xs))
        let K₂ : (Fin 1 → ℝ) → (Fin D → ℝ) → ℝ := fun y xs ↦
          Real.exp (-H (@Fin.cons D (fun _ ↦ ℝ) (y 0) xs))
        have hfc : Continuous (fun p : (Fin 1 → ℝ) × (Fin D → ℝ) ↦
            @Fin.cons D (fun _ ↦ ℝ) (p.1 0) p.2) :=
          continuous_finCons_joint D
        have hK₂_cont : Continuous (fun p : (Fin 1 → ℝ) × (Fin D → ℝ) ↦ K₂ p.1 p.2) :=
          Real.continuous_exp.comp (hH.comp hfc).neg
        have hK₁_cont : Continuous (fun p : (Fin 1 → ℝ) × (Fin D → ℝ) ↦ K₁ p.1 p.2) :=
          ((((continuous_apply (0 : Fin 1)).comp continuous_fst).sub continuous_const).mul
            ((hdH 0).comp hfc)).mul hK₂_cont
        have hlhs : boxIterIntegral (D + 1) (-r) r
            (fun x ↦ (x 0 - c) * dH 0 x * Real.exp (-H x)) =
            boxIterIntegral 1 (-r) r (fun y ↦ boxIterIntegral D (-r) r (fun xs ↦ K₁ y xs)) := by
          simp only [boxIterIntegral, K₁, Fin.cons_zero]
        have hrhs : boxIterIntegral (D + 1) (-r) r (fun x ↦ Real.exp (-H x)) =
            boxIterIntegral 1 (-r) r (fun y ↦ boxIterIntegral D (-r) r (fun xs ↦ K₂ y xs)) := by
          simp only [boxIterIntegral, K₂, Fin.cons_zero]
        rw [hlhs, hrhs, boxIterIntegral_swap hle 1 D hK₁_cont,
          boxIterIntegral_swap hle 1 D hK₂_cont]
        have h1_cont : Continuous (fun xs : Fin D → ℝ ↦
            boxIterIntegral 1 (-r) r (fun y ↦ K₁ y xs)) :=
          continuous_boxIterIntegral_parameter 1 (-r) r
            (hK₁_cont.comp (continuous_snd.prodMk continuous_fst))
        have h2_cont : Continuous (fun xs : Fin D → ℝ ↦
            boxIterIntegral 1 (-r) r (fun y ↦ K₂ y xs)) :=
          continuous_boxIterIntegral_parameter 1 (-r) r
            (hK₂_cont.comp (continuous_snd.prodMk continuous_fst))
        refine boxIterIntegral_mono_on_box hle D h1_cont h2_cont fun xs hxs ↦ ?_
        simp only [boxIterIntegral, K₁, K₂, Fin.cons_zero]
        have hcons_cont : Continuous (fun s : ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) s xs) := by
          refine continuous_pi fun k ↦ ?_
          refine Fin.cases continuous_id (fun m ↦ continuous_const) k
        have hg_cont : Continuous (fun s : ℝ ↦ H (@Fin.cons D (fun _ ↦ ℝ) s xs)) :=
          hH.comp hcons_cont
        have hg'_cont : Continuous (fun s : ℝ ↦ dH 0 (@Fin.cons D (fun _ ↦ ℝ) s xs)) :=
          (hdH 0).comp hcons_cont
        refine intervalIntegral_virial_le hr hc hg_cont hg'_cont fun t ht ↦ ?_
        have hx_box : ∀ k : Fin (D + 1),
            (@Fin.cons D (fun _ ↦ ℝ) c xs) k ∈ Set.Icc (-r) r := by
          intro k
          refine Fin.cases hc (fun m ↦ hxs m) k
        have hd := hderiv 0 (@Fin.cons D (fun _ ↦ ℝ) c xs) hx_box t ht
        simpa only [update_finCons_zero] using hd
      · -- Coordinate j.succ: direct induction inside outer x₀ integral.
        simp only [boxIterIntegral, Fin.cons_succ]
        have hfc : Continuous (fun p : ℝ × (Fin D → ℝ) ↦
            @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
          refine continuous_pi fun k ↦ ?_
          refine Fin.cases continuous_fst (fun m ↦ (continuous_apply m).comp continuous_snd) k
        have hF₂ : Continuous (fun p : ℝ × (Fin D → ℝ) ↦
            Real.exp (-H (@Fin.cons D (fun _ ↦ ℝ) p.1 p.2))) :=
          Real.continuous_exp.comp (hH.comp hfc).neg
        have hF₁ : Continuous (fun p : ℝ × (Fin D → ℝ) ↦
            (p.2 j - c) * dH j.succ (@Fin.cons D (fun _ ↦ ℝ) p.1 p.2) *
              Real.exp (-H (@Fin.cons D (fun _ ↦ ℝ) p.1 p.2))) :=
          ((((continuous_apply j).comp continuous_snd).sub continuous_const).mul
            ((hdH j.succ).comp hfc)).mul hF₂
        have ho₁ : Continuous (fun x₀ : ℝ ↦ boxIterIntegral D (-r) r
            (fun xs ↦ (xs j - c) * dH j.succ (@Fin.cons D (fun _ ↦ ℝ) x₀ xs) *
              Real.exp (-H (@Fin.cons D (fun _ ↦ ℝ) x₀ xs)))) :=
          continuous_boxIterIntegral_parameter D (-r) r hF₁
        have ho₂ : Continuous (fun x₀ : ℝ ↦ boxIterIntegral D (-r) r
            (fun xs ↦ Real.exp (-H (@Fin.cons D (fun _ ↦ ℝ) x₀ xs)))) :=
          continuous_boxIterIntegral_parameter D (-r) r hF₂
        refine intervalIntegral.integral_mono_on hle
          (ho₁.intervalIntegrable (-r) r) (ho₂.intervalIntegrable (-r) r) fun x₀ hx₀ ↦ ?_
        have hcons_x₀ : Continuous (fun xs : Fin D → ℝ ↦
            @Fin.cons D (fun _ ↦ ℝ) x₀ xs) := by
          refine continuous_pi fun k ↦ ?_
          refine Fin.cases continuous_const (fun m ↦ continuous_apply m) k
        exact boxIterIntegral_coord_virial_le D hr hc (hH.comp hcons_x₀)
          (fun m ↦ (hdH m.succ).comp hcons_x₀)
          (fun m xs hxs t ht ↦ by
            have hx_box : ∀ k : Fin (D + 1),
                (@Fin.cons D (fun _ ↦ ℝ) x₀ xs) k ∈ Set.Icc (-r) r := by
              intro k
              refine Fin.cases hx₀ (fun q ↦ hxs q) k
            have hd := hderiv m.succ (@Fin.cons D (fun _ ↦ ℝ) x₀ xs) hx_box t ht
            dsimp only [Function.comp_apply]
            simpa only [update_finCons_succ] using hd) j

/-- Exact single-coordinate virial integration-by-parts bound on `[-r, r]^D`: for every
    coordinate `i : Fin D` and center `c ∈ [-r, r]`, the expectation of `(x i - c) * dH i x`
    under `exp(-H)` is at most `1`. -/
theorem boxProbExpect_coord_virial_le_one {D : ℕ} {r c : ℝ} (hr : 0 < r)
    (hc : c ∈ Set.Icc (-r) r) {H : (Fin D → ℝ) → ℝ} {dH : Fin D → (Fin D → ℝ) → ℝ}
    (hH : Continuous H) (hdH : ∀ j : Fin D, Continuous (dH j))
    (hderiv : ∀ (j : Fin D) (x : Fin D → ℝ), (∀ k : Fin D, x k ∈ Set.Icc (-r) r) →
      ∀ t ∈ Set.Icc (-r) r,
        HasDerivAt (fun s : ℝ ↦ H (Function.update x j s))
          (dH j (Function.update x j t)) t)
    (i : Fin D) :
    boxProbExpect D (-r) r H (fun x ↦ (x i - c) * dH i x) ≤ 1 := by
  have hlt : -r < r := by linarith
  have hZ : 0 < boxIterIntegral D (-r) r (fun x ↦ Real.exp (-H x)) :=
    boxPartition_pos hlt hH
  unfold boxProbExpect
  rw [div_le_one hZ]
  exact boxIterIntegral_coord_virial_le D hr hc hH hdH hderiv i

private lemma boxProbExpect_finset_sum {D : ℕ} {a b : ℝ} (hlt : a < b)
    {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) {ι : Type*} (s : Finset ι)
    {φ : ι → (Fin D → ℝ) → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    boxProbExpect D a b W (fun x ↦ ∑ i ∈ s, φ i x) =
      ∑ i ∈ s, boxProbExpect D a b W (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact boxProbExpect_const hlt hW 0
  | @insert k t hk ih =>
      have hk_cont : Continuous (φ k) := hφ k (Finset.mem_insert_self k t)
      have ht_cont : ∀ i ∈ t, Continuous (φ i) :=
        fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
      have hsum_cont : Continuous (fun x ↦ ∑ i ∈ t, φ i x) :=
        continuous_finsetSum t fun i hi ↦ ht_cont i hi
      have hfn : (fun x ↦ ∑ i ∈ insert k t, φ i x) =
          fun x ↦ φ k x + ∑ i ∈ t, φ i x := by
        funext x
        exact Finset.sum_insert hk
      rw [hfn, boxProbExpect_add (a := a) (b := b) hW hk_cont hsum_cont, ih ht_cont,
        Finset.sum_insert hk]

/-- Weighted multi-coordinate virial bound on `[-r, r]^D`: for any nonnegative weights `w`
    and center `x_star ∈ [-r, r]^D`, the weighted virial expectation is bounded by `∑ i, w i`. -/
theorem boxProbExpect_weighted_virial_le_sum {D : ℕ} {r : ℝ} (hr : 0 < r)
    {x_star : Fin D → ℝ} (hx_star : ∀ i : Fin D, x_star i ∈ Set.Icc (-r) r)
    {w : Fin D → ℝ} (hw : ∀ i : Fin D, 0 ≤ w i)
    {H : (Fin D → ℝ) → ℝ} {dH : Fin D → (Fin D → ℝ) → ℝ}
    (hH : Continuous H) (hdH : ∀ j : Fin D, Continuous (dH j))
    (hderiv : ∀ (j : Fin D) (x : Fin D → ℝ), (∀ k : Fin D, x k ∈ Set.Icc (-r) r) →
      ∀ t ∈ Set.Icc (-r) r,
        HasDerivAt (fun s : ℝ ↦ H (Function.update x j s))
          (dH j (Function.update x j t)) t) :
    boxProbExpect D (-r) r H
      (fun x ↦ ∑ i : Fin D, w i * ((x i - x_star i) * dH i x)) ≤ ∑ i : Fin D, w i := by
  have hlt : -r < r := by linarith
  have hterm_cont : ∀ i : Fin D,
      Continuous (fun x : Fin D → ℝ ↦ w i * ((x i - x_star i) * dH i x)) :=
    fun i ↦ continuous_const.mul (((continuous_apply i).sub continuous_const).mul (hdH i))
  rw [boxProbExpect_finset_sum hlt hH Finset.univ (fun i _ ↦ hterm_cont i)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinner_cont : Continuous (fun x : Fin D → ℝ ↦ (x i - x_star i) * dH i x) :=
    ((continuous_apply i).sub continuous_const).mul (hdH i)
  rw [boxProbExpect_const_mul (a := -r) (b := r) hH hinner_cont (w i)]
  have h1 := boxProbExpect_coord_virial_le_one hr (hx_star i) hH hdH hderiv i
  calc w i * boxProbExpect D (-r) r H (fun x ↦ (x i - x_star i) * dH i x)
      ≤ w i * 1 := mul_le_mul_of_nonneg_left h1 (hw i)
    _ = w i := mul_one (w i)

/-- Every continuous function `H` on `[-r, r]^D` (`0 < r`) attains a global minimum `x_star` on
    the box satisfying coordinate-wise first-order variational nonnegativity
    `0 ≤ (x i - x_star i) * dH i x_star` for every `x` in the box and every `i : Fin D`. -/
theorem exists_isMinOn_boxSet_coord_variational_nonneg {D : ℕ} {r : ℝ} (hr : 0 < r)
    {H : (Fin D → ℝ) → ℝ} {dH : Fin D → (Fin D → ℝ) → ℝ}
    (hH : Continuous H)
    (hderiv : ∀ (j : Fin D) (x : Fin D → ℝ), (∀ k : Fin D, x k ∈ Set.Icc (-r) r) →
      ∀ t ∈ Set.Icc (-r) r,
        HasDerivAt (fun s : ℝ ↦ H (Function.update x j s))
          (dH j (Function.update x j t)) t) :
    ∃ x_star : Fin D → ℝ,
      (∀ i : Fin D, x_star i ∈ Set.Icc (-r) r) ∧
      (∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-r) r) → H x_star ≤ H x) ∧
      (∀ (x : Fin D → ℝ), (∀ i : Fin D, x i ∈ Set.Icc (-r) r) →
        ∀ i : Fin D, 0 ≤ (x i - x_star i) * dH i x_star) := by
  let S : Set (Fin D → ℝ) := Set.univ.pi fun _ : Fin D ↦ Set.Icc (-r) r
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (fun _ : Fin D ↦ (0 : ℝ)) ∈ S := fun _ _ ↦ ⟨by linarith, hr.le⟩
  obtain ⟨x_star, hx_mem, hmin⟩ := hS_comp.exists_isMinOn ⟨fun _ ↦ 0, h0_mem⟩ hH.continuousOn
  have hx_box : ∀ i : Fin D, x_star i ∈ Set.Icc (-r) r := fun i ↦ hx_mem i trivial
  refine ⟨x_star, hx_box, fun x hx ↦ hmin (fun i _ ↦ hx i), fun x hx i ↦ ?_⟩
  set s₀ : ℝ := x_star i
  set s : ℝ := x i
  have hs₀ : s₀ ∈ Set.Icc (-r) r := hx_box i
  have hs : s ∈ Set.Icc (-r) r := hx i
  let g : ℝ → ℝ := fun t ↦ H (Function.update x_star i t)
  have hg_deriv : HasDerivAt g (dH i x_star) s₀ := by
    have hd := hderiv i x_star hx_box s₀ hs₀
    have hup : Function.update x_star i s₀ = x_star := Function.update_eq_self i x_star
    rwa [hup] at hd
  let ψ : ℝ → ℝ := fun τ ↦ g (s₀ + τ * (s - s₀))
  have hlin : HasDerivAt (fun τ : ℝ ↦ s₀ + τ * (s - s₀)) (s - s₀) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * (s - s₀)) (1 * (s - s₀)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (s - s₀)
    have h2 := h1.const_add s₀
    rwa [one_mul] at h2
  have hψ_deriv : HasDerivAt ψ ((s - s₀) * dH i x_star) 0 := by
    have h0_eq : s₀ + (0 : ℝ) * (s - s₀) = s₀ := by ring
    have hg0 : HasDerivAt g (dH i x_star) (s₀ + (0 : ℝ) * (s - s₀)) := by
      rwa [h0_eq]
    have hc := hg0.comp (0 : ℝ) hlin
    refine hc.congr_deriv ?_
    ring
  have hslope_lim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (ψ τ - ψ 0))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((s - s₀) * dH i x_star)) := by
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp hx).ne'))
    simpa only [zero_add, smul_eq_mul] using hsl
  have hψ0 : ψ 0 = H x_star := by
    dsimp only [ψ, g]
    have h0_eq : s₀ + (0 : ℝ) * (s - s₀) = s₀ := by ring
    rw [h0_eq, Function.update_eq_self i x_star]
  have hev_nn : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ τ⁻¹ * (ψ τ - ψ 0) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
    have hτ_pos : 0 < τ := hτ.1
    have hτ_le1 : τ ≤ 1 := hτ.2
    have hconv_mem : s₀ + τ * (s - s₀) ∈ Set.Icc (-r) r := by
      have hrew : s₀ + τ * (s - s₀) = (1 - τ) * s₀ + τ * s := by ring
      rw [hrew]
      refine ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hs₀.1 (show 0 ≤ 1 - τ by linarith)
        have h2 := mul_le_mul_of_nonneg_left hs.1 hτ_pos.le
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hs₀.2 (show 0 ≤ 1 - τ by linarith)
        have h2 := mul_le_mul_of_nonneg_left hs.2 hτ_pos.le
        linarith
    have hup_mem : Function.update x_star i (s₀ + τ * (s - s₀)) ∈ S := by
      intro k _
      by_cases hk : k = i
      · subst hk
        simpa only [Function.update_self] using hconv_mem
      · simpa only [Function.update_of_ne hk] using hx_box k
    have hge : H x_star ≤ ψ τ := hmin hup_mem
    rw [hψ0]
    exact mul_nonneg (inv_nonneg.mpr hτ_pos.le) (sub_nonneg.mpr hge)
  exact ge_of_tendsto hslope_lim hev_nn

/-- Banded weighted quadratic coercivity: for any positive weight vector `w` and matrix `A`
    that is `c_κ`-coercive on unweighted `ℓ²` and has weighted row distortion at most `δ_off`
    in both row and column orientation, `A` is `(c_κ - δ_off)`-coercive in the `w`-weighted
    quadratic form across arbitrary dimension `D`. -/
theorem banded_weighted_quadratic_coercive {D : ℕ}
    {A : Matrix (Fin D) (Fin D) ℝ} {w : Fin D → ℝ} (hw : ∀ i : Fin D, 0 < w i)
    {c_κ δ_off : ℝ}
    (hcoerc : ∀ u : Fin D → ℝ,
      c_κ * ∑ i : Fin D, (u i) ^ 2 ≤ ∑ i : Fin D, ∑ j : Fin D, u i * A i j * u j)
    (hrow : ∀ i : Fin D,
      ∑ j : Fin D, |A i j| * |Real.sqrt (w i / w j) - 1| ≤ δ_off)
    (hcol : ∀ j : Fin D,
      ∑ i : Fin D, |A i j| * |Real.sqrt (w i / w j) - 1| ≤ δ_off)
    (z : Fin D → ℝ) :
    (c_κ - δ_off) * ∑ i : Fin D, w i * (z i) ^ 2 ≤
      ∑ i : Fin D, ∑ j : Fin D, w i * z i * A i j * z j := by
  let u : Fin D → ℝ := fun i ↦ Real.sqrt (w i) * z i
  have hu_sq : (∑ i : Fin D, (u i) ^ 2) = ∑ i : Fin D, w i * (z i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (hw i).le]
  have hbase := hcoerc u
  rw [hu_sq] at hbase
  have hdiff_id : (∑ i : Fin D, ∑ j : Fin D, w i * z i * A i j * z j) -
      (∑ i : Fin D, ∑ j : Fin D, u i * A i j * u j) =
      ∑ i : Fin D, ∑ j : Fin D,
        u i * u j * A i j * (Real.sqrt (w i / w j) - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwi : 0 < w i := hw i
    have hwj : 0 < w j := hw j
    have hswj : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr hwj).ne'
    have hdiv : Real.sqrt (w i / w j) = Real.sqrt (w i) / Real.sqrt (w j) :=
      Real.sqrt_div hwi.le (w j)
    have h1 : Real.sqrt (w i) * (Real.sqrt (w i) / Real.sqrt (w j)) * Real.sqrt (w j) = w i := by
      field_simp [hswj]
      exact Real.sq_sqrt hwi.le
    calc w i * z i * A i j * z j - u i * A i j * u j
        = (w i - Real.sqrt (w i) * Real.sqrt (w j)) * (z i * z j * A i j) := by
            dsimp only [u]; ring
      _ = (Real.sqrt (w i) * (Real.sqrt (w i) / Real.sqrt (w j)) * Real.sqrt (w j) -
            Real.sqrt (w i) * Real.sqrt (w j)) * (z i * z j * A i j) := by rw [h1]
      _ = u i * u j * A i j * (Real.sqrt (w i / w j) - 1) := by
            rw [hdiv]; dsimp only [u]; ring
  have herr : |∑ i : Fin D, ∑ j : Fin D,
      u i * u j * A i j * (Real.sqrt (w i / w j) - 1)| ≤
      δ_off * ∑ i : Fin D, (u i) ^ 2 := by
    calc |∑ i : Fin D, ∑ j : Fin D, u i * u j * A i j * (Real.sqrt (w i / w j) - 1)|
        ≤ ∑ i : Fin D, ∑ j : Fin D, |u i * u j * A i j * (Real.sqrt (w i / w j) - 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin D, ∑ j : Fin D,
            ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (u j) ^ 2) *
              (|A i j| * |Real.sqrt (w i / w j) - 1|) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul]
          have hab : |u i| * |u j| ≤ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (u j) ^ 2 := by
            have hsq : 0 ≤ (|u i| - |u j|) ^ 2 := sq_nonneg _
            have h1 : |u i| ^ 2 = (u i) ^ 2 := sq_abs (u i)
            have h2 : |u j| ^ 2 = (u j) ^ 2 := sq_abs (u j)
            linarith
          have hnn : 0 ≤ |A i j| * |Real.sqrt (w i / w j) - 1| :=
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
          calc |u i| * |u j| * |A i j| * |Real.sqrt (w i / w j) - 1|
              = (|u i| * |u j|) * (|A i j| * |Real.sqrt (w i / w j) - 1|) := by ring
            _ ≤ ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (u j) ^ 2) *
                  (|A i j| * |Real.sqrt (w i / w j) - 1|) :=
                mul_le_mul_of_nonneg_right hab hnn
      _ ≤ δ_off * ∑ i : Fin D, (u i) ^ 2 := by
          have hsplit : (∑ i : Fin D, ∑ j : Fin D,
              ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (u j) ^ 2) *
                (|A i j| * |Real.sqrt (w i / w j) - 1|)) =
              (1 / 2 : ℝ) * (∑ i : Fin D, (u i) ^ 2 *
                ∑ j : Fin D, |A i j| * |Real.sqrt (w i / w j) - 1|) +
              (1 / 2 : ℝ) * (∑ j : Fin D, (u j) ^ 2 *
                ∑ i : Fin D, |A i j| * |Real.sqrt (w i / w j) - 1|) := by
            have hp : ∀ (i j : Fin D),
                ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (u j) ^ 2) *
                  (|A i j| * |Real.sqrt (w i / w j) - 1|) =
                (1 / 2 : ℝ) * ((u i) ^ 2 * (|A i j| * |Real.sqrt (w i / w j) - 1|)) +
                (1 / 2 : ℝ) * ((u j) ^ 2 * (|A i j| * |Real.sqrt (w i / w j) - 1|)) :=
              fun _ _ ↦ by ring
            simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
          rw [hsplit]
          have hr1 : ∑ i : Fin D, (u i) ^ 2 *
              ∑ j : Fin D, |A i j| * |Real.sqrt (w i / w j) - 1| ≤
              ∑ i : Fin D, (u i) ^ 2 * δ_off :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
          have hc1 : ∑ j : Fin D, (u j) ^ 2 *
              ∑ i : Fin D, |A i j| * |Real.sqrt (w i / w j) - 1| ≤
              ∑ j : Fin D, (u j) ^ 2 * δ_off :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
          rw [← Finset.sum_mul] at hr1 hc1
          linarith
  rw [hu_sq] at herr
  have hlo := (abs_le.mp herr).1
  linarith

/-- Volume-free weighted second-moment bound on `[-r, r]^D` from weighted strong monotonicity
    with modulus `c_w * β > 0`: the `β`-scaled weighted second moment around `0` is bounded by
    `(2 / c_w) * ∑ i, w i + (2 / (c_w ^ 2 * β)) * ∑ i, w i * (dH i 0) ^ 2`, completely free of
    the ambient dimension `D`. -/
theorem weighted_virial_second_moment_le {D : ℕ} {r c_w β : ℝ}
    (hr : 0 < r) (hcw : 0 < c_w) (hβ : 0 < β)
    {w : Fin D → ℝ} (hw : ∀ i : Fin D, 0 ≤ w i)
    {H : (Fin D → ℝ) → ℝ} {dH : Fin D → (Fin D → ℝ) → ℝ}
    (hH : Continuous H) (hdH : ∀ j : Fin D, Continuous (dH j))
    (hderiv : ∀ (j : Fin D) (x : Fin D → ℝ), (∀ k : Fin D, x k ∈ Set.Icc (-r) r) →
      ∀ t ∈ Set.Icc (-r) r,
        HasDerivAt (fun s : ℝ ↦ H (Function.update x j s))
          (dH j (Function.update x j t)) t)
    (hmono : ∀ x y : Fin D → ℝ,
      (∀ i : Fin D, x i ∈ Set.Icc (-r) r) → (∀ i : Fin D, y i ∈ Set.Icc (-r) r) →
      (c_w * β) * ∑ i : Fin D, w i * (x i - y i) ^ 2 ≤
        ∑ i : Fin D, w i * ((x i - y i) * (dH i x - dH i y))) :
    β * boxProbExpect D (-r) r H (fun x ↦ ∑ i : Fin D, w i * (x i) ^ 2) ≤
      (2 / c_w) * (∑ i : Fin D, w i) +
        (2 / (c_w ^ 2 * β)) * (∑ i : Fin D, w i * (dH i 0) ^ 2) := by
  have hlt : -r < r := by linarith
  have hκw : 0 < c_w * β := mul_pos hcw hβ
  obtain ⟨x_star, hx_star, _, hvar_nn⟩ :=
    exists_isMinOn_boxSet_coord_variational_nonneg hr hH hderiv
  -- Step 1: Bound the drift of x_star from 0 using x = 0, y = x_star.
  have h0_box : ∀ i : Fin D, (0 : Fin D → ℝ) i ∈ Set.Icc (-r) r := fun _ ↦ by
    change (0 : ℝ) ∈ Set.Icc (-r) r
    exact ⟨by linarith, hr.le⟩
  have hm0 := hmono 0 x_star h0_box hx_star
  have hvar0 : 0 ≤ ∑ i : Fin D, w i * ((0 - x_star i) * dH i x_star) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hvar_nn 0 h0_box i)
  have hdrift : (c_w * β) ^ 2 * ∑ i : Fin D, w i * (x_star i) ^ 2 ≤
      ∑ i : Fin D, w i * (dH i 0) ^ 2 := by
    have h1 : (c_w * β) * ∑ i : Fin D, w i * (x_star i) ^ 2 ≤
        ∑ i : Fin D, w i * (-x_star i * dH i 0) := by
      have hl : (∑ i : Fin D, w i * ((0 : Fin D → ℝ) i - x_star i) ^ 2) =
          ∑ i : Fin D, w i * (x_star i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by change w i * (0 - x_star i) ^ 2 = _; ring
      have hr_id : (∑ i : Fin D, w i * (((0 : Fin D → ℝ) i - x_star i) * (dH i 0 - dH i x_star))) =
          (∑ i : Fin D, w i * (-x_star i * dH i 0)) -
            (∑ i : Fin D, w i * ((0 - x_star i) * dH i x_star)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change w i * ((0 - x_star i) * (dH i 0 - dH i x_star)) = _
        ring
      rw [hl, hr_id] at hm0
      linarith
    have hyoung : ∑ i : Fin D, w i * (-x_star i * dH i 0) ≤
        ((c_w * β) / 2) * (∑ i : Fin D, w i * (x_star i) ^ 2) +
          (1 / (2 * (c_w * β))) * (∑ i : Fin D, w i * (dH i 0) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 0 ≤ ((c_w * β) * x_star i + dH i 0) ^ 2 := sq_nonneg _
      have hne : c_w * β ≠ 0 := hκw.ne'
      have hpt : -x_star i * dH i 0 ≤
          ((c_w * β) / 2) * (x_star i) ^ 2 + (1 / (2 * (c_w * β))) * (dH i 0) ^ 2 := by
        have hid : ((c_w * β) / 2) * (x_star i) ^ 2 + (1 / (2 * (c_w * β))) * (dH i 0) ^ 2 -
            (-x_star i * dH i 0) = ((c_w * β) * x_star i + dH i 0) ^ 2 / (2 * (c_w * β)) := by
          field_simp [hne]; ring
        have hpos : 0 ≤ ((c_w * β) * x_star i + dH i 0) ^ 2 / (2 * (c_w * β)) :=
          div_nonneg hsq (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpt (hw i)
      calc w i * (-x_star i * dH i 0)
          ≤ w i * (((c_w * β) / 2) * (x_star i) ^ 2 +
              (1 / (2 * (c_w * β))) * (dH i 0) ^ 2) := hmul
        _ = ((c_w * β) / 2) * (w i * (x_star i) ^ 2) +
              (1 / (2 * (c_w * β))) * (w i * (dH i 0) ^ 2) := by ring
    have hcomb : ((c_w * β) / 2) * ∑ i : Fin D, w i * (x_star i) ^ 2 ≤
        (1 / (2 * (c_w * β))) * ∑ i : Fin D, w i * (dH i 0) ^ 2 := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 * (c_w * β) by linarith)
    have hne : 2 * (c_w * β) ≠ 0 := by linarith
    calc (c_w * β) ^ 2 * ∑ i : Fin D, w i * (x_star i) ^ 2
        = (2 * (c_w * β)) * (((c_w * β) / 2) * ∑ i : Fin D, w i * (x_star i) ^ 2) := by ring
      _ ≤ (2 * (c_w * β)) * ((1 / (2 * (c_w * β))) * ∑ i : Fin D, w i * (dH i 0) ^ 2) := hmul2
      _ = ∑ i : Fin D, w i * (dH i 0) ^ 2 := by field_simp [hne]
  -- Step 2: Bound the thermal fluctuation around x_star via weighted virial.
  have hfluc_pt : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-r) r) →
      (c_w * β) * ∑ i : Fin D, w i * (x i - x_star i) ^ 2 ≤
        ∑ i : Fin D, w i * ((x i - x_star i) * dH i x) := by
    intro x hx
    have hm := hmono x x_star hx hx_star
    have hv : 0 ≤ ∑ i : Fin D, w i * ((x i - x_star i) * dH i x_star) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hvar_nn x hx i)
    have hr_id : (∑ i : Fin D, w i * ((x i - x_star i) * (dH i x - dH i x_star))) =
        (∑ i : Fin D, w i * ((x i - x_star i) * dH i x)) -
          (∑ i : Fin D, w i * ((x i - x_star i) * dH i x_star)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hr_id] at hm
    linarith
  have hfluc_cont : Continuous (fun x : Fin D → ℝ ↦ ∑ i : Fin D, w i * (x i - x_star i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (((continuous_apply i).sub continuous_const).pow 2)
  have hvir_cont : Continuous
      (fun x : Fin D → ℝ ↦ ∑ i : Fin D, w i * ((x i - x_star i) * dH i x)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (((continuous_apply i).sub continuous_const).mul (hdH i))
  have hfluc_exp : (c_w * β) *
      boxProbExpect D (-r) r H (fun x ↦ ∑ i : Fin D, w i * (x i - x_star i) ^ 2) ≤
      ∑ i : Fin D, w i := by
    rw [← boxProbExpect_const_mul (a := -r) (b := r) hH hfluc_cont (c_w * β)]
    exact (boxProbExpect_mono hlt hH (continuous_const.mul hfluc_cont) hvir_cont hfluc_pt).trans
      (boxProbExpect_weighted_virial_le_sum hr hx_star hw hH hdH hderiv)
  -- Step 3: Combine x_i^2 <= 2 (x_i - x_star_i)^2 + 2 x_star_i^2.
  have hsq_cont : Continuous (fun x : Fin D → ℝ ↦ ∑ i : Fin D, w i * (x i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).pow 2)
  have hrhs_cont : Continuous (fun x : Fin D → ℝ ↦
      2 * (∑ i : Fin D, w i * (x i - x_star i) ^ 2) +
        2 * (∑ i : Fin D, w i * (x_star i) ^ 2)) :=
    (continuous_const.mul hfluc_cont).add continuous_const
  have hsq_le : boxProbExpect D (-r) r H (fun x ↦ ∑ i : Fin D, w i * (x i) ^ 2) ≤
      2 * boxProbExpect D (-r) r H (fun x ↦ ∑ i : Fin D, w i * (x i - x_star i) ^ 2) +
        2 * (∑ i : Fin D, w i * (x_star i) ^ 2) := by
    have hm := boxProbExpect_mono hlt hH hsq_cont hrhs_cont fun x _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 : (x i) ^ 2 ≤ 2 * (x i - x_star i) ^ 2 + 2 * (x_star i) ^ 2 := by
        have h0 : 0 ≤ (x i - 2 * x_star i) ^ 2 := sq_nonneg _
        linarith
      calc w i * (x i) ^ 2
          ≤ w i * (2 * (x i - x_star i) ^ 2 + 2 * (x_star i) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (hw i)
        _ = 2 * (w i * (x i - x_star i) ^ 2) + 2 * (w i * (x_star i) ^ 2) := by ring
    have hc_drift : Continuous (fun _ : Fin D → ℝ ↦ 2 * ∑ i : Fin D, w i * (x_star i) ^ 2) :=
      continuous_const
    rwa [boxProbExpect_add (a := -r) (b := r)
        (φ := fun x ↦ 2 * ∑ i : Fin D, w i * (x i - x_star i) ^ 2)
        (ψ := fun _ ↦ 2 * ∑ i : Fin D, w i * (x_star i) ^ 2)
        hH (continuous_const.mul hfluc_cont) hc_drift,
      boxProbExpect_const_mul (a := -r) (b := r) hH hfluc_cont 2,
      boxProbExpect_const hlt hH (2 * ∑ i : Fin D, w i * (x_star i) ^ 2)] at hm
  have hb1 : 2 * β *
      boxProbExpect D (-r) r H (fun x ↦ ∑ i : Fin D, w i * (x i - x_star i) ^ 2) ≤
      (2 / c_w) * ∑ i : Fin D, w i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcw]
    linarith
  have hb2 : 2 * β * (∑ i : Fin D, w i * (x_star i) ^ 2) ≤
      (2 / (c_w ^ 2 * β)) * (∑ i : Fin D, w i * (dH i 0) ^ 2) := by
    have hden_pos : 0 < c_w ^ 2 * β := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have hrew : 2 * β * (∑ i : Fin D, w i * (x_star i) ^ 2) * (c_w ^ 2 * β) =
        2 * ((c_w * β) ^ 2 * ∑ i : Fin D, w i * (x_star i) ^ 2) := by ring
    rw [hrew]
    linarith
  have hmul_β := mul_le_mul_of_nonneg_left hsq_le hβ.le
  linarith

private lemma zmod_exp_torusCoordDist_sum_le {M : ℕ} [NeZero M] {α : ℝ} (hα : 0 < α)
    (u : ZMod M) :
    ∑ v : ZMod M, Real.exp (-α * (torusCoordDist M u v : ℝ)) ≤
      2 / (1 - Real.exp (-α)) := by
  set q : ℝ := Real.exp (-α)
  have hq_pos : 0 < q := Real.exp_pos (-α)
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - q := by linarith
  have hpt : ∀ v : ZMod M,
      Real.exp (-α * (torusCoordDist M u v : ℝ)) ≤
        q ^ (u - v).val + q ^ (v - u).val := by
    intro v
    have hpow : ∀ n : ℕ, Real.exp (-α * (n : ℝ)) = q ^ n := fun n ↦ by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    unfold torusCoordDist
    rcases min_cases (u - v).val (v - u).val with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq, hpow]
      linarith [pow_pos hq_pos (v - u).val]
    · rw [heq, hpow]
      linarith [pow_pos hq_pos (u - v).val]
  have hval_sum : (∑ w : ZMod M, q ^ w.val) = ∑ k ∈ Finset.range M, q ^ k := by
    have hM : 0 < M := NeZero.pos M
    refine Finset.sum_bij (fun (w : ZMod M) _ ↦ w.val)
      (fun w _ ↦ Finset.mem_range.mpr (ZMod.val_lt w))
      (fun w₁ _ w₂ _ h ↦ ZMod.val_injective M h)
      (fun k hk ↦ ⟨(k : ZMod M), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ ↦ rfl)
  have hbij1 : (∑ v : ZMod M, q ^ (u - v).val) = ∑ w : ZMod M, q ^ w.val :=
    Equiv.sum_comp (Equiv.subLeft u) (fun w : ZMod M ↦ q ^ w.val)
  have hbij2 : (∑ v : ZMod M, q ^ (v - u).val) = ∑ w : ZMod M, q ^ w.val :=
    Equiv.sum_comp (Equiv.subRight u) (fun w : ZMod M ↦ q ^ w.val)
  have hgeom : ∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt1.ne]
    have hneg_den : q - 1 = -(1 - q) := by ring
    have hrew : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
      rw [hneg_den, div_neg, ← neg_div]
      congr 1
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos hq_pos M]) h1q_pos.le
  calc ∑ v : ZMod M, Real.exp (-α * (torusCoordDist M u v : ℝ))
      ≤ ∑ v : ZMod M, (q ^ (u - v).val + q ^ (v - u).val) :=
        Finset.sum_le_sum fun v _ ↦ hpt v
    _ = (∑ v : ZMod M, q ^ (u - v).val) + (∑ v : ZMod M, q ^ (v - u).val) :=
        Finset.sum_add_distrib
    _ = 2 * ∑ k ∈ Finset.range M, q ^ k := by rw [hbij1, hbij2, hval_sum]; ring
    _ ≤ 2 * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom zero_le_two
    _ = 2 / (1 - q) := by ring

/-- Uniform four-dimensional torus exponential shell-sum ceiling: for every torus dimension vector
    `Nf`, base site `x₀`, and positive decay rate `γ > 0`, the sum of `exp(-γ * siteInfDist x₀ y)`
    over the entire torus `Site4D Nf` is bounded by `(2 / (1 - exp(-(γ / 4)))) ^ 4`, completely
    independent of `Nf`. -/
theorem torus4D_exp_siteInfDist_sum_le {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {γ : ℝ} (hγ : 0 < γ) (x₀ : Site4D Nf) :
    ∑ y : Site4D Nf, Real.exp (-γ * (siteInfDist x₀ y : ℝ)) ≤
      (2 / (1 - Real.exp (-(γ / 4)))) ^ 4 := by
  have hα : 0 < γ / 4 := by linarith
  have hpt : ∀ y : Site4D Nf,
      Real.exp (-γ * (siteInfDist x₀ y : ℝ)) ≤
        ∏ μ : Fin 4, Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ)) := by
    intro y
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hcoord : ∀ μ : Fin 4,
        (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ) ≤ (siteInfDist x₀ y : ℝ) := fun μ ↦ by
      exact_mod_cast Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (Nf ν) (x₀ ν) (y ν))
        (Finset.mem_univ μ)
    have hsum_le : ∑ μ : Fin 4, (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ) ≤
        4 * (siteInfDist x₀ y : ℝ) := by
      have h4 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
        (fun μ _ ↦ hcoord μ)
      simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using h4
    have hsum_eq : (∑ μ : Fin 4, -(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ)) =
        -(γ / 4) * ∑ μ : Fin 4, (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ) := by
      rw [← Finset.mul_sum]
    rw [hsum_eq]
    nlinarith
  have hfact : (∑ y : Site4D Nf,
      ∏ μ : Fin 4, Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ))) =
      ∏ μ : Fin 4, ∑ v : ZMod (Nf μ),
        Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) v : ℝ)) :=
    (Fintype.prod_sum fun (μ : Fin 4) (v : ZMod (Nf μ)) ↦
      Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) v : ℝ))).symm
  calc ∑ y : Site4D Nf, Real.exp (-γ * (siteInfDist x₀ y : ℝ))
      ≤ ∑ y : Site4D Nf,
          ∏ μ : Fin 4, Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) (y μ) : ℝ)) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = ∏ μ : Fin 4, ∑ v : ZMod (Nf μ),
          Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) v : ℝ)) := hfact
    _ ≤ ∏ _μ : Fin 4, (2 / (1 - Real.exp (-(γ / 4)))) := by
        have hle_μ : ∀ μ : Fin 4,
            ∑ v : ZMod (Nf μ),
              Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) v : ℝ)) ≤
            2 / (1 - Real.exp (-(γ / 4))) :=
          fun μ ↦ zmod_exp_torusCoordDist_sum_le hα (x₀ μ)
        have hnn_μ : ∀ μ : Fin 4,
            0 ≤ ∑ v : ZMod (Nf μ),
              Real.exp (-(γ / 4) * (torusCoordDist (Nf μ) (x₀ μ) v : ℝ)) :=
          fun μ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hC_nn : 0 ≤ 2 / (1 - Real.exp (-(γ / 4))) :=
          (hnn_μ 0).trans (hle_μ 0)
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hle_μ 0) (hle_μ 1) (hnn_μ 1) hC_nn)
            (hle_μ 2) (hnn_μ 2) (mul_nonneg hC_nn hC_nn))
          (hle_μ 3) (hnn_μ 3) (mul_nonneg (mul_nonneg hC_nn hC_nn) hC_nn)
    _ = (2 / (1 - Real.exp (-(γ / 4)))) ^ 4 := by
        rw [Finset.prod_const, Finset.card_fin]

private lemma unitary_deficit_eq_half_frobNorm_sq_rctlc {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (d : ℝ) - (Matrix.trace U.1).re = (1 / 2 : ℝ) * frobNorm (U.1 - 1) ^ 2 := by
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : frobNorm (U.1 - 1) ^ 2 = (Matrix.trace ((U.1 - 1)ᴴ * (U.1 - 1))).re := by
    rw [← frobInner_self_eq_frobNorm_sq]; rfl
  have halg : (U.1 - 1)ᴴ * (U.1 - 1) =
      (1 : Matrix (Fin d) (Fin d) ℂ) + 1 - U.1 - U.1ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hU, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp; ring
  have htr1 : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ) := by
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have htr_conj : (Matrix.trace U.1ᴴ).re = (Matrix.trace U.1).re := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.conj_re]
  rw [hsq, halg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Complex.sub_re, Complex.sub_re, Complex.add_re, htr1, htr_conj]
  ring

/-- Derivative-free midpoint-convex Brascamp-Lieb plaquette-deficit equipartition identity on
    `[-r, r]^D`: for any `L_p`-Lipschitz unitary plaquette holonomy map `U_p` under a
    `(c_κ * β)`-strongly midpoint-convex action `H`, the `β`-scaled expected plaquette deficit is
    bounded by `L_p ^ 2 / (2 * c_κ)` (completely independent of `D`, `d`, and `β`) plus `(β / 2)`
    times the square of the mean Frobenius deviation. -/
theorem midConvex_chart_plaqDeficit_equipartition_le {D d : ℕ} {r c_κ β L_p : ℝ}
    (hr : 0 < r) (hcκ : 0 < c_κ) (hβ : 0 < β) (hLp : 0 ≤ L_p)
    {H : (Fin D → ℝ) → ℝ} (hH_cont : Continuous H)
    (hH_mc : MidConvexOn D (-r) r H (c_κ * β))
    (U_p : (Fin D → ℝ) → Matrix.unitaryGroup (Fin d) ℂ)
    (hf_cont : Continuous (fun x : Fin D → ℝ ↦ frobNorm ((U_p x).1 - 1)))
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i : Fin D, x i ∈ Set.Icc (-r) r) → (∀ i : Fin D, y i ∈ Set.Icc (-r) r) →
      |frobNorm ((U_p x).1 - 1) - frobNorm ((U_p y).1 - 1)| ≤
        L_p * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    β * boxProbExpect D (-r) r H (fun x ↦ (d : ℝ) - (Matrix.trace (U_p x).1).re) ≤
      L_p ^ 2 / (2 * c_κ) +
        (β / 2) * (boxProbExpect D (-r) r H (fun x ↦ frobNorm ((U_p x).1 - 1))) ^ 2 := by
  have hlt : -r < r := by linarith
  have hκ_pos : 0 < c_κ * β := mul_pos hcκ hβ
  let f : (Fin D → ℝ) → ℝ := fun x ↦ frobNorm ((U_p x).1 - 1)
  have hid : (fun x : Fin D → ℝ ↦ (d : ℝ) - (Matrix.trace (U_p x).1).re) =
      fun x ↦ (1 / 2 : ℝ) * (f x) ^ 2 := by
    funext x
    have hu := unitary_deficit_eq_half_frobNorm_sq_rctlc (U_p x)
    dsimp only [f]
    exact hu
  have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ_pos hLp hH_cont hf_cont
    hH_mc hf_lip
  rw [hid, boxProbExpect_const_mul (a := -r) (b := r) (φ := fun x ↦ (f x) ^ 2)
    hH_cont (hf_cont.pow 2) (1 / 2 : ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hvar (show 0 ≤ β / 2 by linarith)
  have hcancel : (β / 2) * (L_p ^ 2 / (c_κ * β)) = L_p ^ 2 / (2 * c_κ) := by
    field_simp [hcκ.ne', hβ.ne']
  linarith

/-! ## Section 3. Rung theorem part (d): parity cumulant step and 51 / 121 transmutation -/

private lemma neg_finCons {D : ℕ} (x₀ : ℝ) (xs : Fin D → ℝ) :
    -(@Fin.cons D (fun _ ↦ ℝ) (-x₀) xs) = @Fin.cons D (fun _ ↦ ℝ) x₀ (-xs) := by
  funext k
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · simp only [Pi.neg_apply, Fin.cons_zero, neg_neg]
  · simp only [Pi.neg_apply, Fin.cons_succ]

private lemma boxIterIntegral_comp_neg :
    ∀ (D : ℕ) (R : ℝ) (f : (Fin D → ℝ) → ℝ),
      boxIterIntegral D (-R) R (fun x ↦ f (-x)) = boxIterIntegral D (-R) R f
  | 0, _, f => by
      simp only [boxIterIntegral]
      congr 1
      exact Subsingleton.elim _ _
  | D + 1, R, f => by
      simp only [boxIterIntegral]
      have h1 : (∫ x₀ in (-R)..R,
          boxIterIntegral D (-R) R (fun xs ↦ f (-(@Fin.cons D (fun _ ↦ ℝ) x₀ xs)))) =
          ∫ x₀ in (-R)..R,
            boxIterIntegral D (-R) R (fun xs ↦ f (@Fin.cons D (fun _ ↦ ℝ) (-x₀) xs)) := by
        refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
        have hrew : (fun xs : Fin D → ℝ ↦ f (-(@Fin.cons D (fun _ ↦ ℝ) x₀ xs))) =
            fun xs ↦ (fun ys : Fin D → ℝ ↦ f (@Fin.cons D (fun _ ↦ ℝ) (-x₀) ys)) (-xs) := by
          funext xs
          have hn : -(@Fin.cons D (fun _ ↦ ℝ) x₀ xs) =
              @Fin.cons D (fun _ ↦ ℝ) (-x₀) (-xs) := by
            funext k
            refine Fin.cases rfl (fun _ ↦ rfl) k
          rw [hn]
        rw [hrew, boxIterIntegral_comp_neg D R (fun ys ↦
          f (@Fin.cons D (fun _ ↦ ℝ) (-x₀) ys))]
      rw [h1]
      simpa only [neg_neg] using
        intervalIntegral.integral_comp_neg
          (fun u : ℝ ↦ boxIterIntegral D (-R) R (fun xs ↦
            f (@Fin.cons D (fun _ ↦ ℝ) u xs))) (a := -R) (b := R)

/-- Exact parity cancellation on symmetric finite boxes `[-R, R]^D`: under any even continuous
    base action `H₀ (-x) = H₀ x`, every continuous odd observable `V (-x) = -V x` has identically
    zero box expectation, with zero finite-box boundary remainder. -/
theorem boxProbExpect_even_odd_eq_zero {D : ℕ} (R : ℝ)
    {H₀ V : (Fin D → ℝ) → ℝ} (hH₀ : Continuous H₀) (hV : Continuous V)
    (heven : ∀ x : Fin D → ℝ, H₀ (-x) = H₀ x)
    (hodd : ∀ x : Fin D → ℝ, V (-x) = -V x) :
    boxProbExpect D (-R) R H₀ V = 0 := by
  unfold boxProbExpect
  have hnum : boxIterIntegral D (-R) R (fun x ↦ V x * Real.exp (-H₀ x)) = 0 := by
    have hsym := boxIterIntegral_comp_neg D R (fun x ↦ V x * Real.exp (-H₀ x))
    have hneg_fn : (fun x : Fin D → ℝ ↦ V (-x) * Real.exp (-H₀ (-x))) =
        fun x ↦ -(1 : ℝ) * (V x * Real.exp (-H₀ x)) := by
      funext x
      rw [hodd x, heven x]
      ring
    have hcont : Continuous (fun x : Fin D → ℝ ↦ V x * Real.exp (-H₀ x)) :=
      hV.mul (Real.continuous_exp.comp hH₀.neg)
    rw [hneg_fn, boxIterIntegral_const_mul_left D (-R) R (-1 : ℝ) hcont] at hsym
    linarith
  rw [hnum, zero_div]

private lemma exp_fourthOrder_taylor_bound {u M : ℝ} (hu : |u| ≤ M) :
    0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ∧
    Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ≤ (Real.exp M / 24) * u ^ 4 := by
  have hM_nn : 0 ≤ M := (abs_nonneg u).trans hu
  -- Prove nonnegativity and upper bound separately on u >= 0 and u <= 0 by 4-step monotonicity.
  rcases le_total 0 u with hu_nn | hu_np
  · -- Case 0 <= u <= M: 0 <= e^(-t) <= 1 <= e^M on [0, u].
    have hstep1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
      intro t ht
      have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hge := Real.add_one_le_exp (-t)
      exact ⟨by linarith, by linarith⟩
    have hstep2 : ∀ t : ℝ, 0 ≤ t →
        0 ≤ Real.exp (-t) - (1 - t) ∧ Real.exp (-t) - (1 - t) ≤ t ^ 2 / 2 := by
      intro t ht
      have h1 : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt (fun x ↦ Real.exp (-x) - (1 - x)) (1 - Real.exp (-s)) s := fun s _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          simpa using ((hasDerivAt_id s).neg).exp
        have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        refine (hd1.sub hd2).congr_deriv ?_
        ring
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ Real.exp (-x) - (1 - x)) (f' := fun x ↦ 1 - Real.exp (-x))
        (a := 0) (b := t) (by rw [Set.uIcc_of_le ht]; exact h1)
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t)
      have h0 : Real.exp (-(0 : ℝ)) - (1 - 0) = 0 := by
        simp only [neg_zero, Real.exp_zero]; norm_num
      rw [h0, sub_zero] at hftc1
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) :=
        intervalIntegral.integral_nonneg ht fun s hs ↦ (hstep1 s hs.1).1
      have hint_hi : ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) ≤ ∫ s in (0 : ℝ)..t, s :=
        intervalIntegral.integral_mono_on ht
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t)
          (continuous_id.intervalIntegrable 0 t) fun s hs ↦ (hstep1 s hs.1).2
      have hid_int : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
          have h := ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
          refine h.congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (continuous_id.intervalIntegrable 0 t)]
        ring
      rw [hftc1, hid_int] at hint_hi
      rw [hftc1] at hint_nn
      exact ⟨hint_nn, hint_hi⟩
    have hstep3 : ∀ t : ℝ, 0 ≤ t →
        0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) ∧
        (1 - t + t ^ 2 / 2) - Real.exp (-t) ≤ t ^ 3 / 6 := by
      intro t ht
      have h1 : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt (fun x ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x))
            (Real.exp (-s) - (1 - s)) s := fun s _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s := by
          have hp := ((hasDerivAt_id s).const_sub (1 : ℝ)).add
            ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
          refine hp.congr_deriv ?_
          ring
        have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          simpa using ((hasDerivAt_id s).neg).exp
        refine (hd1.sub hd2).congr_deriv ?_
        ring
      have hf_cont : Continuous (fun s : ℝ ↦ Real.exp (-s) - (1 - s)) :=
        (Real.continuous_exp.comp continuous_neg).sub (continuous_const.sub continuous_id)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := t) (by rw [Set.uIcc_of_le ht]; exact h1)
        (hf_cont.intervalIntegrable 0 t)
      have h0 : ((1 : ℝ) - 0 + 0 ^ 2 / 2) - Real.exp (-0) = 0 := by
        simp only [neg_zero, Real.exp_zero]; norm_num
      rw [h0, sub_zero] at hftc
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s)) :=
        intervalIntegral.integral_nonneg ht fun s hs ↦ (hstep2 s hs.1).1
      have hsq_cont : Continuous (fun s : ℝ ↦ s ^ 2 / 2) := (continuous_pow 2).div_const 2
      have hint_hi : ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s)) ≤
          ∫ s in (0 : ℝ)..t, s ^ 2 / 2 :=
        intervalIntegral.integral_mono_on ht (hf_cont.intervalIntegrable 0 t)
          (hsq_cont.intervalIntegrable 0 t) fun s hs ↦ (hstep2 s hs.1).2
      have hsq_int : ∫ s in (0 : ℝ)..t, s ^ 2 / 2 = t ^ 3 / 6 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (s ^ 2 / 2) s :=
          fun s _ ↦ by
            have h := (hasDerivAt_pow 3 s).div_const (6 : ℝ)
            refine h.congr_deriv ?_
            ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hsq_cont.intervalIntegrable 0 t)]
        ring
      rw [hftc, hsq_int] at hint_hi
      rw [hftc] at hint_nn
      exact ⟨hint_nn, hint_hi⟩
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt (fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
          ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa using ((hasDerivAt_id s).neg).exp
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
          (-1 + s - s ^ 2 / 2) s := by
        have hp := (((hasDerivAt_id s).const_sub (1 : ℝ)).add
          ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).sub
          ((hasDerivAt_pow 3 s).div_const (6 : ℝ))
        refine hp.congr_deriv ?_
        ring
      refine (hd1.sub hd2).congr_deriv ?_
      ring
    have hf_cont : Continuous (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)) :=
      ((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := u) (by rw [Set.uIcc_of_le hu_nn]; exact h1)
      (hf_cont.intervalIntegrable 0 u)
    have h0 : Real.exp (-(0 : ℝ)) - (1 - 0 + (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 6) = 0 := by
      simp only [neg_zero, Real.exp_zero]; norm_num
    rw [h0, sub_zero] at hftc
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..u, ((1 - s + s ^ 2 / 2) - Real.exp (-s)) :=
      intervalIntegral.integral_nonneg hu_nn fun s hs ↦ (hstep3 s hs.1).1
    have hcub_cont : Continuous (fun s : ℝ ↦ s ^ 3 / 6) := (continuous_pow 3).div_const 6
    have hint_hi : ∫ s in (0 : ℝ)..u, ((1 - s + s ^ 2 / 2) - Real.exp (-s)) ≤
        ∫ s in (0 : ℝ)..u, s ^ 3 / 6 :=
      intervalIntegral.integral_mono_on hu_nn (hf_cont.intervalIntegrable 0 u)
        (hcub_cont.intervalIntegrable 0 u) fun s hs ↦ (hstep3 s hs.1).2
    have hcub_int : ∫ s in (0 : ℝ)..u, s ^ 3 / 6 = u ^ 4 / 24 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun x : ℝ ↦ x ^ 4 / 24) (s ^ 3 / 6) s :=
        fun s _ ↦ by
          have h := (hasDerivAt_pow 4 s).div_const (24 : ℝ)
          refine h.congr_deriv ?_
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcub_cont.intervalIntegrable 0 u)]
      ring
    rw [hftc, hcub_int] at hint_hi
    rw [hftc] at hint_nn
    have h1_le_expM : 1 ≤ Real.exp M := Real.one_le_exp hM_nn
    have hu4_nn : 0 ≤ u ^ 4 := by positivity
    have hmaj : u ^ 4 / 24 ≤ (Real.exp M / 24) * u ^ 4 := by
      calc u ^ 4 / 24 = (1 / 24 : ℝ) * u ^ 4 := by ring
        _ ≤ (Real.exp M / 24) * u ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) hu4_nn
    exact ⟨hint_nn, hint_hi.trans hmaj⟩
  · -- Case -M <= u <= 0: set v = -u in [0, M], e^v - (1 + v + v^2/2 + v^3/6) in [0, e^M v^4/24].
    set v : ℝ := -u
    have hv_nn : 0 ≤ v := by dsimp only [v]; linarith
    have hv_leM : v ≤ M := by
      have habs : |u| = v := by dsimp only [v]; exact abs_of_nonpos hu_np
      linarith
    have hrew : Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) =
        Real.exp v - (1 + v + v ^ 2 / 2 + v ^ 3 / 6) := by
      dsimp only [v]; ring_nf
    have hv4 : u ^ 4 = v ^ 4 := by dsimp only [v]; ring
    rw [hrew, hv4]
    have hstep1 : ∀ t ∈ Set.Icc (0 : ℝ) v,
        0 ≤ Real.exp t - 1 ∧ Real.exp t - 1 ≤ Real.exp M * t := by
      intro t ht
      have hge := Real.add_one_le_exp t
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt Real.exp (Real.exp s) s :=
        fun s _ ↦ Real.hasDerivAt_exp s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_exp.intervalIntegrable 0 t)
      rw [Real.exp_zero] at hftc
      have hint_hi : ∫ s in (0 : ℝ)..t, Real.exp s ≤ ∫ _s in (0 : ℝ)..t, Real.exp M :=
        intervalIntegral.integral_mono_on ht.1 (Real.continuous_exp.intervalIntegrable 0 t)
          (continuous_const.intervalIntegrable 0 t) fun s hs ↦
            Real.exp_le_exp.mpr (hs.2.trans (ht.2.trans hv_leM))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, hftc] at hint_hi
      exact ⟨sub_nonneg.mpr (Real.one_le_exp ht.1), hint_hi⟩
    have hstep2 : ∀ t ∈ Set.Icc (0 : ℝ) v,
        0 ≤ Real.exp t - (1 + t) ∧ Real.exp t - (1 + t) ≤ Real.exp M * (t ^ 2 / 2) := by
      intro t ht
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x ↦ Real.exp x - (1 + x)) (Real.exp s - 1) s := fun s _ ↦ by
        have h1 := Real.hasDerivAt_exp s
        have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
          simpa using (hasDerivAt_id s).const_add (1 : ℝ)
        exact h1.sub h2
      have hf_cont : Continuous (fun s : ℝ ↦ Real.exp s - 1) :=
        Real.continuous_exp.sub continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hf_cont.intervalIntegrable 0 t)
      have h0 : Real.exp (0 : ℝ) - (1 + 0) = 0 := by rw [Real.exp_zero]; ring
      rw [h0, sub_zero] at hftc
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.exp s - 1) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          (hstep1 s ⟨hs.1, hs.2.trans ht.2⟩).1
      have hlin_cont : Continuous (fun s : ℝ ↦ Real.exp M * s) :=
        continuous_const.mul continuous_id
      have hhi : ∫ s in (0 : ℝ)..t, (Real.exp s - 1) ≤ ∫ s in (0 : ℝ)..t, Real.exp M * s :=
        intervalIntegral.integral_mono_on ht.1 (hf_cont.intervalIntegrable 0 t)
          (hlin_cont.intervalIntegrable 0 t) fun s hs ↦
            (hstep1 s ⟨hs.1, hs.2.trans ht.2⟩).2
      have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp M * s = Real.exp M * (t ^ 2 / 2) := by
        have hd2 : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun x : ℝ ↦ Real.exp M * (x ^ 2 / 2)) (Real.exp M * s) s := fun s _ ↦ by
          have hp := ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).const_mul (Real.exp M)
          refine hp.congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hlin_cont.intervalIntegrable 0 t)]
        ring
      rw [hftc, hint_eq] at hhi
      rw [hftc] at hnn
      exact ⟨hnn, hhi⟩
    have hstep3 : ∀ t ∈ Set.Icc (0 : ℝ) v,
        0 ≤ Real.exp t - (1 + t + t ^ 2 / 2) ∧
        Real.exp t - (1 + t + t ^ 2 / 2) ≤ Real.exp M * (t ^ 3 / 6) := by
      intro t ht
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2))
            (Real.exp s - (1 + s)) s := fun s _ ↦ by
        have h1 := Real.hasDerivAt_exp s
        have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2) (1 + s) s := by
          have hp := ((hasDerivAt_id s).const_add (1 : ℝ)).add
            ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
          refine hp.congr_deriv ?_
          ring
        exact h1.sub h2
      have hf_cont : Continuous (fun s : ℝ ↦ Real.exp s - (1 + s)) :=
        Real.continuous_exp.sub (continuous_const.add continuous_id)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hf_cont.intervalIntegrable 0 t)
      have h0 : Real.exp (0 : ℝ) - (1 + 0 + (0 : ℝ) ^ 2 / 2) = 0 := by
        rw [Real.exp_zero]; norm_num
      rw [h0, sub_zero] at hftc
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.exp s - (1 + s)) :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          (hstep2 s ⟨hs.1, hs.2.trans ht.2⟩).1
      have hq_cont : Continuous (fun s : ℝ ↦ Real.exp M * (s ^ 2 / 2)) :=
        continuous_const.mul ((continuous_pow 2).div_const 2)
      have hhi : ∫ s in (0 : ℝ)..t, (Real.exp s - (1 + s)) ≤
          ∫ s in (0 : ℝ)..t, Real.exp M * (s ^ 2 / 2) :=
        intervalIntegral.integral_mono_on ht.1 (hf_cont.intervalIntegrable 0 t)
          (hq_cont.intervalIntegrable 0 t) fun s hs ↦
            (hstep2 s ⟨hs.1, hs.2.trans ht.2⟩).2
      have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp M * (s ^ 2 / 2) = Real.exp M * (t ^ 3 / 6) := by
        have hd2 : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun x : ℝ ↦ Real.exp M * (x ^ 3 / 6))
              (Real.exp M * (s ^ 2 / 2)) s := fun s _ ↦ by
          have hp := ((hasDerivAt_pow 3 s).div_const (6 : ℝ)).const_mul (Real.exp M)
          refine hp.congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hq_cont.intervalIntegrable 0 t)]
        ring
      rw [hftc, hint_eq] at hhi
      rw [hftc] at hnn
      exact ⟨hnn, hhi⟩
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) v,
        HasDerivAt (fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
          (Real.exp s - (1 + s + s ^ 2 / 2)) s := fun s _ ↦ by
      have h1 := Real.hasDerivAt_exp s
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6)
          (1 + s + s ^ 2 / 2) s := by
        have hp := (((hasDerivAt_id s).const_add (1 : ℝ)).add
          ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).add
          ((hasDerivAt_pow 3 s).div_const (6 : ℝ))
        refine hp.congr_deriv ?_
        ring
      exact h1.sub h2
    have hf_cont : Continuous (fun s : ℝ ↦ Real.exp s - (1 + s + s ^ 2 / 2)) :=
      Real.continuous_exp.sub
        ((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hf_cont.intervalIntegrable 0 v)
    have h0 : Real.exp (0 : ℝ) - (1 + 0 + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6) = 0 := by
      rw [Real.exp_zero]; norm_num
    rw [h0, sub_zero] at hftc
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..v, (Real.exp s - (1 + s + s ^ 2 / 2)) :=
      intervalIntegral.integral_nonneg hv_nn fun s hs ↦ (hstep3 s hs).1
    have hc_cont : Continuous (fun s : ℝ ↦ Real.exp M * (s ^ 3 / 6)) :=
      continuous_const.mul ((continuous_pow 3).div_const 6)
    have hhi : ∫ s in (0 : ℝ)..v, (Real.exp s - (1 + s + s ^ 2 / 2)) ≤
        ∫ s in (0 : ℝ)..v, Real.exp M * (s ^ 3 / 6) :=
      intervalIntegral.integral_mono_on hv_nn (hf_cont.intervalIntegrable 0 v)
        (hc_cont.intervalIntegrable 0 v) fun s hs ↦ (hstep3 s hs).2
    have hint_eq : ∫ s in (0 : ℝ)..v, Real.exp M * (s ^ 3 / 6) = (Real.exp M / 24) * v ^ 4 := by
      have hd2 : ∀ s ∈ Set.uIcc (0 : ℝ) v,
          HasDerivAt (fun x : ℝ ↦ (Real.exp M / 24) * x ^ 4)
            (Real.exp M * (s ^ 3 / 6)) s := fun s _ ↦ by
        have hp := (hasDerivAt_pow 4 s).const_mul (Real.exp M / 24)
        refine hp.congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc_cont.intervalIntegrable 0 v)]
      ring
    rw [hftc, hint_eq] at hhi
    rw [hftc] at hnn
    exact ⟨hnn, hhi⟩

private lemma abs_log_one_add_sub_le_sq {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.log (1 + w) - w| ≤ w ^ 2 := by
  have hw_lo : -1 / 2 ≤ w := by linarith [(abs_le.mp hw).1]
  have hw_pos : 0 < 1 + w := by linarith
  have hup : Real.log (1 + w) - w ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos hw_pos
    linarith
  have hlo : -w ^ 2 ≤ Real.log (1 + w) - w := by
    rcases le_total 0 w with hwnn | hwnp
    · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) w,
          HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - t + t ^ 2)
            ((2 * s ^ 2 + s) / (1 + s)) s := fun s hs ↦ by
        rw [Set.uIcc_of_le hwnn] at hs
        have hs_pos : (1 + s) ≠ 0 := by linarith [hs.1]
        have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + s)) s := by
          have hl : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by
            simpa using (hasDerivAt_id s).const_add (1 : ℝ)
          simpa [one_div] using hl.log hs_pos
        have hp := (hlog.sub (hasDerivAt_id s)).add (hasDerivAt_pow 2 s)
        refine hp.congr_deriv ?_
        field_simp [hs_pos]
        ring
      have hf_cont : ContinuousOn (fun s : ℝ ↦ (2 * s ^ 2 + s) / (1 + s)) (Set.uIcc 0 w) := by
        rw [Set.uIcc_of_le hwnn]
        refine ContinuousOn.div
          (((continuous_const.mul (continuous_pow 2)).add continuous_id).continuousOn)
          ((continuous_const.add continuous_id).continuousOn) fun s hs ↦ by linarith [hs.1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (ContinuousOn.intervalIntegrable hf_cont)
      have h0 : Real.log (1 + (0 : ℝ)) - 0 + (0 : ℝ) ^ 2 = 0 := by
        rw [add_zero, Real.log_one]; norm_num
      rw [h0, sub_zero] at hftc
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..w, (2 * s ^ 2 + s) / (1 + s) :=
        intervalIntegral.integral_nonneg hwnn fun s hs ↦
          div_nonneg (by nlinarith [hs.1, sq_nonneg s]) (by linarith [hs.1])
      rw [hftc] at hnn
      linarith
    · set v : ℝ := -w
      have hv_nn : 0 ≤ v := by dsimp only [v]; linarith
      have hv_half : v ≤ 1 / 2 := by dsimp only [v]; linarith
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) v,
          HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2)
            ((s * (1 - 2 * s)) / (1 - s)) s := fun s hs ↦ by
        rw [Set.uIcc_of_le hv_nn] at hs
        have hs_pos : (1 - s) ≠ 0 := by linarith [hs.2, hv_half]
        have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - s)) s := by
          have hl : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
          simpa using hl.log hs_pos
        have hp := (hlog.add (hasDerivAt_id s)).add (hasDerivAt_pow 2 s)
        refine hp.congr_deriv ?_
        field_simp [hs_pos]
        ring
      have hf_cont : ContinuousOn (fun s : ℝ ↦ (s * (1 - 2 * s)) / (1 - s)) (Set.uIcc 0 v) := by
        rw [Set.uIcc_of_le hv_nn]
        refine ContinuousOn.div
          ((continuous_id.mul
            (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn)
          ((continuous_const.sub continuous_id).continuousOn) fun s hs ↦ by
            linarith [hs.2, hv_half]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (ContinuousOn.intervalIntegrable hf_cont)
      have h0 : Real.log (1 - (0 : ℝ)) + 0 + (0 : ℝ) ^ 2 = 0 := by
        rw [sub_zero, Real.log_one]; norm_num
      rw [h0, sub_zero] at hftc
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..v, (s * (1 - 2 * s)) / (1 - s) :=
        intervalIntegral.integral_nonneg hv_nn fun s hs ↦
          div_nonneg (mul_nonneg hs.1 (by linarith [hs.2, hv_half])) (by linarith [hs.2, hv_half])
      rw [hftc] at hnn
      have hrew : Real.log (1 - v) + v + v ^ 2 = Real.log (1 + w) - w + w ^ 2 := by
        dsimp only [v]; ring_nf
      linarith
  rw [abs_le]
  exact ⟨hlo, by linarith [sq_nonneg w]⟩

set_option maxHeartbeats 800000 in
-- Parity Taylor-cumulant 4th-order integral assembly requires extra heartbeats.
/-- Symmetric finite-box two-loop parity cumulant expansion (`O(1 / β ^ 2)` remainder):
    under an even base action `H₀ (-x) = H₀ x`, an odd cubic interaction `V₃ (-x) = -V₃ x`
    scaled by `1 / √β`, and an even quartic interaction `V₄ (-x) = V₄ x` scaled by `1 / β`,
    all `β ^ (-1 / 2)` and `β ^ (-3 / 2)` terms cancel identically on `[-R, R]^D` and the log
    partition ratio matches `((1 / 2) * E₀[V₃ ^ 2] - E₀[V₄]) / β` within `O(1 / β ^ 2)`. -/
theorem boxProbExpect_parity_twoLoop_logRatio_le {D : ℕ} {R M₃ M₄ β : ℝ}
    (hR : 0 < R) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hβ : max 1 (4 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄)) ≤ β)
    {H₀ V₃ V₄ : (Fin D → ℝ) → ℝ}
    (hH₀ : Continuous H₀) (hV₃ : Continuous V₃) (hV₄ : Continuous V₄)
    (heven₀ : ∀ x : Fin D → ℝ, H₀ (-x) = H₀ x)
    (hodd₃ : ∀ x : Fin D → ℝ, V₃ (-x) = -V₃ x)
    (heven₄ : ∀ x : Fin D → ℝ, V₄ (-x) = V₄ x)
    (hbd₃ : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) → |V₃ x| ≤ M₃)
    (hbd₄ : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) → |V₄ x| ≤ M₄) :
    let Z₀ := boxIterIntegral D (-R) R (fun x ↦ Real.exp (-H₀ x))
    let Z_β := boxIterIntegral D (-R) R
      (fun x ↦ Real.exp (-(H₀ x + V₃ x / Real.sqrt β + V₄ x / β)))
    let c₂ := (1 / 2 : ℝ) * boxProbExpect D (-R) R H₀ (fun x ↦ (V₃ x) ^ 2) -
      boxProbExpect D (-R) R H₀ V₄
    |Real.log (Z_β / Z₀) - c₂ / β| ≤
      (5 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄)) / β ^ 2 := by
  intro Z₀ Z_β c₂
  have hlt : -R < R := by linarith
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ_large : 4 * (M₃ + M₄ + 1) ^ 4 * Real.exp (M₃ + M₄) ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hsβ1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ1
  have hsβ_pos : 0 < Real.sqrt β := lt_of_lt_of_le zero_lt_one hsβ1
  have hZ₀_pos : 0 < Z₀ := boxPartition_pos hlt hH₀
  let u : (Fin D → ℝ) → ℝ := fun x ↦ V₃ x / Real.sqrt β + V₄ x / β
  have hu_cont : Continuous u :=
    (hV₃.div_const (Real.sqrt β)).add (hV₄.div_const β)
  -- Z_β / Z₀ = E₀[exp(-u)]
  have hratio_eq : Z_β / Z₀ = boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x)) := by
    unfold boxProbExpect
    congr 1
    have hfn : (fun x : Fin D → ℝ ↦ Real.exp (-(H₀ x + V₃ x / Real.sqrt β + V₄ x / β))) =
        fun x ↦ Real.exp (-u x) * Real.exp (-H₀ x) := by
      funext x
      dsimp only [u]
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [Z_β]
    rw [hfn]
  -- Parity cancellations: E₀[V₃] = 0, E₀[V₃^3] = 0, E₀[V₃ * V₄] = 0, E₀[V₃ * V₄^2] = 0.
  have hE_V3 : boxProbExpect D (-R) R H₀ V₃ = 0 :=
    boxProbExpect_even_odd_eq_zero R hH₀ hV₃ heven₀ hodd₃
  have hE_V3_cub : boxProbExpect D (-R) R H₀ (fun x ↦ (V₃ x) ^ 3) = 0 :=
    boxProbExpect_even_odd_eq_zero R hH₀ (hV₃.pow 3) heven₀ fun x ↦ by
      rw [hodd₃ x]
      ring
  have hE_V3V4 : boxProbExpect D (-R) R H₀ (fun x ↦ V₃ x * V₄ x) = 0 :=
    boxProbExpect_even_odd_eq_zero R hH₀ (hV₃.mul hV₄) heven₀ fun x ↦ by
      rw [hodd₃ x, heven₄ x]
      ring
  have hE_V3V4_sq : boxProbExpect D (-R) R H₀ (fun x ↦ V₃ x * (V₄ x) ^ 2) = 0 :=
    boxProbExpect_even_odd_eq_zero R hH₀ (hV₃.mul (hV₄.pow 2)) heven₀ fun x ↦ by
      rw [hodd₃ x, heven₄ x]
      ring
  -- Pointwise Taylor expansion: exp(-u) = 1 - u + u^2/2 - u^3/6 + R4(x)
  let P₃ : (Fin D → ℝ) → ℝ := fun x ↦ 1 - u x + (u x) ^ 2 / 2 - (u x) ^ 3 / 6
  have hP₃_cont : Continuous P₃ :=
    (((continuous_const.sub hu_cont).add ((hu_cont.pow 2).div_const 2)).sub
      ((hu_cont.pow 3).div_const 6))
  have hexp_u_cont : Continuous (fun x : Fin D → ℝ ↦ Real.exp (-u x)) :=
    Real.continuous_exp.comp hu_cont.neg
  have hu_bd : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) →
      |u x| ≤ M₃ + M₄ ∧ |u x| ≤ (M₃ + M₄) / Real.sqrt β := by
    intro x hx
    have h1 : |V₃ x / Real.sqrt β| ≤ M₃ / Real.sqrt β := by
      rw [abs_div, abs_of_pos hsβ_pos]
      exact div_le_div_of_nonneg_right (hbd₃ x hx) hsβ_pos.le
    have h2 : |V₄ x / β| ≤ M₄ / Real.sqrt β := by
      rw [abs_div, abs_of_pos hβ_pos]
      calc |V₄ x| / β ≤ M₄ / β := div_le_div_of_nonneg_right (hbd₄ x hx) hβ_pos.le
        _ ≤ M₄ / Real.sqrt β := by
            by_cases h0 : M₄ = 0
            · subst h0; simp
            · have hm_pos : 0 < M₄ := lt_of_le_of_ne hM₄ (Ne.symm h0)
              refine div_le_div_of_nonneg_left hm_pos.le hsβ_pos ?_
              calc Real.sqrt β = Real.sqrt β * 1 := (mul_one _).symm
                _ ≤ Real.sqrt β * Real.sqrt β :=
                    mul_le_mul_of_nonneg_left hsβ1 hsβ_pos.le
                _ = β := Real.mul_self_sqrt hβ_pos.le
    have htri := abs_add_le (V₃ x / Real.sqrt β) (V₄ x / β)
    have hsmall : |u x| ≤ (M₃ + M₄) / Real.sqrt β := by
      dsimp only [u]
      calc |V₃ x / Real.sqrt β + V₄ x / β|
          ≤ M₃ / Real.sqrt β + M₄ / Real.sqrt β := by linarith
        _ = (M₃ + M₄) / Real.sqrt β := by ring
    have hbig : (M₃ + M₄) / Real.sqrt β ≤ M₃ + M₄ :=
      div_le_self (by linarith) hsβ1
    exact ⟨hsmall.trans hbig, hsmall⟩
  have hR4_bd : |boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x)) -
      boxProbExpect D (-R) R H₀ P₃| ≤
      (Real.exp (M₃ + M₄) / 24) * (M₃ + M₄) ^ 4 / β ^ 2 := by
    have hsub_eq : boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x)) -
        boxProbExpect D (-R) R H₀ P₃ =
        boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x) - P₃ x) := by
      have hneg := boxProbExpect_const_mul (a := -R) (b := R) hH₀ hP₃_cont (-1 : ℝ)
      have had := boxProbExpect_add (a := -R) (b := R)
        (φ := fun x ↦ Real.exp (-u x)) (ψ := fun x ↦ (-1 : ℝ) * P₃ x)
        hH₀ hexp_u_cont (continuous_const.mul hP₃_cont)
      have hfn : (fun x ↦ Real.exp (-u x) + (-1 : ℝ) * P₃ x) =
          fun x ↦ Real.exp (-u x) - P₃ x := by funext x; ring
      rw [hfn] at had
      linarith
    rw [hsub_eq]
    have hdiff_nn : 0 ≤ boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x) - P₃ x) :=
      boxProbExpect_nonneg hlt hH₀ (hexp_u_cont.sub hP₃_cont) fun x hx ↦
        (exp_fourthOrder_taylor_bound (hu_bd x hx).1).1
    rw [abs_of_nonneg hdiff_nn]
    have hconst_le := boxProbExpect_mono hlt hH₀ (hexp_u_cont.sub hP₃_cont) continuous_const
      (ψ := fun _ ↦ (Real.exp (M₃ + M₄) / 24) * (M₃ + M₄) ^ 4 / β ^ 2) fun x hx ↦ by
        have ht := (exp_fourthOrder_taylor_bound (hu_bd x hx).1).2
        have hu4 : (u x) ^ 4 ≤ (M₃ + M₄) ^ 4 / β ^ 2 := by
          have habs4 : (u x) ^ 4 = |u x| ^ 4 := by
            calc (u x) ^ 4 = ((u x) ^ 2) ^ 2 := by ring
              _ = (|u x| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |u x| ^ 4 := by ring
          rw [habs4]
          have hp := pow_le_pow_left₀ (abs_nonneg _) (hu_bd x hx).2 4
          have hsq4 : ((M₃ + M₄) / Real.sqrt β) ^ 4 = (M₃ + M₄) ^ 4 / β ^ 2 := by
            rw [div_pow]
            congr 1
            calc (Real.sqrt β) ^ 4 = ((Real.sqrt β) ^ 2) ^ 2 := by ring
              _ = β ^ 2 := by rw [Real.sq_sqrt hβ_pos.le]
          rwa [hsq4] at hp
        calc Real.exp (-u x) - P₃ x
            ≤ (Real.exp (M₃ + M₄) / 24) * (u x) ^ 4 := ht
          _ ≤ (Real.exp (M₃ + M₄) / 24) * ((M₃ + M₄) ^ 4 / β ^ 2) :=
              mul_le_mul_of_nonneg_left hu4 (by positivity)
          _ = (Real.exp (M₃ + M₄) / 24) * (M₃ + M₄) ^ 4 / β ^ 2 := by ring
    rwa [boxProbExpect_const hlt hH₀] at hconst_le
  let remEven : (Fin D → ℝ) → ℝ := fun x ↦
    ((V₄ x) ^ 2 - (V₃ x) ^ 2 * V₄ x) / (2 * β ^ 2) - (V₄ x) ^ 3 / (6 * β ^ 3)
  have hrem_cont : Continuous remEven :=
    ((((hV₄.pow 2).sub ((hV₃.pow 2).mul hV₄)).div_const (2 * β ^ 2)).sub
      ((hV₄.pow 3).div_const (6 * β ^ 3)))
  have hP₃_decomp : ∀ x : Fin D → ℝ,
      P₃ x = (1 + (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β + remEven x) +
        ((-1 / Real.sqrt β) * V₃ x + (1 / (β * Real.sqrt β)) * (V₃ x * V₄ x) +
          (-1 / (6 * (β * Real.sqrt β))) * (V₃ x) ^ 3 +
          (-1 / (2 * β ^ 2 * Real.sqrt β)) * (V₃ x * (V₄ x) ^ 2)) := by
    intro x
    dsimp only [P₃, u, remEven]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt β := ⟨_, rfl⟩
    have hβ_eq : β = s ^ 2 := by rw [hs, Real.sq_sqrt hβ_pos.le]
    have hs_ne : s ≠ 0 := hs ▸ hsβ_pos.ne'
    rw [← hs, hβ_eq]
    field_simp [hs_ne]
    ring
  have hodd_sum_zero : boxProbExpect D (-R) R H₀
      (fun x ↦ (-1 / Real.sqrt β) * V₃ x + (1 / (β * Real.sqrt β)) * (V₃ x * V₄ x) +
        (-1 / (6 * (β * Real.sqrt β))) * (V₃ x) ^ 3 +
        (-1 / (2 * β ^ 2 * Real.sqrt β)) * (V₃ x * (V₄ x) ^ 2)) = 0 := by
    let f1 : (Fin D → ℝ) → ℝ := fun x ↦ (-1 / Real.sqrt β) * V₃ x
    let f2 : (Fin D → ℝ) → ℝ := fun x ↦ (1 / (β * Real.sqrt β)) * (V₃ x * V₄ x)
    let f3 : (Fin D → ℝ) → ℝ := fun x ↦ (-1 / (6 * (β * Real.sqrt β))) * (V₃ x) ^ 3
    let f4 : (Fin D → ℝ) → ℝ := fun x ↦ (-1 / (2 * β ^ 2 * Real.sqrt β)) * (V₃ x * (V₄ x) ^ 2)
    have hc1 : Continuous f1 := continuous_const.mul hV₃
    have hc2 : Continuous f2 := continuous_const.mul (hV₃.mul hV₄)
    have hc3 : Continuous f3 := continuous_const.mul (hV₃.pow 3)
    have hc4 : Continuous f4 := continuous_const.mul (hV₃.mul (hV₄.pow 2))
    have h1 := boxProbExpect_add (a := -R) (b := R)
      (φ := fun x ↦ f1 x + f2 x + f3 x) (ψ := f4) hH₀ ((hc1.add hc2).add hc3) hc4
    have h2 := boxProbExpect_add (a := -R) (b := R)
      (φ := fun x ↦ f1 x + f2 x) (ψ := f3) hH₀ (hc1.add hc2) hc3
    have h3 := boxProbExpect_add (a := -R) (b := R) (φ := f1) (ψ := f2) hH₀ hc1 hc2
    rw [h1, h2, h3]
    dsimp only [f1, f2, f3, f4]
    rw [boxProbExpect_const_mul (a := -R) (b := R) hH₀ hV₃,
      boxProbExpect_const_mul (a := -R) (b := R) (φ := fun x ↦ V₃ x * V₄ x) hH₀ (hV₃.mul hV₄),
      boxProbExpect_const_mul (a := -R) (b := R) (φ := fun x ↦ (V₃ x) ^ 3) hH₀ (hV₃.pow 3),
      boxProbExpect_const_mul (a := -R) (b := R)
        (φ := fun x ↦ V₃ x * (V₄ x) ^ 2) hH₀ (hV₃.mul (hV₄.pow 2)),
      hE_V3, hE_V3V4, hE_V3_cub, hE_V3V4_sq]
    ring
  have hEP₃ : boxProbExpect D (-R) R H₀ P₃ =
      1 + c₂ / β + boxProbExpect D (-R) R H₀ remEven := by
    have hfn : P₃ = fun x ↦ (1 + (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β + remEven x) +
        ((-1 / Real.sqrt β) * V₃ x + (1 / (β * Real.sqrt β)) * (V₃ x * V₄ x) +
          (-1 / (6 * (β * Real.sqrt β))) * (V₃ x) ^ 3 +
          (-1 / (2 * β ^ 2 * Real.sqrt β)) * (V₃ x * (V₄ x) ^ 2)) := funext hP₃_decomp
    have h1_c : Continuous (fun _ : Fin D → ℝ ↦ (1 : ℝ)) := continuous_const
    have hlead_cont : Continuous (fun x ↦ (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β) :=
      (hV₄.neg.add (continuous_const.mul (hV₃.pow 2))).div_const β
    have heven_part_cont : Continuous
        (fun x ↦ 1 + (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β + remEven x) :=
      (h1_c.add hlead_cont).add hrem_cont
    have hodd_part_cont : Continuous
        (fun x ↦ (-1 / Real.sqrt β) * V₃ x + (1 / (β * Real.sqrt β)) * (V₃ x * V₄ x) +
          (-1 / (6 * (β * Real.sqrt β))) * (V₃ x) ^ 3 +
          (-1 / (2 * β ^ 2 * Real.sqrt β)) * (V₃ x * (V₄ x) ^ 2)) :=
      ((((continuous_const.mul hV₃).add (continuous_const.mul (hV₃.mul hV₄))).add
        (continuous_const.mul (hV₃.pow 3))).add
        (continuous_const.mul (hV₃.mul (hV₄.pow 2))))
    have ha1 := boxProbExpect_add (a := -R) (b := R) hH₀ heven_part_cont hodd_part_cont
    have ha2 := boxProbExpect_add (a := -R) (b := R)
      (φ := fun x ↦ 1 + (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β) (ψ := remEven)
      hH₀ (h1_c.add hlead_cont) hrem_cont
    have ha3 := boxProbExpect_add (a := -R) (b := R)
      (φ := fun _ ↦ (1 : ℝ)) (ψ := fun x ↦ (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β)
      hH₀ h1_c hlead_cont
    rw [hfn, ha1, hodd_sum_zero, add_zero, ha2, ha3, boxProbExpect_const hlt hH₀ 1]
    have hdiv_eq : (fun x ↦ (-V₄ x + (1 / 2 : ℝ) * (V₃ x) ^ 2) / β) =
        fun x ↦ (1 / β) * ((1 / 2 : ℝ) * (V₃ x) ^ 2 + (-1 : ℝ) * V₄ x) := by
      funext x; ring
    have hv3sq_c : Continuous (fun x ↦ (V₃ x) ^ 2) := hV₃.pow 2
    rw [hdiv_eq,
      boxProbExpect_const_mul (a := -R) (b := R)
        (φ := fun x ↦ (1 / 2 : ℝ) * (V₃ x) ^ 2 + (-1 : ℝ) * V₄ x) hH₀
        ((continuous_const.mul hv3sq_c).add (continuous_const.mul hV₄)) (1 / β),
      boxProbExpect_add (a := -R) (b := R)
        (φ := fun x ↦ (1 / 2 : ℝ) * (V₃ x) ^ 2) (ψ := fun x ↦ (-1 : ℝ) * V₄ x) hH₀
        (continuous_const.mul hv3sq_c) (continuous_const.mul hV₄),
      boxProbExpect_const_mul (a := -R) (b := R) (φ := fun x ↦ (V₃ x) ^ 2) hH₀ hv3sq_c (1 / 2 : ℝ),
      boxProbExpect_const_mul (a := -R) (b := R) hH₀ hV₄ (-1 : ℝ)]
    dsimp only [c₂]
    ring
  have hrem_bd : |boxProbExpect D (-R) R H₀ remEven| ≤
      (M₃ + M₄ + 1) ^ 3 / β ^ 2 := by
    have hpt : ∀ x : Fin D → ℝ, (∀ i : Fin D, x i ∈ Set.Icc (-R) R) →
        |remEven x| ≤ (M₃ + M₄ + 1) ^ 3 / β ^ 2 := by
      intro x hx
      dsimp only [remEven]
      have hv3 : |V₃ x| ≤ M₃ := hbd₃ x hx
      have hv4 : |V₄ x| ≤ M₄ := hbd₄ x hx
      have hv3_sq : (V₃ x) ^ 2 ≤ M₃ ^ 2 := by
        rw [← sq_abs (V₃ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hv3 2
      have hv4_sq : (V₄ x) ^ 2 ≤ M₄ ^ 2 := by
        rw [← sq_abs (V₄ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hv4 2
      have hv4_cub : |V₄ x| ^ 3 ≤ M₄ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hv4 3
      have h1 : |((V₄ x) ^ 2 - (V₃ x) ^ 2 * V₄ x) / (2 * β ^ 2)| ≤
          (M₄ ^ 2 + M₃ ^ 2 * M₄) / (2 * β ^ 2) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * β ^ 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc |(V₄ x) ^ 2 - (V₃ x) ^ 2 * V₄ x|
            ≤ |(V₄ x) ^ 2| + |(V₃ x) ^ 2 * V₄ x| := abs_sub _ _
          _ = (V₄ x) ^ 2 + (V₃ x) ^ 2 * |V₄ x| := by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg _)]
          _ ≤ M₄ ^ 2 + M₃ ^ 2 * M₄ :=
              add_le_add hv4_sq (mul_le_mul hv3_sq hv4 (abs_nonneg _) (by positivity))
      have h2 : |(V₄ x) ^ 3 / (6 * β ^ 3)| ≤ M₄ ^ 3 / (6 * β ^ 2) := by
        rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 6 * β ^ 3)]
        calc |V₄ x| ^ 3 / (6 * β ^ 3)
            ≤ M₄ ^ 3 / (6 * β ^ 3) := div_le_div_of_nonneg_right hv4_cub (by positivity)
          _ ≤ M₄ ^ 3 / (6 * β ^ 2) := by
              by_cases h0 : M₄ = 0
              · subst h0; simp
              · have hm_pos : 0 < M₄ ^ 3 := pow_pos (lt_of_le_of_ne hM₄ (Ne.symm h0)) 3
                refine div_le_div_of_nonneg_left hm_pos.le (by positivity) ?_
                have hβ23 : β ^ 2 ≤ β ^ 3 := by
                  calc β ^ 2 = β ^ 2 * 1 := (mul_one _).symm
                    _ ≤ β ^ 2 * β := mul_le_mul_of_nonneg_left hβ1 (by positivity)
                    _ = β ^ 3 := by ring
                linarith
      have htri := abs_sub (((V₄ x) ^ 2 - (V₃ x) ^ 2 * V₄ x) / (2 * β ^ 2))
        ((V₄ x) ^ 3 / (6 * β ^ 3))
      have hpoly : (M₄ ^ 2 + M₃ ^ 2 * M₄) / 2 + M₄ ^ 3 / 6 ≤ (M₃ + M₄ + 1) ^ 3 := by
        nlinarith [hM₃, hM₄, sq_nonneg M₃, sq_nonneg M₄]
      calc |remEven x|
          ≤ (M₄ ^ 2 + M₃ ^ 2 * M₄) / (2 * β ^ 2) + M₄ ^ 3 / (6 * β ^ 2) :=
            htri.trans (add_le_add h1 h2)
        _ = ((M₄ ^ 2 + M₃ ^ 2 * M₄) / 2 + M₄ ^ 3 / 6) / β ^ 2 := by ring
        _ ≤ (M₃ + M₄ + 1) ^ 3 / β ^ 2 := div_le_div_of_nonneg_right hpoly (by positivity)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hlo := boxProbExpect_mono hlt hH₀ continuous_const hrem_cont
        (φ := fun _ ↦ -((M₃ + M₄ + 1) ^ 3 / β ^ 2))
        fun x hx ↦ (abs_le.mp (hpt x hx)).1
      rwa [boxProbExpect_const hlt hH₀] at hlo
    · have hhi := boxProbExpect_mono hlt hH₀ hrem_cont continuous_const
        (ψ := fun _ ↦ (M₃ + M₄ + 1) ^ 3 / β ^ 2)
        fun x hx ↦ (abs_le.mp (hpt x hx)).2
      rwa [boxProbExpect_const hlt hH₀] at hhi
  have hc₂_bd : |c₂| ≤ (M₃ + M₄ + 1) ^ 2 := by
    have hv3_bd : |boxProbExpect D (-R) R H₀ (fun x ↦ (V₃ x) ^ 2)| ≤ M₃ ^ 2 := by
      have hnn := boxProbExpect_nonneg (φ := fun x ↦ (V₃ x) ^ 2) hlt hH₀ (hV₃.pow 2)
        fun x _ ↦ sq_nonneg (V₃ x)
      rw [abs_of_nonneg hnn]
      have hhi := boxProbExpect_mono hlt hH₀ (hV₃.pow 2) continuous_const
        (φ := fun x ↦ (V₃ x) ^ 2) (ψ := fun _ ↦ M₃ ^ 2) fun x hx ↦ by
          rw [← sq_abs (V₃ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd₃ x hx) 2
      rwa [boxProbExpect_const hlt hH₀] at hhi
    have hv4_bd : |boxProbExpect D (-R) R H₀ V₄| ≤ M₄ := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hlo := boxProbExpect_mono hlt hH₀ continuous_const hV₄ (φ := fun _ ↦ -M₄)
          fun x hx ↦ (abs_le.mp (hbd₄ x hx)).1
        rwa [boxProbExpect_const hlt hH₀] at hlo
      · have hhi := boxProbExpect_mono hlt hH₀ hV₄ continuous_const (ψ := fun _ ↦ M₄)
          fun x hx ↦ (abs_le.mp (hbd₄ x hx)).2
        rwa [boxProbExpect_const hlt hH₀] at hhi
    dsimp only [c₂]
    have htri := abs_sub ((1 / 2 : ℝ) * boxProbExpect D (-R) R H₀ (fun x ↦ (V₃ x) ^ 2))
      (boxProbExpect D (-R) R H₀ V₄)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    nlinarith [hM₃, hM₄]
  set P : ℝ := M₃ + M₄ + 1
  set E : ℝ := Real.exp (M₃ + M₄)
  have hP1 : 1 ≤ P := by dsimp only [P]; linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hPE_pos : 0 < P ^ 4 * E := by positivity
  set δ_w : ℝ := (boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x)) -
      boxProbExpect D (-R) R H₀ P₃) + boxProbExpect D (-R) R H₀ remEven
  set w : ℝ := c₂ / β + δ_w
  have hZw : Z_β / Z₀ = 1 + w := by
    rw [hratio_eq]
    dsimp only [w, δ_w]
    linarith [hEP₃]
  have hδw_bd : |δ_w| ≤ ((25 / 24 : ℝ) * (P ^ 4 * E)) / β ^ 2 := by
    have htri := abs_add_le
      (boxProbExpect D (-R) R H₀ (fun x ↦ Real.exp (-u x)) - boxProbExpect D (-R) R H₀ P₃)
      (boxProbExpect D (-R) R H₀ remEven)
    have hp4 : (M₃ + M₄) ^ 4 ≤ P ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by dsimp only [P]; linarith) 4
    have hp3 : P ^ 3 ≤ P ^ 4 * E := by
      have h34 : P ^ 3 * 1 ≤ P ^ 3 * P := mul_le_mul_of_nonneg_left hP1 (by positivity)
      have h4e : P ^ 4 * 1 ≤ P ^ 4 * E := mul_le_mul_of_nonneg_left hE1 (by positivity)
      linarith [show P ^ 3 * P = P ^ 4 by ring]
    have hnum : (E / 24) * (M₃ + M₄) ^ 4 + P ^ 3 ≤ (25 / 24 : ℝ) * (P ^ 4 * E) := by
      have h1 : (E / 24) * (M₃ + M₄) ^ 4 ≤ (1 / 24 : ℝ) * (P ^ 4 * E) := by
        calc (E / 24) * (M₃ + M₄) ^ 4 ≤ (E / 24) * P ^ 4 :=
              mul_le_mul_of_nonneg_left hp4 (by positivity)
          _ = (1 / 24 : ℝ) * (P ^ 4 * E) := by ring
      linarith
    calc |δ_w|
        ≤ (E / 24) * (M₃ + M₄) ^ 4 / β ^ 2 + P ^ 3 / β ^ 2 :=
          htri.trans (add_le_add hR4_bd hrem_bd)
      _ = ((E / 24) * (M₃ + M₄) ^ 4 + P ^ 3) / β ^ 2 := by ring
      _ ≤ ((25 / 24 : ℝ) * (P ^ 4 * E)) / β ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
  have hc₂_div : |c₂ / β| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
    have hP24 : P ^ 2 ≤ P ^ 4 * E := by
      have h24 : P ^ 2 ≤ P ^ 4 := by
        have h1 : P ^ 2 * 1 ≤ P ^ 2 * P ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hP1] : 1 ≤ P ^ 2) (by positivity)
        linarith [show P ^ 2 * P ^ 2 = P ^ 4 by ring]
      have h4e : P ^ 4 * 1 ≤ P ^ 4 * E := mul_le_mul_of_nonneg_left hE1 (by positivity)
      linarith
    linarith [hc₂_bd, hβ_large]
  have hδw_quarter : |δ_w| ≤ 25 / 384 := by
    have hPE1 : 1 ≤ P ^ 4 * E :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hE1
    have hβ2_ge : 16 * (P ^ 4 * E) ≤ β ^ 2 := by
      have hsq1 : (4 * P ^ 4 * E) ^ 2 ≤ β ^ 2 :=
        pow_le_pow_left₀ (by positivity) hβ_large 2
      nlinarith [hPE1, hsq1]
    have h1 : ((25 / 24 : ℝ) * (P ^ 4 * E)) / β ^ 2 ≤
        ((25 / 24 : ℝ) * (P ^ 4 * E)) / (16 * (P ^ 4 * E)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hβ2_ge
    have h2 : ((25 / 24 : ℝ) * (P ^ 4 * E)) / (16 * (P ^ 4 * E)) = 25 / 384 := by
      field_simp [hPE_pos.ne']
      norm_num
    linarith
  have hw_half : |w| ≤ 1 / 2 := by
    have htri : |w| ≤ |c₂ / β| + |δ_w| := abs_add_le (c₂ / β) δ_w
    linarith
  have hlog_w := abs_log_one_add_sub_le_sq hw_half
  have hw_sq_bd : w ^ 2 ≤ 2 * (c₂ / β) ^ 2 + 2 * δ_w ^ 2 := by
    dsimp only [w]
    have h0 : 0 ≤ (c₂ / β - δ_w) ^ 2 := sq_nonneg _
    linarith
  have hc₂_sq : 2 * (c₂ / β) ^ 2 ≤ (2 * (P ^ 4 * E)) / β ^ 2 := by
    rw [div_pow, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ β ^ 2)
    have hsq : c₂ ^ 2 ≤ P ^ 4 := by
      rw [← sq_abs c₂]
      have hp := pow_le_pow_left₀ (abs_nonneg c₂) hc₂_bd 2
      linarith [show (P ^ 2) ^ 2 = P ^ 4 by ring]
    have h4e : P ^ 4 * 1 ≤ P ^ 4 * E := mul_le_mul_of_nonneg_left hE1 (by positivity)
    linarith
  have hδ_sq : 2 * δ_w ^ 2 ≤ |δ_w| := by
    rw [← sq_abs δ_w]
    have h2 : 2 * |δ_w| ≤ 1 := by linarith [hδw_quarter]
    have hm := mul_le_mul_of_nonneg_right h2 (abs_nonneg δ_w)
    linarith [show 2 * |δ_w| * |δ_w| = 2 * |δ_w| ^ 2 by ring]
  have hfinal_tri : |Real.log (1 + w) - c₂ / β| ≤ w ^ 2 + |δ_w| := by
    have hrew : Real.log (1 + w) - c₂ / β = (Real.log (1 + w) - w) + δ_w := by
      dsimp only [w]; ring
    rw [hrew]
    exact (abs_add_le (Real.log (1 + w) - w) δ_w).trans (add_le_add hlog_w le_rfl)
  rw [hZw]
  calc |Real.log (1 + w) - c₂ / β|
      ≤ w ^ 2 + |δ_w| := hfinal_tri
    _ ≤ 2 * (c₂ / β) ^ 2 + 2 * |δ_w| := by linarith [hw_sq_bd, hδ_sq]
    _ ≤ (2 * (P ^ 4 * E)) / β ^ 2 + 2 * (((25 / 24 : ℝ) * (P ^ 4 * E)) / β ^ 2) :=
        add_le_add hc₂_sq (mul_le_mul_of_nonneg_left hδw_bd zero_le_two)
    _ = ((49 / 12 : ℝ) * (P ^ 4 * E)) / β ^ 2 := by ring
    _ ≤ (5 * P ^ 4 * E) / β ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith [hPE_pos]

/-- Hasenfratz two-loop renormalization-group step invariant
    `b(s) / c₁ - s * log 2 - κ * log(b(s) / c₁)` along a dyadic inverse-coupling trajectory. -/
def hasenfratzStepInvariant (c₁ κ : ℝ) (b : ℕ → ℝ) (s : ℕ) : ℝ :=
  b s / c₁ - (s : ℝ) * Real.log 2 - κ * Real.log (b s / c₁)

private lemma sub_log_one_add_le_half_sq {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z - Real.log (1 + z) ∧ z - Real.log (1 + z) ≤ z ^ 2 / 2 := by
  have hpos : 0 < 1 + z := by linarith
  have hnn : 0 ≤ z - Real.log (1 + z) := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (s / (1 + s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hz] at hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hl : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + s)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by
        simpa using (hasDerivAt_id s).const_add (1 : ℝ)
      simpa [one_div] using h1.log hs1
    refine ((hasDerivAt_id s).sub hl).congr_deriv ?_
    field_simp [hs1]
    ring
  have hf_cont : ContinuousOn (fun s : ℝ ↦ s / (1 + s)) (Set.uIcc 0 z) := by
    rw [Set.uIcc_of_le hz]
    exact ContinuousOn.div continuous_id.continuousOn
      (continuous_const.add continuous_id).continuousOn fun s hs ↦ by linarith [hs.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable hf_cont)
  simp only [add_zero, Real.log_one, sub_zero] at hftc
  have hhi : ∫ s in (0 : ℝ)..z, s / (1 + s) ≤ ∫ s in (0 : ℝ)..z, s :=
    intervalIntegral.integral_mono_on hz (ContinuousOn.intervalIntegrable hf_cont)
      (continuous_id.intervalIntegrable 0 z) fun s hs ↦ by
        have hs1 : 1 ≤ 1 + s := by linarith [hs.1]
        exact div_le_self hs.1 hs1
  have hid_int : ∫ s in (0 : ℝ)..z, s = z ^ 2 / 2 := by
    have hd2 : ∀ s ∈ Set.uIcc (0 : ℝ) z, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := fun s _ ↦ by
      have hp := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (continuous_id.intervalIntegrable 0 z)]
    ring
  exact ⟨hnn, by linarith⟩

/-- Cauchy convergence and transmuted scale of `hasenfratzStepInvariant` at the universal
    Caswell-Jones ratio `twoLoopRatio4D G L = 51 / 121` along any dyadic coupling trajectory
    satisfying the two-loop step sandwich `|b(s+1) - b(s) - c₁ log 2 - (κ c₁^2 log 2)/b(s)|
    ≤ C_rem / b(s)^2`. -/
theorem hasenfratzStepInvariant_cauchy_and_limit_of_twoLoopSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {C_rem : ℝ} (hC_rem : 0 ≤ C_rem)
    {b : ℕ → ℝ}
    (hb0_ge : oneLoopBetaSlope4D G L ≤ b 0)
    (hb0_rem : 2 * C_rem ≤ oneLoopBetaSlope4D G L * Real.log 2 * (b 0) ^ 2)
    (hstep : ∀ s : ℕ,
      |b (s + 1) - b s - oneLoopBetaSlope4D G L * Real.log 2 -
        (twoLoopRatio4D G L * (oneLoopBetaSlope4D G L) ^ 2 * Real.log 2) / b s| ≤
          C_rem / (b s) ^ 2) :
    let c₁ := oneLoopBetaSlope4D G L
    let κ := twoLoopRatio4D G L
    let I := hasenfratzStepInvariant c₁ κ b
    (∀ s : ℕ, b 0 + (s : ℝ) * (c₁ * Real.log 2 / 2) ≤ b s) ∧
    CauchySeq I ∧
    ∃ (I_inf C_tail : ℝ),
      0 ≤ C_tail ∧
      Tendsto I atTop (𝓝 I_inf) ∧
      ∀ s : ℕ, |I s - I_inf| ≤ C_tail / b s := by
  intro c₁ κ I
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ_eq : κ = 51 / 121 := twoLoopRatio4D_eq G L
  have hκ_nn : 0 ≤ κ := by rw [hκ_eq]; norm_num
  have hb0_pos : 0 < b 0 := lt_of_lt_of_le hc₁ hb0_ge
  set η : ℝ := c₁ * Real.log 2 / 2
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  -- 1. Linear growth of b s
  have hlin : ∀ s : ℕ, b 0 + (s : ℝ) * η ≤ b s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
        have hbs_ge0 : b 0 ≤ b s := by
          have hs_nn : 0 ≤ (s : ℝ) * η := mul_nonneg (Nat.cast_nonneg s) hη_pos.le
          linarith
        have hbs_pos : 0 < b s := lt_of_lt_of_le hb0_pos hbs_ge0
        have hrem_le : C_rem / (b s) ^ 2 ≤ η := by
          have hbs2 : (b 0) ^ 2 ≤ (b s) ^ 2 := pow_le_pow_left₀ hb0_pos.le hbs_ge0 2
          calc C_rem / (b s) ^ 2 ≤ C_rem / (b 0) ^ 2 :=
                div_le_div_of_nonneg_left hC_rem (sq_pos_of_pos hb0_pos) hbs2
            _ ≤ η := by
                rw [div_le_iff₀ (sq_pos_of_pos hb0_pos)]
                dsimp only [η]
                linarith
        have h2loop_nn : 0 ≤ (κ * c₁ ^ 2 * Real.log 2) / b s := by positivity
        have hlo := (abs_le.mp (hstep s)).1
        have hstep_ge : η ≤ b (s + 1) - b s := by
          dsimp only [η] at hrem_le ⊢
          linarith
        push_cast
        linarith
  refine ⟨hlin, ?_⟩
  -- 2. One-step bound |I(s+1) - I(s)| <= C_step / (b s)^2 and step ceiling B_max
  set B_max : ℝ := c₁ * (2 + κ) * Real.log 2
  have hBmax_pos : 0 < B_max := by dsimp only [B_max]; positivity
  have hstep_bounds : ∀ s : ℕ,
      η ≤ b (s + 1) - b s ∧ b (s + 1) - b s ≤ B_max := by
    intro s
    have hbs_ge0 : b 0 ≤ b s := by
      have := hlin s
      have hs_nn : 0 ≤ (s : ℝ) * η := mul_nonneg (Nat.cast_nonneg s) hη_pos.le
      linarith
    have hbs_pos : 0 < b s := lt_of_lt_of_le hb0_pos hbs_ge0
    have hbs_ge_c1 : c₁ ≤ b s := hb0_ge.trans hbs_ge0
    have hrem_le : C_rem / (b s) ^ 2 ≤ η := by
      have hbs2 : (b 0) ^ 2 ≤ (b s) ^ 2 := pow_le_pow_left₀ hb0_pos.le hbs_ge0 2
      calc C_rem / (b s) ^ 2 ≤ C_rem / (b 0) ^ 2 :=
            div_le_div_of_nonneg_left hC_rem (sq_pos_of_pos hb0_pos) hbs2
        _ ≤ η := by
            rw [div_le_iff₀ (sq_pos_of_pos hb0_pos)]
            dsimp only [η]
            linarith
    have h2loop_nn : 0 ≤ (κ * c₁ ^ 2 * Real.log 2) / b s := by positivity
    have h2loop_hi : (κ * c₁ ^ 2 * Real.log 2) / b s ≤ κ * c₁ * Real.log 2 := by
      rw [div_le_iff₀ hbs_pos]
      have hm := mul_le_mul_of_nonneg_left hbs_ge_c1 (show 0 ≤ κ * c₁ * Real.log 2 by positivity)
      linarith [show κ * c₁ * Real.log 2 * c₁ = κ * c₁ ^ 2 * Real.log 2 by ring,
        show κ * c₁ * Real.log 2 * b s = (κ * c₁ * Real.log 2) * b s by ring]
    have habs := abs_le.mp (hstep s)
    refine ⟨?_, ?_⟩
    · dsimp only [η] at hrem_le ⊢
      linarith [habs.1]
    · dsimp only [B_max]
      dsimp only [η] at hrem_le
      linarith [habs.2]
  set C_step : ℝ := C_rem / c₁ + κ * c₁ * (κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2) +
    (κ / 2) * B_max ^ 2
  have hCstep_nn : 0 ≤ C_step := by dsimp only [C_step]; positivity
  have hI_step : ∀ s : ℕ, |I (s + 1) - I s| ≤ C_step / (b s) ^ 2 := by
    intro s
    have hbs_ge0 : b 0 ≤ b s := by
      have := hlin s
      have hs_nn : 0 ≤ (s : ℝ) * η := mul_nonneg (Nat.cast_nonneg s) hη_pos.le
      linarith
    have hbs_pos : 0 < b s := lt_of_lt_of_le hb0_pos hbs_ge0
    have hbs_ge_c1 : c₁ ≤ b s := hb0_ge.trans hbs_ge0
    have hb1_pos : 0 < b (s + 1) := by linarith [(hstep_bounds s).1]
    set u_s : ℝ := b s / c₁
    set u_next : ℝ := b (s + 1) / c₁
    have hus_ge1 : 1 ≤ u_s := (one_le_div hc₁).mpr hbs_ge_c1
    have hus_pos : 0 < u_s := lt_of_lt_of_le zero_lt_one hus_ge1
    set Δu : ℝ := u_next - u_s
    have hΔu_eq : Δu = (b (s + 1) - b s) / c₁ := by dsimp only [Δu, u_next, u_s]; ring
    have hΔu_nn : 0 ≤ Δu := by
      rw [hΔu_eq]
      exact div_nonneg (by linarith [(hstep_bounds s).1]) hc₁.le
    have hΔu_hi : Δu ≤ B_max / c₁ := by
      rw [hΔu_eq]
      exact div_le_div_of_nonneg_right (hstep_bounds s).2 hc₁.le
    set δ_s : ℝ := (b (s + 1) - b s - c₁ * Real.log 2 - (κ * c₁ ^ 2 * Real.log 2) / b s) / c₁
    have hδ_bd : |δ_s| ≤ (C_rem / c₁) / (b s) ^ 2 := by
      dsimp only [δ_s]
      rw [abs_div, abs_of_pos hc₁]
      calc |b (s + 1) - b s - c₁ * Real.log 2 - (κ * c₁ ^ 2 * Real.log 2) / b s| / c₁
          ≤ (C_rem / (b s) ^ 2) / c₁ := div_le_div_of_nonneg_right (hstep s) hc₁.le
        _ = (C_rem / c₁) / (b s) ^ 2 := by ring
    have hΔu_decomp : Δu - Real.log 2 = (κ * c₁ * Real.log 2) / b s + δ_s := by
      dsimp only [Δu, u_next, u_s, δ_s]
      field_simp [hc₁.ne', hbs_pos.ne']
      ring
    have hlog_ratio : Real.log u_next - Real.log u_s = Real.log (1 + Δu / u_s) := by
      have hun_pos : 0 < u_next := div_pos hb1_pos hc₁
      rw [← Real.log_div hun_pos.ne' hus_pos.ne']
      congr 1
      dsimp only [Δu]
      field_simp [hus_pos.ne']
      ring
    have hI_clean : I (s + 1) - I s =
        δ_s + κ * ((Real.log 2 - Δu) / u_s) +
          κ * (Δu / u_s - Real.log (1 + Δu / u_s)) := by
      dsimp only [I, hasenfratzStepInvariant]
      push_cast
      change (u_next - ((s : ℝ) + 1) * Real.log 2 - κ * Real.log u_next) -
          (u_s - (s : ℝ) * Real.log 2 - κ * Real.log u_s) = _
      have hl : (u_next - ((s : ℝ) + 1) * Real.log 2 - κ * Real.log u_next) -
          (u_s - (s : ℝ) * Real.log 2 - κ * Real.log u_s) =
          (Δu - Real.log 2) - κ * (Real.log u_next - Real.log u_s) := by
        dsimp only [Δu]; ring
      have hkc : (κ * c₁ * Real.log 2) / b s = (κ * Real.log 2) / u_s := by
        dsimp only [u_s]
        field_simp [hc₁.ne', hbs_pos.ne']
      rw [hl, hlog_ratio]
      have hsub1 : Δu - Real.log 2 = (κ * Real.log 2) / u_s + δ_s := by
        rw [← hkc]
        exact hΔu_decomp
      rw [hsub1]
      ring
    have ht2 : |κ * ((Real.log 2 - Δu) / u_s)| ≤
        (κ * c₁ * (κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2)) / (b s) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hκ_nn, abs_div, abs_of_pos hus_pos]
      have hdiff_abs : |Real.log 2 - Δu| ≤
          (κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2) / b s := by
        have hneg : Real.log 2 - Δu = -((κ * c₁ * Real.log 2) / b s + δ_s) := by
          linarith [hΔu_decomp]
        rw [hneg, abs_neg]
        have htri := abs_add_le ((κ * c₁ * Real.log 2) / b s) δ_s
        have h1 : |(κ * c₁ * Real.log 2) / b s| = (κ * c₁ * Real.log 2) / b s :=
          abs_of_nonneg (by positivity)
        have h2 : (C_rem / c₁) / (b s) ^ 2 ≤ (C_rem / c₁ ^ 2) / b s := by
          by_cases h0 : C_rem = 0
          · subst h0; simp
          · have hcr_pos : 0 < C_rem := lt_of_le_of_ne hC_rem (Ne.symm h0)
            rw [div_div, div_div]
            refine div_le_div_of_nonneg_left hcr_pos.le (by positivity) ?_
            have hm := mul_le_mul_of_nonneg_left hbs_ge_c1 (by positivity : 0 ≤ c₁ * b s)
            linarith [show c₁ * b s * c₁ = c₁ ^ 2 * b s by ring,
              show c₁ * b s * b s = c₁ * (b s) ^ 2 by ring]
        calc |(κ * c₁ * Real.log 2) / b s + δ_s|
            ≤ (κ * c₁ * Real.log 2) / b s + (C_rem / c₁ ^ 2) / b s := by
              have := hδ_bd.trans h2
              linarith
          _ = (κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2) / b s := by ring
      have hdiv_us : |Real.log 2 - Δu| / u_s ≤
          ((κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2) / b s) / u_s :=
        div_le_div_of_nonneg_right hdiff_abs hus_pos.le
      calc κ * (|Real.log 2 - Δu| / u_s)
          ≤ κ * (((κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2) / b s) / u_s) :=
            mul_le_mul_of_nonneg_left hdiv_us hκ_nn
        _ = (κ * c₁ * (κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2)) / (b s) ^ 2 := by
            dsimp only [u_s]
            field_simp [hc₁.ne', hbs_pos.ne']
    have ht3 : |κ * (Δu / u_s - Real.log (1 + Δu / u_s))| ≤
        ((κ / 2) * B_max ^ 2) / (b s) ^ 2 := by
      have hz_nn : 0 ≤ Δu / u_s := div_nonneg hΔu_nn hus_pos.le
      have hsub := sub_log_one_add_le_half_sq hz_nn
      rw [abs_mul, abs_of_nonneg hκ_nn, abs_of_nonneg hsub.1]
      have hz_hi : Δu / u_s ≤ B_max / b s := by
        dsimp only [u_s]
        have h1 : Δu / (b s / c₁) = (c₁ * Δu) / b s := by
          field_simp [hc₁.ne', hbs_pos.ne']
        rw [h1]
        refine div_le_div_of_nonneg_right ?_ hbs_pos.le
        have hm := (le_div_iff₀ hc₁).mp hΔu_hi
        linarith
      have hsq_hi : (Δu / u_s) ^ 2 / 2 ≤ (B_max ^ 2 / 2) / (b s) ^ 2 := by
        have hp := pow_le_pow_left₀ hz_nn hz_hi 2
        rw [div_pow B_max (b s)] at hp
        calc (Δu / u_s) ^ 2 / 2 ≤ (B_max ^ 2 / (b s) ^ 2) / 2 :=
              div_le_div_of_nonneg_right hp zero_le_two
          _ = (B_max ^ 2 / 2) / (b s) ^ 2 := by ring
      calc κ * (Δu / u_s - Real.log (1 + Δu / u_s))
          ≤ κ * ((B_max ^ 2 / 2) / (b s) ^ 2) :=
            mul_le_mul_of_nonneg_left (hsub.2.trans hsq_hi) hκ_nn
        _ = ((κ / 2) * B_max ^ 2) / (b s) ^ 2 := by ring
    rw [hI_clean]
    have htri1 := abs_add_le (δ_s + κ * ((Real.log 2 - Δu) / u_s))
      (κ * (Δu / u_s - Real.log (1 + Δu / u_s)))
    have htri2 := abs_add_le δ_s (κ * ((Real.log 2 - Δu) / u_s))
    calc |δ_s + κ * ((Real.log 2 - Δu) / u_s) +
            κ * (Δu / u_s - Real.log (1 + Δu / u_s))|
        ≤ (C_rem / c₁) / (b s) ^ 2 +
            (κ * c₁ * (κ * c₁ * Real.log 2 + C_rem / c₁ ^ 2)) / (b s) ^ 2 +
            ((κ / 2) * B_max ^ 2) / (b s) ^ 2 := by linarith [hδ_bd, ht2, ht3]
      _ = C_step / (b s) ^ 2 := by dsimp only [C_step]; ring
  -- 3. Telescoping inverse-square tail bound |I n - I s| <= C_tail / b s for s <= n
  set M_ratio : ℝ := (1 + B_max / b 0) / η
  have hMratio_pos : 0 < M_ratio := by dsimp only [M_ratio]; positivity
  set C_tail : ℝ := C_step * M_ratio
  have hCtail_nn : 0 ≤ C_tail := mul_nonneg hCstep_nn hMratio_pos.le
  have hinv_tele : ∀ k : ℕ, 1 / (b k) ^ 2 ≤ M_ratio * (1 / b k - 1 / b (k + 1)) := by
    intro k
    have hbk_ge0 : b 0 ≤ b k := by
      have := hlin k
      have hk_nn : 0 ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη_pos.le
      linarith
    have hbk_pos : 0 < b k := lt_of_lt_of_le hb0_pos hbk_ge0
    have hbk1_pos : 0 < b (k + 1) := by linarith [(hstep_bounds k).1]
    have hbk1_hi : b (k + 1) ≤ (1 + B_max / b 0) * b k := by
      have h1 : B_max ≤ (B_max / b 0) * b k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb0_pos]
        exact mul_le_mul_of_nonneg_left hbk_ge0 hBmax_pos.le
      have h2 := (hstep_bounds k).2
      linarith
    have hdiff_inv : 1 / b k - 1 / b (k + 1) = (b (k + 1) - b k) / (b k * b (k + 1)) := by
      field_simp [hbk_pos.ne', hbk1_pos.ne']
    rw [hdiff_inv]
    have hlo_frac : η / ((1 + B_max / b 0) * (b k) ^ 2) ≤
        (b (k + 1) - b k) / (b k * b (k + 1)) := by
      have h1 : η / ((1 + B_max / b 0) * (b k) ^ 2) ≤
          (b (k + 1) - b k) / ((1 + B_max / b 0) * (b k) ^ 2) :=
        div_le_div_of_nonneg_right (hstep_bounds k).1 (by positivity)
      have h2 : (b (k + 1) - b k) / ((1 + B_max / b 0) * (b k) ^ 2) ≤
          (b (k + 1) - b k) / (b k * b (k + 1)) := by
        refine div_le_div_of_nonneg_left (by linarith [(hstep_bounds k).1])
          (mul_pos hbk_pos hbk1_pos) ?_
        have hm := mul_le_mul_of_nonneg_left hbk1_hi hbk_pos.le
        linarith [show b k * ((1 + B_max / b 0) * b k) =
          (1 + B_max / b 0) * (b k) ^ 2 by ring]
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left hlo_frac hMratio_pos.le
    have hcancel : M_ratio * (η / ((1 + B_max / b 0) * (b k) ^ 2)) = 1 / (b k) ^ 2 := by
      dsimp only [M_ratio]
      have h1_ne : 1 + B_max / b 0 ≠ 0 := by positivity
      have hbk_ne : (b k) ^ 2 ≠ 0 := by positivity
      field_simp [hη_pos.ne', h1_ne, hbk_ne]
    linarith
  have htail_le : ∀ (s d : ℕ), |I (s + d) - I s| ≤ C_tail * (1 / b s - 1 / b (s + d)) := by
    intro s d
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep_d := hI_step (s + d)
        have htele_d := hinv_tele (s + d)
        have htri : |I (s + (d + 1)) - I s| ≤
            |I (s + d) - I s| + |I (s + d + 1) - I (s + d)| := by
          have heq : I (s + (d + 1)) - I s =
              (I (s + d) - I s) + (I (s + d + 1) - I (s + d)) := by
            have hidx : s + (d + 1) = s + d + 1 := by omega
            rw [hidx]
            ring
          rw [heq]
          exact abs_add_le _ _
        have hmul_d : C_step / (b (s + d)) ^ 2 ≤
            C_tail * (1 / b (s + d) - 1 / b (s + d + 1)) := by
          calc C_step / (b (s + d)) ^ 2 = C_step * (1 / (b (s + d)) ^ 2) := by ring
            _ ≤ C_step * (M_ratio * (1 / b (s + d) - 1 / b (s + d + 1))) :=
                mul_le_mul_of_nonneg_left htele_d hCstep_nn
            _ = C_tail * (1 / b (s + d) - 1 / b (s + d + 1)) := by
                dsimp only [C_tail]; ring
        have hidx : s + (d + 1) = s + d + 1 := by omega
        calc |I (s + (d + 1)) - I s|
            ≤ C_tail * (1 / b s - 1 / b (s + d)) +
                C_tail * (1 / b (s + d) - 1 / b (s + d + 1)) := by
              linarith [htri, ih, hstep_d, hmul_d]
          _ = C_tail * (1 / b s - 1 / b (s + (d + 1))) := by rw [hidx]; ring
  have hpair_bd : ∀ {s n : ℕ}, s ≤ n → |I n - I s| ≤ C_tail / b s := by
    intro s n hsn
    have hn_eq : n = s + (n - s) := (Nat.add_sub_of_le hsn).symm
    rw [hn_eq]
    have hbn_pos : 0 < b (s + (n - s)) := by
      have := hlin (s + (n - s))
      have hnn : 0 ≤ ((s + (n - s) : ℕ) : ℝ) * η := by positivity
      linarith
    have h1 : C_tail * (1 / b s - 1 / b (s + (n - s))) ≤ C_tail * (1 / b s) :=
      mul_le_mul_of_nonneg_left (by linarith [div_pos zero_lt_one hbn_pos]) hCtail_nn
    calc |I (s + (n - s)) - I s|
        ≤ C_tail * (1 / b s - 1 / b (s + (n - s))) := htail_le s (n - s)
      _ ≤ C_tail * (1 / b s) := h1
      _ = C_tail / b s := by ring
  have hb_top : Tendsto b atTop atTop := by
    have hlin_top : Tendsto (fun s : ℕ ↦ b 0 + (s : ℝ) * η) atTop atTop :=
      tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hη_pos tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono hlin hlin_top
  have htail_zero : Tendsto (fun s : ℕ ↦ C_tail / b s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hb_top
  have hcauchy : CauchySeq I := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (htail_zero.eventually (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hm_lt : C_tail / b N₀ < ε / 2 := hN₀ N₀ le_rfl
    have h1 := hpair_bd hm
    have h2 := hpair_bd hn
    have htri : |I m - I n| ≤ |I m - I N₀| + |I n - I N₀| := by
      have heq : I m - I n = (I m - I N₀) - (I n - I N₀) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  obtain ⟨I_inf, hI_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨hcauchy, I_inf, C_tail, hCtail_nn, hI_lim, fun s ↦ ?_⟩
  have hlim_abs : Tendsto (fun n : ℕ ↦ |I n - I s|) atTop (𝓝 |I_inf - I s|) :=
    (hI_lim.sub tendsto_const_nhds).abs
  have hev : ∀ᶠ n : ℕ in atTop, |I n - I s| ≤ C_tail / b s := by
    filter_upwards [eventually_ge_atTop s] with n hsn
    exact hpair_bd hsn
  have hle := le_of_tendsto hlim_abs hev
  rwa [abs_sub_comm] at hle

private lemma tendsto_log_div_self_atTop_zero :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ by
      filter_upwards [eventually_ge_atTop (max 0 B ^ 2)] with u hu
      calc B ≤ max 0 B := le_max_right 0 B
        _ = Real.sqrt (max 0 B ^ 2) := (Real.sqrt_sq (le_max_left 0 B)).symm
        _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
  have hmaj_zero : Tendsto (fun u : ℝ ↦ 2 / Real.sqrt u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (Real.log_nonneg hu) (lt_of_lt_of_le zero_lt_one hu).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog_su : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
      have h := Real.log_le_sub_one_of_pos hsu_pos
      linarith
    have hlog_u : Real.log u ≤ 2 * Real.sqrt u := by
      have hsq : u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      conv_lhs => rw [hsq, Real.log_pow]
      push_cast
      linarith
    calc Real.log u / u ≤ (2 * Real.sqrt u) / u :=
          div_le_div_of_nonneg_right hlog_u hu_pos.le
      _ = 2 / Real.sqrt u := by
          have hsq : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu_pos.le).symm
          conv_lhs => rhs; rw [hsq]
          field_simp [hsu_pos.ne']

/-- Reconciles the step-derived effective coupling profile with the two-loop radial model:
    whenever `u_eff(r)` tracks `twoLoopLog (twoLoopRatio4D G L) Λ_YM r` within
    `O(log(log(1/(Λ_YM r))) / log(1/(Λ_YM r)))` as `r → 0+`, the `twoLoopMatchWeight`-scaled
    difference between `c_AF / (r^8 * u_eff(r)^2)` and `twoLoopModelRadial` converges to `0`. -/
theorem twoLoopMatchWeight_stepCoupling_tendsto_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {c_AF Λ_YM C_log : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ_YM) (_hC : 0 ≤ C_log)
    {u_eff : ℝ → ℝ}
    (htrack : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |u_eff r - twoLoopLog (twoLoopRatio4D G L) Λ_YM r| ≤
        C_log * Real.log (Real.log (1 / (Λ_YM * r))) / Real.log (1 / (Λ_YM * r))) :
    Tendsto
      (fun r : ℝ ↦
        twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
          |c_AF / (r ^ 8 * (u_eff r) ^ 2) -
            twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set κ : ℝ := twoLoopRatio4D G L
  have hκ_nn : 0 ≤ κ := by
    dsimp only [κ]
    rw [twoLoopRatio4D_eq G L]
    norm_num
  have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale_nhdsGT hΛ
  have hratio_zero : Tendsto
      (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ_YM * r))) / Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_log_div_self_atTop_zero.comp hu_top
  have hmaj_zero : Tendsto
      (fun r : ℝ ↦ (12 * c_AF * (C_log + 1)) *
        (Real.log (Real.log (1 / (Λ_YM * r))) / Real.log (1 / (Λ_YM * r))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [mul_zero] using hratio_zero.const_mul (12 * c_AF * (C_log + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero ?_ ?_
  · exact Eventually.of_forall fun r ↦
      mul_nonneg (twoLoopMatchWeight_nonneg _ _ _) (abs_nonneg _)
  · have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (C_log + 1) *
          (Real.log (Real.log (1 / (Λ_YM * r))) / Real.log (1 / (Λ_YM * r))) < 1 / 2 := by
      have h0 : Tendsto
          (fun r : ℝ ↦ (C_log + 1) *
            (Real.log (Real.log (1 / (Λ_YM * r))) / Real.log (1 / (Λ_YM * r))))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa only [mul_zero] using hratio_zero.const_mul (C_log + 1)
      exact h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hu_top.eventually_gt_atTop 2, htrack, hsmall]
      with r hr hL2 htr hsm
    have hr_pos : 0 < r := hr
    set L_r : ℝ := Real.log (1 / (Λ_YM * r))
    set ℓ_r : ℝ := twoLoopLog κ Λ_YM r
    have hL_pos : 0 < L_r := by dsimp only [L_r]; linarith
    have hlogL_pos : 0 < Real.log L_r := Real.log_pos (by dsimp only [L_r]; linarith)
    have hℓ_ge_L : L_r ≤ ℓ_r := by
      dsimp only [ℓ_r]
      unfold twoLoopLog
      linarith [mul_nonneg hκ_nn hlogL_pos.le]
    have hℓ_ge2 : 2 < ℓ_r := lt_of_lt_of_le hL2 hℓ_ge_L
    have hℓ_pos : 0 < ℓ_r := by linarith
    have herr_half : |u_eff r - ℓ_r| ≤ 1 / 2 := by
      have h1 : C_log * Real.log L_r / L_r ≤ (C_log + 1) * (Real.log L_r / L_r) := by
        have hq_nn : 0 ≤ Real.log L_r / L_r := div_nonneg hlogL_pos.le hL_pos.le
        calc C_log * Real.log L_r / L_r = C_log * (Real.log L_r / L_r) := by ring
          _ ≤ (C_log + 1) * (Real.log L_r / L_r) :=
              mul_le_mul_of_nonneg_right (by linarith) hq_nn
      linarith
    have hue_lo : ℓ_r / 2 ≤ u_eff r := by
      have hlo := (abs_le.mp herr_half).1
      linarith
    have hue_hi : u_eff r ≤ 2 * ℓ_r := by
      have hhi := (abs_le.mp herr_half).2
      linarith
    have hue_pos : 0 < u_eff r := by linarith
    have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
    have hmod_eq : twoLoopModelRadial c_AF κ Λ_YM r = c_AF / (r ^ 8 * ℓ_r ^ 2) := rfl
    have hwt_eq : twoLoopMatchWeight κ Λ_YM r = r ^ 8 * ℓ_r ^ 3 := by
      unfold twoLoopMatchWeight
      change r ^ 8 * |ℓ_r| ^ 3 = _
      rw [abs_of_pos hℓ_pos]
    rw [hwt_eq, hmod_eq]
    have halg : r ^ 8 * ℓ_r ^ 3 *
        |c_AF / (r ^ 8 * (u_eff r) ^ 2) - c_AF / (r ^ 8 * ℓ_r ^ 2)| =
        c_AF * ((ℓ_r * (ℓ_r + u_eff r)) / (u_eff r) ^ 2) * |u_eff r - ℓ_r| := by
      have hsub : c_AF / (r ^ 8 * (u_eff r) ^ 2) - c_AF / (r ^ 8 * ℓ_r ^ 2) =
          (c_AF * (ℓ_r + u_eff r) * (ℓ_r - u_eff r)) / (r ^ 8 * (u_eff r) ^ 2 * ℓ_r ^ 2) := by
        field_simp [hr8_ne, hue_pos.ne', hℓ_pos.ne']
        ring
      rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos hc,
        abs_of_pos (add_pos hℓ_pos hue_pos),
        abs_of_pos (by positivity : 0 < r ^ 8 * (u_eff r) ^ 2 * ℓ_r ^ 2),
        abs_sub_comm ℓ_r (u_eff r)]
      field_simp [hr8_ne, hue_pos.ne', hℓ_pos.ne']
    rw [halg]
    have hfac12 : (ℓ_r * (ℓ_r + u_eff r)) / (u_eff r) ^ 2 ≤ 12 := by
      rw [div_le_iff₀ (sq_pos_of_pos hue_pos)]
      have hnum_le : ℓ_r * (ℓ_r + u_eff r) ≤ 3 * ℓ_r ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left (show ℓ_r + u_eff r ≤ 3 * ℓ_r by linarith) hℓ_pos.le
        linarith [show ℓ_r * (3 * ℓ_r) = 3 * ℓ_r ^ 2 by ring]
      have hden_ge : 3 * ℓ_r ^ 2 ≤ 12 * (u_eff r) ^ 2 := by
        have hp := pow_le_pow_left₀ (by positivity) hue_lo 2
        linarith [show (ℓ_r / 2) ^ 2 = ℓ_r ^ 2 / 4 by ring]
      exact hnum_le.trans hden_ge
    have htr_c : |u_eff r - ℓ_r| ≤ (C_log + 1) * (Real.log L_r / L_r) := by
      have hq_nn : 0 ≤ Real.log L_r / L_r := div_nonneg hlogL_pos.le hL_pos.le
      calc |u_eff r - ℓ_r| ≤ C_log * Real.log L_r / L_r := htr
        _ = C_log * (Real.log L_r / L_r) := by ring
        _ ≤ (C_log + 1) * (Real.log L_r / L_r) :=
            mul_le_mul_of_nonneg_right (by linarith) hq_nn
    have hm1 : c_AF * ((ℓ_r * (ℓ_r + u_eff r)) / (u_eff r) ^ 2) ≤ 12 * c_AF := by
      have := mul_le_mul_of_nonneg_left hfac12 hc.le
      linarith
    have hm2 := mul_le_mul hm1 htr_c (abs_nonneg _) (by positivity)
    linarith [show 12 * c_AF * ((C_log + 1) * (Real.log L_r / L_r)) =
      (12 * c_AF * (C_log + 1)) * (Real.log L_r / L_r) by ring]

/-- Uniqueness foil for the shared two-loop coefficient `twoLoopRatio4D G L = 51 / 121`:
    replacing `twoLoopRatio4D G L` by any distinct nonnegative coefficient `κ' ≠ twoLoopRatio4D G L`
    causes the `twoLoopMatchWeight`-scaled difference between the two-loop radial models to diverge
    to `+∞` as `r → 0+`, even if the scale `Λ_YM` is freely shifted to any `Λ' > 0`. -/
theorem twoLoopMatchWeight_wrongRatio_diverges_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {c_AF Λ_YM Λ' κ' : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ_YM) (hΛ' : 0 < Λ')
    (hκ' : 0 ≤ κ') (hne : κ' ≠ twoLoopRatio4D G L) :
    Tendsto
      (fun r : ℝ ↦
        twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
          |twoLoopModelRadial c_AF κ' Λ' r -
            twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r|)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set κ : ℝ := twoLoopRatio4D G L
  have hκ_nn : 0 ≤ κ := by
    dsimp only [κ]
    rw [twoLoopRatio4D_eq G L]
    norm_num
  set Δκ : ℝ := |κ' - κ|
  have hΔκ_pos : 0 < Δκ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set a : ℝ := Real.log (Λ' / Λ_YM)
  have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale_nhdsGT hΛ
  have hlog_u_top : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ_YM * r))))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hu_top
  have hlow_top : Tendsto
      (fun r : ℝ ↦ ((3 / 8 : ℝ) * c_AF * Δκ) * Real.log (Real.log (1 / (Λ_YM * r))))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Tendsto.const_mul_atTop (by positivity) hlog_u_top
  -- Ratio (u - a + κ' log(u - a)) / (u + κ log u) -> 1 as u -> +infinity
  have hq_one : Tendsto
      (fun u : ℝ ↦ ((u - a) + κ' * Real.log (u - a)) / (u + κ * Real.log u))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 - a / u) + κ' * (Real.log (u - a) / u)) atTop (𝓝 1) := by
      have ha0 : Tendsto (fun u : ℝ ↦ 1 - a / u) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      have hsub_top : Tendsto (fun u : ℝ ↦ u - a) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B ↦ by
          filter_upwards [eventually_ge_atTop (B + a)] with u hu
          linarith
      have hlog_sub0 : Tendsto (fun u : ℝ ↦ Real.log (u - a) / u) atTop (𝓝 0) := by
        have hprod : Tendsto
            (fun u : ℝ ↦ (Real.log (u - a) / (u - a)) * ((u - a) / u))
            atTop (𝓝 (0 * 1)) := by
          have hr1 : Tendsto (fun u : ℝ ↦ (u - a) / u) atTop (𝓝 1) := by
            refine (show Tendsto (fun u : ℝ ↦ 1 - a / u) atTop (𝓝 1) by
              simpa only [sub_zero] using ha0).congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
            rw [sub_div, div_self hu.ne']
          exact (tendsto_log_div_self_atTop_zero.comp hsub_top).mul hr1
        rw [zero_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 a + 1)] with u hu
        have hua : u - a ≠ 0 := by linarith [le_max_right 0 a]
        field_simp [hua]
      have hsum := ha0.add (hlog_sub0.const_mul κ')
      simpa only [sub_zero, mul_zero, add_zero] using hsum
    have h2 : Tendsto (fun u : ℝ ↦ 1 + κ * (Real.log u / u)) atTop (𝓝 1) := by
      have hsum := tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_log_div_self_atTop_zero.const_mul κ)
      simpa only [mul_zero, add_zero] using hsum
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (a + 1))] with u hu
    have hu1 : 1 < u := lt_of_le_of_lt (le_max_left 1 (a + 1)) hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu1
    have hlog_pos : 0 < Real.log u := Real.log_pos hu1
    have hden : u + κ * Real.log u ≠ 0 := by
      have hpos : 0 < u + κ * Real.log u :=
        add_pos_of_pos_of_nonneg hu_pos (mul_nonneg hκ_nn hlog_pos.le)
      exact hpos.ne'
    have h1d : 1 + κ * (Real.log u / u) ≠ 0 := by
      have : 0 < 1 + κ * (Real.log u / u) :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ_nn (div_nonneg hlog_pos.le hu_pos.le))
      exact this.ne'
    change ((1 - a / u) + κ' * (Real.log (u - a) / u)) / (1 + κ * (Real.log u / u)) =
      ((u - a) + κ' * Real.log (u - a)) / (u + κ * Real.log u)
    field_simp [hu_pos.ne', hden, h1d]
  -- Log-ratio κ' * log((u - a) / u) -> 0 as u -> +infinity
  have hlog_shift0 : Tendsto (fun u : ℝ ↦ κ' * Real.log ((u - a) / u)) atTop (𝓝 0) := by
    have hr1 : Tendsto (fun u : ℝ ↦ (u - a) / u) atTop (𝓝 1) := by
      have ha0 : Tendsto (fun u : ℝ ↦ 1 - a / u) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at ha0
      refine ha0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [sub_div, div_self hu.ne']
    have hl : Tendsto (fun u : ℝ ↦ κ' * Real.log ((u - a) / u)) atTop
        (𝓝 (κ' * Real.log 1)) :=
      (((Real.continuousAt_log one_ne_zero).tendsto.comp hr1).const_mul κ')
    simpa only [Real.log_one, mul_zero] using hl
  refine tendsto_atTop_mono' _ ?_ hlow_top
  filter_upwards [self_mem_nhdsWithin,
    hu_top.eventually_gt_atTop (max 2 (|a| + 2)),
    hlog_u_top.eventually_gt_atTop ((4 * (|a| + 1)) / Δκ),
    (hq_one.comp hu_top).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (hlog_shift0.comp hu_top).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)]
    with r hr hu_gt hlogu_gt hq_lt2 hsh_ball
  have hr_pos : 0 < r := hr
  set u : ℝ := Real.log (1 / (Λ_YM * r))
  have hu_ge2 : 2 < u := lt_of_le_of_lt (le_max_left 2 (|a| + 2)) hu_gt
  have hua_gt1 : 1 < u - a := by
    have habs : a ≤ |a| := le_abs_self a
    have hgt : |a| + 2 < u := lt_of_le_of_lt (le_max_right 2 (|a| + 2)) hu_gt
    linarith
  have hu_pos : 0 < u := by linarith
  have hua_pos : 0 < u - a := by linarith
  have hL'_eq : Real.log (1 / (Λ' * r)) = u - a := by
    dsimp only [u, a]
    have h1 : 0 < Λ_YM * r := mul_pos hΛ hr_pos
    have h2 : 0 < Λ' * r := mul_pos hΛ' hr_pos
    rw [one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_div hΛ'.ne' hΛ.ne',
      Real.log_mul hΛ.ne' hr_pos.ne',
      Real.log_mul hΛ'.ne' hr_pos.ne']
    ring
  set ℓ : ℝ := twoLoopLog κ Λ_YM r
  set ℓ' : ℝ := twoLoopLog κ' Λ' r
  have hℓ_eq : ℓ = u + κ * Real.log u := rfl
  have hℓ'_eq : ℓ' = (u - a) + κ' * Real.log (u - a) := by
    dsimp only [ℓ']
    unfold twoLoopLog
    rw [hL'_eq]
  have hℓ_pos : 0 < ℓ := by
    rw [hℓ_eq]
    linarith [mul_nonneg hκ_nn (Real.log_pos (by linarith : 1 < u)).le]
  have hℓ'_pos : 0 < ℓ' := by
    rw [hℓ'_eq]
    linarith [mul_nonneg hκ' (Real.log_pos hua_gt1).le]
  have hℓ'_le_2ℓ : ℓ' ≤ 2 * ℓ := by
    have hlt : ℓ' / ℓ < 2 := by
      dsimp only [Function.comp_apply] at hq_lt2
      rw [← hℓ_eq, ← hℓ'_eq] at hq_lt2
      exact hq_lt2
    linarith [(div_lt_iff₀ hℓ_pos).mp hlt]
  have hratio_half : 1 / 2 ≤ ℓ / ℓ' := by
    rw [div_le_div_iff₀ two_pos hℓ'_pos]
    linarith
  have hsh_lt1 : |κ' * Real.log ((u - a) / u)| < 1 := by
    simpa only [Function.comp_apply, Metric.mem_ball, Real.dist_eq, sub_zero] using hsh_ball
  have hdiff_id : ℓ' - ℓ = (κ' - κ) * Real.log u - a + κ' * Real.log ((u - a) / u) := by
    rw [hℓ'_eq, hℓ_eq]
    have hlog_div : Real.log (u - a) = Real.log u + Real.log ((u - a) / u) := by
      rw [Real.log_div hua_pos.ne' hu_pos.ne']
      ring
    rw [hlog_div]
    ring
  have hdiff_ge : (Δκ / 2) * Real.log u ≤ |ℓ' - ℓ| := by
    rw [hdiff_id]
    have h1 : |(κ' - κ) * Real.log u| = Δκ * Real.log u := by
      rw [abs_mul, abs_of_pos (Real.log_pos (by linarith : 1 < u))]
    have h2 : |-a + κ' * Real.log ((u - a) / u)| ≤ |a| + 1 := by
      have htri := abs_add_le (-a) (κ' * Real.log ((u - a) / u))
      rw [abs_neg] at htri
      linarith
    have htri2 : |(κ' - κ) * Real.log u| ≤
        |(κ' - κ) * Real.log u + (-a + κ' * Real.log ((u - a) / u))| +
          |-a + κ' * Real.log ((u - a) / u)| := by
      have heq : (κ' - κ) * Real.log u =
          ((κ' - κ) * Real.log u + (-a + κ' * Real.log ((u - a) / u))) -
            (-a + κ' * Real.log ((u - a) / u)) := by ring
      conv_lhs => rw [heq]
      exact abs_sub _ _
    have hhalf_gt : |a| + 1 < (Δκ / 2) * Real.log u := by
      change (4 * (|a| + 1)) / Δκ < Real.log u at hlogu_gt
      have hm := (div_lt_iff₀ hΔκ_pos).mp hlogu_gt
      linarith [abs_nonneg a, show Δκ * Real.log u = Real.log u * Δκ from mul_comm _ _, hm]
    have hrew : (κ' - κ) * Real.log u - a + κ' * Real.log ((u - a) / u) =
        (κ' - κ) * Real.log u + (-a + κ' * Real.log ((u - a) / u)) := by ring
    rw [hrew]
    linarith
  have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
  have hwt_eq : twoLoopMatchWeight κ Λ_YM r = r ^ 8 * ℓ ^ 3 := by
    unfold twoLoopMatchWeight
    change r ^ 8 * |ℓ| ^ 3 = _
    rw [abs_of_pos hℓ_pos]
  have hmod1 : twoLoopModelRadial c_AF κ' Λ' r = c_AF / (r ^ 8 * ℓ' ^ 2) := rfl
  have hmod2 : twoLoopModelRadial c_AF κ Λ_YM r = c_AF / (r ^ 8 * ℓ ^ 2) := rfl
  rw [hwt_eq, hmod1, hmod2]
  have halg : r ^ 8 * ℓ ^ 3 * |c_AF / (r ^ 8 * ℓ' ^ 2) - c_AF / (r ^ 8 * ℓ ^ 2)| =
      c_AF * (ℓ / ℓ') * (ℓ / ℓ' + 1) * |ℓ' - ℓ| := by
    have hsub : c_AF / (r ^ 8 * ℓ' ^ 2) - c_AF / (r ^ 8 * ℓ ^ 2) =
        (c_AF * (ℓ + ℓ') * (ℓ - ℓ')) / (r ^ 8 * ℓ' ^ 2 * ℓ ^ 2) := by
      field_simp [hr8_ne, hℓ'_pos.ne', hℓ_pos.ne']
      ring
    rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos hc,
      abs_of_pos (add_pos hℓ_pos hℓ'_pos),
      abs_of_pos (by positivity : 0 < r ^ 8 * ℓ' ^ 2 * ℓ ^ 2),
      abs_sub_comm ℓ ℓ']
    field_simp [hr8_ne, hℓ'_pos.ne', hℓ_pos.ne']
  rw [halg]
  have hfac : (3 / 4 : ℝ) * c_AF ≤ c_AF * (ℓ / ℓ') * (ℓ / ℓ' + 1) := by
    have h32 : (3 / 2 : ℝ) ≤ ℓ / ℓ' + 1 := by linarith
    have hp : (1 / 2 : ℝ) * (3 / 2) ≤ (ℓ / ℓ') * (ℓ / ℓ' + 1) :=
      mul_le_mul hratio_half h32 (by norm_num) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hp hc.le
    linarith
  have hm := mul_le_mul hfac hdiff_ge
    (mul_nonneg (half_pos hΔκ_pos).le (Real.log_pos (by linarith : 1 < u)).le)
    (mul_nonneg (mul_nonneg hc.le (div_nonneg hℓ_pos.le hℓ'_pos.le)) (by linarith))
  dsimp only [u] at hm
  linarith [show ((3 / 4 : ℝ) * c_AF) * ((Δκ / 2) * Real.log (Real.log (1 / (Λ_YM * r)))) =
    ((3 / 8 : ℝ) * c_AF * Δκ) * Real.log (Real.log (1 / (Λ_YM * r))) by ring]

end

end Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D

