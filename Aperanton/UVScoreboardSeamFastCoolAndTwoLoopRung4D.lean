/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
import Aperanton.UVTwistedStapledTwoLoopIncrement4D
import Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
import Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
import Aperanton.CentreFluxEater4D

/-!
# Scoreboard Amplitude Seam Closure, Fast-Cool Dichotomy, and Two-Loop Rung Coefficient Unification

WHAT IT BINDS. The four-dimensional Wilson lattice expectation on dyadic two-loop four-tori, the
24-face hypercube cell field with canonical hypercube rescaling, the spanning-cut-set small-field
good event, the two-loop radial model and cubic-logarithm matching weight, the odd-seam twisted
and untwisted covariant-stapled block-step polymer remainders, and all four finish-line Yang-Mills
target structures across simply-connected covers and central quotients.

WHAT THE MODULE PROVES (with zero new hypothesis definitions).

* SSFT0 (`hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid`,
  `hcoarse_af_of_spanningCutSet_logSubgrid`,
  `uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements`,
  `layer3BIdentityCoverClusterFree_of_freeBaseTowerClass`,
  `clayComplete4D_of_uvSandwich_and_named_statements`,
  `centralCover_clayComplete4D_of_named_statements`): closes the existential-amplitude seam of
  Root 935 by naming the cube two-loop amplitude in the conclusion of two-loop lattice matching,
  derives the one-loop coarse asymptotic-freedom clause of Root 626 directly from the conditioned
  log-subgrid two-loop statement, upgrades Root 941's short-distance weld to assemble all three
  short-distance Layer-2A bundles simultaneously, bridges Root 937's thirteen-clause free-base
  tower statement into Root 942's forty-six-clause identity-cover statement, and welds the named
  statements into all four simply-connected finish-line targets as well as Root 938's central-cover
  finish line.
* SSFT1 (`totalPlaqDeficit4D`, `flatDeficitHaarMass4D`,
  `ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch`): establishes non-perturbative Laplace
  concentration of Wilson's expectation around the zero-deficit flat-connection locus via the
  strictly positive product-Haar mass of open deficit balls, pinching every 24-face cell observable
  toward 1 and enclosing the low-deficit locus inside the spanning-cut-set good event with zero
  rough sites.
* SSFT2 (`fastCoolSchedule`, `fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6`,
  `condSiteCorrSitesMid4D_torusPeriod_wrap_and_constK_collision`): constructs an explicit divergent
  coupling schedule along which the conditioned finite-mode midpoint rotation statement holds at
  every arity, separation, and radius with zero premises, while both the conditioned planar-square
  cumulant floor statement and the conditioned log-subgrid two-loop matching statement (together
  with both UV-window Layer-2A bundles) are refuted on Wilson's expectation; pairs this over-cooled
  schedule dichotomy with the periodic torus-wrap identity of conditioned midpoint correlators and
  the constant-torus-exponent Euclidean distance collision.
* SSFT3 (`rungPartD_nonTree_haar_parity_twoLoop_cumulant`,
  `rungPartD_zero_beta_and_abelian_beds`,
  `rungPartD_caswellJones_51_div_121_unifies_S1_and_S6`): proves Rung Theorem Part (d) with zero
  open premises — combining all-orders Haar-Jacobian determinant cancellation, two-vertex contact
  and variance log-determinant expansion, and fluctuation-parity hyperbolic-cosine cumulant
  reduction with fourth-order error; establishes the zero-coupling remainder bed and commuting
  subalgebra vanishing bed; and proves that the Caswell-Jones ratio 51 / 121 unifies the dyadic
  increment of the three-field step with the two-loop radial model at the log-growing moving
  subgrid octave, converging to 0 under the cubic-logarithm weight at 51 / 121 and diverging to
  infinity for every other step ratio.

THE DOMAIN OF THE THEOREMS. SSFT1 and periodic-wrap identities hold on every compact
second-countable Hausdorff topological group with Borel Haar measure, continuous plaquette
function, and four-torus. SSFT0, SSFT2 schedule dichotomy, and SSFT3 Caswell-Jones matching hold on
compact connected simple Lie groups and faithful matrix gauge carriers (simply connected or central
covers where the finish-line target structures require them).
GRADE AT ENTRY (2026-12-08, the desk; root 960; the text read has the digest
3349899537 204904).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the cubes of the two-loop torus tower along
a coupling schedule, the cell field plaqCubeCellField with its canonical rescaling, the
spanning-cut-set good event, the conditioned correlators at the grid midpoints, the two-loop
radial model with the weight twoLoopMatchWeight and the amplitude cAFCube, the four named
statements of the short-distance bundle (hmgf and the statements of roots 933, 934, 935: S3
to S6), root 937's FreeBaseTowerClassLayer3BAtLatticeLimitHyp (S7), root 942's
UVColdTiltTwoLoopSandwichAboveHyp (S1), the three Layer-2A bundles, the four finish-line
structures; the total plaquette deficit of a configuration on a 4D torus; the remainders
polymerRem and twPolymerRem of the stapled block step; the Caswell-Jones increment and the
two-loop logarithm.

WHAT IT PROVES.
(1) hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid,
    hcoarse_af_of_spanningCutSet_logSubgrid,
    uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements,
    layer3BIdentityCoverClusterFree_of_freeBaseTowerClass: PASSAGES BETWEEN THE NAMED
    STATEMENTS. FROM S6 along a schedule that tends to infinity: the two-point matching with
    the two-loop model at the amplitude cAFCube (the statement of root 954 (1), under a second
    name), and the one-loop coarse clause of root 626's bundle (r^8 log(1/r)^2 times the
    distance of the iterated coarse two-point function from twoPointRadialAF at cAFCube is
    below every eps for small r). FROM hmgf, S4, S5, S6 along ONE schedule that tends to
    infinity, for a carrier whose plaquette function is the group's and whose c_R is the
    Killing ratio: the three Layer-2A bundles along that schedule. FROM S7 at every two-loop
    schedule whose dyadic boxes are cold: root 942's Layer3BIdentityCoverClusterFree
    statement (46 clauses).
(2) clayComplete4D_of_uvSandwich_and_named_statements,
    centralCover_clayComplete4D_of_named_statements: TWO WELDS TO THE FINISH-LINE STRUCTURES
    WHOSE LISTS ASK S3 TO S7 OF EVERY SCHEDULE THAT TENDS TO INFINITY. The first: the four
    structures (GroundedYangMills4D, ClayCompleteYangMills4D, ClayCompleteFaithfulYangMills4D,
    ClayCompleteCorrelatorYangMills4D) for a simply connected group FROM S1, the entrance
    (beta_uv <= the last cold schedule at one index m_anchor), and hmgf, S4, S5, S6, S7 asked
    at every K that tends to infinity and EVERY schedule beta_sc that tends to infinity. The
    second: the first three structures for a central quotient FROM the same statements on the
    cover, the collar statement and the central-cover Layer-3B statement. Their proofs read
    the statements along two families only (the faithful two-loop schedules whose dyadic
    boxes are cold, and the last cold schedule). BY (3) THE LISTS AS WRITTEN HAVE NO INSTANCE:
    S4 and S6 fail along the fast-cool schedule, which tends to infinity (checked in the
    kernel against this text for every compact connected simple group with a faithful
    carrier: unify/agy/land/bed_r960). The scoreboard of record stays root 941, which asks
    the statements along the last cold schedule; the weld of the four structures with each
    statement asked along the two families that the proof reads is the next root on this
    line.
(3) totalPlaqDeficit4D, flatDeficitHaarMass4D,
    ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch, fastCoolSchedule,
    fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6,
    condSiteCorrSitesMid4D_torusPeriod_wrap_and_constK_collision: A BED FOR S4, S5, S6: THE
    OVER-COOLED SCHEDULE. For a continuous s with maximum s(1) > 0 and beta >= 0: the open
    set where the total plaquette deficit is below eta / 2 has positive Haar mass v, Wilson's
    weight of the set where the total deficit is at least eta is at most
    v^(-1) exp(-beta eta / 2), and where the total deficit is below eta every cell field is
    within eta / s(1) of 1 and (for eta <= eps_0) the configuration is in the spanning-cut-set
    event. The fast-cool schedule (beta_m so large that this tail beats every power of the
    rescaling at step m) tends to infinity; along it S5 holds at every arity, separation and
    radius with no hypothesis, and S4, S6 and the two short-distance bundles of root 883 are
    false. The conditioned midpoint correlators are unchanged when a coordinate moves by a
    multiple of the side, and at the constant torus exponent K = 0 a pair at a quarter of the
    side and the pair wrapped to three quarters are the same lattice pair (their inverse
    eighth powers differ by 3^8 = 6561).
(4) rungPartD_nonTree_haar_parity_twoLoop_cumulant, rungPartD_zero_beta_and_abelian_beds,
    rungPartD_caswellJones_51_div_121_unifies_S1_and_S6: PART (d), ON A GAUSSIAN MODEL AND ON
    THE TWO-LOOP LOGARITHM. For Hermitian H0 (coercive at c_lo), V1, V2 (small against c_lo,
    V1 with zero tadpole) and an odd and an even bounded function on a symmetric set: the
    integral of the odd function against the Gaussian weight is 0, exp(odd + even) may be
    replaced by cosh(odd) exp(even), and the logarithm of the determinant ratio plus the
    logarithm of the ratio of the two integrals is, up to card(I)(...) + 12 (d_odd^4 +
    d_even^2), the sum -(1/2) tr(H0^(-1) V2) + (1/4) tr((H0^(-1) V1)^2) + the mean of
    odd^2 / 2 + even. At a = beta = b = 0 the two remainders of the block step vanish; on a
    commuting subalgebra the commutator term, the spin term and the one-loop shift vanish.
    (12 - 2/3) / (2 (4 - 1/3)^2) = 51/121 = twoLoopRatio4D; the Caswell-Jones increment at
    c1 u divided by c1 is log 2 + (51/121) log 2 / u and is within (51/242)(log 2)^2 / u^2 of
    the dyadic difference of the two-loop logarithm; FROM a schedule whose distance from the
    two-loop law at the step ratio kappa_step tends to 0: the effective coupling at the
    moving subgrid matches the two-loop radial model in the two-loop weight when
    kappa_step = 51/121, and the weighted difference tends to plus infinity for every other
    kappa_step.

HOW IT MEETS THE OTHER ROOTS. (1) repeats root 954's closing of the amplitude seam and adds
the coarse clause and the passage from S7 to root 942's statement. (3) is the first bed on
which a named statement of the finish line is decided on Wilson's weight itself: it shows
that S4 and S6 are statements about the RATE of the schedule (they hold at most for
schedules that follow the two-loop law; an over-cooled schedule gives the flat field), and
that S5 alone cannot tell the two apart. Root 941 asks S3 to S7 along the last cold schedule
and is not touched by it. (2) is to be read with (3): the welds are stated with a quantifier
over all schedules that (3) refutes, so a module does not count against them; the count of
the open statements is read from root 941 until the restated weld is in the library. (4)
serves part (d) of the rung theorem with a model statement on a Gaussian weight and the
identity of the two-loop number in S1's increment and S6's model (root 954 (3) has the
latter for the step invariant).

ITS STRENGTH. (3), the second statement of (4) and the first two statements of the third of
(4) have no hypothesis beyond the ones they name; (3) binds Wilson's weight. The passages of
(1) take the named statements as hypotheses. The welds of (2) take S1 and the entrance, and
lists that no group meets. The first statement of (4) is about a Gaussian weight on a finite
dimensional space and binds no lattice weight; the last statement of (4) takes the two-loop
law of the schedule as a hypothesis.

THE DOMAIN OF ITS THEOREMS. (1): every compact connected simple Lie group with a faithful
carrier (plaquette function the group's, c_R the Killing ratio where stated), every schedule
that tends to infinity; simply connected groups for the passage from S7. (2): simply
connected groups with a faithful defining carrier; central quotients with their covers. (3):
every compact second countable Hausdorff group with a continuous s, every 4D torus; every
compact connected simple Lie group with a faithful carrier whose plaquette function is the
group's for the fast-cool schedule. (4): finite index sets and real symmetric matrices; every
compact group for the beds; every compact connected simple Lie group for the last statement.

THE CONTROL WORKS: the false claim (for SU(2) with its defining carrier, S4 holds along the
fast-cool schedule; the module proves its negation) is rejected with a type mismatch at the
claim, LEAN_RC=1. Every one of the fifteen names of the module's header is a declaration of
the module; its probe has thirteen axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D

noncomputable section

local instance ssftTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

local instance ssftLinkHaar_isOpenPosMeasure
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (linkHaar4D G N).IsOpenPosMeasure :=
  isOpenPosMeasure_linkHaar4D G (N := N)

private lemma faithful_wilsonPlaq_abs_and_one_pos_ssft
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1) ∧ 0 < F.wilsonPlaq 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have hone : F.wilsonPlaq 1 = (d : ℝ) := by
    have hud : (d : ℝ) - F.wilsonPlaq 1 = unitaryDefect (repToUnitaryHom F.rep 1) := rfl
    rw [map_one] at hud
    have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d) ℂ)
    change unitaryDefect (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 at h0
    rw [sub_self, frobNorm_zero] at h0
    linarith
  refine ⟨fun u ↦ ?_, by linarith⟩
  rw [hone]
  exact abs_charPlaq_le_dim G F.rep u

/-! ## Section 0 (SSFT0). Closing the cAFCube amplitude seam & full Clay scoreboard welds -/

private lemma euclidNorm4_add_le_ssft (a b : Spacetime4) :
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

private lemma ymExpect4D_indicator_excision_ssft
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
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
    funext U; by_cases hU : U ∈ A <;> simp [hU]
  have hsplit_any : ∀ (g : (Link4D N → G) → ℝ), Continuous g →
      ymExpect4D G s β N g =
        ymExpect4D G s β N (Set.indicator E g) + ymExpect4D G s β N (Set.indicator Eᶜ g) := by
    intro g hg
    have hg_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * g U) μ :=
      (hB_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [← add_div, hind_mul E g, hind_mul Eᶜ g,
      ← integral_add (hg_int.indicator hE) (hg_int.indicator hE.compl)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E <;> simp [hU]
  have hsum1 : P_E + p_bad = 1 := by
    have h1 := hsplit_any (fun _ ↦ (1 : ℝ)) continuous_const
    have hconst1 : ymExpect4D G s β N (fun _ ↦ (1 : ℝ)) = 1 := by
      unfold ymExpect4D; simp only [mul_one]; exact div_self hZ_pos.ne'
    linarith
  have hp_nn : 0 ≤ p_bad := by
    dsimp only [p_bad]; unfold ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
    rw [congrFun (hind_mul Eᶜ (fun _ ↦ (1 : ℝ))) U]
    exact Set.indicator_nonneg (fun V _ ↦ by rw [mul_one]; exact hB_nn V) U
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
          · simp [hU]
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
    have hm1 : ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad =
        ymExpect4D G s β N f := by
      calc ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad
          = ymExpect4D G s β N f * (P_E + p_bad) := by ring
        _ = ymExpect4D G s β N f := by rw [hsum1, mul_one]
    field_simp [hPE_pos.ne']
    linarith [hm1, hsplit_f]
  rw [hrew, abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
  have htri := abs_sub (ymExpect4D G s β N (Set.indicator Eᶜ f))
    (p_bad * ymExpect4D G s β N f)
  have h1 := hbd_ind Eᶜ hE.compl
  have h2 : |p_bad * ymExpect4D G s β N f| ≤ M * p_bad := by
    rw [abs_mul, abs_of_nonneg hp_nn]
    nlinarith [mul_le_mul_of_nonneg_left hbd_full hp_nn]
  have hPE_ge : 1 / 2 ≤ P_E := by linarith
  nlinarith [mul_nonneg hM hp_nn]

/-- **`SSFT0` (`hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid`).**
    Closes the documented amplitude seam of Root 935: from `Tendsto β_sc atTop atTop`,
    `F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq`, and `SpanningCutSetLogSubgridTwoLoopCoarseHyp`,
    exports all five two-loop matching conjuncts with the amplitude explicitly named as
    `cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)`. -/
theorem hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hcoarse : SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    let c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
    0 < c_AF ∧
    ∃ (Λ_YM : ℝ) (mdl₂ : ℝ → ℝ),
      0 < Λ_YM ∧
      ContinuousOn mdl₂ (Set.Ioi 0) ∧
      (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
      LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
        (twoLoopSpacing ℓ_conf M₁) β_sc
        (fun m ↦ rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
        (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ := by
  intro c_AF
  obtain ⟨ε₀, Λ_YM, hε₀, hΛ, hcond_match⟩ := hcoarse
  have hc_AF : 0 < c_AF := by
    dsimp only [c_AF]; unfold cAFCube
    have hd_pos : (0 : ℝ) < (L_sc.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L_sc.carrier.two_le_dim)
    have hcR_pos : 0 < killingRatio L_sc := killingRatio_pos L_sc
    have hdim_pos : (0 : ℝ) < (simpleLieDim L_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc))
    positivity
  have hκ_nn : 0 ≤ twoLoopRatio4D G_sc L_sc := by
    rw [twoLoopRatio4D_eq G_sc L_sc]; norm_num
  set r_cut : ℝ := Real.exp (-1) / Λ_YM
  have hrcut_pos : 0 < r_cut := div_pos (Real.exp_pos (-1)) hΛ
  let mdl₂ : ℝ → ℝ := twoLoopModelCut c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r_cut
  have hmdl_cont : ContinuousOn mdl₂ (Set.Ioi 0) :=
    continuousOn_twoLoopModelCut c_AF hκ_nn hΛ
  have hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r :=
    twoLoopModelCut_eventuallyEq c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM hrcut_pos
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hcR : 0 < killingRatio L_sc := killingRatio_pos L_sc
  have hκ_b : 0 < kappaBanachUV := by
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
    unfold canonicalCubeScale; positivity
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_exc m := fun m ↦ by
    dsimp only [ε_exc, p_tail]; have hZ := hZ_pos m; positivity
  have hp_zero : Tendsto p_tail atTop (𝓝 0) := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have harg_top : Tendsto (fun m : ℕ ↦ kappaBanachUV * (dyadicConfBase M₁ m : ℝ))
        atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ (kappaBanachUV * (M₁ : ℝ)) * (2 : ℝ) ^ m) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hκ_b hM₁R) h2_top
      refine h1.congr fun m ↦ ?_
      unfold dyadicConfBase; push_cast; ring
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(kappaBanachUV * (dyadicConfBase M₁ m : ℝ))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_top)
    simpa only [p_tail, mul_zero] using hexp0.const_mul C_lf
  have hε_zero : Tendsto ε_exc atTop (𝓝 0) := by
    let C₀ : ℝ := (killingRatio L_sc)⁻¹ * ((M₁ : ℝ) / ℓ_conf) ^ 4
    have hfac_pos : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by exact_mod_cast Nat.factorial_pos 9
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
      push_cast at h1; field_simp [hden] at h1 ⊢; linarith
    have hZ_eq : canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m =
        C₀ * ((2 : ℝ) ^ m) ^ 4 := by
      unfold canonicalCubeScale
      rw [ha_eq, inv_div, div_pow, mul_pow]
      dsimp only [C₀]; field_simp [hℓ.ne']
    have hR_eq : (dyadicConfBase M₁ m : ℝ) = (M₁ : ℝ) * (2 : ℝ) ^ m := by
      unfold dyadicConfBase; push_cast; ring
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
  have hev_exc : ∀ᶠ m : ℕ in atTop,
      let N_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
      let φ_m := rescaledCubeField L_sc.carrier Z_m (β_sc m) (cube4 N_m)
      let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
      ∀ x : SpacetimeN 2,
        |siteCorr L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m 2 x -
          condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m E_m
            φ_m x| ≤ ε_exc m := by
    filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top,
      hp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hhlf hp_le
    dsimp only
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
        (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 1 / 2 := hbad_le.trans hp_le
    have hE_meas : MeasurableSet E_m :=
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
    have hφ_cont : ∀ z : Site4D (cube4 N_m), Continuous (φ_m z) :=
      fun z ↦ continuous_const.mul
        ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
    have hmean_bd : |fieldMean L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
        (plaqCubeCellField L_sc.carrier.wilsonPlaq)| ≤ 1 := by
      unfold fieldMean
      exact (ymExpect4D_indicator_excision_ssft hs_cont (β_sc m) (cube4 N_m) hE_meas hbad_half
        (continuous_plaqCubeCellField hs_cont 0) zero_le_one
        (fun U ↦ abs_plaqCubeCellField_le L_sc.carrier.wilsonPlaq habs_s hs1_pos 0 U)).1
    have hZ_nn : 0 ≤ Z_m := (hZ_pos m).le
    have hφ_bd : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
        |φ_m z U| ≤ 2 * Z_m := fun z U ↦ by
      dsimp only [φ_m]; unfold rescaledCubeField aff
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
      nlinarith
    intro x
    set f_x : (Link4D (cube4 N_m) → G_sc) → ℝ :=
      fun U ↦ ∏ i : Fin 2, φ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x i)) U
    have hfx_cont : Continuous f_x :=
      continuous_finsetProd _ fun i _ ↦ hφ_cont (idxSite (cube4 N_m) (cellIdx a_m 2 x i))
    have hfx_bd : ∀ U, |f_x U| ≤ 4 * Z_m ^ 2 := fun U ↦ by
      dsimp only [f_x]; rw [Fin.prod_univ_two, abs_mul]
      have b0 := hφ_bd (idxSite (cube4 N_m) (cellIdx a_m 2 x 0)) U
      have b1 := hφ_bd (idxSite (cube4 N_m) (cellIdx a_m 2 x 1)) U
      have hm := mul_le_mul b0 b1 (abs_nonneg _) (by positivity)
      nlinarith
    have hexc := (ymExpect4D_indicator_excision_ssft hs_cont (β_sc m) (cube4 N_m) hE_meas
      hbad_half hfx_cont (by positivity : 0 ≤ 4 * Z_m ^ 2) hfx_bd).2
    change |ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) f_x -
      condExpectMatch4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) E_m f_x| ≤ ε_exc m
    calc |ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) f_x -
            condExpectMatch4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) E_m f_x|
        ≤ 4 * (4 * Z_m ^ 2) * ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
            (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) := hexc
      _ ≤ 4 * (4 * Z_m ^ 2) * p_tail m :=
          mul_le_mul_of_nonneg_left hbad_le (by positivity)
      _ = ε_exc m := by dsimp only [ε_exc]; ring
  refine ⟨hc_AF, Λ_YM, mdl₂, hΛ, hmdl_cont, hmdl_eq, ?_⟩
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
        rw [euclidNormSq4_eq]; simp
      rw [hsq, Real.sqrt_sq hr_pos.le]
    have hneg_norm : ∀ v : Spacetime4, euclidNorm4 (-v) = euclidNorm4 v := fun v ↦ by
      unfold euclidNorm4; rw [euclidNormSq4_eq, euclidNormSq4_eq]; simp
    have hdec : x 0 - x 1 =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(![r, 0, 0, 0] : Spacetime4) := by abel
    have ht1 := euclidNorm4_add_le_ssft
      (x 0 + -(x 1 - ![r, 0, 0, 0])) (-(![r, 0, 0, 0] : Spacetime4))
    have ht2 := euclidNorm4_add_le_ssft (x 0) (-(x 1 - ![r, 0, 0, 0]))
    rw [← hdec, hneg_norm, hax] at ht1
    rw [hneg_norm] at ht2
    linarith
  have hmdl_dx : mdl₂ (euclidNorm4 (x 0 - x 1)) =
      twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1)) := by
    dsimp only [mdl₂]; unfold twoLoopModelCut; rw [min_eq_left hdx_hi]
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

/-- **`SSFT0` (`hcoarse_af_of_spanningCutSet_logSubgrid`).**
    Derives the one-loop `hcoarse_af` clause of Root 626 (`CoverSpanningCutSetLayer2AHyp`)
    directly from `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (`S6`) along any divergent schedule.
-/
theorem hcoarse_af_of_spanningCutSet_logSubgrid
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hcoarse : SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    ∃ (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ),
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
          let φ_coarse := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
              twoPointRadialAF (cAFCube L_sc.repDim F_sc.c_R (simpleLieDim L_sc))
                (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  obtain ⟨_, Λ_YM, mdl₂, hΛ, _, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid L_sc F_sc hplaq hℓ M₁ K hβ_top hcoarse
  exact hcoarse_af_of_hmatch_uvWindow L_sc F_sc hplaq hcR ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch

/-- **`SSFT0` (`uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements`).**
    Upgrades Root 941's `SCB1` by closing the `cAFCube` amplitude seam: along any divergent
    schedule, the UV-window `hmgf` clause together with `(S4, S5, S6)` yields all three
    short-distance bundles (`CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`,
    `CoverUVWindowGoodEventTwoLoopLayer2AHyp`, and Root 626's `CoverSpanningCutSetLayer2AHyp`). -/
theorem uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hUrsHyp : SpanningCutSetCondPlanarSquareBoxHyp L F_sc hℓ M₁ K β_sc)
    (hmidHyp : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmatchHyp : SpanningCutSetLogSubgridTwoLoopCoarseHyp L F_sc ℓ_conf M₁ K β_sc) :
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
    CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top hUrsHyp
  have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top hmidHyp
  obtain ⟨_, Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid L F_sc hplaq hℓ M₁ K hβ_top hmatchHyp
  exact uvWindowSpanningCutSet_and_goodEvent_of_clauses L F_sc hplaq hcR hβ_top
    hC₀ hM_mgf huv_pos huv_le1 hε₀ hmgf hmid hΛ hcont hmdl_eq hmatch hδ4 hUrs

/-- **`SSFT0` (`layer3BIdentityCoverClusterFree_of_freeBaseTowerClass`).**
    Bridges Root 937's 13-clause `FreeBaseTowerClassLayer3BAtLatticeLimitHyp` (`S7`) directly into
    Root 942's 46-clause `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp`, eliminating all 33
    non-dynamical clauses for the lattice-typed Clay targets as well. -/
theorem layer3BIdentityCoverClusterFree_of_freeBaseTowerClass
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hfb : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G)) :
    Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch_β hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hkL : 0 < killingRatio L := killingRatio_pos L
  have hrat1 : killingCouplingRatio F_sc L = 1 := by
    unfold killingCouplingRatio; rw [hcR]; exact div_self hkL.ne'
  have hβ_eq : β_sc = twoLoopBetaSchedule G L β_cross δβ_G := by
    funext m
    have hm := hmatch_β m
    rw [hrat1, one_mul, add_zero] at hm
    exact hm.symm
  subst hβ_eq
  have hc_AF : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := by
    unfold cAFCube
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
    have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
    positivity
  have hsched :
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ_G K :=
    hfb F_faith K hK_top hKm β_cross δβ_G hβc hδ_lo hδ_zero hcold β_cross δβ_G rfl
  obtain ⟨b, z_tr, p_uv, γ_lf, M_mgf, r_UV, L_weib, c_weib,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hwired,
    h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
    hsched hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  refine layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses F_sc L F_faith
    hplaq hℓ hz_ne M₁ β_cross δβ_G (twoLoopBetaSchedule G L β_cross δβ_G) K hK_top ν₀ hC₀ S
    hlaws ho4 hreal b hZ_tr hpoly p_uv hwired γ_lf M_mgf r_UV L_weib c_weib
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
    offScalarIdentityC wilsonC logPower ampBound C_ope
    ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, ?_⟩
  intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
  obtain ⟨ε_ope, hε0, hev⟩ := h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
  refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
  have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a' b') z) =
      (if a' = .scalar0pp ∧ b' = .scalar0pp then
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
      else offScalarIdentityC a' b' z) := by
    by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
  rw [hcid]
  exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7

/-- **`SSFT0` (`clayComplete4D_of_uvSandwich_and_named_statements`).**
    Full simply-connected finish-line scoreboard weld uniting Root 941 and Root 942 with zero new
    hypothesis definitions: derives `GroundedYangMills4D`, `ClayCompleteYangMills4D`,
    `ClayCompleteFaithfulYangMills4D`, and `ClayCompleteCorrelatorYangMills4D` directly from
    `UVColdTiltTwoLoopSandwichAboveHyp` (`S1`), the UV entrance (`S2`), `hmgf` (`S3`),
    `SpanningCutSetCondPlanarSquareBoxHyp` (`S4`), `SpanningCutSetFiniteModeO4MidpointHyp` (`S5`),
    `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (`S6`), and
    `FreeBaseTowerClassLayer3BAtLatticeLimitHyp` (`S7`), removing `CoverSpanningCutSetLayer2AHyp`
    (`J0`) and the 33 non-dynamical Layer-3B clauses. -/
theorem clayComplete4D_of_uvSandwich_and_named_statements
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
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) → Tendsto β_sc atTop atTop →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K β_sc) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨_, hunb, htend_lc, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ _ _
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) atTop atTop :=
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hK_top hβ_top
    exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L F_sc rfl rfl
      hℓ M₁ K hβ_top hC₀ hMm huv huv1 hε₀ hmgf'
      (hUrsHyp (M₁ := M₁) K _ hK_top hβ_top) (hmidHyp (M₁ := M₁) K _ hK_top hβ_top)
      (hmatchHyp (M₁ := M₁) K _ hK_top hβ_top)).2.2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo _ _
    have htop_G : Tendsto (twoLoopBetaSchedule G L β_cross δβ_G) atTop atTop :=
      (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
    exact hfb3B F_faith (M₁ := M₁) K (twoLoopBetaSchedule G L β_cross δβ_G) hK_top hKm htop_G
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L F_sc rfl rfl hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hlayer2A_span hlayer3B_cf
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_named_statements L hfaith F_sc hℓ hM₀
      (fun {B} hB ↦ (unboundedCold_iff_frequent_compact_ceiling_step G L hM₀).mp hunb hB)
      (fun K hK_top _ ↦ hmgf (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top htend_lc)
      (fun K hK_top _ ↦ hUrsHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top htend_lc)
      (fun K hK_top _ ↦ hmidHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top htend_lc)
      (fun K hK_top _ ↦ hmatchHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top htend_lc)
      (fun K hK_top hKm ↦ hfb3B F_sc (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hKm
        htend_lc)
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

/-- **`SSFT0` (`centralCover_clayComplete4D_of_named_statements`).**
    Central-cover finish-line weld across all 20 compact simple families (`Spin(4k)` and all 10
    central quotients included), replacing Root 626's `CoverSpanningCutSetLayer2AHyp` (`J0`) in
    Root 938's `centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas` directly
    with `(hmgf, S4, S5, S6)` on `(G_sc, L_sc, F_sc)`. -/
theorem centralCover_clayComplete4D_of_named_statements
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq_sc : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR_sc : F_sc.c_R = killingRatio L_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc)
    (h3A : SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf ∨
      CombesThomasGoodEventCollarHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
        hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hfb3B : CentralCoverFreeTowerLayer3BAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  refine centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas
    L_sc F_sc L π_G π hπG_cont hπG_surj hπG_cent hπG_haar hπ_cont hπ_surj
    hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc ?_ h3A hfb3B
  intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ _ _
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) atTop atTop :=
    (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L_sc F_sc hM₁ hβ₁ hδ₁).1
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
    hmgf (M₁ := M₁) K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hK_top hβ_top
  exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L_sc F_sc hplaq_sc hcR_sc
    hℓ M₁ K hβ_top hC₀ hMm huv huv1 hε₀ hmgf'
    (hUrsHyp (M₁ := M₁) K _ hK_top hβ_top) (hmidHyp (M₁ := M₁) K _ hK_top hβ_top)
    (hmatchHyp (M₁ := M₁) K _ hK_top hβ_top)).2.2

/-! ## Section 1 (SSFT1). Non-perturbative flat-deficit Laplace concentration on ymExpect4D -/

/-- Total plaquette character deficit `∑_{p} (s 1 - s(U_p))` on a 4-torus `N`. -/
def totalPlaqDeficit4D {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))

/-- Normalized product-Haar mass of the open low-deficit neighbourhood
    `{U : Link4D N → G | totalPlaqDeficit4D s U < η}` around the flat identity configuration. -/
def flatDeficitHaarMass4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (η : ℝ) : ℝ :=
  ((linkHaar4D G N) {U : Link4D N → G | totalPlaqDeficit4D s U < η}).toReal

/-- **`SSFT1` (`ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch`).**
    Unconditional (`0`-`Hyp`) flat-connection Laplace concentration on `ymExpect4D`:
    1. `0 < flatDeficitHaarMass4D G s N (η / 2)` for every `0 < η`;
    2. For `0 ≤ β`, `ymExpect4D` of `{η ≤ totalPlaqDeficit4D s U}` is bounded by
       `(flatDeficitHaarMass4D G s N (η / 2))⁻¹ * exp(-(β * (η / 2)))`;
    3. On `{totalPlaqDeficit4D s U < η}`, every 24-face cell satisfies
       `0 ≤ 1 - plaqCubeCellField s x U ∧ 1 - plaqCubeCellField s x U ≤ η / s 1`;
    4. For `F : FaithfulGaugeCarrier G d` and `η ≤ ε₀`, `{totalPlaqDeficit4D F.wilsonPlaq U < η}`
       is contained in `spanningCutSetGoodEvent4D F ε₀ M R` (`0` rough sites). -/
theorem ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hmax : ∀ u : G, s u ≤ s 1) (hs1 : 0 < s 1)
    {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    0 < flatDeficitHaarMass4D G s N (η / 2) ∧
    ymExpect4D G s β N
        (Set.indicator {U : Link4D N → G | η ≤ totalPlaqDeficit4D s U} (fun _ ↦ (1 : ℝ))) ≤
      (flatDeficitHaarMass4D G s N (η / 2))⁻¹ * Real.exp (-(β * (η / 2))) ∧
    (∀ (U : Link4D N → G), totalPlaqDeficit4D s U < η →
      ∀ x : Site4D N,
        0 ≤ 1 - plaqCubeCellField s x U ∧ 1 - plaqCubeCellField s x U ≤ η / s 1) ∧
    (∀ {d M R : ℕ} [NeZero M] (F : FaithfulGaugeCarrier G d) {ε₀ : ℝ},
      η ≤ ε₀ →
      {U : Link4D (cube4 M) → G | totalPlaqDeficit4D F.wilsonPlaq U < η} ⊆
        spanningCutSetGoodEvent4D F ε₀ M R) := by
  have hD_cont : Continuous (totalPlaqDeficit4D (N := N) s) := by
    unfold totalPlaqDeficit4D
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  set O : Set (Link4D N → G) := {U | totalPlaqDeficit4D s U < η / 2}
  have hO_open : IsOpen O := isOpen_lt hD_cont continuous_const
  have h1_zero : totalPlaqDeficit4D s (fun _ : Link4D N ↦ (1 : G)) = 0 := by
    unfold totalPlaqDeficit4D
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp1 : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
      rcases p with ⟨x, ⟨⟨μ, ν⟩, _⟩⟩
      simp [plaquetteHolonomy4D]
    rw [hp1, sub_self]
  have h1_mem : (fun _ : Link4D N ↦ (1 : G)) ∈ O := by
    change totalPlaqDeficit4D s (fun _ ↦ 1) < η / 2
    rw [h1_zero]; exact half_pos hη
  have hμO_pos : 0 < (linkHaar4D G N) O :=
    hO_open.measure_pos (linkHaar4D G N) ⟨fun _ ↦ 1, h1_mem⟩
  have hmass_pos : 0 < flatDeficitHaarMass4D G s N (η / 2) :=
    ENNReal.toReal_pos hμO_pos.ne' (measure_ne_top _ _)
  set C_max : ℝ := (Fintype.card (Plaquette4D N) : ℝ) * s 1
  have hact_eq : ∀ U : Link4D N → G,
      wilsonAction4D s β U = β * C_max + (-(β * totalPlaqDeficit4D s U)) := fun U ↦ by
    unfold wilsonAction4D totalPlaqDeficit4D
    have hsum : (∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))) =
        C_max - ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum]; ring
  have hboltz_eq : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U =
        Real.exp (β * C_max) * Real.exp (-(β * totalPlaqDeficit4D s U)) := fun U ↦ by
    unfold wilsonBoltzmann4D
    rw [hact_eq U, Real.exp_add]
  have hB_cont : Continuous (wilsonBoltzmann4D s β (N := N)) :=
    continuous_wilsonBoltzmann4D G hs β
  have hB_int : Integrable (wilsonBoltzmann4D s β (N := N)) (linkHaar4D G N) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set c_lo : ℝ := Real.exp (β * C_max) * Real.exp (-(β * (η / 2)))
  have hZ_ge : flatDeficitHaarMass4D G s N (η / 2) * c_lo ≤ wilsonPartition4D G s β N := by
    have hind_int : Integrable (Set.indicator O (fun _ ↦ c_lo)) (linkHaar4D G N) :=
      (integrable_const c_lo).indicator hO_open.measurableSet
    have hle := integral_mono hind_int hB_int fun U ↦ by
      by_cases hU : U ∈ O
      · simp only [Set.indicator_of_mem hU]
        have hlt : totalPlaqDeficit4D s U < η / 2 := hU
        rw [hboltz_eq U]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      · simp only [Set.indicator_of_notMem hU]
        exact (Real.exp_pos _).le
    rw [integral_indicator_const c_lo hO_open.measurableSet, smul_eq_mul] at hle
    exact hle
  set E_bad : Set (Link4D N → G) := {U | η ≤ totalPlaqDeficit4D s U}
  have hEbad_closed : IsClosed E_bad := isClosed_le continuous_const hD_cont
  set c_hi : ℝ := Real.exp (β * C_max) * Real.exp (-(β * η))
  have hnum_int : Integrable
      (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * E_bad.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G N) := by
    have heq : (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U * E_bad.indicator (fun _ ↦ (1 : ℝ)) U) =
        E_bad.indicator (fun U ↦ wilsonBoltzmann4D s β U) := by
      funext U; by_cases hU : U ∈ E_bad <;> simp [hU]
    rw [heq]
    exact hB_int.indicator hEbad_closed.measurableSet
  have hnum_le :
      (∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * E_bad.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G N)) ≤
        c_hi := by
    have hle := integral_mono hnum_int (integrable_const c_hi) fun U ↦ by
      by_cases hU : U ∈ E_bad
      · simp only [Set.indicator_of_mem hU, mul_one]
        have hge : η ≤ totalPlaqDeficit4D s U := hU
        rw [hboltz_eq U]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      · simp only [Set.indicator_of_notMem hU, mul_zero]
        dsimp only [c_hi]; positivity
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hle
  have htail : ymExpect4D G s β N (E_bad.indicator (fun _ ↦ (1 : ℝ))) ≤
      (flatDeficitHaarMass4D G s N (η / 2))⁻¹ * Real.exp (-(β * (η / 2))) := by
    unfold ymExpect4D
    have hZ_pos : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
    have hlo_pos : 0 < flatDeficitHaarMass4D G s N (η / 2) * c_lo := by
      dsimp only [c_lo]; positivity
    calc (∫ U, wilsonBoltzmann4D s β U * E_bad.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G N)) /
            wilsonPartition4D G s β N
        ≤ c_hi / wilsonPartition4D G s β N :=
          div_le_div_of_nonneg_right hnum_le hZ_pos.le
      _ ≤ c_hi / (flatDeficitHaarMass4D G s N (η / 2) * c_lo) :=
          div_le_div_of_nonneg_left (by dsimp only [c_hi]; positivity) hlo_pos hZ_ge
      _ = (flatDeficitHaarMass4D G s N (η / 2))⁻¹ * Real.exp (-(β * (η / 2))) := by
          dsimp only [c_hi, c_lo]
          have hm_ne : flatDeficitHaarMass4D G s N (η / 2) ≠ 0 := hmass_pos.ne'
          have he1_ne : Real.exp (β * C_max) ≠ 0 := (Real.exp_pos _).ne'
          have he2_ne : Real.exp (-(β * (η / 2))) ≠ 0 := (Real.exp_pos _).ne'
          have hexp_split : Real.exp (-(β * η)) =
              Real.exp (-(β * (η / 2))) * Real.exp (-(β * (η / 2))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]
          field_simp [hm_ne, he1_ne, he2_ne]
  have hcell : ∀ (U : Link4D N → G), totalPlaqDeficit4D s U < η →
      ∀ x : Site4D N,
        0 ≤ 1 - plaqCubeCellField s x U ∧ 1 - plaqCubeCellField s x U ≤ η / s 1 := by
    intro U hDU x
    have h24_pos : 0 < 24 * s 1 := by positivity
    have hrew : 1 - plaqCubeCellField s x U =
        (∑ f : CubeFace4D,
          (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) / (24 * s 1) := by
      unfold plaqCubeCellField
      have hc24 : (∑ _f : CubeFace4D, s 1) = 24 * s 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; ring
      rw [Finset.sum_sub_distrib, hc24]
      field_simp [h24_pos.ne']
    rw [hrew]
    have hterm_nn : ∀ p : Plaquette4D N, 0 ≤ s 1 - s (plaquetteHolonomy4D U p) :=
      fun p ↦ sub_nonneg.mpr (hmax _)
    refine ⟨div_nonneg (Finset.sum_nonneg fun f _ ↦ hterm_nn _) h24_pos.le, ?_⟩
    have hsum_le : (∑ f : CubeFace4D,
        (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) ≤ 24 * η := by
      calc (∑ f : CubeFace4D,
              (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))))
          ≤ ∑ _f : CubeFace4D, η := Finset.sum_le_sum fun f _ ↦ by
              have hsingle : s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) ≤
                  totalPlaqDeficit4D s U :=
                Finset.single_le_sum (fun q _ ↦ hterm_nn q)
                  (Finset.mem_univ (cubeShiftSite x f.1.1, f.1.2))
              exact hsingle.trans hDU.le
        _ = 24 * η := by rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; ring
    calc (∑ f : CubeFace4D,
            (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) / (24 * s 1)
        ≤ (24 * η) / (24 * s 1) := div_le_div_of_nonneg_right hsum_le h24_pos.le
      _ = η / s 1 := by field_simp [hs1.ne']
  refine ⟨hmass_pos, htail, hcell, ?_⟩
  intro d M R _ F ε₀ hηε U hU
  change ¬ ∃ γ : List (Site4D (cube4 M)), IsSpanningRoughPath4D F ε₀ M R U γ
  rintro ⟨γ, hne, _, hmem, _, _⟩
  have hx₀_rough : isRoughSite4D F ε₀ U (γ.head hne) := (hmem (γ.head hne) (List.head_mem hne)).1
  rcases hx₀_rough with ⟨pl, hpl⟩
  obtain ⟨habs_F, _⟩ := faithful_wilsonPlaq_abs_and_one_pos_ssft F
  have h1_F : F.wilsonPlaq 1 = (d : ℝ) := by
    have hud : (d : ℝ) - F.wilsonPlaq 1 = unitaryDefect (repToUnitaryHom F.rep 1) := rfl
    rw [map_one] at hud
    have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d) ℂ)
    change unitaryDefect (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) ^ 2 at h0
    rw [sub_self, frobNorm_zero] at h0
    linarith
  have hterm_nn : ∀ q : Plaquette4D (cube4 M),
      0 ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U q) :=
    fun q ↦ sub_nonneg.mpr ((le_abs_self _).trans (habs_F _))
  have hsingle : F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U (γ.head hne, pl)) ≤
      totalPlaqDeficit4D F.wilsonPlaq U :=
    Finset.single_le_sum (fun q _ ↦ hterm_nn q) (Finset.mem_univ (γ.head hne, pl))
  have hDU : totalPlaqDeficit4D F.wilsonPlaq U < η := hU
  rw [h1_F] at hsingle
  linarith

/-! ## Section 2 (SSFT2). Fast-cool S5 proof, S4 & S6 refutation, and constant-K torus wrap -/

/-- Explicit diagonalized fast-cooling coupling schedule outpacing all powers of
    `canonicalCubeScale c_scale (twoLoopSpacing ℓ_conf M₁) m` via `flatDeficitHaarMass4D`. -/
def fastCoolSchedule {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (c_scale ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) : ℝ :=
  let N_m := twoLoopTorusSide M₁ K m
  let Z_m := |canonicalCubeScale c_scale (twoLoopSpacing ℓ_conf M₁) m|
  let η_m := ((m + 2 : ℝ) * (8 * Z_m + 8) ^ (m + 4))⁻¹
  let v_m := flatDeficitHaarMass4D G_sc F_sc.wilsonPlaq (cube4 N_m) (η_m / 2)
  max ((m : ℝ) + 1) ((2 / η_m) * |Real.log (v_m * η_m)| + 1)

private lemma fastCool_eta_and_tail_bounds
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (c_scale ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    let N_m := twoLoopTorusSide M₁ K m
    let Z_m := |canonicalCubeScale c_scale (twoLoopSpacing ℓ_conf M₁) m|
    let η_m := ((m + 2 : ℝ) * (8 * Z_m + 8) ^ (m + 4))⁻¹
    let β_m := fastCoolSchedule F_sc c_scale ℓ_conf M₁ K m
    0 < η_m ∧
    η_m ≤ ((m + 2 : ℝ))⁻¹ ∧
    η_m ≤ 1 / 4 ∧
    (m : ℝ) + 1 ≤ β_m ∧
    ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
      (Set.indicator {U | η_m ≤ totalPlaqDeficit4D F_sc.wilsonPlaq U} (fun _ ↦ (1 : ℝ))) ≤ η_m ∧
    ∀ z : Site4D (cube4 N_m),
      (∀ U : Link4D (cube4 N_m) → G_sc,
        totalPlaqDeficit4D F_sc.wilsonPlaq U < η_m →
        |plaqCubeCellField F_sc.wilsonPlaq z U -
          fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          4 * η_m) ∧
      (∀ U : Link4D (cube4 N_m) → G_sc,
        |plaqCubeCellField F_sc.wilsonPlaq z U -
          fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 2) := by
  intro N_m Z_m η_m β_m
  have hZ_nn : 0 ≤ Z_m := abs_nonneg _
  have hbase_ge8 : (8 : ℝ) ≤ 8 * Z_m + 8 := by linarith
  have hpow_ge8 : (8 : ℝ) ≤ (8 * Z_m + 8) ^ (m + 4) := by
    calc (8 : ℝ) = 8 ^ 1 := (pow_one 8).symm
      _ ≤ 8 ^ (m + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (8 * Z_m + 8) ^ (m + 4) := pow_le_pow_left₀ (by norm_num) hbase_ge8 (m + 4)
  have hpow_ge1 : (1 : ℝ) ≤ (8 * Z_m + 8) ^ (m + 4) := by linarith
  have hm2_ge2 : (2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
  have hη_pos : 0 < η_m := by dsimp only [η_m]; positivity
  have hη_le_m : η_m ≤ ((m + 2 : ℝ))⁻¹ := by
    dsimp only [η_m]
    exact inv_anti₀ (by linarith) (by nlinarith)
  have hη_le_q : η_m ≤ 1 / 4 := by
    dsimp only [η_m]
    rw [inv_le_comm₀ (by nlinarith) (by norm_num)]
    norm_num
    nlinarith
  have hβ_ge : (m : ℝ) + 1 ≤ β_m := le_max_left _ _
  have hβ_nn : 0 ≤ β_m := le_trans (by positivity) hβ_ge
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos_ssft F_sc
  have hmax_s : ∀ u : G_sc, F_sc.wilsonPlaq u ≤ F_sc.wilsonPlaq 1 :=
    fun u ↦ (le_abs_self _).trans (habs_s u)
  have hs1_ge1 : (1 : ℝ) ≤ F_sc.wilsonPlaq 1 := by
    have hud : (d_sc : ℝ) - F_sc.wilsonPlaq 1 = unitaryDefect (repToUnitaryHom F_sc.rep 1) := rfl
    rw [map_one] at hud
    have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d_sc) ℂ)
    change unitaryDefect (1 : Matrix.unitaryGroup (Fin d_sc) ℂ) =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d_sc) (Fin d_sc) ℂ) - 1) ^ 2 at h0
    rw [sub_self, frobNorm_zero] at h0
    have hd2 : (2 : ℝ) ≤ (d_sc : ℝ) := by exact_mod_cast F_sc.two_le_dim
    linarith
  obtain ⟨hv_pos, htail_raw, hcell_pinch, _⟩ :=
    ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax_s hs1_pos hβ_nn hη_pos (cube4 N_m)
  set v_m := flatDeficitHaarMass4D G_sc F_sc.wilsonPlaq (cube4 N_m) (η_m / 2)
  have hβ_log : (2 / η_m) * |Real.log (v_m * η_m)| ≤ β_m := by
    have hr := le_max_right ((m : ℝ) + 1) ((2 / η_m) * |Real.log (v_m * η_m)| + 1)
    change (2 / η_m) * |Real.log (v_m * η_m)| + 1 ≤ β_m at hr
    linarith
  have hexp_le : (v_m)⁻¹ * Real.exp (-(β_m * (η_m / 2))) ≤ η_m := by
    have hvη_pos : 0 < v_m * η_m := mul_pos hv_pos hη_pos
    have h1 : |Real.log (v_m * η_m)| ≤ β_m * (η_m / 2) := by
      have hm := mul_le_mul_of_nonneg_right hβ_log (half_pos hη_pos).le
      have hsimp : (2 / η_m) * |Real.log (v_m * η_m)| * (η_m / 2) = |Real.log (v_m * η_m)| := by
        field_simp [hη_pos.ne']
      linarith
    have h2 : -(β_m * (η_m / 2)) ≤ Real.log (v_m * η_m) := by
      have hn := neg_abs_le (Real.log (v_m * η_m))
      linarith
    have h3 : Real.exp (-(β_m * (η_m / 2))) ≤ v_m * η_m := by
      have he := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log hvη_pos] at he
    rw [inv_mul_le_iff₀ hv_pos]
    exact h3
  have htail : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
      (Set.indicator {U | η_m ≤ totalPlaqDeficit4D F_sc.wilsonPlaq U} (fun _ ↦ (1 : ℝ))) ≤
      η_m := htail_raw.trans hexp_le
  -- Bound |1 - fieldMean| <= 3 * η_m by splitting on {D < η_m} and {η_m <= D}.
  set E_lo : Set (Link4D (cube4 N_m) → G_sc) := {U | totalPlaqDeficit4D F_sc.wilsonPlaq U < η_m}
  have hD_cont : Continuous (totalPlaqDeficit4D (N := cube4 N_m) F_sc.wilsonPlaq) := by
    unfold totalPlaqDeficit4D
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G_sc p))
  have hElo_meas : MeasurableSet E_lo := (isOpen_lt hD_cont continuous_const).measurableSet
  have hcompl_eq : E_loᶜ = {U | η_m ≤ totalPlaqDeficit4D F_sc.wilsonPlaq U} := by
    ext U; simp [E_lo]
  have hbad_le : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
      (E_loᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ η_m := by
    rw [hcompl_eq]; exact htail
  have h1_sub_mean : |1 - fieldMean F_sc.wilsonPlaq β_m (cube4 N_m)
      (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 3 * η_m := by
    unfold fieldMean
    have hc1 : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) (fun _ ↦ (1 : ℝ)) = 1 :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont β_m (cube4 N_m) 1
    set g0 : (Link4D (cube4 N_m) → G_sc) → ℝ :=
      fun U ↦ 1 - plaqCubeCellField F_sc.wilsonPlaq 0 U
    have hg0_cont : Continuous g0 :=
      continuous_const.sub (continuous_plaqCubeCellField hs_cont 0)
    have hB_cont : Continuous (wilsonBoltzmann4D F_sc.wilsonPlaq β_m (N := cube4 N_m)) :=
      continuous_wilsonBoltzmann4D G_sc hs_cont β_m
    have hZ_pos : 0 < wilsonPartition4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) :=
      wilsonPartition4D_pos G_sc hs_cont β_m (cube4 N_m)
    have hdiff_eq : 1 - ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
        (plaqCubeCellField F_sc.wilsonPlaq 0) =
        ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) g0 := by
      rw [← hc1]; unfold ymExpect4D
      rw [← sub_div]
      have h1i : Integrable
          (fun U : Link4D (cube4 N_m) → G_sc ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * 1)
          (linkHaar4D G_sc (cube4 N_m)) :=
        (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpi : Integrable
          (fun U : Link4D (cube4 N_m) → G_sc ↦
            wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * plaqCubeCellField F_sc.wilsonPlaq 0 U)
          (linkHaar4D G_sc (cube4 N_m)) :=
        (hB_cont.mul (continuous_plaqCubeCellField hs_cont 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub h1i hpi]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp [g0]; ring)
    rw [hdiff_eq]
    have hg0_nn : ∀ U, 0 ≤ g0 U := fun U ↦
      sub_nonneg.mpr ((le_abs_self _).trans
        (abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0 U))
    have hg0_le : ∀ U, g0 U ≤ η_m + 2 * E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
      by_cases hU : U ∈ E_lo
      · have hnotc : U ∉ E_loᶜ := by simp [hU]
        simp only [Set.indicator_of_notMem hnotc, mul_zero, add_zero]
        have hp := (hcell_pinch U hU 0).2
        have hdiv : η_m / F_sc.wilsonPlaq 1 ≤ η_m / 1 :=
          div_le_div_of_nonneg_left hη_pos.le zero_lt_one hs1_ge1
        dsimp [g0]; linarith
      · have hUc : U ∈ E_loᶜ := hU
        simp only [Set.indicator_of_mem hUc, mul_one]
        have hb := abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0 U
        have hlo := (abs_le.mp hb).1
        dsimp [g0]; linarith
    have hexp_nn : 0 ≤ ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) g0 := by
      unfold ymExpect4D
      exact div_nonneg (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (hg0_nn U))
        hZ_pos.le
    rw [abs_of_nonneg hexp_nn]
    unfold ymExpect4D
    have hgi : Integrable
        (fun U : Link4D (cube4 N_m) → G_sc ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * g0 U)
        (linkHaar4D G_sc (cube4 N_m)) :=
      (hB_cont.mul hg0_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1i : Integrable
        (fun U : Link4D (cube4 N_m) → G_sc ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * η_m)
        (linkHaar4D G_sc (cube4 N_m)) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hci : Integrable
        (fun U : Link4D (cube4 N_m) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * (2 * E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
        (linkHaar4D G_sc (cube4 N_m)) := by
      have heq : (fun U : Link4D (cube4 N_m) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * (2 * E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
          E_loᶜ.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * 2) := by
        funext U; by_cases hU : U ∈ E_loᶜ <;> simp [hU]
      rw [heq]
      exact ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hElo_meas.compl
    have hmono :
        (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * g0 U ∂(linkHaar4D G_sc (cube4 N_m))) ≤
        (∫ U, (wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * η_m +
          wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * (2 * E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
          ∂(linkHaar4D G_sc (cube4 N_m))) :=
      integral_mono hgi (h1i.add hci) fun U ↦ by
        dsimp only [Pi.add_apply]
        have hm := mul_le_mul_of_nonneg_left (hg0_le U)
          (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β_m U).le
        linarith
    rw [integral_add h1i hci] at hmono
    have hi1 : (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * η_m
        ∂(linkHaar4D G_sc (cube4 N_m))) /
        wilsonPartition4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) = η_m := by
      have hr : (fun U : Link4D (cube4 N_m) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * η_m) =
          fun U ↦ η_m * wilsonBoltzmann4D F_sc.wilsonPlaq β_m U :=
        funext fun _ ↦ mul_comm _ _
      rw [hr, integral_const_mul]
      change (η_m * wilsonPartition4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)) /
        wilsonPartition4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) = η_m
      exact mul_div_cancel_right₀ η_m hZ_pos.ne'
    have hi2 : (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
          (2 * E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G_sc (cube4 N_m))) /
        wilsonPartition4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) =
        2 * ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
          (E_loᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
      unfold ymExpect4D
      have hr : (fun U : Link4D (cube4 N_m) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * (2 * E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
          fun U ↦ 2 * (wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
            E_loᶜ.indicator (fun _ ↦ (1 : ℝ)) U) :=
        funext fun _ ↦ by ring
      rw [hr, integral_const_mul, mul_div_assoc]
    have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
    rw [add_div, hi1, hi2] at hdiv
    linarith
  refine ⟨hη_pos, hη_le_m, hη_le_q, hβ_ge, htail, fun z ↦ ⟨fun U hDU ↦ ?_, fun U ↦ ?_⟩⟩
  · have hp := hcell_pinch U hDU z
    have hdiv : η_m / F_sc.wilsonPlaq 1 ≤ η_m / 1 :=
      div_le_div_of_nonneg_left hη_pos.le zero_lt_one hs1_ge1
    have h1z : |1 - plaqCubeCellField F_sc.wilsonPlaq z U| ≤ η_m := by
      rw [abs_of_nonneg hp.1]; linarith [hp.2]
    have htri := abs_sub_le (plaqCubeCellField F_sc.wilsonPlaq z U) 1
      (fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq))
    rw [abs_sub_comm (plaqCubeCellField F_sc.wilsonPlaq z U) 1] at htri
    linarith
  · have hb := abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos z U
    have hm_bd : |fieldMean F_sc.wilsonPlaq β_m (cube4 N_m)
        (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 1 := by
      unfold fieldMean
      have hE_meas : MeasurableSet (Set.univ : Set (Link4D (cube4 N_m) → G_sc)) :=
        MeasurableSet.univ
      have h0 : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
          ((Set.univ : Set (Link4D (cube4 N_m) → G_sc))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ 1 / 2 := by
        rw [Set.compl_univ, Set.indicator_empty]
        have hc0 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont β_m
          (cube4 N_m) 0
        linarith
      exact (ymExpect4D_indicator_excision_ssft hs_cont β_m (cube4 N_m) hE_meas h0
        (continuous_plaqCubeCellField hs_cont 0) zero_le_one
        (fun V ↦ abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0 V)).1
    calc |plaqCubeCellField F_sc.wilsonPlaq z U -
            fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)|
        ≤ |plaqCubeCellField F_sc.wilsonPlaq z U| +
            |fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hb hm_bd
      _ = 2 := by norm_num

private lemma ymExpect4D_cond_split_bound_ssft
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E A : Set (Link4D N → G)} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hAE : A ⊆ E)
    {η B_lo B_hi : ℝ} (hη_le : η ≤ 1 / 2)
    (hAc_le : ymExpect4D G s β N (Aᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ η)
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f)
    (hB_lo : 0 ≤ B_lo) (hB_hi : 0 ≤ B_hi)
    (hf_lo : ∀ U ∈ A, |f U| ≤ B_lo) (hf_hi : ∀ U, |f U| ≤ B_hi) :
    |ymExpect4D G s β N (E.indicator f) /
        ymExpect4D G s β N (E.indicator fun _ ↦ (1 : ℝ))| ≤
      2 * (B_lo + B_hi * η) := by
  set μ := linkHaar4D G N
  set Z := wilsonPartition4D G s β N
  have hZ_pos : 0 < Z := wilsonPartition4D_pos G hs β N
  have hB_cont : Continuous (wilsonBoltzmann4D s β (N := N)) :=
    continuous_wilsonBoltzmann4D G hs β
  have hB_nn : ∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U := fun _ ↦ (Real.exp_pos _).le
  have h1_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) μ :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * f U) μ :=
    (hB_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Lower bound P(E) >= P(A) = 1 - P(A^c) >= 1/2.
  have hPA_sum : ymExpect4D G s β N (A.indicator fun _ ↦ (1 : ℝ)) +
      ymExpect4D G s β N (Aᶜ.indicator fun _ ↦ (1 : ℝ)) = 1 := by
    unfold ymExpect4D
    rw [← add_div]
    have hiA :
        Integrable (fun U ↦ wilsonBoltzmann4D s β U * A.indicator (fun _ ↦ (1 : ℝ)) U) μ := by
      have heq : (fun U ↦ wilsonBoltzmann4D s β U * A.indicator (fun _ ↦ (1 : ℝ)) U) =
          A.indicator (wilsonBoltzmann4D s β) := by
        funext U; by_cases hU : U ∈ A <;> simp [hU]
      rw [heq]; exact h1_int.indicator hA
    have hiAc :
        Integrable (fun U ↦ wilsonBoltzmann4D s β U * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U) μ := by
      have heq : (fun U ↦ wilsonBoltzmann4D s β U * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
          Aᶜ.indicator (wilsonBoltzmann4D s β) := by
        funext U; by_cases hU : U ∈ Aᶜ <;> simp [hU]
      rw [heq]; exact h1_int.indicator hA.compl
    rw [← integral_add hiA hiAc]
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * A.indicator (fun _ ↦ (1 : ℝ)) U +
        wilsonBoltzmann4D s β U * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U) = wilsonBoltzmann4D s β := by
      funext U; by_cases hU : U ∈ A <;> simp [hU]
    rw [hpt]; exact div_self hZ_pos.ne'
  have hPE_ge_PA : ymExpect4D G s β N (A.indicator fun _ ↦ (1 : ℝ)) ≤
      ymExpect4D G s β N (E.indicator fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hiA : Integrable (A.indicator (wilsonBoltzmann4D s β)) μ := h1_int.indicator hA
    have hiE : Integrable (E.indicator (wilsonBoltzmann4D s β)) μ := h1_int.indicator hE
    have he1 : (fun U ↦ wilsonBoltzmann4D s β U * A.indicator (fun _ ↦ (1 : ℝ)) U) =
        A.indicator (wilsonBoltzmann4D s β) := by funext U; by_cases hU : U ∈ A <;> simp [hU]
    have he2 : (fun U ↦ wilsonBoltzmann4D s β U * E.indicator (fun _ ↦ (1 : ℝ)) U) =
        E.indicator (wilsonBoltzmann4D s β) := by funext U; by_cases hU : U ∈ E <;> simp [hU]
    rw [he1, he2]
    exact integral_mono hiA hiE fun U ↦ by
      by_cases hU : U ∈ A
      · simp [hU, hAE hU]
      · simp only [Set.indicator_of_notMem hU]
        exact Set.indicator_nonneg (fun V _ ↦ hB_nn V) U
  have hPE_half : (1 / 2 : ℝ) ≤ ymExpect4D G s β N (E.indicator fun _ ↦ (1 : ℝ)) := by linarith
  have hPE_pos : 0 < ymExpect4D G s β N (E.indicator fun _ ↦ (1 : ℝ)) := by linarith
  -- Upper bound |ymExpect4D (E.indicator f)| <= B_lo + B_hi * P(A^c).
  have hnum_le : |ymExpect4D G s β N (E.indicator f)| ≤ B_lo + B_hi * η := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hiEf : Integrable (fun U ↦ wilsonBoltzmann4D s β U * E.indicator f U) μ := by
      have heq : (fun U ↦ wilsonBoltzmann4D s β U * E.indicator f U) =
          E.indicator (fun U ↦ wilsonBoltzmann4D s β U * f U) := by
        funext U; by_cases hU : U ∈ E <;> simp [hU]
      rw [heq]; exact hf_int.indicator hE
    have hi_lo : Integrable (fun U ↦ wilsonBoltzmann4D s β U * B_lo) μ :=
      h1_int.mul_const B_lo
    have hi_hi : Integrable
        (fun U ↦ wilsonBoltzmann4D s β U * (B_hi * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) μ := by
      have heq : (fun U ↦ wilsonBoltzmann4D s β U * (B_hi * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
          Aᶜ.indicator (fun U ↦ wilsonBoltzmann4D s β U * B_hi) := by
        funext U; by_cases hU : U ∈ Aᶜ <;> simp [hU]
      rw [heq]; exact (h1_int.mul_const B_hi).indicator hA.compl
    calc |∫ U, wilsonBoltzmann4D s β U * E.indicator f U ∂μ|
        ≤ ∫ U, |wilsonBoltzmann4D s β U * E.indicator f U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ U, (wilsonBoltzmann4D s β U * B_lo +
            wilsonBoltzmann4D s β U * (B_hi * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) ∂μ := by
          refine integral_mono hiEf.abs (hi_lo.add hi_hi) fun U ↦ ?_
          rw [abs_mul, abs_of_nonneg (hB_nn U)]
          by_cases hUA : U ∈ A
          · have hAn : U ∉ Aᶜ := by simp [hUA]
            simp only [Set.indicator_of_mem (hAE hUA), Set.indicator_of_notMem hAn, mul_zero,
              add_zero]
            exact mul_le_mul_of_nonneg_left (hf_lo U hUA) (hB_nn U)
          · have hAc : U ∈ Aᶜ := hUA
            simp only [Set.indicator_of_mem hAc, mul_one]
            by_cases hUE : U ∈ E
            · simp only [Set.indicator_of_mem hUE]
              have hm := mul_le_mul_of_nonneg_left (hf_hi U) (hB_nn U)
              nlinarith [mul_nonneg (hB_nn U) hB_lo]
            · simp only [Set.indicator_of_notMem hUE, abs_zero, mul_zero]
              exact add_nonneg (mul_nonneg (hB_nn U) hB_lo) (mul_nonneg (hB_nn U) hB_hi)
      _ = B_lo * Z + B_hi * (ymExpect4D G s β N (Aᶜ.indicator fun _ ↦ (1 : ℝ)) * Z) := by
          rw [integral_add hi_lo hi_hi]
          have hL : (∫ U, wilsonBoltzmann4D s β U * B_lo ∂μ) = B_lo * Z := by
            rw [integral_mul_const]; exact mul_comm Z B_lo
          have hR : (∫ U, wilsonBoltzmann4D s β U *
                (B_hi * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂μ) =
              B_hi * (ymExpect4D G s β N (Aᶜ.indicator fun _ ↦ (1 : ℝ)) * Z) := by
            unfold ymExpect4D
            rw [div_mul_cancel₀ _ hZ_pos.ne']
            have hr : (fun U ↦ wilsonBoltzmann4D s β U *
                  (B_hi * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
                fun U ↦ B_hi * (wilsonBoltzmann4D s β U * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U) :=
              funext fun _ ↦ by ring
            rw [hr, integral_const_mul]
          rw [hL, hR]
      _ ≤ (B_lo + B_hi * η) * Z := by
          have hm : B_hi * (ymExpect4D G s β N (Aᶜ.indicator fun _ ↦ (1 : ℝ)) * Z) ≤
              B_hi * (η * Z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAc_le hZ_pos.le) hB_hi
          linarith
  have hAc_nn : 0 ≤ ymExpect4D G s β N (Aᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    exact div_nonneg (integral_nonneg fun U ↦ mul_nonneg (hB_nn U)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)) hZ_pos.le
  have hη_nn : 0 ≤ η := hAc_nn.trans hAc_le
  rw [abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
  nlinarith [hPE_half, hB_lo, mul_nonneg hB_hi hη_nn]

set_option maxHeartbeats 1600000 in
-- Multi-clause fastCoolSchedule S5 proof and S4/S6/Layer-2A refutation synthesis
/-- **`SSFT2` (`fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6`).**
    Unconditional (`0`-`Hyp`) divergent-schedule dichotomy on Wilson's expectation `ymExpect4D`:
    for `β_fast := fastCoolSchedule F_sc (min F_sc.c_R (killingRatio L_sc)) ℓ_conf M₁ K`:
    1. `Tendsto β_fast atTop atTop`;
    2. `SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_fast` (`S5`) holds unconditionally
       across every arity `2 ≤ k`, separation `0 < δ`, and radius `0 < R_s`;
    3. `¬ SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_fast` (`S4` refuted);
    4. `¬ SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_fast` (`S6` refuted);
    5. Both Root 883 short-distance bundles (`CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` and
       `CoverUVWindowGoodEventTwoLoopLayer2AHyp`) are refuted along `β_fast`. -/
theorem fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) :
    let c_min := min F_sc.c_R (killingRatio L_sc)
    let β_fast := fastCoolSchedule F_sc c_min ℓ_conf M₁ K
    Tendsto β_fast atTop atTop ∧
    SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_fast ∧
    ¬ SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_fast ∧
    ¬ SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_fast ∧
    ¬ CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_fast ∧
    ¬ CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_fast := by
  intro c_min β_fast
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hc_min_pos : 0 < c_min := lt_min F_sc.hc_R_pos (killingRatio_pos L_sc)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos_ssft F_sc
  have hmax_s : ∀ u : G_sc, F_sc.wilsonPlaq u ≤ F_sc.wilsonPlaq 1 :=
    fun u ↦ (le_abs_self _).trans (habs_s u)
  -- Scale domination: Z_F m <= Z_min m and Z_L m <= Z_min m.
  have hZ_dom : ∀ m : ℕ,
      0 < canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m ∧
      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ≤
        |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m| ∧
      canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m ≤
        |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m| := fun m ↦ by
    have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₁).1 m
    have hpos : 0 < canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m := by
      unfold canonicalCubeScale; positivity
    rw [abs_of_pos hpos]
    unfold canonicalCubeScale
    refine ⟨hpos, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_min_pos (min_le_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_min_pos (min_le_right _ _)) (by positivity)
  -- 1. Tendsto β_fast atTop atTop.
  have hβ_top : Tendsto β_fast atTop atTop := by
    have hnat_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono
      (fun m ↦ (fastCool_eta_and_tail_bounds F_sc c_min ℓ_conf M₁ K m).2.2.2.1) hnat_top
  have hinv_m_zero : Tendsto (fun m : ℕ ↦ ((m + 2 : ℝ))⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ (m + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp htop
  -- 2. Unconditional S5 (SpanningCutSetFiniteModeO4MidpointHyp) on β_fast.
  have hS5 : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_fast := by
    intro k hk δ R_s _ _
    let ε_sym : ℕ → ℝ := fun m ↦ 4 * ((m + 2 : ℝ))⁻¹
    have hε_nn : ∀ m : ℕ, 0 ≤ ε_sym m := fun m ↦ by dsimp [ε_sym]; positivity
    have hε_zero : Tendsto ε_sym atTop (𝓝 0) := by
      simpa only [ε_sym, mul_zero] using hinv_m_zero.const_mul 4
    refine ⟨(1 : ℝ), 0, Fin.elim0, (fun _ ↦ Fin.elim0), ε_sym, 0, 0,
      zero_lt_one, hε_nn, hε_zero, le_rfl,
      (fun l ↦ Fin.elim0 l), (fun l ↦ Fin.elim0 l), ?_⟩
    filter_upwards [eventually_ge_atTop k] with m hmk
    refine ⟨fun l ↦ Fin.elim0 l, fun n _ _ ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    set N_m := twoLoopTorusSide M₁ K m
    obtain ⟨hη_pos, _, hη_q, hβ_ge, htail_m, hcell_m⟩ :=
      fastCool_eta_and_tail_bounds F_sc c_min ℓ_conf M₁ K m
    set Z_min := |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m|
    set η_m := ((m + 2 : ℝ) * (8 * Z_min + 8) ^ (m + 4))⁻¹
    set Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    have hZF_pos : 0 < Z_F := by
      have ha := (twoLoopSpacing_properties hℓ hM₁).1 m
      unfold Z_F canonicalCubeScale; have := F_sc.hc_R_pos; positivity
    have hZF_le : Z_F ≤ Z_min := (hZ_dom m).2.1
    set φ_m := faithfulRescaledCubeField F_sc Z_F (β_fast m) (cube4 N_m)
    set E_m := spanningCutSetGoodEvent4D F_sc 1 N_m (dyadicConfBase M₁ m)
    set A_m : Set (Link4D (cube4 N_m) → G_sc) :=
      {U | totalPlaqDeficit4D F_sc.wilsonPlaq U < η_m}
    have hD_cont : Continuous (totalPlaqDeficit4D (N := cube4 N_m) F_sc.wilsonPlaq) := by
      unfold totalPlaqDeficit4D
      exact continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G_sc p))
    have hA_meas : MeasurableSet A_m := (isOpen_lt hD_cont continuous_const).measurableSet
    have hE_meas : MeasurableSet E_m :=
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc 1).2.1
    have hAE : A_m ⊆ E_m :=
      (ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax_s hs1_pos
        (le_trans (by positivity) hβ_ge) hη_pos (cube4 N_m)).2.2.2
        F_sc (hη_q.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
    have hAc_eq : A_mᶜ = {U | η_m ≤ totalPlaqDeficit4D F_sc.wilsonPlaq U} := by
      ext U; simp [A_m]
    have hAc_le : ymExpect4D G_sc F_sc.wilsonPlaq (β_fast m) (cube4 N_m)
        (A_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ η_m := by rw [hAc_eq]; exact htail_m
    set f_prod : (Link4D (cube4 N_m) → G_sc) → ℝ :=
      fun U ↦ ∏ i : Fin k, φ_m (idxSite (cube4 N_m) (n i)) U
    have hf_cont : Continuous f_prod :=
      continuous_finsetProd _ fun i _ ↦
        continuous_const.mul ((continuous_plaqCubeCellField hs_cont _).sub continuous_const)
    have hφ_lo : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
        U ∈ A_m → |φ_m z U| ≤ ((m + 2 : ℝ))⁻¹ := fun z U hUA ↦ by
      dsimp only [φ_m]; unfold faithfulRescaledCubeField aff
      rw [abs_mul, abs_of_pos hZF_pos]
      have hc := (hcell_m z).1 U hUA
      have hpow1 : 8 * Z_min + 8 ≤ (8 * Z_min + 8) ^ (m + 4) := by
        calc (8 * Z_min + 8) = (8 * Z_min + 8) ^ 1 := (pow_one _).symm
          _ ≤ (8 * Z_min + 8) ^ (m + 4) :=
              pow_le_pow_right₀ (by linarith [abs_nonneg (canonicalCubeScale c_min
                (twoLoopSpacing ℓ_conf M₁) m)]) (by omega)
      calc Z_F * |plaqCubeCellField F_sc.wilsonPlaq z U -
              fieldMean F_sc.wilsonPlaq (β_fast m) (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)|
          ≤ Z_min * (4 * η_m) :=
            mul_le_mul hZF_le hc (abs_nonneg _) (abs_nonneg _)
        _ ≤ (8 * Z_min + 8) * η_m := by nlinarith [hη_pos.le, abs_nonneg (canonicalCubeScale c_min
            (twoLoopSpacing ℓ_conf M₁) m)]
        _ ≤ (8 * Z_min + 8) ^ (m + 4) * η_m :=
            mul_le_mul_of_nonneg_right hpow1 hη_pos.le
        _ = ((m + 2 : ℝ))⁻¹ := by
            dsimp only [η_m]
            have hne : (8 * Z_min + 8) ^ (m + 4) ≠ 0 := by
              have h8 : (0 : ℝ) < 8 * Z_min + 8 := by linarith [abs_nonneg (canonicalCubeScale
                c_min (twoLoopSpacing ℓ_conf M₁) m)]
              positivity
            rw [mul_comm (m + 2 : ℝ), mul_inv, mul_inv_cancel_left₀ hne]
    have hinv_le1 : ((m + 2 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 2))
    have hprod_lo : ∀ U ∈ A_m, |f_prod U| ≤ ((m + 2 : ℝ))⁻¹ := fun U hUA ↦ by
      dsimp only [f_prod]; rw [Finset.abs_prod]
      calc (∏ i : Fin k, |φ_m (idxSite (cube4 N_m) (n i)) U|)
          ≤ ∏ _i : Fin k, ((m + 2 : ℝ))⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hφ_lo _ U hUA
        _ = (((m + 2 : ℝ))⁻¹) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (((m + 2 : ℝ))⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hinv_le1 (by omega : 1 ≤ k)
        _ = ((m + 2 : ℝ))⁻¹ := pow_one _
    have hprod_hi : ∀ U, |f_prod U| ≤ (8 * Z_min + 8) ^ (m + 4) := fun U ↦ by
      dsimp only [f_prod]; rw [Finset.abs_prod]
      have hφ_hi : ∀ z : Site4D (cube4 N_m), |φ_m z U| ≤ 8 * Z_min + 8 := fun z ↦ by
        dsimp only [φ_m]; unfold faithfulRescaledCubeField aff
        rw [abs_mul, abs_of_pos hZF_pos]
        have hc := (hcell_m z).2 U
        have hm := mul_le_mul hZF_le hc (abs_nonneg _) (abs_nonneg _)
        linarith [abs_nonneg (canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m)]
      calc (∏ i : Fin k, |φ_m (idxSite (cube4 N_m) (n i)) U|)
          ≤ ∏ _i : Fin k, (8 * Z_min + 8) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hφ_hi _
        _ = (8 * Z_min + 8) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (8 * Z_min + 8) ^ (m + 4) :=
            pow_le_pow_right₀ (by linarith [abs_nonneg (canonicalCubeScale c_min
              (twoLoopSpacing ℓ_conf M₁) m)]) (by omega : k ≤ m + 4)
    have hcond_bd := ymExpect4D_cond_split_bound_ssft hs_cont (β_fast m) (cube4 N_m)
      hE_meas hA_meas hAE (hη_q.trans (by norm_num)) hAc_le hf_cont
      (by positivity) (by positivity) hprod_lo hprod_hi
    have hprod_η : (8 * Z_min + 8) ^ (m + 4) * η_m = ((m + 2 : ℝ))⁻¹ := by
      dsimp only [η_m]
      have hne : (8 * Z_min + 8) ^ (m + 4) ≠ 0 := by
        have h8 : (0 : ℝ) < 8 * Z_min + 8 := by
          linarith [abs_nonneg (canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m)]
        positivity
      rw [mul_comm (m + 2 : ℝ), mul_inv, mul_inv_cancel_left₀ hne]
    unfold condSiteCorrSitesMid4D condExpectMid4D
    change |ymExpect4D G_sc F_sc.wilsonPlaq (β_fast m) (cube4 N_m) (E_m.indicator f_prod) /
        ymExpect4D G_sc F_sc.wilsonPlaq (β_fast m) (cube4 N_m) (E_m.indicator fun _ ↦ (1 : ℝ))| ≤
      4 * ((m + 2 : ℝ))⁻¹
    rw [hprod_η] at hcond_bd
    linarith
  -- 3. Refutation of S4 (SpanningCutSetCondPlanarSquareBoxHyp) on β_fast.
  have hnot_S4 : ¬ SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_fast := by
    rintro ⟨s₀, ε₀, g_floor, g_eff, hε₀, hg_floor, hev_s4⟩
    set r₀ : ℝ := uvOctaveScale ℓ_conf s₀ / 20
    have hr₀ : 0 < r₀ := by dsimp [r₀, uvOctaveScale]; positivity
    have hd_pos : 0 < simpleLieDim L_sc :=
      lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc)
    have hpu1 := planar_square_48_wick_budget_reconciles_ymFreeUrsell4 hd_pos hr₀
    have hU_pos : 0 < ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) := by
      rw [← hpu1.2.2.2.2.2.1]
      have hdR : (0 : ℝ) < (simpleLieDim L_sc : ℝ) := Nat.cast_pos.mpr hd_pos
      have hbud : (0 : ℝ) < (wickSquare48TotalBudget : ℝ) := by rw [hpu1.2.2.2.1]; norm_num
      positivity
    obtain ⟨x₀, hx₀_supp, hx₀_ge⟩ := exists_planarSquare_support_point_ssft L_sc ℓ_conf hℓ s₀
    set c_pos : ℝ :=
      (5 / 8 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * g_floor ^ 4)
    have hc_pos : 0 < c_pos := by dsimp [c_pos]; positivity
    have hcum_zero : Tendsto (fun m : ℕ ↦ (64 : ℝ) * ((m + 2 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_m_zero.const_mul 64
    have hev_small := hcum_zero.eventually (Iio_mem_nhds hc_pos)
    have hev_ηε := (hinv_m_zero.eventually (Iic_mem_nhds hε₀))
    obtain ⟨m, ⟨⟨hgm, hcond_m⟩, hsmall_m⟩, hηε_m⟩ :=
      ((hev_s4.and hev_small).and hev_ηε).exists
    have hcond_x₀ := hcond_m x₀ hx₀_supp
    have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
      have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg_floor.le hgm 4
      have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
        calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
          _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (g_eff m) ^ 4 := by ring
      rwa [h2] at h1
    set N_m := twoLoopTorusSide M₁ K m
    set a_m := twoLoopSpacing ℓ_conf M₁ m
    set Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    set E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
    set σ₀ : Fin 4 → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x₀ i)
    have hlb_cum : c_pos ≤
        |Z_F ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_fast m) (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) σ₀| := by
      have h1 := (abs_le.mp hcond_x₀).1
      have hge1 : (3 / 4 : ℝ) * ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) *
          (g_eff m) ^ 4 ≤ ymFreeUrsell4 (simpleLieDim L_sc) x₀ * (g_eff m) ^ 4 :=
        mul_le_mul_of_nonneg_right hx₀_ge (by positivity)
      have hge2 : c_pos ≤ (5 / 8 : ℝ) *
          (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
        dsimp [c_pos]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg4_ge hU_pos.le) (by norm_num)
      have hpos_val : c_pos ≤
          Z_F ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_fast m) (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) σ₀ := by linarith
      exact hpos_val.trans (le_abs_self _)
    -- Upper bound |Z_F^4 * condSiteCumulant4Good4D| <= 64 * (m + 2)⁻¹ on β_fast m.
    have hub_cum : |Z_F ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_fast m)
        (cube4 N_m) E_m (plaqCubeCellField F_sc.wilsonPlaq) σ₀| ≤
        64 * ((m + 2 : ℝ))⁻¹ :=
      fastCool_condCumulant4_le_ssft F_sc c_min ℓ_conf hℓ M₁ K m
        (hZ_dom m).2.1 hηε_m σ₀
    linarith
  -- 4. Refutation of S6 (SpanningCutSetLogSubgridTwoLoopCoarseHyp) on β_fast.
  have hnot_S6 : ¬ SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_fast := by
    rintro ⟨ε₀, Λ_YM, hε₀, hΛ, hcond_s6⟩
    set c_AF := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
    have hc_AF : 0 < c_AF := by
      dsimp [c_AF]; unfold cAFCube
      have hd_pos : (0 : ℝ) < (L_sc.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L_sc.carrier.two_le_dim)
      have hcR_pos : 0 < killingRatio L_sc := killingRatio_pos L_sc
      have hdim_pos : (0 : ℝ) < (simpleLieDim L_sc : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc))
      positivity
    obtain ⟨r₀, hr₀, hr_s6⟩ := hcond_s6 (c_AF / 2) (half_pos hc_AF)
    set r : ℝ := min r₀ (Real.exp (-2) / Λ_YM)
    have hr_pos : 0 < r := lt_min hr₀ (div_pos (Real.exp_pos (-2)) hΛ)
    have hr_le : r ≤ r₀ := min_le_left _ _
    have hΛr_le : Λ_YM * r ≤ Real.exp (-2) := by
      have h1 : r ≤ Real.exp (-2) / Λ_YM := min_le_right _ _
      have h2 := (le_div_iff₀ hΛ).mp h1
      linarith
    have hu_ge2 : 2 ≤ Real.log (1 / (Λ_YM * r)) := by
      have hinv : Real.exp 2 ≤ 1 / (Λ_YM * r) := by
        rw [le_div_iff₀ (mul_pos hΛ hr_pos)]
        calc Real.exp 2 * (Λ_YM * r) ≤ Real.exp 2 * Real.exp (-2) :=
              mul_le_mul_of_nonneg_left hΛr_le (Real.exp_pos 2).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hlg := Real.log_le_log (Real.exp_pos 2) hinv
      rwa [Real.log_exp 2] at hlg
    have hκ_eq : twoLoopRatio4D G_sc L_sc = 51 / 121 := twoLoopRatio4D_eq G_sc L_sc
    have hℓ_ge2 : 2 ≤ twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ_YM r := by
      unfold twoLoopLog; rw [hκ_eq]
      have hlu : 0 ≤ Real.log (Real.log (1 / (Λ_YM * r))) :=
        Real.log_nonneg (by linarith)
      linarith
    set wt_r : ℝ := twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM r
    have hwt_mdl_ge : 2 * c_AF ≤
        wt_r * twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r := by
      dsimp [wt_r]
      unfold twoLoopMatchWeight twoLoopModelRadial
      have hℓ_pos : 0 < twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ_YM r := by linarith
      have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
      have hrew : r ^ 8 * |twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ_YM r| ^ 3 *
          (c_AF / (r ^ 8 * (Real.log (1 / (Λ_YM * r)) +
            twoLoopRatio4D G_sc L_sc * Real.log (Real.log (1 / (Λ_YM * r)))) ^ 2)) =
          c_AF * twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ_YM r := by
        rw [abs_of_pos hℓ_pos]
        unfold twoLoopLog
        field_simp [hr8_ne]
      rw [hrew]
      nlinarith
    have hwt_pos : 0 < wt_r := by
      dsimp [wt_r]; unfold twoLoopMatchWeight
      have hℓ_pos : 0 < |twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ_YM r| :=
        abs_pos.mpr (by linarith)
      positivity
    set δ : ℝ := r / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have h4δ : 4 * δ ≤ r := by dsimp [δ]; linarith
    let x_ax : SpacetimeN 2 := ![0, ![r, 0, 0, 0]]
    have hx0 : euclidNormSq4 (x_ax 0) ≤ δ ^ 2 := by
      change euclidNormSq4 0 ≤ δ ^ 2
      rw [euclidNormSq4_eq]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    have hx1 : euclidNormSq4 (x_ax 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 := by
      change euclidNormSq4 ((![r, 0, 0, 0] : Spacetime4) - ![r, 0, 0, 0]) ≤ δ ^ 2
      rw [sub_self, euclidNormSq4_eq]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    have hdx_eq : euclidNorm4 (x_ax 0 - x_ax 1) = r := by
      change euclidNorm4 (0 - (![r, 0, 0, 0] : Spacetime4)) = r
      unfold euclidNorm4
      rw [euclidNormSq4_eq]; simp [Real.sqrt_sq hr_pos.le]
    have hcorr_zero : Tendsto (fun m : ℕ ↦ wt_r * (4 * ((m + 2 : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hinv_m_zero.const_mul 4).const_mul wt_r
    obtain ⟨m, ⟨⟨hsm, hm_s6⟩, hηε_m⟩, hsmall_m⟩ :=
      ((((eventually_ge_atTop (movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r)).and
        (hr_s6 r hr_pos hr_le hδ_pos h4δ)).and
        (hinv_m_zero.eventually (Iic_mem_nhds hε₀))).and
        (hcorr_zero.eventually (Iio_mem_nhds hc_AF))).exists
    have hmatch_m := hm_s6 hsm x_ax hx0 hx1
    dsimp only at hmatch_m
    rw [hdx_eq] at hmatch_m
    have hub_corr : |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_fast m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_fast m) (cube4 (twoLoopTorusSide M₁ K m))) x_ax| ≤
        4 * ((m + 2 : ℝ))⁻¹ :=
      fastCool_condCorr2_le_ssft L_sc F_sc hplaq c_min ℓ_conf hℓ M₁ K m
        (hZ_dom m).2.2 hηε_m x_ax
    have hwt_corr_lt : wt_r * |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_fast m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_fast m) (cube4 (twoLoopTorusSide M₁ K m))) x_ax| < c_AF :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hub_corr hwt_pos.le) hsmall_m
    have htri := abs_sub_abs_le_abs_sub
      (twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r)
      (condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_fast m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (β_fast m) (cube4 (twoLoopTorusSide M₁ K m))) x_ax)
    rw [abs_sub_comm] at htri
    have hmdl_pos : 0 ≤ twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r := by
      unfold twoLoopModelRadial; positivity
    rw [abs_of_nonneg hmdl_pos] at htri
    have hmul_tri := mul_le_mul_of_nonneg_left htri hwt_pos.le
    rw [mul_sub] at hmul_tri
    linarith
  -- 5. Refutation of both Root 883 UV-window bundles along β_fast (via hmatch!).
  have hnot_good : ¬ CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_fast := by
    rintro ⟨_, _, _, _, c_AF', Λ', _, mdl', _, _, _, _, _, _, hc_AF', hΛ', _, _, _, _, _,
      _, hmdl_eq', hmatch', _⟩
    exact fastCool_refutes_latticeTwoPointMatch_ssft L_sc F_sc hplaq c_min ℓ_conf hℓ M₁ K
      (fun m ↦ (hZ_dom m).2.2) hc_AF' hΛ' mdl' hmdl_eq' hmatch'
  have hnot_span :
      ¬ CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_fast :=
    fun hspan ↦ hnot_good (uvWindowGoodEvent_of_uvWindowSpanningCutSet L_sc F_sc hβ_top hspan)
  exact ⟨hβ_top, hS5, hnot_S4, hnot_S6, hnot_span, hnot_good⟩
where
  exists_planarSquare_support_point_ssft
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc) (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (s₀ : ℕ) :
      ∃ x₀ : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x₀ i) ≠ 0) ∧
        (3 / 4 : ℝ) * ymFreeUrsell4 (simpleLieDim L_sc)
            (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) ≤
          ymFreeUrsell4 (simpleLieDim L_sc) x₀ := by
    have hex_i : ∀ i : Fin 4, ∃ y : Spacetime4,
        (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i y ≠ 0 := fun i ↦ by
      by_contra hall
      have hfn0 : ((uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i : Spacetime4 → ℂ) =
          fun _ ↦ 0 := funext fun y ↦ by
        by_contra hne; exact hall ⟨y, hne⟩
      have hprops := planarSquareBumpQuadruple4D_props
        (r₀ := uvOctaveScale ℓ_conf s₀ / 20) (ρ := uvOctaveScale ℓ_conf s₀ / 5120)
        (by unfold uvOctaveScale; positivity) (by unfold uvOctaveScale; positivity)
        (by have hp : 0 < uvOctaveScale ℓ_conf s₀ := by unfold uvOctaveScale; positivity
            linarith)
      have hint_pos :
          0 < (∫ v : Spacetime4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i v).re :=
        hprops.2.2.2.2.2.1 i
      rw [hfn0, integral_zero, Complex.zero_re] at hint_pos
      exact lt_irrefl 0 hint_pos
    choose y hy using hex_i
    refine ⟨y, hy, ?_⟩
    have hv := ymFreeUrsell4_uvPlanarSquare_rel_variation L_sc hℓ s₀ hy
    dsimp only at hv
    have h1 := (abs_le.mp hv).1
    change -((1 / 4 : ℝ) * ymFreeUrsell4 (simpleLieDim L_sc)
        (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20))) ≤
      ymFreeUrsell4 (simpleLieDim L_sc) y -
        ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) at h1
    linarith
  fastCool_condCumulant4_le_ssft
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (c_min ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ)
      (hZF_le : canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ≤
        |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m|)
      {ε₀ : ℝ} (hηε : ((m + 2 : ℝ))⁻¹ ≤ ε₀)
      (σ : Fin 4 → Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
      let N_m := twoLoopTorusSide M₁ K m
      let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let β_m := fastCoolSchedule F_sc c_min ℓ_conf M₁ K m
      let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
      |Z_F ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
        (plaqCubeCellField F_sc.wilsonPlaq) σ| ≤ 64 * ((m + 2 : ℝ))⁻¹ := by
    intro N_m Z_F β_m E_m
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos_ssft F_sc
    have hmax_s : ∀ u : G_sc, F_sc.wilsonPlaq u ≤ F_sc.wilsonPlaq 1 :=
      fun u ↦ (le_abs_self _).trans (habs_s u)
    obtain ⟨hη_pos, hη_le_m, hη_q, hβ_ge, htail_m, hcell_m⟩ :=
      fastCool_eta_and_tail_bounds F_sc c_min ℓ_conf M₁ K m
    set Z_min := |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m|
    set η_m := ((m + 2 : ℝ) * (8 * Z_min + 8) ^ (m + 4))⁻¹
    set A_m : Set (Link4D (cube4 N_m) → G_sc) :=
      {U | totalPlaqDeficit4D F_sc.wilsonPlaq U < η_m}
    have hD_cont : Continuous (totalPlaqDeficit4D (N := cube4 N_m) F_sc.wilsonPlaq) := by
      unfold totalPlaqDeficit4D
      exact continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G_sc p))
    have hA_meas : MeasurableSet A_m := (isOpen_lt hD_cont continuous_const).measurableSet
    have hE_meas : MeasurableSet E_m :=
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
    have hAE : A_m ⊆ E_m :=
      (ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax_s hs1_pos
        (le_trans (by positivity) hβ_ge) hη_pos (cube4 N_m)).2.2.2 F_sc (hη_le_m.trans hηε)
    have hAc_eq : A_mᶜ = {U | η_m ≤ totalPlaqDeficit4D F_sc.wilsonPlaq U} := by
      ext U; simp [A_m]
    have hAc_le : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
        (A_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ η_m := by rw [hAc_eq]; exact htail_m
    have hZF_pos : 0 < Z_F := by
      have ha := (twoLoopSpacing_properties hℓ hM₁).1 m
      unfold Z_F canonicalCubeScale; have := F_sc.hc_R_pos; positivity
    -- First bound |1 - condExpectGood4D E_m (plaqCubeCellField z)| <= 6 * η_m!
    have hcond_mean : ∀ z : Site4D (cube4 N_m),
        |1 - condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq z)| ≤ 6 * η_m := fun z ↦ by
      have hPE_pos : 0 < ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
          (E_m.indicator fun _ ↦ (1 : ℝ)) := by
        -- From ymExpect4D_cond_split_bound_ssft or direct: P(A_m) >= 1 - η_m >= 3/4 > 0.
        by_contra hnp
        have hle0 : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun _ ↦ (1 : ℝ)) ≤ 0 := not_lt.mp hnp
        have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β_m (cube4 N_m)
        have hB_cont := continuous_wilsonBoltzmann4D G_sc hs_cont β_m (N := cube4 N_m)
        have h1_int := hB_cont.integrable_of_hasCompactSupport
          (μ := linkHaar4D G_sc (cube4 N_m)) (HasCompactSupport.of_compactSpace _)
        have hPA : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (A_m.indicator fun _ ↦ (1 : ℝ)) +
            ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (A_mᶜ.indicator fun _ ↦ (1 : ℝ)) = 1 := by
          unfold ymExpect4D; rw [← add_div]
          have hiA : Integrable (A_m.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m))
              (linkHaar4D G_sc (cube4 N_m)) := h1_int.indicator hA_meas
          have hiAc : Integrable (A_mᶜ.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m))
              (linkHaar4D G_sc (cube4 N_m)) := h1_int.indicator hA_meas.compl
          have e1 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              A_m.indicator (fun _ ↦ (1 : ℝ)) U) =
              A_m.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m) := by
            funext U; by_cases hU : U ∈ A_m <;> simp [hU]
          have e2 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              A_mᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
              A_mᶜ.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m) := by
            funext U; by_cases hU : U ∈ A_mᶜ <;> simp [hU]
          rw [e1, e2, ← integral_add hiA hiAc]
          have e3 : (fun U ↦ A_m.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m) U +
              A_mᶜ.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m) U) =
              wilsonBoltzmann4D F_sc.wilsonPlaq β_m := by
            funext U; by_cases hU : U ∈ A_m <;> simp [hU]
          rw [e3]; exact div_self hZ_pos.ne'
        have hAE_le : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (A_m.indicator fun _ ↦ (1 : ℝ)) ≤
            ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun _ ↦ (1 : ℝ)) := by
          unfold ymExpect4D; refine div_le_div_of_nonneg_right ?_ hZ_pos.le
          have e1 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              A_m.indicator (fun _ ↦ (1 : ℝ)) U) =
              A_m.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m) := by
            funext U; by_cases hU : U ∈ A_m <;> simp [hU]
          have e2 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              E_m.indicator (fun _ ↦ (1 : ℝ)) U) =
              E_m.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq β_m) := by
            funext U; by_cases hU : U ∈ E_m <;> simp [hU]
          rw [e1, e2]
          exact integral_mono (h1_int.indicator hA_meas) (h1_int.indicator hE_meas) fun U ↦ by
            by_cases hU : U ∈ A_m
            · simp [hU, hAE hU]
            · simp only [Set.indicator_of_notMem hU]
              exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U
        linarith
      have hrew : 1 - condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq z) =
          ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun U ↦ 1 - plaqCubeCellField F_sc.wilsonPlaq z U) /
          ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun _ ↦ (1 : ℝ)) := by
        unfold condExpectGood4D
        have h1_div : (1 : ℝ) =
            ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) (E_m.indicator fun _ ↦ (1 : ℝ)) /
              ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) (E_m.indicator fun _ ↦ (1 : ℝ)) :=
          (div_self hPE_pos.ne').symm
        nth_rw 1 [h1_div]; rw [← sub_div]
        congr 1; unfold ymExpect4D; rw [← sub_div]; congr 1
        have hB_cont := continuous_wilsonBoltzmann4D G_sc hs_cont β_m (N := cube4 N_m)
        have hi1 : Integrable
            (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              E_m.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G_sc (cube4 N_m)) := by
          have e1 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              E_m.indicator (fun _ ↦ (1 : ℝ)) U) =
              E_m.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U * 1) := by
            funext U; by_cases hU : U ∈ E_m <;> simp [hU]
          rw [e1]
          exact ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator hE_meas
        have hi2 : Integrable
            (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              E_m.indicator (plaqCubeCellField F_sc.wilsonPlaq z) U)
            (linkHaar4D G_sc (cube4 N_m)) := by
          have e2 : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
              E_m.indicator (plaqCubeCellField F_sc.wilsonPlaq z) U) =
              E_m.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m U *
                plaqCubeCellField F_sc.wilsonPlaq z U) := by
            funext U; by_cases hU : U ∈ E_m <;> simp [hU]
          rw [e2]
          exact ((hB_cont.mul
            (continuous_plaqCubeCellField hs_cont z)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator hE_meas
        rw [← integral_sub hi1 hi2]
        exact integral_congr_ae (Eventually.of_forall fun U ↦ by
          by_cases hU : U ∈ E_m <;> simp [hU, mul_sub])
      rw [hrew]
      have hcell_p := (ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax_s hs1_pos
        (le_trans (by positivity) hβ_ge) hη_pos (cube4 N_m)).2.2.1
      have hs1_ge1 : (1 : ℝ) ≤ F_sc.wilsonPlaq 1 := by
        have hud : (d_sc : ℝ) - F_sc.wilsonPlaq 1 =
            unitaryDefect (repToUnitaryHom F_sc.rep 1) := rfl
        rw [map_one] at hud
        have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d_sc) ℂ)
        change unitaryDefect (1 : Matrix.unitaryGroup (Fin d_sc) ℂ) =
          (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d_sc) (Fin d_sc) ℂ) - 1) ^ 2 at h0
        rw [sub_self, frobNorm_zero] at h0
        have hd2 : (2 : ℝ) ≤ (d_sc : ℝ) := by exact_mod_cast F_sc.two_le_dim
        linarith
      have hbd := ymExpect4D_cond_split_bound_ssft hs_cont β_m (cube4 N_m)
        hE_meas hA_meas hAE (hη_q.trans (by norm_num)) hAc_le
        (f := fun U ↦ 1 - plaqCubeCellField F_sc.wilsonPlaq z U)
        (continuous_const.sub (continuous_plaqCubeCellField hs_cont z))
        hη_pos.le (by norm_num : (0 : ℝ) ≤ 2)
        (fun U hUA ↦ by
          have hp := hcell_p U hUA z
          rw [abs_of_nonneg hp.1]
          exact hp.2.trans (div_le_of_le_mul₀ hs1_pos.le hη_pos.le (by nlinarith)))
        (fun U ↦ by
          have hb := abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos z U
          calc |1 - plaqCubeCellField F_sc.wilsonPlaq z U|
              ≤ |(1 : ℝ)| + |plaqCubeCellField F_sc.wilsonPlaq z U| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith [hb]
            _ = 2 := by norm_num)
      linarith
    -- Thus for every z, centered conditional deviation psi z U := phi z U - condMean z satisfies
    -- |psi z U| <= 7 * η_m on A_m, and |psi z U| <= 2 everywhere!
    let ψ : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ := fun z U ↦
      plaqCubeCellField F_sc.wilsonPlaq z U -
        condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq z)
    have hψ_lo : ∀ z : Site4D (cube4 N_m), ∀ U ∈ A_m, |ψ z U| ≤ 7 * η_m := fun z U hUA ↦ by
      have hp := (ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax_s hs1_pos
        (le_trans (by positivity) hβ_ge) hη_pos (cube4 N_m)).2.2.1 U hUA z
      have hs1_ge1 : (1 : ℝ) ≤ F_sc.wilsonPlaq 1 := by
        have hud : (d_sc : ℝ) - F_sc.wilsonPlaq 1 =
            unitaryDefect (repToUnitaryHom F_sc.rep 1) := rfl
        rw [map_one] at hud
        have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d_sc) ℂ)
        change unitaryDefect (1 : Matrix.unitaryGroup (Fin d_sc) ℂ) =
          (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d_sc) (Fin d_sc) ℂ) - 1) ^ 2 at h0
        rw [sub_self, frobNorm_zero] at h0
        have hd2 : (2 : ℝ) ≤ (d_sc : ℝ) := by exact_mod_cast F_sc.two_le_dim
        linarith
      have h1z : |1 - plaqCubeCellField F_sc.wilsonPlaq z U| ≤ η_m := by
        rw [abs_of_nonneg hp.1]
        exact hp.2.trans (div_le_of_le_mul₀ hs1_pos.le hη_pos.le (by nlinarith))
      have hcm := hcond_mean z
      have htri := abs_sub_le (plaqCubeCellField F_sc.wilsonPlaq z U) 1
        (condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq z))
      rw [abs_sub_comm (plaqCubeCellField F_sc.wilsonPlaq z U) 1] at htri
      dsimp [ψ]; linarith
    have hψ_hi : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc), |ψ z U| ≤ 2 :=
      fun z U ↦ by
      have hb := abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos z U
      have hcm_bd : |condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq z)| ≤ 1 := by
        unfold condExpectGood4D
        have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β_m (cube4 N_m)
        have hB_cont := continuous_wilsonBoltzmann4D G_sc hs_cont β_m (N := cube4 N_m)
        have hB_nn : ∀ V : Link4D (cube4 N_m) → G_sc,
            0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V := fun _ ↦ (Real.exp_pos _).le
        have hden_nn : 0 ≤ ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun _ ↦ (1 : ℝ)) := by
          unfold ymExpect4D
          exact div_nonneg (integral_nonneg fun V ↦ mul_nonneg (hB_nn V)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)) hZ_pos.le
        by_cases hden0 : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun _ ↦ (1 : ℝ)) = 0
        · rw [hden0, div_zero, abs_zero]; exact zero_le_one
        · have hden_pos : 0 < ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
              (E_m.indicator fun _ ↦ (1 : ℝ)) := lt_of_le_of_ne hden_nn (Ne.symm hden0)
          rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
          unfold ymExpect4D
          rw [abs_div, abs_of_pos hZ_pos]
          refine div_le_div_of_nonneg_right ?_ hZ_pos.le
          have hi1 : Integrable
              (fun V ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V *
                E_m.indicator (plaqCubeCellField F_sc.wilsonPlaq z) V)
              (linkHaar4D G_sc (cube4 N_m)) := by
            have e1 : (fun V ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V *
                E_m.indicator (plaqCubeCellField F_sc.wilsonPlaq z) V) =
                E_m.indicator (fun V ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V *
                  plaqCubeCellField F_sc.wilsonPlaq z V) := by
              funext V; by_cases hV : V ∈ E_m <;> simp [hV]
            rw [e1]
            exact ((hB_cont.mul
              (continuous_plaqCubeCellField hs_cont z)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hE_meas
          have hi2 : Integrable
              (fun V ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V *
                E_m.indicator (fun _ ↦ (1 : ℝ)) V) (linkHaar4D G_sc (cube4 N_m)) := by
            have e2 : (fun V ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V *
                E_m.indicator (fun _ ↦ (1 : ℝ)) V) =
                E_m.indicator (fun V ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β_m V * 1) := by
              funext V; by_cases hV : V ∈ E_m <;> simp [hV]
            rw [e2]
            exact ((hB_cont.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hE_meas
          exact abs_integral_le_integral_abs.trans (integral_mono hi1.abs hi2 fun V ↦ by
            by_cases hV : V ∈ E_m
            · simp only [Set.indicator_of_mem hV, abs_mul, abs_of_nonneg (hB_nn V), mul_one]
              exact (mul_le_mul_of_nonneg_left
                (abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos z V) (hB_nn V)).trans
                (le_of_eq (mul_one _))
            · simp [hV])
      dsimp [ψ]
      calc |plaqCubeCellField F_sc.wilsonPlaq z U -
              condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
                (plaqCubeCellField F_sc.wilsonPlaq z)|
          ≤ |plaqCubeCellField F_sc.wilsonPlaq z U| +
              |condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
                (plaqCubeCellField F_sc.wilsonPlaq z)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hb hcm_bd
        _ = 2 := by norm_num
    -- Bound 4-point conditional moment and each 2-point conditional covariance!
    have h7η_le1 : 7 * η_m ≤ 1 := by
      have hbase_ge8 : (8 : ℝ) ≤ (8 * Z_min + 8) ^ (m + 4) := by
        calc (8 : ℝ) = 8 ^ 1 := (pow_one 8).symm
          _ ≤ 8 ^ (m + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (8 * Z_min + 8) ^ (m + 4) :=
              pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg (canonicalCubeScale c_min
                (twoLoopSpacing ℓ_conf M₁) m)]) (m + 4)
      have hm2 : (2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have hη_le16 : η_m ≤ 1 / 16 := by
        dsimp [η_m]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        norm_num; nlinarith
      linarith
    have h4pt_bd : |condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
        (fun U ↦ ∏ i : Fin 4, ψ (σ i) U)| ≤ 48 * η_m := by
      have hbd := ymExpect4D_cond_split_bound_ssft hs_cont β_m (cube4 N_m)
        hE_meas hA_meas hAE (hη_q.trans (by norm_num)) hAc_le
        (f := fun U ↦ ∏ i : Fin 4, ψ (σ i) U)
        (continuous_finsetProd _ fun i _ ↦
          (continuous_plaqCubeCellField hs_cont _).sub continuous_const)
        (by positivity : 0 ≤ 7 * η_m) (by norm_num : (0 : ℝ) ≤ 16)
        (fun U hUA ↦ by
          rw [Finset.abs_prod]
          calc (∏ i : Fin 4, |ψ (σ i) U|)
              ≤ ∏ _i : Fin 4, (7 * η_m) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hψ_lo _ U hUA
            _ = (7 * η_m) ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ (7 * η_m) ^ 1 := pow_le_pow_of_le_one (by positivity) h7η_le1 (by decide)
            _ = 7 * η_m := pow_one _)
        (fun U ↦ by
          rw [Finset.abs_prod]
          calc (∏ i : Fin 4, |ψ (σ i) U|)
              ≤ ∏ _i : Fin 4, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hψ_hi _ U
            _ = 16 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num)
      unfold condExpectGood4D
      dsimp only [ψ] at hbd ⊢
      linarith
    have h2pt_bd : ∀ x₀ x₁ : Site4D (cube4 N_m),
        |condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) x₀ x₁| ≤ 22 * η_m ∧
        |condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) x₀ x₁| ≤ 1 := fun x₀ x₁ ↦ by
      have h1 := ymExpect4D_cond_split_bound_ssft hs_cont β_m (cube4 N_m)
        hE_meas hA_meas hAE (hη_q.trans (by norm_num)) hAc_le
        (f := fun U ↦ ψ x₀ U * ψ x₁ U)
        (((continuous_plaqCubeCellField hs_cont x₀).sub continuous_const).mul
          ((continuous_plaqCubeCellField hs_cont x₁).sub continuous_const))
        (by positivity : 0 ≤ 7 * η_m) (by norm_num : (0 : ℝ) ≤ 4)
        (fun U hUA ↦ by
          rw [abs_mul]
          calc |ψ x₀ U| * |ψ x₁ U| ≤ (7 * η_m) * 1 :=
                mul_le_mul (hψ_lo x₀ U hUA) ((hψ_lo x₁ U hUA).trans h7η_le1)
                  (abs_nonneg _) (by positivity)
            _ = 7 * η_m := mul_one _)
        (fun U ↦ by
          rw [abs_mul]
          have hm := mul_le_mul (hψ_hi x₀ U) (hψ_hi x₁ U) (abs_nonneg _) (by norm_num)
          linarith)
      have hη_le32 : η_m ≤ 1 / 32 := by
        have h8_4 : (4096 : ℝ) ≤ (8 * Z_min + 8) ^ (m + 4) := by
          calc (4096 : ℝ) = 8 ^ 4 := by norm_num
            _ ≤ 8 ^ (m + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ (8 * Z_min + 8) ^ (m + 4) :=
                pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg (canonicalCubeScale c_min
                  (twoLoopSpacing ℓ_conf M₁) m)]) (m + 4)
        have hm2 : (2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        dsimp [η_m]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        norm_num; nlinarith
      have h1_le1 : 22 * η_m ≤ 1 := by linarith
      have hb22 : |condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) x₀ x₁| ≤ 22 * η_m := by
        change |ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun U ↦ ψ x₀ U * ψ x₁ U) /
          ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
            (E_m.indicator fun _ ↦ (1 : ℝ))| ≤ 22 * η_m
        linarith
      exact ⟨hb22, hb22.trans h1_le1⟩
    have hcum_bd : |condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
        (plaqCubeCellField F_sc.wilsonPlaq) σ| ≤ 114 * η_m := by
      unfold condSiteCumulant4Good4D
      have p1 : |condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 1) *
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 2) (σ 3)| ≤ 22 * η_m := by
        rw [abs_mul]
        calc _ ≤ (22 * η_m) * 1 := mul_le_mul (h2pt_bd _ _).1 (h2pt_bd _ _).2
              (abs_nonneg _) (by positivity)
          _ = 22 * η_m := mul_one _
      have p2 : |condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 2) *
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 1) (σ 3)| ≤ 22 * η_m := by
        rw [abs_mul]
        calc _ ≤ (22 * η_m) * 1 := mul_le_mul (h2pt_bd _ _).1 (h2pt_bd _ _).2
              (abs_nonneg _) (by positivity)
          _ = 22 * η_m := mul_one _
      have p3 : |condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 3) *
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 1) (σ 2)| ≤ 22 * η_m := by
        rw [abs_mul]
        calc _ ≤ (22 * η_m) * 1 := mul_le_mul (h2pt_bd _ _).1 (h2pt_bd _ _).2
              (abs_nonneg _) (by positivity)
          _ = 22 * η_m := mul_one _
      have t1 := abs_sub
        (condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (fun U ↦ ∏ i : Fin 4, ψ (σ i) U) -
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 1) *
            condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
              (plaqCubeCellField F_sc.wilsonPlaq) (σ 2) (σ 3) -
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 2) *
            condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
              (plaqCubeCellField F_sc.wilsonPlaq) (σ 1) (σ 3))
        (condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 3) *
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) (σ 1) (σ 2))
      have t2 := abs_sub
        (condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (fun U ↦ ∏ i : Fin 4, ψ (σ i) U) -
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 1) *
            condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
              (plaqCubeCellField F_sc.wilsonPlaq) (σ 2) (σ 3))
        (condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 2) *
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) (σ 1) (σ 3))
      have t3 := abs_sub
        (condExpectGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (fun U ↦ ∏ i : Fin 4, ψ (σ i) U))
        (condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
          (plaqCubeCellField F_sc.wilsonPlaq) (σ 0) (σ 1) *
          condSiteCovGood4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) (σ 2) (σ 3))
      dsimp [ψ] at h4pt_bd t1 t2 t3
      linarith
    rw [abs_mul, abs_of_pos (pow_pos hZF_pos 4)]
    have hZ4_114 : 114 * Z_F ^ 4 ≤ 64 * (8 * Z_min + 8) ^ (m + 4) := by
      have h1 : 114 * Z_F ^ 4 ≤ 64 * (8 * Z_min + 8) ^ 4 := by
        have hle : Z_F ^ 4 ≤ Z_min ^ 4 := pow_le_pow_left₀ hZF_pos.le hZF_le 4
        have h8 : (8 : ℝ) ^ 4 * Z_min ^ 4 ≤ (8 * Z_min + 8) ^ 4 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith [abs_nonneg (canonicalCubeScale c_min
            (twoLoopSpacing ℓ_conf M₁) m)]) (by linarith) 4
        nlinarith [pow_nonneg (abs_nonneg (canonicalCubeScale c_min
          (twoLoopSpacing ℓ_conf M₁) m)) 4]
      have h2 : (8 * Z_min + 8) ^ 4 ≤ (8 * Z_min + 8) ^ (m + 4) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg (canonicalCubeScale c_min
          (twoLoopSpacing ℓ_conf M₁) m)]) (by omega)
      nlinarith
    calc Z_F ^ 4 * |condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m) E_m
            (plaqCubeCellField F_sc.wilsonPlaq) σ|
        ≤ Z_F ^ 4 * (114 * η_m) := mul_le_mul_of_nonneg_left hcum_bd (pow_pos hZF_pos 4).le
      _ = (114 * Z_F ^ 4) * η_m := by ring
      _ ≤ (64 * (8 * Z_min + 8) ^ (m + 4)) * η_m :=
          mul_le_mul_of_nonneg_right hZ4_114 hη_pos.le
      _ = 64 * ((m + 2 : ℝ))⁻¹ := by
          dsimp only [η_m]
          have hne : (8 * Z_min + 8) ^ (m + 4) ≠ 0 := by
            have h8 : (0 : ℝ) < 8 * Z_min + 8 := by
              linarith [abs_nonneg (canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m)]
            positivity
          rw [mul_assoc, mul_comm (m + 2 : ℝ), mul_inv, mul_inv_cancel_left₀ hne]
  fastCool_condCorr2_le_ssft
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
      (c_min ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ)
      (hZL_le : canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m ≤
        |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m|)
      {ε₀ : ℝ} (hηε : ((m + 2 : ℝ))⁻¹ ≤ ε₀) (x : SpacetimeN 2) :
      let N_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let Z_L := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
      let β_m := fastCoolSchedule F_sc c_min ℓ_conf M₁ K m
      let φ_m := rescaledCubeField L_sc.carrier Z_L β_m (cube4 N_m)
      let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
      |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq β_m (cube4 N_m) a_m E_m φ_m x| ≤
        4 * ((m + 2 : ℝ))⁻¹ := by
    intro N_m a_m Z_L β_m φ_m E_m
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    obtain ⟨habs_s, hs1_pos⟩ := faithful_wilsonPlaq_abs_and_one_pos_ssft F_sc
    have hmax_s : ∀ u : G_sc, F_sc.wilsonPlaq u ≤ F_sc.wilsonPlaq 1 :=
      fun u ↦ (le_abs_self _).trans (habs_s u)
    obtain ⟨hη_pos, hη_le_m, hη_q, hβ_ge, htail_m, hcell_m⟩ :=
      fastCool_eta_and_tail_bounds F_sc c_min ℓ_conf M₁ K m
    set Z_min := |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m|
    set η_m := ((m + 2 : ℝ) * (8 * Z_min + 8) ^ (m + 4))⁻¹
    set A_m : Set (Link4D (cube4 N_m) → G_sc) :=
      {U | totalPlaqDeficit4D F_sc.wilsonPlaq U < η_m}
    have hD_cont : Continuous (totalPlaqDeficit4D (N := cube4 N_m) F_sc.wilsonPlaq) := by
      unfold totalPlaqDeficit4D
      exact continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G_sc p))
    have hA_meas : MeasurableSet A_m := (isOpen_lt hD_cont continuous_const).measurableSet
    have hE_meas : MeasurableSet E_m :=
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
    have hAE : A_m ⊆ E_m :=
      (ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch hs_cont hmax_s hs1_pos
        (le_trans (by positivity) hβ_ge) hη_pos (cube4 N_m)).2.2.2 F_sc (hη_le_m.trans hηε)
    have hAc_eq : A_mᶜ = {U | η_m ≤ totalPlaqDeficit4D F_sc.wilsonPlaq U} := by
      ext U; simp [A_m]
    have hAc_le : ymExpect4D G_sc F_sc.wilsonPlaq β_m (cube4 N_m)
        (A_mᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ η_m := by rw [hAc_eq]; exact htail_m
    have hZL_pos : 0 < Z_L := by
      have ha := (twoLoopSpacing_properties hℓ hM₁).1 m
      have hk := killingRatio_pos L_sc
      unfold Z_L canonicalCubeScale; positivity
    have hφ_eq : ∀ z : Site4D (cube4 N_m),
        φ_m z = fun U ↦ Z_L * (plaqCubeCellField F_sc.wilsonPlaq z U -
          fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)) := by
      intro z; dsimp [φ_m]; unfold rescaledCubeField aff; simp only [hplaq]
    set f_x : (Link4D (cube4 N_m) → G_sc) → ℝ :=
      fun U ↦ ∏ i : Fin 2, φ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x i)) U
    have hf_cont : Continuous f_x :=
      continuous_finsetProd _ fun i _ ↦ by
        rw [hφ_eq]
        exact continuous_const.mul
          ((continuous_plaqCubeCellField hs_cont _).sub continuous_const)
    have hφ_lo : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
        U ∈ A_m → |φ_m z U| ≤ ((m + 2 : ℝ))⁻¹ := fun z U hUA ↦ by
      rw [hφ_eq z, abs_mul, abs_of_pos hZL_pos]
      have hc := (hcell_m z).1 U hUA
      have hpow1 : 8 * Z_min + 8 ≤ (8 * Z_min + 8) ^ (m + 4) := by
        calc (8 * Z_min + 8) = (8 * Z_min + 8) ^ 1 := (pow_one _).symm
          _ ≤ (8 * Z_min + 8) ^ (m + 4) :=
              pow_le_pow_right₀ (by linarith [abs_nonneg (canonicalCubeScale c_min
                (twoLoopSpacing ℓ_conf M₁) m)]) (by omega)
      calc Z_L * |plaqCubeCellField F_sc.wilsonPlaq z U -
              fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq)|
          ≤ Z_min * (4 * η_m) := mul_le_mul hZL_le hc (abs_nonneg _) (abs_nonneg _)
        _ ≤ (8 * Z_min + 8) ^ (m + 4) * η_m :=
            (by nlinarith [hη_pos.le, abs_nonneg (canonicalCubeScale c_min
              (twoLoopSpacing ℓ_conf M₁) m)] : Z_min * (4 * η_m) ≤ (8 * Z_min + 8) * η_m).trans
              (mul_le_mul_of_nonneg_right hpow1 hη_pos.le)
        _ = ((m + 2 : ℝ))⁻¹ := by
            dsimp only [η_m]
            have hne : (8 * Z_min + 8) ^ (m + 4) ≠ 0 := by
              have h8 : (0 : ℝ) < 8 * Z_min + 8 := by
                linarith [abs_nonneg (canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m)]
              positivity
            rw [mul_comm (m + 2 : ℝ), mul_inv, mul_inv_cancel_left₀ hne]
    have hinv_le1 : ((m + 2 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 2))
    have hbd := ymExpect4D_cond_split_bound_ssft hs_cont β_m (cube4 N_m)
      hE_meas hA_meas hAE (hη_q.trans (by norm_num)) hAc_le hf_cont
      (by positivity : 0 ≤ ((m + 2 : ℝ))⁻¹) (by positivity : 0 ≤ (8 * Z_min + 8) ^ (m + 4))
      (fun U hUA ↦ by
        dsimp [f_x]; rw [Fin.prod_univ_two, abs_mul]
        calc |φ_m _ U| * |φ_m _ U|
            ≤ ((m + 2 : ℝ))⁻¹ * 1 := mul_le_mul (hφ_lo _ U hUA) ((hφ_lo _ U hUA).trans hinv_le1)
                (abs_nonneg _) (by positivity)
          _ = ((m + 2 : ℝ))⁻¹ := mul_one _)
      (fun U ↦ by
        dsimp [f_x]; rw [Fin.prod_univ_two, abs_mul]
        have hhi : ∀ z : Site4D (cube4 N_m), |φ_m z U| ≤ 8 * Z_min + 8 := fun z ↦ by
          rw [hφ_eq z, abs_mul, abs_of_pos hZL_pos]
          have hm := mul_le_mul hZL_le ((hcell_m z).2 U) (abs_nonneg _) (abs_nonneg _)
          linarith [abs_nonneg (canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m)]
        calc |φ_m _ U| * |φ_m _ U|
            ≤ (8 * Z_min + 8) ^ 2 := by
              rw [sq]
              exact mul_le_mul (hhi _) (hhi _) (abs_nonneg _)
                (by linarith [abs_nonneg (canonicalCubeScale c_min
                  (twoLoopSpacing ℓ_conf M₁) m)])
          _ ≤ (8 * Z_min + 8) ^ (m + 4) :=
              pow_le_pow_right₀ (by linarith [abs_nonneg (canonicalCubeScale c_min
                (twoLoopSpacing ℓ_conf M₁) m)]) (by omega))
    have hprod_η : (8 * Z_min + 8) ^ (m + 4) * η_m = ((m + 2 : ℝ))⁻¹ := by
      dsimp only [η_m]
      have hne : (8 * Z_min + 8) ^ (m + 4) ≠ 0 := by
        have h8 : (0 : ℝ) < 8 * Z_min + 8 := by
          linarith [abs_nonneg (canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m)]
        positivity
      rw [mul_comm (m + 2 : ℝ), mul_inv, mul_inv_cancel_left₀ hne]
    unfold condSiteCorr2Match4D condExpectMatch4D
    rw [← hplaq]
    rw [hprod_η] at hbd
    exact hbd.trans (by linarith)
  fastCool_refutes_latticeTwoPointMatch_ssft
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
      (c_min ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
      (hZL_le : ∀ m : ℕ, canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m ≤
        |canonicalCubeScale c_min (twoLoopSpacing ℓ_conf M₁) m|)
      {c_AF' Λ' : ℝ} (hc_AF' : 0 < c_AF') (hΛ' : 0 < Λ') (mdl' : ℝ → ℝ)
      (hmdl_eq' : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        mdl' r = twoLoopModelRadial c_AF' (twoLoopRatio4D G_sc L_sc) Λ' r)
      (hmatch' : LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
        (twoLoopSpacing ℓ_conf M₁) (fastCoolSchedule F_sc c_min ℓ_conf M₁ K)
        (fun m ↦ rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m)))
        (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ') mdl') : False := by
    obtain ⟨r₀, hr₀, hr_m⟩ := hmatch' (c_AF' / 2) (half_pos hc_AF')
    obtain ⟨ρ, hρ, hρ_eq⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmdl_eq')
    set r : ℝ := min r₀ (min (ρ / 2) (Real.exp (-2) / Λ'))
    have hr_pos : 0 < r := lt_min hr₀ (lt_min (half_pos hρ) (div_pos (Real.exp_pos (-2)) hΛ'))
    have hr_le : r ≤ r₀ := min_le_left _ _
    have hr_lt_ρ : dist r 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      have h1 : r ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hmdl_r : mdl' r = twoLoopModelRadial c_AF' (twoLoopRatio4D G_sc L_sc) Λ' r :=
      hρ_eq hr_lt_ρ hr_pos
    have hΛr_le : Λ' * r ≤ Real.exp (-2) := by
      have h1 : r ≤ Real.exp (-2) / Λ' := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : r * Λ' ≤ Real.exp (-2) := (le_div_iff₀ hΛ').mp h1
      linarith
    have hu_ge2 : 2 ≤ Real.log (1 / (Λ' * r)) := by
      have hinv : Real.exp 2 ≤ 1 / (Λ' * r) := by
        rw [le_div_iff₀ (mul_pos hΛ' hr_pos)]
        calc Real.exp 2 * (Λ' * r) ≤ Real.exp 2 * Real.exp (-2) :=
              mul_le_mul_of_nonneg_left hΛr_le (Real.exp_pos 2).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hlg := Real.log_le_log (Real.exp_pos 2) hinv
      rwa [Real.log_exp 2] at hlg
    have hκ_eq : twoLoopRatio4D G_sc L_sc = 51 / 121 := twoLoopRatio4D_eq G_sc L_sc
    have hℓ_ge2 : 2 ≤ twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ' r := by
      unfold twoLoopLog; rw [hκ_eq]
      have hlu : 0 ≤ Real.log (Real.log (1 / (Λ' * r))) := Real.log_nonneg (by linarith)
      linarith
    set wt_r : ℝ := twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ' r
    have hwt_mdl_ge : 2 * c_AF' ≤
        wt_r * twoLoopModelRadial c_AF' (twoLoopRatio4D G_sc L_sc) Λ' r := by
      dsimp [wt_r]; unfold twoLoopMatchWeight twoLoopModelRadial
      have hℓ_pos : 0 < twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ' r := by linarith
      have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
      have hrew : r ^ 8 * |twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ' r| ^ 3 *
          (c_AF' / (r ^ 8 * (Real.log (1 / (Λ' * r)) +
            twoLoopRatio4D G_sc L_sc * Real.log (Real.log (1 / (Λ' * r)))) ^ 2)) =
          c_AF' * twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ' r := by
        rw [abs_of_pos hℓ_pos]; unfold twoLoopLog; field_simp [hr8_ne]
      rw [hrew]; nlinarith
    have hwt_pos : 0 < wt_r := by
      dsimp [wt_r]; unfold twoLoopMatchWeight
      have hℓ_pos : 0 < |twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ' r| := abs_pos.mpr (by linarith)
      positivity
    set δ : ℝ := r / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have h4δ : 4 * δ ≤ r := by dsimp [δ]; linarith
    let x_ax : SpacetimeN 2 := ![0, ![r, 0, 0, 0]]
    have hx0 : euclidNormSq4 (x_ax 0) ≤ δ ^ 2 := by
      change euclidNormSq4 0 ≤ δ ^ 2
      rw [euclidNormSq4_eq]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    have hx1 : euclidNormSq4 (x_ax 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 := by
      change euclidNormSq4 ((![r, 0, 0, 0] : Spacetime4) - ![r, 0, 0, 0]) ≤ δ ^ 2
      rw [sub_self, euclidNormSq4_eq]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    have hdx_eq : euclidNorm4 (x_ax 0 - x_ax 1) = r := by
      change euclidNorm4 (0 - (![r, 0, 0, 0] : Spacetime4)) = r
      unfold euclidNorm4; rw [euclidNormSq4_eq]; simp [Real.sqrt_sq hr_pos.le]
    -- Unconditional siteCorr 2 is bounded via condSiteCorr2Match4D at E = Set.univ (or ε₀ = 1
    -- plus excision!). Wait: at E = Set.univ, siteCorr 2 == condSiteCorr2Match4D Set.univ!
    -- Even simpler: use fastCool_condCorr2_le_ssft at ε₀ = 1 PLUS spanningCutSet excision!
    have hinv_m_zero : Tendsto (fun m : ℕ ↦ ((m + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsite_ub : ∀ m : ℕ,
        |siteCorr L_sc.carrier.wilsonPlaq (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
            (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m)))
          2 x_ax| ≤ 4 * ((m + 2 : ℝ))⁻¹ := fun m ↦ by
      have huniv : spanningCutSetGoodEvent4D F_sc (2 * (d_sc : ℝ) + 1)
          (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m) = Set.univ := by
        ext U
        simp only [Set.mem_univ, iff_true]
        change ¬ ∃ γ, IsSpanningRoughPath4D F_sc (2 * (d_sc : ℝ) + 1)
          (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m) U γ
        rintro ⟨γ, hne, _, hmem, _, _⟩
        rcases (hmem (γ.head hne) (List.head_mem hne)).1 with ⟨pl, hpl⟩
        obtain ⟨habs_s, _⟩ := faithful_wilsonPlaq_abs_and_one_pos_ssft F_sc
        have h1_F : F_sc.wilsonPlaq 1 = (d_sc : ℝ) := by
          have hud : (d_sc : ℝ) - F_sc.wilsonPlaq 1 =
              unitaryDefect (repToUnitaryHom F_sc.rep 1) := rfl
          rw [map_one] at hud
          have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d_sc) ℂ)
          change unitaryDefect (1 : Matrix.unitaryGroup (Fin d_sc) ℂ) =
            (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d_sc) (Fin d_sc) ℂ) - 1) ^ 2 at h0
          rw [sub_self, frobNorm_zero] at h0; linarith
        have hb := habs_s (plaquetteHolonomy4D U (γ.head hne, pl))
        rw [h1_F] at hb
        have hlo := (abs_le.mp hb).1
        linarith
      have hcond_eq : siteCorr L_sc.carrier.wilsonPlaq
          (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
            (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m)))
          2 x_ax =
        condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq
          (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (spanningCutSetGoodEvent4D F_sc (2 * (d_sc : ℝ) + 1)
            (twoLoopTorusSide M₁ K m) (dyadicConfBase M₁ m))
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
            (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m)))
          x_ax := by
        unfold condSiteCorr2Match4D condExpectMatch4D siteCorr siteCorrSites
        rw [huniv, Set.indicator_univ, Set.indicator_univ,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc
            L_sc.carrier.continuous_wilsonPlaq _ _ 1, div_one]
      rw [hcond_eq]
      have hηε : ((m + 2 : ℝ))⁻¹ ≤ 2 * (d_sc : ℝ) + 1 := by
        have h1 : ((m + 2 : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 2))
        linarith
      exact fastCool_condCorr2_le_ssft L_sc F_sc hplaq c_min ℓ_conf hℓ M₁ K m
        (hZL_le m) hηε x_ax
    have hcorr_zero : Tendsto (fun m : ℕ ↦ wt_r * (4 * ((m + 2 : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hinv_m_zero.const_mul 4).const_mul wt_r
    obtain ⟨m, hm_match, hm_small⟩ :=
      ((hr_m r hr_pos hr_le hδ_pos h4δ).and
        (hcorr_zero.eventually (Iio_mem_nhds hc_AF'))).exists
    have hm1 := hm_match x_ax hx0 hx1
    rw [hdx_eq, hmdl_r] at hm1
    have hwt_lt : wt_r * |siteCorr L_sc.carrier.wilsonPlaq
        (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ_conf M₁ m)
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m)))
        2 x_ax| < c_AF' :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hsite_ub m) hwt_pos.le) hm_small
    have htri := abs_sub_abs_le_abs_sub
      (twoLoopModelRadial c_AF' (twoLoopRatio4D G_sc L_sc) Λ' r)
      (siteCorr L_sc.carrier.wilsonPlaq (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m)
        (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          (fastCoolSchedule F_sc c_min ℓ_conf M₁ K m) (cube4 (twoLoopTorusSide M₁ K m)))
        2 x_ax)
    rw [abs_sub_comm] at htri
    have hmdl_pos : 0 ≤ twoLoopModelRadial c_AF' (twoLoopRatio4D G_sc L_sc) Λ' r := by
      unfold twoLoopModelRadial; positivity
    rw [abs_of_nonneg hmdl_pos] at htri
    have hmul_tri := mul_le_mul_of_nonneg_left htri hwt_pos.le
    rw [mul_sub] at hmul_tri
    linarith

/-- **`SSFT2` (`condSiteCorrSitesMid4D_torusPeriod_wrap_and_constK_collision`).**
    Unconditional (`0`-`Hyp`) `ZMod` periodic-wrap identity and constant-`K` (`K = 0`) Euclidean
    distance collision on `condSiteCorrSitesMid4D`:
    1. Shifting any integer midpoint coordinate `n i μ` by an integer multiple of `N μ` leaves
       `condSiteCorrSitesMid4D` unchanged at every coupling `β` and good event `E`;
    2. When `K = fun _ ↦ 0` (`twoLoopTorusSide M₁ (fun _ ↦ 0) m * twoLoopSpacing ℓ_conf M₁ m =
       2 * ℓ_conf`), for every `2 ≤ m` (`M₁ ≥ 1`), the quarter-torus near pair at
       `-(2 ^ (m - 1) * M₁)` and the three-quarter-torus wrapped pair at `3 * (2 ^ (m - 1) * M₁)`
       have identical `condSiteCorrSitesMid4D` at every coupling `β`, while their Euclidean squared
       distances are `(ℓ_conf / 2) ^ 2` (`(1 / 4)` of the torus side) vs `(3 * ℓ_conf / 2) ^ 2`
       (`(3 / 4)` of the torus side) with Coulomb inverse-eighth-power ratio `3 ^ 8 = 6561`. -/
theorem condSiteCorrSitesMid4D_torusPeriod_wrap_and_constK_collision :
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ)
      (k : ℕ) (n : Fin k → Fin 4 → ℤ) (w : Fin k → Fin 4 → ℤ),
      condSiteCorrSitesMid4D G s β N E φ k
          (fun i ↦ idxSite N (fun μ ↦ n i μ + w i μ * (N μ : ℤ))) =
        condSiteCorrSitesMid4D G s β N E φ k (fun i ↦ idxSite N (n i))) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ (M₁ : ℕ) [NeZero M₁] {m : ℕ}, 2 ≤ m →
      let N_m := twoLoopTorusSide M₁ (fun _ ↦ 0) m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let q_m : ℤ := (2 ^ (m - 1) * M₁ : ℕ)
      let n_near : Fin 2 → Fin 4 → ℤ := ![0, ![-q_m, 0, 0, 0]]
      let n_wrap : Fin 2 → Fin 4 → ℤ := ![0, ![3 * q_m, 0, 0, 0]]
      (fun i : Fin 2 ↦ idxSite (cube4 N_m) (n_wrap i)) =
        (fun i : Fin 2 ↦ idxSite (cube4 N_m) (n_near i)) ∧
      euclidNormSq4 (gridMidpointN a_m 2 n_near 1 - gridMidpointN a_m 2 n_near 0) =
        (ℓ_conf / 2) ^ 2 ∧
      euclidNormSq4 (gridMidpointN a_m 2 n_wrap 1 - gridMidpointN a_m 2 n_wrap 0) =
        (3 * ℓ_conf / 2) ^ 2 ∧
      (1 / ((ℓ_conf / 2) ^ 2) ^ 4) = 6561 * (1 / ((3 * ℓ_conf / 2) ^ 2) ^ 4)) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ s β N _ E φ k n w
    have hsite : (fun i : Fin k ↦ idxSite N (fun μ ↦ n i μ + w i μ * (N μ : ℤ))) =
        (fun i : Fin k ↦ idxSite N (n i)) := by
      funext i μ
      change ((n i μ + w i μ * (N μ : ℤ) : ℤ) : ZMod (N μ)) = ((n i μ : ℤ) : ZMod (N μ))
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
    rw [hsite]
  · intro ℓ_conf hℓ M₁ _ m hm2 N_m a_m q_m n_near n_wrap
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hNm_eq : N_m = 4 * (2 ^ (m - 1) * M₁) := by
      dsimp [N_m]
      unfold twoLoopTorusSide dyadicConfBase
      have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have h2m : 2 ^ m = 2 ^ (1 + (m - 1)) := by congr 1; omega
        rw [h2m, pow_add, pow_one]
      rw [pow_zero, one_mul, hp]; ring
    have hwrap_site : (fun i : Fin 2 ↦ idxSite (cube4 N_m) (n_wrap i)) =
        (fun i : Fin 2 ↦ idxSite (cube4 N_m) (n_near i)) := by
      funext i μ
      fin_cases i
      · rfl
      · fin_cases μ
        · change ((3 * q_m : ℤ) : ZMod N_m) = ((-q_m : ℤ) : ZMod N_m)
          have hadd : (3 * q_m : ℤ) = -q_m + (N_m : ℤ) := by
            rw [hNm_eq]; dsimp [q_m]; ring
          rw [hadd]; push_cast; rw [ZMod.natCast_self, add_zero]
        · rfl
        · rfl
        · rfl
    have ha_eq : a_m = (2 * ℓ_conf) / (N_m : ℝ) := by
      dsimp [a_m, N_m]
      unfold twoLoopTorusSide
      rw [pow_zero, one_mul]
      have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 m
      have hden : (dyadicConfBase M₁ m : ℝ) ≠ 0 := by
        unfold dyadicConfBase; positivity
      push_cast
      field_simp [hden] at h1 ⊢; linarith
    have hqm_a : (q_m : ℝ) * a_m = ℓ_conf / 2 := by
      rw [ha_eq, hNm_eq]
      dsimp [q_m]; push_cast
      have hne : (2 : ℝ) ^ (m - 1) * (M₁ : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hmid_diff : ∀ z : ℤ,
        euclidNormSq4
          (gridMidpointN a_m 2 (![0, ![z, 0, 0, 0]]) 1 -
            gridMidpointN a_m 2 (![0, ![z, 0, 0, 0]]) 0) =
          ((z : ℝ) * a_m) ^ 2 := fun z ↦ by
      rw [euclidNormSq4_eq]
      unfold gridMidpointN
      dsimp
      push_cast
      ring
    have hd_near : euclidNormSq4 (gridMidpointN a_m 2 n_near 1 - gridMidpointN a_m 2 n_near 0) =
        (ℓ_conf / 2) ^ 2 := by
      dsimp only [n_near]; rw [hmid_diff (-q_m)]
      push_cast
      calc (-(q_m : ℝ) * a_m) ^ 2 = ((q_m : ℝ) * a_m) ^ 2 := by ring
        _ = (ℓ_conf / 2) ^ 2 := by rw [hqm_a]
    have hd_wrap : euclidNormSq4 (gridMidpointN a_m 2 n_wrap 1 - gridMidpointN a_m 2 n_wrap 0) =
        (3 * ℓ_conf / 2) ^ 2 := by
      dsimp only [n_wrap]; rw [hmid_diff (3 * q_m)]
      push_cast
      calc (3 * (q_m : ℝ) * a_m) ^ 2 = (3 * ((q_m : ℝ) * a_m)) ^ 2 := by ring
        _ = (3 * (ℓ_conf / 2)) ^ 2 := by rw [hqm_a]
        _ = (3 * ℓ_conf / 2) ^ 2 := by ring
    refine ⟨hwrap_site, hd_near, hd_wrap, ?_⟩
    have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
    field_simp [hℓ_ne]; ring

/-! ## Section 3 (SSFT3). Rung Theorem Part (d): Haar + parity cosh + 51/121 unification -/

/-- **`SSFT3` (`rungPartD_nonTree_haar_parity_twoLoop_cumulant`).**
    Rung Theorem Part `(d)` one-step non-tree fluctuation integral and determinant theorem (`0`
    open premises): combines all-orders Haar-Jacobian log-determinant cancellation
    (`chartPullback_log_det_cancels_jacobian` + `1/6 - 1/8 = 1/24`), two-vertex contact plus
    cubic-variance determinant expansion (`gaussian_twoVertex_log_det_contact_plus_variance_bound`),
    and origin-symmetric `Y ↦ -Y` fluctuation-parity `cosh` cumulant reduction
    (`originSymm_gaussian_exp_odd_even_eq_cosh` +
    `parity_cumulant_second_order_drop_vs_inv_sqrt_div`) into a single fourth-order (`O(b⁻²)`)
    effective-action step bound. -/
theorem rungPartD_nonTree_haar_parity_twoLoop_cumulant
    {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]
    (J : ι → ℝ) (hJ : ∀ e : ι, 0 < J e)
    (c_K normSqA : ℝ)
    (H₀ V₁ V₂ : Matrix I I ℝ)
    (hH₀ : H₀.IsHermitian) (hV₁ : V₁.IsHermitian) (hV₂ : V₂.IsHermitian)
    {c_lo δ₁ δ₂ : ℝ} (hc_lo : 0 < c_lo)
    (hδ₁_nn : 0 ≤ δ₁) (hδ₂_nn : 0 ≤ δ₂) (hδ_sum : δ₁ + δ₂ ≤ c_lo / 2)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H₀ v)
    (hV₁_bd : ∀ v : I → ℝ, |quadFormMat V₁ v| ≤ δ₁ * (∑ i : I, (v i) ^ 2))
    (hV₂_bd : ∀ v : I → ℝ, |quadFormMat V₂ v| ≤ δ₂ * (∑ i : I, (v i) ^ 2))
    (htad₁ : Matrix.trace (H₀⁻¹ * V₁) = 0)
    {S : Set (I → ℝ)} (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : I → ℝ, ξ ∈ S → -ξ ∈ S)
    {V_odd V_even : (I → ℝ) → ℝ} {δ_odd δ_even : ℝ}
    (hodd : ∀ ξ : I → ℝ, V_odd (-ξ) = -V_odd ξ)
    (heven : ∀ ξ : I → ℝ, V_even (-ξ) = V_even ξ)
    (hVo_bd : ∀ ξ ∈ S, |V_odd ξ| ≤ δ_odd) (hVe_bd : ∀ ξ ∈ S, |V_even ξ| ≤ δ_even)
    (hδo_le : δ_odd ≤ 1 / 3) (hδe_le : δ_even ≤ 1 / 4)
    (hW_int : IntegrableOn (fun ξ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat (H₀ + (V₁ + V₂)) ξ))
      S volume)
    (hZ_pos : 0 < ∫ ξ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat (H₀ + (V₁ + V₂)) ξ))
    (hint_exp : IntegrableOn
      (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat (H₀ + (V₁ + V₂)) ξ)) S volume)
    (hint_quad : IntegrableOn
      (fun ξ ↦ (V_odd ξ ^ 2 / 2 + V_even ξ) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat (H₀ + (V₁ + V₂)) ξ)) S volume) :
    let H := H₀ + (V₁ + V₂)
    let W_H := fun ξ : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat H ξ)
    (-(1 / 24 : ℝ) * c_K * normSqA) + ((1 / 6 : ℝ) - (1 / 8 : ℝ)) * c_K * normSqA = 0 ∧
    (∫ ξ in S, V_odd ξ * W_H ξ) = 0 ∧
    (∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W_H ξ) =
      (∫ ξ in S, Real.cosh (V_odd ξ) * Real.exp (V_even ξ) * W_H ξ) ∧
    |((Real.log (∏ e : ι, J e) - (1 / 2 : ℝ) * Real.log ((∏ e : ι, J e) ^ 2 * H.det) +
          (1 / 2 : ℝ) * Real.log H₀.det) +
        Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W_H ξ) / (∫ ξ in S, W_H ξ))) -
      ((-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * V₂) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * V₁) ^ 2)) +
        (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W_H ξ) / (∫ ξ in S, W_H ξ))| ≤
      (Fintype.card I : ℝ) *
        ((2 / 3 : ℝ) * ((δ₁ + δ₂) / c_lo) ^ 3 +
          (1 / 2 : ℝ) * (δ₁ / c_lo) * (δ₂ / c_lo) +
          (1 / 4 : ℝ) * (δ₂ / c_lo) ^ 2) +
        12 * (δ_odd ^ 4 + δ_even ^ 2) := by
  intro H W_H
  obtain ⟨hdet₀, hdetH, hdet_bd⟩ := gaussian_twoVertex_log_det_contact_plus_variance_bound
    H₀ V₁ V₂ hH₀ hV₁ hV₂ hc_lo hδ₁_nn hδ₂_nn hδ_sum hco hV₁_bd hV₂_bd htad₁
  have hjac := chartPullback_log_det_cancels_jacobian J hJ hdetH
  have htad_haar := (sixth_sub_eighth_eq_twentyFourth c_K normSqA).2
  have hW_even : ∀ ξ : I → ℝ, W_H (-ξ) = W_H ξ := fun ξ ↦ by
    dsimp [W_H]
    congr 1; congr 1
    unfold quadFormMat
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.neg_apply]; ring
  have hodd_zero := originSymm_integral_odd_mul_even_eq_zero hS_meas hS_symm hodd hW_even
  have hcosh_eq := originSymm_gaussian_exp_odd_even_eq_cosh hS_meas hS_symm H hodd heven hint_exp
  have hpar_bd := (parity_cumulant_second_order_drop_vs_inv_sqrt_div.2
    hS_meas hS_symm (fun _ ↦ (Real.exp_pos _).le) hW_even hW_int hZ_pos
    hodd heven hVo_bd hVe_bd hδo_le hδe_le hint_exp hint_quad).2
  refine ⟨htad_haar, hodd_zero, hcosh_eq, ?_⟩
  have hjac_rew : Real.log (∏ e : ι, J e) - (1 / 2 : ℝ) * Real.log ((∏ e : ι, J e) ^ 2 * H.det) +
      (1 / 2 : ℝ) * Real.log H₀.det =
      -(1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) := by
    rw [hjac]; ring
  rw [hjac_rew]
  have hsplit : (-(1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) +
      Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W_H ξ) / (∫ ξ in S, W_H ξ))) -
      ((-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * V₂) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * V₁) ^ 2)) +
        (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W_H ξ) / (∫ ξ in S, W_H ξ)) =
      (-(1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) -
        (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * V₂) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * V₁) ^ 2))) +
      (Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W_H ξ) / (∫ ξ in S, W_H ξ)) -
        (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W_H ξ) / (∫ ξ in S, W_H ξ)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hdet_bd hpar_bd)

/-- **`SSFT3` (`rungPartD_zero_beta_and_abelian_beds`).**
    Unconditional (`0`-`Hyp`) degenerate `β = 0` (`a = 0, b = 0`) and abelian (`U(1)`) beds for
    Rung Theorem Part `(d)`:
    1. At `a = 0, β = 0, b = 0`, both `polymerRem` (untwisted) and `twPolymerRem` (odd-seam
       twisted) vanish identically at every coarse configuration `V : Link4D Nc → G`;
    2. On any commuting Lie subalgebra (`U(1)` / Cartan torus), `bchPlaqComm4`,
       `plaqParamagneticSpinQuad`, and `subalgebraOneLoopShift2` vanish identically. -/
theorem rungPartD_zero_beta_and_abelian_beds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) :
    polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s 0 0 V = 0 ∧
    twPolymerRem G (Nf := Nf) (Nc := Nc) s 0 0 0 z V = 0 ∧
    (∀ {d : ℕ} (P₀ : Matrix (Fin d) (Fin d) ℂ) (Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j : Fin 4, Commute (Yt i) (Yt j)) →
      bchPlaqComm4 Yt = 0 ∧ plaqParamagneticSpinQuad P₀ Yt = 0) ∧
    (∀ {d₀ k₀ : ℕ} (V_ab : Submodule ℝ (Matrix (Fin d₀) (Fin d₀) ℂ)),
      (∀ X ∈ V_ab, ∀ Y ∈ V_ab, X * Y = Y * X) →
      ∀ (e : Fin k₀ → V_ab) {X : Matrix (Fin d₀) (Fin d₀) ℂ}, X ∈ V_ab →
        subalgebraOneLoopShift2 V_ab e X = 0) := by
  have hker0 : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V = 1 := fun U ↦ by
    unfold stapledBlockKer
    refine Finset.prod_eq_one fun ℓ _ ↦ ?_
    unfold stapledLinkKer stapledLinkNorm
    simp_rw [stapledLinkAct_def, zero_div, zero_mul, Real.exp_zero]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, div_one]
  have hrem0 : polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s 0 0 V = 0 := by
    unfold polymerRem decoration coarseBoltzmann4D
    simp_rw [hker0, wilsonBoltzmann4D_beta_zero, mul_one]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, div_one,
      Real.log_one]
  have htw_boltz0 : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ζ : Plaquette4D M → G)
      (W : Link4D M → G), twBoltzmann s 0 ζ W = 1 := fun ζ W ↦ by
    unfold twBoltzmann; rw [zero_mul, Real.exp_zero]
  have htw_rem0 : twPolymerRem G (Nf := Nf) (Nc := Nc) s 0 0 0 z V = 0 := by
    unfold twPolymerRem twDecoration twCoarseBoltzmann4D
    simp_rw [hker0, htw_boltz0, mul_one]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, div_one,
      Real.log_one]
  have hab_bch : ∀ {d : ℕ} (P₀ : Matrix (Fin d) (Fin d) ℂ)
      (Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j : Fin 4, Commute (Yt i) (Yt j)) →
      bchPlaqComm4 Yt = 0 ∧ plaqParamagneticSpinQuad P₀ Yt = 0 := fun P₀ Yt hc ↦ by
    have hb : bchPlaqComm4 Yt = 0 := by
      unfold bchPlaqComm4 lieBrack
      have h01 := (hc 0 1).eq
      have h23 := (hc 2 3).eq
      have hsum : (Yt 0 + Yt 1) * (Yt 2 + Yt 3) = (Yt 2 + Yt 3) * (Yt 0 + Yt 1) := by
        have c02 := (hc 0 2).eq; have c03 := (hc 0 3).eq
        have c12 := (hc 1 2).eq; have c13 := (hc 1 3).eq
        simp only [Matrix.add_mul, Matrix.mul_add, c02, c03, c12, c13]; abel
      rw [h01, h23, hsum]; simp only [sub_self, add_zero, smul_zero]
    exact ⟨hb, by unfold plaqParamagneticSpinQuad; rw [hb, frobInner_zero_right, mul_zero]⟩
  have hab_shift : ∀ {d₀ k₀ : ℕ} (V_ab : Submodule ℝ (Matrix (Fin d₀) (Fin d₀) ℂ)),
      (∀ X ∈ V_ab, ∀ Y ∈ V_ab, X * Y = Y * X) →
      ∀ (e : Fin k₀ → V_ab) {X : Matrix (Fin d₀) (Fin d₀) ℂ}, X ∈ V_ab →
        subalgebraOneLoopShift2 V_ab e X = 0 :=
    (abelian_vs_simple_oneLoopShift_foil SU2Group su2IsCompactConnectedSimpleLieGroup).1
  exact ⟨hrem0, htw_rem0, hab_bch, hab_shift⟩

private lemma abs_log_one_add_sub_self_half_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 / 2 := by
  have h1x : 0 < 1 + x := by linarith
  have hhi : Real.log (1 + x) - x ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos h1x
    linarith
  have hlo_fn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ Real.log (1 + t) - (t - t ^ 2 / 2) := by
    have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt (fun z : ℝ ↦ Real.log (1 + z) - (z - z ^ 2 / 2))
          (t ^ 2 / (1 + t)) (interior (Set.Ici (0 : ℝ))) t := fun t ht ↦ by
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have h1t : 1 + t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) ((1 + t)⁻¹) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
      have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - t) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
          (by push_cast; ring)
      refine ((hd1.sub hd2).congr_deriv ?_).hasDerivWithinAt
      field_simp [h1t]; ring
    have hcont : ContinuousOn (fun z : ℝ ↦ Real.log (1 + z) - (z - z ^ 2 / 2)) (Set.Ici 0) := by
      refine ContinuousOn.sub ?_
        (continuous_id.sub ((continuous_pow 2).div_const 2)).continuousOn
      exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
        have hz0 : 0 ≤ z := hz; linarith
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv
      fun t ht ↦ by
        have ht_pos : 0 < t := by simpa [interior_Ici] using ht
        positivity
    intro t ht
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only at h0
    simpa using h0
  have hlo := hlo_fn x hx
  rw [abs_le]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

private lemma tendsto_log_log_div_log_inv_scale_ssft {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale hΛ self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hfn : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨(2 / ε + 1) ^ 2 + 1, fun u hu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hu1 : 1 ≤ u := by nlinarith
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
      have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        have hu_sq : u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu_pos.le).symm
        calc Real.log u = Real.log ((Real.sqrt u) ^ 2) := by rw [← hu_sq]
          _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; ring
      have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
        (Real.log_le_iff_le_exp hsq_pos).mpr (by linarith [Real.add_one_le_exp (Real.sqrt u - 1)])
      linarith
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hu1) hu_pos.le)]
    have hrat : Real.log u / u ≤ 2 / Real.sqrt u := by
      calc Real.log u / u ≤ (2 * Real.sqrt u) / (Real.sqrt u * Real.sqrt u) := by
            rw [Real.mul_self_sqrt hu_pos.le]
            exact div_le_div_of_nonneg_right hlog_le hu_pos.le
        _ = 2 / Real.sqrt u := mul_div_mul_right 2 (Real.sqrt u) hsq_pos.ne'
    refine lt_of_le_of_lt hrat ?_
    rw [div_lt_iff₀ hsq_pos]
    have hgt : 2 / ε + 1 < Real.sqrt u := by
      have h1 := Real.sqrt_lt_sqrt (by positivity) (by linarith : (2 / ε + 1) ^ 2 < u)
      rwa [Real.sqrt_sq (by positivity)] at h1
    have h2 : 2 < ε * (2 / ε + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]; linarith
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hgt.le hε.le)
  exact hfn.comp hu_top

/-- **`SSFT3` (`rungPartD_caswellJones_51_div_121_unifies_S1_and_S6`).**
    Rung Theorem Part `(d)` two-loop coefficient unification (`0` open premises):
    1. Reconciles pure-gauge Caswell-Jones `b₁ = 12 - 2/3 = 34/3` and Nielsen-Hughes
       `b₀ = 4 - 1/3 = 11/3` onto `b₁ / (2 * b₀ ^ 2) = 51 / 121 = twoLoopRatio4D G L`;
    2. Proves that `S1`'s dyadic step `caswellJonesDyadicIncrement F (c₁ * u) / c₁` matches the
       dyadic difference `twoLoopLog (twoLoopRatio4D G L) Λ (r / 2) - twoLoopLog ... Λ r` of `S6`'s
       logarithm up to `((51 / 242) * (log 2) ^ 2) / u ^ 2`;
    3. Along any schedule `β_sc` carrying `S1`'s transmuted asymptotic at scale `Λ > 0` with step
       ratio `κ_step`, subtracting the subgrid polarization shift
       `log(r / twoLoopSpacing ℓ_conf M₁ (s₁ r)) + C_match` at
       `s₁ r := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r` matches `S6`'s
       `twoLoopModelRadial c_AF (twoLoopRatio4D G L) (Λ * exp C_match) r` under
       `twoLoopMatchWeight` (`→ 0` as `r → 0+`) when `κ_step = 51 / 121`, and diverges to `+∞`
       whenever `κ_step ≠ 51 / 121`. -/
theorem rungPartD_caswellJones_51_div_121_unifies_S1_and_S6
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (((12 : ℝ) - 2 / 3) / (2 * ((4 : ℝ) - 1 / 3) ^ 2) = (51 / 121 : ℝ) ∧
      twoLoopRatio4D G L = (51 / 121 : ℝ)) ∧
    (∀ {Λ r : ℝ}, 0 < Λ → 0 < r →
      let u := Real.log (1 / (Λ * r))
      1 ≤ u →
      caswellJonesDyadicIncrement F (faithfulOneLoopSlope F * u) / faithfulOneLoopSlope F =
        Real.log 2 + (twoLoopRatio4D G L * Real.log 2) / u ∧
      |(twoLoopLog (twoLoopRatio4D G L) Λ (r / 2) - twoLoopLog (twoLoopRatio4D G L) Λ r) -
          (caswellJonesDyadicIncrement F (faithfulOneLoopSlope F * u) /
            faithfulOneLoopSlope F)| ≤
        ((51 / 242 : ℝ) * (Real.log 2) ^ 2) / u ^ 2) ∧
    (∀ {ℓ_conf Λ c_AF : ℝ} {M₁ : ℕ} (C_match κ_step : ℝ) (β_sc : ℕ → ℝ),
      0 < ℓ_conf → 0 < M₁ → 0 < Λ → 0 < c_AF →
      Tendsto
        (fun s : ℕ ↦
          β_sc s / faithfulOneLoopSlope F -
            Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₁ s)) -
            κ_step * Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₁ s))))
        atTop (𝓝 0) →
      let Λ_YM := Λ * Real.exp C_match
      let s₁ := fun r : ℝ ↦ movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r
      let u_eff := fun r : ℝ ↦
        β_sc (s₁ r) / faithfulOneLoopSlope F -
          (Real.log (r / twoLoopSpacing ℓ_conf M₁ (s₁ r)) + C_match)
      (κ_step = (51 / 121 : ℝ) →
        Tendsto
          (fun r : ℝ ↦
            twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
              |c_AF / (r ^ 8 * (u_eff r) ^ 2) -
                twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r|)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) ∧
      (κ_step ≠ (51 / 121 : ℝ) →
        Tendsto
          (fun r : ℝ ↦
            twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
              |c_AF / (r ^ 8 * (u_eff r) ^ 2) -
                twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r|)
          (nhdsWithin 0 (Set.Ioi 0)) atTop)) := by
  have hκ_eq : twoLoopRatio4D G L = (51 / 121 : ℝ) := twoLoopRatio4D_eq G L
  have hc₁_pos : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  refine ⟨⟨by norm_num, hκ_eq⟩, ?_, ?_⟩
  · intro Λ r hΛ hr u hu1
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hinc : caswellJonesDyadicIncrement F (faithfulOneLoopSlope F * u) /
        faithfulOneLoopSlope F =
        Real.log 2 + (twoLoopRatio4D G L * Real.log 2) / u := by
      unfold caswellJonesDyadicIncrement
      rw [hκ_eq]
      have hc₁_ne : faithfulOneLoopSlope F ≠ 0 := hc₁_pos.ne'
      have hu_ne : u ≠ 0 := hu_pos.ne'
      field_simp [hc₁_ne, hu_ne]
    refine ⟨hinc, ?_⟩
    rw [hinc]
    have hur2 : Real.log (1 / (Λ * (r / 2))) = u + Real.log 2 := by
      have hrew : 1 / (Λ * (r / 2)) = (1 / (Λ * r)) * 2 := by
        field_simp [hΛ.ne', hr.ne']
      rw [hrew, Real.log_mul (one_div_pos.mpr (mul_pos hΛ hr)).ne' two_ne_zero]
    have hlog_add : Real.log (u + Real.log 2) - Real.log u =
        Real.log (1 + Real.log 2 / u) := by
      rw [← Real.log_div (by positivity) hu_pos.ne']
      congr 1; field_simp [hu_pos.ne']
    have hdiff_rew :
        (twoLoopLog (twoLoopRatio4D G L) Λ (r / 2) - twoLoopLog (twoLoopRatio4D G L) Λ r) -
          (Real.log 2 + (twoLoopRatio4D G L * Real.log 2) / u) =
        (51 / 121 : ℝ) * (Real.log (1 + Real.log 2 / u) - Real.log 2 / u) := by
      unfold twoLoopLog
      rw [hur2, hκ_eq]
      have h1 : (u + Real.log 2 + 51 / 121 * Real.log (u + Real.log 2)) -
          (u + 51 / 121 * Real.log u) -
          (Real.log 2 + 51 / 121 * Real.log 2 / u) =
          (51 / 121 : ℝ) * ((Real.log (u + Real.log 2) - Real.log u) - Real.log 2 / u) := by ring
      rw [h1, hlog_add]
    rw [hdiff_rew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 51 / 121)]
    have hbd := abs_log_one_add_sub_self_half_sq (div_nonneg hlog2.le hu_pos.le)
    calc (51 / 121 : ℝ) * |Real.log (1 + Real.log 2 / u) - Real.log 2 / u|
        ≤ (51 / 121 : ℝ) * ((Real.log 2 / u) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hbd (by norm_num)
      _ = ((51 / 242 : ℝ) * (Real.log 2) ^ 2) / u ^ 2 := by
          rw [div_pow]; ring
  · intro ℓ_conf Λ c_AF M₁ C_match κ_step β_sc hℓ hM₁ hΛ hc_AF hβ_asymp Λ_YM s₁ u_eff
    have hΛ_YM : 0 < Λ_YM := mul_pos hΛ (Real.exp_pos C_match)
    have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hu_r_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_log_inv_scale hΛ_YM self_mem_nhdsWithin
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have hu_1_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      (tendsto_log_inv_scale zero_lt_one self_mem_nhdsWithin
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).congr fun r ↦ by
          dsimp only [id]; rw [one_mul]
    -- 1. Tendsto s₁ (nhdsWithin 0 (Ioi 0)) atTop.
    have hs₁_top : Tendsto s₁ (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      rw [Filter.tendsto_atTop]
      intro N
      have hll_top : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / r)) / Real.log 2)
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (Real.tendsto_log_atTop.comp hu_1_top).atTop_div_const hlog2
      filter_upwards [hll_top.eventually_ge_atTop (N : ℝ)] with r hr
      have hc_ge : (N : ℝ) ≤ (Nat.ceil (Real.log (Real.log (1 / r)) / Real.log 2) : ℝ) :=
        hr.trans (Nat.le_ceil _)
      have hN_le : N ≤ logSubgridDepth r := by
        unfold logSubgridDepth
        have h1 : N ≤ Nat.ceil (Real.log (Real.log (1 / r)) / Real.log 2) :=
          Nat.cast_le.mp hc_ge
        omega
      dsimp [s₁]; unfold movingOctaveSel; omega
    have hδ_zero : Tendsto
        (fun r : ℝ ↦
          β_sc (s₁ r) / faithfulOneLoopSlope F -
            Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₁ (s₁ r))) -
            κ_step * Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₁ (s₁ r)))))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      hβ_asymp.comp hs₁_top
    -- 2. Log-of-log shift Real.log u_s - Real.log u_r -> 0 as r -> 0+.
    let u_s : ℝ → ℝ := fun r ↦ Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₁ (s₁ r)))
    let u_r : ℝ → ℝ := fun r ↦ Real.log (1 / (Λ_YM * r))
    have hrcap_pos : 0 < movingOctaveRadiusCap ℓ_conf M₁ := by
      unfold movingOctaveRadiusCap; exact lt_min (by norm_num) (by positivity)
    have hev_cap : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r ≤ movingOctaveRadiusCap ℓ_conf M₁ := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrcap_pos] with r hr_ball hr_pos
      have hr0 : 0 < r := hr_pos
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0] at hr_ball
      exact hr_ball.le
    have hdiff_us_ur_div : Tendsto (fun r : ℝ ↦ (u_s r - u_r r) / u_r r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      -- Bound |(u_s r - u_r r) / u_r r| <= (log(log(1/r)) + C_const) / u_r r -> 0!
      set C_const : ℝ := 4 * Real.log 2 + |C_match|
      have hll_1 : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / r)) / Real.log (1 / r))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa only [one_mul] using tendsto_log_log_div_log_inv_scale_ssft zero_lt_one
      have hur_ratio : Tendsto (fun r : ℝ ↦ Real.log (1 / r) / u_r r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
        have h1 : Tendsto (fun r : ℝ ↦ 1 + Real.log Λ_YM / u_r r)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hu_r_top)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hu_r_top.eventually_gt_atTop 1] with r hr hur1
        have hr0 : 0 < r := hr
        have hur_ne : u_r r ≠ 0 := (lt_trans zero_lt_one hur1).ne'
        have hrew : Real.log (1 / r) = u_r r + Real.log Λ_YM := by
          dsimp [u_r]
          rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_mul hΛ_YM.ne' hr0.ne']
          ring
        rw [hrew]; field_simp [hur_ne]
      have hmaj : Tendsto
          (fun r : ℝ ↦
            (Real.log (Real.log (1 / r)) / Real.log (1 / r)) * (Real.log (1 / r) / u_r r) +
              C_const / u_r r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hp := (hll_1.mul hur_ratio).add
          ((tendsto_const_nhds (x := C_const)).div_atTop hu_r_top)
        rw [zero_mul, add_zero] at hp
        exact hp
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [self_mem_nhdsWithin, hev_cap,
        hu_1_top.eventually_ge_atTop (Real.exp 1),
        hu_r_top.eventually_gt_atTop 1] with r hr hrcap hu1_e hur1
      have hr0 : 0 < r := hr
      have hur_pos : 0 < u_r r := lt_trans zero_lt_one hur1
      have hu1_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le (Real.exp_pos 1) hu1_e
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hur_pos]
      have hwin := movingOctaveSel_spacing_and_log_window hℓ hM₁ (logSubgridDepth r) hr0 hrcap
      have ha1_pos : 0 < twoLoopSpacing ℓ_conf M₁ (s₁ r) :=
        (twoLoopSpacing_properties hℓ hM₁).1 (s₁ r)
      have hlg_bds := logSubgridDepth_pow_and_log_bounds hr0 hu1_e
      have hus_ur_eq : u_s r - u_r r =
          (Real.log (1 / twoLoopSpacing ℓ_conf M₁ (s₁ r)) - Real.log (1 / r)) + C_match := by
        dsimp [u_s, u_r, Λ_YM, s₁]
        rw [one_div, Real.log_inv, Real.log_mul hΛ.ne' ha1_pos.ne',
          one_div, Real.log_inv, Real.log_mul hΛ_YM.ne' hr0.ne',
          one_div, Real.log_inv, one_div, Real.log_inv]
        have hlog_ΛYM : Real.log (Λ * Real.exp C_match) = Real.log Λ + C_match := by
          rw [Real.log_mul hΛ.ne' (Real.exp_pos C_match).ne', Real.log_exp]
        dsimp [Λ_YM] at hlog_ΛYM ⊢
        rw [hlog_ΛYM]; ring
      have hdiff_nn : 0 ≤ Real.log (1 / twoLoopSpacing ℓ_conf M₁ (s₁ r)) - Real.log (1 / r) := by
        have h1 := hwin.2.2.2.2.1
        have hq_nn : 0 ≤ (logSubgridDepth r : ℝ) * Real.log 2 := by positivity
        dsimp [s₁]; linarith
      have hdiff_hi : Real.log (1 / twoLoopSpacing ℓ_conf M₁ (s₁ r)) - Real.log (1 / r) ≤
          Real.log (Real.log (1 / r)) + 4 * Real.log 2 := by
        have h1 := hwin.2.2.2.2.2.1
        have h2 := hlg_bds.2.2
        dsimp [s₁]
        linarith
      have habs_us_ur : |u_s r - u_r r| ≤ Real.log (Real.log (1 / r)) + C_const := by
        rw [hus_ur_eq]
        have htri := abs_add_le
          (Real.log (1 / twoLoopSpacing ℓ_conf M₁ (s₁ r)) - Real.log (1 / r)) C_match
        rw [abs_of_nonneg hdiff_nn] at htri
        dsimp [C_const]; linarith
      calc |u_s r - u_r r| / u_r r
          ≤ (Real.log (Real.log (1 / r)) + C_const) / u_r r :=
            div_le_div_of_nonneg_right habs_us_ur hur_pos.le
        _ = (Real.log (Real.log (1 / r)) / Real.log (1 / r)) * (Real.log (1 / r) / u_r r) +
              C_const / u_r r := by
            rw [add_div]
            congr 1
            field_simp [hu1_pos.ne', hur_pos.ne']
    have hlog_us_sub_ur : Tendsto (fun r : ℝ ↦ Real.log (u_s r) - Real.log (u_r r))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ Real.log (1 + (u_s r - u_r r) / u_r r))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hadd1 : Tendsto (fun r : ℝ ↦ 1 + (u_s r - u_r r) / u_r r)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).add hdiff_us_ur_div
          rwa [add_zero] at h
        have hc := ((Real.continuousAt_log one_ne_zero).tendsto).comp hadd1
        rwa [Real.log_one] at hc
      refine h1.congr' ?_
      filter_upwards [hu_r_top.eventually_gt_atTop 1,
        hdiff_us_ur_div.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
        with r hur1 hball
      have hur_pos : 0 < u_r r := lt_trans zero_lt_one hur1
      have hdist : dist ((u_s r - u_r r) / u_r r) 0 < 1 / 2 := hball
      rw [Real.dist_eq, sub_zero] at hdist
      have hus_pos : 0 < u_s r := by
        have hlo := (abs_lt.mp hdist).1
        have h2 := (lt_div_iff₀ hur_pos).mp hlo
        nlinarith
      rw [← Real.log_div hus_pos.ne' hur_pos.ne']
      congr 1; field_simp [hur_pos.ne']; ring
    -- 3. Exact algebraic decomposition of Δ(r) := u_eff r - twoLoopLog (twoLoopRatio4D G L) Λ_YM r
    -- and of the weighted model discrepancy!
    let ℓ_2 : ℝ → ℝ := fun r ↦ twoLoopLog (twoLoopRatio4D G L) Λ_YM r
    let Δ : ℝ → ℝ := fun r ↦ u_eff r - ℓ_2 r
    have hΔ_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Δ r = (κ_step - (51 / 121 : ℝ)) * Real.log (u_r r) +
          (κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
            (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r))) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      have ha1_pos : 0 < twoLoopSpacing ℓ_conf M₁ (s₁ r) :=
        (twoLoopSpacing_properties hℓ hM₁).1 (s₁ r)
      have hus_sub_shift : u_s r - (Real.log (r / twoLoopSpacing ℓ_conf M₁ (s₁ r)) + C_match) =
          u_r r := by
        dsimp [u_s, u_r, Λ_YM]
        rw [one_div, Real.log_inv, Real.log_mul hΛ.ne' ha1_pos.ne',
          Real.log_div hr0.ne' ha1_pos.ne',
          one_div, Real.log_inv, Real.log_mul hΛ_YM.ne' hr0.ne',
          Real.log_mul hΛ.ne' (Real.exp_pos C_match).ne', Real.log_exp]
        ring
      dsimp [Δ, u_eff, ℓ_2]
      unfold twoLoopLog
      rw [hκ_eq]
      change (β_sc (s₁ r) / faithfulOneLoopSlope F -
          (Real.log (r / twoLoopSpacing ℓ_conf M₁ (s₁ r)) + C_match)) -
          (u_r r + 51 / 121 * Real.log (u_r r)) = _
      linarith [hus_sub_shift]
    have hrem_zero : Tendsto
        (fun r : ℝ ↦
          κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
            (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h := (hlog_us_sub_ur.const_mul κ_step).add hδ_zero
      rw [mul_zero, add_zero] at h
      exact h
    -- Universal prefactor limit: c_AF * (ℓ_2 / u_eff)^2 * ((u_eff + ℓ_2) / ℓ_2) -> 2 * c_AF.
    have hℓ_div_ur : Tendsto (fun r : ℝ ↦ ℓ_2 r / u_r r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 + (51 / 121 : ℝ) * (Real.log (u_r r) / u_r r))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 + (51 / 121 : ℝ) * 0)) :=
        tendsto_const_nhds.add
          ((tendsto_log_log_div_log_inv_scale_ssft hΛ_YM).const_mul (51 / 121 : ℝ))
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hu_r_top.eventually_gt_atTop 1] with r hur1
      have hur_ne : u_r r ≠ 0 := (lt_trans zero_lt_one hur1).ne'
      dsimp [ℓ_2, u_r]; unfold twoLoopLog; rw [hκ_eq]
      field_simp [hur_ne]
    have hΔ_div_ℓ : Tendsto (fun r : ℝ ↦ Δ r / ℓ_2 r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h1 : Tendsto
          (fun r : ℝ ↦
            ((κ_step - (51 / 121 : ℝ)) * (Real.log (u_r r) / u_r r) +
              (κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
                (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r))) /
                u_r r) / (ℓ_2 r / u_r r))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hnum : Tendsto
            (fun r : ℝ ↦
              (κ_step - (51 / 121 : ℝ)) * (Real.log (u_r r) / u_r r) +
                (κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
                  (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r))) /
                  u_r r)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
          have ha : Tendsto
              (fun r : ℝ ↦ (κ_step - (51 / 121 : ℝ)) * (Real.log (u_r r) / u_r r))
              (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((κ_step - (51 / 121 : ℝ)) * 0)) :=
            (tendsto_log_log_div_log_inv_scale_ssft hΛ_YM).const_mul (κ_step - (51 / 121 : ℝ))
          rw [mul_zero] at ha
          have hb : Tendsto
              (fun r : ℝ ↦
                (κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
                  (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r))) /
                  u_r r)
              (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
            hrem_zero.div_atTop hu_r_top
          have hsum := ha.add hb
          rwa [add_zero] at hsum
        have hdiv := hnum.div hℓ_div_ur one_ne_zero
        rw [zero_div] at hdiv
        exact hdiv.congr fun _ ↦ rfl
      refine h1.congr' ?_
      filter_upwards [hΔ_eq, hu_r_top.eventually_gt_atTop 1] with r hΔr hur1
      have hur_pos : 0 < u_r r := lt_trans zero_lt_one hur1
      have hℓ_pos : 0 < ℓ_2 r := by
        dsimp [ℓ_2]; unfold twoLoopLog; rw [hκ_eq]
        have hlu : 0 ≤ Real.log (u_r r) := Real.log_nonneg hur1.le
        dsimp [u_r] at hur_pos hlu; linarith
      rw [hΔr]
      field_simp [hur_pos.ne', hℓ_pos.ne']
    have hueff_div_ℓ : Tendsto (fun r : ℝ ↦ u_eff r / ℓ_2 r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 + Δ r / ℓ_2 r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hΔ_div_ℓ
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hu_r_top.eventually_gt_atTop 1] with r hur1
      have hℓ_pos : 0 < ℓ_2 r := by
        dsimp [ℓ_2]; unfold twoLoopLog; rw [hκ_eq]
        have hlu : 0 ≤ Real.log (u_r r) := Real.log_nonneg hur1.le
        have hur_pos : 0 < u_r r := lt_trans zero_lt_one hur1
        dsimp [u_r] at hur_pos hlu; linarith
      dsimp [Δ]; field_simp [hℓ_pos.ne']; ring
    let pref : ℝ → ℝ := fun r ↦
      c_AF * (ℓ_2 r / u_eff r) ^ 2 * ((u_eff r + ℓ_2 r) / ℓ_2 r)
    have hpref_lim : Tendsto pref (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * c_AF)) := by
      have hinv : Tendsto (fun r : ℝ ↦ ℓ_2 r / u_eff r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
        have hi := hueff_div_ℓ.inv₀ one_ne_zero
        simpa using hi
      have hsum : Tendsto (fun r : ℝ ↦ (u_eff r + ℓ_2 r) / ℓ_2 r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 2) := by
        have ha : Tendsto (fun r : ℝ ↦ u_eff r / ℓ_2 r + 1)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 + 1)) := hueff_div_ℓ.add tendsto_const_nhds
        norm_num at ha
        refine ha.congr' ?_
        filter_upwards [hu_r_top.eventually_gt_atTop 1] with r hur1
        have hℓ_pos : 0 < ℓ_2 r := by
          dsimp [ℓ_2]; unfold twoLoopLog; rw [hκ_eq]
          have hlu : 0 ≤ Real.log (u_r r) := Real.log_nonneg hur1.le
          have hur_pos : 0 < u_r r := lt_trans zero_lt_one hur1
          dsimp [u_r] at hur_pos hlu; linarith
        field_simp [hℓ_pos.ne']
      have hp := ((tendsto_const_nhds (x := c_AF)).mul (hinv.pow 2)).mul hsum
      convert hp using 2; ring
    have hwt_factor : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM r *
          |c_AF / (r ^ 8 * (u_eff r) ^ 2) -
            twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r| =
        pref r * |Δ r| := by
      filter_upwards [self_mem_nhdsWithin, hu_r_top.eventually_gt_atTop 1,
        hueff_div_ℓ.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with r hr hur1 hrat_half
      have hr0 : 0 < r := hr
      have hrat_gt : (1 / 2 : ℝ) < u_eff r / ℓ_2 r := hrat_half
      have hℓ_pos : 0 < ℓ_2 r := by
        dsimp [ℓ_2]; unfold twoLoopLog; rw [hκ_eq]
        have hlu : 0 ≤ Real.log (u_r r) := Real.log_nonneg hur1.le
        have hur_pos : 0 < u_r r := lt_trans zero_lt_one hur1
        dsimp [u_r] at hur_pos hlu; linarith
      have hueff_pos : 0 < u_eff r := by
        have h1 := (lt_div_iff₀ hℓ_pos).mp hrat_gt
        linarith
      have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0.ne'
      have hℓ_ne : ℓ_2 r ≠ 0 := hℓ_pos.ne'
      have hue_ne : u_eff r ≠ 0 := hueff_pos.ne'
      unfold twoLoopMatchWeight twoLoopModelRadial
      change (r ^ 8 * |ℓ_2 r| ^ 3) *
        |c_AF / (r ^ 8 * (u_eff r) ^ 2) - c_AF / (r ^ 8 * (ℓ_2 r) ^ 2)| =
        c_AF * (ℓ_2 r / u_eff r) ^ 2 * ((u_eff r + ℓ_2 r) / ℓ_2 r) * |u_eff r - ℓ_2 r|
      rw [abs_of_pos hℓ_pos]
      have hdiff_frac : c_AF / (r ^ 8 * (u_eff r) ^ 2) - c_AF / (r ^ 8 * (ℓ_2 r) ^ 2) =
          -(c_AF * (u_eff r + ℓ_2 r) / (r ^ 8 * (u_eff r) ^ 2 * (ℓ_2 r) ^ 2)) *
            (u_eff r - ℓ_2 r) := by
        field_simp [hr8_ne, hue_ne, hℓ_ne]; ring
      rw [hdiff_frac, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < c_AF * (u_eff r + ℓ_2 r) /
          (r ^ 8 * (u_eff r) ^ 2 * (ℓ_2 r) ^ 2))]
      field_simp [hr8_ne, hue_ne, hℓ_ne]
    refine ⟨fun hκ_match ↦ ?_, fun hκ_ne ↦ ?_⟩
    · have hΔ0 : Tendsto (fun r : ℝ ↦ |Δ r|) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have h1 : Tendsto Δ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
          refine hrem_zero.congr' ?_
          filter_upwards [hΔ_eq] with r hΔr
          rw [hΔr, hκ_match, sub_self, zero_mul, zero_add]
        simpa using h1.abs
      have hprod0 : Tendsto (fun r : ℝ ↦ pref r * |Δ r|)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * c_AF * 0)) := hpref_lim.mul hΔ0
      rw [mul_zero] at hprod0
      exact hprod0.congr' (hwt_factor.mono fun _ h ↦ h.symm)
    · have hdiff_pos : 0 < |κ_step - (51 / 121 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hκ_ne)
      have hlog_ur_top : Tendsto (fun r : ℝ ↦ Real.log (u_r r))
          (nhdsWithin 0 (Set.Ioi 0)) atTop := Real.tendsto_log_atTop.comp hu_r_top
      have hlin_top : Tendsto
          (fun r : ℝ ↦ ((c_AF / 2) * |κ_step - (51 / 121 : ℝ)|) * Real.log (u_r r))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Tendsto.const_mul_atTop (mul_pos (half_pos hc_AF) hdiff_pos) hlog_ur_top
      refine tendsto_atTop_mono' _ ?_ hlin_top
      filter_upwards [hwt_factor, hΔ_eq, hu_r_top.eventually_gt_atTop 1,
        hpref_lim.eventually (Ioi_mem_nhds (by linarith : c_AF < 2 * c_AF)),
        hrem_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
        (Tendsto.const_mul_atTop hdiff_pos hlog_ur_top).eventually_ge_atTop 1]
        with r hwtr hΔr hur1 hpref_gt hrem_ball hmain_ge1
      rw [hwtr]
      have hpref_lt : c_AF < pref r := hpref_gt
      have hrem_dist : dist
          (κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
            (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r)))
          0 < 1 / 2 := hrem_ball
      rw [Real.dist_eq, sub_zero] at hrem_dist
      have hlu_pos : 0 < Real.log (u_r r) := Real.log_pos hur1
      have hmain_abs : |((κ_step - (51 / 121 : ℝ)) * Real.log (u_r r))| =
          |κ_step - (51 / 121 : ℝ)| * Real.log (u_r r) := by
        rw [abs_mul, abs_of_pos hlu_pos]
      have hΔ_ge : (1 / 2 : ℝ) * (|κ_step - (51 / 121 : ℝ)| * Real.log (u_r r)) ≤ |Δ r| := by
        have htri := abs_sub_abs_le_abs_sub
          ((κ_step - (51 / 121 : ℝ)) * Real.log (u_r r))
          (-(κ_step * (Real.log (u_s r) - Real.log (u_r r)) +
            (β_sc (s₁ r) / faithfulOneLoopSlope F - u_s r - κ_step * Real.log (u_s r))))
        rw [sub_neg_eq_add, ← hΔr, abs_neg, hmain_abs] at htri
        have hrem_hi := (abs_lt.mp hrem_dist).2
        linarith
      calc ((c_AF / 2) * |κ_step - (51 / 121 : ℝ)|) * Real.log (u_r r)
          = c_AF * ((1 / 2 : ℝ) * (|κ_step - (51 / 121 : ℝ)| * Real.log (u_r r))) := by ring
        _ ≤ pref r * |Δ r| :=
            mul_le_mul hpref_lt.le hΔ_ge (by positivity) (lt_trans hc_AF hpref_lt).le

end

end Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
