/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
import Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

/-!
# Bulk-Cancelled Tilt Curvature, Positive-Slack Scoreboard and Window Transfers,
# Zero-Slack Arch Squeeze vs Endpoint Two-Stage Weld, and Casimir-Mismatch Refutation

Backed by deterministic C micro-PoC poc8_s1_ymexpect_cumulant_and_seam_var.c and staked prior to
authoring in STAKES.md Section 7, introducing zero new hypothesis wrappers:

1. **Exact bulk-cancelled tilt second derivative and affine Taylor defect integration**:
   `tiltCurvature`, `hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar`, and
   `tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature`.
2. **Positive-slack (1 / 90 and 1 / 1200) bulk-cancelled variance-difference transfers feeding
   the compact-window free-landing step and the scoreboard step**:
   `stapledStep_and_reverse_of_bulkCancelled_tiltCurvature`,
   `compactWindowColdTiltFreeLanding_of_bulkCancelled_slack90`,
   `swapDefect4D_le_bar75_of_bulkCancelled_slack1200`, and
   `scoreboard_hstep_of_window_bulkCancelled_slack1200`.
3. **Zero-slack global tilt monotonicity characterization and endpoint-only two-stage welds**:
   `stapledStepBoundAtCold_zero_forces_global_nonpos_tiltSlope_and_arch_squeeze`,
   `lastColdOf_double_twoLoop_sandwich_of_endpoint_defects`,
   `endpoint_sandwich_of_uvColdTiltTwoLoopSandwich`,
   `simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D`, and
   `su2_twoStage_241_endpoint_unboundedCold_hasymp_and_clayComplete4D`.
4. **Explicit Casimir-mismatch refutation of inverse-square two-loop step matching**:
   `casimir_mismatch_dyadicIncrement_gap_eq` and
   `casimir_mismatch_refutes_twoLoop_invSq_steps_and_uvColdTiltSandwich`.
GRADE AT ENTRY (2026-12-08, the desk; root 955; the text read has the digest
862522562 51411).

WHAT IT BINDS. The swap defect swapDefect4D of Wilson's weight at a dial value and a box
side, the tilted defect and its slope along the tilt of one stapled step (tiltDefect,
tiltSlope of root 817's line), the remainders of the step on the half box and the full box
(remHalf, remFull) with their means under Wilson's expectation ymExpect4D and their tilted
variances expVar, the step statements StapledStepBound, StapledStepBoundAtCold and
StapledReverseBoundAtCold, the last cold dial value lastColdOf of a box and the dyadic last
cold schedule, the Caswell-Jones dyadic increment of a faithful carrier, root 942's
UVColdTiltTwoLoopSandwichAboveHyp, root 945's CompactWindowColdTiltFreeLandingHyp and
CompactWindowColdGainHyp, the statement UnboundedCold, and the step hypothesis hstep of the
scoreboard (root 941).

WHAT IT PROVES.
(1) tiltCurvature, hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar,
    tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature: THE SECOND DERIVATIVE OF THE
    TILTED DEFECT. The derivative of the tilt slope in the tilt t is twice the tilted
    variance of the half-box remainder minus the tilted variance of the full-box remainder
    (the tilt curvature). At t = 0 the tilt slope is twice the mean of the half-box
    remainder minus the mean of the full-box remainder under Wilson's weight at b. FROM a
    bound c_hi of the curvature on [0, 1]: slope(t) <= slope(0) + c_hi t there, and for
    beta, b >= 0 the swap defect of the doubled box at beta is at most the swap defect of
    the box at b plus slope(0) + c_hi / 2. FROM a bound -c_lo from below:
    slope(0) - c_lo t <= slope(t).
(2) stapledStep_and_reverse_of_bulkCancelled_tiltCurvature,
    compactWindowColdTiltFreeLanding_of_bulkCancelled_slack90,
    swapDefect4D_le_bar75_of_bulkCancelled_slack1200,
    scoreboard_hstep_of_window_bulkCancelled_slack1200: THE STEP WITH POSITIVE SLACK FROM
    ONE MEAN AT TILT 0 AND A BOUND OF THE CURVATURE. FROM c_hi >= 0,
    slope(0) + c_hi <= eps and curvature <= c_hi on [0, 1]: StapledStepBound and
    StapledStepBoundAtCold at eps; FROM c_lo >= 0, -eps <= slope(0) - c_lo and
    curvature >= -c_lo: StapledReverseBoundAtCold at eps. FROM, at every dial value b of
    [beta_anchor, beta_uv) and every box whose swap defect at b is at most aW 4, a landing
    b' >= b + d_cross with slope(0) + c_hi <= 1/90 and curvature <= c_hi: root 945's
    CompactWindowColdTiltFreeLandingHyp, and for beta_anchor >= 0 its
    CompactWindowColdGainHyp. FROM a box cold at b (swap defect at most 1/80),
    slope(0) + c_hi / 2 <= 1/1200 and curvature <= c_hi: the doubled box at beta has swap
    defect at most 1/75. FROM hwin (for every B a step d > 0 such that at every b of
    [0, B] and every box whose swap defect at b is at most 17/1600 there are b' >= b + d
    and a with StapledStepBoundAtCold at slack 1/1200 and bar 1/75):
    17/1600 + 1/1200 < 1/80, UnboundedCold, and the scoreboard's hstep.
(3) stapledStepBoundAtCold_zero_forces_global_nonpos_tiltSlope_and_arch_squeeze,
    lastColdOf_double_twoLoop_sandwich_of_endpoint_defects,
    endpoint_sandwich_of_uvColdTiltTwoLoopSandwich,
    simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D,
    su2_twoStage_241_endpoint_unboundedCold_hasymp_and_clayComplete4D: WHAT SLACK 0 ASKS,
    AND THE ENDPOINT FORM. FROM a box whose swap defect at b is below the bar and
    StapledStepBoundAtCold at slack 0: the tilt slope is at most 0 at every tilt of
    [0, 1], the tilted defect is antitone on [0, 1], and it lies between the swap defect of
    the doubled box at beta and that of the box at b. FROM the two endpoint bounds at a box
    N (with b the last cold value of N and D2 the Caswell-Jones increment at b: the swap
    defect of the doubled box at b + D2 - C_rem / b^2 is at most 1/80, and above 1/80 at
    every dial value beyond b + D2 + C_rem / b^2):
    |lastCold(2N) - b - c1 log 2 - (51/121) c1^2 log 2 / b| <= C_rem / b^2. Root 942's
    UVColdTiltTwoLoopSandwichAboveHyp gives the lower endpoint bound, and that the last
    cold value of the doubled box is not beyond b + D2 + C_rem / b^2. For a simply
    connected group with a carrier of the group's dimension whose plaquette function is
    the group's and whose c_R is the Killing ratio, and a base side at least 13728: FROM
    hcross (CompactWindowColdGainHyp from the Dobrushin ceiling to the entrance threshold
    of the two-loop range) and hend (the two endpoint bounds at every box whose last cold
    value is at or above that threshold): UnboundedCold, the last cold schedule tends to
    infinity, the scoreboard's hstep, and a unique scale Lambda with the two-loop
    asymptotics of the last cold schedule; and FROM these with root 626's bundle on every
    two-loop schedule and the Layer-3B statement of the identity cover: the structures
    GroundedYangMills4D, ClayCompleteYangMills4D and ClayCompleteFaithfulYangMills4D are
    inhabited. The same for SU(2) with the anchor 241/2000 and a base side that the
    statement supplies.
(4) casimir_mismatch_dyadicIncrement_gap_eq,
    casimir_mismatch_refutes_twoLoop_invSq_steps_and_uvColdTiltSandwich: THE INCREMENT
    FIXES THE CARRIER'S c_R. The Caswell-Jones increments of two carriers differ by
    (11 / (24 pi^2)) (c_R1 - c_R2) log 2 plus a term of order 1 / b; the constant is not 0
    when the two c_R differ. So a sequence that tends to infinity and obeys the two-loop
    step with remainder C / b^2 for a carrier whose c_R is the Killing ratio obeys it for
    no carrier with another c_R, at any constant; and FROM the last cold schedule tending
    to infinity with that step, root 942's statement for a carrier with another c_R is
    false at every threshold and every constant.

HOW IT MEETS THE OTHER ROOTS. It works on the statements S1 and S2 of the finish line (the
step row hstep of the scoreboard). Root 942 asks S1 at slack 0 on every cold tilt; (3)
shows that this is the statement that the tilted defect falls along the whole tilt, and
gives the same conclusions FROM two bounds on the swap defect of the doubled box alone
(the endpoint form; root 942's statement gives it, the upper bound through the library's
hot_above_lastColdOf). (1) and (2) give a step with
positive slack from one mean under Wilson's weight at tilt 0 and a bound of the curvature,
a difference of two variances in which the terms of the order of the volume cancel; with
the slack 1/90 it is root 945's free landing for S2. Against the scoreboard: hstep is
reached FROM hcross and hend, or FROM hwin; S1 and S2 are traded for these statements and
none of the six hypotheses is removed. (4) says with which c_R the increment of S1 is to
be asked.

ITS STRENGTH. (1), the first statement of (3) and the first statement of (4) have no
hypothesis beyond the ones they name. The transfers of (2) take the mean at tilt 0 and the
bound of the curvature; scoreboard_hstep_of_window_bulkCancelled_slack1200 takes hwin; the
two welds of (3) take hcross and hend, and for the three structures root 626's bundle and
the Layer-3B statement; the second statement of (4) takes the two-loop step of the
sequence for the carrier of the Killing ratio. No statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1), the first and third statements of (2) and the first of
(3): every compact second countable Hausdorff group with a continuous plaquette function,
every a, b, beta, every box side. The rest of (2): every compact connected simple Lie
group. The second and third statements of (3): every compact connected simple Lie group
with a faithful carrier. The welds of (3): simply connected compact connected simple Lie
groups with a faithful carrier of the group's dimension, plaquette function the group's,
c_R the Killing ratio, a positive confinement scale, base side at least 13728; SU(2). (4):
every compact
group with two faithful carriers; every compact connected simple Lie group for the
refutation.

THE CONTROL WORKS: the false claim (for SU(2), a box whose swap defect at 1 is below 1/75
and a step from 1 to 2 at slack 0, the tilt slope at the tilt 1/2 is positive; the module
proves it is at most 0) is rejected with a type mismatch at the claim, LEAN_RC=1.

Every one of the fourteen names of the module's header is a declaration of the module; its
probe has fifteen axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

noncomputable section

local instance instNeZeroTwoMulBCTC (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMulBCTC (k M : ℕ) [NeZero M] : NeZero (2 ^ k * M) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne M)⟩

/-! ## Section 1. Bulk-cancelled tilt second derivative and affine Taylor defect integration -/

/-- Bulk-cancelled second derivative of `tiltDefect` (`(d / dt) tiltSlope`, `poc8` Bed 8A):
    twice the half-box tilted remainder variance minus the full-box tilted remainder variance,
    cancelling extensive `2 * (8 L^4) - 16 L^4 = 0` bulk remainder fluctuations. -/
def tiltCurvature
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  2 * expVar G (fun V ↦ wilsonAction4D s b V + t * remHalf G s a β b L V)
        (remHalf G s a β b L) -
    expVar G (fun W ↦ wilsonAction4D s b W + t * remFull G s a β b L W)
      (remFull G s a β b L)

/-- Exact second-derivative identity (`poc8` Bed 8A): `(d / dt) tiltSlope G s a beta b L t` equals
    `2 * expVar_t(remHalf) - expVar_t(remFull)` (`tiltCurvature G s a beta b L t`). -/
theorem hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ) [NeZero L] (t : ℝ) :
    HasDerivAt (tiltSlope G s a β b L)
      (2 * expVar G (fun V ↦ wilsonAction4D s b V + t * remHalf G s a β b L V)
            (remHalf G s a β b L) -
        expVar G (fun W ↦ wilsonAction4D s b W + t * remFull G s a β b L W)
          (remFull G s a β b L)) t ∧
    HasDerivAt (tiltSlope G s a β b L) (tiltCurvature G s a β b L t) t := by
  have hSh : Continuous fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hSf : Continuous fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W :=
    continuous_wilsonAction4D_tilt G hs b
  have hRh : Continuous (remHalf G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
  have hRf : Continuous (remFull G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
  have hmh : HasDerivAt
      (fun τ : ℝ ↦ expMean G (fun V ↦ wilsonAction4D s b V + τ * remHalf G s a β b L V)
        (remHalf G s a β b L))
      (expVar G (fun V ↦ wilsonAction4D s b V + t * remHalf G s a β b L V)
        (remHalf G s a β b L)) t :=
    hasDerivAt_expMean_tilt G hSh hRh hRh t
  have hmf : HasDerivAt
      (fun τ : ℝ ↦ expMean G (fun W ↦ wilsonAction4D s b W + τ * remFull G s a β b L W)
        (remFull G s a β b L))
      (expVar G (fun W ↦ wilsonAction4D s b W + t * remFull G s a β b L W)
        (remFull G s a β b L)) t :=
    hasDerivAt_expMean_tilt G hSf hRf hRf t
  have hcomb : HasDerivAt (tiltSlope G s a β b L)
      (2 * expVar G (fun V ↦ wilsonAction4D s b V + t * remHalf G s a β b L V)
            (remHalf G s a β b L) -
        expVar G (fun W ↦ wilsonAction4D s b W + t * remFull G s a β b L W)
          (remFull G s a β b L)) t := by
    have h := (hmh.const_mul 2).sub hmf
    exact h
  exact ⟨hcomb, hcomb⟩

/-- Connects `tiltSlope` at `t = 0` to `ymExpect4D` and integrates upper and lower bounds on the
    bulk-cancelled `tiltCurvature` into affine slope bounds on `[0, 1]` plus the `(1 / 2) * c_curv`
    quadratic Taylor upper bound on `swapDefect4D G s beta (2 * L)`. -/
theorem tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ) [NeZero L] :
    tiltSlope G s a β b L 0 =
      2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) ∧
    (∀ {c_hi : ℝ}, (∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ c_hi) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        tiltSlope G s a β b L t ≤ tiltSlope G s a β b L 0 + c_hi * t) ∧
      (0 ≤ β → 0 ≤ b →
        swapDefect4D G s β (2 * L) ≤
          swapDefect4D G s b L + tiltSlope G s a β b L 0 + (1 / 2 : ℝ) * c_hi)) ∧
    (∀ {c_lo : ℝ}, (∀ τ ∈ Set.Icc (0 : ℝ) 1, -c_lo ≤ tiltCurvature G s a β b L τ) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tiltSlope G s a β b L 0 - c_lo * t ≤ tiltSlope G s a β b L t) := by
  have hzero : tiltSlope G s a β b L 0 =
      2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) := by
    unfold tiltSlope
    rw [(tilted_at_zero_eq_wilson G s b (remHalf G s a β b L) (remHalf G s a β b L)).2,
      (tilted_at_zero_eq_wilson G s b (remFull G s a β b L) (remFull G s a β b L)).2]
  have hder : ∀ x : ℝ, HasDerivAt (tiltSlope G s a β b L) (tiltCurvature G s a β b L x) x :=
    fun x ↦ (hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar hs a β b L x).2
  refine ⟨hzero, fun {c_hi} hhi ↦ ?_, fun {c_lo} hlo t ht ↦ ?_⟩
  · have hsl_hi : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tiltSlope G s a β b L t ≤ tiltSlope G s a β b L 0 + c_hi * t := by
      intro t ht
      have hsub := sub_le_mul_of_deriv_le hder hhi ht
      linarith
    refine ⟨hsl_hi, fun hβ hb ↦ ?_⟩
    have hdef_der : ∀ x : ℝ, HasDerivAt (tiltDefect G s a β b L) (tiltSlope G s a β b L x) x :=
      fun x ↦ hasDerivAt_tiltDefect G hs a β b L x
    have haff := le_add_of_deriv_le_affine (a := tiltSlope G s a β b L 0) (v := (1 / 2 : ℝ) * c_hi)
      hdef_der (fun x hx ↦ by
        have h1 := hsl_hi x hx
        linarith)
    rw [tiltDefect_one G hs a hβ hb L, tiltDefect_zero G s a β b L] at haff
    exact haff
  · have hneg_der : ∀ x : ℝ,
        HasDerivAt (fun τ : ℝ ↦ -tiltSlope G s a β b L τ) (-tiltCurvature G s a β b L x) x :=
      fun x ↦ (hder x).neg
    have hsub := sub_le_mul_of_deriv_le (v := c_lo) hneg_der
      (fun τ hτ ↦ by linarith [hlo τ hτ]) ht
    linarith

/-! ## Section 2. Positive-slack bulk-cancelled transfers for the compact window and scoreboard -/

/-- Discharges `StapledStepBound`, `StapledStepBoundAtCold`, and `StapledReverseBoundAtCold` from
    the `t = 0` (`ymExpect4D`) remainder difference and bounds on the bulk-cancelled
    `tiltCurvature` (`2 * Var_t(remHalf) - Var_t(remFull)`, free of the `O(L^4)` single-box
    variance explosion). -/
theorem stapledStep_and_reverse_of_bulkCancelled_tiltCurvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a b β bar : ℝ) (L : ℕ) [NeZero L] :
    (∀ {c_hi ε : ℝ}, 0 ≤ c_hi →
      2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) + c_hi ≤ ε →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ c_hi) →
      StapledStepBound G s a b β ε L ∧ StapledStepBoundAtCold G s a b β ε bar L) ∧
    (∀ {c_lo ε : ℝ}, 0 ≤ c_lo →
      -ε ≤ 2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a β b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a β b L) - c_lo →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, -c_lo ≤ tiltCurvature G s a β b L τ) →
      StapledReverseBoundAtCold G s a b β ε bar L) := by
  obtain ⟨h0, hup, hdn⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b L
  refine ⟨fun {c_hi ε} hc_nn hmean hcurv ↦ ?_, fun {c_lo ε} hc_nn hmean hcurv t ht _ ↦ ?_⟩
  · have hsb : StapledStepBound G s a b β ε L := by
      intro t ht
      change tiltSlope G s a β b L t ≤ ε
      have h1 := (hup hcurv).1 t ht
      have hct : c_hi * t ≤ c_hi := by nlinarith [mul_nonneg hc_nn (sub_nonneg.mpr ht.2)]
      linarith
    exact ⟨hsb, stapledStepBoundAtCold_of_stapledStepBound G bar hsb⟩
  · have h1 := hdn hcurv t ⟨ht.1.le, ht.2⟩
    have hct : c_lo * t ≤ c_lo := by nlinarith [mul_nonneg hc_nn (sub_nonneg.mpr ht.2)]
    linarith

/-- Positive-slack (`1 / 90`) bulk-cancelled variance-difference criterion directly yielding Root
    945's `CompactWindowColdTiltFreeLandingHyp` and `CompactWindowColdGainHyp`. -/
theorem compactWindowColdTiltFreeLanding_of_bulkCancelled_slack90
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ}
    (hstep : ∃ δ_cross : ℝ, 0 < δ_cross ∧
      ∀ b : ℝ, β_anchor ≤ b → b < β_uv →
        ∀ (N : ℕ) [NeZero N],
          swapDefect4D G L.carrier.wilsonPlaq b N ≤ W9Walk.aW 4 →
          ∃ b' : ℝ, b + δ_cross ≤ b' ∧
            ∃ (a c_hi : ℝ), 0 ≤ c_hi ∧
              2 * ymExpect4D G L.carrier.wilsonPlaq b (boxHalf4D N)
                  (remHalf G L.carrier.wilsonPlaq a b' b N) -
                ymExpect4D G L.carrier.wilsonPlaq b (boxFull4D N)
                  (remFull G L.carrier.wilsonPlaq a b' b N) + c_hi ≤ 1 / 90 ∧
              ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                tiltCurvature G L.carrier.wilsonPlaq a b' b N τ ≤ c_hi) :
    CompactWindowColdTiltFreeLandingHyp L β_anchor β_uv ∧
    (0 ≤ β_anchor → CompactWindowColdGainHyp L β_anchor β_uv) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  obtain ⟨δ_cross, hδ_pos, hst⟩ := hstep
  have hfl : CompactWindowColdTiltFreeLandingHyp L β_anchor β_uv := by
    refine ⟨δ_cross, hδ_pos, fun b hblo hbhi N _ hA4 ↦ ?_⟩
    obtain ⟨b', hb', a, c_hi, hc_nn, hmean, hcurv⟩ := hst b hblo hbhi N hA4
    refine ⟨b', hb', a, ?_⟩
    exact ((stapledStep_and_reverse_of_bulkCancelled_tiltCurvature hs a b b' (1 / 80) N).1
      hc_nn hmean hcurv).2
  exact ⟨hfl, fun hanc_nn ↦ compactWindowColdGain_of_coldTiltFreeLanding L hanc_nn hfl⟩

/-- Direct affine integration bound with positive slack `1 / 1200` (`1 / 80 + 1 / 1200 = 1 / 75`):
    from `swapDefect4D G s b N <= 1 / 80` and `tiltSlope 0 + (1 / 2) * c_hi <= 1 / 1200` under
    `tiltCurvature <= c_hi`, `swapDefect4D G s beta (2 * N) <= 1 / 75` holds regardless of any
    intermediate-tilt bowing. -/
theorem swapDefect4D_le_bar75_of_bulkCancelled_slack1200
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b c_hi : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b) (N : ℕ) [NeZero N]
    (hcold : swapDefect4D G s b N ≤ 1 / 80)
    (hmean :
      2 * ymExpect4D G s b (boxHalf4D N) (remHalf G s a β b N) -
        ymExpect4D G s b (boxFull4D N) (remFull G s a β b N) +
        (1 / 2 : ℝ) * c_hi ≤ 1 / 1200)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b N τ ≤ c_hi) :
    swapDefect4D G s β (2 * N) ≤ 1 / 75 := by
  obtain ⟨h0, hup, _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b N
  have h2N := (hup hcurv).2 hβ hb
  rw [h0] at h2N
  linarith

/-- Positive-slack (`1 / 1200`) window step transfer directly discharging `UnboundedCold` and Root
    941's Scoreboard `hstep`: one doubling of any cold box `N` (`<= 1 / 80`) drops the swap defect
    to `<= 17 / 1600`, and adding slack `1 / 1200` lands at `55 / 4800 < 1 / 80 < 1 / 75`. -/
theorem scoreboard_hstep_of_window_bulkCancelled_slack1200
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hwin : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ b : ℝ, 0 ≤ b → b ≤ B →
        ∀ (N : ℕ) [NeZero N],
          swapDefect4D G L.carrier.wilsonPlaq b N ≤ 17 / 1600 →
          ∃ b' : ℝ, b + δ ≤ b' ∧
            ∃ a : ℝ,
              StapledStepBoundAtCold G L.carrier.wilsonPlaq a b b' (1 / 1200) (1 / 75) N) :
    (17 / 1600 : ℝ) + 1 / 1200 < 1 / 80 ∧
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hgain0 : ColdGainOn (swapDefect4D G L.carrier.wilsonPlaq) 0 := by
    intro B
    obtain ⟨δ, hδ_pos, hst⟩ := hwin B
    refine ⟨δ, hδ_pos, fun b hb0 hbB hc ↦ ?_⟩
    obtain ⟨N₀, hN₀, hA₀⟩ := hc
    have h2N₀_pos : 0 < 2 * N₀ := Nat.mul_pos two_pos hN₀
    let _ : NeZero (2 * N₀) := ⟨h2N₀_pos.ne'⟩
    have h17 : swapDefect4D G L.carrier.wilsonPlaq b (2 * N₀) ≤ 17 / 1600 :=
      doubled_margin L.carrier.interfaceICrit_swapDefect4D hA₀
    obtain ⟨b', hb', a, ha⟩ := hst b hb0 hbB (2 * N₀) h17
    have hgap : swapDefect4D G L.carrier.wilsonPlaq b (2 * N₀) + 1 / 1200 < 1 / 75 := by
      linarith
    have h4N₀ := swapDefect4D_le_of_stapledStepBoundAtCold G hs a
      (by linarith : (0 : ℝ) ≤ b') hb0 (by norm_num : (0 : ℝ) ≤ 1 / 1200) (2 * N₀) hgap ha
    exact ⟨b', hb', 2 * (2 * N₀), Nat.mul_pos two_pos h2N₀_pos, by linarith⟩
  have hcold0 : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) 0 :=
    ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    unboundedCold_of_coldGainOn hgain0 le_rfl hcold0
  exact ⟨by norm_num, hunb, (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mp hunb⟩

/-! ## Section 3. Zero-slack tilt monotonicity characterization and endpoint two-stage welds -/

/-- Exact calculus characterization of zero-slack `StapledStepBoundAtCold` (`poc8` Bed 8A &
    Section 2 analysis): whenever `swapDefect4D G s b N < bar`, requiring `StapledStepBoundAtCold`
    with slack `0` forces `tiltDefect` to be globally non-increasing (`AntitoneOn`) on `[0, 1]`,
    `tiltSlope(t) <= 0` for every `t in [0, 1]`, and `swapDefect4D(beta, 2N) <= tiltDefect(t) <=
    swapDefect4D(b, N)` at all intermediate tilts `t in [0, 1]`. -/
theorem stapledStepBoundAtCold_zero_forces_global_nonpos_tiltSlope_and_arch_squeeze
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b bar : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b) (N : ℕ) [NeZero N]
    (hgap : swapDefect4D G s b N < bar)
    (hbnd : StapledStepBoundAtCold G s a b β 0 bar N) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, tiltSlope G s a β b N t ≤ 0) ∧
    AntitoneOn (tiltDefect G s a β b N) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      swapDefect4D G s β (2 * N) ≤ tiltDefect G s a β b N t ∧
      tiltDefect G s a β b N t ≤ swapDefect4D G s b N) := by
  have hgap' : 0 < bar - swapDefect4D G s b N := by linarith
  have hle_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, tiltDefect G s a β b N t ≤ swapDefect4D G s b N := by
    intro t ht
    have hη : ∀ η : ℝ, 0 < η → η ≤ bar - swapDefect4D G s b N →
        tiltDefect G s a β b N t ≤ swapDefect4D G s b N + η * t := by
      intro η hη0 hηle
      have hf : ContinuousOn (tiltDefect G s a β b N) (Set.Icc 0 1) := fun x _ ↦
        (hasDerivAt_tiltDefect G hs a β b N x).continuousAt.continuousWithinAt
      have hf' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt (tiltDefect G s a β b N)
          (tiltSlope G s a β b N x) (Set.Ici x) x := fun x _ ↦
        (hasDerivAt_tiltDefect G hs a β b N x).hasDerivWithinAt
      have ha0 : tiltDefect G s a β b N 0 ≤ swapDefect4D G s b N + η * 0 := by
        rw [tiltDefect_zero, mul_zero, add_zero]
      have hB : ContinuousOn (fun x : ℝ ↦ swapDefect4D G s b N + η * x) (Set.Icc 0 1) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      have hB' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
          (fun y : ℝ ↦ swapDefect4D G s b N + η * y) η (Set.Ici x) x := by
        intro x _
        have h := ((hasDerivAt_id' x).const_mul η).const_add (swapDefect4D G s b N)
        rw [mul_one] at h
        exact h.hasDerivWithinAt
      have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1,
          tiltDefect G s a β b N x = swapDefect4D G s b N + η * x →
          tiltSlope G s a β b N x < η := by
        intro x hx heq
        have hx1 : η * x ≤ η := mul_le_of_le_one_right hη0.le hx.2.le
        have hbar_le : tiltDefect G s a β b N x ≤ bar := by rw [heq]; linarith
        exact lt_of_le_of_lt (hbnd x hx hbar_le) hη0
      exact image_le_of_deriv_right_lt_deriv_boundary'
        (f := tiltDefect G s a β b N) (f' := tiltSlope G s a β b N) (a := 0) (b := 1) hf hf'
        (B := fun y : ℝ ↦ swapDefect4D G s b N + η * y) (B' := fun _ ↦ η)
        ha0 hB hB' hbound ht
    refine le_of_forall_pos_le_add fun ε hε0 ↦ ?_
    set η := min ε (bar - swapDefect4D G s b N)
    have hη0 : 0 < η := lt_min hε0 hgap'
    have h1 := hη η hη0 (min_le_right _ _)
    have h2 : η * t ≤ η := mul_le_of_le_one_right hη0.le ht.2
    have h3 : η ≤ ε := min_le_left _ _
    linarith
  have hsl_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, tiltSlope G s a β b N t ≤ 0 := fun t ht ↦
    hbnd t ht ((hle_zero t ⟨ht.1, ht.2.le⟩).trans hgap.le)
  have hsl_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, tiltSlope G s a β b N t ≤ 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt1 | rfl
    · exact hsl_Ico t ⟨ht.1, hlt1⟩
    · have hcont : ContinuousAt (tiltSlope G s a β b N) 1 :=
        (hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar hs a β b N 1).2.continuousAt
      by_contra hpos
      have hgt : 0 < tiltSlope G s a β b N 1 := not_le.mp hpos
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hcont
        (tiltSlope G s a β b N 1 / 2) (by linarith)
      set x := max (0 : ℝ) (1 - δ / 2)
      have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨le_max_left 0 (1 - δ / 2), max_lt zero_lt_one (by linarith)⟩
      have hx_dist : dist x 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_mem.2)]
        have hle : 1 - δ / 2 ≤ x := le_max_right 0 (1 - δ / 2)
        linarith
      have hnear := hball hx_dist
      rw [Real.dist_eq] at hnear
      have habs := (abs_lt.mp hnear).1
      have hnonpos := hsl_Ico x hx_mem
      linarith
  have hanti : AntitoneOn (tiltDefect G s a β b N) (Set.Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (tiltDefect G s a β b N)
        (tiltSlope G s a β b N) hlt
        (fun x _ ↦ (hasDerivAt_tiltDefect G hs a β b N x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hasDerivAt_tiltDefect G hs a β b N x)
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁.1.trans hc.1.le, hc.2.le.trans ht₂.2⟩
      have hc_sl : tiltSlope G s a β b N c ≤ 0 := hsl_all c hc_mem
      rw [hceq, div_nonpos_iff] at hc_sl
      rcases hc_sl with ⟨_, hbad⟩ | ⟨hnum, _⟩
      · exfalso; linarith
      · linarith
  refine ⟨hsl_all, hanti, fun t ht ↦ ?_⟩
  have hlo := hanti ht (Set.right_mem_Icc.mpr zero_le_one) ht.2
  have hhi := hanti (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  rw [tiltDefect_one G hs a hβ hb N] at hlo
  rw [tiltDefect_zero G s a β b N] at hhi
  exact ⟨hlo, hhi⟩

/-- Pure endpoint `2 * N` `swapDefect4D` sandwich for `lastColdOf G L (2 * N)` (requiring zero
    intermediate-tilt `t in (0, 1)` arch bound and making `hcR : F.c_R = killingRatio L` explicit).
    Replaces `lastColdOf_double_twoLoop_sandwich_of_coldTilts` of Root 942 without zero-slack
    interior monotonicity. -/
theorem lastColdOf_double_twoLoop_sandwich_of_endpoint_defects
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (_hcR : F.c_R = killingRatio L)
    {N : ℕ} [NeZero N] {C_rem : ℝ}
    (hend_lo :
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80)
    (hend_hi :
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F b
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N)) :
    let b := lastColdOf G L N
    let c₁ := faithfulOneLoopSlope F
    |lastColdOf G L (2 * N) - b - c₁ * Real.log 2 -
      ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / b| ≤
        C_rem / b ^ (2 : ℕ) := by
  intro b c₁
  have hN_pos : 0 < N := NeZero.pos N
  have h2N_pos : 0 < 2 * N := Nat.mul_pos two_pos hN_pos
  set Δ₂ := caswellJonesDyadicIncrement F b
  have hleft : b + Δ₂ - C_rem / b ^ (2 : ℕ) ≤ lastColdOf G L (2 * N) :=
    le_lastColdOf G L h2N_pos hend_lo
  have hright : lastColdOf G L (2 * N) ≤ b + Δ₂ + C_rem / b ^ (2 : ℕ) := by
    by_contra hgt
    have hhot := hend_hi (lastColdOf G L (2 * N)) (not_le.mp hgt)
    have hbar := lastColdOf_bar G L h2N_pos
    linarith
  have hrew : lastColdOf G L (2 * N) - b - c₁ * Real.log 2 -
      ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / b =
      lastColdOf G L (2 * N) - (b + Δ₂) := by
    dsimp [Δ₂, caswellJonesDyadicIncrement, c₁]
    ring
  rw [hrew, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Root 942's `UVColdTiltTwoLoopSandwichAboveHyp` implies the pure `2 * N` endpoint sandwich at
    every `N` (`[NeZero N]`) with `beta_uv <= lastColdOf G L N`. -/
theorem endpoint_sandwich_of_uvColdTiltTwoLoopSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ}
    (huv : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem)
    (N : ℕ) [NeZero N] (hN : β_uv ≤ lastColdOf G L N) :
    let b := lastColdOf G L N
    let Δ₂ := caswellJonesDyadicIncrement F b
    swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
    ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
      lastColdOf G L (2 * N) = β' → False := by
  intro b Δ₂
  have hN_pos : 0 < N := NeZero.pos N
  have hb_pos : 0 < b := lastColdOf_pos G L hN_pos
  have hbar_N : swapDefect4D G L.carrier.wilsonPlaq b N = 1 / 80 := lastColdOf_bar G L hN_pos
  obtain ⟨hnn, ⟨a_lo, ha_lo⟩, hhi⟩ := huv.2 N hN
  have hgap : swapDefect4D G L.carrier.wilsonPlaq b N + 0 < 1 / 75 := by
    rw [hbar_N]; norm_num
  have hle := swapDefect4D_le_of_stapledStepBoundAtCold G L.carrier.continuous_wilsonPlaq a_lo
    hnn hb_pos.le le_rfl N hgap ha_lo
  rw [hbar_N, add_zero] at hle
  refine ⟨hle, fun β' hlt heq ↦ ?_⟩
  have hsand := lastColdOf_double_twoLoop_sandwich_of_coldTilts L F hnn ⟨a_lo, ha_lo⟩ hhi
  dsimp only at hsand
  have hrew : lastColdOf G L (2 * N) - b - faithfulOneLoopSlope F * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ (2 : ℕ) * Real.log 2) / b =
      lastColdOf G L (2 * N) - (b + Δ₂) := by
    dsimp [Δ₂, caswellJonesDyadicIncrement]
    ring
  rw [hrew, abs_le] at hsand
  linarith [hsand.2]

/-- Two-stage master weld across every simply-connected compact simple Lie group `(G, L)` replacing
    Root 942's zero-slack intermediate-tilt `UVColdTiltTwoLoopSandwichAboveHyp` by pure `2 * N`
    endpoint `swapDefect4D` bounds paired with Root 945's free-landing `CompactWindowColdGainHyp`
    and explicit `hcR : F_sc.c_R = killingRatio L`. -/
theorem simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀)
    {C_rem : ℝ}
    (hcross :
      CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim)
        (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem))
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F_sc b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop ∧
    (∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M₀) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M₀) + δ) (2 ^ k * M₀) ≤ 1 / 75) ∧
    (∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0)) ∧
    ((∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
      Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf →
      Nonempty (GroundedYangMills4D G L) ∧
      Nonempty (ClayCompleteYangMills4D G L) ∧
      ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
        Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  have hM₀_pos : 0 < M₀ := by omega
  let _ : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  obtain ⟨hdob_pos, hdob_win, _, _⟩ := simple_dobrushin_cold_window G L
  have hcold_dob : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq)
      (dobrushinColdCeiling L.repDim) :=
    ⟨M₀, hM₀_pos, (hdob_win hdob_pos.le le_rfl).2 hM₀_ge⟩
  set β_uv := uvTwoLoopEntranceThreshold F_sc L.repDim C_rem
  obtain ⟨huv_pos, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc L.repDim C_rem
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_compactWindow_coldGain L hM₀_pos hcold_dob β_uv hcross
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀_pos
  have hstep_invSq : ∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ) := by
    intro m hm
    have hLm_ge : β_uv ≤ dyadicLastColdSchedule G L M₀ m := hm_anchor.trans (hmono hm)
    set N_m := 2 ^ m * M₀
    have h2pow : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * N_m) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      have heq : 2 ^ (m + 1) * M₀ = 2 * N_m := by dsimp [N_m]; ring
      rw [heq]
    have h1pow : dyadicLastColdSchedule G L M₀ m = lastColdOf G L N_m := rfl
    obtain ⟨hlo, hhi⟩ := hend N_m hLm_ge
    have hsand := lastColdOf_double_twoLoop_sandwich_of_endpoint_defects L F_sc hcR hlo hhi
    dsimp only at hsand ⊢
    rwa [h2pow, h1pow]
  have hanc_c1' : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    hc₁_le.trans hm_anchor
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) := by
    have hsq : β_uv ^ (2 : ℕ) ≤ (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) :=
      pow_le_pow_left₀ huv_pos.le hm_anchor 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc1_pos : 0 < faithfulOneLoopSlope F_sc := by
        unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
      nlinarith [hlog2, hc1_pos]
    exact hrem_le.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  obtain ⟨hunb, hex_Λ⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀_pos
      hanc_c1' hanc_uv' hstep_invSq
  have htend : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀_pos).mp hunb
  refine ⟨hunb, htend, (unboundedCold_iff_frequent_compact_ceiling_step G L hM₀_pos).mp hunb,
    hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps L F_sc hplaq hcR hℓ
    hanc_c1' hanc_uv' hstep_invSq hlayer2A hlayer3B

/-- Specialized 4D SU(2) endpoint-only + free-landing two-stage weld anchored at `241 / 2000`. -/
theorem su2_twoStage_241_endpoint_unboundedCold_hasymp_and_clayComplete4D
    (F_su2 : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_su2.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_su2.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem : ℝ}
    (hcross :
      CompactWindowColdGainHyp su2IsCompactConnectedSimpleLieGroup (241 / 2000)
        (uvTwoLoopEntranceThreshold F_su2 2 C_rem))
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold F_su2 2 C_rem ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N →
      let b := lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N
      let Δ₂ := caswellJonesDyadicIncrement F_su2 b
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β' (2 * N)) :
    let L_su2 := su2IsCompactConnectedSimpleLieGroup
    ∃ (M₀ : ℕ) (_ : NeZero M₀), 0 < M₀ ∧
      UnboundedCold (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) ∧
      Tendsto (dyadicLastColdSchedule SU2Group L_su2 M₀) atTop atTop ∧
      (∀ {B : ℝ}, 0 < B →
        ∃ δ : ℝ, 0 < δ ∧
          ∃ᶠ k : ℕ in atTop,
            B ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) ∨
              swapDefect4D SU2Group L_su2.carrier.wilsonPlaq
                (lastColdOf SU2Group L_su2 (2 ^ k * M₀) + δ) (2 ^ k * M₀) ≤ 1 / 75) ∧
      (∃! Λ : ℝ, 0 < Λ ∧
        Tendsto
          (fun m : ℕ ↦
            dyadicLastColdSchedule SU2Group L_su2 M₀ m / F_su2.c_R -
              (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
              (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
                Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
          atTop (𝓝 0)) ∧
      ((∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_su2 ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_su2 ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D SU2Group F_su2.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_su2 β_sc₁ δβ_sc₁ m)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L_su2 F_su2 ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_su2 β_sc₁ δβ_sc₁)) →
        Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L_su2 F_su2 ℓ_conf →
        Nonempty (GroundedYangMills4D SU2Group L_su2) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group L_su2) ∧
        ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith)) := by
  intro L_su2
  obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
  set M₀ : ℕ := N₁ + 1
  have hM₀ : 0 < M₀ := Nat.succ_pos N₁
  let instM₀ : NeZero M₀ := ⟨hM₀.ne'⟩
  have hcold241 : ColdCoupling (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) (241 / 2000) :=
    ⟨M₀, hM₀, hN₁ M₀ (Nat.le_succ N₁) (241 / 2000) (by norm_num) le_rfl⟩
  set β_uv := uvTwoLoopEntranceThreshold F_su2 2 C_rem
  obtain ⟨huv_pos, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_su2 2 C_rem
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_compactWindow_coldGain L_su2 hM₀ hcold241 β_uv hcross
  have hmono : Monotone (dyadicLastColdSchedule SU2Group L_su2 M₀) :=
    monotone_lastColdOf_dyadic SU2Group L_su2 hM₀
  have hstep_invSq : ∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule SU2Group L_su2 M₀
      let c₁ := faithfulOneLoopSlope F_su2
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ) := by
    intro m hm
    have hLm_ge : β_uv ≤ dyadicLastColdSchedule SU2Group L_su2 M₀ m :=
      hm_anchor.trans (hmono hm)
    set N_m := 2 ^ m * M₀
    have h2pow : dyadicLastColdSchedule SU2Group L_su2 M₀ (m + 1) =
        lastColdOf SU2Group L_su2 (2 * N_m) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      have heq : 2 ^ (m + 1) * M₀ = 2 * N_m := by dsimp [N_m]; ring
      rw [heq]
    have h1pow : dyadicLastColdSchedule SU2Group L_su2 M₀ m =
        lastColdOf SU2Group L_su2 N_m := rfl
    obtain ⟨hlo, hhi⟩ := hend N_m hLm_ge
    have hsand := lastColdOf_double_twoLoop_sandwich_of_endpoint_defects L_su2 F_su2 hcR hlo hhi
    dsimp only at hsand ⊢
    rwa [h2pow, h1pow]
  have hanc_c1' : faithfulOneLoopSlope F_su2 ≤
      dyadicLastColdSchedule SU2Group L_su2 M₀ m_anchor :=
    hc₁_le.trans hm_anchor
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_su2 * Real.log 2) *
        (dyadicLastColdSchedule SU2Group L_su2 M₀ m_anchor) ^ (2 : ℕ) := by
    have hsq : β_uv ^ (2 : ℕ) ≤ (dyadicLastColdSchedule SU2Group L_su2 M₀ m_anchor) ^ (2 : ℕ) :=
      pow_le_pow_left₀ huv_pos.le hm_anchor 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_su2 * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc1_pos : 0 < faithfulOneLoopSlope F_su2 := by
        unfold faithfulOneLoopSlope; have := F_su2.hc_R_pos; positivity
      nlinarith [hlog2, hc1_pos]
    exact hrem_le.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  obtain ⟨hunb, hex_Λ⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L_su2 F_su2 hℓ hM₀
      hanc_c1' hanc_uv' hstep_invSq
  have htend : Tendsto (dyadicLastColdSchedule SU2Group L_su2 M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule SU2Group L_su2 hM₀).mp hunb
  refine ⟨M₀, instM₀, hM₀, hunb, htend,
    (unboundedCold_iff_frequent_compact_ceiling_step SU2Group L_su2 hM₀).mp hunb,
    hex_Λ, fun hlayer2A hlayer3B ↦ ?_⟩
  exact clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps L_su2 F_su2 hplaq hcR hℓ
    hanc_c1' hanc_uv' hstep_invSq hlayer2A hlayer3B

/-! ## Section 4. Casimir-mismatch refutation of inverse-square two-loop step matching -/

/-- Exact `O(1)` asymptotic gap between two faithful carriers with `F1.c_R != F2.c_R` (`poc8`
    Foil 8C-1): `caswellJonesDyadicIncrement F1 b - caswellJonesDyadicIncrement F2 b` converges as
    `b -> +infty` to the strictly nonzero limit `(11 / (24 * pi^2)) * (F1.c_R - F2.c_R) * log 2`. -/
theorem casimir_mismatch_dyadicIncrement_gap_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d₁ d₂ : ℕ} (F₁ : FaithfulGaugeCarrier G d₁) (F₂ : FaithfulGaugeCarrier G d₂) :
    let δc₁ := (11 / (24 * Real.pi ^ 2)) * (F₁.c_R - F₂.c_R)
    (∀ b : ℝ, caswellJonesDyadicIncrement F₁ b - caswellJonesDyadicIncrement F₂ b =
      δc₁ * Real.log 2 +
        ((51 / 121 : ℝ) * ((faithfulOneLoopSlope F₁) ^ (2 : ℕ) -
          (faithfulOneLoopSlope F₂) ^ (2 : ℕ)) * Real.log 2) / b) ∧
    (F₁.c_R ≠ F₂.c_R → δc₁ * Real.log 2 ≠ 0) ∧
    Tendsto
      (fun b : ℝ ↦ caswellJonesDyadicIncrement F₁ b - caswellJonesDyadicIncrement F₂ b)
      atTop (𝓝 (δc₁ * Real.log 2)) := by
  intro δc₁
  have hdiff_c1 : faithfulOneLoopSlope F₁ - faithfulOneLoopSlope F₂ = δc₁ := by
    dsimp [δc₁]
    unfold faithfulOneLoopSlope
    ring
  have hform : ∀ b : ℝ, caswellJonesDyadicIncrement F₁ b - caswellJonesDyadicIncrement F₂ b =
      δc₁ * Real.log 2 +
        ((51 / 121 : ℝ) * ((faithfulOneLoopSlope F₁) ^ (2 : ℕ) -
          (faithfulOneLoopSlope F₂) ^ (2 : ℕ)) * Real.log 2) / b := by
    intro b
    unfold caswellJonesDyadicIncrement
    rw [← hdiff_c1]
    ring
  have hne : F₁.c_R ≠ F₂.c_R → δc₁ * Real.log 2 ≠ 0 := by
    intro hne_cR
    have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hpi : (11 / (24 * Real.pi ^ 2) : ℝ) ≠ 0 := by
      have hp : 0 < Real.pi := Real.pi_pos
      positivity
    have hsub : F₁.c_R - F₂.c_R ≠ 0 := sub_ne_zero.mpr hne_cR
    dsimp [δc₁]
    exact mul_ne_zero (mul_ne_zero hpi hsub) hlog2
  have htend : Tendsto
      (fun b : ℝ ↦ caswellJonesDyadicIncrement F₁ b - caswellJonesDyadicIncrement F₂ b)
      atTop (𝓝 (δc₁ * Real.log 2)) := by
    have h1 : Tendsto (fun b : ℝ ↦
        ((51 / 121 : ℝ) * ((faithfulOneLoopSlope F₁) ^ (2 : ℕ) -
          (faithfulOneLoopSlope F₂) ^ (2 : ℕ)) * Real.log 2) * b⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul
        ((51 / 121 : ℝ) * ((faithfulOneLoopSlope F₁) ^ (2 : ℕ) -
          (faithfulOneLoopSlope F₂) ^ (2 : ℕ)) * Real.log 2)
    have h2 : Tendsto (fun b : ℝ ↦
        δc₁ * Real.log 2 +
          ((51 / 121 : ℝ) * ((faithfulOneLoopSlope F₁) ^ (2 : ℕ) -
            (faithfulOneLoopSlope F₂) ^ (2 : ℕ)) * Real.log 2) / b)
        atTop (𝓝 (δc₁ * Real.log 2)) := by
      simpa only [add_zero, div_eq_mul_inv] using tendsto_const_nhds.add h1
    exact h2.congr fun b ↦ (hform b).symm
  exact ⟨hform, hne, htend⟩

/-- Explicit Casimir-mismatch refutation theorem (`poc8` Foil 8C-1):
    1. Along **any** divergent sequence `L_seq -> +infty` satisfying `O(1 / b^2)` two-loop step
       matching for `F_true`, **every** carrier `F_bad` with `F_bad.c_R != F_true.c_R` refutes
       `O(1 / b^2)` two-loop step matching for every anchor `m_bad` and constant `C_bad`.
    2. In particular, along any unbounded `dyadicLastColdSchedule G L M0` matching the true Killing
       ratio (`F_sc.c_R = killingRatio L`), **every** carrier `F_bad` with
       `F_bad.c_R != killingRatio L` refutes `UVColdTiltTwoLoopSandwichAboveHyp L F_bad beta_uv
       C_bad` for **all** `beta_uv, C_bad : R`! -/
theorem casimir_mismatch_refutes_twoLoop_invSq_steps_and_uvColdTiltSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_bad : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (F_bad : FaithfulGaugeCarrier G d_bad)
    (hcR_sc : F_sc.c_R = killingRatio L) (hmismatch : F_bad.c_R ≠ killingRatio L) :
    (∀ {L_seq : ℕ → ℝ} {m_true : ℕ} {C_true : ℝ},
      Tendsto L_seq atTop atTop →
      (∀ m ≥ m_true,
        |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_sc (L_seq m)| ≤
          C_true / (L_seq m) ^ (2 : ℕ)) →
      ∀ (m_bad : ℕ) (C_bad : ℝ),
        ¬ (∀ m ≥ m_bad,
            |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_bad (L_seq m)| ≤
              C_bad / (L_seq m) ^ (2 : ℕ))) ∧
    (∀ {M₀ : ℕ} [NeZero M₀] {m_true : ℕ} {C_true : ℝ},
      Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop →
      (∀ m ≥ m_true,
        |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
          caswellJonesDyadicIncrement F_sc (dyadicLastColdSchedule G L M₀ m)| ≤
            C_true / (dyadicLastColdSchedule G L M₀ m) ^ (2 : ℕ)) →
      ∀ (β_uv C_bad : ℝ),
        ¬ UVColdTiltTwoLoopSandwichAboveHyp L F_bad β_uv C_bad) := by
  have hne_cR : F_bad.c_R ≠ F_sc.c_R := by rwa [hcR_sc]
  obtain ⟨_, hgap_ne, hgap_tend⟩ := casimir_mismatch_dyadicIncrement_gap_eq F_bad F_sc
  set gap := (11 / (24 * Real.pi ^ 2)) * (F_bad.c_R - F_sc.c_R) * Real.log 2
  have hgap_pos : 0 < |gap| := abs_pos.mpr (hgap_ne hne_cR)
  have hrefute_seq : ∀ {L_seq : ℕ → ℝ} {m_true : ℕ} {C_true : ℝ},
      Tendsto L_seq atTop atTop →
      (∀ m ≥ m_true,
        |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_sc (L_seq m)| ≤
          C_true / (L_seq m) ^ (2 : ℕ)) →
      ∀ (m_bad : ℕ) (C_bad : ℝ),
        ¬ (∀ m ≥ m_bad,
            |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_bad (L_seq m)| ≤
              C_bad / (L_seq m) ^ (2 : ℕ)) := by
    intro L_seq m_true C_true htop htrue m_bad C_bad hbad
    have hcomp_gap : Tendsto
        (fun m : ℕ ↦
          |caswellJonesDyadicIncrement F_bad (L_seq m) -
            caswellJonesDyadicIncrement F_sc (L_seq m)|)
        atTop (𝓝 |gap|) :=
      (hgap_tend.comp htop).abs
    have hinv_sq : Tendsto (fun m : ℕ ↦ (|C_true| + |C_bad|) / (L_seq m) ^ (2 : ℕ))
        atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun m : ℕ ↦ (L_seq m) ^ (2 : ℕ)) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp htop
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hsq_top).const_mul (|C_true| + |C_bad|)
    have hev_hi : ∀ᶠ m : ℕ in atTop,
        |gap| / 2 <
          |caswellJonesDyadicIncrement F_bad (L_seq m) -
            caswellJonesDyadicIncrement F_sc (L_seq m)| :=
      hcomp_gap.eventually (lt_mem_nhds (by linarith))
    have hev_lo : ∀ᶠ m : ℕ in atTop,
        (|C_true| + |C_bad|) / (L_seq m) ^ (2 : ℕ) < |gap| / 2 :=
      hinv_sq.eventually (gt_mem_nhds (by linarith))
    have hev_m : ∀ᶠ m : ℕ in atTop, m_true ≤ m ∧ m_bad ≤ m :=
      (eventually_ge_atTop m_true).and (eventually_ge_atTop m_bad)
    obtain ⟨m, ⟨hgt_gap, hlt_inv⟩, hm_tr, hm_bd⟩ := ((hev_hi.and hev_lo).and hev_m).exists
    have h1 := htrue m hm_tr
    have h2 := hbad m hm_bd
    have h1' : |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_sc (L_seq m)| ≤
        |C_true| / (L_seq m) ^ (2 : ℕ) :=
      h1.trans (div_le_div_of_nonneg_right (le_abs_self C_true) (sq_nonneg _))
    have h2' : |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_bad (L_seq m)| ≤
        |C_bad| / (L_seq m) ^ (2 : ℕ) :=
      h2.trans (div_le_div_of_nonneg_right (le_abs_self C_bad) (sq_nonneg _))
    have htri :
        |caswellJonesDyadicIncrement F_bad (L_seq m) -
          caswellJonesDyadicIncrement F_sc (L_seq m)| ≤
        |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_sc (L_seq m)| +
        |L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_bad (L_seq m)| := by
      have heq : caswellJonesDyadicIncrement F_bad (L_seq m) -
          caswellJonesDyadicIncrement F_sc (L_seq m) =
          (L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_sc (L_seq m)) -
          (L_seq (m + 1) - L_seq m - caswellJonesDyadicIncrement F_bad (L_seq m)) := by ring
      rw [heq]
      exact abs_sub _ _
    have hsum_div : |C_true| / (L_seq m) ^ (2 : ℕ) + |C_bad| / (L_seq m) ^ (2 : ℕ) =
        (|C_true| + |C_bad|) / (L_seq m) ^ (2 : ℕ) := (add_div _ _ _).symm
    linarith
  refine ⟨hrefute_seq, fun {M₀} _ {m_true} {C_true} htop htrue β_uv C_bad huv_bad ↦ ?_⟩
  obtain ⟨m_anc, hm_anc⟩ := (htop.eventually (eventually_ge_atTop β_uv)).exists
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀_pos
  have hbad_steps : ∀ m ≥ m_anc,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        caswellJonesDyadicIncrement F_bad (dyadicLastColdSchedule G L M₀ m)| ≤
          C_bad / (dyadicLastColdSchedule G L M₀ m) ^ (2 : ℕ) := by
    intro m hm
    have hLm_ge : β_uv ≤ dyadicLastColdSchedule G L M₀ m := hm_anc.trans (hmono hm)
    set N_m := 2 ^ m * M₀
    have h2pow : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * N_m) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      have heq : 2 ^ (m + 1) * M₀ = 2 * N_m := by dsimp [N_m]; ring
      rw [heq]
    have h1pow : dyadicLastColdSchedule G L M₀ m = lastColdOf G L N_m := rfl
    obtain ⟨hnn, hlo, hhi⟩ := huv_bad.2 N_m hLm_ge
    have hsand := lastColdOf_double_twoLoop_sandwich_of_coldTilts L F_bad hnn hlo hhi
    dsimp only at hsand
    have hrew : lastColdOf G L (2 * N_m) - lastColdOf G L N_m -
        faithfulOneLoopSlope F_bad * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_bad) ^ (2 : ℕ) * Real.log 2) /
          lastColdOf G L N_m =
        lastColdOf G L (2 * N_m) - lastColdOf G L N_m -
          caswellJonesDyadicIncrement F_bad (lastColdOf G L N_m) := by
      unfold caswellJonesDyadicIncrement
      ring
    rw [hrew] at hsand
    rwa [h2pow, h1pow]
  exact hrefute_seq htop htrue m_anc C_bad hbad_steps

end

end Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
