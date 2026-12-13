/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
import Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Log-Growing Subgrid Two-Loop Two-Point Matching, Hasenfratz Scale, and UV-Window Layer-2A Weld

WHAT IT BINDS. The four-dimensional Wilson lattice two-point function of the canonically rescaled
24-face hypercube cell field on the dyadic two-loop four-torus, the Caswell-Jones two-loop radial
model and cubic-logarithm matching weight, the Hasenfratz-Hasenfratz transmuted continuum scale,
the spanning-cut-set small-field good event, and the UV-window two-loop Layer-2A target bundles of
Root 883.

WHAT THE MODULE PROVES.

* LSTM0 (`hasenfratzLambdaYM`, `logSubgridDepth`, `logSubgridDepth_pow_and_log_bounds`,
  `movingOctave_s1_log_cancellation`): defines the positive Hasenfratz-transmuted continuum scale
  `hasenfratzLambdaYM` and the logarithmically growing moving-octave subgrid depth
  `logSubgridDepth`, proving inverse-square logarithmic discretization decay
  (1 / 2^(logSubgridDepth r))^2 <= 1 / (16 * (log(1 / r))^2), logarithmic depth growth, and exact
  cancellation of the coarse octave index s1 between the one-loop running inverse coupling and the
  coarse-to-pair logarithmic shift onto log(1 / (Lambda_YM * d_x)).
* LSTM1 (`constSubgrid_twoLoopWeight_diverges_foil`,
  `mismatchedScale_twoLoopWeight_tendsto_pos_foil`): proves that any constant subgrid depth leaves
  a two-loop-weighted Brillouin discretization error diverging to +infinity as r -> 0+, and that
  replacing the transmuted scale by twice the scale leaves a non-vanishing weighted residual
  converging to 2 * c_AF * log 2 > 0.
* LSTM2 (`condExpectMatch4D`, `condSiteCorr2Match4D`, `SpanningCutSetLogSubgridTwoLoopCoarseHyp`,
  `hmatch_uvWindow_of_spanningCutSet_logSubgrid`, `hcoarse_af_of_hmatch_uvWindow`): excises
  large-field configurations from the rescaled two-point function via the spanning-cut-set good
  event at the dyadic base radius along any divergent coupling schedule, discharges all five
  two-loop matching conjuncts (positivity of c_AF and Lambda_YM, continuity of the cut two-loop
  model on (0, infinity), eventual equality with the two-loop radial model near 0, and
  two-loop-weighted lattice two-point matching) from `SpanningCutSetLogSubgridTwoLoopCoarseHyp`,
  and derives the one-loop coarse asymptotic-freedom clause of Root 626.
* LSTM3 (`uvWindowSpanningCutSet_and_goodEvent_of_clauses`): assembles both UV-window two-loop
  Layer-2A target bundles of Root 883 and the spanning-cut-set Layer-2A bundle of Root 626 from the
  UV-window annulus exponential-moment clause together with the midpoint rotation, two-loop
  two-point matching, and planar-square Ursell floor clauses.
* LSTM4 (`zero_beta_siteCorr2_eventually_zero_on_pairWindow`,
  `zero_beta_refutes_latticeTwoPointMatch_twoLoop`): at zero coupling with divergent torus-growth
  exponent, proves eventual vanishing of the rescaled lattice two-point function across the
  off-diagonal pair window and unconditionally refutes two-loop lattice two-point matching against
  every model agreeing near 0 with a positive-amplitude two-loop radial model.

THE DOMAIN OF THE THEOREMS. LSTM0 and LSTM1 hold on real running-coupling and two-loop model
parameters with positive confinement scale, positive lattice base side, and positive scale
Lambda_YM. LSTM2, LSTM3, and LSTM4 hold on compact connected simple Lie groups and faithful matrix
gauge carriers over four-dimensional dyadic tori.
GRADE AT ENTRY (2026-12-08, the desk; root 935).

WHAT IT BINDS. Wilson's two-point function siteCorr of the rescaled 24-face cell field on the
dyadic two-loop torus, the two-loop radial model twoLoopModelRadial with its matching weight
twoLoopMatchWeight, the spanning-cut-set event spanningCutSetGoodEvent4D at the dyadic base
radius, the clause hmatch (LatticeTwoPointMatch) of root 883's two short-distance bundles,
those bundles themselves and root 626's bundle CoverSpanningCutSetLayer2AHyp.

WHAT IT PROVES.
(1) LSTM0 (hasenfratzLambdaYM, logSubgridDepth, logSubgridDepth_pow_and_log_bounds,
    movingOctave_s1_log_cancellation): a positive scale built from the crossing coupling and
    a matching constant; a subgrid depth that grows like log log(1/r), with
    4 log(1/r) <= 2^depth and (1 / 2^depth)^2 <= 1 / (16 log(1/r)^2); the coarse octave index
    s1 cancels between the one-loop inverse coupling and the shift from the coarse octave to
    the pair distance, leaving log(1 / (Lambda d_x)).
(2) LSTM1 (constSubgrid_twoLoopWeight_diverges_foil,
    mismatchedScale_twoLoopWeight_tendsto_pos_foil): with a constant subgrid depth the
    weighted discretization error tends to infinity as r tends to 0; with the scale doubled
    the weighted difference of the two models tends to 2 c_AF log 2 > 0.
(3) LSTM2 (condExpectMatch4D, condSiteCorr2Match4D, SpanningCutSetLogSubgridTwoLoopCoarseHyp,
    hmatch_uvWindow_of_spanningCutSet_logSubgrid, hcoarse_af_of_hmatch_uvWindow): from a
    schedule that tends to infinity, F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq and
    SpanningCutSetLogSubgridTwoLoopCoarseHyp, the five conjuncts of hmatch (c_AF > 0,
    Lambda_YM > 0, the model continuous on (0, infinity) and equal to twoLoopModelRadial near
    0, LatticeTwoPointMatch with the two-loop weight); from hmatch at
    c_AF = cAFCube and the agreement of the carrier, the one-loop coarse clause of root 626.
(4) LSTM3 (uvWindowSpanningCutSet_and_goodEvent_of_clauses): from the four clauses hmgf (on
    the spanning-cut-set event, for 1 <= R with R a_m <= delta_uv / 16), hmid, hmatch and
    hUrs, along a schedule that tends to infinity, the three bundles
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp, CoverUVWindowGoodEventTwoLoopLayer2AHyp and
    CoverSpanningCutSetLayer2AHyp.
(5) LSTM4 (zero_beta_siteCorr2_eventually_zero_on_pairWindow,
    zero_beta_refutes_latticeTwoPointMatch_twoLoop): at the coupling 0 with a torus exponent
    that tends to infinity the rescaled two-point function vanishes eventually on the pair
    window, so LatticeTwoPointMatch is false at the schedule 0 against every model that
    equals near 0 a two-loop radial model of positive amplitude.

HOW IT MEETS THE OTHER ROOTS. With roots 933 and 934 the three clauses hUrs, hmid, hmatch of
root 883's bundle are each reduced to one statement about the ensemble conditioned on the
small-field event, and (4) says what the bundle then asks: the clause hmgf at the
spanning-cut-set event, the clause the ladder line of the proof works on.

ITS STRENGTH. The clause hmatch is derived from SpanningCutSetLogSubgridTwoLoopCoarseHyp, a
hypothesis: there are eps0 > 0 and Lambda_YM > 0 such that for every eps > 0 there is r0 > 0
with, for 0 < r <= r0, 0 < delta, 4 delta <= r, eventually in m beyond the moving octave of
the depth logSubgridDepth r, at every pair x with x 0 within delta of the origin and x 1
within delta of (r, 0, 0, 0): the two-loop weight at r times the distance between the
two-point function CONDITIONED on the spanning-cut-set event and
twoLoopModelRadial (cAFCube) (the two-loop ratio) Lambda_YM at |x 0 - x 1| is at most eps.
The two-loop matching of the conditioned two-point function is asked. The assembly (4) takes
the four clauses as hypotheses and proves none of them.

THE DOMAIN OF ITS THEOREMS. LSTM0, LSTM1: real parameters, a positive confinement scale, a
positive base side, a positive scale. LSTM2 to LSTM4: compact connected simple Lie groups
with a faithful matrix carrier on the dyadic 4D tori; LSTM2 and LSTM3 along schedules that
tend to infinity; in LSTM3 the carrier of the group's own dimension with its plaquette
function and its Killing ratio.

THE CONTROL WORKS: the false claim (LatticeTwoPointMatch holds at the schedule 0 against the
two-loop radial model; the module proves its negation) is rejected with a type mismatch at
the claim, LEAN_RC=1.

Every one of the fourteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D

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
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

noncomputable section

/-! ## Section 0 (LSTM0). Hasenfratz scale, log-growing subgrid depth, and s1 cancellation -/

/-- Hasenfratz-Hasenfratz continuum transmuted scale `Λ_lat * exp(C_match)` absorbing the finite
    one-loop lattice-to-continuum matching constant `C_match`. -/
def hasenfratzLambdaYM {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) (β_cross C_match : ℝ) : ℝ :=
  faithfulTransmutedLambdaYM F ℓ_conf M₁ β_cross * Real.exp C_match

/-- Logarithmically growing subgrid depth `⌈log(log(1 / r)) / log 2⌉ + 2` forcing `(a_{s₁} / r)²`
    to decay as `O(1 / (log(1 / r))²)` under the cubic-logarithm two-loop weight. -/
def logSubgridDepth (r : ℝ) : ℕ :=
  Nat.ceil (Real.log (Real.log (1 / r)) / Real.log 2) + 2

/-- **`LSTM0` (`logSubgridDepth_pow_and_log_bounds`).**
    Whenever `0 < r` and `exp 1 ≤ log(1 / r)`:
    1. `4 * log(1 / r) ≤ 2 ^ (logSubgridDepth r)`;
    2. `(1 / 2 ^ (logSubgridDepth r)) ^ 2 ≤ 1 / (16 * (log(1 / r)) ^ 2)`;
    3. `(logSubgridDepth r : ℝ) * log 2 ≤ log(log(1 / r)) + 3 * log 2`. -/
theorem logSubgridDepth_pow_and_log_bounds {r : ℝ} (_hr : 0 < r)
    (hlog_e : Real.exp 1 ≤ Real.log (1 / r)) :
    4 * Real.log (1 / r) ≤ (2 : ℝ) ^ (logSubgridDepth r) ∧
    (1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 ≤ 1 / (16 * (Real.log (1 / r)) ^ 2) ∧
    (logSubgridDepth r : ℝ) * Real.log 2 ≤
      Real.log (Real.log (1 / r)) + 3 * Real.log 2 := by
  set L : ℝ := Real.log (1 / r)
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hlog_e
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1) hlog_e
    rwa [Real.log_exp 1] at h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℕ := Nat.ceil (Real.log L / Real.log 2)
  have hc_ge : Real.log L / Real.log 2 ≤ (c : ℝ) := Nat.le_ceil _
  have hc_mul_ge : Real.log L ≤ (c : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hc_ge
  have hdiv_nn : 0 ≤ Real.log L / Real.log 2 := div_nonneg (by linarith) hlog2.le
  have hc_lt : (c : ℝ) < Real.log L / Real.log 2 + 1 := Nat.ceil_lt_add_one hdiv_nn
  have hc_mul_le : (c : ℝ) * Real.log 2 ≤ Real.log L + Real.log 2 := by
    have h := mul_lt_mul_of_pos_right hc_lt hlog2
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at h
    exact h.le
  have h2c_ge : L ≤ (2 : ℝ) ^ c := by
    have hexp := Real.exp_le_exp.mpr hc_mul_ge
    rw [Real.exp_log hL_pos] at hexp
    have hpow : Real.exp ((c : ℝ) * Real.log 2) = (2 : ℝ) ^ c := by
      rw [mul_comm (c : ℝ) (Real.log 2), ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    rwa [hpow] at hexp
  have hdepth_eq : (2 : ℝ) ^ (logSubgridDepth r) = 4 * (2 : ℝ) ^ c := by
    change (2 : ℝ) ^ (c + 2) = 4 * (2 : ℝ) ^ c
    rw [pow_add]
    ring
  have h4L : 4 * L ≤ (2 : ℝ) ^ (logSubgridDepth r) := by
    rw [hdepth_eq]
    linarith
  have hsq : (1 / (2 : ℝ) ^ (logSubgridDepth r)) ^ 2 ≤ 1 / (16 * L ^ 2) := by
    have hpos1 : 0 < 4 * L := by positivity
    have hsq_le : (4 * L) ^ 2 ≤ ((2 : ℝ) ^ (logSubgridDepth r)) ^ 2 :=
      pow_le_pow_left₀ hpos1.le h4L 2
    rw [_root_.one_div_pow]
    have h16 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
    rw [← h16]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hpos1) hsq_le
  have hlog_bd : (logSubgridDepth r : ℝ) * Real.log 2 ≤ Real.log L + 3 * Real.log 2 := by
    change ((c + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log L + 3 * Real.log 2
    push_cast
    linarith
  exact ⟨h4L, hsq, hlog_bd⟩

/-- **`LSTM0` (`movingOctave_s1_log_cancellation`).**
    Positivity of `hasenfratzLambdaYM` (`0 < ℓ_conf`, `0 < M₁`) and exact cancellation of the
    moving coarse octave `s₁ : ℕ` between the one-loop running inverse coupling and the
    coarse-to-pair logarithmic shift `log(d_x / twoLoopSpacing ℓ_conf M₁ s₁) + C_match`. -/
theorem movingOctave_s1_log_cancellation
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} (hM₁ : 0 < M₁) (β_cross C_match : ℝ) :
    0 < hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match ∧
    ∀ (s₁ : ℕ) {d_x : ℝ}, 0 < d_x →
      (β_cross / faithfulOneLoopSlope F + (s₁ : ℝ) * Real.log 2) -
        (Real.log (d_x / twoLoopSpacing ℓ_conf M₁ s₁) + C_match) =
        Real.log (1 / (hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match * d_x)) := by
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by
    unfold c₁ faithfulOneLoopSlope
    have hcR := F.hc_R_pos
    positivity
  have hΛ_lat_pos : 0 < faithfulTransmutedLambdaYM F ℓ_conf M₁ β_cross := by
    unfold faithfulTransmutedLambdaYM
    positivity
  have hΛ_pos : 0 < hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match :=
    mul_pos hΛ_lat_pos (Real.exp_pos C_match)
  refine ⟨hΛ_pos, fun s₁ {d_x} hdx ↦ ?_⟩
  have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ s₁ :=
    (twoLoopSpacing_properties hℓ hM₁).1 s₁
  have ha_eq : twoLoopSpacing ℓ_conf M₁ s₁ = ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ s₁) := by
    have h1 := (twoLoopSpacing_properties hℓ hM₁).2.1 s₁
    unfold dyadicConfBase at h1
    have hden : (M₁ : ℝ) * (2 : ℝ) ^ s₁ ≠ 0 := by positivity
    push_cast at h1
    field_simp [hden] at h1 ⊢
    linarith
  have hlog_ratio : Real.log (d_x / twoLoopSpacing ℓ_conf M₁ s₁) =
      Real.log d_x + Real.log ((M₁ : ℝ) / ℓ_conf) + (s₁ : ℝ) * Real.log 2 := by
    have hrew : d_x / twoLoopSpacing ℓ_conf M₁ s₁ =
        (d_x * ((M₁ : ℝ) / ℓ_conf)) * (2 : ℝ) ^ s₁ := by
      rw [ha_eq]
      field_simp [hℓ.ne']
    rw [hrew, Real.log_mul (mul_pos hdx (div_pos hM₁R hℓ)).ne' (pow_ne_zero s₁ two_ne_zero),
      Real.log_mul hdx.ne' (div_pos hM₁R hℓ).ne', Real.log_pow]
  have hlog_Λ : Real.log (hasenfratzLambdaYM F ℓ_conf M₁ β_cross C_match) =
      Real.log ((M₁ : ℝ) / ℓ_conf) - β_cross / c₁ + C_match := by
    unfold hasenfratzLambdaYM faithfulTransmutedLambdaYM
    rw [Real.log_mul (mul_pos (div_pos hM₁R hℓ) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (div_pos hM₁R hℓ).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    dsimp only [c₁]
    ring
  rw [one_div, Real.log_inv, Real.log_mul hΛ_pos.ne' hdx.ne', hlog_ratio, hlog_Λ]
  ring

/-! ## Section 1 (LSTM1). Constant-subgrid linear divergence and 2*Lambda_YM scale-mismatch foils -/

/-- **`LSTM1` (`constSubgrid_twoLoopWeight_diverges_foil`).**
    Foil 3A: for any constant subgrid depth `q_const : ℕ`, `0 < c_disc`, `0 ≤ κ`, and `0 < Λ_YM`,
    the `twoLoopMatchWeight κ Λ_YM r`-weighted Brillouin discretization term
    `c_disc * ((1 / 2 ^ q_const) ^ 2 / (r ^ 8 * (twoLoopLog κ Λ_YM r) ^ 2))` diverges to `+∞` as
    `r → 0+`. -/
theorem constSubgrid_twoLoopWeight_diverges_foil
    (q_const : ℕ) {c_disc κ Λ_YM : ℝ} (hc : 0 < c_disc) (hκ : 0 ≤ κ) (hΛ : 0 < Λ_YM) :
    Tendsto (fun r : ℝ ↦
      twoLoopMatchWeight κ Λ_YM r *
        (c_disc * ((1 / (2 : ℝ) ^ q_const) ^ 2 / (r ^ 8 * (twoLoopLog κ Λ_YM r) ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set α : ℝ := c_disc * (1 / (2 : ℝ) ^ q_const) ^ 2
  have hα : 0 < α := by dsimp only [α]; positivity
  have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale hΛ self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hlin_top : Tendsto (fun r : ℝ ↦ α * Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Tendsto.const_mul_atTop hα hu_top
  refine tendsto_atTop_mono' _ ?_ hlin_top
  filter_upwards [self_mem_nhdsWithin, hu_top.eventually_gt_atTop 1] with r hr hu1
  have hr_pos : 0 < r := hr
  have hlu_nn : 0 ≤ Real.log (Real.log (1 / (Λ_YM * r))) := Real.log_nonneg hu1.le
  have hℓ_ge : Real.log (1 / (Λ_YM * r)) ≤ twoLoopLog κ Λ_YM r := by
    unfold twoLoopLog
    linarith [mul_nonneg hκ hlu_nn]
  have hℓ_pos : 0 < twoLoopLog κ Λ_YM r := lt_of_lt_of_le (lt_trans zero_lt_one hu1) hℓ_ge
  have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
  have hℓ2_ne : (twoLoopLog κ Λ_YM r) ^ 2 ≠ 0 := pow_ne_zero 2 hℓ_pos.ne'
  have hsimp : twoLoopMatchWeight κ Λ_YM r *
      (c_disc * ((1 / (2 : ℝ) ^ q_const) ^ 2 / (r ^ 8 * (twoLoopLog κ Λ_YM r) ^ 2))) =
      α * twoLoopLog κ Λ_YM r := by
    unfold twoLoopMatchWeight
    rw [abs_of_pos hℓ_pos]
    dsimp only [α]
    field_simp [hr8_ne, hℓ2_ne]
  rw [hsimp]
  exact mul_le_mul_of_nonneg_left hℓ_ge hα.le

private lemma tendsto_twoLoopLog_ratio_atTop_lstm (κ a : ℝ) :
    Tendsto (fun u : ℝ ↦ ((u - a) + κ * Real.log (u - a)) / u) atTop (𝓝 1) := by
  have hid : Tendsto (fun u : ℝ ↦ u) atTop atTop := tendsto_id
  have h1 : Tendsto (fun u : ℝ ↦ (u - a) / u) atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℝ ↦ 1 - a / u) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hid)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with u hu
    rw [sub_div, div_self hu]
  have hsub : Tendsto (fun u : ℝ ↦ u - a) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-a) hid
    exact h.congr fun u ↦ by ring
  have h2 : Tendsto (fun u : ℝ ↦ Real.log (u - a) / (u - a)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hsub
  have h3 : Tendsto (fun u : ℝ ↦ κ * (Real.log (u - a) / (u - a) * ((u - a) / u))) atTop
      (𝓝 (κ * (0 * 1))) := (h2.mul h1).const_mul κ
  have h4 : Tendsto (fun u : ℝ ↦ (u - a) / u +
      κ * (Real.log (u - a) / (u - a) * ((u - a) / u))) atTop (𝓝 (1 + κ * (0 * 1))) :=
    h1.add h3
  rw [show (1 : ℝ) + κ * (0 * 1) = 1 by ring] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 a)] with u hu
  have hua : u - a ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt (le_max_right 0 a) hu))
  have hmul : Real.log (u - a) / (u - a) * ((u - a) / u) = Real.log (u - a) / u := by
    rw [div_mul_div_comm, mul_comm (Real.log (u - a)) (u - a), mul_div_mul_left _ _ hua]
  rw [hmul, ← mul_div_assoc, ← add_div]

/-- **`LSTM1` (`mismatchedScale_twoLoopWeight_tendsto_pos_foil`).**
    Foil 3B: for `0 < c_AF`, `0 ≤ κ`, and `0 < Λ_YM`, replacing `Λ_YM` by `2 * Λ_YM` in
    `twoLoopModelRadial` leaves a strictly positive asymptotic weighted residual
    `2 * c_AF * Real.log 2 > 0` under `twoLoopMatchWeight κ Λ_YM`. -/
theorem mismatchedScale_twoLoopWeight_tendsto_pos_foil
    {c_AF κ Λ_YM : ℝ} (hc : 0 < c_AF) (hκ : 0 ≤ κ) (hΛ : 0 < Λ_YM) :
    0 < 2 * c_AF * Real.log 2 ∧
    Tendsto (fun r : ℝ ↦
      twoLoopMatchWeight κ Λ_YM r *
        |twoLoopModelRadial c_AF κ Λ_YM r - twoLoopModelRadial c_AF κ (2 * Λ_YM) r|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * c_AF * Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, ?_⟩
  have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale hΛ self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have h1_ratio : Tendsto (fun u : ℝ ↦ (u + κ * Real.log u) / u) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_twoLoopLog_ratio_atTop_lstm κ 0
  have h2_ratio : Tendsto
      (fun u : ℝ ↦ ((u - Real.log 2) + κ * Real.log (u - Real.log 2)) / u) atTop (𝓝 1) :=
    tendsto_twoLoopLog_ratio_atTop_lstm κ (Real.log 2)
  have hq_lim : Tendsto
      (fun u : ℝ ↦ (u + κ * Real.log u) /
        ((u - Real.log 2) + κ * Real.log (u - Real.log 2))) atTop (𝓝 1) := by
    have hd := h1_ratio.div h2_ratio one_ne_zero
    rw [div_one] at hd
    refine hd.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.log 2 + 1)] with u hu
    have hu0 : u ≠ 0 := by linarith
    exact div_div_div_cancel_right₀ hu0 _ _
  have hdiff_lim : Tendsto
      (fun u : ℝ ↦ (u + κ * Real.log u) -
        ((u - Real.log 2) + κ * Real.log (u - Real.log 2))) atTop (𝓝 (Real.log 2)) := by
    have hinv : Tendsto (fun u : ℝ ↦ 1 - Real.log 2 * u⁻¹) atTop (𝓝 (1 - Real.log 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, sub_zero] at hinv
    have hlog1 : Tendsto Real.log (𝓝 1) (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto
      rwa [Real.log_one] at h
    have hll : Tendsto (fun u : ℝ ↦ Real.log 2 - κ * Real.log (1 - Real.log 2 * u⁻¹))
        atTop (𝓝 (Real.log 2 - κ * 0)) :=
      tendsto_const_nhds.sub ((hlog1.comp hinv).const_mul κ)
    rw [mul_zero, sub_zero] at hll
    refine hll.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.log 2 + 1)] with u hu
    have hu_pos : 0 < u := by linarith
    have hum_pos : 0 < u - Real.log 2 := by linarith
    have hq_eq : 1 - Real.log 2 * u⁻¹ = (u - Real.log 2) / u := by
      field_simp [hu_pos.ne']
    rw [hq_eq, Real.log_div hum_pos.ne' hu_pos.ne']
    ring
  have hcomb_u : Tendsto
      (fun u : ℝ ↦
        let ℓ₁ := u + κ * Real.log u
        let ℓ₂ := (u - Real.log 2) + κ * Real.log (u - Real.log 2)
        c_AF * (ℓ₁ / ℓ₂) * (ℓ₁ / ℓ₂ + 1) * (ℓ₁ - ℓ₂))
      atTop (𝓝 (2 * c_AF * Real.log 2)) := by
    have h : Tendsto
        (fun u : ℝ ↦
          let ℓ₁ := u + κ * Real.log u
          let ℓ₂ := (u - Real.log 2) + κ * Real.log (u - Real.log 2)
          c_AF * (ℓ₁ / ℓ₂) * (ℓ₁ / ℓ₂ + 1) * (ℓ₁ - ℓ₂))
        atTop (𝓝 (c_AF * 1 * (1 + 1) * Real.log 2)) :=
      ((hq_lim.const_mul c_AF).mul
        (hq_lim.add (tendsto_const_nhds (x := (1 : ℝ))))).mul hdiff_lim
    rwa [show c_AF * 1 * (1 + 1) * Real.log 2 = 2 * c_AF * Real.log 2 by ring] at h
  refine (hcomb_u.comp hu_top).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hu_top.eventually_gt_atTop (Real.log 2 + 1)] with r hr hu
  have hr_pos : 0 < r := hr
  set u := Real.log (1 / (Λ_YM * r))
  have hum1 : 1 < u - Real.log 2 := by dsimp only [u]; linarith
  have hu1 : 1 < u := by linarith
  have hlog_le : Real.log (u - Real.log 2) ≤ Real.log u :=
    Real.log_le_log (by linarith) (by linarith)
  have h2Λ_log : Real.log (1 / ((2 * Λ_YM) * r)) = u - Real.log 2 := by
    dsimp only [u]
    have hprod_pos : 0 < Λ_YM * r := mul_pos hΛ hr_pos
    rw [show (2 * Λ_YM) * r = 2 * (Λ_YM * r) by ring, one_div, one_div,
      Real.log_inv, Real.log_inv, Real.log_mul two_ne_zero hprod_pos.ne']
    ring
  set ℓ₁ := u + κ * Real.log u
  set ℓ₂ := (u - Real.log 2) + κ * Real.log (u - Real.log 2)
  have hℓ₂_pos : 0 < ℓ₂ := by
    dsimp only [ℓ₂]
    linarith [mul_nonneg hκ (Real.log_nonneg hum1.le)]
  have hℓ₂_le_ℓ₁ : ℓ₂ ≤ ℓ₁ := by
    dsimp only [ℓ₁, ℓ₂]
    linarith [mul_le_mul_of_nonneg_left hlog_le hκ]
  have hℓ₁_pos : 0 < ℓ₁ := lt_of_lt_of_le hℓ₂_pos hℓ₂_le_ℓ₁
  have htl1 : twoLoopLog κ Λ_YM r = ℓ₁ := rfl
  have hmod1 : twoLoopModelRadial c_AF κ Λ_YM r = c_AF / (r ^ 8 * ℓ₁ ^ 2) := rfl
  have hmod2 : twoLoopModelRadial c_AF κ (2 * Λ_YM) r = c_AF / (r ^ 8 * ℓ₂ ^ 2) := by
    unfold twoLoopModelRadial
    rw [h2Λ_log]
  have hmod_le : twoLoopModelRadial c_AF κ Λ_YM r ≤ twoLoopModelRadial c_AF κ (2 * Λ_YM) r := by
    rw [hmod1, hmod2]
    exact div_le_div_of_nonneg_left hc.le
      (mul_pos (pow_pos hr_pos 8) (sq_pos_of_pos hℓ₂_pos))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ₂_pos.le hℓ₂_le_ℓ₁ 2) (pow_pos hr_pos 8).le)
  have habs_eq : |twoLoopModelRadial c_AF κ Λ_YM r - twoLoopModelRadial c_AF κ (2 * Λ_YM) r| =
      c_AF / (r ^ 8 * ℓ₂ ^ 2) - c_AF / (r ^ 8 * ℓ₁ ^ 2) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmod_le), hmod1, hmod2]
  dsimp only [Function.comp_apply]
  unfold twoLoopMatchWeight
  rw [htl1, abs_of_pos hℓ₁_pos, habs_eq]
  have halg : ∀ (c R L1 L2 : ℝ), R ≠ 0 → L1 ≠ 0 → L2 ≠ 0 →
      (R * L1 ^ 3) * (c / (R * L2 ^ 2) - c / (R * L1 ^ 2)) =
        c * (L1 / L2) * (L1 / L2 + 1) * (L1 - L2) := by
    intro c R L1 L2 hR h1 h2
    field_simp [hR, h1, h2]
    ring
  exact (halg c_AF (r ^ 8) ℓ₁ ℓ₂ (pow_ne_zero 8 hr_pos.ne') hℓ₁_pos.ne' hℓ₂_pos.ne').symm

/-! ## Section 2 (LSTM2). Spanning-cut-set log-subgrid two-loop matching and hcoarse_af weld -/

/-- Conditional Wilson mean on a measurable good event `E ⊆ Link4D N → G`. -/
def condExpectMatch4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (f : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (Set.indicator E f) /
    ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))

/-- Conditional two-point cell correlator on `SpacetimeN 2` under `condExpectMatch4D`. -/
def condSiteCorr2Match4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ) (x : SpacetimeN 2) : ℝ :=
  condExpectMatch4D G s β N E
    (fun U ↦ ∏ i : Fin 2, φ (idxSite N (cellIdx a 2 x i)) U)

private lemma ymExpect4D_indicator_excision_lstm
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

/-- Spanning-cut-set-conditioned log-subgrid two-loop two-point hypothesis:
    there exist `ε₀ > 0` and `Λ_YM > 0` such that along the log-growing moving coarse octave
    `s₁(r) := movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r ≤ m`, the small-field-conditioned
    rescaled two-point function `condSiteCorr2Match4D` matches `twoLoopModelRadial` under
    `twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM`. -/
def SpanningCutSetLogSubgridTwoLoopCoarseHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (ε₀ Λ_YM : ℝ),
    0 < ε₀ ∧ 0 < Λ_YM ∧
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop,
        ∀ (_hsm : movingOctaveSel ℓ_conf M₁ (logSubgridDepth r) r ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let N_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
          let φ_m := rescaledCubeField L_sc.carrier Z_m (β_sc m) (cube4 N_m)
          let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
          twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM r *
            |condSiteCorr2Match4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) a_m E_m
                φ_m x -
              twoLoopModelRadial
                (cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc))
                (twoLoopRatio4D G_sc L_sc) Λ_YM (euclidNorm4 (x 0 - x 1))| ≤ ε

private lemma spanningCutSet_siteCorr2_excision_tendsto_zero_lstm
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
      unfold dyadicConfBase; push_cast; ring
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
    exact (ymExpect4D_indicator_excision_lstm hs_cont (β_sc m) (cube4 N_m) hE_meas hbad_half
      (continuous_plaqCubeCellField hs_cont 0) zero_le_one
      (fun U ↦ abs_plaqCubeCellField_le L_sc.carrier.wilsonPlaq habs_s hs1_pos 0 U)).1
  have hZ_nn : 0 ≤ Z_m := (hZ_pos m).le
  have hφ_bd : ∀ (z : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      |φ_m z U| ≤ 2 * Z_m := by
    intro z U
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
    nlinarith
  have hexc := (ymExpect4D_indicator_excision_lstm hs_cont (β_sc m) (cube4 N_m) hE_meas hbad_half
    hfx_cont (by positivity : 0 ≤ 4 * Z_m ^ 2) hfx_bd).2
  change |ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) f_x -
    condExpectMatch4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) E_m f_x| ≤ ε_exc m
  calc |ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) f_x -
          condExpectMatch4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m) E_m f_x|
      ≤ 4 * (4 * Z_m ^ 2) * ymExpect4D G_sc L_sc.carrier.wilsonPlaq (β_sc m) (cube4 N_m)
          (E_mᶜ.indicator fun _ ↦ (1 : ℝ)) := hexc
    _ ≤ 4 * (4 * Z_m ^ 2) * p_tail m :=
        mul_le_mul_of_nonneg_left hbad_le (by positivity)
    _ = ε_exc m := by dsimp only [ε_exc]; ring

private lemma euclidNorm4_add_le_lstm (a b : Spacetime4) :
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

/-- **`LSTM2` (`hmatch_uvWindow_of_spanningCutSet_logSubgrid`).**
    Discharges all five `hmatch` conjuncts of `CoverUVWindowGoodEventTwoLoopLayer2AHyp` and
    `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` (`0 < c_AF`, `0 < Λ_YM`,
    `ContinuousOn mdl₂ (Ioi 0)`, eventual equality with `twoLoopModelRadial`, and
    `LatticeTwoPointMatch` with `twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM`) from
    `Tendsto β_sc atTop atTop`, `F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq`, and
    `SpanningCutSetLogSubgridTwoLoopCoarseHyp`. -/
theorem hmatch_uvWindow_of_spanningCutSet_logSubgrid
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hcoarse : SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    ∃ (c_AF Λ_YM : ℝ) (mdl₂ : ℝ → ℝ),
      0 < c_AF ∧ 0 < Λ_YM ∧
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
  obtain ⟨ε₀, Λ_YM, hε₀, hΛ, hcond_match⟩ := hcoarse
  set c_AF : ℝ := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
  have hc_AF : 0 < c_AF := by
    unfold c_AF cAFCube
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
  obtain ⟨ε_exc, _, hε_zero, hev_exc⟩ :=
    spanningCutSet_siteCorr2_excision_tendsto_zero_lstm (M₁ := M₁) L_sc F_sc hplaq hℓ hε₀ K hβ_top
  refine ⟨c_AF, Λ_YM, mdl₂, hc_AF, hΛ, hmdl_cont, hmdl_eq, ?_⟩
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
    have hneg_norm : ∀ v : Spacetime4, euclidNorm4 (-v) = euclidNorm4 v := by
      intro v; unfold euclidNorm4; rw [euclidNormSq4_eq, euclidNormSq4_eq]; simp
    have hdec : x 0 - x 1 =
        (x 0 + -(x 1 - ![r, 0, 0, 0])) + -(![r, 0, 0, 0] : Spacetime4) := by abel
    have ht1 := euclidNorm4_add_le_lstm
      (x 0 + -(x 1 - ![r, 0, 0, 0])) (-(![r, 0, 0, 0] : Spacetime4))
    have ht2 := euclidNorm4_add_le_lstm (x 0) (-(x 1 - ![r, 0, 0, 0]))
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

/-- **`LSTM2` (`hcoarse_af_of_hmatch_uvWindow`).**
    Under carrier agreement (`d_sc = L_sc.repDim`, `F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq`,
    `F_sc.c_R = killingRatio L_sc`), two-loop matching at
    `c_AF = cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)` automatically discharges
    the outer-`(aSeq, s₁)` one-loop `hcoarse_af` conjunct of `CoverSpanningCutSetLayer2AHyp` (`J0`)
    via `SAF1` and `RAUR3b`. -/
theorem hcoarse_af_of_hmatch_uvWindow
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {Λ_YM : ℝ} (hΛ : 0 < Λ_YM) (mdl₂ : ℝ → ℝ)
    (hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial
        (cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc))
        (twoLoopRatio4D G_sc L_sc) Λ_YM r)
    (hmatch : LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂) :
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
  rw [hcoarse_af_iff_bare_hLat_af L_sc F_sc ℓ_conf M₁ K β_sc]
  have hlead := latticeLeadingMatch_of_twoLoopMatch L_sc (twoLoopTorusSide M₁ K)
    (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
    (twoLoopSpacing ℓ_conf M₁) β_sc
    (fun m ↦ rescaledCubeField L_sc.carrier
      (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
    (cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc))
    (twoLoopRatio4D G_sc L_sc) hΛ mdl₂ hmdl_eq hmatch
  intro ε hε
  obtain ⟨r₀, hr₀, hr⟩ := hlead ε hε
  refine ⟨r₀, hr₀, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  filter_upwards [hr r hr_pos hr_le hδ h4δ] with m hm x hx0 hx1
  have hφ_eq : faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) =
    rescaledCubeField L_sc.carrier
      (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) := by
    unfold faithfulRescaledCubeField rescaledCubeField
    rw [hplaq, hcR]
  rw [hφ_eq, hplaq, hcR]
  exact hm x hx0 hx1

/-! ## Section 3 (LSTM3). Full UV-window and J0 Layer-2A assembly from (hmgf, hmid, hmatch, hUrs) -/

/-- **`LSTM3` (`uvWindowSpanningCutSet_and_goodEvent_of_clauses`).**
    Assembles `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` (`RBSH4`),
    `CoverUVWindowGoodEventTwoLoopLayer2AHyp` (`RBSH4`), and `CoverSpanningCutSetLayer2AHyp` (`J0`)
    from the UV-window `hmgf` clause (`1 ≤ R`, `R * a_m ≤ δ_uv / 16`) together with `(hmid, hmatch,
    hUrs)` along any divergent schedule `Tendsto β_sc atTop atTop`. -/
theorem uvWindowSpanningCutSet_and_goodEvent_of_clauses
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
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
    {Λ_YM : ℝ} {mdl₂ : ℝ → ℝ} (hΛ : 0 < Λ_YM)
    (hmdl_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial
        (cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc))
        (twoLoopRatio4D G_sc L_sc) Λ_YM r)
    (hmatch : LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂)
    {T₀ : SeparatedTestQuadruple4D} {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrs : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖) :
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  set c_AF : ℝ := cAFCube L_sc.repDim (killingRatio L_sc) (simpleLieDim L_sc)
  have hc_AF : 0 < c_AF := by
    unfold c_AF cAFCube
    have hd_pos : (0 : ℝ) < (L_sc.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L_sc.carrier.two_le_dim)
    have hcR_pos : 0 < killingRatio L_sc := killingRatio_pos L_sc
    have hdim_pos : (0 : ℝ) < (simpleLieDim L_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc))
    positivity
  have hspan : CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc :=
    ⟨C_ann₀, M_mgf, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4,
      hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hc_AF, hΛ, hδ4,
      hmgf, hmid, hmdl_cont, hmdl_eq, hmatch, hUrs⟩
  have hgood : CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc :=
    uvWindowGoodEvent_of_uvWindowSpanningCutSet L_sc F_sc hβ_top hspan
  obtain ⟨aSeq, s₁, hcoarse_af⟩ :=
    hcoarse_af_of_hmatch_uvWindow L_sc F_sc hplaq hcR ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch
  have hJ0 : CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc :=
    ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4,
      hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4, hmgf, hmid, hcoarse_af, hUrs⟩
  exact ⟨hspan, hgood, hJ0⟩

/-! ## Section 4 (LSTM4). Unconditional β = 0 vanishing of siteCorr 2 and hmatch refutation -/

private def inUnitCubeVertsMatch4D {N : Fin 4 → ℕ} (x y : Site4D N) : Prop :=
  ∀ μ : Fin 4, y μ = x μ ∨ y μ = x μ + 1

private lemma plaqCubeCellField_congr_unitCubeVerts_lstm
    {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, inUnitCubeVertsMatch4D x e.1 → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  have hcs : ∀ ε : Fin 4 → Bool, inUnitCubeVertsMatch4D x (cubeShiftSite x ε) := by
    intro ε μ; rw [cubeShiftSite_apply]; cases ε μ <;> simp
  have hsh : ∀ (ε : Fin 4 → Bool) (c : Fin 4), ε c = false →
      inUnitCubeVertsMatch4D x (shiftSite4D (cubeShiftSite x ε) c) := by
    intro ε c hc μ
    unfold shiftSite4D
    by_cases hμ : μ = c
    · subst hμ; rw [Function.update_self, cubeShiftSite_apply, hc]; simp
    · rw [Function.update_of_ne hμ]; exact hcs ε μ
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rcases f with ⟨⟨ε, pq⟩, ha, hb⟩
  simp only [plaquetteHolonomy4D]
  rw [hUV _ (hcs ε), hUV _ (hsh ε pq.1.1 ha), hUV _ (hsh ε pq.1.2 hb), hUV _ (hcs ε)]

private lemma ymExpect4D_zero_disjoint_link_mul_lstm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (P : Link4D N → Prop) {A B : (Link4D N → G) → ℝ}
    (_hA : Continuous A) (_hB : Continuous B)
    (hA_supp : ∀ U V : Link4D N → G, (∀ e, P e → U e = V e) → A U = A V)
    (hB_supp : ∀ U V : Link4D N → G, (∀ e, ¬ P e → U e = V e) → B U = B V) :
    ymExpect4D G s 0 N (fun U ↦ A U * B U) =
      ymExpect4D G s 0 N A * ymExpect4D G s 0 N B := by
  classical
  let InT := {e : Link4D N // P e} → G
  let OutT := {e : Link4D N // ¬ P e} → G
  let μ_in : Measure InT := Measure.pi fun _ ↦ probHaar G
  let μ_out : Measure OutT := Measure.pi fun _ ↦ probHaar G
  have hprob_in : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have hprob_out : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  let me : (Link4D N → G) ≃ᵐ InT × OutT :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G N) := by
    unfold linkHaar4D μ_in μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D N ↦ probHaar G) P).symm
  let A_in : InT → ℝ := fun u_in ↦ A (me.symm (u_in, fun _ ↦ 1))
  let B_out : OutT → ℝ := fun w_out ↦ B (me.symm (fun _ ↦ 1, w_out))
  have hA_eq : ∀ p : InT × OutT, A (me.symm p) = A_in p.1 := by
    rintro ⟨u_in, w_out⟩; dsimp only [A_in]
    refine hA_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have hB_eq : ∀ p : InT × OutT, B (me.symm p) = B_out p.2 := by
    rintro ⟨u_in, w_out⟩; dsimp only [B_out]
    refine hB_supp _ _ fun e he ↦ ?_
    simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
  have huniv_in : μ_in.real Set.univ = 1 := @probReal_univ InT _ μ_in hprob_in
  have huniv_out : μ_out.real Set.univ = 1 := @probReal_univ OutT _ μ_out hprob_out
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one, div_one, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map, me.symm.measurableEmbedding.integral_map]
  have hprod_fn : (fun p : InT × OutT ↦ A (me.symm p) * B (me.symm p)) =
      fun p ↦ A_in p.1 * B_out p.2 := by funext p; rw [hA_eq p, hB_eq p]
  have hA_fn : (fun p : InT × OutT ↦ A (me.symm p)) = fun p ↦ A_in p.1 * (1 : ℝ) := by
    funext p; rw [hA_eq p, mul_one]
  have hB_fn : (fun p : InT × OutT ↦ B (me.symm p)) = fun p ↦ (1 : ℝ) * B_out p.2 := by
    funext p; rw [hB_eq p, one_mul]
  rw [hprod_fn, hA_fn, hB_fn,
    MeasureTheory.integral_prod_mul A_in B_out,
    MeasureTheory.integral_prod_mul A_in (fun _ : OutT ↦ (1 : ℝ)),
    MeasureTheory.integral_prod_mul (fun _ : InT ↦ (1 : ℝ)) B_out,
    MeasureTheory.integral_const, MeasureTheory.integral_const,
    huniv_out, huniv_in]
  simp only [smul_eq_mul, mul_one, one_mul]

private lemma zmod_ne_zero_one_neg_one_lstm
    {M : ℕ} {d : ℤ} (hlo : 2 ≤ |d|) (hhi : |d| ≤ (M : ℤ) - 2) :
    ((d : ℤ) : ZMod M) ≠ 0 ∧
    ((d - 1 : ℤ) : ZMod M) ≠ 0 ∧
    ((d + 1 : ℤ) : ZMod M) ≠ 0 := by
  have hnodvd : ∀ w : ℤ, 1 ≤ |w| → |w| < (M : ℤ) → ((w : ℤ) : ZMod M) ≠ 0 := by
    intro w hw1 hwM hzero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hdvd_abs : (M : ℤ) ∣ |w| := by
      rcases le_or_gt 0 w with hw | hw
      · rwa [abs_of_nonneg hw]
      · rw [abs_of_neg hw]; exact dvd_neg.mpr hzero
    have hpos : 0 < |w| := by omega
    have hle := Int.le_of_dvd hpos hdvd_abs
    omega
  have h1 : 1 ≤ |d| ∧ |d| < (M : ℤ) := by omega
  have h2 : 1 ≤ |d - 1| ∧ |d - 1| < (M : ℤ) := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hlo hhi; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg hd] at hlo hhi; rw [abs_of_neg (by omega)]; omega
  have h3 : 1 ≤ |d + 1| ∧ |d + 1| < (M : ℤ) := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hlo hhi; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg hd] at hlo hhi; rw [abs_of_neg (by omega)]; omega
  exact ⟨hnodvd d h1.1 h1.2, hnodvd (d - 1) h2.1 h2.2, hnodvd (d + 1) h3.1 h3.2⟩

/-- **`LSTM4` (`zero_beta_siteCorr2_eventually_zero_on_pairWindow`).**
    At zero coupling (`0 < ℓ_conf`, `Tendsto K atTop atTop`), for every `0 < r` and `0 < δ` with
    `4 * δ ≤ r`, eventually `siteCorr L_sc.carrier.wilsonPlaq 0 (cube4 N_m) a_m φ_m 2 x = 0` for
    every `x : SpacetimeN 2` in the `δ`-neighborhood of `(0, r e₀)`. -/
theorem zero_beta_siteCorr2_eventually_zero_on_pairWindow
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r) :
    ∀ᶠ m : ℕ in atTop,
      ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        siteCorr L_sc.carrier.wilsonPlaq 0 (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (rescaledCubeField L_sc.carrier
            (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
            0 (cube4 (twoLoopTorusSide M₁ K m))) 2 x = 0 := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have ha_zero : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) := ha_props.2.2.2
  have hbox_top : Tendsto
      (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop atTop := by
    have h2_top : Tendsto (fun m : ℕ ↦ (2 * ℓ_conf) * (2 : ℝ) ^ (K m)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK_top)
    refine h2_top.congr fun m ↦ ?_
    have h1 := ha_props.2.1 m
    unfold twoLoopTorusSide; push_cast
    exact (calc (2 : ℝ) * (2 ^ K m * (dyadicConfBase M₁ m : ℝ)) * twoLoopSpacing ℓ_conf M₁ m
        = (2 : ℝ) * 2 ^ K m * ((dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) := by ring
      _ = (2 : ℝ) * 2 ^ K m * ℓ_conf := by rw [h1]
      _ = (2 * ℓ_conf) * (2 : ℝ) ^ K m := by ring).symm
  have hs_cont : Continuous L_sc.carrier.wilsonPlaq := L_sc.carrier.continuous_wilsonPlaq
  filter_upwards [ha_zero.eventually (Iic_mem_nhds (div_pos hr (by norm_num : (0 : ℝ) < 6))),
    ha_zero.eventually (Iic_mem_nhds one_pos),
    hbox_top.eventually_gt_atTop (2 * r + 4)] with m ha_ler ha_le1 hbox_gt x hx0 hx1
  set N_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set Z_m := canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m
  set φ_m := rescaledCubeField L_sc.carrier Z_m 0 (cube4 N_m)
  have ha_pos : 0 < a_m := ha_props.1 m
  have ha3 : 3 * a_m ≤ r / 2 := by linarith
  have hR_box : (3 / 2 : ℝ) * r + 4 * a_m < (N_m : ℝ) * a_m := by linarith
  have hx0_0 : |x 0 0| ≤ δ := by
    have h1 : (x 0 0) ^ 2 ≤ δ ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x 0 ν)) (Finset.mem_univ 0)).trans hx0
    have h2 := sq_le_sq.mp h1
    rwa [abs_of_pos hδ] at h2
  have hx1_0 : |x 1 0 - r| ≤ δ := by
    have h1 : ((x 1 - ![r, 0, 0, 0]) 0) ^ 2 ≤ δ ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ 0)).trans hx1
    simp only [Pi.sub_apply, Matrix.cons_val_zero] at h1
    have h2 := sq_le_sq.mp h1
    rwa [abs_of_pos hδ] at h2
  have hdiff0_lo : r / 2 ≤ x 1 0 - x 0 0 := by
    linarith [h4δ, (abs_le.mp hx0_0).2, (abs_le.mp hx1_0).1]
  have hdiff0_hi : x 1 0 - x 0 0 ≤ (3 / 2 : ℝ) * r := by
    linarith [h4δ, (abs_le.mp hx0_0).1, (abs_le.mp hx1_0).2]
  set k0 : ℤ := ⌊x 0 0 / a_m⌋
  set k1 : ℤ := ⌊x 1 0 / a_m⌋
  set d : ℤ := k1 - k0
  have h0_fl : (k0 : ℝ) * a_m ≤ x 0 0 ∧ x 0 0 < ((k0 : ℝ) + 1) * a_m :=
    ⟨(le_div_iff₀ ha_pos).mp (Int.floor_le _),
     (div_lt_iff₀ ha_pos).mp (Int.lt_floor_add_one _)⟩
  have h1_fl : (k1 : ℝ) * a_m ≤ x 1 0 ∧ x 1 0 < ((k1 : ℝ) + 1) * a_m :=
    ⟨(le_div_iff₀ ha_pos).mp (Int.floor_le _),
     (div_lt_iff₀ ha_pos).mp (Int.lt_floor_add_one _)⟩
  have hd_cast : (d : ℝ) = (k1 : ℝ) - (k0 : ℝ) := by dsimp only [d]; push_cast; ring
  have hd_pos_real : (2 : ℝ) < (d : ℝ) := by
    have hlt : x 1 0 - x 0 0 < ((d : ℝ) + 1) * a_m := by
      rw [hd_cast]; nlinarith [h1_fl.2, h0_fl.1]
    have h3a : 3 * a_m < ((d : ℝ) + 1) * a_m := lt_of_le_of_lt ha3 (lt_of_le_of_lt hdiff0_lo hlt)
    have h3 : (3 : ℝ) < (d : ℝ) + 1 := lt_of_mul_lt_mul_right h3a ha_pos.le
    linarith
  have hd_nn : 0 ≤ d := by
    by_contra hneg
    have hc : (d : ℝ) < 0 := by exact_mod_cast not_le.mp hneg
    linarith
  have hd_ge2 : 2 ≤ |d| := by
    rw [abs_of_nonneg hd_nn]
    have hlt_int : (1 : ℤ) < d := by
      by_contra hle
      have hc : (d : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hle
      linarith
    omega
  have hd_leN : |d| ≤ (N_m : ℤ) - 2 := by
    have hda : (d : ℝ) * a_m < ((N_m : ℝ) - 2) * a_m := by
      have h1 : (d : ℝ) * a_m - a_m < x 1 0 - x 0 0 := by
        rw [hd_cast]; nlinarith [h1_fl.1, h0_fl.2]
      linarith
    have hdN : (d : ℝ) < (N_m : ℝ) - 2 := lt_of_mul_lt_mul_right hda ha_pos.le
    rw [abs_of_nonneg hd_nn]
    have hlt_int : d < (N_m : ℤ) - 1 := by
      by_contra hge
      have hc : ((N_m : ℤ) - 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast not_lt.mp hge
      push_cast at hc
      linarith
    omega
  obtain ⟨hne0, hne1, hnen1⟩ :=
    zmod_ne_zero_one_neg_one_lstm (M := cube4 N_m 0) hd_ge2 (by simpa [cube4] using hd_leN)
  set σ0 : Site4D (cube4 N_m) := idxSite (cube4 N_m) (cellIdx a_m 2 x 0)
  set σ1 : Site4D (cube4 N_m) := idxSite (cube4 N_m) (cellIdx a_m 2 x 1)
  let P : Link4D (cube4 N_m) → Prop := fun e ↦ inUnitCubeVertsMatch4D σ0 e.1
  have hdisj : ∀ e : Link4D (cube4 N_m), inUnitCubeVertsMatch4D σ1 e.1 → ¬ P e := by
    intro e he1 he0
    have hu_y := he0 0
    have hv_y := he1 0
    dsimp only [σ0, σ1, idxSite, cellIdx] at hu_y hv_y
    change e.1 0 = (k0 : ZMod (cube4 N_m 0)) ∨ e.1 0 = (k0 : ZMod (cube4 N_m 0)) + 1 at hu_y
    change e.1 0 = (k1 : ZMod (cube4 N_m 0)) ∨ e.1 0 = (k1 : ZMod (cube4 N_m 0)) + 1 at hv_y
    rcases hu_y with h1 | h1 <;> rcases hv_y with h2 | h2
    · apply hne0
      have heq := h2.symm.trans h1
      dsimp only [d]; push_cast; rw [heq, sub_self]
    · apply hnen1
      have heq := h2.symm.trans h1
      dsimp only [d]; push_cast
      calc (k1 : ZMod (cube4 N_m 0)) - (k0 : ZMod (cube4 N_m 0)) + 1 =
            ((k1 : ZMod (cube4 N_m 0)) + 1) - (k0 : ZMod (cube4 N_m 0)) := by ring
        _ = 0 := by rw [heq, sub_self]
    · apply hne1
      have heq := h2.symm.trans h1
      dsimp only [d]; push_cast; rw [heq]; ring
    · apply hne0
      have heq := add_right_cancel (h2.symm.trans h1)
      dsimp only [d]; push_cast; rw [heq, sub_self]
  have hφ_cont : ∀ z : Site4D (cube4 N_m), Continuous (φ_m z) :=
    fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hφ0_mean : ymExpect4D G_sc L_sc.carrier.wilsonPlaq 0 (cube4 N_m) (φ_m σ0) = 0 := by
    have hcent0 : ymExpect4D G_sc L_sc.carrier.wilsonPlaq 0 (cube4 N_m)
        (centred L_sc.carrier.wilsonPlaq 0 (cube4 N_m)
          (plaqCubeCellField L_sc.carrier.wilsonPlaq) σ0) = 0 :=
      ymExpect4D_centred_eq_zero hs_cont 0 (cube4 N_m)
        (fun z ↦ continuous_plaqCubeCellField hs_cont z)
        (fun z v U ↦ plaqCubeCellField_shift L_sc.carrier.wilsonPlaq z v U) σ0
    have hφ_eq : φ_m σ0 = fun U ↦ Z_m *
        centred L_sc.carrier.wilsonPlaq 0 (cube4 N_m)
          (plaqCubeCellField L_sc.carrier.wilsonPlaq) σ0 U := rfl
    rw [hφ_eq, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc L_sc.carrier.wilsonPlaq
      0 (cube4 N_m), hcent0, mul_zero]
  unfold siteCorr siteCorrSites
  have hp2 : (fun U : Link4D (cube4 N_m) → G_sc ↦
      ∏ i : Fin 2, φ_m (idxSite (cube4 N_m) (cellIdx a_m 2 x i)) U) =
      fun U ↦ φ_m σ0 U * φ_m σ1 U := by
    funext U; exact Fin.prod_univ_two _
  rw [hp2, ymExpect4D_zero_disjoint_link_mul_lstm L_sc.carrier.wilsonPlaq P
    (hφ_cont σ0) (hφ_cont σ1)
    (fun U V h ↦ by
      dsimp only [φ_m]; unfold rescaledCubeField aff
      rw [plaqCubeCellField_congr_unitCubeVerts_lstm L_sc.carrier.wilsonPlaq σ0 U V h])
    (fun U V h ↦ by
      dsimp only [φ_m]; unfold rescaledCubeField aff
      rw [plaqCubeCellField_congr_unitCubeVerts_lstm L_sc.carrier.wilsonPlaq σ1 U V
        fun e he ↦ h e (hdisj e he)]),
    hφ0_mean, zero_mul]

/-- **`LSTM4` (`zero_beta_refutes_latticeTwoPointMatch_twoLoop`).**
    Unconditional degenerate-instance refutation at `β_sc = fun _ ↦ 0` (`0 < ℓ_conf`,
    `Tendsto K atTop atTop`, `0 < c_AF`, `0 < Λ_YM`): `LatticeTwoPointMatch` under
    `twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM` is refuted for every `mdl₂` agreeing near
    `0` with `twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM`. -/
theorem zero_beta_refutes_latticeTwoPointMatch_twoLoop
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {c_AF Λ_YM : ℝ} (hc_AF : 0 < c_AF) (hΛ : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ)
    (hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) :
    ¬ LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
        (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
        (twoLoopSpacing ℓ_conf M₁) (fun _ ↦ (0 : ℝ))
        (fun m ↦ rescaledCubeField L_sc.carrier
          (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
          0 (cube4 (twoLoopTorusSide M₁ K m)))
        (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ := by
  intro hmatch
  obtain ⟨r₀, hr₀_pos, hr₀_bd⟩ := hmatch (c_AF / 2) (half_pos hc_AF)
  have hu_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ_YM * r)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_scale hΛ self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hev_r : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      r ≤ r₀ ∧
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r ∧
      1 < Real.log (1 / (Λ_YM * r)) := by
    have hlt_r₀ : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < r₀ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hr₀_pos)
    have hle_r₀ : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r ≤ r₀ :=
      hlt_r₀.mono fun _ h ↦ h.le
    filter_upwards [hle_r₀, hmdl_eq, hu_top.eventually_gt_atTop 1] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r, ⟨hr_le, hmr_eq, hu1⟩, hr_oi⟩ :=
    @Filter.Eventually.exists _ _ _ hnebot (hev_r.and self_mem_nhdsWithin)
  have hr_pos : 0 < r := hr_oi
  set δ : ℝ := r / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have h4δ : 4 * δ ≤ r := by dsimp only [δ]; linarith
  have hev_m := (hr₀_bd r hr_pos hr_le hδ_pos h4δ).and
    (zero_beta_siteCorr2_eventually_zero_on_pairWindow L_sc hℓ M₁ hK_top hr_pos hδ_pos h4δ)
  obtain ⟨m, hm_bd, hm_zero⟩ := hev_m.exists
  let x_r : SpacetimeN 2 := ![0, ![r, 0, 0, 0]]
  have hx0 : euclidNormSq4 (x_r 0) ≤ δ ^ 2 := by
    have hz0 : euclidNormSq4 (x_r 0) = 0 := by rw [euclidNormSq4_eq]; simp [x_r]
    rw [hz0]; positivity
  have hx1 : euclidNormSq4 (x_r 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 := by
    have hz1 : euclidNormSq4 (x_r 1 - ![r, 0, 0, 0]) = 0 := by rw [euclidNormSq4_eq]; simp [x_r]
    rw [hz1]; positivity
  have hdx : euclidNorm4 (x_r 0 - x_r 1) = r := by
    unfold euclidNorm4
    have hsq : euclidNormSq4 (x_r 0 - x_r 1) = r ^ 2 := by
      rw [euclidNormSq4_eq]; simp [x_r]
    rw [hsq, Real.sqrt_sq hr_pos.le]
  have hb := hm_bd x_r hx0 hx1
  have hz := hm_zero x_r hx0 hx1
  dsimp only at hb
  rw [hz, hdx, hmr_eq, zero_sub, abs_neg] at hb
  have hκ : twoLoopRatio4D G_sc L_sc = 51 / 121 := twoLoopRatio4D_eq G_sc L_sc
  have hlu_pos : 0 < Real.log (Real.log (1 / (Λ_YM * r))) := Real.log_pos hu1
  set ℓ := twoLoopLog (twoLoopRatio4D G_sc L_sc) Λ_YM r
  have hℓ_gt1 : 1 < ℓ := by
    dsimp only [ℓ]; unfold twoLoopLog; rw [hκ]; linarith
  have hℓ_pos : 0 < ℓ := lt_trans zero_lt_one hℓ_gt1
  have hmod_pos : 0 < twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r := by
    unfold twoLoopModelRadial
    exact div_pos hc_AF (mul_pos (pow_pos hr_pos 8) (sq_pos_of_pos hℓ_pos))
  rw [abs_of_pos hmod_pos] at hb
  have hprod_eq : twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM r *
      twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r = c_AF * ℓ := by
    unfold twoLoopMatchWeight twoLoopModelRadial
    change r ^ 8 * |ℓ| ^ 3 * (c_AF / (r ^ 8 * ℓ ^ 2)) = c_AF * ℓ
    rw [abs_of_pos hℓ_pos]
    have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr_pos.ne'
    have hℓ2_ne : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ_pos.ne'
    field_simp [hr8_ne, hℓ2_ne]
  rw [hprod_eq] at hb
  nlinarith [mul_lt_mul_of_pos_left hℓ_gt1 hc_AF]

end

end Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
