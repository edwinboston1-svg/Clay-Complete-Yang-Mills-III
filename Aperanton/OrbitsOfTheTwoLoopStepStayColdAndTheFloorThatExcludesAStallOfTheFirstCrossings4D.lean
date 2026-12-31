/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D
import Aperanton.SignedWilsonIntervals4D

/-!
# The orbits of the two-loop step stay cold, and the floor that excludes a stall

Namespace
`Aperanton.OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D`.

`A u L` is the comparison of the two Wilson boxes of SU(2) of the side `L` at the coupling `u`,
`x k` its first coupling from `187/1000` on with the value `1/80` at the side `L k = 2 ^ k N`,
`target u` the exact two-loop step for one doubling, and `advance N k u` the condition that the
step from `u` crosses `x k` and does not pass `x (k + 1)`. Root 2705 takes the first wall from the
step at the order `B/u²` at all large `k` and one first crossing whose size is tied to `B`.

## What it proves

1. `stepLoss N φ k`: `A (target u) (L (k + 1)) - A u (L k) ≤ φ u` on the advances across `x k`,
   with any loss `φ`; `stepBound N B k` is the case `φ u = B/u²` (`stepLoss_of_stepBound`).
   `cold_interval_step`: if every coupling of `[187/1000, y]` reads at most `a` at the side `L k`,
   `target z ≤ y` and `a + φ z < 1/80`, then every coupling of `[187/1000, target y]` reads at
   most `max cap (a + φ z)` at the side `L (k + 1)`.
2. `orbit_cold`: THE ORBIT STAYS COLD. If every coupling of `[187/1000, target z]` reads at most
   `cap` at the side `L j`, the step holds with the loss `φ` at the side `L (j + n)` on the band
   `[target^[n] z, target^[n + 1] z]` of couplings (`stepLossOn`), and every partial sum of the
   losses `φ (target^[i] z)` stays below `1/80 - cap`, then every coupling of
   `[187/1000, target^[n + 1] z]` reads at most `cap` plus the first `n` losses at the side
   `L (j + n)`.
   `starts_of_summable`: such a `z` exists beyond every coupling if `φ` is summable along
   `187/1000 + n speed`. `starts_of_inv_sq`: for `φ u = B/u²` every `z ≥ 187/1000` with
   `2 B ≤ z (1/80 - cap) speed` is one.
3. `coldSchedule_of_crossing_and_bands`: A COLD SCHEDULE FROM ONE FIRST CROSSING at or past
   `target z` and the step on the bands of the orbit of `z` at the doublings after it: on those
   bands the side in units of the running length of the two-loop step stays between two fixed
   values. `coldSchedule_of_crossing_and_stepBound_on_bands`: the same at the order `B/u²` for
   `2 B ≤ z (1/80 - cap) speed`.
   `exists_coldSchedule_on_orbit`: A COLD SCHEDULE WHOSE COUPLINGS ARE AN ORBIT. If the first
   crossings pass every bound and the step holds with the loss `φ` at all large `k`, then for
   every `Y` and `J` there are a side `L j`, `j ≥ J`, and a coupling `y ≥ Y` with a
   `ColdSchedule` of the carrier of SU(2) on the side `L j` whose `m`-th coupling is
   `target^[m] y`. `wall_of_loss_and_escape`: THE FIRST WALL OF SU(2) from the same.
4. `escape_of_floor`: A FLOOR EXCLUDES A STALL. If for one `δ > 0` and one `ε > 0`, at infinitely
   many `k`, some coupling `u ≥ 187/1000` with `u + δ ≤ x (k + 1)` reads at least `ε` at the side
   `L k`, then the first crossings pass every bound.
   `floor_of_escape`, `escape_iff_floor`: under the step with a loss that tends to zero the two
   statements are equivalent, with `δ = speed` and `ε = 1/160`.
5. `coldSchedule_of_stepBound`: the cold schedules on the orbits from `stepBound N B k` at all
   large `k` with ANY constant `B` and crossings that pass every bound;
   `exists_stepBound_of_advances`: the test of the signed magnetic excess `advanceTest N B k` with
   any constant gives such a step. `coldSchedule_of_stepBound_and_floor`,
   `wall_of_stepBound_and_floor`, `coldSchedule_of_advances_and_floor`,
   `wall_of_advances_and_floor`: the cold schedules on the orbits and THE FIRST WALL OF SU(2) from
   the step, or from the test, with any constant, and the floor.

## The row

Root 2705 asks a first crossing at or past `target t` with `80 B ≤ t²`: the larger the constant of
the step, the larger the coupling at which a cold box is asked. Here the constant is free and no
crossing of a given size is asked: what excludes a stall is that the comparison of the smaller
box does not fall to zero at a fixed distance below the next first crossing. The hypotheses of
root 2705 give the floor (its crossings pass every bound, and `floor_of_escape`). The schedules
of the first wall come out of an existence proof; here their couplings are the orbit
`y, target y, target (target y), …`. Roots 1367 and 2092 take a cold orbit from one cold box and a
multiplicative step at the couplings of the orbit on every base side `2 ^ r M`; statement 3 asks
an additive step on one base side, on the advances across the first crossings alone.

## The constants at the values the hypotheses force

`2 B ≤ z (1/80 - cap) speed` is `z ≥ 2328 B`, `32.6` at `B = 0.014`; the orbit is one's own
choice, and the side on which it starts is supplied by statement 3. In `floor_of_escape` the
value `1/160` is half the value `1/80` at a first crossing.

## The controls

If the crossings had a limit `z`, a coupling at the distance `δ` below the next crossing would lie
below `z - δ`, inside the cold couplings of one side, and its reading would halve at every
doubling: the floor fails for every `δ` and `ε`. Without the losses in statement 2 the reading of
a coupling above the last first crossing would be at most `cap`, where the step lets it rise by
`φ u`: that is the forged claim.

## The field it works towards

The first premise of the end theorems, `TwoWallsToClayMillennium4D.Wall1ColdRoute4D` for SU(2),
and cold schedules with named couplings for the second premise.
-/

set_option autoImplicit false

namespace Aperanton.OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D

open Finset Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
  (dyadicConfBase_shift faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold)
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
  (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps)
open Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D (wall1_iff_exists_coldSequence)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt coefficients successor dyadic_start doubled first_eq closed_interval)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor)
open Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
  (advance advanceTest stepBound step_of_advance)
open Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D (cold_decay)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)

open private predecessor from
  Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D

noncomputable section

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight
local notation "D" => ((1 : ℝ) / 80 - cap)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

/-! ## Section 1. The two-loop step from `187/1000` on -/

/-- From `187/1000` on one two-loop step at most doubles the coupling. -/
theorem target_le_two_mul {y : ℝ} (hy : base ≤ y) : target y ≤ 2 * y := by
  have hw := coefficients.1
  have hp : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hc := faithfulOneLoopSlope_le_window su2F rfl
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : speed ≤ 12962 / 100000 := by
    have h := mul_le_mul_of_nonneg_right hc hl.le
    unfold speed
    linarith only [h, Real.log_two_lt_d9]
  have h₂ : w ≤ 51 / 121 * base := by
    unfold logWeight
    linarith only [hc]
  have h₃ : speed * w / y ≤ 12962 / 100000 * (51 / 121) := by
    rw [div_le_iff₀ hp]
    calc speed * w ≤ 12962 / 100000 * (51 / 121 * base) := mul_le_mul h₁ h₂ hw.le (by norm_num)
      _ ≤ 12962 / 100000 * (51 / 121) * y := by linarith only [hy]
  rw [target_eq]
  linarith only [h₁, h₃, hy]

/-- One two-loop step raises a positive coupling by at least `speed`. -/
theorem add_speed_le_target {y : ℝ} (hy : 0 < y) : y + speed ≤ target y := by
  have h : 0 ≤ speed * w / y := div_nonneg (mul_pos coefficients.2 coefficients.1).le hy.le
  rw [target_eq]
  linarith only [h]

/-- The inverse square of a coupling is at most `2/speed` times the fall of the inverse coupling
over one two-loop step. -/
theorem inv_sq_le {y : ℝ} (hy : base ≤ y) :
    1 / y ^ 2 ≤ 2 / speed * (1 / y - 1 / target y) := by
  have hv := coefficients.2
  have hp : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hq : 0 < target y := hp.trans (target_gt hp)
  have h₁ : speed ≤ target y - y := le_sub_iff_add_le'.mpr (add_speed_le_target hp)
  have h₂ : speed * target y ≤ (target y - y) * (2 * y) :=
    mul_le_mul h₁ (target_le_two_mul hy) hq.le (hv.le.trans h₁)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [div_sub_div _ _ hp.ne' hq.ne', div_mul_div_comm, div_le_div_iff₀ (by positivity)
    (by positivity)]
  linarith only [h₃]

/-- The orbit of the two-loop step rises by at least `speed` at every step. -/
theorem orbit_ge {z : ℝ} (hz : 0 < z) (n : ℕ) : z + n * speed ≤ target^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := coefficients.2
    have hq : 0 < target^[n] z := lt_of_lt_of_le (by positivity) ih
    rw [Function.iterate_succ_apply']
    push_cast
    linarith only [ih, add_speed_le_target hq]

/-- The orbit stays at or above its first coupling. -/
theorem le_orbit {z : ℝ} (hz : 0 < z) (n : ℕ) : z ≤ target^[n] z :=
  (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg coefficients.2.le)).trans (orbit_ge hz n)

/-! ## Section 2. One step on an interval of couplings -/

variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

/-- The two-loop step with the loss `φ` on the advances across the first crossing `x k`. -/
def stepLoss (φ : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ u : ℝ, advance N k u → A (target u) (L (k + 1)) - A u (L k) ≤ φ u

omit [NeZero N] in
/-- The two-loop step at the order `B/u²` is the step with the loss `B/u²`. -/
theorem stepLoss_of_stepBound {B : ℝ} {k : ℕ} (h : stepBound N B k) :
    stepLoss N (fun u ↦ B / u ^ 2) k := by
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  exact (le_div_iff₀' (by positivity)).mpr (h u hu)

/-- The two-loop step with the loss `φ` on the advances across the first crossing `x k` from the
couplings of the band `[z, y]` alone. -/
def stepLossOn (φ : ℝ → ℝ) (k : ℕ) (z y : ℝ) : Prop :=
  ∀ u : ℝ, z ≤ u → u ≤ y → advance N k u → A (target u) (L (k + 1)) - A u (L k) ≤ φ u

/-- **ONE STEP ON AN INTERVAL OF COUPLINGS.** Every coupling of `[187/1000, y]` reads at most `a`
at the side `L k`, `target z ≤ y`, and the step holds on the band `[z, y]`; then every coupling
of `[187/1000, target y]` reads at most `max cap (a + φ z)` at the side `L (k + 1)`. -/
theorem cold_interval_step (hs : A base N ≤ 1 / 80) {φ : ℝ → ℝ}
    (hφ : AntitoneOn φ (Set.Ici base)) (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u) {k : ℕ}
    {z y a : ℝ} (hb : stepLossOn N φ k z y) (hz : base ≤ z) (hy : target z ≤ y)
    (ha : ∀ v : ℝ, base ≤ v → v ≤ y → A v (L k) ≤ a) (hq : a + φ z < 1 / 80) :
    ∀ v : ℝ, base ≤ v → v ≤ target y → A v (L (k + 1)) ≤ max cap (a + φ z) := by
  have hN := NeZero.pos N
  have hzp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hzy : z ≤ y := (target_gt hzp).le.trans hy
  have hg := start_growth N hs k
  have hyx : y < x k := by
    by_contra! h
    have e : A (x k) (L k) = 1 / 80 := first_eq (dyadicConfBase_pos hN _) (dyadic_start hs _)
    linarith only [e, ha (x k) (start_floor N k) h, h0 z hz, hq]
  -- the reading at the doubled side of a coupling whose predecessor lies in `[z, y]`
  have hread : ∀ u : ℝ, z ≤ u → u ≤ y → x k < target u → target u ≤ x (k + 1) →
      A (target u) (L (k + 1)) ≤ max cap (a + φ z) := by
    intro u h₁ h₂ h₃ h₄
    rcases le_or_gt (A (target u) (L (k + 1))) cap with h | h
    · exact h.trans (le_max_left _ _)
    have h₅ := hb u h₁ h₂ ⟨hz.trans h₁, h₂.trans_lt hyx, h₃, h₄, h⟩
    have h₆ : φ u ≤ φ z := hφ hz (hz.trans h₁) h₁
    exact le_max_of_le_right (by linarith only [h₅, h₆, ha u (hz.trans h₁) h₂])
  -- the next first crossing lies at or past the step
  have hnext : target y ≤ x (k + 1) := by
    by_contra! h
    obtain ⟨u, hu, he⟩ := predecessor hz hzy (hy.trans (hyx.trans hg).le) h.le
    have h₁ := hread u hu.1 hu.2 (by rw [he]; exact hg) he.le
    have e : A (x (k + 1)) (L (k + 1)) = 1 / 80 :=
      first_eq (dyadicConfBase_pos hN _) (dyadic_start hs _)
    rw [he, e] at h₁
    exact (max_lt cap_lt hq).not_ge h₁
  intro v hv hv'
  by_cases h : v ≤ x k
  · refine le_max_of_le_left ?_
    rw [successor]
    exact doubled (closed_interval (dyadicConfBase_pos hN k) (dyadic_start hs k) ⟨hv, h⟩)
  have h' := lt_of_not_ge h
  obtain ⟨u, hu, he⟩ := predecessor hz hzy (hy.trans (hyx.trans h').le) hv'
  have h₁ := hread u hu.1 hu.2 (by rw [he]; exact h') (by rw [he]; exact hv'.trans hnext)
  rwa [he] at h₁

/-! ## Section 3. The orbit -/

/-- **THE ORBIT OF THE TWO-LOOP STEP STAYS COLD.** From a side on which every coupling of
`[187/1000, target z]` reads at most `cap`, the step with the loss `φ` carries the interval up to
the orbit from side to side, as long as the losses along the orbit stay below `1/80 - cap`. At
the `n`-th doubling the step is asked on the band `[target^[n] z, target^[n + 1] z]` alone. -/
theorem orbit_cold (hs : A base N ≤ 1 / 80) {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Set.Ici base))
    (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u) {z : ℝ} (hz : base ≤ z)
    (hsum : ∀ n : ℕ, cap + ∑ i ∈ range n, φ (target^[i] z) < 1 / 80) {j : ℕ}
    (hb : ∀ n : ℕ, stepLossOn N φ (j + n) (target^[n] z) (target^[n + 1] z))
    (h₀ : ∀ v : ℝ, base ≤ v → v ≤ target z → A v (L j) ≤ cap) (n : ℕ) :
    ∀ v : ℝ, base ≤ v → v ≤ target^[n + 1] z →
      A v (L (j + n)) ≤ cap + ∑ i ∈ range n, φ (target^[i] z) := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hle : ∀ i : ℕ, base ≤ target^[i] z := fun i ↦ hz.trans (le_orbit hp i)
  have hn : ∀ i : ℕ, 0 ≤ ∑ i ∈ range i, φ (target^[i] z) := fun i ↦
    sum_nonneg fun i _ ↦ h0 _ (hle i)
  induction n with
  | zero =>
    intro v hv hv'
    exact (h₀ v hv hv').trans (le_add_of_nonneg_right (hn 0))
  | succ n ih =>
    intro v hv hv'
    rw [Function.iterate_succ_apply'] at hv'
    have h₁ := hsum (n + 1)
    rw [sum_range_succ, ← add_assoc] at h₁
    refine (cold_interval_step N hs hφ h0 (hb n) (hle n)
      (Function.iterate_succ_apply' target n z).ge ih h₁ v hv hv').trans ?_
    rw [sum_range_succ, ← add_assoc]
    exact max_le (by linarith only [hn n, h0 _ (hle n)]) le_rfl

omit [NeZero N] in
/-- A loss that is summable along `187/1000 + n speed` leaves room for the orbits from couplings
as large as one likes. -/
theorem starts_of_summable {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Set.Ici base))
    (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u) (hsum : Summable fun n : ℕ ↦ φ (base + n * speed))
    (Y : ℝ) : ∃ z : ℝ, base ≤ z ∧ Y ≤ z ∧
      ∀ n : ℕ, cap + ∑ i ∈ range n, φ (target^[i] z) < 1 / 80 := by
  have hv := coefficients.2
  have hge : ∀ n : ℕ, base ≤ base + n * speed := fun n ↦
    le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hv.le)
  obtain ⟨m, hm⟩ := exists_nat_ge ((Y - base) / speed)
  obtain ⟨M, hM, hmM⟩ := (((tendsto_sum_nat_add fun n : ℕ ↦
    φ (base + n * speed)).eventually_lt_const (sub_pos.mpr cap_lt)).and
      (eventually_ge_atTop m)).exists
  have hz := hge M
  have hp : 0 < base + M * speed := lt_of_lt_of_le (by norm_num) hz
  refine ⟨base + M * speed, hz, ?_, fun n ↦ ?_⟩
  · have h₁ := (div_le_iff₀ hv).mp hm
    have h₂ : (m : ℝ) * speed ≤ M * speed :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmM) hv.le
    linarith only [h₁, h₂]
  have h₁ : ∑ i ∈ range n, φ (target^[i] (base + M * speed)) ≤
      ∑ i ∈ range n, φ (base + ((i + M : ℕ) : ℝ) * speed) := by
    refine sum_le_sum fun i _ ↦ hφ (hge _) (hz.trans (le_orbit hp i)) ?_
    have h := orbit_ge hp i
    push_cast
    linarith only [h]
  have h₂ : ∑ i ∈ range n, φ (base + ((i + M : ℕ) : ℝ) * speed) ≤
      ∑' i : ℕ, φ (base + ((i + M : ℕ) : ℝ) * speed) :=
    ((summable_nat_add_iff M).mpr hsum).sum_le_tsum _ fun i _ ↦ h0 _ (hge _)
  linarith only [h₁, h₂, hM]

omit [NeZero N] in
/-- For the loss `B/u²` every orbit from a `z ≥ 187/1000` with `2 B ≤ z (1/80 - cap) speed` has
room. -/
theorem sum_inv_sq_lt {B z : ℝ} (hB : 0 ≤ B) (hz : base ≤ z) (hzB : 2 * B ≤ z * D * speed)
    (n : ℕ) : cap + ∑ i ∈ range n, B / (target^[i] z) ^ 2 < 1 / 80 := by
  have hv := coefficients.2
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hq : 0 < target^[n] z := hp.trans_le (le_orbit hp n)
  have h₁ : ∑ i ∈ range n, B / (target^[i] z) ^ 2 ≤
      2 * B / speed * (1 / z - 1 / target^[n] z) := by
    clear hq
    induction n with
    | zero => simp
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_left (inv_sq_le (hz.trans (le_orbit hp n))) hB
      rw [mul_one_div] at h
      rw [sum_range_succ, Function.iterate_succ_apply']
      refine (add_le_add ih h).trans (le_of_eq ?_)
      ring
  have h₂ : 2 * B / speed ≤ z * D := (div_le_iff₀ hv).mpr hzB
  have h₃ : z * D * (1 / z - 1 / target^[n] z) = D - z * D / target^[n] z := by
    rw [mul_sub, mul_one_div, mul_one_div, mul_div_cancel_left₀ _ hp.ne']
  have h₄ : 0 < z * D / target^[n] z := div_pos (mul_pos hp (sub_pos.mpr cap_lt)) hq
  have h₅ := mul_le_mul_of_nonneg_right h₂
    (sub_nonneg.mpr (one_div_le_one_div_of_le hp (le_orbit hp n)))
  rw [h₃] at h₅
  linarith only [h₁, h₄, h₅]

omit [NeZero N] in
/-- Orbits with room for the loss `B/u²` start beyond every coupling. -/
theorem starts_of_inv_sq {B : ℝ} (hB : 0 ≤ B) (Y : ℝ) : ∃ z : ℝ, base ≤ z ∧ Y ≤ z ∧
    ∀ n : ℕ, cap + ∑ i ∈ range n, B / (target^[i] z) ^ 2 < 1 / 80 := by
  have h := (div_le_iff₀ (mul_pos (sub_pos.mpr cap_lt) coefficients.2)).mp
    (le_max_right (max base Y) (2 * B / (D * speed)))
  rw [← mul_assoc] at h
  have hz : base ≤ max (max base Y) (2 * B / (D * speed)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact ⟨_, hz, (le_max_right _ _).trans (le_max_left _ _), sum_inv_sq_lt hB hz h⟩

/-! ## Section 4. A cold schedule whose couplings are an orbit -/

/-- **EVERY ORBIT WITH ROOM FOR ITS LOSSES IS COLD ON A BASE SIDE AS LARGE AS ONE LIKES**, if the
first crossings pass every bound and the step holds with the loss `φ` at all large `k`. -/
theorem exists_side_of_orbit (hs : A base N ≤ 1 / 80) (hesc : ∀ Y : ℝ, ∃ k, Y ≤ x k)
    {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Set.Ici base)) (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u)
    (hb : ∀ᶠ k : ℕ in atTop, stepLoss N φ k) {z : ℝ} (hz : base ≤ z)
    (hsum : ∀ n : ℕ, cap + ∑ i ∈ range n, φ (target^[i] z) < 1 / 80) (J : ℕ) :
    ∃ j ≥ J, ∀ n : ℕ, ∀ v : ℝ, base ≤ v → v ≤ target^[n + 1] z →
      A v (L (j + n)) < 1 / 80 := by
  obtain ⟨i, hi⟩ := hesc (target z)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hb
  have hm : StrictMono (start N) := strictMono_nat_of_lt_succ (start_growth N hs)
  have hJ : J ≤ max (max J k₀) i + 1 :=
    ((le_max_left J k₀).trans (le_max_left _ i)).trans (Nat.le_succ _)
  have hk : k₀ ≤ max (max J k₀) i + 1 :=
    ((le_max_right J k₀).trans (le_max_left _ i)).trans (Nat.le_succ _)
  refine ⟨max (max J k₀) i + 1, hJ, fun n v hv hv' ↦ ?_⟩
  refine (orbit_cold N hs hφ h0 hz hsum
    (fun i u _ _ hu ↦ hk₀ _ (hk.trans (Nat.le_add_right _ i)) u hu) (fun u hu hu' ↦ ?_) n v hv
    hv').trans_lt (hsum n)
  rw [successor]
  exact doubled (closed_interval (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs _)
    ⟨hu, (hu'.trans hi).trans (hm.monotone (le_max_right _ _))⟩)

/-- **A COLD ORBIT IS A COLD SCHEDULE.** If the orbit `target^[n + 1] z` reads at most `1/80` at
the sides `L (j + n)`, then from some doubling `m` on it is the sequence of the couplings of a
`ColdSchedule` of the carrier of SU(2). -/
theorem coldSchedule_of_cold_orbit {z : ℝ} (hz : base ≤ z) {j : ℕ}
    (hcold : ∀ n : ℕ, A (target^[n + 1] z) (L (j + n)) ≤ 1 / 80) :
    ∃ (m : ℕ) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L (m + j)) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] (target^[m + 1] z) := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hfl : ∀ n : ℕ, base ≤ target^[n + 1] z := fun n ↦ hz.trans (le_orbit hp _)
  have hstep : ∀ n : ℕ, |target^[n + 1 + 1] z - target^[n + 1] z -
      faithfulOneLoopSlope su2F * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope su2F) ^ 2 * Real.log 2) / target^[n + 1] z| ≤
        (0 : ℝ) := by
    intro n
    rw [Function.iterate_succ_apply' target (n + 1) z, target_eq]
    refine le_of_eq (abs_eq_zero.mpr ?_)
    unfold speed logWeight
    ring
  have hL : 0 < L j := dyadicConfBase_pos (NeZero.pos N) j
  obtain ⟨Λ, ⟨hΛ, hasymp⟩, -⟩ :=
    (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps su2F (ℓ_conf := 1) one_pos hL
      (fun n ↦ target^[n + 1] z) (fun _ ↦ 0)
      (Eventually.of_forall fun n ↦ (faithfulOneLoopSlope_le_window su2F rfl).trans (hfl n))
      (Eventually.of_forall hstep) summable_zero).2.2
  obtain ⟨m, b, e, h₁, h₂, h₃, -, h₅, h₆⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold su2F (ℓ_conf := 1) one_pos hL hΛ
      (fun n ↦ target^[n + 1] z) hasymp (Eventually.of_forall fun n ↦ by
        rw [dyadicConfBase_shift, add_comm n j]
        exact hcold n)
  refine ⟨m, b, e, ⟨h₁, h₂, h₃, fun n ↦ ?_⟩, fun n ↦ ?_⟩
  · rw [← dyadicConfBase_shift N j m]
    exact h₆ n
  · exact (h₅ n).trans (Function.iterate_add_apply target n (m + 1) z)

/-- **A COLD SCHEDULE FROM ONE FIRST CROSSING AND THE STEP ON THE BANDS OF ONE ORBIT.** If one
first crossing lies at or past `target z`, and at the `n`-th doubling after it the step holds with
the loss `φ` on the advances from the couplings of the band `[target^[n] z, target^[n + 1] z]`,
then the orbit of `z` is cold from there on. -/
theorem coldSchedule_of_crossing_and_bands (hs : A base N ≤ 1 / 80) {φ : ℝ → ℝ}
    (hφ : AntitoneOn φ (Set.Ici base)) (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u) {z : ℝ}
    (hz : base ≤ z) (hsum : ∀ n : ℕ, cap + ∑ i ∈ range n, φ (target^[i] z) < 1 / 80) {i : ℕ}
    (hi : target z ≤ x i)
    (hb : ∀ n : ℕ, stepLossOn N φ (i + 1 + n) (target^[n] z) (target^[n + 1] z)) :
    ∃ (m : ℕ) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L (m + (i + 1))) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] (target^[m + 1] z) := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  refine coldSchedule_of_cold_orbit N hz fun n ↦ ?_
  refine ((orbit_cold N hs hφ h0 hz hsum hb (fun u hu hu' ↦ ?_) n _ (hz.trans (le_orbit hp _))
    le_rfl).trans_lt (hsum n)).le
  rw [successor]
  exact doubled (closed_interval (dyadicConfBase_pos (NeZero.pos N) i) (dyadic_start hs i)
    ⟨hu, hu'.trans hi⟩)

/-- **A COLD SCHEDULE OF SU(2) WHOSE COUPLINGS ARE AN ORBIT OF THE TWO-LOOP STEP**, on a side
`L j` and from a coupling `y` as large as one likes: its `n`-th coupling is `target^[n] y`. -/
theorem exists_coldSchedule_on_orbit (hs : A base N ≤ 1 / 80) (hesc : ∀ Y : ℝ, ∃ k, Y ≤ x k)
    {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Set.Ici base)) (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u)
    (hst : ∀ Y : ℝ, ∃ z : ℝ, base ≤ z ∧ Y ≤ z ∧
      ∀ n : ℕ, cap + ∑ i ∈ range n, φ (target^[i] z) < 1 / 80)
    (hb : ∀ᶠ k : ℕ in atTop, stepLoss N φ k) (Y : ℝ) (J : ℕ) :
    ∃ j ≥ J, ∃ y ≥ Y, ∃ (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L j) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] y := by
  obtain ⟨z, hz, hzY, hsum⟩ := hst Y
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  obtain ⟨j, hj, hcold⟩ := exists_side_of_orbit N hs hesc hφ h0 hb hz hsum J
  obtain ⟨m, b, e, h₁, h₂⟩ := coldSchedule_of_cold_orbit N hz fun n ↦
    (hcold n _ (hz.trans (le_orbit hp _)) le_rfl).le
  exact ⟨m + j, le_add_left hj, target^[m + 1] z, hzY.trans (le_orbit hp _), b, e, h₁, h₂⟩

/-- **THE FIRST WALL OF SU(2) FROM THE STEP WITH A LOSS AND CROSSINGS THAT PASS EVERY BOUND.** -/
theorem wall_of_loss_and_escape (hs : A base N ≤ 1 / 80) (hesc : ∀ Y : ℝ, ∃ k, Y ≤ x k)
    {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Set.Ici base)) (h0 : ∀ u : ℝ, base ≤ u → 0 ≤ φ u)
    (hst : ∀ Y : ℝ, ∃ z : ℝ, base ≤ z ∧ Y ≤ z ∧
      ∀ n : ℕ, cap + ∑ i ∈ range n, φ (target^[i] z) < 1 / 80)
    (hb : ∀ᶠ k : ℕ in atTop, stepLoss N φ k) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  obtain ⟨z, hz, -, hsum⟩ := hst 0
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  obtain ⟨j, -, hcold⟩ := exists_side_of_orbit N hs hesc hφ h0 hb hz hsum 0
  refine (wall1_iff_exists_coldSequence su2F).mpr ⟨L j,
    ColdOrbitOfTheWilsonComparison4D.coldSequence_of_coldAlongTheOrbit su2F
      (dyadicConfBase_pos (NeZero.pos N) j) (hp.trans (target_gt hp)) fun n ↦ ?_⟩
  have h₁ := (hcold n (target^[n + 1] z) (hz.trans (le_orbit hp _)) le_rfl).le
  have e : L (j + n) = 2 ^ n * L j := by
    unfold dyadicConfBase
    ring
  rw [e] at h₁
  exact h₁

/-! ## Section 5. The floor that excludes a stall -/

/-- **A FLOOR OF THE SMALLER BOX EXCLUDES A STALL OF THE FIRST CROSSINGS.** If at infinitely many
doublings some coupling at least `δ` below the next first crossing reads at least `ε` on the
smaller box, the first crossings pass every bound. -/
theorem escape_of_floor (hs : A base N ≤ 1 / 80) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∃ᶠ k : ℕ in atTop, ∃ u : ℝ, base ≤ u ∧ u + δ ≤ x (k + 1) ∧ ε ≤ A u (L k)) :
    ∀ Y : ℝ, ∃ k, Y ≤ x k := by
  by_contra! hc
  obtain ⟨Y, hY⟩ := hc
  have hm : StrictMono (start N) := strictMono_nat_of_lt_succ (start_growth N hs)
  have hbd : BddAbove (Set.range (start N)) := ⟨Y, by rintro _ ⟨k, rfl⟩; exact (hY k).le⟩
  have hlim := tendsto_atTop_ciSup hm.monotone hbd
  have hz : ∀ k, x k ≤ ⨆ k, start N k := fun k ↦ le_ciSup hbd k
  obtain ⟨j, hj⟩ := (hlim.eventually_const_lt (sub_lt_self (⨆ k, start N k) hδ)).exists
  have hsmall : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k - j) * (1 / 80)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_sub_atTop_nat j)).mul_const (1 / 80 : ℝ)
  obtain ⟨k, ⟨u, hu, hud, hue⟩, hkj, hke⟩ := (hf.and_eventually ((eventually_ge_atTop j).and
    (hsmall.eventually_lt_const hε))).exists
  have huj : u ≤ x j := by linarith only [hud, hz (k + 1), hj]
  have hdec := cold_decay N (closed_interval (dyadicConfBase_pos (NeZero.pos N) j)
    (dyadic_start hs j) ⟨hu, huj⟩) (k - j)
  rw [Nat.add_sub_cancel' hkj] at hdec
  linarith only [hue, hdec, hke]

/-- Under the step with a loss that tends to zero, crossings that pass every bound give the floor
at all large `k`, at the distance `speed` and with the value `1/160`. -/
theorem floor_of_escape (hs : A base N ≤ 1 / 80) (hesc : ∀ Y : ℝ, ∃ k, Y ≤ x k) {φ : ℝ → ℝ}
    (hφ : Tendsto φ atTop (𝓝 0)) (hb : ∀ᶠ k : ℕ in atTop, stepLoss N φ k) :
    ∀ᶠ k : ℕ in atTop, ∃ u : ℝ, base ≤ u ∧ u + speed ≤ x (k + 1) ∧ 1 / 160 ≤ A u (L k) := by
  have hm : StrictMono (start N) := strictMono_nat_of_lt_succ (start_growth N hs)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hφ.eventually_lt_const (show (0 : ℝ) < 1 / 160 by norm_num))
  have ht : base ≤ max base T := le_max_left _ _
  have hp : 0 < max base T := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨i, hi⟩ := hesc (target (max base T))
  filter_upwards [hb, eventually_ge_atTop i] with k hk hik
  have h₁ : target (max base T) ≤ x (k + 1) :=
    hi.trans (hm.monotone (hik.trans (Nat.le_succ k)))
  obtain ⟨u, hu, he⟩ := predecessor ht ((target_gt hp).le.trans h₁) h₁
    (target_gt (hp.trans_le ((target_gt hp).le.trans h₁))).le
  have hu₀ : 0 < u := hp.trans_le hu.1
  have hub : base ≤ u := ht.trans hu.1
  have hgap : u + speed ≤ x (k + 1) := he ▸ add_speed_le_target hu₀
  have hfirst : ∀ i : ℕ, A (x i) (L i) = 1 / 80 := fun i ↦
    first_eq (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs _)
  rcases le_or_gt (x k) u with h | h
  · refine ⟨x k, start_floor N k, (add_le_add h le_rfl).trans hgap, ?_⟩
    rw [hfirst k]
    norm_num
  refine ⟨u, hub, hgap, ?_⟩
  have h₂ := hk u ⟨hub, h, by rw [he]; exact start_growth N hs k, he.le, by
    rw [he, hfirst]; exact cap_lt⟩
  rw [he, hfirst] at h₂
  have h₃ := hT u ((le_max_right _ _).trans hu.1)
  linarith only [h₂, h₃]

/-- **UNDER THE TWO-LOOP STEP THE FIRST CROSSINGS PASS EVERY BOUND EXACTLY WHEN THE SMALLER BOX
KEEPS A FLOOR** at a fixed distance below the next first crossing, at infinitely many doublings. -/
theorem escape_iff_floor (hs : A base N ≤ 1 / 80) {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝 0))
    (hb : ∀ᶠ k : ℕ in atTop, stepLoss N φ k) :
    (∀ Y : ℝ, ∃ k, Y ≤ x k) ↔ ∃ δ > 0, ∃ ε > 0, ∃ᶠ k : ℕ in atTop,
      ∃ u : ℝ, base ≤ u ∧ u + δ ≤ x (k + 1) ∧ ε ≤ A u (L k) :=
  ⟨fun h ↦ ⟨speed, coefficients.2, 1 / 160, by norm_num,
    (floor_of_escape N hs h hφ hb).frequently⟩,
    fun ⟨_, hδ, _, hε, hf⟩ ↦ escape_of_floor N hs hδ hε hf⟩

/-! ## Section 6. The step at the order `B/u²` with any constant -/

omit [NeZero N] in
/-- The loss `B/u²` falls with the coupling. -/
theorem antitoneOn_inv_sq {B : ℝ} (hB : 0 ≤ B) :
    AntitoneOn (fun u : ℝ ↦ B / u ^ 2) (Set.Ici base) := by
  intro u hu v _ huv
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  exact div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hp.le huv 2)

/-- The cold schedules on the orbits from the step at the order `B/u²`, for any constant, and
crossings that pass every bound. -/
theorem coldSchedule_of_stepBound (hs : A base N ≤ 1 / 80) (hesc : ∀ Y : ℝ, ∃ k, Y ≤ x k)
    {B : ℝ} (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k) (Y : ℝ) (J : ℕ) :
    ∃ j ≥ J, ∃ y ≥ Y, ∃ (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L j) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] y := by
  have hB : 0 ≤ max B 0 := le_max_right _ _
  exact exists_coldSchedule_on_orbit N hs hesc (antitoneOn_inv_sq hB)
    (fun u _ ↦ div_nonneg hB (sq_nonneg u)) (starts_of_inv_sq hB)
    (hb.mono fun k h ↦ stepLoss_of_stepBound N fun u hu ↦ (h u hu).trans (le_max_left _ _)) Y J

/-- **A COLD SCHEDULE FROM ONE FIRST CROSSING AND THE STEP AT THE ORDER `B/u²` ON THE BANDS OF ONE
ORBIT.** One first crossing at or past `target z`, `2 B ≤ z (1/80 - cap) speed`, and at the
`n`-th doubling after it the step at the order `B/u²` on the advances from the couplings of
`[target^[n] z, target^[n + 1] z]`. -/
theorem coldSchedule_of_crossing_and_stepBound_on_bands (hs : A base N ≤ 1 / 80) {B z : ℝ}
    (hB : 0 ≤ B) (hz : base ≤ z) (hzB : 2 * B ≤ z * D * speed) {i : ℕ} (hi : target z ≤ x i)
    (hb : ∀ n : ℕ, ∀ u : ℝ, target^[n] z ≤ u → u ≤ target^[n + 1] z → advance N (i + 1 + n) u →
      u ^ 2 * (A (target u) (L (i + 1 + n + 1)) - A u (L (i + 1 + n))) ≤ B) :
    ∃ (m : ℕ) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L (m + (i + 1))) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] (target^[m + 1] z) := by
  refine coldSchedule_of_crossing_and_bands N hs (antitoneOn_inv_sq hB)
    (fun u _ ↦ div_nonneg hB (sq_nonneg u)) hz (sum_inv_sq_lt hB hz hzB) hi
    fun n u h₁ h₂ hu ↦ ?_
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  exact (le_div_iff₀' (by positivity)).mpr (hb n u h₁ h₂ hu)

/-- **THE COLD SCHEDULES ON THE ORBITS FROM THE STEP WITH ANY CONSTANT AND THE FLOOR.** -/
theorem coldSchedule_of_stepBound_and_floor (hs : A base N ≤ 1 / 80) {B δ ε : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∃ᶠ k : ℕ in atTop, ∃ u : ℝ, base ≤ u ∧ u + δ ≤ x (k + 1) ∧ ε ≤ A u (L k))
    (Y : ℝ) (J : ℕ) :
    ∃ j ≥ J, ∃ y ≥ Y, ∃ (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L j) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] y :=
  coldSchedule_of_stepBound N hs (escape_of_floor N hs hδ hε hf) hb Y J

/-- **THE FIRST WALL OF SU(2) FROM THE STEP WITH ANY CONSTANT AND THE FLOOR.** -/
theorem wall_of_stepBound_and_floor (hs : A base N ≤ 1 / 80) {B δ ε : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∃ᶠ k : ℕ in atTop, ∃ u : ℝ, base ≤ u ∧ u + δ ≤ x (k + 1) ∧ ε ≤ A u (L k)) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  have hB : 0 ≤ max B 0 := le_max_right _ _
  exact wall_of_loss_and_escape N hs (escape_of_floor N hs hδ hε hf) (antitoneOn_inv_sq hB)
    (fun u _ ↦ div_nonneg hB (sq_nonneg u)) (starts_of_inv_sq hB)
    (hb.mono fun k h ↦ stepLoss_of_stepBound N fun u hu ↦ (h u hu).trans (le_max_left _ _))

/-- The test of the signed magnetic excess on the full two-loop advances with any constant gives
the step at the order `B/u²` with some constant. -/
theorem exists_stepBound_of_advances (hs : A base N ≤ 1 / 80) {B : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, advanceTest N B k) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, stepBound N C k := by
  refine ⟨_, hb.mono fun k h ↦ step_of_advance N hs (le_max_right B 0) fun u hu ↦ ?_⟩
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  exact (h u hu).trans
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (sub_nonneg.mpr (target_gt hp).le))

/-- The cold schedules on the orbits from the test of the signed magnetic excess on the full
two-loop advances with any constant, and the floor. -/
theorem coldSchedule_of_advances_and_floor (hs : A base N ≤ 1 / 80) {B δ ε : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, advanceTest N B k) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∃ᶠ k : ℕ in atTop, ∃ u : ℝ, base ≤ u ∧ u + δ ≤ x (k + 1) ∧ ε ≤ A u (L k))
    (Y : ℝ) (J : ℕ) :
    ∃ j ≥ J, ∃ y ≥ Y, ∃ (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2F (L j) b e ∧
      ∀ n : ℕ, faithfulTwoLoopBetaSchedule su2F b e n = target^[n] y := by
  obtain ⟨_, hC⟩ := exists_stepBound_of_advances N hs hb
  exact coldSchedule_of_stepBound_and_floor N hs hC hδ hε hf Y J

/-- **THE FIRST WALL OF SU(2) FROM THE TEST OF THE SIGNED MAGNETIC EXCESS ON THE FULL TWO-LOOP
ADVANCES WITH ANY CONSTANT, AND THE FLOOR.** -/
theorem wall_of_advances_and_floor (hs : A base N ≤ 1 / 80) {B δ ε : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, advanceTest N B k) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∃ᶠ k : ℕ in atTop, ∃ u : ℝ, base ≤ u ∧ u + δ ≤ x (k + 1) ∧ ε ≤ A u (L k)) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  obtain ⟨_, hC⟩ := exists_stepBound_of_advances N hs hb
  exact wall_of_stepBound_and_floor N hs hC hδ hε hf

end

end Aperanton.OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D
