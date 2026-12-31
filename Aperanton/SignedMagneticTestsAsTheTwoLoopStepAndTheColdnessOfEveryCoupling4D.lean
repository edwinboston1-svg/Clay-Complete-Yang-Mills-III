/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
import Aperanton.ColdGainOneTargetWeakCoupling4D
import Aperanton.SwapDefectEverySide

/-!
# The signed magnetic tests as the two-loop step and the coldness of every coupling

Namespace
`Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D`.

`A u L` is the comparison of the two Wilson boxes of SU(2) of the side `L` at the coupling `u`,
`x k` its first coupling from `187/1000` on with the value `1/80` at the side `L k = 2 ^ k N`,
and `target u` the exact two-loop step for one doubling. Root 2695 takes the first wall from one
test `budget N B k` of the signed magnetic integral `excess`, asked on two kinds of intervals.
This module says what the test is, in the values of the comparison alone.

## What it proves

1. `excess_endpoints`, `sq_excess_endpoints`: THE MAGNETIC EXCESS IS FOUR VALUES OF THE
   COMPARISON. On every interval of cold couplings from `u` to `v` the number `excess N k u v`
   is `endpoints N k u v`, which reads `A` at `u` and `v` on the side `2 L k` and at `u` on the
   side `L k`, within `(1/u - 1/v)/640`; multiplied by `u²` the difference is at most
   `(v - u)/640`.
2. `budget_iff`: the test is the conjunction of the short test and of `advanceTest`, the test on
   the full two-loop advances across an old first crossing.
   `step_of_advance`, `advance_of_step`: THE TEST ON THE FULL ADVANCES IS THE TWO-LOOP STEP AT
   THE ORDER `1/u²`, both ways with explicit constants: `advanceTest N B k` gives `stepBound` at
   `B U + errorBound`, and `stepBound N B k`, that is

       u² (A (target u) (2 L) - A u L) ≤ B

   at the tested `u`, gives `advanceTest` at `(forceFactor (187/1000) B + errorBound) / speed`.
3. `excess_at_crossing`, `short_of_growth`, `growth_of_short`: THE SHORT TEST IS A LOWER BOUND
   OF THE GROWTH OF THE FIRST CROSSING. At two successive first crossings the excess is at most
   `forceFactor (x k) / 80`; so the test holds as soon as
   `(x k)² forceFactor (x k) / 80 ≤ B (k + 1) (x (k + 1) - x k)`, and on a short crossing it
   gives `(1/80 - cap) (x k)² ≤ (rate (x k)² + B (k + 1)) (x (k + 1) - x k)`.
4. `finite_weight_of_bounded`, `short_subset`: for EVERY bounded monotone sequence `y` of reals
   and every `c > 0` the indices with `c/(k + 1) ≤ y (k + 1) - y k` have a finite harmonic
   weight; the indices that pass the short test are such indices of the sequence `x`.
5. `escape_iff_cold`: THE FIRST CROSSINGS PASS EVERY BOUND IF AND ONLY IF EVERY COUPLING FROM
   `187/1000` ON HAS A COLD BOX.
6. `both_of_budget`: the test at all large `k`, with one `B ≥ 0`, gives a cold box at every
   coupling from `187/1000` on and `stepBound` at all large `k`.
   `wall_of_step_and_one_crossing`, `wall_of_step_and_cold`: THE FIRST WALL OF SU(2) FROM THESE
   TWO: from `stepBound N B k` for `k ≥ h` with ONE first crossing past `target T`,
   `2 B ≤ T (1/80 - cap) speed`; and from `stepBound N B k` at all large `k` with a cold box at
   every coupling from `187/1000` on. No bound at every short crossing is asked.

## The row

Root 2691 (`uniform_and_wall`) takes the first wall from the two-loop step at the tested
couplings past a first crossing; root 2693 (`inverse_square_error`) compares the step with the
excess; root 2695 (`threshold_and_wall`) takes the wall from `budget` and gives the finite
harmonic weight of the indices that pass the short test when the crossings stay bounded. The
converse directions, the reading of the excess in the values of the comparison, and the tie of
the crossings to the cold couplings are new here.

## The constants at the values the hypotheses force

`speed = 11 log 2 / (6 π²) = 0.1288`, `cap = 7459/1280000 = 0.00583`,
`1/80 - cap = 0.00667`, `errorBound = 0.000331`, `forceFactor (187/1000) = 1.668`. The constant
of `advance_of_step` is `13 B + 0.0026`. In `wall_of_step_and_one_crossing` the bound on `T`
reads `T ≥ 2328 B`.

## The controls

At the desk. A group whose first crossings stay bounded (light at a high coupling) has no cold
box past their limit: by statement 5 the two sides fail together. `v = u`: both sides of
statement 1 are zero. The sequence `y k = 1 - 1/(k + 1)` is bounded and its increments are
`1/((k + 1)(k + 2))`: at `c = 1/2` the indices of statement 4 are `k = 0` alone.

## The field it works towards

The first premise of the end theorems, `TwoWallsToClayMillennium4D.Wall1ColdRoute4D` for SU(2),
in the form of roots 2691 to 2695: the two statements on the values of the comparison that the
signed magnetic integral has to give.
-/

set_option autoImplicit false

namespace Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D

open Finset Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt coefficients successor dyadic_start first_eq doubled closed_interval)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos energy)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D (weight_lt)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment increment_pos)
open Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D
  (uniform_and_wall)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
  (cooling work forceFactor excess contact_error cooling_bounds work_sandwich cold_segment
   step_length errorBound errorBound_pos upper inverse_square_error)
open Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
  (rate crossing_floor shortTest reach charge budget short_of_budget cost cost_pos
   crossing_increment)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.Psychrotes (carrier_defect_continuous)

noncomputable section

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight
local notation "q" => ((1 : ℝ) / 8)
local notation "U" => increment base
local notation "D" => ((1 : ℝ) / 80 - cap)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

/-! ## Section 1. The magnetic excess in the values of the comparison -/

/-- The excess written in the values of the comparison at the two ends of the interval. -/
def endpoints (k : ℕ) (u v : ℝ) : ℝ :=
  forceFactor u * (A v (2 * L k) - A u (2 * L k)) -
    (v - u) * (1 + (q - w) / u) * cooling N k u / speed

/-- **THE MAGNETIC EXCESS IS FOUR VALUES OF THE COMPARISON**, within `(1/u - 1/v)/640`. -/
theorem excess_endpoints (hs : A base N ≤ 1 / 80) {k : ℕ} {u v : ℝ}
    (hu : base ≤ u) (hv : u ≤ v) (hx : v ≤ x (k + 1)) :
    |excess N k u v - endpoints N k u v| ≤ (1 / u - 1 / v) / 640 := by
  have h := contact_error N hs hu hv hx
  have e : excess N k u v - endpoints N k u v =
      -(forceFactor u * (A v (2 * L k) - A u (2 * L k)) - work N k u v) := by
    unfold excess endpoints
    ring
  rw [e, abs_neg]
  exact h

/-- The same at the scale of the tests: multiplied by `u²` the difference is at most the
length of the interval over `640`. -/
theorem sq_excess_endpoints (hs : A base N ≤ 1 / 80) {k : ℕ} {u v : ℝ}
    (hu : base ≤ u) (hv : u ≤ v) (hx : v ≤ x (k + 1)) :
    |u ^ 2 * excess N k u v - u ^ 2 * endpoints N k u v| ≤ (v - u) / 640 := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hq : 0 < v := hp.trans_le hv
  have h := mul_le_mul_of_nonneg_left (excess_endpoints N hs hu hv hx) (sq_nonneg u)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u)]
  refine h.trans ?_
  have e : u ^ 2 * ((1 / u - 1 / v) / 640) = u / v * ((v - u) / 640) := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hv) (by norm_num))
    ((div_le_one hq).mpr hv)

/-! ## Section 2. The test on the full advances is the two-loop step -/

/-- The full advances that root 2695 tests: `u` below the old first crossing, its two-loop
step above it and not past the next one, with a value above the doubled cap. -/
def advance (k : ℕ) (u : ℝ) : Prop :=
  base ≤ u ∧ u < x k ∧ x k < target u ∧ target u ≤ x (k + 1) ∧ cap < A (target u) (L (k + 1))

/-- The test of the magnetic excess on the full advances. -/
def advanceTest (B : ℝ) (k : ℕ) : Prop :=
  ∀ u : ℝ, advance N k u → u ^ 2 * excess N k u (target u) ≤ B * (target u - u)

/-- The two-loop step at the order `1/u²`, on the same advances. -/
def stepBound (B : ℝ) (k : ℕ) : Prop :=
  ∀ u : ℝ, advance N k u → u ^ 2 * (A (target u) (L (k + 1)) - A u (L k)) ≤ B

/-- The test of root 2695 is the short test and the test on the full advances. -/
theorem budget_iff {B : ℝ} {k : ℕ} :
    budget N B k ↔ shortTest N B k ∧ advanceTest N B k := by
  constructor
  · intro hb
    refine ⟨short_of_budget N hb, fun u hu ↦ ?_⟩
    have h := hb u (target u) (Or.inr ⟨hu.1, hu.2.1, hu.2.2.1, rfl, hu.2.2.2.1, hu.2.2.2.2⟩)
    rwa [charge, ite_eq_right (lt_irrefl _), one_mul] at h
  · rintro ⟨h₁, h₂⟩ u v (⟨rfl, rfl, e⟩ | ⟨hu, hl, hm, rfl, hx, hc⟩)
    · rw [charge, ite_eq_left e, ← mul_assoc]
      exact h₁ e
    · rw [charge, ite_eq_right (lt_irrefl _), one_mul]
      exact h₂ u ⟨hu, hl, hm, hx, hc⟩

/-- **THE TEST ON THE FULL ADVANCES GIVES THE TWO-LOOP STEP.** -/
theorem step_of_advance (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B) {k : ℕ}
    (h : advanceTest N B k) : stepBound N (B * U + errorBound) k := by
  intro u hu
  exact upper N hs hu.1 hu.2.1.le hu.2.2.2.1 (mul_nonneg hB (increment_pos (by norm_num)).le)
    ((h u hu).trans (mul_le_mul_of_nonneg_left (step_length hu.1) hB))

/-- The constant with which the two-loop step gives the test on the full advances. -/
def advanceConstant (B : ℝ) : ℝ := (forceFactor base * B + errorBound) / speed

/-- **THE TWO-LOOP STEP GIVES THE TEST ON THE FULL ADVANCES.** -/
theorem advance_of_step (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B) {k : ℕ}
    (h : stepBound N B k) : advanceTest N (advanceConstant B) k := by
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hv := coefficients.2
  have he := (abs_le.mp (inverse_square_error N hs hu.1 hu.2.1.le hu.2.2.2.1)).1
  have hf : 0 < forceFactor u := by
    unfold forceFactor
    positivity
  have hf' : forceFactor u ≤ forceFactor base := by
    unfold forceFactor
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left hu.1 (by norm_num)))
  have hf₀ : 0 ≤ forceFactor base := hf.le.trans hf'
  have e : u ^ 2 * (errorBound / u ^ 2) = errorBound := by
    field_simp
  have h₁ : u ^ 2 * excess N k u (target u) ≤
      forceFactor u * (u ^ 2 * (A (target u) (L (k + 1)) - A u (L k))) + errorBound := by
    linear_combination mul_le_mul_of_nonneg_left he (sq_nonneg u) + e
  have h₂ : forceFactor u * (u ^ 2 * (A (target u) (L (k + 1)) - A u (L k))) ≤
      forceFactor base * B :=
    (mul_le_mul_of_nonneg_left (h u hu) hf.le).trans (mul_le_mul_of_nonneg_right hf' hB)
  have h₃ : speed ≤ target u - u := by
    have hw := coefficients.1
    rw [target_eq]
    linarith only [show 0 ≤ speed * w / u by positivity]
  have h₄ : 0 ≤ forceFactor base * B + errorBound :=
    add_nonneg (mul_nonneg hf₀ hB) errorBound_pos.le
  calc
    u ^ 2 * excess N k u (target u) ≤ forceFactor base * B + errorBound :=
      h₁.trans (add_le_add h₂ le_rfl)
    _ = advanceConstant B * speed := (div_mul_cancel₀ _ hv.ne').symm
    _ ≤ advanceConstant B * (target u - u) :=
      mul_le_mul_of_nonneg_left h₃ (div_nonneg h₄ hv.le)

/-! ## Section 3. The short test is a lower bound of the growth of the first crossing -/

/-- At two successive first crossings the excess is at most `forceFactor (x k) / 80`. -/
theorem excess_at_crossing (hs : A base N ≤ 1 / 80) (k : ℕ) :
    excess N k (x k) (x (k + 1)) ≤ forceFactor (x k) / 80 := by
  have hl := start_floor N k
  have hp := start_pos N k
  have hr := start_pos N (k + 1)
  have hh := (start_growth N hs k).le
  have h := (work_sandwich N hs hl hh le_rfl).2
  have h₁ : energy N k (x (k + 1)) ≤ (1 + 1 / (8 * x (k + 1))) * (1 / 80) :=
    mul_le_mul_of_nonneg_left (cold_segment N hs (hl.trans hh) le_rfl) (by positivity)
  have h₂ : 0 ≤ energy N k (x k) :=
    mul_nonneg (by positivity) (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)
  have h₃ : 0 ≤ (x (k + 1) - x k) * (1 + (q - w) / x k) * cooling N k (x k) / speed := by
    have hc : 0 ≤ cooling N k (x k) :=
      (div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg (x k) (L k))
        (by norm_num : (0 : ℝ) ≤ 2)).trans (cooling_bounds N hs hl le_rfl).1
    have hd := sub_nonneg.mpr hh
    have hw := (sub_pos.mpr weight_lt).le
    have hv := coefficients.2
    positivity
  unfold excess forceFactor
  linear_combination h + h₁ + h₂ + h₃

/-- **A GROWTH OF THE FIRST CROSSING GIVES THE SHORT TEST.** -/
theorem short_of_growth (hs : A base N ≤ 1 / 80) {B : ℝ} {k : ℕ}
    (h : (x k) ^ 2 * (forceFactor (x k) / 80) ≤
      B * ((k : ℝ) + 1) * (x (k + 1) - x k)) : shortTest N B k :=
  fun _ ↦ (mul_le_mul_of_nonneg_left (excess_at_crossing N hs k) (sq_nonneg _)).trans h

/-- **THE SHORT TEST GIVES A GROWTH OF THE FIRST CROSSING**, on a short crossing. -/
theorem growth_of_short (hs : A base N ≤ 1 / 80) {B : ℝ} {k : ℕ} (ht : shortTest N B k)
    (e : x (k + 1) < target (x k)) :
    D * (x k) ^ 2 ≤ (rate * (x k) ^ 2 + B * ((k : ℝ) + 1)) * (x (k + 1) - x k) := by
  linear_combination
    mul_le_mul_of_nonneg_left (crossing_floor N hs k) (sq_nonneg (x k)) + ht e

/-- **THE FINITE HARMONIC WEIGHT IS A PROPERTY OF EVERY BOUNDED MONOTONE SEQUENCE.** -/
theorem finite_weight_of_bounded {y : ℕ → ℝ} (hy : Monotone y) {Y : ℝ} (hY : ∀ k, y k ≤ Y)
    {c : ℝ} (hc : 0 < c) :
    Summable (({k | c * (1 / ((k : ℝ) + 1)) ≤ y (k + 1) - y k} : Set ℕ).indicator
      (fun k ↦ 1 / ((k : ℝ) + 1))) := by
  classical
  refine summable_of_sum_range_le
    (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) k) (c := (Y - y 0) / c) ?_
  intro n
  rw [le_div_iff₀' hc, mul_sum]
  have h : ∀ k ∈ range n,
      c * ({k | c * (1 / ((k : ℝ) + 1)) ≤ y (k + 1) - y k} : Set ℕ).indicator
        (fun k ↦ 1 / ((k : ℝ) + 1)) k ≤ y (k + 1) - y k := by
    intro k _
    by_cases hk : k ∈ ({k | c * (1 / ((k : ℝ) + 1)) ≤ y (k + 1) - y k} : Set ℕ)
    · rw [Set.indicator_of_mem hk]
      exact hk
    · rw [Set.indicator_of_notMem hk, mul_zero]
      exact sub_nonneg.mpr (hy (Nat.le_succ k))
  refine (sum_le_sum h).trans ?_
  rw [sum_range_sub y n]
  exact sub_le_sub_right (hY n) _

/-- The indices that pass the short test are indices of a growth `c/(k + 1)` of the first
crossing, with `c = (1/80 - cap) / cost B`. -/
theorem short_subset (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B) :
    {k | shortTest N B k} ⊆
      {k : ℕ | D / cost B * (1 / ((k : ℝ) + 1)) ≤ x (k + 1) - x k} := by
  intro k hk
  change D / cost B * (1 / ((k : ℝ) + 1)) ≤ x (k + 1) - x k
  rw [div_mul_eq_mul_div, div_le_iff₀' (cost_pos hB)]
  exact crossing_increment N hs hB hk

/-! ## Section 4. The first crossings and the cold couplings -/

/-- **THE FIRST CROSSINGS PASS EVERY BOUND IF AND ONLY IF EVERY COUPLING FROM `187/1000` ON HAS
A COLD BOX.** -/
theorem escape_iff_cold (hs : A base N ≤ 1 / 80) :
    (∀ Y : ℝ, ∃ k, Y ≤ x k) ↔ ∀ β : ℝ, base ≤ β → ColdCoupling A β := by
  have hN := NeZero.pos N
  constructor
  · intro h β hβ
    obtain ⟨k, hk⟩ := h β
    exact ⟨L k, dyadicConfBase_pos hN k,
      closed_interval (dyadicConfBase_pos hN k) (dyadic_start hs k) ⟨hβ, hk⟩⟩
  · intro h
    by_contra! hb
    obtain ⟨Y, hY⟩ := hb
    have hm : StrictMono (start N) := strictMono_nat_of_lt_succ (start_growth N hs)
    have hbd : BddAbove (Set.range (start N)) :=
      ⟨Y, by rintro _ ⟨k, rfl⟩; exact (hY k).le⟩
    have hlim := tendsto_atTop_ciSup hm.monotone hbd
    obtain ⟨M, hM, hc⟩ := h (⨆ k, start N k) ((start_floor N 0).trans (le_ciSup hbd 0))
    have hside : 64 * M ≤ L (64 * M) :=
      (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hN)
    have hc₁ : A (⨆ k, start N k) (L (64 * M)) ≤ 1 / 80 :=
      SwapDefectEverySide.carrier_cold_all_sides SU2Group su2GaugeCarrier _ hM hc hside
    have hc₂ : A (⨆ k, start N k) (L (64 * M + 1)) < 1 / 80 := by
      rw [successor]
      exact (doubled hc₁).trans_lt cap_lt
    have hev := (((carrier_defect_continuous su2GaugeCarrier (L (64 * M + 1))).tendsto
      (⨆ k, start N k)).comp hlim).eventually_lt_const hc₂
    obtain ⟨k, hk, hk'⟩ := (hev.and (eventually_ge_atTop (64 * M + 1))).exists
    have hstep : ∀ i, 64 * M + 1 ≤ i → A (x k) (L i) < 1 / 80 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | «base» => exact hk
      | succ i _ ih =>
        rw [successor]
        exact (doubled ih.le).trans_lt cap_lt
    exact (hstep k hk').ne (first_eq (dyadicConfBase_pos hN k) (dyadic_start hs k))

/-! ## Section 5. The first wall from the two-loop step and the crossings -/

/-- **THE TEST OF ROOT 2695 GIVES A COLD BOX AT EVERY COUPLING AND THE TWO-LOOP STEP.** -/
theorem both_of_budget (hs : A base N ≤ 1 / 80) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ k : ℕ in atTop, budget N B k) :
    (∀ β : ℝ, base ≤ β → ColdCoupling A β) ∧
      ∀ᶠ k : ℕ in atTop, stepBound N (B * U + errorBound) k := by
  refine ⟨(escape_iff_cold N hs).mp fun Y ↦ ?_,
    hb.mono fun k hk ↦ step_of_advance N hs hB ((budget_iff N).mp hk).2⟩
  obtain ⟨h, _, hh⟩ := reach N hs hB (hb.mono fun _ hk ↦ short_of_budget N hk) Y 0
  exact ⟨h, hh⟩

/-- **THE FIRST WALL OF SU(2) FROM THE TWO-LOOP STEP AND ONE FIRST CROSSING** past the two-loop
step of a `T` with `2 B ≤ T (1/80 - cap) speed`. -/
theorem wall_of_step_and_one_crossing (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {B T : ℝ} {h : ℕ} (ht : base ≤ T) (hU : U ≤ T) (hT : 2 * B ≤ T * D * speed)
    (hx : target T ≤ x h) (hb : ∀ k ≥ h, stepBound N B k) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  refine (uniform_and_wall N hN hs ht hU hx ?_).2
  intro k hk u h₁ h₂ h₃ h₄ _ h₅ _
  have h₆ := hb k hk u ⟨ht.trans h₁, h₂, h₃, h₄, h₅⟩
  linarith only [h₆, hT]

/-- **THE FIRST WALL OF SU(2) FROM THE TWO-LOOP STEP AND A COLD BOX AT EVERY COUPLING.** -/
theorem wall_of_step_and_cold (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {B : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k)
    (hc : ∀ β : ℝ, base ≤ β → ColdCoupling A β) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) := by
  obtain ⟨j, hj⟩ := eventually_atTop.1 hb
  have hp := mul_pos (sub_pos.mpr cap_lt) coefficients.2
  let T := max (max base U) (2 * B / (D * speed))
  have ht : base ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hU : U ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT : 2 * B ≤ T * D * speed := by
    have h := (div_le_iff₀ hp).mp (show 2 * B / (D * speed) ≤ T from le_max_right _ _)
    rwa [← mul_assoc] at h
  obtain ⟨m, hm⟩ := (escape_iff_cold N hs).mpr hc (target T)
  have hmono : StrictMono (start N) := strictMono_nat_of_lt_succ (start_growth N hs)
  exact wall_of_step_and_one_crossing N hN hs ht hU hT (h := max j m)
    (hm.trans (hmono.monotone (le_max_right j m)))
    fun k hk ↦ hj k ((le_max_left j m).trans hk)

end

end Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
