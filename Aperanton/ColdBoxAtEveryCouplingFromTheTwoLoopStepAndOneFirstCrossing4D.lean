/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D

/-!
# A cold box at every coupling from the two-loop step and one first crossing

Namespace `Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D`.

`A u L` is the comparison of the two Wilson boxes of SU(2) of the side `L` at the coupling `u`,
`x k` its first coupling from `187/1000` on with the value `1/80` at the side `L k = 2 ^ k N`,
and `target u` the exact two-loop step for one doubling. Root 2701 takes the first wall from the
two-loop step at the order `1/u²` (`stepBound N B k`) and a cold box at EVERY coupling from
`187/1000` on. This module takes the cold boxes from the step itself and ONE first crossing.

## What it proves

1. `cold_decay`: at a coupling that is cold at the side `L j` the comparison at the side
   `L (j + i)` is at most `(1/2) ^ i / 80`.
2. `predecessorBound N B k`: one inequality at one coupling for each doubling: at the coupling
   `u ≥ 187/1000` below `x k` whose two-loop step is the next first crossing `x (k + 1)`,

       u² (1/80 - A u (L k)) ≤ B.

   `predecessor_of_step`: it is a case of `stepBound N B k`.
3. `escape_of_predecessor`: THE FIRST CROSSINGS PASS EVERY BOUND, if `predecessorBound N B k`
   holds at infinitely many `k` and one first crossing `x m` is at least `target t` for a `t`
   with `187/1000 ≤ t` and `80 B ≤ t²`. `cold_of_predecessor`: EVERY COUPLING FROM `187/1000`
   ON THEN HAS A COLD BOX.
4. `wall_of_step_and_crossing`: THE FIRST WALL OF SU(2) from `stepBound N B k` at all large `k`
   and one first crossing at or past `target t`, `80 B ≤ t²`.
5. `constants`: `80 (B U + errorBound) ≤ 15 B + 27/1000` for `B ≥ 0`.
   `wall_of_advances`: THE FIRST WALL OF SU(2) FROM THE TEST ON THE FULL ADVANCES ALONE, at all
   large `k`, and one first crossing at or past `target t` with `15 B + 27/1000 ≤ t²`.

## The row

Root 2691 (`uniform_and_wall`) asks a first crossing past `target T` with
`2 B ≤ T (1/80 - cap) speed`, that is `T ≥ 2328 B`; root 2695 (`threshold_and_wall`) reaches it
by a test at every short crossing. Here the crossing asked is `target t` with
`t² ≥ 80 B`, and no test at a short crossing is asked. If the crossings stayed below a limit
`z`, the coupling one two-loop step below a late crossing would lie at a fixed distance below
`z`, inside the cold couplings of one side; its comparison would tend to zero along the
doublings while the next one is `1/80`, and the inequality of statement 2 would give in the
limit `s² ≤ 80 B` for an `s > t`.

## The constants at the values the hypotheses force

At `B = 0.014` the crossing asked is `1.20`, where `T ≥ 2328 B` asks a crossing past `32.7`; at
`B = 0.0014` it is `0.50`, against `3.4`. In `constants`: `80 U = 14.61` and
`80 errorBound = 0.0265`.

## The controls

At the desk. THE NUMBER 80 IS SHARP: along crossings with a limit `z` the left side of
statement 2 tends to `y²/80`, `target y = z`; so the inequality holds at all large `k` with
every `B > y²/80`, while the crossings come to `target t` for every `t < y`. With `79 B ≤ t²` in
the place of `80 B ≤ t²` such crossings would meet the hypotheses of statement 3: that is the
forged claim.

## The field it works towards

The first premise of the end theorems, `TwoWallsToClayMillennium4D.Wall1ColdRoute4D` for SU(2):
the hypothesis on every coupling of root 2701 is traded for one first crossing.
-/

set_option autoImplicit false

namespace Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D

open Finset Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt coefficients successor dyadic_start first_eq closed_interval)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
  (errorBound)
open Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
  (advanceTest stepBound step_of_advance escape_iff_cold wall_of_step_and_cold)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
  (su2F wilson_double_sq)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)

open private predecessor from
  Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D

noncomputable section

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight
local notation "U" => increment base

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

/-! ## Section 1. The decay of the comparison along the doublings at a cold coupling -/

omit [NeZero N] in
/-- At a coupling cold at the side `L j` the comparison at least halves with every doubling. -/
theorem cold_decay {u : ℝ} {j : ℕ} (h : A u (L j) ≤ 1 / 80) (i : ℕ) :
    A u (L (j + i)) ≤ (1 / 2) ^ i * (1 / 80) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have hn : 0 ≤ A u (L (j + i)) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
    have hc : A u (L (j + i)) ≤ 1 / 80 :=
      ih.trans (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    have hd := wilson_double_sq su2GaugeCarrier hc
    rw [← add_assoc, successor, pow_succ]
    nlinarith only [hd, ih, hn, mul_le_mul_of_nonneg_left hc hn]

/-! ## Section 2. One inequality for each doubling -/

/-- At the coupling whose two-loop step is the next first crossing, the smaller box reads at
least `1/80 - B/u²`. -/
def predecessorBound (B : ℝ) (k : ℕ) : Prop :=
  ∀ u : ℝ, base ≤ u → u < x k → target u = x (k + 1) → u ^ 2 * (1 / 80 - A u (L k)) ≤ B

/-- The inequality at the predecessor is a case of the two-loop step. -/
theorem predecessor_of_step (hs : A base N ≤ 1 / 80) {B : ℝ} {k : ℕ} (h : stepBound N B k) :
    predecessorBound N B k := by
  intro u hu hl he
  have e : A (target u) (L (k + 1)) = 1 / 80 := by
    rw [he]
    exact first_eq (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs _)
  have hb := h u ⟨hu, hl, he.symm ▸ start_growth N hs k, he.le, e.symm ▸ cap_lt⟩
  rwa [e] at hb

/-! ## Section 3. The first crossings pass every bound -/

/-- The statement with a strict bound of `t`. -/
private theorem escape_strict (hs : A base N ≤ 1 / 80) {B t : ℝ} {m : ℕ} (ht : base ≤ t)
    (hB : 80 * B < t ^ 2) (hx : target t ≤ x m)
    (hb : ∃ᶠ k : ℕ in atTop, predecessorBound N B k) : ∀ Y : ℝ, ∃ k, Y ≤ x k := by
  by_contra! hc
  obtain ⟨Y, hY⟩ := hc
  obtain ⟨hw, hv⟩ := coefficients
  have hN := NeZero.pos N
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hm : StrictMono (start N) := strictMono_nat_of_lt_succ (start_growth N hs)
  have hbd : BddAbove (Set.range (start N)) := ⟨Y, by rintro _ ⟨k, rfl⟩; exact (hY k).le⟩
  have hlim := tendsto_atTop_ciSup hm.monotone hbd
  have hz : ∀ k, x k ≤ ⨆ k, start N k := fun k ↦ le_ciSup hbd k
  obtain ⟨j, hj, hjm⟩ := ((hlim.eventually_const_lt
    (sub_lt_self (⨆ k, start N k) hv)).and (eventually_ge_atTop m)).exists
  -- the term that the decay leaves
  have hsmall : Tendsto (fun k : ℕ ↦ (⨆ k, start N k) ^ 2 * (1 / 2 : ℝ) ^ (k - j)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_sub_atTop_nat j)).const_mul ((⨆ k, start N k) ^ 2)
  obtain ⟨k, hk, hkj, hke⟩ := (hb.and_eventually ((eventually_ge_atTop j).and
    (hsmall.eventually_lt_const (sub_pos.mpr hB)))).exists
  -- the predecessor of the next first crossing
  have h₁ : target t ≤ x (k + 1) :=
    hx.trans (hm.monotone (hjm.trans (hkj.trans (Nat.le_succ k))))
  have h₂ : t ≤ x (k + 1) := (target_gt hp).le.trans h₁
  obtain ⟨u, hu, he⟩ := predecessor ht h₂ h₁ (target_gt (start_pos N (k + 1))).le
  have hu₀ : 0 < u := hp.trans_le hu.1
  have hgap : u + speed ≤ x (k + 1) := by
    rw [← he, target_eq]
    linarith only [show 0 ≤ speed * w / u by positivity]
  have huj : u < x j := by linarith only [hgap, hz (k + 1), hj]
  have hbase : base ≤ u := ht.trans hu.1
  have hread := hk u hbase (huj.trans_le (hm.monotone hkj)) he
  -- the comparison there is small
  have hcold : A u (L j) ≤ 1 / 80 :=
    closed_interval (dyadicConfBase_pos hN j) (dyadic_start hs j) ⟨hbase, huj.le⟩
  have hdec := cold_decay N hcold (k - j)
  rw [Nat.add_sub_cancel' hkj] at hdec
  have hsq : u ^ 2 ≤ (⨆ k, start N k) ^ 2 :=
    pow_le_pow_left₀ hu₀.le (huj.le.trans (hz j)) 2
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - j) := by positivity
  have h₃ : u ^ 2 * A u (L k) ≤ (⨆ k, start N k) ^ 2 * (1 / 2) ^ (k - j) * (1 / 80) :=
    (mul_le_mul_of_nonneg_left hdec (sq_nonneg u)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hpow) (by norm_num))
  have h₄ : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hp.le hu.1 2
  linarith only [hread, h₃, h₄, hke]

/-- **THE FIRST CROSSINGS PASS EVERY BOUND**, from the inequality at the predecessor at
infinitely many doublings and one first crossing at or past `target t`, `80 B ≤ t²`. -/
theorem escape_of_predecessor (hs : A base N ≤ 1 / 80) {B t : ℝ} {m : ℕ} (ht : base ≤ t)
    (hB : 80 * B ≤ t ^ 2) (hx : target t ≤ x m)
    (hb : ∃ᶠ k : ℕ in atTop, predecessorBound N B k) : ∀ Y : ℝ, ∃ k, Y ≤ x k := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hg := start_growth N hs m
  have h₁ : target t ≤ x (m + 1) := hx.trans hg.le
  obtain ⟨s, hs', he⟩ := predecessor ht ((target_gt hp).le.trans h₁) h₁
    (target_gt (start_pos N (m + 1))).le
  have hlt : t < s := lt_of_le_of_ne hs'.1 fun e ↦ by
    rw [e, he] at hx
    exact hg.not_ge hx
  exact escape_strict N hs (ht.trans hs'.1)
    (hB.trans_lt (pow_lt_pow_left₀ hlt hp.le two_ne_zero)) he.le hb

/-- **EVERY COUPLING FROM `187/1000` ON HAS A COLD BOX**, under the same hypotheses. -/
theorem cold_of_predecessor (hs : A base N ≤ 1 / 80) {B t : ℝ} {m : ℕ} (ht : base ≤ t)
    (hB : 80 * B ≤ t ^ 2) (hx : target t ≤ x m)
    (hb : ∃ᶠ k : ℕ in atTop, predecessorBound N B k) (β : ℝ) (hβ : base ≤ β) :
    ColdCoupling A β :=
  (escape_iff_cold N hs).mp (escape_of_predecessor N hs ht hB hx hb) β hβ

/-! ## Section 4. The first wall -/

/-- **THE FIRST WALL OF SU(2) FROM THE TWO-LOOP STEP AND ONE FIRST CROSSING** at or past
`target t`, `80 B ≤ t²`. -/
theorem wall_of_step_and_crossing (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {B t : ℝ} {m : ℕ}
    (ht : base ≤ t) (hB : 80 * B ≤ t ^ 2) (hx : target t ≤ x m)
    (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) :=
  wall_of_step_and_cold N hN hs hb (cold_of_predecessor N hs ht hB hx
    (hb.mono fun _ h ↦ predecessor_of_step N hs h).frequently)

/-- The constants of the passage from the test on the full advances to the step. -/
theorem constants {B : ℝ} (hB : 0 ≤ B) : 80 * (B * U + errorBound) ≤ 15 * B + 27 / 1000 := by
  obtain ⟨hw, hv⟩ := coefficients
  have hc := faithfulOneLoopSlope_le_window su2F rfl
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : speed ≤ 12962 / 100000 := by
    have h := mul_le_mul_of_nonneg_right hc hl.le
    unfold speed
    linarith only [h, Real.log_two_lt_d9]
  have h₂ : w / base ≤ 51 / 121 := by
    rw [div_le_iff₀ (by norm_num)]
    unfold logWeight
    linarith only [hc]
  have h₃ : U ≤ 1843 / 10000 := by
    have h : speed * (1 + w / base) ≤ 12962 / 100000 * (1 + 51 / 121) :=
      mul_le_mul h₁ (add_le_add le_rfl h₂) (by positivity) (by norm_num)
    unfold increment
    linarith only [h]
  have h₄ : w * (1 / 8 - w) ≤ 1 / 256 := by
    linarith only [sq_nonneg (w - 1 / 16)]
  unfold errorBound
  linarith only [h₃, h₄, mul_le_mul_of_nonneg_left h₃ hB, hB]

/-- **THE FIRST WALL OF SU(2) FROM THE TEST ON THE FULL ADVANCES ALONE**, and one first
crossing at or past `target t`, `15 B + 27/1000 ≤ t²`. -/
theorem wall_of_advances (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {B t : ℝ} {m : ℕ} (hB : 0 ≤ B)
    (ht : base ≤ t) (hBt : 15 * B + 27 / 1000 ≤ t ^ 2) (hx : target t ≤ x m)
    (hb : ∀ᶠ k : ℕ in atTop, advanceTest N B k) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) :=
  wall_of_step_and_crossing N hN hs ht ((constants hB).trans hBt) hx
    (hb.mono fun _ h ↦ step_of_advance N hs hB h)

end

end Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D
