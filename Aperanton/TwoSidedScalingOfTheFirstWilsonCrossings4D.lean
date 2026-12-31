/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D

/-!
# Two-sided scaling of the first Wilson crossings under signed step estimates

After one doubling at a fixed coupling the comparison is below the cap.
The positive step estimate of root 2701 prevents a return to the threshold
along the subsequent exact advances. For the other direction, start at
the threshold itself, advance, and restart at the next first crossing
whenever the advance overshoots it. A bound on negative errors keeps
the resulting comparison strictly above the cap. Doubling then puts
this coupling strictly past the preceding first crossing.

Each direction costs one doubling, independently of the length of the
interval. The two estimates concern different sets of cold endpoints.
Neither signed estimate is proved here.
-/

set_option autoImplicit false

namespace Aperanton.TwoSidedScalingOfTheFirstWilsonCrossings4D

open Filter
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_gt speed logWeight lowerClock lowerClock_step clock clock_lower clock_full_step)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt first_eq coefficients successor dyadic_start doubled closed_interval time_mono
    starting_sides)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (path path_interval path_pos path_start path_step increment)
open Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D
  (exact_step signed_violation)
open private rate from
  Aperanton.AnExactTwoLoopAdvanceBetweenTheFirstCrossingsOfSuccessiveWilsonBoxes4D
open Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
  (stepBound advance escape_iff_cold)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D (step_length)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.ColdBoxAtEveryCouplingFromTheTwoLoopStepAndOneFirstCrossing4D
  (escape_of_predecessor predecessor_of_step)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

noncomputable section

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight
local notation "U" => increment base
local notation "D" => ((1 : ℝ) / 80 - cap)
local notation "c₁" => faithfulOneLoopSlope su2F

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

private theorem increasing (hs : A base N ≤ 1 / 80) : StrictMono (start N) :=
  strictMono_nat_of_lt_succ (start_growth N hs)

private theorem slope_floor {u : ℝ} (hu : base ≤ u) : c₁ ≤ u :=
  (faithfulOneLoopSlope_le_window su2F rfl).trans hu

/-! ## Positive errors and the lower bound -/

private theorem no_return (hs : A base N ≤ 1 / 80)
    {h r : ℕ} {B T : ℝ} (ht : base ≤ T) (hU : U ≤ T) (hB : 2 * B ≤ T * D * speed)
    (hx : target T ≤ x h) (hr : h < r) (hb : ∀ k ≥ h, stepBound N B k) :
    path N h r < x r := by
  refine lt_of_le_of_ne (path_interval N hs h r).2 fun he ↦ ?_
  obtain ⟨k, hk, u, hu, hl, hh, hv, h₁, h₂⟩ := exact_step N hs hr he ht hx
  obtain ⟨_, hc, _, ha⟩ := signed_violation N hs ht hu hl hv h₁ h₂
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) (ht.trans hu)
  have hm := hb k (Finset.mem_Ico.mp hk).1 u ⟨ht.trans hu, hl, hh, hv, hc⟩
  have hd := (rate ht hu hU).trans_lt (mul_lt_mul_of_pos_left ha (pow_pos hp 2))
  linarith only [hm, hd, hB]

/-- One initial doubling suffices for all later advances, with no additional
loss in the lower clock. -/
theorem lower_interval (hs : A base N ≤ 1 / 80)
    {h : ℕ} {B T : ℝ} (ht : base ≤ T) (hU : U ≤ T) (hB : 2 * B ≤ T * D * speed)
    (hx : target T ≤ x h) (hb : ∀ k ≥ h, stepBound N B k) (n : ℕ) :
    lowerClock (x h) + n * speed < lowerClock (x (h + n + 1)) := by
  have hstrict (k : ℕ) (hk : h < k) := no_return N hs ht hU hB hx hk hb
  have hp : lowerClock (x h) + n * speed ≤ lowerClock (path N h (h + n + 1)) := by
    induction n with
    | zero =>
      rw [Nat.add_zero, path_step N le_rfl, ite_eq_left (path_start N le_rfl)]
      simp
    | succ n ih =>
      let k := h + n + 1
      have hk : h < k := by unfold k; omega
      have hnext : path N h (k + 1) = target (path N h k) := by
        have e := path_step N hk.le
        rw [ite_eq_right (hstrict k hk).ne] at e
        rcases min_choice (target (path N h k)) (x (k + 1)) with h₁|h₁
        · exact e.trans h₁
        exact ((hstrict (k + 1) (by omega)).ne (e.trans h₁)).elim
      change lowerClock (x h) + (↑(n + 1) : ℝ) * speed ≤ lowerClock (path N h (k + 1))
      rw [hnext, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add_left ih speed).trans (lowerClock_step (path_pos N hs h k))
  exact hp.trans_lt (time_mono (path_pos N hs h _) (hstrict _ (by omega)))

/-! ## Negative errors and the upper bound -/

/-- Only the old comparison must exceed the cap. The old coupling may
equal its first crossing, and the new one may lie below that crossing. -/
def reverseBound (B : ℝ) (k : ℕ) : Prop :=
  ∀ u : ℝ, base ≤ u → u ≤ x k → cap < A u (L k) → target u ≤ x (k + 1) →
    u ^ 2 * (A u (L k) - A (target u) (L (k + 1))) ≤ B

omit [NeZero N] in
private theorem above_cap {T u : ℝ} {k : ℕ} (ht : base ≤ T) (hu : T ≤ u)
    (hd : T * D < u * (A u (L k) - cap)) : cap < A u (L k) := by
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
  exact sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos hp (sub_pos.mpr cap_lt)).trans hd) (hp.le.trans hu))

omit [NeZero N] in
private theorem carry {T B u : ℝ} {k : ℕ} (ht : base ≤ T) (hU : U ≤ T)
    (hB : 2 * B ≤ T * D * speed) (hb : reverseBound N B k) (hu : T ≤ u) (hx : u ≤ x k)
    (hd : T * D < u * (A u (L k) - cap)) (hv : target u ≤ x (k + 1)) :
    T * D < target u * (A (target u) (L (k + 1)) - cap) := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) (ht.trans hu)
  have hg := hp.trans (target_gt hp)
  have h := hb u (ht.trans hu) hx (above_cap N ht hu hd) hv
  have he : A u (L k) - A (target u) (L (k + 1)) ≤ T * D * (1 / u - 1 / target u) :=
    le_of_mul_le_mul_left
      (h.trans ((show B ≤ T * D * speed / 2 by linarith only [hB]).trans (rate ht hu hU)))
      (pow_pos hp 2)
  apply (div_lt_iff₀' hg).mp
  linear_combination (div_lt_iff₀' hp).mpr hd + he

private theorem high_point (hs : A base N ≤ 1 / 80)
    {h : ℕ} {B T : ℝ} (ht : base ≤ T) (hU : U ≤ T) (hB : 2 * B ≤ T * D * speed)
    (hx : T < x h) (hb : ∀ k ≥ h, reverseBound N B k) (n : ℕ) :
    ∃ u : ℝ, T ≤ u ∧ u ≤ x (h + n) ∧ T * D < u * (A u (L (h + n)) - cap) ∧
      clock u ≤ clock (x h) + n * speed := by
  have reset (k : ℕ) (hk : h ≤ k) :
      T * D < x k * (A (x k) (L k) - cap) := by
    have he : A (x k) (L k) = 1 / 80 :=
      first_eq (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k)
    rw [he]
    exact mul_lt_mul_of_pos_right (hx.trans_le ((increasing N hs).monotone hk))
      (sub_pos.mpr cap_lt)
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨x h, hx.le, le_rfl, reset h le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hx', hd, hc⟩ := ih
    let k := h + n
    have hk : h ≤ k := by unfold k; omega
    have hl := slope_floor (ht.trans hu)
    have he : clock (target u) ≤ clock (x h) + (↑(n + 1) : ℝ) * speed := by
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (clock_full_step hl).trans (add_le_add_left hc speed)
    rcases le_total (target u) (x (k + 1)) with hv|hv
    · have hp : 0 < u := lt_of_lt_of_le (by norm_num) (ht.trans hu)
      exact ⟨target u, hu.trans (target_gt hp).le, hv,
        carry N ht hU hB (hb k hk) hu hx' hd hv, he⟩
    have hf := hx.trans_le ((increasing N hs).monotone (hk.trans (Nat.le_succ k)))
    have hclock := clock_lower (slope_floor (ht.trans hf.le)) hv
    exact ⟨x (k + 1), hf.le, le_rfl, reset _ (hk.trans (Nat.le_succ k)),
      by linarith only [hclock, hv, he]⟩

/-- A comparison above the cap cannot be at or before the preceding
first crossing. This costs at most one additional doubling. -/
theorem upper_interval (hs : A base N ≤ 1 / 80)
    {h : ℕ} {B T : ℝ} (ht : base ≤ T) (hU : U ≤ T) (hB : 2 * B ≤ T * D * speed)
    (hx : T < x h) (hb : ∀ k ≥ h, reverseBound N B k) (n : ℕ) :
    clock (x (h + n)) < clock (x h) + (↑(n + 1) : ℝ) * speed := by
  obtain ⟨u, hu, _, hd, hc⟩ := high_point N hs ht hU hB hx hb (n + 1)
  have hm : x (h + n) < u := by
    by_contra! hle
    have ha : A u (L (h + n)) ≤ 1 / 80 :=
      closed_interval (dyadicConfBase_pos (NeZero.pos N) (h + n)) (dyadic_start hs (h + n))
        ⟨ht.trans hu, hle⟩
    have he := above_cap N ht hu hd
    rw [← Nat.add_assoc, successor] at he
    exact he.not_ge (doubled ha)
  have he := clock_lower (slope_floor (start_floor N (h + n))) hm.le
  linarith only [he, hc, hm]

/-! ## The linear and logarithmic coefficients -/

private theorem late_start (hs : A base N ≤ 1 / 80)
    (hx : ∀ Y : ℝ, ∃ k, Y ≤ x k) (B : ℝ) (j : ℕ) :
    ∃ T : ℝ, ∃ h ≥ j, base ≤ T ∧ U ≤ T ∧ 2 * B ≤ T * D * speed ∧ target T ≤ x h := by
  let T := max (max base U) (2 * B / (D * speed))
  have hp := mul_pos (sub_pos.mpr cap_lt) coefficients.2
  obtain ⟨i, hi⟩ := hx (target T)
  refine ⟨T, max i j, le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_,
    hi.trans ((increasing N hs).monotone (le_max_left _ _))⟩
  rw [mul_assoc]
  exact (div_le_iff₀ hp).mp (le_max_right _ _)

/-- The original positive test gives the full logarithmic correction with
a constant loss, once the first crossings escape. -/
theorem lower_scaling (hs : A base N ≤ 1 / 80)
    (hx : ∀ Y : ℝ, ∃ k, Y ≤ x k) {B : ℝ} (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k) :
    ∃ c : ℝ, ∀ᶠ k : ℕ in atTop, c ≤ x k - k * speed - w * Real.log k := by
  obtain ⟨j, hj⟩ := eventually_atTop.1 hb
  obtain ⟨T, h, hh, ht, hu, hB, hh'⟩ := late_start N hs hx B j
  have hclock := lower_interval N hs ht hu hB hh' (fun k hk ↦ hj k (hh.trans hk))
  refine ⟨lowerClock (x h) - (h + 1 : ℝ) * speed + w * Real.log (speed / 2), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (h + 1))] with k hk
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = h + n + 1 := ⟨k - (h + 1), by omega⟩
  let m := h + n + 1
  have hm : (m : ℝ) ≤ 2 * n := by exact_mod_cast (show m ≤ 2 * n by unfold m; omega)
  have hm' : 0 < (m : ℝ) := by unfold m; positivity
  obtain ⟨hw, hv⟩ := coefficients
  have he := hclock n
  have hg := Real.log_le_log (add_pos (start_pos N h) hw)
    (add_le_add_left ((increasing N hs).monotone (show h ≤ m by unfold m; omega)) w)
  have hl : speed / 2 * m ≤ x m + w := by
    unfold lowerClock at he
    change x h - w * Real.log (x h + w) + n * speed < x m - w * Real.log (x m + w) at he
    linarith only [mul_le_mul_of_nonneg_left hg hw.le, he, start_pos N h, hw,
      mul_le_mul_of_nonneg_left hm hv.le]
  have hd := Real.log_le_log (mul_pos (half_pos hv) hm') hl
  rw [Real.log_mul (half_pos hv).ne' hm'.ne'] at hd
  have e : (m : ℝ) = h + (n : ℝ) + 1 := by simp [m]
  change _ ≤ x m - m * speed - w * Real.log m
  change lowerClock (x h) + n * speed < x m - w * Real.log (x m + w) at he
  linarith only [he, mul_le_mul_of_nonneg_left hd hw.le, congrArg (· * speed) e]

/-- The single crossing required by root 2705 suffices for the lower bound. -/
theorem lower_of_crossing (hs : A base N ≤ 1 / 80) {t B : ℝ} {m : ℕ}
    (ht : base ≤ t) (hB : 80 * B ≤ t ^ 2) (hx : target t ≤ x m)
    (hb : ∀ᶠ k : ℕ in atTop, stepBound N B k) :
    ∃ c : ℝ, ∀ᶠ k : ℕ in atTop, c ≤ x k - k * speed - w * Real.log k :=
  lower_scaling N hs (escape_of_predecessor N hs ht hB hx
    (hb.mono fun _ h ↦ predecessor_of_step N hs h).frequently) hb

/-- The upper estimate needs only the reverse test. If the first
crossings stay bounded, the upper estimate holds automatically. -/
theorem upper_scaling (hs : A base N ≤ 1 / 80)
    {B : ℝ} (hb : ∀ᶠ k : ℕ in atTop, reverseBound N B k) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, x k - k * speed - w * Real.log k ≤ C := by
  obtain ⟨hw, hv⟩ := coefficients
  by_cases hx : ∀ Y : ℝ, ∃ k, Y ≤ x k
  · obtain ⟨j, hj⟩ := eventually_atTop.1 hb
    obtain ⟨T, h, hh, ht, hu, hB, hh'⟩ := late_start N hs hx B j
    have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
    have hclock := upper_interval N hs ht hu hB ((target_gt hp).trans_le hh')
      (fun k hk ↦ hj k (hh.trans hk))
    refine ⟨clock (x h) + speed + w * Real.log (x h + 8 * speed), ?_⟩
    filter_upwards [eventually_ge_atTop h, eventually_ge_atTop 1] with k hk hk'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    let m := h + n
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast hk'
    have hm' : (n : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_add_left n h)
    have h₁ := hclock n
    rw [Nat.cast_succ] at h₁
    change clock (x m) < clock (x h) + ((n : ℝ) + 1) * speed at h₁
    have h₂ := clock_lower (slope_floor (start_floor N h))
      ((increasing N hs).monotone (show h ≤ m from Nat.le_add_right h n))
    have hv' := mul_le_mul_of_nonneg_right hm' hv.le
    have hl : x m - w ≤ (x h + 8 * speed) * m := by
      linarith only [h₁, h₂, hv', hw, hv, mul_le_mul_of_nonneg_left hm hv.le,
        mul_le_mul_of_nonneg_left hm (start_pos N h).le]
    have hy : 0 < x m - w := by
      have hf := slope_floor (start_floor N m)
      unfold logWeight at hw ⊢
      linarith only [hw, hf]
    have hd := Real.log_le_log hy hl
    have ha := start_pos N h
    rw [Real.log_mul (show x h + 8 * speed ≠ 0 by positivity)
      (show (m : ℝ) ≠ 0 by linarith only [hm])] at hd
    change x m - m * speed - w * Real.log m ≤ _
    change x m - w * Real.log (x m - w) < clock (x h) + ((n : ℝ) + 1) * speed at h₁
    linarith only [h₁, hv', mul_le_mul_of_nonneg_left hd hw.le]
  push Not at hx
  obtain ⟨Y, hY⟩ := hx
  refine ⟨Y, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hlog := Real.log_nonneg (show 1 ≤ (k : ℝ) by exact_mod_cast hk)
  linarith only [hY k, mul_nonneg hw.le hlog, mul_nonneg (Nat.cast_nonneg k) hv.le]

/-! ## What a competing pair of coefficients would force -/

private theorem separates {a b : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b) :
    Tendsto (fun k : ℕ ↦ k * a + b * Real.log k) atTop atTop := by
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases h with ha | ⟨rfl, hb⟩
  · have hr : Tendsto (fun k : ℕ ↦ a + b * (Real.log k / k)) atTop (𝓝 a) := by
      simpa only [Function.comp_def, id_eq, mul_zero, add_zero] using
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul b).const_add a
    refine (ht.atTop_mul_pos ha hr).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    change (k : ℝ) * (a + b * (Real.log k / k)) = k * a + b * Real.log k
    field_simp
  · simpa only [Function.comp_def, mul_zero, zero_add] using
      (Real.tendsto_log_atTop.comp ht).const_mul_atTop hb

/-- Even a cofinal upper estimate with smaller coefficients forces arbitrarily
large positive errors on the straddling advances of root 2701. -/
theorem slow_forces_large_rise (hs : A base N ≤ 1 / 80) (hx : ∀ Y : ℝ, ∃ k, Y ≤ x k)
    {a b C : ℝ} (hslow : a < speed ∨ a = speed ∧ b < w)
    (hfit : ∃ᶠ k : ℕ in atTop, x k - k * a - b * Real.log k ≤ C) (B H : ℝ) (j : ℕ) :
    ∃ k ≥ j, ∃ u ≥ H, advance N k u ∧ B < u ^ 2 * (A (target u) (L (k + 1)) - A u (L k)) := by
  by_contra! h
  obtain ⟨i, hi⟩ := hx (H + U)
  have hb : ∀ᶠ k : ℕ in atTop, stepBound N B k := by
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop i] with k hj hk u hu
    have he := hi.trans ((increasing N hs).monotone hk)
    exact h k hj u (by linarith only [he, hu.2.2.1, step_length hu.1]) hu
  obtain ⟨c, hc⟩ := lower_scaling N hs hx hb
  have hg := separates (a := speed - a) (b := w - b) (by
    rcases hslow with ha|⟨ha, hb'⟩
    · exact Or.inl (sub_pos.mpr ha)
    exact Or.inr ⟨sub_eq_zero.mpr ha.symm, sub_pos.mpr hb'⟩)
  obtain ⟨k, hk, hl, hd⟩ :=
    (hfit.and_eventually (hc.and (hg.eventually (eventually_gt_atTop (C - c))))).exists
  linarith only [hk, hl, hd]

/-- Even a cofinal lower estimate with larger coefficients forces arbitrarily
large drops, starting above the cap. -/
theorem fast_forces_large_drop (hs : A base N ≤ 1 / 80)
    {a b c : ℝ} (hfast : speed < a ∨ speed = a ∧ w < b)
    (hfit : ∃ᶠ k : ℕ in atTop, c ≤ x k - k * a - b * Real.log k) (B H : ℝ) (j : ℕ) :
    ∃ k ≥ j, ∃ u ≥ H, base ≤ u ∧ u ≤ x k ∧ cap < A u (L k) ∧ target u ≤ x (k + 1) ∧
      B < u ^ 2 * (A u (L k) - A (target u) (L (k + 1))) := by
  by_contra! h
  have ha : 0 < a := coefficients.2.trans_le (hfast.elim (fun e ↦ e.le) (fun e ↦ e.1.le))
  have ht := separates (a := a) (b := b) (Or.inl ha)
  obtain ⟨i, hi, hi'⟩ :=
    (hfit.and_eventually (ht.eventually (eventually_gt_atTop (H - c)))).exists
  have hi'' : H ≤ x i := by linarith only [hi, hi']
  have hb : ∀ᶠ k : ℕ in atTop, reverseBound N B k := by
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop (i + 1)]
      with k hj hk u hu hu' hv hv'
    refine h k hj u ?_ hu hu' hv hv'
    obtain _|k := k
    · omega
    have hm := hi''.trans ((increasing N hs).monotone (show i ≤ k by omega))
    by_contra! hh
    have hd : A u (L k) ≤ 1 / 80 :=
      closed_interval (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k)
        ⟨hu, hh.le.trans hm⟩
    rw [successor] at hv
    exact hv.not_ge (doubled hd)
  obtain ⟨C, hC⟩ := upper_scaling N hs hb
  have hg := separates (a := a - speed) (b := b - w) (by
    rcases hfast with ha'|⟨ha', hb'⟩
    · exact Or.inl (sub_pos.mpr ha')
    exact Or.inr ⟨sub_eq_zero.mpr ha'.symm, sub_pos.mpr hb'⟩)
  obtain ⟨k, hk, hl, hd⟩ :=
    (hfit.and_eventually (hC.and (hg.eventually (eventually_gt_atTop (C - c))))).exists
  linarith only [hk, hl, hd]

/-- An unconditional alternative for the actual SU(2) first crossings.
If a different nonzero pair fits even along a subsequence with bounded
error, exact two-loop advances with both ends cold have unbounded
scaled errors at arbitrarily large couplings and arbitrarily late
sides. A bounded subsequence implies some coupling has no cold box. -/
theorem actual_alternative :
    ∀ᶠ N : ℕ in atTop, ∀ a b C : ℝ,
      (∃ᶠ k : ℕ in atTop, |start N k - k * a - b * Real.log k| ≤ C) →
      (a = speed ∧ b = w) ∨ (a = 0 ∧ b = 0 ∧ ∃ β ≥ base, ¬ ColdCoupling A β) ∨
      ∀ (B H : ℝ) (j : ℕ), ∃ k ≥ j, ∃ u ≥ H,
        base ≤ u ∧ u ≤ start N k ∧ target u ≤ start N (k + 1) ∧
        A u (dyadicConfBase N k) ≤ 1 / 80 ∧ A (target u) (dyadicConfBase N (k + 1)) ≤ 1 / 80 ∧
        B < u ^ 2 * |A (target u) (dyadicConfBase N (k + 1)) - A u (dyadicConfBase N k)| := by
  filter_upwards [starting_sides] with M hM a b C hfit
  let _ : NeZero M := ⟨hM.1.ne'⟩
  by_cases he : a = speed ∧ b = w
  · exact Or.inl he
  right
  by_cases hx : ∀ Y : ℝ, ∃ k, Y ≤ start M k
  · right
    intro B H j
    have hv : ∃ k ≥ j, ∃ u ≥ H, base ≤ u ∧ u ≤ start M k ∧ target u ≤ start M (k + 1) ∧
        B < u ^ 2 * |A (target u) (dyadicConfBase M (k + 1)) - A u (dyadicConfBase M k)| := by
      by_cases hslow : a < speed ∨ a = speed ∧ b < w
      · obtain ⟨k, hk, u, hu, hd, hp⟩ := slow_forces_large_rise M hM.2 hx hslow
          (hfit.mono fun _ h ↦ (abs_le.mp h).2) B H j
        exact ⟨k, hk, u, hu, hd.1, hd.2.1.le, hd.2.2.2.1,
          hp.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg u))⟩
      have hfast : speed < a ∨ speed = a ∧ w < b := by
        rcases lt_trichotomy a speed with h | h | h
        · exact (hslow (Or.inl h)).elim
        · exact Or.inr ⟨h.symm, lt_of_le_of_ne
            (le_of_not_gt fun hb ↦ hslow (Or.inr ⟨h, hb⟩)) (fun hb ↦ he ⟨h, hb.symm⟩)⟩
        exact Or.inl h
      obtain ⟨k, hk, u, hu, hl, hu', _, hv, hp⟩ := fast_forces_large_drop M hM.2 hfast
        (hfit.mono fun _ h ↦ (abs_le.mp h).1) B H j
      refine ⟨k, hk, u, hu, hl, hu', hv, ?_⟩
      rw [abs_sub_comm]
      exact hp.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg u))
    obtain ⟨k, hk, u, hu, hl, hu', hv, hp⟩ := hv
    have ht := target_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < base) hl)
    exact ⟨k, hk, u, hu, hl, hu', hv,
      closed_interval (dyadicConfBase_pos hM.1 k) (dyadic_start hM.2 k) ⟨hl, hu'⟩,
      closed_interval (dyadicConfBase_pos hM.1 (k + 1)) (dyadic_start hM.2 (k + 1))
        ⟨hl.trans ht.le, hv⟩, hp⟩
  left
  have hn : ¬ ∀ β : ℝ, base ≤ β → ColdCoupling A β :=
    fun h ↦ hx ((escape_iff_cold M hM.2).mpr h)
  obtain ⟨β, hβ⟩ := not_forall.mp hn
  have hpos : ¬ (0 < a ∨ a = 0 ∧ 0 < b) := by
    intro hp
    apply hx
    intro Y
    obtain ⟨k, hk, hg⟩ :=
      (hfit.and_eventually ((separates hp).eventually (eventually_gt_atTop (Y + C)))).exists
    exact ⟨k, by linarith only [(abs_le.mp hk).1, hg]⟩
  have hneg : ¬ (0 < -a ∨ -a = 0 ∧ 0 < -b) := by
    intro hp
    obtain ⟨k, hk, hg⟩ :=
      (hfit.and_eventually ((separates hp).eventually (eventually_gt_atTop C))).exists
    linarith only [(abs_le.mp hk).2, hg, start_pos M k]
  have ha : a = 0 := le_antisymm (le_of_not_gt fun h ↦ hpos (Or.inl h))
    (le_of_not_gt fun h ↦ hneg (Or.inl (neg_pos.mpr h)))
  have hb : b = 0 := le_antisymm (le_of_not_gt fun h ↦ hpos (Or.inr ⟨ha, h⟩))
    (le_of_not_gt fun h ↦ hneg (Or.inr ⟨by rw [ha, neg_zero], neg_pos.mpr h⟩))
  exact ⟨ha, hb, β, not_imp.mp hβ⟩

end
end Aperanton.TwoSidedScalingOfTheFirstWilsonCrossings4D
