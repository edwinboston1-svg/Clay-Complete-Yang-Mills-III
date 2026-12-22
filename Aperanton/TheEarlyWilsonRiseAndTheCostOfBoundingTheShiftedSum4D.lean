import Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D
import Aperanton.SwapDefectAnalytic4D

/-!
# The part of each Wilson crossing before its final rise

This is the SU(2) Wilson measure on the periodic boxes of the
first-crossing construction. The doubling inequality at 1/80 places
the new defect at least 1/25000000 below the cap used to start the
last rise. On every scale, locate a positive signed action difference
S in that additional interval and retain at least 1/(50000000 S) of
two-loop clock time.

Theorem `endpoints` eliminates the choice of mean-value points up to
3/512 using only the durations between the last cap and first crossing.
Theorem `lower` includes those times in the signed comparison at 128.
Theorem `wall1_with_early_time` gives the fixed multiplier and cold
route with the corresponding allowance. Theorem `failure` quantifies
what failure requires simultaneously of the sum and the early slopes.

A bound on the unadjusted sum has additional consequences. Unless the
first crossings pull arbitrarily far ahead of the two-loop clock,
the reciprocal slopes are summable and both signs of the difference
of action variances occur within distance 1/(40 S) with magnitude
at least 20 S². Theorem `divergence` gives an obstruction to that
bound under an upper clock estimate and at most linear early slopes.
-/

noncomputable section

open Set Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Psychrotes (carrier_defect_continuous)
open Aperanton.Klitys (defectSlope hasDerivAt_swapDefect4D defectCurvature hasDerivAt_defectSlope)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
  (su2F envelope_at_cold)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (sample rate closed_interval doubled cap cap_lt first least first_pos first_eq lastCap credit
   ascent time_deriv
   coefficients samples starting_sides dyadic_start can_sample successor drift
   time_identity balance refund tangent_eq excess excess_eq one_multiplier via_collars)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D
  (shiftedSum sample_floor uniform_error)
open SwapDefectSpine SwapDefectChain

namespace Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

def margin : ℝ := 1 / 25000000

theorem margin_pos : 0 < margin := by norm_num [margin]

private lemma step {x y r : ℝ} (hx : 0 ≤ x) (hl : x ≤ y) (hu : y ≤ 2 / 5)
    (hr : 2 * y + B_rat_ub y ≤ r) : 2 * x + B_sharp x ≤ r := by
  have hh := (B_sharp_mono hx hl (hu.trans two_fifths_lt_log_two.le)).trans
    (B_sharp_le_B_rat_ub (hx.trans hl) hu)
  linarith only [hl,hr,hh]

theorem strict_cap : F_4d_opt (1 / 80) ≤ cap - margin := by
  obtain ⟨hx,hy,hz,_⟩ := optQ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 80)
  have h₂ : optQ2_4d (1 / 80) ≤ 25079114 / 1000000000 :=
    step (by norm_num : (0 : ℝ) ≤ 1 / 80) le_rfl (by norm_num)
      (by norm_num [B_rat_ub])
  have h₁ : optQ1_4d (1 / 80) ≤ 50480792 / 1000000000 :=
    step hx h₂ (by norm_num) (by norm_num [B_rat_ub])
  have h₀ : optQ0_4d (1 / 80) ≤ 102303350 / 1000000000 :=
    step hy h₁ (by norm_num) (by norm_num [B_rat_ub])
  refine (B_sharp_mono hz h₀ ((by norm_num : (102303350 : ℝ) / 1000000000 ≤
    2 / 5).trans two_fifths_lt_log_two.le)).trans ?_
  exact (B_sharp_le_B_rat_ub (by norm_num) (by norm_num)).trans
    (by norm_num [cap,margin,B_rat_ub])

theorem start_below {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    A (first L) (2 * L) ≤ cap - margin := by
  have he := first_eq hL hb
  have hq : optQ0_4d (A (first L) L) ≤ Real.log 2 := by
    rw [he]
    exact envelope_at_cold.1.le
  have hd : A (first L) (2 * L) ≤ F_4d_opt (A (first L) L) :=
    swapDefect4D_double_le_F_4d_opt SU2Group su2FundRep (first L) L hq
  rw [he] at hd
  exact hd.trans strict_cap

theorem before_cap {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    first L < lastCap L := by
  obtain ⟨hl,_,he,_⟩ := ascent hL hb
  refine hl.lt_of_ne fun h ↦ ?_
  rw [← h] at he
  linarith only [he,start_below hL hb,margin_pos]

theorem credit_lower {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    lastCap L - first L ≤ 2 * credit L := by
  have hx := first_pos hL
  have hl := before_cap hL hb
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun u ↦ u / (u + logWeight)) hl
    (fun _ hu ↦ (time_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu ↦ time_deriv (hx.trans hu.1))
  have ht₀ := hx.trans ht.1
  have hb' : base ≤ t := (show base ≤ first L from (least hL).1.1).trans ht.1.le
  have hr : logWeight ≤ t := by
    unfold logWeight
    linarith only [hb',faithfulOneLoopSlope_le_window su2F rfl]
  have hu : 1 / 2 ≤ t / (t + logWeight) :=
    (le_div_iff₀ (add_pos ht₀ coefficients.1)).mpr (by linarith only [hr])
  rw [he] at hu
  unfold credit
  linarith only [(le_div_iff₀ (sub_pos.mpr hl)).mp hu]

theorem credit_positive {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) : 0 < credit L := by
  linarith only [before_cap hL hb,credit_lower hL hb]

/-- A derivative inside the fixed short interval, allowing arbitrary
oscillations of the function before and after the observed rise. -/
private lemma traverse {f s : ℝ → ℝ} (hc : Continuous f) {x y : ℝ} (hxy : x < y)
    (hx : f x ≤ cap - margin) (hy : f y = cap)
    (hd : ∀ u ∈ Ioo x y, HasDerivAt f (s u) u) :
    ∃ u ∈ Ioo x y, f u ∈ Ioo (cap - margin) cap ∧ 0 < s u ∧
      margin ≤ (y - x) * s u := by
  have hk : IsCompact (Icc x y ∩ {u | cap ≤ f u}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨b,⟨⟨hxb,hby⟩,hfb⟩,hmin⟩ := hk.exists_isLeast ⟨y,⟨hxy.le,le_rfl⟩,hy.ge⟩
  have hp : IsCompact (Icc x b ∩ {u | f u ≤ cap - margin}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨a,⟨⟨hxa,hab⟩,hfa⟩,hmax⟩ := hp.exists_isGreatest ⟨x,⟨le_rfl,hxb⟩,hx⟩
  change cap ≤ f b at hfb
  change f a ≤ cap - margin at hfa
  have h : a < b := hab.lt_of_ne (by
    intro e
    rw [e] at hfa
    linarith only [margin_pos,hfa,hfb])
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f s h hc.continuousOn
    (fun v hv ↦ hd v ⟨hxa.trans_lt hv.1,hv.2.trans_le hby⟩)
  have hx' := hxa.trans_lt hu.1
  have hy' := hu.2.trans_le hby
  have hs : 0 < s u := he.symm ▸ div_pos
    (show 0 < f b - f a by linarith only [hfb,hfa,margin_pos]) (sub_pos.mpr h)
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  refine ⟨u,⟨hx',hy'⟩,⟨?_,?_⟩,hs,?_⟩
  · exact lt_of_not_ge fun hh ↦ hu.1.not_ge (hmax ⟨⟨hx'.le,hu.2.le⟩,hh⟩)
  · exact lt_of_not_ge fun hh ↦ hu.2.not_ge (hmin ⟨⟨hx'.le,hy'.le⟩,hh⟩)
  · have hu' := mul_le_mul_of_nonneg_right (sub_le_sub hby hxa) hs.le
    linarith only [hu',he',hfa,hfb]

def slope (L : ℕ) (u : ℝ) := defectSlope su2GaugeCarrier.wilsonPlaq u (2 * L)

def early (L : ℕ) (u : ℝ) : Prop :=
  u ∈ Ioo (first L) (lastCap L) ∧ A u (2 * L) ∈ Ioo (cap - margin) cap ∧
    0 < slope L u ∧ margin ≤ 2 * credit L * slope L u

theorem locate {L : ℕ} (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    ∃ u, early L u := by
  have hp := first_pos hL
  obtain ⟨u,hu,he,hs,hm⟩ := traverse (s := slope L) (carrier_defect_continuous su2GaugeCarrier _)
    (before_cap hL hb) (start_below hL hb) (ascent hL hb).2.2.1
    (fun _ ht ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hp.trans ht.1) (by omega))
  exact ⟨u,hu,he,hs,hm.trans (mul_le_mul_of_nonneg_right (credit_lower hL hb) hs.le)⟩

def paired (N : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ k, early (dyadicConfBase N k) (u k)

variable (N : ℕ) [NeZero N] (z u : ℕ → ℝ)

theorem can_pair (hb : A base N ≤ 1 / 80) : ∃ y, paired N y := by
  choose y hy using fun k ↦ locate (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
  exact ⟨y,hy⟩

omit [NeZero N] in
theorem interlace (hs : samples N z) (hu : paired N u) (k : ℕ) :
    u k < z k ∧ z k < u (k + 1) := by
  have h := (hs k).1.2
  rw [← successor] at h
  exact ⟨(hu k).1.2.trans (hs k).1.1,h.trans (hu (k + 1)).1.1⟩

theorem pairs_on_the_actual_boxes :
    ∀ᶠ L : ℕ in atTop, ∃ _hL : NeZero L, (∃ y, samples L y) ∧
      ∃ v, paired L v ∧ ∀ y, samples L y → ∀ k, v k < y k ∧ y k < v (k + 1) := by
  filter_upwards [starting_sides] with L hL
  let _ : NeZero L := ⟨hL.1.ne'⟩
  obtain ⟨v,hv⟩ := can_pair L hL.2
  exact ⟨inferInstance,can_sample hL.1 hL.2,v,hv,fun y hy ↦ interlace L y v hy hv⟩

def factor : ℝ := speed / δ

theorem factor_pos : 0 < factor := div_pos coefficients.2 (sub_pos.mpr cap_lt)

def measured (N : ℕ) (u : ℕ → ℝ) (k : ℕ) := slope (dyadicConfBase N k) (u k)

def minimumTime (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  margin / (2 * measured N u k)

def earlyTime (N : ℕ) (u : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, minimumTime N u k

omit [NeZero N] in
theorem measured_pos (hu : paired N u) (k : ℕ) : 0 < measured N u k := (hu k).2.2.1

omit [NeZero N] in
theorem minimum_pos (hu : paired N u) (k : ℕ) : 0 < minimumTime N u k :=
  div_pos margin_pos (mul_pos two_pos (measured_pos N u hu k))

omit [NeZero N] in
theorem minimum_le (hu : paired N u) (k : ℕ) :
    minimumTime N u k ≤ credit (dyadicConfBase N k) := by
  apply (div_le_iff₀ (mul_pos two_pos (measured_pos N u hu k))).mpr
  unfold measured
  linarith only [(hu k).2.2.2]

omit [NeZero N] in
theorem quadratic (hu : paired N u) (n : ℕ) :
    margin * n ^ 2 ≤ 2 * earlyTime N u n * ∑ k ∈ Finset.range n, measured N u k := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (f := minimumTime N u) (g := fun k ↦ (2 / margin) * measured N u k)
    (r := fun _ ↦ (1 : ℝ)) (fun k _ ↦ (minimum_pos N u hu k).le)
    (fun k _ ↦ mul_nonneg (div_pos two_pos margin_pos).le (measured_pos N u hu k).le)
    (fun k _ ↦ by
      have hp := measured_pos N u hu k
      have hm := margin_pos
      unfold minimumTime
      exact le_of_eq (by field_simp))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,← Finset.mul_sum] at hc
  unfold earlyTime
  have hm := margin_pos
  refine (mul_le_mul_of_nonneg_left hc hm.le).trans_eq ?_
  field_simp

/-- The last-rise durations alone determine the unshifted sum. -/
def endpointSum (N n : ℕ) :=
  ∑ k ∈ Finset.range n, (speed * δ /
    (lowerClock (first (2 * dyadicConfBase N k)) - lowerClock (lastCap (dyadicConfBase N k))) - δ)

omit [NeZero N] in
theorem exact_endpoints (hs : samples N z) (n : ℕ) :
    excess N z n = endpointSum N n := by
  unfold excess endpointSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangent_eq,(hs k).2.2.2]
  have hp := (hs k).2.2.1
  have hd := sub_pos.mpr cap_lt
  congr 1
  apply (eq_div_iff (div_pos hd hp).ne').mpr
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem endpoints (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    |endpointSum N n - shiftedSum N z n 128| ≤ 3 / 512 := by
  rw [← exact_endpoints N z hs]
  exact (uniform_error N z n (sample_floor N z hb hs) (by norm_num : (1 : ℝ) ≤ 128)).trans
    (by norm_num)

theorem all_choices (hb : A base N ≤ 1 / 80) (hs : samples N z) (hy : samples N u) (n : ℕ) :
    |shiftedSum N z n 128 - shiftedSum N u n 128| ≤ 3 / 256 := by
  have hz := abs_le.mp (endpoints N z hb hs n)
  have hu := abs_le.mp (endpoints N u hb hy n)
  exact abs_le.mpr ⟨by linarith only [hz.2,hu.1],by linarith only [hz.1,hu.2]⟩

/-- The two-loop rate times the signed length sum contains both the
first-crossing lag and the time before the last rise. At b = 128
the total error is at most factor times 3/512. -/
theorem comparison (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    |factor * shiftedSum N z n 128 - (drift N z n +
      ∑ k ∈ Finset.range n, refund (dyadicConfBase N k) (z k))| ≤
      factor * (3 / 512) := by
  rw [← balance hs,excess_eq,exact_endpoints N z hs,abs_sub_comm]
  unfold factor
  rw [← mul_sub,abs_mul,abs_of_pos (show (0 : ℝ) < speed / δ from factor_pos)]
  exact mul_le_mul_of_nonneg_left (endpoints N z hb hs n) factor_pos.le

theorem lower (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) (n : ℕ) :
    drift N z n + earlyTime N u n ≤ factor * (shiftedSum N z n 128 + 3 / 512) := by
  have hh : earlyTime N u n ≤
      ∑ k ∈ Finset.range n, refund (dyadicConfBase N k) (z k) := by
    refine Finset.sum_le_sum fun k _ ↦ (minimum_le N u hu k).trans ?_
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _)
      (mul_pos (sub_pos.mpr cap_lt) (hs k).2.2.1).le)
  linarith only [hh,(abs_le.mp (comparison N z hb hs n)).1]

theorem wall1_with_early_time (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (hu : paired N u) {B : ℝ}
    (h : ∀ n, shiftedSum N z n 128 ≤ B + earlyTime N u n / factor) :
    (∃ M : ℕ, ∃ _hM : NeZero M,
      LocalizingWilsonPatchDependenceToTheRetainedCollars4D.criterion M) ∧ Goal₁ := by
  have hd (n : ℕ) : drift N z n ≤ factor * (B + 3 / 512) := by
    have he := mul_le_mul_of_nonneg_left (h n) factor_pos.le
    rw [mul_add,mul_div_cancel₀ _ factor_pos.ne'] at he
    linarith only [he,lower N z u hb hs hu n]
  have hM := one_multiplier (NeZero.pos N) hb hs hd
  exact ⟨hM,via_collars hM⟩

def lead (N n : ℕ) :=
  lowerClock (first (dyadicConfBase N n)) - (lowerClock (first N) + n * speed)

def cost (N : ℕ) (z : ℕ → ℝ) (k : ℕ) := refund (dyadicConfBase N k) (z k)

omit [NeZero N] in
theorem cost_lower (hs : samples N z) (hu : paired N u) (k : ℕ) :
    minimumTime N u k ≤ cost N z k := by
  exact (minimum_le N u hu k).trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg _)
    (mul_pos (sub_pos.mpr cap_lt) (hs k).2.2.1).le))

/-- If the shifted sum stays bounded, either the first crossings pull
arbitrarily far ahead of the two-loop clock or the whole nonnegative
correction is summable, including the times of the early rises. -/
theorem cost_dichotomy (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (hu : paired N u) {B : ℝ} (hB : ∀ n, shiftedSum N z n 128 ≤ B) :
    Tendsto (lead N) atTop atTop ∨ Summable (cost N z) := by
  refine or_iff_not_imp_right.mpr fun hn ↦ ?_
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦
    (minimum_pos N u hu k).le.trans (cost_lower N z u hs hu k))).mp hn
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hd.eventually (eventually_ge_atTop (b + factor * (B + 3 / 512)))] with n hn'
  have he := (abs_le.mp (comparison N z hb hs n)).1
  rw [time_identity hs] at he
  unfold cost at hn'
  unfold lead
  linarith only [he,hn',mul_le_mul_of_nonneg_left (hB n) factor_pos.le]

omit [NeZero N] in
theorem early_summable (hs : samples N z) (hu : paired N u) (h : Summable (cost N z)) :
    Summable (minimumTime N u) :=
  Summable.of_nonneg_of_le (fun k ↦ (minimum_pos N u hu k).le) (cost_lower N z u hs hu) h

omit [NeZero N] in
theorem slope_escape (hu : paired N u) (h : Summable (minimumTime N u)) :
    Tendsto (measured N u) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have hp : 0 < |b| + 1 := by positivity
  have hm := margin_pos
  filter_upwards [h.tendsto_atTop_zero.eventually
    (gt_mem_nhds (div_pos hm (mul_pos two_pos hp)))] with k hk
  have he := (div_lt_div_iff₀ (mul_pos two_pos (measured_pos N u hu k))
    (mul_pos two_pos hp)).mp hk
  have hi : |b| + 1 < measured N u k := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [he]
  linarith only [hi,le_abs_self b]

omit [NeZero N] in
theorem linear_slope (hu : paired N u) {C : ℝ}
    (h : ∀ k, measured N u k ≤ C * (k + 1)) :
    Tendsto (earlyTime N u) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k ↦ (minimum_pos N u hu k).le)).mp
  intro he
  have ht : Summable (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (he.mul_left (2 * C / margin))
    have hp := measured_pos N u hu k
    have hm := margin_pos
    have hC : 0 < C := by simpa using (measured_pos N u hu 0).trans_le (h 0)
    unfold minimumTime
    field_simp
    linarith only [h k]
  exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k : ℕ ↦ by positivity : ∀ k : ℕ, (0 : ℝ) ≤ 1 / (k + 1))).mpr
      Real.tendsto_sum_range_one_div_nat_succ_atTop) ht

/-- Under an upper bound on the first-crossing clock offset, even
linear growth of the early slopes forces divergence of the signed sum. -/
theorem divergence (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    {C D : ℝ} (h : ∀ k, measured N u k ≤ C * (k + 1))
    (hd : ∀ n, lead N n ≤ D) : Tendsto (fun n ↦ shiftedSum N z n 128) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [(linear_slope N u hu h).eventually
    (eventually_ge_atTop (factor * (b + 3 / 512) + D))] with n hn
  have he := lower N z u hb hs hu n
  rw [time_identity hs] at he
  have hh := hd n
  unfold lead at hh
  apply le_of_mul_le_mul_left _ factor_pos
  linarith only [he,hh,hn]

/-- The duration from the last cap to the next crossing cannot collapse
at a scale where the correction is small. -/
theorem late_duration {L : ℕ} {t : ℝ} (hL : 0 < L) (hb : A base L ≤ 1 / 80)
    (hs : sample L t) (hc : refund L t < speed) :
    speed / 3 < first (2 * L) - lastCap L := by
  have hp := coefficients.2
  have hr := hs.2.2.1
  have hd := sub_pos.mpr cap_lt
  have hh : (speed * rate L t - δ) ^ 2 / (δ * rate L t) < speed :=
    lt_of_le_of_lt (le_add_of_nonneg_right (credit_positive hL hb).le) hc
  have he := (div_lt_iff₀ (mul_pos hd hr)).mp hh
  have ht : speed / 3 < δ / rate L t := by
    apply (lt_div_iff₀ hr).mpr
    apply lt_of_mul_lt_mul_left _ (mul_pos hp hr).le
    linarith only [he,sq_nonneg δ]
  rw [← hs.2.2.2] at ht
  have hx := (first_pos hL).trans (before_cap hL hb)
  have hm := Real.log_le_log (add_pos hx coefficients.1)
    (add_le_add_left (ascent hL hb).2.1.le logWeight)
  unfold lowerClock at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hm coefficients.1.le]

def curvature (L : ℕ) (x : ℝ) := defectCurvature su2GaugeCarrier.wilsonPlaq x (2 * L)

private lemma short_interval {L : ℕ} (hL : 0 < L) {x y S : ℝ}
    (hx : 0 < x) (hxy : x < y) (h : A y (2 * L) - A x (2 * L) ≤ 1 / 80)
    (hS : S * (y - x) = 1 / 40) :
    ∃ v ∈ Ioo x y, slope L v ≤ S / 2 := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun t ↦ A t (2 * L)) (slope L) hxy
    (carrier_defect_continuous su2GaugeCarrier _).continuousOn
    (fun _ ht ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hx.trans ht.1) (by omega))
  exact ⟨v,hv,he.trans_le ((div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith only [h,hS]))⟩

private lemma change_of_slope (L : ℕ) {x y : ℝ} (h : x < y) :
    ∃ v ∈ Ioo x y, curvature L v * (y - x) = slope L y - slope L x := by
  have hd (t : ℝ) : HasDerivAt (slope L) (curvature L t) t :=
    hasDerivAt_defectSlope su2GaugeCarrier.continuous_wilsonPlaq t (2 * L)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (slope L) (curvature L) h
    (fun a _ ↦ (hd a).continuousAt.continuousWithinAt) (fun a _ ↦ hd a)
  exact ⟨v,hv,(eq_div_iff (sub_pos.mpr h).ne').mp he⟩

def spikes (L : ℕ) (x : ℝ) : Prop :=
  ∃ p ∈ Ioo (x - 1 / (40 * slope L x)) x,
  ∃ q ∈ Ioo x (x + 1 / (40 * slope L x)),
    20 * slope L x ^ 2 ≤ curvature L p ∧ curvature L q ≤ -(20 * slope L x ^ 2)

/-- Opposite signs of twice the half-box action variance minus the
full-box action variance, both within distance 1/(40 S) of slope S. -/
theorem spikes_of_room {L : ℕ} {x : ℝ} (hL : 0 < L) (hb : A base L ≤ 1 / 80)
    (hx : early L x) (hh : 1 / (40 * slope L x) < x)
    (hr : 1 / (40 * slope L x) < first (2 * L) - x) : spikes L x := by
  let w := 1 / (40 * slope L x)
  have hp := hx.2.2.1
  have hw : 0 < w := by unfold w; positivity
  have he : slope L x * w = 1 / 40 := by unfold w; field_simp
  have he' : 20 * slope L x ^ 2 * w = slope L x / 2 := by
    linarith only [congrArg (fun t ↦ 20 * slope L x * t) he]
  have h0 (y : ℝ) : 0 ≤ A y (2 * L) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg y (2 * L)
  have h₁ : x - w < x := sub_lt_self _ hw
  have h₂ : x < x + w := lt_add_of_pos_right _ hw
  have hb' := (doubled hb).trans cap_lt.le
  have hbase : base ≤ x := (show base ≤ first L from (least hL).1.1).trans hx.1.1.le
  have hu : A (x + w) (2 * L) ≤ 1 / 80 := closed_interval (by omega) hb'
    ⟨hbase.trans h₂.le,by change w < _ at hr; linarith only [hr]⟩
  obtain ⟨a,ha,ha'⟩ := short_interval (S := slope L x) hL (sub_pos.mpr hh) h₁
    (by linarith only [hx.2.1.2,cap_lt,h0 (x - w)]) (by rwa [sub_sub_cancel])
  obtain ⟨b,hb'',hb₁⟩ := short_interval (S := slope L x) hL (hw.trans hh) h₂
    (by linarith only [hu,h0 x]) (by rwa [add_sub_cancel_left])
  obtain ⟨p,ht,ht'⟩ := change_of_slope L ha.2
  obtain ⟨q,hs,hs'⟩ := change_of_slope L hb''.1
  have hn : 0 ≤ 20 * slope L x ^ 2 := by positivity
  refine ⟨p,⟨ha.1.trans ht.1,ht.2⟩,q,⟨hs.1,hs.2.trans hb''.2⟩,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr ha.2)
    have hh' : x - a ≤ w := by linarith only [ha.1]
    linarith only [ht',ha',he',mul_le_mul_of_nonneg_left hh' hn]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr hb''.1)
    have hh' : b - x ≤ w := by linarith only [hb''.2]
    linarith only [hs',hb₁,he',mul_le_mul_of_nonneg_left hh' hn]

omit [NeZero N] in
theorem inverse_slopes (hu : paired N u) (h : Summable (minimumTime N u)) :
    Summable (fun k ↦ (measured N u k)⁻¹) := by
  refine (h.mul_left (2 / margin)).congr fun k ↦ ?_
  have hp := measured_pos N u hu k
  have hm := margin_pos
  unfold minimumTime
  field_simp

theorem eventual_spikes (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (hu : paired N u) (h : Summable (cost N z)) :
    ∀ᶠ k in atTop, spikes (dyadicConfBase N k) (u k) := by
  have ht := early_summable N z u hs hu h
  have hw := (inverse_slopes N u hu ht).tendsto_atTop_zero
  have hp := coefficients.2
  filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds hp),
    hw.eventually (gt_mem_nhds (show (0 : ℝ) < 40 * base by norm_num)),
    hw.eventually (gt_mem_nhds (show 0 < 40 * (speed / 3) by positivity))] with k hk hf hg
  have hL := dyadicConfBase_pos (NeZero.pos N) k
  have he := hu k
  have hl := late_duration hL (dyadic_start hb k) (hs k) hk
  have hu' := (show base ≤ first (dyadicConfBase N k) from (least hL).1.1).trans_lt he.1.1
  have hw' : 1 / (40 * slope (dyadicConfBase N k) (u k)) = (measured N u k)⁻¹ / 40 := by
    rw [one_div,mul_inv_rev,div_eq_mul_inv]
    rfl
  refine spikes_of_room hL (dyadic_start hb k) he ?_ ?_
  · rw [hw']
    linarith only [hf,hu']
  · rw [hw']
    linarith only [hg,hl,he.1.2]

theorem consequences (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (hu : paired N u) {B : ℝ} (hB : ∀ n, shiftedSum N z n 128 ≤ B) :
    Goal₁ ∧ (Tendsto (lead N) atTop atTop ∨
      (Summable (fun k ↦ (measured N u k)⁻¹) ∧ Tendsto (measured N u) atTop atTop ∧
       ∀ᶠ k in atTop, spikes (dyadicConfBase N k) (u k))) := by
  have he (n : ℕ) : 0 ≤ earlyTime N u n :=
    Finset.sum_nonneg fun k _ ↦ (minimum_pos N u hu k).le
  refine ⟨(wall1_with_early_time N z u hb hs hu (B := B) fun n ↦
    (hB n).trans (le_add_of_nonneg_right (div_nonneg (he n) factor_pos.le))).2,?_⟩
  refine (cost_dichotomy N z u hb hs hu hB).imp_right fun hc ↦ ?_
  have ht := early_summable N z u hs hu hc
  exact ⟨inverse_slopes N u hu ht,slope_escape N u hu ht,eventual_spikes N z u hb hs hu hc⟩

/-- Failure of the cold route would force arbitrarily late violations
even after retaining the early rises and paying the entire fixed error.
The second inequality also detects the aggregate of the early slopes. -/
theorem failure (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    (h : ¬ Goal₁) (B : ℝ) (K : ℕ) :
    ∃ n > K, B + earlyTime N u n / factor < shiftedSum N z n 128 ∧
      margin * (n : ℝ) ^ 2 < 2 * factor * (shiftedSum N z n 128 - B) *
        ∑ k ∈ Finset.range n, measured N u k := by
  obtain ⟨C,hC⟩ := ((Finset.range (K + 1)).finite_toSet.image
    (fun n ↦ shiftedSum N z n 128)).bddAbove
  have hn : ¬ ∀ n, shiftedSum N z n 128 ≤ max B C + earlyTime N u n / factor :=
    fun h' ↦ h (wall1_with_early_time N z u hb hs hu h').2
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  have hK : K < n := by
    by_contra! hh
    have h' : shiftedSum N z n 128 ≤ C :=
      hC ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hh),rfl⟩
    have he : 0 ≤ earlyTime N u n := Finset.sum_nonneg fun k _ ↦ (minimum_pos N u hu k).le
    exact hn.not_ge (h'.trans ((le_max_right B C).trans
      (le_add_of_nonneg_right (div_nonneg he factor_pos.le))))
  have hB := lt_of_le_of_lt (add_le_add_left (le_max_left B C) _) hn
  refine ⟨n,hK,hB,(quadratic N u hu n).trans_lt ?_⟩
  have he : earlyTime N u n / factor < shiftedSum N z n 128 - B := by linarith only [hB]
  apply mul_lt_mul_of_pos_right
  · linarith only [(div_lt_iff₀ factor_pos).mp he]
  · exact Finset.sum_pos (fun k _ ↦ measured_pos N u hu k)
      (Finset.nonempty_range_iff.mpr (by omega))

end Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
