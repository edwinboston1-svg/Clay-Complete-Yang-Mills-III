/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
import Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D

/-!
# Bounded trial durations on the actual SU(2) Wilson crossings

Choose the duration using the normalized seam response. Complete the
square against the exact rate on each interval before taking any absolute
values. The error is summable even after restoring the entire volume.
The force estimate retains the negative contribution from crossings
with small signed area, together with the full time before the ascent.
-/

namespace Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D

open Finset MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
  (seamRate seamStep crossingError crossing_error_sum wall_of_seam)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt rate samples first least ascent dyadic_start coefficients drift time_identity
   successor credit credit_nonneg tangent tangent_eq via_collars one_multiplier)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock target_eq)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (step step_range)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (damping damping_min duration duration_pos clipped_gap payment payment_sum forcing)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D
  (area area_bound late_damping terminal short lastLow strong_peak payment_nn earlyBound
    weight source source_integrable)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D (sample_floor)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D G su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

private theorem delta_pos : 0 < δ := sub_pos.mpr cap_lt

/-- Choose from the seam reading alone, including zero and negative readings. -/
def best (T r : ℝ) := if T * r ≤ δ then T else δ / r

theorem best_range {T : ℝ} (hT : 0 < T) (r : ℝ) : 0 < best T r ∧ best T r ≤ T := by
  have hd := delta_pos
  unfold best
  split_ifs with h
  · exact ⟨hT,le_rfl⟩
  · have hr : 0 < r := pos_of_mul_pos_right (hd.trans (lt_of_not_ge h)) hT.le
    exact ⟨div_pos hd hr,(div_le_iff₀ hr).mpr (le_of_not_ge h)⟩

def quadratic (r q : ℝ) := speed - 2 * q + q^2 / δ * r

theorem complete_square {r : ℝ} (hr : 0 < r) (q : ℝ) :
    quadratic r q = speed - δ / r + (q * r - δ)^2 / (δ * r) := by
  have hd := delta_pos
  unfold quadratic
  generalize δ = d at *
  field_simp
  ring

theorem best_le {T : ℝ} (hT : 0 < T) (r : ℝ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ T) :
    quadratic r (best T r) ≤ quadratic r q := by
  have hd := delta_pos
  unfold best
  split_ifs with h
  · have hh : (T + q) * r ≤ 2 * δ := by
      rcases le_total r 0 with hr|hr
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr).trans (by positivity)
      · linarith only [h,mul_le_mul_of_nonneg_right hu hr]
    have hx := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)
    unfold quadratic
    generalize δ = d at *
    field_simp
    nlinarith only [hx]
  · have hr : 0 < r := pos_of_mul_pos_right (hd.trans (lt_of_not_ge h)) hT.le
    rw [complete_square hr,complete_square hr,div_mul_cancel₀ _ hr.ne',sub_self,zero_pow
      (by decide : 2 ≠ 0),zero_div,add_zero]
    exact le_add_of_nonneg_right (by positivity)

variable (N : ℕ) [NeZero N] (z : ℕ → ℝ)

/-- The trial on the actual normalized Wilson seam. -/
def trial (T : ℝ) (k : ℕ) := best T (seamRate N z k)

theorem trial_bound {T : ℝ} (hT : 0 < T) (k : ℕ) : |trial N z T k| ≤ T := by
  have h := best_range hT (seamRate N z k)
  exact (abs_of_pos h.1).trans_le h.2

def elapsed (k : ℕ) := δ / rate (dyadicConfBase N k) (z k)

omit [NeZero N] in
theorem elapsed_eq (hs : samples N z) (k : ℕ) :
    elapsed N z k + credit (dyadicConfBase N k) =
      lowerClock (first (dyadicConfBase N (k + 1))) -
        lowerClock (first (dyadicConfBase N k)) := by
  rw [elapsed,credit,← (hs k).2.2.2,successor]
  ring

omit [NeZero N] in
theorem incurred (hs : samples N z) (k : ℕ) :
    0 < elapsed N z k := div_pos delta_pos (hs k).2.2.1

def loss (k : ℕ) := speed - elapsed N z k - credit (dyadicConfBase N k)

def error (T : ℝ) (k : ℕ) := T^2 / δ * crossingError N z k

theorem error_nonneg (T : ℝ) (k : ℕ) : 0 ≤ error N z T k := by
  refine mul_nonneg (div_nonneg (sq_nonneg _) delta_pos.le) ?_
  unfold crossingError
  split_ifs <;> simp

theorem error_sum (hb : A base N ≤ 1 / 80) (hs : samples N z) (T : ℝ) :
    Summable (error N z T) := (crossing_error_sum N z hb hs).mul_left _

theorem compare_quadratic {k : ℕ} (hk : z k ≤ k) {q T : ℝ} (hq : |q| ≤ T) :
    |quadratic (seamRate N z k) q - quadratic (rate (dyadicConfBase N k) (z k)) q| ≤
      error N z T k := by
  have hq' : q^2 ≤ T^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq 2
  simp only [quadratic,add_sub_add_left_eq_sub,← mul_sub,abs_mul,error,crossingError,hk,
    ↓reduceIte,abs_of_nonneg (div_nonneg (sq_nonneg q) delta_pos.le)]
  rw [abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq' delta_pos.le) (abs_nonneg _)

theorem comparison_lower (hs : samples N z) {q : ℕ → ℝ} {T : ℝ}
    (hq : ∀ k, |q k| ≤ T) {k : ℕ} (hk : z k ≤ k) :
    loss N z k ≤ seamStep N z q k + error N z T k := by
  have hr := (hs k).2.2.1
  have ha := (abs_le.mp (compare_quadratic N z hk (hq k))).1
  rw [complete_square hr] at ha
  have hx := div_nonneg (sq_nonneg (q k * rate (dyadicConfBase N k) (z k) - δ))
    (mul_pos delta_pos hr).le
  change _ ≤ quadratic (seamRate N z k) (q k) - credit (dyadicConfBase N k) + _
  unfold loss elapsed
  linarith only [ha,hx]

theorem comparison_upper {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : z k ≤ k)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ T) :
    seamStep N z (trial N z T) k ≤
      quadratic (rate (dyadicConfBase N k) (z k)) q - credit (dyadicConfBase N k) +
        error N z T k := by
  have ha := (abs_le.mp (compare_quadratic N z hk
    (show |q| ≤ T by rwa [abs_of_nonneg hq]))).2
  change quadratic (seamRate N z k) (best T (seamRate N z k)) - _ ≤ _
  linarith only [ha,best_le hT (seamRate N z k) hq hu]

private theorem tight_step {t : ℝ} (ht : 331 ≤ t) : step t ≤ 129/1000 := by
  have hu : faithfulOneLoopSlope su2F ≤ 1858 / 10000 := by
    have hpi := Real.pi_gt_d6
    have hpi2 : (3141592 / 1000000 : ℝ)^2 < Real.pi^2 := by nlinarith
    have hden : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
    have he : su2F.c_R = 4 := killingRatio_su2_eq_kappaFund.1
    unfold faithfulOneLoopSlope
    rw [he,div_mul_eq_mul_div,div_le_iff₀ hden]
    linarith
  have hs : speed ≤ 1288 / 10000 := by
    unfold speed
    have hp := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  have hr : logWeight ≤ 8 / 100 := by unfold logWeight; linarith only [hu]
  have he : speed * logWeight / t ≤ 1 / 10000 := by
    apply (div_le_iff₀ (by linarith only [ht] : 0 < t)).mpr
    linarith only [ht,mul_le_mul hs hr coefficients.1.le (by norm_num)]
  unfold step
  rw [target_eq]
  linarith only [hs,he]

/-- Threshold for the two-loop tangent that gives a saving of one
eightieth of the one-loop time after minimization. -/
def threshold : ℝ := 80 * δ / 81

def horizon : ℝ := 81 * speed / 80

private theorem threshold_pos : 0 < threshold := by norm_num [threshold,cap]

theorem horizon_pos : 0 < horizon := by
  have := coefficients.2
  unfold horizon
  positivity

section Areas

variable (L : ℕ) [NeZero L]

def demand (t : ℝ) := step t * (10 / 239 + max (area L t) 0)

/-- A bounded charge for the signed area. The maximum is taken after
integration. At early couplings only areas above four can contribute. -/
def cost (t : ℝ) :=
  if t < 331 then (if 4 < area L t then (1 : ℝ) else 0)
  else 1 - threshold / max threshold (demand L t)

theorem cost_range (t : ℝ) : 0 ≤ cost L t ∧ cost L t ≤ 1 := by
  have ha := threshold_pos.trans_le (le_max_left threshold (demand L t))
  unfold cost
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨sub_nonneg.mpr ((div_le_one ha).mpr (le_max_left _ _)),
      sub_le_self _ (div_pos threshold_pos ha).le⟩

theorem cost_zero {t : ℝ} (ha : area L t ≤ 11 / 1195) : cost L t = 0 := by
  unfold cost
  split_ifs with ht h
  · linarith
  · rfl
  · have hl : 331 ≤ t := le_of_not_gt ht
    have hs : demand L t ≤ threshold := by
      unfold demand
      have hx : max (area L t) 0 ≤ 11 / 1195 := max_le ha (by norm_num)
      refine (mul_le_mul (tight_step hl) (add_le_add le_rfl hx)
        (add_nonneg (by norm_num) (le_max_right _ _)) (by norm_num)).trans ?_
      norm_num [threshold,cap]
    rw [max_eq_left hs,div_self threshold_pos.ne',sub_self]

theorem force_required {t : ℝ} (ht : 0 < t) (hc : 0 < cost L t) :
    11 / 1195 < area L t ∧ ∃ x ∈ Set.Ioo (lastLow L t) t, 61 / 50 < forcing L x := by
  have ha : 11 / 1195 < area L t := lt_of_not_ge fun h ↦ hc.ne' (cost_zero L h)
  exact ⟨ha,strong_peak L ht ha⟩

theorem late_tangent (hL : 2 ≤ L) {t : ℝ} (ht : 331 ≤ t) (ha : A t (2 * L) < 1 / 80) :
    tangent L t ≤ demand L t := by
  have hp : 0 < t := by linarith
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (lastLow L t) t) : 239 / 10 ≤ damping L x + 0 := by
    rw [add_zero]
    exact late_damping L hL (by linarith only [ht,short L hp ha,hx.1])
  have hs := area_bound L hp ha le_rfl hd
  rw [zero_div,add_zero] at hs
  exact mul_le_mul_of_nonneg_left hs (step_range (by linarith only [ht] : base ≤ t)).1.le

theorem early_tangent {t : ℝ} (ht : base ≤ t) (ha : A t (2 * L) < 1 / 80)
    (hu : area L t ≤ 4) : step t * slope L t ≤ δ + 1 := by
  have hp : 0 < t := by linarith
  have hh := area_bound L hp ha (by norm_num : (0 : ℝ) ≤ 239 / 10) (fun x hx ↦ by
    have he := (terminal L hp).1.1.trans hx.1
    exact le_add_of_nonneg_left ((div_nonneg (by norm_num) he.le).trans (damping_min L he)))
  have hx : max (area L t) 0 ≤ 4 := max_le hu (by norm_num)
  have hs : slope L t ≤ 5 := by linarith only [hh,hx]
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left hs (step_range ht).1.le,(step_range ht).2]

/-- A mark at low coupling requires a force above 96.6 even if the
force is highly concentrated in the terminal interval. -/
theorem early_peak {t : ℝ} (ht : 0 < t) (h : 4 < area L t) :
    ∃ x ∈ Set.Ioo (lastLow L t) t, 483 / 5 < forcing L x := by
  by_contra! hx
  have hw : Continuous (weight t) := by unfold weight; fun_prop
  have hi : IntervalIntegrable (fun x ↦ weight t x * (478 / 5)) volume (lastLow L t) t :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have hm (x : ℝ) (hx' : x ∈ Set.Ioo (lastLow L t) t) :
      source L t x ≤ weight t x * (478 / 5) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [hx x hx']
  have hd (x : ℝ) :
      HasDerivAt (fun u ↦ weight t u * 4) (weight t x * (478 / 5)) x := by
    have hw' : HasDerivAt (weight t) (weight t x * (239 / 10)) x := by
      unfold weight
      simpa only [mul_one] using (((hasDerivAt_id' x).sub_const t).const_mul (239 / 10)).exp
    exact (hw'.mul_const _).congr_deriv (by ring)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo (terminal L ht).1.2
    (source_integrable L ht) hi hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hi] at he
  have hp : 0 ≤ weight t (lastLow L t) := (Real.exp_pos _).le
  rw [show weight t t = 1 by simp [weight]] at he
  change area L t ≤ _ at he
  linarith only [h,he,hp]

end Areas

def fraction (k : ℕ) := cost (dyadicConfBase N k) (z k)

/-- Time actually paid before the last ascent is kept at full strength. -/
def signedCharge (k : ℕ) :=
  horizon * fraction N z k - speed / 80 - credit (dyadicConfBase N k)

def allowance (k : ℕ) := horizon * payment N 1 331 k + error N z horizon k

def totalAllowance := horizon * earlyBound + ∑' k, error N z horizon k

theorem late_quadratic {t r : ℝ} (L : ℕ) [NeZero L] (ht : 331 ≤ t)
    (hr : speed * r ≤ demand L t) :
    ∃ q, 0 ≤ q ∧ q ≤ horizon ∧ quadratic r q ≤ horizon * cost L t - speed / 80 := by
  let D := max threshold (demand L t)
  have hd := threshold_pos.trans_le (le_max_left threshold (demand L t))
  have hd' : 0 < D := hd
  have hs := coefficients.2
  have hδ := delta_pos
  let q := speed * δ / D
  have hq : 0 ≤ q := by unfold q; positivity
  have he : horizon * threshold = speed * δ := by unfold horizon threshold; ring
  have hu : q ≤ horizon :=
    (div_le_iff₀ hd').mpr (he.ge.trans (mul_le_mul_of_nonneg_left
      (le_max_left _ _) horizon_pos.le))
  have hqr : q * r ≤ δ := by
    rw [show q = speed * δ / D from rfl,div_mul_eq_mul_div]
    apply (div_le_iff₀ hd').mpr
    have hm := mul_le_mul_of_nonneg_left (hr.trans (le_max_right threshold _)) hδ.le
    unfold D
    linarith only [hm]
  refine ⟨q,hq,hu,?_⟩
  have hx : q^2 / δ * r ≤ q := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ]
    linarith only [mul_le_mul_of_nonneg_left hqr hq]
  have ha : horizon * cost L t = horizon - q := by
    rw [cost,ite_eq_right ht.not_gt,mul_sub,mul_one,← mul_div_assoc,he]
  rw [ha,quadratic,horizon]
  linarith only [hx]

theorem paid_trial (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    ∃ q, 0 ≤ q ∧ q ≤ horizon ∧
      quadratic (rate (dyadicConfBase N k) (z k)) q - credit (dyadicConfBase N k) ≤
        signedCharge N z k + horizon * payment N 1 331 k := by
  let L := dyadicConfBase N k
  have hL : 2 ≤ L := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have ht := sample_floor N z hb hs k
  have hp := payment_nn N (NeZero.pos N) hb k
  have ha := (hs k).2.1.2
  unfold signedCharge fraction
  by_cases he : z k < 331
  · have hu : 1 ≤ cost L (z k) + payment N 1 331 k := by
      rw [cost,ite_eq_left he]
      split_ifs with h
      · linarith only [hp]
      · have hy := early_tangent L ht ha (le_of_not_gt h)
        have hw := clipped_gap L one_pos (by omega) (dyadic_start hb k) (hs k) he hy
        have hm := mul_le_mul_of_nonneg_left hw (div_pos one_pos (duration_pos one_pos)).le
        rw [div_mul_cancel₀ _ (duration_pos one_pos).ne'] at hm
        rw [payment,successor,zero_add]
        exact hm
    have hm := mul_le_mul_of_nonneg_left hu horizon_pos.le
    refine ⟨0,le_rfl,horizon_pos.le,?_⟩
    simp only [quadratic,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,mul_zero,sub_zero,
      add_zero]
    unfold L horizon at hm
    unfold horizon
    linarith only [hm]
  · have hy := late_tangent L hL (le_of_not_gt he) ha
    rw [tangent_eq] at hy
    obtain ⟨q,hq,hq',hy'⟩ := late_quadratic L (le_of_not_gt he) hy
    refine ⟨q,hq,hq',?_⟩
    unfold L at hy'
    linarith only [hy',mul_nonneg horizon_pos.le hp]

theorem step_bound (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {k : ℕ} (hk : z k ≤ k) :
    seamStep N z (trial N z horizon) k ≤ signedCharge N z k + allowance N z k := by
  obtain ⟨q,hq,hu,ha⟩ := paid_trial N z hN hb hs k
  rw [allowance,← add_assoc]
  exact (comparison_upper N z horizon_pos hk hq hu).trans (add_le_add ha le_rfl)

theorem total_bound (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (I : Finset ℕ) : ∑ k ∈ I, allowance N z k ≤ totalAllowance N z := by
  have hp : ∑ k ∈ I, payment N 1 331 k ≤ earlyBound := by
    let n := I.sup id + 1
    have hn : I ⊆ range n := fun _ hk ↦ mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    exact (sum_le_sum_of_subset_of_nonneg hn
      (fun k _ _ ↦ payment_nn N (NeZero.pos N) hb k)).trans
      (payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n)
  unfold allowance totalAllowance
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hp horizon_pos.le)
    ((error_sum N z hb hs horizon).sum_le_tsum I (fun k _ ↦ error_nonneg N z _ k))

/-- Signed bound on any finite selection, including every admissible interval. -/
theorem signed_bound (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (I : Finset ℕ) (hi : ∀ k ∈ I, z k ≤ k) :
    (∑ k ∈ I, seamStep N z (trial N z horizon) k) +
      (∑ k ∈ I, credit (dyadicConfBase N k)) + speed / 80 * I.card ≤
        totalAllowance N z + horizon * ∑ k ∈ I, fraction N z k := by
  have h := sum_le_sum (s := I) fun k hk ↦ step_bound N z hN hb hs (hi k hk)
  rw [sum_add_distrib] at h
  unfold signedCharge at h
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  linarith only [h,total_bound N z hb hs I]

theorem fraction_required (hb : A base N ≤ 1 / 80) (hs : samples N z) {k : ℕ}
    (h : 0 < fraction N z k) :
    let L := dyadicConfBase N k
    11 / 1195 < area L (z k) ∧
      (z k < 331 → 4 < area L (z k)) ∧
      ∃ x ∈ Set.Ioo (lastLow L (z k)) (z k), z k - x < 239 / 800 ∧ 61 / 50 < forcing L x := by
  let L := dyadicConfBase N k
  have ht : 0 < z k := lt_of_lt_of_le (by norm_num : 0 < base) (sample_floor N z hb hs k)
  obtain ⟨ha,x,hx,hf⟩ := force_required L ht h
  refine ⟨ha,?_,x,hx,by linarith only [hx.1,short L ht (hs k).2.1.2],hf⟩
  intro he
  by_contra! hu
  rw [fraction,cost,ite_eq_left he,ite_eq_right hu.not_gt] at h
  exact lt_irrefl _ h

open Classical in
/-- Only crossings with a strictly positive residual charge are counted. -/
def marked (I : Finset ℕ) :=
  I.filter fun k ↦ 0 < fraction N z k

theorem marked_peak (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {I : Finset ℕ} {k : ℕ} (hm : k ∈ marked N z I) :
    let L := dyadicConfBase N k
    ∃ x ∈ Set.Ioo (lastLow L (z k)) (z k), z k - x < 239 / 800 ∧
      (if z k < 331 then 483 / 5 else 61 / 50) < forcing L x := by
  have h : 0 < fraction N z k := (mem_filter.mp hm).2
  have ht : 0 < z k := lt_of_lt_of_le (by norm_num : 0 < base) (sample_floor N z hb hs k)
  obtain ⟨_,ha,hx⟩ := fraction_required N z hb hs h
  let L := dyadicConfBase N k
  by_cases he : z k < 331
  · obtain ⟨x,hs',hf⟩ := early_peak L ht (ha he)
    exact ⟨x,hs',by linarith only [hs'.1,short L ht (hs k).2.1.2],by rwa [ite_eq_left he]⟩
  · simpa only [ite_eq_right he] using hx

theorem marked_bound (I : Finset ℕ) :
    (∑ k ∈ I, fraction N z k) ≤ (marked N z I).card := by
  classical
  have he : (∑ k ∈ marked N z I, fraction N z k) = ∑ k ∈ I, fraction N z k := by
    refine sum_subset (filter_subset _ _) fun k hk hn ↦ ?_
    exact le_antisymm (le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hk,h⟩))
      (cost_range (dyadicConfBase N k) (z k)).1
  rw [← he]
  refine (sum_le_sum fun k _ ↦ (cost_range (dyadicConfBase N k) (z k)).2).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_one]

/-- A uniform constant on every admissible interval with at most one
marked crossing per 81 indices, regardless of the heights of the peaks. -/
theorem interval_bound (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (i n : ℕ) (hi : ∀ k ∈ Ico i n, z k ≤ k)
    (hm : 81 * (marked N z (Ico i n)).card ≤ n - i) :
    ∑ k ∈ Ico i n, seamStep N z (trial N z horizon) k ≤ totalAllowance N z := by
  let I := Ico i n
  have hp : 81 * ((marked N z I).card : ℝ) ≤ I.card := by
    exact_mod_cast (show 81 * (marked N z I).card ≤ I.card by rw [Nat.card_Ico]; exact hm)
  have hx : horizon * ∑ k ∈ I, fraction N z k ≤ speed / 80 * I.card := by
    refine (mul_le_mul_of_nonneg_left (marked_bound N z I) horizon_pos.le).trans ?_
    unfold horizon
    linarith only [mul_le_mul_of_nonneg_left hp coefficients.2.le]
  have hc : 0 ≤ ∑ k ∈ I, credit (dyadicConfBase N k) :=
    sum_nonneg fun k _ ↦ credit_nonneg (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
  change (∑ k ∈ I, seamStep N z (trial N z horizon) k) ≤ _
  linarith only [hc,hx,signed_bound N z hN hb hs I hi]

/-- The true clock uses the same estimate on every index, including
couplings outside the heat window. There is no seam error in this bound. -/
theorem clock_bound (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    drift N z n ≤ (∑ k ∈ range n, signedCharge N z k) + horizon * earlyBound := by
  have h (k : ℕ) : loss N z k ≤ signedCharge N z k + horizon * payment N 1 331 k := by
    obtain ⟨q,_,_,hq⟩ := paid_trial N z hN hb hs k
    have hr := (hs k).2.2.1
    rw [complete_square hr] at hq
    unfold loss elapsed
    have hx := div_nonneg (sq_nonneg (q * rate (dyadicConfBase N k) (z k) - δ))
      (mul_pos delta_pos hr).le
    linarith only [hq,hx]
  have hx := sum_le_sum (s := range n) fun k _ ↦ h k
  rw [sum_add_distrib,← mul_sum] at hx
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n) horizon_pos.le))

theorem wall_of_charges (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B : ℝ} (h : ∀ n, ∑ k ∈ range n, signedCharge N z k ≤ B) : Goal₁ := by
  apply via_collars
  refine one_multiplier (NeZero.pos N) hb hs (B := B + horizon * earlyBound) fun n ↦ ?_
  exact (clock_bound N z hN hb hs n).trans (add_le_add (h n) le_rfl)

theorem concentration_required (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) (hw : ¬ Goal₁) (D : ℝ) :
    ∃ n : ℕ, speed / 80 * n + (∑ k ∈ range n, credit (dyadicConfBase N k)) + D <
      horizon * ∑ k ∈ range n, fraction N z k := by
  by_contra! h
  apply hw
  refine wall_of_charges N z hN hb hs (B := D) fun n ↦ ?_
  unfold signedCharge
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith only [h n]

/-- Bound on the signed drift over an arbitrary admissible interval,
necessary for every bounded trial, including a trial of changing sign. -/
theorem interval_lower (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {q : ℕ → ℝ} {T : ℝ} (hq : ∀ k, |q k| ≤ T) {i n : ℕ} (hi : i ≤ n)
    (hz : ∀ k ∈ Ico i n, z k ≤ k) :
    drift N z n - drift N z i ≤
      (∑ k ∈ Ico i n, seamStep N z q k) + ∑' k, error N z T k := by
  have h := sum_le_sum (s := Ico i n) fun k hk ↦ comparison_lower N z hs hq (hz k hk)
  rw [sum_add_distrib,sum_Ico_eq_sub _ hi] at h
  exact h.trans (add_le_add le_rfl
    ((error_sum N z hb hs T).sum_le_tsum _ (fun k _ ↦ error_nonneg N z T k)))

private theorem step_or_restart (hs : samples N z) {T : ℝ} (hT : 0 < T) {k : ℕ}
    (hk : z k ≤ k) :
    seamStep N z (trial N z T) k - error N z T k ≤ loss N z k ∨
    seamStep N z (trial N z T) k - error N z T k ≤ speed - T - credit (dyadicConfBase N k) := by
  have hr := (hs k).2.2.1
  rcases le_total (elapsed N z k) T with h|h
  · left
    have hh := comparison_upper N z hT hk (incurred N z hs k).le h
    rw [complete_square hr,elapsed,div_mul_cancel₀ _ hr.ne',sub_self,
      zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hh
    unfold loss elapsed
    linarith only [hh]
  · right
    have hh := comparison_upper N z hT hk hT.le le_rfl
    have hm : T^2 / δ * rate (dyadicConfBase N k) (z k) ≤ T := by
      rw [div_mul_eq_mul_div,div_le_iff₀ delta_pos]
      have he := (le_div_iff₀ hr).mp h
      linarith only [mul_le_mul_of_nonneg_left he hT.le]
    unfold quadratic at hh
    linarith only [hh,hm]

/-- One bounded trial suffices if the displacement of the actual crossing
clock has an upper bound on every admissible subinterval. Long ascents
each offset a whole interval bound, so there is no loss per truncation. -/
theorem interval_upper (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i n : ℕ, i ≤ n → (∀ k ∈ Ico i n, z k ≤ k) →
      drift N z n - drift N z i ≤ B)
    (i n : ℕ) (hi : i ≤ n) (hz : ∀ k ∈ Ico i n, z k ≤ k) :
    ∑ k ∈ Ico i n, seamStep N z (trial N z (speed + B)) k ≤
      B + ∑' k, error N z (speed + B) k := by
  let T := speed + B
  have hT : 0 < T := add_pos_of_pos_of_nonneg coefficients.2 hB
  let f (k : ℕ) := seamStep N z (trial N z T) k - error N z T k
  have aux (l : ℕ) (hil : i ≤ l) (hln : l ≤ n) :
      ∃ j ∈ Icc i l, ∑ k ∈ Ico i l, f k ≤ drift N z l - drift N z j := by
    induction l, hil using Nat.le_induction with
    | «base» => exact ⟨i,by simp,by simp⟩
    | succ l hl ih =>
      obtain ⟨j,hj,hij⟩ := ih (by omega)
      obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
      have he := hz l (mem_Ico.mpr ⟨hl,hln⟩)
      rcases step_or_restart N z hs hT he with hx|hx
      · refine ⟨j,mem_Icc.mpr ⟨hj₀,by omega⟩,?_⟩
        rw [sum_Ico_succ_top hl]
        have hd : drift N z (l + 1) = drift N z l + loss N z l := by
          unfold drift
          rw [sum_range_succ]
          rfl
        change f l ≤ loss N z l at hx
        linarith only [hij,hx,hd]
      · refine ⟨l + 1,mem_Icc.mpr ⟨by omega,le_rfl⟩,?_⟩
        rw [sum_Ico_succ_top hl,sub_self]
        have hu := h j l hj₁ fun k hk ↦ hz k
          (mem_Ico.mpr ⟨hj₀.trans (mem_Ico.mp hk).1,
            (mem_Ico.mp hk).2.trans_le (by omega)⟩)
        have hc := credit_nonneg (dyadicConfBase_pos (NeZero.pos N) l) (dyadic_start hb l)
        change f l ≤ speed - (speed + B) - credit (dyadicConfBase N l) at hx
        linarith only [hx,hc,hij,hu]
  obtain ⟨j,hj,ha⟩ := aux n hi le_rfl
  have hh := h j n (mem_Icc.mp hj).2 fun k hk ↦ hz k
    (mem_Ico.mpr ⟨(mem_Icc.mp hj).1.trans (mem_Ico.mp hk).1,(mem_Ico.mp hk).2⟩)
  have ht := (error_sum N z hb hs T).sum_le_tsum (Ico i n) (fun k _ ↦ error_nonneg N z T k)
  unfold f at ha
  rw [sum_sub_distrib] at ha
  unfold T at ha ht
  linarith only [ha,hh,ht]

/-- Necessary and sufficient condition for exactly the uniform interval
hypothesis in root 1947. All dependence on the trial and seam disappears. -/
theorem interval_iff (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    (∃ (q : ℕ → ℝ) (T B : ℝ), (∀ k, |q k| ≤ T) ∧
      ∀ i n : ℕ, i ≤ n → (∀ k ∈ Ico i n, z k ≤ k) → ∑ k ∈ Ico i n, seamStep N z q k ≤ B) ↔
    ∃ D : ℝ, ∀ i n : ℕ, i ≤ n → (∀ k ∈ Ico i n, z k ≤ k) →
      (n : ℝ) * speed - i * speed ≤
        lowerClock (first (dyadicConfBase N n)) - lowerClock (first (dyadicConfBase N i)) + D := by
  constructor
  · rintro ⟨q,T,B,hq,h⟩
    refine ⟨B + ∑' k, error N z T k,fun i n hi hz ↦ ?_⟩
    have ha := interval_lower N z hb hs hq hi hz
    rw [time_identity hs,time_identity hs] at ha
    linarith only [ha,h i n hi hz]
  · rintro ⟨D,h⟩
    have hd : 0 ≤ D := by simpa using h 0 0 le_rfl (by simp)
    have ha (i n : ℕ) (hi : i ≤ n) (hz : ∀ k ∈ Ico i n, z k ≤ k) :
        drift N z n - drift N z i ≤ D := by
      rw [time_identity hs,time_identity hs]
      linarith only [h i n hi hz]
    exact ⟨trial N z (speed + D),speed + D,D + ∑' k, error N z (speed + D) k,
      trial_bound N z (add_pos_of_pos_of_nonneg coefficients.2 hd),interval_upper N z hb hs hd ha⟩

/-- Failure forces intervals with arbitrarily large excess even after
subtracting the entire time before the final ascent. -/
theorem intervals_required (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) (hw : ¬ Goal₁) (D : ℝ) :
    ∃ i n : ℕ, i ≤ n ∧ (∀ k ∈ Ico i n, z k ≤ k) ∧
      (speed / 80 * (n - i : ℕ) + (∑ k ∈ Ico i n, credit (dyadicConfBase N k)) + D <
        horizon * ∑ k ∈ Ico i n, fraction N z k) := by
  by_contra! h
  apply hw
  refine wall_of_seam N z hb hs (trial_bound N z horizon_pos) (B := totalAllowance N z + D) ?_
  intro i n hi hz
  have ha := signed_bound N z hN hb hs (Ico i n) hz
  rw [Nat.card_Ico] at ha
  linarith only [ha,h i n hi hz]

theorem many_required (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) (hw : ¬ Goal₁) (d : ℕ) :
    ∃ i n : ℕ, i ≤ n ∧ (∀ k ∈ Ico i n, z k ≤ k) ∧
      n - i + d < 81 * (marked N z (Ico i n)).card := by
  obtain ⟨i,n,hi,hz,ha⟩ := intervals_required N z hN hb hs hw (speed / 80 * d)
  refine ⟨i,n,hi,hz,?_⟩
  have hc : 0 ≤ ∑ k ∈ Ico i n, credit (dyadicConfBase N k) :=
    sum_nonneg fun k _ ↦ credit_nonneg (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
  have ht := ha.trans_le (mul_le_mul_of_nonneg_left (marked_bound N z _) horizon_pos.le)
  unfold horizon at ht
  have hd : ((n - i : ℕ) : ℝ) + d < 81 * ((marked N z (Ico i n)).card : ℝ) := by
    apply lt_of_mul_lt_mul_left _ coefficients.2.le
    linarith only [ht,hc]
  exact_mod_cast hd

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (starting_sides can_sample)

/-- Specialization to the genuine Wilson crossings. The same bounded
duration rule works for every sufficiently large starting box. -/
theorem actual :
    ∀ᶠ M : ℕ in Filter.atTop, ∃ _hM : NeZero M, (∃ y, samples M y) ∧
      ∀ y, samples M y →
        (∀ k, |trial M y horizon k| ≤ horizon) ∧
        (∀ i n : ℕ, (∀ k ∈ Ico i n, y k ≤ k) →
          81 * (marked M y (Ico i n)).card ≤ n - i →
          ∑ k ∈ Ico i n, seamStep M y (trial M y horizon) k ≤ totalAllowance M y) ∧
        (∀ n, drift M y n ≤ (∑ k ∈ range n, signedCharge M y k) + horizon * earlyBound) ∧
        (¬ Goal₁ → ∀ d : ℕ, ∃ i n : ℕ, i ≤ n ∧ (∀ k ∈ Ico i n, y k ≤ k) ∧
          n - i + d < 81 * (marked M y (Ico i n)).card) := by
  filter_upwards [starting_sides,Filter.eventually_ge_atTop 2] with M hm hM
  let _ : NeZero M := ⟨hm.1.ne'⟩
  refine ⟨inferInstance,can_sample hm.1 hm.2,?_⟩
  intro y hs
  exact ⟨trial_bound M y horizon_pos,interval_bound M y hM hm.2 hs,
    clock_bound M y hM hm.2 hs,many_required M y hM hm.2 hs⟩

end

end Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D
