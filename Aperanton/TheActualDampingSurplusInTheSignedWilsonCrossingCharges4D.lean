/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D
import Aperanton.TheSpeedForcedByTheCappedAreaOfTheWilsonCrossings4D

/-!
# The cost of using fixed damping on SU(2) Wilson crossings

The forcing integral with coefficient 239/10 exceeds the positive endpoint
slope increment by a weighted integral of the actual defect derivative.
Control this surplus from both sides by the rise of the Wilson comparison.
The cumulative upper and lower estimates retain the exact crossing clock.
If cumulative charges are bounded and the last-cold two-loop errors are
summable, reciprocal positive curvature peaks must be summable too.
-/

namespace Aperanton.TheActualDampingSurplusInTheSignedWilsonCrossingCharges4D

open Finset hiding Icc Ioo Ioc
open Set MeasureTheory Filter
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt rate sample samples first first_pos ascent dyadic_start coefficients drift
   time_identity tangent tangent_eq credit time_mono successor growth credit_nonneg)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock target_eq)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope curvature)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (step step_range continuous_shift signed_variance derivative)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (size size_pos energy density damping signed_equation payment payment_sum)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D
  (area terminal short lastLow weight source source_integrable damping_explicit
   primitive integrand primitive_deriv slope_cont late_step earlyBound payment_nn)
open Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D
  (threshold horizon horizon_pos demand cost fraction signedCharge elapsed incurred loss
   clock_bound complete_square paid_trial cost_range)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "q" => ((10 : ℝ) / 239)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

private theorem delta_pos : 0 < δ := sub_pos.mpr cap_lt

theorem density_upper (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) : density N t ≤ 12 := by
  have h := Klitys.abs_ymExpect4D_plaqSum_le su2GaugeCarrier.continuous_wilsonPlaq
    (abs_charPlaq_le_dim G su2GaugeCarrier.rep) t N
  apply (div_le_iff₀ (size_pos N)).mpr
  refine (le_abs_self _).trans (h.trans ?_)
  unfold size
  push_cast
  exact le_of_eq (by ring)

variable (L : ℕ) [NeZero L]

theorem damping_upper (t : ℝ) : damping L t ≤ 24 + 3 / t := by
  unfold damping
  linarith only [density_upper (boxHalf4D (2 * L)) t, density_upper (boxFull4D (2 * L)) t]

def rise (t : ℝ) := A t (2 * L) - A (lastLow L t) (2 * L)

def surplus (t : ℝ) := area L t - max (slope L t - q) 0

theorem rise_range {t : ℝ} (ht : 0 < t) (ha : A t (2 * L) < 1 / 80) :
    0 ≤ rise L t ∧ rise L t ≤ 1 / 80 := by
  have hn : 0 ≤ A (lastLow L t) (2 * L) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  unfold rise
  refine ⟨?_, by linarith only [hn,ha]⟩
  obtain ⟨⟨hl,hu⟩,_,hs,_⟩ := terminal L ht
  rcases hu.eq_or_lt with he|he
  · rw [he,sub_self]
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (fun u ↦ A u (2 * L)) (slope L) he
    (Psychrotes.carrier_defect_continuous su2GaugeCarrier _).continuousOn
    (fun _ hy ↦ Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hl.trans hy.1) (Nat.mul_pos (by decide) (NeZero.pos L)))
  have hp := hs x ⟨hx.1,hx.2.le⟩
  rw [h] at hp
  linarith only [(lt_div_iff₀ (sub_pos.mpr he)).mp hp,he]

theorem low {t : ℝ} (ht : 0 < t) (hs : slope L t ≤ q) :
    lastLow L t = t ∧ surplus L t = 0 := by
  have hu := terminal L ht
  have he := hu.1.2.eq_or_lt.resolve_right fun h ↦
    hs.not_gt (hu.2.2.1 t ⟨h,le_rfl⟩)
  exact ⟨he,by simp [surplus,area,he,max_eq_right (sub_nonpos.mpr hs)]⟩

omit [NeZero L] in
private theorem continuous_curv : Continuous (curvature L) := by
  rw [← funext (signed_variance L)]
  exact continuous_shift L

omit [NeZero L] in
private theorem integrable_model (t c : ℝ) :
    IntervalIntegrable (integrand L t c) volume (lastLow L t) t := by
  have hw : Continuous (weight t) := by unfold weight; fun_prop
  have hi : Continuous (integrand L t c) :=
    (hw.mul (((continuous_curv L).add (continuous_const.mul (slope_cont L))).sub
      continuous_const)).sub (continuous_const.mul (slope_cont L))
  exact hi.intervalIntegrable _ _

theorem model_integral {t : ℝ} (ht : 0 < t) (c : ℝ) :
    (∫ x in lastLow L t..t, integrand L t (-c) x) =
      max (slope L t - q) 0 + c * rise L t := by
  rcases le_or_gt (slope L t) q with h|h
  · simp [rise,(low L ht h).1,max_eq_right (sub_nonpos.mpr h)]
  obtain ⟨⟨hl,hu⟩,_,_,he⟩ := terminal L ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive L t (-c))
    (fun x hx ↦ primitive_deriv L t (-c) (hl.trans_le (by rw [uIcc_of_le hu] at hx; exact hx.1)))
    (integrable_model L t (-c)), max_eq_left (sub_nonneg.mpr h.le)]
  simp only [primitive, he h, sub_self, mul_zero, weight, Real.exp_zero, one_mul,rise]
  ring

/-- The part of the forcing integral left after the endpoint term. -/
theorem surplus_integral {t : ℝ} (ht : 0 < t) :
    surplus L t = ∫ x in lastLow L t..t,
      weight t x * (damping L x - 239 / 10) * slope L x := by
  have hp := (terminal L ht).1
  have h := model_integral L ht 0
  rw [zero_mul,add_zero] at h
  rw [surplus,← h,area,← intervalIntegral.integral_sub (source_integrable L ht)
    (integrable_model L t (-0))]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp.2] at hx
  simp only [source,integrand,← signed_equation L (hp.1.trans_le hx.1)]
  ring

def floorWeight := Real.exp (-8) / 20

theorem floorWeight_pos : 0 < floorWeight := by unfold floorWeight; positivity

theorem surplus_bounds (hL : 2 ≤ L) {t : ℝ} (ht : 700 ≤ t)
    (ha : A t (2 * L) < 1 / 80) :
    floorWeight * rise L t ≤ surplus L t ∧ surplus L t ≤ 11 / 100 * rise L t := by
  have hp : 0 < t := by linarith
  obtain ⟨⟨_,hu⟩,_,hs,_⟩ := terminal L hp
  have cmp (x : ℝ) (hx : x ∈ Ioo (lastLow L t) t) :
      integrand L t (-floorWeight) x ≤ source L t x ∧
      source L t x ≤ integrand L t (-(11 / 100)) x := by
    have hd := short L hp ha
    have hb : 660 ≤ x := by linarith only [hd,hx.1,ht]
    have h0 : 0 < x := by linarith
    have hl : 1 / 20 ≤ damping L x - 239 / 10 := by
      have : 33 / x ≤ 1 / 20 := (div_le_iff₀ h0).mpr (by linarith)
      linarith only [this,damping_explicit L hL h0]
    have hh : damping L x - 239 / 10 ≤ 11 / 100 := by
      have : 3 / x ≤ 1 / 100 := (div_le_iff₀ h0).mpr (by linarith)
      linarith only [this,damping_upper L x]
    have hw : Real.exp (-8) ≤ weight t x := Real.exp_le_exp.mpr (by linarith only [hd,hx.1])
    have hw' : weight t x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx.2])
    have h₁ := mul_le_mul hw hl (by norm_num) (Real.exp_pos _).le
    have h₂ := mul_le_mul hw' hh ((by norm_num : (0 : ℝ) ≤ 1 / 20).trans hl) zero_le_one
    have hx₀ := (by norm_num : 0 ≤ q).trans (hs x ⟨hx.1,hx.2.le⟩).le
    unfold integrand source floorWeight
    rw [← signed_equation L h0]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h₁ hx₀]
    · linarith only [mul_le_mul_of_nonneg_right h₂ hx₀]
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo hu
    (integrable_model L t (-floorWeight)) (source_integrable L hp) (fun x hx ↦ (cmp x hx).1)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hu
    (source_integrable L hp) (integrable_model L t (-(11 / 100))) (fun x hx ↦ (cmp x hx).2)
  rw [model_integral L hp] at hl hh
  unfold surplus area
  constructor <;> linarith only [hl,hh]

theorem demand_eq (hL : 2 ≤ L) {t : ℝ} (ht : 700 ≤ t)
    (ha : A t (2 * L) < 1 / 80) :
    max threshold (demand L t) =
      max threshold (speed * rate L t + step t * surplus L t) := by
  have hp : 0 < t := by linarith
  have hs := (step_range (show base ≤ t by linarith)).1
  have h : step t * slope L t = speed * rate L t := tangent_eq L t
  rw [← h]
  rcases le_or_gt (slope L t) q with hx|hx
  · have hq : step t * q ≤ threshold := by
      norm_num [threshold,cap]
      linarith only [late_step (show 331 ≤ t by linarith)]
    rw [demand, (low L hp hx).2, mul_zero,add_zero,
      max_eq_left ((mul_le_mul_of_nonneg_left hx hs.le).trans hq)]
    have he : area L t = 0 := by simp [area,(low L hp hx).1]
    simpa [he] using max_eq_left hq
  · have hy := (mul_nonneg floorWeight_pos.le (rise_range L hp ha).1).trans
      (surplus_bounds L hL ht ha).1
    unfold surplus at hy ⊢
    rw [max_eq_left (sub_nonneg.mpr hx.le)] at hy ⊢
    rw [demand, max_eq_left (show 0 ≤ area L t by linarith only [hy,hx])]
    congr 1
    ring

private theorem reciprocal_control {T D p r v τ : ℝ} (hT : 0 < T) (hD : 0 < D)
    (hp : 0 < p) (hr : 0 < r) (hτ : 0 < τ) (h₁ : T * D = p) (h₂ : τ * r = p)
    (hv : 0 ≤ v) (hb : T * v ≤ p) :
    let m := min τ T
    let b := max D (r + v)
    let u := p / b
    max (τ - T) 0 ≤ τ - u ∧
    m^2 * v / 2 ≤ (τ - u) * p ∧
    (τ - u - max (τ - T) 0) * p ≤ m^2 * v := by
  intro m b u
  have hm : 0 < m := lt_min hτ hT
  have hmτ : m ≤ τ := min_le_left _ _
  have hmT : m ≤ T := min_le_right _ _
  have hDb : D ≤ b := le_max_left _ _
  have hrb : r + v ≤ b := le_max_right _ _
  have hb0 := hD.trans_le hDb
  have hu : 0 < u := div_pos hp hb0
  have hub : u * b = p := div_mul_cancel₀ _ hb0.ne'
  have hum : u ≤ m := by
    apply le_min
    · apply le_of_mul_le_mul_right _ hr
      exact (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right hv) hrb)
        hu.le).trans_eq (hub.trans h₂.symm)
    · apply le_of_mul_le_mul_right _ hD
      exact (mul_le_mul_of_nonneg_left hDb hu.le).trans_eq (hub.trans h₁.symm)
  have hm' : m * b ≤ p + m * v := by
    unfold b
    rw [mul_max_of_nonneg _ _ hm.le]
    apply max_le
    · exact ((mul_le_mul_of_nonneg_right hmT hD.le).trans_eq h₁).trans
        (le_add_of_nonneg_right (mul_nonneg hm.le hv))
    · rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right hmτ hr.le).trans_eq h₂) le_rfl
  have hmu : m ≤ 2 * u := by
    apply le_of_mul_le_mul_right _ hb0
    linarith only [hm',mul_le_mul_of_nonneg_right hmT hv,hb,hub]
  have hclip : τ - max (τ - T) 0 = m := by
    rcases le_total τ T with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero]
      exact (min_eq_left h).symm
    · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
      exact (min_eq_right h).symm
  refine ⟨by linarith only [hclip, hum],?_,?_⟩
  · calc
      _ ≤ u * (τ * v) := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul hmu hmτ hm.le (by positivity)) hv
        linarith only [h]
      _ ≤ u * (τ * b - p) := by
        apply mul_le_mul_of_nonneg_left _ hu.le
        linarith only [mul_le_mul_of_nonneg_left hrb hτ.le,h₂]
      _ = _ := by linear_combination τ * hub
  · calc
      _ = u * (m * b - p) := by
        rw [show τ - u - max (τ - T) 0 = m - u by linarith only [hclip]]
        linear_combination -m * hub
      _ ≤ u * (m * v) := mul_le_mul_of_nonneg_left (by linarith only [hm']) hu.le
      _ ≤ _ := by
        rw [← mul_assoc, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hum hm.le) hv

variable (N : ℕ) [NeZero N] (z : ℕ → ℝ)

/-- The elapsed time before clipping and the unweighted terminal rise
determine this term. It uses no forcing or covariance estimates. -/
def weightedRise (k : ℕ) :=
  (min (elapsed N z k) horizon)^2 * rise (dyadicConfBase N k) (z k)

def clipping (k : ℕ) := max (elapsed N z k - horizon) 0

theorem charge_bounds (hN : 2 ≤ N) (hs : samples N z) {k : ℕ} (ht : 700 ≤ z k) :
    let gap := signedCharge N z k - loss N z k
    clipping N z k ≤ gap ∧
    floorWeight * weightedRise N z k ≤ 2 * δ * gap ∧
    speed * δ * (gap - clipping N z k) ≤ 209 / 10000 * weightedRise N z k := by
  intro gap
  let J := dyadicConfBase N k
  have hJ : 2 ≤ J := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have ha := (hs k).2.1.2
  have h0 : 0 < z k := by linarith
  have hw := rise_range J h0 ha
  obtain ⟨hl,hu⟩ := surplus_bounds J hJ ht ha
  have hv := (mul_nonneg floorWeight_pos.le hw.1).trans hl
  obtain ⟨hs₀,hs₁⟩ := step_range (show base ≤ z k by linarith)
  have hs₂ : speed ≤ step (z k) := by
    rw [step,target_eq]
    linarith only [div_pos (mul_pos coefficients.2 coefficients.1) h0]
  have hv₀ := mul_nonneg hs₀.le hv
  have hv₁ := mul_le_mul hs₂ hl (mul_nonneg floorWeight_pos.le hw.1) hs₀.le
  have hv₂ := mul_le_mul hs₁ hu hv (by norm_num)
  have hv₃ : horizon * (step (z k) * surplus J (z k)) ≤ speed * δ := by
    have h : 81 / 80 * (step (z k) * surplus J (z k)) ≤ δ := by
      unfold cap
      linarith only [hv₂,hw.2]
    unfold horizon
    linarith only [mul_le_mul_of_nonneg_left h coefficients.2.le]
  have hr := (hs k).2.2.1
  have hd : horizon * threshold = speed * δ := by unfold horizon threshold; ring
  have he : elapsed N z k * (speed * rate J (z k)) = speed * δ := by
    rw [mul_left_comm]
    exact congrArg (speed * ·) (div_mul_cancel₀ _ hr.ne')
  have hn : 0 < threshold := by norm_num [threshold,cap]
  have hrp := mul_pos coefficients.2 hr
  have hx := reciprocal_control horizon_pos hn (mul_pos coefficients.2 delta_pos)
    hrp (incurred N z hs k) hd he hv₀ hv₃
  have hgap : gap = elapsed N z k - speed * δ /
      max threshold (speed * rate J (z k) + step (z k) * surplus J (z k)) := by
    unfold gap signedCharge fraction cost loss
    rw [ite_eq_right (show ¬ z k < 331 by linarith), demand_eq J hJ ht ha]
    rw [mul_sub,mul_one,← mul_div_assoc,hd]
    unfold horizon
    ring
  rw [hgap]
  refine ⟨hx.1,?_,?_⟩
  · apply le_of_mul_le_mul_left _ coefficients.2
    change speed * (floorWeight * ((min (elapsed N z k) horizon)^2 * rise J (z k))) ≤ _
    linarith only [hx.2.1, mul_le_mul_of_nonneg_left hv₁
      (sq_nonneg (min (elapsed N z k) horizon))]
  · change speed * δ * (_ - max (elapsed N z k - horizon) 0) ≤
      209 / 10000 * ((min (elapsed N z k) horizon)^2 * rise J (z k))
    linarith only [hx.2.2, mul_le_mul_of_nonneg_left hv₂
      (sq_nonneg (min (elapsed N z k) horizon))]

/-- The two nonnegative costs. Only the rise on late crossings is counted. -/
def penalty (k : ℕ) :=
  clipping N z k + if 700 ≤ z k then weightedRise N z k else 0

def lowerFactor := min (1 / 2) (floorWeight / (4 * δ))
def upperFactor := 1 + 209 / 10000 / (speed * δ)

theorem lowerFactor_pos : 0 < lowerFactor :=
  lt_min (by norm_num) (div_pos floorWeight_pos (mul_pos (by norm_num) delta_pos))

theorem upperFactor_ge : 1 ≤ upperFactor :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (mul_pos coefficients.2 delta_pos).le)

theorem rise_nonneg (hs : samples N z) {k : ℕ} (ht : 700 ≤ z k) :
    0 ≤ weightedRise N z k :=
  mul_nonneg (sq_nonneg _) (rise_range _ (by linarith) (hs k).2.1.2).1

theorem penalty_nonneg (hs : samples N z) (k : ℕ) : 0 ≤ penalty N z k := by
  apply add_nonneg (le_max_right _ _)
  split
  · exact rise_nonneg N z hs ‹_›
  · exact le_rfl

theorem cumulative_lower (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    drift N z n + lowerFactor * ∑ k ∈ range n, penalty N z k ≤
      (∑ k ∈ range n, signedCharge N z k) + horizon * earlyBound := by
  have aux (k : ℕ) : loss N z k + lowerFactor * penalty N z k ≤
      signedCharge N z k + horizon * payment N 1 331 k := by
    have hclip : 0 ≤ clipping N z k := le_max_right _ _
    have hc := mul_le_mul_of_nonneg_right
      (show lowerFactor ≤ 1 / 2 from min_le_left _ _) hclip
    have hp := mul_nonneg horizon_pos.le (payment_nn N (NeZero.pos N) hb k)
    unfold penalty
    split
    · rename_i ht
      obtain ⟨hf,hl,_⟩ := charge_bounds N z hN hs ht
      have hd := mul_le_mul_of_nonneg_right
        (show lowerFactor ≤ floorWeight / (4 * δ) from min_le_right _ _)
        (rise_nonneg N z hs ht)
      rw [div_mul_eq_mul_div] at hd
      have hw := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) delta_pos)).mp hd
      have hr : 2 * (lowerFactor * weightedRise N z k) ≤ signedCharge N z k - loss N z k := by
        apply le_of_mul_le_mul_left _ delta_pos
        linarith only [hw,hl]
      linarith only [hf,hp,hr,hc]
    · have h₁ : loss N z k ≤ signedCharge N z k + horizon * payment N 1 331 k := by
        obtain ⟨v,_,_,hv⟩ := paid_trial N z hN hb hs k
        have hr := (hs k).2.2.1
        rw [complete_square hr] at hv
        unfold loss elapsed
        have hx := div_nonneg (sq_nonneg (v * rate (dyadicConfBase N k) (z k) - δ))
          (mul_pos delta_pos hr).le
        linarith only [hv,hx]
      have h₂ : elapsed N z k - horizon ≤ signedCharge N z k - loss N z k := by
        have hf := mul_nonneg horizon_pos.le
          (cost_range (dyadicConfBase N k) (z k)).1
        unfold signedCharge fraction loss
        unfold horizon at *
        linarith only [hf]
      have h₃ : clipping N z k ≤ signedCharge N z k + horizon * payment N 1 331 k -
          loss N z k := max_le (by linarith only [h₂,hp]) (by linarith only [h₁])
      linarith only [hc,hclip,h₃]
  have hx := sum_le_sum (s := range n) fun k _ ↦ aux k
  rw [sum_add_distrib, sum_add_distrib,← mul_sum,← mul_sum] at hx
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n) horizon_pos.le))

def cutoff (k : ℕ) :=
  min (lowerClock (first (dyadicConfBase N k))) (lowerClock 700 + horizon)

omit [NeZero N] in
theorem cutoff_mono (hN : 0 < N) (hb : A base N ≤ 1 / 80) (k : ℕ) :
    cutoff N k ≤ cutoff N (k + 1) := by
  rw [cutoff,cutoff,successor]
  have hp := dyadicConfBase_pos hN k
  exact min_le_min_right _ (time_mono (first_pos hp) (growth hp (dyadic_start hb k))).le

theorem cumulative_upper (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    (∑ k ∈ range n, signedCharge N z k) ≤ drift N z n +
      upperFactor * (∑ k ∈ range n, penalty N z k) + (lowerClock 700 + horizon - cutoff N 0) := by
  have aux (k : ℕ) : signedCharge N z k ≤ loss N z k + upperFactor * penalty N z k +
      (cutoff N (k + 1) - cutoff N k) := by
    have hc : 0 ≤ clipping N z k := le_max_right _ _
    have hc' := mul_le_mul_of_nonneg_right upperFactor_ge hc
    unfold penalty
    split
    · rename_i ht
      have hu := (charge_bounds N z hN hs ht).2.2
      have hd : signedCharge N z k - loss N z k - clipping N z k ≤
          209 / 10000 / (speed * δ) * weightedRise N z k := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos coefficients.2 delta_pos),mul_comm]
        exact hu
      rw [mul_add]
      unfold upperFactor at *
      linarith only [hd,hc',rise_nonneg N z hs ht,cutoff_mono N (NeZero.pos N) hb k]
    · rename_i ht
      have hp := dyadicConfBase_pos (NeZero.pos N) k
      have hlt := ((ascent hp (dyadic_start hb k)).1.trans_lt (hs k).1.1).trans (lt_of_not_ge ht)
      have hk : elapsed N z k - clipping N z k ≤ cutoff N (k + 1) - cutoff N k := by
        rw [le_sub_iff_add_le',cutoff,cutoff,successor]
        apply le_min
        · have hv := credit_nonneg hp (dyadic_start hb k)
          unfold credit at hv
          have he := (hs k).2.2.2
          unfold elapsed
          linarith only [he,hv,hc,min_le_left (lowerClock (first (dyadicConfBase N k)))
            (lowerClock 700 + horizon)]
        · have hv := time_mono (first_pos hp) hlt
          have he : elapsed N z k - horizon ≤ clipping N z k := le_max_left _ _
          linarith only [hv,he,min_le_left (lowerClock (first (dyadicConfBase N k)))
            (lowerClock 700 + horizon)]
      have hf := mul_le_mul_of_nonneg_left (cost_range (dyadicConfBase N k) (z k)).2
        horizon_pos.le
      unfold signedCharge fraction loss
      unfold horizon at hf ⊢
      linarith only [hf,hk,hc']
  have ht := sum_le_sum (s := range n) fun k _ ↦ aux k
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_range_sub (cutoff N)] at ht
  exact ht.trans (add_le_add le_rfl (sub_le_sub (min_le_right _ _) le_rfl))

/-- A lower bound on the drift means the clock cannot run arbitrarily
far ahead of the two-loop prediction. -/
theorem criterion (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {D : ℝ} (hd : ∀ n, D ≤ drift N z n) :
    (∃ B : ℝ, ∀ n, (∑ k ∈ range n, signedCharge N z k) ≤ B) ↔
      (∃ B : ℝ, ∀ n, drift N z n ≤ B) ∧ Summable (penalty N z) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨⟨B + horizon * earlyBound,fun n ↦ (clock_bound N z hN hb hs n).trans
      (add_le_add (hB n) le_rfl)⟩,?_⟩
    refine summable_of_sum_range_le (c := (B + horizon * earlyBound - D) / lowerFactor)
      (penalty_nonneg N z hs) fun n ↦ ?_
    rw [le_div_iff₀ lowerFactor_pos, mul_comm]
    linarith only [cumulative_lower N z hN hb hs n,hB n,hd n]
  · rintro ⟨⟨B,hB⟩,hp⟩
    refine ⟨B + upperFactor * (∑' k, penalty N z k) + (lowerClock 700 + horizon -
      cutoff N 0),fun n ↦ (cumulative_upper N z hN hb hs n).trans ?_⟩
    exact add_le_add (add_le_add (hB n) (mul_le_mul_of_nonneg_left
      (hp.sum_le_tsum (range n) (fun i _ ↦ penalty_nonneg N z hs i))
      (zero_le_one.trans upperFactor_ge))) le_rfl

/-- Maximum positive curvature on the same terminal interval, floored at one. -/
def peak (t : ℝ) := max 1 (sSup (curvature L '' Icc (lastLow L t) t))

omit [NeZero L] in
theorem peak_pos (t : ℝ) : 0 < peak L t := zero_lt_one.trans_le (le_max_left _ _)

omit [NeZero L] in
theorem curvature_le {t x : ℝ} (hx : x ∈ Icc (lastLow L t) t) : curvature L x ≤ peak L t :=
  (le_csSup (isCompact_Icc.image (continuous_curv L)).bddAbove
    (mem_image_of_mem (curvature L) hx)).trans (le_max_right _ _)

/-- Integrate the derivative of the square of the slope against the
defect rise. This avoids a lower cutoff on elapsed time. -/
theorem square_slope {t : ℝ} (ht : 0 < t) (h : q < slope L t) :
    (slope L t)^2 - q^2 ≤ 2 * peak L t * rise L t := by
  obtain ⟨⟨hl,hu⟩,ha,hs,he⟩ := terminal L ht
  have hab : lastLow L t < t := hu.lt_of_ne fun e ↦ h.not_ge (e ▸ ha)
  let f (x : ℝ) := slope L x * slope L x - (2 * peak L t) * A x (2 * L)
  let g (x : ℝ) := (curvature L x * slope L x + slope L x * curvature L x) -
    (2 * peak L t) * slope L x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have h' := derivative L x
    rw [signed_variance] at h'
    have hy : HasDerivAt (fun u ↦ A u (2 * L)) (slope L x) x :=
      Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq hx
        (Nat.mul_pos (by decide) (NeZero.pos L))
    exact (h'.mul h').sub (hy.const_mul _)
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx ↦ (hd x (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (hl.trans hx.1))
  have hnn := (by norm_num : 0 ≤ q).trans (hs x ⟨hx.1,hx.2.le⟩).le
  have hx' : g x ≤ 0 := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_right (curvature_le L ⟨hx.1.le,hx.2.le⟩) hnn]
  rw [hg,div_le_iff₀ (sub_pos.mpr hab)] at hx'
  unfold f at hx'
  rw [he h] at hx'
  unfold rise
  linarith only [hx']

def obstruction := min (horizon / 10) ((speed / 500)^2 / 2)

theorem obstruction_pos : 0 < obstruction := by
  have := coefficients.2
  exact lt_min (div_pos horizon_pos (by norm_num)) (by positivity)

private theorem fast_rise (hs : samples N z) {k : ℕ} (ht : 700 ≤ z k)
    (h : elapsed N z k ≤ 11 / 10 * horizon) :
    (speed / 500)^2 ≤ 2 * peak (dyadicConfBase N k) (z k) * weightedRise N z k := by
  let J := dyadicConfBase N k
  let τ := elapsed N z k
  let m := min τ horizon
  have hτ : 0 < τ := incurred N z hs k
  have hm : 0 < m := lt_min hτ horizon_pos
  have hm₁ : 10 / 11 * τ ≤ m := le_min (by linarith only [hτ]) (by
    change τ ≤ _ at h
    linarith only [h])
  have hm₂ : m ≤ horizon := min_le_right _ _
  have ht' : 0 < z k := by linarith
  have hs₀ := (step_range (show base ≤ z k by linarith)).1
  have hs₁ := late_step (show 331 ≤ z k by linarith)
  have hδ : τ * (step (z k) * slope J (z k)) = speed * δ := by
    rw [show step (z k) * slope J (z k) = speed * rate J (z k) from tangent_eq J (z k),
      mul_left_comm]
    exact congrArg (speed * ·) (div_mul_cancel₀ _ (hs k).2.2.1.ne')
  have hp := coefficients.2
  have hsp : 0 < slope J (z k) := pos_of_mul_pos_right
    (pos_of_mul_pos_right (hδ.trans_gt (mul_pos hp delta_pos)) hτ.le) hs₀.le
  have h₁ : 23 / 500 * speed ≤ m * slope J (z k) := by
    have h₂ := mul_le_mul_of_nonneg_right hs₁ (mul_pos hτ hsp).le
    have h₃ := mul_le_mul_of_nonneg_right hm₁ hsp.le
    unfold cap at hδ
    linarith only [hδ,h₂,h₃,hp]
  have h₂ : speed / 500 ≤ m * (slope J (z k) - q) := by
    unfold horizon at hm₂
    linarith only [h₁,hm₂,hp]
  have hq := sub_pos.mp (pos_of_mul_pos_right ((by positivity : 0 < speed / 500).trans_le h₂)
    hm.le)
  have h₃ := square_slope J ht' hq
  have h₄ : (slope J (z k) - q)^2 ≤ 2 * peak J (z k) * rise J (z k) := by
    linarith only [h₃,hq]
  refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
  change _ ≤ 2 * peak J (z k) * (m^2 * rise J (z k))
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg m)]

theorem penalty_floor (hs : samples N z) {k : ℕ} (ht : 700 ≤ z k) :
    obstruction / peak (dyadicConfBase N k) (z k) ≤ penalty N z k := by
  apply (div_le_iff₀ (peak_pos _ _)).mpr
  rw [penalty,ite_eq_left ht]
  rcases le_total (elapsed N z k) (11 / 10 * horizon) with h|h
  · refine (min_le_right _ _).trans ?_
    have hc : 0 ≤ clipping N z k := le_max_right _ _
    linarith only [fast_rise N z hs ht h,mul_nonneg hc (peak_pos (dyadicConfBase N k) (z k)).le]
  · refine (min_le_left _ _).trans ?_
    have hc : elapsed N z k - horizon ≤ clipping N z k := le_max_left _ _
    have hh : horizon / 10 ≤ clipping N z k + weightedRise N z k := by
      linarith only [hc,h,rise_nonneg N z hs ht]
    exact hh.trans (le_mul_of_one_le_right
      ((div_pos horizon_pos (by norm_num)).le.trans hh) (le_max_left _ _))

theorem late_of_charges (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B : ℝ} (hB : ∀ n, (∑ k ∈ range n, signedCharge N z k) ≤ B) :
    ∀ᶠ k : ℕ in atTop, 700 ≤ z k := by
  have hp : Tendsto (fun n : ℕ ↦ speed * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop coefficients.2
  filter_upwards [hp.eventually (eventually_ge_atTop
    (lowerClock 700 + B + horizon * earlyBound - lowerClock (first N)))] with k hk
  by_contra! h
  have h₀ := dyadicConfBase_pos (NeZero.pos N) k
  have hf := ((ascent h₀ (dyadic_start hb k)).1.trans_lt (hs k).1.1).trans h
  have hc := clock_bound N z hN hb hs k
  rw [time_identity hs] at hc
  change lowerClock 700 + B + horizon * earlyBound - lowerClock (first N) ≤ speed * k at hk
  linarith only [hc,hk,hB k,time_mono (first_pos h₀) hf]

open Aperanton.TheSpeedForcedByTheCappedAreaOfTheWilsonCrossings4D (compare_sides last_floor)
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
  (dyadicLastColdSchedule)
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
  (twoLoopRGInvariant exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps)
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)

local notation "Y" => dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => faithfulOneLoopSlope su2F
local notation "c₂" => ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2)

private theorem compare_clocks {M : ℕ} {n : ℕ} (hy : 0 < Y M n) :
    lowerClock (Y M n) ≤ c₁ * twoLoopRGInvariant su2F (Y M) n + speed * n -
      logWeight * Real.log c₁ := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hl := Real.log_le_log hy (le_add_of_nonneg_right coefficients.1.le)
  have hw := mul_le_mul_of_nonneg_left hl coefficients.1.le
  unfold lowerClock twoLoopRGInvariant
  dsimp only
  rw [Real.log_div hy.ne' hc.ne']
  unfold speed logWeight at *
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hc.ne']
  linarith only [hw]

/-- The forward last-cold law bounds the first-crossing clock from above
even when the two schedules use different dyadic bases. -/
theorem drift_floor (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {M : ℕ} (hM : 0 < M) {err : ℕ → ℝ} (hsum : Summable err)
    (hstep : ∀ᶠ n : ℕ in atTop,
      |Y M (n + 1) - Y M n - c₁ * Real.log 2 - c₂ / Y M n| ≤ err n) :
    ∃ D : ℝ, ∀ n, D ≤ drift N z n := by
  obtain ⟨⟨_,hi⟩,_,_⟩ := exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps
    su2F one_pos hM (Y M) err (last_floor hM) hstep hsum
  obtain ⟨B,hB⟩ := hi.bddAbove_range
  refine ⟨lowerClock (first N) + logWeight * Real.log c₁ - c₁ * B -
    speed * (32 * (N : ℝ)), fun n ↦ ?_⟩
  have hh := compare_sides N (NeZero.pos N) hb hM n
  have hp := first_pos (dyadicConfBase_pos (NeZero.pos N) n)
  have hm : lowerClock (first (dyadicConfBase N n)) ≤ lowerClock (Y M (n + 32 * N)) := by
    rcases hh.eq_or_lt with h|h
    · exact (congrArg lowerClock h).le
    · exact (time_mono hp h).le
  have ht := hm.trans (compare_clocks (hp.trans_le hh))
  have hu := mul_le_mul_of_nonneg_left (hB (mem_range_self (n + 32 * N)))
    (faithfulOneLoopSlope_pos su2F).le
  push_cast at ht
  rw [time_identity hs]
  linarith only [hu,ht]

/-- With a uniform signed charge bound, either the crossing clock pulls
arbitrarily far ahead of its two-loop law, or reciprocal peaks are summable. -/
theorem clock_or_peaks (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B : ℝ} (hB : ∀ n, (∑ k ∈ range n, signedCharge N z k) ≤ B) :
    Tendsto (drift N z) atTop atBot ∨
      Summable (fun k ↦ (peak (dyadicConfBase N k) (z k))⁻¹) := by
  by_cases hp : Summable (penalty N z)
  · right
    refine Summable.of_norm_bounded_eventually_nat (hp.div_const obstruction) ?_
    filter_upwards [late_of_charges N z hN hb hs hB] with k hk
    have ht := peak_pos (dyadicConfBase N k) (z k)
    rw [Real.norm_of_nonneg (inv_pos.mpr ht).le,le_div_iff₀ obstruction_pos,mul_comm,
      ← div_eq_mul_inv]
    exact penalty_floor N z hs hk
  left
  have hh := (not_summable_iff_tendsto_nat_atTop_of_nonneg (penalty_nonneg N z hs)).mp hp
  have ht := hh.const_mul_atTop lowerFactor_pos
  refine tendsto_atBot.2 fun b ↦ ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (B + horizon * earlyBound - b))] with n hn
  change B + horizon * earlyBound - b ≤ lowerFactor * ∑ k ∈ range n, penalty N z k at hn
  linarith only [cumulative_lower N z hN hb hs n,hB n,hn]

/-- The terminal interval must contain arbitrarily late points where
the *positive* curvature exceeds any prescribed linear bound in the scale. -/
theorem curvature_spikes (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (hp : Summable (fun k ↦ (peak (dyadicConfBase N k) (z k))⁻¹)) (C : ℝ) (j : ℕ) :
    ∃ k ≥ j, ∃ x ∈ Icc (lastLow (dyadicConfBase N k) (z k)) (z k),
      C * k < curvature (dyadicConfBase N k) x := by
  by_contra! h
  apply Real.not_summable_natCast_inv
  refine Summable.of_norm_bounded_eventually_nat (hp.mul_left (max 1 C)) ?_
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop 1] with k hk hk'
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  have hz := (first_pos (dyadicConfBase_pos (NeZero.pos N) k)).trans_le
    (ascent (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)).1
  have hz' := hz.trans (hs k).1.1
  have hu := (terminal (dyadicConfBase N k) hz').1.2
  have he : peak (dyadicConfBase N k) (z k) ≤ max 1 C * k := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hk₁
    · refine csSup_le ((Set.nonempty_Icc.mpr hu).image _) ?_
      rintro _ ⟨x,hx,rfl⟩
      exact (h k hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hk₀ := zero_lt_one.trans_le hk₁
  rw [Real.norm_of_nonneg (inv_pos.mpr hk₀).le,← div_eq_mul_inv,
    ← one_div,div_le_div_iff₀ hk₀ (peak_pos _ _),one_mul]
  exact he

/-- At summable two-loop accuracy the requested uniform charge bound
requires summability of the reciprocals of the positive curvature peaks. -/
theorem necessary_curvature (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {M : ℕ} (hM : 0 < M) {err : ℕ → ℝ} (hsum : Summable err)
    (hstep : ∀ᶠ n : ℕ in atTop,
      |Y M (n + 1) - Y M n - c₁ * Real.log 2 - c₂ / Y M n| ≤ err n)
    {B : ℝ} (hB : ∀ n, (∑ k ∈ range n, signedCharge N z k) ≤ B) :
    Summable (fun k ↦ (peak (dyadicConfBase N k) (z k))⁻¹) := by
  obtain ⟨D,hD⟩ := drift_floor N z hb hs hM hsum hstep
  rcases clock_or_peaks N z hN hb hs hB with ht|hp
  · obtain ⟨n,hn⟩ := (ht.eventually (eventually_lt_atBot D)).exists
    exact False.elim (hn.not_ge (hD n))
  · exact hp

end

end Aperanton.TheActualDampingSurplusInTheSignedWilsonCrossingCharges4D
