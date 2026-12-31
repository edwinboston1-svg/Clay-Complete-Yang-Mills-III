/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D
import Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
import Aperanton.TheSignOfBothNonlinearWilsonHeatExcessesAboveACubicSideScale4D

/-!
# Signed covariance at vanishing Wilson defect and slope

If even one coupling above the base has no cold box, every sufficiently
late doubled box has to pass through any prescribed small positive slope
band with a signed covariance exceeding C / (A log² A), at arbitrarily
small positive defect A. The signed nonlinear heat response is small at
the very same point. The coupling can be taken past any earlier crossing.

On a passage from p to q, use the derivative of S² - 2 C / (-log A).
At an earlier cold crossing both the defect and the slope of the later
box tend to zero. This gives a test confined to the part of the rise
where both readouts are near zero, before the large slopes are attained.
-/

namespace Aperanton.WilsonSmallSlope

open Filter Set
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first first_eq dyadic_start successor closed_interval)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos)
open Aperanton.Klitys (hasDerivAt_swapDefect4D)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative signed_variance cold_slope decay decay_total)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D (slope_cont)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (signed_equation forcing damping_min)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (nonlinear signed_uniform)
open Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D (radius_fits)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (traceError)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_dyadic_le)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

variable (L : ℕ) [NeZero L]
local notation "S" => slope L
local notation "Y" => fun t : ℝ ↦ A t (2 * L)

def factor (a : ℝ) := a * Real.log a ^ 2

theorem factor_pos {a : ℝ} (ha : 0 < a) (hu : a < 1) : 0 < factor a :=
  mul_pos ha (sq_pos_of_ne_zero (Real.log_neg ha hu).ne)

private theorem deriv_a {t : ℝ} (ht : 0 < t) : HasDerivAt Y (S t) t :=
  hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht (NeZero.pos _)

private theorem positive {t : ℝ} (ht : 0 < t) (hs : 0 < S t) : 0 < A t (2 * L) := by
  have h := (WiderColdInterval.wilson_slope_and_sqrt su2GaugeCarrier
    (show 0 < 2 * L from NeZero.pos _)).1 t ht.le
  have ha : 0 ≤ A t (2 * L) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  refine ha.lt_of_ne fun he ↦ ?_
  rw [← he, Real.sqrt_zero, mul_zero] at h
  exact hs.not_ge ((le_abs_self _).trans h)

private def energy (C t : ℝ) := S t ^ 2 - 2 * C / (-Real.log (A t (2 * L)))

private def changeRate (C t : ℝ) :=
  2 * S t * (weightedShift L t - C / factor (A t (2 * L)))

private theorem rate (C : ℝ) {t : ℝ} (ht : 0 < t) (ha : 0 < A t (2 * L))
    (hu : A t (2 * L) < 1) : HasDerivAt (energy L C) (changeRate L C t) t := by
  have hn := Real.log_neg ha hu
  have h := ((deriv_a L ht).log ha.ne').neg
  refine (((derivative L t).pow 2).sub ((hasDerivAt_const t (2 * C)).div h
    (neg_ne_zero.mpr hn.ne))).congr_deriv ?_
  unfold changeRate factor
  simp only [Pi.neg_apply]
  field_simp [hn.ne]
  ring

/-- Find one entire upward passage. The slope need not be monotone. -/
private theorem passage {u b p q δ : ℝ} (hu : 0 < u) (hb : u < b)
    (hp : 0 < p) (hpq : p < q) (hs : S u < p) (ha : A u (2 * L) < δ / 2)
    (he : δ < A b (2 * L)) (hd : (b - u) * q < δ / 2) :
    ∃ l r : ℝ, u ≤ l ∧ l < r ∧ r < b ∧ S l = p ∧ S r = q ∧
      ∀ t ∈ Icc l r, S t ∈ Icc p q ∧ A t (2 * L) ∈ Ioo (0 : ℝ) δ := by
  have hA := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * L)
  have hS := slope_cont L
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope Y S hb hA.continuousOn
    (fun _ ht ↦ deriv_a L (hu.trans ht.1))
  have hq : q ≤ S v := by
    rw [hv', le_div_iff₀ (sub_pos.mpr hb)]
    linarith only [ha,he,hd]
  have hit : ∃ r ∈ Icc u v, S r = q :=
    intermediate_value_Icc hv.1.le hS.continuousOn ⟨hs.le.trans hpq.le,hq⟩
  have hr : (Icc u v ∩ {z | S z = q}).Nonempty := by
    obtain ⟨r,h₁,h₂⟩ := hit
    exact ⟨r,h₁,h₂⟩
  obtain ⟨r,⟨hr₁,hr₂⟩,hr₃⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hS continuous_const)).exists_isLeast hr
  change S r = q at hr₂
  have hit' : ∃ l ∈ Icc u r, S l = p :=
    intermediate_value_Icc hr₁.1 hS.continuousOn ⟨hs.le,hpq.le.trans hr₂.ge⟩
  have hl : (Icc u r ∩ {z | S z = p}).Nonempty := by
    obtain ⟨l,h₁,h₂⟩ := hit'
    exact ⟨l,h₁,h₂⟩
  obtain ⟨l,⟨hl₁,hl₂⟩,hl₃⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hS continuous_const)).exists_isGreatest hl
  change S l = p at hl₂
  have hlr : l < r := hl₁.2.lt_of_ne (by
    rintro rfl
    exact hpq.ne (hl₂.symm.trans hr₂))
  have hmax (t : ℝ) (ht : t ∈ Icc u r) : S t ≤ q := by
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc ht.1 hS.continuousOn
      (show q ∈ Icc (S u) (S t) from ⟨hs.le.trans hpq.le,h.le⟩)
    have hrt : r ≤ t := (hr₃ ⟨⟨hw.1,hw.2.trans (ht.2.trans hr₁.2)⟩,hw'⟩).trans hw.2
    exact h.ne (hr₂.symm.trans (congrArg (slope L) (hrt.antisymm ht.2)))
  refine ⟨l,r,hl₁.1,hlr,hr₁.2.trans_lt hv.2,hl₂,hr₂,?_⟩
  intro t ht
  have hut := hl₁.1.trans ht.1
  have hmin : p ≤ S t := by
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc ht.2 hS.continuousOn
      (show p ∈ Icc (S t) (S r) from ⟨h.le,hpq.le.trans hr₂.ge⟩)
    have htl := hw.1.trans (hl₃ ⟨⟨hut.trans hw.1,hw.2⟩,hw'⟩)
    exact h.ne ((congrArg (slope L) (htl.antisymm ht.1)).trans hl₂)
  refine ⟨⟨hmin,hmax t ⟨hut,ht.2⟩⟩, positive L (hu.trans_le hut) (hp.trans_le hmin), ?_⟩
  have hut' := hut.lt_of_ne (by rintro rfl; exact hs.not_ge hmin)
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope Y S hut' hA.continuousOn
    (fun _ h ↦ deriv_a L (hu.trans h.1))
  have hwq := hmax w ⟨hw.1.le,hw.2.le.trans ht.2⟩
  rw [hw', div_le_iff₀ (sub_pos.mpr hut')] at hwq
  have htb := ht.2.trans (hr₁.2.trans hv.2.le)
  linarith only [ha,hd,hwq,mul_le_mul_of_nonneg_left htb (hp.trans hpq).le]

/-- In a short enough interval even the part with p ≤ S ≤ q has to
violate the reciprocal logarithmic bound. -/
theorem spike_in_band {u b p q δ C : ℝ} (hu : 0 < u) (hb : u < b)
    (hp : 0 < p) (hpq : p < q) (hs : S u < p) (ha : A u (2 * L) < δ / 2)
    (he : δ < A b (2 * L)) (hd : (b - u) * q < δ / 2)
    (hδ : δ < 1) (hc : 0 < C) (ht : δ ≤ Real.exp (-(2 * C / (q ^ 2 - p ^ 2)))) :
    ∃ t ∈ Ioo u b, S t ∈ Icc p q ∧ A t (2 * L) ∈ Ioo (0 : ℝ) δ ∧
      C < factor (A t (2 * L)) * weightedShift L t := by
  obtain ⟨l,r,hl,hlr,hr,hlp,hrq,hband⟩ := passage L hu hb hp hpq hs ha he hd
  have hh (t : ℝ) (h : t ∈ Icc l r) := rate L C (hu.trans_le (hl.trans h.1))
    (hband t h).2.1 ((hband t h).2.2.trans hδ)
  have hr' := (hband r ⟨hlr.le,le_rfl⟩).2
  have hl' := (hband l ⟨le_rfl,hlr.le⟩).2
  have hlog : 2 * C / (q ^ 2 - p ^ 2) < -Real.log (A r (2 * L)) :=
    by linarith only [(Real.log_lt_iff_lt_exp hr'.1).mpr (hr'.2.trans_le ht)]
  have hg : energy L C l < energy L C r := by
    have h0 := neg_pos.mpr (Real.log_neg hl'.1 (hl'.2.trans hδ))
    have h1 := neg_pos.mpr (Real.log_neg hr'.1 (hr'.2.trans hδ))
    have h2 : 0 < q ^ 2 - p ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp.le (by decide))
    have h3 : 2 * C / (-Real.log (A r (2 * L))) < q ^ 2 - p ^ 2 := by
      rw [div_lt_iff₀ h1, mul_comm (q ^ 2 - p ^ 2)]
      exact (div_lt_iff₀ h2).mp hlog
    rw [energy,energy,hlp,hrq]
    linarith only [h3,div_pos (mul_pos two_pos hc) h0]
  obtain ⟨t,h,h'⟩ := exists_hasDerivAt_eq_slope (energy L C) (changeRate L C) hlr
    (fun t h ↦ (hh t h).continuousAt.continuousWithinAt)
    (fun t h ↦ hh t (Ioo_subset_Icc_self h))
  obtain ⟨hs',ha'⟩ := hband t (Ioo_subset_Icc_self h)
  refine ⟨t,⟨hl.trans_lt h.1,h.2.trans hr⟩,hs',ha',?_⟩
  have hd' : 0 < changeRate L C t := h'.symm ▸ div_pos (sub_pos.mpr hg) (sub_pos.mpr hlr)
  rw [mul_comm, ← div_lt_iff₀ (factor_pos ha'.1 (ha'.2.trans hδ))]
  exact sub_pos.mp (pos_of_mul_pos_right hd' (mul_pos two_pos (hp.trans_le hs'.1)).le)

variable (N : ℕ) [NeZero N]
local notation "M" => dyadicConfBase N
local notation "x" => start N

/-- At a fixed earlier crossing the two initial data of a late box
both tend to zero. The coupling is the same in both estimates. -/
theorem later_box (hs : A base N ≤ 1 / 80) (i : ℕ) {p δ : ℝ} (hp : 0 < p) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, slope (M k) (x i) < p ∧ A (x i) (2 * M k) < δ := by
  have hi := dyadicConfBase_pos (NeZero.pos N) i
  have hi' : A (x i) (M i) ≤ 1 / 80 := (first_eq hi (dyadic_start hs i)).le
  have ht : Summable decay := summable_of_sum_range_le
    (fun k ↦ by unfold decay; positivity) decay_total
  have h1 := ht.tendsto_atTop_zero.const_mul (512 * (M i : ℝ) ^ 4)
  rw [mul_zero] at h1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have ht' : Tendsto (fun k : ℕ ↦ k - i) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (n + i)] with k hk using by omega
  have ht'' : Tendsto (fun k : ℕ ↦ 2 ^ (k - i + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) ht'
  filter_upwards [eventually_ge_atTop i,ht'.eventually (h1.eventually_lt_const hp),
    ht''.eventually (h2.eventually_lt_const hd)] with k hk hk' hk''
  have hside : dyadicConfBase (M i) (k - i) = M k := by
    unfold dyadicConfBase
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  have hb := cold_slope _ hi (k - i) (start_pos N i).le hi'
  rw [hside] at hb
  have ha := forty_mul_swapDefect4D_dyadic_le su2GaugeCarrier _ hi' (k - i + 1)
  rw [pow_succ 2 (k - i), mul_comm _ 2, mul_assoc 2,
    show 2 ^ (k - i) * M i = M k from hside] at ha
  rw [pow_succ 2 (k - i), mul_comm _ 2] at hk''
  exact ⟨((le_abs_self _).trans hb).trans_lt hk',by linarith only [ha,hk'',hd]⟩

omit [NeZero N] in
private theorem heat_error {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, 207 * traceError (4 * N) k < a := by
  let c := (↑(4 * N) : ℝ) ^ 4 * (1 + (↑(4 * N) : ℝ) ^ 4)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-27)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul (207 * c)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const ha] with k hk
  change 207 * (c * Real.exp (k * (-27 : ℝ))) < a
  rwa [Real.exp_nat_mul, ← mul_assoc]

/-- On failure of coldness at β, even boxes with all three readouts less
than ε violate a C / (A log² A) bound on both signed sources. The slope
lies in the narrower band [ε/4, ε/2]. This holds for every late scale. -/
theorem unbounded_at_zero_slope (hs : A base N ≤ 1 / 80) {β : ℝ} (hb : base ≤ β)
    (hf : ¬ ColdCoupling A β) (j : ℕ) {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∃ t ∈ Ioo (x j) (x (k + 1)),
      t < β ∧ A t (2 * M k) ∈ Ioo (0 : ℝ) ε ∧
      slope (M k) t ∈ Icc (ε / 4) (ε / 2) ∧
      nonlinear (2 * M k) k t ∈ Ioo (0 : ℝ) ε ∧
      C < factor (A t (2 * M k)) * weightedShift (M k) t ∧
      C < factor (A t (2 * M k)) * forcing (M k) t := by
  have hm := strictMono_nat_of_lt_succ (start_growth N hs)
  have htop (k : ℕ) : x k < β := by
    by_contra! hh
    exact hf ⟨M k,dyadicConfBase_pos (NeZero.pos N) k,
      closed_interval (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k) ⟨hb,hh⟩⟩
  have hbd : BddAbove (Set.range (start N)) := by
    refine ⟨β,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (htop k).le
  let p := ε / 4
  let q := ε / 2
  let δ := min (min ε (1 / 160)) (Real.exp (-(2 * C / (q ^ 2 - p ^ 2))))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hu : δ ≤ 1 / 160 := (min_le_left _ _).trans (min_le_right _ _)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hlim := tendsto_atTop_ciSup hm.monotone hbd
  have hg := hlim.eventually_const_lt (sub_lt_self _ (div_pos (half_pos hd) hq))
  obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop j).and hg).exists
  filter_upwards [later_box N hs i hp (half_pos hd), eventually_ge_atTop i,
    heat_error N hp, radius_fits N (NeZero.pos N)] with k hk hk' herr hr
  have hx : A (x (k + 1)) (2 * M k) = 1 / 80 := by
    have h := first_eq (dyadicConfBase_pos (NeZero.pos N) (k + 1)) (dyadic_start hs (k + 1))
    unfold start
    rw [successor] at h ⊢
    exact h
  have hlen : (x (k + 1) - x i) * q < δ / 2 := by
    rw [← lt_div_iff₀ hq]
    have hx' := le_ciSup hbd (k + 1)
    linarith only [hx', hi']
  obtain ⟨t,ht,hS,hA,hQ⟩ :=
    spike_in_band (M k) (start_pos N i) (hm (Nat.lt_succ_of_le hk')) hp
      (by unfold p q; linarith) hk.1 hk.2 (by linarith only [hu,hx]) hlen
      (by linarith only [hu]) hc (min_le_right _ _)
  have ht' := (start_pos N i).trans ht.1
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  have hv : 2 * (2 * M k) ≤ 2 ^ k * (4 * N) := by unfold dyadicConfBase; exact le_of_eq (by ring)
  have ht0 : 1 / 10 ≤ t := by linarith only [start_floor N i,ht.1]
  have hh : |slope (M k) t - nonlinear (2 * M k) k t| < p :=
    (signed_uniform (show 2 ≤ 2 * M k by omega) (hr.trans (by omega)) hv ht0).trans_lt herr
  refine ⟨t,⟨(hm.monotone hi).trans_lt ht.1,ht.2⟩,ht.2.trans (htop _),
    ⟨hA.1,hA.2.trans_le he⟩,hS,?_,hQ,?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
    obtain ⟨h₃,h₄⟩ := hS
    unfold p at h₁ h₂ h₃
    unfold q at h₄
    constructor <;> linarith
  · have hpos := factor_pos hA.1 (by linarith only [hA.2,hu])
    apply hQ.trans_le
    rw [← signed_equation (M k) ht', signed_variance]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
      ((div_pos (by norm_num) ht').le.trans (damping_min (M k) ht')) (hp.le.trans hS.1))) hpos.le

end
end Aperanton.WilsonSmallSlope
