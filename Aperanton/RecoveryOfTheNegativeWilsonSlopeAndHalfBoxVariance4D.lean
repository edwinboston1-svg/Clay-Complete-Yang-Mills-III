/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D

/-!
# The negative slope on a Wilson rise

Start with the most negative slope in the preceding interval. If
its magnitude is W, recovery to -W/2 costs three quarters of W² in
squared slope. The centred curvature bound costs only a linear
function of W unless the half-box variance is large. This eliminates
the preceding negative-slope alternative, even if there are arbitrarily
many reversals before the rise.
-/

namespace Aperanton.WilsonRecovery

open Set Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative cold_slope decay decay_total)
open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D (slope_cont)
open Aperanton.WilsonSmallSlope (factor factor_pos)
open Aperanton.WilsonEndDisc (local_readings radius height spread down)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_floor start_growth start_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first_eq dyadic_start successor closed_interval)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "base" => ((187 : ℝ) / 1000)
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

variable (N : ℕ) [NeZero N]
local notation "S" => slope N
local notation "H" => boxHalf4D (2 * N)
local notation "Y" => fun t : ℝ ↦ A t (2 * N)
local notation "μ" => fun t : ℝ ↦ ymExpect4D G χ t H (Klitys.plaqSum χ)
local notation "V" => fun t : ℝ ↦ Klitys.actionVariance χ t H
local notation "m₀" => fun x : ℝ ↦ Klitys.meanActionFull χ x (2 * N)

/-- The heat test concerns the ordinary, positive variance on just the short circle. -/
def hot (b : ℝ) : Prop :=
  let a := A b (2 * N)
  let r := radius a
  ∃ x ∈ Ioo (b - r) (b + r), 134217728 < a ^ 2 * height a ^ 11 * V x

def cost (W : ℝ) := 2 * Real.exp 9 * 32768 * (32768 + W)

def limitSlope := 32768 + 16 * (2 * Real.exp 9 * 32768)

private theorem spread_bound {b r : ℝ} (hr : 0 < r) (hrb : r ≤ b) :
    spread N b r ≤ 2 * (μ (b + r) - μ (b - r)) + A b (2 * N) / r := by
  have hc := su2GaugeCarrier.continuous_wilsonPlaq
  have hm : μ (b - r) ≤ μ b := Klitys.ymExpect4D_plaqSum_mono hc (by linarith) _
  have hn : μ b ≤ μ (b + r) := Klitys.ymExpect4D_plaqSum_mono hc (by linarith) _
  have hl := Klitys.defectSlope_ge_window su2FundRep (hr.le.trans hrb) hr (2 * N)
  have hu := Klitys.defectSlope_le_window su2FundRep hr hrb (2 * N)
  have hL : 0 < 2 * N := NeZero.pos _
  change -(A b (2 * N) / r) - 2 * (Klitys.meanActionHalf χ (b + r) (2 * N) -
    Klitys.meanActionHalf χ b (2 * N)) ≤ Klitys.defectSlope χ b (2 * N) at hl
  change Klitys.defectSlope χ b (2 * N) ≤ A b (2 * N) / r +
    2 * (Klitys.meanActionHalf χ b (2 * N) - Klitys.meanActionHalf χ (b-r) (2 * N)) at hu
  simp only [Klitys.defectSlope, Klitys.meanActionHalf_of_pos χ _ hL] at hl hu
  unfold spread
  apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [hl,hu,hm,hn]

/-- The centred estimate with no sign or size restriction on the slope at b. -/
theorem point {b W : ℝ} (hb : 1 / 10 ≤ b) (hW : 0 ≤ W)
    (ha : 0 < A b (2 * N)) (hu : A b (2 * N) ≤ 1 / 2)
    (hprev : ∀ x ∈ Icc (b - radius (A b (2 * N))) b, -W ≤ S x) :
    factor (A b (2 * N)) * weightedShift N b ≤ cost W ∨ hot N b := by
  let a := A b (2 * N)
  let T := height a
  let r := radius a
  have hp : 0 < a := ha
  have ht : 1 ≤ T := by
    change 1 ≤ 1 - Real.log a
    linarith only [Real.log_nonpos hp.le (show a ≤ 1 by unfold a; linarith)]
  have ht' := zero_lt_one.trans_le ht
  have hr0 : r = a * T ^ 6 / 32768 := rfl
  have hr : 0 < r := by rw [hr0]; positivity
  have hrb : r ≤ b := by
    have h := Real.pow_div_factorial_le_exp _ ht'.le 6
    rw [show Real.exp T = Real.exp 1 / a by
      rw [show T = 1 - Real.log a from rfl,Real.exp_sub,Real.exp_log hp]] at h
    norm_num at h
    rw [hr0]
    linarith only [(le_div_iff₀ hp).mp h,Real.exp_one_lt_three,hb]
  rcases le_or_gt (spread N b r * r) T with hw | hw
  · left
    have hd : down N b r ≤ W := by
      apply max_le hW
      apply csSup_le
      · exact ⟨-S b,b,⟨sub_le_self _ hr.le,le_rfl⟩,rfl⟩
      rintro _ ⟨x,hx,rfl⟩
      linarith only [hprev x hx]
    have h := local_readings N hb ha (by linarith)
    change factor a * weightedShift N b ≤ 2 * Real.exp 9 * 32768 * (32768 + down N b r) *
      max 1 (spread N b r * r / T) ^ 4 at h
    rw [max_eq_left ((div_le_one ht').mpr hw),one_pow,mul_one] at h
    unfold cost
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity))
  right
  have hc := su2GaugeCarrier.continuous_wilsonPlaq
  have hv := hw.trans_le (mul_le_mul_of_nonneg_right (spread_bound N hr hrb) hr.le)
  rw [add_mul,div_mul_cancel₀ _ hr.ne'] at hv
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope μ V
    (show b - r < b + r by linarith)
    (fun t _ ↦ (Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H).continuousAt.continuousWithinAt)
    (fun t _ ↦ Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H)
  refine ⟨x,hx,?_⟩
  rw [eq_div_iff (by linarith : b + r - (b - r) ≠ 0)] at hx'
  have ht2 : T < 8 * r ^ 2 * V x := by
    linarith only [hv,ht,hu,congrArg (fun y : ℝ ↦ y * r) hx']
  rw [hr0] at ht2
  change 134217728 < a ^ 2 * T ^ 11 * V x
  apply lt_of_mul_lt_mul_left _ ht'.le
  linarith only [ht2]

private theorem nonzero {t : ℝ} (ht : 0 < t) (hs : S t < 0) : 0 < A t (2 * N) := by
  have h := (WiderColdInterval.wilson_slope_and_sqrt su2GaugeCarrier
    (show 0 < 2 * N from NeZero.pos _)).1 t ht.le
  have ha : 0 ≤ A t (2 * N) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  refine ha.lt_of_ne fun he ↦ ?_
  rw [← he,Real.sqrt_zero,mul_zero] at h
  exact hs.ne (abs_nonpos_iff.mp h)

private def energy (C t : ℝ) := S t ^ 2 - 2 * C / (-Real.log (A t (2 * N)))

private def rate (C t : ℝ) :=
  2 * S t * (weightedShift N t - C / factor (A t (2 * N)))

private theorem energy_deriv (C : ℝ) {t : ℝ} (ht : 0 < t) (ha : 0 < A t (2 * N))
    (hu : A t (2 * N) < 1) : HasDerivAt (energy N C) (rate N C t) t := by
  have hn := Real.log_neg ha hu
  have hd : HasDerivAt Y (S t) t :=
    Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht (NeZero.pos _)
  refine (((derivative N t).pow 2).sub ((hasDerivAt_const t (2 * C)).div
    (hd.log ha.ne').neg (neg_ne_zero.mpr hn.ne))).congr_deriv ?_
  unfold rate factor
  simp only [Pi.neg_apply]
  field_simp [hn.ne]
  ring

private theorem drop_cost {W : ℝ} (hW : limitSlope ≤ W) :
    4 * cost W < W ^ 2 - (-W / 2) ^ 2 := by
  let c := 2 * Real.exp 9 * 32768
  have hc : 0 < c := by unfold c; positivity
  change 32768 + 16 * c ≤ W at hW
  have hp : 0 < W := by linarith
  change 4 * (c * (32768 + W)) < _
  nlinarith only [mul_le_mul_of_nonneg_left hW hp.le,
    mul_le_mul_of_nonneg_left (show 32768 ≤ W by linarith) hc.le,sq_pos_of_pos hp]

/-- Read the energy of root 2719 in the reverse direction from a negative minimum. -/
private theorem recovery {l b W : ℝ} (hl : 0 < l) (hlb : l < b) (hW : limitSlope ≤ W)
    (hmin : S l = -W) (hb : 0 ≤ S b)
    (ha : ∀ t ∈ Icc l b, A t (2 * N) ≤ 1 / 2) :
    ∃ t ∈ Ioo l b, 0 < A t (2 * N) ∧
      cost W < factor (A t (2 * N)) * weightedShift N t := by
  have hp : 0 < W := lt_of_lt_of_le (by unfold limitSlope; positivity) hW
  have hc : 0 < cost W := by unfold cost; positivity
  have hS := slope_cont N
  have hex : (Icc l b ∩ {z | S z = -W / 2}).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hlb.le hS.continuousOn
      (show -W / 2 ∈ Icc (S l) (S b) from ⟨by linarith,by linarith⟩)
    exact ⟨x,hx,hx'⟩
  obtain ⟨r,⟨hr,he⟩,hfirst⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hS continuous_const)).exists_isLeast hex
  change S r = -W / 2 at he
  have hlr : l < r := hr.1.lt_of_ne (by rintro rfl; linarith)
  have hn (t : ℝ) (ht : t ∈ Icc l r) : S t < 0 := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc ht.1 hS.continuousOn
      (show -W / 2 ∈ Icc (S l) (S t) from ⟨by linarith,by linarith⟩)
    have hrt := (hfirst ⟨⟨hx.1,hx.2.trans (ht.2.trans hr.2)⟩,hx'⟩).trans hx.2
    have htr := ht.2.antisymm hrt
    rw [htr,he] at h
    linarith
  have hx (t : ℝ) (ht : t ∈ Icc l r) := nonzero N (hl.trans_le ht.1) (hn t ht)
  have hu (t : ℝ) (ht : t ∈ Icc l r) : A t (2 * N) < 1 :=
    (ha t ⟨ht.1,ht.2.trans hr.2⟩).trans_lt (by norm_num)
  have hE : energy N (cost W) r < energy N (cost W) l := by
    have h1 : 1 / 2 ≤ -Real.log (A l (2 * N)) := by
      linarith only [Real.log_le_sub_one_of_pos (hx l ⟨le_rfl,hlr.le⟩),ha l ⟨le_rfl,hlb.le⟩]
    have h2 : 2 * cost W / (-Real.log (A l (2 * N))) ≤ 4 * cost W := by
      rw [div_le_iff₀ (by linarith : 0 < -Real.log (A l (2 * N)))]
      linarith only [mul_le_mul_of_nonneg_left h1 hc.le]
    have h3 := neg_pos.mpr (Real.log_neg (hx r ⟨hlr.le,le_rfl⟩) (hu r ⟨hlr.le,le_rfl⟩))
    rw [energy,energy,hmin,he]
    linarith only [h2,drop_cost hW,div_pos (mul_pos two_pos hc) h3]
  have hd (t : ℝ) (ht : t ∈ Icc l r) :=
    energy_deriv N (cost W) (hl.trans_le ht.1) (hx t ht) (hu t ht)
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (energy N (cost W)) (rate N (cost W)) hlr
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
  have ht0 := Ioo_subset_Icc_self ht
  refine ⟨t,⟨ht.1,ht.2.trans_le hr.2⟩,hx t ht0,?_⟩
  have hneg : rate N (cost W) t < 0 := by
    rw [ht']
    exact div_neg_of_neg_of_pos (sub_neg.mpr hE) (sub_pos.mpr hlr)
  rw [mul_comm,← div_lt_iff₀ (factor_pos (hx t ht0) (hu t ht0))]
  by_contra! h
  exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos two_pos.le (hn t ht0).le) (sub_nonpos.mpr h))

/-- On any early part of the rise ending at a nonnegative slope, the
same numerical constant works unless the short circle has a variance
spike. No bound on earlier negative slopes inside the rise is needed. -/
theorem early {l u b : ℝ} (hu : 1 / 10 ≤ u) (hl : l ≤ u) (hb : u ≤ b)
    (hstart : ∀ t ∈ Icc l u, -1 ≤ S t)
    (ha : ∀ t ∈ Icc u b, A t (2 * N) ≤ 1 / 2)
    (hr : ∀ t ∈ Icc u b, 0 < A t (2 * N) → radius (A t (2 * N)) ≤ u - l)
    (hp : 0 < A b (2 * N)) (hs : 0 ≤ S b) :
    factor (A b (2 * N)) * weightedShift N b ≤ cost limitSlope ∨
      ∃ t ∈ Icc u b, 0 < A t (2 * N) ∧ hot N t := by
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hl.trans hb))
    (slope_cont N).continuousOn
  have hk : 1 < limitSlope := by
    unfold limitSlope
    linarith [Real.exp_pos 9]
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) (ht' : 0 < A t (2 * N))
      (W : ℝ) (hw : 0 ≤ W) (hwy : -W ≤ S y) :=
    point N (hu.trans ht.1) hw ht' (ha t ht) (fun x hx ↦
      hwy.trans (hmin (show x ∈ Icc l b from
        ⟨by linarith only [hr t ht ht',ht.1,hx.1],hx.2.trans ht.2⟩)))
  rcases le_or_gt (-limitSlope) (S y) with h | h
  · exact (hpoint b ⟨hb,le_rfl⟩ hp limitSlope (by linarith) h).imp_right
      (fun hhot ↦ ⟨b,⟨hb,le_rfl⟩,hp,hhot⟩)
  have hyu : u < y := by
    by_contra! hn
    linarith only [hk,h,hstart y ⟨hy.1,hn⟩]
  have hyb := hy.2.lt_of_ne (by rintro rfl; linarith)
  have hW : limitSlope ≤ -S y := by linarith
  obtain ⟨t,ht,ht',hq⟩ := recovery N (by linarith) hyb hW (by ring) hs
    (fun z hz ↦ ha z ⟨hyu.le.trans hz.1,hz.2⟩)
  have ht0 : t ∈ Icc u b := ⟨(hyu.trans ht.1).le,ht.2.le⟩
  exact Or.inr ⟨t,ht0,ht',(hpoint t ht0 ht' (-S y) (by linarith)
    (by rw [neg_neg])).resolve_left hq.not_ge⟩

private theorem short_radius {a d : ℝ} (hp : 0 < a) (hd : 0 < d)
    (ha : a ≤ Real.exp (-(1 / d))) : radius a ≤ d := by
  have h := (Real.log_le_iff_le_exp hp).mpr ha
  have ht : 1 / d ≤ height a := by unfold height; linarith
  have hpos := (one_div_pos.mpr hd).trans_le ht
  have he := Real.pow_div_factorial_le_exp _ hpos.le 7
  rw [show Real.exp (height a) = Real.exp 1 / a by
    rw [height,Real.exp_sub,Real.exp_log hp]] at he
  norm_num at he
  have h1 := (div_le_iff₀ hd).mp ht
  apply le_of_mul_le_mul_left _ hpos
  unfold radius
  linarith only [(le_div_iff₀ hp).mp he,Real.exp_one_lt_three,h1]

private theorem rise {l u z δ : ℝ} (hu : 1 / 10 ≤ u) (hl : l < u) (hz : u < z)
    (hstart : ∀ t ∈ Icc l u, -1 ≤ S t)
    (hs : S u < 1 / 4) (ha : A u (2 * N) < δ / 2)
    (hd : 0 < δ) (he : 2 * δ < A z (2 * N)) (hlen : (z - u) * (1 / 2) < δ / 2)
    (hsize : 2 * δ ≤ 1 / 2) (hr : 2 * δ ≤ Real.exp (-(1 / (u - l))))
    (hc : δ ≤ Real.exp (-(2 * cost limitSlope / ((1 / 2) ^ 2 - (1 / 4) ^ 2)))) :
    ∃ t ∈ Ico u z, A t (2 * N) ∈ Ioc (0 : ℝ) (2 * δ) ∧ hot N t := by
  have hA := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)
  have hex : (Icc u z ∩ {x | A x (2 * N) = 2 * δ}).Nonempty := by
    obtain ⟨x,hx,he'⟩ := intermediate_value_Icc hz.le hA.continuousOn
      (show 2 * δ ∈ Icc (A u (2 * N)) (A z (2 * N)) from ⟨by linarith,he.le⟩)
    exact ⟨x,hx,he'⟩
  obtain ⟨e,⟨he',he''⟩,hfirst⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hA continuous_const)).exists_isLeast hex
  change A e (2 * N) = 2 * δ at he''
  have hue := he'.1.lt_of_ne (by rintro rfl; linarith)
  have hC : 0 < cost limitSlope := by unfold cost limitSlope; positivity
  obtain ⟨b,hb,hS,hb',hq⟩ := WilsonSmallSlope.spike_in_band N
    (p := 1 / 4) (q := 1 / 2) (by linarith)
    hue (by norm_num) (by norm_num) hs ha (by linarith only [hd,he''])
    (by linarith only [he'.2,hlen]) (by linarith) hC hc
  have hh (t : ℝ) (ht : t ∈ Icc u b) : A t (2 * N) ≤ 2 * δ := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc ht.1 hA.continuousOn
      (show 2 * δ ∈ Icc (A u (2 * N)) (A t (2 * N)) from ⟨by linarith,h.le⟩)
    have htx := (hx.2.trans ht.2).trans_lt hb.2
    exact htx.not_ge (hfirst ⟨⟨hx.1,htx.le.trans he'.2⟩,hx'⟩)
  have h := early N hu hl.le hb.1.le hstart (fun t ht ↦ (hh t ht).trans hsize)
    (fun t ht ht' ↦ short_radius ht' (sub_pos.mpr hl) ((hh t ht).trans hr))
    hb'.1 (by linarith only [hS.1])
  obtain ⟨t,ht,hp,hh'⟩ := h.resolve_left hq.not_ge
  exact ⟨t,⟨ht.1,(ht.2.trans_lt hb.2).trans_le he'.2⟩,⟨hp,hh t ht⟩,hh'⟩

local notation "M" => dyadicConfBase N
local notation "X" => start N

private theorem remote (hs : A base N ≤ 1 / 80) (i : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc base (X i), -1 ≤ slope (M k) t := by
  have h := dyadicConfBase_pos (NeZero.pos N) i
  have hd : Summable decay := summable_of_sum_range_le
    (fun k ↦ by unfold decay; positivity) decay_total
  have h1 := hd.tendsto_atTop_zero.const_mul (512 * (M i : ℝ) ^ 4)
  rw [mul_zero] at h1
  have h2 : Tendsto (fun k : ℕ ↦ k - i) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (n + i)] with k hk using by omega
  filter_upwards [eventually_ge_atTop i,h2.eventually (h1.eventually_lt_const zero_lt_one)]
    with k hk hk'
  intro t ht
  have hw := closed_interval h (dyadic_start hs i) ht
  have hv := cold_slope _ h (k-i) (by linarith only [ht.1] : 0 ≤ t) hw
  rw [show dyadicConfBase (M i) (k - i) = M k by
    unfold dyadicConfBase
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk]] at hv
  exact (abs_le.mp (hv.trans hk'.le)).1

/-- Failure of coldness forces the half-box variance test at arbitrarily
small positive defect, past any fixed first crossing, on every late side. -/
theorem variance_on_failure (hs : A base N ≤ 1 / 80) {β : ℝ} (hb : base ≤ β)
    (hf : ¬ ColdCoupling A β) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ t ∈ Ioo (X j) (X (k+1)),
      t < β ∧ A t (2 * M k) ∈ Ioo (0 : ℝ) ε ∧ hot (M k) t := by
  have hmono := strictMono_nat_of_lt_succ (start_growth N hs)
  have htop (k : ℕ) : X k < β := by
    by_contra! h
    exact hf ⟨M k,dyadicConfBase_pos (NeZero.pos N) k,
      closed_interval (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k) ⟨hb,h⟩⟩
  have hbd : BddAbove (Set.range (start N)) := by
    refine ⟨β,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (htop k).le
  let d := X (j+1) - X j
  have hd : 0 < d := sub_pos.mpr (hmono (Nat.lt_succ_self j))
  let c := Real.exp (-(2 * cost limitSlope / ((1 / 2) ^ 2 - (1 / 4) ^ 2)))
  let δ := min (min (ε / 4) (1 / 320)) (min (Real.exp (-(1 / d)) / 2) c)
  have hp : 0 < δ := by unfold δ c; positivity
  have he : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hu : δ ≤ 1 / 320 := (min_le_left _ _).trans (min_le_right _ _)
  have hr : δ ≤ Real.exp (-(1 / d)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hlim := tendsto_atTop_ciSup hmono.monotone hbd
  have hg := hlim.eventually_const_lt (sub_lt_self _ hp)
  obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop (j+1)).and hg).exists
  have hji := hmono (show j < i by omega)
  have hdi : d ≤ X i - X j := by
    unfold d
    linarith only [hmono.monotone hi]
  have hr' : 2 * δ ≤ Real.exp (-(1 / (X i - X j))) := by
    refine le_trans (show 2 * δ ≤ Real.exp (-(1 / d)) by linarith) (Real.exp_le_exp.mpr ?_)
    exact neg_le_neg (one_div_le_one_div_of_le hd hdi)
  filter_upwards [eventually_ge_atTop i,remote N hs i,
    WilsonSmallSlope.later_box N hs i (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hp)]
    with k hk hprev hbefore
  have hx : A (X (k+1)) (2 * M k) = 1 / 80 := by
    have h := first_eq (dyadicConfBase_pos (NeZero.pos N) (k + 1)) (dyadic_start hs (k + 1))
    unfold start
    rw [successor] at h ⊢
    exact h
  have hlen : (X (k+1) - X i) * (1 / 2) < δ / 2 := by
    have h := le_ciSup hbd (k+1)
    linarith only [h,hi']
  obtain ⟨t,ht,ha,hhot⟩ := rise (M k) (by linarith only [start_floor N i]) hji
    (hmono (Nat.lt_succ_of_le hk)) (fun t ht ↦ hprev t ⟨(start_floor N j).trans ht.1,ht.2⟩)
    hbefore.1 hbefore.2 hp (by linarith only [hu,hx]) hlen (by linarith only [hu]) hr' hc
  exact ⟨t,⟨hji.trans_le ht.1,ht.2⟩,ht.2.trans (htop _),
    ⟨ha.1,by linarith only [ha.2,he,hε]⟩,hhot⟩

end
end Aperanton.WilsonRecovery
