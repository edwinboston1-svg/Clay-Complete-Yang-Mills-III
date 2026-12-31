/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClusteringOfTheActionVarianceOnTheWilsonHalfBox4D
import Aperanton.RecoveryOfTheNegativeWilsonSlopeAndHalfBoxVariance4D
import Aperanton.SameBoxPowerBoundForTheRisingWilsonSlope4D

/-!
# The whole coupling interval in the half-box variance test

Write a for the defect at the centre and T for 1 - log a. For T ≥ 100 and N⁴ a T⁵ ≤ 1/2
the weighted variance on the entire closed interval of radius a T⁶ / 32768
is at most a numerical constant divided by T³. The forward half uses the
last visit to a and a bound on the logarithmic derivative after that visit.
The backward half uses the short-circle transfer estimate. Both give a
transfer rate at the displaced coupling. For T larger than N, the finite
range of the total plaquette action suffices.
-/

namespace Aperanton.WilsonTestInterval

open Set
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.WilsonEndDisc (radius height backward)
open Aperanton.WilsonRecovery (hot)
open Aperanton.SameBoxPowerBoundForTheRisingWilsonSlope4D (su2_slope)
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D (actionVariance_le_card_mul_sq)

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
variable (N : ℕ) [NeZero N]
local notation "V" => fun t : ℝ ↦ Klitys.actionVariance χ t (boxHalf4D (2 * N))

private theorem log_rate {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hy : a ≤ A t (2 * N))
    (hN : height a ≤ N) :
    slope N t / A t (2 * N) ≤ 30720 * (N : ℝ) ^ 4 := by
  have hp := ha.trans_le hy
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hlog := Real.log_le_log ha hy
  have he : 1 / 2 ≤ A t (2 * N) ^ (↑(2 * N) : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hp, ← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/2),
      one_div,Real.log_inv,← div_eq_mul_inv]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    unfold height at hN
    linarith only [hlog,hN,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hn.le]
  have h := su2_slope N ht hp
  rw [Real.rpow_sub hp, Real.rpow_one] at h
  rw [div_le_iff₀ hp]
  refine h.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (N : ℝ)^4 * A t (2 * N))]

/-- The estimate uses the slope only above the central level. There can
be arbitrarily many returns to that level before the final ascent. -/
theorem forward {b x a : ℝ} (hb : 0 < b) (hx : b ≤ x) (he : A b (2 * N) = a)
    (ha : 0 < a) (hN : height a ≤ N) :
    A x (2 * N) ≤ a * Real.exp (30720 * (N : ℝ)^4 * (x - b)) := by
  rcases le_or_gt (A x (2 * N)) a with h|h
  · exact h.trans (le_mul_of_one_le_right ha.le (Real.one_le_exp_iff.mpr
      (mul_nonneg (by positivity) (sub_nonneg.mpr hx))))
  have hc := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)
  obtain ⟨y,⟨hy,hy'⟩,hlast⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hc (continuous_const (y := a)))).exists_isGreatest
      (show (Icc b x ∩ {t | A t (2 * N) = a}).Nonempty from ⟨b,⟨le_rfl,hx⟩,he⟩)
  change A y (2 * N) = a at hy'
  have hyx := hy.2.lt_of_ne (by rintro rfl; linarith)
  have hmin (t : ℝ) (ht : t ∈ Icc y x) : a ≤ A t (2 * N) := by
    by_contra! ht'
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht.2 hc.continuousOn
      (show a ∈ Icc (A t (2 * N)) (A x (2 * N)) from ⟨ht'.le,h.le⟩)
    have hz0 := hlast ⟨⟨hy.1.trans (ht.1.trans hz.1),hz.2⟩,hz'⟩
    have hty := ht.1.antisymm (hz.1.trans hz0)
    rw [← hty,hy'] at ht'
    exact lt_irrefl _ ht'
  have hd (t : ℝ) (ht : t ∈ Icc y x) :
      HasDerivAt (fun z ↦ Real.log (A z (2 * N))) (slope N t / A t (2 * N)) t :=
    (Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hb.trans_le (hy.1.trans ht.1)) (NeZero.pos (2 * N))).log (ha.trans_le (hmin t ht)).ne'
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.log (A t (2 * N)))
    (fun t ↦ slope N t / A t (2 * N)) hyx
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
  have h1 := log_rate N ((hb.trans_le hy.1).trans hz.1) ha (hmin z (Ioo_subset_Icc_self hz)) hN
  rw [hz',hy',div_le_iff₀ (sub_pos.mpr hyx)] at h1
  rw [← Real.log_le_log_iff (ha.trans h) (by positivity),Real.log_mul ha.ne'
    (Real.exp_pos _).ne',Real.log_exp]
  linarith only [h1,mul_le_mul_of_nonneg_left hy.1 (by positivity : 0 ≤ (N : ℝ)^4)]

private theorem short {a : ℝ} (ha : 0 < a) (ht : 0 ≤ height a) : radius a < 1 / 10 := by
  have h := Real.pow_div_factorial_le_exp _ ht 6
  rw [show Real.exp (height a) = Real.exp 1 / a by
    rw [height,Real.exp_sub,Real.exp_log ha]] at h
  norm_num at h
  unfold radius
  linarith only [(le_div_iff₀ ha).mp h,Real.exp_one_lt_three]

/-- The displaced coupling inherits a transfer rate from the central
defect, on both sides and with the endpoints included. -/
theorem transport {b x a : ℝ} (hb : 1 / 10 ≤ b) (he : A b (2 * N) = a)
    (ha : 0 < a) (ht : 100 ≤ height a) (hN : height a ≤ N)
    (hs : (N : ℝ) ^ 4 * a * height a ^ 5 ≤ 1 / 2)
    (hx : x ∈ Icc (b - radius a) (b + radius a)) :
    Real.exp (A x (2 * N)) - 1 ≤ Real.exp (-(height a) / 2) := by
  let T := height a
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) ht
  have hx0 := (sub_pos.mpr ((short ha hp.le).trans_le hb)).trans_le hx.1
  have hr : 30720 * (N : ℝ)^4 * radius a ≤ (15 / 32) * T := by
    unfold radius
    change 30720 * (N : ℝ)^4 * (a * T ^ 6 / 32768) ≤ (15 / 32) * T
    change (N : ℝ)^4 * a * T ^ 5 ≤ 1 / 2 at hs
    linarith only [mul_le_mul_of_nonneg_right hs hp.le,hp]
  have hd : 1 - Real.exp (-A x (2 * N)) ≤ a * Real.exp ((15 / 32) * T) := by
    rcases le_total x b with h|h
    · have hl := backward N hx0 h
      rw [he] at hl
      refine hl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
      linarith only [hr,mul_le_mul_of_nonneg_left hx.1 (by positivity : 0 ≤ (N : ℝ)^4),
        mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N : ℝ)^4)]
    · have hl := forward N (by linarith only [hb]) h he ha hN
      refine le_trans (show 1 - Real.exp (-A x (2 * N)) ≤ A x (2 * N) by
        linarith [Real.add_one_le_exp (-A x (2 * N))]) (hl.trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [hr,mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ (N : ℝ)^4)])) ha.le
  have hh : 2 * (a * Real.exp ((15 / 32) * T)) ≤ Real.exp (-T / 2) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul two_pos.ne' (by positivity),
      Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp]
    unfold T height
    unfold height at ht
    linarith only [ht,Real.log_le_sub_one_of_pos two_pos]
  have h0 : 0 < Real.exp (-A x (2 * N)) := Real.exp_pos _
  have h1 : 1 / 2 ≤ Real.exp (-A x (2 * N)) := by
    linarith only [hd,hh,Real.exp_le_one_iff.mpr (show -T / 2 ≤ 0 by linarith)]
  apply le_of_mul_le_mul_right _ h0
  rw [sub_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  linarith only [hd,hh,mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-T/2)).le]

private theorem raw (x : ℝ) : V x ≤ 1536 ^ 2 * (N : ℝ)^8 := by
  have hv := actionVariance_le_card_mul_sq G su2GaugeCarrier.continuous_wilsonPlaq
    (by positivity) (abs_charPlaq_le_dim G su2FundRep) x (boxHalf4D (2 * N))
  rw [card_plaquette4D_half] at hv
  push_cast at hv
  exact hv.trans_eq (by ring)

private theorem tiny {a : ℝ} (ha : 0 < a) (hT : 100 ≤ height a)
    (hN : (N : ℝ) ≤ height a) (x : ℝ) :
    a ^ 2 * height a ^ 14 * V x ≤ 7 * 10 ^ 16 := by
  have ht := (Nat.cast_nonneg (α := ℝ) N).trans hN
  have h := Real.pow_div_factorial_le_exp _ ht 16
  rw [show Real.exp (height a) = Real.exp 1 / a by
    rw [height,Real.exp_sub,Real.exp_log ha]] at h
  norm_num at h
  have hu : a * height a ^ 11 ≤ 10000 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 5
    linarith only [(le_div_iff₀ ha).mp h,Real.exp_one_lt_three,
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a * height a ^ 11)]
  have hw : V x ≤ 1536 ^ 2 * height a ^ 8 := by
    refine (raw N x).trans ?_
    linarith only [pow_le_pow_left₀ (by positivity) hN 8]
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ a ^ 2 * height a ^ 14),
    pow_le_pow_left₀ (by positivity) hu 2]

/-- The original weight is a²T¹¹. Three additional powers of T can be
retained uniformly in the displaced coupling and the side. -/
theorem interval {b a : ℝ} (hb : 1 / 10 ≤ b) (he : A b (2 * N) = a)
    (ha : 0 < a) (ht : 100 ≤ height a)
    (hs : (N : ℝ) ^ 4 * a * height a ^ 5 ≤ 1 / 2)
    (x : ℝ) (hx : x ∈ Icc (b - radius a) (b + radius a)) :
    a ^ 2 * height a ^ 14 * V x ≤ 7 * 10 ^ 16 := by
  rcases le_total (N : ℝ) (height a) with hN|hN
  · exact tiny N ha ht hN x
  have hn : 8 ≤ N := by exact_mod_cast (show (8 : ℝ) ≤ N by linarith)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ht' : 0 < height a := by linarith
  have hx0 := (sub_pos.mpr ((short ha ht'.le).trans_le hb)).trans_le hx.1
  let u := height a / (32 * N)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 / 8 := (div_le_iff₀ (by positivity : 0 < (32:ℝ)*N)).mpr (by linarith)
  have hd := transport N hb he ha ht hN hs hx
  have heq : -(height a) / 2 = -8 * (↑(2 * N) : ℝ) * u := by
    unfold u
    push_cast
    field_simp
    norm_num
  rw [heq] at hd
  have hv : V x ≤ 1000000000 * (N : ℝ) ^ 4 * (4 / u) ^ 4 :=
    WilsonVarianceCluster.half N hn hx0 hu hu' hd
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a ^ 2 * height a ^ 14)).trans ?_
  calc
    _ = 1000000000 * 128 ^ 4 * ((N : ℝ)^4 * a * height a ^ 5) ^ 2 := by
      unfold u
      field_simp
      ring
    _ ≤ 7 * 10 ^ 16 := by linarith only [pow_le_pow_left₀ (by positivity) hs 2]

/-- Exclusion for the existential test, including all possible
displacements in its open interval. -/
theorem tall {b : ℝ} (hb : 1 / 10 ≤ b)
    (ha : 0 < A b (2 * N)) (ht : 900 ≤ height (A b (2 * N)))
    (hs : (N : ℝ) ^ 4 * A b (2 * N) * height (A b (2 * N)) ^ 5 ≤ 1 / 2) :
    ¬ hot N b := by
  rintro ⟨x,hx,hv⟩
  have hi := interval N hb rfl ha (by linarith) hs x (Ioo_subset_Icc_self hx)
  have ht' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 900) ht 3
  have hp : 0 < height (A b (2 * N)) := by linarith only [ht]
  linarith only [hi,ht',mul_lt_mul_of_pos_right hv (pow_pos hp 3)]

/-- Exclude the exact half-box test at every defect in the stated
range. For heights below 900 use the action range, and from 900
onwards use the transport and susceptibility estimate. -/
theorem no_spike {b : ℝ} (hb : 1 / 10 ≤ b)
    (hu : A b (2 * N) ≤ 1)
    (hs : (N : ℝ) ^ 4 * A b (2 * N) * height (A b (2 * N)) ^ 5 ≤ 1 / 4) :
    ¬ hot N b := by
  let a := A b (2 * N)
  have ha : 0 ≤ a := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have ht : 0 ≤ height a := by unfold height; linarith [Real.log_nonpos ha hu]
  rcases le_or_gt (height a) 900 with h|h
  · rintro ⟨x,_,hv⟩
    change 134217728 < a ^ 2 * height a ^ 11 * V x at hv
    change (N : ℝ) ^ 4 * a * height a ^ 5 ≤ 1 / 4 at hs
    have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) ht
    linarith only [hv,hw,h,mul_le_mul_of_nonneg_left (raw N x)
      (by positivity : 0 ≤ a ^ 2 * height a ^ 11)]
  have hp := ha.lt_of_ne (by
    intro he
    rw [← he,height,Real.log_zero] at h
    norm_num at h)
  exact tall N hb hp h.le (hs.trans (by norm_num))

end
end Aperanton.WilsonTestInterval
