/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

/-!
# The signed covariance from the Wilson defect on a real interval

At height T = 1 - log a use the variance bound from the actual four
coordinate sums. Over a radius proportional to T^(5/2) / N^4 its cost
in the centred logarithm of the half total is at most T. The real growth
is quadratic in the displacement. Apply the interior Cauchy estimate to
the signed difference, retaining the maximum defect on this interval.
-/

namespace Aperanton.WilsonSignedWindow

open Set Metric Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.WilsonEndDisc (height centred second_dominates spread)
open Aperanton.WilsonInterior (loss)
open private centred_disk entire_centred growth real_num ratio barrier from
  Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open private spread_bound from Aperanton.RecoveryOfTheNegativeWilsonSlopeAndHalfBoxVariance4D

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "Z" => wilsonPartition4D G χ
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t (2 * N)
local notation "μ" => fun t : ℝ ↦ ymExpect4D G χ t H (Klitys.plaqSum χ)
local notation "V" => fun t : ℝ ↦ Klitys.actionVariance χ t H

def width (T : ℝ) := T ^ 2 * Real.sqrt T / (10 ^ 10 * (N : ℝ)^4)

def maximum (b T : ℝ) := sSup ((fun t ↦ A t (2 * N)) ''
  Icc (b - width N T) (b + width N T))

omit [NeZero N] in
private theorem at_most {b T x : ℝ} (hx : |x - b| ≤ width N T) :
    A x (2 * N) ≤ maximum N b T := by
  have hc := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)
  apply le_csSup (isCompact_Icc.image hc).bddAbove
  exact mem_image_of_mem _ (show x ∈ Icc (b - width N T) (b + width N T) from
    ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩)

omit [NeZero N] in
private theorem sizes {T : ℝ} (ht : 8 ≤ T) (hn : T ≤ N) :
    0 < width N T ∧ width N T < 1 / 10 ∧
      (width N T) ^ 2 * (10 ^ 20 * (N : ℝ)^8) = T ^ 5 := by
  have hp : 0 < (N : ℝ) := by linarith
  have hT : 0 < T := by linarith
  have hs : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨hT.le,by nlinarith⟩
  unfold width
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hs (sq_nonneg T)
    have h4 := pow_le_pow_left₀ hT.le hn 4
    linarith only [h3,h4,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^3),
      pow_pos hT 3]
  · rw [div_pow,mul_pow,Real.sq_sqrt hT.le]
    field_simp

/-- The variance is paid only in the radius of the common complex
estimate. It enters with the square of the displacement. -/
private theorem variation {b T r : ℝ} (hr : 0 < r) (hrb : r < b)
    (ht : 0 < T) (hu : A b (2 * N) ≤ 1)
    (hv : ∀ x ∈ Ioo (b - r) (b + r), 4 * V x * width N T ^ 2 ≤ T) :
    spread N b r * r ≤ 1 + T * (r / width N T) ^ 2 := by
  have hw : 0 < width N T := by
    have h0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    unfold width; positivity
  have hc := su2GaugeCarrier.continuous_wilsonPlaq
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope μ V
    (show b - r < b + r by linarith)
    (fun t _ ↦ (Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H).continuousAt.continuousWithinAt)
    (fun t _ ↦ Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H)
  rw [eq_div_iff (by linarith : b + r - (b - r) ≠ 0)] at he
  have h1 := mul_le_mul_of_nonneg_right (spread_bound N hr hrb.le) hr.le
  rw [add_mul,div_mul_cancel₀ _ hr.ne'] at h1
  have h2 : 4 * V x * r ^ 2 ≤ T * (r / width N T) ^ 2 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hv x hx) (sq_nonneg r)]
  linarith only [h1,hu,h2,congrArg (fun u : ℝ ↦ u * r) he]

private theorem variance {b T : ℝ} (ht : 8 ≤ T) (hn : T ≤ N) (hb : 1 / 10 ≤ b)
    (h : maximum N b T ≤ Real.exp (-(T / 2))) (x : ℝ) (hx : |x - b| ≤ width N T) :
    4 * V x * width N T ^ 2 ≤ T := by
  have h8 : 8 ≤ N := by exact_mod_cast (show (8 : ℝ) ≤ N by linarith)
  have hp : 0 < (N : ℝ) := by linarith
  have hT : 0 < T := by linarith
  obtain ⟨_,hr,hw⟩ := sizes N ht hn
  have hx0 : 0 < x := by linarith only [hb,hr,(abs_le.mp hx).1]
  have hs := (at_most N hx).trans h
  have h40 : Real.exp (-(T / 2)) ≤ 1 / 40 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hh := Real.exp_le_exp.mpr (show (4 : ℝ) ≤ T / 2 by linarith)
    rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num,Real.exp_nat_mul] at hh
    have h2 : (13 : ℝ) / 5 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact le_trans (by norm_num : (40:ℝ) ≤ (13/5 : ℝ)^4)
      ((pow_le_pow_left₀ (by norm_num) h2 4).trans hh)
  let u := T / (64 * N)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 / 8 := (div_le_iff₀ (by positivity : 0 < (64:ℝ)*N)).mpr (by linarith)
  have he : Real.exp (A x (2 * N)) - 1 ≤ Real.exp (-8 * (↑(2 * N) : ℝ) * u) := by
    have hc := OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg x (2 * N)) (hs.trans h40)
    have h2 : 2 ≤ Real.exp (T / 4) := by linarith only [ht,Real.add_one_le_exp (T / 4)]
    refine hc.trans ((mul_le_mul h2 hs
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    unfold u
    push_cast
    field_simp
    ring
  have hv : V x ≤ 1000000000 * (N : ℝ)^4 * (4 / u)^4 :=
    WilsonVarianceCluster.half N h8 hx0 hu hu' he
  have h1 : 4 * V x * T ^ 4 ≤ 10 ^ 20 * (N : ℝ)^8 := by
    have h2 := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ T^4)
    rw [mul_assoc, ← mul_pow,show 4 / u * T = 256 * (N : ℝ) by
      unfold u
      field_simp
      ring] at h2
    linarith only [h2,show 0 ≤ (N : ℝ)^8 by positivity]
  apply le_of_mul_le_mul_left _ (pow_pos hT 4)
  linarith only [hw,mul_le_mul_of_nonneg_right h1 (sq_nonneg (width N T))]

private theorem growth_real {b T : ℝ} (ht : 8 ≤ T) (hn : T ≤ N) (hb : 1 / 10 ≤ b)
    (hu : A b (2 * N) ≤ 1) (h : maximum N b T ≤ Real.exp (-(T / 2)))
    (z : ℝ) (hz : |z| ≤ 1) :
    ‖centred N b (m b) ((b + width N T * z : ℝ) : ℂ)‖ ≤
      Z b H ^ 2 * Real.exp 1 * maximum N b T * Real.exp (T * z ^ 2) := by
  let r := width N T
  let x := b + r * z
  obtain ⟨hp,hr,_⟩ := sizes N ht hn
  have hd : |x - b| = r * |z| := by
    unfold x
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
  have hdx := hd.trans_le (mul_le_of_le_one_right hp.le hz)
  have hx : 0 < x := by linarith only [hb,hr,(abs_le.mp hdx).1]
  have hcost : spread N b |x - b| * |x - b| ≤ 1 + T * z ^ 2 := by
    rcases (abs_nonneg (x - b)).eq_or_lt with hz'|hz'
    · rw [← hz',mul_zero]
      nlinarith only [ht,sq_nonneg z]
    have hv (y : ℝ) (hy : y ∈ Ioo (b-|x - b|) (b+|x - b|)) :=
      variance N ht hn hb h y (abs_le.mpr
        ⟨by linarith only [hy.1,hdx],by linarith only [hy.2,hdx]⟩)
    have hs := variation N hz' (by linarith only [hdx,hr,hb]) (by linarith) hu hv
    refine hs.trans_eq ?_
    rw [hd,mul_div_cancel_left₀ _ hp.ne',sq_abs]
  have hg := (growth N (show |x - b| ≤ |x - b| from le_rfl)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (sq_nonneg _))
  have hnn : 0 ≤ 1 - Real.exp (-A x (2 * N)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  have hP : 1 - Real.exp (-A x (2 * N)) ≤ maximum N b T :=
    le_trans (by linarith only [Real.add_one_le_exp (-A x (2 * N))] :
      1 - Real.exp (-A x (2 * N)) ≤ A x (2 * N)) (at_most N hdx)
  change ‖centred N b (m b) x‖ ≤ _
  rw [centred,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re,real_num,Complex.norm_real,Real.norm_eq_abs,ratio N hx.le,
    ← one_sub_mul,abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),mul_comm (1 - _),← mul_assoc]
  refine (mul_le_mul hg hP hnn (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  ring

private theorem inner {b a T : ℝ} (ht : 8 ≤ T) (hn : T ≤ N) (hb : 1 / 10 ≤ b)
    (ha : A b (2 * N) = a) (ha0 : 0 < a) (hu : a ≤ 1) (he : T = height a)
    (h : maximum N b T ≤ Real.exp (-(T / 2))) :
    weightedShift N b * (width N T / T) ^ 2 ≤ 2 * maximum N b T * Real.exp 10 := by
  let r := width N T
  let f := centred N b (m b)
  let φ := fun z : ℂ ↦ (b : ℂ) + (r : ℂ) * z
  let M := Z b H ^ 2 * Real.exp 1
  have hT : 0 < T := by linarith
  have ht1 : 1 ≤ T := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨hr,hr',_⟩ := sizes N ht hn
  have hrb := hr'.trans_le hb
  have hu' : A b (2 * N) ≤ 1 := ha.le.trans hu
  have hm : A b (2 * N) ≤ maximum N b T := at_most N (by simpa using hr.le)
  have hm0 := ha0.trans_le (ha.ge.trans hm)
  have hM := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  have h0 : Real.exp (-T) ≤ maximum N b T := by
    refine le_trans ?_ (ha.ge.trans hm)
    rw [← Real.le_log_iff_exp_le ha0,he,height]
    linarith
  have hv (x : ℝ) (hx : x ∈ Ioo (b - r) (b + r)) :=
    variance N ht hn hb h x (abs_le.mpr
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  have hw : spread N b r * r ≤ 1 + T := by
    have h1 := variation N hr hrb hT hu' hv
    simpa only [div_self hr.ne',one_pow,mul_one] using h1
  have hf : Differentiable ℂ f := entire_centred N b (m b)
  have hφ : Differentiable ℂ φ := by unfold φ; fun_prop
  have h1 (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖(f ∘ φ) z‖ ≤ 2 * M * Real.exp T := by
    have hd : φ z ∈ closedBall (b : ℂ) r := by
      rw [mem_closedBall,dist_eq_norm]
      unfold φ
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hz
    refine (centred_disk N hrb hw _ hd).trans_eq ?_
    unfold M
    rw [Real.exp_add]
    ring
  have h2 (z : ℂ) (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
      ‖(f ∘ φ) z‖ ≤ M * maximum N b T * Real.exp (T * z.re ^ 2) := by
    have hz' : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    have h1' := growth_real N ht hn hb hu' h z.re ((Complex.abs_re_le_norm z).trans hz)
    rw [Complex.ofReal_add,Complex.ofReal_mul,hz'] at h1'
    exact h1'
  have h3 (z : ℂ) (hz : z ∈ sphere (b : ℂ) (r / T)) :
      ‖f z‖ ≤ M * maximum N b T * Real.exp 9 := by
    let w := (z - b) / (r : ℂ)
    have hw' : ‖w‖ ≤ 1 / T := by
      unfold w
      rw [norm_div,← dist_eq_norm,mem_sphere.mp hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact le_of_eq (by field_simp; rfl)
    have heq : φ w = z := by
      unfold φ w
      rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0),add_sub_cancel]
    have h4 := barrier (show 0 < M by unfold M; positivity) hm0 ht1 h0
      (hf.comp hφ).differentiableOn h1 h2 w hw'
    rwa [Function.comp_apply,heq] at h4
  have h4 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (div_pos hr hT) hf.diffContOnCl h3
  have hd := @second_dominates N _ b (m b) hb0 (by simp)
  have h5 : Z b H ^ 2 * weightedShift N b ≤ 2 * (M * maximum N b T * Real.exp 9) / (r / T)^2 :=
    hd.trans ((Complex.re_le_norm _).trans (by simpa using h4))
  apply le_of_mul_le_mul_left _ hM
  rw [← mul_assoc (Z b H ^ 2)]
  refine ((le_div_iff₀ (by positivity : 0 < (r / T)^2)).mp h5).trans_eq ?_
  unfold M
  rw [show (10 : ℝ) = 1 + 9 by norm_num,Real.exp_add]
  ring

private theorem large {b a T : ℝ} (ht : 8 ≤ T) (hn : T ≤ N) (hb : 1 / 10 ≤ b)
    (ha : A b (2 * N) = a) (ha0 : 0 < a) (he : T = height a)
    (h : Real.exp (-(T / 2)) ≤ maximum N b T) :
    weightedShift N b * T ^ 3 ≤ 2 * Real.exp 10 * 10 ^ 20 * (N : ℝ)^8 * maximum N b T := by
  have hT : 0 < T := by linarith
  have hl : loss T ≤ 2 * T := by
    unfold loss
    linarith only [ht,Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + T)]
  have h0 : 0 ≤ maximum N b T := (Real.exp_pos _).le.trans h
  have h1 : a * T ^ 4 ≤ 1200 * maximum N b T := by
    have h4 := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ T/2) 4
    norm_num at h4
    have heq : a * Real.exp (T / 2) = Real.exp 1 * Real.exp (-(T / 2)) := by
      conv_lhs => lhs; rw [← Real.exp_log ha0]
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      unfold height at he
      linarith
    linarith only [mul_le_mul_of_nonneg_left h4 ha0.le,heq,
      mul_le_mul Real.exp_one_lt_three.le h (Real.exp_pos _).le (by norm_num),h0]
  have h2 := WilsonInterior.interior N hb ha ha0 (by linarith) (by linarith)
  rw [← he] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos hT 3).le
  have h4 := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ a * Real.exp 9 * (N : ℝ)^8 * T^3)
  have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp 9 * (N : ℝ)^8)
  have h6 := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by norm_num : (9:ℝ) ≤ 10))
    (by positivity : 0 ≤ (N : ℝ)^8 * maximum N b T)
  linarith only [h3,h4,h5,h6,show 0 ≤ Real.exp 9 * (N : ℝ)^8 * maximum N b T by positivity]

/-- A signed estimate using only the actual defect on the indicated
interval. The maximum is measured, with no assumed upper bound on it. -/
theorem covariance {b a : ℝ} (hb : 1 / 10 ≤ b) (ha : A b (2 * N) = a)
    (ha0 : 0 < a) (ht : 8 ≤ height a) (hn : height a ≤ N) :
    weightedShift N b * height a ^ 3 ≤
      2 * Real.exp 10 * 10 ^ 20 * (N : ℝ)^8 * maximum N b (height a) := by
  let T := height a
  rcases le_total (Real.exp (-(T/2))) (maximum N b T) with h|h
  · exact large N ht hn hb ha ha0 rfl h
  have hT : 0 < height a := by linarith
  have hu : a ≤ 1 := Real.log_nonpos_iff ha0.le |>.mp (by unfold height at ht; linarith)
  have hh := inner N ht hn hb ha ha0 hu rfl h
  rw [div_pow,← mul_div_assoc, div_le_iff₀ (by positivity)] at hh
  have hw := (sizes N ht hn).2.2
  apply le_of_mul_le_mul_left _ (pow_pos hT 2)
  have h1 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 10 ^ 20 * (N : ℝ)^8)
  linarith only [h1,congrArg (fun v : ℝ ↦ weightedShift N b * v) hw]

/-- The exact weight of the small-slope test. -/
theorem weighted {b a : ℝ} (hb : 1 / 10 ≤ b) (ha : A b (2 * N) = a)
    (ha0 : 0 < a) (ht : 8 ≤ height a) (hn : height a ≤ N) :
    factor a * weightedShift N b ≤
      2 * Real.exp 10 * 10 ^ 20 * ((N : ℝ)^8 * a * maximum N b (height a) / height a) := by
  have h0 : 0 < height a := by linarith
  have hh := covariance N hb ha ha0 ht hn
  have hm : 0 < maximum N b (height a) :=
    ha0.trans_le (ha.ge.trans (at_most N (by simpa using (sizes N ht hn).1.le)))
  have hf : factor a ≤ a * height a ^ 2 := by
    unfold factor
    apply mul_le_mul_of_nonneg_left _ ha0.le
    unfold height at ht ⊢
    nlinarith
  have hf' : 0 ≤ factor a := mul_nonneg ha0.le (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hh hf'
  have h2 := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤
    2 * Real.exp 10 * 10 ^ 20 * (N : ℝ)^8 * maximum N b (height a))
  rw [← mul_div_assoc,le_div_iff₀ h0]
  apply le_of_mul_le_mul_left _ (pow_pos h0 2)
  linarith only [h1,h2]

end
end Aperanton.WilsonSignedWindow
