/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedEnergyNearSpectralTies4D
import Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D
import Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D

/-!
# Cancel the full-box susceptibility in the Wilson comparison

Freeze the ratio of totals at the point of evaluation. In the real
factorization the difference of the ratios vanishes there, and the
centered full partition has zero first derivative. The second derivative
therefore contains no full-box variance term.

The estimate on the real diameter comes from opposite secants of the
tilted two-copy difference. Applying the complex estimate to the first
derivative saves a power of the logarithmic loss. A second estimate uses
exponential decay above a smaller cold side at the same coupling.
-/

namespace Aperanton.WilsonFrozen

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ZeroFreePartition (complexPartition complexPartition_ofReal
  differentiable_complexPartition)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative)
open private a_deriv full_deriv totals from
  Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D

noncomputable section
set_option autoImplicit false

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "Z" => wilsonPartition4D G χ
local notation "Zc" => complexPartition G χ

variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t (2 * N)

/-- The multiple of the full partition is fixed at the central coupling. -/
def frozen (b : ℝ) (z : ℂ) :=
  Complex.exp ((m b : ℂ) * ((b : ℂ) - z)) *
    (Zc H z ^ 2 - Complex.exp (A b (2 * N) : ℂ) * Zc F z)

theorem entire_frozen (b : ℝ) : Differentiable ℂ (frozen N b) :=
  (show Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((m b : ℂ) * ((b : ℂ) - z))) by
    fun_prop).mul
    (((differentiable_complexPartition G su2GaugeCarrier.continuous_wilsonPlaq H).pow 2).sub
      ((differentiable_complexPartition G su2GaugeCarrier.continuous_wilsonPlaq F).const_mul
        (Complex.exp (A b (2 * N) : ℂ))))

theorem real_frozen {b x : ℝ} (hx : 0 ≤ x) :
    frozen N b (x : ℂ) = ((Real.exp (m b * (b - x)) * Z x F *
      (Real.exp (A x (2 * N)) - Real.exp (A b (2 * N))) : ℝ) : ℂ) := by
  rw [frozen, complexPartition_ofReal, complexPartition_ofReal, ← Complex.ofReal_pow,
    ← totals N hx]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp]
  ring

/-- The exact second derivative at the center, for either sign of the slope. -/
theorem second_frozen {b : ℝ} (hb : 0 < b) :
    (iteratedDeriv 2 (frozen N b) (b : ℂ)).re =
      Z b H ^ 2 * (weightedShift N b + slope N b ^ 2) := by
  let a (x : ℝ) := A x (2 * N)
  let e (x : ℝ) := Real.exp (m b * (b - x)) * Z x F
  let u (x : ℝ) := m x - m b
  let p (x : ℝ) := Real.exp (a x) - Real.exp (a b)
  have he (x : ℝ) : HasDerivAt e (e x * u x) x := by
    refine ((((hasDerivAt_id' x).const_sub b).const_mul (m b)).exp.mul
      (full_deriv N x)).congr_deriv ?_
    unfold e u
    ring
  have hp {x : ℝ} (hx : 0 < x) :
      HasDerivAt p (Real.exp (a x) * slope N x) x :=
    (a_deriv N hx).exp.sub_const (Real.exp (a b))
  let f (x : ℝ) := e x * p x
  let g (x : ℝ) := e x * u x * p x + e x * (Real.exp (a x) * slope N x)
  have hf : ∀ᶠ x in 𝓝 b, f x = (frozen N b x).re := by
    filter_upwards [lt_mem_nhds hb] with x hx
    simp only [real_frozen N hx.le, Complex.ofReal_re, f, e, p, a]
  have hg : deriv f =ᶠ[𝓝 b] g := by
    filter_upwards [lt_mem_nhds hb] with x hx
    exact ((he x).mul (hp hx)).deriv
  have hw : HasDerivAt e 0 b := by
    simpa only [u, sub_self, mul_zero] using he b
  have hu : HasDerivAt u (Klitys.actionVarianceFull χ b (2 * N)) b :=
    (Klitys.hasDerivAt_meanActionFull su2GaugeCarrier.continuous_wilsonPlaq b
      (2 * N)).sub_const (m b)
  have hz : HasDerivAt (fun x ↦ e x * u x * p x) 0 b := by
    refine ((hw.mul hu).mul (hp hb)).congr_deriv ?_
    simp [p, u]
  have hd : HasDerivAt g (Z b H ^ 2 * (weightedShift N b + slope N b ^ 2)) b := by
    refine (hz.add (hw.mul ((a_deriv N hb).exp.mul (derivative N b)))).congr_deriv ?_
    rw [← totals N hb.le]
    simp only [e, sub_self, mul_zero, Real.exp_zero, one_mul]
    ring
  rw [← EveryOrderOnColdSets.real_jet isOpen_univ (entire_frozen N b).differentiableOn 2
    (mem_univ _) hf, iteratedDeriv_succ, iteratedDeriv_one, hg.deriv_eq, hd.deriv]

end

end Aperanton.WilsonFrozen

/-!
Control the centered square of the half-box partition function on the
heat disk. Keeping the distance to the center in the exponent gives a
bound at every smaller radius with the same coefficient.
-/

namespace Aperanton.WilsonFrozen

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ZeroFreePartition (complexPartition differentiable_complexPartition)
open Aperanton.ZeroFreeAlone (norm_complexPartition_le)
open Aperanton.WilsonEndDisc (spread)
open private growth from Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open private means from Aperanton.SignedEnergyNearSpectralTies4D

noncomputable section
set_option autoImplicit false

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "Z" => wilsonPartition4D G χ
local notation "Zc" => complexPartition G χ

variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t (2 * N)
local notation "μ" => fun t : ℝ ↦ ymExpect4D G χ t H (Klitys.plaqSum χ)

/-- Square of the shorter trace, centered at the full-box mean. -/
def short (b : ℝ) (z : ℂ) :=
  Complex.exp ((m b : ℂ) * ((b : ℂ) - z)) * Zc H z ^ 2

theorem entire_short (b : ℝ) : Differentiable ℂ (short N b) :=
  (show Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((m b : ℂ) * ((b : ℂ) - z))) by
    fun_prop).mul
    ((differentiable_complexPartition G su2GaugeCarrier.continuous_wilsonPlaq H).pow 2)

set_option maxHeartbeats 1200000 in
-- Track both endpoints of the spread while expanding the heat scale.
/-- The spread estimate controls the exponent at the actual displacement. -/
theorem short_growth (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N)
    {b T : ℝ} (hb : 2 * 64 ^ j ≤ b) (ht : 1 ≤ T) (hn : T ≤ (N : ℝ))
    (hlim : b * 16 ^ j * T ≤ (N : ℝ) ^ 4) :
    let P := 10 ^ 10 * (N : ℝ) ^ 4 / (b * 4 ^ j)
    ∀ z : ℂ, ‖z - (b : ℂ)‖ ≤ 4 * (T / P) →
      ‖short N b z‖ ≤ Z b H ^ 2 * Real.exp (P * ‖z - (b : ℂ)‖) := by
  intro P
  let r := T / P
  have hP : 0 < P := (WilsonTieRadius.disk N hN hj hb ht hn hlim).1
  have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hβ : 2 ≤ b := by
    linarith only [hb, show 1 ≤ (64 : ℝ) ^ j from one_le_pow₀ (by norm_num)]
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hv : 0 < (N : ℝ) ^ 4 := pow_pos (hT.trans_le hn) 4
  have hr : 0 < r := div_pos hT hP
  have hr₄ : 0 < 4 * r := by positivity
  have he : r * (10 ^ 10 * (N : ℝ) ^ 4) = T * (b * 4 ^ j) := by
    unfold r P
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
  have hbound : 10 ^ 10 * r * 4 ^ j ≤ 1 := by
    rw [show (16 : ℝ) ^ j = ((4 : ℝ) ^ j) ^ 2 by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num] at hlim
    apply le_of_mul_le_mul_right _ hv
    linarith only [congrArg (fun a : ℝ ↦ a * 4 ^ j) he, hlim]
  have hsmall : 8 * r ≤ b := by
    have hc : 1 ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith only [hbound, mul_le_mul_of_nonneg_left hc hr.le, hβ]
  have hu (x : ℝ) (hx : |x - b| ≤ 4 * r) : |2 * μ x - m b| ≤ P := by
    have hh := means N hN hj hb (x := x)
      (by linarith only [(abs_le.mp hx).1, hsmall])
      (by linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ (4 : ℝ) ^ j by positivity),
        hbound, hβ])
    apply le_of_mul_le_mul_left _ (show 0 < b * 4 ^ j by positivity)
    unfold P
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) hv.le)
  have hs : spread N b (4 * r) ≤ P := by
    rw [spread]
    exact max_le (hu _ (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hr₄]))
      (hu _ (by rw [add_sub_cancel_left, abs_of_pos hr₄]))
  intro z hz
  have hx : |z.re - b| ≤ ‖z - (b : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (z - (b : ℂ))
  have hg := growth N (show |z.re - b| ≤ 4 * r from hx.trans hz)
  have hZ := norm_complexPartition_le G (s := χ) H z
  rw [short, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.ofReal_re, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
    (Real.exp_pos _).le).trans (hg.trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul hs hx (abs_nonneg _) hP.le)) (sq_nonneg _)

end

end Aperanton.WilsonFrozen

namespace Aperanton.WilsonFrozen

set_option maxHeartbeats 1200000 in
-- Use both secants of the translated convex function with the same constants.
/-- At each evaluation point the local tilt removes the linear exponential term. -/
theorem derivative_window {b T P L U : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hp : 0 < P) (ht : 1 ≤ T) (hL : 0 ≤ L) (hu : 0 < U)
    (hr : 4 * (T / P) ≤ b) (hLr : L * (T / P) ^ 2 ≤ b * T)
    (hc : ∀ c : ℝ, ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (c * t) *
      (Real.exp (L * (b * Real.exp t - b)) * f (b * Real.exp t))))
    (hD : ∀ y : ℝ, |y-b| ≤ T / (16 * P) → 0 ≤ f y ∧ f y ≤ U * Real.exp (16 * P * |y-b|))
    {x s : ℝ} (hx : |x-b| ≤ T / (256 * P)) (hs : HasDerivAt f s x) :
    |s| ≤ 4096 * P * U * Real.exp (16 * P * |x-b|) := by
  have hT := zero_lt_one.trans_le ht
  have hxT := (le_div_iff₀ (show 0 < 256 * P by positivity)).mp hx
  have hx' : 256 * |x-b| ≤ T / P := by
    rw [le_div_iff₀ hp]
    linarith only [hxT]
  have hxb : b ≤ 2 * x := by linarith only [hx', hr, hb, neg_le_abs (x-b)]
  have hxp : 0 < x := by linarith only [hb, hxb]
  have hxP : 1 ≤ P * x := by
    have h : T / P ≤ x := by linarith only [hr, hxb, hxp]
    linarith only [(div_le_iff₀ hp).mp h, ht]
  let d := 1 / (128 * P * x)
  have hd : 0 < d := by unfold d; positivity
  have hdx : 128 * P * x * d = 1 := mul_div_cancel₀ _ (by positivity)
  have hd1 : d ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 128 * P * x by positivity)
    linarith only [hdx, hxP]
  have hLX : L * x * d ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hLr (sq_nonneg P)
    rw [mul_assoc L, ← mul_pow, div_mul_cancel₀ _ hp.ne'] at h
    have hLP : L ≤ b * P ^ 2 := by
      apply le_of_mul_le_mul_right _ hT
      linarith only [h, mul_le_mul_of_nonneg_left ht (mul_nonneg hL hT.le)]
    have hLx : L ≤ 2 * x * P ^ 2 :=
      hLP.trans (mul_le_mul_of_nonneg_right hxb (sq_nonneg P))
    have he : (128 * P * x * d) ^ 2 = 1 := by rw [hdx, one_pow]
    linarith only [he, mul_le_mul_of_nonneg_right hLx (mul_nonneg hxp.le (sq_nonneg d))]
  let g := fun t : ℝ ↦ Real.exp (L * x * (Real.exp t - 1 - t)) * f (x * Real.exp t)
  have hg : ConvexOn ℝ Set.univ g := by
    let r := Real.log (x / b)
    have hrx : b * Real.exp r = x := by
      unfold r
      rw [Real.exp_log (div_pos hxp hb), mul_div_cancel₀ _ hb.ne']
    have h := (hc (-(L * x))).translate_right r
    rw [Set.preimage_univ] at h
    refine (ConvexOn.smul (Real.exp_pos (L * x * r - L * (x - b))).le h).congr ?_
    intro t _
    simp only [smul_eq_mul, Function.comp_apply, g, Real.exp_add r t, ← mul_assoc, hrx]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hg' : HasDerivAt g (x * s) 0 := by
    have hf : HasDerivAt f s (x * Real.exp 0) := by simpa using hs
    have ha := (((Real.hasDerivAt_exp 0).sub_const 1).sub (hasDerivAt_id' (0 : ℝ))).const_mul
      (L * x)
    refine (ha.exp.mul (hf.comp 0 ((Real.hasDerivAt_exp 0).const_mul x))).congr_deriv ?_
    simp [mul_comm]
  have h0 : 0 ≤ g 0 := by
    have hxD : |x-b| ≤ T / (16 * P) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hxT, ht]
    simpa [g] using (hD x hxD).1
  have hedge (t : ℝ) (h : |t| = d) :
      g t ≤ 32 * U * Real.exp (16 * P * |x-b|) := by
    have ht1 := h.trans_le hd1
    have hxy : |x * Real.exp t - x| ≤ x * (2 * d) := by
      rw [← mul_sub_one, abs_mul, abs_of_pos hxp, ← h]
      exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le ht1) hxp.le
    have htri := (abs_sub_le (x * Real.exp t) x b).trans (add_le_add hxy (le_refl _))
    have hy : 16 * P * |x * Real.exp t - b| ≤ 1 / 4 + 16 * P * |x-b| := by
      linarith only [hdx, mul_le_mul_of_nonneg_left htri (show 0 ≤ 16 * P by positivity)]
    have hyD : |x * Real.exp t - b| ≤ T / (16 * P) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hy, hxT, ht]
    have hq := mul_le_mul_of_nonneg_left
      (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht1)).2 (mul_nonneg hL hxp.le)
    rw [show t ^ 2 = d ^ 2 by rw [← h, sq_abs]] at hq
    have he : Real.exp 2 ≤ 32 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      exact (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le (Real.exp_pos _).le
        (by norm_num)).trans (by norm_num)
    unfold g
    refine (mul_le_mul_of_nonneg_left (hD _ hyD).2 (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    calc
      _ ≤ U * Real.exp (2 + 16 * P * |x-b|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hq, hLX, hy])) hu.le
      _ = Real.exp 2 * U * Real.exp (16 * P * |x-b|) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hu.le) (Real.exp_pos _).le
  have hpos := hg.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hd hg'
  have hneg := hg.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) (neg_lt_zero.mpr hd) hg'
  rw [slope_def_field, sub_zero, le_div_iff₀ hd] at hpos
  rw [slope_def_field, zero_sub, neg_neg, div_le_iff₀ hd] at hneg
  have hsd : |s| * (x * d) ≤ 32 * U * Real.exp (16 * P * |x-b|) := by
    rw [← abs_of_pos (mul_pos hxp hd), ← abs_mul, abs_le]
    constructor
    · linarith only [hneg, h0, hedge (-d) ((abs_neg _).trans (abs_of_pos hd))]
    · linarith only [hpos, h0, hedge d (abs_of_pos hd)]
  have h := mul_le_mul_of_nonneg_left hsd (show 0 ≤ 128 * P by positivity)
  have eq : 128 * P * (|s| * (x * d)) = |s| := by
    calc
      _ = |s| * (128 * P * x * d) := by ring
      _ = _ := by rw [hdx, mul_one]
  linarith only [h, eq]

end Aperanton.WilsonFrozen

namespace Aperanton.WilsonFrozen

open Metric Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.WilsonEndDisc (centred numerator height)
open Aperanton.WilsonInterior (loss)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open private diameter real_value from Aperanton.SignedEnergyNearSpectralTies4D
open private entire_centred from Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open private second from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

noncomputable section
set_option autoImplicit false

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "Z" => wilsonPartition4D G χ
variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t (2 * N)
local notation "D" => fun b : ℝ ↦ centred N b (m b)

private theorem short_deriv {b T P : ℝ} (hp : 0 < P) (ht : 1 ≤ T)
    (h : ∀ z : ℂ, ‖z - (b : ℂ)‖ ≤ 4 * (T / P) →
      ‖short N b z‖ ≤ Z b H ^ 2 * Real.exp (P * ‖z - (b : ℂ)‖))
    {x : ℝ} (hx : |x - b| ≤ T / (256 * P)) :
    ‖deriv (short N b) (x : ℂ)‖ ≤ 3 * P * Z b H ^ 2 * Real.exp (16 * P * |x - b|) := by
  have hxp : |x - b| * (256 * P) ≤ T := (le_div_iff₀ (by positivity)).mp hx
  have hd (z : ℂ) (hz : z ∈ sphere (x : ℂ) (1 / P)) :
      ‖short N b z‖ ≤ Z b H ^ 2 * Real.exp (1 + 16 * P * |x - b|) := by
    have hm := dist_triangle z (x : ℂ) (b : ℂ)
    rw [mem_sphere.mp hz,dist_eq_norm,dist_eq_norm,← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hm
    have hh := mul_le_mul_of_nonneg_right hm hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hh
    have hw := mul_nonneg hp.le (abs_nonneg (x-b))
    have hy : ‖z - (b : ℂ)‖ ≤ 4 * (T / P) := by
      rw [← mul_div_assoc,le_div_iff₀ hp]
      linarith only [hh,hxp,ht,hw]
    exact (h z hy).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hh,hw])) (sq_nonneg _))
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (one_div_pos.mpr hp)
    (entire_short N b).diffContOnCl hd).trans ?_
  rw [Real.exp_add,one_div,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (show 0 ≤ Z b H ^ 2 * Real.exp (16 * P * |x - b|) * P by positivity)]

private theorem relative_deriv {b T P a L : ℝ}
    (hb : 0 < b) (hp : 0 < P) (ha : 0 < a) (ht : 1 ≤ T)
    (he : A b (2 * N) = a) (he' : Real.exp (-T) ≤ a) (hL : 0 ≤ L)
    (hr : 4 * (T / P) ≤ b) (hLr : L * (T / P) ^ 2 ≤ b * T)
    (hc : ∀ z ∈ closedBall (b : ℂ) (4 * (T / P)), ‖D b z‖ ≤ 2 * Z b H ^ 2 * Real.exp T)
    (hconv : ∀ c : ℝ, ConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (c * t) *
      (Real.exp (L * (b * Real.exp t - b)) * (D b ((b * Real.exp t : ℝ) : ℂ)).re)))
    {x : ℝ} (hx : |x - b| ≤ T / (256 * P)) :
    ‖deriv (D b) (x : ℂ)‖ ≤ 4096 * P * (Z b H ^ 2 * a) * Real.exp (16 * P * |x - b|) := by
  have hm := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  have h0 : (D b (b : ℂ)).re ≤ Z b H ^ 2 * a := by
    rw [(real_value N hb.le b).2,he,sub_self,mul_zero,Real.exp_zero,one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-a)]) hm.le
  have hreal (y : ℝ) (hy : |y - b| ≤ 4 * (T / P)) : ‖D b (y : ℂ)‖ = (D b (y : ℂ)).re :=
    (real_value N (by linarith only [hr,(abs_le.mp hy).1]) b).1
  have hD (y : ℝ) (hy : |y-b| ≤ T / (16 * P)) :
      0 ≤ (D b (y : ℂ)).re ∧ (D b (y : ℂ)).re ≤ Z b H ^ 2 * a * Real.exp (16 * P * |y-b|) := by
    have h₁ := div_le_div_of_nonneg_left (zero_le_one.trans ht) hp
      (show P ≤ 16 * P by linarith)
    have ht' : 0 ≤ T / P := div_nonneg (zero_le_one.trans ht) hp.le
    have hyl : |y-b| ≤ 4 * (T / P) := by linarith only [hy,h₁,ht']
    rw [← hreal y hyl]
    exact ⟨norm_nonneg _, diameter hb hp hm ht he' hL hr hLr hc hreal h0 hconv y hy⟩
  have hd := derivative_window (f := fun r : ℝ ↦ (D b (r : ℂ)).re)
    hb hp ht hL (mul_pos hm ha) hr hLr hconv hD hx
    ((entire_centred N b (m b) (x : ℂ)).hasDerivAt.real_of_complex)
  have hx' : 0 < x := by
    have h₁ := div_le_div_of_nonneg_left (zero_le_one.trans ht) hp
      (show P ≤ 256 * P by linarith)
    linarith only [hr,(abs_le.mp hx).1,h₁,hb]
  refine le_trans ?_ hd
  change ‖deriv (centred N b (m b)) (x : ℂ)‖ ≤ |(deriv (centred N b (m b)) (x : ℂ)).re|
  rw [WilsonInterior.first N hx' b,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]

private theorem split {b a : ℝ} (he : A b (2 * N) = a) :
    frozen N b = fun z ↦ (Real.exp a : ℂ) * D b z - ((Real.exp a : ℂ) - 1) * short N b z := by
  funext z
  dsimp only [frozen,centred,numerator,short]
  rw [he,Complex.ofReal_exp]
  ring

private theorem rel_bound {d h : ℂ} {a u : ℝ}
    (ha : 0 < a) (hu : a ≤ 1 / 40) (hp : 0 ≤ u)
    (hd : ‖d‖ ≤ 4096 * u * a) (hh : ‖h‖ ≤ 3 * u) :
    ‖(Real.exp a : ℂ) * d - ((Real.exp a : ℂ) - 1) * h‖ ≤ 16384 * u * a := by
  have h1 := OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul ha.le hu
  have h2 : Real.exp a ≤ 3 := by linarith
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha.le))]
  linarith only [mul_le_mul h2 hd (norm_nonneg _) (by norm_num),mul_le_mul h1 hh
    (norm_nonneg _) (by positivity),mul_nonneg hp ha.le]

private theorem on_disk {b a T P : ℝ} (hp : 0 < P) (ht : 1 ≤ T)
    (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hc : ∀ z ∈ closedBall (b : ℂ) (4 * (T / P)), ‖D b z‖ ≤ 2 * Z b H ^ 2 * Real.exp T)
    (hs : ∀ z : ℂ, ‖z - (b : ℂ)‖ ≤ 4 * (T / P) →
      ‖short N b z‖ ≤ Z b H ^ 2 * Real.exp (P * ‖z - (b : ℂ)‖))
    (z : ℂ) (hz : z ∈ closedBall (b : ℂ) (2 * (T / (256 * P)))) :
    ‖frozen N b z‖ ≤ 2 * (64 * Z b H ^ 2) * Real.exp T := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hl : ‖z - (b : ℂ)‖ ≤ T / P := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hz
    rw [le_div_iff₀ hp]
    linarith only [hz,ht]
  have hx : ‖z - (b : ℂ)‖ ≤ 4 * (T / P) := by linarith only [hl,norm_nonneg (z - (b:ℂ))]
  have hh := (hs z hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show P * ‖z - (b : ℂ)‖ ≤ T by rw [mul_comm]; exact (le_div_iff₀ hp).mp hl))
    (sq_nonneg _))
  have hd := hc z (by rwa [mem_closedBall,dist_eq_norm])
  have h1 := OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul ha.le hu
  have h2 : Real.exp a ≤ 3 := by linarith
  have h3 : Real.exp a - 1 ≤ 1 := by linarith
  rw [split N he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha.le))]
  linarith only [mul_le_mul h2 hd (norm_nonneg _) (by norm_num),
    mul_le_mul h3 hh (norm_nonneg _) (by norm_num),
    mul_nonneg (sq_nonneg (Z b H)) (Real.exp_pos T).le]

/-- Cancel before differentiation. The remaining signed second derivative
has an absolute bound with one power of the logarithmic loss. -/
theorem comparison (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N) {b a : ℝ}
    (hb : 2 * 64 ^ j ≤ b) (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hn : height a ≤ N) (hlim : b * 16 ^ j * height a ≤ (N : ℝ) ^ 4) :
    let P := 10 ^ 10 * (N : ℝ) ^ 4 / (b * 4 ^ j)
    ‖iteratedDeriv 2 (frozen N b) (b : ℂ)‖ ≤
      64 * Z b H ^ 2 * a * Real.exp 9 * (256 * P) ^ 2 * loss (height a) := by
  intro P
  let T := height a
  have ht : 1 ≤ T := by
    unfold T height
    linarith only [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]
  have he' : Real.exp (-T) ≤ a := by
    rw [← Real.le_log_iff_exp_le ha]
    unfold T height
    linarith
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hm := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  obtain ⟨L,hL,hL',hc⟩ := WilsonExterior.all_tilts N hb'
  obtain ⟨hP,hr,hr',hd⟩ := WilsonTieRadius.disk N hN hj hb ht hn hlim
  have hq : L * (T / P) ^ 2 ≤ b * T :=
    (mul_le_mul_of_nonneg_right hL' (sq_nonneg _)).trans hr'
  have hs := short_growth N hN hj hb ht hn hlim
  change 0 < P at hP
  refine second (P := 256 * P) (M := 64 * Z b H ^ 2) (by positivity) (by positivity)
    ha ht he' (entire_frozen N b)
    (on_disk N hP ht he ha hu hd hs) ?_
  intro x hx
  have hr₁ := relative_deriv N hb' hP ha ht he he' hL hr hq hd hc hx
  have hr₂ := short_deriv N hP ht hs hx
  have heq : deriv (frozen N b) x =
      (Real.exp a : ℂ) * deriv (D b) x - ((Real.exp a : ℂ) - 1) * deriv (short N b) x := by
    rw [split N he]
    exact ((((entire_centred N b (m b) x).hasDerivAt.const_mul (Real.exp a : ℂ))).sub
      ((entire_short N b x).hasDerivAt.const_mul ((Real.exp a : ℂ) - 1))).deriv
  rw [heq]
  let u := P * Z b H ^ 2 * Real.exp (16 * P * |x-b|)
  refine (rel_bound (u := u) ha hu (by unfold u; positivity)
    (hr₁.trans_eq (by unfold u; ring)) (hr₂.trans_eq (by unfold u; ring))).trans ?_
  unfold u
  have hh := Real.exp_le_exp.mpr
    (show 16 * P * |x - b| ≤ 256 * P * |x - b| from
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity))
  ring

/-- The slope square is retained. The estimate controls both signs of the
remaining curvature, with the sign of the slope unrestricted. -/
theorem signed (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N) {b a : ℝ}
    (hb : 2 * 64 ^ j ≤ b) (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hn : height a ≤ N) (hlim : b * 16 ^ j * height a ≤ (N : ℝ) ^ 4) :
    factor a * |weightedShift N b + slope N b ^ 2| ≤ 4194304 * Real.exp 9 *
      (10 ^ 10 * (N : ℝ) ^ 4 * a * Real.log a / (b * 4 ^ j)) ^ 2 * loss (height a) := by
  have h := (Complex.abs_re_le_norm _).trans (comparison N hN hj hb he ha hu hn hlim)
  rw [second_frozen N (lt_of_lt_of_le (by positivity) hb),abs_mul,
    abs_of_nonneg (sq_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (pow_pos
    (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ factor a from
    mul_nonneg ha.le (sq_nonneg _))).trans_eq ?_
  unfold factor
  ring

open private select_heat from Aperanton.SignedEnergyNearSpectralTies4D
open private high from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D
open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D

/-- A single numerical upper bound, with no choice of heat scale in the hypotheses.
The two tests concern the value of the defect alone at the given side and coupling. -/
theorem uniform (hN : 8 ≤ N) {β a : ℝ} (hb : 1 / 10 ≤ β)
    (he : A β (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (h₁ : ((N : ℝ) ^ 4 * a * |Real.log a| * Real.sqrt (loss (height a))) ^ 3 ≤ β ^ 4)
    (h₂ : (N : ℝ) ^ 9 < β ^ 5 →
      ((N : ℝ) ^ 4 * a * |Real.log a| * Real.sqrt (loss (height a))) ^ 2 * height a ≤
      β * (N : ℝ) ^ 4) :
    factor a * weightedShift N β ≤ 10 ^ 29 * Real.exp 9 := by
  have hp : 0 < β := by linarith
  have hf := weight_le ha (by linarith)
  have hf' : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  have ht : 1 ≤ height a := by
    unfold height
    linarith only [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]
  have hl : 1 ≤ loss (height a) := by
    unfold loss
    linarith only [Real.log_nonneg (show 1 ≤ 1 + height a by linarith)]
  have hl' := zero_le_one.trans hl
  have hl₁ : 1 ≤ Real.sqrt (loss (height a)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hl
  have hexp : 1 ≤ Real.exp 9 := Real.one_le_exp_iff.mpr (by norm_num)
  rcases le_total (N : ℝ) (height a) with hn|hn
  · have hh := high N hp he ha hu hn hN
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hf',hf,hexp]
  rcases le_total ((N : ℝ) ^ 3) β with hc|hc
  · have hh := WilsonRowVariation.cubic N (by omega) hc
    linarith only [mul_le_mul_of_nonneg_left hh hf',hf,hexp]
  let X := (N : ℝ) ^ 4 * a * |Real.log a| * Real.sqrt (loss (height a))
  rcases le_total β 2 with hs|hs
  · have hx : X ≤ 3 := by
      apply (pow_le_pow_iff_left₀ (by unfold X; positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
      change X ^ 3 ≤ _ at h₁
      linarith only [h₁, pow_le_pow_left₀ hp.le hs 4]
    have hh : |(N : ℝ) ^ 4 * a * Real.log a| ≤ 3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 4 * a)]
      exact (le_mul_of_one_le_right (by positivity) hl₁).trans hx
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    refine (WilsonCurvature.signed N hN hb he ha hu).trans (max_le ?_ ?_)
    · linarith only [hf,hexp]
    · linarith only [hsq,hexp]
  have hX : X ^ 2 * height a ≤ β * (N : ℝ) ^ 4 := by
    rcases lt_or_ge ((N : ℝ) ^ 9) (β ^ 5) with h|h
    · exact h₂ h
    have ht' := zero_le_one.trans ht
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    have hx : 0 ≤ X := by unfold X; positivity
    change X ^ 3 ≤ _ at h₁
    have hq := mul_le_mul (pow_le_pow_left₀ (pow_nonneg hx 3) h₁ 2)
      (pow_le_pow_left₀ ht' hn 3) (by positivity) (by positivity)
    linarith only [hq,mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ β ^ 3 * (N : ℝ) ^ 3)]
  obtain ⟨j,hj,hb',hlim,hx⟩ := select_heat N hs hc ht hn h₁ hX
  have hq := signed N (by omega) hj hb' he ha hu hn hlim
  refine (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg (slope N β))).trans (le_abs_self _)) hf').trans
    (hq.trans ?_)
  let R := 10 ^ 10 * (N : ℝ) ^ 4 * a * Real.log a / (β * 4 ^ j)
  have hh : |R * Real.sqrt (loss (height a))| ≤ 8 * 10 ^ 10 := by
    unfold R
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_div,
      abs_of_pos (by positivity : 0 < β * 4 ^ j), abs_mul,abs_of_nonneg
        (by positivity : 0 ≤ 10 ^ 10 * (N : ℝ) ^ 4 * a),div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [hx]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hl'] at hsq
  change 4194304 * Real.exp 9 * R ^ 2 * loss (height a) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hsq (Real.exp_pos 9).le, Real.exp_pos 9]

end
end Aperanton.WilsonFrozen

/-!
## The signed Wilson curvature above a smaller cold side

A cold side m at the same coupling gives exponential decay in N/m.
For N ≥ 320 m (1 + log N) and β ≥ 1/10 the signed estimate at side 2N therefore
has a universal numerical bound. On the fixed interval up to 0.1870267,
one cold side works at every coupling. A bound depending on that side
covers all N, including those below the separation threshold.
-/

namespace Aperanton.WilsonFrozen

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_le_half_rpow)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift continuous_shift signed_variance)
open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D (su2_window_1870267)
open Aperanton.WilsonSmallSlope (factor)
open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

private theorem cold {N m : ℕ} {β : ℝ} (hm : 0 < m) (hc : A β m ≤ 1 / 80)
    (hs : 16 * m ≤ N) :
    A β (2 * N) ≤ 1 / 40 ∧
      (0 < A β (2 * N) → (N : ℝ) ≤ 64 * m * (-Real.log (A β (2 * N)))) := by
  have h := forty_mul_swapDefect4D_le_half_rpow su2GaugeCarrier β hm hc
    (show 32 * m ≤ 2 * N by omega)
  have hu := h.trans (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨by linarith only [hu], ?_⟩
  intro ha
  have hh := Real.log_le_log ha
    ((show A β (2 * N) ≤ 40 * A β (2 * N) by linarith only [ha]).trans h)
  rw [Real.log_rpow (show (0:ℝ) < 1/2 by norm_num), one_div, Real.log_inv, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hh
  push_cast at hh
  linarith only [hh, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) N), Nat.cast_nonneg (α := ℝ) N]

private theorem cold_signed {N : ℕ} (hN : 8 ≤ N) {β B : ℝ} (hb : 1 / 10 ≤ β)
    (hu : A β (2 * N) ≤ 1 / 40)
    (h : 0 < A β (2 * N) →
      (N : ℝ) ^ 4 * A β (2 * N) * (-Real.log (A β (2 * N))) ≤ B) :
    factor (A β (2 * N)) * weightedShift N β ≤
      max (10 ^ 24) (3200153600 * B ^ 2) := by
  let _ : NeZero N := ⟨by omega⟩
  rcases (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg β (2 * N)).eq_or_lt with ha|ha
  · rw [← ha, factor, zero_mul, zero_mul]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 24) (le_max_left _ _)
  have hlog := Real.log_nonpos ha.le (show A β (2 * N) ≤ 1 by linarith only [hu])
  have hp := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4) ha.le)
      (neg_nonneg.mpr hlog)) (h ha) 2
  rw [mul_neg, neg_sq] at hp
  exact (WilsonCurvature.signed N hN hb rfl ha hu).trans
    (max_le_max (by linarith only [weight_le ha (show A β (2 * N) ≤ 1 by linarith only [hu])])
      (mul_le_mul_of_nonneg_left hp (by norm_num)))

/-- A single cold side at the same coupling suffices, even if the defect at 2N vanishes. -/
theorem separated {N m : ℕ} (hN : 8 ≤ N) {β : ℝ} (hb : 1 / 10 ≤ β) (hm : 0 < m)
    (hc : A β m ≤ 1 / 80) (hs : 320 * (m : ℝ) * (1 + Real.log N) ≤ N) :
    factor (A β (2 * N)) * weightedShift N β ≤ 10 ^ 24 := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hmn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Real.log_nonneg hn)
  have hs' : 16 * m ≤ N := by
    exact_mod_cast (show 16 * (m : ℝ) ≤ N by
      linarith only [hs, hmn, Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨hu,hl⟩ := cold hm hc hs'
  refine le_trans (cold_signed hN hb (B := 5) hu ?_) (by norm_num)
  intro ha
  let y := -Real.log (A β (2 * N))
  have hy : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos ha.le (by linarith only [hu]))
  have he : 4 * Real.log N - y ≤ -(y / 5) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
    unfold y
    linarith only [hs, hl ha, Nat.cast_nonneg (α := ℝ) m]
  have hid : (N : ℝ) ^ 4 * A β (2 * N) = Real.exp (4 * Real.log N - y) := by
    rw [show 4 * Real.log N - y = (↑(4 : ℕ) : ℝ) * Real.log N + Real.log (A β (2 * N))
      by unfold y; push_cast; ring, Real.exp_add, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le hn), Real.exp_log ha]
  rw [hid]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hy).trans ?_
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (y / 5)]

/-- A cold witness at the same coupling bounds the signed response on
every side from sixteen times that witness onward, including zero coupling. -/
theorem above_witness {N m : ℕ} {β : ℝ} (hm : 0 < m) (hc : A β m ≤ 1 / 80)
    (hs : 16 * m ≤ N) :
    factor (A β (2 * N)) * weightedShift N β ≤ 10 ^ 7 * (64 * (m : ℝ)) ^ 8 * 3628800 := by
  obtain ⟨_,hl⟩ := cold hm hc hs
  rcases (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg β (2 * N)).eq_or_lt with ha|ha
  · rw [← ha, factor, zero_mul, zero_mul]
    positivity
  have hv := ColdSublevelSuperExpSlopeAndFeynmanHellmann4D.defectCurvature_le_two_mul_fortyeight_sq
    SU2Group su2GaugeCarrier.continuous_wilsonPlaq (by positivity)
    (abs_charPlaq_le_dim SU2Group su2FundRep) β (2 * N)
  push_cast at hv
  have hq : weightedShift N β ≤ 10 ^ 7 * (N : ℝ) ^ 8 := by
    rw [signed_variance]
    change Klitys.defectCurvature su2GaugeCarrier.wilsonPlaq β (2 * N) ≤ _
    linarith only [hv, show 0 ≤ (N : ℝ) ^ 8 by positivity]
  let y := -Real.log (A β (2 * N))
  have hy : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos ha.le
    ((cold hm hc hs).1.trans (by norm_num)))
  have hpow : y ^ 10 * A β (2 * N) ≤ 3628800 := by
    have h := Real.pow_div_factorial_le_exp y hy 10
    rw [show Real.exp y = (A β (2 * N))⁻¹ by
      unfold y; rw [Real.exp_neg, Real.exp_log ha], ← one_div,
        div_le_div_iff₀ (by norm_num) ha] at h
    norm_num at h
    exact h
  have hl' : (N : ℝ) ≤ 64 * (m : ℝ) * y := hl ha
  have hf : factor (A β (2 * N)) = A β (2 * N) * y ^ 2 := by rw [factor,show y =
    -Real.log (A β (2 * N)) from rfl,neg_sq]
  rw [hf]
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
  calc
    _ ≤ A β (2 * N) * y ^ 2 * (10 ^ 7 * (64 * (m : ℝ) * y) ^ 8) := by
      gcongr
    _ = 10 ^ 7 * (64 * (m : ℝ)) ^ 8 * (y ^ 10 * A β (2 * N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem majorant {a : ℝ} (ha : 0 ≤ a) : factor a ≤ 1 + a ^ 3 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h, factor]
    norm_num
  rcases le_total a 1 with hu|hu
  · exact (weight_le h hu).trans (le_add_of_nonneg_right (by positivity))
  have hs := pow_le_pow_left₀ (Real.log_nonneg hu)
    ((Real.log_le_sub_one_of_pos h).trans (show a - 1 ≤ a by linarith)) 2
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left hs ha]

private theorem bounded {K : Set ℝ} (hK : IsCompact K) (M : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, N ≤ M → ∀ β ∈ K,
      factor (A β (2 * N)) * weightedShift N β ≤ C := by
  have each (N : ℕ) : ∃ C : ℝ, ∀ β ∈ K,
      factor (A β (2 * N)) * weightedShift N β ≤ C := by
    have hc : Continuous (fun β : ℝ ↦ (1 + A β (2 * N) ^ 3) * |weightedShift N β|) :=
      (continuous_const.add ((Psychrotes.carrier_defect_continuous su2GaugeCarrier
        (2 * N)).pow 3)).mul (continuous_shift N).abs
    obtain ⟨C,hC⟩ := (hK.image hc).bddAbove
    refine ⟨C, fun β hβ ↦ ?_⟩
    have ha := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg β (2 * N)
    refine le_trans ?_ (hC (Set.mem_image_of_mem _ hβ))
    exact (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg ha (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right
        (majorant ha) (abs_nonneg _))
  induction M with
  | zero =>
    obtain ⟨C,hC⟩ := each 0
    refine ⟨C, fun N hN ↦ ?_⟩
    rw [show N = 0 by omega]
    exact hC
  | succ M ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := each (M + 1)
    refine ⟨max C D, fun N hN β hβ ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hN with h|h
    · subst N
      exact (hD β hβ).trans (le_max_right _ _)
    exact (hC N (by omega) β hβ).trans (le_max_left _ _)

/-- The bound on each compact set of cold couplings includes all finite sides. -/
theorem compact {K : Set ℝ} (hK : IsCompact K)
    (h : K ⊆ Psychrotes.coldSet su2GaugeCarrier) :
    ∃ C : ℝ, ∀ N : ℕ, ∀ β ∈ K, factor (A β (2 * N)) * weightedShift N β ≤ C := by
  obtain ⟨m,hm,hc⟩ := UnboundedColdDichotomy.uniform_side_of_isCompact su2GaugeCarrier hK h
  obtain ⟨C,hC⟩ := bounded hK (16 * m)
  refine ⟨max C (10 ^ 7 * (64 * (m : ℝ)) ^ 8 * 3628800), fun N β hb ↦ ?_⟩
  rcases le_total N (16 * m) with hs|hs
  · exact (hC N hs β hb).trans (le_max_left _ _)
  exact (above_witness hm ((hc β hb m le_rfl).trans (by norm_num)) hs).trans (le_max_right _ _)

/-- A common upper bound on every side throughout the stated interval,
including a vanishing defect. -/
theorem window :
    ∃ C : ℝ, ∀ N : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ 1870267 / 10000000 →
      factor (A β (2 * N)) * weightedShift N β ≤ C := by
  obtain ⟨M,hM⟩ := su2_window_1870267
  have h : Set.Icc (0 : ℝ) (1870267 / 10000000) ⊆ Psychrotes.coldSet su2GaugeCarrier :=
    fun β hb ↦ ⟨M + 1, Nat.succ_pos M, hM _ (Nat.le_succ _) β hb.1 hb.2⟩
  obtain ⟨C,hC⟩ := compact isCompact_Icc h
  exact ⟨C, fun N β hb hb' ↦ hC N β ⟨hb,hb'⟩⟩

end
end Aperanton.WilsonFrozen
