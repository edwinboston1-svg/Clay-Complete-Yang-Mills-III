/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExclusionOfHalfBoxVarianceSpikesOnTheWilsonTestInterval4D

/-!
# An interior estimate for the signed Wilson covariance

Keep the difference of the two totals through the second derivative.
The central coupling is an interior point. A logarithmic weight on
each half disc absorbs a linear exponential allowance on the real
diameter. The resulting loss in the derivative is logarithmic in the
height T = 1 - log a. The power of the side remains explicit.
-/

namespace Aperanton.WilsonInterior

open Set Metric Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.WilsonEndDisc (height backward centred second_dominates spread)
open private centred_disk entire_centred growth real_num full_deriv p_deriv totals from
  Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open Aperanton.Klitys (meanActionFull carrier_meanActionFull_nonneg carrier_meanActionFull_le)
open Aperanton.SameBoxPowerBoundForTheRisingWilsonSlope4D (su2_slope)
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (neg_le_defectSlope_of_half_box)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (card_link3D_and_plaquette3D_slice4)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)

noncomputable section
set_option autoImplicit false

def loss (T : ℝ) := 5 + Real.log (1 + T)

private def weight (T : ℝ) (u : ℂ) :=
  u * (Complex.log (1 + u) - ((1 + Real.log (1 + T) : ℝ) : ℂ))

private theorem weight_re (T : ℝ) (u : ℂ) :
    (weight T u).re =
      u.re * (Real.log ‖1 + u‖ - (1 + Real.log (1 + T))) -
        |u.im| * |Complex.arg (1 + u)| := by
  simp only [weight,Complex.mul_re,Complex.sub_re,Complex.log_re,Complex.ofReal_re,
    Complex.sub_im,Complex.log_im,Complex.ofReal_im,sub_zero]
  rw [← abs_mul,abs_of_nonneg]
  rcases le_or_gt 0 u.im with h|h
  · exact mul_nonneg h (Complex.arg_nonneg_iff.mpr (by simpa using h))
  exact mul_nonneg_of_nonpos_of_nonpos h.le (Complex.arg_neg_iff.mpr (by simpa using h)).le

private theorem scale_weight {T : ℝ} (_ht : 1 ≤ T) {u : ℂ} (hu : 0 ≤ u.re)
    (hn : ‖u‖ ≤ T) :
    ‖u‖ ^ 2 ≤ -(1 + ‖u‖) * (weight T u).re := by
  have h1 : 1 ≤ ‖1 + u‖ := by
    have h := Complex.re_le_norm (1 + u)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have h2 : ‖1 + u‖ ≤ 1 + ‖u‖ := by simpa using norm_add_le (1:ℂ) u
  have hl := Real.log_le_log (zero_lt_one.trans_le h1) (h2.trans (by linarith : 1 + ‖u‖ ≤ 1 + T))
  have hi : |u.im| ≤ (1 + ‖u‖) * |Complex.arg (1 + u)| := by
    have hb := congrArg (fun x : ℝ ↦ |x|) (Complex.norm_mul_sin_arg (1 + u)).symm
    simp only [Complex.add_im,Complex.one_im,zero_add,abs_mul,abs_norm] at hb
    exact hb.le.trans (mul_le_mul h2 Real.abs_sin_le_abs (abs_nonneg _) (by positivity))
  have hr := mul_le_mul_of_nonneg_left hl hu
  have hx := mul_le_mul_of_nonneg_left (Complex.re_le_norm u) hu
  have hy := mul_le_mul_of_nonneg_left hi (abs_nonneg u.im)
  rw [← sq, sq_abs] at hy
  rw [weight_re]
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 + ‖u‖),
    hx,hy,Complex.sq_norm_sub_sq_re u,hu]

private theorem small_weight {T : ℝ} (ht : 1 ≤ T) {u : ℂ} (hu : 0 ≤ u.re)
    (hn : ‖u‖ ≤ 1 / loss T) : -1 ≤ (weight T u).re := by
  have h0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hl : 0 < loss T := by unfold loss; linarith
  have h1 : 1 ≤ ‖1 + u‖ := by
    have h := Complex.re_le_norm (1 + u)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have h2 := mul_le_mul (Complex.abs_im_le_norm u)
    ((Complex.abs_arg_le_pi (1 + u)).trans Real.pi_lt_four.le) (abs_nonneg _) (norm_nonneg u)
  have h3 := mul_le_mul_of_nonneg_right (Complex.re_le_norm u) (show
    0 ≤ 1 + Real.log (1 + T) by linarith)
  have h4 := (le_div_iff₀ hl).mp hn
  unfold loss at h4
  rw [weight_re]
  linarith only [h2,h3,h4,mul_nonneg hu (Real.log_nonneg h1)]

private theorem arc {T : ℝ} (ht : 1 ≤ T) {u : ℂ} (hu : 0 ≤ u.re) (hn : ‖u‖ = T) :
    8 * (weight T u).re ≤ -3 * T := by
  have h := scale_weight ht hu hn.le
  rw [hn] at h
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 + T)
  nlinarith only [h,ht]

private theorem line {T : ℝ} (ht : 1 ≤ T) {u : ℂ} (hu : 0 ≤ u.re) (hn : ‖u‖ ≤ T) :
    ‖u‖ + 8 * (weight T u).re ≤ 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + ‖u‖)
  linarith only [scale_weight ht hu hn,sq_nonneg ‖u‖]

private theorem loss_ge {T : ℝ} (ht : 1 ≤ T) : 1 ≤ loss T := by
  unfold loss
  linarith only [Real.log_nonneg (by linarith : 1 ≤ 1 + T)]

private theorem barrier {f : ℂ → ℂ} {M a T : ℝ} (hM : 0 < M) (ha : 0 < a)
    (ht : 1 ≤ T) (he : Real.exp (-T) ≤ a)
    (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ 2 * M * Real.exp T)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im = 0 → ‖f z‖ ≤ M * a * Real.exp (T * ‖z‖))
    (w : ℂ) (hw : ‖w‖ ≤ 1 / (T * loss T)) :
    ‖f w‖ ≤ M * a * Real.exp 9 := by
  have hT := zero_lt_one.trans_le ht
  obtain ⟨s,hs,hw'⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ s * w.im := by
    rcases le_total 0 w.im with h|h
    · exact ⟨1,abs_one,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  let u := fun z : ℂ ↦ -(T:ℂ) * s * Complex.I * z
  have hu (z : ℂ) : ‖u z‖ = T * ‖z‖ := by
    simp [u,Complex.norm_real,abs_of_pos hT,hs]
  have hr (z : ℂ) : (u z).re = T * (s * z.im) := by simp [u]; ring
  let U := closedBall (0:ℂ) 1 ∩ ((fun z ↦ (u z).re) ⁻¹' Ici 0)
  have hp : Continuous fun z ↦ (u z).re := by unfold u; fun_prop
  have hU : IsClosed U := isClosed_closedBall.inter (isClosed_Ici.preimage hp)
  let g := fun z : ℂ ↦ f z * Complex.exp (8 * weight T (u z))
  have hg (z : ℂ) : ‖g z‖ = ‖f z‖ * Real.exp (8 * (weight T (u z)).re) := by
    simp [g,Complex.norm_exp,Complex.mul_re]
  have hu' : Differentiable ℂ u := by unfold u; fun_prop
  have hl : DifferentiableOn ℂ (fun z ↦ Complex.log (1 + u z)) U := by
    apply DifferentiableOn.clog ((differentiableOn_const _).add hu'.differentiableOn)
    intro z hz
    have h : 0 ≤ (u z).re := hz.2
    exact Or.inl (by simp; linarith)
  have hdiff : DifferentiableOn ℂ g U := by
    exact hf.differentiableOn.mul ((differentiableOn_const _).mul
      (hu'.differentiableOn.mul (hl.sub (differentiableOn_const _)))).cexp
  have hbd (z : ℂ) (hz : z ∈ frontier U) : ‖g z‖ ≤ M * a * Real.exp 1 := by
    have hzu := hU.frontier_subset hz
    have hz1 := mem_closedBall_zero_iff.mp hzu.1
    have hz0 : 0 ≤ (u z).re := hzu.2
    rw [hg]
    rcases frontier_inter_subset _ _ hz with h | h
    · have h1 := h.1
      rw [frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right] at h1
      have ha' := arc ht hz0 (by rw [hu,h1,mul_one])
      have h2 : 2 ≤ Real.exp T := by linarith only [Real.add_one_le_exp T,ht]
      calc
        _ ≤ Real.exp T * M * Real.exp T * Real.exp (8 * (weight T (u z)).re) :=
          mul_le_mul_of_nonneg_right ((hb z hz1).trans
            (by gcongr)) (Real.exp_pos _).le
        _ = M * Real.exp (T + T + 8 * (weight T (u z)).re) := by
          rw [Real.exp_add,Real.exp_add]
          ring
        _ ≤ M * Real.exp (-T) := by gcongr; linarith only [ha']
        _ ≤ M * a * Real.exp 1 := (mul_le_mul_of_nonneg_left he hM.le).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num)))
    · have hi := hp.frontier_preimage_subset (Ici 0) h.2
      rw [frontier_Ici] at hi
      have hi' : z.im = 0 := by
        have h1 : (u z).re = 0 := hi
        rw [hr] at h1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hT.ne')).resolve_left
          (by intro h0; simp [h0] at hs)
      have hs' := line ht hz0 (by rw [hu]; exact mul_le_of_le_one_right hT.le hz1)
      rw [hu] at hs'
      refine (mul_le_mul_of_nonneg_right (hd z hz1 hi') (Real.exp_pos _).le).trans ?_
      rw [mul_assoc (M * a),← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs') (by positivity)
  have hw1 := hw.trans (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le ht (loss_ge ht)))
  have hw0 : 0 ≤ (u w).re := by rw [hr]; exact mul_nonneg hT.le hw'
  have hc : DiffContOnCl ℂ g U :=
    ⟨hdiff,by rw [hU.closure_eq]; exact hdiff.continuousOn⟩
  have hwU : w ∈ U := ⟨mem_closedBall_zero_iff.mpr hw1,hw0⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset inter_subset_left) hc hbd (subset_closure hwU)
  have hw2 : ‖u w‖ ≤ 1 / loss T := by
    rw [hu,mul_comm,← le_div_iff₀ hT,div_div]
    simpa [mul_comm] using hw
  have hlow := small_weight ht hw0 hw2
  rw [hg] at h
  apply le_of_mul_le_mul_right _ (Real.exp_pos (8 * (weight T (u w)).re))
  rw [mul_assoc (M * a), ← Real.exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

/-- A Cauchy estimate applied to the first derivative of a single analytic
function. The real bound has linear exponential growth in both directions. -/
private theorem second {F : ℂ → ℂ} {b T P M a : ℝ}
    (hp : 0 < P) (hm : 0 < M) (ha : 0 < a) (ht : 1 ≤ T) (he : Real.exp (-T) ≤ a)
    (hf : Differentiable ℂ F)
    (hc : ∀ z ∈ closedBall (b : ℂ) (2 * (T / P)), ‖F z‖ ≤ 2 * M * Real.exp T)
    (hr : ∀ x : ℝ, |x - b| ≤ T / P →
      ‖deriv F (x : ℂ)‖ ≤ P * M * a * Real.exp (P * |x - b|)) :
    ‖iteratedDeriv 2 F (b : ℂ)‖ ≤ M * a * Real.exp 9 * P ^ 2 * loss T := by
  have hT := zero_lt_one.trans_le ht
  have hL := zero_lt_one.trans_le (loss_ge ht)
  let r := T / P
  have hR : 0 < r := div_pos hT hp
  let φ := fun z : ℂ ↦ (b : ℂ) + (r : ℂ) * z
  have hφ : Differentiable ℂ φ := by unfold φ; fun_prop
  have h1 (z : ℂ) : dist (φ z) (b : ℂ) = r * ‖z‖ := by
    rw [dist_eq_norm]
    simp [φ,Complex.norm_real,abs_of_pos hR]
  have hd : Differentiable ℂ (deriv F) := fun x ↦
    (hf.analyticAt x).deriv.differentiableAt
  have hm' := mul_pos hp hm
  have hh (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖(deriv F ∘ φ) z‖ ≤ 2 * (P * M) * Real.exp T := by
    have hbound (w : ℂ) (hw : w ∈ sphere (φ z) r) : ‖F w‖ ≤ 2 * M * Real.exp T := by
      apply hc
      rw [mem_closedBall]
      refine (dist_triangle w (φ z) (b : ℂ)).trans ?_
      rw [mem_sphere.mp hw,h1]
      change r + r * ‖z‖ ≤ 2 * r
      linarith only [mul_le_of_le_one_right hR.le hz]
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hf.diffContOnCl hbound).trans ?_
    rw [div_le_iff₀ hR]
    unfold r
    field_simp
    linarith
  have hj (z : ℂ) (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
      ‖(deriv F ∘ φ) z‖ ≤ P * M * a * Real.exp (T * ‖z‖) := by
    have hz' : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    have hφ' : ((b + r * z.re : ℝ) : ℂ) = φ z := by
      rw [Complex.ofReal_add,Complex.ofReal_mul,hz']
    have heq : |b + r * z.re - b| = r * ‖z‖ := by
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hR,← Real.norm_eq_abs,
        ← Complex.norm_real,hz']
    rw [Function.comp_apply,← hφ']
    refine (hr _ (heq.trans_le (mul_le_of_le_one_right hR.le hz))).trans_eq ?_
    rw [heq,← mul_assoc P r,show P * r = T by unfold r; field_simp]
  have hb (z : ℂ) (hz : z ∈ sphere (b : ℂ) (1 / (P * loss T))) :
      ‖deriv F z‖ ≤ P * M * a * Real.exp 9 := by
    let w := (z - b) / (r : ℂ)
    have hw : ‖w‖ ≤ 1 / (T * loss T) := by
      unfold w
      rw [norm_div,← dist_eq_norm,mem_sphere.mp hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
      unfold r
      exact le_of_eq (by field_simp)
    have heq : φ w = z := by
      unfold φ w
      rw [mul_div_cancel₀ _ (by exact_mod_cast hR.ne' : (r : ℂ) ≠ 0),add_sub_cancel]
    have h := barrier hm' ha ht he (hd.comp hφ) hh hj w hw
    rwa [Function.comp_apply, heq] at h
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    hd.diffContOnCl hb).trans_eq ?_
  rw [one_div,div_inv_eq_mul]
  ring

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "Z" => wilsonPartition4D G χ
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "S" => slope N
local notation "m" => fun t : ℝ ↦ meanActionFull χ t (2 * N)
local notation "P" => (131072 * (N : ℝ)^4)

/-- On the real line the derivative of the centred difference involves
the mean shift S and the change of the full mean times the defect.
No separate absolute derivative of a partition function occurs. -/
theorem first {x : ℝ} (hx : 0 < x) (b : ℝ) :
    deriv (centred N b (m b)) (x : ℂ) =
      ((Real.exp (m b * (b - x)) * Z x H ^ 2 *
        (S x + (m x - m b) * (1 - Real.exp (-A x (2 * N)))) : ℝ) : ℂ) := by
  let f := fun t : ℝ ↦ Real.exp (m b * (b - t)) * Z t F * (Real.exp (A t (2 * N)) - 1)
  have he : (fun t : ℝ ↦ (f t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ centred N b (m b) t := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [centred,real_num,← Complex.ofReal_sub,← Complex.ofReal_mul,
      ← Complex.ofReal_exp,← Complex.ofReal_mul,← totals N ht.le]
    unfold f
    congr 1
    ring
  have hd : HasDerivAt f (Real.exp (m b * (b - x)) * Z x H ^ 2 *
      (S x + (m x - m b) * (1 - Real.exp (-A x (2 * N))))) x := by
    refine (((((hasDerivAt_id' x).const_sub b).const_mul (m b)).exp.mul
      (full_deriv N x)).mul (p_deriv N hx)).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [← totals N hx.le,Real.exp_neg]
    field_simp
    ring
  exact ((entire_centred N b (m b) (x : ℂ)).hasDerivAt.comp_ofReal).unique
    (hd.ofReal_comp.congr_of_eventuallyEq he.symm)

omit [NeZero N] in
private theorem mean {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ m x ∧ m x ≤ 3072 * (N : ℝ)^4 := by
  refine ⟨carrier_meanActionFull_nonneg su2GaugeCarrier hx _,?_⟩
  have h := carrier_meanActionFull_le su2GaugeCarrier x (2 * N)
  push_cast at h
  linarith only [h]

private theorem mean_window {b r : ℝ} (hr : 0 ≤ r) (hrb : r < b) :
    spread N b r ≤ 3072 * (N : ℝ)^4 := by
  have hb := mean N (hr.trans hrb.le)
  have h (x : ℝ) (hx : 0 ≤ x) :
      |2 * ymExpect4D G χ x H (Klitys.plaqSum χ) - m b| ≤ 3072 * (N : ℝ)^4 := by
    have h0 := Klitys.carrier_meanActionHalf_nonneg su2GaugeCarrier hx (2 * N)
    have h1 := Klitys.carrier_meanActionHalf_le su2GaugeCarrier x (2 * N)
    rw [Klitys.meanActionHalf_of_pos _ _ (NeZero.pos (2 * N))] at h0 h1
    push_cast at h1
    exact abs_le.mpr (by constructor <;> linarith only [hb.1,hb.2,h0,h1])
  exact max_le (h _ (sub_nonneg.mpr hrb.le)) (h _ (by linarith))

private theorem lower_slope {x : ℝ} (hx : 0 < x) :
    -(7680 * (N : ℝ)^4 * (Real.exp (A x (2 * N)) - 1)) ≤ S x := by
  have h := neg_le_defectSlope_of_half_box G su2FundRep hx N
  obtain ⟨h₁,h₂⟩ := card_link3D_and_plaquette3D_slice4 N
  rw [Fintype.card_sum,h₁,h₂] at h
  push_cast at h
  rw [show 4 * (N : ℝ) * (2 * 2 + 1) * (192 * (N : ℝ)^3 + 192 * (N : ℝ)^3) =
    7680 * (N : ℝ)^4 by ring] at h
  exact h

/-- Both displacements are compared with the central level. On the
left use the loss of purity. On the right use the last-return bound. -/
private theorem purity {b a x : ℝ} (hb : 0 < b) (hx : 0 < x) (ha : 0 < a)
    (he : A b (2 * N) = a) (hn : height a ≤ N) :
    1 - Real.exp (-A x (2 * N)) ≤ a * Real.exp (30720 * (N : ℝ)^4 * |x - b|) := by
  rcases le_total b x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (show 1 - Real.exp (-A x (2 * N)) ≤ A x (2 * N) by
      linarith only [Real.add_one_le_exp (-A x (2 * N))]).trans
      (WilsonTestInterval.forward N hb h he ha hn)
  have hh := backward N hx h
  rw [he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num) (by positivity)) (sub_nonneg.mpr h)

private theorem slope_local {x a d : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hn : height a ≤ N) (had : a ≤ d) (hd : d ≤ 1 / 2)
    (hy : 1 - Real.exp (-A x (2 * N)) ≤ d) :
    |S x| ≤ 61440 * (N : ℝ)^4 * d := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hN' : 0 < (N : ℝ) := by linarith
  have hp := ha.trans_le had
  have he : Real.exp (A x (2 * N)) - 1 ≤ 2 * d := by
    have hl : 1 / 2 ≤ Real.exp (-A x (2 * N)) := by linarith only [hd,hy]
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-A x (2 * N)))
    rw [sub_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    linarith only [hy,mul_le_mul_of_nonneg_left hl hp.le]
  refine abs_le.mpr ⟨le_trans ?_ (lower_slope N hx),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N : ℝ)^4),
      mul_pos (pow_pos hN' 4) hp]
  have hz : 0 ≤ A x (2 * N) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  rcases hz.eq_or_lt with hz|hz
  · have hh := (WiderColdInterval.wilson_slope_and_sqrt su2GaugeCarrier
      (NeZero.pos (2 * N))).1 x hx.le
    rw [← hz,Real.sqrt_zero,mul_zero] at hh
    exact ((le_abs_self _).trans hh).trans (by positivity)
  have hb : A x (2 * N) ≤ 2 * d := by linarith only [he,Real.add_one_le_exp (A x (2 * N))]
  have hc : 0 ≤ 1 - (↑(2 * N) : ℝ)⁻¹ := by
    push_cast
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hv := Real.rpow_le_rpow hz.le hb hc
  have hr : 1 / 2 ≤ (2 * d) ^ (↑(2 * N) : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (by positivity),
      ← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/2),one_div,Real.log_inv,← div_eq_mul_inv]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    unfold height at hn
    linarith only [Real.log_le_log ha (show a ≤ 2 * d by linarith),hn,
      mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hN'.le]
  have hu : (2 * d) ^ (1 - (↑(2 * N) : ℝ)⁻¹) ≤ 4 * d := by
    rw [Real.rpow_sub (by positivity),Real.rpow_one,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr hp.le]
  exact (su2_slope N hx hz).trans ((mul_le_mul_of_nonneg_left
    (hv.trans hu) (by positivity)).trans_eq (by ring))

private theorem diameter {b a x : ℝ} (hb : 1 / 10 ≤ b) (ha : 0 < a)
    (he : A b (2 * N) = a) (ht : 4 ≤ height a) (hn : height a ≤ N)
    (hx : |x - b| ≤ height a / P) :
    ‖deriv (centred N b (m b)) (x : ℂ)‖ ≤
      P * Z b H ^ 2 * a * Real.exp (P * |x - b|) := by
  let r := height a / P
  let d := a * Real.exp (30720 * (N : ℝ)^4 * |x - b|)
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht' : 0 < height a := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have h4 : (N : ℝ) ≤ (N : ℝ)^4 := by
    simpa using pow_le_pow_right₀ hN (show 1 ≤ 4 by decide)
  have hrb : r < b := by
    unfold r
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hn,h4,ht,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (N : ℝ)^4)]
  have hx' : 0 < x := by linarith only [(abs_le.mp hx).1,hrb]
  have had : a ≤ d := le_mul_of_one_le_right ha.le (Real.one_le_exp (by positivity))
  have hd : d ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < P)).mp hx
    unfold d
    rw [← Real.log_le_log_iff (by positivity) (by norm_num),Real.log_mul ha.ne'
      (Real.exp_pos _).ne',Real.log_exp,one_div,Real.log_inv]
    unfold height at h1 ht
    linarith only [ht,h1,Real.log_le_sub_one_of_pos two_pos]
  have hy := purity N (by linarith) hx' ha he hn
  have hS := slope_local N hx' ha hn had hd hy
  have hμ : |m x - m b| ≤ 3072 * (N : ℝ)^4 := by
    obtain ⟨hx0,hx1⟩ := mean N hx'.le
    obtain ⟨hb0,hb1⟩ := mean N (by linarith : 0 ≤ b)
    exact abs_le.mpr (by constructor <;> linarith)
  have hy0 : 0 ≤ 1 - Real.exp (-A x (2 * N)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  have hsm : |S x + (m x - m b) * (1 - Real.exp (-A x (2 * N)))| ≤ P * d := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hy0]
    have h := mul_le_mul hμ hy hy0 (by positivity)
    change _ ≤ 3072 * (N : ℝ)^4 * d at h
    linarith only [hS,h,mul_nonneg (by positivity : 0 ≤ (N : ℝ)^4) (ha.le.trans had)]
  rw [first N hx',Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ Real.exp (m b * (b - x)) * Z x H ^ 2)]
  have hg := growth N hx
  refine (mul_le_mul hg hsm (abs_nonneg _) (by positivity)).trans ?_
  unfold d
  calc
    _ = P * Z b H ^ 2 * a * Real.exp
        (spread N b r * |x - b| + 30720 * (N : ℝ)^4 * |x - b|) := by
      rw [Real.exp_add]
      unfold r
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right (mean_window N hr.le hrb) (abs_nonneg (x-b)),
        mul_nonneg (by positivity : 0 ≤ (N : ℝ)^4) (abs_nonneg (x-b))]

/-- Signed comparison on the full small-defect range 4 ≤ T ≤ N.
The estimate is independent of the sign of the first derivative. -/
theorem interior {b a : ℝ} (hb : 1 / 10 ≤ b) (he : A b (2 * N) = a)
    (ha : 0 < a) (ht : 4 ≤ height a) (hn : height a ≤ N) :
    weightedShift N b ≤ a * Real.exp 9 * P ^ 2 * loss (height a) := by
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht' : 0 < height a := by linarith
  have hp : 0 < P := by positivity
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have h4 : (N : ℝ) ≤ (N : ℝ)^4 := by
    simpa using pow_le_pow_right₀ hN (show 1 ≤ 4 by decide)
  have hr : 0 ≤ 2 * (height a / P) := by positivity
  have hrb : 2 * (height a / P) < b := by
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith only [hn,h4,ht,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (N : ℝ)^4)]
  have hm : spread N b (2 * (height a / P)) * (2 * (height a / P)) ≤ height a := by
    refine (mul_le_mul_of_nonneg_right (mean_window N hr hrb) hr).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_nonneg (by positivity : 0 ≤ (N : ℝ)^4) ht'.le]
  have hz := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  have he' : Real.exp (-height a) ≤ a := by
    rw [← Real.le_log_iff_exp_le ha,height]
    linarith
  have hu := second hp hz ha (by linarith : 1 ≤ height a) he'
    (entire_centred N b (m b)) (centred_disk N hrb hm)
    (fun x hx ↦ diameter N hb ha he ht hn hx)
  have hd := @second_dominates N _ b (m b) (by linarith : 0 < b) (by simp)
  apply le_of_mul_le_mul_left _ hz
  refine (hd.trans ((Complex.re_le_norm _).trans hu)).trans_eq ?_
  ring

private theorem high {b a : ℝ} (hb : 0 < b) (he : A b (2 * N) = a)
    (ha : 0 < a) (hu : a ≤ 1 / 40) (hn : (N : ℝ) ≤ height a) (hN : 8 ≤ N) :
    |weightedShift N b| ≤ 10 ^ 24 := by
  have nt : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : 0 < height a := by linarith
  have hx : A b (2 * N) < Real.log 2 := by linarith only [he,hu,Real.log_two_gt_d9]
  have h := SameSideWilsonCurvature4D.abs_upper N (by omega) hb hx
  rw [he] at h
  have hr : Real.exp a - 1 ≤ Real.exp (-(height a / 2)) := by
    refine (OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul ha.le hu).trans ?_
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul two_pos.ne' ha.ne']
    unfold height at hn ⊢
    linarith only [hn,nt,Real.log_le_sub_one_of_pos two_pos]
  have hp : (Real.exp a - 1) ^ (((N : ℝ) - 4) / (2 * (N : ℝ))) ≤
      Real.exp (-(height a / 8)) := by
    refine (Real.rpow_le_rpow (sub_nonneg.mpr (Real.one_le_exp ha.le)) hr
      (div_nonneg (by linarith) (by positivity))).trans ?_
    rw [← Real.exp_mul,Real.exp_le_exp]
    have hq : 1 / 4 ≤ ((N : ℝ) - 4) / (2 * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith only [mul_le_mul_of_nonneg_left hq ht.le]
  have he8 : (N : ℝ)^8 * Real.exp (-(height a / 8)) ≤ 8 ^ 8 * 40320 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h8 := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ height a / 8) 8
    norm_num at h8
    linarith only [h8,pow_le_pow_left₀ (by positivity) hn 8]
  refine h.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
  linarith only [he8,mul_le_mul_of_nonneg_right (show 35 ≤ 5 * (N : ℝ) by linarith)
    (by positivity : 0 ≤ (N : ℝ)^7 * Real.exp (-(height a / 8)))]

/-- The signed weight on every side N ≥ 8. The interior term has just
one log of the height. The other term is uniform in the side. -/
theorem weighted (hN : 8 ≤ N) {b a : ℝ} (hb : 1 / 10 ≤ b)
    (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40) :
    factor a * weightedShift N b ≤
      max (10 ^ 24 * factor a)
        (131072 ^ 2 * Real.exp 9 * ((N : ℝ)^4 * a * height a) ^ 2 * loss (height a)) := by
  have hf : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  rcases le_total (N : ℝ) (height a) with hn|hn
  · refine le_trans ?_ (le_max_left _ _)
    rw [mul_comm (10 ^ 24 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (high N (by linarith) he ha hu hn hN)) hf
  have ht : 4 ≤ height a := by
    have he3 : Real.exp 3 ≤ 27 := by
      rw [show (3 : ℝ) = ↑(3 : ℕ) * 1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans_eq (by norm_num)
    have hh : Real.log a ≤ -3 := by
      rw [Real.log_le_iff_le_exp ha,Real.exp_neg,← one_div,
        le_div_iff₀ (Real.exp_pos _)]
      linarith only [mul_le_mul_of_nonneg_left he3 ha.le,hu]
    unfold height
    linarith
  have hl := zero_lt_one.trans_le (loss_ge (by linarith : 1 ≤ height a))
  have h1 : factor a ≤ a * height a ^ 2 := by
    unfold factor
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold height at ht ⊢
    nlinarith
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left (interior N hb he ha ht hn) hf).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  ring

end
end Aperanton.WilsonInterior
