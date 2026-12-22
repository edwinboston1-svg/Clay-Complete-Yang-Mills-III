/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
import Aperanton.WilsonStapleRadialResponse4D
import Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
import Mathlib.MeasureTheory.Integral.MeanValue

/-!
# The derivative of the radial correction in the signed Wilson response

Let P(t) be the tilted mean of t times the SU(2) character.
The correction E(t) = P(t) - 2t + 3/2 is the radial residual
of the normalized staple. A pair of integrating factors gives
0 ≤ -E'(t) ≤ 2 and, for t ≥ 1, t² (-E'(t)) ≤ 1. A third
derivative identity proves that -E' is nonincreasing.

Consequently the entire signed Wilson slope is a positive integral
of signed differences of thresholded six-staple lengths. Above any
cutoff a with t a ≥ 1, the remaining weight is at most 1/(t a)².
Subtract the two periodic means before taking any upper bound. Apply
the result directly to the two-loop tangent at side 2L.
-/

namespace Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.WilsonStapleRadialResponse4D
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
open Aperanton.LinkForceSchwingerDyson4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def J (t : ℝ) := su2WeylI0 (2 * t)
def K (t : ℝ) := su2WeylI1 (2 * t)
def response (t : ℝ) := 2 * su2CharRatio1 (2 * t)
def loss (t : ℝ) := 2 - 4 * t + 2 * response t + t * response t ^ 2

theorem J_pos (t : ℝ) : 0 < J t := (su2WeylI0_pos_and_ratio_lt_one (2 * t)).1

theorem J_deriv (t : ℝ) : HasDerivAt J (2 * K t) t := by
  have h := (hasDerivAt_su2WeylI0 (2 * t)).comp t ((hasDerivAt_id' t).const_mul 2)
  exact h.congr_deriv (by unfold K; ring)

theorem K_deriv (t : ℝ) : HasDerivAt K (2 * su2WeylI2 (2 * t)) t := by
  have h := (hasDerivAt_su2WeylI1 (2 * t)).comp t ((hasDerivAt_id' t).const_mul 2)
  exact h.congr_deriv (by ring)

theorem response_eq (t : ℝ) : response t = 2 * K t / J t := by
  rw [response, su2CharRatio1, K, J, mul_div_assoc]

theorem residual_eq (t : ℝ) : residual t = 3 / 2 - t * (2 - response t) := rfl

theorem J_deriv_response (t : ℝ) : HasDerivAt J (response t * J t) t := by
  rw [response_eq, div_mul_cancel₀ _ (J_pos t).ne']
  exact J_deriv t

def acceleration (t : ℝ) :=
  (2 * (2 * su2WeylI2 (2 * t)) * J t - 2 * K t * (2 * K t)) / J t ^ 2

theorem response_deriv (t : ℝ) : HasDerivAt response (acceleration t) t := by
  rw [show response = fun s ↦ 2 * K s / J s from funext response_eq]
  exact ((K_deriv t).const_mul 2).div (J_deriv t) (J_pos t).ne'

theorem riccati (t : ℝ) :
    t * acceleration t = 4 * t - 3 * response t - t * response t ^ 2 := by
  have hJ := (J_pos t).ne'
  have he : 3 * K t = (2 * t) * (J t - su2WeylI2 (2 * t)) :=
    (su2Weyl_three_I1_eq_beta_sin4 _).2
  rw [acceleration, response_eq]
  field_simp
  rw [mul_comm t 2]
  linear_combination 2 * J t * he

theorem response_eq_deriv (t : ℝ) :
    HasDerivAt (fun s ↦ s * response s) (2 - loss t) t := by
  refine ((hasDerivAt_id' t).mul (response_deriv t)).congr_deriv ?_
  rw [loss]
  linear_combination riccati t

theorem error_deriv (t : ℝ) : HasDerivAt residual (-loss t) t := by
  have he : WilsonStapleRadialResponse4D.residual = fun s ↦ 3 / 2 - s * 2 + s * response s := by
    ext s
    rw [residual_eq]
    ring
  rw [he]
  refine ((((hasDerivAt_id' t).mul_const 2).const_sub (3 / 2)).add
    (response_eq_deriv t)).congr_deriv ?_
  ring

theorem loss_deriv (t : ℝ) : HasDerivAt loss
    (-4 + 2 * acceleration t + (response t ^ 2 + t * (2 * response t * acceleration t))) t := by
  have hi := hasDerivAt_id' t
  have hr := response_deriv t
  refine ((((hi.const_mul 4).const_sub 2).add (hr.const_mul 2)).add
    (hi.mul (hr.pow 2))).congr_deriv ?_
  norm_num

def weighted (t : ℝ) := t ^ 3 * J t ^ 2 * loss t

theorem weighted_deriv (t : ℝ) : HasDerivAt weighted
    (4 * t ^ 2 * J t ^ 2 * residual t) t := by
  have hd := ((hasDerivAt_pow 3 t).mul ((J_deriv_response t).pow 2)).mul (loss_deriv t)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [loss, residual_eq]
  push_cast
  linear_combination (2 * t ^ 2 * J t ^ 2 * (1 + t * response t)) * riccati t

theorem loss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ loss t := by
  have hm : MonotoneOn weighted (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s _ ↦ (weighted_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (weighted_deriv s).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici] at hs
    rw [(weighted_deriv s).deriv]
    exact mul_nonneg (by positivity) (residual_range (le_of_lt hs)).1
  rcases ht.eq_or_lt with h | h
  · have h0 : su2WeylI1 0 = 0 := by
      have ht0 := (su2Weyl_three_I1_eq_beta_sin4 0).2
      linarith
    simp [← h, loss, response, su2CharRatio1, h0]
  have hp := J_pos t
  have hh := hm self_mem_Ici ht ht
  simp only [weighted, zero_pow (by decide : 3 ≠ 0), zero_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem response_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ response t := by
  have h0 : su2CharRatio1 0 = 0 := by
    have h0 := (su2Weyl_three_I1_eq_beta_sin4 0).2
    have hz : su2WeylI1 0 = 0 := by linarith
    simp [su2CharRatio1, hz]
  exact mul_nonneg (by norm_num)
    (h0.ge.trans (su2CharRatio1_mono (show 0 ≤ 2 * t by positivity)))

theorem loss_le_two {t : ℝ} (ht : 0 ≤ t) : loss t ≤ 2 := by
  have hm : MonotoneOn (fun s ↦ s * response s) (Ici 0) :=
    fun a ha b hb hab ↦ mul_le_mul hab
      (mul_le_mul_of_nonneg_left (su2CharRatio1_mono
        (mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 2))) (by norm_num))
      (response_nonneg ha) hb
  have hd := hm.derivWithin_nonneg (x := t)
  have he := (response_eq_deriv t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht)
  rw [he] at hd
  exact sub_nonneg.mp hd

theorem residual_half {t : ℝ} (ht : 1 ≤ t) : t * residual t ≤ 1 / 2 := by
  have h := (abs_le.mp (residual_asymptotic ht)).2
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < t)
  linarith

def remaining (t : ℝ) := t * J t ^ 2 - weighted t

theorem remaining_deriv (t : ℝ) : HasDerivAt remaining
    (J t ^ 2 * (1 + 2 * t * response t - 4 * t ^ 2 * residual t)) t := by
  refine (((hasDerivAt_id' t).mul ((J_deriv_response t).pow 2)).sub
    (weighted_deriv t)).congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem loss_sq {t : ℝ} (ht : 1 ≤ t) : t ^ 2 * loss t ≤ 1 := by
  have hm : MonotoneOn remaining (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun s _ ↦ (remaining_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (remaining_deriv s).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici] at hs
    rw [(remaining_deriv s).deriv]
    apply mul_nonneg (sq_nonneg _)
    have ha : 1 ≤ s := le_of_lt hs
    have hb : 0 ≤ s := by linarith
    have h := mul_le_mul_of_nonneg_left (residual_half ha) hb
    linarith only [h, (residual_range hb).1, residual_eq s, ha]
  have h1 : loss 1 ≤ 1 := by
    have ha := residual_half (t := 1) le_rfl
    have hl := response_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    rw [residual_eq] at ha
    rw [loss]
    nlinarith
  have hn : 0 ≤ remaining 1 := by
    rw [remaining, weighted, one_pow, one_mul]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) h1)
  have h := hn.trans (hm self_mem_Ici ht ht)
  have hp := J_pos t
  have ht' : 0 < t := by linarith
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < t * J t ^ 2)
  unfold remaining weighted at h
  linarith

def bend (t : ℝ) := (3 + 2 * (t * response t)) * loss t - 4 * residual t

theorem loss_rate (t : ℝ) : t * deriv loss t = -bend t := by
  rw [(loss_deriv t).deriv, bend, loss, residual_eq]
  linear_combination 2 * (1 + t * response t) * riccati t

def weightedBend (t : ℝ) := t ^ 3 * J t ^ 2 * bend t

theorem weightedBend_deriv (t : ℝ) : HasDerivAt weightedBend
    (2 * t ^ 3 * J t ^ 2 * loss t * (4 - loss t)) t := by
  have hd : HasDerivAt loss (deriv loss t) t := (loss_deriv t).differentiableAt.hasDerivAt
  have he := ((((response_eq_deriv t).const_mul 2).const_add 3).mul hd).sub
    ((error_deriv t).const_mul 4)
  refine (((hasDerivAt_pow 3 t).mul ((J_deriv_response t).pow 2)).mul he).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  push_cast
  have h := loss_rate t
  unfold bend at h
  linear_combination t ^ 2 * J t ^ 2 * (3 + 2 * (t * response t)) * h

theorem bend_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bend t := by
  have hm : MonotoneOn weightedBend (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s _ ↦ (weightedBend_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (weightedBend_deriv s).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici] at hs
    have hh : 0 < s := hs
    rw [(weightedBend_deriv s).deriv]
    have h0 := loss_nonneg hh.le
    exact mul_nonneg (by positivity) (by linarith [loss_le_two hh.le])
  rcases ht.eq_or_lt with h | h
  · have h0 : su2WeylI1 0 = 0 := by
      have ht0 := (su2Weyl_three_I1_eq_beta_sin4 0).2
      linarith
    norm_num [← h, bend, loss, residual_eq, response, su2CharRatio1, h0]
  have hp := J_pos t
  have hh := hm self_mem_Ici ht ht
  simp only [weightedBend, zero_pow (by decide : 3 ≠ 0), zero_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem loss_decreasing : AntitoneOn loss (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · exact fun s _ ↦ (loss_deriv s).continuousAt.continuousWithinAt
  · exact fun s _ ↦ (loss_deriv s).differentiableAt.differentiableWithinAt
  intro s hs
  rw [interior_Ici] at hs
  have hp : 0 < s := hs
  apply nonpos_of_mul_nonpos_right _ hp
  rw [loss_rate]
  exact neg_nonpos.mpr (bend_nonneg hp.le)

def value (t r : ℝ) := r * response (t * r)

theorem value_deriv (t r : ℝ) :
    HasDerivAt (value t) (2 - loss (t * r)) r := by
  have h := (response_deriv (t * r)).comp r ((hasDerivAt_id' r).const_mul t)
  refine ((hasDerivAt_id' r).mul h).congr_deriv ?_
  rw [loss, Function.comp_apply]
  linear_combination riccati (t * r)

theorem value_cont (t : ℝ) : Continuous (value t) :=
  continuous_iff_continuousAt.mpr fun r ↦ (value_deriv t r).continuousAt

theorem value_increments {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 - loss (t * a)) * (b - a) ≤ value t b - value t a ∧
      value t b - value t a ≤ (2 - loss (t * b)) * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (value t)
    (fun r ↦ 2 - loss (t * r)) h (value_cont t).continuousOn (fun r _ ↦ value_deriv t r)
  have hau := mul_le_mul_of_nonneg_left hu.1.le ht
  have hub := mul_le_mul_of_nonneg_left hu.2.le ht
  have h0 := mul_nonneg ht ha
  have h1 := h0.trans hau
  have left := loss_decreasing h0 h1 hau
  have right := loss_decreasing h1 (h1.trans hub) hub
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp ((sub_le_sub_left left 2).trans_eq he),
    (div_le_iff₀ (sub_pos.mpr h)).mp (he.ge.trans (sub_le_sub_left right 2))⟩

/-- The derivative cost on the radial correction is summable at high
    strength, with no additive error when the two radii coincide. -/
theorem sharp_increment {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : 1 ≤ t * a) :
    0 ≤ 2 * (b - a) - (value t b - value t a) ∧
      (t * a) ^ 2 * (2 * (b - a) - (value t b - value t a)) ≤ b - a := by
  obtain ⟨hl,hu⟩ := value_increments ht.le ha hab
  constructor
  · linarith only [hu, mul_nonneg (loss_nonneg (mul_nonneg ht.le (ha.trans hab)))
      (sub_nonneg.mpr hab)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 2 * (b - a) - (value t b - value t a) ≤ loss (t * a) * (b - a) by
      linarith only [hl]) (sq_nonneg _)) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hab) (loss_sq h)

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Y" => (KeptLink N → G)
local notation "X" => (CoverLink N → G)
local notation "ν" => Measure.pi (fun _ : CoverLink N ↦ μH)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ μH)

theorem real_factor (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) (t : ℝ) :
    (∫ g, Real.exp (t * starEnergy χ a U g) ∂μH) =
      2 / Real.pi * J (t * radius hN U a) := by
  obtain ⟨v,hv⟩ := radius_pole hN U a
  simp_rw [hv, ← mul_assoc]
  rw [integral_mul_left_eq_self (μ := μH)
    (fun g ↦ Real.exp (t * radius hN U a * χ g)) v, weyl_m0, J,
    QuantitativeTuranMarginsForTheActualWilsonCharactersOfSU24D.weyl_zero]

theorem log_factor_deriv (t r : ℝ) :
    HasDerivAt (fun u ↦ Real.log (2 / Real.pi * J (u * r))) (value t r) t := by
  have hj := J_pos (t * r)
  have hd := (J_deriv_response (t * r)).comp t ((hasDerivAt_id' t).mul_const r)
  refine ((hd.const_mul (2 / Real.pi)).log ?_).congr_deriv ?_
  · exact (mul_pos (by positivity : 0 < 2 / Real.pi) hj).ne'
  · rw [value, Function.comp_apply]
    field_simp

theorem log_cover_deriv (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y) (t : ℝ) :
    HasDerivAt (fun b ↦ Real.log (decimatedWeight χ b U))
      (∑ a : CoverLink N, value t (radius hN U a)) t := by
  have he (b : ℝ) : Real.log (decimatedWeight χ b U) =
      ∑ a : CoverLink N, Real.log (2 / Real.pi * J (b * radius hN U a)) := by
    rw [decimatedWeight_eq_prod hN hE, Real.log_prod]
    · exact Finset.sum_congr rfl fun a _ ↦ congrArg Real.log (real_factor hN U a b)
    exact fun a _ ↦ (factor_pos hN b (merge (fun _ ↦ 1) U) a.1).ne'
  simp_rw [he]
  exact HasDerivAt.fun_sum fun a _ ↦ log_factor_deriv t (radius hN U a)

theorem conditional_mean (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y) (t : ℝ) :
    (∫ V : X, wilsonBoltzmann4D χ t (merge V U) * Klitys.plaqSum χ (merge V U) ∂ν) =
      decimatedWeight χ t U * ∑ a : CoverLink N, value t (radius hN U a) := by
  let f := fun V : X ↦ Klitys.plaqSum χ (merge V U)
  have hf : Continuous f := (Klitys.continuous_plaqSum continuous_chi).comp
    (continuous_merge.comp (continuous_id.prodMk continuous_const))
  have hu : ProbabilityTheory.integrableExpSet f ν = univ := by
    refine eq_univ_of_forall fun b ↦ ?_
    exact (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd := ProbabilityTheory.hasDerivAt_mgf (show t ∈ interior
      (ProbabilityTheory.integrableExpSet f ν) by rw [hu, interior_univ]; trivial)
  have he := (hd.log (show decimatedWeight χ t U ≠ 0 from (at_real hN hE U t).ne')).unique
    (log_cover_deriv hN hE U t)
  have hh : (∫ V, f V * Real.exp (t * f V) ∂ν) =
      (∑ a : CoverLink N, value t (radius hN U a)) * decimatedWeight χ t U :=
    (div_eq_iff (at_real hN hE U t).ne').mp he
  rw [mul_comm (decimatedWeight χ t U), ← hh]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  exact mul_comm _ _

theorem response_cont : Continuous response :=
  continuous_iff_continuousAt.mpr fun t ↦ (response_deriv t).continuousAt

theorem loss_cont : Continuous loss :=
  continuous_iff_continuousAt.mpr fun t ↦ (loss_deriv t).continuousAt

theorem response_zero : response 0 = 0 := by
  have h0 : su2WeylI1 0 = 0 := by
    have h := (su2Weyl_three_I1_eq_beta_sin4 0).2
    linarith
  simp [response, su2CharRatio1, h0]

theorem loss_zero : loss 0 = 2 := by simp [loss, response_zero]

def kernel (t r : ℝ) := -(deriv loss (t * r) * t)

theorem kernel_cont (t : ℝ) : Continuous (kernel t) := by
  have hc : Continuous acceleration := by
    have hd : Continuous J := continuous_iff_continuousAt.mpr fun a ↦ (J_deriv a).continuousAt
    have hk : Continuous K := continuous_iff_continuousAt.mpr fun a ↦ (K_deriv a).continuousAt
    have hi : Continuous su2WeylI2 := continuous_iff_continuousAt.mpr
      fun a ↦ (SU2HigherSpinHaarEnclosures4D.hasDerivAt_su2WeylI2 a).continuousAt
    unfold acceleration
    refine Continuous.div ?_ (hd.pow 2) fun a ↦ (pow_pos (J_pos a) 2).ne'
    fun_prop
  have hf : Continuous (deriv loss) := by
    rw [show deriv loss = fun a ↦ -4 + 2 * acceleration a +
        (response a ^ 2 + a * (2 * response a * acceleration a)) from
      funext fun a ↦ (loss_deriv a).deriv]
    have hr := response_cont
    fun_prop
  exact ((hf.comp (continuous_const.mul continuous_id)).mul continuous_const).neg

theorem kernel_deriv (t r : ℝ) : HasDerivAt (fun s ↦ 2 - loss (t * s)) (kernel t r) r := by
  have hd := (loss_deriv (t * r)).differentiableAt.hasDerivAt
  have hh := ((hasDerivAt_id' r).const_mul t)
  rw [mul_one] at hh
  exact (hd.comp r hh).const_sub _

theorem kernel_nn {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ kernel t s := by
  have hm : MonotoneOn (fun a ↦ 2 - loss (t * a)) (Ici 0) := by
    intro u hu v hv huv
    exact sub_le_sub_left (loss_decreasing (mul_nonneg ht hu) (mul_nonneg ht hv)
      (mul_le_mul_of_nonneg_left huv ht)) _
  have hd := hm.derivWithin_nonneg (x := s)
  rwa [(kernel_deriv t s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)] at hd

theorem kernel_mass (t a b : ℝ) :
    (∫ s in a..b, kernel t s) = loss (t * a) - loss (t * b) := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ kernel_deriv t s) ((kernel_cont t).intervalIntegrable a b)
  exact hh.trans (by ring)

theorem kernel_tail {t a : ℝ} (ha : 1 ≤ t * a) (ht : 0 ≤ t) :
    (t * a) ^ 2 * (∫ s in a..(6 : ℝ), kernel t s) ≤ 1 := by
  rw [kernel_mass]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (loss_nonneg (by positivity))) (sq_nonneg _)) (loss_sq ha)

def excess (a r : ℝ) := max (r - a) 0

theorem kernel_value (t : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) :
    (∫ a in Ioc (0 : ℝ) 6, kernel t a * excess a r) = value t r := by
  let f := fun a : ℝ ↦ (r - a) * (2 - loss (t * a)) + value t a
  have hd (a : ℝ) : HasDerivAt f (kernel t a * (r - a)) a := by
    have h := (((hasDerivAt_id' a).const_sub r).mul (kernel_deriv t a)).add (value_deriv t a)
    refine h.congr_deriv ?_
    ring
  have hi : Continuous (fun a ↦ kernel t a * (r - a)) :=
    (kernel_cont t).mul (continuous_const.sub continuous_id)
  have he : Continuous (fun a ↦ kernel t a * excess a r) :=
    (kernel_cont t).mul ((continuous_const.sub continuous_id).max continuous_const)
  have h₁ : (∫ a in (0 : ℝ)..r, kernel t a * excess a r) = value t r := by
    have ha : EqOn (fun a ↦ kernel t a * excess a r)
        (fun a ↦ kernel t a * (r - a)) (uIcc (0 : ℝ) r) := by
      rw [uIcc_of_le hr.1]
      exact fun a h ↦ congrArg (kernel t a * ·) (max_eq_left (sub_nonneg.mpr h.2))
    rw [intervalIntegral.integral_congr ha, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun a _ ↦ hd a) (hi.intervalIntegrable 0 r)]
    simp [f, loss_zero, show value t 0 = 0 by simp [value]]
  have h₂ : (∫ a in r..(6 : ℝ), kernel t a * excess a r) = 0 := by
    have hb : EqOn (fun a ↦ kernel t a * excess a r) (fun _ ↦ 0) (uIcc r (6 : ℝ)) := by
      rw [uIcc_of_le hr.2]
      intro a ha
      simp [excess, max_eq_right (sub_nonpos.mpr ha.1)]
    rw [intervalIntegral.integral_congr hb]
    simp
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
    ← intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable 0 r)
      (he.intervalIntegrable r 6), h₁, h₂, add_zero]

def marked (hN : ∀ i, 2 ≤ N i) (t a : ℝ) (U : Y) :=
  decimatedWeight χ t U * ∑ i : CoverLink N, excess a (radius hN U i)

def profile (hN : ∀ i, 2 ≤ N i) (t a : ℝ) :=
  (∫ U : Y, marked hN t a U ∂σ) / wilsonPartition4D G χ t N

local notation "ι" => volume.restrict (Ioc (0 : ℝ) 6)

theorem marked_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) :
    Continuous (fun p : ℝ × Y ↦ marked hN t p.1 p.2) := by
  refine ((continuous_decimatedWeight continuous_chi t).comp continuous_snd).mul ?_
  exact continuous_finsetSum _ fun i _ ↦
    (((radius_cont hN hE i).comp continuous_snd).sub continuous_fst).max continuous_const

theorem profile_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) :
    Continuous (profile hN t) := by
  have h := continuous_parametric_integral_of_continuous (μ := σ) (f := marked hN t)
    (marked_cont hN hE t) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h.div_const _

theorem marked_integrable (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) :
    Integrable (fun p : ℝ × Y ↦ kernel t p.1 * marked hN t p.1 p.2) ((ι).prod σ) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  have hc : Continuous (fun p : ℝ × Y ↦ kernel t p.1 * marked hN t p.1 p.2) :=
    ((kernel_cont t).comp continuous_fst).mul (marked_cont hN hE t)
  exact (hc.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 6)).prod isCompact_univ)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (subset_refl _))

theorem marked_integral (hN : ∀ i, 2 ≤ N i) (t : ℝ) (U : Y) :
    (∫ a, kernel t a * marked hN t a U ∂ι) =
      decimatedWeight χ t U * ∑ i : CoverLink N, value t (radius hN U i) := by
  simp_rw [marked, mul_left_comm (kernel t _) (decimatedWeight χ t U)]
  rw [integral_const_mul]
  apply congrArg (decimatedWeight χ t U * ·)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ kernel_value t (radius_range hN U i)
  intro i _
  have hc : Continuous (fun a ↦ kernel t a * excess a (radius hN U i)) :=
    (kernel_cont t).mul ((continuous_const.sub continuous_id).max continuous_const)
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem mean_action (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) :
    ymExpect4D G χ t N (Klitys.plaqSum χ) =
      ∫ a, kernel t a * profile hN t a ∂ι := by
  have hf := (continuous_wilsonBoltzmann4D G (N := N) continuous_chi t).mul
    (Klitys.continuous_plaqSum continuous_chi)
  have he := integral_linkHaar_eq_iterated hf
  have hs := integral_integral_swap
    (f := fun a ↦ fun U : Y ↦ kernel t a * marked hN t a U) (marked_integrable hN hE t)
  simp only [Pi.mul_apply] at he
  simp_rw [conditional_mean hN hE] at he
  simp_rw [integral_const_mul, marked_integral] at hs
  unfold ymExpect4D profile
  simp_rw [← mul_div_assoc]
  rw [integral_div, he, hs]

variable (L : ℕ) [NeZero L]

theorem half_side (i : Fin 4) : 2 ≤ boxHalf4D (2 * L) i := by
  have hp := NeZero.pos L
  fin_cases i <;> simp [boxHalf4D] <;> omega

theorem full_side (i : Fin 4) : 2 ≤ boxFull4D (2 * L) i := by
  have hp := NeZero.pos L
  fin_cases i <;> simp [boxFull4D] <;> omega

omit [NeZero L] in
theorem half_even (i : Fin 4) : Even (boxHalf4D (2 * L) i) := by
  fin_cases i <;> simp [boxHalf4D]

omit [NeZero L] in
theorem full_even (i : Fin 4) : Even (boxFull4D (2 * L) i) := by
  fin_cases i <;> simp [boxFull4D]

def shift (t a : ℝ) :=
  2 * profile (half_side L) t a - profile (full_side L) t a

theorem shift_cont (t : ℝ) : Continuous (shift L t) :=
  (continuous_const.mul (profile_cont (half_side L) (half_even L) t)).sub
    (profile_cont (full_side L) (full_even L) t)

theorem signed_slope (t : ℝ) :
    Klitys.defectSlope χ t (2 * L) = ∫ a, shift L t a * kernel t a ∂ι := by
  have hL : 0 < 2 * L := by have := NeZero.pos L; omega
  have hi (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (h : ∀ i, 2 ≤ N i)
      (he : ∀ i, Even (N i)) :
      Integrable (fun a ↦ kernel t a * profile h t a) ι :=
    (((kernel_cont t).mul (profile_cont h he t)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [Klitys.defectSlope, Klitys.meanActionHalf_of_pos _ t hL, Klitys.meanActionFull_of_pos _ t hL,
    mean_action (half_side L) (half_even L), mean_action (full_side L) (full_even L),
    ← integral_const_mul, ← integral_sub ((hi _ (half_side L) (half_even L)).const_mul _)
      (hi _ (full_side L) (full_even L))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  unfold shift
  ring

theorem mean_shift {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : a < b) :
    ∃ s ∈ Ioc a b, (∫ u in a..b, shift L t u * kernel t u) =
      shift L t s * (loss (t * a) - loss (t * b)) := by
  rw [← kernel_mass, intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_of_le hb.le]
  refine exists_eq_const_mul_setIntegral_of_nonneg (isConnected_Ioc hb) measurableSet_Ioc
    (shift_cont L t).continuousOn ?_ ?_ (fun s hs ↦ kernel_nn ht (ha.trans hs.1.le))
  · exact ((kernel_cont t).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  exact (((shift_cont L t).mul (kernel_cont t)).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem two_thresholds {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (ha' : a < 6) :
    ∃ r ∈ Ioc (0 : ℝ) a, ∃ s ∈ Ioc a (6 : ℝ),
      Klitys.defectSlope χ t (2 * L) =
        shift L t r * (2 - loss (t * a)) + shift L t s * (loss (t * a) - loss (t * 6)) := by
  obtain ⟨r,hr,he⟩ := mean_shift L ht le_rfl ha
  obtain ⟨s,hs,hf⟩ := mean_shift L ht ha.le ha'
  have hc : Continuous (fun s ↦ shift L t s * kernel t s) :=
    (shift_cont L t).mul (kernel_cont t)
  refine ⟨r,hr,s,hs,?_⟩
  rw [signed_slope, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a 6), he, hf, mul_zero, loss_zero]

/-- Maximize the difference after subtracting the two box means. -/
def peak (t a : ℝ) := max 0 (sSup (shift L t '' Icc 0 a))

theorem shift_le {t a r : ℝ} (hr : r ∈ Icc (0 : ℝ) a) :
    shift L t r ≤ peak L t a := by
  have hb := ((isCompact_Icc (a := (0 : ℝ)) (b := a)).image (shift_cont L t)).bddAbove
  exact (le_csSup hb (mem_image_of_mem _ hr)).trans (le_max_right _ _)

theorem peak_le {t a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    peak L t a ≤ peak L t b := by
  unfold peak
  refine max_le (le_max_left _ _) (csSup_le
    ((nonempty_Icc.mpr ha).image (shift L t)) ?_)
  rintro _ ⟨r,hr,rfl⟩
  exact shift_le L ⟨hr.1, hr.2.trans hb⟩

theorem signed_bound {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (ha' : a < 6)
    (h : 1 ≤ t * a) :
    Klitys.defectSlope χ t (2 * L) ≤ 2 * peak L t a +
      (peak L t 6 - peak L t a) / (t * a) ^ 2 := by
  obtain ⟨r,hr,s,hs,he⟩ := two_thresholds L ht ha ha'
  have h₁ := shift_le L (t := t) (Ioc_subset_Icc_self hr)
  have h₂ := shift_le L (t := t) (a := 6) (r := s) ⟨(ha.trans hs.1).le, hs.2⟩
  have hk₁ := sub_nonneg.mpr (loss_le_two (mul_nonneg ht ha.le))
  have hk₂ := sub_nonneg.mpr (loss_decreasing (mul_nonneg ht ha.le)
    (mul_nonneg ht (ha.le.trans ha'.le)) (mul_le_mul_of_nonneg_left ha'.le ht))
  have hk₃ := mul_nonneg (show 0 ≤ peak L t 6 from le_max_left _ _)
    (loss_nonneg (mul_nonneg ht (by norm_num : (0 : ℝ) ≤ 6)))
  have hp := sub_nonneg.mpr (peak_le L (t := t) ha.le ha'.le)
  have hg : (peak L t 6 - peak L t a) * loss (t * a) ≤
      (peak L t 6 - peak L t a) / (t * a) ^ 2 := by
    apply (le_div_iff₀ (pow_pos (by linarith : 0 < t * a) _)).mpr
    rw [mul_assoc, mul_comm (loss _)]
    exact mul_le_of_le_one_right hp (loss_sq h)
  linarith only [he, mul_le_mul_of_nonneg_right h₁ hk₁, mul_le_mul_of_nonneg_right h₂ hk₂,
    hk₃, hg]

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D (tangent)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (target target_gt)

theorem tangent_bound {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (ha' : a < 6)
    (h : 1 ≤ t * a) :
    tangent L t ≤ (target t - t) *
      (2 * peak L t a + (peak L t 6 - peak L t a) / (t * a) ^ 2) :=
  mul_le_mul_of_nonneg_left (signed_bound L ht.le ha ha' h) (sub_nonneg.mpr (target_gt ht).le)

end
end Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
