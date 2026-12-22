/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D

/-!
# From a truncated dyadic moment list to a radius independent exponential moment

The density may include an indicator of the spanning event. It is only
required to have mass at most one. The moment cutoff n is half the
pointwise upper bound and will be the fourth power of the radius.
-/
namespace Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D

open MeasureTheory Set Filter

set_option autoImplicit false
noncomputable section

def rate (B : ℝ) := Real.log 2 / (4 * B)

theorem rate_pos {B : ℝ} (hB : 1 ≤ B) : 0 < rate B :=
  div_pos (Real.log_pos (by norm_num)) (by linarith)

theorem choose_order {B t : ℝ} (hB : 1 ≤ B) (ht : 2 * B ≤ t) {n : ℕ}
    (hn : t ≤ 2 * (n : ℝ)) :
    ∃ p : ℕ, (∃ k : ℕ, p = 2 ^ k) ∧ p ≤ n ∧ 2 * B * p ≤ t ∧ t < 4 * B * p := by
  have hp : 0 < 2 * B := by linarith
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hp).mpr ht)
    (show (1 : ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hp] at hk
  rw [div_lt_iff₀ hp, pow_succ] at hk'
  have hle : (2 : ℝ)^k ≤ n := by
    nlinarith only [hk, hn, mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (2 : ℝ)^k)]
  refine ⟨2 ^ k, ⟨k, rfl⟩, by exact_mod_cast hle, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w X : Ω → ℝ} {n : ℕ} {B : ℝ}

def Orders (μ : Measure Ω) (w X : Ω → ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) → p ≤ n →
    (∫ x, w x * X x ^ p ∂μ) ≤ (B * p) ^ p

theorem power_integrable (hw : Integrable w μ) (hX : Measurable X)
    (hx : ∀ x, 0 ≤ X x) (hb : ∀ x, X x ≤ 2 * n) (p : ℕ) :
    Integrable (fun x ↦ w x * X x ^ p) μ := by
  refine (hw.norm.mul_const ((2 * (n : ℝ)) ^ p)).mono'
    (hw.aestronglyMeasurable.mul (hX.pow_const p).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hx x)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx x) (hb x) p) (abs_nonneg _)

theorem dyadic_tail (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) (hm : (∫ x, w x ∂μ) ≤ 1)
    (hX : Measurable X) (hx : ∀ x, 0 ≤ X x) (hb : ∀ x, X x ≤ 2 * n)
    (hB : 1 ≤ B) (ho : Orders μ w X n B) {t : ℝ} (ht : t ≤ 2 * n) :
    (∫ x in {x | t ≤ X x}, w x ∂μ) ≤ Real.sqrt 2 * Real.exp (-(rate B) * t) := by
  have hB0 : 0 < B := by linarith
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  by_cases h : 2 * B ≤ t
  · obtain ⟨p, hk, hn, hl, hu⟩ := choose_order hB h ht
    have ht0 : 0 < t := by linarith
    have hMark : (∫ x in {x | t ≤ X x}, w x ∂μ) * t ^ p ≤ (B * p) ^ p := by
      rw [← integral_mul_const]
      refine le_trans ?_ (ho p hk hn)
      have hI := power_integrable hw hX hx hb p
      refine le_trans ?_ (setIntegral_le_integral (s := {x | t ≤ X x}) hI
        (ae_of_all μ fun x ↦
        mul_nonneg (hp x) (pow_nonneg (hx x) p)))
      exact setIntegral_mono_on (hw.mul_const _).integrableOn hI.integrableOn
        (measurableSet_le measurable_const hX) fun x hx' ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hx' p) (hp x)
    have hm' := (le_div_iff₀ (pow_pos ht0 p)).mpr hMark
    rw [← div_pow] at hm'
    have hb' : B * p / t ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
    refine hm'.trans ((pow_le_pow_left₀ (by positivity) hb' p).trans ?_)
    have he : (1 / 2 : ℝ) ^ p = Real.exp (-(p : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        one_div, inv_pow]
    rw [he, ← hs, ← Real.exp_add, Real.exp_le_exp]
    have hu' := (div_lt_iff₀ (show 0 < 4 * B by positivity)).mpr
      (show t < (p : ℝ) * (4 * B) by linarith)
    unfold rate
    rw [neg_mul (Real.log 2 / (4 * B)) t, div_mul_eq_mul_div, mul_div_assoc]
    linarith [mul_lt_mul_of_pos_left hu' hL]
  · refine (setIntegral_le_integral hw (ae_of_all μ hp)).trans (hm.trans ?_)
    rw [← hs, ← Real.exp_add, Real.one_le_exp_iff]
    have hv : t / (4 * B) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    unfold rate
    rw [neg_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hv hL.le]


theorem exp_derivative_integral (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioc 0 x, c * Real.exp (c * t)) = Real.exp (c * x) - 1 := by
  have hd (t : ℝ) : HasDerivAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t := by
    simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul c).exp
  have hg : Continuous (fun t ↦ c * Real.exp (c * t)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun u _ ↦ hd u) (hg.intervalIntegrable _ _)
  simpa only [intervalIntegral.integral_of_le hx, mul_zero, Real.exp_zero] using h

theorem dyadic_exponential [SFinite μ] (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x)
    (hm : (∫ x, w x ∂μ) ≤ 1) (hX : Measurable X) (hx : ∀ x, 0 ≤ X x)
    (hb : ∀ x, X x ≤ 2 * n) (hB : 1 ≤ B) (ho : Orders μ w X n B)
    {c : ℝ} (hc : 0 < c) (hl : c < rate B) :
    (∫ x, w x * Real.exp (c * X x) ∂μ) ≤ 1 + Real.sqrt 2 * c / (rate B - c) := by
  let T : ℝ := 2 * n
  let f := fun x t ↦ {y | t ≤ X y}.indicator w x * (c * Real.exp (c * t))
  have hg : Continuous (fun t ↦ c * Real.exp (c * t)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc 0 T))) := by
    have hA : MeasurableSet {p : Ω × ℝ | p.2 ≤ X p.1} :=
      measurableSet_le measurable_snd (hX.comp measurable_fst)
    have hg' : IntegrableOn (fun t ↦ c * Real.exp (c * t)) (Ioc 0 T) :=
      hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h := hw.mul_prod hg'
    convert h.indicator hA using 1
    funext p
    by_cases h' : p.2 ≤ X p.1 <;> simp [Function.uncurry, f, h']
  have hi1 : Integrable (fun x ↦ ∫ t in Ioc 0 T, f x t) μ := hi.integral_prod_left
  have he (x : Ω) : w x * Real.exp (c * X x) = w x + ∫ t in Ioc 0 T, f x t := by
    have hh : f x = (Iic (X x)).indicator (fun t ↦ w x * (c * Real.exp (c * t))) := by
      funext t
      by_cases h : t ≤ X x <;> simp [f, h]
    rw [hh, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr (hb x),
      integral_const_mul, exp_derivative_integral c (hx x)]
    ring
  simp_rw [he]
  rw [integral_add hw hi1, integral_integral_swap hi]
  apply add_le_add hm
  let d := rate B - c
  have hd : 0 < d := sub_pos.mpr hl
  let C := Real.sqrt 2 * c / d
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound : IntegrableOn (fun t ↦ -C * (-d * Real.exp (-d * t))) (Ioc 0 T) :=
    (show Continuous (fun t : ℝ ↦ -C * (-d * Real.exp (-d * t))) by fun_prop).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  refine le_trans (setIntegral_mono_on hi.integral_prod_right hbound measurableSet_Ioc ?_) ?_
  · intro t ht
    change (∫ x, {y | t ≤ X y}.indicator w x * (c * Real.exp (c * t)) ∂μ) ≤ _
    rw [integral_mul_const, integral_indicator (measurableSet_le measurable_const hX)]
    refine (mul_le_mul_of_nonneg_right (dyadic_tail hw hp hm hX hx hb hB ho ht.2)
      (by positivity : 0 ≤ c * Real.exp (c * t))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, show -(rate B) * t + c * t = -d * t by
      unfold d; ring]
    unfold C
    field_simp
  · rw [integral_const_mul, exp_derivative_integral (-d) (by unfold T; positivity)]
    change _ ≤ C
    nlinarith [mul_nonneg hC (Real.exp_pos (-d * T)).le]

theorem dyadic_exponential_half [SFinite μ] (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x)
    (hm : (∫ x, w x ∂μ) ≤ 1) (hX : Measurable X) (hx : ∀ x, 0 ≤ X x)
    (hb : ∀ x, X x ≤ 2 * n) (hB : 1 ≤ B) (ho : Orders μ w X n B)
    {c : ℝ} (hc : 0 < c) (hl : c ≤ rate B / 2) :
    (∫ x, w x * Real.exp (c * X x) ∂μ) ≤ 1 + Real.sqrt 2 := by
  refine (dyadic_exponential hw hp hm hX hx hb hB ho hc (by linarith)).trans ?_
  refine add_le_add le_rfl ((div_le_iff₀ (by linarith : 0 < rate B - c)).mpr ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
