/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Tactic.Ring

/-!
# Two integrals grow when their points are interpolated in every coordinate

Namespace `Aperanton.FourFunctionsOfInterpolatedPoints4D`.

## What it binds

`box a b` is the set of the points whose coordinates `x i` lie between `a i` and `b i`. Every
coordinate has a part `η i` between zero and one of its own, and `mix η x y` is the point whose
coordinate `i` has gone the part `η i` of the way from `x i` to `y i`. `overList a b l f` is the
integral of `f` over the coordinates of the list `l`, each over its own side; the others are held.
`sides a b` is Lebesgue measure on the sides.

## What it proves

1. FOUR FUNCTIONS ON AN INTERVAL (`four_functions_interval`): if `f x * g y ≤ h x' * k y'` for the
   points `x'`, `y'` that have gone the part `η` of the way from `x` to `y` and from `y` to `x`, the
   product of the integrals of `f` and `g` is at most that of the integrals of `h` and `k`.
2. FOUR FUNCTIONS ON A BOX (`four_functions_box`): the same for the integrals over any coordinates,
   with a part of its own for every coordinate, at all values of the others.
3. THE DENSITIES OF THE HELD COORDINATES (`overList_swap`): for two potentials with
   `V x' + V' y' ≤ V x + V' y + δ` the densities of the coordinates whose part is one satisfy
   `M u * M' v ≤ exp δ * (M v * M' u)` at all pairs of values.
4. SOME COORDINATES FORGET A POTENTIAL (`mean_le_add`): the means of a function of these
   coordinates with values in `[0, 1]`, under the two laws on the box with the densities `exp (-V)`
   and `exp (-V')`, differ by at most `exp δ - 1`.

## The use

The second input of the exchange across a clean layer, `Forgets` of root 2950: in one ball the far
field is forgotten. The ball in charts is a box, `V` and `V'` are the potentials of its cells under
two fields outside, the part is one at the cell that is read and zero at the cells next to the
outside. Four values of the potentials are asked, no covariance and no derivative.

## The proof

(1) `f` and `g` are followed along the parts `p` of their integrals: the points `e₁ p` and `e₂ p`
have the speeds `r = I₁ / f (e₁ p)` and `s = I₂ / g (e₂ p)`. The point that has gone the part `η`
from the one to the other runs over the interval, and so does the one that has gone it back. The
product of their speeds is at least `r s`, because
`(r + η (s - r)) (s + η (r - s)) = r s + η (1 - η) (s - r) ^ 2`. Two functions on the unit interval
whose product is at least `C` have integrals with a product of at least `C`. (2) is an induction
over the coordinates. (3) is (2) with the part one at the held coordinates, where `x` and `y` change
their places. (4) integrates (3) over the pairs of values.

## The row

Root 639 holds the inequality of three functions for the midpoint.

## The constants at the values the hypotheses force

There is no constant in (1), (2) and (3). For `δ` at most one the error `exp δ - 1` of (4) is at
most `2 δ`.

## The controls

With the part zero at every coordinate (2) is an equality for `h = f` and `k = g`; with the part one
it is one for `h = g` and `k = f`. The forged claim leaves out the error in (4): for one coordinate
with the part one the hypothesis says that `V' - V` varies by at most `δ`, and a linear function of
a positive slope moves the mean.

## The names it supplies

`exists_quantile`; `le_mul_integral`; `four_functions_line`; `four_functions_interval`; `box`;
`mix`; `mix_of_one`; `mix_of_zero`; `mix_add_mix`; `mix_mem`; `mix_update`; `update_mem`;
`overList`; `continuous_overList`; `continuous_side`; `overList_nonneg`; `overList_pos`;
`overList_congr`; `overList_const_mul`; `four_functions_box`; `sides`; `lmarginal_eq_overList`;
`mean_le_mul_of_swap`; `mean_le_add_of_swap`; `overList_swap`; `ae_mem_box`;
`mean_le_add_of_continuous`; `mean_le_add`.

## The domain of the statements

All boxes with sides of positive length; in (2) and (3) any set of coordinates and any finite list
of them, and continuous functions; in (4) a finite set of coordinates and potentials that are
continuous on the box.
-/

set_option autoImplicit false

namespace Aperanton.FourFunctionsOfInterpolatedPoints4D

open MeasureTheory Function Set
open scoped ENNReal Topology

noncomputable section

/-! ## 1. One coordinate -/

section Line

/-- A continuous function on the line that is at least a positive number has a continuous quantile
function: the point `e p` where the part `p` of its integral over `[a, b]` is reached. -/
theorem exists_quantile {G : ℝ → ℝ} {a b c : ℝ} (hG : Continuous G) (hc : 0 < c)
    (hcG : ∀ x, c ≤ G x) (hab : a < b) :
    ∃ e : ℝ → ℝ, Continuous e ∧ Monotone e ∧ e 0 = a ∧ e 1 = b ∧
      ∀ p, HasDerivAt e ((∫ t in a..b, G t) / G (e p)) p := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ t in a..b, G t := ⟨_, rfl⟩
  have hint : ∀ x y : ℝ, IntervalIntegrable G volume x y := fun x y ↦ hG.intervalIntegrable x y
  have hlow : ∀ x y : ℝ, x ≤ y → c * (y - x) ≤ ∫ t in x..y, G t := by
    intro x y hxy
    have h := intervalIntegral.integral_mono_on hxy
      ((continuous_const : Continuous fun _ : ℝ ↦ c).intervalIntegrable (μ := volume) x y)
      (hint x y) fun t _ ↦ hcG t
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hI0 : 0 < I := by
    rw [hI]
    exact (mul_pos hc (sub_pos.2 hab)).trans_le (hlow a b hab.le)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = (∫ t in a..x, G t) / I := ⟨_, fun _ ↦ rfl⟩
  have hFd : ∀ x, HasDerivAt F (G x / I) x := fun x ↦
    ((hG.integral_hasStrictDerivAt a x).hasDerivAt.div_const I).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hF)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hFd x).continuousAt
  have hGI : ∀ x, 0 < G x / I := fun x ↦ div_pos (hc.trans_le (hcG x)) hI0
  have hFm : StrictMono F := strictMono_of_hasDerivAt_pos hFd hGI
  have hcI : 0 < c / I := div_pos hc hI0
  have hup : ∀ x, a ≤ x → c / I * (x - a) ≤ F x := by
    intro x hx
    rw [hF, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlow a x hx) hI0.le
  have hdown : ∀ x, x ≤ a → F x ≤ c / I * (x - a) := by
    intro x hx
    have h := hlow x a hx
    rw [hF, div_mul_eq_mul_div, intervalIntegral.integral_symm]
    refine div_le_div_of_nonneg_right ?_ hI0.le
    linarith
  have hFs : Surjective F := by
    refine hFc.surjective (Filter.tendsto_atTop_atTop.2 fun M ↦ ⟨max a (a + M / (c / I)),
      fun x hx ↦ ?_⟩) (Filter.tendsto_atBot_atBot.2 fun M ↦ ⟨min a (a + M / (c / I)),
      fun x hx ↦ ?_⟩)
    · have h1 : M / (c / I) ≤ x - a := by
        linarith [(le_max_right a (a + M / (c / I))).trans hx]
      rw [div_le_iff₀ hcI] at h1
      linarith [hup x ((le_max_left _ _).trans hx)]
    · have h1 : x - a ≤ M / (c / I) := by
        linarith [hx.trans (min_le_right a (a + M / (c / I)))]
      rw [le_div_iff₀ hcI] at h1
      linarith [hdown x (hx.trans (min_le_left _ _))]
  obtain ⟨E, hE⟩ : ∃ E : ℝ ≃o ℝ, ∀ x, E x = F x :=
    ⟨StrictMono.orderIsoOfSurjective F hFm hFs, fun _ ↦ rfl⟩
  have hinv : ∀ p, F (E.symm p) = p := fun p ↦ by rw [← hE, E.apply_symm_apply]
  have hleft : ∀ x, E.symm (F x) = x := fun x ↦ by rw [← hE, E.symm_apply_apply]
  have hec : Continuous E.symm := E.symm.continuous
  refine ⟨E.symm, hec, E.symm.monotone, ?_, ?_, fun p ↦ ?_⟩
  · have h : F a = 0 := by rw [hF, intervalIntegral.integral_same, zero_div]
    rw [← h, hleft]
  · have h : F b = 1 := by rw [hF, ← hI, div_self hI0.ne']
    rw [← h, hleft]
  · have h := HasDerivAt.of_local_left_inverse hec.continuousAt (hFd (E.symm p)) (hGI _).ne'
      (Filter.Eventually.of_forall hinv)
    rwa [inv_div, hI] at h

/-- Two functions on the unit interval whose product is at least `C` at every point have integrals
with a product of at least `C`. -/
theorem le_mul_integral {u v : ℝ → ℝ} {C : ℝ} (hu : Continuous u) (hv : Continuous v) (hC : 0 < C)
    (hu0 : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ u p) (h : ∀ p ∈ Icc (0 : ℝ) 1, C ≤ u p * v p) :
    C ≤ (∫ p in (0 : ℝ)..1, u p) * ∫ p in (0 : ℝ)..1, v p := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ p in (0 : ℝ)..1, u p := ⟨_, rfl⟩
  have hup : ∀ p ∈ Icc (0 : ℝ) 1, 0 < u p := fun p hp ↦ by
    refine (hu0 p hp).lt_of_ne fun h1 ↦ ?_
    have h2 := h p hp
    rw [← h1, zero_mul] at h2
    exact absurd hC (not_lt.2 h2)
  have hA0 : 0 < A := by
    rw [hA]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hu.intervalIntegrable 0 1)
      (fun p hp ↦ hup p (Ioo_subset_Icc_self hp)) zero_lt_one
  have h1 : ∀ p ∈ Icc (0 : ℝ) 1, C * (2 / A) - C / A ^ 2 * u p ≤ v p := by
    intro p hp
    have h2 := hup p hp
    have h3 := h p hp
    have h4 : C / u p ≤ v p := by
      rw [div_le_iff₀ h2]
      linarith
    have h5 : C / u p - (C * (2 / A) - C / A ^ 2 * u p) = C * (A - u p) ^ 2 / (A ^ 2 * u p) := by
      have h6 := h2.ne'
      have h7 := hA0.ne'
      field_simp
      ring
    have h8 : 0 ≤ C * (A - u p) ^ 2 / (A ^ 2 * u p) := by positivity
    linarith
  have hw : Continuous fun p ↦ C * (2 / A) - C / A ^ 2 * u p :=
    continuous_const.sub (continuous_const.mul hu)
  have h2 := intervalIntegral.integral_mono_on zero_le_one (hw.intervalIntegrable (μ := volume) 0 1)
    (hv.intervalIntegrable 0 1) h1
  have h3 : ∫ p in (0 : ℝ)..1, (C * (2 / A) - C / A ^ 2 * u p) = C / A := by
    have i1 : IntervalIntegrable (fun _ : ℝ ↦ C * (2 / A)) volume 0 1 :=
      (continuous_const : Continuous fun _ : ℝ ↦ C * (2 / A)).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun p ↦ C / A ^ 2 * u p) volume 0 1 :=
      (continuous_const.mul hu).intervalIntegrable 0 1
    have e1 : C / A ^ 2 * A = C / A := by
      rw [pow_two, div_mul_eq_mul_div, mul_div_mul_right _ _ hA0.ne']
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, ← hA, smul_eq_mul, e1]
    ring
  rw [h3] at h2
  rw [← hA]
  calc C = A * (C / A) := (mul_div_cancel₀ C hA0.ne').symm
    _ ≤ A * ∫ p in (0 : ℝ)..1, v p := mul_le_mul_of_nonneg_left h2 hA0.le

/-- Four functions on an interval, for two functions that are at least a positive number on the
whole line. -/
theorem four_functions_line {f g h k : ℝ → ℝ} {a b c η : ℝ} (hab : a < b) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k)
    (hc : 0 < c) (hcf : ∀ x, c ≤ f x) (hcg : ∀ x, c ≤ g x) (hh0 : ∀ x ∈ Icc a b, 0 ≤ h x)
    (H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      f x * g y ≤ h (x + η * (y - x)) * k (y + η * (x - y))) :
    (∫ x in a..b, f x) * (∫ y in a..b, g y) ≤ (∫ x in a..b, h x) * ∫ y in a..b, k y := by
  obtain ⟨e₁, c₁, m₁, z₁, o₁, d₁⟩ := exists_quantile hf hc hcf hab
  obtain ⟨e₂, c₂, m₂, z₂, o₂, d₂⟩ := exists_quantile hg hc hcg hab
  have hpos : ∀ {F : ℝ → ℝ}, Continuous F → (∀ x, c ≤ F x) → 0 < ∫ x in a..b, F x := fun hF hcF ↦
    intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable a b)
      (fun x _ ↦ hc.trans_le (hcF x)) hab
  obtain ⟨I₁, hI₁⟩ : ∃ I₁, I₁ = ∫ x in a..b, f x := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = ∫ x in a..b, g x := ⟨_, rfl⟩
  have hp₁ : 0 < I₁ := by
    rw [hI₁]
    exact hpos hf hcf
  have hp₂ : 0 < I₂ := by
    rw [hI₂]
    exact hpos hg hcg
  rw [← hI₁] at d₁ ⊢
  rw [← hI₂] at d₂ ⊢
  have hm₁ : ∀ p ∈ Icc (0 : ℝ) 1, e₁ p ∈ Icc a b := fun p hp ↦ by
    have h1 := m₁ hp.1
    have h2 := m₁ hp.2
    rw [z₁] at h1
    rw [o₁] at h2
    exact ⟨h1, h2⟩
  have hm₂ : ∀ p ∈ Icc (0 : ℝ) 1, e₂ p ∈ Icc a b := fun p hp ↦ by
    have h1 := m₂ hp.1
    have h2 := m₂ hp.2
    rw [z₂] at h1
    rw [o₂] at h2
    exact ⟨h1, h2⟩
  have hr : ∀ p, 0 < I₁ / f (e₁ p) := fun p ↦ div_pos hp₁ (hc.trans_le (hcf _))
  have hs : ∀ p, 0 < I₂ / g (e₂ p) := fun p ↦ div_pos hp₂ (hc.trans_le (hcg _))
  have hrc : Continuous fun p ↦ I₁ / f (e₁ p) :=
    continuous_const.div (hf.comp c₁) fun p ↦ (hc.trans_le (hcf _)).ne'
  have hsc : Continuous fun p ↦ I₂ / g (e₂ p) :=
    continuous_const.div (hg.comp c₂) fun p ↦ (hc.trans_le (hcg _)).ne'
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ p, φ p = e₁ p + η * (e₂ p - e₁ p) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ p, ψ p = e₂ p + η * (e₁ p - e₂ p) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : ℝ → ℝ,
      ∀ p, φ' p = I₁ / f (e₁ p) + η * (I₂ / g (e₂ p) - I₁ / f (e₁ p)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : ℝ → ℝ,
      ∀ p, ψ' p = I₂ / g (e₂ p) + η * (I₁ / f (e₁ p) - I₂ / g (e₂ p)) := ⟨_, fun _ ↦ rfl⟩
  have hφd : ∀ p, HasDerivAt φ (φ' p) p := fun p ↦ by
    rw [hφ']
    exact ((d₁ p).add (((d₂ p).sub (d₁ p)).const_mul η)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hφ)
  have hψd : ∀ p, HasDerivAt ψ (ψ' p) p := fun p ↦ by
    rw [hψ']
    exact ((d₂ p).add (((d₁ p).sub (d₂ p)).const_mul η)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hψ)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun p ↦ (hφd p).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun p ↦ (hψd p).continuousAt
  have hφ'c : Continuous φ' := by
    rw [show φ' = fun p ↦ I₁ / f (e₁ p) + η * (I₂ / g (e₂ p) - I₁ / f (e₁ p)) from funext hφ']
    exact hrc.add (continuous_const.mul (hsc.sub hrc))
  have hψ'c : Continuous ψ' := by
    rw [show ψ' = fun p ↦ I₂ / g (e₂ p) + η * (I₁ / f (e₁ p) - I₂ / g (e₂ p)) from funext hψ']
    exact hsc.add (continuous_const.mul (hrc.sub hsc))
  have sφ : ∫ p in (0 : ℝ)..1, h (φ p) * φ' p = ∫ x in a..b, h x := by
    have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (fun p _ ↦ hφd p)
      hφ'c.continuousOn hh
    have h2 : φ 0 = a := by rw [hφ, z₁, z₂, sub_self, mul_zero, add_zero]
    have h3 : φ 1 = b := by rw [hφ, o₁, o₂, sub_self, mul_zero, add_zero]
    rw [h2, h3] at h1
    exact h1
  have sψ : ∫ p in (0 : ℝ)..1, k (ψ p) * ψ' p = ∫ x in a..b, k x := by
    have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (fun p _ ↦ hψd p)
      hψ'c.continuousOn hk
    have h2 : ψ 0 = a := by rw [hψ, z₁, z₂, sub_self, mul_zero, add_zero]
    have h3 : ψ 1 = b := by rw [hψ, o₁, o₂, sub_self, mul_zero, add_zero]
    rw [h2, h3] at h1
    exact h1
  rw [← sφ, ← sψ]
  have hseg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x + η * (y - x) ∈ Icc a b := by
    intro x hx y hy
    have h1 := mul_nonneg hη0 (sub_nonneg.2 hy.1)
    have h2 := mul_nonneg (sub_nonneg.2 hη1) (sub_nonneg.2 hx.1)
    have h3 := mul_nonneg hη0 (sub_nonneg.2 hy.2)
    have h4 := mul_nonneg (sub_nonneg.2 hη1) (sub_nonneg.2 hx.2)
    exact ⟨by linarith, by linarith⟩
  refine le_mul_integral ((hh.comp hφc).mul hφ'c) ((hk.comp hψc).mul hψ'c) (mul_pos hp₁ hp₂)
    (fun p hp ↦ ?_) fun p hp ↦ ?_
  · have h1 : 0 ≤ h (φ p) := by
      rw [hφ]
      exact hh0 _ (hseg _ (hm₁ p hp) _ (hm₂ p hp))
    have h2 : 0 ≤ φ' p := by
      have h3 := mul_nonneg hη0 (hs p).le
      have h4 := mul_nonneg (sub_nonneg.2 hη1) (hr p).le
      rw [hφ']
      linarith
    exact mul_nonneg h1 h2
  · have h1 := H _ (hm₁ p hp) _ (hm₂ p hp)
    rw [← hφ, ← hψ] at h1
    have hf0 : 0 < f (e₁ p) := hc.trans_le (hcf _)
    have hg0 : 0 < g (e₂ p) := hc.trans_le (hcg _)
    obtain ⟨r, hr'⟩ : ∃ r, r = I₁ / f (e₁ p) := ⟨_, rfl⟩
    obtain ⟨s, hs'⟩ : ∃ s, s = I₂ / g (e₂ p) := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr']
      exact hr p
    have hs0 : 0 < s := by
      rw [hs']
      exact hs p
    have h2 : I₁ * I₂ = f (e₁ p) * g (e₂ p) * (r * s) := by
      have h3 : f (e₁ p) * r = I₁ := by
        rw [hr']
        exact mul_div_cancel₀ _ hf0.ne'
      have h4 : g (e₂ p) * s = I₂ := by
        rw [hs']
        exact mul_div_cancel₀ _ hg0.ne'
      rw [← h3, ← h4]
      ring
    have h5 : r * s ≤ φ' p * ψ' p := by
      rw [hφ', hψ', ← hr', ← hs']
      have h6 : (r + η * (s - r)) * (s + η * (r - s)) = r * s + η * (1 - η) * (s - r) ^ 2 := by ring
      have h7 := mul_nonneg (mul_nonneg hη0 (sub_nonneg.2 hη1)) (sq_nonneg (s - r))
      linarith
    calc I₁ * I₂ = f (e₁ p) * g (e₂ p) * (r * s) := h2
      _ ≤ h (φ p) * k (ψ p) * (φ' p * ψ' p) :=
          mul_le_mul h1 h5 (mul_pos hr0 hs0).le ((mul_pos hf0 hg0).le.trans h1)
      _ = h (φ p) * φ' p * (k (ψ p) * ψ' p) := by ring

/-- **FOUR FUNCTIONS ON AN INTERVAL.** If `f x * g y ≤ h x' * k y'` for the points `x'`, `y'` that
have gone the part `η` of the way from `x` to `y` and from `y` to `x`, the product of the integrals
of `f` and `g` is at most that of the integrals of `h` and `k`. -/
theorem four_functions_interval {f g h k : ℝ → ℝ} {a b η : ℝ} (hab : a ≤ b) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k)
    (hf0 : ∀ x ∈ Icc a b, 0 < f x) (hg0 : ∀ x ∈ Icc a b, 0 < g x) (hh0 : ∀ x ∈ Icc a b, 0 ≤ h x)
    (H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      f x * g y ≤ h (x + η * (y - x)) * k (y + η * (x - y))) :
    (∫ x in a..b, f x) * (∫ y in a..b, g y) ≤ (∫ x in a..b, h x) * ∫ y in a..b, k y := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hcl : ∀ x, max a (min b x) ∈ Icc a b := fun x ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcm : ∀ x ∈ Icc a b, max a (min b x) = x := fun x hx ↦ by
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hcc : Continuous fun x ↦ max a (min b x) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmin : ∀ {F : ℝ → ℝ}, Continuous F → (∀ x ∈ Icc a b, 0 < F x) →
      ∃ c, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ F x := by
    intro F hF hF0
    obtain ⟨x₀, hx₀, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hF.continuousOn
    exact ⟨F x₀, hF0 x₀ hx₀, fun x hx ↦ hm hx⟩
  obtain ⟨c₁, hc₁, h₁⟩ := hmin hf hf0
  obtain ⟨c₂, hc₂, h₂⟩ := hmin hg hg0
  have key := four_functions_line (f := fun x ↦ f (max a (min b x)))
    (g := fun x ↦ g (max a (min b x))) hab' hη0 hη1 (hf.comp hcc) (hg.comp hcc) hh hk
    (lt_min hc₁ hc₂) (fun x ↦ (min_le_left _ _).trans (h₁ _ (hcl x)))
    (fun x ↦ (min_le_right _ _).trans (h₂ _ (hcl x))) hh0 fun x hx y hy ↦ by
      rw [hcm x hx, hcm y hy]
      exact H x hx y hy
  have e : ∀ F : ℝ → ℝ, ∫ x in a..b, F (max a (min b x)) = ∫ x in a..b, F x := fun F ↦
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      exact congrArg F (hcm x hx)
  rwa [e f, e g] at key

end Line

/-! ## 2. A box, with a part of its own for every coordinate -/

section Box

variable {ι : Type*}

/-- The box of the points whose coordinates `x i` lie between `a i` and `b i`. -/
def box (a b : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Icc (a i) (b i)}

/-- The point between `x` and `y` whose coordinate `i` has gone the part `η i` of the way from
`x i` to `y i`. -/
def mix (η : ι → ℝ) (x y : ι → ℝ) (i : ι) : ℝ := x i + η i * (y i - x i)

variable {a b η : ι → ℝ} {x y : ι → ℝ}

theorem mix_of_one {i : ι} (h : η i = 1) : mix η x y i = y i := by
  unfold mix
  rw [h]
  ring

theorem mix_of_zero {i : ι} (h : η i = 0) : mix η x y i = x i := by
  unfold mix
  rw [h]
  ring

/-- The two points between `x` and `y` have the sum of `x` and `y`. -/
theorem mix_add_mix (i : ι) : mix η x y i + mix η y x i = x i + y i := by
  unfold mix
  ring

theorem mix_mem (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1) (hx : x ∈ box a b) (hy : y ∈ box a b) :
    mix η x y ∈ box a b := by
  intro i
  have h1 := mul_nonneg (hη i).1 (sub_nonneg.2 (hy i).1)
  have h2 := mul_nonneg (sub_nonneg.2 (hη i).2) (sub_nonneg.2 (hx i).1)
  have h3 := mul_nonneg (hη i).1 (sub_nonneg.2 (hy i).2)
  have h4 := mul_nonneg (sub_nonneg.2 (hη i).2) (sub_nonneg.2 (hx i).2)
  unfold mix
  exact ⟨by linarith, by linarith⟩

variable [DecidableEq ι]

theorem mix_update (η : ι → ℝ) (x y : ι → ℝ) (i : ι) (u v : ℝ) :
    mix η (update x i u) (update y i v) = update (mix η x y) i (u + η i * (v - u)) := by
  funext j
  by_cases h : j = i
  · subst h
    unfold mix
    rw [update_self, update_self, update_self]
  · unfold mix
    rw [update_of_ne h, update_of_ne h, update_of_ne h]

theorem update_mem {i : ι} {u : ℝ} (hx : x ∈ box a b) (hu : u ∈ Icc (a i) (b i)) :
    update x i u ∈ box a b := by
  intro j
  by_cases h : j = i
  · subst h
    rw [update_self]
    exact hu
  · rw [update_of_ne h]
    exact hx j

/-- The integral over the coordinates of a list, each over its own side of the box. -/
def overList (a b : ι → ℝ) : List ι → ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ
  | [], f => f
  | i :: l, f => fun x ↦ ∫ u in a i..b i, overList a b l f (update x i u)

theorem continuous_overList (a b : ι → ℝ) : ∀ (l : List ι) {f : (ι → ℝ) → ℝ}, Continuous f →
    Continuous (overList a b l f)
  | [], _, hf => hf
  | i :: l, f, hf => by
    have h : Continuous (uncurry fun (x : ι → ℝ) (u : ℝ) ↦ overList a b l f (update x i u)) :=
      (continuous_overList a b l hf).comp (continuous_fst.update i continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

theorem continuous_side {l : List ι} {f : (ι → ℝ) → ℝ} (hf : Continuous f) (x : ι → ℝ) (i : ι) :
    Continuous fun u ↦ overList a b l f (update x i u) :=
  (continuous_overList a b l hf).comp (continuous_const.update i continuous_id)

theorem overList_nonneg (hab : ∀ i, a i < b i) : ∀ (l : List ι) {f : (ι → ℝ) → ℝ},
    (∀ x ∈ box a b, 0 ≤ f x) → ∀ x ∈ box a b, 0 ≤ overList a b l f x
  | [], _, h => h
  | i :: l, _, h => fun _ hx ↦ intervalIntegral.integral_nonneg (hab i).le fun _ hu ↦
    overList_nonneg hab l h _ (update_mem hx hu)

theorem overList_pos (hab : ∀ i, a i < b i) : ∀ (l : List ι) {f : (ι → ℝ) → ℝ}, Continuous f →
    (∀ x ∈ box a b, 0 < f x) → ∀ x ∈ box a b, 0 < overList a b l f x
  | [], _, _, h => h
  | i :: l, _, hf, h => fun x hx ↦
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_side hf x i).intervalIntegrable _ _)
      (fun _ hu ↦ overList_pos hab l hf h _ (update_mem hx (Ioo_subset_Icc_self hu))) (hab i)

/-- The integral over some coordinates reads only the other ones. -/
theorem overList_congr {f : (ι → ℝ) → ℝ} : ∀ (l : List ι) {x y : ι → ℝ},
    (∀ i, i ∉ l → x i = y i) → overList a b l f x = overList a b l f y
  | [], _, _, h => congrArg f (funext fun i ↦ h i List.not_mem_nil)
  | i :: l, x, y, h => by
    change ∫ u in a i..b i, overList a b l f (update x i u) =
      ∫ u in a i..b i, overList a b l f (update y i u)
    refine intervalIntegral.integral_congr fun u _ ↦ overList_congr l fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [update_self, update_self]
    · rw [update_of_ne hji, update_of_ne hji]
      exact h j fun h' ↦ (List.mem_cons.1 h').elim hji hj

theorem overList_const_mul (c : ℝ) : ∀ (l : List ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ),
    overList a b l (fun y ↦ c * f y) x = c * overList a b l f x
  | [], _, _ => rfl
  | i :: l, f, x => by
    change ∫ u in a i..b i, overList a b l (fun y ↦ c * f y) (update x i u) =
      c * ∫ u in a i..b i, overList a b l f (update x i u)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ overList_const_mul c l f _

/-- **FOUR FUNCTIONS ON A BOX.** Every coordinate `i` has a part `η i` between zero and one of its
own. If `f x * g y ≤ h x' * k y'` for all points `x`, `y` of the box, where `x'` has gone the parts
`η` of the way from `x` to `y` and `y'` those of the way from `y` to `x`, the same holds for the
integrals over any coordinates. -/
theorem four_functions_box (hab : ∀ i, a i < b i) (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1) :
    ∀ (l : List ι) {f g h k : (ι → ℝ) → ℝ}, Continuous f → Continuous g → Continuous h →
      Continuous k → (∀ x ∈ box a b, 0 < f x) → (∀ x ∈ box a b, 0 < g x) →
      (∀ x ∈ box a b, 0 ≤ h x) →
      (∀ x ∈ box a b, ∀ y ∈ box a b, f x * g y ≤ h (mix η x y) * k (mix η y x)) →
      ∀ x ∈ box a b, ∀ y ∈ box a b, overList a b l f x * overList a b l g y ≤
        overList a b l h (mix η x y) * overList a b l k (mix η y x)
  | [], _, _, _, _, _, _, _, _, _, _, _, H => H
  | i :: l, f, g, h, k, hf, hg, hh, hk, hf0, hg0, hh0, H => by
    intro x hx y hy
    have ih := four_functions_box hab hη l hf hg hh hk hf0 hg0 hh0 H
    exact four_functions_interval (f := fun u ↦ overList a b l f (update x i u))
      (g := fun u ↦ overList a b l g (update y i u))
      (h := fun u ↦ overList a b l h (update (mix η x y) i u))
      (k := fun u ↦ overList a b l k (update (mix η y x) i u)) (hab i).le (hη i).1 (hη i).2
      (continuous_side hf _ i) (continuous_side hg _ i) (continuous_side hh _ i)
      (continuous_side hk _ i) (fun u hu ↦ overList_pos hab l hf hf0 _ (update_mem hx hu))
      (fun u hu ↦ overList_pos hab l hg hg0 _ (update_mem hy hu))
      (fun u hu ↦ overList_nonneg hab l hh0 _ (update_mem (mix_mem hη hx hy) hu))
      fun u hu v hv ↦ by
        have h1 := ih _ (update_mem hx hu) _ (update_mem hy hv)
        rw [mix_update, mix_update] at h1
        exact h1

/-- Lebesgue measure on the sides of the box. -/
abbrev sides (a b : ι → ℝ) (i : ι) : Measure ℝ := volume.restrict (Icc (a i) (b i))

/-- The integral over a list of coordinates as an integral over a product of measures. -/
theorem lmarginal_eq_overList [Countable ι] {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hab : ∀ i, a i < b i) (hf0 : ∀ x ∈ box a b, 0 ≤ f x) : ∀ {l : List ι}, l.Nodup → ∀ x ∈ box a b,
      (∫⋯∫⁻_l.toFinset, (fun y ↦ ENNReal.ofReal (f y)) ∂sides a b) x =
        ENNReal.ofReal (overList a b l f x)
  | [], _, x, _ => by
    rw [List.toFinset_nil, lmarginal_empty]
    rfl
  | i :: l, hl, x, hx => by
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have hfm : Measurable fun y : ι → ℝ ↦ ENNReal.ofReal (f y) := hf.measurable.ennreal_ofReal
    rw [List.toFinset_cons, lmarginal_insert _ hfm (fun h ↦ hi (List.mem_toFinset.1 h))]
    have h1 : ∫⁻ u in Icc (a i) (b i),
        (∫⋯∫⁻_l.toFinset, (fun y ↦ ENNReal.ofReal (f y)) ∂sides a b) (update x i u) =
        ∫⁻ u in Icc (a i) (b i), ENNReal.ofReal (overList a b l f (update x i u)) :=
      setLIntegral_congr_fun measurableSet_Icc fun u hu ↦
        lmarginal_eq_overList hf hab hf0 hl' _ (update_mem hx hu)
    refine Eq.trans h1 ?_
    change _ = ENNReal.ofReal (∫ u in a i..b i, overList a b l f (update x i u))
    have hc := continuous_side (a := a) (b := b) (l := l) hf x i
    rw [intervalIntegral.integral_of_le (hab i).le, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_compact isCompact_Icc)]
    exact (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu ↦
      overList_nonneg hab l hf0 _ (update_mem hx hu))

end Box

/-! ## 3. The law of some coordinates under two potentials -/

section Laws

/-- If two densities satisfy `M u * M' v ≤ E * (M v * M' u)` at almost all pairs of values, the
means of every function under the two laws they define differ by at most the factor `E`. -/
theorem mean_le_mul_of_swap {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {M M' φ : Y → ℝ≥0∞} (hM : Measurable M) (hM' : Measurable M') (hφ : Measurable φ) {E : ℝ≥0∞}
    (h : ∀ᵐ u ∂ν, ∀ᵐ v ∂ν, M u * M' v ≤ E * (M v * M' u)) (h0' : ∫⁻ u, M' u ∂ν ≠ 0)
    (h1' : ∫⁻ u, M' u ∂ν ≠ ∞) :
    (∫⁻ u, φ u * M u ∂ν) / (∫⁻ u, M u ∂ν) ≤
      E * ((∫⁻ u, φ u * M' u ∂ν) / ∫⁻ u, M' u ∂ν) := by
  have key : (∫⁻ u, φ u * M u ∂ν) * (∫⁻ v, M' v ∂ν) ≤
      E * ((∫⁻ v, M v ∂ν) * ∫⁻ u, φ u * M' u ∂ν) := by
    calc (∫⁻ u, φ u * M u ∂ν) * (∫⁻ v, M' v ∂ν)
        = ∫⁻ u, ∫⁻ v, φ u * M u * M' v ∂ν ∂ν :=
          (lintegral_lintegral_mul (hφ.mul hM).aemeasurable hM'.aemeasurable).symm
      _ ≤ ∫⁻ u, ∫⁻ v, E * (φ u * M' u) * M v ∂ν ∂ν := by
          refine lintegral_mono_ae (h.mono fun u hu ↦ lintegral_mono_ae (hu.mono fun v hv ↦ ?_))
          calc φ u * M u * M' v = φ u * (M u * M' v) := mul_assoc _ _ _
            _ ≤ φ u * (E * (M v * M' u)) := mul_le_mul' le_rfl hv
            _ = E * (φ u * M' u) * M v := by ring
      _ = (∫⁻ u, E * (φ u * M' u) ∂ν) * ∫⁻ v, M v ∂ν :=
          lintegral_lintegral_mul (measurable_const.mul (hφ.mul hM')).aemeasurable hM.aemeasurable
      _ = E * ((∫⁻ v, M v ∂ν) * ∫⁻ u, φ u * M' u ∂ν) := by
          rw [lintegral_const_mul E (f := fun u ↦ φ u * M' u) (hφ.mul hM')]
          ring
  refine ENNReal.div_le_of_le_mul ?_
  have h2 : (∫⁻ u, φ u * M u ∂ν) = (∫⁻ u, φ u * M u ∂ν) * (∫⁻ v, M' v ∂ν) / ∫⁻ v, M' v ∂ν :=
    (ENNReal.mul_div_cancel_right h0' h1').symm
  rw [h2]
  refine (ENNReal.div_le_div_right key _).trans (le_of_eq ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The same with an error that is added, for a function with values between zero and one. -/
theorem mean_le_add_of_swap {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {M M' φ : Y → ℝ≥0∞} (hM : Measurable M) (hM' : Measurable M') (hφ : Measurable φ)
    (hφ1 : ∀ u, φ u ≤ 1) {p : ℝ≥0∞} (h : ∀ᵐ u ∂ν, ∀ᵐ v ∂ν, M u * M' v ≤ (1 + p) * (M v * M' u))
    (h0' : ∫⁻ u, M' u ∂ν ≠ 0) (h1' : ∫⁻ u, M' u ∂ν ≠ ∞) :
    (∫⁻ u, φ u * M u ∂ν) / (∫⁻ u, M u ∂ν) ≤
      (∫⁻ u, φ u * M' u ∂ν) / (∫⁻ u, M' u ∂ν) + p := by
  refine (mean_le_mul_of_swap hM hM' hφ h h0' h1').trans ?_
  have h2 : (∫⁻ u, φ u * M' u ∂ν) / (∫⁻ u, M' u ∂ν) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact lintegral_mono fun u ↦ (mul_le_mul' (hφ1 u) le_rfl).trans_eq (one_mul _)
  rw [add_mul, one_mul]
  exact add_le_add le_rfl ((mul_le_mul' le_rfl h2).trans_eq (mul_one _))

variable {ι : Type*} [DecidableEq ι] {a b η : ι → ℝ}

/-- **THE DENSITIES OF THE HELD COORDINATES UNDER TWO POTENTIALS.** Let `V` and `V'` be continuous
potentials with `V x' + V' y' ≤ V x + V' y + δ` for all points `x`, `y` of the box, `x'` and `y'`
the points between them. Integrate `exp (-V)` and `exp (-V')` over the coordinates of a list, and
let the part be one at the others. Then the product of the two integrals at `x` and `y` is at most
`exp δ` times their product after the values of `x` and `y` have changed their places. -/
theorem overList_swap (hab : ∀ i, a i < b i) (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1)
    {V V' : (ι → ℝ) → ℝ} (hV : Continuous V) (hV' : Continuous V') {δ : ℝ}
    (H : ∀ x ∈ box a b, ∀ y ∈ box a b, V (mix η x y) + V' (mix η y x) ≤ V x + V' y + δ)
    {l : List ι} (hl : ∀ i, i ∉ l → η i = 1) {x y : ι → ℝ} (hx : x ∈ box a b)
    (hy : y ∈ box a b) :
    overList a b l (fun z ↦ Real.exp (-V z)) x * overList a b l (fun z ↦ Real.exp (-V' z)) y ≤
      Real.exp δ * (overList a b l (fun z ↦ Real.exp (-V z)) y *
        overList a b l (fun z ↦ Real.exp (-V' z)) x) := by
  have h1 := four_functions_box hab hη l (f := fun z ↦ Real.exp (-V z))
    (g := fun z ↦ Real.exp (-V' z)) (h := fun z ↦ Real.exp δ * Real.exp (-V z))
    (k := fun z ↦ Real.exp (-V' z)) (Real.continuous_exp.comp hV.neg)
    (Real.continuous_exp.comp hV'.neg) (continuous_const.mul (Real.continuous_exp.comp hV.neg))
    (Real.continuous_exp.comp hV'.neg) (fun z _ ↦ Real.exp_pos _) (fun z _ ↦ Real.exp_pos _)
    (fun z _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) (fun z hz w hw ↦ by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [H z hz w hw])) x hx y hy
  have e1 : overList a b l (fun z ↦ Real.exp (-V z)) (mix η x y) =
      overList a b l (fun z ↦ Real.exp (-V z)) y :=
    overList_congr l fun i hi ↦ mix_of_one (hl i hi)
  have e2 : overList a b l (fun z ↦ Real.exp (-V' z)) (mix η y x) =
      overList a b l (fun z ↦ Real.exp (-V' z)) x :=
    overList_congr l fun i hi ↦ mix_of_one (hl i hi)
  rw [overList_const_mul (Real.exp δ), mul_assoc, e1, e2] at h1
  exact h1

variable [Fintype ι]

omit [DecidableEq ι] in
theorem ae_mem_box (a b : ι → ℝ) : ∀ᵐ x ∂Measure.pi (sides a b), x ∈ box a b := by
  have h : Measure.pi (sides a b) =
      (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun i ↦ Icc (a i) (b i)) := (Measure.restrict_pi_pi _ _).symm
  rw [h, ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  exact ae_of_all _ fun x hx i ↦ hx i (mem_univ i)

omit [DecidableEq ι] in
/-- **SOME COORDINATES FORGET A POTENTIAL.** The box carries the two laws with the densities
`exp (-V)` and `exp (-V')`. If `V x' + V' y' ≤ V x + V' y + δ` for all points `x`, `y` of the box,
where `x'` and `y'` are the points between them for parts that are one on the set `S`, the means of
a function that reads the coordinates in `S` and has its values in `[0, 1]` differ by at most
`exp δ - 1`. -/
theorem mean_le_add_of_continuous (hab : ∀ i, a i < b i) (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1)
    {S : Finset ι} (hS : ∀ i ∈ S, η i = 1) {V V' : (ι → ℝ) → ℝ} (hV : Continuous V)
    (hV' : Continuous V') {δ : ℝ} (hδ : 0 ≤ δ)
    (H : ∀ x ∈ box a b, ∀ y ∈ box a b, V (mix η x y) + V' (mix η y x) ≤ V x + V' y + δ)
    {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1)
    (hφS : ∀ x y : ι → ℝ, (∀ i ∈ S, x i = y i) → φ x = φ y) :
    (∫⁻ x, φ x * ENNReal.ofReal (Real.exp (-V x)) ∂Measure.pi (sides a b)) /
        (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂Measure.pi (sides a b)) ≤
      (∫⁻ x, φ x * ENNReal.ofReal (Real.exp (-V' x)) ∂Measure.pi (sides a b)) /
        (∫⁻ x, ENNReal.ofReal (Real.exp (-V' x)) ∂Measure.pi (sides a b)) +
          ENNReal.ofReal (Real.exp δ - 1) := by
  classical
  have ha : a ∈ box a b := fun i ↦ ⟨le_rfl, (hab i).le⟩
  have hin : ∀ᵐ u ∂Measure.pi fun i : S ↦ sides a b i, updateFinset a S u ∈ box a b := by
    refine (ae_mem_box (fun i : S ↦ a i) fun i : S ↦ b i).mono fun u hu i ↦ ?_
    by_cases hi : i ∈ S
    · have h1 : updateFinset a S u i = u ⟨i, hi⟩ := dite_eq_left hi
      rw [h1]
      exact hu ⟨i, hi⟩
    · have h1 : updateFinset a S u i = a i := dite_eq_right hi
      rw [h1]
      exact ha i
  have hl : ∀ i, i ∉ (Sᶜ).toList → η i = 1 := fun i hi ↦
    hS i (by simpa [Finset.mem_toList, Finset.mem_compl] using hi)
  -- the density of the coordinates in `S`, as an integral and as an iterated integral
  have hM : ∀ {W : (ι → ℝ) → ℝ}, Continuous W → ∀ x ∈ box a b,
      (∫⋯∫⁻_Sᶜ, (fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∂sides a b) x =
        ENNReal.ofReal (overList a b (Sᶜ).toList (fun z ↦ Real.exp (-W z)) x) := by
    intro W hW x hx
    have h1 := lmarginal_eq_overList (Real.continuous_exp.comp hW.neg) hab
      (fun z _ ↦ (Real.exp_pos (-W z)).le) (Finset.nodup_toList Sᶜ) x hx
    rw [Finset.toList_toFinset] at h1
    exact h1
  have hmeas : ∀ {W : (ι → ℝ) → ℝ}, Continuous W →
      Measurable fun y ↦ ENNReal.ofReal (Real.exp (-W y)) := fun hW ↦
    (Real.continuous_exp.comp hW.neg).measurable.ennreal_ofReal
  -- the mean of a function of the coordinates in `S`
  have hsplit : ∀ {W : (ι → ℝ) → ℝ}, Continuous W → ∀ {ψ : (ι → ℝ) → ℝ≥0∞}, Measurable ψ →
      (∀ x y : ι → ℝ, (∀ i ∈ S, x i = y i) → ψ x = ψ y) →
      ∫⁻ x, ψ x * ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) =
        ∫⁻ u, ψ (updateFinset a S u) *
          (∫⋯∫⁻_Sᶜ, (fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∂sides a b) (updateFinset a S u)
            ∂Measure.pi fun i : S ↦ sides a b i := by
    intro W hW ψ hψ hψS
    have h0 : Measurable fun x ↦ ψ x * ENNReal.ofReal (Real.exp (-W x)) := hψ.mul (hmeas hW)
    rw [lintegral_eq_lmarginal_univ a, ← Finset.union_compl S,
      lmarginal_union _ _ h0 disjoint_compl_right]
    refine lintegral_congr fun u ↦ ?_
    change ∫⁻ y, ψ (updateFinset (updateFinset a S u) Sᶜ y) *
      ENNReal.ofReal (Real.exp (-W (updateFinset (updateFinset a S u) Sᶜ y)))
        ∂Measure.pi (fun i : (Sᶜ : Finset ι) ↦ sides a b i) = _
    have h1 : ∀ y, ψ (updateFinset (updateFinset a S u) Sᶜ y) = ψ (updateFinset a S u) := fun y ↦
      hψS _ _ fun i hi ↦ dite_eq_right fun h ↦ Finset.mem_compl.1 h hi
    refine Eq.trans (b := ∫⁻ y, ψ (updateFinset a S u) *
      ENNReal.ofReal (Real.exp (-W (updateFinset (updateFinset a S u) Sᶜ y)))
        ∂Measure.pi (fun i : (Sᶜ : Finset ι) ↦ sides a b i)) (lintegral_congr fun y ↦ ?_)
      (lintegral_const_mul _ ((hmeas hW).comp measurable_updateFinset))
    rw [h1 y]
  have hone : ∀ {W : (ι → ℝ) → ℝ}, Continuous W →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) =
        ∫⁻ u, (∫⋯∫⁻_Sᶜ, (fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∂sides a b)
          (updateFinset a S u) ∂Measure.pi fun i : S ↦ sides a b i := by
    intro W hW
    have h1 := hsplit hW (ψ := fun _ ↦ 1) measurable_const fun _ _ _ ↦ rfl
    simp only [one_mul] at h1
    exact h1
  have hmass : ∀ {W : (ι → ℝ) → ℝ}, Continuous W →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) ≠ 0 ∧
        ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) ≠ ∞ := by
    intro W hW
    have h1 := lmarginal_eq_overList (Real.continuous_exp.comp hW.neg) hab
      (fun z _ ↦ (Real.exp_pos (-W z)).le) (Finset.nodup_toList Finset.univ) a ha
    rw [Finset.toList_toFinset] at h1
    have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) =
        ENNReal.ofReal (overList a b Finset.univ.toList (fun z ↦ Real.exp (-W z)) a) :=
      (lintegral_eq_lmarginal_univ a).trans h1
    have h3 : 0 < overList a b Finset.univ.toList (fun z ↦ Real.exp (-W z)) a :=
      overList_pos hab _ (Real.continuous_exp.comp hW.neg) (fun z _ ↦ Real.exp_pos _) a ha
    rw [h2]
    exact ⟨(ENNReal.ofReal_pos.2 h3).ne', ENNReal.ofReal_ne_top⟩
  have hpos : ∀ {W : (ι → ℝ) → ℝ}, Continuous W → ∀ x ∈ box a b,
      0 ≤ overList a b (Sᶜ).toList (fun z ↦ Real.exp (-W z)) x := fun hW x hx ↦
    (overList_pos hab _ (Real.continuous_exp.comp hW.neg) (fun z _ ↦ Real.exp_pos _) x hx).le
  have hE : ENNReal.ofReal (Real.exp δ) = 1 + ENNReal.ofReal (Real.exp δ - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.2 (Real.one_le_exp hδ)), add_sub_cancel]
  have hmM : ∀ {W : (ι → ℝ) → ℝ}, Continuous W → Measurable fun u : ∀ _ : S, ℝ ↦
      (∫⋯∫⁻_Sᶜ, (fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∂sides a b) (updateFinset a S u) :=
    fun hW ↦ ((hmeas hW).lmarginal _).comp measurable_updateFinset
  rw [hsplit hV hφ hφS, hsplit hV' hφ hφS, hone hV, hone hV']
  refine mean_le_add_of_swap (hmM hV) (hmM hV') (hφ.comp measurable_updateFinset)
    (fun u ↦ hφ1 _) (hin.mono fun u hu ↦ hin.mono fun v hv ↦ ?_) ?_ ?_
  · refine (mul_le_mul' (hM hV _ hu).le (hM hV' _ hv).le).trans (le_trans ?_
      (mul_le_mul' hE.le (mul_le_mul' (hM hV _ hv).ge (hM hV' _ hu).ge)))
    rw [← ENNReal.ofReal_mul (hpos hV _ hu), ← ENNReal.ofReal_mul (hpos hV _ hv),
      ← ENNReal.ofReal_mul (Real.exp_pos δ).le]
    exact ENNReal.ofReal_le_ofReal (overList_swap hab hη hV hV' H hl hu hv)
  · exact fun h ↦ (hmass hV').1 ((hone hV').trans h)
  · exact fun h ↦ (hmass hV').2 ((hone hV').trans h)

omit [DecidableEq ι] in
/-- **SOME COORDINATES FORGET A POTENTIAL**, for potentials that are continuous on the box. -/
theorem mean_le_add (hab : ∀ i, a i < b i) (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1)
    {S : Finset ι} (hS : ∀ i ∈ S, η i = 1) {V V' : (ι → ℝ) → ℝ} (hV : ContinuousOn V (box a b))
    (hV' : ContinuousOn V' (box a b)) {δ : ℝ} (hδ : 0 ≤ δ)
    (H : ∀ x ∈ box a b, ∀ y ∈ box a b, V (mix η x y) + V' (mix η y x) ≤ V x + V' y + δ)
    {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1)
    (hφS : ∀ x y : ι → ℝ, (∀ i ∈ S, x i = y i) → φ x = φ y) :
    (∫⁻ x, φ x * ENNReal.ofReal (Real.exp (-V x)) ∂Measure.pi (sides a b)) /
        (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂Measure.pi (sides a b)) ≤
      (∫⁻ x, φ x * ENNReal.ofReal (Real.exp (-V' x)) ∂Measure.pi (sides a b)) /
        (∫⁻ x, ENNReal.ofReal (Real.exp (-V' x)) ∂Measure.pi (sides a b)) +
          ENNReal.ofReal (Real.exp δ - 1) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : (ι → ℝ) → ι → ℝ, ∀ x i, c x i = max (a i) (min (b i) (x i)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hcb : ∀ x, c x ∈ box a b := fun x i ↦ by
    rw [hc]
    exact ⟨le_max_left _ _, max_le (hab i).le (min_le_left _ _)⟩
  have hce : ∀ x ∈ box a b, c x = x := fun x hx ↦ funext fun i ↦ by
    rw [hc, min_eq_right (hx i).2, max_eq_right (hx i).1]
  have hcc : Continuous c := continuous_pi fun i ↦ by
    have h1 : (fun x ↦ c x i) = fun x : ι → ℝ ↦ max (a i) (min (b i) (x i)) :=
      funext fun x ↦ hc x i
    rw [h1]
    exact continuous_const.max (continuous_const.min (continuous_apply i))
  have hWc : ∀ {W : (ι → ℝ) → ℝ}, ContinuousOn W (box a b) → Continuous (W ∘ c) := fun hW ↦
    hW.comp_continuous hcc hcb
  have key := mean_le_add_of_continuous hab hη hS (hWc hV) (hWc hV') hδ (fun x hx y hy ↦ by
    change V (c (mix η x y)) + V' (c (mix η y x)) ≤ V (c x) + V' (c y) + δ
    rw [hce _ (mix_mem hη hx hy), hce _ (mix_mem hη hy hx), hce _ hx, hce _ hy]
    exact H x hx y hy) hφ hφ1 hφS
  have e : ∀ (W : (ι → ℝ) → ℝ) (ψ : (ι → ℝ) → ℝ≥0∞),
      ∫⁻ x, ψ x * ENNReal.ofReal (Real.exp (-(W ∘ c) x)) ∂Measure.pi (sides a b) =
        ∫⁻ x, ψ x * ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) := fun W ψ ↦
    lintegral_congr_ae ((ae_mem_box a b).mono fun x hx ↦ by
      change ψ x * ENNReal.ofReal (Real.exp (-W (c x))) = _
      rw [hce x hx])
  have e' : ∀ W : (ι → ℝ) → ℝ,
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(W ∘ c) x)) ∂Measure.pi (sides a b) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b) := fun W ↦
    lintegral_congr_ae ((ae_mem_box a b).mono fun x hx ↦ by
      change ENNReal.ofReal (Real.exp (-W (c x))) = _
      rw [hce x hx])
  rw [e V φ, e V' φ, e' V, e' V'] at key
  exact key

end Laws

end

end Aperanton.FourFunctionsOfInterpolatedPoints4D
