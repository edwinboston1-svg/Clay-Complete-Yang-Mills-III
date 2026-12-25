/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The turns of the plane from two mirrors and fewer than four powers for each insertion

Namespace `Aperanton.TurnFromTwoMirrors4D`.

Let `g` be a function of the finite lists of labelled places of the plane (the time is the real
part of a place), invariant under the moves of the plane, under the order of the list and under a
quarter turn, and continuous along the turns.

* `LightSystem ι g κ K`: the operators that a mirror of the time gives for `g`: two commuting
  evolutions along the two light rays, analytic and at most one on the open half plane, a vector
  that they leave as it is, for every label an insertion spread over the time `q` with the size
  `size i * q ^ (-κ)`, and a vector for every word, with `g` as the inner product.
* `waves`: a function that is analytic on a band of angles, that a quarter turn leaves as it is,
  and that rises at most exponentially along the imaginary angles, is a finite sum of the waves
  `exp (4 l z i)`; `coeff_zero`: the growth along the imaginary angles bounds the frequencies.
* `LightSystem.full`, `LightSystem.vec`: the vector of a chain of gaps, at complex gaps and at a
  complex angle; it is analytic (`differentiableOn_full`) and rises at most as `exp (κ n |y|)` at
  `n` insertions (`norm_vec_le`).
* `LightSystem.round`: THE ROUNDING: with the second system, of the function turned by an eighth
  of a turn, the growth of the square of a vector is a multiple of `8`, rounded down.
* `LightSystem.vec_sq_le`: the cut moved by one insertion: the square of a vector with `a + 1`
  insertions is at most the product of the sizes of two vectors with `a + 2` and `a` insertions.
* `levels_zero` and `LightSystem.level_zero`: levels that start at `0`, that are at most `κ a / 4`
  with `κ < 4`, and that are convex in the number `a` of the insertions, are zero.
* `turn_invariant`: THE STATEMENT: `g` is invariant under every turn, at every list of pairwise
  distinct places.

FROM WHICH HYPOTHESES: the two light systems, with one number `κ < 4` of powers of the spread for
each insertion, and the four symmetries of `g` named above. Nothing is asked of the size of a
constant.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: only `κ < 4` enters. A field of dimension four in
the four-dimensional space, with a bound of its functions by the product of the inverse fourth
powers of the distances to the nearest other place, has `κ = 3` after the smearing of the two
directions across the plane.

THE CONTROLS: at `κ = 4` the levels `a ↦ a` satisfy the three conditions of `levels_zero` and are
not zero, so the bound `κ < 4` is used; one system alone gives the growth in multiples of `4` and
not of `8`; for a chain with no insertion every statement is on the vacuum.

THE FIELD IT WORKS TOWARDS: the invariance of the limits of the correlators under `O(4)`
(`InvariantLimits` of `MidpointClauseIsTheInvarianceOfTheLimitsOfTheCorrelators4D`), and with it
the midpoint clause of the premise `h2A` of the end theorems.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set
open scoped ComplexConjugate

namespace Aperanton.TurnFromTwoMirrors4D

noncomputable section

/-! ## 1. A function of a complex angle with a quarter turn is a finite sum of waves -/

section Waves

/-- the angles whose real part lies between `a` and `b` -/
def band (a b : ℝ) : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b}

lemma isOpen_band (a b : ℝ) : IsOpen (band a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma isPreconnected_band (a b : ℝ) : IsPreconnected (band a b) := by
  have h : band a b = Complex.re ⁻¹' (Set.Ioo a b) := by
    ext z
    simp [band, Set.mem_Ioo]
  rw [h]
  exact ((convex_Ioo a b).is_linear_preimage Complex.reLm.isLinear).isPreconnected

/-- Real points of an interval come arbitrarily near to each of its points. -/
lemma frequently_real {p : ℂ → Prop} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (h : ∀ θ : ℝ, a < θ → θ < b → p θ) : ∃ᶠ w in 𝓝[≠] (c : ℂ), p w := by
  have h1 : Tendsto (fun n : ℕ ↦ ((c + (b - c) / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
      (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have h2 : Tendsto (fun n : ℕ ↦ c + (b - c) / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((b - c) / 2)
        simpa using this.const_add c
      exact (Complex.continuous_ofReal.tendsto c).comp h2
    · intro h3
      have h4 : c + (b - c) / 2 * (1 / ((n : ℝ) + 1)) = c :=
        Complex.ofReal_injective (Set.mem_singleton_iff.mp h3)
      have h5 : 0 < (b - c) / 2 * (1 / ((n : ℝ) + 1)) :=
        mul_pos (by linarith) (by positivity)
      linarith
  refine h1.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ ?_))
  have h5 : 0 < (b - c) / 2 * (1 / ((n : ℝ) + 1)) := mul_pos (by linarith) (by positivity)
  have h6 : (1 / ((n : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine h _ (by linarith) ?_
  have : (b - c) / 2 * (1 / ((n : ℝ) + 1)) ≤ (b - c) / 2 * 1 :=
    mul_le_mul_of_nonneg_left h6 (by linarith)
  linarith

/-- Two functions that are analytic on a band and agree at its real points agree on the band. -/
lemma eq_on_band {f g : ℂ → ℂ} {a b : ℝ} (hab : a < b) (hf : DifferentiableOn ℂ f (band a b))
    (hg : DifferentiableOn ℂ g (band a b)) (h : ∀ θ : ℝ, a < θ → θ < b → f θ = g θ) {z : ℂ}
    (hz : z ∈ band a b) : f z = g z := by
  have ho := isOpen_band a b
  have hc1 : a < (a + b) / 2 := by linarith
  have hc2 : (a + b) / 2 < b := by linarith
  have hmem : (((a + b) / 2 : ℝ) : ℂ) ∈ band a b := by
    constructor
    · rw [Complex.ofReal_re]
      exact hc1
    · rw [Complex.ofReal_re]
      exact hc2
  exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd ho)
    (isPreconnected_band a b) hmem (frequently_real hc1 hc2 h) hz

lemma re_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

lemma im_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

set_option maxHeartbeats 1000000 in
-- one contour argument and one Fourier series, kept in one piece
/-- **WAVES.** A function that is analytic on the angles of real part between `-π/3` and `π/3`,
    that a quarter turn leaves as it is, and that rises at most as `exp (A |y|)` in the imaginary
    part `y`, is a finite sum of the waves `exp (4 l z i)` with `4 |l| ≤ A`. -/
theorem waves {F : ℂ → ℂ} (dF : DifferentiableOn ℂ F (band (-(Real.pi / 3)) (Real.pi / 3)))
    (per : ∀ z : ℂ, -(Real.pi / 3) < z.re → z.re < -(Real.pi / 6) →
      F (z + ((Real.pi / 2 : ℝ) : ℂ)) = F z) {C A : ℝ}
    (high : ∀ x y : ℝ, |x| ≤ Real.pi / 4 →
      ‖F (x + y * Complex.I)‖ ≤ C * Real.exp (A * |y|)) :
    ∃ c : ℤ → ℂ, ∀ M : ℕ, A < 4 * ((M : ℝ) + 1) → ∀ x y : ℝ, -(Real.pi / 4) ≤ x →
      x < Real.pi / 4 → F (x + y * Complex.I) = ∑ l ∈ Finset.Icc (-(M : ℤ)) M,
        c l * Real.exp (-(4 * l * y)) * Complex.exp (4 * l * x * Complex.I) := by
  have hπ := Real.pi_pos
  let W : ℤ → ℂ → ℂ := fun l z ↦ F z * Complex.exp (-(4 * l * z * Complex.I))
  let J : ℤ → ℝ → ℂ := fun l y ↦ ∫ x in (-(Real.pi / 4))..(Real.pi / 4), W l (x + y * Complex.I)
  have dW : ∀ l, DifferentiableOn ℂ (W l) (band (-(Real.pi / 3)) (Real.pi / 3)) := fun l ↦
    dF.mul (by fun_prop)
  have hquart : ∀ y : ℝ, F (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I)
      = F (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) := by
    intro y
    have h3 := per (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I)
      (by rw [re_add_mul_I]; linarith) (by rw [re_add_mul_I]; linarith)
    have e1 : (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ)
        = ((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I := by push_cast; ring
    rwa [e1] at h3
  have hsides : ∀ (l : ℤ) (y : ℝ), W l (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I)
      = W l (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) := by
    intro l y
    simp only [W]
    rw [hquart]
    congr 1
    have e2 : -(4 * (l : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I) * Complex.I)
        = -(4 * (l : ℂ) * (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) * Complex.I)
          + ((-l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hJ : ∀ (l : ℤ) (y : ℝ), J l y = J l 0 := by
    intro l y
    have h3 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (W l)
      (((-(Real.pi / 4) : ℝ) : ℂ)) (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I) ((dW l).mono ?_)
    · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_self, add_zero,
        zero_add] at h3
      have h4 : (∫ t : ℝ in (0 : ℝ)..y, W l (((Real.pi / 4 : ℝ) : ℂ) + t * Complex.I))
          = ∫ t : ℝ in (0 : ℝ)..y, W l (((-(Real.pi / 4) : ℝ) : ℂ) + t * Complex.I) :=
        intervalIntegral.integral_congr fun t _ ↦ hsides l t
      rw [h4] at h3
      simp only [J]
      linear_combination -h3
    · intro w hw
      have h5 := hw.1
      simp only [Set.mem_preimage, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero] at h5
      rw [Set.uIcc_of_le (by linarith)] at h5
      exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  have hsmall : ∀ (l : ℤ) (y : ℝ),
      ‖J l 0‖ ≤ C * Real.exp (A * |y| + 4 * l * y) * (Real.pi / 2) := by
    intro l y
    rw [← hJ l y]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 4))
      (b := Real.pi / 4) (f := fun x : ℝ ↦ W l (x + y * Complex.I))
      (C := C * Real.exp (A * |y| + 4 * l * y)) fun x hx ↦ ?_
    · have e : |Real.pi / 4 - -(Real.pi / 4)| = Real.pi / 2 := by
        rw [abs_of_pos (by linarith)]
        ring
      rw [e] at h3
      exact h3
    · rw [Set.uIoc_of_le (by linarith)] at hx
      have h4 := high x y (abs_le.mpr ⟨hx.1.le, hx.2⟩)
      simp only [W]
      rw [norm_mul, Complex.norm_exp]
      have e : (-(4 * (l : ℂ) * ((x : ℂ) + y * Complex.I) * Complex.I)).re = 4 * l * y := by
        simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
          Complex.intCast_im]
        norm_num
      rw [e, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have hnone : ∀ l : ℤ, A < 4 * |(l : ℝ)| → J l 0 = 0 := by
    intro l hl
    have h3 : ∀ Y : ℝ, 0 ≤ Y →
        ‖J l 0‖ ≤ C * (Real.pi / 2) * Real.exp ((A - 4 * |(l : ℝ)|) * Y) := by
      intro Y hY0
      rcases le_total 0 (l : ℝ) with h0 | h0
      · have h5 := hsmall l (-Y)
        rw [abs_neg, abs_of_nonneg hY0] at h5
        refine h5.trans (le_of_eq ?_)
        rw [abs_of_nonneg h0]
        have e : A * Y + 4 * (l : ℝ) * -Y = (A - 4 * l) * Y := by ring
        rw [e]
        ring
      · have h5 := hsmall l Y
        rw [abs_of_nonneg hY0] at h5
        refine h5.trans (le_of_eq ?_)
        rw [abs_of_nonpos h0]
        have e : A * Y + 4 * (l : ℝ) * Y = (A - 4 * -l) * Y := by ring
        rw [e]
        ring
    have h4 : Tendsto (fun Y : ℝ ↦ C * (Real.pi / 2) * Real.exp ((A - 4 * |(l : ℝ)|) * Y)) atTop
        (𝓝 (C * (Real.pi / 2) * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul _
    rw [mul_zero] at h4
    refine norm_le_zero_iff.mp (ge_of_tendsto h4 ?_)
    filter_upwards [Filter.eventually_ge_atTop 0] with Y hY
    exact h3 Y hY
  have hT : Fact (0 < Real.pi / 2) := ⟨by linarith⟩
  refine ⟨fun l ↦ ((1 / (Real.pi / 2) : ℝ) : ℂ) * J l 0, fun M hM x y hx1 hx2 ↦ ?_⟩
  let f : ℝ → ℂ := fun x ↦ F (x + y * Complex.I)
  have hend : -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
  have hf : f (-(Real.pi / 4)) = f (-(Real.pi / 4) + Real.pi / 2) := by
    rw [hend]
    exact (hquart y).symm
  have hc : ContinuousOn f (Set.Icc (-(Real.pi / 4)) (-(Real.pi / 4) + Real.pi / 2)) := by
    refine dF.continuousOn.comp (by fun_prop) fun x hx ↦ ?_
    rw [hend] at hx
    constructor
    · rw [re_add_mul_I]
      linarith [hx.1]
    · rw [re_add_mul_I]
      linarith [hx.2]
  let g : C(AddCircle (Real.pi / 2), ℂ) :=
    ⟨AddCircle.liftIco (Real.pi / 2) (-(Real.pi / 4)) f, AddCircle.liftIco_continuous hf hc⟩
  have hcoef : ∀ l : ℤ, fourierCoeff g l
      = ((1 / (Real.pi / 2) : ℝ) : ℂ) * J l 0 * Real.exp (-(4 * l * y)) := by
    intro l
    change fourierCoeff (AddCircle.liftIco (Real.pi / 2) (-(Real.pi / 4)) f) l = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, add_sub_cancel_left, hend]
    rw [← hJ l y, Complex.real_smul, mul_assoc]
    congr 1
    simp only [J]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f, W, smul_eq_mul]
    rw [fourier_coe_apply, Complex.ofReal_exp]
    have hexp : ∀ a b c d : ℂ, a = c + d →
        Complex.exp a * b = b * Complex.exp c * Complex.exp d := by
      intro a b c d h
      rw [h, Complex.exp_add]
      ring
    refine hexp _ _ _ _ ?_
    have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hzero : ∀ l : ℤ, l ∉ Finset.Icc (-(M : ℤ)) M → fourierCoeff g l = 0 := by
    intro l hl
    have h1 : (M : ℤ) + 1 ≤ |l| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl
      rcases hl with h | h
      · have := neg_le_abs l
        omega
      · have := le_abs_self l
        omega
    have h2 : (M : ℝ) + 1 ≤ |(l : ℝ)| := by exact_mod_cast h1
    rw [hcoef, hnone l (by linarith)]
    ring
  have hsum := has_pointwise_sum_fourier_series_of_summable
    (summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) M) hzero) (x : AddCircle (Real.pi / 2))
  have hsum2 : HasSum (fun l ↦ fourierCoeff g l • fourier l (x : AddCircle (Real.pi / 2)))
      (∑ l ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff g l
        • fourier l (x : AddCircle (Real.pi / 2))) :=
    hasSum_sum_of_ne_finset_zero fun l hl ↦ by rw [hzero l hl, zero_smul]
  have h4 := hsum.unique hsum2
  have h5 : g (x : AddCircle (Real.pi / 2)) = f x := by
    change AddCircle.liftIco (Real.pi / 2) (-(Real.pi / 4)) f (x : AddCircle (Real.pi / 2)) = f x
    exact AddCircle.liftIco_coe_apply ⟨hx1, by rw [hend]; exact hx2⟩
  rw [h5] at h4
  rw [show F (x + y * Complex.I) = f x from rfl, h4]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hcoef, fourier_coe_apply, smul_eq_mul]
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have q1 : 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * x / ((Real.pi / 2 : ℝ) : ℂ)
      = 4 * l * x * Complex.I := by
    push_cast
    field_simp
    ring
  rw [q1]

/-- The wave of the highest frequency is seen: if a finite sum of waves on the imaginary axis
    rises more slowly than its highest wave, that wave is absent. -/
lemma top_zero {s : Finset ℤ} {c : ℤ → ℂ} {C A : ℝ} {n : ℤ} (hn : n ∈ s) (hmax : ∀ l ∈ s, l ≤ n)
    (hA : A < 4 * (n : ℝ)) (h : ∀ y : ℝ, y ≤ 0 →
      ‖∑ l ∈ s, c l * Real.exp (-(4 * l * y))‖ ≤ C * Real.exp (A * |y|)) : c n = 0 := by
  have t1 : Tendsto (fun y : ℝ ↦ ∑ l ∈ s, c l * (Real.exp (4 * ((n : ℝ) - l) * y) : ℂ)) atBot
      (𝓝 (∑ l ∈ s, if l = n then c l else 0)) := by
    refine tendsto_finsetSum _ fun l hl ↦ ?_
    by_cases e : l = n
    · subst e
      simp
    · have h1 : (l : ℝ) < n := by
        have := lt_of_le_of_ne (hmax l hl) e
        exact_mod_cast this
      have h2 : Tendsto (fun y : ℝ ↦ Real.exp (4 * ((n : ℝ) - l) * y)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
      have h3 : Tendsto (fun y : ℝ ↦ c l * (Real.exp (4 * ((n : ℝ) - l) * y) : ℂ)) atBot
          (𝓝 (c l * ((0 : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.tendsto 0).comp h2).const_mul _
      rw [Complex.ofReal_zero, mul_zero] at h3
      simpa [e] using h3
  rw [Finset.sum_ite_eq' s n, ite_eq_left hn] at t1
  have t2 : Tendsto (fun y : ℝ ↦ C * Real.exp ((4 * n - A) * y)) atBot (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))).const_mul _
  rw [mul_zero] at t2
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto t1.norm t2 ?_)
  filter_upwards [Filter.eventually_le_atBot 0] with y hy
  have h1 := h y hy
  have e1 : ∑ l ∈ s, c l * (Real.exp (4 * ((n : ℝ) - l) * y) : ℂ)
      = (Real.exp (4 * n * y) : ℂ) * ∑ l ∈ s, c l * Real.exp (-(4 * l * y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have e2 : Real.exp (4 * ((n : ℝ) - l) * y)
        = Real.exp (4 * n * y) * Real.exp (-(4 * l * y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e2, Complex.ofReal_mul]
    ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (4 * n * y) * ‖∑ l ∈ s, c l * Real.exp (-(4 * l * y))‖
      ≤ Real.exp (4 * n * y) * (C * Real.exp (A * |y|)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C * Real.exp ((4 * n - A) * y) := by
        rw [abs_of_nonpos hy]
        have e3 : (4 * (n : ℝ) - A) * y = 4 * n * y + A * -y := by ring
        rw [e3, Real.exp_add]
        ring

/-- A finite sum of waves that rises at most as `exp (A |y|)` along the imaginary axis holds no
    wave with `4 |l| > A`. -/
lemma coeff_zero {M : ℕ} {c : ℤ → ℂ} {C A : ℝ} (h : ∀ y : ℝ,
    ‖∑ l ∈ Finset.Icc (-(M : ℤ)) M, c l * Real.exp (-(4 * l * y))‖ ≤ C * Real.exp (A * |y|))
    {l : ℤ} (hl : l ∈ Finset.Icc (-(M : ℤ)) M) (hA : A < 4 * |(l : ℝ)|) : c l = 0 := by
  classical
  by_contra hne
  let t := (Finset.Icc (-(M : ℤ)) M).filter fun k ↦ c k ≠ 0
  have hlt : l ∈ t := Finset.mem_filter.mpr ⟨hl, hne⟩
  have hsum : ∀ y : ℝ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * Real.exp (-(4 * k * y))
      = ∑ k ∈ t, c k * Real.exp (-(4 * k * y)) := by
    intro y
    symm
    refine Finset.sum_filter_of_ne fun k _ hk h0 ↦ hk ?_
    rw [h0, zero_mul]
  rcases le_total 0 l with h0 | h0
  · have hn := Finset.max'_mem t ⟨l, hlt⟩
    have hle : l ≤ t.max' ⟨l, hlt⟩ := Finset.le_max' t l hlt
    have h1 : A < 4 * ((t.max' ⟨l, hlt⟩ : ℤ) : ℝ) := by
      have h2 : (l : ℝ) ≤ ((t.max' ⟨l, hlt⟩ : ℤ) : ℝ) := by exact_mod_cast hle
      have h3 : (0 : ℝ) ≤ l := by exact_mod_cast h0
      rw [abs_of_nonneg h3] at hA
      linarith
    exact (Finset.mem_filter.mp hn).2 (top_zero hn (fun k hk ↦ Finset.le_max' t k hk) h1
      fun y _ ↦ by rw [← hsum]; exact h y)
  · let t' := t.image fun k ↦ -k
    have hlt' : -l ∈ t' := Finset.mem_image_of_mem _ hlt
    have hn := Finset.max'_mem t' ⟨-l, hlt'⟩
    have hle : -l ≤ t'.max' ⟨-l, hlt'⟩ := Finset.le_max' t' _ hlt'
    have h1 : A < 4 * ((t'.max' ⟨-l, hlt'⟩ : ℤ) : ℝ) := by
      have h2 : -(l : ℝ) ≤ ((t'.max' ⟨-l, hlt'⟩ : ℤ) : ℝ) := by exact_mod_cast hle
      have h3 : (l : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [abs_of_nonpos h3] at hA
      linarith
    obtain ⟨k, hk, hkn⟩ := Finset.mem_image.mp hn
    have h4 := top_zero (c := fun k ↦ c (-k)) hn (fun k hk ↦ Finset.le_max' t' k hk) h1
      (C := C) fun y _ ↦ by
        rw [Finset.sum_image fun a _ b _ hab ↦ neg_injective hab]
        have h5 := h (-y)
        rw [hsum, abs_neg] at h5
        refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))) h5
        rw [neg_neg]
        congr 3
        push_cast
        ring
    rw [← hkn, neg_neg] at h4
    exact (Finset.mem_filter.mp hk).2 h4

end Waves

/-! ## 2. The integer step -/

section Integers

/-- **THE INTEGER STEP.** Levels `m` of growth at `a` insertions: if the level `0` is reached with
    no insertion, the level `⌊κ a / 4⌋` at `a` insertions with `κ < 4`, and the level at `a + 1`
    insertions is at most the mean, rounded down, of the levels at `a` and at `a + 2`, then the
    level is `0` at every number of insertions. -/
theorem levels_zero {P : ℕ → ℕ → Prop} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 4) (h0 : P 0 0)
    (top : ∀ a : ℕ, P a ⌊κ * a / 4⌋₊)
    (conv : ∀ a m n : ℕ, P a m → P (a + 2) n → P (a + 1) ((m + n) / 2)) : ∀ a, P a 0 := by
  classical
  have hex : ∀ a, ∃ m, P a m := fun a ↦ ⟨_, top a⟩
  let u : ℕ → ℕ := fun a ↦ Nat.find (hex a)
  have hu : ∀ a, P a (u a) := fun a ↦ Nat.find_spec (hex a)
  have hmin : ∀ a m, P a m → u a ≤ m := fun a m h ↦ Nat.find_min' (hex a) h
  have hconv : ∀ a, 2 * u (a + 1) ≤ u a + u (a + 2) := by
    intro a
    have h1 := hmin _ _ (conv a _ _ (hu a) (hu (a + 2)))
    have h2 := Nat.div_mul_le_self (u a + u (a + 2)) 2
    omega
  have hz : ∀ a, u a = 0 := by
    intro a
    induction a with
    | zero => exact Nat.le_zero.mp (hmin 0 0 h0)
    | succ a ih =>
      by_contra hne
      have h1 : 1 ≤ u (a + 1) := Nat.one_le_iff_ne_zero.mpr hne
      have h2 : ∀ j, u (a + j) + 1 ≤ u (a + j + 1) := by
        intro j
        induction j with
        | zero =>
          rw [Nat.add_zero, ih]
          exact h1
        | succ j hj =>
          have h3 := hconv (a + j)
          have e : a + (j + 1) = a + j + 1 := rfl
          rw [e]
          have e2 : a + j + 1 + 1 = a + j + 2 := rfl
          rw [e2]
          omega
      have h3 : ∀ j, j ≤ u (a + j) := by
        intro j
        induction j with
        | zero => exact Nat.zero_le _
        | succ j hj =>
          have := h2 j
          have e : a + (j + 1) = a + j + 1 := rfl
          rw [e]
          omega
      have h4 : ∀ j : ℕ, (j : ℝ) * (4 - κ) ≤ κ * a := by
        intro j
        have h5 : u (a + j) ≤ ⌊κ * ((a + j : ℕ) : ℝ) / 4⌋₊ := hmin _ _ (top (a + j))
        have h6 : (⌊κ * ((a + j : ℕ) : ℝ) / 4⌋₊ : ℝ) ≤ κ * ((a + j : ℕ) : ℝ) / 4 :=
          Nat.floor_le (by positivity)
        have h7 : (j : ℝ) ≤ (⌊κ * ((a + j : ℕ) : ℝ) / 4⌋₊ : ℝ) := by
          exact_mod_cast (h3 j).trans h5
        push_cast at h6 h7
        nlinarith
      obtain ⟨j, hj⟩ := exists_nat_gt (κ * a / (4 - κ))
      have h5 : 0 < 4 - κ := by linarith
      rw [div_lt_iff₀ h5] at hj
      linarith [h4 j]
  intro a
  have := hu a
  rwa [hz a] at this

end Integers

/-! ## 3. Labelled places of the plane, words and chains of gaps -/

section Places

variable {ι : Type*}

/-- a labelled place of the plane (the time is the real part), moved by `a` -/
def mv (a : ℂ) (p : ℂ × ι) : ℂ × ι := (p.1 + a, p.2)

/-- a labelled place in the mirror of the time -/
def mir (p : ℂ × ι) : ℂ × ι := (-conj p.1, p.2)

/-- a labelled place, turned by the angle `θ` -/
def turn (θ : ℝ) (p : ℂ × ι) : ℂ × ι := (Complex.exp (θ * Complex.I) * p.1, p.2)

/-- a word: labelled places of positive time, no two of them at one place -/
structure IsWord (l : List (ℂ × ι)) : Prop where
  pos : ∀ p ∈ l, 0 < p.1.re
  apart : (l.map Prod.fst).Nodup

lemma map_mv_mv (a b : ℂ) (l : List (ℂ × ι)) : (l.map (mv b)).map (mv a) = l.map (mv (b + a)) := by
  rw [List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  change (p.1 + b + a, p.2) = (p.1 + (b + a), p.2)
  rw [add_assoc]

lemma map_mv_zero (l : List (ℂ × ι)) : l.map (mv 0) = l := by
  have h : (mv 0 : ℂ × ι → ℂ × ι) = id := by
    funext p
    change (p.1 + 0, p.2) = p
    rw [add_zero]
  rw [h, List.map_id]

lemma turn_mv (θ : ℝ) (a : ℂ) (p : ℂ × ι) :
    turn θ (mv a p) = mv (Complex.exp (θ * Complex.I) * a) (turn θ p) := by
  change (Complex.exp (θ * Complex.I) * (p.1 + a), p.2)
    = (Complex.exp (θ * Complex.I) * p.1 + Complex.exp (θ * Complex.I) * a, p.2)
  rw [mul_add]

lemma map_turn_turn (θ η : ℝ) (l : List (ℂ × ι)) :
    (l.map (turn η)).map (turn θ) = l.map (turn (η + θ)) := by
  rw [List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  change (Complex.exp (θ * Complex.I) * (Complex.exp (η * Complex.I) * p.1), p.2)
    = (Complex.exp (((η + θ : ℝ) : ℂ) * Complex.I) * p.1, p.2)
  rw [← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

lemma map_turn_zero (l : List (ℂ × ι)) : l.map (turn 0) = l := by
  have h : (turn 0 : ℂ × ι → ℂ × ι) = id := by
    funext p
    change (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * p.1, p.2) = p
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [h, List.map_id]

lemma mir_turn (θ : ℝ) (p : ℂ × ι) : mir (turn (-θ) p) = turn θ (mir p) := by
  change (-conj (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * p.1), p.2)
    = (Complex.exp (θ * Complex.I) * -conj p.1, p.2)
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h : -(((-θ : ℝ) : ℂ) * Complex.I) = θ * Complex.I := by
    push_cast
    ring
  rw [h, mul_neg]

/-- the places of a chain of gaps: every gap leads from one place to the next, the first gap
    from the origin -/
def pos : List (ℂ × ι) → List (ℂ × ι)
  | [] => []
  | p :: c => p :: (pos c).map (mv p.1)

lemma pos_re {r : ℝ} (hr : 0 ≤ r) : ∀ c : List (ℂ × ι), (∀ p ∈ c, r < p.1.re) →
    ∀ p ∈ pos c, r < p.1.re
  | [], _, p, hp => absurd hp List.not_mem_nil
  | p :: c, h, q, hq => by
    rw [pos, List.mem_cons] at hq
    have h0 := h p List.mem_cons_self
    rcases hq with rfl | hq
    · exact h0
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      have h1 := pos_re hr c (fun e he ↦ h e (List.mem_cons_of_mem _ he)) q' hq'
      change r < (q'.1 + p.1).re
      rw [Complex.add_re]
      linarith

lemma nodup_mv {l : List (ℂ × ι)} (h : (l.map Prod.fst).Nodup) (a : ℂ) :
    ((l.map (mv a)).map Prod.fst).Nodup := by
  have e : (l.map (mv a)).map Prod.fst = (l.map Prod.fst).map (· + a) := by
    rw [List.map_map, List.map_map]
    rfl
  rw [e]
  exact h.map (add_left_injective a)

lemma pos_apart : ∀ c : List (ℂ × ι), (∀ p ∈ c, 0 < p.1.re) → ((pos c).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | p :: c, h => by
    have hc : ∀ e ∈ c, 0 < e.1.re := fun e he ↦ h e (List.mem_cons_of_mem _ he)
    have ih := nodup_mv (pos_apart c hc) p.1
    rw [pos, List.map_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, ih⟩
    obtain ⟨w, hw, hwp⟩ := List.mem_map.mp hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have h1 := pos_re le_rfl c hc q hq
    have h2 : (q.1 + p.1).re = p.1.re := congrArg Complex.re hwp
    rw [Complex.add_re] at h2
    linarith

lemma isWord_pos (c : List (ℂ × ι)) (h : ∀ p ∈ c, 0 < p.1.re) : IsWord (pos c) :=
  ⟨pos_re le_rfl c h, pos_apart c h⟩

lemma pos_turn (θ : ℝ) : ∀ c : List (ℂ × ι), pos (c.map (turn θ)) = (pos c).map (turn θ)
  | [] => rfl
  | p :: c => by
    rw [List.map_cons, pos, pos, pos_turn θ c, List.map_cons, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ ↦ ?_
    exact (turn_mv θ p.1 q).symm

/-- the places of a chain, moved back by the time `q` -/
lemma sub_re {q : ℝ} (hq : 0 < q) (c : List (ℂ × ι)) (h : ∀ p ∈ c, 2 * q < p.1.re) :
    ∀ p ∈ (pos c).map (mv (-(q : ℂ))), q < p.1.re := by
  intro p hp
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  have h1 := pos_re (by linarith) c h p' hp'
  change q < (p'.1 + -(q : ℂ)).re
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  linarith

lemma isWord_sub {q : ℝ} (hq : 0 < q) (c : List (ℂ × ι)) (h : ∀ p ∈ c, 2 * q < p.1.re) :
    IsWord ((pos c).map (mv (-(q : ℂ)))) :=
  ⟨fun p hp ↦ hq.trans (sub_re hq c h p hp),
    nodup_mv (pos_apart c fun p hp ↦ lt_trans (by linarith) (h p hp)) _⟩

lemma re_div_two (w : ℂ) : (w / 2).re = w.re / 2 := by
  have h : w / 2 = w * ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.re_mul_ofReal]
  ring

/-- the last word on a new first place: earlier than every other -/
lemma isWord_ins {q : ℝ} (hq : 0 < q) {l : List (ℂ × ι)} (h : IsWord l) (i : ι) :
    IsWord (((q : ℂ), i) :: l.map (mv (2 * (q : ℂ)))) := by
  have h1 : ∀ p ∈ l.map (mv (2 * (q : ℂ))), 2 * q < p.1.re := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    have h2 := h.pos p' hp'
    change 2 * q < (p'.1 + 2 * (q : ℂ)).re
    have e : (2 * (q : ℂ)) = ((2 * q : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.add_re, e, Complex.ofReal_re]
    linarith
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · change 0 < ((q : ℂ)).re
      rw [Complex.ofReal_re]
      exact hq
    · linarith [h1 p hp]
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, nodup_mv h.apart _⟩
    obtain ⟨p, hp, hpq⟩ := List.mem_map.mp hm
    have h2 := h1 p hp
    have h3 : p.1.re = q := by
      rw [hpq]
      exact Complex.ofReal_re q
    linarith

end Places

/-! ## 4. A light system: the evolutions along the two light rays and the insertions -/

/-- **A LIGHT SYSTEM** of a function `g` of labelled places of the plane: on a complex Hilbert
    space, two commuting evolutions `Ep`, `Em` of one complex time each, analytic and never larger
    than one on the open half plane, semigroups there, with the mirror as adjoint; a vector `Om`
    that both leave as it is; for every label `i` and every `q > 0` an insertion `B i q`, its own
    adjoint, spread over the time `q` before and after, of size at most `size i * q ^ (-κ)` for
    `q ≤ 1`; and a vector `emb l` for every word `l`, on which the evolutions act by moving the
    word and the insertions by a new first letter, with `g` as the inner product. In the letters of
    a field theory `Ep z = exp (-z (H + P))`, `Em z = exp (-z (H - P))`. -/
structure LightSystem (ι : Type*) (g : List (ℂ × ι) → ℝ) (κ : ℝ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  Ep : ℂ → (K →L[ℂ] K)
  Em : ℂ → (K →L[ℂ] K)
  Ep_diff : DifferentiableOn ℂ Ep {z : ℂ | 0 < z.re}
  Em_diff : DifferentiableOn ℂ Em {z : ℂ | 0 < z.re}
  Ep_norm : ∀ z : ℂ, 0 < z.re → ‖Ep z‖ ≤ 1
  Em_norm : ∀ z : ℂ, 0 < z.re → ‖Em z‖ ≤ 1
  Ep_add : ∀ z w : ℂ, 0 < z.re → 0 < w.re → Ep (z + w) = Ep z * Ep w
  Em_add : ∀ z w : ℂ, 0 < z.re → 0 < w.re → Em (z + w) = Em z * Em w
  Ep_star : ∀ z : ℂ, 0 < z.re → star (Ep z) = Ep (conj z)
  Em_star : ∀ z : ℂ, 0 < z.re → star (Em z) = Em (conj z)
  comm : ∀ z w : ℂ, 0 < z.re → 0 < w.re → Em w * Ep z = Ep z * Em w
  Om : K
  Ep_Om : ∀ z : ℂ, 0 < z.re → Ep z Om = Om
  Em_Om : ∀ z : ℂ, 0 < z.re → Em z Om = Om
  B : ι → ℝ → (K →L[ℂ] K)
  B_star : ∀ (i : ι) (q : ℝ), 0 < q → star (B i q) = B i q
  B_shift : ∀ (i : ι) (q s : ℝ), 0 < q → 0 < s → B i (q + s)
    = Ep ((s : ℂ) / 2) * Em ((s : ℂ) / 2) * B i q * (Ep ((s : ℂ) / 2) * Em ((s : ℂ) / 2))
  size : ι → ℝ
  size_nonneg : ∀ i, 0 ≤ size i
  B_norm : ∀ (i : ι) (q : ℝ), 0 < q → q ≤ 1 → ‖B i q‖ ≤ size i * q ^ (-κ)
  emb : List (ℂ × ι) → K
  emb_nil : emb [] = Om
  emb_move : ∀ l, IsWord l → ∀ w : ℂ, 0 < w.re →
    (Ep (conj w / 2) * Em (w / 2)) (emb l) = emb (l.map (mv w))
  emb_ins : ∀ l, IsWord l → ∀ (i : ι) (q : ℝ), 0 < q →
    B i q (emb l) = emb (((q : ℂ), i) :: l.map (mv (2 * (q : ℂ))))
  emb_inner : ∀ l l', IsWord l → IsWord l' →
    inner ℂ (emb l) (emb l') = ((g (l.map mir ++ l') : ℝ) : ℂ)

/-- every gap of the chain leaves more than `q` along both light rays -/
def Fine {ι : Type*} (q : ℝ) (c : List (ℂ × ℂ × ι)) : Prop :=
  ∀ e ∈ c, q < e.1.re ∧ q < e.2.1.re

/-- the room that every gap of the chain leaves along both light rays, at most `1` -/
def room {ι : Type*} : List (ℂ × ℂ × ι) → ℝ
  | [] => 1
  | e :: c => min (min e.1.re e.2.1.re) (room c)

lemma fine_of_lt_room {ι : Type*} {q : ℝ} : ∀ c : List (ℂ × ℂ × ι), q < room c → Fine q c
  | [], _ => fun e he ↦ absurd he List.not_mem_nil
  | e :: c, h => by
    rw [room, lt_min_iff, lt_min_iff] at h
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h.1
    · exact fine_of_lt_room c h.2 e' he'

lemma room_le_one {ι : Type*} : ∀ c : List (ℂ × ℂ × ι), room c ≤ 1
  | [] => le_rfl
  | _ :: c => (min_le_right _ _).trans (room_le_one c)

lemma room_pos {ι : Type*} : ∀ c : List (ℂ × ℂ × ι), (∀ e ∈ c, 0 < e.1.re ∧ 0 < e.2.1.re) →
    0 < room c
  | [], _ => one_pos
  | e :: c, h => lt_min (lt_min (h e List.mem_cons_self).1 (h e List.mem_cons_self).2)
      (room_pos c fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))

lemma continuousOn_room {ι J : Type*} {a b : J → ℂ → ℂ} {lab : J → ι} {U : Set ℂ}
    (ha : ∀ j, ContinuousOn (a j) U) (hb : ∀ j, ContinuousOn (b j) U) :
    ∀ c : List J, ContinuousOn (fun s ↦ room (c.map fun j ↦ (a j s, b j s, lab j))) U
  | [] => continuousOn_const
  | j :: c => fun s hs ↦ Filter.Tendsto.min
      (Filter.Tendsto.min (Complex.continuous_re.comp_continuousOn (ha j) s hs)
        (Complex.continuous_re.comp_continuousOn (hb j) s hs)) (continuousOn_room ha hb c s hs)

/-- a real gap, read along the two light rays -/
def ray {ι : Type*} (p : ℂ × ι) : ℂ × ℂ × ι := (conj p.1 / 2, p.1 / 2, p.2)

lemma half_re (s : ℝ) : ((s : ℂ) / 2).re = s / 2 := by
  rw [re_div_two, Complex.ofReal_re]

lemma sub_ofReal_re (a : ℂ) (q : ℝ) : (a - (q : ℂ)).re = a.re - q := by
  rw [Complex.sub_re, Complex.ofReal_re]

namespace LightSystem

variable {ι : Type*} {g : List (ℂ × ι) → ℝ} {κ : ℝ} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] (S : LightSystem ι g κ K)

/-- the evolution along both light rays -/
def V (a b : ℂ) : K →L[ℂ] K := S.Ep a * S.Em b

/-- the evolution in the time alone -/
def T (s : ℝ) : K →L[ℂ] K := S.V ((s : ℂ) / 2) ((s : ℂ) / 2)

lemma V_mul {a b a' b' : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (ha' : 0 < a'.re) (hb' : 0 < b'.re) :
    S.V a b * S.V a' b' = S.V (a + a') (b + b') := by
  unfold V
  rw [S.Ep_add a a' ha ha', S.Em_add b b' hb hb']
  calc S.Ep a * S.Em b * (S.Ep a' * S.Em b') = S.Ep a * (S.Em b * S.Ep a') * S.Em b' := by
        simp only [mul_assoc]
    _ = S.Ep a * (S.Ep a' * S.Em b) * S.Em b' := by rw [S.comm a' b ha' hb]
    _ = _ := by simp only [mul_assoc]

lemma V_star {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    star (S.V a b) = S.V (conj a) (conj b) := by
  have ha' : 0 < (conj a).re := by rwa [Complex.conj_re]
  have hb' : 0 < (conj b).re := by rwa [Complex.conj_re]
  unfold V
  rw [star_mul, S.Ep_star a ha, S.Em_star b hb, S.comm _ _ ha' hb']

lemma V_apply_le {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (x : K) : ‖S.V a b x‖ ≤ ‖x‖ := by
  have h : ‖S.V a b‖ ≤ 1 := by
    unfold V
    calc ‖S.Ep a * S.Em b‖ ≤ ‖S.Ep a‖ * ‖S.Em b‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (S.Ep_norm a ha) (S.Em_norm b hb) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖S.V a b x‖ ≤ ‖S.V a b‖ * ‖x‖ := (S.V a b).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖x‖ := one_mul _

lemma V_Om {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : S.V a b S.Om = S.Om := by
  change S.Ep a (S.Em b S.Om) = S.Om
  rw [S.Em_Om b hb, S.Ep_Om a ha]

lemma T_Om {s : ℝ} (hs : 0 < s) : S.T s S.Om = S.Om :=
  S.V_Om (by rw [half_re]; linarith) (by rw [half_re]; linarith)

lemma T_apply_le {s : ℝ} (hs : 0 < s) (x : K) : ‖S.T s x‖ ≤ ‖x‖ :=
  S.V_apply_le (by rw [half_re]; linarith) (by rw [half_re]; linarith) x

lemma T_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : S.T (s + t) = S.T s * S.T t := by
  have h1 : 0 < ((s : ℂ) / 2).re := by rw [half_re]; linarith
  have h2 : 0 < ((t : ℂ) / 2).re := by rw [half_re]; linarith
  unfold T
  rw [S.V_mul h1 h1 h2 h2]
  congr 1 <;> push_cast <;> ring

lemma T_V_T {q s : ℝ} (hs : 0 < s) {a b : ℂ} (ha : q + s < a.re) (hb : q + s < b.re) :
    S.T s * S.V (a - ((q + s : ℝ) : ℂ)) (b - ((q + s : ℝ) : ℂ)) * S.T s
      = S.V (a - (q : ℂ)) (b - (q : ℂ)) := by
  have h2 : 0 < ((s : ℂ) / 2).re := by rw [half_re]; linarith
  have h3 : 0 < (a - ((q + s : ℝ) : ℂ)).re := by rw [sub_ofReal_re]; linarith
  have h4 : 0 < (b - ((q + s : ℝ) : ℂ)).re := by rw [sub_ofReal_re]; linarith
  have h5 : 0 < ((s : ℂ) / 2 + (a - ((q + s : ℝ) : ℂ))).re := by rw [Complex.add_re]; linarith
  have h6 : 0 < ((s : ℂ) / 2 + (b - ((q + s : ℝ) : ℂ))).re := by rw [Complex.add_re]; linarith
  unfold T
  rw [S.V_mul h2 h2 h3 h4, S.V_mul h5 h6 h2 h2]
  congr 1 <;> push_cast <;> ring

/-- the vector of a chain of gaps, read through insertions that are spread over the time `q`; the
    whole vector is the evolution by `q` of it (`full`) -/
def ket (S : LightSystem ι g κ K) (q : ℝ) : List (ℂ × ℂ × ι) → K
  | [] => S.Om
  | e :: c => S.V (e.1 - (q : ℂ)) (e.2.1 - (q : ℂ)) (S.B e.2.2 q (ket S q c))

lemma ket_shift {q s : ℝ} (hq : 0 < q) (hs : 0 < s) : ∀ c : List (ℂ × ℂ × ι), Fine (q + s) c →
    S.T s (S.ket (q + s) c) = S.ket q c
  | [], _ => S.T_Om hs
  | e :: c, h => by
    have h1 := h e List.mem_cons_self
    have ih := ket_shift hq hs c fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')
    have e1 : S.ket (q + s) (e :: c)
        = S.V (e.1 - ((q + s : ℝ) : ℂ)) (e.2.1 - ((q + s : ℝ) : ℂ))
          ((S.T s * S.B e.2.2 q * S.T s) (S.ket (q + s) c)) := by
      change S.V _ _ (S.B e.2.2 (q + s) (S.ket (q + s) c)) = _
      rw [S.B_shift e.2.2 q s hq hs]
      rfl
    rw [e1]
    change (S.T s * S.V _ _ * S.T s) (S.B e.2.2 q (S.T s (S.ket (q + s) c))) = _
    rw [S.T_V_T hs h1.1 h1.2, ih]
    rfl

lemma T_ket_eq {q q' : ℝ} (hq : 0 < q) (hqq : q < q') {c : List (ℂ × ℂ × ι)} (h : Fine q' c) :
    S.T q' (S.ket q' c) = S.T q (S.ket q c) := by
  have hs : 0 < q' - q := by linarith
  have e1 : q + (q' - q) = q' := by ring
  have h1 := S.ket_shift hq hs c (by rw [e1]; exact h)
  rw [e1] at h1
  have h2 := S.T_add hq hs
  rw [e1] at h2
  rw [h2]
  change S.T q (S.T (q' - q) (S.ket q' c)) = _
  rw [h1]

/-- **the vector of a chain of gaps** -/
def full (c : List (ℂ × ℂ × ι)) : K := S.T (room c / 2) (S.ket (room c / 2) c)

lemma full_eq {q : ℝ} (hq : 0 < q) {c : List (ℂ × ℂ × ι)} (h : q < room c) :
    S.full c = S.T q (S.ket q c) := by
  unfold full
  have h0 : 0 < room c := hq.trans h
  have hf : Fine q c := fine_of_lt_room c h
  have hf2 : Fine (room c / 2) c := fine_of_lt_room c (by linarith)
  rcases lt_trichotomy q (room c / 2) with h1 | h1 | h1
  · exact S.T_ket_eq hq h1 hf2
  · rw [← h1]
  · exact (S.T_ket_eq (by linarith) h1 hf).symm

lemma norm_ket_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : ∀ c : List (ℂ × ℂ × ι), Fine q c →
    ‖S.ket q c‖ ≤ (c.map fun e ↦ S.size e.2.2).prod * (q ^ (-κ)) ^ c.length * ‖S.Om‖
  | [], _ => by
    change ‖S.Om‖ ≤ 1 * (q ^ (-κ)) ^ 0 * ‖S.Om‖
    rw [pow_zero, one_mul, one_mul]
  | e :: c, h => by
    have h1 := h e List.mem_cons_self
    have ih := norm_ket_le hq hq1 c fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')
    have h2 : 0 < (e.1 - (q : ℂ)).re := by rw [sub_ofReal_re]; linarith [h1.1]
    have h3 : 0 < (e.2.1 - (q : ℂ)).re := by rw [sub_ofReal_re]; linarith [h1.2]
    have hq0 : 0 ≤ q ^ (-κ) := Real.rpow_nonneg hq.le _
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc ‖S.ket q (e :: c)‖ ≤ ‖S.B e.2.2 q (S.ket q c)‖ := S.V_apply_le h2 h3 _
      _ ≤ ‖S.B e.2.2 q‖ * ‖S.ket q c‖ := (S.B e.2.2 q).le_opNorm _
      _ ≤ (S.size e.2.2 * q ^ (-κ)) *
            ((c.map fun e ↦ S.size e.2.2).prod * (q ^ (-κ)) ^ c.length * ‖S.Om‖) :=
          mul_le_mul (S.B_norm e.2.2 q hq hq1) ih (norm_nonneg _)
            (mul_nonneg (S.size_nonneg _) hq0)
      _ = _ := by ring

lemma differentiableOn_ket {J : Type*} {a b : J → ℂ → ℂ} {lab : J → ι} {U : Set ℂ} {q : ℝ}
    (ha : ∀ j, DifferentiableOn ℂ (a j) U) (hb : ∀ j, DifferentiableOn ℂ (b j) U) :
    ∀ c : List J, (∀ s ∈ U, Fine q (c.map fun j ↦ (a j s, b j s, lab j))) →
      DifferentiableOn ℂ (fun s ↦ S.ket q (c.map fun j ↦ (a j s, b j s, lab j))) U
  | [], _ => differentiableOn_const _
  | j :: c, h => by
    have h0 : ∀ s ∈ U, q < (a j s).re ∧ q < (b j s).re := fun s hs ↦
      h s hs (a j s, b j s, lab j) (by rw [List.map_cons]; exact List.mem_cons_self)
    have ih := differentiableOn_ket ha hb c fun s hs e he ↦
      h s hs e (by rw [List.map_cons]; exact List.mem_cons_of_mem _ he)
    have h1 : DifferentiableOn ℂ (fun s ↦ S.Ep (a j s - (q : ℂ))) U :=
      S.Ep_diff.comp ((ha j).sub_const _) fun s hs ↦ by
        change 0 < (a j s - (q : ℂ)).re
        rw [sub_ofReal_re]
        linarith [(h0 s hs).1]
    have h2 : DifferentiableOn ℂ (fun s ↦ S.Em (b j s - (q : ℂ))) U :=
      S.Em_diff.comp ((hb j).sub_const _) fun s hs ↦ by
        change 0 < (b j s - (q : ℂ)).re
        rw [sub_ofReal_re]
        linarith [(h0 s hs).2]
    exact (h1.mul h2).clm_apply ((S.B (lab j) q).differentiable.comp_differentiableOn ih)

/-- **THE VECTOR OF A CHAIN IS ANALYTIC IN ITS GAPS**, along every analytic family of them. -/
lemma differentiableOn_full {J : Type*} {a b : J → ℂ → ℂ} {lab : J → ι} {U : Set ℂ}
    (hU : IsOpen U) (ha : ∀ j, DifferentiableOn ℂ (a j) U) (hb : ∀ j, DifferentiableOn ℂ (b j) U)
    (c : List J) (h : ∀ s ∈ U, ∀ j ∈ c, 0 < (a j s).re ∧ 0 < (b j s).re) :
    DifferentiableOn ℂ (fun s ↦ S.full (c.map fun j ↦ (a j s, b j s, lab j))) U := by
  intro s₀ hs₀
  have hpos : ∀ s ∈ U, 0 < room (c.map fun j ↦ (a j s, b j s, lab j)) := fun s hs ↦
    room_pos _ fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      exact h s hs j hj
  obtain ⟨q, hq⟩ : ∃ q, q = room (c.map fun j ↦ (a j s₀, b j s₀, lab j)) / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact half_pos (hpos s₀ hs₀)
  have hcont := continuousOn_room (lab := lab) (fun j ↦ (ha j).continuousOn)
    (fun j ↦ (hb j).continuousOn) c
  have hV := hcont.isOpen_inter_preimage hU (isOpen_Ioi (a := q))
  have hmem : s₀ ∈ U ∩ (fun s ↦ room (c.map fun j ↦ (a j s, b j s, lab j))) ⁻¹' Set.Ioi q := by
    refine ⟨hs₀, ?_⟩
    change q < room (c.map fun j ↦ (a j s₀, b j s₀, lab j))
    rw [hq]
    exact half_lt_self (hpos s₀ hs₀)
  have hd : DifferentiableOn ℂ
      (fun s ↦ S.T q (S.ket q (c.map fun j ↦ (a j s, b j s, lab j))))
      (U ∩ (fun s ↦ room (c.map fun j ↦ (a j s, b j s, lab j))) ⁻¹' Set.Ioi q) :=
    (S.T q).differentiable.comp_differentiableOn
      (S.differentiableOn_ket (fun j ↦ (ha j).mono Set.inter_subset_left)
        (fun j ↦ (hb j).mono Set.inter_subset_left) c fun s hs ↦ fine_of_lt_room _ hs.2)
  have hdAt := (hd s₀ hmem).differentiableAt (hV.mem_nhds hmem)
  refine (hdAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hV.mem_nhds hmem] with s hs
  exact S.full_eq hq0 hs.2

lemma ket_ray {q : ℝ} (hq : 0 < q) : ∀ c : List (ℂ × ι), (∀ p ∈ c, 2 * q < p.1.re) →
    S.ket q (c.map ray) = S.emb ((pos c).map (mv (-(q : ℂ))))
  | [], _ => S.emb_nil.symm
  | p :: c, h => by
    have h0 := h p List.mem_cons_self
    have hc : ∀ p' ∈ c, 2 * q < p'.1.re := fun p' hp' ↦ h p' (List.mem_cons_of_mem _ hp')
    have ih := ket_ray hq c hc
    have hw := isWord_sub hq c hc
    have e2 : conj p.1 / 2 - (q : ℂ) = conj (p.1 - 2 * (q : ℂ)) / 2 := by
      have e0 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
      rw [map_sub, map_mul, Complex.conj_ofReal, e0]
      ring
    have e3 : p.1 / 2 - (q : ℂ) = (p.1 - 2 * (q : ℂ)) / 2 := by ring
    have h4 : 0 < (p.1 - 2 * (q : ℂ)).re := by
      have e : (2 * (q : ℂ)) = ((2 * q : ℝ) : ℂ) := by push_cast; rfl
      rw [e, sub_ofReal_re]
      linarith
    change S.V (conj p.1 / 2 - (q : ℂ)) (p.1 / 2 - (q : ℂ)) (S.B p.2 q (S.ket q (c.map ray))) = _
    rw [ih, S.emb_ins _ hw p.2 q hq, e2, e3]
    refine (S.emb_move _ (isWord_ins hq hw p.2) _ h4).trans (congrArg S.emb ?_)
    rw [List.map_cons, map_mv_mv, map_mv_mv, pos, List.map_cons, map_mv_mv]
    have e5 : mv (p.1 - 2 * (q : ℂ)) (((q : ℂ), p.2) : ℂ × ι) = mv (-(q : ℂ)) p := by
      change ((q : ℂ) + (p.1 - 2 * (q : ℂ)), p.2) = (p.1 + -(q : ℂ), p.2)
      congr 1
      ring
    have e6 : -(q : ℂ) + (2 * (q : ℂ) + (p.1 - 2 * (q : ℂ))) = p.1 + -(q : ℂ) := by ring
    rw [e5, e6]

/-- **THE VECTOR OF A REAL CHAIN IS THE VECTOR OF THE WORD OF ITS PLACES.** -/
lemma full_ray (c : List (ℂ × ι)) (h : ∀ p ∈ c, 0 < p.1.re) :
    S.full (c.map ray) = S.emb (pos c) := by
  have hr : 0 < room (c.map ray) := room_pos _ fun e he ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have h1 := h p hp
    constructor
    · change 0 < (conj p.1 / 2).re
      rw [re_div_two, Complex.conj_re]
      linarith
    · change 0 < (p.1 / 2).re
      rw [re_div_two]
      linarith
  obtain ⟨q, hq⟩ : ∃ q, q = room (c.map ray) / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact half_pos hr
  have hlt : q < room (c.map ray) := by
    rw [hq]
    exact half_lt_self hr
  have hf := fine_of_lt_room _ hlt
  have h2 : ∀ p ∈ c, 2 * q < p.1.re := fun p hp ↦ by
    have h3 : q < (p.1 / 2).re := (hf _ (List.mem_map_of_mem hp)).2
    rw [re_div_two] at h3
    linarith
  rw [S.full_eq hq0 hlt, S.ket_ray hq0 c h2]
  have h5 := S.emb_move _ (isWord_sub hq0 c h2) (q : ℂ) (by rw [Complex.ofReal_re]; exact hq0)
  rw [Complex.conj_ofReal, map_mv_mv, neg_add_cancel, map_mv_zero] at h5
  exact h5

end LightSystem

/-! ## 5. A chain at a complex angle -/

section Angle

variable {ι : Type*}

/-- the gap `p`, turned by the complex angle `z`, read along the two light rays -/
def atAngle (z : ℂ) (p : ℂ × ι) : ℂ × ℂ × ι :=
  (Complex.exp (-(z * Complex.I)) * (conj p.1 / 2), Complex.exp (z * Complex.I) * (p.1 / 2), p.2)

/-- the part of `w` along the time after a turn by the angle `x` -/
def front (x : ℝ) (w : ℂ) : ℝ := Real.cos x * w.re - Real.sin x * w.im

/-- every gap of the chain points along the time, within a small angle -/
def Narrow (c : List (ℂ × ι)) : Prop := ∀ p ∈ c, 2 * |p.1.im| < p.1.re

lemma im_div_two (w : ℂ) : (w / 2).im = w.im / 2 := by
  have h : w / 2 = w * ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.im_mul_ofReal]
  ring

lemma conj_exp_mul_I (θ : ℝ) :
    conj (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

lemma atAngle_ofReal (θ : ℝ) (p : ℂ × ι) : atAngle (θ : ℂ) p = ray (turn θ p) := by
  have e1 : conj (Complex.exp (θ * Complex.I) * p.1) / 2
      = Complex.exp (-(θ * Complex.I)) * (conj p.1 / 2) := by
    rw [map_mul, conj_exp_mul_I]
    ring
  have e2 : Complex.exp (θ * Complex.I) * p.1 / 2 = Complex.exp (θ * Complex.I) * (p.1 / 2) := by
    ring
  change _ = (conj (Complex.exp (θ * Complex.I) * p.1) / 2,
    Complex.exp (θ * Complex.I) * p.1 / 2, p.2)
  rw [e1, e2]
  rfl

lemma re_turn (θ : ℝ) (p : ℂ × ι) : (turn θ p).1.re = front θ p.1 := by
  change (Complex.exp (θ * Complex.I) * p.1).re = _
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

lemma re_atAngle_fst (z : ℂ) (p : ℂ × ι) :
    (atAngle z p).1.re = Real.exp z.im * (front z.re p.1 / 2) := by
  have h1 : (-(z * Complex.I)).re = z.im := by rw [Complex.neg_re, Complex.mul_I_re, neg_neg]
  have h2 : (-(z * Complex.I)).im = -z.re := by rw [Complex.neg_im, Complex.mul_I_im]
  change (Complex.exp (-(z * Complex.I)) * (conj p.1 / 2)).re = _
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im, h1, h2, Real.cos_neg, Real.sin_neg,
    re_div_two, im_div_two, Complex.conj_re, Complex.conj_im]
  unfold front
  ring

lemma re_atAngle_snd (z : ℂ) (p : ℂ × ι) :
    (atAngle z p).2.1.re = Real.exp (-z.im) * (front z.re p.1 / 2) := by
  change (Complex.exp (z * Complex.I) * (p.1 / 2)).re = _
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_I_re, Complex.mul_I_im,
    re_div_two, im_div_two]
  unfold front
  ring

lemma front_ge {x : ℝ} (hx : |x| ≤ Real.pi / 3) {w : ℂ} (hw : 0 ≤ w.re) :
    w.re / 2 - |w.im| ≤ front x w := by
  have h1 : 1 / 2 ≤ Real.cos x := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) hx
  have h2 : Real.sin x * w.im ≤ |w.im| := by
    calc Real.sin x * w.im ≤ |Real.sin x * w.im| := le_abs_self _
      _ = |Real.sin x| * |w.im| := abs_mul _ _
      _ ≤ 1 * |w.im| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg _)
      _ = |w.im| := one_mul _
  have h3 : 1 / 2 * w.re ≤ Real.cos x * w.re := mul_le_mul_of_nonneg_right h1 hw
  unfold front
  linarith

lemma Narrow.re_pos {c : List (ℂ × ι)} (h : Narrow c) {p : ℂ × ι} (hp : p ∈ c) : 0 < p.1.re :=
  lt_of_le_of_lt (by positivity) (h p hp)

lemma Narrow.front_pos {c : List (ℂ × ι)} (h : Narrow c) {p : ℂ × ι} (hp : p ∈ c) {x : ℝ}
    (hx : |x| ≤ Real.pi / 3) : 0 < front x p.1 := by
  have h1 := front_ge hx (h.re_pos hp).le
  have h2 := h p hp
  linarith

lemma lt_room {q : ℝ} (hq : q < 1) : ∀ c : List (ℂ × ℂ × ι), Fine q c → q < room c
  | [], _ => hq
  | e :: c, h => lt_min (lt_min (h e List.mem_cons_self).1 (h e List.mem_cons_self).2)
      (lt_room hq c fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))

lemma exists_gap : ∀ c : List (ℂ × ι), Narrow c → ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
    ∀ p ∈ c, r ≤ (p.1.re / 2 - |p.1.im|) / 4
  | [], _ => ⟨1 / 2, by norm_num, le_rfl, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | p :: c, h => by
    obtain ⟨r, hr, hr1, hrc⟩ := exists_gap c fun p' hp' ↦ h p' (List.mem_cons_of_mem _ hp')
    have h0 := h p List.mem_cons_self
    refine ⟨min r ((p.1.re / 2 - |p.1.im|) / 4), lt_min hr (by linarith),
      (min_le_left _ _).trans hr1, fun p' hp' ↦ ?_⟩
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hrc p' hp')

/-- A turn by a complex angle shrinks the room of a narrow chain at most by the exponential of the
    imaginary part. -/
lemma room_atAngle {c : List (ℂ × ι)} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hc : ∀ p ∈ c, r ≤ (p.1.re / 2 - |p.1.im|) / 4) {z : ℂ} (hz : |z.re| ≤ Real.pi / 3) :
    r * Real.exp (-|z.im|) < room (c.map (atAngle z)) := by
  have he : Real.exp (-|z.im|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have he0 := Real.exp_pos (-|z.im|)
  have hlt : r * Real.exp (-|z.im|) < 1 := by
    calc r * Real.exp (-|z.im|) ≤ r * 1 := mul_le_mul_of_nonneg_left he hr.le
      _ < 1 := by linarith
  refine lt_room hlt _ fun e he' ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
  have h1 := hc p hp
  have h2 : 0 ≤ p.1.re := by
    have := abs_nonneg p.1.im
    linarith
  have h3 := front_ge hz h2
  have h4 : r < front z.re p.1 / 2 := by linarith
  have h5 : Real.exp (-|z.im|) ≤ Real.exp z.im := Real.exp_le_exp.mpr (neg_abs_le _)
  have h6 : Real.exp (-|z.im|) ≤ Real.exp (-z.im) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _))
  have h7 : 0 < front z.re p.1 / 2 := hr.trans h4
  rw [re_atAngle_fst, re_atAngle_snd]
  constructor
  · calc r * Real.exp (-|z.im|) < front z.re p.1 / 2 * Real.exp (-|z.im|) :=
          mul_lt_mul_of_pos_right h4 he0
      _ ≤ front z.re p.1 / 2 * Real.exp z.im := mul_le_mul_of_nonneg_left h5 h7.le
      _ = _ := mul_comm _ _
  · calc r * Real.exp (-|z.im|) < front z.re p.1 / 2 * Real.exp (-|z.im|) :=
          mul_lt_mul_of_pos_right h4 he0
      _ ≤ front z.re p.1 / 2 * Real.exp (-z.im) := mul_le_mul_of_nonneg_left h6 h7.le
      _ = _ := mul_comm _ _

lemma nodup_turn (θ : ℝ) {l : List (ℂ × ι)} (h : (l.map Prod.fst).Nodup) :
    ((l.map (turn θ)).map Prod.fst).Nodup := by
  have e : (l.map (turn θ)).map Prod.fst
      = (l.map Prod.fst).map (Complex.exp (θ * Complex.I) * ·) := by
    rw [List.map_map, List.map_map]
    rfl
  rw [e]
  exact h.map (mul_right_injective₀ (Complex.exp_ne_zero _))

lemma nodup_mirror {l l' : List (ℂ × ι)} (h : IsWord l) (h' : IsWord l') :
    ((l.map mir ++ l').map Prod.fst).Nodup := by
  have e : (l.map mir).map Prod.fst = (l.map Prod.fst).map fun w ↦ -conj w := by
    rw [List.map_map, List.map_map]
    rfl
  have h1 : ((l.map mir).map Prod.fst).Nodup := by
    rw [e]
    refine h.apart.map fun w w' hw ↦ ?_
    have h2 : conj w = conj w' := neg_injective hw
    exact (starRingEnd ℂ).injective h2
  rw [List.map_append]
  refine h1.append h'.apart fun w hw hw' ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
  obtain ⟨p', hp', hpp⟩ := List.mem_map.mp hw'
  have h2 := h.pos p₀ hp₀
  have h3 := h'.pos p' hp'
  have h4 : p'.1.re = (-conj p₀.1).re := congrArg Complex.re hpp
  rw [Complex.neg_re, Complex.conj_re] at h4
  linarith

end Angle

section Mirror

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The left side of the inner product, read at the mirror image of the angle, is analytic. -/
lemma differentiableAt_mirror {h : ℂ → K} {z₀ : ℂ} (hh : DifferentiableAt ℂ h (-conj z₀)) :
    DifferentiableAt ℂ (fun z ↦ innerSL ℂ (h (-conj z))) z₀ := by
  obtain ⟨h', hh'⟩ : ∃ h', HasDerivAt h h' (-conj z₀) := ⟨_, hh.hasDerivAt⟩
  have hd : HasDerivAt (fun z ↦ innerSL ℂ (h (-conj z))) (-(innerSL ℂ h')) z₀ := by
    rw [hasDerivAt_iff_isLittleO] at hh' ⊢
    have ht : Tendsto (fun z : ℂ ↦ -conj z) (𝓝 z₀) (𝓝 (-conj z₀)) :=
      (Complex.continuous_conj.neg).tendsto z₀
    have h1 := hh'.comp_tendsto ht
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Asymptotics.isLittleO_iff.mp h1 hc] with z hz
    simp only [Function.comp_apply] at hz
    have e0 : conj (-conj z - -conj z₀) = -(z - z₀) := by
      rw [map_sub, map_neg, map_neg, Complex.conj_conj, Complex.conj_conj]
      ring
    have e1 : innerSL ℂ (h (-conj z)) - innerSL ℂ (h (-conj z₀)) - (z - z₀) • -(innerSL ℂ h')
        = innerSL ℂ (h (-conj z) - h (-conj z₀) - (-conj z - -conj z₀) • h') := by
      rw [map_sub, map_sub, map_smulₛₗ, e0, neg_smul, smul_neg]
    have e2 : ‖z - z₀‖ = ‖-conj z - -conj z₀‖ := by
      rw [← Complex.norm_conj (-conj z - -conj z₀), e0, norm_neg]
    rw [e1, innerSL_apply_norm, e2]
    exact hz
  exact hd.differentiableAt

lemma sq_norm_eq (x : K) : ‖x‖ ^ 2 = ‖(inner ℂ x x : ℂ)‖ := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

end Mirror

namespace LightSystem

variable {ι : Type*} {g : List (ℂ × ι) → ℝ} {κ : ℝ} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] (S : LightSystem ι g κ K)

/-- the vector of a chain at a complex angle -/
def vec (c : List (ℂ × ι)) (z : ℂ) : K := S.full (c.map (atAngle z))

/-- **THE GROWTH.** The vector of a narrow chain of `n` gaps at the angle `x + y i` is at most a
    constant times `exp (κ n |y|)`. -/
lemma norm_vec_le (c : List (ℂ × ι)) (h : Narrow c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    |z.re| ≤ Real.pi / 3 → ‖S.vec c z‖ ≤ C * Real.exp (κ * c.length * |z.im|) := by
  obtain ⟨r, hr, hr1, hrc⟩ := exists_gap c h
  have hsz : 0 ≤ (c.map fun p ↦ S.size p.2).prod := by
    refine List.prod_nonneg fun a ha ↦ ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact S.size_nonneg _
  refine ⟨(c.map fun p ↦ S.size p.2).prod * (r ^ (-κ)) ^ c.length * ‖S.Om‖, ?_, fun z hz ↦ ?_⟩
  · have h1 : 0 ≤ r ^ (-κ) := Real.rpow_nonneg hr.le _
    positivity
  have h1 := room_atAngle hr hr1 hrc hz
  have hq0 : 0 < r * Real.exp (-|z.im|) := mul_pos hr (Real.exp_pos _)
  have hq1 : r * Real.exp (-|z.im|) ≤ 1 := h1.le.trans (room_le_one _)
  have hq2 : (r * Real.exp (-|z.im|)) ^ (-κ) = r ^ (-κ) * Real.exp (κ * |z.im|) := by
    rw [Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have h2 : ‖S.vec c z‖ ≤ ((c.map (atAngle z)).map fun e ↦ S.size e.2.2).prod *
      ((r * Real.exp (-|z.im|)) ^ (-κ)) ^ (c.map (atAngle z)).length * ‖S.Om‖ := by
    unfold vec
    rw [S.full_eq hq0 h1]
    exact (S.T_apply_le hq0 _).trans (S.norm_ket_le hq0 hq1 _ (fine_of_lt_room _ h1))
  refine h2.trans (le_of_eq ?_)
  have e1 : (c.map (atAngle z)).map (fun e : ℂ × ℂ × ι ↦ S.size e.2.2)
      = c.map fun p ↦ S.size p.2 := by
    rw [List.map_map]
    rfl
  have e2 : Real.exp (κ * |z.im|) ^ c.length = Real.exp (κ * c.length * |z.im|) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e1, List.length_map, hq2, mul_pow, e2]
  ring

lemma differentiableOn_vec (c : List (ℂ × ι)) (h : Narrow c) :
    DifferentiableOn ℂ (S.vec c) (band (-(Real.pi / 3)) (Real.pi / 3)) := by
  have h1 : ∀ p : ℂ × ι, DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (-(z * Complex.I)) * (conj p.1 / 2))
      (band (-(Real.pi / 3)) (Real.pi / 3)) := fun p ↦ by fun_prop
  have h2 : ∀ p : ℂ × ι, DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (z * Complex.I) * (p.1 / 2))
      (band (-(Real.pi / 3)) (Real.pi / 3)) := fun p ↦ by fun_prop
  have h3 : ∀ z ∈ band (-(Real.pi / 3)) (Real.pi / 3), ∀ p ∈ c,
      0 < (Complex.exp (-(z * Complex.I)) * (conj p.1 / 2)).re
        ∧ 0 < (Complex.exp (z * Complex.I) * (p.1 / 2)).re := by
    intro z hz p hp
    have hx : |z.re| ≤ Real.pi / 3 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    have h2 := h.front_pos hp hx
    have h3 : 0 < (atAngle z p).1.re := by
      rw [re_atAngle_fst]
      positivity
    have h4 : 0 < (atAngle z p).2.1.re := by
      rw [re_atAngle_snd]
      positivity
    exact ⟨h3, h4⟩
  have key := S.differentiableOn_full (lab := fun p : ℂ × ι ↦ p.2) (isOpen_band _ _) h1 h2 c h3
  have e : S.vec c = fun z ↦ S.full (c.map fun p ↦ (Complex.exp (-(z * Complex.I)) * (conj p.1 / 2),
      Complex.exp (z * Complex.I) * (p.1 / 2), p.2)) := by
    funext z
    unfold vec
    rfl
  rw [e]
  exact key

/-- At a real angle the vector of a chain is the vector of the turned word of its places. -/
lemma vec_ofReal (c : List (ℂ × ι)) {θ : ℝ} (hc : ∀ p ∈ c, 0 < front θ p.1) :
    S.vec c (θ : ℂ) = S.emb ((pos c).map (turn θ)) := by
  have h1 : c.map (atAngle (θ : ℂ)) = (c.map (turn θ)).map ray := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ ↦ atAngle_ofReal θ p
  have h2 : ∀ p ∈ c.map (turn θ), 0 < p.1.re := fun p hp ↦ by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [re_turn]
    exact hc p' hp'
  unfold vec
  rw [h1, S.full_ray _ h2, pos_turn]

end LightSystem

lemma isWord_turn {ι : Type*} (c : List (ℂ × ι)) {θ : ℝ} (hc : ∀ p ∈ c, 0 < front θ p.1) :
    IsWord ((pos c).map (turn θ)) := by
  rw [← pos_turn]
  refine isWord_pos _ fun p hp ↦ ?_
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  rw [re_turn]
  exact hc p' hp'

/-- the places of two chains, those of the first in the mirror of the time -/
def both {ι : Type*} (c c' : List (ℂ × ι)) : List (ℂ × ι) := (pos c).map mir ++ pos c'

lemma nodup_both {ι : Type*} {c c' : List (ℂ × ι)} (hc : Narrow c) (hc' : Narrow c') :
    ((both c c').map Prod.fst).Nodup :=
  nodup_mirror (isWord_pos c fun _ hp ↦ hc.re_pos hp) (isWord_pos c' fun _ hp ↦ hc'.re_pos hp)

namespace LightSystem

variable {ι : Type*} {g : List (ℂ × ι) → ℝ} {κ : ℝ} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] (S : LightSystem ι g κ K)

/-- the pairing of two chains at a complex angle -/
def pair (c c' : List (ℂ × ι)) (z : ℂ) : ℂ := inner ℂ (S.vec c (-conj z)) (S.vec c' z)

lemma differentiableOn_pair {c c' : List (ℂ × ι)} (hc : Narrow c) (hc' : Narrow c') :
    DifferentiableOn ℂ (S.pair c c') (band (-(Real.pi / 3)) (Real.pi / 3)) := by
  intro z hz
  have hz' : -conj z ∈ band (-(Real.pi / 3)) (Real.pi / 3) := by
    have e : (-conj z).re = -z.re := by rw [Complex.neg_re, Complex.conj_re]
    constructor
    · rw [e]
      linarith [hz.2]
    · rw [e]
      linarith [hz.1]
  have h1 := (S.differentiableOn_vec c hc _ hz').differentiableAt
    ((isOpen_band _ _).mem_nhds hz')
  have h2 := (S.differentiableOn_vec c' hc' _ hz).differentiableAt ((isOpen_band _ _).mem_nhds hz)
  exact ((differentiableAt_mirror h1).clm_apply h2).differentiableWithinAt

lemma pair_ofReal {c c' : List (ℂ × ι)} (hc : Narrow c) (hc' : Narrow c') {θ : ℝ}
    (hθ : |θ| ≤ Real.pi / 3) :
    S.pair c c' (θ : ℂ) = ((g ((both c c').map (turn θ)) : ℝ) : ℂ) := by
  have h1 : -conj (θ : ℂ) = ((-θ : ℝ) : ℂ) := by rw [Complex.conj_ofReal, Complex.ofReal_neg]
  have h2 : ∀ p ∈ c, 0 < front (-θ) p.1 := fun p hp ↦ hc.front_pos hp (by rwa [abs_neg])
  have h3 : ∀ p ∈ c', 0 < front θ p.1 := fun p hp ↦ hc'.front_pos hp hθ
  have h4 : ((pos c).map (turn (-θ))).map mir = ((pos c).map mir).map (turn θ) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun p _ ↦ mir_turn θ p
  unfold pair
  rw [h1, S.vec_ofReal c h2, S.vec_ofReal c' h3,
    S.emb_inner _ _ (isWord_turn c h2) (isWord_turn c' h3), h4, ← List.map_append]
  rfl

lemma norm_pair_le {c c' : List (ℂ × ι)} (hc : Narrow c) (hc' : Narrow c') :
    ∃ C : ℝ, ∀ x y : ℝ, |x| ≤ Real.pi / 4 → ‖S.pair c c' (x + y * Complex.I)‖
      ≤ C * Real.exp (κ * (c.length + c'.length) * |y|) := by
  obtain ⟨C₁, hC₁, h1⟩ := S.norm_vec_le c hc
  obtain ⟨C₂, hC₂, h2⟩ := S.norm_vec_le c' hc'
  refine ⟨C₁ * C₂, fun x y hx ↦ ?_⟩
  have hx3 : |x| ≤ Real.pi / 3 := hx.trans (by linarith [Real.pi_pos])
  have e1 : (-conj ((x : ℂ) + y * Complex.I)).re = -x := by
    rw [Complex.neg_re, Complex.conj_re, re_add_mul_I]
  have e2 : (-conj ((x : ℂ) + y * Complex.I)).im = y := by
    rw [Complex.neg_im, Complex.conj_im, im_add_mul_I, neg_neg]
  have h3 := h1 (-conj ((x : ℂ) + y * Complex.I)) (by rwa [e1, abs_neg])
  have h4 := h2 ((x : ℂ) + y * Complex.I) (by rwa [re_add_mul_I])
  rw [e2] at h3
  rw [im_add_mul_I] at h4
  calc ‖S.pair c c' (x + y * Complex.I)‖
      ≤ ‖S.vec c (-conj ((x : ℂ) + y * Complex.I))‖ * ‖S.vec c' ((x : ℂ) + y * Complex.I)‖ :=
        norm_inner_le_norm _ _
    _ ≤ (C₁ * Real.exp (κ * c.length * |y|)) * (C₂ * Real.exp (κ * c'.length * |y|)) :=
        mul_le_mul h3 h4 (norm_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ = C₁ * C₂ * Real.exp (κ * (c.length + c'.length) * |y|) := by
        have e3 : κ * (c.length + c'.length : ℝ) * |y|
            = κ * c.length * |y| + κ * c'.length * |y| := by ring
        rw [e3, Real.exp_add]
        ring

lemma pair_self_im (c : List (ℂ × ι)) (y : ℝ) :
    S.pair c c (y * Complex.I) = ((‖S.vec c (y * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  have h : -conj ((y : ℂ) * Complex.I) = y * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  unfold pair
  rw [h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- the pairing of two chains, a quarter of a turn further -/
lemma pair_quarter (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      g (l.map (turn (Real.pi / 2))) = g l) {c c' : List (ℂ × ι)} (hc : Narrow c)
    (hc' : Narrow c') {z : ℂ} (h1 : -(Real.pi / 3) < z.re) (h2 : z.re < -(Real.pi / 6)) :
    S.pair c c' (z + ((Real.pi / 2 : ℝ) : ℂ)) = S.pair c c' z := by
  have hπ := Real.pi_pos
  have hd := S.differentiableOn_pair hc hc'
  refine eq_on_band (f := fun z ↦ S.pair c c' (z + ((Real.pi / 2 : ℝ) : ℂ))) (g := S.pair c c')
    (a := -(Real.pi / 3)) (b := -(Real.pi / 6)) (by linarith) ?_ ?_ ?_ ⟨h1, h2⟩
  · refine hd.comp (by fun_prop) fun w hw ↦ ?_
    have e : (w + ((Real.pi / 2 : ℝ) : ℂ)).re = w.re + Real.pi / 2 := by
      rw [Complex.add_re, Complex.ofReal_re]
    constructor
    · rw [e]
      linarith [hw.1]
    · rw [e]
      linarith [hw.2]
  · exact hd.mono fun w hw ↦ ⟨hw.1, by linarith [hw.2]⟩
  · intro θ hθ1 hθ2
    have e : (θ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) = ((θ + Real.pi / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add]
    change S.pair c c' ((θ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ)) = _
    rw [e, S.pair_ofReal hc hc' (abs_le.mpr ⟨by linarith, by linarith⟩),
      S.pair_ofReal hc hc' (abs_le.mpr ⟨by linarith, by linarith⟩), ← map_turn_turn,
      hq _ (nodup_turn θ (nodup_both hc hc'))]

variable {g' : List (ℂ × ι) → ℝ} {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  [CompleteSpace K'] (S' : LightSystem ι g' κ K')

/-- the pairing of the second system is that of the first, an eighth of a turn back -/
lemma pair_eighth (hg : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    {c c' : List (ℂ × ι)} (hc : Narrow c) (hc' : Narrow c') {z : ℂ}
    (h1 : -(Real.pi / 12) < z.re) (h2 : z.re < Real.pi / 3) :
    S'.pair c c' z = S.pair c c' (z - ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  refine eq_on_band (f := S'.pair c c') (g := fun z ↦ S.pair c c' (z - ((Real.pi / 4 : ℝ) : ℂ)))
    (a := -(Real.pi / 12)) (b := Real.pi / 3) (by linarith) ?_ ?_ ?_ ⟨h1, h2⟩
  · exact (S'.differentiableOn_pair hc hc').mono fun w hw ↦ ⟨by linarith [hw.1], hw.2⟩
  · refine (S.differentiableOn_pair hc hc').comp (by fun_prop) fun w hw ↦ ?_
    have e : (w - ((Real.pi / 4 : ℝ) : ℂ)).re = w.re - Real.pi / 4 := by
      rw [Complex.sub_re, Complex.ofReal_re]
    constructor
    · rw [e]
      linarith [hw.1]
    · rw [e]
      linarith [hw.2]
  · intro θ hθ1 hθ2
    have e : (θ : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) = ((θ - Real.pi / 4 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub]
    have hn := nodup_both hc hc'
    have e2 : θ - Real.pi / 4 + Real.pi / 2 = θ + Real.pi / 4 := by ring
    change _ = S.pair c c' ((θ : ℂ) - ((Real.pi / 4 : ℝ) : ℂ))
    rw [e, S'.pair_ofReal hc hc' (abs_le.mpr ⟨by linarith, by linarith⟩),
      S.pair_ofReal hc hc' (abs_le.mpr ⟨by linarith, by linarith⟩), hg _ (nodup_turn θ hn),
      ← hq _ (nodup_turn (θ - Real.pi / 4) hn), map_turn_turn, map_turn_turn, e2]

lemma exp_eighth (l : ℤ) : Complex.exp (4 * l * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
    = (-1) ^ l.natAbs := by
  have h1 : (4 * (l : ℂ) * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
      = ((-l : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rcases Int.even_or_odd l with h | h
  · rw [(Int.natAbs_even.mpr h).neg_one_pow, h.neg.neg_one_zpow]
  · rw [(Int.natAbs_odd.mpr h).neg_one_pow, h.neg.neg_one_zpow]

set_option maxHeartbeats 800000 in
-- the two readings of one finite sum of waves are kept in one proof
/-- **THE ROUNDING.** If the squares of the vectors of a narrow chain in the two systems rise at
    most as `exp (A |y|)` along the imaginary angles and `A < 8 (m + 1)`, then they rise at most as
    `exp (8 m |y|)`. -/
theorem round (hg : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    {c : List (ℂ × ι)} (hc : Narrow c) {C A : ℝ}
    (h1 : ∀ y : ℝ, ‖S.vec c (y * Complex.I)‖ ^ 2 ≤ C * Real.exp (A * |y|))
    (h2 : ∀ y : ℝ, ‖S'.vec c (y * Complex.I)‖ ^ 2 ≤ C * Real.exp (A * |y|)) {m : ℕ}
    (hm : A < 8 * ((m : ℝ) + 1)) :
    ∃ C' : ℝ, (∀ y : ℝ, ‖S.vec c (y * Complex.I)‖ ^ 2 ≤ C' * Real.exp (8 * m * |y|)) ∧
      ∀ y : ℝ, ‖S'.vec c (y * Complex.I)‖ ^ 2 ≤ C' * Real.exp (8 * m * |y|) := by
  have hπ := Real.pi_pos
  obtain ⟨C₀, hC₀⟩ := S.norm_pair_le hc hc
  obtain ⟨a, ha⟩ := waves (S.differentiableOn_pair hc hc)
    (fun z hz1 hz2 ↦ S.pair_quarter hq hc hc hz1 hz2) hC₀
  obtain ⟨M, hM⟩ := exists_nat_gt (κ * (c.length + c.length) / 4)
  have hM' : κ * (c.length + c.length) < 4 * ((M : ℝ) + 1) := by
    rw [div_lt_iff₀ (by norm_num)] at hM
    linarith
  have e0 : ∀ y : ℝ, ((‖S.vec c (y * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ l ∈ Finset.Icc (-(M : ℤ)) M, a l * Real.exp (-(4 * l * y)) := by
    intro y
    have h3 := ha M hM' 0 y (by linarith) (by linarith)
    rw [Complex.ofReal_zero, zero_add, S.pair_self_im] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have e1 : ∀ y : ℝ, ((‖S'.vec c (y * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ l ∈ Finset.Icc (-(M : ℤ)) M, a l * Real.exp (-(4 * l * y)) * (-1) ^ l.natAbs := by
    intro y
    have hre : ((y : ℂ) * Complex.I).re = 0 := by
      have := re_add_mul_I 0 y
      rwa [Complex.ofReal_zero, zero_add] at this
    have h3 := ha M hM' (-(Real.pi / 4)) y le_rfl (by linarith)
    have h4 := S.pair_eighth S' hg hq hc hc (z := (y : ℂ) * Complex.I) (by rw [hre]; linarith)
      (by rw [hre]; linarith)
    rw [S'.pair_self_im] at h4
    have e2 : (y : ℂ) * Complex.I - ((Real.pi / 4 : ℝ) : ℂ)
        = ((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I := by
      push_cast
      ring
    rw [h4, e2, h3]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [exp_eighth]
  let d : ℤ → ℂ := fun l ↦ a l * (1 + (-1) ^ l.natAbs)
  have hsum : ∀ y : ℝ, ∑ l ∈ Finset.Icc (-(M : ℤ)) M, d l * Real.exp (-(4 * l * y))
      = ((‖S.vec c (y * Complex.I)‖ ^ 2 + ‖S'.vec c (y * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [Complex.ofReal_add, e0, e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [d]
    ring
  have hnorm : ∀ y : ℝ, ‖∑ l ∈ Finset.Icc (-(M : ℤ)) M, d l * Real.exp (-(4 * l * y))‖
      = ‖S.vec c (y * Complex.I)‖ ^ 2 + ‖S'.vec c (y * Complex.I)‖ ^ 2 := by
    intro y
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbig : ∀ l ∈ Finset.Icc (-(M : ℤ)) M, A < 4 * |(l : ℝ)| → d l = 0 := by
    intro l hl hA
    refine coeff_zero (C := C + C) (A := A) (fun y ↦ ?_) hl hA
    rw [hnorm]
    linarith [h1 y, h2 y]
  have hodd : ∀ l : ℤ, Odd l → d l = 0 := by
    intro l hl
    simp only [d]
    rw [(Int.natAbs_odd.mpr hl).neg_one_pow]
    ring
  have hterm : ∀ l ∈ Finset.Icc (-(M : ℤ)) M, ∀ y : ℝ,
      ‖d l * Real.exp (-(4 * l * y))‖ ≤ ‖d l‖ * Real.exp (8 * m * |y|) := by
    intro l hl y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases h0 : d l = 0
    · rw [h0, norm_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h3 : 4 * |(l : ℝ)| ≤ A := by
      by_contra h
      exact h0 (hbig l hl (not_le.mp h))
    have h4 : 4 * |(l : ℝ)| ≤ 8 * m := by
      rcases Int.even_or_odd l with ⟨k, hk⟩ | h
      · have h5 : |l| < 2 * ((m : ℤ) + 1) := by
          have h6 : |(l : ℝ)| < 2 * ((m : ℝ) + 1) := by linarith
          exact_mod_cast h6
        have h7 : |l| ≤ 2 * (m : ℤ) := by
          rcases abs_cases l with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        have h9 : |(l : ℝ)| ≤ 2 * (m : ℝ) := by exact_mod_cast h7
        linarith
      · exact absurd (hodd l h) h0
    calc -(4 * (l : ℝ) * y) ≤ |4 * (l : ℝ) * y| := neg_le_abs _
      _ = 4 * |(l : ℝ)| * |y| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 8 * m * |y| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  have hall : ∀ y : ℝ, ‖S.vec c (y * Complex.I)‖ ^ 2 + ‖S'.vec c (y * Complex.I)‖ ^ 2
      ≤ (∑ l ∈ Finset.Icc (-(M : ℤ)) M, ‖d l‖) * Real.exp (8 * m * |y|) := by
    intro y
    rw [← hnorm, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ hterm l hl y)
  exact ⟨_, fun y ↦ le_trans (le_add_of_nonneg_right (by positivity)) (hall y),
    fun y ↦ le_trans (le_add_of_nonneg_left (by positivity)) (hall y)⟩

/-! ## 6. The cut moved by one insertion -/

lemma inner_V {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (x y : K) :
    inner ℂ (S.V a b x) y = inner ℂ x (S.V (conj a) (conj b) y) := by
  rw [← S.V_star ha hb, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

lemma inner_B (i : ι) {q : ℝ} (hq : 0 < q) (x y : K) :
    inner ℂ (S.B i q x) y = inner ℂ x (S.B i q y) := by
  have h : S.B i q y = (star (S.B i q)) y := by rw [S.B_star i q hq]
  rw [h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma full_cons {q : ℝ} (hq : 0 < q) {e : ℂ × ℂ × ι} {c : List (ℂ × ℂ × ι)}
    (h : q < room (e :: c)) : S.full (e :: c)
      = S.V (e.1 - (q : ℂ) / 2) (e.2.1 - (q : ℂ) / 2) (S.B e.2.2 q (S.ket q c)) := by
  have h1 := fine_of_lt_room _ h e List.mem_cons_self
  have h2 : 0 < ((q : ℂ) / 2).re := by rw [half_re]; linarith
  have h3 : 0 < (e.1 - (q : ℂ)).re := by rw [sub_ofReal_re]; linarith [h1.1]
  have h4 : 0 < (e.2.1 - (q : ℂ)).re := by rw [sub_ofReal_re]; linarith [h1.2]
  have e1 : (q : ℂ) / 2 + (e.1 - (q : ℂ)) = e.1 - (q : ℂ) / 2 := by ring
  have e2 : (q : ℂ) / 2 + (e.2.1 - (q : ℂ)) = e.2.1 - (q : ℂ) / 2 := by ring
  rw [S.full_eq hq h]
  change (S.V ((q : ℂ) / 2) ((q : ℂ) / 2) * S.V (e.1 - (q : ℂ)) (e.2.1 - (q : ℂ)))
    (S.B e.2.2 q (S.ket q c)) = _
  rw [S.V_mul h2 h2 h3 h4, e1, e2]

/-- the gap together with its mirror image -/
def dbl (e : ℂ × ℂ × ι) : ℂ × ℂ × ι := (conj e.1 + e.1, conj e.2.1 + e.2.1, e.2.2)

lemma sub_half_re (a : ℂ) (q : ℝ) : (a - (q : ℂ) / 2).re = a.re - q / 2 := by
  rw [Complex.sub_re, half_re]

lemma conj_sub_half (a : ℂ) (q : ℝ) : conj (a - (q : ℂ) / 2) = conj a - (q : ℂ) / 2 := by
  have h : (q : ℂ) / 2 = ((q / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [map_sub, h, Complex.conj_ofReal]

lemma sq_full_cons {q : ℝ} (hq : 0 < q) {e : ℂ × ℂ × ι} {c : List (ℂ × ℂ × ι)}
    (h : q < room (e :: c)) : inner ℂ (S.full (e :: c)) (S.full (e :: c))
      = inner ℂ (S.ket q c) (S.B e.2.2 q (S.ket q (dbl e :: c))) := by
  have h1 := fine_of_lt_room _ h e List.mem_cons_self
  have h2 : 0 < (e.1 - (q : ℂ) / 2).re := by rw [sub_half_re]; linarith [h1.1]
  have h3 : 0 < (e.2.1 - (q : ℂ) / 2).re := by rw [sub_half_re]; linarith [h1.2]
  have h2' : 0 < (conj (e.1 - (q : ℂ) / 2)).re := by rwa [Complex.conj_re]
  have h3' : 0 < (conj (e.2.1 - (q : ℂ) / 2)).re := by rwa [Complex.conj_re]
  have e1 : conj (e.1 - (q : ℂ) / 2) + (e.1 - (q : ℂ) / 2) = conj e.1 + e.1 - (q : ℂ) := by
    rw [conj_sub_half]
    ring
  have e2 : conj (e.2.1 - (q : ℂ) / 2) + (e.2.1 - (q : ℂ) / 2)
      = conj e.2.1 + e.2.1 - (q : ℂ) := by
    rw [conj_sub_half]
    ring
  have key : S.V (conj (e.1 - (q : ℂ) / 2)) (conj (e.2.1 - (q : ℂ) / 2))
      (S.V (e.1 - (q : ℂ) / 2) (e.2.1 - (q : ℂ) / 2) (S.B e.2.2 q (S.ket q c)))
      = S.ket q (dbl e :: c) := by
    change (S.V _ _ * S.V _ _) (S.B e.2.2 q (S.ket q c)) = _
    rw [S.V_mul h2' h3' h2 h3, e1, e2]
    rfl
  rw [S.full_cons hq h, S.inner_V h2 h3, S.inner_B _ hq, key]

/-- the cut moved over the one insertion of a chain -/
lemma sq_le_nil {e u : ℂ × ℂ × ι} (he : 0 < e.1.re ∧ 0 < e.2.1.re)
    (hu : 0 < u.1.re ∧ 0 < u.2.1.re) (hlab : u.2.2 = e.2.2) :
    ‖S.full [e]‖ ^ 2 ≤ ‖S.full [u, dbl e]‖ * ‖S.full []‖ := by
  have hd : 0 < (dbl e).1.re ∧ 0 < (dbl e).2.1.re := by
    constructor
    · change 0 < (conj e.1 + e.1).re
      rw [Complex.add_re, Complex.conj_re]
      linarith [he.1]
    · change 0 < (conj e.2.1 + e.2.1).re
      rw [Complex.add_re, Complex.conj_re]
      linarith [he.2]
  have r1 : 0 < room [e] := room_pos _ fun e' he' ↦ by
    rw [List.mem_singleton] at he'
    rwa [he']
  have r2 : 0 < room [u, dbl e] := room_pos _ fun e' he' ↦ by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hu
    · rw [List.mem_singleton] at he'
      rwa [he']
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q < room [e] ∧ q < room [u, dbl e] :=
    ⟨min (room [e]) (room [u, dbl e]) / 2, half_pos (lt_min r1 r2),
      lt_of_lt_of_le (half_lt_self (lt_min r1 r2)) (min_le_left _ _),
      lt_of_lt_of_le (half_lt_self (lt_min r1 r2)) (min_le_right _ _)⟩
  have h1 := fine_of_lt_room _ hq2 u List.mem_cons_self
  have h2 : 0 < (u.1 - (q : ℂ) / 2).re := by rw [sub_half_re]; linarith [h1.1]
  have h3 : 0 < (u.2.1 - (q : ℂ) / 2).re := by rw [sub_half_re]; linarith [h1.2]
  have h2' : 0 < (conj (u.1 - (q : ℂ) / 2)).re := by rwa [Complex.conj_re]
  have h3' : 0 < (conj (u.2.1 - (q : ℂ) / 2)).re := by rwa [Complex.conj_re]
  have e0 : S.full [] = S.Om := by
    change S.T (room [] / 2) S.Om = S.Om
    exact S.T_Om (by change 0 < (1 : ℝ) / 2; norm_num)
  have e1 : inner ℂ (S.full [e]) (S.full [e]) = inner ℂ (S.full []) (S.full [u, dbl e]) := by
    rw [S.sq_full_cons hq hq1, S.full_cons hq hq2, e0, hlab]
    change inner ℂ S.Om _ = _
    conv_lhs => rw [← S.V_Om h2' h3']
    rw [S.inner_V h2' h3', Complex.conj_conj, Complex.conj_conj]
  rw [sq_norm_eq, e1, mul_comm]
  exact norm_inner_le_norm _ _

/-- the cut moved over the first insertion of a chain of at least two -/
lemma sq_le_cons {e e' : ℂ × ℂ × ι} {c : List (ℂ × ℂ × ι)}
    (h : ∀ d ∈ e :: e' :: c, 0 < d.1.re ∧ 0 < d.2.1.re) :
    ‖S.full (e :: e' :: c)‖ ^ 2
      ≤ ‖S.full ((conj e'.1 / 2, conj e'.2.1 / 2, e.2.2) :: dbl e :: e' :: c)‖
        * ‖S.full ((e'.1 / 2, e'.2.1 / 2, e'.2.2) :: c)‖ := by
  have he := h e List.mem_cons_self
  have he' := h e' (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc : ∀ d ∈ c, 0 < d.1.re ∧ 0 < d.2.1.re := fun d hd ↦
    h d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
  have hd : 0 < (dbl e).1.re ∧ 0 < (dbl e).2.1.re := by
    constructor
    · change 0 < (conj e.1 + e.1).re
      rw [Complex.add_re, Complex.conj_re]
      linarith [he.1]
    · change 0 < (conj e.2.1 + e.2.1).re
      rw [Complex.add_re, Complex.conj_re]
      linarith [he.2]
  have r1 : 0 < room (e :: e' :: c) := room_pos _ h
  have r2 : 0 < room (((conj e'.1 / 2, conj e'.2.1 / 2, e.2.2) : ℂ × ℂ × ι)
      :: dbl e :: e' :: c) := room_pos _ fun d hd' ↦ by
    rcases List.mem_cons.mp hd' with rfl | hd'
    · constructor
      · change 0 < (conj e'.1 / 2).re
        rw [re_div_two, Complex.conj_re]
        linarith [he'.1]
      · change 0 < (conj e'.2.1 / 2).re
        rw [re_div_two, Complex.conj_re]
        linarith [he'.2]
    · rcases List.mem_cons.mp hd' with rfl | hd'
      · exact hd
      · exact h d (List.mem_cons_of_mem _ hd')
  have r3 : 0 < room (((e'.1 / 2, e'.2.1 / 2, e'.2.2) : ℂ × ℂ × ι) :: c) :=
    room_pos _ fun d hd' ↦ by
      rcases List.mem_cons.mp hd' with rfl | hd'
      · constructor
        · change 0 < (e'.1 / 2).re
          rw [re_div_two]
          linarith [he'.1]
        · change 0 < (e'.2.1 / 2).re
          rw [re_div_two]
          linarith [he'.2]
      · exact hc d hd'
  obtain ⟨q, hq, hq1, hq2, hq3⟩ : ∃ q : ℝ, 0 < q ∧ q < room (e :: e' :: c) ∧
      q < room (((conj e'.1 / 2, conj e'.2.1 / 2, e.2.2) : ℂ × ℂ × ι) :: dbl e :: e' :: c) ∧
      q < room (((e'.1 / 2, e'.2.1 / 2, e'.2.2) : ℂ × ℂ × ι) :: c) := by
    have h0 := lt_min r1 (lt_min r2 r3)
    exact ⟨_, half_pos h0, lt_of_lt_of_le (half_lt_self h0) (min_le_left _ _),
      lt_of_lt_of_le (half_lt_self h0) ((min_le_right _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le (half_lt_self h0) ((min_le_right _ _).trans (min_le_right _ _))⟩
  have h1 := fine_of_lt_room _ hq3 _ List.mem_cons_self
  have h2 : 0 < (e'.1 / 2 - (q : ℂ) / 2).re := by
    rw [sub_half_re]
    linarith [h1.1]
  have h3 : 0 < (e'.2.1 / 2 - (q : ℂ) / 2).re := by
    rw [sub_half_re]
    linarith [h1.2]
  have c2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e4 : conj (e'.1 / 2 - (q : ℂ) / 2) = conj e'.1 / 2 - (q : ℂ) / 2 := by
    rw [conj_sub_half, map_div₀, c2]
  have e5 : conj (e'.2.1 / 2 - (q : ℂ) / 2) = conj e'.2.1 / 2 - (q : ℂ) / 2 := by
    rw [conj_sub_half, map_div₀, c2]
  have e6 : e'.1 / 2 - (q : ℂ) / 2 + (e'.1 / 2 - (q : ℂ) / 2) = e'.1 - (q : ℂ) := by ring
  have e7 : e'.2.1 / 2 - (q : ℂ) / 2 + (e'.2.1 / 2 - (q : ℂ) / 2) = e'.2.1 - (q : ℂ) := by ring
  have e8 : S.ket q (e' :: c) = S.V (e'.1 / 2 - (q : ℂ) / 2) (e'.2.1 / 2 - (q : ℂ) / 2)
      (S.full ((e'.1 / 2, e'.2.1 / 2, e'.2.2) :: c)) := by
    rw [S.full_cons hq hq3]
    change _ = (S.V _ _ * S.V _ _) (S.B e'.2.2 q (S.ket q c))
    rw [S.V_mul h2 h3 h2 h3, e6, e7]
    rfl
  have e1 : inner ℂ (S.full (e :: e' :: c)) (S.full (e :: e' :: c))
      = inner ℂ (S.full ((e'.1 / 2, e'.2.1 / 2, e'.2.2) :: c))
        (S.full ((conj e'.1 / 2, conj e'.2.1 / 2, e.2.2) :: dbl e :: e' :: c)) := by
    rw [S.sq_full_cons hq hq1, e8, S.inner_V h2 h3, e4, e5, S.full_cons hq hq2]
  rw [sq_norm_eq, e1, mul_comm]
  exact norm_inner_le_norm _ _

end LightSystem

section Cut

variable {ι : Type*}

/-- the longer of the two chains into which the square of a chain is cut -/
def cutL : List (ℂ × ι) → List (ℂ × ι)
  | [] => []
  | [p] => [(1, p.2), (p.1 + conj p.1, p.2)]
  | p :: p' :: c => (conj p'.1 / 2, p.2) :: (p.1 + conj p.1, p.2) :: p' :: c

/-- the shorter of the two chains into which the square of a chain is cut -/
def cutR : List (ℂ × ι) → List (ℂ × ι)
  | [] => []
  | [_] => []
  | _ :: p' :: c => (p'.1 / 2, p'.2) :: c

lemma length_cutL : ∀ {c : List (ℂ × ι)} {a : ℕ}, c.length = a + 1 → (cutL c).length = a + 2
  | [], a, h => by
    change 0 = a + 1 at h
    omega
  | [p], a, h => by
    change 1 = a + 1 at h
    change 2 = a + 2
    omega
  | p :: p' :: c, a, h => by
    change c.length + 1 + 1 = a + 1 at h
    change c.length + 1 + 1 + 1 = a + 2
    omega

lemma length_cutR : ∀ {c : List (ℂ × ι)} {a : ℕ}, c.length = a + 1 → (cutR c).length = a
  | [], a, h => by
    change 0 = a + 1 at h
    omega
  | [p], a, h => by
    change 1 = a + 1 at h
    change 0 = a
    omega
  | p :: p' :: c, a, h => by
    change c.length + 1 + 1 = a + 1 at h
    change c.length + 1 = a
    omega

lemma narrow_dbl {p : ℂ × ι} (h : 2 * |p.1.im| < p.1.re) :
    2 * |(p.1 + conj p.1).im| < (p.1 + conj p.1).re := by
  have h0 := abs_nonneg p.1.im
  rw [Complex.add_im, Complex.add_re, Complex.conj_im, Complex.conj_re, add_neg_cancel, abs_zero]
  linarith

lemma narrow_cutL : ∀ {c : List (ℂ × ι)}, Narrow c → Narrow (cutL c)
  | [], h => h
  | [p], h => fun e he ↦ by
    have h0 := h p List.mem_cons_self
    rcases List.mem_cons.mp he with rfl | he
    · change 2 * |(1 : ℂ).im| < (1 : ℂ).re
      rw [Complex.one_im, Complex.one_re, abs_zero]
      norm_num
    · rw [List.mem_singleton] at he
      rw [he]
      exact narrow_dbl h0
  | p :: p' :: c, h => fun e he ↦ by
    have h0 := h p List.mem_cons_self
    have h1 := h p' (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases List.mem_cons.mp he with rfl | he
    · change 2 * |(conj p'.1 / 2).im| < (conj p'.1 / 2).re
      rw [im_div_two, re_div_two, Complex.conj_im, Complex.conj_re, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rcases List.mem_cons.mp he with rfl | he
      · exact narrow_dbl h0
      · exact h e (List.mem_cons_of_mem _ he)

lemma narrow_cutR : ∀ {c : List (ℂ × ι)}, Narrow c → Narrow (cutR c)
  | [], h => h
  | [_], _ => fun e he ↦ absurd he List.not_mem_nil
  | p :: p' :: c, h => fun e he ↦ by
    have h1 := h p' (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases List.mem_cons.mp he with rfl | he
    · change 2 * |(p'.1 / 2).im| < (p'.1 / 2).re
      rw [im_div_two, re_div_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · exact h e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))

lemma atAngle_im (y : ℝ) (p : ℂ × ι) : atAngle (y * Complex.I) p
    = ((Real.exp y : ℂ) * (conj p.1 / 2), (Real.exp (-y) : ℂ) * (p.1 / 2), p.2) := by
  have h1 : -((y : ℂ) * Complex.I * Complex.I) = (y : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]
    ring
  have h2 : (y : ℂ) * Complex.I * Complex.I = ((-y : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  unfold atAngle
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]

lemma conj_two : conj (2 : ℂ) = 2 := map_ofNat _ 2

lemma dbl_atAngle (y : ℝ) (p : ℂ × ι) : LightSystem.dbl (atAngle (y * Complex.I) p)
    = atAngle (y * Complex.I) (p.1 + conj p.1, p.2) := by
  rw [atAngle_im, atAngle_im]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change conj ((Real.exp y : ℂ) * (conj p.1 / 2)) + (Real.exp y : ℂ) * (conj p.1 / 2)
      = (Real.exp y : ℂ) * (conj (p.1 + conj p.1) / 2)
    rw [map_mul, map_div₀, conj_two, Complex.conj_ofReal, Complex.conj_conj, map_add,
      Complex.conj_conj]
    ring
  · change conj ((Real.exp (-y) : ℂ) * (p.1 / 2)) + (Real.exp (-y) : ℂ) * (p.1 / 2)
      = (Real.exp (-y) : ℂ) * ((p.1 + conj p.1) / 2)
    rw [map_mul, map_div₀, conj_two, Complex.conj_ofReal]
    ring

lemma half_atAngle (y : ℝ) (p : ℂ × ι) :
    ((atAngle (y * Complex.I) p).1 / 2, (atAngle (y * Complex.I) p).2.1 / 2,
      (atAngle (y * Complex.I) p).2.2) = atAngle (y * Complex.I) (p.1 / 2, p.2) := by
  rw [atAngle_im, atAngle_im]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (Real.exp y : ℂ) * (conj p.1 / 2) / 2 = (Real.exp y : ℂ) * (conj (p.1 / 2) / 2)
    rw [map_div₀, conj_two]
    ring
  · change (Real.exp (-y) : ℂ) * (p.1 / 2) / 2 = (Real.exp (-y) : ℂ) * (p.1 / 2 / 2)
    ring

lemma conj_half_atAngle (y : ℝ) (p : ℂ × ι) (i : ι) :
    (conj (atAngle (y * Complex.I) p).1 / 2, conj (atAngle (y * Complex.I) p).2.1 / 2, i)
      = atAngle (y * Complex.I) (conj p.1 / 2, i) := by
  rw [atAngle_im, atAngle_im]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change conj ((Real.exp y : ℂ) * (conj p.1 / 2)) / 2
      = (Real.exp y : ℂ) * (conj (conj p.1 / 2) / 2)
    rw [map_mul, map_div₀, conj_two, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · change conj ((Real.exp (-y) : ℂ) * (p.1 / 2)) / 2
      = (Real.exp (-y) : ℂ) * (conj p.1 / 2 / 2)
    rw [map_mul, map_div₀, conj_two, Complex.conj_ofReal]
    ring

lemma atAngle_im_pos {c : List (ℂ × ι)} (hc : Narrow c) (y : ℝ) :
    ∀ d ∈ c.map (atAngle (y * Complex.I)), 0 < d.1.re ∧ 0 < d.2.1.re := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  have hre : ((y : ℂ) * Complex.I).re = 0 := by
    have := re_add_mul_I 0 y
    rwa [Complex.ofReal_zero, zero_add] at this
  have h2 := hc.front_pos hp (x := 0) (by rw [abs_zero]; linarith [Real.pi_pos])
  constructor
  · rw [re_atAngle_fst, hre]
    positivity
  · rw [re_atAngle_snd, hre]
    positivity

lemma prod_le {u v C₁ C₂ s t : ℝ} (hu : u ^ 2 ≤ C₁ * Real.exp s) (hv : v ^ 2 ≤ C₂ * Real.exp t) :
    u * v ≤ (C₁ + C₂) / 2 * Real.exp ((s + t) / 2) := by
  have h1 : (u * Real.exp ((t - s) / 4)) ^ 2 ≤ C₁ * Real.exp ((s + t) / 2) := by
    calc (u * Real.exp ((t - s) / 4)) ^ 2 = u ^ 2 * Real.exp ((t - s) / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ C₁ * Real.exp s * Real.exp ((t - s) / 2) :=
          mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = C₁ * Real.exp ((s + t) / 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h2 : (v * Real.exp (-((t - s) / 4))) ^ 2 ≤ C₂ * Real.exp ((s + t) / 2) := by
    calc (v * Real.exp (-((t - s) / 4))) ^ 2 = v ^ 2 * Real.exp (-((t - s) / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ C₂ * Real.exp t * Real.exp (-((t - s) / 2)) :=
          mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = C₂ * Real.exp ((s + t) / 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h3 : u * v = (u * Real.exp ((t - s) / 4)) * (v * Real.exp (-((t - s) / 4))) := by
    have e : Real.exp ((t - s) / 4) * Real.exp (-((t - s) / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc u * v = u * v * 1 := (mul_one _).symm
      _ = u * v * (Real.exp ((t - s) / 4) * Real.exp (-((t - s) / 4))) := by rw [e]
      _ = _ := by ring
  have h4 := two_mul_le_add_sq (u * Real.exp ((t - s) / 4)) (v * Real.exp (-((t - s) / 4)))
  rw [h3]
  linarith

end Cut

namespace LightSystem

variable {ι : Type*} {g : List (ℂ × ι) → ℝ} {κ : ℝ} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] (S : LightSystem ι g κ K)

/-- **THE CUT MOVED BY ONE INSERTION**: the square of the vector of a chain with `a + 1` insertions
    is at most the product of the sizes of two vectors with `a + 2` and with `a` insertions. -/
lemma vec_sq_le {c : List (ℂ × ι)} (hc : Narrow c) (hne : c ≠ []) (y : ℝ) :
    ‖S.vec c (y * Complex.I)‖ ^ 2
      ≤ ‖S.vec (cutL c) (y * Complex.I)‖ * ‖S.vec (cutR c) (y * Complex.I)‖ := by
  match c, hc, hne with
  | [], _, hne => exact absurd rfl hne
  | [p], hc, _ =>
    have h1 := atAngle_im_pos hc y _ List.mem_cons_self
    have h2 := atAngle_im_pos (narrow_cutL hc) y _ List.mem_cons_self
    have h3 := S.sq_le_nil (e := atAngle (y * Complex.I) p)
      (u := atAngle (y * Complex.I) ((1 : ℂ), p.2)) h1 h2 rfl
    rw [dbl_atAngle] at h3
    exact h3
  | p :: p' :: c, hc, _ =>
    have h3 := S.sq_le_cons (e := atAngle (y * Complex.I) p) (e' := atAngle (y * Complex.I) p')
      (c := c.map (atAngle (y * Complex.I))) (atAngle_im_pos hc y)
    rw [dbl_atAngle, half_atAngle] at h3
    have e1 := conj_half_atAngle y p' (atAngle (y * Complex.I) p).2.2
    rw [e1] at h3
    exact h3

variable {g' : List (ℂ × ι) → ℝ} {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  [CompleteSpace K'] (S' : LightSystem ι g' κ K')

/-- every narrow chain with `a` insertions has, in both systems, a vector whose square rises at
    most as `exp (8 m |y|)` along the imaginary angles -/
def Level (a m : ℕ) : Prop := ∀ c : List (ℂ × ι), Narrow c → c.length = a → ∃ C : ℝ,
  (∀ y : ℝ, ‖S.vec c (y * Complex.I)‖ ^ 2 ≤ C * Real.exp (8 * m * |y|)) ∧
    ∀ y : ℝ, ‖S'.vec c (y * Complex.I)‖ ^ 2 ≤ C * Real.exp (8 * m * |y|)

lemma sq_vec_le {c : List (ℂ × ι)} (hc : Narrow c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    ‖S.vec c (y * Complex.I)‖ ^ 2 ≤ C * Real.exp (2 * κ * c.length * |y|) := by
  obtain ⟨C, hC, h⟩ := S.norm_vec_le c hc
  refine ⟨C ^ 2, sq_nonneg _, fun y ↦ ?_⟩
  have hre : ((y : ℂ) * Complex.I).re = 0 := by
    have := re_add_mul_I 0 y
    rwa [Complex.ofReal_zero, zero_add] at this
  have him : ((y : ℂ) * Complex.I).im = y := by
    have := im_add_mul_I 0 y
    rwa [Complex.ofReal_zero, zero_add] at this
  have h1 := h (y * Complex.I) (by rw [hre, abs_zero]; linarith [Real.pi_pos])
  rw [him] at h1
  calc ‖S.vec c (y * Complex.I)‖ ^ 2 ≤ (C * Real.exp (κ * c.length * |y|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = C ^ 2 * Real.exp (2 * κ * c.length * |y|) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- **EVERY LEVEL IS ZERO**: with fewer than four powers of the spread for each insertion, the
    vectors of the narrow chains are bounded along the imaginary angles. -/
theorem level_zero (hκ0 : 0 ≤ κ) (hκ : κ < 4) (hg : ∀ l : List (ℂ × ι),
      (l.map Prod.fst).Nodup → g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    (a : ℕ) : S.Level S' a 0 := by
  have top : ∀ a : ℕ, S.Level S' a ⌊κ * a / 4⌋₊ := by
    intro a c hc hlen
    obtain ⟨C₁, hC₁, h1⟩ := S.sq_vec_le hc
    obtain ⟨C₂, hC₂, h2⟩ := S'.sq_vec_le hc
    refine S.round S' hg hq hc (C := C₁ + C₂) (A := 2 * κ * c.length) (fun y ↦ ?_) (fun y ↦ ?_) ?_
    · exact (h1 y).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · exact (h2 y).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · have h3 := Nat.lt_floor_add_one (κ * a / 4)
      rw [hlen]
      linarith
  refine levels_zero (P := S.Level S') hκ0 hκ ?_ top ?_ a
  · have h := top 0
    rwa [Nat.cast_zero, mul_zero, zero_div, Nat.floor_zero] at h
  · intro a m n hm hn c hc hlen
    have hne : c ≠ [] := by
      rintro rfl
      exact absurd hlen (by simp)
    obtain ⟨C₁, h1, h1'⟩ := hn (cutL c) (narrow_cutL hc) (length_cutL hlen)
    obtain ⟨C₂, h2, h2'⟩ := hm (cutR c) (narrow_cutR hc) (length_cutR hlen)
    have e : ∀ y : ℝ, (8 * (n : ℝ) * |y| + 8 * (m : ℝ) * |y|) / 2 = 4 * ((m : ℝ) + n) * |y| :=
      fun y ↦ by ring
    refine S.round S' hg hq hc (C := (C₁ + C₂) / 2) (A := 4 * ((m : ℝ) + n)) (fun y ↦ ?_)
      (fun y ↦ ?_) ?_
    · have h3 := (S.vec_sq_le hc hne y).trans (prod_le (h1 y) (h2 y))
      rwa [e] at h3
    · have h3 := (S'.vec_sq_le hc hne y).trans (prod_le (h1' y) (h2' y))
      rwa [e] at h3
    · have h3 : m + n < 2 * ((m + n) / 2 + 1) := by omega
      have h4 : (m : ℝ) + n < 2 * (((m + n) / 2 : ℕ) + 1) := by exact_mod_cast h3
      linarith

include S S' in
/-- **A NARROW CHAIN MAY BE TURNED** by every angle under an eighth of a turn. -/
theorem turn_narrow (hκ0 : 0 ≤ κ) (hκ : κ < 4) (hg : ∀ l : List (ℂ × ι),
      (l.map Prod.fst).Nodup → g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    {c : List (ℂ × ι)} (hc : Narrow c) {θ : ℝ} (hθ1 : -(Real.pi / 4) ≤ θ)
    (hθ2 : θ < Real.pi / 4) : g ((pos c).map (turn θ)) = g (pos c) := by
  have hπ := Real.pi_pos
  have hnil : Narrow ([] : List (ℂ × ι)) := fun p hp ↦ absurd hp List.not_mem_nil
  obtain ⟨C₀, hC₀⟩ := S.norm_pair_le hnil hc
  obtain ⟨a, ha⟩ := waves (S.differentiableOn_pair hnil hc)
    (fun z hz1 hz2 ↦ S.pair_quarter hq hnil hc hz1 hz2) hC₀
  obtain ⟨M, hM⟩ :=
    exists_nat_gt (κ * ((([] : List (ℂ × ι)).length : ℝ) + c.length) / 4)
  have hM' : κ * ((([] : List (ℂ × ι)).length : ℝ) + c.length) < 4 * ((M : ℝ) + 1) := by
    rw [div_lt_iff₀ (by norm_num)] at hM
    linarith
  obtain ⟨C, hC, _⟩ := S.level_zero S' hκ0 hκ hg hq c.length c hc rfl
  obtain ⟨C', hC', _⟩ := S.level_zero S' hκ0 hκ hg hq 0 [] hnil rfl
  have hzero : ∀ l ∈ Finset.Icc (-(M : ℤ)) M, l ≠ 0 → a l = 0 := by
    intro l hl hl0
    refine coeff_zero (C := (C' + C) / 2) (A := 0) (fun y ↦ ?_) hl ?_
    · have h1 := ha M hM' 0 y (by linarith) (by linarith)
      rw [Complex.ofReal_zero, zero_add] at h1
      have h2 : ∑ l ∈ Finset.Icc (-(M : ℤ)) M, a l * Real.exp (-(4 * l * y))
          = S.pair [] c (y * Complex.I) := by
        rw [h1]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_zero, zero_mul, Complex.exp_zero, mul_one]
      have h3 : -conj ((y : ℂ) * Complex.I) = y * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      have h4 := prod_le (hC' y) (hC y)
      rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_div, Real.exp_zero, mul_one] at h4
      rw [h2, zero_mul, Real.exp_zero, mul_one]
      unfold pair
      rw [h3]
      exact (norm_inner_le_norm _ _).trans h4
    · have : (0 : ℝ) < |(l : ℝ)| := abs_pos.mpr (by exact_mod_cast hl0)
      linarith
  have hval : ∀ t : ℝ, -(Real.pi / 4) ≤ t → t < Real.pi / 4 → S.pair [] c (t : ℂ) = a 0 := by
    intro t ht1 ht2
    have h1 := ha M hM' t 0 ht1 ht2
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [h1, Finset.sum_eq_single 0]
    · simp
    · intro l hl hl0
      rw [hzero l hl hl0, zero_mul, zero_mul]
    · intro h0
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0
  have h1 := hval θ hθ1 hθ2
  have h2 := hval 0 (by linarith) (by linarith)
  rw [S.pair_ofReal hnil hc (abs_le.mpr ⟨by linarith, by linarith⟩)] at h1
  rw [S.pair_ofReal hnil hc (by rw [abs_zero]; linarith), ← h1, map_turn_zero] at h2
  exact (Complex.ofReal_injective h2).symm

end LightSystem

/-! ## 7. From narrow chains to every chain: the time stretched -/

section Stretch

variable {ι : Type*}

/-- the gap `p` with its time stretched by `s` -/
def str (s : ℝ) (p : ℂ × ι) : ℂ × ι :=
  (((s * p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I, p.2)

/-- the gap with its time stretched by the complex number `s`, turned by `θ`, along the first of
    the two light rays -/
def strA (θ : ℝ) (p : ℂ × ι) (s : ℂ) : ℂ :=
  Complex.exp (-(θ * Complex.I)) * ((s * (p.1.re : ℂ) - (p.1.im : ℂ) * Complex.I) / 2)

/-- the same along the second light ray -/
def strB (θ : ℝ) (p : ℂ × ι) (s : ℂ) : ℂ :=
  Complex.exp (θ * Complex.I) * ((s * (p.1.re : ℂ) + (p.1.im : ℂ) * Complex.I) / 2)

lemma str_one (p : ℂ × ι) : str 1 p = p := by
  change (((1 * p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I, p.2) = p
  rw [one_mul, Complex.re_add_im]

lemma re_str (s : ℝ) (p : ℂ × ι) : (str s p).1.re = s * p.1.re := re_add_mul_I _ _

lemma im_str (s : ℝ) (p : ℂ × ι) : (str s p).1.im = p.1.im := im_add_mul_I _ _

lemma atAngle_str (θ s : ℝ) (p : ℂ × ι) :
    atAngle (θ : ℂ) (str s p) = (strA θ p (s : ℂ), strB θ p (s : ℂ), p.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change Complex.exp (-(θ * Complex.I))
      * (conj (((s * p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I) / 2)
      = Complex.exp (-(θ * Complex.I)) * ((s * (p.1.re : ℂ) - (p.1.im : ℂ) * Complex.I) / 2)
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_mul]
    ring
  · change Complex.exp (θ * Complex.I)
      * ((((s * p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I) / 2)
      = Complex.exp (θ * Complex.I) * ((s * (p.1.re : ℂ) + (p.1.im : ℂ) * Complex.I) / 2)
    rw [Complex.ofReal_mul]

lemma differentiable_strA (θ : ℝ) (p : ℂ × ι) : Differentiable ℂ (strA θ p) := by
  unfold strA
  fun_prop

lemma differentiable_strB (θ : ℝ) (p : ℂ × ι) : Differentiable ℂ (strB θ p) := by
  unfold strB
  fun_prop

/-- the complex stretches at which every gap of the chain, turned by `θ`, goes forward -/
def ahead (θ : ℝ) (c : List (ℂ × ι)) : Set ℂ :=
  {s | ∀ p ∈ c, 0 < (strA θ p s).re ∧ 0 < (strB θ p s).re}

lemma isOpen_ahead (θ : ℝ) (c : List (ℂ × ι)) : IsOpen (ahead θ c) := by
  have e : ahead θ c = ⋂ p ∈ {p | p ∈ c}, {s | 0 < (strA θ p s).re ∧ 0 < (strB θ p s).re} := by
    ext s
    simp [ahead]
  rw [e]
  refine (List.finite_toSet c).isOpen_biInter fun p _ ↦ ?_
  exact (isOpen_lt continuous_const
      (Complex.continuous_re.comp (differentiable_strA θ p).continuous)).inter
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (differentiable_strB θ p).continuous))

lemma convex_ahead (θ : ℝ) (c : List (ℂ × ι)) : Convex ℝ (ahead θ c) := by
  intro s hs t ht a b ha hb hab p hp
  have h1 := hs p hp
  have h2 := ht p hp
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e1 : (strA θ p (a • s + b • t)).re = a • (strA θ p s).re + b • (strA θ p t).re := by
    have e : strA θ p (a • s + b • t) = (a : ℂ) * strA θ p s + (b : ℂ) * strA θ p t := by
      unfold strA
      rw [Complex.real_smul, Complex.real_smul]
      linear_combination
        (Complex.exp (-(θ * Complex.I)) * ((p.1.im : ℂ) * Complex.I) / 2) * hab'
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, smul_eq_mul, smul_eq_mul]
  have e2 : (strB θ p (a • s + b • t)).re = a • (strB θ p s).re + b • (strB θ p t).re := by
    have e : strB θ p (a • s + b • t) = (a : ℂ) * strB θ p s + (b : ℂ) * strB θ p t := by
      unfold strB
      rw [Complex.real_smul, Complex.real_smul]
      linear_combination
        -(Complex.exp (θ * Complex.I) * ((p.1.im : ℂ) * Complex.I) / 2) * hab'
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, smul_eq_mul, smul_eq_mul]
  constructor
  · rw [e1]
    exact (convex_Ioi (0 : ℝ)) h1.1 h2.1 ha hb hab
  · rw [e2]
    exact (convex_Ioi (0 : ℝ)) h1.2 h2.2 ha hb hab

lemma mem_ahead {θ s : ℝ} {c : List (ℂ × ι)} (h : ∀ p ∈ c, 0 < front θ (str s p).1) :
    (s : ℂ) ∈ ahead θ c := by
  intro p hp
  have h0 := h p hp
  have e := atAngle_str θ s p
  have h1 := re_atAngle_fst (θ : ℂ) (str s p)
  have h2 := re_atAngle_snd (θ : ℂ) (str s p)
  rw [e, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  constructor
  · change (strA θ p (s : ℂ)).re = _ at h1
    rw [h1]
    positivity
  · change (strB θ p (s : ℂ)).re = _ at h2
    rw [h2]
    positivity

lemma exists_small : ∀ c : List (ℂ × ι), (∀ p ∈ c, 0 < p.1.re) →
    ∃ η : ℝ, 0 < η ∧ η ≤ Real.pi / 4 ∧ ∀ p ∈ c, |p.1.im| * η < p.1.re / 2
  | [], _ => ⟨Real.pi / 4, by positivity, le_rfl, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | p :: c, h => by
    obtain ⟨η, hη, hη1, hηc⟩ := exists_small c fun p' hp' ↦ h p' (List.mem_cons_of_mem _ hp')
    have h0 := h p List.mem_cons_self
    have h1 : 0 < p.1.re / (2 * (|p.1.im| + 1)) := by positivity
    refine ⟨min η (p.1.re / (2 * (|p.1.im| + 1))), lt_min hη h1, (min_le_left _ _).trans hη1,
      fun p' hp' ↦ ?_⟩
    rcases List.mem_cons.mp hp' with h2 | hp'
    · rw [h2]
      calc |p.1.im| * min η (p.1.re / (2 * (|p.1.im| + 1)))
          ≤ |p.1.im| * (p.1.re / (2 * (|p.1.im| + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ < p.1.re / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [abs_nonneg p.1.im]
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
        (hηc p' hp')

lemma exists_large : ∀ c : List (ℂ × ι), (∀ p ∈ c, 0 < p.1.re) →
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ p ∈ c, 2 * |p.1.im| < Λ * p.1.re
  | [], _ => ⟨1, le_rfl, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | p :: c, h => by
    obtain ⟨Λ, hΛ, hΛc⟩ := exists_large c fun p' hp' ↦ h p' (List.mem_cons_of_mem _ hp')
    have h0 := h p List.mem_cons_self
    refine ⟨max Λ ((2 * |p.1.im| + 1) / p.1.re), hΛ.trans (le_max_left _ _), fun p' hp' ↦ ?_⟩
    rcases List.mem_cons.mp hp' with h2 | hp'
    · rw [h2]
      calc 2 * |p.1.im| < 2 * |p.1.im| + 1 := by linarith
        _ = (2 * |p.1.im| + 1) / p.1.re * p.1.re := (div_mul_cancel₀ _ h0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le
    · exact lt_of_lt_of_le (hΛc p' hp') (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (h p' (List.mem_cons_of_mem _ hp')).le)

lemma isWord_nil : IsWord ([] : List (ℂ × ι)) :=
  ⟨fun _ hp ↦ absurd hp List.not_mem_nil, List.nodup_nil⟩

end Stretch

namespace LightSystem

variable {ι : Type*} {g : List (ℂ × ι) → ℝ} {κ : ℝ} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] (S : LightSystem ι g κ K)
  {g' : List (ℂ × ι) → ℝ} {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  [CompleteSpace K'] (S' : LightSystem ι g' κ K')

/-- the vacuum against the vector of a chain with its time stretched by `s`, turned by `t` -/
def stretched (c : List (ℂ × ι)) (t : ℝ) (s : ℂ) : ℂ :=
  inner ℂ S.Om (S.full (c.map fun p ↦ (strA t p s, strB t p s, p.2)))

lemma differentiableOn_stretched (c : List (ℂ × ι)) (t : ℝ) :
    DifferentiableOn ℂ (S.stretched c t) (ahead t c) :=
  (innerSL ℂ S.Om).differentiable.comp_differentiableOn
    (S.differentiableOn_full (lab := fun p : ℂ × ι ↦ p.2) (isOpen_ahead t c)
      (fun p ↦ (differentiable_strA t p).differentiableOn)
      (fun p ↦ (differentiable_strB t p).differentiableOn) c fun _ hs p hp ↦ hs p hp)

lemma stretched_ofReal {c : List (ℂ × ι)} {t s : ℝ} (h : ∀ p ∈ c, 0 < front t (str s p).1) :
    S.stretched c t (s : ℂ) = ((g ((pos (c.map (str s))).map (turn t)) : ℝ) : ℂ) := by
  have e1 : (c.map fun p ↦ (strA t p (s : ℂ), strB t p (s : ℂ), p.2))
      = (c.map (str s)).map (atAngle (t : ℂ)) := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ ↦ (atAngle_str t s p).symm
  have h1 : ∀ p ∈ c.map (str s), 0 < front t p.1 := fun p hp ↦ by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h p' hp'
  have h2 := S.vec_ofReal (c.map (str s)) h1
  unfold vec at h2
  unfold stretched
  rw [e1, h2, ← S.emb_nil, S.emb_inner _ _ isWord_nil (isWord_turn _ h1)]
  rfl

include S S' in
/-- **EVERY CHAIN MAY BE TURNED BY A SMALL ANGLE**: the chain and the turned chain are read with the
    time stretched, where both are narrow, and carried back along the stretch. -/
theorem turn_small (hκ0 : 0 ≤ κ) (hκ : κ < 4) (hg : ∀ l : List (ℂ × ι),
      (l.map Prod.fst).Nodup → g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    (c : List (ℂ × ι)) (hc : ∀ p ∈ c, 0 < p.1.re) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, |θ| < η → g ((pos c).map (turn θ)) = g (pos c) := by
  obtain ⟨η, hη, hη1, hηc⟩ := exists_small c hc
  obtain ⟨Λ, hΛ, hΛc⟩ := exists_large c hc
  refine ⟨η, hη, fun θ hθ ↦ ?_⟩
  have hπ := Real.pi_pos
  have hfront : ∀ t : ℝ, |t| < η → ∀ s : ℝ, 1 ≤ s → ∀ p ∈ c, 0 < front t (str s p).1 := by
    intro t ht s hs p hp
    have h0 := hc p hp
    have h1 : 1 / 2 ≤ Real.cos t := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) (by linarith)
    have h2 : Real.sin t * p.1.im ≤ |p.1.im| * η := by
      calc Real.sin t * p.1.im ≤ |Real.sin t * p.1.im| := le_abs_self _
        _ = |p.1.im| * |Real.sin t| := by rw [abs_mul, mul_comm]
        _ ≤ |p.1.im| * η :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans ht.le) (abs_nonneg _)
    have h3 : 1 / 2 * p.1.re ≤ Real.cos t * (s * p.1.re) := by
      have h4 : p.1.re ≤ s * p.1.re := le_mul_of_one_le_left h0.le hs
      calc 1 / 2 * p.1.re ≤ Real.cos t * p.1.re := mul_le_mul_of_nonneg_right h1 h0.le
        _ ≤ Real.cos t * (s * p.1.re) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h5 := hηc p hp
    unfold front
    rw [re_str, im_str]
    linarith
  have h00 : |(0 : ℝ)| < η := by rwa [abs_zero]
  have hfar : ∀ s : ℝ, Λ < s → S.stretched c θ (s : ℂ) = S.stretched c 0 (s : ℂ) := by
    intro s hs
    have hN : Narrow (c.map (str s)) := fun p hp ↦ by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      rw [re_str, im_str]
      exact (hΛc p' hp').trans (mul_lt_mul_of_pos_right hs (hc p' hp'))
    have h1 := abs_lt.mp hθ
    rw [S.stretched_ofReal (hfront θ hθ s (by linarith)),
      S.stretched_ofReal (hfront 0 h00 s (by linarith)),
      S.turn_narrow S' hκ0 hκ hg hq hN (by linarith) (by linarith), map_turn_zero]
  have hU : IsOpen (ahead θ c ∩ ahead 0 c) := (isOpen_ahead θ c).inter (isOpen_ahead 0 c)
  have hUc : IsPreconnected (ahead θ c ∩ ahead 0 c) :=
    ((convex_ahead θ c).inter (convex_ahead 0 c)).isPreconnected
  have hmem : ∀ s : ℝ, 1 ≤ s → (s : ℂ) ∈ ahead θ c ∩ ahead 0 c := fun s hs ↦
    ⟨mem_ahead (hfront θ hθ s hs), mem_ahead (hfront 0 h00 s hs)⟩
  have h1 : S.stretched c θ ((1 : ℝ) : ℂ) = S.stretched c 0 ((1 : ℝ) : ℂ) :=
    (((S.differentiableOn_stretched c θ).mono Set.inter_subset_left).analyticOnNhd
      hU).eqOn_of_preconnected_of_frequently_eq
      (((S.differentiableOn_stretched c 0).mono Set.inter_subset_right).analyticOnNhd hU) hUc
      (hmem (Λ + 1) (by linarith))
      (frequently_real (p := fun w ↦ S.stretched c θ w = S.stretched c 0 w) (a := Λ) (b := Λ + 2)
        (by linarith) (by linarith) fun s hs _ ↦ hfar s hs) (hmem 1 le_rfl)
  have e : c.map (str 1) = c := by
    have e1 : (str 1 : ℂ × ι → ℂ × ι) = id := funext str_one
    rw [e1, List.map_id]
  rw [S.stretched_ofReal (hfront θ hθ 1 le_rfl), S.stretched_ofReal (hfront 0 h00 1 le_rfl), e,
    map_turn_zero] at h1
  exact Complex.ofReal_injective h1

end LightSystem

/-! ## 8. Every list of places -/

section Lists

variable {ι : Type*}

lemma chain_of_sorted : ∀ (s : List (ℂ × ι)) (b : ℂ), (∀ p ∈ s, b.re < p.1.re) →
    s.Pairwise (fun p p' ↦ p.1.re < p'.1.re) →
    ∃ c : List (ℂ × ι), (∀ p ∈ c, 0 < p.1.re) ∧ s = (pos c).map (mv b)
  | [], _, _, _ => ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, rfl⟩
  | p :: s, b, hb, hs => by
    rw [List.pairwise_cons] at hs
    obtain ⟨c, hc, e⟩ := chain_of_sorted s p.1 hs.1 hs.2
    refine ⟨(p.1 - b, p.2) :: c, fun p' hp' ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hp' with h | h
      · rw [h]
        change 0 < (p.1 - b).re
        rw [Complex.sub_re]
        linarith [hb p List.mem_cons_self]
      · exact hc p' h
    · have e1 : mv b ((p.1 - b, p.2) : ℂ × ι) = p := by
        change (p.1 - b + b, p.2) = p
        rw [sub_add_cancel]
      rw [pos, List.map_cons, map_mv_mv, e1]
      change p :: s = p :: (pos c).map (mv (p.1 - b + b))
      rw [sub_add_cancel, ← e]

lemma exists_before : ∀ l : List (ℂ × ι), ∃ b : ℂ, ∀ p ∈ l, b.re < p.1.re
  | [] => ⟨0, fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | p :: l => by
    obtain ⟨b, hb⟩ := exists_before l
    refine ⟨((min b.re (p.1.re - 1) : ℝ) : ℂ), fun p' hp' ↦ ?_⟩
    rw [Complex.ofReal_re]
    rcases List.mem_cons.mp hp' with h | h
    · rw [h]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (hb p' h)

/-- Every list of places with distinct times is, up to its order, a chain moved in the plane. -/
lemma exists_chain (l : List (ℂ × ι)) (h : (l.map fun p ↦ p.1.re).Nodup) :
    ∃ (a : ℂ) (c : List (ℂ × ι)), (∀ p ∈ c, 0 < p.1.re) ∧ l.Perm ((pos c).map (mv a)) := by
  classical
  let r : ℂ × ι → ℂ × ι → Prop := fun p p' ↦ p.1.re ≤ p'.1.re
  have htot : Std.Total r := ⟨fun p p' ↦ le_total p.1.re p'.1.re⟩
  have htr : IsTrans (ℂ × ι) r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
  have h1 : (l.insertionSort r).Pairwise r := List.pairwise_insertionSort r l
  have h2 : (l.insertionSort r).Perm l := List.perm_insertionSort r l
  have h3 : ((l.insertionSort r).map fun p ↦ p.1.re).Nodup := (h2.map _).nodup_iff.mpr h
  have h4 : (l.insertionSort r).Pairwise fun p p' ↦ p.1.re < p'.1.re := by
    have h5 : (l.insertionSort r).Pairwise fun p p' ↦ p.1.re ≠ p'.1.re :=
      List.pairwise_map.mp h3
    exact (h1.and h5).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  obtain ⟨b, hb⟩ := exists_before (l.insertionSort r)
  obtain ⟨c, hc, e⟩ := chain_of_sorted _ b hb h4
  refine ⟨b, c, hc, ?_⟩
  rw [← e]
  exact h2.symm

lemma countable_front_zero {w : ℂ} (hw : w ≠ 0) : {θ : ℝ | front θ w = 0}.Countable := by
  refine (Set.countable_range fun k : ℤ ↦
    (2 * (k : ℝ) + 1) * Real.pi / 2 - Complex.arg w).mono fun θ hθ ↦ ?_
  have h1 : Real.cos (θ + Complex.arg w) = 0 := by
    have h2 : front θ w = 0 := hθ
    have h3 : Real.cos θ * (w.re / ‖w‖) - Real.sin θ * (w.im / ‖w‖) = front θ w / ‖w‖ := by
      unfold front
      ring
    rw [Real.cos_add, Complex.cos_arg hw, Complex.sin_arg, h3, h2, zero_div]
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h1
  refine ⟨k, ?_⟩
  change (2 * (k : ℝ) + 1) * Real.pi / 2 - Complex.arg w = θ
  linarith

/-- The angles at which two places of a list come to one time are countable. -/
lemma countable_meet : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
    {θ : ℝ | ¬ (l.map fun p ↦ front θ p.1).Nodup}.Countable
  | [], _ => by
    have e : {θ : ℝ | ¬ (([] : List (ℂ × ι)).map fun p ↦ front θ p.1).Nodup} = ∅ := by
      ext θ
      simp
    rw [e]
    exact Set.countable_empty
  | p :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := countable_meet l h.2
    have h1 : (⋃ p' ∈ {p' | p' ∈ l}, {θ : ℝ | front θ (p'.1 - p.1) = 0}).Countable :=
      (List.finite_toSet l).countable.biUnion fun p' hp' ↦ countable_front_zero fun h0 ↦
        h.1 (List.mem_map.mpr ⟨p', hp', sub_eq_zero.mp h0⟩)
    refine (h1.union ih).mono fun θ hθ ↦ ?_
    by_cases hl : (l.map fun p ↦ front θ p.1).Nodup
    · left
      have h2 : front θ p.1 ∈ l.map fun p ↦ front θ p.1 := by
        by_contra h3
        exact hθ (List.nodup_cons.mpr ⟨h3, hl⟩)
      obtain ⟨p', hp', e⟩ := List.mem_map.mp h2
      refine Set.mem_biUnion (show p' ∈ {p' | p' ∈ l} from hp') ?_
      have e' : front θ (p'.1 - p.1) = front θ p'.1 - front θ p.1 := by
        unfold front
        rw [Complex.sub_re, Complex.sub_im]
        ring
      change front θ (p'.1 - p.1) = 0
      rw [e', e, sub_self]
    · exact Or.inr hl

end Lists

/-- **THE TURN FROM TWO MIRRORS.** Let `g` be a function of the lists of labelled places of the
    plane, invariant under the moves of the plane, under the order of the list and under a quarter
    turn, and continuous along the turns. If `g` has a light system and the function turned by an
    eighth of a turn has one, both with the same number `κ < 4` of powers of the spread for each
    insertion, then `g` is invariant under every turn, at every list of pairwise distinct places. -/
theorem turn_invariant {ι : Type*} {g g' : List (ℂ × ι) → ℝ} {κ : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (S : LightSystem ι g κ K)
    {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (S' : LightSystem ι g' κ K') (hκ0 : 0 ≤ κ) (hκ : κ < 4)
    (hg : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    (hmv : ∀ (l : List (ℂ × ι)) (a : ℂ), (l.map Prod.fst).Nodup → g (l.map (mv a)) = g l)
    (hperm : ∀ l l' : List (ℂ × ι), l.Perm l' → (l.map Prod.fst).Nodup → g l = g l')
    (hcont : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      Continuous fun θ : ℝ ↦ g (l.map (turn θ)))
    {l : List (ℂ × ι)} (hl : (l.map Prod.fst).Nodup) (θ : ℝ) : g (l.map (turn θ)) = g l := by
  have hd : ∀ t ∈ Set.Ioo (min 0 θ) (max 0 θ) \
      {t : ℝ | ¬ (l.map fun p ↦ front t p.1).Nodup},
      HasDerivAt (fun t : ℝ ↦ g (l.map (turn t))) 0 t := by
    intro t ht
    have hN : ((l.map (turn t)).map fun p ↦ p.1.re).Nodup := by
      have h1 : (l.map fun p ↦ front t p.1).Nodup := not_not.mp ht.2
      have e : (l.map (turn t)).map (fun p ↦ p.1.re) = l.map fun p ↦ front t p.1 := by
        rw [List.map_map]
        exact List.map_congr_left fun p _ ↦ re_turn t p
      rwa [e]
    obtain ⟨a, c, hc, hpm⟩ := exists_chain _ hN
    obtain ⟨η, hη, hturn⟩ := S.turn_small S' hκ0 hκ hg hq c hc
    have hw := (isWord_pos c hc).apart
    have h1 : ∀ s : ℝ, |s| < η → g ((l.map (turn t)).map (turn s)) = g (pos c) := by
      intro s hs
      have e1 : ((pos c).map (mv a)).map (turn s)
          = ((pos c).map (turn s)).map (mv (Complex.exp (s * Complex.I) * a)) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p _ ↦ turn_mv s a p
      rw [hperm _ _ (hpm.map (turn s)) (nodup_turn s (nodup_turn t hl)), e1,
        hmv _ _ (nodup_turn s hw), hturn s hs]
    have h2 : (fun s : ℝ ↦ g (l.map (turn s))) =ᶠ[𝓝 t] fun _ ↦ g (pos c) := by
      filter_upwards [Metric.ball_mem_nhds t hη] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have h3 := h1 (s - t) hs
      rwa [map_turn_turn, add_sub_cancel] at h3
    exact (hasDerivAt_const t (g (pos c))).congr_of_eventuallyEq h2
  have h : ∫ _ in (0 : ℝ)..θ, (0 : ℝ) = g (l.map (turn θ)) - g (l.map (turn 0)) :=
    MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun t : ℝ ↦ g (l.map (turn t)))
      (fun _ ↦ (0 : ℝ)) (countable_meet l hl) (hcont l hl).continuousOn hd
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero, map_turn_zero] at h
  linarith

end

end Aperanton.TurnFromTwoMirrors4D
