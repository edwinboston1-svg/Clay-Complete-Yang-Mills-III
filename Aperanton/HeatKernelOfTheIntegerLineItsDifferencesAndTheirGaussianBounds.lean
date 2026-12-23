/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# The heat kernel of the integer line, its differences, and their Gaussian bounds

Namespace `Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

No object of the library: the text stands on Mathlib alone. It defines the heat kernel of the
integer line, `q t n = (2π)⁻¹ ∫_{-π}^{π} cos (n k) exp (-t (2 - 2 cos k)) dk`, the kernel of the
semigroup of the lattice Laplacian `f ↦ f (· + 1) + f (· - 1) - 2 f` on `ℤ`. The lattice
projection onto closed two-forms on `ℤ⁴` (`globalProj`, root 1747) has for entries second
differences of the Green function `∫_0^∞ ∏_μ q t (x μ) dt`; the pair kernel of two cube fields
(`pairKernel`, root 1788) is a sum of squares of those entries.

## What it proves

* `hasDerivAt_q`, `q_zero`: THE HEAT EQUATION. `d/dt q t n = q t (n + 1) + q t (n - 1) - 2 q t n`
  at every real `t`, and `q 0 n` is `1` at `n = 0` and `0` elsewhere.
* `integral_shift`, `ker_tilt`: THE TILT. For an entire function with the period `2π`, the
  integral over `[-π, π]` is the integral over the same segment moved by `s` in the imaginary
  direction (Cauchy's theorem on a rectangle whose vertical sides cancel).
* `Kind`, `lk`: the four kernels `q t n`, `q t (n + 1) - q t n`, `q t n - q t (n - 1)` and
  `q t (n + 1) + q t (n - 1) - 2 q t n`, of the orders `0, 1, 1, 2`; `hasDerivAt_lk`: each
  satisfies the heat equation.
* `abs_lk_le_const`, `abs_lk_le_exp`: for `t ≥ 0`, `|lk κ t n| ≤ cE`, and
  `|lk κ t n| ≤ cE exp (-|n| / 2)` when `4 t ≤ |n|`.
* `abs_lk_le_pow`, `abs_lk_le_gauss`: THE GAUSSIAN BOUNDS. For `t > 0`,
  `|lk κ t n| ≤ cK (√t)⁻¹ ^ (ord κ + 1)`, and for `|n| ≤ 4 t`
  `|lk κ t n| ≤ cK (√t)⁻¹ ^ (ord κ + 1) exp (-n² / (16 t))`.
* `gam`, `gam_eq_integral`: the Gaussian `gam t y = (2π)⁻¹ √(π / t) exp (-y² / (4 t))` is
  `(2π)⁻¹ ∫_ℝ cos (y k) exp (-t k²) dk`.
* `gk`, `abs_lk_sub_gk_le`: THE GAUSSIAN LIMIT. With `gk κ t n` the same difference of the
  Gaussian at the integers, `|lk κ t n - gk κ t n| ≤ cG (√t)⁻¹ ^ (ord κ + 2)` for `t ≥ 1`: one
  more power of `(√t)⁻¹` than the size of the kernel. `abs_gk_le`: the bound of `gk`.

## The constants at the values the hypotheses force

`cE = 9 (π + 1)² < 155`, `cK = 288 π³ < 8931`, `cG = 2 cQ + cS` with
`cQ = (2π)⁻¹ (π⁴ √(π³/2) / 2 + 8 √(2π) / π²) < 31` and
`cS = (2π)⁻¹ (π⁶ √(π³/2) + 32 √(2π) / π⁴) < 603`. The true sizes are `(4πt)^(-1/2) ≈ 0.28 / √t`
for the kernel: the constants are not sharp, and no statement of this text asks them to be.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594): the two-point function of the rescaled cube field at the separation
`r` is `cAFCube / (r⁸ log² (1 / r))` at short separations. For SU(2) the constant
`cAFCube = 9 / 7744` is `c₁⁻² c_R⁻²` times the limit of `|x|⁸ pairKernel x` at large `x`, with
`c₁ = 11 / (6 π²)` and `c_R = 4`; that limit is `1 / (16 π⁴)` when the entries of the lattice
projection tend to the second derivatives of `1 / (4 π² |x|²)`. This text is the one-dimensional
part of that limit: the Gaussian bounds and the Gaussian limit of the factors of the heat kernel
of `ℤ⁴`.
-/

namespace Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds

open MeasureTheory Set Filter
open scoped Real Topology

set_option autoImplicit false
noncomputable section

local notation "cexp" => Complex.exp
local notation "𝕚" => Complex.I

/-- Closes an equality of casts. -/
local macro "cast_done" : tactic =>
  `(tactic| first | (norm_cast; done) | (push_cast; done) | (push_cast; ring; done) |
    (simp; done))

/-- Closes an equality of fractions. -/
local macro "fsr" : tactic =>
  `(tactic| first | (field_simp; done) | (field_simp; ring; done) | (ring; done))

/-! ## The symbol of the lattice Laplacian on the line -/

/-- The symbol `2 - 2 cos k` of the lattice Laplacian on the integer line. -/
def lam (k : ℝ) : ℝ := 2 - 2 * Real.cos k

theorem continuous_lam : Continuous lam := by
  unfold lam
  exact continuous_const.sub (continuous_const.mul Real.continuous_cos)

theorem lam_nonneg (k : ℝ) : 0 ≤ lam k := by
  unfold lam
  linarith [Real.cos_le_one k]

theorem lam_le_four (k : ℝ) : lam k ≤ 4 := by
  unfold lam
  linarith [Real.neg_one_le_cos k]

theorem lam_le_sq (k : ℝ) : lam k ≤ k ^ 2 := by
  unfold lam
  linarith [Real.one_sub_sq_div_two_le_cos (x := k)]

theorem lam_ge {k : ℝ} (hk : |k| ≤ π) : 4 / π ^ 2 * k ^ 2 ≤ lam k := by
  unfold lam
  have h := Real.cos_le_one_sub_mul_cos_sq hk
  have e : 4 / π ^ 2 * k ^ 2 = 2 * (2 / π ^ 2 * k ^ 2) := by ring
  rw [e]
  linarith

theorem sq_sub_lam_le (k : ℝ) : k ^ 2 - lam k ≤ k ^ 4 := by
  have hk4 : 0 ≤ k ^ 4 := by positivity
  by_cases h : |k| ≤ 1
  · have hb := (le_abs_self _).trans (Real.cos_bound h)
    have h4 : |k| ^ 4 = k ^ 4 := by
      have e : |k| ^ 4 = (|k| ^ 2) ^ 2 := by ring
      rw [e, sq_abs]
      ring
    rw [h4] at hb
    unfold lam
    linarith
  · have h1 : 1 < |k| := not_le.mp h
    have h2 : 1 ≤ k ^ 2 := by
      have h3 : (1 : ℝ) ≤ |k| ^ 2 := by nlinarith [abs_nonneg k]
      rwa [sq_abs] at h3
    have h3 : k ^ 2 ≤ k ^ 4 := by
      nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr h2)]
    linarith [lam_nonneg k]

/-! ## The heat kernel of the integer line -/

/-- The heat kernel of the integer line at the time `t`, at the point `n`. -/
def q (t : ℝ) (n : ℤ) : ℝ :=
  (2 * π)⁻¹ * ∫ k in (-π)..π, Real.cos (n * k) * Real.exp (-(t * lam k))

theorem continuous_integrand (n : ℤ) (t : ℝ) :
    Continuous fun k : ℝ => Real.cos (n * k) * Real.exp (-(t * lam k)) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_lam).neg)

theorem cos_shift (n : ℤ) (k : ℝ) :
    Real.cos (((n + 1 : ℤ) : ℝ) * k) + Real.cos (((n - 1 : ℤ) : ℝ) * k) -
      2 * Real.cos (n * k) = -(lam k) * Real.cos (n * k) := by
  have h1 : ((n + 1 : ℤ) : ℝ) * k = n * k + k := by
    push_cast
    ring
  have h2 : ((n - 1 : ℤ) : ℝ) * k = n * k - k := by
    push_cast
    ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  unfold lam
  ring

theorem integral_lam_cos (n : ℤ) (t : ℝ) :
    (2 * π)⁻¹ * ∫ k in (-π)..π, -(lam k) * (Real.cos (n * k) * Real.exp (-(t * lam k))) =
      q t (n + 1) + q t (n - 1) - 2 * q t n := by
  have hi : ∀ m : ℤ, IntervalIntegrable
      (fun k : ℝ => Real.cos (m * k) * Real.exp (-(t * lam k))) volume (-π) π :=
    fun m => (continuous_integrand m t).intervalIntegrable _ _
  have hA : ∫ k in (-π)..π, -(lam k) * (Real.cos (n * k) * Real.exp (-(t * lam k))) =
      (∫ k in (-π)..π, Real.cos (((n + 1 : ℤ) : ℝ) * k) * Real.exp (-(t * lam k))) +
        (∫ k in (-π)..π, Real.cos (((n - 1 : ℤ) : ℝ) * k) * Real.exp (-(t * lam k))) -
        2 * ∫ k in (-π)..π, Real.cos (n * k) * Real.exp (-(t * lam k)) := by
    rw [← intervalIntegral.integral_add (hi (n + 1)) (hi (n - 1)),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hi (n + 1)).add (hi (n - 1))) ((hi n).const_mul 2)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    have h := cos_shift n k
    change -(lam k) * (Real.cos (n * k) * Real.exp (-(t * lam k))) =
      Real.cos (((n + 1 : ℤ) : ℝ) * k) * Real.exp (-(t * lam k)) +
        Real.cos (((n - 1 : ℤ) : ℝ) * k) * Real.exp (-(t * lam k)) -
        2 * (Real.cos (n * k) * Real.exp (-(t * lam k)))
    linear_combination (-Real.exp (-(t * lam k))) * h
  unfold q
  rw [hA]
  ring

/-- THE HEAT EQUATION of the integer line. -/
theorem hasDerivAt_q (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s => q s n) (q t (n + 1) + q t (n - 1) - 2 * q t n) t := by
  have hcont' : Continuous fun k : ℝ =>
      -(lam k) * (Real.cos (n * k) * Real.exp (-(t * lam k))) :=
    continuous_lam.neg.mul (continuous_integrand n t)
  have hbound : ∀ᵐ k ∂(volume : Measure ℝ), k ∈ uIoc (-π) π → ∀ s ∈ Metric.ball t 1,
      ‖-(lam k) * (Real.cos (n * k) * Real.exp (-(s * lam k)))‖ ≤
        4 * Real.exp (4 * (|t| + 1)) := by
    refine Eventually.of_forall fun k _ s hs => ?_
    have hs' : |s| ≤ |t| + 1 := by
      have h := Metric.mem_ball.mp hs
      rw [Real.dist_eq] at h
      have h' := abs_lt.mp h
      exact abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have he : Real.exp (-(s * lam k)) ≤ Real.exp (4 * (|t| + 1)) := by
      apply Real.exp_le_exp.mpr
      have h1 : -(s * lam k) ≤ |s| * lam k := by
        have h0 : 0 ≤ (|s| + s) * lam k :=
          mul_nonneg (by linarith [neg_abs_le s]) (lam_nonneg k)
        nlinarith
      have h2 : |s| * lam k ≤ (|t| + 1) * 4 :=
        mul_le_mul hs' (lam_le_four k) (lam_nonneg k) (by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (lam_nonneg k),
      abs_of_pos (Real.exp_pos _)]
    calc lam k * (|Real.cos (n * k)| * Real.exp (-(s * lam k)))
        ≤ 4 * (1 * Real.exp (4 * (|t| + 1))) :=
          mul_le_mul (lam_le_four k)
            (mul_le_mul (Real.abs_cos_le_one _) he (Real.exp_pos _).le zero_le_one)
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by norm_num)
      _ = 4 * Real.exp (4 * (|t| + 1)) := by ring
  have hdiff : ∀ᵐ k ∂(volume : Measure ℝ), k ∈ uIoc (-π) π → ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun s : ℝ => Real.cos (n * k) * Real.exp (-(s * lam k)))
        (-(lam k) * (Real.cos (n * k) * Real.exp (-(s * lam k)))) s := by
    refine Eventually.of_forall fun k _ s _ => ?_
    have h0 : HasDerivAt (fun y : ℝ => -(y * lam k)) (-(lam k)) s := by
      have h00 : HasDerivAt (fun y : ℝ => y * (-(lam k))) (-(lam k)) s :=
        hasDerivAt_mul_const (-(lam k))
      convert h00 using 1
      funext y
      ring
    have h := (h0.exp).const_mul (Real.cos (n * k))
    convert h using 1
    ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℝ) (k : ℝ) => Real.cos (n * k) * Real.exp (-(s * lam k)))
    (F' := fun (s : ℝ) (k : ℝ) => -(lam k) * (Real.cos (n * k) * Real.exp (-(s * lam k))))
    (x₀ := t) (s := Metric.ball t 1) (a := -π) (b := π)
    (bound := fun _ => 4 * Real.exp (4 * (|t| + 1))) (μ := volume)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (continuous_integrand n s).aestronglyMeasurable)
    ((continuous_integrand n t).intervalIntegrable _ _)
    hcont'.aestronglyMeasurable
    hbound intervalIntegrable_const hdiff
  have hd := h.2.const_mul ((2 * π)⁻¹)
  rw [← integral_lam_cos n t]
  exact hd

theorem q_zero (n : ℤ) : q 0 n = if n = 0 then 1 else 0 := by
  unfold q
  have h0 : (fun k : ℝ => Real.cos (n * k) * Real.exp (-(0 * lam k))) =
      fun k : ℝ => Real.cos (n * k) := by
    funext k
    simp
  rw [h0]
  split_ifs with h
  · subst h
    have h2 : (2 * π) ≠ 0 := by positivity
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_neg_eq_add]
    rw [← two_mul]
    exact inv_mul_cancel₀ h2
  · have hn : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hn, integral_cos]
    have e1 : Real.sin (n * π) = 0 := Real.sin_int_mul_pi n
    have e2 : Real.sin (n * -π) = 0 := by
      rw [mul_neg, Real.sin_neg, e1, neg_zero]
    rw [e1, e2]
    simp

/-! ## The kernel as the real part of a complex integral, and the tilt of its contour -/

/-- The symbol of the lattice Laplacian at a complex frequency. -/
def Lam (ζ : ℂ) : ℂ := 2 - 2 * Complex.cos ζ

theorem Lam_ofReal (k : ℝ) : Lam (k : ℂ) = ((lam k : ℝ) : ℂ) := by
  unfold Lam lam
  cast_done

/-- The integrand of the kernel with the symbol `m`, at a complex frequency. -/
def ker (m : ℂ → ℂ) (n : ℤ) (t : ℝ) (ζ : ℂ) : ℂ :=
  cexp (𝕚 * (n : ℂ) * ζ) * m ζ * cexp (-((t : ℂ) * Lam ζ))

theorem differentiable_ker {m : ℂ → ℂ} (hm : Differentiable ℂ m) (n : ℤ) (t : ℝ) :
    Differentiable ℂ (ker m n t) := by
  change Differentiable ℂ fun ζ : ℂ =>
    cexp (𝕚 * (n : ℂ) * ζ) * m ζ * cexp (-((t : ℂ) * (2 - 2 * Complex.cos ζ)))
  fun_prop

theorem continuous_ker {m : ℂ → ℂ} (hm : Continuous m) (n : ℤ) (t : ℝ) :
    Continuous (ker m n t) := by
  change Continuous fun ζ : ℂ =>
    cexp (𝕚 * (n : ℂ) * ζ) * m ζ * cexp (-((t : ℂ) * (2 - 2 * Complex.cos ζ)))
  fun_prop

/-- THE TILT: the integral over a period of an entire periodic function does not change when
the segment is moved in the imaginary direction. -/
theorem integral_shift (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hp : ∀ ζ : ℂ, f (ζ + 2 * π) = f ζ) (s : ℝ) :
    ∫ x in (-π)..π, f (x : ℂ) = ∫ x in (-π)..π, f ((x : ℂ) + s * 𝕚) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-(π : ℂ))
    ((π : ℂ) + s * 𝕚) hf.differentiableOn
  have hz_re : (-(π : ℂ)).re = -π := by simp
  have hz_im : (-(π : ℂ)).im = 0 := by simp
  have hw_re : ((π : ℂ) + s * 𝕚).re = π := by simp
  have hw_im : ((π : ℂ) + s * 𝕚).im = s := by simp
  rw [hz_re, hz_im, hw_re, hw_im] at h
  have e0 : ∀ x : ℝ, f ((x : ℂ) + ((0 : ℝ) : ℂ) * 𝕚) = f (x : ℂ) := by
    intro x
    congr 1
    simp
  have e1 : ∀ y : ℝ, f (((-π : ℝ) : ℂ) + (y : ℂ) * 𝕚) = f ((π : ℂ) + (y : ℂ) * 𝕚) := by
    intro y
    rw [← hp (((-π : ℝ) : ℂ) + (y : ℂ) * 𝕚)]
    congr 1
    push_cast
    ring
  simp only [e0, e1] at h
  rw [add_sub_cancel_right] at h
  exact sub_eq_zero.mp h

theorem ker_periodic {m : ℂ → ℂ} (hp : ∀ ζ : ℂ, m (ζ + 2 * π) = m ζ) (n : ℤ) (t : ℝ)
    (ζ : ℂ) : ker m n t (ζ + 2 * π) = ker m n t ζ := by
  have h1 : cexp (𝕚 * (n : ℂ) * (ζ + 2 * π)) = cexp (𝕚 * (n : ℂ) * ζ) := by
    have e : 𝕚 * (n : ℂ) * (ζ + 2 * π) = 𝕚 * (n : ℂ) * ζ + (n : ℂ) * (2 * π * 𝕚) := by ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : Lam (ζ + 2 * π) = Lam ζ := by
    unfold Lam
    rw [Complex.cos_add_two_pi]
  unfold ker
  rw [h1, h2, hp]

theorem ker_tilt {m : ℂ → ℂ} (hm : Differentiable ℂ m) (hp : ∀ ζ : ℂ, m (ζ + 2 * π) = m ζ)
    (n : ℤ) (t s : ℝ) :
    ∫ k in (-π)..π, ker m n t (k : ℂ) = ∫ k in (-π)..π, ker m n t ((k : ℂ) + s * 𝕚) :=
  integral_shift _ (differentiable_ker hm n t) (ker_periodic hp n t) s

theorem re_cos_add_mul_I (k s : ℝ) :
    (Complex.cos ((k : ℂ) + s * 𝕚)).re = Real.cos k * Real.cosh s := by
  rw [Complex.cos_add_mul_I]
  have e : Complex.cos (k : ℂ) * Complex.cosh (s : ℂ) -
      Complex.sin (k : ℂ) * Complex.sinh (s : ℂ) * 𝕚 =
      ((Real.cos k * Real.cosh s : ℝ) : ℂ) +
        ((-(Real.sin k * Real.sinh s) : ℝ) : ℂ) * 𝕚 := by
    push_cast
    ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem norm_ker_le {m : ℂ → ℂ} (n : ℤ) {t : ℝ} (ht : 0 ≤ t) (k s : ℝ) :
    ‖ker m n t ((k : ℂ) + s * 𝕚)‖ ≤
      Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * ‖m ((k : ℂ) + s * 𝕚)‖ *
        Real.exp (-(t * lam k)) := by
  have h1 : (𝕚 * (n : ℂ) * ((k : ℂ) + s * 𝕚)).re = -(n * s) := by
    have e : 𝕚 * (n : ℂ) * ((k : ℂ) + s * 𝕚) =
        ((-((n : ℝ) * s) : ℝ) : ℂ) + (((n : ℝ) * k : ℝ) : ℂ) * 𝕚 := by
      push_cast
      linear_combination ((n : ℂ) * s) * Complex.I_sq
    rw [e]
    simp
  have h2 : (-((t : ℂ) * Lam ((k : ℂ) + s * 𝕚))).re =
      -(t * (2 - 2 * (Real.cos k * Real.cosh s))) := by
    have e2 : (Lam ((k : ℂ) + s * 𝕚)).re = 2 - 2 * (Real.cos k * Real.cosh s) := by
      unfold Lam
      have h2re : ((2 : ℂ) * Complex.cos ((k : ℂ) + s * 𝕚)).re =
          2 * (Real.cos k * Real.cosh s) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
          re_cos_add_mul_I]
      rw [Complex.sub_re, h2re]
      simp
    rw [Complex.neg_re, Complex.re_ofReal_mul, e2]
  have h3 : -(t * (2 - 2 * (Real.cos k * Real.cosh s))) ≤
      2 * t * (Real.cosh s - 1) + -(t * lam k) := by
    unfold lam
    have hc : 1 ≤ Real.cosh s := Real.one_le_cosh s
    have hk : Real.cos k ≤ 1 := Real.cos_le_one k
    nlinarith [mul_nonneg ht (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hk))]
  unfold ker
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, h1, h2]
  calc Real.exp (-(n * s)) * ‖m ((k : ℂ) + s * 𝕚)‖ *
        Real.exp (-(t * (2 - 2 * (Real.cos k * Real.cosh s))))
      = ‖m ((k : ℂ) + s * 𝕚)‖ *
          Real.exp (-(n * s) + -(t * (2 - 2 * (Real.cos k * Real.cosh s)))) := by
        rw [Real.exp_add]
        ring
    _ ≤ ‖m ((k : ℂ) + s * 𝕚)‖ *
          Real.exp (-(n * s) + (2 * t * (Real.cosh s - 1) + -(t * lam k))) := by
        gcongr
    _ = Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * ‖m ((k : ℂ) + s * 𝕚)‖ *
          Real.exp (-(t * lam k)) := by
        rw [← add_assoc, Real.exp_add]
        ring

/-- The kernel with the symbol `m`: the real part of the integral over a period. -/
def Q (m : ℂ → ℂ) (n : ℤ) (t : ℝ) : ℝ :=
  (2 * π)⁻¹ * (∫ k in (-π)..π, ker m n t (k : ℂ)).re

theorem abs_Q_le {m : ℂ → ℂ} (hm : Differentiable ℂ m) (hp : ∀ ζ : ℂ, m (ζ + 2 * π) = m ζ)
    (n : ℤ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) {A : ℝ} {j : ℕ}
    (hA : ∀ k : ℝ, ‖m ((k : ℂ) + s * 𝕚)‖ ≤ A * (|k| + |s|) ^ j) :
    |Q m n t| ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * A *
      ∫ k in (-π)..π, (|k| + |s|) ^ j * Real.exp (-(t * lam k))) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  unfold Q
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [ker_tilt hm hp n t s, ← intervalIntegral.integral_const_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine intervalIntegral.norm_integral_le_of_norm_le hle
    (Eventually.of_forall fun k _ => ?_) (Continuous.intervalIntegrable ?_ _ _)
  · calc ‖ker m n t ((k : ℂ) + s * 𝕚)‖
        ≤ Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * ‖m ((k : ℂ) + s * 𝕚)‖ *
            Real.exp (-(t * lam k)) := norm_ker_le n ht k s
      _ ≤ Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * (A * (|k| + |s|) ^ j) *
            Real.exp (-(t * lam k)) := by
          gcongr
          exact hA k
      _ = Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * A *
            ((|k| + |s|) ^ j * Real.exp (-(t * lam k))) := by ring
  · exact continuous_const.mul (((continuous_abs.add continuous_const).pow j).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_lam).neg))

theorem re_integral_ker {m : ℂ → ℂ} (hm : Continuous m) (n : ℤ) (t : ℝ) :
    (∫ k in (-π)..π, ker m n t (k : ℂ)).re = ∫ k in (-π)..π, (ker m n t (k : ℂ)).re := by
  have hI : IntervalIntegrable (fun k : ℝ => ker m n t (k : ℂ)) volume (-π) π :=
    ((continuous_ker hm n t).comp Complex.continuous_ofReal).intervalIntegrable _ _
  have h := Complex.reCLM.intervalIntegral_comp_comm hI
  simp only [Complex.reCLM_apply] at h
  exact h.symm

/-! ## The four symbols -/

/-- The symbol of the kernel itself. -/
def mZ (_ : ℂ) : ℂ := 1

/-- The symbol of the forward difference. -/
def mF (ζ : ℂ) : ℂ := cexp (𝕚 * ζ) - 1

/-- The symbol of the backward difference. -/
def mB (ζ : ℂ) : ℂ := 1 - cexp (-(𝕚 * ζ))

/-- The symbol of the second difference. -/
def mS (ζ : ℂ) : ℂ := mF ζ * mB ζ

theorem differentiable_mZ : Differentiable ℂ mZ := by
  change Differentiable ℂ fun _ : ℂ => (1 : ℂ)
  exact differentiable_const _

theorem differentiable_mF : Differentiable ℂ mF := by
  change Differentiable ℂ fun ζ : ℂ => cexp (𝕚 * ζ) - 1
  fun_prop

theorem differentiable_mB : Differentiable ℂ mB := by
  change Differentiable ℂ fun ζ : ℂ => 1 - cexp (-(𝕚 * ζ))
  fun_prop

theorem differentiable_mS : Differentiable ℂ mS := by
  change Differentiable ℂ fun ζ : ℂ => mF ζ * mB ζ
  exact differentiable_mF.mul differentiable_mB

theorem mZ_periodic (ζ : ℂ) : mZ (ζ + 2 * π) = mZ ζ := rfl

theorem mF_periodic (ζ : ℂ) : mF (ζ + 2 * π) = mF ζ := by
  unfold mF
  have e : 𝕚 * (ζ + 2 * π) = 𝕚 * ζ + 2 * π * 𝕚 := by ring
  rw [e, Complex.exp_periodic (𝕚 * ζ)]

theorem mB_periodic (ζ : ℂ) : mB (ζ + 2 * π) = mB ζ := by
  unfold mB
  have h := Complex.exp_periodic (-(𝕚 * (ζ + 2 * π)))
  have e : -(𝕚 * (ζ + 2 * (π : ℂ))) + 2 * π * 𝕚 = -(𝕚 * ζ) := by ring
  rw [e] at h
  rw [h]

theorem mS_periodic (ζ : ℂ) : mS (ζ + 2 * π) = mS ζ := by
  unfold mS
  rw [mF_periodic, mB_periodic]

theorem norm_mF_le (k : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    ‖mF ((k : ℂ) + s * 𝕚)‖ ≤ 3 * (|k| + |s|) := by
  unfold mF
  have e : cexp (𝕚 * ((k : ℂ) + s * 𝕚)) = ((Real.exp (-s) : ℝ) : ℂ) * cexp (𝕚 * k) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (s : ℂ) * Complex.I_sq
  have e2 : ((Real.exp (-s) : ℝ) : ℂ) * cexp (𝕚 * k) - 1 =
      ((Real.exp (-s) : ℝ) : ℂ) * (cexp (𝕚 * k) - 1) + ((Real.exp (-s) - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h1 : ‖cexp (𝕚 * (k : ℂ)) - 1‖ ≤ |k| := by
    have h0 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k)
    rwa [Real.norm_eq_abs] at h0
  have h2 : |Real.exp (-s) - 1| ≤ 2 * |s| := by
    have h0 := Real.abs_exp_sub_one_le (x := -s) (by rwa [abs_neg])
    rwa [abs_neg] at h0
  have h3 : Real.exp (-s) ≤ 3 := by
    have h4 : -s ≤ 1 := by linarith [(abs_le.mp hs).1]
    exact (Real.exp_le_exp.mpr h4).trans Real.exp_one_lt_three.le
  have h5 : Real.exp (-s) * ‖cexp (𝕚 * (k : ℂ)) - 1‖ ≤ 3 * |k| :=
    mul_le_mul h3 h1 (norm_nonneg _) (by norm_num)
  linarith [abs_nonneg s]

theorem norm_mB_le (k : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    ‖mB ((k : ℂ) + s * 𝕚)‖ ≤ 3 * (|k| + |s|) := by
  have h := norm_mF_le (-k) (s := -s) (by rwa [abs_neg])
  rw [abs_neg, abs_neg] at h
  have e : mB ((k : ℂ) + s * 𝕚) = -mF (((-k : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * 𝕚) := by
    unfold mB mF
    have e' : 𝕚 * (((-k : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * 𝕚) = -(𝕚 * ((k : ℂ) + s * 𝕚)) := by
      push_cast
      ring
    rw [e']
    ring
  rw [e, norm_neg]
  exact h

theorem ker_mF (n : ℤ) (t : ℝ) (ζ : ℂ) :
    ker mF n t ζ = ker mZ (n + 1) t ζ - ker mZ n t ζ := by
  have h : cexp (𝕚 * ((n + 1 : ℤ) : ℂ) * ζ) = cexp (𝕚 * (n : ℂ) * ζ) * cexp (𝕚 * ζ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold ker mF mZ
  rw [h]
  ring

theorem ker_mB (n : ℤ) (t : ℝ) (ζ : ℂ) :
    ker mB n t ζ = ker mZ n t ζ - ker mZ (n - 1) t ζ := by
  have h : cexp (𝕚 * ((n - 1 : ℤ) : ℂ) * ζ) =
      cexp (𝕚 * (n : ℂ) * ζ) * cexp (-(𝕚 * ζ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold ker mB mZ
  rw [h]
  ring

theorem ker_mS (n : ℤ) (t : ℝ) (ζ : ℂ) :
    ker mS n t ζ = ker mZ (n + 1) t ζ + ker mZ (n - 1) t ζ - 2 * ker mZ n t ζ := by
  have hp : cexp (𝕚 * ((n + 1 : ℤ) : ℂ) * ζ) = cexp (𝕚 * (n : ℂ) * ζ) * cexp (𝕚 * ζ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : cexp (𝕚 * ((n - 1 : ℤ) : ℂ) * ζ) =
      cexp (𝕚 * (n : ℂ) * ζ) * cexp (-(𝕚 * ζ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : cexp (𝕚 * ζ) * cexp (-(𝕚 * ζ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold ker mS mF mB mZ
  rw [hp, hm]
  linear_combination (-(cexp (𝕚 * (n : ℂ) * ζ) * cexp (-((t : ℂ) * Lam ζ)))) * h1

/-! ## The four kernels -/

/-- The four kernels: the heat kernel, its forward difference, its backward difference and its
second difference. -/
inductive Kind
  | zero
  | fwd
  | bwd
  | snd

namespace Kind

/-- The order of the difference. -/
def ord : Kind → ℕ
  | zero => 0
  | fwd => 1
  | bwd => 1
  | snd => 2

/-- The symbol of the kind. -/
def sym : Kind → ℂ → ℂ
  | zero => mZ
  | fwd => mF
  | bwd => mB
  | snd => mS

theorem ord_le_two (κ : Kind) : κ.ord ≤ 2 := by
  cases κ <;> decide

theorem differentiable_sym (κ : Kind) : Differentiable ℂ κ.sym := by
  cases κ
  · exact differentiable_mZ
  · exact differentiable_mF
  · exact differentiable_mB
  · exact differentiable_mS

theorem sym_periodic (κ : Kind) (ζ : ℂ) : κ.sym (ζ + 2 * π) = κ.sym ζ := by
  cases κ
  · exact mZ_periodic ζ
  · exact mF_periodic ζ
  · exact mB_periodic ζ
  · exact mS_periodic ζ

theorem norm_sym_le (κ : Kind) (k : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    ‖κ.sym ((k : ℂ) + s * 𝕚)‖ ≤ 3 ^ κ.ord * (|k| + |s|) ^ κ.ord := by
  cases κ
  · change ‖mZ ((k : ℂ) + s * 𝕚)‖ ≤ 3 ^ 0 * (|k| + |s|) ^ 0
    simp [mZ]
  · change ‖mF ((k : ℂ) + s * 𝕚)‖ ≤ 3 ^ 1 * (|k| + |s|) ^ 1
    rw [pow_one, pow_one]
    exact norm_mF_le k hs
  · change ‖mB ((k : ℂ) + s * 𝕚)‖ ≤ 3 ^ 1 * (|k| + |s|) ^ 1
    rw [pow_one, pow_one]
    exact norm_mB_le k hs
  · change ‖mS ((k : ℂ) + s * 𝕚)‖ ≤ 3 ^ 2 * (|k| + |s|) ^ 2
    unfold mS
    rw [norm_mul]
    have h1 := norm_mF_le k hs
    have h2 := norm_mB_le k hs
    calc ‖mF ((k : ℂ) + s * 𝕚)‖ * ‖mB ((k : ℂ) + s * 𝕚)‖
        ≤ (3 * (|k| + |s|)) * (3 * (|k| + |s|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 3 ^ 2 * (|k| + |s|) ^ 2 := by ring

end Kind

/-- The kernel of a kind on the integer line. -/
def lk : Kind → ℝ → ℤ → ℝ
  | .zero, t, n => q t n
  | .fwd, t, n => q t (n + 1) - q t n
  | .bwd, t, n => q t n - q t (n - 1)
  | .snd, t, n => q t (n + 1) + q t (n - 1) - 2 * q t n

theorem ker_mZ_re (n : ℤ) (t k : ℝ) :
    (ker mZ n t (k : ℂ)).re = Real.cos (n * k) * Real.exp (-(t * lam k)) := by
  have h1 : cexp (-((t : ℂ) * Lam (k : ℂ))) = ((Real.exp (-(t * lam k)) : ℝ) : ℂ) := by
    rw [Lam_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have h2 : 𝕚 * (n : ℂ) * (k : ℂ) = (((n : ℝ) * k : ℝ) : ℂ) * 𝕚 := by
    push_cast
    ring
  unfold ker mZ
  rw [h1, mul_one, Complex.re_mul_ofReal, h2, Complex.exp_ofReal_mul_I_re]

theorem continuous_mZ : Continuous mZ := by
  change Continuous fun _ : ℂ => (1 : ℂ)
  exact continuous_const

theorem q_eq_Q (t : ℝ) (n : ℤ) : q t n = Q mZ n t := by
  unfold q Q
  rw [re_integral_ker continuous_mZ n t]
  congr 1
  refine intervalIntegral.integral_congr fun k _ => ?_
  exact (ker_mZ_re n t k).symm

theorem lk_eq_Q (κ : Kind) (t : ℝ) (n : ℤ) : lk κ t n = Q κ.sym n t := by
  have hc : ∀ m : ℤ, IntervalIntegrable (fun k : ℝ => ker mZ m t (k : ℂ)) volume (-π) π :=
    fun m =>
      ((continuous_ker continuous_mZ m t).comp Complex.continuous_ofReal).intervalIntegrable _ _
  cases κ
  · exact q_eq_Q t n
  · change q t (n + 1) - q t n = Q mF n t
    rw [q_eq_Q, q_eq_Q]
    unfold Q
    rw [← mul_sub, ← Complex.sub_re, ← intervalIntegral.integral_sub (hc (n + 1)) (hc n)]
    congr 2
    refine intervalIntegral.integral_congr fun k _ => ?_
    exact (ker_mF n t k).symm
  · change q t n - q t (n - 1) = Q mB n t
    rw [q_eq_Q, q_eq_Q]
    unfold Q
    rw [← mul_sub, ← Complex.sub_re, ← intervalIntegral.integral_sub (hc n) (hc (n - 1))]
    congr 2
    refine intervalIntegral.integral_congr fun k _ => ?_
    exact (ker_mB n t k).symm
  · change q t (n + 1) + q t (n - 1) - 2 * q t n = Q mS n t
    have hD : ∫ k in (-π)..π, ker mS n t (k : ℂ) =
        (∫ k in (-π)..π, ker mZ (n + 1) t (k : ℂ)) +
          (∫ k in (-π)..π, ker mZ (n - 1) t (k : ℂ)) -
          2 * ∫ k in (-π)..π, ker mZ n t (k : ℂ) := by
      rw [← intervalIntegral.integral_add (hc (n + 1)) (hc (n - 1)),
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hc (n + 1)).add (hc (n - 1))) ((hc n).const_mul 2)]
      refine intervalIntegral.integral_congr fun k _ => ?_
      exact ker_mS n t k
    have h2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := by
      intro z
      simp
    rw [q_eq_Q, q_eq_Q, q_eq_Q]
    unfold Q
    rw [hD, Complex.sub_re, Complex.add_re, h2]
    ring

/-- Every kernel satisfies the heat equation of the integer line. -/
theorem hasDerivAt_lk (κ : Kind) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s => lk κ s n) (lk κ t (n + 1) + lk κ t (n - 1) - 2 * lk κ t n) t := by
  have e1 : n + 1 - 1 = n := by ring
  have e2 : n - 1 + 1 = n := by ring
  cases κ
  · exact hasDerivAt_q n t
  · change HasDerivAt (fun s => q s (n + 1) - q s n)
      ((q t (n + 1 + 1) - q t (n + 1)) + (q t (n - 1 + 1) - q t (n - 1)) -
        2 * (q t (n + 1) - q t n)) t
    have h := (hasDerivAt_q (n + 1) t).sub (hasDerivAt_q n t)
    rw [e1] at h
    rw [e2]
    exact h.congr_deriv (by ring)
  · change HasDerivAt (fun s => q s n - q s (n - 1))
      ((q t (n + 1) - q t (n + 1 - 1)) + (q t (n - 1) - q t (n - 1 - 1)) -
        2 * (q t n - q t (n - 1))) t
    have h := (hasDerivAt_q n t).sub (hasDerivAt_q (n - 1) t)
    rw [e2] at h
    rw [e1]
    exact h.congr_deriv (by ring)
  · change HasDerivAt (fun s => q s (n + 1) + q s (n - 1) - 2 * q s n)
      ((q t (n + 1 + 1) + q t (n + 1 - 1) - 2 * q t (n + 1)) +
        (q t (n - 1 + 1) + q t (n - 1 - 1) - 2 * q t (n - 1)) -
        2 * (q t (n + 1) + q t (n - 1) - 2 * q t n)) t
    have h := ((hasDerivAt_q (n + 1) t).add (hasDerivAt_q (n - 1) t)).sub
      ((hasDerivAt_q n t).const_mul 2)
    exact h.congr_deriv (by ring)

theorem abs_lk_le_integral (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| ≤ 1) :
    |lk κ t n| ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * 3 ^ κ.ord *
      ∫ k in (-π)..π, (|k| + |s|) ^ κ.ord * Real.exp (-(t * lam k))) := by
  rw [lk_eq_Q]
  exact abs_Q_le κ.differentiable_sym κ.sym_periodic n ht s fun k => κ.norm_sym_le k hs

/-! ## The weighted integrals over a period -/

theorem continuous_weight (j : ℕ) (t s : ℝ) :
    Continuous fun k : ℝ => (|k| + |s|) ^ j * Real.exp (-(t * lam k)) :=
  ((continuous_abs.add continuous_const).pow j).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_lam).neg)

theorem integral_weight_le_crude (j : ℕ) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| ≤ 1) :
    ∫ k in (-π)..π, (|k| + |s|) ^ j * Real.exp (-(t * lam k)) ≤ 2 * π * (π + 1) ^ j := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have h := intervalIntegral.integral_mono_on hle
    ((continuous_weight j t s).intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (π + 1) ^ j) volume (-π) π)
    (fun k hk => by
      have hk' : |k| ≤ π := abs_le.mpr hk
      have h1 : (|k| + |s|) ^ j ≤ (π + 1) ^ j :=
        pow_le_pow_left₀ (by positivity) (by linarith) j
      have h2 : Real.exp (-(t * lam k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [lam_nonneg k])
      calc (|k| + |s|) ^ j * Real.exp (-(t * lam k)) ≤ (π + 1) ^ j * 1 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (π + 1) ^ j := mul_one _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  calc ∫ k in (-π)..π, (|k| + |s|) ^ j * Real.exp (-(t * lam k))
      ≤ (π - -π) * (π + 1) ^ j := h
    _ = 2 * π * (π + 1) ^ j := by ring

theorem integral_gauss_le {c : ℝ} (hc : 0 < c) :
    ∫ k in (-π)..π, Real.exp (-(c * k ^ 2)) ≤ Real.sqrt (π / c) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hi : Integrable (fun k : ℝ => Real.exp (-c * k ^ 2)) := integrable_exp_neg_mul_sq hc
  have e : (fun k : ℝ => Real.exp (-(c * k ^ 2))) = fun k : ℝ => Real.exp (-c * k ^ 2) := by
    funext k
    rw [neg_mul]
  rw [e, intervalIntegral.integral_of_le hle, ← integral_gaussian c]
  exact setIntegral_le_integral hi (Eventually.of_forall fun k => (Real.exp_pos _).le)

theorem weight_pointwise {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ) {j : ℕ} (hj : j ≤ 2) (k : ℝ) :
    (|k| + σ) ^ j * Real.exp (-(k ^ 2 / ρ ^ 2)) ≤
      (ρ + σ) ^ j * Real.exp (-(k ^ 2 / (2 * ρ ^ 2))) := by
  by_cases h : |k| ≤ ρ
  · have h1 : (|k| + σ) ^ j ≤ (ρ + σ) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) j
    have h2 : Real.exp (-(k ^ 2 / ρ ^ 2)) ≤ Real.exp (-(k ^ 2 / (2 * ρ ^ 2))) := by
      apply Real.exp_le_exp.mpr
      have h3 : k ^ 2 / (2 * ρ ^ 2) ≤ k ^ 2 / ρ ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg k) (by positivity) (by nlinarith [sq_nonneg ρ])
      linarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  · have hk : ρ ≤ |k| := (not_le.mp h).le
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |k| / ρ := ⟨_, rfl⟩
    have hu1 : 1 ≤ u := by
      rw [hu, le_div_iff₀ hρ]
      linarith
    have hku : |k| = u * ρ := by
      rw [hu]
      fsr
    have e1 : |k| + σ ≤ u * (ρ + σ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hσ]
    have e2 : (|k| + σ) ^ j ≤ u ^ 2 * (ρ + σ) ^ j := by
      calc (|k| + σ) ^ j ≤ (u * (ρ + σ)) ^ j := pow_le_pow_left₀ (by positivity) e1 j
        _ = u ^ j * (ρ + σ) ^ j := mul_pow _ _ _
        _ ≤ u ^ 2 * (ρ + σ) ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 hj) (by positivity)
    have e3 : k ^ 2 / ρ ^ 2 = u ^ 2 := by
      rw [hu, div_pow, sq_abs]
    have e4 : k ^ 2 / (2 * ρ ^ 2) = u ^ 2 / 2 := by
      rw [← e3]
      fsr
    rw [e3, e4]
    have e5 : u ^ 2 * Real.exp (-(u ^ 2)) ≤ Real.exp (-(u ^ 2 / 2)) := by
      have h6 := Real.add_one_le_exp (u ^ 2 / 4)
      have h7 : Real.exp (u ^ 2 / 2) = Real.exp (u ^ 2 / 4) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h8 : u ^ 2 ≤ Real.exp (u ^ 2 / 2) := by
        rw [h7]
        nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ u ^ 2 / 4 + 1) h6,
          sq_nonneg (u ^ 2 / 4 - 1)]
      have h9 : Real.exp (-(u ^ 2)) = Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h10 : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h9]
      calc u ^ 2 * (Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)))
          ≤ Real.exp (u ^ 2 / 2) * (Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = Real.exp (-(u ^ 2 / 2)) := by
            rw [← mul_assoc, h10, one_mul]
    calc (|k| + σ) ^ j * Real.exp (-(u ^ 2))
        ≤ u ^ 2 * (ρ + σ) ^ j * Real.exp (-(u ^ 2)) :=
          mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
      _ = (ρ + σ) ^ j * (u ^ 2 * Real.exp (-(u ^ 2))) := by ring
      _ ≤ (ρ + σ) ^ j * Real.exp (-(u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left e5 (by positivity)

theorem integral_weight_le {t : ℝ} (ht : 0 < t) (s : ℝ) {j : ℕ} (hj : j ≤ 2) :
    ∫ k in (-π)..π, (|k| + |s|) ^ j * Real.exp (-(t * lam k)) ≤
      Real.sqrt (2 * π) * (π / (2 * Real.sqrt t)) * (π / (2 * Real.sqrt t) + |s|) ^ j := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = π / (2 * Real.sqrt t) := ⟨_, rfl⟩
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hρpos : 0 < ρ := by
    rw [hρ]
    positivity
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hpt : ∀ k ∈ Icc (-π) π, (|k| + |s|) ^ j * Real.exp (-(t * lam k)) ≤
      (ρ + |s|) ^ j * Real.exp (-(1 / (2 * ρ ^ 2) * k ^ 2)) := by
    intro k hk
    have hkπ : |k| ≤ π := abs_le.mpr hk
    have h1 : 4 / π ^ 2 * k ^ 2 ≤ lam k := lam_ge hkπ
    have h2 : k ^ 2 / ρ ^ 2 ≤ t * lam k := by
      have e : k ^ 2 / ρ ^ 2 = t * (4 / π ^ 2 * k ^ 2) := by
        rw [hρ, div_pow, mul_pow, Real.sq_sqrt ht.le]
        fsr
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 ht.le
    calc (|k| + |s|) ^ j * Real.exp (-(t * lam k))
        ≤ (|k| + |s|) ^ j * Real.exp (-(k ^ 2 / ρ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ (ρ + |s|) ^ j * Real.exp (-(k ^ 2 / (2 * ρ ^ 2))) :=
          weight_pointwise hρpos (abs_nonneg s) hj k
      _ = (ρ + |s|) ^ j * Real.exp (-(1 / (2 * ρ ^ 2) * k ^ 2)) := by
          congr 2
          ring
  have hc2 : Continuous fun k : ℝ => (ρ + |s|) ^ j * Real.exp (-(1 / (2 * ρ ^ 2) * k ^ 2)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg)
  have hpos : (0 : ℝ) < 1 / (2 * ρ ^ 2) := by positivity
  have e3 : π / (1 / (2 * ρ ^ 2)) = (2 * π) * ρ ^ 2 := by fsr
  rw [← hρ]
  calc ∫ k in (-π)..π, (|k| + |s|) ^ j * Real.exp (-(t * lam k))
      ≤ ∫ k in (-π)..π, (ρ + |s|) ^ j * Real.exp (-(1 / (2 * ρ ^ 2) * k ^ 2)) :=
        intervalIntegral.integral_mono_on hle ((continuous_weight j t s).intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) hpt
    _ = (ρ + |s|) ^ j * ∫ k in (-π)..π, Real.exp (-(1 / (2 * ρ ^ 2) * k ^ 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (ρ + |s|) ^ j * Real.sqrt (π / (1 / (2 * ρ ^ 2))) :=
        mul_le_mul_of_nonneg_left (integral_gauss_le hpos) (by positivity)
    _ = Real.sqrt (2 * π) * ρ * (ρ + |s|) ^ j := by
        rw [e3, Real.sqrt_mul (by positivity), Real.sqrt_sq hρpos.le]
        ring

/-! ## The bounds of the four kernels -/

/-- The constant of the bounds with no decay in the time. -/
def cE : ℝ := 9 * (π + 1) ^ 2

/-- The constant of the Gaussian bounds. -/
def cK : ℝ := 288 * π ^ 3

theorem cE_pos : 0 < cE := by
  unfold cE
  positivity

theorem cK_pos : 0 < cK := by
  unfold cK
  positivity

theorem abs_lk_le_crude (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| ≤ 1) :
    |lk κ t n| ≤ cE * Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) := by
  have h := abs_lk_le_integral κ n ht hs
  have hI := integral_weight_le_crude κ.ord ht hs
  have hj := κ.ord_le_two
  have hπ : (1 : ℝ) ≤ π + 1 := by linarith [Real.pi_pos]
  have h3 : (3 : ℝ) ^ κ.ord ≤ 9 := by
    calc (3 : ℝ) ^ κ.ord ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hj
      _ = 9 := by norm_num
  have h4 : (π + 1) ^ κ.ord ≤ (π + 1) ^ 2 := pow_le_pow_right₀ hπ hj
  have h2π : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  have hE : 0 < Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) := Real.exp_pos _
  unfold cE
  calc |lk κ t n|
      ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * 3 ^ κ.ord *
          ∫ k in (-π)..π, (|k| + |s|) ^ κ.ord * Real.exp (-(t * lam k))) := h
    _ ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * 3 ^ κ.ord *
          (2 * π * (π + 1) ^ κ.ord)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by positivity))
          (by positivity)
    _ = (2 * π)⁻¹ * (2 * π) * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) *
          (3 ^ κ.ord * (π + 1) ^ κ.ord)) := by ring
    _ = Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * (3 ^ κ.ord * (π + 1) ^ κ.ord) := by
        rw [h2π, one_mul]
    _ ≤ Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * (9 * (π + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (by positivity) (by norm_num)) hE.le
    _ = 9 * (π + 1) ^ 2 * Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) := by ring

/-- For `t ≥ 0` every kernel is at most `cE`. -/
theorem abs_lk_le_const (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) : |lk κ t n| ≤ cE := by
  have h := abs_lk_le_crude κ n ht (s := 0) (by simp)
  have e : -((n : ℝ) * 0) + 2 * t * (Real.cosh 0 - 1) = 0 := by
    rw [Real.cosh_zero]
    ring
  rw [e, Real.exp_zero, mul_one] at h
  exact h

theorem cosh_one_sub_one_le : Real.cosh 1 - 1 ≤ 1 := by
  have h1 := Real.cosh_le_exp_half_sq 1
  have e : (1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
  rw [e] at h1
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h3 : Real.exp (1 / 2) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h2]
    have h4 := Real.exp_one_lt_three
    norm_num
    linarith
  linarith

/-- For `t ≥ 0` and `4 t ≤ |n|` every kernel is at most `cE exp (-|n| / 2)`. -/
theorem abs_lk_le_exp (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) (hn : 4 * t ≤ |(n : ℝ)|) :
    |lk κ t n| ≤ cE * Real.exp (-(|(n : ℝ)| / 2)) := by
  have hc := cosh_one_sub_one_le
  rcases le_total 0 (n : ℝ) with h0 | h0
  · have h := abs_lk_le_crude κ n ht (s := 1) (by simp)
    rw [abs_of_nonneg h0] at hn ⊢
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) cE_pos.le)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hc)]
  · have h := abs_lk_le_crude κ n ht (s := -1) (by simp)
    rw [abs_of_nonpos h0] at hn ⊢
    rw [Real.cosh_neg] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) cE_pos.le)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hc)]

theorem abs_lk_le_tilt (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : |s| ≤ 1) :
    |lk κ t n| ≤ 9 * π ^ 3 * Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) *
      ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ + |s|) ^ κ.ord) := by
  have h := abs_lk_le_integral κ n ht.le hs
  have hj := κ.ord_le_two
  have hI := integral_weight_le ht s hj
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt t := ⟨_, rfl⟩
  rw [← hr] at hI ⊢
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr ht
  have hri : 0 < r⁻¹ := inv_pos.mpr hrpos
  have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hρ1 : π / (2 * r) ≤ π * r⁻¹ := by
    have e : π / (2 * r) = π * (2⁻¹ * r⁻¹) := by
      rw [div_eq_mul_inv, mul_inv]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have hρ2 : π / (2 * r) + |s| ≤ π * (r⁻¹ + |s|) := by
    have h0 : |s| ≤ π * |s| := by nlinarith [abs_nonneg s]
    linarith
  have hpow : (π / (2 * r) + |s|) ^ κ.ord ≤ π ^ 2 * (r⁻¹ + |s|) ^ κ.ord := by
    calc (π / (2 * r) + |s|) ^ κ.ord ≤ (π * (r⁻¹ + |s|)) ^ κ.ord :=
          pow_le_pow_left₀ (by positivity) hρ2 _
      _ = π ^ κ.ord * (r⁻¹ + |s|) ^ κ.ord := mul_pow _ _ _
      _ ≤ π ^ 2 * (r⁻¹ + |s|) ^ κ.ord :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hπ1 hj) (by positivity)
  have hsq : Real.sqrt (2 * π) ≤ 2 * π := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.pi_gt_three]⟩
  have h3 : (3 : ℝ) ^ κ.ord ≤ 9 := by
    calc (3 : ℝ) ^ κ.ord ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hj
      _ = 9 := by norm_num
  have hE : 0 < Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) := Real.exp_pos _
  have h2π : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  have hJ : Real.sqrt (2 * π) * (π / (2 * r)) * (π / (2 * r) + |s|) ^ κ.ord ≤
      2 * π * (π * r⁻¹) * (π ^ 2 * (r⁻¹ + |s|) ^ κ.ord) :=
    mul_le_mul (mul_le_mul hsq hρ1 (by positivity) (by positivity)) hpow (by positivity)
      (by positivity)
  calc |lk κ t n|
      ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * 3 ^ κ.ord *
          ∫ k in (-π)..π, (|k| + |s|) ^ κ.ord * Real.exp (-(t * lam k))) := h
    _ ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * 3 ^ κ.ord *
          (2 * π * (π * r⁻¹) * (π ^ 2 * (r⁻¹ + |s|) ^ κ.ord))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hI.trans hJ) (by positivity)) (by positivity)
    _ ≤ (2 * π)⁻¹ * (Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) * 9 *
          (2 * π * (π * r⁻¹) * (π ^ 2 * (r⁻¹ + |s|) ^ κ.ord))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hE.le) (by positivity))
          (by positivity)
    _ = (2 * π)⁻¹ * (2 * π) * (9 * π ^ 3 * Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) *
          (r⁻¹ * (r⁻¹ + |s|) ^ κ.ord)) := by ring
    _ = 9 * π ^ 3 * Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) *
          (r⁻¹ * (r⁻¹ + |s|) ^ κ.ord) := by
        rw [h2π, one_mul]

/-- THE GAUSSIAN BOUND at every point: for `t > 0`, `|lk κ t n| ≤ cK (√t)⁻¹ ^ (ord κ + 1)`. -/
theorem abs_lk_le_pow (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 < t) :
    |lk κ t n| ≤ cK * (Real.sqrt t)⁻¹ ^ (κ.ord + 1) := by
  have h := abs_lk_le_tilt κ n ht (s := 0) (by simp)
  have e : -((n : ℝ) * 0) + 2 * t * (Real.cosh 0 - 1) = 0 := by
    rw [Real.cosh_zero]
    ring
  rw [e, Real.exp_zero, mul_one, abs_zero, add_zero, ← pow_succ'] at h
  have hsq : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hp : 0 ≤ (Real.sqrt t)⁻¹ ^ (κ.ord + 1) := (pow_pos hsq _).le
  unfold cK
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 279 * π ^ 3) hp]

/-- THE GAUSSIAN BOUND with its tail: for `t > 0` and `|n| ≤ 4 t`. -/
theorem abs_lk_le_gauss (κ : Kind) (n : ℤ) {t : ℝ} (ht : 0 < t) (hn : |(n : ℝ)| ≤ 4 * t) :
    |lk κ t n| ≤
      cK * (Real.sqrt t)⁻¹ ^ (κ.ord + 1) * Real.exp (-((n : ℝ) ^ 2 / (16 * t))) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (n : ℝ) / (4 * t) := ⟨_, rfl⟩
  have h4t : (0 : ℝ) < 4 * t := by positivity
  have hs1 : |s| ≤ 1 := by
    rw [hs, abs_div, abs_of_pos h4t]
    exact (div_le_one h4t).mpr hn
  have h := abs_lk_le_tilt κ n ht hs1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt t := ⟨_, rfl⟩
  rw [← hr] at h ⊢
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = t := by
    rw [hr]
    exact Real.sq_sqrt ht.le
  have hri : 0 < r⁻¹ := inv_pos.mpr hrpos
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |(n : ℝ)| / r := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hu2 : (n : ℝ) ^ 2 / t = u ^ 2 := by
    rw [hu, div_pow, sq_abs, hr2]
  have hc : Real.cosh s - 1 ≤ s ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq s
    have hs2 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).mpr hs1
    have h20 : (0 : ℝ) ≤ s ^ 2 / 2 := by positivity
    have h2 : |s ^ 2 / 2| ≤ 1 := by
      rw [abs_of_nonneg h20]
      linarith
    have h3 := Real.abs_exp_sub_one_le h2
    rw [abs_of_nonneg h20] at h3
    have h4 : Real.exp (s ^ 2 / 2) - 1 ≤ 2 * (s ^ 2 / 2) := (le_abs_self _).trans h3
    linarith
  have hexp : -(n * s) + 2 * t * (Real.cosh s - 1) ≤ -(u ^ 2 / 8) := by
    have e1 : (n : ℝ) * s = (n : ℝ) ^ 2 / t / 4 := by
      rw [hs]
      fsr
    have e2 : 2 * t * s ^ 2 = (n : ℝ) ^ 2 / t / 8 := by
      rw [hs]
      fsr
    have e3 : 2 * t * (Real.cosh s - 1) ≤ 2 * t * s ^ 2 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    rw [hu2] at e1 e2
    linarith
  have hsu : |s| = u / 4 * r⁻¹ := by
    rw [hs, hu, abs_div, abs_of_pos h4t, ← hr2]
    fsr
  have h6 : r⁻¹ + |s| ≤ r⁻¹ * (1 + u) := by
    rw [hsu]
    nlinarith [mul_nonneg hu0 hri.le]
  have h5 : (r⁻¹ + |s|) ^ κ.ord ≤ r⁻¹ ^ κ.ord * (1 + u) ^ 2 := by
    calc (r⁻¹ + |s|) ^ κ.ord ≤ (r⁻¹ * (1 + u)) ^ κ.ord :=
          pow_le_pow_left₀ (by positivity) h6 _
      _ = r⁻¹ ^ κ.ord * (1 + u) ^ κ.ord := mul_pow _ _ _
      _ ≤ r⁻¹ ^ κ.ord * (1 + u) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) κ.ord_le_two)
            (by positivity)
  have h7 : (1 + u) ^ 2 * Real.exp (-(u ^ 2 / 8)) ≤ 32 * Real.exp (-(u ^ 2 / 16)) := by
    have h8 := Real.add_one_le_exp (u ^ 2 / 16)
    have h9 : Real.exp (-(u ^ 2 / 8)) =
        Real.exp (-(u ^ 2 / 16)) * Real.exp (-(u ^ 2 / 16)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h10 : Real.exp (u ^ 2 / 16) * Real.exp (-(u ^ 2 / 16)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h11 : (1 + u) ^ 2 ≤ 32 * Real.exp (u ^ 2 / 16) := by
      nlinarith [sq_nonneg (1 - u)]
    rw [h9]
    calc (1 + u) ^ 2 * (Real.exp (-(u ^ 2 / 16)) * Real.exp (-(u ^ 2 / 16)))
        ≤ 32 * Real.exp (u ^ 2 / 16) *
            (Real.exp (-(u ^ 2 / 16)) * Real.exp (-(u ^ 2 / 16))) :=
          mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = 32 * (Real.exp (u ^ 2 / 16) * Real.exp (-(u ^ 2 / 16))) *
            Real.exp (-(u ^ 2 / 16)) := by ring
      _ = 32 * Real.exp (-(u ^ 2 / 16)) := by
          rw [h10, mul_one]
  have e16 : (n : ℝ) ^ 2 / (16 * t) = u ^ 2 / 16 := by
    rw [← hu2]
    fsr
  rw [e16]
  unfold cK
  calc |lk κ t n|
      ≤ 9 * π ^ 3 * Real.exp (-(n * s) + 2 * t * (Real.cosh s - 1)) *
          (r⁻¹ * (r⁻¹ + |s|) ^ κ.ord) := h
    _ ≤ 9 * π ^ 3 * Real.exp (-(u ^ 2 / 8)) * (r⁻¹ * (r⁻¹ ^ κ.ord * (1 + u) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
          (mul_le_mul_of_nonneg_left h5 hri.le) (by positivity) (by positivity)
    _ = 9 * π ^ 3 * r⁻¹ ^ (κ.ord + 1) * ((1 + u) ^ 2 * Real.exp (-(u ^ 2 / 8))) := by
        rw [pow_succ']
        ring
    _ ≤ 9 * π ^ 3 * r⁻¹ ^ (κ.ord + 1) * (32 * Real.exp (-(u ^ 2 / 16))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = 288 * π ^ 3 * r⁻¹ ^ (κ.ord + 1) * Real.exp (-(u ^ 2 / 16)) := by ring

/-! ## The Gaussian and its integral -/

/-- The heat kernel of the real line in the normalisation of the lattice kernel. -/
def gam (t y : ℝ) : ℝ := (2 * π)⁻¹ * (Real.sqrt (π / t) * Real.exp (-(y ^ 2 / (4 * t))))

theorem gam_nonneg (t y : ℝ) : 0 ≤ gam t y := by
  unfold gam
  positivity

theorem gam_eq_integral {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gam t y = (2 * π)⁻¹ * ∫ k : ℝ, Real.cos (y * k) * Real.exp (-(t * k ^ 2)) := by
  have hb : 0 < ((t : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact ht
  have h := fourierIntegral_gaussian hb (y : ℂ)
  have hpt : ∀ x : ℝ, cexp (𝕚 * (y : ℂ) * (x : ℂ)) * cexp (-(t : ℂ) * (x : ℂ) ^ 2) =
      cexp (𝕚 * (y : ℂ) * (x : ℂ)) * ((Real.exp (-(t * x ^ 2)) : ℝ) : ℂ) := by
    intro x
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    cast_done
  have hre : ∀ x : ℝ,
      (cexp (𝕚 * (y : ℂ) * (x : ℂ)) * ((Real.exp (-(t * x ^ 2)) : ℝ) : ℂ)).re =
        Real.cos (y * x) * Real.exp (-(t * x ^ 2)) := by
    intro x
    have e : 𝕚 * (y : ℂ) * (x : ℂ) = ((y * x : ℝ) : ℂ) * 𝕚 := by
      push_cast
      ring
    rw [Complex.re_mul_ofReal, e, Complex.exp_ofReal_mul_I_re]
  have hint : Integrable
      (fun x : ℝ => cexp (𝕚 * (y : ℂ) * (x : ℂ)) * cexp (-(t : ℂ) * (x : ℂ) ^ 2)) := by
    have hb' : (-(t : ℂ)).re < 0 := by
      rw [Complex.neg_re, Complex.ofReal_re]
      linarith
    have h1 := integrable_cexp_quadratic' hb' (𝕚 * (y : ℂ)) 0
    refine h1.congr (Eventually.of_forall fun x => ?_)
    change cexp (-(t : ℂ) * (x : ℂ) ^ 2 + 𝕚 * (y : ℂ) * (x : ℂ) + 0) =
      cexp (𝕚 * (y : ℂ) * (x : ℂ)) * cexp (-(t : ℂ) * (x : ℂ) ^ 2)
    rw [← Complex.exp_add]
    congr 1
    ring
  have hL : (∫ x : ℝ, cexp (𝕚 * (y : ℂ) * (x : ℂ)) * cexp (-(t : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.cos (y * x) * Real.exp (-(t * x ^ 2)) := by
    have h0 := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (cexp (𝕚 * (y : ℂ) * (x : ℂ)) * cexp (-(t : ℂ) * (x : ℂ) ^ 2)).re =
      Real.cos (y * x) * Real.exp (-(t * x ^ 2))
    rw [hpt x, hre x]
  have e1 : ((π : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (π / t) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    cast_done
  have e2 : cexp (-(y : ℂ) ^ 2 / (4 * (t : ℂ))) =
      ((Real.exp (-(y ^ 2 / (4 * t))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    cast_done
  have hR : (((π : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) * cexp (-(y : ℂ) ^ 2 / (4 * (t : ℂ)))).re =
      Real.sqrt (π / t) * Real.exp (-(y ^ 2 / (4 * t))) := by
    rw [e1, e2, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold gam
  rw [← hR, ← h, hL]

/-- The Gaussian kernel of a kind: the same difference of the Gaussian at the integers. -/
def gk : Kind → ℝ → ℤ → ℝ
  | .zero, t, n => gam t n
  | .fwd, t, n => gam t ((n + 1 : ℤ) : ℝ) - gam t n
  | .bwd, t, n => gam t n - gam t ((n - 1 : ℤ) : ℝ)
  | .snd, t, n => gam t ((n + 1 : ℤ) : ℝ) + gam t ((n - 1 : ℤ) : ℝ) - 2 * gam t n

/-! ## The Gaussian limit of the kernel and of its second difference -/

theorem abs_integral_sub_integral_le {f g B₁ B₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Integrable g) (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hB₁0 : ∀ k, 0 ≤ B₁ k) (hB₂0 : ∀ k, 0 ≤ B₂ k)
    (h1 : ∀ k ∈ Ioc a b, |f k - g k| ≤ B₁ k) (h2 : ∀ k ∉ Ioc a b, |g k| ≤ B₂ k) :
    |(∫ k in a..b, f k) - ∫ k, g k| ≤ (∫ k, B₁ k) + ∫ k, B₂ k := by
  have hS : MeasurableSet (Ioc a b) := measurableSet_Ioc
  have hfS : IntegrableOn f (Ioc a b) := hf.integrableOn_Ioc
  have e1 : ∫ k in a..b, f k = ∫ k in Ioc a b, f k := intervalIntegral.integral_of_le hab
  have e2 : ∫ k, g k = (∫ k in Ioc a b, g k) + ∫ k in (Ioc a b)ᶜ, g k :=
    (integral_add_compl hS hg).symm
  have e3 : (∫ k in Ioc a b, f k) - ∫ k in Ioc a b, g k = ∫ k in Ioc a b, (f k - g k) :=
    (integral_sub hfS hg.integrableOn).symm
  have b1 : |∫ k in Ioc a b, (f k - g k)| ≤ ∫ k, B₁ k := by
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc a b)) hB₁.integrableOn
      ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun k hk => by
        rw [Real.norm_eq_abs]
        exact h1 k hk))
    rw [Real.norm_eq_abs] at h
    exact h.trans (setIntegral_le_integral hB₁ (Eventually.of_forall hB₁0))
  have b2 : |∫ k in (Ioc a b)ᶜ, g k| ≤ ∫ k, B₂ k := by
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc a b)ᶜ) hB₂.integrableOn
      ((ae_restrict_iff' hS.compl).mpr (Eventually.of_forall fun k hk => by
        rw [Real.norm_eq_abs]
        exact h2 k hk))
    rw [Real.norm_eq_abs] at h
    exact h.trans (setIntegral_le_integral hB₂ (Eventually.of_forall hB₂0))
  have e4 : (∫ k in Ioc a b, f k) - ((∫ k in Ioc a b, g k) + ∫ k in (Ioc a b)ᶜ, g k) =
      (∫ k in Ioc a b, (f k - g k)) - ∫ k in (Ioc a b)ᶜ, g k := by
    rw [← e3]
    ring
  rw [e1, e2, e4]
  exact (abs_sub _ _).trans (add_le_add b1 b2)

theorem exp_sub_exp_le {t : ℝ} (ht : 0 ≤ t) {k : ℝ} (hk : |k| ≤ π) :
    Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2)) ≤
      t * k ^ 4 * Real.exp (-(4 * t / π ^ 2 * k ^ 2)) := by
  have hd0 : 0 ≤ t * (k ^ 2 - lam k) := mul_nonneg ht (sub_nonneg.mpr (lam_le_sq k))
  have hd1 : t * (k ^ 2 - lam k) ≤ t * k ^ 4 := mul_le_mul_of_nonneg_left (sq_sub_lam_le k) ht
  have e : Real.exp (-(t * k ^ 2)) =
      Real.exp (-(t * lam k)) * Real.exp (-(t * (k ^ 2 - lam k))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : 1 - Real.exp (-(t * (k ^ 2 - lam k))) ≤ t * (k ^ 2 - lam k) := by
    have h0 := Real.add_one_le_exp (-(t * (k ^ 2 - lam k)))
    linarith
  have h1' : 0 ≤ 1 - Real.exp (-(t * (k ^ 2 - lam k))) := by
    have h0 : Real.exp (-(t * (k ^ 2 - lam k))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hE : Real.exp (-(t * lam k)) ≤ Real.exp (-(4 * t / π ^ 2 * k ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have h0 := mul_le_mul_of_nonneg_left (lam_ge hk) ht
    have e2 : t * (4 / π ^ 2 * k ^ 2) = 4 * t / π ^ 2 * k ^ 2 := by ring
    linarith
  rw [e]
  calc Real.exp (-(t * lam k)) - Real.exp (-(t * lam k)) * Real.exp (-(t * (k ^ 2 - lam k)))
      = Real.exp (-(t * lam k)) * (1 - Real.exp (-(t * (k ^ 2 - lam k)))) := by ring
    _ ≤ Real.exp (-(4 * t / π ^ 2 * k ^ 2)) * (t * k ^ 4) :=
        mul_le_mul hE (h1.trans hd1) h1' (Real.exp_pos _).le
    _ = t * k ^ 4 * Real.exp (-(4 * t / π ^ 2 * k ^ 2)) := by ring

theorem pow_four_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℝ) :
    k ^ 4 * Real.exp (-(c * k ^ 2)) ≤ 8 / c ^ 2 * Real.exp (-(c / 2 * k ^ 2)) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = c / 2 * k ^ 2 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hv0
  have h2 : v ^ 2 ≤ 2 * Real.exp v := by nlinarith
  have e1 : k ^ 4 = 4 / c ^ 2 * v ^ 2 := by
    rw [hv]
    fsr
  have e2 : Real.exp (-(c * k ^ 2)) = Real.exp (-v) * Real.exp (-v) := by
    rw [← Real.exp_add]
    congr 1
    rw [hv]
    ring
  have e3 : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← hv, e1, e2]
  calc 4 / c ^ 2 * v ^ 2 * (Real.exp (-v) * Real.exp (-v))
      ≤ 4 / c ^ 2 * (2 * Real.exp v) * (Real.exp (-v) * Real.exp (-v)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
          (by positivity)
    _ = 8 / c ^ 2 * (Real.exp v * Real.exp (-v)) * Real.exp (-v) := by ring
    _ = 8 / c ^ 2 * Real.exp (-v) := by
        rw [e3, mul_one]

theorem pow_six_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℝ) :
    k ^ 6 * Real.exp (-(c * k ^ 2)) ≤ 64 / c ^ 3 * Real.exp (-(c / 2 * k ^ 2)) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = c / 2 * k ^ 2 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    positivity
  have hv2 : (0 : ℝ) ≤ v / 2 := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hv2
  have h7 : Real.exp v = Real.exp (v / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : v ^ 3 ≤ 8 * Real.exp v := by
    rw [h7]
    nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 + v / 2 + (v / 2) ^ 2 / 2) h1,
      sq_nonneg v, sq_nonneg (v ^ 2), hv0]
  have e1 : k ^ 6 = 8 / c ^ 3 * v ^ 3 := by
    rw [hv]
    fsr
  have e2 : Real.exp (-(c * k ^ 2)) = Real.exp (-v) * Real.exp (-v) := by
    rw [← Real.exp_add]
    congr 1
    rw [hv]
    ring
  have e3 : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← hv, e1, e2]
  calc 8 / c ^ 3 * v ^ 3 * (Real.exp (-v) * Real.exp (-v))
      ≤ 8 / c ^ 3 * (8 * Real.exp v) * (Real.exp (-v) * Real.exp (-v)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
          (by positivity)
    _ = 64 / c ^ 3 * (Real.exp v * Real.exp (-v)) * Real.exp (-v) := by ring
    _ = 64 / c ^ 3 * Real.exp (-v) := by
        rw [e3, mul_one]

theorem abs_weighted_sub_le {t : ℝ} (ht : 0 < t) (n : ℤ) {w : ℝ → ℝ} (hw : Continuous w)
    (hw4 : ∀ k, |w k| ≤ 4) {A b : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (hmaj : ∀ k : ℝ, |k| ≤ π →
      |w k| * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2))) ≤
        A * Real.exp (-b * k ^ 2)) :
    |(∫ k in (-π)..π, Real.cos (n * k) * w k * Real.exp (-(t * lam k))) -
        ∫ k : ℝ, Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2))| ≤
      A * Real.sqrt (π / b) + 4 * Real.exp (-(t / 2 * π ^ 2)) * Real.sqrt (π / (t / 2)) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have ht2 : (0 : ℝ) < t / 2 := by positivity
  have hfc : Continuous fun k : ℝ => Real.cos (n * k) * w k * Real.exp (-(t * lam k)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hw).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_lam).neg)
  have hgc : Continuous fun k : ℝ => Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hw).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg)
  have hgb : ∀ k : ℝ, |Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2))| ≤
      4 * Real.exp (-t * k ^ 2) := by
    intro k
    have e : -(t * k ^ 2) = -t * k ^ 2 := by ring
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), e]
    have h1 : |Real.cos (n * k)| * |w k| ≤ 1 * 4 :=
      mul_le_mul (Real.abs_cos_le_one _) (hw4 k) (abs_nonneg _) zero_le_one
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hgi : Integrable fun k : ℝ => Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2)) :=
    ((integrable_exp_neg_mul_sq ht).const_mul 4).mono' hgc.aestronglyMeasurable
      (Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs]
        exact hgb k)
  have hB1 : Integrable fun k : ℝ => A * Real.exp (-b * k ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul A
  have hB2 : Integrable fun k : ℝ =>
      4 * Real.exp (-(t / 2 * π ^ 2)) * Real.exp (-(t / 2) * k ^ 2) :=
    (integrable_exp_neg_mul_sq ht2).const_mul _
  have h1 : ∀ k ∈ Ioc (-π) π, |Real.cos (n * k) * w k * Real.exp (-(t * lam k)) -
      Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2))| ≤ A * Real.exp (-b * k ^ 2) := by
    intro k hk
    have hkπ : |k| ≤ π := abs_le.mpr ⟨hk.1.le, hk.2⟩
    have hEE : Real.exp (-(t * k ^ 2)) ≤ Real.exp (-(t * lam k)) := by
      apply Real.exp_le_exp.mpr
      have h0 := mul_le_mul_of_nonneg_left (lam_le_sq k) ht.le
      linarith
    have e : Real.cos (n * k) * w k * Real.exp (-(t * lam k)) -
        Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2)) =
        Real.cos (n * k) * (w k * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2)))) := by
      ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hEE)]
    calc |Real.cos (n * k)| * (|w k| * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2))))
        ≤ 1 * (|w k| * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2)))) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
            (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hEE))
      _ = |w k| * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2))) := one_mul _
      _ ≤ A * Real.exp (-b * k ^ 2) := hmaj k hkπ
  have h2 : ∀ k ∉ Ioc (-π) π, |Real.cos (n * k) * w k * Real.exp (-(t * k ^ 2))| ≤
      4 * Real.exp (-(t / 2 * π ^ 2)) * Real.exp (-(t / 2) * k ^ 2) := by
    intro k hk
    have hk2 : π ^ 2 ≤ k ^ 2 := by
      rcases le_or_gt k (-π) with h | h
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -k - π)
          (by linarith [Real.pi_pos] : (0 : ℝ) ≤ -k + π)]
      · have h' : π < k := by
          by_contra hcon
          exact hk ⟨h, not_lt.mp hcon⟩
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - π)
          (by linarith [Real.pi_pos] : (0 : ℝ) ≤ k + π)]
    refine (hgb k).trans ?_
    have e : Real.exp (-(t / 2 * π ^ 2)) * Real.exp (-(t / 2) * k ^ 2) =
        Real.exp (-(t / 2 * π ^ 2) + -(t / 2) * k ^ 2) := (Real.exp_add _ _).symm
    rw [mul_assoc, e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith [mul_nonneg ht2.le (sub_nonneg.mpr hk2)]
  have h := abs_integral_sub_integral_le hle hfc hgi hB1 hB2
    (fun k => mul_nonneg hA (Real.exp_pos _).le)
    (fun k => mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le)
    h1 h2
  have i1 : ∫ k : ℝ, A * Real.exp (-b * k ^ 2) = A * Real.sqrt (π / b) := by
    rw [integral_const_mul, integral_gaussian]
  have i2 : ∫ k : ℝ, 4 * Real.exp (-(t / 2 * π ^ 2)) * Real.exp (-(t / 2) * k ^ 2) =
      4 * Real.exp (-(t / 2 * π ^ 2)) * Real.sqrt (π / (t / 2)) := by
    rw [integral_const_mul, integral_gaussian]
  rw [i1, i2] at h
  exact h

/-- The constant of the Gaussian limit of the kernel. -/
def cQ : ℝ :=
  (2 * π)⁻¹ * (π ^ 4 * Real.sqrt (π ^ 3 / 2) / 2 + 8 * Real.sqrt (2 * π) / π ^ 2)

/-- The constant of the Gaussian limit of the second difference. -/
def cS : ℝ :=
  (2 * π)⁻¹ * (π ^ 6 * Real.sqrt (π ^ 3 / 2) + 32 * Real.sqrt (2 * π) / π ^ 4)

theorem cQ_nonneg : 0 ≤ cQ := by
  unfold cQ
  positivity

theorem cS_nonneg : 0 ≤ cS := by
  unfold cS
  positivity

/-- THE GAUSSIAN LIMIT of the kernel: `|q t n - gam t n| ≤ cQ / (t √t)`. -/
theorem abs_q_sub_gam_le {t : ℝ} (ht : 0 < t) (n : ℤ) :
    |q t n - gam t n| ≤ cQ / (t * Real.sqrt t) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt t := ⟨_, rfl⟩
  rw [← hr]
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = t := by
    rw [hr]
    exact Real.sq_sqrt ht.le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * t / π ^ 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hmaj : ∀ k : ℝ, |k| ≤ π →
      |(1 : ℝ)| * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2))) ≤
        t * (8 / c ^ 2) * Real.exp (-(c / 2) * k ^ 2) := by
    intro k hk
    have h1 := exp_sub_exp_le ht.le hk
    have h2 := pow_four_mul_exp_le hcpos k
    have e : -(c / 2) * k ^ 2 = -(c / 2 * k ^ 2) := by ring
    rw [← hc] at h1
    rw [abs_one, one_mul, e]
    calc Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2))
        ≤ t * k ^ 4 * Real.exp (-(c * k ^ 2)) := h1
      _ = t * (k ^ 4 * Real.exp (-(c * k ^ 2))) := by ring
      _ ≤ t * (8 / c ^ 2 * Real.exp (-(c / 2 * k ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 ht.le
      _ = t * (8 / c ^ 2) * Real.exp (-(c / 2 * k ^ 2)) := by ring
  have h := abs_weighted_sub_le ht n (w := fun _ => (1 : ℝ)) continuous_const
    (fun _ => by norm_num) (by positivity : (0 : ℝ) < c / 2)
    (by positivity : (0 : ℝ) ≤ t * (8 / c ^ 2)) hmaj
  simp only [mul_one] at h
  have hq : q t n - gam t n = (2 * π)⁻¹ *
      ((∫ k in (-π)..π, Real.cos (n * k) * Real.exp (-(t * lam k))) -
        ∫ k : ℝ, Real.cos (n * k) * Real.exp (-(t * k ^ 2))) := by
    unfold q
    rw [gam_eq_integral ht, mul_sub]
  have hs1 : Real.sqrt (π / (c / 2)) = Real.sqrt (π ^ 3 / 2) / r := by
    have e : π / (c / 2) = π ^ 3 / 2 / r ^ 2 := by
      rw [hc, ← hr2]
      fsr
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hrpos.le]
  have hA : t * (8 / c ^ 2) = π ^ 4 / (2 * r ^ 2) := by
    rw [hc, ← hr2]
    fsr
  have hs2 : Real.sqrt (π / (t / 2)) = Real.sqrt (2 * π) / r := by
    have e : π / (t / 2) = 2 * π / r ^ 2 := by
      rw [← hr2]
      fsr
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hrpos.le]
  have hexp : Real.exp (-(t / 2 * π ^ 2)) ≤ 2 / (π ^ 2 * r ^ 2) := by
    have hx : 0 < t / 2 * π ^ 2 := by positivity
    have h1 := Real.add_one_le_exp (t / 2 * π ^ 2)
    have h2 : (Real.exp (t / 2 * π ^ 2))⁻¹ ≤ (t / 2 * π ^ 2)⁻¹ := inv_anti₀ hx (by linarith)
    have e : (t / 2 * π ^ 2)⁻¹ = 2 / (π ^ 2 * r ^ 2) := by
      rw [← hr2]
      fsr
    rw [Real.exp_neg]
    rw [e] at h2
    exact h2
  have hT : t * (8 / c ^ 2) * Real.sqrt (π / (c / 2)) +
      4 * Real.exp (-(t / 2 * π ^ 2)) * Real.sqrt (π / (t / 2)) ≤
      (π ^ 4 * Real.sqrt (π ^ 3 / 2) / 2 + 8 * Real.sqrt (2 * π) / π ^ 2) / r ^ 3 := by
    rw [hs1, hA, hs2]
    have hq0 : 0 ≤ Real.sqrt (2 * π) / r := by positivity
    have h3 : 4 * Real.exp (-(t / 2 * π ^ 2)) * (Real.sqrt (2 * π) / r) ≤
        4 * (2 / (π ^ 2 * r ^ 2)) * (Real.sqrt (2 * π) / r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hq0
    have e : π ^ 4 / (2 * r ^ 2) * (Real.sqrt (π ^ 3 / 2) / r) +
        4 * (2 / (π ^ 2 * r ^ 2)) * (Real.sqrt (2 * π) / r) =
        (π ^ 4 * Real.sqrt (π ^ 3 / 2) / 2 + 8 * Real.sqrt (2 * π) / π ^ 2) / r ^ 3 := by
      fsr
    linarith
  rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ * |(∫ k in (-π)..π, Real.cos (n * k) * Real.exp (-(t * lam k))) -
        ∫ k : ℝ, Real.cos (n * k) * Real.exp (-(t * k ^ 2))|
      ≤ (2 * π)⁻¹ *
          ((π ^ 4 * Real.sqrt (π ^ 3 / 2) / 2 + 8 * Real.sqrt (2 * π) / π ^ 2) / r ^ 3) :=
        mul_le_mul_of_nonneg_left (h.trans hT) (by positivity)
    _ = cQ / (t * r) := by
        unfold cQ
        rw [← hr2]
        fsr

/-- THE GAUSSIAN LIMIT of the second difference. -/
theorem abs_snd_sub_le {t : ℝ} (ht : 0 < t) (n : ℤ) :
    |lk .snd t n - gk .snd t n| ≤ cS / (t ^ 2 * Real.sqrt t) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt t := ⟨_, rfl⟩
  rw [← hr]
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr ht
  have hr2 : r ^ 2 = t := by
    rw [hr]
    exact Real.sq_sqrt ht.le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * t / π ^ 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hmaj : ∀ k : ℝ, |k| ≤ π →
      |-(lam k)| * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2))) ≤
        t * (64 / c ^ 3) * Real.exp (-(c / 2) * k ^ 2) := by
    intro k hk
    have h1 := exp_sub_exp_le ht.le hk
    have h2 := pow_six_mul_exp_le hcpos k
    have e : -(c / 2) * k ^ 2 = -(c / 2 * k ^ 2) := by ring
    rw [← hc] at h1
    rw [abs_neg, abs_of_nonneg (lam_nonneg k), e]
    have hEE : 0 ≤ Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2)) := by
      have h0 := mul_le_mul_of_nonneg_left (lam_le_sq k) ht.le
      have h00 := Real.exp_le_exp.mpr (by linarith : -(t * k ^ 2) ≤ -(t * lam k))
      linarith
    calc lam k * (Real.exp (-(t * lam k)) - Real.exp (-(t * k ^ 2)))
        ≤ k ^ 2 * (t * k ^ 4 * Real.exp (-(c * k ^ 2))) :=
          mul_le_mul (lam_le_sq k) h1 hEE (sq_nonneg k)
      _ = t * (k ^ 6 * Real.exp (-(c * k ^ 2))) := by ring
      _ ≤ t * (64 / c ^ 3 * Real.exp (-(c / 2 * k ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 ht.le
      _ = t * (64 / c ^ 3) * Real.exp (-(c / 2 * k ^ 2)) := by ring
  have hw4 : ∀ k : ℝ, |-(lam k)| ≤ 4 := fun k => by
    rw [abs_neg, abs_of_nonneg (lam_nonneg k)]
    exact lam_le_four k
  have h := abs_weighted_sub_le ht n (w := fun k => -(lam k)) continuous_lam.neg hw4
    (by positivity : (0 : ℝ) < c / 2) (by positivity : (0 : ℝ) ≤ t * (64 / c ^ 3)) hmaj
  have hL : lk .snd t n = (2 * π)⁻¹ *
      ∫ k in (-π)..π, Real.cos (n * k) * (-(lam k)) * Real.exp (-(t * lam k)) := by
    change q t (n + 1) + q t (n - 1) - 2 * q t n = _
    rw [← integral_lam_cos n t]
    congr 1
    refine intervalIntegral.integral_congr fun k _ => ?_
    ring
  have hgi : ∀ m : ℤ,
      Integrable fun k : ℝ => Real.cos (m * k) * Real.exp (-(t * k ^ 2)) := by
    intro m
    have hc' : Continuous fun k : ℝ => Real.cos (m * k) * Real.exp (-(t * k ^ 2)) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg)
    refine (integrable_exp_neg_mul_sq ht).mono' hc'.aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    have e : -(t * k ^ 2) = -t * k ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), e]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hR : gk .snd t n = (2 * π)⁻¹ *
      ∫ k : ℝ, Real.cos (n * k) * (-(lam k)) * Real.exp (-(t * k ^ 2)) := by
    change gam t ((n + 1 : ℤ) : ℝ) + gam t ((n - 1 : ℤ) : ℝ) - 2 * gam t n = _
    have hsum : Integrable fun k : ℝ =>
        Real.cos (((n + 1 : ℤ) : ℝ) * k) * Real.exp (-(t * k ^ 2)) +
          Real.cos (((n - 1 : ℤ) : ℝ) * k) * Real.exp (-(t * k ^ 2)) :=
      (hgi (n + 1)).add (hgi (n - 1))
    have hB : ∫ k : ℝ, Real.cos (n * k) * (-(lam k)) * Real.exp (-(t * k ^ 2)) =
        (∫ k : ℝ, Real.cos (((n + 1 : ℤ) : ℝ) * k) * Real.exp (-(t * k ^ 2))) +
          (∫ k : ℝ, Real.cos (((n - 1 : ℤ) : ℝ) * k) * Real.exp (-(t * k ^ 2))) -
          2 * ∫ k : ℝ, Real.cos (n * k) * Real.exp (-(t * k ^ 2)) := by
      rw [← integral_add (hgi (n + 1)) (hgi (n - 1)), ← integral_const_mul,
        ← integral_sub hsum ((hgi n).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      have h0 := cos_shift n k
      change Real.cos (n * k) * (-(lam k)) * Real.exp (-(t * k ^ 2)) =
        Real.cos (((n + 1 : ℤ) : ℝ) * k) * Real.exp (-(t * k ^ 2)) +
          Real.cos (((n - 1 : ℤ) : ℝ) * k) * Real.exp (-(t * k ^ 2)) -
          2 * (Real.cos (n * k) * Real.exp (-(t * k ^ 2)))
      linear_combination (-Real.exp (-(t * k ^ 2))) * h0
    rw [gam_eq_integral ht, gam_eq_integral ht, gam_eq_integral ht, hB]
    ring
  have hs1 : Real.sqrt (π / (c / 2)) = Real.sqrt (π ^ 3 / 2) / r := by
    have e : π / (c / 2) = π ^ 3 / 2 / r ^ 2 := by
      rw [hc, ← hr2]
      fsr
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hrpos.le]
  have hA : t * (64 / c ^ 3) = π ^ 6 / r ^ 4 := by
    rw [hc, ← hr2]
    fsr
  have hs2 : Real.sqrt (π / (t / 2)) = Real.sqrt (2 * π) / r := by
    have e : π / (t / 2) = 2 * π / r ^ 2 := by
      rw [← hr2]
      fsr
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hrpos.le]
  have hexp : Real.exp (-(t / 2 * π ^ 2)) ≤ 8 / (π ^ 4 * r ^ 4) := by
    have hx : 0 < t / 2 * π ^ 2 := by positivity
    have h1 := Real.quadratic_le_exp_of_nonneg hx.le
    have h2 : (Real.exp (t / 2 * π ^ 2))⁻¹ ≤ ((t / 2 * π ^ 2) ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have e : ((t / 2 * π ^ 2) ^ 2 / 2)⁻¹ = 8 / (π ^ 4 * r ^ 4) := by
      rw [← hr2]
      fsr
    rw [Real.exp_neg]
    rw [e] at h2
    exact h2
  have hT : t * (64 / c ^ 3) * Real.sqrt (π / (c / 2)) +
      4 * Real.exp (-(t / 2 * π ^ 2)) * Real.sqrt (π / (t / 2)) ≤
      (π ^ 6 * Real.sqrt (π ^ 3 / 2) + 32 * Real.sqrt (2 * π) / π ^ 4) / r ^ 5 := by
    rw [hs1, hA, hs2]
    have hq0 : 0 ≤ Real.sqrt (2 * π) / r := by positivity
    have h3 : 4 * Real.exp (-(t / 2 * π ^ 2)) * (Real.sqrt (2 * π) / r) ≤
        4 * (8 / (π ^ 4 * r ^ 4)) * (Real.sqrt (2 * π) / r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hq0
    have e : π ^ 6 / r ^ 4 * (Real.sqrt (π ^ 3 / 2) / r) +
        4 * (8 / (π ^ 4 * r ^ 4)) * (Real.sqrt (2 * π) / r) =
        (π ^ 6 * Real.sqrt (π ^ 3 / 2) + 32 * Real.sqrt (2 * π) / π ^ 4) / r ^ 5 := by
      fsr
    linarith
  rw [hL, hR, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ *
        |(∫ k in (-π)..π, Real.cos (n * k) * (-(lam k)) * Real.exp (-(t * lam k))) -
          ∫ k : ℝ, Real.cos (n * k) * (-(lam k)) * Real.exp (-(t * k ^ 2))|
      ≤ (2 * π)⁻¹ *
          ((π ^ 6 * Real.sqrt (π ^ 3 / 2) + 32 * Real.sqrt (2 * π) / π ^ 4) / r ^ 5) :=
        mul_le_mul_of_nonneg_left (h.trans hT) (by positivity)
    _ = cS / (t ^ 2 * r) := by
        unfold cS
        rw [← hr2]
        fsr

/-- The constant of the Gaussian limit of the four kernels. -/
def cG : ℝ := 2 * cQ + cS

theorem cG_nonneg : 0 ≤ cG := by
  unfold cG
  linarith [cQ_nonneg, cS_nonneg]

/-- THE GAUSSIAN LIMIT of the four kernels: for `t ≥ 1` the kernel of a kind differs from the
same difference of the Gaussian by at most `cG (√t)⁻¹ ^ (ord κ + 2)`. -/
theorem abs_lk_sub_gk_le (κ : Kind) (n : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    |lk κ t n - gk κ t n| ≤ cG * (Real.sqrt t)⁻¹ ^ (κ.ord + 2) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt t := ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr ht0
  have hr2 : r ^ 2 = t := by
    rw [hr]
    exact Real.sq_sqrt ht0.le
  have hr1 : 1 ≤ r := by nlinarith
  have hri0 : 0 ≤ r⁻¹ := (inv_pos.mpr hrpos).le
  have hri1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hQ := cQ_nonneg
  have hS := cS_nonneg
  have e3 : ∀ C : ℝ, C / (t * r) = C * r⁻¹ ^ 3 := by
    intro C
    rw [← hr2]
    fsr
  have e5 : ∀ C : ℝ, C / (t ^ 2 * r) = C * r⁻¹ ^ 5 := by
    intro C
    rw [← hr2]
    fsr
  have hq : ∀ m : ℤ, |q t m - gam t m| ≤ cQ * r⁻¹ ^ 3 := by
    intro m
    have h := abs_q_sub_gam_le ht0 m
    rw [← hr, e3] at h
    exact h
  have p32 : r⁻¹ ^ 3 ≤ r⁻¹ ^ 2 := pow_le_pow_of_le_one hri0 hri1 (by norm_num)
  have p54 : r⁻¹ ^ 5 ≤ r⁻¹ ^ 4 := pow_le_pow_of_le_one hri0 hri1 (by norm_num)
  have p2 : (0 : ℝ) ≤ r⁻¹ ^ 2 := pow_nonneg hri0 _
  have p3 : (0 : ℝ) ≤ r⁻¹ ^ 3 := pow_nonneg hri0 _
  have p4 : (0 : ℝ) ≤ r⁻¹ ^ 4 := pow_nonneg hri0 _
  rw [← hr]
  unfold cG
  cases κ
  · change |q t n - gam t n| ≤ (2 * cQ + cS) * r⁻¹ ^ 2
    have h := hq n
    nlinarith [mul_le_mul_of_nonneg_left p32 hQ, mul_nonneg hQ p2, mul_nonneg hS p2]
  · change |(q t (n + 1) - q t n) - (gam t ((n + 1 : ℤ) : ℝ) - gam t n)| ≤
      (2 * cQ + cS) * r⁻¹ ^ 3
    have e : (q t (n + 1) - q t n) - (gam t ((n + 1 : ℤ) : ℝ) - gam t n) =
        (q t (n + 1) - gam t ((n + 1 : ℤ) : ℝ)) - (q t n - gam t n) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith [hq (n + 1), hq n, mul_nonneg hS p3]
  · change |(q t n - q t (n - 1)) - (gam t n - gam t ((n - 1 : ℤ) : ℝ))| ≤
      (2 * cQ + cS) * r⁻¹ ^ 3
    have e : (q t n - q t (n - 1)) - (gam t n - gam t ((n - 1 : ℤ) : ℝ)) =
        (q t n - gam t n) - (q t (n - 1) - gam t ((n - 1 : ℤ) : ℝ)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith [hq (n - 1), hq n, mul_nonneg hS p3]
  · change |lk .snd t n - gk .snd t n| ≤ (2 * cQ + cS) * r⁻¹ ^ 4
    have h := abs_snd_sub_le ht0 n
    rw [← hr, e5] at h
    nlinarith [mul_le_mul_of_nonneg_left p54 hS, mul_nonneg hQ p4, mul_nonneg hS p4]

/-- For `t ≥ 1` the Gaussian kernel of a kind has the size of the lattice kernel. -/
theorem abs_gk_le (κ : Kind) (n : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    |gk κ t n| ≤ (cK + cG) * (Real.sqrt t)⁻¹ ^ (κ.ord + 1) := by
  have ht0 : 0 < t := by linarith
  have h1 := abs_lk_le_pow κ n ht0
  have h2 := abs_lk_sub_gk_le κ n ht
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hr1 : 1 ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht0.le]
  have hri0 : 0 ≤ (Real.sqrt t)⁻¹ := (inv_pos.mpr hsq).le
  have hri1 : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hp : (Real.sqrt t)⁻¹ ^ (κ.ord + 2) ≤ (Real.sqrt t)⁻¹ ^ (κ.ord + 1) :=
    pow_le_pow_of_le_one hri0 hri1 (by omega)
  have h3 : |gk κ t n| ≤ |lk κ t n| + |lk κ t n - gk κ t n| := by
    have e : gk κ t n = lk κ t n - (lk κ t n - gk κ t n) := by ring
    calc |gk κ t n| = |lk κ t n - (lk κ t n - gk κ t n)| := by rw [← e]
      _ ≤ |lk κ t n| + |lk κ t n - gk κ t n| := abs_sub _ _
  nlinarith [mul_le_mul_of_nonneg_left hp cG_nonneg]

end

end Aperanton.HeatKernelOfTheIntegerLineItsDifferencesAndTheirGaussianBounds
