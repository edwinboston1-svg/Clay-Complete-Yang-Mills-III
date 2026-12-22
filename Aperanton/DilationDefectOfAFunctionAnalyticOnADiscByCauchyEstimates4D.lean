/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
/-!
# The dilation defect of a function analytic on a disc, by Cauchy estimates

Namespace `Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D`.

## What it binds

A function `f` of a complex variable that is differentiable on the closed disc of the radius
`R` about zero and at most `M` on its circle, its Taylor coefficients at zero, and a dilation
`1 ≤ μ ≤ μ₀` with `4 μ₀ ≤ R`.

## What it proves

1. `taylorCoeff`, `taylorCoeff_zero`, `taylorCoeff_one`, `norm_taylorCoeff_le`,
   `hasSum_taylorCoeff`: the Taylor coefficient of the order `n` at zero is at most `M / R ^ n`
   (Cauchy's estimate), the coefficients of the orders `0` and `1` are `f 0` and `deriv f 0`,
   and `f z` is the sum of the series inside the disc.
2. `pow_succ_sub_one_le`: `x ^ (k + 1) - 1 ≤ (x - 1) (k + 1) x ^ k` for `x ≥ 1`.
3. `norm_sub_le_of_analytic`: THE FIRST ORDER. `‖f μ - f 1‖ ≤ (μ - 1) (2 M / R)`.
4. `norm_dilationDefect_le`, `abs_re_dilationDefect_le`: THE DILATION DEFECT. The combination
   `f μ - μ ^ 2 f 1 + (μ ^ 2 - 1) f 0 + μ (μ - 1) f' 0` is the sum over `n ≥ 3` of
   `c n (μ ^ n - μ ^ 2)`, and it is at most `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`; the same for the
   real parts.

## Its place

Along a ray `t ↦ t x` of a chart, a term `w` of a chart potential (a plaquette term, a path of
the kernel) is the real part of a function `f` that is entire in `t`, with `f 1` the value at
`x` and `f μ` the value at the dilated point. The centred dilation defect of `κ w` at the dial
`κ` and the dilation `μ` is `κ (f μ - f 0) - μ ^ 2 κ (f 1 - f 0)`: by statement 4 it is its
linear part `- μ (μ - 1) κ f' 0` plus a term of at most `(μ - 1) κ (2 M μ₀ ^ 2 / R ^ 3)`. On the
disc of the radius of the inverse of the sum of the norms of the chart vectors of the term,
`M` is of the order one, so that term is of the third order in the chart coordinates and of
the first in `μ - 1`; the linear parts of the terms sum to zero at a background that is a
minimiser. Statement 3 is the bound of the first order in `μ - 1` that the supremum of a
defect asks. It works towards the hypotheses `hchart` and `hsup` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (the law in the dial for three families) and,
through them, the premises `hlin` and `hε` of `multiRung_dialShare_product_invSq_bounds`
(root 1010) and the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Functions of a complex variable with values in the complex numbers, differentiable on a closed
disc about zero; `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`.
-/

set_option autoImplicit false

namespace Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D

open MeasureTheory Metric Filter Topology
open scoped Nat
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D

noncomputable section

variable {f : ℂ → ℂ} {R M : ℝ}

/-! ## Section 1. The Taylor coefficients at zero -/

/-- The Taylor coefficient of the order `n` of `f` at zero. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := (n ! : ℂ)⁻¹ * iteratedDeriv n f 0

/-- The coefficient of the order `0` is the value at zero. -/
theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  unfold taylorCoeff
  rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]

/-- The coefficient of the order `1` is the derivative at zero. -/
theorem taylorCoeff_one (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  unfold taylorCoeff
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]

/-- **Cauchy's estimate for the Taylor coefficients at zero.** -/
theorem norm_taylorCoeff_le (hR : 0 < R) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) : ‖taylorCoeff f n‖ ≤ M / R ^ n := by
  have hcl : DiffContOnCl ℂ f (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hR.ne']
    exact hd
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hcl hM
  have hk : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold taylorCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((n ! : ℝ))⁻¹ * ‖iteratedDeriv n f 0‖
      ≤ ((n ! : ℝ))⁻¹ * (n ! * M / R ^ n) :=
        mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hk.le)
    _ = M / R ^ n := by
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

/-- **The Taylor series at zero inside the disc.** -/
theorem hasSum_taylorCoeff (hd : DifferentiableOn ℂ f (closedBall 0 R)) {z : ℂ}
    (hz : ‖z‖ < R) : HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) := by
  have hzm : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hz
  have hs := Complex.hasSum_taylorSeries_on_ball (f := f) (c := 0) (r := R)
    (hd.mono ball_subset_closedBall) hzm
  have ht : ∀ k : ℕ, (k ! : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k f 0 =
      taylorCoeff f k * z ^ k := by
    intro k
    simp only [taylorCoeff, sub_zero, smul_eq_mul]
    ring
  simp only [ht] at hs
  exact hs

/-! ## Section 2. A power less one -/

/-- `x ^ (k + 1) - 1 ≤ (x - 1) (k + 1) x ^ k` for `x ≥ 1`. -/
theorem pow_succ_sub_one_le {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    x ^ (k + 1) - 1 ≤ (x - 1) * ((k : ℝ) + 1) * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ x ^ (k + 1) := one_le_pow₀ hx
    have h0 : 0 ≤ x - 1 := sub_nonneg.mpr hx
    have hx0 : 0 ≤ x := by linarith
    have e : x ^ (k + 1 + 1) - 1 = x * (x ^ (k + 1) - 1) + (x - 1) := by ring
    have h2 : x * (x ^ (k + 1) - 1) ≤ x * ((x - 1) * ((k : ℝ) + 1) * x ^ k) :=
      mul_le_mul_of_nonneg_left ih hx0
    have h3 : (x - 1) * 1 ≤ (x - 1) * x ^ (k + 1) := mul_le_mul_of_nonneg_left h1 h0
    have e2 : (x - 1) * (((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1) =
        x * ((x - 1) * ((k : ℝ) + 1) * x ^ k) + (x - 1) * x ^ (k + 1) := by
      push_cast
      ring
    rw [e, e2]
    linarith

/-- `k + 1 ≤ 2 ^ k`, in the real numbers. -/
theorem succ_le_two_pow_real (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  have h : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
  exact_mod_cast h

/-! ## Section 3. The first order -/

/-- **The first order.** For `f` differentiable on the closed disc of the radius `R` and at
    most `M` on its circle, `1 ≤ μ ≤ μ₀` and `4 μ₀ ≤ R`: `‖f μ - f 1‖ ≤ (μ - 1) (2 M / R)`. -/
theorem norm_sub_le_of_analytic {μ μ₀ : ℝ} (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) :
    ‖f μ - f 1‖ ≤ (μ - 1) * (2 * M / R) := by
  have hμ₀0 : 0 < μ₀ := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hR0 : 0 < R := by linarith
  have hRmem : (R : ℂ) ∈ sphere (0 : ℂ) R := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) hRmem)
  have h1R : ‖(1 : ℂ)‖ < R := by
    rw [norm_one]
    linarith
  have hμR : ‖(μ : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    linarith
  have hs : HasSum (fun n : ℕ ↦ taylorCoeff f n * ((μ : ℂ) ^ n - 1)) (f μ - f 1) := by
    have h2 := (hasSum_taylorCoeff hd hμR).sub (hasSum_taylorCoeff hd h1R)
    have e : ∀ n : ℕ, taylorCoeff f n * (μ : ℂ) ^ n - taylorCoeff f n * (1 : ℂ) ^ n =
        taylorCoeff f n * ((μ : ℂ) ^ n - 1) := fun n ↦ by
      rw [one_pow]
      ring
    simpa only [e] using h2
  have htail : HasSum (fun k : ℕ ↦ taylorCoeff f (k + 1) * ((μ : ℂ) ^ (k + 1) - 1))
      (f μ - f 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs
    have hval : f μ - f 1 - ∑ i ∈ Finset.range 1, taylorCoeff f i * ((μ : ℂ) ^ i - 1) =
        f μ - f 1 := by
      rw [Finset.sum_range_one, pow_zero, sub_self, mul_zero, sub_zero]
    rw [← hval]
    exact h
  have hterm : ∀ k : ℕ, ‖taylorCoeff f (k + 1) * ((μ : ℂ) ^ (k + 1) - 1)‖ ≤
      (μ - 1) * (M / R) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hc := norm_taylorCoeff_le hR0 hd hM (k + 1)
    have h1p : (1 : ℝ) ≤ μ ^ (k + 1) := one_le_pow₀ hμ
    have hpow : ‖(μ : ℂ) ^ (k + 1) - 1‖ = μ ^ (k + 1) - 1 := by
      have e : (μ : ℂ) ^ (k + 1) - 1 = ((μ ^ (k + 1) - 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1p)]
    have h0 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
    have hgeo : μ ^ (k + 1) - 1 ≤ (μ - 1) * (2 * μ₀) ^ k := by
      have h1 := pow_succ_sub_one_le hμ k
      have hk2 := succ_le_two_pow_real k
      have hμk : μ ^ k ≤ μ₀ ^ k := pow_le_pow_left₀ hμ0 hμ₀ k
      have a2 : (μ - 1) * ((k : ℝ) + 1) ≤ (μ - 1) * 2 ^ k :=
        mul_le_mul_of_nonneg_left hk2 h0
      have a3 : (μ - 1) * ((k : ℝ) + 1) * μ ^ k ≤ (μ - 1) * 2 ^ k * μ₀ ^ k :=
        mul_le_mul a2 hμk (pow_nonneg hμ0 k) (mul_nonneg h0 (pow_nonneg (by norm_num) k))
      have e : (μ - 1) * 2 ^ k * μ₀ ^ k = (μ - 1) * (2 * μ₀) ^ k := by
        rw [mul_pow]
        ring
      linarith
    have hR3 : (2 * μ₀ / R) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hR0.le) ?_ k
      rw [div_le_iff₀ hR0]
      linarith
    have hMR : 0 ≤ M / R := div_nonneg hM0 hR0.le
    calc ‖taylorCoeff f (k + 1) * ((μ : ℂ) ^ (k + 1) - 1)‖
        = ‖taylorCoeff f (k + 1)‖ * (μ ^ (k + 1) - 1) := by rw [norm_mul, hpow]
      _ ≤ M / R ^ (k + 1) * ((μ - 1) * (2 * μ₀) ^ k) :=
          mul_le_mul hc hgeo (sub_nonneg.mpr h1p) (div_nonneg hM0 (pow_pos hR0 _).le)
      _ = (μ - 1) * (M / R) * (2 * μ₀ / R) ^ k := by
          rw [pow_succ, div_pow]
          ring
      _ ≤ (μ - 1) * (M / R) * (1 / 2) ^ k :=
          mul_le_mul_of_nonneg_left hR3 (mul_nonneg h0 hMR)
  have hgeoSum : HasSum (fun k : ℕ ↦ (μ - 1) * (M / R) * (1 / 2 : ℝ) ^ k)
      ((μ - 1) * (M / R) * 2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((μ - 1) * (M / R))
    have e : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [e] at h
    exact h
  have hle := htail.norm_le_of_bounded hgeoSum hterm
  have e : (μ - 1) * (M / R) * 2 = (μ - 1) * (2 * M / R) := by ring
  rw [e] at hle
  exact hle

/-! ## Section 4. The dilation defect -/

/-- **THE DILATION DEFECT OF A FUNCTION ANALYTIC ON A DISC.** For `f` differentiable on the
    closed disc of the radius `R` and at most `M` on its circle, `1 ≤ μ ≤ μ₀` and `4 μ₀ ≤ R`:
    `‖f μ - μ ^ 2 f 1 + (μ ^ 2 - 1) f 0 + μ (μ - 1) f' 0‖ ≤ (μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`. -/
theorem norm_dilationDefect_le {μ μ₀ : ℝ} (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) :
    ‖f μ - (μ : ℂ) ^ 2 * f 1 + ((μ : ℂ) ^ 2 - 1) * f 0 +
        (μ : ℂ) * ((μ : ℂ) - 1) * deriv f 0‖ ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
  have hμ₀0 : 0 < μ₀ := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hR0 : 0 < R := by linarith
  have hRmem : (R : ℂ) ∈ sphere (0 : ℂ) R := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) hRmem)
  have h1R : ‖(1 : ℂ)‖ < R := by
    rw [norm_one]
    linarith
  have hμR : ‖(μ : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    linarith
  have hs : HasSum (fun n : ℕ ↦ taylorCoeff f n * ((μ : ℂ) ^ n - (μ : ℂ) ^ 2))
      (f μ - (μ : ℂ) ^ 2 * f 1) := by
    have h2 := (hasSum_taylorCoeff hd hμR).sub
      ((hasSum_taylorCoeff hd h1R).mul_left ((μ : ℂ) ^ 2))
    have e : ∀ n : ℕ, taylorCoeff f n * (μ : ℂ) ^ n -
        (μ : ℂ) ^ 2 * (taylorCoeff f n * (1 : ℂ) ^ n) =
        taylorCoeff f n * ((μ : ℂ) ^ n - (μ : ℂ) ^ 2) := fun n ↦ by
      rw [one_pow]
      ring
    simpa only [e] using h2
  have htail : HasSum
      (fun k : ℕ ↦ taylorCoeff f (k + 3) * ((μ : ℂ) ^ (k + 3) - (μ : ℂ) ^ 2))
      (f μ - (μ : ℂ) ^ 2 * f 1 + ((μ : ℂ) ^ 2 - 1) * f 0 +
        (μ : ℂ) * ((μ : ℂ) - 1) * deriv f 0) := by
    have h := (hasSum_nat_add_iff' 3).mpr hs
    have hval : f μ - (μ : ℂ) ^ 2 * f 1 -
        ∑ i ∈ Finset.range 3, taylorCoeff f i * ((μ : ℂ) ^ i - (μ : ℂ) ^ 2) =
        f μ - (μ : ℂ) ^ 2 * f 1 + ((μ : ℂ) ^ 2 - 1) * f 0 +
          (μ : ℂ) * ((μ : ℂ) - 1) * deriv f 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, taylorCoeff_zero, taylorCoeff_one]
      ring
    rw [← hval]
    exact h
  have hterm : ∀ k : ℕ, ‖taylorCoeff f (k + 3) * ((μ : ℂ) ^ (k + 3) - (μ : ℂ) ^ 2)‖ ≤
      (μ - 1) * (M * μ₀ ^ 2 / R ^ 3) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hc := norm_taylorCoeff_le hR0 hd hM (k + 3)
    have h1p : (1 : ℝ) ≤ μ ^ (k + 1) := one_le_pow₀ hμ
    have e3 : μ ^ (k + 3) - μ ^ 2 = μ ^ 2 * (μ ^ (k + 1) - 1) := by ring
    have h3p : 0 ≤ μ ^ (k + 3) - μ ^ 2 := by
      rw [e3]
      exact mul_nonneg (sq_nonneg μ) (sub_nonneg.mpr h1p)
    have hpow : ‖(μ : ℂ) ^ (k + 3) - (μ : ℂ) ^ 2‖ = μ ^ (k + 3) - μ ^ 2 := by
      have e : (μ : ℂ) ^ (k + 3) - (μ : ℂ) ^ 2 = ((μ ^ (k + 3) - μ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3p]
    have h0 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
    have hgeo : μ ^ (k + 3) - μ ^ 2 ≤ (μ - 1) * μ₀ ^ 2 * (2 * μ₀) ^ k := by
      have h1 := pow_succ_sub_one_le hμ k
      have hk2 := succ_le_two_pow_real k
      have hμk : μ ^ k ≤ μ₀ ^ k := pow_le_pow_left₀ hμ0 hμ₀ k
      have hμ2 : μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ0 hμ₀ 2
      have a2 : (μ - 1) * ((k : ℝ) + 1) ≤ (μ - 1) * 2 ^ k :=
        mul_le_mul_of_nonneg_left hk2 h0
      have a3 : (μ - 1) * ((k : ℝ) + 1) * μ ^ k ≤ (μ - 1) * 2 ^ k * μ₀ ^ k :=
        mul_le_mul a2 hμk (pow_nonneg hμ0 k) (mul_nonneg h0 (pow_nonneg (by norm_num) k))
      have a4 : μ ^ (k + 1) - 1 ≤ (μ - 1) * 2 ^ k * μ₀ ^ k := h1.trans a3
      have a5 : 0 ≤ (μ - 1) * 2 ^ k * μ₀ ^ k :=
        mul_nonneg (mul_nonneg h0 (pow_nonneg (by norm_num) k)) (pow_nonneg hμ₀0.le k)
      have a6 : μ ^ 2 * (μ ^ (k + 1) - 1) ≤ μ₀ ^ 2 * ((μ - 1) * 2 ^ k * μ₀ ^ k) :=
        mul_le_mul hμ2 a4 (sub_nonneg.mpr h1p) (sq_nonneg μ₀)
      have e : μ₀ ^ 2 * ((μ - 1) * 2 ^ k * μ₀ ^ k) = (μ - 1) * μ₀ ^ 2 * (2 * μ₀) ^ k := by
        rw [mul_pow]
        ring
      rw [e3]
      linarith
    have hR3 : (2 * μ₀ / R) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hR0.le) ?_ k
      rw [div_le_iff₀ hR0]
      linarith
    have hMR : 0 ≤ M * μ₀ ^ 2 / R ^ 3 :=
      div_nonneg (mul_nonneg hM0 (sq_nonneg μ₀)) (pow_pos hR0 3).le
    calc ‖taylorCoeff f (k + 3) * ((μ : ℂ) ^ (k + 3) - (μ : ℂ) ^ 2)‖
        = ‖taylorCoeff f (k + 3)‖ * (μ ^ (k + 3) - μ ^ 2) := by rw [norm_mul, hpow]
      _ ≤ M / R ^ (k + 3) * ((μ - 1) * μ₀ ^ 2 * (2 * μ₀) ^ k) :=
          mul_le_mul hc hgeo h3p (div_nonneg hM0 (pow_pos hR0 _).le)
      _ = (μ - 1) * (M * μ₀ ^ 2 / R ^ 3) * (2 * μ₀ / R) ^ k := by
          rw [pow_add, div_pow]
          ring
      _ ≤ (μ - 1) * (M * μ₀ ^ 2 / R ^ 3) * (1 / 2) ^ k :=
          mul_le_mul_of_nonneg_left hR3 (mul_nonneg h0 hMR)
  have hgeoSum : HasSum (fun k : ℕ ↦ (μ - 1) * (M * μ₀ ^ 2 / R ^ 3) * (1 / 2 : ℝ) ^ k)
      ((μ - 1) * (M * μ₀ ^ 2 / R ^ 3) * 2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((μ - 1) * (M * μ₀ ^ 2 / R ^ 3))
    have e : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [e] at h
    exact h
  have hle := htail.norm_le_of_bounded hgeoSum hterm
  have e : (μ - 1) * (M * μ₀ ^ 2 / R ^ 3) * 2 = (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by ring
  rw [e] at hle
  exact hle

/-- **The dilation defect, for the real parts.** -/
theorem abs_re_dilationDefect_le {μ μ₀ : ℝ} (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) :
    |(f μ).re - μ ^ 2 * (f 1).re + (μ ^ 2 - 1) * (f 0).re + μ * (μ - 1) * (deriv f 0).re| ≤
      (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
  have key := norm_dilationDefect_le hd hM hμ hμ₀ hR
  have e1 : ((μ : ℂ) ^ 2 * f 1).re = μ ^ 2 * (f 1).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have e2 : (((μ : ℂ) ^ 2 - 1) * f 0).re = (μ ^ 2 - 1) * (f 0).re := by
    have e : (μ : ℂ) ^ 2 - 1 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  have e3 : ((μ : ℂ) * ((μ : ℂ) - 1) * deriv f 0).re = μ * (μ - 1) * (deriv f 0).re := by
    have e : (μ : ℂ) * ((μ : ℂ) - 1) = ((μ * (μ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  have hre : (f μ - (μ : ℂ) ^ 2 * f 1 + ((μ : ℂ) ^ 2 - 1) * f 0 +
      (μ : ℂ) * ((μ : ℂ) - 1) * deriv f 0).re =
      (f μ).re - μ ^ 2 * (f 1).re + (μ ^ 2 - 1) * (f 0).re + μ * (μ - 1) * (deriv f 0).re := by
    rw [Complex.add_re, Complex.add_re, Complex.sub_re, e1, e2, e3]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans key

end

end Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
