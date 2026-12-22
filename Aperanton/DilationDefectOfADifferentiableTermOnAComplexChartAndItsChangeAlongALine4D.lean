/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
/-!
# The dilation defect of a differentiable term on a complex chart, and its change along a line

Namespace
`Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D`.

## What it binds

A function `W` on a normed space `E` over the complex numbers, differentiable on all of `E`
and at most `M` where a gauge `N` (absolutely homogeneous, subadditive) is at most `r₀`; the
dilation defect of a function analytic on a disc (root 2069).

## What it proves

1. `norm_sub_zero_le_of_analytic`: for `g` differentiable on the closed disc of the radius
   `ρ ≥ 2` and at most `B` on its circle, `‖g 1 - g 0‖ ≤ 2 B / ρ`.
2. `deriv_comp_smul_zero`: the derivative at zero of `z ↦ W (z y)` is the Fréchet derivative of
   `W` at zero, applied to `y`.
3. `chartDefect`, `norm_chartDefect_le`: THE DILATION DEFECT ON A COMPLEX CHART. With
   `chartDefect W μ y = W (μ y) - μ ^ 2 W y + (μ ^ 2 - 1) W 0 + μ (μ - 1) (fderiv W 0) y`: for
   `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R N y ≤ r₀`,
   `‖chartDefect W μ y‖ ≤ (μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`.
4. `differentiable_chartDefect_line`, `norm_chartDefect_sub_le`: ITS CHANGE ALONG A LINE. For
   `ρ ≥ 2` and `R (N x + ρ N v) ≤ r₀`,
   `‖chartDefect W μ (x + v) - chartDefect W μ x‖ ≤ 2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`.

## Its place

A term of a chart potential (a plaquette term, a path of the kernel) is the real part of a
function `W` of the complexified chart coordinates, a trace of a product of constant matrices
and of exponentials of linear functions of the coordinates: differentiable on the whole
complex chart, and bounded where the chart vectors of its own links are small, which is a
gauge `N` of the coordinates. Statement 3 is its dilation defect with the linear part taken
out: with `R` of the order `r₀ / N y` it is of the third order in the chart vectors and of
the first in `μ - 1`. Statement 4 is the Lipschitz constant of that defect in the chart
coordinates, of the second order: with `ρ N v` of the order of `N x` the right side is of the
order `(μ - 1) M N(x) ^ 2 N(v) / r₀ ^ 3`. These are the supremum and the Lipschitz constant
that the bounds of covariances under the chart laws take of a local term. No derivative of a
term is computed: both are read off the supremum of `W` on a complex ball of the gauge. It
works towards the hypotheses `hchart` and `hsup` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (the law in the dial for three families) and,
through them, the premises `hlin` and `hε` of `multiRung_dialShare_product_invSq_bounds`
(root 1010) and the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every normed space over the complex numbers; `W` differentiable on the whole space;
`1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `ρ ≥ 2`.
-/

set_option autoImplicit false

namespace Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D

open MeasureTheory Metric Filter Topology
open scoped Nat
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Section 1. The first difference of a function analytic on a disc -/

/-- **The first difference of a function analytic on a disc.** For `g` differentiable on the
    closed disc of the radius `ρ ≥ 2` and at most `B` on its circle:
    `‖g 1 - g 0‖ ≤ 2 B / ρ`. -/
theorem norm_sub_zero_le_of_analytic {g : ℂ → ℂ} {ρ B : ℝ}
    (hd : DifferentiableOn ℂ g (closedBall 0 ρ)) (hB : ∀ z ∈ sphere (0 : ℂ) ρ, ‖g z‖ ≤ B)
    (hρ : 2 ≤ ρ) : ‖g 1 - g 0‖ ≤ 2 * B / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hρmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ρ : ℂ) hρmem)
  have h1ρ : ‖(1 : ℂ)‖ < ρ := by
    rw [norm_one]
    linarith
  have hs := hasSum_taylorCoeff hd h1ρ
  have htail : HasSum (fun k : ℕ ↦ taylorCoeff g (k + 1) * (1 : ℂ) ^ (k + 1)) (g 1 - g 0) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs
    have hval : g 1 - ∑ i ∈ Finset.range 1, taylorCoeff g i * (1 : ℂ) ^ i = g 1 - g 0 := by
      rw [Finset.sum_range_one, pow_zero, mul_one, taylorCoeff_zero]
    rw [← hval]
    exact h
  have hterm : ∀ k : ℕ, ‖taylorCoeff g (k + 1) * (1 : ℂ) ^ (k + 1)‖ ≤
      B / ρ * (1 / 2 : ℝ) ^ k := by
    intro k
    have hc := norm_taylorCoeff_le hρ0 hd hB (k + 1)
    have hk : (1 / ρ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      refine pow_le_pow_left₀ (div_nonneg zero_le_one hρ0.le) ?_ k
      rw [div_le_iff₀ hρ0]
      linarith
    have e : B / ρ ^ (k + 1) = B / ρ * (1 / ρ) ^ k := by
      rw [pow_succ, div_pow, one_pow]
      ring
    rw [one_pow, mul_one]
    calc ‖taylorCoeff g (k + 1)‖ ≤ B / ρ ^ (k + 1) := hc
      _ = B / ρ * (1 / ρ) ^ k := e
      _ ≤ B / ρ * (1 / 2) ^ k := mul_le_mul_of_nonneg_left hk (div_nonneg hB0 hρ0.le)
  have hgeoSum : HasSum (fun k : ℕ ↦ B / ρ * (1 / 2 : ℝ) ^ k) (B / ρ * 2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / ρ)
    have e : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [e] at h
    exact h
  have hle := htail.norm_le_of_bounded hgeoSum hterm
  have e : B / ρ * 2 = 2 * B / ρ := by ring
  rw [e] at hle
  exact hle

/-! ## Section 2. The dilation defect on a complex chart -/

/-- The derivative at zero of `z ↦ W (z y)` is the Fréchet derivative of `W` at zero, applied
    to `y`. -/
theorem deriv_comp_smul_zero {W : E → ℂ} (hW : Differentiable ℂ W) (y : E) :
    deriv (fun z : ℂ ↦ W (z • y)) 0 = fderiv ℂ W 0 y := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  have h2 : HasFDerivAt W (fderiv ℂ W 0) ((0 : ℂ) • y) := by
    rw [zero_smul]
    exact (hW 0).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ z • y) (x := (0 : ℂ)) h2 h1).deriv

/-- The dilation defect of a term `W` of a complex chart at the dilation `μ`, with its linear
    part taken out. -/
def chartDefect (W : E → ℂ) (μ : ℝ) (y : E) : ℂ :=
  W ((μ : ℂ) • y) - (μ : ℂ) ^ 2 * W y + ((μ : ℂ) ^ 2 - 1) * W 0 +
    (μ : ℂ) * ((μ : ℂ) - 1) * fderiv ℂ W 0 y

/-- **THE DILATION DEFECT ON A COMPLEX CHART.** For `W` differentiable on `E` and at most `M`
    where the gauge `N` is at most `r₀`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R N y ≤ r₀`:
    `‖chartDefect W μ y‖ ≤ (μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`. -/
theorem norm_chartDefect_le {W : E → ℂ} (hW : Differentiable ℂ W) {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) {r₀ M : ℝ}
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {μ μ₀ R : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (y : E) (hy : R * N y ≤ r₀) :
    ‖chartDefect W μ y‖ ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ W (z • y)) (closedBall 0 R) :=
    (hW.comp (differentiable_id.smul_const y)).differentiableOn
  have hMs : ∀ z ∈ sphere (0 : ℂ) R, ‖(fun z : ℂ ↦ W (z • y)) z‖ ≤ M := by
    intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    refine hM (z • y) ?_
    rw [hN, hzn]
    exact hy
  have key := norm_dilationDefect_le hd hMs hμ hμ₀ hR
  have e : (fun z : ℂ ↦ W (z • y)) (μ : ℂ) - (μ : ℂ) ^ 2 * (fun z : ℂ ↦ W (z • y)) 1 +
      ((μ : ℂ) ^ 2 - 1) * (fun z : ℂ ↦ W (z • y)) 0 +
      (μ : ℂ) * ((μ : ℂ) - 1) * deriv (fun z : ℂ ↦ W (z • y)) 0 = chartDefect W μ y := by
    unfold chartDefect
    rw [deriv_comp_smul_zero hW y]
    simp only [one_smul, zero_smul]
  rw [← e]
  exact key

/-! ## Section 3. The change of the dilation defect along a line -/

/-- The dilation defect is differentiable along every complex line. -/
theorem differentiable_chartDefect_line {W : E → ℂ} (hW : Differentiable ℂ W) (μ : ℝ)
    (x v : E) : Differentiable ℂ fun s : ℂ ↦ chartDefect W μ (x + s • v) := by
  have hlin : Differentiable ℂ fun s : ℂ ↦ x + s • v :=
    (differentiable_const x).add (differentiable_id.smul_const v)
  have h1 : Differentiable ℂ fun s : ℂ ↦ W ((μ : ℂ) • (x + s • v)) :=
    hW.comp (hlin.const_smul (μ : ℂ))
  have h2 : Differentiable ℂ fun s : ℂ ↦ (μ : ℂ) ^ 2 * W (x + s • v) :=
    (hW.comp hlin).const_mul ((μ : ℂ) ^ 2)
  have h3 : Differentiable ℂ fun s : ℂ ↦
      (μ : ℂ) * ((μ : ℂ) - 1) * fderiv ℂ W 0 (x + s • v) :=
    ((fderiv ℂ W 0).differentiable.comp hlin).const_mul ((μ : ℂ) * ((μ : ℂ) - 1))
  unfold chartDefect
  exact ((h1.sub h2).add (differentiable_const _)).add h3

/-- **THE CHANGE OF THE DILATION DEFECT ALONG A LINE.** For `W` differentiable on `E` and at
    most `M` where the gauge `N` is at most `r₀`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `ρ ≥ 2` and
    `R (N x + ρ N v) ≤ r₀`:
    `‖chartDefect W μ (x + v) - chartDefect W μ x‖ ≤ 2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`. -/
theorem norm_chartDefect_sub_le {W : E → ℂ} (hW : Differentiable ℂ W) {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {μ μ₀ R ρ : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x v : E) (hxv : R * (N x + ρ * N v) ≤ r₀) :
    ‖chartDefect W μ (x + v) - chartDefect W μ x‖ ≤
      2 * ((μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hR0 : 0 ≤ R := by linarith
  have hd : DifferentiableOn ℂ (fun s : ℂ ↦ chartDefect W μ (x + s • v)) (closedBall 0 ρ) :=
    (differentiable_chartDefect_line hW μ x v).differentiableOn
  have hBs : ∀ s ∈ sphere (0 : ℂ) ρ,
      ‖(fun s : ℂ ↦ chartDefect W μ (x + s • v)) s‖ ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
    intro s hs
    have hsn : ‖s‖ = ρ := mem_sphere_zero_iff_norm.mp hs
    refine norm_chartDefect_le hW hN hM hμ hμ₀ hR (x + s • v) ?_
    have h1 : N (x + s • v) ≤ N x + ρ * N v := by
      have h2 := hNadd x (s • v)
      rw [hN, hsn] at h2
      exact h2
    exact (mul_le_mul_of_nonneg_left h1 hR0).trans hxv
  have key := norm_sub_zero_le_of_analytic hd hBs hρ
  simp only [one_smul, zero_smul, add_zero] at key
  exact key

end

end Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
