/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
/-!
# The dilation defect on a gauge ball of a complex chart: a term with a dial, a term with none

Namespace
`Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D`.

## What it binds

`chartDefect` and `norm_sub_zero_le_of_analytic` of root 2078; `norm_dilationDefect_le` and
`norm_sub_le_of_analytic` of root 2069 (the Cauchy estimates on a disc).

## What it proves

A gauge `N` on a complex normed space: `N (z y) = ‖z‖ N y`, `0 ≤ N`, `N (y + y') ≤ N y + N y'`.
A term `W` is asked to be differentiable AT THE POINTS OF THE GAUGE BALL `N ≤ r₀` alone, and at
most `M` there. Root 2078 holds statements 1 and 2 for a term differentiable on the whole
space (a word); a root or a logarithm of a sum of words is differentiable near the real chart
alone.

1. `norm_chartDefect_le_of_gauge`: for `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `R N y ≤ r₀`:
   `‖chartDefect W μ y‖ ≤ (μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`.
2. `norm_chartDefect_sub_le_of_gauge`: for `ρ ≥ 2` and `R (N x + ρ N v) ≤ r₀`:
   `‖chartDefect W μ (x + v) - chartDefect W μ x‖ ≤ 2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`.
3. `rayDefect W μ y = W (μ y) - W y`, the dilation defect of a term with no dial;
   `norm_rayDefect_le_of_gauge`: `‖rayDefect W μ y‖ ≤ (μ - 1) (2 M / R)`.
4. `norm_rayDefect_sub_le_of_gauge`:
   `‖rayDefect W μ (x + v) - rayDefect W μ x‖ ≤ 2 ((μ - 1) (2 M / R)) / ρ`.

## The fields it works towards

The hypotheses `hsup` and `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root
2066), for the terms of the chart potential that are not words. For SU(2) the logarithm of the
normaliser of a coarse link is `2 a r - peak (a r)`, `r` the path radius of the chart field
(root 1520): `r` is a root of a sum of words and enters with the dial (statements 1 and 2),
and `peak (a r)` holds `(3 / 2) log r` with no dial (statements 3 and 4). The supremum of a
defect is its part of `hsup`; its change along a line is the Lipschitz constant that the
covariances of root 2048 take through root 1195.

## Domain of the theorems

Every complex normed space, every gauge, every radius `r₀` and bound `M`, every term
differentiable at the points of the gauge ball.
-/

set_option autoImplicit false

namespace Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D

open MeasureTheory Metric Filter Topology
open scoped Nat
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Section 1. A term differentiable on a gauge ball, along a ray and along a line -/

/-- The value of a gauge at zero is zero. -/
theorem gauge_zero {N : E → ℝ} (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) : N 0 = 0 := by
  have h := hN 0 0
  rw [zero_smul, norm_zero, zero_mul] at h
  exact h

/-- The gauge along a line: `N (x + s v) ≤ N x + ρ N v` for `‖s‖ ≤ ρ`. -/
theorem gauge_line_le {N : E → ℝ} (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : E, 0 ≤ N y) (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {ρ : ℝ} (x v : E)
    {s : ℂ} (hs : ‖s‖ ≤ ρ) : N (x + s • v) ≤ N x + ρ * N v := by
  have h2 := hNadd x (s • v)
  rw [hN] at h2
  have h3 := mul_le_mul_of_nonneg_right hs (hN0 v)
  linarith

/-- A term differentiable at every point of a gauge ball is differentiable along every complex
    ray of the ball: `z ↦ W (z y)` on the closed disc of the radius `R` when `R N y ≤ r₀`. -/
theorem differentiableOn_ray_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y) {r₀ : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y) {R : ℝ} (y : E) (hy : R * N y ≤ r₀) :
    DifferentiableOn ℂ (fun z : ℂ ↦ W (z • y)) (closedBall 0 R) := by
  intro z hz
  have hzn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hmem : N (z • y) ≤ r₀ := by
    rw [hN]
    exact (mul_le_mul_of_nonneg_right hzn (hN0 y)).trans hy
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ z • y) z := differentiableAt_id.smul_const y
  exact ((hW _ hmem).comp z h1).differentiableWithinAt

/-- The derivative at zero of `z ↦ W (z y)` for a term differentiable at zero is the Fréchet
    derivative of `W` at zero, applied to `y`. -/
theorem deriv_ray_zero_of_differentiableAt {W : E → ℂ} (hW : DifferentiableAt ℂ W 0) (y : E) :
    deriv (fun z : ℂ ↦ W (z • y)) 0 = fderiv ℂ W 0 y := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  have h2 : HasFDerivAt W (fderiv ℂ W 0) ((0 : ℂ) • y) := by
    rw [zero_smul]
    exact hW.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ z • y) (x := (0 : ℂ)) h2 h1).deriv

/-! ## Section 2. The dilation defect of a term with a dial, on a gauge ball -/

/-- **THE DILATION DEFECT OF A TERM DIFFERENTIABLE ON A GAUGE BALL.** For `W` differentiable at
    every point where the gauge `N` is at most `r₀` and at most `M` there, `1 ≤ μ ≤ μ₀`,
    `4 μ₀ ≤ R` and `R N y ≤ r₀`: `‖chartDefect W μ y‖ ≤ (μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`. -/
theorem norm_chartDefect_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y) {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {μ μ₀ R : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (y : E) (hy : R * N y ≤ r₀) :
    ‖chartDefect W μ y‖ ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₀ : 0 ≤ r₀ := (mul_nonneg hR0 (hN0 y)).trans hy
  have hW0 : DifferentiableAt ℂ W 0 := hW 0 (by rw [gauge_zero hN]; exact hr₀)
  have hd := differentiableOn_ray_of_gauge hN hN0 hW y hy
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
    rw [deriv_ray_zero_of_differentiableAt hW0 y]
    simp only [one_smul, zero_smul]
  rw [← e]
  exact key

/-- The dilation defect of a term differentiable on a gauge ball is differentiable along the
    lines of the ball. -/
theorem differentiableOn_chartDefect_line_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y) {μ R ρ : ℝ} (hμ : 1 ≤ μ) (hμR : μ ≤ R)
    (x v : E) (hxv : R * (N x + ρ * N v) ≤ r₀) :
    DifferentiableOn ℂ (fun s : ℂ ↦ chartDefect W μ (x + s • v)) (closedBall 0 ρ) := by
  intro s hs
  have hsn : ‖s‖ ≤ ρ := mem_closedBall_zero_iff.mp hs
  have hNs := gauge_line_le hN hN0 hNadd x v hsn
  have hP : 0 ≤ N (x + s • v) := hN0 _
  have hmemμ : N ((μ : ℂ) • (x + s • v)) ≤ r₀ := by
    rw [hN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ μ)]
    have h1 : μ * N (x + s • v) ≤ R * N (x + s • v) := mul_le_mul_of_nonneg_right hμR hP
    have h2 : R * N (x + s • v) ≤ R * (N x + ρ * N v) :=
      mul_le_mul_of_nonneg_left hNs (by linarith)
    linarith
  have hmem1 : N (x + s • v) ≤ r₀ := by
    have h1 : N (x + s • v) ≤ R * N (x + s • v) := by
      have h := mul_le_mul_of_nonneg_right (hμ.trans hμR) hP
      rw [one_mul] at h
      exact h
    have h2 : R * N (x + s • v) ≤ R * (N x + ρ * N v) :=
      mul_le_mul_of_nonneg_left hNs (by linarith)
    linarith
  have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • v) s :=
    (differentiableAt_const x).add (differentiableAt_id.smul_const v)
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ W ((μ : ℂ) • (x + s • v))) s :=
    (hW _ hmemμ).comp s (hlin.const_smul (μ : ℂ))
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (μ : ℂ) ^ 2 * W (x + s • v)) s :=
    ((hW _ hmem1).comp s hlin).const_mul ((μ : ℂ) ^ 2)
  have h3 : DifferentiableAt ℂ (fun s : ℂ ↦
      (μ : ℂ) * ((μ : ℂ) - 1) * fderiv ℂ W 0 (x + s • v)) s :=
    ((fderiv ℂ W 0).differentiableAt.comp s hlin).const_mul ((μ : ℂ) * ((μ : ℂ) - 1))
  unfold chartDefect
  exact (((h1.sub h2).add (differentiableAt_const _)).add h3).differentiableWithinAt

/-- **THE CHANGE OF THE DILATION DEFECT ALONG A LINE, ON A GAUGE BALL.** Under the hypotheses of
    `norm_chartDefect_le_of_gauge`, for `ρ ≥ 2` and `R (N x + ρ N v) ≤ r₀`:
    `‖chartDefect W μ (x + v) - chartDefect W μ x‖ ≤ 2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`. -/
theorem norm_chartDefect_sub_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {μ μ₀ R ρ : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x v : E) (hxv : R * (N x + ρ * N v) ≤ r₀) :
    ‖chartDefect W μ (x + v) - chartDefect W μ x‖ ≤
      2 * ((μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hR0 : 0 ≤ R := by linarith
  have hμR : μ ≤ R := by linarith
  have hd := differentiableOn_chartDefect_line_of_gauge hN hN0 hNadd hW hμ hμR x v hxv
  have hBs : ∀ s ∈ sphere (0 : ℂ) ρ,
      ‖(fun s : ℂ ↦ chartDefect W μ (x + s • v)) s‖ ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
    intro s hs
    have hsn : ‖s‖ = ρ := mem_sphere_zero_iff_norm.mp hs
    refine norm_chartDefect_le_of_gauge hN hN0 hW hM hμ hμ₀ hR (x + s • v) ?_
    exact (mul_le_mul_of_nonneg_left (gauge_line_le hN hN0 hNadd x v hsn.le) hR0).trans hxv
  have key := norm_sub_zero_le_of_analytic hd hBs hρ
  simp only [one_smul, zero_smul, add_zero] at key
  exact key

/-! ## Section 3. The dilation defect of a term with no dial -/

/-- The dilation defect of a term with no dial: the change of the term along the ray. -/
def rayDefect (W : E → ℂ) (μ : ℝ) (y : E) : ℂ := W ((μ : ℂ) • y) - W y

/-- **THE DILATION DEFECT OF A TERM WITH NO DIAL.** For `W` differentiable at every point where
    the gauge `N` is at most `r₀` and at most `M` there, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and
    `R N y ≤ r₀`: `‖rayDefect W μ y‖ ≤ (μ - 1) (2 M / R)`. -/
theorem norm_rayDefect_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y) {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {μ μ₀ R : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (y : E) (hy : R * N y ≤ r₀) :
    ‖rayDefect W μ y‖ ≤ (μ - 1) * (2 * M / R) := by
  have hd := differentiableOn_ray_of_gauge hN hN0 hW y hy
  have hMs : ∀ z ∈ sphere (0 : ℂ) R, ‖(fun z : ℂ ↦ W (z • y)) z‖ ≤ M := by
    intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    refine hM (z • y) ?_
    rw [hN, hzn]
    exact hy
  have key := norm_sub_le_of_analytic hd hMs hμ hμ₀ hR
  have e : (fun z : ℂ ↦ W (z • y)) (μ : ℂ) - (fun z : ℂ ↦ W (z • y)) 1 = rayDefect W μ y := by
    unfold rayDefect
    simp only [one_smul]
  rw [← e]
  exact key

/-- The dilation defect of a term with no dial is differentiable along the lines of the gauge
    ball. -/
theorem differentiableOn_rayDefect_line_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y) {μ R ρ : ℝ} (hμ : 1 ≤ μ) (hμR : μ ≤ R)
    (x v : E) (hxv : R * (N x + ρ * N v) ≤ r₀) :
    DifferentiableOn ℂ (fun s : ℂ ↦ rayDefect W μ (x + s • v)) (closedBall 0 ρ) := by
  intro s hs
  have hsn : ‖s‖ ≤ ρ := mem_closedBall_zero_iff.mp hs
  have hNs := gauge_line_le hN hN0 hNadd x v hsn
  have hP : 0 ≤ N (x + s • v) := hN0 _
  have hmemμ : N ((μ : ℂ) • (x + s • v)) ≤ r₀ := by
    rw [hN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ μ)]
    have h1 : μ * N (x + s • v) ≤ R * N (x + s • v) := mul_le_mul_of_nonneg_right hμR hP
    have h2 : R * N (x + s • v) ≤ R * (N x + ρ * N v) :=
      mul_le_mul_of_nonneg_left hNs (by linarith)
    linarith
  have hmem1 : N (x + s • v) ≤ r₀ := by
    have h1 : N (x + s • v) ≤ R * N (x + s • v) := by
      have h := mul_le_mul_of_nonneg_right (hμ.trans hμR) hP
      rw [one_mul] at h
      exact h
    have h2 : R * N (x + s • v) ≤ R * (N x + ρ * N v) :=
      mul_le_mul_of_nonneg_left hNs (by linarith)
    linarith
  have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • v) s :=
    (differentiableAt_const x).add (differentiableAt_id.smul_const v)
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ W ((μ : ℂ) • (x + s • v))) s :=
    (hW _ hmemμ).comp s (hlin.const_smul (μ : ℂ))
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • v)) s := (hW _ hmem1).comp s hlin
  unfold rayDefect
  exact (h1.sub h2).differentiableWithinAt

/-- **THE CHANGE ALONG A LINE OF THE DILATION DEFECT OF A TERM WITH NO DIAL.** Under the
    hypotheses of `norm_rayDefect_le_of_gauge`, for `ρ ≥ 2` and `R (N x + ρ N v) ≤ r₀`:
    `‖rayDefect W μ (x + v) - rayDefect W μ x‖ ≤ 2 ((μ - 1) (2 M / R)) / ρ`. -/
theorem norm_rayDefect_sub_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {μ μ₀ R ρ : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x v : E) (hxv : R * (N x + ρ * N v) ≤ r₀) :
    ‖rayDefect W μ (x + v) - rayDefect W μ x‖ ≤ 2 * ((μ - 1) * (2 * M / R)) / ρ := by
  have hR0 : 0 ≤ R := by linarith
  have hμR : μ ≤ R := by linarith
  have hd := differentiableOn_rayDefect_line_of_gauge hN hN0 hNadd hW hμ hμR x v hxv
  have hBs : ∀ s ∈ sphere (0 : ℂ) ρ,
      ‖(fun s : ℂ ↦ rayDefect W μ (x + s • v)) s‖ ≤ (μ - 1) * (2 * M / R) := by
    intro s hs
    have hsn : ‖s‖ = ρ := mem_sphere_zero_iff_norm.mp hs
    refine norm_rayDefect_le_of_gauge hN hN0 hW hM hμ hμ₀ hR (x + s • v) ?_
    exact (mul_le_mul_of_nonneg_left (gauge_line_le hN hN0 hNadd x v hsn.le) hR0).trans hxv
  have key := norm_sub_zero_le_of_analytic hd hBs hρ
  simp only [one_smul, zero_smul, add_zero] at key
  exact key

end

end Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
