/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
import Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
import Aperanton.NormaliserOfSU2AtTheChartFieldInClosedFormAndThePairsOfThePathsAsTracesOfWords4D

/-!
# Terms on a doubled chart and their differences over frames, by Cauchy estimates

Namespace
`Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The Taylor coefficients of a function analytic on a disc (`taylorCoeff`,
`norm_taylorCoeff_le`, `hasSum_taylorCoeff`, root 2069); the first difference on a disc
(`norm_sub_zero_le_of_analytic`, root 2078); the dilation defect `chartDefect` (the same root) and
the terms differentiable on a gauge ball (`gauge_zero`, `gauge_line_le`,
`differentiableOn_ray_of_gauge`, `deriv_ray_zero_of_differentiableAt`, `rayDefect`,
root 2106); the first difference and the mixed second difference on a gauge ball
(`norm_sub_le_of_gauge`, `norm_secondDiff_le_of_gauge`, root 2109).

## What it proves

1. `norm_taylor2_le_of_analytic`: for `g` differentiable on the closed disc of the radius
   `ρ ≥ 2` and at most `B` on its circle, `‖g 1 - g 0 - g' 0‖ ≤ 2 B / ρ ^ 2`.
2. `taylor2 W y = W y - W 0 - fderiv W 0 y`, THE REMAINDER OF THE SECOND ORDER of a term at the
   centre of a complex chart. `norm_taylor2_le_of_gauge`: for `W` differentiable where a
   gauge `N` is at most `r₀` and at most `M` there, `ρ ≥ 2` and `ρ N y ≤ r₀`:
   `‖taylor2 W y‖ ≤ 2 M / ρ ^ 2`. `norm_taylor2_sub_le_of_gauge`: for `R, ρ ≥ 2` and
   `R (N x + ρ N v) ≤ r₀`: `‖taylor2 W (x + v) - taylor2 W x‖ ≤ 2 (2 M / R ^ 2) / ρ`.
3. `taylor2_sub`, `chartDefect_sub`, `rayDefect_sub`, `taylor2_add_sub_two`,
   `chartDefect_add_sub_two`, `rayDefect_add_sub_two`: the remainder of the second order, the
   dilation defect with a dial and the one with none are linear in the term: for a
   difference of two terms and for `W₁ + W₂ - 2 W₀`.
4. `frameDiff W₂ d w = W₂ (d, w) - W₂ (0, w)` and
   `frameDiff2 W₂ dp dm w = W₂ (dp, w) + W₂ (dm, w) - 2 W₂ (0, w)`: THE FIRST AND THE SECOND
   DIFFERENCE OVER FRAMES of a term `W₂` of a doubled chart, whose first variable is the move
   of the frame and whose second is the chart vector.
5. `differentiableAt_slice`, `norm_frameDiff_le`, `norm_frameDiff2_le`: for `W₂`
   differentiable where `N D + N w ≤ r₀` and at most `M` there: the slice `w ↦ W₂ (d, w)` is
   differentiable where `N d + N w ≤ r₀`; for `N d ≤ a`, `0 < a`, `4 a ≤ r₀` and
   `2 N w ≤ r₀`: `‖frameDiff W₂ d w‖ ≤ 4 M a / r₀`; for `N dp, N dm ≤ a`, `8 a ≤ r₀`,
   `N (dp + dm) ≤ a₂`, `0 < a₂`, `4 a₂ ≤ r₀` and `2 N w ≤ r₀`:
   `‖frameDiff2 W₂ dp dm w‖ ≤ 4 M a₂ / r₀ + 64 M a ^ 2 / r₀ ^ 2`.
6. `frameDiff_ball`, `frameDiff2_ball`: the two differences over frames are terms
   differentiable on the gauge ball of the radius `r₀ / 2` of the chart vector, with those
   bounds; every statement on a term of a gauge ball (the dilation defects of root 2106, the
   remainder of statement 2) applies to them.

## The constant at the values its hypotheses force

The bounds are of the first degree in `a` (the gauge of the move of the frame) for the first
difference, and of the first degree in `a₂` (the gauge of the sum of the two moves) plus the
second degree in `a` for the second difference: for frames at `s ± τ` whose moves are of the
order `τ` with a sum of the order `τ ^ 2`, the first difference is of the order `τ` and the
second of the order `τ ^ 2`, with `M / r₀` and `M / r₀ ^ 2` the only numbers.

## The fields it works towards

The changes of the potential and of its dilation defect between the frames of a curve of
coarse fields, as local terms: `u±`, `u2`, `δ±` and `φ₂` of `LocalStepData` (root 2164). A
term of the chart potential at the frame moved by a chart vector `d` is a term of the doubled
chart at `(d, w)`; its change between two frames, with the linear part at the centre taken
out, is `taylor2 (frameDiff W₂ d)`, and the change of its dilation defect is
`chartDefect (frameDiff W₂ d)`. Through root 2164 it works towards the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every normed space over the complex numbers as the chart; every gauge that is homogeneous,
nonnegative and subadditive; every term with the stated differentiability and bound.
-/

set_option autoImplicit false

namespace Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D

open MeasureTheory Metric Filter Topology
open scoped Nat
open Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Section 1. The remainder of the second order -/

/-- **The remainder of the second order of a function analytic on a disc.** For `g`
    differentiable on the closed disc of the radius `ρ ≥ 2` and at most `B` on its circle:
    `‖g 1 - g 0 - g' 0‖ ≤ 2 B / ρ ^ 2`. -/
theorem norm_taylor2_le_of_analytic {g : ℂ → ℂ} {ρ B : ℝ}
    (hd : DifferentiableOn ℂ g (closedBall 0 ρ)) (hB : ∀ z ∈ sphere (0 : ℂ) ρ, ‖g z‖ ≤ B)
    (hρ : 2 ≤ ρ) : ‖g 1 - g 0 - deriv g 0‖ ≤ 2 * B / ρ ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  have hρmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ρ : ℂ) hρmem)
  have h1ρ : ‖(1 : ℂ)‖ < ρ := by
    rw [norm_one]
    linarith
  have hs := hasSum_taylorCoeff hd h1ρ
  have htail : HasSum (fun k : ℕ ↦ taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2))
      (g 1 - g 0 - deriv g 0) := by
    have h := (hasSum_nat_add_iff' 2).mpr hs
    have hval : g 1 - ∑ i ∈ Finset.range 2, taylorCoeff g i * (1 : ℂ) ^ i =
        g 1 - g 0 - deriv g 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, taylorCoeff_zero,
        taylorCoeff_one]
      ring
    rw [← hval]
    exact h
  have hB2 : 0 ≤ B / ρ ^ 2 := div_nonneg hB0 (pow_pos hρ0 2).le
  have hterm : ∀ k : ℕ, ‖taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2)‖ ≤
      B / ρ ^ 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    have hc := norm_taylorCoeff_le hρ0 hd hB (k + 2)
    have hk : (1 / ρ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      refine pow_le_pow_left₀ (div_nonneg zero_le_one hρ0.le) ?_ k
      rw [div_le_iff₀ hρ0]
      linarith
    have e : B / ρ ^ (k + 2) = B / ρ ^ 2 * (1 / ρ) ^ k := by
      rw [pow_add, div_pow, one_pow]
      ring
    rw [one_pow, mul_one]
    calc ‖taylorCoeff g (k + 2)‖ ≤ B / ρ ^ (k + 2) := hc
      _ = B / ρ ^ 2 * (1 / ρ) ^ k := e
      _ ≤ B / ρ ^ 2 * (1 / 2) ^ k := mul_le_mul_of_nonneg_left hk hB2
  have hgeoSum : HasSum (fun k : ℕ ↦ B / ρ ^ 2 * (1 / 2 : ℝ) ^ k) (B / ρ ^ 2 * 2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / ρ ^ 2)
    have e : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [e] at h
    exact h
  have hle := htail.norm_le_of_bounded hgeoSum hterm
  have e : B / ρ ^ 2 * 2 = 2 * B / ρ ^ 2 := by ring
  rw [e] at hle
  exact hle

/-- The remainder of the second order of a term at the centre of a complex chart: the term
    less its value at the centre, less its linear part. -/
def taylor2 (W : E → ℂ) (y : E) : ℂ := W y - W 0 - fderiv ℂ W 0 y

/-- **THE REMAINDER OF THE SECOND ORDER ON A GAUGE BALL.** For `W` differentiable at every
    point where the gauge `N` is at most `r₀` and at most `M` there, `ρ ≥ 2` and
    `ρ N y ≤ r₀`: `‖taylor2 W y‖ ≤ 2 M / ρ ^ 2`. -/
theorem norm_taylor2_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y) {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ : ℝ} (hρ : 2 ≤ ρ) (y : E)
    (hy : ρ * N y ≤ r₀) : ‖taylor2 W y‖ ≤ 2 * M / ρ ^ 2 := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hr₀ : 0 ≤ r₀ := (mul_nonneg hρ0 (hN0 y)).trans hy
  have hW0 : DifferentiableAt ℂ W 0 := hW 0 (by rw [gauge_zero hN]; exact hr₀)
  have hd := differentiableOn_ray_of_gauge hN hN0 hW y hy
  have hBs : ∀ z ∈ sphere (0 : ℂ) ρ, ‖(fun z : ℂ ↦ W (z • y)) z‖ ≤ M := by
    intro z hz
    have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
    refine hM _ ?_
    rw [hN, hzn]
    exact hy
  have key := norm_taylor2_le_of_analytic hd hBs hρ
  have hder := deriv_ray_zero_of_differentiableAt hW0 y
  rw [hder] at key
  simp only [one_smul, zero_smul] at key
  unfold taylor2
  exact key

/-- The remainder of the second order is differentiable along a complex line of the gauge
    ball. -/
theorem differentiableOn_taylor2_line_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y) {ρ : ℝ} (x v : E)
    (hxv : N x + ρ * N v ≤ r₀) :
    DifferentiableOn ℂ (fun s : ℂ ↦ taylor2 W (x + s • v)) (closedBall 0 ρ) := by
  intro s hs
  have hsn : ‖s‖ ≤ ρ := mem_closedBall_zero_iff.mp hs
  have hmem : N (x + s • v) ≤ r₀ := (gauge_line_le hN hN0 hNadd x v hsn).trans hxv
  have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • v) s :=
    (differentiableAt_const x).add (differentiableAt_id.smul_const v)
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • v)) s := (hW _ hmem).comp s hlin
  have h3 : DifferentiableAt ℂ (fun s : ℂ ↦ fderiv ℂ W 0 (x + s • v)) s :=
    (fderiv ℂ W 0).differentiableAt.comp s hlin
  unfold taylor2
  exact ((h1.sub (differentiableAt_const _)).sub h3).differentiableWithinAt

/-- **THE CHANGE ALONG A LINE OF THE REMAINDER OF THE SECOND ORDER, ON A GAUGE BALL.** For
    `R ≥ 2`, `ρ ≥ 2` and `R (N x + ρ N v) ≤ r₀`:
    `‖taylor2 W (x + v) - taylor2 W x‖ ≤ 2 (2 M / R ^ 2) / ρ`. -/
theorem norm_taylor2_sub_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {R ρ : ℝ} (hR : 2 ≤ R) (hρ : 2 ≤ ρ) (x v : E)
    (hxv : R * (N x + ρ * N v) ≤ r₀) :
    ‖taylor2 W (x + v) - taylor2 W x‖ ≤ 2 * (2 * M / R ^ 2) / ρ := by
  have hR0 : 0 ≤ R := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hsum0 : 0 ≤ N x + ρ * N v := add_nonneg (hN0 x) (mul_nonneg hρ0 (hN0 v))
  have hxv1 : N x + ρ * N v ≤ r₀ := by
    have h1 : 1 * (N x + ρ * N v) ≤ R * (N x + ρ * N v) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum0
    linarith
  have hd := differentiableOn_taylor2_line_of_gauge hN hN0 hNadd hW x v hxv1
  have hBs : ∀ s ∈ sphere (0 : ℂ) ρ,
      ‖(fun s : ℂ ↦ taylor2 W (x + s • v)) s‖ ≤ 2 * M / R ^ 2 := by
    intro s hs
    have hsn : ‖s‖ = ρ := mem_sphere_zero_iff_norm.mp hs
    refine norm_taylor2_le_of_gauge hN hN0 hW hM hR (x + s • v) ?_
    exact (mul_le_mul_of_nonneg_left (gauge_line_le hN hN0 hNadd x v hsn.le) hR0).trans hxv
  have key := norm_sub_zero_le_of_analytic hd hBs hρ
  simp only [one_smul, zero_smul, add_zero] at key
  exact key

/-! ## Section 2. The three functionals are linear in the term -/

/-- The remainder of the second order of a difference of two terms. -/
theorem taylor2_sub {W₁ W₂ : E → ℂ} (h₁ : DifferentiableAt ℂ W₁ 0)
    (h₂ : DifferentiableAt ℂ W₂ 0) (y : E) :
    taylor2 (fun w ↦ W₁ w - W₂ w) y = taylor2 W₁ y - taylor2 W₂ y := by
  have e : fderiv ℂ (fun w ↦ W₁ w - W₂ w) 0 = fderiv ℂ W₁ 0 - fderiv ℂ W₂ 0 :=
    (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv
  unfold taylor2
  rw [e, _root_.sub_apply]
  ring

/-- The dilation defect of a difference of two terms. -/
theorem chartDefect_sub {W₁ W₂ : E → ℂ} (h₁ : DifferentiableAt ℂ W₁ 0)
    (h₂ : DifferentiableAt ℂ W₂ 0) (μ : ℝ) (y : E) :
    chartDefect (fun w ↦ W₁ w - W₂ w) μ y = chartDefect W₁ μ y - chartDefect W₂ μ y := by
  have e : fderiv ℂ (fun w ↦ W₁ w - W₂ w) 0 = fderiv ℂ W₁ 0 - fderiv ℂ W₂ 0 :=
    (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv
  unfold chartDefect
  rw [e, _root_.sub_apply]
  ring

/-- The dilation defect with no dial of a difference of two terms. -/
theorem rayDefect_sub (W₁ W₂ : E → ℂ) (μ : ℝ) (y : E) :
    rayDefect (fun w ↦ W₁ w - W₂ w) μ y = rayDefect W₁ μ y - rayDefect W₂ μ y := by
  unfold rayDefect
  ring

/-- The derivative at the centre of `W₁ + W₂ - 2 W₀`. -/
theorem fderiv_add_sub_two {W₁ W₂ W₀ : E → ℂ} (h₁ : DifferentiableAt ℂ W₁ 0)
    (h₂ : DifferentiableAt ℂ W₂ 0) (h₀ : DifferentiableAt ℂ W₀ 0) (y : E) :
    fderiv ℂ (fun w ↦ W₁ w + W₂ w - 2 * W₀ w) 0 y =
      fderiv ℂ W₁ 0 y + fderiv ℂ W₂ 0 y - 2 * fderiv ℂ W₀ 0 y := by
  have e : fderiv ℂ (fun w ↦ W₁ w + W₂ w - 2 * W₀ w) 0 =
      fderiv ℂ W₁ 0 + fderiv ℂ W₂ 0 - (2 : ℂ) • fderiv ℂ W₀ 0 :=
    ((h₁.hasFDerivAt.add h₂.hasFDerivAt).sub (h₀.hasFDerivAt.const_mul 2)).fderiv
  rw [e, _root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]

/-- The remainder of the second order of `W₁ + W₂ - 2 W₀`. -/
theorem taylor2_add_sub_two {W₁ W₂ W₀ : E → ℂ} (h₁ : DifferentiableAt ℂ W₁ 0)
    (h₂ : DifferentiableAt ℂ W₂ 0) (h₀ : DifferentiableAt ℂ W₀ 0) (y : E) :
    taylor2 (fun w ↦ W₁ w + W₂ w - 2 * W₀ w) y =
      taylor2 W₁ y + taylor2 W₂ y - 2 * taylor2 W₀ y := by
  unfold taylor2
  rw [fderiv_add_sub_two h₁ h₂ h₀]
  ring

/-- The dilation defect of `W₁ + W₂ - 2 W₀`. -/
theorem chartDefect_add_sub_two {W₁ W₂ W₀ : E → ℂ} (h₁ : DifferentiableAt ℂ W₁ 0)
    (h₂ : DifferentiableAt ℂ W₂ 0) (h₀ : DifferentiableAt ℂ W₀ 0) (μ : ℝ) (y : E) :
    chartDefect (fun w ↦ W₁ w + W₂ w - 2 * W₀ w) μ y =
      chartDefect W₁ μ y + chartDefect W₂ μ y - 2 * chartDefect W₀ μ y := by
  unfold chartDefect
  rw [fderiv_add_sub_two h₁ h₂ h₀]
  ring

/-- The dilation defect with no dial of `W₁ + W₂ - 2 W₀`. -/
theorem rayDefect_add_sub_two (W₁ W₂ W₀ : E → ℂ) (μ : ℝ) (y : E) :
    rayDefect (fun w ↦ W₁ w + W₂ w - 2 * W₀ w) μ y =
      rayDefect W₁ μ y + rayDefect W₂ μ y - 2 * rayDefect W₀ μ y := by
  unfold rayDefect
  ring

/-! ## Section 3. The differences over frames of a term of a doubled chart -/

/-- The first difference over frames of a term of a doubled chart: the term at the frame moved
    by `d` less the term at the frame itself, at the chart vector `w`. -/
def frameDiff (W₂ : E × E → ℂ) (d w : E) : ℂ := W₂ (d, w) - W₂ (0, w)

/-- The second difference over frames of a term of a doubled chart, at the frames moved by
    `dp` and by `dm` and the frame itself. -/
def frameDiff2 (W₂ : E × E → ℂ) (dp dm w : E) : ℂ := W₂ (dp, w) + W₂ (dm, w) - 2 * W₂ (0, w)

/-- The slice of a term of a doubled chart at a move of the frame is differentiable in the
    chart vector. -/
theorem differentiableAt_slice {W₂ : E × E → ℂ} {N : E → ℝ} {r₀ : ℝ}
    (hW : ∀ D w : E, N D + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D, w)) (d w : E)
    (h : N d + N w ≤ r₀) : DifferentiableAt ℂ (fun w : E ↦ W₂ (d, w)) w := by
  have h1 : DifferentiableAt ℂ (fun w : E ↦ ((d, w) : E × E)) w :=
    (differentiableAt_const d).prodMk differentiableAt_id
  exact (hW d w h).comp w h1

section Product

variable {W₂ : E × E → ℂ} {N : E → ℝ} {r₀ M : ℝ}

/-- **THE FIRST DIFFERENCE OVER FRAMES.** For a term of a doubled chart that is differentiable
    where `N D + N w ≤ r₀` and at most `M` there, a move with `N d ≤ a`, `0 < a`, `4 a ≤ r₀`,
    and a chart vector with `2 N w ≤ r₀`: `‖frameDiff W₂ d w‖ ≤ 4 M a / r₀`. -/
theorem norm_frameDiff_le (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : E, 0 ≤ N y) (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y')
    (hW : ∀ D w : E, N D + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D, w))
    (hM : ∀ D w : E, N D + N w ≤ r₀ → ‖W₂ (D, w)‖ ≤ M) {a : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) {d w : E} (hd : N d ≤ a) (hw : 2 * N w ≤ r₀) :
    ‖frameDiff W₂ d w‖ ≤ 4 * M * a / r₀ := by
  have hr₀ : 0 < r₀ := by linarith
  have hz := gauge_zero hN
  have hN₂ : ∀ (z : ℂ) (p : E × E), N (z • p).1 + N (z • p).2 = ‖z‖ * (N p.1 + N p.2) := by
    intro z p
    rw [Prod.smul_fst, Prod.smul_snd, hN, hN]
    ring
  have hN₂0 : ∀ p : E × E, 0 ≤ N p.1 + N p.2 := fun p ↦ add_nonneg (hN0 _) (hN0 _)
  have hN₂add : ∀ p q : E × E, N (p + q).1 + N (p + q).2 ≤
      N p.1 + N p.2 + (N q.1 + N q.2) := by
    intro p q
    rw [Prod.fst_add, Prod.snd_add]
    linarith [hNadd p.1 q.1, hNadd p.2 q.2]
  have hρ : 2 ≤ r₀ / (2 * a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hxv : N ((0, w) : E × E).1 + N ((0, w) : E × E).2 +
      r₀ / (2 * a) * (N ((d, 0) : E × E).1 + N ((d, 0) : E × E).2) ≤ r₀ := by
    change N 0 + N w + r₀ / (2 * a) * (N d + N 0) ≤ r₀
    rw [hz, zero_add, add_zero]
    have h1 : r₀ / (2 * a) * N d ≤ r₀ / (2 * a) * a :=
      mul_le_mul_of_nonneg_left hd (div_nonneg hr₀.le (by linarith))
    have h2 : r₀ / (2 * a) * a = r₀ / 2 := by
      field_simp
    linarith
  have key := norm_sub_le_of_gauge (N := fun p : E × E ↦ N p.1 + N p.2) hN₂ hN₂0 hN₂add
    (fun p hp ↦ hW p.1 p.2 hp) (fun p hp ↦ hM p.1 p.2 hp) hρ ((0, w) : E × E)
    ((d, 0) : E × E) hxv
  have e1 : ((0, w) : E × E) + ((d, 0) : E × E) = (d, w) := by
    rw [Prod.mk_add_mk, zero_add, add_zero]
  rw [e1] at key
  have e2 : 2 * M / (r₀ / (2 * a)) = 4 * M * a / r₀ := by
    field_simp
    ring
  rw [e2] at key
  unfold frameDiff
  exact key

/-- **THE SECOND DIFFERENCE OVER FRAMES.** For moves with `N dp, N dm ≤ a`, `0 < a`,
    `8 a ≤ r₀`, `N (dp + dm) ≤ a₂`, `0 < a₂`, `4 a₂ ≤ r₀`, and a chart vector with
    `2 N w ≤ r₀`: `‖frameDiff2 W₂ dp dm w‖ ≤ 4 M a₂ / r₀ + 64 M a ^ 2 / r₀ ^ 2`. -/
theorem norm_frameDiff2_le (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : E, 0 ≤ N y) (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y')
    (hW : ∀ D w : E, N D + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D, w))
    (hM : ∀ D w : E, N D + N w ≤ r₀ → ‖W₂ (D, w)‖ ≤ M) {a a₂ : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) {dp dm w : E} (hdp : N dp ≤ a)
    (hdm : N dm ≤ a) (hsum : N (dp + dm) ≤ a₂) (hw : 2 * N w ≤ r₀) :
    ‖frameDiff2 W₂ dp dm w‖ ≤ 4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2 := by
  have hr₀ : 0 < r₀ := by linarith
  have hz := gauge_zero hN
  have hN₂ : ∀ (z : ℂ) (p : E × E), N (z • p).1 + N (z • p).2 = ‖z‖ * (N p.1 + N p.2) := by
    intro z p
    rw [Prod.smul_fst, Prod.smul_snd, hN, hN]
    ring
  have hN₂0 : ∀ p : E × E, 0 ≤ N p.1 + N p.2 := fun p ↦ add_nonneg (hN0 _) (hN0 _)
  have hN₂add : ∀ p q : E × E, N (p + q).1 + N (p + q).2 ≤
      N p.1 + N p.2 + (N q.1 + N q.2) := by
    intro p q
    rw [Prod.fst_add, Prod.snd_add]
    linarith [hNadd p.1 q.1, hNadd p.2 q.2]
  have h1 := norm_frameDiff_le hN hN0 hNadd hW hM ha₂ ha₂4 hsum hw
  have hρ : 2 ≤ r₀ / (4 * a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hxuv : N ((0, w) : E × E).1 + N ((0, w) : E × E).2 +
      r₀ / (4 * a) * (N ((dp, 0) : E × E).1 + N ((dp, 0) : E × E).2) +
      r₀ / (4 * a) * (N ((dm, 0) : E × E).1 + N ((dm, 0) : E × E).2) ≤ r₀ := by
    change N 0 + N w + r₀ / (4 * a) * (N dp + N 0) + r₀ / (4 * a) * (N dm + N 0) ≤ r₀
    rw [hz, zero_add, add_zero, add_zero]
    have hq : 0 ≤ r₀ / (4 * a) := div_nonneg hr₀.le (by linarith)
    have h2 : r₀ / (4 * a) * N dp ≤ r₀ / (4 * a) * a := mul_le_mul_of_nonneg_left hdp hq
    have h3 : r₀ / (4 * a) * N dm ≤ r₀ / (4 * a) * a := mul_le_mul_of_nonneg_left hdm hq
    have h4 : r₀ / (4 * a) * a = r₀ / 4 := by
      field_simp
    linarith
  have key := norm_secondDiff_le_of_gauge (N := fun p : E × E ↦ N p.1 + N p.2) hN₂ hN₂0
    hN₂add (fun p hp ↦ hW p.1 p.2 hp) (fun p hp ↦ hM p.1 p.2 hp) hρ hρ ((0, w) : E × E)
    ((dp, 0) : E × E) ((dm, 0) : E × E) hxuv
  have e1 : ((0, w) : E × E) + ((dp, 0) : E × E) + ((dm, 0) : E × E) = (dp + dm, w) := by
    rw [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_zero, add_zero]
  have e2 : ((0, w) : E × E) + ((dp, 0) : E × E) = (dp, w) := by
    rw [Prod.mk_add_mk, zero_add, add_zero]
  have e3 : ((0, w) : E × E) + ((dm, 0) : E × E) = (dm, w) := by
    rw [Prod.mk_add_mk, zero_add, add_zero]
  rw [e1, e2, e3] at key
  have e4 : 4 * M / (r₀ / (4 * a) * (r₀ / (4 * a))) = 64 * M * a ^ 2 / r₀ ^ 2 := by
    field_simp
    ring
  rw [e4] at key
  have e5 : frameDiff2 W₂ dp dm w = frameDiff W₂ (dp + dm) w -
      (W₂ (dp + dm, w) - W₂ (dp, w) - W₂ (dm, w) + W₂ (0, w)) := by
    unfold frameDiff2 frameDiff
    ring
  rw [e5]
  exact (norm_sub_le _ _).trans (add_le_add h1 key)

/-- **The first difference over frames is a term on the gauge ball of the radius `r₀ / 2`**:
    differentiable there and at most `4 M a / r₀`. -/
theorem frameDiff_ball (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : E, 0 ≤ N y) (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y')
    (hW : ∀ D w : E, N D + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D, w))
    (hM : ∀ D w : E, N D + N w ≤ r₀ → ‖W₂ (D, w)‖ ≤ M) {a : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) {d : E} (hd : N d ≤ a) :
    (∀ w : E, N w ≤ r₀ / 2 → DifferentiableAt ℂ (frameDiff W₂ d) w) ∧
      ∀ w : E, N w ≤ r₀ / 2 → ‖frameDiff W₂ d w‖ ≤ 4 * M * a / r₀ := by
  have hz := gauge_zero hN
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ norm_frameDiff_le hN hN0 hNadd hW hM ha ha4 hd
    (by linarith)⟩
  have h1 := differentiableAt_slice hW d w (by linarith)
  have h2 := differentiableAt_slice hW 0 w (by rw [hz]; linarith)
  unfold frameDiff
  exact h1.sub h2

/-- **The second difference over frames is a term on the gauge ball of the radius
    `r₀ / 2`**: differentiable there and at most `4 M a₂ / r₀ + 64 M a ^ 2 / r₀ ^ 2`. -/
theorem frameDiff2_ball (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : E, 0 ≤ N y) (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y')
    (hW : ∀ D w : E, N D + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D, w))
    (hM : ∀ D w : E, N D + N w ≤ r₀ → ‖W₂ (D, w)‖ ≤ M) {a a₂ : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) {dp dm : E} (hdp : N dp ≤ a)
    (hdm : N dm ≤ a) (hsum : N (dp + dm) ≤ a₂) :
    (∀ w : E, N w ≤ r₀ / 2 → DifferentiableAt ℂ (frameDiff2 W₂ dp dm) w) ∧
      ∀ w : E, N w ≤ r₀ / 2 →
        ‖frameDiff2 W₂ dp dm w‖ ≤ 4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2 := by
  have hz := gauge_zero hN
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ norm_frameDiff2_le hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4
    hdp hdm hsum (by linarith)⟩
  have h1 := differentiableAt_slice hW dp w (by linarith)
  have h2 := differentiableAt_slice hW dm w (by linarith)
  have h3 := differentiableAt_slice hW 0 w (by rw [hz]; linarith)
  unfold frameDiff2
  exact (h1.add h2).sub (h3.const_mul 2)

end Product

end

end Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
