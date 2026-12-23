/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D

/-!
# Lipschitz constants on a box of the real functionals of a term and of a doubled term

Namespace
`Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The real functionals `reVal`, `reTaylor2`, `reDefect`, `reRay` of a term and the slices
`frameSlice` of a term of the doubled chart (root 2175), with their bounds along a line over
one, two and three frames (roots 2173, 2175); `LipOnBox` (root 2164) and
`lipOnBox_of_line_bound` (root 2168); a gauge `N` of the complex chart `Fin D → ℂ` that is
homogeneous, nonnegative and subadditive and at most `cN r` at the real vectors of the box of
the radius `r`.

## What it proves

For a term `F` differentiable where `N ≤ r₁` and at most `M` there:

1. `gauge_line_box_le`, `bound_nonneg_of_gauge`, `lipOnBox_reVal` (`M / (2 r)` for
   `5 (cN r) ≤ r₁`), `lipOnBox_reTaylor2` (`2 M / R ^ 2 / (2 r)` for `R ≥ 2`,
   `R (5 (cN r)) ≤ r₁`), `abs_reTaylor2_le_on_box` (`2 M / ρ ^ 2`), `lipOnBox_reDefect`
   (`(μ - 1) (2 M μ₀ ^ 2 / R ^ 3) / (2 r)` for `4 μ₀ ≤ R`), `abs_reDefect_le_on_box`,
   `lipOnBox_reRay` (`(μ - 1) (2 M / R) / (2 r)`), `abs_reRay_le_on_box`.

For a term `W₂` of the doubled chart differentiable where `N D' + N w ≤ r₀` and at most `M`
there, a real move `d` with `N d ≤ a`, `0 < a`, `4 a ≤ r₀`, and `B₁ = 4 M a / r₀`:

2. THE CHANGES BETWEEN TWO FRAMES ON THE BOX: `lipOnBox_reVal_frame_sub` (`B₁ / (2 r)`),
   `abs_reVal_frame_sub_le_on_box` (`B₁`), `lipOnBox_reTaylor2_frame_sub`
   (`2 B₁ / R ^ 2 / (2 r)`), `abs_reTaylor2_frame_sub_le_on_box` (`2 B₁ / ρ ^ 2`),
   `lipOnBox_reDefect_frame_sub` (`(μ - 1) (2 B₁ μ₀ ^ 2 / R ^ 3) / (2 r)`),
   `abs_reDefect_frame_sub_le_on_box`, `lipOnBox_reRay_frame_sub`
   (`(μ - 1) (2 B₁ / R) / (2 r)`), `abs_reRay_frame_sub_le_on_box`.

For two moves with `N ≤ a`, `8 a ≤ r₀`, `N (dp + dm) ≤ a₂`, `0 < a₂`, `4 a₂ ≤ r₀`, and
`B₂ = 4 M a₂ / r₀ + 64 M a ^ 2 / r₀ ^ 2`:

3. THE SECOND DIFFERENCES OVER THREE FRAMES ON THE BOX: `lipOnBox_reVal_frame_add_sub_two`
   (`B₂ / (2 r)`), `abs_reVal_frame_add_sub_two_le_on_box` (`B₂`),
   `lipOnBox_reTaylor2_frame_add_sub_two` (`2 B₂ / R ^ 2 / (2 r)`),
   `abs_reDefect_frame_add_sub_two_le_on_box` (`(μ - 1) (2 B₂ μ₀ ^ 2 / R ^ 3)`),
   `abs_reRay_frame_add_sub_two_le_on_box` (`(μ - 1) (2 B₂ / R)`).

4. `LipOnBox.congr_on_box`: a function that agrees on the box with a function that is
   Lipschitz on the box is Lipschitz on the box with the same constant.

## The fields it works towards

The Lipschitz constants `Lg`, `Lu`, `Lu₂`, `Lδ` and the suprema `bu`, `a₁`, `m₂` of
`LocalStepData` (root 2164) for the terms of the active coarse links of the regional chart
potential: the link actions at the gauge of the links with `r₀ = 1 / 2` (root 2178), the
radii of the paths and their logarithms with `r₀ = radBallDbl d` (root 2179). Through root
2164 the hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt`
(root 2066).

## Domain of the theorems

Every dimension `D`, every gauge with the four properties, every term with the stated
differentiability and bound.
-/

set_option autoImplicit false

namespace Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D

open MeasureTheory Metric Filter Topology
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D

noncomputable section

variable {D : ℕ} {N : (Fin D → ℂ) → ℝ} {cN : ℝ}

/-! ## Section 1. The gauge on the lines of a box, and a term at one frame -/

/-- The gauge along a line of a box: for `x` of the box of the radius `r`, `u` of the box of
    the radius `s` and `ρ s ≤ 4 r`. -/
theorem gauge_line_box_le (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    {ρ r s : ℝ} (hρ0 : 0 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hρs : ρ * s ≤ 4 * r)
    (x u : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) ≤ 5 * (cN * r) := by
  have h1 := hNbox r x hr0 hx
  have h2 := mul_le_mul_of_nonneg_left (hNbox s u hs0 hu) hρ0
  have h3 := mul_le_mul_of_nonneg_left hρs hcN
  have e : ρ * (cN * s) = cN * (ρ * s) := by ring
  rw [e] at h2
  linarith

/-- A bound of a term on a gauge ball of a radius that is not negative is not negative. -/
theorem bound_nonneg_of_gauge (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    {F : (Fin D → ℂ) → ℂ} {r₁ M : ℝ} (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M)
    (hr₁ : 0 ≤ r₁) : 0 ≤ M :=
  (norm_nonneg _).trans (hM 0 (by rw [gauge_zero hN]; exact hr₁))

/-- A function that agrees on the box with a function that is Lipschitz on the box. -/
theorem LipOnBox.congr_on_box {r c : ℝ} {f g : (Fin D → ℝ) → ℝ} (h : LipOnBox D r g c)
    (hfg : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → f x = g x) : LipOnBox D r f c := by
  intro x x' hx hx'
  rw [hfg x hx, hfg x' hx']
  exact h x x' hx hx'

section One

variable {F : (Fin D → ℂ) → ℂ} {r₁ M : ℝ}

/-- **The value of a term on the box.** -/
theorem lipOnBox_reVal (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {r : ℝ} (hr : 0 < r)
    (h5 : 5 * (cN * r) ≤ r₁) : LipOnBox D r (reVal F) (M / (2 * r)) := by
  have hr₁ : 0 ≤ r₁ := (mul_nonneg (by norm_num) (mul_nonneg hcN hr.le)).trans h5
  have hM0 := bound_nonneg_of_gauge hN hM hr₁
  refine lipOnBox_of_line_bound hr hM0 fun ρ s hρ hs hρs x u hx hu _ ↦ ?_
  have hg := gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu
  have key := norm_sub_le_of_gauge hN hN0 hNadd hF hM hρ (fun i ↦ (x i : ℂ))
    (fun i ↦ (u i : ℂ)) (hg.trans h5)
  unfold reVal
  rw [ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- **The remainder of the second order of a term on the box.** -/
theorem lipOnBox_reTaylor2 (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {R r : ℝ} (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (cN * r)) ≤ r₁) :
    LipOnBox D r (reTaylor2 F) (2 * M / R ^ 2 / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₁ : 0 ≤ r₁ :=
    (mul_nonneg hR0 (mul_nonneg (by norm_num) (mul_nonneg hcN hr.le))).trans hRr
  have hM0 := bound_nonneg_of_gauge hN hM hr₁
  have hBd : 0 ≤ 2 * M / R ^ 2 := div_nonneg (by linarith) (sq_nonneg R)
  refine lipOnBox_of_line_bound hr hBd fun ρ s hρ hs hρs x u hx hu _ ↦ ?_
  have hg := gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu
  exact abs_re_taylor2_sub_le_real hN hN0 hNadd hF hM hR hρ x u
    ((mul_le_mul_of_nonneg_left hg hR0).trans hRr)

theorem abs_reTaylor2_le_on_box (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {ρ r : ℝ} (hr0 : 0 ≤ r) (hρ : 2 ≤ ρ)
    (hρr : ρ * (cN * r) ≤ r₁) (x : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |reTaylor2 F x| ≤ 2 * M / ρ ^ 2 :=
  abs_re_taylor2_le_real hN hN0 hF hM hρ x
    ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hρr)

/-- **The dilation defect of a term on the box.** -/
theorem lipOnBox_reDefect (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {μ μ₀ R r : ℝ} (hr : 0 < r) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hRr : R * (5 * (cN * r)) ≤ r₁) :
    LipOnBox D r (reDefect F μ) ((μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₁ : 0 ≤ r₁ :=
    (mul_nonneg hR0 (mul_nonneg (by norm_num) (mul_nonneg hcN hr.le))).trans hRr
  have hM0 := bound_nonneg_of_gauge hN hM hr₁
  have hBd : 0 ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (pow_nonneg hR0 3))
  refine lipOnBox_of_line_bound hr hBd fun ρ s hρ hs hρs x u hx hu _ ↦ ?_
  have hg := gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu
  exact abs_re_chartDefect_sub_le_real hN hN0 hNadd hF hM hμ hμ₀ hR hρ x u
    ((mul_le_mul_of_nonneg_left hg hR0).trans hRr)

theorem abs_reDefect_le_on_box (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {μ μ₀ R r : ℝ} (hr0 : 0 ≤ r) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hRr : R * (cN * r) ≤ r₁) (x : Fin D → ℝ)
    (hx : ∀ j, |x j| ≤ r) :
    |reDefect F μ x| ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) :=
  abs_re_chartDefect_le_real hN hN0 hF hM hμ hμ₀ hR x
    ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hRr)

/-- **The dilation defect with no dial of a term on the box.** -/
theorem lipOnBox_reRay (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {μ μ₀ R r : ℝ} (hr : 0 < r) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hRr : R * (5 * (cN * r)) ≤ r₁) :
    LipOnBox D r (reRay F μ) ((μ - 1) * (2 * M / R) / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₁ : 0 ≤ r₁ :=
    (mul_nonneg hR0 (mul_nonneg (by norm_num) (mul_nonneg hcN hr.le))).trans hRr
  have hM0 := bound_nonneg_of_gauge hN hM hr₁
  have hBd : 0 ≤ (μ - 1) * (2 * M / R) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) hR0)
  refine lipOnBox_of_line_bound hr hBd fun ρ s hρ hs hρs x u hx hu _ ↦ ?_
  have hg := gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu
  have key := norm_rayDefect_sub_le_of_gauge hN hN0 hNadd hF hM hμ hμ₀ hR hρ
    (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ)) ((mul_le_mul_of_nonneg_left hg hR0).trans hRr)
  unfold reRay
  rw [ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

theorem abs_reRay_le_on_box (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {μ μ₀ R r : ℝ} (hr0 : 0 ≤ r) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hRr : R * (cN * r) ≤ r₁) (x : Fin D → ℝ)
    (hx : ∀ j, |x j| ≤ r) :
    |reRay F μ x| ≤ (μ - 1) * (2 * M / R) :=
  (Complex.abs_re_le_norm _).trans (norm_rayDefect_le_of_gauge hN hN0 hF hM hμ hμ₀ hR _
    ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hRr))

end One

section Two

variable {W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ} {r₀ M : ℝ}

/-- A bound of a term of the doubled chart on a gauge ball is not negative. -/
theorem bound_nonneg_of_doubled (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) (hr₀ : 0 ≤ r₀) : 0 ≤ M :=
  (norm_nonneg _).trans (hM 0 0 (by rw [gauge_zero hN, add_zero]; exact hr₀))

/-! ## Section 2. The changes between two frames on the box -/

/-- **The change between two frames of the value of a term, on the box.** -/
theorem lipOnBox_reVal_frame_sub (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a r : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hr : 0 < r)
    (h5 : 5 * (cN * r) ≤ r₀ / 2) :
    LipOnBox D r (fun x ↦ reVal (frameSlice W₂ d) x - reVal (frameSlice W₂ 0) x)
      (4 * M * a / r₀ / (2 * r)) := by
  have hr₀ : 0 < r₀ := by linarith
  have hM0 := bound_nonneg_of_doubled hN hM hr₀.le
  have hBd : 0 ≤ 4 * M * a / r₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) ha.le) hr₀.le
  exact lipOnBox_of_line_bound hr hBd
    (T := fun x ↦ reVal (frameSlice W₂ d) x - reVal (frameSlice W₂ 0) x)
    fun ρ s hρ hs hρs x u hx hu _ ↦
      abs_reVal_frame_sub_line hN hN0 hNadd hW hM ha ha4 d hd hρ x u
        ((gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu).trans h5)

theorem abs_reVal_frame_sub_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a r : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hr0 : 0 ≤ r)
    (h1 : cN * r ≤ r₀ / 2) (x : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |reVal (frameSlice W₂ d) x - reVal (frameSlice W₂ 0) x| ≤ 4 * M * a / r₀ := by
  obtain ⟨-, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  rw [reVal_frameSlice_sub]
  exact (Complex.abs_re_le_norm _).trans (hMF _ ((hNbox r x hr0 hx).trans h1))

/-- **The change between two frames of the remainder of the second order, on the box.** -/
theorem lipOnBox_reTaylor2_frame_sub
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y') (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a R r : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hr : 0 < r)
    (hR : 2 ≤ R) (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (fun x ↦ reTaylor2 (frameSlice W₂ d) x - reTaylor2 (frameSlice W₂ 0) x)
      (2 * (4 * M * a / r₀) / R ^ 2 / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have hM0 := bound_nonneg_of_doubled hN hM hr₀.le
  have hB1 : 0 ≤ 4 * M * a / r₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) ha.le) hr₀.le
  have hBd : 0 ≤ 2 * (4 * M * a / r₀) / R ^ 2 := div_nonneg (by linarith) (sq_nonneg R)
  exact lipOnBox_of_line_bound hr hBd
    (T := fun x ↦ reTaylor2 (frameSlice W₂ d) x - reTaylor2 (frameSlice W₂ 0) x)
    fun ρ s hρ hs hρs x u hx hu _ ↦
      abs_reTaylor2_frame_sub_line hN hN0 hNadd hW hM ha ha4 d hd hR hρ x u
        ((mul_le_mul_of_nonneg_left
          (gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu) hR0).trans hRr)

theorem abs_reTaylor2_frame_sub_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a ρ r : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hr0 : 0 ≤ r)
    (hρ : 2 ≤ ρ) (hρr : ρ * (cN * r) ≤ r₀ / 2) (x : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |reTaylor2 (frameSlice W₂ d) x - reTaylor2 (frameSlice W₂ 0) x| ≤
      2 * (4 * M * a / r₀) / ρ ^ 2 :=
  abs_reTaylor2_frame_sub_le hN hN0 hNadd hW hM ha ha4 d hd hρ x
    ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hρr)

/-- **The change between two frames of the dilation defect, on the box.** -/
theorem lipOnBox_reDefect_frame_sub
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y') (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a)
    (hr : 0 < r) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R)
    (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (fun x ↦ reDefect (frameSlice W₂ d) μ x - reDefect (frameSlice W₂ 0) μ x)
      ((μ - 1) * (2 * (4 * M * a / r₀) * μ₀ ^ 2 / R ^ 3) / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have hM0 := bound_nonneg_of_doubled hN hM hr₀.le
  have hB1 : 0 ≤ 4 * M * a / r₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) ha.le) hr₀.le
  have hBd : 0 ≤ (μ - 1) * (2 * (4 * M * a / r₀) * μ₀ ^ 2 / R ^ 3) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (pow_nonneg hR0 3))
  exact lipOnBox_of_line_bound hr hBd
    (T := fun x ↦ reDefect (frameSlice W₂ d) μ x - reDefect (frameSlice W₂ 0) μ x)
    fun ρ s hρ hs hρs x u hx hu _ ↦
      abs_reDefect_frame_sub_line hN hN0 hNadd hW hM ha ha4 d hd hμ hμ₀ hR hρ x u
        ((mul_le_mul_of_nonneg_left
          (gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu) hR0).trans hRr)

theorem abs_reDefect_frame_sub_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a)
    (hr0 : 0 ≤ r) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R)
    (hRr : R * (cN * r) ≤ r₀ / 2) (x : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |reDefect (frameSlice W₂ d) μ x - reDefect (frameSlice W₂ 0) μ x| ≤
      (μ - 1) * (2 * (4 * M * a / r₀) * μ₀ ^ 2 / R ^ 3) := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  have hd' : N (fun i ↦ (d i : ℂ)) ≤ r₀ := by linarith
  rw [reDefect_frameSlice_sub hN hN0 hW hd']
  exact abs_re_chartDefect_le_real hN hN0 hF hMF hμ hμ₀ hR x
    ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hRr)

/-- **The change between two frames of the dilation defect with no dial, on the box.** -/
theorem lipOnBox_reRay_frame_sub
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y') (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a)
    (hr : 0 < r) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R)
    (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (fun x ↦ reRay (frameSlice W₂ d) μ x - reRay (frameSlice W₂ 0) μ x)
      ((μ - 1) * (2 * (4 * M * a / r₀) / R) / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have hM0 := bound_nonneg_of_doubled hN hM hr₀.le
  have hB1 : 0 ≤ 4 * M * a / r₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) ha.le) hr₀.le
  have hBd : 0 ≤ (μ - 1) * (2 * (4 * M * a / r₀) / R) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) hR0)
  exact lipOnBox_of_line_bound hr hBd
    (T := fun x ↦ reRay (frameSlice W₂ d) μ x - reRay (frameSlice W₂ 0) μ x)
    fun ρ s hρ hs hρs x u hx hu _ ↦
      abs_reRay_frame_sub_line hN hN0 hNadd hW hM ha ha4 d hd hμ hμ₀ hR hρ x u
        ((mul_le_mul_of_nonneg_left
          (gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu) hR0).trans hRr)

theorem abs_reRay_frame_sub_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a)
    (hr0 : 0 ≤ r) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R)
    (hRr : R * (cN * r) ≤ r₀ / 2) (x : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |reRay (frameSlice W₂ d) μ x - reRay (frameSlice W₂ 0) μ x| ≤
      (μ - 1) * (2 * (4 * M * a / r₀) / R) := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  rw [reRay_frameSlice_sub]
  exact (Complex.abs_re_le_norm _).trans (norm_rayDefect_le_of_gauge hN hN0 hF hMF hμ hμ₀ hR _
    ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hRr))

/-! ## Section 3. The second differences over three frames on the box -/

/-- **The second difference over three frames of the value of a term, on the box.** -/
theorem lipOnBox_reVal_frame_add_sub_two
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y') (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hr : 0 < r)
    (h5 : 5 * (cN * r) ≤ r₀ / 2) :
    LipOnBox D r (fun x ↦ reVal (frameSlice W₂ dp) x + reVal (frameSlice W₂ dm) x -
        2 * reVal (frameSlice W₂ 0) x)
      ((4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / (2 * r)) := by
  have hr₀ : 0 < r₀ := by linarith
  have hM0 := bound_nonneg_of_doubled hN hM hr₀.le
  have hBd : 0 ≤ 4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) ha₂.le) hr₀.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) (sq_nonneg a)) (sq_nonneg r₀))
  exact lipOnBox_of_line_bound hr hBd
    (T := fun x ↦ reVal (frameSlice W₂ dp) x + reVal (frameSlice W₂ dm) x -
      2 * reVal (frameSlice W₂ 0) x)
    fun ρ s hρ hs hρs x u hx hu _ ↦
      abs_reVal_frame_add_sub_two_line hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 dp dm hdp hdm hsum
        hρ x u ((gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu).trans h5)

theorem abs_reVal_frame_add_sub_two_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hr0 : 0 ≤ r)
    (h1 : cN * r ≤ r₀ / 2) (x : Fin D → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |reVal (frameSlice W₂ dp) x + reVal (frameSlice W₂ dm) x -
        2 * reVal (frameSlice W₂ 0) x| ≤ 4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2 := by
  rw [ofReal_add_chart] at hsum
  obtain ⟨-, hMF⟩ := frameDiff2_ball hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 hdp hdm hsum
  rw [reVal_frameSlice_add_sub_two]
  exact (Complex.abs_re_le_norm _).trans (hMF _ ((hNbox r x hr0 hx).trans h1))

/-- **The second difference over three frames of the remainder of the second order, on the
    box.** -/
theorem lipOnBox_reTaylor2_frame_add_sub_two
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y') (hcN : 0 ≤ cN)
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ R r : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (fun x ↦ reTaylor2 (frameSlice W₂ dp) x + reTaylor2 (frameSlice W₂ dm) x -
        2 * reTaylor2 (frameSlice W₂ 0) x)
      (2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / R ^ 2 / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have hM0 := bound_nonneg_of_doubled hN hM hr₀.le
  have hB2 : 0 ≤ 4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) ha₂.le) hr₀.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) (sq_nonneg a)) (sq_nonneg r₀))
  have hBd : 0 ≤ 2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / R ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg R)
  exact lipOnBox_of_line_bound hr hBd
    (T := fun x ↦ reTaylor2 (frameSlice W₂ dp) x + reTaylor2 (frameSlice W₂ dm) x -
      2 * reTaylor2 (frameSlice W₂ 0) x)
    fun ρ s hρ hs hρs x u hx hu _ ↦
      abs_reTaylor2_frame_add_sub_two_line hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 dp dm hdp hdm
        hsum hR hρ x u ((mul_le_mul_of_nonneg_left
          (gauge_line_box_le hcN hNbox (by linarith) hr.le hs hρs x u hx hu) hR0).trans hRr)

theorem abs_reDefect_frame_add_sub_two_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hr0 : 0 ≤ r) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hRr : R * (cN * r) ≤ r₀ / 2) (x : Fin D → ℝ)
    (hx : ∀ j, |x j| ≤ r) :
    |reDefect (frameSlice W₂ dp) μ x + reDefect (frameSlice W₂ dm) μ x -
        2 * reDefect (frameSlice W₂ 0) μ x| ≤
      (μ - 1) * (2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) * μ₀ ^ 2 / R ^ 3) :=
  abs_reDefect_frame_add_sub_two_le hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 dp dm hdp hdm hsum hμ
    hμ₀ hR x ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hRr)

theorem abs_reRay_frame_add_sub_two_le_on_box
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hNbox : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
      N (fun i ↦ (x i : ℂ)) ≤ cN * r')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hr0 : 0 ≤ r) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hRr : R * (cN * r) ≤ r₀ / 2) (x : Fin D → ℝ)
    (hx : ∀ j, |x j| ≤ r) :
    |reRay (frameSlice W₂ dp) μ x + reRay (frameSlice W₂ dm) μ x -
        2 * reRay (frameSlice W₂ 0) μ x| ≤
      (μ - 1) * (2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / R) :=
  abs_reRay_frame_add_sub_two_le hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 dp dm hdp hdm hsum hμ
    hμ₀ hR x ((mul_le_mul_of_nonneg_left (hNbox r x hr0 hx) (by linarith)).trans hRr)

end Two

end

end Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
