/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D

/-!
# Real bounds of a term of the doubled chart over two and three frames

Namespace
`Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`taylor2`, `frameDiff`, `frameDiff2`, `frameDiff_ball`, `frameDiff2_ball` and the linearity
of the three functionals (root 2169); `chartDefect` (root 2078), `rayDefect` and the bounds on
a gauge ball (root 2106); the first difference on a gauge ball (root 2109); the bounds of a
term of a gauge ball at real chart vectors (root 2173).

## What it proves

For a term `W₂` of the doubled chart `(Fin D → ℂ) × (Fin D → ℂ)` that is differentiable where
`N D' + N w ≤ r₀` and at most `M` there (`N` a homogeneous, nonnegative, subadditive gauge):

1. `frameSlice W₂ d`: the slice at a real move `d` of the frame, a term of the chart;
   `reVal`, `reTaylor2`, `reDefect`, `reRay`: the real parts at a real chart vector of a
   term, of its remainder of the second order, of its dilation defect with a dial and of the
   one with none. `frameSlice_zero`, `frameDiff_eq_frameSlice_sub`,
   `frameDiff2_eq_frameSlice`.
2. `reVal_frameSlice_sub`, `reTaylor2_frameSlice_sub`, `reDefect_frameSlice_sub`,
   `reRay_frameSlice_sub` and the four `_add_sub_two`: the differences over two and three
   frames of the four real functionals are those of `frameDiff W₂` and `frameDiff2 W₂`.
3. THE BOUNDS OVER TWO FRAMES, for a move with `N d ≤ a`, `0 < a`, `4 a ≤ r₀`, with
   `B₁ = 4 M a / r₀`: `abs_reVal_frame_sub_centred_le` (`2 B₁ / ρ`),
   `abs_reVal_frame_sub_line` (`2 B₁ / ρ`), `abs_reTaylor2_frame_sub_le` (`2 B₁ / ρ ^ 2`),
   `abs_reTaylor2_frame_sub_line` (`2 (2 B₁ / R ^ 2) / ρ`), `abs_reDefect_frame_sub_line`
   (`2 ((μ - 1) (2 B₁ μ₀ ^ 2 / R ^ 3)) / ρ`), `abs_reRay_frame_sub_line`
   (`2 ((μ - 1) (2 B₁ / R)) / ρ`).
4. THE BOUNDS OVER THREE FRAMES, for two moves with `N ≤ a`, `8 a ≤ r₀`, `N (dp + dm) ≤ a₂`,
   `0 < a₂`, `4 a₂ ≤ r₀`, with `B₂ = 4 M a₂ / r₀ + 64 M a ^ 2 / r₀ ^ 2`:
   `abs_reVal_frame_add_sub_two_line` (`2 B₂ / ρ`), `abs_reTaylor2_frame_add_sub_two_line`
   (`2 (2 B₂ / R ^ 2) / ρ`), `abs_reDefect_frame_add_sub_two_le`
   (`(μ - 1) (2 B₂ μ₀ ^ 2 / R ^ 3)`), `abs_reRay_frame_add_sub_two_le`
   (`(μ - 1) (2 B₂ / R)`).

The chart vectors are real, with the gauge of their complexification inside the ball of the
radius `r₀ / 2`.

## The fields it works towards

The local terms `u±`, `u2`, `δ±`, `φ₂` of `LocalStepData` (root 2164) for every term of the
regional chart potential whose value at the frame moved by `d` is a slice of a term of the
doubled chart: the link actions of the kernel, the radii of the paths and their logarithms.
The plaquette part is root 2173. Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every dimension `D`, every gauge with the three properties, every term of the doubled chart
with the stated differentiability and bound.
-/

set_option autoImplicit false

namespace Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D

open MeasureTheory Metric Filter Topology
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D

noncomputable section

variable {D : ℕ}

/-! ## Section 1. The slice at a real move and the four real functionals -/

/-- The slice of a term of the doubled chart at a real move of the frame. -/
def frameSlice (W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) (d : Fin D → ℝ) (w : Fin D → ℂ) : ℂ :=
  W₂ ((fun i ↦ (d i : ℂ)), w)

/-- The real part of a term at a real chart vector. -/
def reVal (W : (Fin D → ℂ) → ℂ) (x : Fin D → ℝ) : ℝ := (W (fun i ↦ (x i : ℂ))).re

/-- The real part of the remainder of the second order of a term at a real chart vector. -/
def reTaylor2 (W : (Fin D → ℂ) → ℂ) (x : Fin D → ℝ) : ℝ :=
  (taylor2 W (fun i ↦ (x i : ℂ))).re

/-- The real part of the dilation defect of a term at a real chart vector. -/
def reDefect (W : (Fin D → ℂ) → ℂ) (μ : ℝ) (x : Fin D → ℝ) : ℝ :=
  (chartDefect W μ (fun i ↦ (x i : ℂ))).re

/-- The real part of the dilation defect with no dial of a term at a real chart vector. -/
def reRay (W : (Fin D → ℂ) → ℂ) (μ : ℝ) (x : Fin D → ℝ) : ℝ :=
  (rayDefect W μ (fun i ↦ (x i : ℂ))).re

theorem frameSlice_zero (W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) :
    frameSlice W₂ (0 : Fin D → ℝ) = fun w ↦ W₂ ((0 : Fin D → ℂ), w) := by
  funext w
  unfold frameSlice
  rw [ofReal_zero_chart]

theorem frameDiff_eq_frameSlice_sub (W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) (d : Fin D → ℝ) :
    frameDiff W₂ (fun i ↦ (d i : ℂ)) =
      fun w ↦ frameSlice W₂ d w - frameSlice W₂ 0 w := by
  funext w
  rw [frameSlice_zero]
  rfl

theorem frameDiff2_eq_frameSlice (W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) (dp dm : Fin D → ℝ) :
    frameDiff2 W₂ (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ)) =
      fun w ↦ frameSlice W₂ dp w + frameSlice W₂ dm w - 2 * frameSlice W₂ 0 w := by
  funext w
  rw [frameSlice_zero]
  rfl

theorem re_two_mul (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by
  have e : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.re_ofReal_mul]

section Term

variable {W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ} {N : (Fin D → ℂ) → ℝ} {r₀ M : ℝ}

/-- The slice at a real move is differentiable at the centre of the chart. -/
theorem differentiableAt_frameSlice_zero
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    {d : Fin D → ℝ} (hd : N (fun i ↦ (d i : ℂ)) ≤ r₀) :
    DifferentiableAt ℂ (frameSlice W₂ d) 0 :=
  differentiableAt_slice hW (fun i ↦ (d i : ℂ)) 0 (by rw [gauge_zero hN, add_zero]; exact hd)

/-! ## Section 2. The differences over frames of the four real functionals -/

theorem reVal_frameSlice_sub (d x : Fin D → ℝ) :
    reVal (frameSlice W₂ d) x - reVal (frameSlice W₂ 0) x =
      (frameDiff W₂ (fun i ↦ (d i : ℂ)) (fun i ↦ (x i : ℂ))).re := by
  rw [frameDiff_eq_frameSlice_sub, Complex.sub_re]
  rfl

theorem reVal_frameSlice_add_sub_two (dp dm x : Fin D → ℝ) :
    reVal (frameSlice W₂ dp) x + reVal (frameSlice W₂ dm) x -
        2 * reVal (frameSlice W₂ 0) x =
      (frameDiff2 W₂ (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ)) (fun i ↦ (x i : ℂ))).re := by
  rw [frameDiff2_eq_frameSlice, Complex.sub_re, Complex.add_re, re_two_mul]
  rfl

theorem reTaylor2_frameSlice_sub (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    {d : Fin D → ℝ} (hd : N (fun i ↦ (d i : ℂ)) ≤ r₀) (x : Fin D → ℝ) :
    reTaylor2 (frameSlice W₂ d) x - reTaylor2 (frameSlice W₂ 0) x =
      (taylor2 (frameDiff W₂ (fun i ↦ (d i : ℂ))) (fun i ↦ (x i : ℂ))).re := by
  have hr₀ : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_zero_chart, gauge_zero hN]
    exact (hN0 _).trans hd
  have h1 := differentiableAt_frameSlice_zero hN hW hd
  have h2 := differentiableAt_frameSlice_zero hN hW hr₀
  rw [frameDiff_eq_frameSlice_sub, taylor2_sub h1 h2, Complex.sub_re]
  rfl

theorem reDefect_frameSlice_sub (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    {d : Fin D → ℝ} (hd : N (fun i ↦ (d i : ℂ)) ≤ r₀) (μ : ℝ) (x : Fin D → ℝ) :
    reDefect (frameSlice W₂ d) μ x - reDefect (frameSlice W₂ 0) μ x =
      (chartDefect (frameDiff W₂ (fun i ↦ (d i : ℂ))) μ (fun i ↦ (x i : ℂ))).re := by
  have hr₀ : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_zero_chart, gauge_zero hN]
    exact (hN0 _).trans hd
  have h1 := differentiableAt_frameSlice_zero hN hW hd
  have h2 := differentiableAt_frameSlice_zero hN hW hr₀
  rw [frameDiff_eq_frameSlice_sub, chartDefect_sub h1 h2, Complex.sub_re]
  rfl

theorem reRay_frameSlice_sub (d : Fin D → ℝ) (μ : ℝ) (x : Fin D → ℝ) :
    reRay (frameSlice W₂ d) μ x - reRay (frameSlice W₂ 0) μ x =
      (rayDefect (frameDiff W₂ (fun i ↦ (d i : ℂ))) μ (fun i ↦ (x i : ℂ))).re := by
  rw [frameDiff_eq_frameSlice_sub, rayDefect_sub, Complex.sub_re]
  rfl

theorem reTaylor2_frameSlice_add_sub_two
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    {dp dm : Fin D → ℝ} (hdp : N (fun i ↦ (dp i : ℂ)) ≤ r₀)
    (hdm : N (fun i ↦ (dm i : ℂ)) ≤ r₀) (x : Fin D → ℝ) :
    reTaylor2 (frameSlice W₂ dp) x + reTaylor2 (frameSlice W₂ dm) x -
        2 * reTaylor2 (frameSlice W₂ 0) x =
      (taylor2 (frameDiff2 W₂ (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ)))
        (fun i ↦ (x i : ℂ))).re := by
  have hr₀ : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_zero_chart, gauge_zero hN]
    exact (hN0 _).trans hdp
  have h1 := differentiableAt_frameSlice_zero hN hW hdp
  have h2 := differentiableAt_frameSlice_zero hN hW hdm
  have h0 := differentiableAt_frameSlice_zero hN hW hr₀
  rw [frameDiff2_eq_frameSlice, taylor2_add_sub_two h1 h2 h0, Complex.sub_re, Complex.add_re,
    re_two_mul]
  rfl

theorem reDefect_frameSlice_add_sub_two
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    {dp dm : Fin D → ℝ} (hdp : N (fun i ↦ (dp i : ℂ)) ≤ r₀)
    (hdm : N (fun i ↦ (dm i : ℂ)) ≤ r₀) (μ : ℝ) (x : Fin D → ℝ) :
    reDefect (frameSlice W₂ dp) μ x + reDefect (frameSlice W₂ dm) μ x -
        2 * reDefect (frameSlice W₂ 0) μ x =
      (chartDefect (frameDiff2 W₂ (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ))) μ
        (fun i ↦ (x i : ℂ))).re := by
  have hr₀ : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_zero_chart, gauge_zero hN]
    exact (hN0 _).trans hdp
  have h1 := differentiableAt_frameSlice_zero hN hW hdp
  have h2 := differentiableAt_frameSlice_zero hN hW hdm
  have h0 := differentiableAt_frameSlice_zero hN hW hr₀
  rw [frameDiff2_eq_frameSlice, chartDefect_add_sub_two h1 h2 h0, Complex.sub_re,
    Complex.add_re, re_two_mul]
  rfl

theorem reRay_frameSlice_add_sub_two (dp dm : Fin D → ℝ) (μ : ℝ) (x : Fin D → ℝ) :
    reRay (frameSlice W₂ dp) μ x + reRay (frameSlice W₂ dm) μ x -
        2 * reRay (frameSlice W₂ 0) μ x =
      (rayDefect (frameDiff2 W₂ (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ))) μ
        (fun i ↦ (x i : ℂ))).re := by
  rw [frameDiff2_eq_frameSlice, rayDefect_add_sub_two, Complex.sub_re, Complex.add_re,
    re_two_mul]
  rfl

/-! ## Section 3. The bounds over two frames -/

/-- **The change between two frames of the value of a term, less its value at the centre.** -/
theorem abs_reVal_frame_sub_centred_le
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a ρ : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hρ : 2 ≤ ρ)
    (x : Fin D → ℝ) (hx : ρ * N (fun i ↦ (x i : ℂ)) ≤ r₀ / 2) :
    |(reVal (frameSlice W₂ d) x - reVal (frameSlice W₂ 0) x) -
        (reVal (frameSlice W₂ d) 0 - reVal (frameSlice W₂ 0) 0)| ≤
      2 * (4 * M * a / r₀) / ρ := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  have hxv : N (0 : Fin D → ℂ) + ρ * N (fun i ↦ (x i : ℂ)) ≤ r₀ / 2 := by
    rw [gauge_zero hN, zero_add]
    exact hx
  have key := norm_sub_le_of_gauge hN hN0 hNadd hF hMF hρ 0 (fun i ↦ (x i : ℂ)) hxv
  rw [zero_add] at key
  rw [reVal_frameSlice_sub, reVal_frameSlice_sub, ofReal_zero_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- **The change along a line of the change between two frames of the value of a term.** -/
theorem abs_reVal_frame_sub_line
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a ρ : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hρ : 2 ≤ ρ)
    (x u : Fin D → ℝ)
    (hxu : N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) ≤ r₀ / 2) :
    |(reVal (frameSlice W₂ d) (x + u) - reVal (frameSlice W₂ 0) (x + u)) -
        (reVal (frameSlice W₂ d) x - reVal (frameSlice W₂ 0) x)| ≤
      2 * (4 * M * a / r₀) / ρ := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  have key := norm_sub_le_of_gauge hN hN0 hNadd hF hMF hρ (fun i ↦ (x i : ℂ))
    (fun i ↦ (u i : ℂ)) hxu
  rw [reVal_frameSlice_sub, reVal_frameSlice_sub, ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- **The change between two frames of the remainder of the second order.** -/
theorem abs_reTaylor2_frame_sub_le
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a ρ : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hρ : 2 ≤ ρ)
    (x : Fin D → ℝ) (hx : ρ * N (fun i ↦ (x i : ℂ)) ≤ r₀ / 2) :
    |reTaylor2 (frameSlice W₂ d) x - reTaylor2 (frameSlice W₂ 0) x| ≤
      2 * (4 * M * a / r₀) / ρ ^ 2 := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  have hd' : N (fun i ↦ (d i : ℂ)) ≤ r₀ := by linarith
  rw [reTaylor2_frameSlice_sub hN hN0 hW hd']
  exact abs_re_taylor2_le_real hN hN0 hF hMF hρ x hx

/-- **The change along a line of the change between two frames of the remainder of the second
    order.** -/
theorem abs_reTaylor2_frame_sub_line
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a R ρ : ℝ} (ha : 0 < a)
    (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a) (hR : 2 ≤ R)
    (hρ : 2 ≤ ρ) (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀ / 2) :
    |(reTaylor2 (frameSlice W₂ d) (x + u) - reTaylor2 (frameSlice W₂ 0) (x + u)) -
        (reTaylor2 (frameSlice W₂ d) x - reTaylor2 (frameSlice W₂ 0) x)| ≤
      2 * (2 * (4 * M * a / r₀) / R ^ 2) / ρ := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  have hd' : N (fun i ↦ (d i : ℂ)) ≤ r₀ := by linarith
  rw [reTaylor2_frameSlice_sub hN hN0 hW hd', reTaylor2_frameSlice_sub hN hN0 hW hd']
  exact abs_re_taylor2_sub_le_real hN hN0 hNadd hF hMF hR hρ x u hxu

/-- **The change along a line of the change between two frames of the dilation defect.** -/
theorem abs_reDefect_frame_sub_line
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a μ μ₀ R ρ : ℝ}
    (ha : 0 < a) (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a)
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀ / 2) :
    |(reDefect (frameSlice W₂ d) μ (x + u) - reDefect (frameSlice W₂ 0) μ (x + u)) -
        (reDefect (frameSlice W₂ d) μ x - reDefect (frameSlice W₂ 0) μ x)| ≤
      2 * ((μ - 1) * (2 * (4 * M * a / r₀) * μ₀ ^ 2 / R ^ 3)) / ρ := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  have hd' : N (fun i ↦ (d i : ℂ)) ≤ r₀ := by linarith
  rw [reDefect_frameSlice_sub hN hN0 hW hd', reDefect_frameSlice_sub hN hN0 hW hd']
  exact abs_re_chartDefect_sub_le_real hN hN0 hNadd hF hMF hμ hμ₀ hR hρ x u hxu

/-- **The change along a line of the change between two frames of the dilation defect with no
    dial.** -/
theorem abs_reRay_frame_sub_line
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a μ μ₀ R ρ : ℝ}
    (ha : 0 < a) (ha4 : 4 * a ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a)
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀ / 2) :
    |(reRay (frameSlice W₂ d) μ (x + u) - reRay (frameSlice W₂ 0) μ (x + u)) -
        (reRay (frameSlice W₂ d) μ x - reRay (frameSlice W₂ 0) μ x)| ≤
      2 * ((μ - 1) * (2 * (4 * M * a / r₀) / R)) / ρ := by
  obtain ⟨hF, hMF⟩ := frameDiff_ball hN hN0 hNadd hW hM ha ha4 hd
  rw [reRay_frameSlice_sub, reRay_frameSlice_sub, ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_rayDefect_sub_le_of_gauge hN hN0 hNadd hF hMF hμ hμ₀ hR hρ _ _ hxu)

/-! ## Section 4. The bounds over three frames -/

/-- **The change along a line of the second difference over three frames of the value of a
    term.** -/
theorem abs_reVal_frame_add_sub_two_line
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ ρ : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hρ : 2 ≤ ρ) (x u : Fin D → ℝ)
    (hxu : N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) ≤ r₀ / 2) :
    |(reVal (frameSlice W₂ dp) (x + u) + reVal (frameSlice W₂ dm) (x + u) -
          2 * reVal (frameSlice W₂ 0) (x + u)) -
        (reVal (frameSlice W₂ dp) x + reVal (frameSlice W₂ dm) x -
          2 * reVal (frameSlice W₂ 0) x)| ≤
      2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / ρ := by
  rw [ofReal_add_chart] at hsum
  obtain ⟨hF, hMF⟩ := frameDiff2_ball hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 hdp hdm hsum
  have key := norm_sub_le_of_gauge hN hN0 hNadd hF hMF hρ (fun i ↦ (x i : ℂ))
    (fun i ↦ (u i : ℂ)) hxu
  rw [reVal_frameSlice_add_sub_two, reVal_frameSlice_add_sub_two, ofReal_add_chart,
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- **The change along a line of the second difference over three frames of the remainder of
    the second order.** -/
theorem abs_reTaylor2_frame_add_sub_two_line
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ R ρ : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hR : 2 ≤ R) (hρ : 2 ≤ ρ)
    (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀ / 2) :
    |(reTaylor2 (frameSlice W₂ dp) (x + u) + reTaylor2 (frameSlice W₂ dm) (x + u) -
          2 * reTaylor2 (frameSlice W₂ 0) (x + u)) -
        (reTaylor2 (frameSlice W₂ dp) x + reTaylor2 (frameSlice W₂ dm) x -
          2 * reTaylor2 (frameSlice W₂ 0) x)| ≤
      2 * (2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / R ^ 2) / ρ := by
  have hdp' : N (fun i ↦ (dp i : ℂ)) ≤ r₀ := by linarith
  have hdm' : N (fun i ↦ (dm i : ℂ)) ≤ r₀ := by linarith
  rw [ofReal_add_chart] at hsum
  obtain ⟨hF, hMF⟩ := frameDiff2_ball hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 hdp hdm hsum
  rw [reTaylor2_frameSlice_add_sub_two hN hN0 hW hdp' hdm',
    reTaylor2_frameSlice_add_sub_two hN hN0 hW hdp' hdm']
  exact abs_re_taylor2_sub_le_real hN hN0 hNadd hF hMF hR hρ x u hxu

/-- **The second difference over three frames of the dilation defect.** -/
theorem abs_reDefect_frame_add_sub_two_le
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ μ μ₀ R : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (x : Fin D → ℝ) (hx : R * N (fun i ↦ (x i : ℂ)) ≤ r₀ / 2) :
    |reDefect (frameSlice W₂ dp) μ x + reDefect (frameSlice W₂ dm) μ x -
        2 * reDefect (frameSlice W₂ 0) μ x| ≤
      (μ - 1) * (2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) * μ₀ ^ 2 / R ^ 3) := by
  have hdp' : N (fun i ↦ (dp i : ℂ)) ≤ r₀ := by linarith
  have hdm' : N (fun i ↦ (dm i : ℂ)) ≤ r₀ := by linarith
  rw [ofReal_add_chart] at hsum
  obtain ⟨hF, hMF⟩ := frameDiff2_ball hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 hdp hdm hsum
  rw [reDefect_frameSlice_add_sub_two hN hN0 hW hdp' hdm']
  exact abs_re_chartDefect_le_real hN hN0 hF hMF hμ hμ₀ hR x hx

/-- **The second difference over three frames of the dilation defect with no dial.** -/
theorem abs_reRay_frame_add_sub_two_le
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M) {a a₂ μ μ₀ R : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ r₀) (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ)
    (hdp : N (fun i ↦ (dp i : ℂ)) ≤ a) (hdm : N (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (x : Fin D → ℝ) (hx : R * N (fun i ↦ (x i : ℂ)) ≤ r₀ / 2) :
    |reRay (frameSlice W₂ dp) μ x + reRay (frameSlice W₂ dm) μ x -
        2 * reRay (frameSlice W₂ 0) μ x| ≤
      (μ - 1) * (2 * (4 * M * a₂ / r₀ + 64 * M * a ^ 2 / r₀ ^ 2) / R) := by
  rw [ofReal_add_chart] at hsum
  obtain ⟨hF, hMF⟩ := frameDiff2_ball hN hN0 hNadd hW hM ha ha8 ha₂ ha₂4 hdp hdm hsum
  rw [reRay_frameSlice_add_sub_two]
  exact (Complex.abs_re_le_norm _).trans
    (norm_rayDefect_le_of_gauge hN hN0 hF hMF hμ hμ₀ hR _ hx)

end Term

end

end Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
