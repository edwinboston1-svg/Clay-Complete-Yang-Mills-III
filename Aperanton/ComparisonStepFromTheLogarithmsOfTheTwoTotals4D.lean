/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D

/-!
# The step of the comparison from the logarithms of the totals of its two boxes

Namespace `Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D`. The comparison of the
side `L` at a coupling `β ≥ 0` is `2 log Z(β; half box) - log Z(β; full box)`, where the half
box has `L` stops on the direction `0` and `2 L` on the other three, and the full box has `2 L`
stops on every direction (`swapDefect4D`, `boxHalf4D`, `boxFull4D`, `wilsonPartition4D`). The
half box of the side `2 L` is the half box of the side `L` with every side doubled, and
likewise the full box.

## What it proves
* `swapDefect4D_eq_logs`: for `β ≥ 0` and `L ≥ 1`,
  `swapDefect4D G s β L = 2 log Z(β; boxHalf4D L) - log Z(β; boxFull4D L)`.
* `abs_comparison_step_le_of_logTotal_step`: let `y, y' ≥ 0`, `N ≥ 1` and `κ, δ` real. If
  `|log Z(y'; boxHalf4D (2 N)) - log Z(y; boxHalf4D N) - κ| ≤ δ` and
  `|log Z(y'; boxFull4D (2 N)) - log Z(y; boxFull4D N) - 2 κ| ≤ δ`, then
  `|swapDefect4D G s y' (2 N) - swapDefect4D G s y N| ≤ 3 δ`. A term of the logarithm of the
  total that is twice as large for the full box as for the half box does not enter the
  comparison.
* `coldSequence_of_anchor_and_logTotal_step`: for a faithful carrier `F`, `β_uv₀ > 0`,
  `C_β, C₂, C_bd ≥ 0` and `κ_KP > 0`: FROM one cold box `(y₀, M₀)`, `M₀ ≥ 1`, with
  `y₀ ≥ section5Threshold (faithfulOneLoopSlope F) β_uv₀ C_β C₂ C_bd κ_KP`, and, for every cold
  box `(y, N)` with `N ≥ 1`, `y ≥ β_uv₀` and `2 C₂ / y ^ (3 / 2) < κ_KP`, a coupling `y' ≥ 0`
  within `C_β / y²` of the two-loop step of `y` and a number `κ` with the two estimates above at
  `δ = C_bd (2 C₂ / y ^ (3 / 2)) / 3`: some base side `M` has
  `ColdSequenceWithSummableTwoLoopSteps F M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

namespace Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- For `β ≥ 0` and a side `L ≥ 1` the comparison is twice the logarithm of the total of the
    half box less the logarithm of the total of the full box. -/
theorem swapDefect4D_eq_logs (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    swapDefect4D G s β L =
      2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D L)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold swapDefect4D
  rw [dite_eq_left hL, max_eq_left hβ]

/-- **The comparison under one step, from the logarithms of the two totals.** If the logarithm
    of the total of each of the two boxes of the side `2 N` at `y'` is that of the box of the
    side `N` at `y` plus a constant, to within `δ`, and the constant of the full box is twice
    the constant of the half box, then the comparison of the side `2 N` at `y'` is within `3 δ`
    of the comparison of the side `N` at `y`. -/
theorem abs_comparison_step_le_of_logTotal_step (s : G → ℝ) {y y' : ℝ} (hy : 0 ≤ y)
    (hy' : 0 ≤ y') (N : ℕ) [NeZero N] {κ δ : ℝ}
    (hhalf : |Real.log (wilsonPartition4D G s y' (boxHalf4D (2 * N))) -
        Real.log (wilsonPartition4D G s y (boxHalf4D N)) - κ| ≤ δ)
    (hfull : |Real.log (wilsonPartition4D G s y' (boxFull4D (2 * N))) -
        Real.log (wilsonPartition4D G s y (boxFull4D N)) - 2 * κ| ≤ δ) :
    |swapDefect4D G s y' (2 * N) - swapDefect4D G s y N| ≤ 3 * δ := by
  rw [swapDefect4D_eq_logs s hy' (2 * N), swapDefect4D_eq_logs s hy N]
  obtain ⟨h1, h2⟩ := abs_le.mp hhalf
  obtain ⟨h3, h4⟩ := abs_le.mp hfull
  rw [abs_le]
  constructor <;> linarith

variable {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- **One cold box above the threshold and one estimate of the logarithm of the total of each
    box under a doubling give a cold sequence.** For a faithful carrier, `β_uv₀ > 0`,
    `C_β, C₂, C_bd ≥ 0` and `κ_KP > 0`: FROM one cold box `(y₀, M₀)`, `M₀ ≥ 1`, with
    `y₀ ≥ section5Threshold (faithfulOneLoopSlope F) β_uv₀ C_β C₂ C_bd κ_KP`, and for every cold
    box `(y, N)` with `N ≥ 1`, `y ≥ β_uv₀` and `2 C₂ / y ^ (3 / 2) < κ_KP` a coupling `y' ≥ 0`
    within `C_β / y²` of the two-loop step of `y` and a number `κ` such that the logarithm of
    the total of each box of the side `2 N` at `y'` is that of the box of the side `N` at `y`
    plus `κ` (half box) or `2 κ` (full box), to within `C_bd (2 C₂ / y ^ (3 / 2)) / 3`: some
    base side `M` has `ColdSequenceWithSummableTwoLoopSteps F M`. -/
theorem coldSequence_of_anchor_and_logTotal_step {β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ} {M₀ : ℕ}
    (hβ₀ : 0 < β_uv₀) (hCβ : 0 ≤ C_β) (hC₂ : 0 ≤ C₂) (hCbd : 0 ≤ C_bd) (hκ : 0 < κ_KP)
    (hM₀ : 1 ≤ M₀) (hcold₀ : swapDefect4D G F.wilsonPlaq y₀ M₀ ≤ 1 / 80)
    (hanchor : TwoWallsToClayMillennium4D.section5Threshold (faithfulOneLoopSlope F) β_uv₀ C_β
      C₂ C_bd κ_KP ≤ y₀)
    (hlog : ∀ (N : ℕ) [NeZero N] (y : ℝ), β_uv₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP →
      swapDefect4D G F.wilsonPlaq y N ≤ 1 / 80 →
      ∃ y' κ : ℝ, 0 ≤ y' ∧ |y' - carrierTwoLoopStep F y| ≤ C_β / y ^ 2 ∧
        |Real.log (wilsonPartition4D G F.wilsonPlaq y' (boxHalf4D (2 * N))) -
            Real.log (wilsonPartition4D G F.wilsonPlaq y (boxHalf4D N)) - κ| ≤
          C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ)) / 3 ∧
        |Real.log (wilsonPartition4D G F.wilsonPlaq y' (boxFull4D (2 * N))) -
            Real.log (wilsonPartition4D G F.wilsonPlaq y (boxFull4D N)) - 2 * κ| ≤
          C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ)) / 3) :
    ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M := by
  refine TwoWallsToClayMillenniumAtTheWilsonComparison4D.coldSequence_of_anchor_and_rgStep F
    hβ₀ hCβ hC₂ hCbd hκ hM₀ hcold₀ hanchor fun N y hN hy hkp hc ↦ ?_
  have : NeZero N := ⟨by omega⟩
  obtain ⟨y', κ, hy'0, hy'step, hhalf, hfull⟩ := hlog N y hy hkp hc
  have hy0 : 0 ≤ y := le_trans hβ₀.le hy
  have habs := abs_comparison_step_le_of_logTotal_step F.wilsonPlaq hy0 hy'0 N hhalf hfull
  have hup := (abs_le.mp habs).2
  refine ⟨y', hy'step, ?_⟩
  linarith

end

end Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
