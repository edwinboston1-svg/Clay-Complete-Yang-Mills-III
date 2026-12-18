/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D

/-!
# The step of the comparison with cut-offs of the coarse configurations

Namespace `Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D`.

The step of the comparison after a common kernel asks for bounds of the ratio `ρ` of the two
coarse weights at every coarse configuration. Here the bounds are asked only where two cut-offs
`χ_h`, `χ_f` with values in `[0, 1]` do not vanish, and the cut-offs are asked to keep a part of
two totals: `χ_h` at least the part `1 / c_h` of the total of the half box of the side `2N` at
`y'`, and `χ_f` at least the part `1 - ε_f` of the total of the full box of the side `N` at `y`.

* `sq_mean_le_of_cutoffs`: on two measure spaces, for weights `W_h, W_f ≥ 0`, `ρ_f ≥ 0`,
  cut-offs with values in `[0, 1]`,
  `∫ W_h ρ_h ≤ c_h ∫ χ_h W_h ρ_h`, `(1 - ε_f) ∫ W_f ≤ ∫ χ_f W_f`, and
  `ρ_h V ^ 2 ≤ exp c * ρ_f V'` wherever `χ_h V ≠ 0` and `χ_f V' ≠ 0`:
  `(∫ W_h ρ_h / ∫ W_h) ^ 2 ≤ c_h ^ 2 * exp c / (1 - ε_f) * (∫ W_f ρ_f / ∫ W_f)`.
* `exp_cutoff_constant`: `exp (c + 2 log c_h - log (1 - ε_f)) = c_h ^ 2 * exp c / (1 - ε_f)`.
* `comparison_step_le_of_cutoffs`: with the four integrals the totals of the two boxes of the
  sides `N` and `2N`,
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (c + 2 log c_h - log (1 - ε_f))`.
* `comparison_step_le_of_common_kernel_of_cutoffs`: the same after a common kernel of the two
  lattices, for the ratio of the two coarse weights and continuous cut-offs of the coarse
  configurations.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D

noncomputable section

/-! ## Section 1. The two means with cut-offs -/

section Means

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

/-- **The square of the mean on the half box against the mean on the full box, with
    cut-offs.** -/
theorem sq_mean_le_of_cutoffs (μh : Measure Ξh) (μf : Measure Ξf)
    {Wh ρh χh : Ξh → ℝ} {Wf ρf χf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V) (hρf : ∀ V, 0 ≤ ρf V)
    (hχh0 : ∀ V, 0 ≤ χh V) (hχh1 : ∀ V, χh V ≤ 1)
    (hχf0 : ∀ V, 0 ≤ χf V) (hχf1 : ∀ V, χf V ≤ 1)
    (hmh : 0 < ∫ V, Wh V ∂μh) (hmf : 0 < ∫ V, Wf V ∂μf)
    (hIh : 0 < ∫ V, Wh V * ρh V ∂μh) (hIf : 0 < ∫ V, Wf V * ρf V ∂μf)
    (hi1 : Integrable (fun V ↦ χh V * Wh V) μh)
    (hi2 : Integrable (fun V ↦ χh V * (Wh V * ρh V)) μh)
    (hi3 : Integrable (fun V ↦ χf V * Wf V) μf)
    (hi4 : Integrable (fun V ↦ χf V * (Wf V * ρf V)) μf)
    {ch εf c : ℝ} (hch : 0 < ch) (hεf : εf < 1)
    (hbadh : ∫ V, Wh V * ρh V ∂μh ≤ ch * ∫ V, χh V * (Wh V * ρh V) ∂μh)
    (hbadf : (1 - εf) * ∫ V, Wf V ∂μf ≤ ∫ V, χf V * Wf V ∂μf)
    (hP : ∀ V V', χh V ≠ 0 → χf V' ≠ 0 → ρh V ^ 2 ≤ Real.exp c * ρf V') :
    ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ≤
      ch ^ 2 * Real.exp c / (1 - εf) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) := by
  have hiWh : Integrable Wh μh := integrable_of_zero_lt_integral hmh
  have hiIf : Integrable (fun V ↦ Wf V * ρf V) μf := integrable_of_zero_lt_integral hIf
  have hah : 0 < (∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh := div_pos hIh hmh
  have hpt : ∀ V' : Ξf, χf V' ≠ 0 →
      ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ≤ ch ^ 2 * (Real.exp c * ρf V') := by
    intro V' hV'
    have hs0 : 0 ≤ Real.exp c * ρf V' := mul_nonneg (Real.exp_pos c).le (hρf V')
    have hA : ∀ V : Ξh, χh V * (Wh V * ρh V) ≤
        χh V * Wh V * Real.sqrt (Real.exp c * ρf V') := by
      intro V
      by_cases hV : χh V = 0
      · rw [hV, zero_mul, zero_mul, zero_mul]
      · have h1 : ρh V ≤ Real.sqrt (Real.exp c * ρf V') :=
          (le_abs_self _).trans (Real.abs_le_sqrt (hP V V' hV hV'))
        have h2 : 0 ≤ χh V * Wh V := mul_nonneg (hχh0 V) (hWh V)
        calc χh V * (Wh V * ρh V) = χh V * Wh V * ρh V := by ring
          _ ≤ χh V * Wh V * Real.sqrt (Real.exp c * ρf V') :=
              mul_le_mul_of_nonneg_left h1 h2
    have hB : ∫ V, χh V * (Wh V * ρh V) ∂μh ≤
        Real.sqrt (Real.exp c * ρf V') * ∫ V, Wh V ∂μh :=
      calc ∫ V, χh V * (Wh V * ρh V) ∂μh
          ≤ ∫ V, χh V * Wh V * Real.sqrt (Real.exp c * ρf V') ∂μh :=
            integral_mono hi2 (hi1.mul_const _) hA
        _ = (∫ V, χh V * Wh V ∂μh) * Real.sqrt (Real.exp c * ρf V') :=
            integral_mul_const _ _
        _ ≤ (∫ V, Wh V ∂μh) * Real.sqrt (Real.exp c * ρf V') :=
            mul_le_mul_of_nonneg_right
              (integral_mono hi1 hiWh fun V ↦ by
                change χh V * Wh V ≤ Wh V
                have h := mul_le_mul_of_nonneg_right (hχh1 V) (hWh V)
                linarith)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt (Real.exp c * ρf V') * ∫ V, Wh V ∂μh := mul_comm _ _
    have hC : (∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh ≤
        ch * Real.sqrt (Real.exp c * ρf V') := by
      rw [div_le_iff₀ hmh]
      calc ∫ V, Wh V * ρh V ∂μh ≤ ch * ∫ V, χh V * (Wh V * ρh V) ∂μh := hbadh
        _ ≤ ch * (Real.sqrt (Real.exp c * ρf V') * ∫ V, Wh V ∂μh) :=
            mul_le_mul_of_nonneg_left hB hch.le
        _ = ch * Real.sqrt (Real.exp c * ρf V') * ∫ V, Wh V ∂μh := by ring
    calc ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2
        ≤ (ch * Real.sqrt (Real.exp c * ρf V')) ^ 2 := pow_le_pow_left₀ hah.le hC 2
      _ = ch ^ 2 * (Real.exp c * ρf V') := by rw [mul_pow, Real.sq_sqrt hs0]
  have hD : ∀ V' : Ξf,
      χf V' * Wf V' * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ≤
        χf V' * (Wf V' * ρf V') * (ch ^ 2 * Real.exp c) := by
    intro V'
    by_cases hV' : χf V' = 0
    · rw [hV', zero_mul, zero_mul, zero_mul, zero_mul]
    · have h1 := hpt V' hV'
      have h2 : 0 ≤ χf V' * Wf V' := mul_nonneg (hχf0 V') (hWf V')
      calc χf V' * Wf V' * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2
          ≤ χf V' * Wf V' * (ch ^ 2 * (Real.exp c * ρf V')) :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = χf V' * (Wf V' * ρf V') * (ch ^ 2 * Real.exp c) := by ring
  have hE : (∫ V', χf V' * Wf V' ∂μf) *
      ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ≤
        (∫ V', Wf V' * ρf V' ∂μf) * (ch ^ 2 * Real.exp c) :=
    calc (∫ V', χf V' * Wf V' ∂μf) * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2
        = ∫ V', χf V' * Wf V' * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ∂μf :=
          (integral_mul_const _ _).symm
      _ ≤ ∫ V', χf V' * (Wf V' * ρf V') * (ch ^ 2 * Real.exp c) ∂μf :=
          integral_mono (hi3.mul_const _) (hi4.mul_const _) hD
      _ = (∫ V', χf V' * (Wf V' * ρf V') ∂μf) * (ch ^ 2 * Real.exp c) :=
          integral_mul_const _ _
      _ ≤ (∫ V', Wf V' * ρf V' ∂μf) * (ch ^ 2 * Real.exp c) :=
          mul_le_mul_of_nonneg_right
            (integral_mono hi4 hiIf fun V' ↦ by
              change χf V' * (Wf V' * ρf V') ≤ Wf V' * ρf V'
              have h := mul_le_mul_of_nonneg_right (hχf1 V')
                (mul_nonneg (hWf V') (hρf V'))
              linarith)
            (mul_nonneg (sq_nonneg ch) (Real.exp_pos c).le)
  have h1ε : 0 < 1 - εf := by linarith
  have hF : (1 - εf) * (∫ V, Wf V ∂μf) *
      ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ≤
        (∫ V', Wf V' * ρf V' ∂μf) * (ch ^ 2 * Real.exp c) :=
    le_trans (mul_le_mul_of_nonneg_right hbadf (sq_nonneg _)) hE
  have e : ch ^ 2 * Real.exp c / (1 - εf) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) =
      (∫ V, Wf V * ρf V ∂μf) * (ch ^ 2 * Real.exp c) / ((1 - εf) * ∫ V, Wf V ∂μf) := by
    rw [div_mul_div_comm, mul_comm (ch ^ 2 * Real.exp c)]
  rw [e, le_div_iff₀ (mul_pos h1ε hmf)]
  linarith

/-- `exp (c + 2 log c_h - log (1 - ε_f)) = c_h ^ 2 * exp c / (1 - ε_f)`. -/
theorem exp_cutoff_constant {ch εf : ℝ} (c : ℝ) (hch : 0 < ch) (hεf : εf < 1) :
    Real.exp (c + 2 * Real.log ch - Real.log (1 - εf)) = ch ^ 2 * Real.exp c / (1 - εf) := by
  have h1ε : 0 < 1 - εf := by linarith
  rw [Real.exp_sub, Real.exp_add, Real.exp_log h1ε,
    show (2 : ℝ) * Real.log ch = Real.log ch + Real.log ch by ring, Real.exp_add,
    Real.exp_log hch]
  ring

end Means

/-! ## Section 2. The step of the comparison -/

section Step

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

/-- **The step of the comparison with cut-offs.** Let the totals of the two boxes of the side
    `N` at `y` be the integrals of `W_h`, `W_f` and those of the side `2N` at `y'` the integrals
    of `W_h ρ_h`, `W_f ρ_f`. With cut-offs as in `sq_mean_le_of_cutoffs`:
    `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (c + 2 log c_h - log (1 - ε_f))`. -/
theorem comparison_step_le_of_cutoffs {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf)
    {Wh ρh χh : Ξh → ℝ} {Wf ρf χf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V) (hρf : ∀ V, 0 ≤ ρf V)
    (hχh0 : ∀ V, 0 ≤ χh V) (hχh1 : ∀ V, χh V ≤ 1)
    (hχf0 : ∀ V, 0 ≤ χf V) (hχf1 : ∀ V, χf V ≤ 1)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hi1 : Integrable (fun V ↦ χh V * Wh V) μh)
    (hi2 : Integrable (fun V ↦ χh V * (Wh V * ρh V)) μh)
    (hi3 : Integrable (fun V ↦ χf V * Wf V) μf)
    (hi4 : Integrable (fun V ↦ χf V * (Wf V * ρf V)) μf)
    {ch εf c : ℝ} (hch : 0 < ch) (hεf : εf < 1)
    (hbadh : ∫ V, Wh V * ρh V ∂μh ≤ ch * ∫ V, χh V * (Wh V * ρh V) ∂μh)
    (hbadf : (1 - εf) * ∫ V, Wf V ∂μf ≤ ∫ V, χf V * Wf V ∂μf)
    (hP : ∀ V V', χh V ≠ 0 → χf V' ≠ 0 → ρh V ^ 2 ≤ Real.exp c * ρf V') :
    swapDefect4D G s y' (2 * N) ≤
      swapDefect4D G s y N + (c + 2 * Real.log ch - Real.log (1 - εf)) := by
  have pmh : 0 < ∫ V, Wh V ∂μh := by
    rw [h1h]
    exact wilsonPartition4D_pos G hs y (boxHalf4D N)
  have pmf : 0 < ∫ V, Wf V ∂μf := by
    rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D N)
  have pIh : 0 < ∫ V, Wh V * ρh V ∂μh := by
    rw [hIh]
    exact wilsonPartition4D_pos G hs y' (boxHalf4D (2 * N))
  have pIf : 0 < ∫ V, Wf V * ρf V ∂μf := by
    rw [hIf]
    exact wilsonPartition4D_pos G hs y' (boxFull4D (2 * N))
  have h := sq_mean_le_of_cutoffs μh μf hWh hWf hρf hχh0 hχh1 hχf0 hχf1 pmh pmf pIh pIf
    hi1 hi2 hi3 hi4 hch hεf hbadh hbadf hP
  rw [← exp_cutoff_constant c hch hεf] at h
  have hlog := two_mul_log_sub_log_le pIh pIf pmh pmf h
  rw [swapDefect4D_eq_logs s hy' (2 * N), swapDefect4D_eq_logs s hy N, ← hIh, ← hIf, ← h1h,
    ← h1f]
  linarith

/-- **The step of the comparison after a common kernel, with cut-offs of the coarse
    configurations.** Let `K_h, K_f` be continuous block kernels of unit integral from the two
    boxes of the side `2N` to those of the side `N`, `Q_h, Q_f ≥ 0` continuous kernels of unit
    integral from the two boxes of the side `N` to two coarser boxes, and `ρ_h, ρ_f` the ratios
    of the two coarse weights, `ρ_f ≥ 0`. Let `χ_h, χ_f` be continuous cut-offs of the coarser
    configurations with values in `[0, 1]`. If `χ_h` keeps at least the part `1 / c_h` of the
    integral of the coarse weight of the half box of the side `2N` at `y'`, `χ_f` keeps at least
    the part `1 - ε_f` of the integral of the coarse weight of the full box of the side `N` at
    `y`, and `ρ_h V ^ 2 ≤ exp c * ρ_f V'` wherever `χ_h V ≠ 0` and `χ_f V' ≠ 0`, then
    `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (c + 2 log c_h - log (1 - ε_f))`. -/
theorem comparison_step_le_of_common_kernel_of_cutoffs {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {ρh χh : (Link4D Mh → G) → ℝ} {ρf χf : (Link4D Mf → G) → ℝ}
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V)
    (hρf0 : ∀ V, 0 ≤ ρf V)
    (hχhc : Continuous χh) (hχh0 : ∀ V, 0 ≤ χh V) (hχh1 : ∀ V, χh V ≤ 1)
    (hχfc : Continuous χf) (hχf0 : ∀ V, 0 ≤ χf V) (hχf1 : ∀ V, χf V ≤ 1)
    {ch εf c : ℝ} (hch : 0 < ch) (hεf : εf < 1)
    (hbadh : ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh) ≤
      ch * ∫ V, χh V * pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh))
    (hbadf : (1 - εf) * ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) ≤
      ∫ V, χf V * coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf))
    (hP : ∀ V V', χh V ≠ 0 → χf V' ≠ 0 → ρh V ^ 2 ≤ Real.exp c * ρf V') :
    swapDefect4D G s y' (2 * N) ≤
      swapDefect4D G s y N + (c + 2 * Real.log ch - Real.log (1 - εf)) := by
  have hCKh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCKf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have hPh : Continuous (pushWeight Qh (coarseBoltzmann4D G Kh s y')) :=
    continuous_pushWeight hQh hCKh
  have hPf : Continuous (pushWeight Qf (coarseBoltzmann4D G Kf s y')) :=
    continuous_pushWeight hQf hCKf
  have eh : (fun V ↦ χh V * (coarseBoltzmann4D G Qh s y V * ρh V)) =
      fun V ↦ χh V * pushWeight Qh (coarseBoltzmann4D G Kh s y') V := by
    funext V
    rw [hρh V]
  have ef : (fun V ↦ χf V * (coarseBoltzmann4D G Qf s y V * ρf V)) =
      fun V ↦ χf V * pushWeight Qf (coarseBoltzmann4D G Kf s y') V := by
    funext V
    rw [hρf V]
  have eh' : (fun V ↦ coarseBoltzmann4D G Qh s y V * ρh V) =
      pushWeight Qh (coarseBoltzmann4D G Kh s y') := by
    funext V
    rw [hρh V]
  have hi1 : Integrable (fun V ↦ χh V * coarseBoltzmann4D G Qh s y V) (linkHaar4D G Mh) :=
    (hχhc.mul hCQh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V ↦ χh V * (coarseBoltzmann4D G Qh s y V * ρh V))
      (linkHaar4D G Mh) := by
    rw [eh]
    exact (hχhc.mul hPh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun V ↦ χf V * coarseBoltzmann4D G Qf s y V) (linkHaar4D G Mf) :=
    (hχfc.mul hCQf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun V ↦ χf V * (coarseBoltzmann4D G Qf s y V * ρf V))
      (linkHaar4D G Mf) := by
    rw [ef]
    exact (hχfc.mul hPf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIh : ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKh hKhn hs y', ← integral_pushWeight hQh hQhn hCKh]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρh V).symm)
  have hIf : ∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKf hKfn hs y', ← integral_pushWeight hQf hQfn hCKf]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρf V).symm)
  have hbadh' : ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) ≤
      ch * ∫ V, χh V * (coarseBoltzmann4D G Qh s y V * ρh V) ∂(linkHaar4D G Mh) := by
    rw [eh, eh']
    exact hbadh
  exact comparison_step_le_of_cutoffs hs hy hy' N (linkHaar4D G Mh) (linkHaar4D G Mf)
    (coarseBoltzmann4D_nonneg hQh0 s y) (coarseBoltzmann4D_nonneg hQf0 s y) hρf0
    hχh0 hχh1 hχf0 hχf1
    (wilsonPartition4D_soft_block_eq G hQh hQhn hs y)
    (wilsonPartition4D_soft_block_eq G hQf hQfn hs y) hIh hIf hi1 hi2 hi3 hi4 hch hεf
    hbadh' hbadf hP

end Step

end

end Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D
