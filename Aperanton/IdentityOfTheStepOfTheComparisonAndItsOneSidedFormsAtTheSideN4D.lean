/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D

/-!
# The step of the comparison as an identity, and its one-sided forms at the side `N`

Namespace `Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D`.

On each of the two boxes let `W` be a weight whose integral is the total of the box of the side
`N` at `y`, and `ρ` a function with the integral of `W ρ` equal to the total of the box of the
side `2N` at `y'`. With `⟨F⟩ = ∫ W F / ∫ W` on each box,

    A (y'; 2N) = A (y; N) + 2 log ⟨ρ_half⟩ - log ⟨ρ_full⟩.

Every mean is taken with the weights of the side `N` at `y`. Jensen's inequality on one box
alone gives the two one-sided forms

    A (y; N) + 2 ⟨log ρ_half⟩ - log ⟨ρ_full⟩ ≤ A (y'; 2N),
    A (y'; 2N) ≤ A (y; N) + 2 log ⟨ρ_half⟩ - ⟨log ρ_full⟩,

and two one-sided bounds between the weights, `P_half ≤ exp (κ_half + ε_half E_half) W_half` and
`exp (κ_full - ε_full E_full) W_full ≤ P_full`, give

    A (y'; 2N) ≤ A (y; N) + 2 κ_half - κ_full + 2 log ⟨exp (ε_half E_half)⟩ + ε_full ⟨E_full⟩.

* `integral_le_exp_mul_integral_exp_mul`: `∫ P ≤ exp κ ∫ exp (ε E) W` from
  `P ≤ exp (κ + ε E) W`.
* `exp_mean_mul_integral_le_integral`: `exp (κ - ε ⟨E⟩) ∫ W ≤ ∫ P` from `exp (κ - ε E) W ≤ P`
  and `W ≥ 0` (the tangent of the exponential at the mean).
* `comparison_step_eq`: the identity, for two general measures.
* `comparison_step_le_of_log_mean_sub_mean_of_log`,
  `comparison_step_ge_of_mean_of_log_sub_log_mean`: the two one-sided forms.
* `comparison_step_le_of_weight_bounds`: the step from the two bounds between the weights.
* `totals_of_common_kernel`: the four totals read on the coarser configurations after further
  common kernels.
* `comparison_step_eq_of_common_kernel`, `comparison_step_le_of_log_mean_of_common_kernel`,
  `comparison_step_ge_of_log_mean_of_common_kernel`: the identity and the two one-sided forms
  for the ratio `ρ` of the two coarse weights after further common kernels.
* `comparison_step_eq_of_decoration`: with no further kernel, the step is twice the logarithm
  of the Yang-Mills mean at `(y, N)` of the decoration of the half box less the logarithm of
  the mean of the decoration of the full box. It is `swapDefect4D_decoration_eq` of
  `CovariantSoftBlockStep4D` at the sides `2N` and `N`; by `ymExpect4D_decoration` of that
  module each of the two means is the quotient of two totals, the same for every block kernel.
* `comparison_step_le_of_relative_bounds_and_exp_moment`: the step from the two relative bounds
  of `comparison_step_le_of_relative_bounds`, with `Q_full ≥ 0` and no other sign condition;
  the mean of `E_half` under the coarse weight of the side `2N` is replaced by the logarithm of
  the mean of `exp (ε_half E_half)` under the coarse weight of the side `N`.
* `comparison_step_le_of_one_bulk_constant_and_exp_moment`: the form with one bulk constant.
-/

set_option autoImplicit false

namespace Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D

noncomputable section

/-! ## Section 1. Two integrals of a weight bounded relative to an energy -/

section Means

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **A weight bounded above relative to an energy.** If `P ≤ exp (κ + ε E) W` everywhere,
    then `∫ P ≤ exp κ ∫ exp (ε E) W`. -/
theorem integral_le_exp_mul_integral_exp_mul (μ : Measure Ξ) {W P E : Ξ → ℝ}
    (hPi : Integrable P μ) {κ ε : ℝ}
    (hWE : Integrable (fun x ↦ Real.exp (ε * E x) * W x) μ)
    (h : ∀ x, P x ≤ Real.exp (κ + ε * E x) * W x) :
    ∫ x, P x ∂μ ≤ Real.exp κ * ∫ x, Real.exp (ε * E x) * W x ∂μ := by
  have hpt : ∀ x, P x ≤ Real.exp κ * (Real.exp (ε * E x) * W x) := fun x ↦ by
    have h1 := h x
    rw [Real.exp_add, mul_assoc] at h1
    exact h1
  calc ∫ x, P x ∂μ ≤ ∫ x, Real.exp κ * (Real.exp (ε * E x) * W x) ∂μ :=
        integral_mono hPi (hWE.const_mul _) hpt
    _ = Real.exp κ * ∫ x, Real.exp (ε * E x) * W x ∂μ := integral_const_mul _ _

/-- **A weight bounded below relative to an energy.** For `W ≥ 0` with `∫ W > 0`: if
    `exp (κ - ε E) W ≤ P` everywhere, then `exp (κ - ε ⟨E⟩) ∫ W ≤ ∫ P` with
    `⟨E⟩ = ∫ W E / ∫ W` (the tangent of the exponential at the mean). -/
theorem exp_mean_mul_integral_le_integral (μ : Measure Ξ) {W P E : Ξ → ℝ}
    (hW : ∀ x, 0 ≤ W x) (hWi : Integrable W μ) (hWE : Integrable (fun x ↦ W x * E x) μ)
    (hPi : Integrable P μ) (hm : 0 < ∫ x, W x ∂μ) {κ ε : ℝ}
    (h : ∀ x, Real.exp (κ - ε * E x) * W x ≤ P x) :
    Real.exp (κ - ε * ((∫ x, W x * E x ∂μ) / ∫ x, W x ∂μ)) * ∫ x, W x ∂μ ≤ ∫ x, P x ∂μ := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = κ - ε * ((∫ x, W x * E x ∂μ) / ∫ x, W x ∂μ) := ⟨_, rfl⟩
  rw [← ha]
  have hpt : ∀ x, Real.exp a * ((1 + κ - a) * W x - ε * (W x * E x)) ≤ P x := fun x ↦ by
    have h2 := Real.add_one_le_exp (κ - ε * E x - a)
    have h3 : Real.exp (κ - ε * E x) = Real.exp a * Real.exp (κ - ε * E x - a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : Real.exp a * (1 + (κ - ε * E x - a)) ≤ Real.exp (κ - ε * E x) := by
      rw [h3]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos a).le
    calc Real.exp a * ((1 + κ - a) * W x - ε * (W x * E x))
        = Real.exp a * (1 + (κ - ε * E x - a)) * W x := by ring
      _ ≤ Real.exp (κ - ε * E x) * W x := mul_le_mul_of_nonneg_right h1 (hW x)
      _ ≤ P x := h x
  have hint : Integrable (fun x ↦ Real.exp a * ((1 + κ - a) * W x - ε * (W x * E x))) μ :=
    ((hWi.const_mul (1 + κ - a)).sub (hWE.const_mul ε)).const_mul _
  have hem : (∫ x, W x * E x ∂μ) / (∫ x, W x ∂μ) * ∫ x, W x ∂μ = ∫ x, W x * E x ∂μ :=
    div_mul_cancel₀ _ hm.ne'
  have hbr : (1 + κ - a) * ∫ x, W x ∂μ - ε * ∫ x, W x * E x ∂μ = ∫ x, W x ∂μ := by
    calc (1 + κ - a) * ∫ x, W x ∂μ - ε * ∫ x, W x * E x ∂μ
        = ∫ x, W x ∂μ + ε * ((∫ x, W x * E x ∂μ) / (∫ x, W x ∂μ) * ∫ x, W x ∂μ) -
            ε * ∫ x, W x * E x ∂μ := by
          rw [ha]
          ring
      _ = ∫ x, W x ∂μ := by
          rw [hem]
          ring
  have hval : ∫ x, Real.exp a * ((1 + κ - a) * W x - ε * (W x * E x)) ∂μ =
      Real.exp a * ∫ x, W x ∂μ := by
    rw [integral_const_mul, integral_sub (hWi.const_mul (1 + κ - a)) (hWE.const_mul ε),
      integral_const_mul, integral_const_mul, hbr]
  calc Real.exp a * ∫ x, W x ∂μ
      = ∫ x, Real.exp a * ((1 + κ - a) * W x - ε * (W x * E x)) ∂μ := hval.symm
    _ ≤ ∫ x, P x ∂μ := integral_mono hint hPi hpt

end Means

/-! ## Section 2. The two boxes -/

section TwoBoxes

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the comparison as an identity.** Let the totals of the two boxes of the side
    `N` at `y` be the integrals of `W_h, W_f` and those of the side `2N` at `y'` the integrals
    of `W_h ρ_h`, `W_f ρ_f`. Then the comparison of the side `2N` at `y'` is the comparison of
    the side `N` at `y` plus twice the logarithm of the mean of `ρ_h` with the weight `W_h`
    less the logarithm of the mean of `ρ_f` with the weight `W_f`. -/
theorem comparison_step_eq {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N))) :
    swapDefect4D G s y' (2 * N) = swapDefect4D G s y N +
      (2 * Real.log ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) -
        Real.log ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf)) := by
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
  have e1 := swapDefect4D_eq_logs (G := G) s hy' (2 * N)
  have e2 := swapDefect4D_eq_logs (G := G) s hy N
  rw [← hIh, ← hIf] at e1
  rw [← h1h, ← h1f] at e2
  rw [Real.log_div pIh.ne' pmh.ne', Real.log_div pIf.ne' pmf.ne']
  linarith

/-- **The step of the comparison with Jensen's inequality on the full box alone.** With the
    weights and the functions of `comparison_step_eq`, `W_f ≥ 0` and `ρ_f > 0`: the comparison
    of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus twice the
    logarithm of the mean of `ρ_h` less the mean of `log ρ_f`, both with the weights of the
    side `N`. -/
theorem comparison_step_le_of_log_mean_sub_mean_of_log {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWf : ∀ V, 0 ≤ Wf V) (hρf : ∀ V, 0 < ρf V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hLf : Integrable (fun V ↦ Wf V * Real.log (ρf V)) μf) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * Real.log ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) -
        (∫ V, Wf V * Real.log (ρf V) ∂μf) / ∫ V, Wf V ∂μf) := by
  have pmf : 0 < ∫ V, Wf V ∂μf := by
    rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D N)
  have pIf : 0 < ∫ V, Wf V * ρf V ∂μf := by
    rw [hIf]
    exact wilsonPartition4D_pos G hs y' (boxFull4D (2 * N))
  have h := comparison_step_eq hs hy hy' N μh μf h1h h1f hIh hIf
  have h2 := integral_mul_log_le μf hWf hρf pmf pIf hLf
  have h2' : (∫ V, Wf V * Real.log (ρf V) ∂μf) / ∫ V, Wf V ∂μf ≤
      Real.log ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) := by
    rw [div_le_iff₀ pmf, mul_comm]
    exact h2
  linarith

/-- **The step of the comparison with Jensen's inequality on the half box alone.** With the
    weights and the functions of `comparison_step_eq`, `W_h ≥ 0` and `ρ_h > 0`: the comparison
    of the side `2N` at `y'` is at least the comparison of the side `N` at `y` plus twice the
    mean of `log ρ_h` less the logarithm of the mean of `ρ_f`, both with the weights of the
    side `N`. -/
theorem comparison_step_ge_of_mean_of_log_sub_log_mean {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hρh : ∀ V, 0 < ρh V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hLh : Integrable (fun V ↦ Wh V * Real.log (ρh V)) μh) :
    swapDefect4D G s y N +
        (2 * ((∫ V, Wh V * Real.log (ρh V) ∂μh) / ∫ V, Wh V ∂μh) -
          Real.log ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf)) ≤
      swapDefect4D G s y' (2 * N) := by
  have pmh : 0 < ∫ V, Wh V ∂μh := by
    rw [h1h]
    exact wilsonPartition4D_pos G hs y (boxHalf4D N)
  have pIh : 0 < ∫ V, Wh V * ρh V ∂μh := by
    rw [hIh]
    exact wilsonPartition4D_pos G hs y' (boxHalf4D (2 * N))
  have h := comparison_step_eq hs hy hy' N μh μf h1h h1f hIh hIf
  have h2 := integral_mul_log_le μh hWh hρh pmh pIh hLh
  have h2' : (∫ V, Wh V * Real.log (ρh V) ∂μh) / ∫ V, Wh V ∂μh ≤
      Real.log ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) := by
    rw [div_le_iff₀ pmh, mul_comm]
    exact h2
  linarith

/-- **The step of the comparison from two one-sided bounds between the weights, every mean
    with the weights of the side `N`.** Let the totals of the two boxes of the side `N` at `y`
    be the integrals of `W_h, W_f`, `W_f ≥ 0`, and those of the side `2N` at `y'` the integrals
    of `P_h, P_f`. If `P_h ≤ exp (κ_h + ε_h E_h) W_h` and `exp (κ_f - ε_f E_f) W_f ≤ P_f`
    everywhere, then the comparison of the side `2N` at `y'` is at most the comparison of the
    side `N` at `y` plus `2 κ_h - κ_f + 2 log ⟨exp (ε_h E_h)⟩ + ε_f ⟨E_f⟩`, the two means taken
    with `W_h` and with `W_f`. -/
theorem comparison_step_le_of_weight_bounds {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh Ph Eh : Ξh → ℝ} {Wf Pf Ef : Ξf → ℝ}
    (hWf : ∀ V, 0 ≤ Wf V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Ph V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Pf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    {κh κf εh εf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + εh * Eh V) * Wh V)
    (hlo : ∀ V, Real.exp (κf - εf * Ef V) * Wf V ≤ Pf V)
    (hWEh : Integrable (fun V ↦ Real.exp (εh * Eh V) * Wh V) μh)
    (hWEf : Integrable (fun V ↦ Wf V * Ef V) μf) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (εh * Eh V) * Wh V ∂μh) / ∫ V, Wh V ∂μh) +
        εf * ((∫ V, Wf V * Ef V ∂μf) / ∫ V, Wf V ∂μf)) := by
  have pmh : 0 < ∫ V, Wh V ∂μh := by
    rw [h1h]
    exact wilsonPartition4D_pos G hs y (boxHalf4D N)
  have pmf : 0 < ∫ V, Wf V ∂μf := by
    rw [h1f]
    exact wilsonPartition4D_pos G hs y (boxFull4D N)
  have pIh : 0 < ∫ V, Ph V ∂μh := by
    rw [hIh]
    exact wilsonPartition4D_pos G hs y' (boxHalf4D (2 * N))
  have pIf : 0 < ∫ V, Pf V ∂μf := by
    rw [hIf]
    exact wilsonPartition4D_pos G hs y' (boxFull4D (2 * N))
  have hup' := integral_le_exp_mul_integral_exp_mul μh (integrable_of_zero_lt_integral pIh)
    hWEh hup
  have pJ : 0 < ∫ V, Real.exp (εh * Eh V) * Wh V ∂μh := by
    by_contra hneg
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos κh).le (not_lt.mp hneg)
    linarith
  have hlogh : Real.log (∫ V, Ph V ∂μh) ≤
      κh + Real.log (∫ V, Real.exp (εh * Eh V) * Wh V ∂μh) := by
    calc Real.log (∫ V, Ph V ∂μh)
        ≤ Real.log (Real.exp κh * ∫ V, Real.exp (εh * Eh V) * Wh V ∂μh) :=
          Real.log_le_log pIh hup'
      _ = κh + Real.log (∫ V, Real.exp (εh * Eh V) * Wh V ∂μh) := by
          rw [Real.log_mul (Real.exp_pos κh).ne' pJ.ne', Real.log_exp]
  have hlo' := exp_mean_mul_integral_le_integral μf hWf (integrable_of_zero_lt_integral pmf)
    hWEf (integrable_of_zero_lt_integral pIf) pmf hlo
  have hlogf : κf - εf * ((∫ V, Wf V * Ef V ∂μf) / ∫ V, Wf V ∂μf) +
      Real.log (∫ V, Wf V ∂μf) ≤ Real.log (∫ V, Pf V ∂μf) := by
    calc κf - εf * ((∫ V, Wf V * Ef V ∂μf) / ∫ V, Wf V ∂μf) + Real.log (∫ V, Wf V ∂μf)
        = Real.log (Real.exp (κf - εf * ((∫ V, Wf V * Ef V ∂μf) / ∫ V, Wf V ∂μf)) *
            ∫ V, Wf V ∂μf) := by
          rw [Real.log_mul (Real.exp_pos _).ne' pmf.ne', Real.log_exp]
      _ ≤ Real.log (∫ V, Pf V ∂μf) :=
          Real.log_le_log (mul_pos (Real.exp_pos _) pmf) hlo'
  have e1 := swapDefect4D_eq_logs (G := G) s hy' (2 * N)
  have e2 := swapDefect4D_eq_logs (G := G) s hy N
  rw [← hIh, ← hIf] at e1
  rw [← h1h, ← h1f] at e2
  rw [Real.log_div pJ.ne' pmh.ne']
  linarith

end TwoBoxes

/-! ## Section 3. The coarse weights after further common kernels -/

section Kernels

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **The four totals read on the coarser configurations.** For continuous kernels `K_h, K_f`
    of unit integral from the two boxes of the side `2N` to those of the side `N`, continuous
    kernels `Q_h, Q_f` of unit integral from the two boxes of the side `N` to two coarser boxes,
    and `ρ_h, ρ_f` with `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ`
    on each coarser box: the integrals of `C = coarseBoltzmann4D G Q s y` are the totals of the
    side `N` at `y`, and the integrals of `C ρ` are the totals of the side `2N` at `y'`. -/
theorem totals_of_common_kernel {s : G → ℝ} (hs : Continuous s) (y y' : ℝ) (N : ℕ)
    [NeZero N] {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V) :
    (∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
        wilsonPartition4D G s y (boxHalf4D N)) ∧
      (∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
        wilsonPartition4D G s y (boxFull4D N)) ∧
      (∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) =
        wilsonPartition4D G s y' (boxHalf4D (2 * N))) ∧
      (∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf) =
        wilsonPartition4D G s y' (boxFull4D (2 * N))) := by
  refine ⟨wilsonPartition4D_soft_block_eq G hQh hQhn hs y,
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y, ?_, ?_⟩
  · rw [← wilsonPartition4D_soft_block_eq G hKh hKhn hs y',
      ← integral_pushWeight hQh hQhn
        (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρh V).symm)
  · rw [← wilsonPartition4D_soft_block_eq G hKf hKfn hs y',
      ← integral_pushWeight hQf hQfn
        (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρf V).symm)

/-- **The step of the comparison after further common kernels, as an identity.** With the
    kernels and the functions `ρ_h, ρ_f` of `totals_of_common_kernel` and
    `C = coarseBoltzmann4D G Q s y` on each coarser box: the comparison of the side `2N` at `y'`
    is the comparison of the side `N` at `y` plus twice the logarithm of the mean of `ρ_h` with
    the weight `C_h` less the logarithm of the mean of `ρ_f` with the weight `C_f`. -/
theorem comparison_step_eq_of_common_kernel {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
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
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V) :
    swapDefect4D G s y' (2 * N) = swapDefect4D G s y N +
      (2 * Real.log ((∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G s y (boxHalf4D N)) -
        Real.log ((∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  obtain ⟨h1h, h1f, hIh, hIf⟩ :=
    totals_of_common_kernel hs y y' N hKh hKhn hKf hKfn hQh hQhn hQf hQfn hρh hρf
  have h := comparison_step_eq hs hy hy' N (linkHaar4D G Mh) (linkHaar4D G Mf) h1h h1f hIh hIf
  rw [h1h, h1f] at h
  exact h

/-- **The step after further common kernels with Jensen's inequality on the full box alone.**
    With `Q_f ≥ 0` and `ρ_f > 0` continuous: the comparison of the side `2N` at `y'` is at most
    the comparison of the side `N` at `y` plus twice the logarithm of the mean of `ρ_h` less the
    mean of `log ρ_f`, both with the coarse weights of the side `N` at `y`. -/
theorem comparison_step_le_of_log_mean_of_common_kernel {s : G → ℝ} (hs : Continuous s)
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
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρfc : Continuous ρf) (hρf0 : ∀ V, 0 < ρf V)
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * Real.log ((∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G s y (boxHalf4D N)) -
        (∫ V, coarseBoltzmann4D G Qf s y V * Real.log (ρf V) ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N)) := by
  obtain ⟨h1h, h1f, hIh, hIf⟩ :=
    totals_of_common_kernel hs y y' N hKh hKhn hKf hKfn hQh hQhn hQf hQfn hρh hρf
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h := comparison_step_le_of_log_mean_sub_mean_of_log hs hy hy' N (linkHaar4D G Mh)
    (linkHaar4D G Mf) (coarseBoltzmann4D_nonneg hQf0 s y) hρf0 h1h h1f hIh hIf
    ((hCQf.mul (hρfc.log fun V ↦ (hρf0 V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [h1h, h1f] at h
  exact h

/-- **The step after further common kernels with Jensen's inequality on the half box alone.**
    With `Q_h ≥ 0` and `ρ_h > 0` continuous: the comparison of the side `2N` at `y'` is at least
    the comparison of the side `N` at `y` plus twice the mean of `log ρ_h` less the logarithm
    of the mean of `ρ_f`, both with the coarse weights of the side `N` at `y`. -/
theorem comparison_step_ge_of_log_mean_of_common_kernel {s : G → ℝ} (hs : Continuous s)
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
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1)
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρhc : Continuous ρh) (hρh0 : ∀ V, 0 < ρh V)
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V) :
    swapDefect4D G s y N +
        (2 * ((∫ V, coarseBoltzmann4D G Qh s y V * Real.log (ρh V) ∂(linkHaar4D G Mh)) /
              wilsonPartition4D G s y (boxHalf4D N)) -
          Real.log ((∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf)) /
              wilsonPartition4D G s y (boxFull4D N))) ≤
      swapDefect4D G s y' (2 * N) := by
  obtain ⟨h1h, h1f, hIh, hIf⟩ :=
    totals_of_common_kernel hs y y' N hKh hKhn hKf hKfn hQh hQhn hQf hQfn hρh hρf
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have h := comparison_step_ge_of_mean_of_log_sub_log_mean hs hy hy' N (linkHaar4D G Mh)
    (linkHaar4D G Mf) (coarseBoltzmann4D_nonneg hQh0 s y) hρh0 h1h h1f hIh hIf
    ((hCQh.mul (hρhc.log fun V ↦ (hρh0 V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [h1h, h1f] at h
  exact h

/-- **The step of the comparison with no further kernel, as an identity of two Yang-Mills
    means.** For continuous block kernels of unit integral from the two boxes of the side `2N`
    to those of the side `N`: the comparison of the side `2N` at `y'` is the comparison of the
    side `N` at `y` plus twice the logarithm of the mean at `(y, N)` of the decoration of the
    half box less the logarithm of the mean at `(y, N)` of the decoration of the full box. It is
    `CovariantSoftBlockStep4D.swapDefect4D_decoration_eq` at the sides `2N` and `N`. -/
theorem comparison_step_eq_of_decoration {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) :
    swapDefect4D G s y' (2 * N) = swapDefect4D G s y N +
      (2 * Real.log (ymExpect4D G s y (boxHalf4D N) (decoration G Kh s y' y)) -
        Real.log (ymExpect4D G s y (boxFull4D N) (decoration G Kf s y' y))) :=
  swapDefect4D_decoration_eq G hKh hKf hKhn hKfn hs hy' hy

/-- **The step of the comparison from relative bounds of the two coarse weights, with the
    logarithm of an exponential mean under the coarse weight of the side `N`.** With the
    kernels as before, `Q_f ≥ 0`, `P = pushWeight Q (coarseBoltzmann4D G K s y')` and
    `C = coarseBoltzmann4D G Q s y` on each coarser box, and continuous energies `E_h, E_f`: if
    `P_h ≤ exp (κ_h + ε_h E_h) C_h` at every configuration of the coarser half box and
    `exp (κ_f - ε_f E_f) C_f ≤ P_f` at every configuration of the coarser full box, then the
    comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 log ⟨exp (ε_h E_h)⟩ + ε_f ⟨E_f⟩`, the two means taken with `C_h` and with
    `C_f`. No sign of `C_h`, `P_h`, `K_h` or `Q_h` is asked. -/
theorem comparison_step_le_of_relative_bounds_and_exp_moment {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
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
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (εh * Eh V) * coarseBoltzmann4D G Qh s y V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y (boxHalf4D N)) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have hCKh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCKf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hIh : ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [integral_pushWeight hQh hQhn hCKh]
    exact wilsonPartition4D_soft_block_eq G hKh hKhn hs y'
  have hIf : ∫ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)) := by
    rw [integral_pushWeight hQf hQfn hCKf]
    exact wilsonPartition4D_soft_block_eq G hKf hKfn hs y'
  have h := comparison_step_le_of_weight_bounds hs hy hy' N (linkHaar4D G Mh)
    (linkHaar4D G Mf) (coarseBoltzmann4D_nonneg hQf0 s y) h1h h1f hIh hIf hup hlo
    (((Real.continuous_exp.comp (continuous_const.mul hEhc)).mul
      hCQh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hCQf.mul hEfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [h1h, h1f] at h
  exact h

/-- **The step of the comparison with one bulk constant, with the logarithm of an exponential
    mean under the coarse weight of the side `N`.** With one constant `k` for a site and `v`
    sites in the coarser half box, `κ_h = k v + ε_h v` and `κ_f = 2 k v - 2 ε_f v`, the loss of
    `comparison_step_le_of_relative_bounds_and_exp_moment` is
    `2 ε_h v + 2 ε_f v + 2 log ⟨exp (ε_h E_h)⟩ + ε_f ⟨E_f⟩`. -/
theorem comparison_step_le_of_one_bulk_constant_and_exp_moment {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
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
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {k v εh εf : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (k * v + εh * v + εh * Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (2 * (k * v) - 2 * (εf * v) - εf * Ef V) *
      coarseBoltzmann4D G Qf s y V ≤ pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * (εh * v) + 2 * (εf * v) +
        2 * Real.log ((∫ V, Real.exp (εh * Eh V) * coarseBoltzmann4D G Qh s y V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y (boxHalf4D N)) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have h := comparison_step_le_of_relative_bounds_and_exp_moment hs hy hy' N hKh hKhn hKf
    hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc (κh := k * v + εh * v)
    (κf := 2 * (k * v) - 2 * (εf * v)) hup hlo
  linarith

end Kernels

end

end Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
