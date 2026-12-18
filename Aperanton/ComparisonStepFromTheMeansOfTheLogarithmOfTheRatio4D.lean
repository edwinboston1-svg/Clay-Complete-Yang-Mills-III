/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
import Aperanton.ComparisonStepAfterACommonBlockKernel4D

/-!
# The step of the comparison from two means of the logarithm of the ratio

Namespace `Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D`.

Let the totals of the two boxes of the side `N` at `y` be the integrals of two weights
`W_h, W_f ≥ 0`, and the totals of the two boxes of the side `2N` at `y'` the integrals of
`W_h ρ_h`, `W_f ρ_f` with `ρ_h, ρ_f > 0`. The logarithm is concave, so

    log (∫ W_f ρ_f / ∫ W_f) ≥ ∫ W_f log ρ_f / ∫ W_f,
    log (∫ W_h ρ_h / ∫ W_h) ≤ ∫ W_h ρ_h log ρ_h / ∫ W_h ρ_h.

The first is the mean of `log ρ_f` with the weight of the side `N`; the second is the mean of
`log ρ_h` with the weight of the side `2N`. The step of the comparison follows with no bound of
the ratio at single configurations and no cut-off.

* `log_le_log_add_div_sub_one`: `log x ≤ log c + x / c - 1` for `x, c > 0`.
* `integral_mul_log_le`: `∫ W log ρ ≤ (∫ W) log (∫ W ρ / ∫ W)`.
* `mul_log_le_integral_mul_mul_log`: `(∫ W ρ) log (∫ W ρ / ∫ W) ≤ ∫ W ρ log ρ`.
* `two_mul_log_mean_sub_log_mean_le`: the two together, for two measure spaces.
* `comparison_step_le_of_means_of_log`:
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N +
    (2 (∫ W_h ρ_h log ρ_h / ∫ W_h ρ_h) - ∫ W_f log ρ_f / ∫ W_f)`.
* `comparison_step_le_of_means_of_log_decoration`: for continuous block kernels of unit
  integral from the two boxes of the side `2N` to those of the side `N` with positive
  decorations: the loss of the step is at most twice the mean of the logarithm of the
  decoration of the half box, taken with the coarse weight of the side `2N` at `y'`, less the
  mean of the logarithm of the decoration of the full box, taken with Wilson's weight at `y`.
* `comparison_step_le_of_means_of_log_of_common_kernel`: the same after further block kernels
  `Q_h, Q_f ≥ 0` of unit integral from the two boxes of the side `N` to two coarser boxes, for
  continuous ratios `ρ_h, ρ_f > 0` of the two coarse weights,
  `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ`: the loss of the
  step is at most twice the mean of `log ρ_h` with the weight of the side `2N` at `y'` on the
  coarser half box, less the mean of `log ρ_f` with the weight of the side `N` at `y` on the
  coarser full box.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D

noncomputable section

/-- `log x ≤ log c + x / c - 1` for `x, c > 0`. -/
theorem log_le_log_add_div_sub_one {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ Real.log c + x / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

/-! ## Section 1. Two means of a logarithm -/

section Means

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **The mean of the logarithm is at most the logarithm of the mean.**
    `∫ W log ρ ≤ (∫ W) log (∫ W ρ / ∫ W)` for `W ≥ 0`, `ρ > 0`. -/
theorem integral_mul_log_le (μ : Measure Ξ) {W ρ : Ξ → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hρ : ∀ x, 0 < ρ x) (hm : 0 < ∫ x, W x ∂μ) (hI : 0 < ∫ x, W x * ρ x ∂μ)
    (hL : Integrable (fun x ↦ W x * Real.log (ρ x)) μ) :
    ∫ x, W x * Real.log (ρ x) ∂μ ≤
      (∫ x, W x ∂μ) * Real.log ((∫ x, W x * ρ x ∂μ) / ∫ x, W x ∂μ) := by
  have hiW : Integrable W μ := integrable_of_zero_lt_integral hm
  have hiI : Integrable (fun x ↦ W x * ρ x) μ := integrable_of_zero_lt_integral hI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (∫ x, W x * ρ x ∂μ) / ∫ x, W x ∂μ := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha]
    exact div_pos hI hm
  have hIa : (∫ x, W x * ρ x ∂μ) / a = ∫ x, W x ∂μ := by
    rw [ha, div_div_eq_mul_div, mul_div_cancel_left₀ _ hI.ne']
  rw [← ha]
  have hpt : ∀ x, W x * Real.log (ρ x) ≤ (Real.log a - 1) * W x + W x * ρ x / a := by
    intro x
    have h := mul_le_mul_of_nonneg_left (log_le_log_add_div_sub_one (hρ x) hapos) (hW x)
    calc W x * Real.log (ρ x) ≤ W x * (Real.log a + ρ x / a - 1) := h
      _ = (Real.log a - 1) * W x + W x * ρ x / a := by ring
  calc ∫ x, W x * Real.log (ρ x) ∂μ
      ≤ ∫ x, ((Real.log a - 1) * W x + W x * ρ x / a) ∂μ :=
        integral_mono hL ((hiW.const_mul _).add (hiI.div_const a)) hpt
    _ = (Real.log a - 1) * ∫ x, W x ∂μ + (∫ x, W x * ρ x ∂μ) / a := by
        rw [integral_add (hiW.const_mul _) (hiI.div_const a), integral_const_mul,
          integral_div]
    _ = (∫ x, W x ∂μ) * Real.log a := by
        rw [hIa]
        ring

/-- **The logarithm of the mean is at most the mean of the logarithm with the weight
    `W ρ`.** `(∫ W ρ) log (∫ W ρ / ∫ W) ≤ ∫ W ρ log ρ` for `W ≥ 0`, `ρ > 0`. -/
theorem mul_log_le_integral_mul_mul_log (μ : Measure Ξ) {W ρ : Ξ → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hρ : ∀ x, 0 < ρ x) (hm : 0 < ∫ x, W x ∂μ) (hI : 0 < ∫ x, W x * ρ x ∂μ)
    (hL : Integrable (fun x ↦ W x * ρ x * Real.log (ρ x)) μ) :
    (∫ x, W x * ρ x ∂μ) * Real.log ((∫ x, W x * ρ x ∂μ) / ∫ x, W x ∂μ) ≤
      ∫ x, W x * ρ x * Real.log (ρ x) ∂μ := by
  have hiW : Integrable W μ := integrable_of_zero_lt_integral hm
  have hiI : Integrable (fun x ↦ W x * ρ x) μ := integrable_of_zero_lt_integral hI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (∫ x, W x * ρ x ∂μ) / ∫ x, W x ∂μ := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha]
    exact div_pos hI hm
  have ham : a * ∫ x, W x ∂μ = ∫ x, W x * ρ x ∂μ := by
    rw [ha, mul_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']
  rw [← ha]
  have hpt : ∀ x, (Real.log a + 1) * (W x * ρ x) - a * W x ≤
      W x * ρ x * Real.log (ρ x) := by
    intro x
    have hρ0 : ρ x ≠ 0 := (hρ x).ne'
    have h := mul_le_mul_of_nonneg_left (log_le_log_add_div_sub_one hapos (hρ x))
      (mul_nonneg (hW x) (hρ x).le)
    have h1 : W x * ρ x * (a / ρ x) = a * W x := by
      rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hρ0, mul_comm]
    have e : W x * ρ x * (Real.log (ρ x) + a / ρ x - 1) =
        W x * ρ x * Real.log (ρ x) + a * W x - W x * ρ x := by
      rw [mul_sub, mul_add, h1, mul_one]
    rw [e] at h
    linarith
  calc (∫ x, W x * ρ x ∂μ) * Real.log a
      = (Real.log a + 1) * ∫ x, W x * ρ x ∂μ - a * ∫ x, W x ∂μ := by
        rw [ham]
        ring
    _ = ∫ x, ((Real.log a + 1) * (W x * ρ x) - a * W x) ∂μ := by
        rw [integral_sub (hiI.const_mul _) (hiW.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ ∫ x, W x * ρ x * Real.log (ρ x) ∂μ :=
        integral_mono ((hiI.const_mul _).sub (hiW.const_mul _)) hL hpt

end Means

/-! ## Section 2. The two boxes -/

section TwoBoxes

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

/-- **Twice the logarithm of the mean on the half box less the logarithm of the mean on the
    full box.** -/
theorem two_mul_log_mean_sub_log_mean_le (μh : Measure Ξh) (μf : Measure Ξf)
    {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V) (hρh : ∀ V, 0 < ρh V) (hρf : ∀ V, 0 < ρf V)
    (hmh : 0 < ∫ V, Wh V ∂μh) (hmf : 0 < ∫ V, Wf V ∂μf)
    (hIh : 0 < ∫ V, Wh V * ρh V ∂μh) (hIf : 0 < ∫ V, Wf V * ρf V ∂μf)
    (hLh : Integrable (fun V ↦ Wh V * ρh V * Real.log (ρh V)) μh)
    (hLf : Integrable (fun V ↦ Wf V * Real.log (ρf V)) μf) :
    2 * Real.log ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) -
        Real.log ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) ≤
      2 * ((∫ V, Wh V * ρh V * Real.log (ρh V) ∂μh) / ∫ V, Wh V * ρh V ∂μh) -
        (∫ V, Wf V * Real.log (ρf V) ∂μf) / ∫ V, Wf V ∂μf := by
  have h1 := mul_log_le_integral_mul_mul_log μh hWh hρh hmh hIh hLh
  have h2 := integral_mul_log_le μf hWf hρf hmf hIf hLf
  have h1' : Real.log ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ≤
      (∫ V, Wh V * ρh V * Real.log (ρh V) ∂μh) / ∫ V, Wh V * ρh V ∂μh := by
    rw [le_div_iff₀ hIh, mul_comm]
    exact h1
  have h2' : (∫ V, Wf V * Real.log (ρf V) ∂μf) / ∫ V, Wf V ∂μf ≤
      Real.log ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) := by
    rw [div_le_iff₀ hmf, mul_comm]
    exact h2
  linarith

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the comparison from two means of the logarithm of the ratio.** Let the
    totals of the two boxes of the side `N` at `y` be the integrals of `W_h, W_f ≥ 0` and those
    of the side `2N` at `y'` the integrals of `W_h ρ_h`, `W_f ρ_f`, with `ρ_h, ρ_f > 0`. Then
    the comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y`
    plus twice the mean of `log ρ_h` with the weight `W_h ρ_h` less the mean of `log ρ_f` with
    the weight `W_f`. -/
theorem comparison_step_le_of_means_of_log {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V) (hρh : ∀ V, 0 < ρh V) (hρf : ∀ V, 0 < ρf V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hLh : Integrable (fun V ↦ Wh V * ρh V * Real.log (ρh V)) μh)
    (hLf : Integrable (fun V ↦ Wf V * Real.log (ρf V)) μf) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * ((∫ V, Wh V * ρh V * Real.log (ρh V) ∂μh) / ∫ V, Wh V * ρh V ∂μh) -
        (∫ V, Wf V * Real.log (ρf V) ∂μf) / ∫ V, Wf V ∂μf) := by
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
  have h := two_mul_log_mean_sub_log_mean_le μh μf hWh hWf hρh hρf pmh pmf pIh pIf hLh hLf
  rw [Real.log_div pIh.ne' pmh.ne', Real.log_div pIf.ne' pmf.ne'] at h
  have e1 := swapDefect4D_eq_logs (G := G) s hy' (2 * N)
  have e2 := swapDefect4D_eq_logs (G := G) s hy N
  rw [← hIh, ← hIf] at e1
  rw [← h1h, ← h1f] at e2
  linarith

/-- **The step of the comparison from the means of the logarithm of the decoration.** For
    continuous block kernels of unit integral from the two boxes of the side `2N` to those of
    the side `N` whose decorations are positive: the comparison of the side `2N` at `y'` is at
    most the comparison of the side `N` at `y` plus twice the mean of the logarithm of the
    decoration of the half box, taken with the coarse weight of the side `2N` at `y'`, less the
    mean of the logarithm of the decoration of the full box, taken with Wilson's weight at
    `y`. -/
theorem comparison_step_le_of_means_of_log_decoration {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    (hposh : ∀ V, 0 < decoration G Kh s y' y V)
    (hposf : ∀ V, 0 < decoration G Kf s y' y V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * ((∫ V, coarseBoltzmann4D G Kh s y' V * Real.log (decoration G Kh s y' y V)
              ∂(linkHaar4D G (boxHalf4D N))) /
            wilsonPartition4D G s y' (boxHalf4D (2 * N))) -
        (∫ V, wilsonBoltzmann4D s y V * Real.log (decoration G Kf s y' y V)
              ∂(linkHaar4D G (boxFull4D N))) /
            wilsonPartition4D G s y (boxFull4D N)) := by
  have hcWh : Continuous (wilsonBoltzmann4D s y : (Link4D (boxHalf4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hcWf : Continuous (wilsonBoltzmann4D s y : (Link4D (boxFull4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hdh : Continuous (decoration G Kh s y' y) :=
    (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y').div hcWh
      fun V ↦ (wilsonBoltzmann4D_pos s y V).ne'
  have hdf : Continuous (decoration G Kf s y' y) :=
    (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y').div hcWf
      fun V ↦ (wilsonBoltzmann4D_pos s y V).ne'
  have hLh : Integrable (fun V ↦ wilsonBoltzmann4D s y V * decoration G Kh s y' y V *
      Real.log (decoration G Kh s y' y V)) (linkHaar4D G (boxHalf4D N)) :=
    ((hcWh.mul hdh).mul (hdh.log fun V ↦ (hposh V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLf : Integrable (fun V ↦ wilsonBoltzmann4D s y V *
      Real.log (decoration G Kf s y' y V)) (linkHaar4D G (boxFull4D N)) :=
    (hcWf.mul (hdf.log fun V ↦ (hposf V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := comparison_step_le_of_means_of_log hs hy hy' N (linkHaar4D G (boxHalf4D N))
    (linkHaar4D G (boxFull4D N))
    (fun V ↦ (wilsonBoltzmann4D_pos s y V).le) (fun V ↦ (wilsonBoltzmann4D_pos s y V).le)
    hposh hposf rfl rfl (integral_wilson_mul_decoration hKh hKhn hs y' y)
    (integral_wilson_mul_decoration hKf hKfn hs y' y) hLh hLf
  have e1 : ∫ V, wilsonBoltzmann4D s y V * decoration G Kh s y' y V *
        Real.log (decoration G Kh s y' y V) ∂(linkHaar4D G (boxHalf4D N)) =
      ∫ V, coarseBoltzmann4D G Kh s y' V * Real.log (decoration G Kh s y' y V)
        ∂(linkHaar4D G (boxHalf4D N)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change wilsonBoltzmann4D s y V * decoration G Kh s y' y V *
          Real.log (decoration G Kh s y' y V) =
        coarseBoltzmann4D G Kh s y' V * Real.log (decoration G Kh s y' y V)
      rw [wilson_mul_decoration])
  have e3 : ∫ V, wilsonBoltzmann4D s y V * decoration G Kh s y' y V
        ∂(linkHaar4D G (boxHalf4D N)) = wilsonPartition4D G s y' (boxHalf4D (2 * N)) :=
    integral_wilson_mul_decoration hKh hKhn hs y' y
  rw [← e1, ← e3]
  exact h

/-- **The step of the comparison from the means of the logarithm of the ratio of the two
    coarse weights.** Let `K_h, K_f` be continuous block kernels of unit integral from the two
    boxes of the side `2N` to those of the side `N`, `Q_h, Q_f ≥ 0` continuous kernels of unit
    integral from the two boxes of the side `N` to two coarser boxes, and `ρ_h, ρ_f > 0`
    continuous with `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ`
    on each coarser box. Then the comparison of the side `2N` at `y'` is at most the comparison
    of the side `N` at `y` plus twice the mean of `log ρ_h` with the coarse weight of the side
    `2N` at `y'`, less the mean of `log ρ_f` with the coarse weight of the side `N` at `y`. -/
theorem comparison_step_le_of_means_of_log_of_common_kernel {s : G → ℝ} (hs : Continuous s)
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
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρhc : Continuous ρh) (hρfc : Continuous ρf)
    (hρh0 : ∀ V, 0 < ρh V) (hρf0 : ∀ V, 0 < ρf V)
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * ((∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Real.log (ρh V)
              ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G s y' (boxHalf4D (2 * N))) -
        (∫ V, coarseBoltzmann4D G Qf s y V * Real.log (ρf V) ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N)) := by
  have hCKh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCKf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have hIh : ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKh hKhn hs y', ← integral_pushWeight hQh hQhn hCKh]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρh V).symm)
  have hIf : ∫ V, coarseBoltzmann4D G Qf s y V * ρf V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)) := by
    rw [← wilsonPartition4D_soft_block_eq G hKf hKfn hs y', ← integral_pushWeight hQf hQfn hCKf]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (hρf V).symm)
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hLh : Integrable (fun V ↦ coarseBoltzmann4D G Qh s y V * ρh V * Real.log (ρh V))
      (linkHaar4D G Mh) :=
    ((hCQh.mul hρhc).mul (hρhc.log fun V ↦ (hρh0 V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLf : Integrable (fun V ↦ coarseBoltzmann4D G Qf s y V * Real.log (ρf V))
      (linkHaar4D G Mf) :=
    (hCQf.mul (hρfc.log fun V ↦ (hρf0 V).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := comparison_step_le_of_means_of_log hs hy hy' N (linkHaar4D G Mh)
    (linkHaar4D G Mf) (coarseBoltzmann4D_nonneg hQh0 s y) (coarseBoltzmann4D_nonneg hQf0 s y)
    hρh0 hρf0 (wilsonPartition4D_soft_block_eq G hQh hQhn hs y) h1f hIh hIf hLh hLf
  have e1 : ∫ V, coarseBoltzmann4D G Qh s y V * ρh V * Real.log (ρh V) ∂(linkHaar4D G Mh) =
      ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Real.log (ρh V)
        ∂(linkHaar4D G Mh) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change coarseBoltzmann4D G Qh s y V * ρh V * Real.log (ρh V) =
        pushWeight Qh (coarseBoltzmann4D G Kh s y') V * Real.log (ρh V)
      rw [hρh V])
  rw [← e1, ← hIh, ← h1f]
  exact h

end TwoBoxes

end

end Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
