/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

/-!
# The step of the comparison from the means of the stepped weight over the block fields

Namespace `Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D`.

The comparison of the side `L` at a coupling `β ≥ 0` is `2 log Z(β; half box) - log Z(β; full
box)` (`swapDefect4D`, `swapDefect4D_eq_logs`). On a space of block fields of each of the two
boxes of the side `N` let `W ≥ 0` be a weight whose integral is the total of the box at `y`,
and `ρ` a function such that the integral of `W ρ` is the total of the box of the side `2 N`
at `y'`: `ρ` is the factor by which the stepped lattice changes the weight of a block field.
A map `lift` carries a block field of the half box to a block field of the full box.

* `integrable_of_zero_lt_integral`: a real function with a positive integral is integrable.
* `weighted_integral_le_of_le`, `le_weighted_integral_of_le`: for an integrable weight
  `W ≥ 0`, `f ≤ c` gives `∫ W f ≤ c ∫ W`, and `c ≤ f` gives `c ∫ W ≤ ∫ W f`.
* `sq_mean_le_exp_mul_mean`: if `ρ_h V ^ 2 ≤ exp ω * ρ_f (lift V)` and
  `ρ_f (lift V) ≤ exp o * ρ_f V'` for every block field `V` of the half box and every block
  field `V'` of the full box, then
  `(∫ W_h ρ_h / ∫ W_h) ^ 2 ≤ exp (ω + o) * (∫ W_f ρ_f / ∫ W_f)`.
* `mean_le_exp_mul_sq_mean`: if `ρ_h > 0`, `ρ_f (lift V) ≤ exp ω * ρ_h V ^ 2` and
  `ρ_f V' ≤ exp o * ρ_f (lift V)` for every `V` and `V'`, then
  `∫ W_f ρ_f / ∫ W_f ≤ exp (o + ω) * (∫ W_h ρ_h / ∫ W_h) ^ 2`.
* `comparison_step_le_of_blockField_means`: under the hypotheses of the first,
  `swapDefect4D G s y' (2 N) ≤ swapDefect4D G s y N + (o + ω)`.
* `comparison_step_ge_of_blockField_means`: under the hypotheses of the second,
  `swapDefect4D G s y N - (o + ω) ≤ swapDefect4D G s y' (2 N)`.
* `abs_comparison_step_le_of_blockField_means`: under both,
  `|swapDefect4D G s y' (2 N) - swapDefect4D G s y N| ≤ o + ω`.
* `comparison_step_le_of_remainder`, `abs_comparison_step_le_of_remainder`: the same on the
  arrangements of the two boxes of the side `N`, with Wilson's weight at `y` for `W` and a
  remainder `R` for `ρ`: the total of each box of the side `2 N` at `y'` is the integral of
  Wilson's weight at `y` times `R` over the arrangements of the box of the side `N`.
* `comparison_step_le_of_remainder_of_sq`: when the remainder of the full box at the lift of
  an arrangement is the square of the remainder of the half box, the comparison rises by at
  most `o`.

The estimates use the remainder of the half box at an arrangement only against the remainder
of the full box at its lift, and the remainder of the full box only through the ratio of its
values at a lift and at any arrangement. The bulk of the logarithm of the remainder, which is
twice as large on the full box as on the half box, is carried by the lift.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

noncomputable section

/-! ## Section 1. Weighted integrals against a bound -/

section Weighted

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- A real function with a positive integral is integrable. -/
theorem integrable_of_zero_lt_integral {f : Ξ → ℝ} (h : 0 < ∫ x, f x ∂μ) :
    Integrable f μ := by
  by_contra hn
  rw [integral_undef hn] at h
  exact lt_irrefl _ h

/-- For an integrable weight `W ≥ 0` and `f ≤ c`: `∫ W f ≤ c ∫ W`. -/
theorem weighted_integral_le_of_le {W f : Ξ → ℝ} {c : ℝ} (hW : ∀ x, 0 ≤ W x)
    (hiW : Integrable W μ) (hiWf : Integrable (fun x ↦ W x * f x) μ) (h : ∀ x, f x ≤ c) :
    ∫ x, W x * f x ∂μ ≤ c * ∫ x, W x ∂μ :=
  calc ∫ x, W x * f x ∂μ ≤ ∫ x, W x * c ∂μ :=
        integral_mono hiWf (hiW.mul_const c) fun x ↦ mul_le_mul_of_nonneg_left (h x) (hW x)
    _ = (∫ x, W x ∂μ) * c := integral_mul_const c W
    _ = c * ∫ x, W x ∂μ := mul_comm _ _

/-- For an integrable weight `W ≥ 0` and `c ≤ f`: `c ∫ W ≤ ∫ W f`. -/
theorem le_weighted_integral_of_le {W f : Ξ → ℝ} {c : ℝ} (hW : ∀ x, 0 ≤ W x)
    (hiW : Integrable W μ) (hiWf : Integrable (fun x ↦ W x * f x) μ) (h : ∀ x, c ≤ f x) :
    c * ∫ x, W x ∂μ ≤ ∫ x, W x * f x ∂μ :=
  calc c * ∫ x, W x ∂μ = (∫ x, W x ∂μ) * c := mul_comm _ _
    _ = ∫ x, W x * c ∂μ := (integral_mul_const c W).symm
    _ ≤ ∫ x, W x * f x ∂μ :=
        integral_mono (hiW.mul_const c) hiWf fun x ↦ mul_le_mul_of_nonneg_left (h x) (hW x)

end Weighted

/-! ## Section 2. The two means -/

section Means

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

/-- **The square of the mean on the half box against the mean on the full box.** If
    `ρ_h V ^ 2 ≤ exp ω * ρ_f (lift V)` and `ρ_f (lift V) ≤ exp o * ρ_f V'` for every `V` and
    `V'`, the square of the mean of `ρ_h` is at most `exp (ω + o)` times the mean of `ρ_f`. -/
theorem sq_mean_le_exp_mul_mean (μh : Measure Ξh) (μf : Measure Ξf)
    {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V)
    (hmh : 0 < ∫ V, Wh V ∂μh) (hmf : 0 < ∫ V, Wf V ∂μf)
    (hIh : 0 < ∫ V, Wh V * ρh V ∂μh) (hIf : 0 < ∫ V, Wf V * ρf V ∂μf)
    (lift : Ξh → Ξf) {o ω : ℝ}
    (hlo : ∀ V : Ξh, ρh V ^ 2 ≤ Real.exp ω * ρf (lift V))
    (hosc : ∀ (V : Ξh) (V' : Ξf), ρf (lift V) ≤ Real.exp o * ρf V') :
    ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 ≤
      Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) := by
  have hiWh : Integrable Wh μh := integrable_of_zero_lt_integral hmh
  have hiWf : Integrable Wf μf := integrable_of_zero_lt_integral hmf
  have hiIh : Integrable (fun V ↦ Wh V * ρh V) μh := integrable_of_zero_lt_integral hIh
  have hiIf : Integrable (fun V ↦ Wf V * ρf V) μf := integrable_of_zero_lt_integral hIf
  have hK0 : 0 ≤ Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hIf.le hmf.le)
  have hpt : ∀ V : Ξh, ρh V ≤
      Real.sqrt (Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf)) := by
    intro V
    have h1 : ∀ V' : Ξf, ρh V ^ 2 ≤ Real.exp (ω + o) * ρf V' := fun V' ↦
      calc ρh V ^ 2 ≤ Real.exp ω * ρf (lift V) := hlo V
        _ ≤ Real.exp ω * (Real.exp o * ρf V') :=
            mul_le_mul_of_nonneg_left (hosc V V') (Real.exp_pos ω).le
        _ = Real.exp (ω + o) * ρf V' := by rw [Real.exp_add]; ring
    have hi3 : Integrable (fun V' ↦ Wf V' * (Real.exp (ω + o) * ρf V')) μf := by
      refine (hiIf.const_mul (Real.exp (ω + o))).congr (Filter.Eventually.of_forall fun V' ↦ ?_)
      change Real.exp (ω + o) * (Wf V' * ρf V') = Wf V' * (Real.exp (ω + o) * ρf V')
      ring
    have h2 : ρh V ^ 2 * ∫ V', Wf V' ∂μf ≤ Real.exp (ω + o) * ∫ V', Wf V' * ρf V' ∂μf :=
      calc ρh V ^ 2 * ∫ V', Wf V' ∂μf
          ≤ ∫ V', Wf V' * (Real.exp (ω + o) * ρf V') ∂μf :=
            le_weighted_integral_of_le hWf hiWf hi3 h1
        _ = ∫ V', Real.exp (ω + o) * (Wf V' * ρf V') ∂μf := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V' ↦ ?_)
            change Wf V' * (Real.exp (ω + o) * ρf V') = Real.exp (ω + o) * (Wf V' * ρf V')
            ring
        _ = Real.exp (ω + o) * ∫ V', Wf V' * ρf V' ∂μf := integral_const_mul _ _
    have h4 : ρh V ^ 2 ≤
        Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) := by
      rw [← mul_div_assoc, le_div_iff₀ hmf]
      exact h2
    exact (le_abs_self _).trans (Real.abs_le_sqrt h4)
  have hle : ∫ V, Wh V * ρh V ∂μh ≤
      Real.sqrt (Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf)) *
        ∫ V, Wh V ∂μh :=
    weighted_integral_le_of_le hWh hiWh hiIh hpt
  have hdiv : (∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh ≤
      Real.sqrt (Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf)) := by
    rw [div_le_iff₀ hmh]
    exact hle
  calc ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2
      ≤ Real.sqrt (Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hIh.le hmh.le) hdiv 2
    _ = Real.exp (ω + o) * ((∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf) := Real.sq_sqrt hK0

/-- **The mean on the full box against the square of the mean on the half box.** If
    `ρ_h > 0`, `ρ_f (lift V) ≤ exp ω * ρ_h V ^ 2` and `ρ_f V' ≤ exp o * ρ_f (lift V)` for every
    `V` and `V'`, the mean of `ρ_f` is at most `exp (o + ω)` times the square of the mean of
    `ρ_h`. -/
theorem mean_le_exp_mul_sq_mean (μh : Measure Ξh) (μf : Measure Ξf)
    {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V)
    (hmh : 0 < ∫ V, Wh V ∂μh) (hmf : 0 < ∫ V, Wf V ∂μf)
    (hIh : 0 < ∫ V, Wh V * ρh V ∂μh) (hIf : 0 < ∫ V, Wf V * ρf V ∂μf)
    (hρh : ∀ V, 0 < ρh V) (lift : Ξh → Ξf) {o ω : ℝ}
    (hup : ∀ V : Ξh, ρf (lift V) ≤ Real.exp ω * ρh V ^ 2)
    (hosc : ∀ (V : Ξh) (V' : Ξf), ρf V' ≤ Real.exp o * ρf (lift V)) :
    (∫ V, Wf V * ρf V ∂μf) / ∫ V, Wf V ∂μf ≤
      Real.exp (o + ω) * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 := by
  have hiWh : Integrable Wh μh := integrable_of_zero_lt_integral hmh
  have hiWf : Integrable Wf μf := integrable_of_zero_lt_integral hmf
  have hiIh : Integrable (fun V ↦ Wh V * ρh V) μh := integrable_of_zero_lt_integral hIh
  have hiIf : Integrable (fun V ↦ Wf V * ρf V) μf := integrable_of_zero_lt_integral hIf
  have hpt : ∀ V' : Ξf, ρf V' ≤
      Real.exp (o + ω) * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 := by
    intro V'
    have hq : ∀ V : Ξh, ρf V' * Real.exp (-(o + ω)) ≤ ρh V ^ 2 := fun V ↦ by
      have h1 : ρf V' ≤ Real.exp (o + ω) * ρh V ^ 2 :=
        calc ρf V' ≤ Real.exp o * ρf (lift V) := hosc V V'
          _ ≤ Real.exp o * (Real.exp ω * ρh V ^ 2) :=
              mul_le_mul_of_nonneg_left (hup V) (Real.exp_pos o).le
          _ = Real.exp (o + ω) * ρh V ^ 2 := by rw [Real.exp_add]; ring
      calc ρf V' * Real.exp (-(o + ω))
          ≤ Real.exp (o + ω) * ρh V ^ 2 * Real.exp (-(o + ω)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = ρh V ^ 2 := by
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hs : ∀ V : Ξh, Real.sqrt (ρf V' * Real.exp (-(o + ω))) ≤ ρh V := fun V ↦
      calc Real.sqrt (ρf V' * Real.exp (-(o + ω))) ≤ Real.sqrt (ρh V ^ 2) :=
            Real.sqrt_le_sqrt (hq V)
        _ = ρh V := Real.sqrt_sq (hρh V).le
    have h2 : Real.sqrt (ρf V' * Real.exp (-(o + ω))) * ∫ V, Wh V ∂μh ≤
        ∫ V, Wh V * ρh V ∂μh := le_weighted_integral_of_le hWh hiWh hiIh hs
    have h3 : Real.sqrt (ρf V' * Real.exp (-(o + ω))) ≤
        (∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh := by
      rw [le_div_iff₀ hmh]
      exact h2
    have h4 : ρf V' * Real.exp (-(o + ω)) ≤
        ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 := by
      rcases le_total 0 (ρf V' * Real.exp (-(o + ω))) with h0 | h0
      · calc ρf V' * Real.exp (-(o + ω))
            = Real.sqrt (ρf V' * Real.exp (-(o + ω))) ^ 2 := (Real.sq_sqrt h0).symm
          _ ≤ ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      · exact h0.trans (sq_nonneg _)
    calc ρf V' = ρf V' * Real.exp (-(o + ω)) * Real.exp (o + ω) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 * Real.exp (o + ω) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (o + ω) * ((∫ V, Wh V * ρh V ∂μh) / ∫ V, Wh V ∂μh) ^ 2 := mul_comm _ _
  rw [div_le_iff₀ hmf]
  exact weighted_integral_le_of_le hWf hiWf hiIf hpt

end Means

/-! ## Section 3. Logarithms -/

/-- From `(I_h / m_h) ^ 2 ≤ exp c * (I_f / m_f)`:
    `2 log I_h - log I_f ≤ 2 log m_h - log m_f + c`. -/
theorem two_mul_log_sub_log_le {Ih If mh mf c : ℝ} (hIh : 0 < Ih) (hIf : 0 < If)
    (hmh : 0 < mh) (hmf : 0 < mf) (h : (Ih / mh) ^ 2 ≤ Real.exp c * (If / mf)) :
    2 * Real.log Ih - Real.log If ≤ 2 * Real.log mh - Real.log mf + c := by
  have hah : 0 < Ih / mh := div_pos hIh hmh
  have haf : 0 < If / mf := div_pos hIf hmf
  have h1 : Real.log ((Ih / mh) ^ 2) ≤ Real.log (Real.exp c * (If / mf)) :=
    Real.log_le_log (pow_pos hah 2) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos c).ne' haf.ne', Real.log_exp,
    Real.log_div hIh.ne' hmh.ne', Real.log_div hIf.ne' hmf.ne'] at h1
  push_cast at h1
  linarith

/-- From `I_f / m_f ≤ exp c * (I_h / m_h) ^ 2`:
    `2 log m_h - log m_f - c ≤ 2 log I_h - log I_f`. -/
theorem two_mul_log_sub_log_ge {Ih If mh mf c : ℝ} (hIh : 0 < Ih) (hIf : 0 < If)
    (hmh : 0 < mh) (hmf : 0 < mf) (h : If / mf ≤ Real.exp c * (Ih / mh) ^ 2) :
    2 * Real.log mh - Real.log mf - c ≤ 2 * Real.log Ih - Real.log If := by
  have hah : 0 < Ih / mh := div_pos hIh hmh
  have haf : 0 < If / mf := div_pos hIf hmf
  have h1 : Real.log (If / mf) ≤ Real.log (Real.exp c * (Ih / mh) ^ 2) :=
    Real.log_le_log haf h
  rw [Real.log_mul (Real.exp_pos c).ne' (pow_pos hah 2).ne', Real.log_exp, Real.log_pow,
    Real.log_div hIh.ne' hmh.ne', Real.log_div hIf.ne' hmf.ne'] at h1
  push_cast at h1
  linarith

/-! ## Section 4. The comparison under one step -/

section Step

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ξh Ξf : Type*} [MeasurableSpace Ξh] [MeasurableSpace Ξf]

/-- **The comparison rises by at most `o + ω` under one step.** Weights `W_h, W_f ≥ 0` on two
    spaces of block fields integrate to the totals of the two boxes of the side `N` at `y`, and
    `W_h ρ_h`, `W_f ρ_f` to the totals of the two boxes of the side `2 N` at `y'`. If
    `ρ_h V ^ 2 ≤ exp ω * ρ_f (lift V)` and `ρ_f (lift V) ≤ exp o * ρ_f V'` for every block field
    `V` of the half box and `V'` of the full box, the comparison of the side `2 N` at `y'` is
    at most the comparison of the side `N` at `y` plus `o + ω`. -/
theorem comparison_step_le_of_blockField_means {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (lift : Ξh → Ξf) {o ω : ℝ}
    (hlo : ∀ V : Ξh, ρh V ^ 2 ≤ Real.exp ω * ρf (lift V))
    (hosc : ∀ (V : Ξh) (V' : Ξf), ρf (lift V) ≤ Real.exp o * ρf V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (o + ω) := by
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
  have h := sq_mean_le_exp_mul_mean μh μf hWh hWf pmh pmf pIh pIf lift hlo hosc
  have hlog := two_mul_log_sub_log_le pIh pIf pmh pmf h
  rw [swapDefect4D_eq_logs s hy' (2 * N), swapDefect4D_eq_logs s hy N, ← hIh, ← hIf, ← h1h,
    ← h1f]
  linarith

/-- **The comparison falls by at most `o + ω` under one step.** With the weights of
    `comparison_step_le_of_blockField_means`: if `ρ_h > 0`,
    `ρ_f (lift V) ≤ exp ω * ρ_h V ^ 2` and `ρ_f V' ≤ exp o * ρ_f (lift V)` for every `V` and
    `V'`, the comparison of the side `2 N` at `y'` is at least the comparison of the side `N`
    at `y` less `o + ω`. -/
theorem comparison_step_ge_of_blockField_means {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hρh : ∀ V, 0 < ρh V) (lift : Ξh → Ξf) {o ω : ℝ}
    (hup : ∀ V : Ξh, ρf (lift V) ≤ Real.exp ω * ρh V ^ 2)
    (hosc : ∀ (V : Ξh) (V' : Ξf), ρf V' ≤ Real.exp o * ρf (lift V)) :
    swapDefect4D G s y N - (o + ω) ≤ swapDefect4D G s y' (2 * N) := by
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
  have h := mean_le_exp_mul_sq_mean μh μf hWh hWf pmh pmf pIh pIf hρh lift hup hosc
  have hlog := two_mul_log_sub_log_ge pIh pIf pmh pmf h
  rw [swapDefect4D_eq_logs s hy' (2 * N), swapDefect4D_eq_logs s hy N, ← hIh, ← hIf, ← h1h,
    ← h1f]
  linarith

/-- **The comparison moves by at most `o + ω` under one step.** Under the hypotheses of
    `comparison_step_le_of_blockField_means` and of `comparison_step_ge_of_blockField_means`,
    `|swapDefect4D G s y' (2 N) - swapDefect4D G s y N| ≤ o + ω`. -/
theorem abs_comparison_step_le_of_blockField_means {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh ρh : Ξh → ℝ} {Wf ρf : Ξf → ℝ}
    (hWh : ∀ V, 0 ≤ Wh V) (hWf : ∀ V, 0 ≤ Wf V)
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Wh V * ρh V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Wf V * ρf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hρh : ∀ V, 0 < ρh V) (lift : Ξh → Ξf) {o ω : ℝ}
    (hlo : ∀ V : Ξh, ρh V ^ 2 ≤ Real.exp ω * ρf (lift V))
    (hup : ∀ V : Ξh, ρf (lift V) ≤ Real.exp ω * ρh V ^ 2)
    (hoscL : ∀ (V : Ξh) (V' : Ξf), ρf (lift V) ≤ Real.exp o * ρf V')
    (hoscR : ∀ (V : Ξh) (V' : Ξf), ρf V' ≤ Real.exp o * ρf (lift V)) :
    |swapDefect4D G s y' (2 * N) - swapDefect4D G s y N| ≤ o + ω := by
  have h1 := comparison_step_le_of_blockField_means hs hy hy' N μh μf hWh hWf h1h h1f hIh hIf
    lift hlo hoscL
  have h2 := comparison_step_ge_of_blockField_means hs hy hy' N μh μf hWh hWf h1h h1f hIh hIf
    hρh lift hup hoscR
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 5. The remainder of a step on the arrangements of the boxes of the side `N` -/

/-- **Wilson's weight at `y` times a remainder.** Let the total of each of the two boxes of the
    side `2 N` at `y'` be the integral, over the arrangements of the box of the side `N`, of
    Wilson's weight at `y` times a function `R`. If `R_h U ^ 2 ≤ exp ω * R_f (lift U)` and
    `R_f (lift U) ≤ exp o * R_f U'` for every arrangement `U` of the half box and `U'` of the
    full box, the comparison of the side `2 N` at `y'` is at most the comparison of the side
    `N` at `y` plus `o + ω`. -/
theorem comparison_step_le_of_remainder {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Rh : (Link4D (boxHalf4D N) → G) → ℝ} {Rf : (Link4D (boxFull4D N) → G) → ℝ}
    (hIh : ∫ U, wilsonBoltzmann4D s y U * Rh U ∂(linkHaar4D G (boxHalf4D N)) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ U, wilsonBoltzmann4D s y U * Rf U ∂(linkHaar4D G (boxFull4D N)) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (lift : (Link4D (boxHalf4D N) → G) → (Link4D (boxFull4D N) → G)) {o ω : ℝ}
    (hlo : ∀ U, Rh U ^ 2 ≤ Real.exp ω * Rf (lift U))
    (hosc : ∀ U U', Rf (lift U) ≤ Real.exp o * Rf U') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (o + ω) :=
  comparison_step_le_of_blockField_means hs hy hy' N (linkHaar4D G (boxHalf4D N))
    (linkHaar4D G (boxFull4D N)) (fun U ↦ (wilsonBoltzmann4D_pos s y U).le)
    (fun U ↦ (wilsonBoltzmann4D_pos s y U).le) rfl rfl hIh hIf lift hlo hosc

/-- **Wilson's weight at `y` times a remainder, on both sides.** With the remainders of
    `comparison_step_le_of_remainder`: if `R_h > 0`, the remainder of the full box at the lift
    of `U` is within the factor `exp ω` of the square of the remainder of the half box at `U`,
    and the remainder of the full box at a lift is within the factor `exp o` of its value at
    every arrangement, then `|swapDefect4D G s y' (2 N) - swapDefect4D G s y N| ≤ o + ω`. -/
theorem abs_comparison_step_le_of_remainder {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Rh : (Link4D (boxHalf4D N) → G) → ℝ} {Rf : (Link4D (boxFull4D N) → G) → ℝ}
    (hIh : ∫ U, wilsonBoltzmann4D s y U * Rh U ∂(linkHaar4D G (boxHalf4D N)) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ U, wilsonBoltzmann4D s y U * Rf U ∂(linkHaar4D G (boxFull4D N)) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (hRh : ∀ U, 0 < Rh U)
    (lift : (Link4D (boxHalf4D N) → G) → (Link4D (boxFull4D N) → G)) {o ω : ℝ}
    (hlo : ∀ U, Rh U ^ 2 ≤ Real.exp ω * Rf (lift U))
    (hup : ∀ U, Rf (lift U) ≤ Real.exp ω * Rh U ^ 2)
    (hoscL : ∀ U U', Rf (lift U) ≤ Real.exp o * Rf U')
    (hoscR : ∀ U U', Rf U' ≤ Real.exp o * Rf (lift U)) :
    |swapDefect4D G s y' (2 * N) - swapDefect4D G s y N| ≤ o + ω :=
  abs_comparison_step_le_of_blockField_means hs hy hy' N (linkHaar4D G (boxHalf4D N))
    (linkHaar4D G (boxFull4D N)) (fun U ↦ (wilsonBoltzmann4D_pos s y U).le)
    (fun U ↦ (wilsonBoltzmann4D_pos s y U).le) rfl rfl hIh hIf hRh lift hlo hup hoscL hoscR

/-- **A remainder that is doubled at the lifts.** With the remainders of
    `comparison_step_le_of_remainder`: if the remainder of the full box at the lift of `U` is
    the square of the remainder of the half box at `U`, and `R_f (lift U) ≤ exp o * R_f U'`
    for every `U` and `U'`, the comparison of the side `2 N` at `y'` is at most the comparison
    of the side `N` at `y` plus `o`. -/
theorem comparison_step_le_of_remainder_of_sq {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Rh : (Link4D (boxHalf4D N) → G) → ℝ} {Rf : (Link4D (boxFull4D N) → G) → ℝ}
    (hIh : ∫ U, wilsonBoltzmann4D s y U * Rh U ∂(linkHaar4D G (boxHalf4D N)) =
      wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ U, wilsonBoltzmann4D s y U * Rf U ∂(linkHaar4D G (boxFull4D N)) =
      wilsonPartition4D G s y' (boxFull4D (2 * N)))
    (lift : (Link4D (boxHalf4D N) → G) → (Link4D (boxFull4D N) → G)) {o : ℝ}
    (hsq : ∀ U, Rf (lift U) = Rh U ^ 2)
    (hosc : ∀ U U', Rf (lift U) ≤ Real.exp o * Rf U') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + o := by
  have h := comparison_step_le_of_remainder hs hy hy' N hIh hIf lift (o := o) (ω := 0)
    (fun U ↦ by rw [Real.exp_zero, one_mul, hsq U]) hosc
  linarith

end Step

end

end Aperanton.ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D
