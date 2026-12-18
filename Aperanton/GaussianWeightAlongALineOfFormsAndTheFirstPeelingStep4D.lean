/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D

/-!
# The integral of a function of polynomial growth against `exp (-(1/2) vᵀ H v)` along a line
# of forms: its derivatives, and the first step of the expansion in the couplings of the form

Namespace `Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D`.

Root 1396 (`bkar_single_root_peeling_ftc`) takes, as a hypothesis, the derivative of a function
`F` on `[0, 1]` as a sum over the pairs of two sets. This module proves that derivative for
`F t = ∫ G v * exp (-(1/2) vᵀ (H + t Δ) v) dv`: the couplings of the quadratic form in the
exponent are switched on along the line `t ↦ H + t Δ`, and the derivative is the integral of
`G v * (-(1/2) vᵀ Δ v)` against the weight at `t`. No integration by parts enters: the line is
in the form, not in its inverse.

## What it proves
* `quadFormMat_add_smul`, `abs_quadFormMat_le`, `quadFormMat_diagonal_const`:
  `vᵀ (H + t Δ) v = vᵀ H v + t vᵀ Δ v`; `|vᵀ Δ v| ≤ (∑ i j, |Δ i j|) ‖v‖²`; and the form of the
  diagonal matrix with the entry `a` is `a ‖v‖²`.
* `integrable_exp_neg_mul_sum_sq`, `mul_exp_neg_le`: `exp (-b ‖v‖²)` is integrable for `b > 0`;
  and `s exp (-(c/2) s) ≤ (4/c) exp (-(c/4) s)` for `c > 0`.
* `hasDerivAt_integral_gaussWeight_line`: for a bounded measurable `G` and matrices `H`, `Δ`
  such that `c ‖v‖² ≤ vᵀ (H + t Δ) v` for the `t` of a ball around `t₀`, `c > 0`: the function
  `v ↦ G v * (-(1/2) vᵀ Δ v) * exp (-(1/2) vᵀ (H + t₀ Δ) v)` is integrable and is the derivative
  at `t₀` of `t ↦ ∫ G v * exp (-(1/2) vᵀ (H + t Δ) v) dv`.
* `coercive_line_nhds`: if `c ‖v‖² ≤ vᵀ H v` and `c ‖v‖² ≤ vᵀ (H + Δ) v` for a real `c`, then
  `(c/2) ‖v‖² ≤ vᵀ (H + t Δ) v` for every `t` within `c / (2 (M + 1))` of a point of `[0, 1]`,
  `M = ∑ i j, |Δ i j|`.
* `integral_gaussWeight_line_ftc`: under those two bounds, for a bounded measurable `G`,
  `∫ G exp (-(1/2) vᵀ (H + Δ) v) = ∫ G exp (-(1/2) vᵀ H v)
    + ∫ t in 0..1, ∫ G v * (-(1/2) vᵀ Δ v) * exp (-(1/2) vᵀ (H + t Δ) v) dv`.
* `quadFormMat_eq_two_mul_cross_sum`: for a symmetric `Δ` whose nonzero entries join a set `U`
  to a disjoint set `Uc`, `vᵀ Δ v = 2 ∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w`.
* `integral_gaussWeight_line_ftc_cross`: for such a `Δ`, under the two bounds,
  `∫ G exp (-(1/2) vᵀ (H + Δ) v) = ∫ G exp (-(1/2) vᵀ H v)
    + ∫ t in 0..1, ∫ G v * (-∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w)
        * exp (-(1/2) vᵀ (H + t Δ) v) dv`:
  switching on the couplings between `U` and `Uc` adds, to the integral without them, one term
  for each coupled pair.
* `restrictIn`, `restrictOut`, `quadFormMat_eq_add_of_block`, `integral_gaussWeight_of_block`:
  for a matrix `H` with no entry between `U` and its complement, the form of `H` is the sum of
  the forms of its two diagonal blocks at the restrictions of the vector to `U` and to the
  complement, and for a function `G₁` of the coordinates of `U` and a function `G₂` of the other
  coordinates, `∫ G₁ G₂ exp (-(1/2) vᵀ H v)` is the product of the integral of `G₁` against the
  weight of the block of `U` and the integral of `G₂` against the weight of the other block.
* `gaussWeight_first_peeling_step`: for such `H`, a symmetric `Δ` with every nonzero entry
  between `U` and its complement, the two bounds, and a bounded measurable product `G₁ G₂`:
  `∫ G₁ G₂ exp (-(1/2) vᵀ (H + Δ) v) = Z_U * Z_Uc
    + ∫ t in 0..1, ∫ G₁ G₂ * (-∑ u ∈ U, ∑ w ∈ Uᶜ, v u * Δ u w * v w)
        * exp (-(1/2) vᵀ (H + t Δ) v) dv`,
  `Z_U` and `Z_Uc` the two integrals of the blocks. This is the identity
  `F 1 = Z_U * Z_Uc + ∑ u ∈ U, ∑ w ∈ Uc, ∫ t in 0..1, D u w t` of root 1396, with the terms of
  the coupled pairs under one integral.
* Section 6, integrands of polynomial growth, `|G v| ≤ B (1 + ‖v‖²)ᵏ`:
  `one_add_pow_mul_exp_neg_le` (`(1 + s)ⁿ exp (-(c/2) s) ≤ n! (4/c)ⁿ e^{c/4} exp (-(c/4) s)`);
  `integrable_gaussWeight_of_polyBound`, `abs_integral_gaussWeight_le_of_polyBound` (the
  integral of `G` against a weight whose form is at least `c ‖v‖²` exists and is at most
  `B k! (4/c)ᵏ e^{c/4} ∫ exp (-(c/4) ‖v‖²) dv`); `continuous_integral_gaussWeight_path` (the
  integral is continuous along a continuous family of forms with one lower bound);
  `hasDerivAt_integral_gaussWeight_line_poly`, `integral_gaussWeight_line_ftc_poly`,
  `integral_gaussWeight_line_ftc_cross_poly`, `gaussWeight_first_peeling_step_poly` (the
  statements above with a function of polynomial growth in the place of a bounded one);
  `polyBound_mul_form` (the integrand of the term of the coupled pairs has polynomial growth,
  one degree higher, so the step applies to that term again); and
  `hasDerivAt_integral_gaussWeight_line_pow` (for every `j`, the derivative of
  `t ↦ ∫ G v * (-(1/2) vᵀ Δ v) ^ j * exp (-(1/2) vᵀ (H + t Δ) v) dv` is the same integral with
  `j + 1` in the place of `j`: the derivatives of every order along the line).

## What it stands on
Root 542 (`gaussian_multidim_integral_eq_det`: the integrability of the weight of a symmetric
matrix with a positive lower bound of its form) and root 405 (`quadFormMat`).
-/

set_option autoImplicit false

namespace Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D

open MeasureTheory Filter Topology
open scoped BigOperators
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D

noncomputable section

variable {I : Type*} [Fintype I]

/-! ## Section 1. The form along a line, and its size -/

/-- The form of `H + t Δ` is the form of `H` plus `t` times the form of `Δ`. -/
theorem quadFormMat_add_smul (H Δ : Matrix I I ℝ) (t : ℝ) (v : I → ℝ) :
    quadFormMat (H + t • Δ) v = quadFormMat H v + t * quadFormMat Δ v := by
  unfold quadFormMat
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The form of `Δ` is at most the sum of the absolute values of its entries times `‖v‖²`. -/
theorem abs_quadFormMat_le (Δ : Matrix I I ℝ) (v : I → ℝ) :
    |quadFormMat Δ v| ≤ (∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2 := by
  unfold quadFormMat
  have hS : ∀ i : I, (v i) ^ 2 ≤ ∑ k, (v k) ^ 2 := fun i ↦
    Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
  calc |∑ i, ∑ j, v i * Δ i j * v j|
      ≤ ∑ i, |∑ j, v i * Δ i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * Δ i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |Δ i j| * ∑ k, (v k) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have h1 : |v i| * |v j| ≤ ∑ k, (v k) ^ 2 := by
          have hi := hS i
          have hj := hS j
          nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
        calc |v i| * |Δ i j| * |v j| = |Δ i j| * (|v i| * |v j|) := by ring
          _ ≤ |Δ i j| * ∑ k, (v k) ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (∑ i, ∑ j, |Δ i j|) * ∑ k, (v k) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]

/-- The form of the diagonal matrix with the constant entry `a`. -/
theorem quadFormMat_diagonal_const [DecidableEq I] (a : ℝ) (v : I → ℝ) :
    quadFormMat (Matrix.diagonal (fun _ : I ↦ a)) v = a * ∑ i, (v i) ^ 2 := by
  unfold quadFormMat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `exp (-b ‖v‖²)` is integrable for `b > 0`. -/
theorem integrable_exp_neg_mul_sum_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : I → ℝ ↦ Real.exp (-b * ∑ i, (v i) ^ 2)) := by
  classical
  have hH : (Matrix.diagonal (fun _ : I ↦ 2 * b)).IsHermitian := Matrix.isHermitian_diagonal _
  have hco : ∀ v : I → ℝ, (2 * b) * (∑ i, (v i) ^ 2) ≤
      quadFormMat (Matrix.diagonal (fun _ : I ↦ 2 * b)) v := fun v ↦ by
    rw [quadFormMat_diagonal_const]
  obtain ⟨_, hint, _⟩ := gaussian_multidim_integral_eq_det _ hH
    (by positivity : (0 : ℝ) < 2 * b) hco
  refine hint.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  change Real.exp (-(1 / 2 : ℝ) * quadFormMat (Matrix.diagonal (fun _ : I ↦ 2 * b)) v) =
    Real.exp (-b * ∑ i, (v i) ^ 2)
  rw [quadFormMat_diagonal_const]
  congr 1
  ring

/-- `s exp (-(c/2) s) ≤ (4/c) exp (-(c/4) s)` for `c > 0`. -/
theorem mul_exp_neg_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    s * Real.exp (-(c / 2) * s) ≤ 4 / c * Real.exp (-(c / 4) * s) := by
  have h1 : c / 4 * s + 1 ≤ Real.exp (c / 4 * s) := Real.add_one_le_exp _
  have h3 : c / 4 * s ≤ Real.exp (c / 4 * s) := by linarith
  have h2 : s ≤ 4 / c * Real.exp (c / 4 * s) :=
    calc s = 4 / c * (c / 4 * s) := by field_simp
      _ ≤ 4 / c * Real.exp (c / 4 * s) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : Real.exp (c / 4 * s) * Real.exp (-(c / 2) * s) = Real.exp (-(c / 4) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc s * Real.exp (-(c / 2) * s)
      ≤ 4 / c * Real.exp (c / 4 * s) * Real.exp (-(c / 2) * s) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 4 / c * Real.exp (-(c / 4) * s) := by rw [mul_assoc, h5]

/-- The form of a matrix is a continuous function of the vector. -/
theorem continuous_quadFormMat (A : Matrix I I ℝ) :
    Continuous (fun v : I → ℝ ↦ quadFormMat A v) := by
  unfold quadFormMat
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

/-! ## Section 2. The derivative along the line -/

/-- The derivative in `t`, at a fixed vector, of `G v * exp (-(1/2) vᵀ (H + t Δ) v)`. -/
theorem hasDerivAt_gaussWeight_line_pointwise (H Δ : Matrix I I ℝ) (g : ℝ) (v : I → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g * Real.exp (-(1 / 2) * quadFormMat (H + s • Δ) v))
      (g * (-(1 / 2) * quadFormMat Δ v) * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
      t := by
  have h0 : (fun s : ℝ ↦ -(1 / 2) * quadFormMat (H + s • Δ) v) =
      fun s ↦ -(1 / 2) * quadFormMat H v + s * (-(1 / 2) * quadFormMat Δ v) := by
    funext s
    rw [quadFormMat_add_smul]
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (-(1 / 2) * quadFormMat Δ v))
      (-(1 / 2) * quadFormMat Δ v) t := by
    simpa using (hasDerivAt_id t).mul_const (-(1 / 2) * quadFormMat Δ v)
  have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * quadFormMat (H + s • Δ) v)
      (-(1 / 2) * quadFormMat Δ v) t := by
    rw [h0]
    exact h1.const_add _
  have h2 := (hlin.exp).const_mul g
  refine h2.congr_deriv ?_
  ring

/-- **The derivative of the integral along the line of forms**, with the size of `Δ` given by
    a number `M`. -/
theorem hasDerivAt_integral_gaussWeight_line_of_bound
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B M c ε t₀ : ℝ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B) (hM : 0 ≤ M)
    (hΔ : ∀ v : I → ℝ, |quadFormMat Δ v| ≤ M * ∑ i, (v i) ^ 2)
    (hc : 0 < c) (hε : 0 < ε)
    (hco : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + t • Δ) v) :
    Integrable (fun v : I → ℝ ↦
        G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
      (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
        Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) t₀ := by
  have hB : 0 ≤ B := (abs_nonneg (G 0)).trans (hG_bd 0)
  have hexp_cont : ∀ t : ℝ, Continuous
      (fun v : I → ℝ ↦ Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)) := fun t ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat _))
  have hexp_le : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) ≤
        Real.exp (-(c / 2) * ∑ i, (v i) ^ 2) := by
    intro t ht v
    refine Real.exp_le_exp.mpr ?_
    have h := hco t ht v
    linarith
  have ht₀ : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v ↦ G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
    (F' := fun t v ↦ G v * (-(1 / 2) * quadFormMat Δ v) *
      Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
    (bound := fun v ↦ 2 * B * M / c * Real.exp (-(c / 4) * ∑ i, (v i) ^ 2))
    (Metric.ball_mem_nhds t₀ hε) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t ↦
      hG_meas.mul (hexp_cont t).aestronglyMeasurable
  · refine Integrable.mono'
      ((integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 2)).const_mul B)
      (hG_meas.mul (hexp_cont t₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hG_bd v) (hexp_le t₀ ht₀ v) (Real.exp_pos _).le hB
  · exact (hG_meas.mul
      (continuous_const.mul (continuous_quadFormMat Δ)).aestronglyMeasurable).mul
        (hexp_cont t₀).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hS_nn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h12 : |(-(1 / 2) : ℝ)| = 1 / 2 := by
      rw [abs_neg]
      exact abs_of_pos (by norm_num)
    have hq : |-(1 / 2) * quadFormMat Δ v| ≤ M / 2 * ∑ i, (v i) ^ 2 := by
      rw [abs_mul, h12]
      have h := hΔ v
      linarith
    calc |G v| * |-(1 / 2) * quadFormMat Δ v| *
          Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)
        ≤ B * (M / 2 * ∑ i, (v i) ^ 2) * Real.exp (-(c / 2) * ∑ i, (v i) ^ 2) :=
          mul_le_mul (mul_le_mul (hG_bd v) hq (abs_nonneg _) hB) (hexp_le t ht v)
            (Real.exp_pos _).le
            (mul_nonneg hB (mul_nonneg (div_nonneg hM two_pos.le) hS_nn))
      _ = B * (M / 2) * ((∑ i, (v i) ^ 2) * Real.exp (-(c / 2) * ∑ i, (v i) ^ 2)) := by ring
      _ ≤ B * (M / 2) * (4 / c * Real.exp (-(c / 4) * ∑ i, (v i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le hc _)
            (mul_nonneg hB (div_nonneg hM two_pos.le))
      _ = 2 * B * M / c * Real.exp (-(c / 4) * ∑ i, (v i) ^ 2) := by ring
  · exact (integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 4)).const_mul _
  · exact Filter.Eventually.of_forall fun v t _ ↦
      hasDerivAt_gaussWeight_line_pointwise H Δ (G v) v t

/-- **THE DERIVATIVE OF THE INTEGRAL ALONG THE LINE OF FORMS.** For a bounded measurable `G`
    and matrices `H`, `Δ` with `c ‖v‖² ≤ vᵀ (H + t Δ) v` for the `t` of a ball around `t₀`,
    `c > 0`: the derivative at `t₀` of `t ↦ ∫ G v * exp (-(1/2) vᵀ (H + t Δ) v) dv` is
    `∫ G v * (-(1/2) vᵀ Δ v) * exp (-(1/2) vᵀ (H + t₀ Δ) v) dv`, an integrable integrand. -/
theorem hasDerivAt_integral_gaussWeight_line
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B c ε t₀ : ℝ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B) (hc : 0 < c) (hε : 0 < ε)
    (hco : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + t • Δ) v) :
    Integrable (fun v : I → ℝ ↦
        G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
      (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
        Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) t₀ :=
  hasDerivAt_integral_gaussWeight_line_of_bound H Δ G hG_meas hG_bd
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Δ i j))
    (abs_quadFormMat_le Δ) hc hε hco

/-! ## Section 3. From the form `H` to the form `H + Δ` -/

/-- **The lower bound of the form near the segment.** If the forms of `H` and of `H + Δ` are at
    least `c ‖v‖²`, the form of `H + t Δ` is at least `(c/2) ‖v‖²` for every `t` within
    `c / (2 (M + 1))` of a point of `[0, 1]`, `M` the sum of the absolute values of the entries
    of `Δ`. -/
theorem coercive_line_nhds (H Δ : Matrix I I ℝ) {c : ℝ}
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Metric.ball t₀ (c / (2 * ((∑ i, ∑ j, |Δ i j|) + 1)))) (v : I → ℝ) :
    c / 2 * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + t • Δ) v := by
  have hM_nn : 0 ≤ ∑ i, ∑ j, |Δ i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Δ i j)
  have hS_nn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hΔ := abs_quadFormMat_le Δ v
  have hq1 : quadFormMat (H + Δ) v = quadFormMat H v + quadFormMat Δ v := by
    have h := quadFormMat_add_smul H Δ 1 v
    rwa [one_smul, one_mul] at h
  have h1v := h1 v
  rw [hq1] at h1v
  have h0v := h0 v
  rw [quadFormMat_add_smul]
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hden : 0 < 2 * ((∑ i, ∑ j, |Δ i j|) + 1) := by linarith
  have hdist : |t - t₀| * (∑ i, ∑ j, |Δ i j|) ≤ c / 2 := by
    have h2 : |t - t₀| * (2 * ((∑ i, ∑ j, |Δ i j|) + 1)) ≤ c := by
      have h3 := (lt_div_iff₀ hden).mp ht
      exact h3.le
    nlinarith [abs_nonneg (t - t₀)]
  have hmid : c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v + t₀ * quadFormMat Δ v := by
    have e : quadFormMat H v + t₀ * quadFormMat Δ v =
        (1 - t₀) * quadFormMat H v + t₀ * (quadFormMat H v + quadFormMat Δ v) := by ring
    rw [e]
    have ha : (1 - t₀) * (c * ∑ i, (v i) ^ 2) ≤ (1 - t₀) * quadFormMat H v :=
      mul_le_mul_of_nonneg_left h0v (by linarith [ht₀.2])
    have hb : t₀ * (c * ∑ i, (v i) ^ 2) ≤ t₀ * (quadFormMat H v + quadFormMat Δ v) :=
      mul_le_mul_of_nonneg_left h1v ht₀.1
    nlinarith
  have hrest : |(t - t₀) * quadFormMat Δ v| ≤ c / 2 * ∑ i, (v i) ^ 2 := by
    rw [abs_mul]
    calc |t - t₀| * |quadFormMat Δ v|
        ≤ |t - t₀| * ((∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2) :=
          mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)
      _ = |t - t₀| * (∑ i, ∑ j, |Δ i j|) * ∑ i, (v i) ^ 2 := by ring
      _ ≤ c / 2 * ∑ i, (v i) ^ 2 := mul_le_mul_of_nonneg_right hdist hS_nn
  have hsplit : quadFormMat H v + t * quadFormMat Δ v =
      (quadFormMat H v + t₀ * quadFormMat Δ v) + (t - t₀) * quadFormMat Δ v := by ring
  rw [hsplit]
  have hlow := (abs_le.mp hrest).1
  linarith

/-- **FROM THE FORM `H` TO THE FORM `H + Δ`.** If the forms of `H` and of `H + Δ` are at least
    `c ‖v‖²`, `c > 0`, then for every bounded measurable `G`:
    `∫ G exp (-(1/2) vᵀ (H + Δ) v) = ∫ G exp (-(1/2) vᵀ H v)
      + ∫ t in 0..1, ∫ G v * (-(1/2) vᵀ Δ v) * exp (-(1/2) vᵀ (H + t Δ) v) dv`. -/
theorem integral_gaussWeight_line_ftc
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B c : ℝ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B) (hc : 0 < c)
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v) :
    (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + Δ) v)) =
      (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat H v)) +
        ∫ t in (0 : ℝ)..1, ∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) := by
  have hM_nn : 0 ≤ ∑ i, ∑ j, |Δ i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Δ i j)
  have hε : 0 < c / (2 * ((∑ i, ∑ j, |Δ i j|) + 1)) := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
        (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_integral_gaussWeight_line H Δ G hG_meas hG_bd
      (by positivity : 0 < c / 2) hε
      (fun s hs v ↦ coercive_line_nhds H Δ h0 h1 ht hs v)).2
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
        Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)) (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hB : 0 ≤ B := (abs_nonneg (G 0)).trans (hG_bd 0)
    have hcontv : ∀ s : ℝ, Continuous
        (fun v : I → ℝ ↦ Real.exp (-(1 / 2) * quadFormMat (H + s • Δ) v)) := fun s ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat _))
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated
      (bound := fun v ↦ 2 * B * (∑ i, ∑ j, |Δ i j|) / (c / 2) *
        Real.exp (-(c / 2 / 4) * ∑ i, (v i) ^ 2)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun s ↦ (hG_meas.mul
        (continuous_const.mul (continuous_quadFormMat Δ)).aestronglyMeasurable).mul
          (hcontv s).aestronglyMeasurable
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) fun s hs ↦
        Filter.Eventually.of_forall fun v ↦ ?_
      have hco := coercive_line_nhds H Δ h0 h1 ht hs v
      have hS_nn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hexp_le : Real.exp (-(1 / 2) * quadFormMat (H + s • Δ) v) ≤
          Real.exp (-(c / 2 / 2) * ∑ i, (v i) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
      have h12 : |(-(1 / 2) : ℝ)| = 1 / 2 := by
        rw [abs_neg]
        exact abs_of_pos (by norm_num)
      have hq : |-(1 / 2) * quadFormMat Δ v| ≤
          (∑ i, ∑ j, |Δ i j|) / 2 * ∑ i, (v i) ^ 2 := by
        rw [abs_mul, h12]
        have h := abs_quadFormMat_le Δ v
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |G v| * |-(1 / 2) * quadFormMat Δ v| *
            Real.exp (-(1 / 2) * quadFormMat (H + s • Δ) v)
          ≤ B * ((∑ i, ∑ j, |Δ i j|) / 2 * ∑ i, (v i) ^ 2) *
              Real.exp (-(c / 2 / 2) * ∑ i, (v i) ^ 2) :=
            mul_le_mul (mul_le_mul (hG_bd v) hq (abs_nonneg _) hB) hexp_le
              (Real.exp_pos _).le
              (mul_nonneg hB (mul_nonneg (div_nonneg hM_nn two_pos.le) hS_nn))
        _ = B * ((∑ i, ∑ j, |Δ i j|) / 2) *
              ((∑ i, (v i) ^ 2) * Real.exp (-(c / 2 / 2) * ∑ i, (v i) ^ 2)) := by ring
        _ ≤ B * ((∑ i, ∑ j, |Δ i j|) / 2) *
              (4 / (c / 2) * Real.exp (-(c / 2 / 4) * ∑ i, (v i) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le (by positivity : 0 < c / 2) _)
              (mul_nonneg hB (div_nonneg hM_nn two_pos.le))
        _ = 2 * B * (∑ i, ∑ j, |Δ i j|) / (c / 2) *
              Real.exp (-(c / 2 / 4) * ∑ i, (v i) ^ 2) := by ring
    · exact (integrable_exp_neg_mul_sum_sq (I := I)
        (by positivity : 0 < c / 2 / 4)).const_mul _
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      have hd := hasDerivAt_gaussWeight_line_pointwise H Δ
        (G v * (-(1 / 2) * quadFormMat Δ v)) v t
      exact hd.continuousAt
  have hint := hcont.intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have e1 : (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + (1 : ℝ) • Δ) v)) =
      ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + Δ) v) := by
    rw [one_smul]
  have e0 : (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + (0 : ℝ) • Δ) v)) =
      ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat H v) := by
    rw [zero_smul, add_zero]
  rw [e1, e0] at hftc
  linarith

/-! ## Section 4. A form that joins two disjoint sets -/

/-- For a symmetric `Δ` whose nonzero entries join a set `U` to a disjoint set `Uc`:
    `vᵀ Δ v = 2 ∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w`. -/
theorem quadFormMat_eq_two_mul_cross_sum (Δ : Matrix I I ℝ) (U Uc : Finset I)
    (hdisj : Disjoint U Uc) (hsymm : ∀ i j, Δ i j = Δ j i)
    (hsupp : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∈ Uc) ∨ (i ∈ Uc ∧ j ∈ U)) (v : I → ℝ) :
    quadFormMat Δ v = 2 * ∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w := by
  classical
  unfold quadFormMat
  have hpt : ∀ i j : I, v i * Δ i j * v j =
      (if i ∈ U then (if j ∈ Uc then v i * Δ i j * v j else 0) else 0) +
      (if j ∈ U then (if i ∈ Uc then v j * Δ j i * v i else 0) else 0) := by
    intro i j
    by_cases hz : Δ i j = 0
    · have hz' : Δ j i = 0 := by rw [← hsymm i j]; exact hz
      rw [hz, hz']
      simp
    · rcases hsupp i j hz with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hjU : j ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj h hj
        rw [ite_eq_left hi, ite_eq_left hj, ite_eq_right hjU, add_zero]
      · have hiU : i ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj h hi
        rw [ite_eq_right hiU, ite_eq_left hj, ite_eq_left hi, zero_add, hsymm j i]
        ring
  have hA : (∑ i, ∑ j, if i ∈ U then (if j ∈ Uc then v i * Δ i j * v j else 0) else 0) =
      ∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w := by
    have hinner : ∀ i : I,
        (∑ j, if i ∈ U then (if j ∈ Uc then v i * Δ i j * v j else 0) else 0) =
          if i ∈ U then ∑ w ∈ Uc, v i * Δ i w * v w else 0 := by
      intro i
      by_cases hi : i ∈ U
      · rw [ite_eq_left hi]
        have e : ∀ j : I, (if i ∈ U then (if j ∈ Uc then v i * Δ i j * v j else 0) else 0) =
            if j ∈ Uc then v i * Δ i j * v j else 0 := fun j ↦ by rw [ite_eq_left hi]
        rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_ite_mem, Finset.univ_inter]
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_ite_mem, Finset.univ_inter]
  have hB : (∑ i, ∑ j, if j ∈ U then (if i ∈ Uc then v j * Δ j i * v i else 0) else 0) =
      ∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w := by
    rw [Finset.sum_comm]
    exact hA
  calc ∑ i, ∑ j, v i * Δ i j * v j
      = ∑ i, ∑ j, ((if i ∈ U then (if j ∈ Uc then v i * Δ i j * v j else 0) else 0) +
          (if j ∈ U then (if i ∈ Uc then v j * Δ j i * v i else 0) else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    _ = (∑ i, ∑ j, if i ∈ U then (if j ∈ Uc then v i * Δ i j * v j else 0) else 0) +
          ∑ i, ∑ j, if j ∈ U then (if i ∈ Uc then v j * Δ j i * v i else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
    _ = 2 * ∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w := by
        rw [hA, hB]
        ring

/-- **THE FIRST STEP OF THE EXPANSION IN THE COUPLINGS.** Let `Δ` be symmetric with its nonzero
    entries joining a set `U` to a disjoint set `Uc`, and let the forms of `H` and of `H + Δ` be
    at least `c ‖v‖²`, `c > 0`. For every bounded measurable `G`, the integral with the
    couplings is the integral without them plus the integral over `t ∈ [0, 1]` of
    `∫ G v * (-∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w) * exp (-(1/2) vᵀ (H + t Δ) v) dv`. -/
theorem integral_gaussWeight_line_ftc_cross (H Δ : Matrix I I ℝ) (U Uc : Finset I)
    (hdisj : Disjoint U Uc) (hsymm : ∀ i j, Δ i j = Δ j i)
    (hsupp : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∈ Uc) ∨ (i ∈ Uc ∧ j ∈ U))
    (G : (I → ℝ) → ℝ) {B c : ℝ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B) (hc : 0 < c)
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v) :
    (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + Δ) v)) =
      (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat H v)) +
        ∫ t in (0 : ℝ)..1, ∫ v : I → ℝ,
          G v * (-(∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w)) *
            Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) := by
  have h := integral_gaussWeight_line_ftc H Δ G hG_meas hG_bd hc h0 h1
  have e : ∀ v : I → ℝ, -(1 / 2) * quadFormMat Δ v =
      -(∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w) := by
    intro v
    rw [quadFormMat_eq_two_mul_cross_sum Δ U Uc hdisj hsymm hsupp v]
    ring
  simp only [e] at h
  exact h

/-! ## Section 5. The integral without the couplings is a product -/

/-- The restriction of a vector to the indices of `U`. -/
def restrictIn (U : Finset I) (v : I → ℝ) : {i // i ∈ U} → ℝ := fun i ↦ v i.1

/-- The restriction of a vector to the indices outside `U`. -/
def restrictOut (U : Finset I) (v : I → ℝ) : {i // i ∉ U} → ℝ := fun i ↦ v i.1

/-- **The form of a matrix with no entry between `U` and its complement** is the sum of the
    forms of its two diagonal blocks at the two restrictions of the vector. -/
theorem quadFormMat_eq_add_of_block [DecidableEq I] (H : Matrix I I ℝ) (U : Finset I)
    (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → H i j = 0) (v : I → ℝ) :
    quadFormMat H v =
      quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) (restrictIn U v) +
        quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1))
          (restrictOut U v) := by
  have hin : ∀ g : I → ℝ, ∑ i : {i // i ∈ U}, g i.1 = ∑ i ∈ U, g i := fun g ↦
    (Finset.sum_subtype U (fun _ ↦ Iff.rfl) g).symm
  have hout : ∀ g : I → ℝ, ∑ i : {i // i ∉ U}, g i.1 = ∑ i ∈ Uᶜ, g i := fun g ↦
    (Finset.sum_subtype Uᶜ (fun _ ↦ Finset.mem_compl) g).symm
  have e1 : quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1))
      (restrictIn U v) = ∑ i ∈ U, ∑ j ∈ U, v i * H i j * v j := by
    unfold quadFormMat restrictIn
    rw [← hin (fun i ↦ ∑ j ∈ U, v i * H i j * v j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hin (fun j ↦ v i.1 * H i.1 j * v j)
  have e2 : quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1))
      (restrictOut U v) = ∑ i ∈ Uᶜ, ∑ j ∈ Uᶜ, v i * H i j * v j := by
    unfold quadFormMat restrictOut
    rw [← hout (fun i ↦ ∑ j ∈ Uᶜ, v i * H i j * v j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hout (fun j ↦ v i.1 * H i.1 j * v j)
  rw [e1, e2]
  unfold quadFormMat
  rw [← Finset.sum_add_sum_compl U (fun i ↦ ∑ j, v i * H i j * v j)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_sum_compl U (fun j ↦ v i * H i j * v j)]
    have hz : ∑ j ∈ Uᶜ, v i * H i j * v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hblock i j (Or.inl ⟨hi, Finset.mem_compl.mp hj⟩), mul_zero, zero_mul]
    rw [hz, add_zero]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_sum_compl U (fun j ↦ v i * H i j * v j)]
    have hz : ∑ j ∈ U, v i * H i j * v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hblock i j (Or.inr ⟨Finset.mem_compl.mp hi, hj⟩), mul_zero, zero_mul]
    rw [hz, zero_add]

/-- **THE INTEGRAL WITHOUT THE COUPLINGS IS A PRODUCT.** If `H` has no entry between `U` and its
    complement, then for a function `G₁` of the coordinates of `U` and a function `G₂` of the
    other coordinates, the integral of `G₁ G₂ exp (-(1/2) vᵀ H v)` is the product of the
    integral of `G₁` against the weight of the block of `U` and the integral of `G₂` against the
    weight of the other block. -/
theorem integral_gaussWeight_of_block [DecidableEq I] (H : Matrix I I ℝ) (U : Finset I)
    (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → H i j = 0)
    (G₁ : ({i // i ∈ U} → ℝ) → ℝ) (G₂ : ({i // i ∉ U} → ℝ) → ℝ) :
    (∫ v : I → ℝ, G₁ (restrictIn U v) * G₂ (restrictOut U v) *
        Real.exp (-(1 / 2) * quadFormMat H v)) =
      (∫ x : {i // i ∈ U} → ℝ, G₁ x * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, G₂ y * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) y)) := by
  have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : I ↦ ℝ)
    (fun i ↦ i ∈ U)
  have hpt : ∀ v : I → ℝ,
      G₁ (restrictIn U v) * G₂ (restrictOut U v) * Real.exp (-(1 / 2) * quadFormMat H v) =
        (fun z : ({i // i ∈ U} → ℝ) × ({i // i ∉ U} → ℝ) ↦
          (G₁ z.1 * Real.exp (-(1 / 2) *
            quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) z.1)) *
          (G₂ z.2 * Real.exp (-(1 / 2) *
            quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) z.2)))
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) (fun i ↦ i ∈ U) v) := by
    intro v
    change _ = (G₁ (restrictIn U v) * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1))
          (restrictIn U v))) *
      (G₂ (restrictOut U v) * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1))
          (restrictOut U v)))
    rw [quadFormMat_eq_add_of_block H U hblock v, mul_add, Real.exp_add]
    ring
  have key := hmp.integral_comp'
    (fun z : ({i // i ∈ U} → ℝ) × ({i // i ∉ U} → ℝ) ↦
      (G₁ z.1 * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) z.1)) *
      (G₂ z.2 * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) z.2)))
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans (key.trans ?_)
  rw [MeasureTheory.Measure.volume_eq_prod]
  convert integral_prod_mul (μ := (volume : Measure ({i // i ∈ U} → ℝ)))
    (ν := (volume : Measure ({i // i ∉ U} → ℝ)))
    (fun x : {i // i ∈ U} → ℝ ↦ G₁ x * Real.exp (-(1 / 2) *
      quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) x))
    (fun y : {i // i ∉ U} → ℝ ↦ G₂ y * Real.exp (-(1 / 2) *
      quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) y))

/-- **THE FIRST STEP OF THE EXPANSION IN THE COUPLINGS, WITH BOTH ENDS.** Let `H` have no entry
    between `U` and its complement, let `Δ` be symmetric with every nonzero entry between `U`
    and its complement, and let the forms of `H` and of `H + Δ` be at least `c ‖v‖²`, `c > 0`.
    For a bounded measurable product `G₁ G₂` of a function of the coordinates of `U` and a
    function of the other coordinates: the integral with the couplings is the product of the two
    integrals of the blocks, plus the integral over `t ∈ [0, 1]` of the term of the coupled
    pairs. -/
theorem gaussWeight_first_peeling_step [DecidableEq I] (H Δ : Matrix I I ℝ) (U : Finset I)
    (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → H i j = 0)
    (hsymm : ∀ i j, Δ i j = Δ j i)
    (hsupp : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U))
    (G₁ : ({i // i ∈ U} → ℝ) → ℝ) (G₂ : ({i // i ∉ U} → ℝ) → ℝ) {B c : ℝ}
    (hG_meas : AEStronglyMeasurable
      (fun v : I → ℝ ↦ G₁ (restrictIn U v) * G₂ (restrictOut U v))
      (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v : I → ℝ, |G₁ (restrictIn U v) * G₂ (restrictOut U v)| ≤ B) (hc : 0 < c)
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v) :
    (∫ v : I → ℝ, G₁ (restrictIn U v) * G₂ (restrictOut U v) *
        Real.exp (-(1 / 2) * quadFormMat (H + Δ) v)) =
      (∫ x : {i // i ∈ U} → ℝ, G₁ x * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, G₂ y * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) y)) +
      ∫ t in (0 : ℝ)..1, ∫ v : I → ℝ,
        G₁ (restrictIn U v) * G₂ (restrictOut U v) *
          (-(∑ u ∈ U, ∑ w ∈ Uᶜ, v u * Δ u w * v w)) *
            Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) := by
  have hsupp' : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∈ Uᶜ) ∨ (i ∈ Uᶜ ∧ j ∈ U) := by
    intro i j hij
    rcases hsupp i j hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl ⟨hi, Finset.mem_compl.mpr hj⟩
    · exact Or.inr ⟨Finset.mem_compl.mpr hi, hj⟩
  have h := integral_gaussWeight_line_ftc_cross H Δ U Uᶜ disjoint_compl_right hsymm hsupp'
    (fun v : I → ℝ ↦ G₁ (restrictIn U v) * G₂ (restrictOut U v)) hG_meas hG_bd hc h0 h1
  rw [integral_gaussWeight_of_block H U hblock G₁ G₂] at h
  exact h

/-! ## Section 6. Integrands of polynomial growth -/

/-- The constant `n! (4/c)ⁿ e^{c/4}` of the bound of `(1 + s)ⁿ exp (-(c/2) s)`. -/
def polyGaussConst (c : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (4 / c) ^ n * Real.exp (c / 4)

/-- The constant of the bound is nonnegative. -/
theorem polyGaussConst_nonneg {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 ≤ polyGaussConst c n := by
  unfold polyGaussConst
  positivity

/-- `(1 + s)ⁿ exp (-(c/2) s) ≤ n! (4/c)ⁿ e^{c/4} exp (-(c/4) s)` for `c > 0`, `s ≥ 0`. -/
theorem one_add_pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (1 + s) ^ n * Real.exp (-(c / 2) * s) ≤
      (n.factorial : ℝ) * (4 / c) ^ n * Real.exp (c / 4) * Real.exp (-(c / 4) * s) := by
  have hx : 0 ≤ c / 4 * (1 + s) := mul_nonneg (div_nonneg hc.le (by norm_num)) (by linarith)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h1 := Real.pow_div_factorial_le_exp (x := c / 4 * (1 + s)) hx n
  have h2 : (c / 4 * (1 + s)) ^ n ≤ (n.factorial : ℝ) * Real.exp (c / 4 * (1 + s)) :=
    ((div_le_iff₀ hfac).mp h1).trans_eq (mul_comm _ _)
  have e : 4 / c * (c / 4 * (1 + s)) = 1 + s := by field_simp
  have h3 : (1 + s) ^ n = (4 / c) ^ n * (c / 4 * (1 + s)) ^ n := by
    rw [← mul_pow, e]
  have h4 : Real.exp (c / 4 * (1 + s)) * Real.exp (-(c / 2) * s) =
      Real.exp (c / 4) * Real.exp (-(c / 4) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hpow : (0 : ℝ) ≤ (4 / c) ^ n := by positivity
  calc (1 + s) ^ n * Real.exp (-(c / 2) * s)
      = (4 / c) ^ n * (c / 4 * (1 + s)) ^ n * Real.exp (-(c / 2) * s) := by rw [h3]
    _ ≤ (4 / c) ^ n * ((n.factorial : ℝ) * Real.exp (c / 4 * (1 + s))) *
          Real.exp (-(c / 2) * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hpow) (Real.exp_pos _).le
    _ = (n.factorial : ℝ) * (4 / c) ^ n *
          (Real.exp (c / 4 * (1 + s)) * Real.exp (-(c / 2) * s)) := by ring
    _ = (n.factorial : ℝ) * (4 / c) ^ n * Real.exp (c / 4) * Real.exp (-(c / 4) * s) := by
        rw [h4]
        ring

/-- A number below `A (1 + s)ⁿ` times a weight below `exp (-(c/2) s)` is below
    `A n! (4/c)ⁿ e^{c/4} exp (-(c/4) s)`. -/
theorem poly_mul_weight_le {c : ℝ} (hc : 0 < c) {a A s E : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hA : 0 ≤ A) (ha : a ≤ A * (1 + s) ^ n) (hE0 : 0 ≤ E)
    (hE : E ≤ Real.exp (-(c / 2) * s)) :
    a * E ≤ A * polyGaussConst c n * Real.exp (-(c / 4) * s) := by
  have hP : 0 ≤ A * (1 + s) ^ n := mul_nonneg hA (pow_nonneg (by linarith) n)
  calc a * E ≤ A * (1 + s) ^ n * Real.exp (-(c / 2) * s) :=
        (mul_le_mul_of_nonneg_right ha hE0).trans (mul_le_mul_of_nonneg_left hE hP)
    _ = A * ((1 + s) ^ n * Real.exp (-(c / 2) * s)) := by ring
    _ ≤ A * (polyGaussConst c n * Real.exp (-(c / 4) * s)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le hc hs n) hA
    _ = A * polyGaussConst c n * Real.exp (-(c / 4) * s) := by ring

/-- The constant of a bound `|G v| ≤ B (1 + ‖v‖²)ᵏ` is nonnegative. -/
theorem nonneg_of_polyBound {G : (I → ℝ) → ℝ} {B : ℝ} {k : ℕ}
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) : 0 ≤ B := by
  have h := (abs_nonneg (G 0)).trans (hG_bd 0)
  have hS : (0 : ℝ) ≤ ∑ i : I, ((0 : I → ℝ) i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hP : (0 : ℝ) < (1 + ∑ i : I, ((0 : I → ℝ) i) ^ 2) ^ k := pow_pos (by linarith) k
  by_contra hB
  have hB' : B < 0 := not_le.mp hB
  linarith [mul_neg_of_neg_of_pos hB' hP]

/-- A function of polynomial growth times `-(1/2) vᵀ Δ v` has polynomial growth, one degree
    higher. -/
theorem polyBound_mul_form {G : (I → ℝ) → ℝ} {B M : ℝ} {k : ℕ}
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hM : 0 ≤ M) (Δ : Matrix I I ℝ)
    (hΔ : ∀ v : I → ℝ, |quadFormMat Δ v| ≤ M * ∑ i, (v i) ^ 2) (v : I → ℝ) :
    |G v * (-(1 / 2) * quadFormMat Δ v)| ≤
      B * (M / 2) * (1 + ∑ i, (v i) ^ 2) ^ (k + 1) := by
  have hB : 0 ≤ B := nonneg_of_polyBound hG_bd
  have hS_nn : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h12 : |(-(1 / 2) : ℝ)| = 1 / 2 := by
    rw [abs_neg]
    exact abs_of_pos (by norm_num)
  have hq : |-(1 / 2) * quadFormMat Δ v| ≤ M / 2 * (1 + ∑ i, (v i) ^ 2) := by
    rw [abs_mul, h12]
    have h := hΔ v
    have h' : M * ∑ i, (v i) ^ 2 ≤ M * (1 + ∑ i, (v i) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  rw [abs_mul]
  calc |G v| * |-(1 / 2) * quadFormMat Δ v|
      ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k * (M / 2 * (1 + ∑ i, (v i) ^ 2)) :=
        mul_le_mul (hG_bd v) hq (abs_nonneg _)
          (mul_nonneg hB (pow_nonneg (by linarith) k))
    _ = B * (M / 2) * (1 + ∑ i, (v i) ^ 2) ^ (k + 1) := by ring

/-- **Integrability against a weight whose form has a positive lower bound**, for a measurable
    function of polynomial growth. -/
theorem integrable_gaussWeight_of_polyBound (K : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B c : ℝ}
    {k : ℕ} (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c)
    (hco : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v) :
    Integrable (fun v : I → ℝ ↦ G v * Real.exp (-(1 / 2) * quadFormMat K v)) := by
  have hB : 0 ≤ B := nonneg_of_polyBound hG_bd
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 4)).const_mul
      (B * polyGaussConst c k))
    (hG_meas.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_quadFormMat K))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine poly_mul_weight_le hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hB (hG_bd v)
    (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
  have h := hco v
  linarith

/-- **The size of the integral against a weight whose form has a positive lower bound**, for a
    function of polynomial growth: at most `B k! (4/c)ᵏ e^{c/4} ∫ exp (-(c/4) ‖v‖²) dv`. -/
theorem abs_integral_gaussWeight_le_of_polyBound (K : Matrix I I ℝ) (G : (I → ℝ) → ℝ)
    {B c : ℝ} {k : ℕ} (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c)
    (hco : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v) :
    |∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat K v)| ≤
      B * polyGaussConst c k * ∫ v : I → ℝ, Real.exp (-(c / 4) * ∑ i, (v i) ^ 2) := by
  have hB : 0 ≤ B := nonneg_of_polyBound hG_bd
  have hbd : ∀ v : I → ℝ, ‖G v * Real.exp (-(1 / 2) * quadFormMat K v)‖ ≤
      B * polyGaussConst c k * Real.exp (-(c / 4) * ∑ i, (v i) ^ 2) := by
    intro v
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine poly_mul_weight_le hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hB (hG_bd v)
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    have h := hco v
    linarith
  have h1 := norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 4)).const_mul
      (B * polyGaussConst c k))
    (Filter.Eventually.of_forall hbd)
  rw [← Real.norm_eq_abs]
  exact h1.trans_eq (integral_const_mul _ _)

/-- **Continuity of the integral in the form**, at a point near which the forms have one
    positive lower bound, for a measurable function of polynomial growth. -/
theorem continuousAt_integral_gaussWeight_path {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (γ : X → Matrix I I ℝ) (hγ : Continuous γ)
    (G : (I → ℝ) → ℝ) {B c : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c) {x₀ : X}
    (hco : ∀ᶠ x in 𝓝 x₀, ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (γ x) v) :
    ContinuousAt
      (fun x : X ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (γ x) v)) x₀ := by
  have hB : 0 ≤ B := nonneg_of_polyBound hG_bd
  have hq_cont : ∀ v : I → ℝ, Continuous (fun x : X ↦ quadFormMat (γ x) v) := by
    intro v
    unfold quadFormMat
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_const.mul (hγ.matrix_elem i j)).mul continuous_const
  refine continuousAt_of_dominated
    (bound := fun v ↦ B * polyGaussConst c k * Real.exp (-(c / 4) * ∑ i, (v i) ^ 2))
    ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x ↦ hG_meas.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_quadFormMat (γ x)))).aestronglyMeasurable
  · refine hco.mono fun x hx ↦ Filter.Eventually.of_forall fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine poly_mul_weight_le hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hB (hG_bd v)
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    have h := hx v
    linarith
  · exact (integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 4)).const_mul _
  · refine Filter.Eventually.of_forall fun v ↦ ?_
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (hq_cont v)))).continuousAt

/-- **Continuity of the integral along a continuous family of forms with one positive lower
    bound**, for a measurable function of polynomial growth. -/
theorem continuous_integral_gaussWeight_path {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (γ : X → Matrix I I ℝ) (hγ : Continuous γ)
    (G : (I → ℝ) → ℝ) {B c : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c)
    (hco : ∀ (x : X) (v : I → ℝ), c * (∑ i, (v i) ^ 2) ≤ quadFormMat (γ x) v) :
    Continuous
      (fun x : X ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (γ x) v)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_integral_gaussWeight_path γ hγ G hG_meas hG_bd hc
      (Filter.Eventually.of_forall hco)

/-- **The derivative of the integral along the line of forms, for a function of polynomial
    growth**, with the size of `Δ` given by a number `M`. -/
theorem hasDerivAt_integral_gaussWeight_line_of_polyBound
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B M c ε t₀ : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hM : 0 ≤ M)
    (hΔ : ∀ v : I → ℝ, |quadFormMat Δ v| ≤ M * ∑ i, (v i) ^ 2)
    (hc : 0 < c) (hε : 0 < ε)
    (hco : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + t • Δ) v) :
    Integrable (fun v : I → ℝ ↦
        G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
      (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
        Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) t₀ := by
  have hB : 0 ≤ B := nonneg_of_polyBound hG_bd
  have hS_nn : ∀ v : I → ℝ, 0 ≤ ∑ i, (v i) ^ 2 := fun v ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hexp_cont : ∀ t : ℝ, Continuous
      (fun v : I → ℝ ↦ Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)) := fun t ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat _))
  have hexp_le : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) ≤
        Real.exp (-(c / 2) * ∑ i, (v i) ^ 2) := by
    intro t ht v
    refine Real.exp_le_exp.mpr ?_
    have h := hco t ht v
    linarith
  have ht₀ : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v ↦ G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
    (F' := fun t v ↦ G v * (-(1 / 2) * quadFormMat Δ v) *
      Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
    (bound := fun v ↦ B * (M / 2) * polyGaussConst c (k + 1) *
      Real.exp (-(c / 4) * ∑ i, (v i) ^ 2))
    (Metric.ball_mem_nhds t₀ hε) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t ↦
      hG_meas.mul (hexp_cont t).aestronglyMeasurable
  · refine Integrable.mono'
      ((integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 4)).const_mul
        (B * polyGaussConst c k))
      (hG_meas.mul (hexp_cont t₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact poly_mul_weight_le hc (hS_nn v) hB (hG_bd v) (Real.exp_pos _).le
      (hexp_le t₀ ht₀ v)
  · exact (hG_meas.mul
      (continuous_const.mul (continuous_quadFormMat Δ)).aestronglyMeasurable).mul
        (hexp_cont t₀).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact poly_mul_weight_le hc (hS_nn v) (mul_nonneg hB (div_nonneg hM two_pos.le))
      (polyBound_mul_form hG_bd hM Δ hΔ v) (Real.exp_pos _).le (hexp_le t ht v)
  · exact (integrable_exp_neg_mul_sum_sq (I := I) (by positivity : 0 < c / 4)).const_mul _
  · exact Filter.Eventually.of_forall fun v t _ ↦
      hasDerivAt_gaussWeight_line_pointwise H Δ (G v) v t

/-- **THE DERIVATIVE OF THE INTEGRAL ALONG THE LINE OF FORMS, FOR A FUNCTION OF POLYNOMIAL
    GROWTH.** For a measurable `G` with `|G v| ≤ B (1 + ‖v‖²)ᵏ` and matrices `H`, `Δ` with
    `c ‖v‖² ≤ vᵀ (H + t Δ) v` for the `t` of a ball around `t₀`, `c > 0`: the derivative at `t₀`
    of `t ↦ ∫ G v * exp (-(1/2) vᵀ (H + t Δ) v) dv` is
    `∫ G v * (-(1/2) vᵀ Δ v) * exp (-(1/2) vᵀ (H + t₀ Δ) v) dv`, an integrable integrand. -/
theorem hasDerivAt_integral_gaussWeight_line_poly
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B c ε t₀ : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c) (hε : 0 < ε)
    (hco : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + t • Δ) v) :
    Integrable (fun v : I → ℝ ↦
        G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
      (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
        Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) t₀ :=
  hasDerivAt_integral_gaussWeight_line_of_polyBound H Δ G hG_meas hG_bd
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Δ i j))
    (abs_quadFormMat_le Δ) hc hε hco

/-- A function of polynomial growth times the `j`-th power of `-(1/2) vᵀ Δ v` has polynomial
    growth, `j` degrees higher. -/
theorem polyBound_mul_form_pow {G : (I → ℝ) → ℝ} {B : ℝ} {k : ℕ}
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (Δ : Matrix I I ℝ) (j : ℕ)
    (v : I → ℝ) :
    |G v * (-(1 / 2) * quadFormMat Δ v) ^ j| ≤
      B * ((∑ i, ∑ l, |Δ i l|) / 2) ^ j * (1 + ∑ i, (v i) ^ 2) ^ (k + j) := by
  have hM : 0 ≤ ∑ i, ∑ l, |Δ i l| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (Δ i l)
  induction j generalizing v with
  | zero => simpa using hG_bd v
  | succ j ih =>
    have h := polyBound_mul_form (G := fun w ↦ G w * (-(1 / 2) * quadFormMat Δ w) ^ j)
      (B := B * ((∑ i, ∑ l, |Δ i l|) / 2) ^ j) (k := k + j) ih hM Δ
      (abs_quadFormMat_le Δ) v
    have e : G v * (-(1 / 2) * quadFormMat Δ v) ^ (j + 1) =
        G v * (-(1 / 2) * quadFormMat Δ v) ^ j * (-(1 / 2) * quadFormMat Δ v) := by ring
    rw [e]
    refine h.trans_eq ?_
    ring

/-- **THE DERIVATIVES OF EVERY ORDER ALONG THE LINE OF FORMS.** For a measurable `G` of
    polynomial growth and every `j`: the derivative at `t₀` of
    `t ↦ ∫ G v * (-(1/2) vᵀ Δ v) ^ j * exp (-(1/2) vᵀ (H + t Δ) v) dv` is the same integral with
    `j + 1` in the place of `j`. Each derivative brings down one more factor of the form of
    `Δ`. -/
theorem hasDerivAt_integral_gaussWeight_line_pow
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B c ε t₀ : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c) (hε : 0 < ε)
    (hco : ∀ t ∈ Metric.ball t₀ ε, ∀ v : I → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + t • Δ) v) (j : ℕ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) ^ j *
        Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
      (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) ^ (j + 1) *
        Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)) t₀ := by
  have h := (hasDerivAt_integral_gaussWeight_line_poly H Δ
    (fun v ↦ G v * (-(1 / 2) * quadFormMat Δ v) ^ j)
    (hG_meas.mul ((continuous_const.mul (continuous_quadFormMat Δ)).pow j).aestronglyMeasurable)
    (polyBound_mul_form_pow hG_bd Δ j) hc hε hco).2
  refine h.congr_deriv ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  change G v * (-(1 / 2) * quadFormMat Δ v) ^ j * (-(1 / 2) * quadFormMat Δ v) *
      Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v) =
    G v * (-(1 / 2) * quadFormMat Δ v) ^ (j + 1) *
      Real.exp (-(1 / 2) * quadFormMat (H + t₀ • Δ) v)
  ring

/-- **FROM THE FORM `H` TO THE FORM `H + Δ`, FOR A FUNCTION OF POLYNOMIAL GROWTH.** If the forms
    of `H` and of `H + Δ` are at least `c ‖v‖²`, `c > 0`, then for every measurable `G` with
    `|G v| ≤ B (1 + ‖v‖²)ᵏ`:
    `∫ G exp (-(1/2) vᵀ (H + Δ) v) = ∫ G exp (-(1/2) vᵀ H v)
      + ∫ t in 0..1, ∫ G v * (-(1/2) vᵀ Δ v) * exp (-(1/2) vᵀ (H + t Δ) v) dv`. -/
theorem integral_gaussWeight_line_ftc_poly
    (H Δ : Matrix I I ℝ) (G : (I → ℝ) → ℝ) {B c : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c)
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v) :
    (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + Δ) v)) =
      (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat H v)) +
        ∫ t in (0 : ℝ)..1, ∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) := by
  have hM_nn : 0 ≤ ∑ i, ∑ j, |Δ i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Δ i j)
  have hε : 0 < c / (2 * ((∑ i, ∑ j, |Δ i j|) + 1)) := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦ ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v))
        (∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
          Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_integral_gaussWeight_line_poly H Δ G hG_meas hG_bd
      (by positivity : 0 < c / 2) hε
      (fun s hs v ↦ coercive_line_nhds H Δ h0 h1 ht hs v)).2
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ∫ v : I → ℝ, G v * (-(1 / 2) * quadFormMat Δ v) *
        Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v)) (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_integral_gaussWeight_path (fun s : ℝ ↦ H + s • Δ)
      (continuous_const.add (continuous_id.smul continuous_const))
      (fun v ↦ G v * (-(1 / 2) * quadFormMat Δ v))
      (hG_meas.mul (continuous_const.mul (continuous_quadFormMat Δ)).aestronglyMeasurable)
      (polyBound_mul_form hG_bd hM_nn Δ (abs_quadFormMat_le Δ))
      (by positivity : 0 < c / 2)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) fun s hs v ↦
        coercive_line_nhds H Δ h0 h1 ht hs v)
  have hint := hcont.intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have e1 : (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + (1 : ℝ) • Δ) v)) =
      ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + Δ) v) := by
    rw [one_smul]
  have e0 : (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + (0 : ℝ) • Δ) v)) =
      ∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat H v) := by
    rw [zero_smul, add_zero]
  rw [e1, e0] at hftc
  linarith

/-- **THE FIRST STEP OF THE EXPANSION IN THE COUPLINGS, FOR A FUNCTION OF POLYNOMIAL GROWTH.**
    Let `Δ` be symmetric with its nonzero entries joining a set `U` to a disjoint set `Uc`, and
    let the forms of `H` and of `H + Δ` be at least `c ‖v‖²`, `c > 0`. For every measurable `G`
    with `|G v| ≤ B (1 + ‖v‖²)ᵏ`, the integral with the couplings is the integral without them
    plus the integral over `t ∈ [0, 1]` of
    `∫ G v * (-∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w) * exp (-(1/2) vᵀ (H + t Δ) v) dv`. -/
theorem integral_gaussWeight_line_ftc_cross_poly (H Δ : Matrix I I ℝ) (U Uc : Finset I)
    (hdisj : Disjoint U Uc) (hsymm : ∀ i j, Δ i j = Δ j i)
    (hsupp : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∈ Uc) ∨ (i ∈ Uc ∧ j ∈ U))
    (G : (I → ℝ) → ℝ) {B c : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable G (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v, |G v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c)
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v) :
    (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (H + Δ) v)) =
      (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat H v)) +
        ∫ t in (0 : ℝ)..1, ∫ v : I → ℝ,
          G v * (-(∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w)) *
            Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) := by
  have h := integral_gaussWeight_line_ftc_poly H Δ G hG_meas hG_bd hc h0 h1
  have e : ∀ v : I → ℝ, -(1 / 2) * quadFormMat Δ v =
      -(∑ u ∈ U, ∑ w ∈ Uc, v u * Δ u w * v w) := by
    intro v
    rw [quadFormMat_eq_two_mul_cross_sum Δ U Uc hdisj hsymm hsupp v]
    ring
  simp only [e] at h
  exact h

/-- **THE FIRST STEP OF THE EXPANSION IN THE COUPLINGS, WITH BOTH ENDS, FOR A PRODUCT OF
    POLYNOMIAL GROWTH.** Let `H` have no entry between `U` and its complement, let `Δ` be
    symmetric with every nonzero entry between `U` and its complement, and let the forms of `H`
    and of `H + Δ` be at least `c ‖v‖²`, `c > 0`. For a measurable product `G₁ G₂`, of a function
    of the coordinates of `U` and a function of the other coordinates, with
    `|G₁ G₂| ≤ B (1 + ‖v‖²)ᵏ`: the integral with the couplings is the product of the two
    integrals of the blocks, plus the integral over `t ∈ [0, 1]` of the term of the coupled
    pairs. The integrand of that term is again a measurable function of polynomial growth
    (`polyBound_mul_form`), so the step applies to it. -/
theorem gaussWeight_first_peeling_step_poly [DecidableEq I] (H Δ : Matrix I I ℝ)
    (U : Finset I)
    (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → H i j = 0)
    (hsymm : ∀ i j, Δ i j = Δ j i)
    (hsupp : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U))
    (G₁ : ({i // i ∈ U} → ℝ) → ℝ) (G₂ : ({i // i ∉ U} → ℝ) → ℝ) {B c : ℝ} {k : ℕ}
    (hG_meas : AEStronglyMeasurable
      (fun v : I → ℝ ↦ G₁ (restrictIn U v) * G₂ (restrictOut U v))
      (volume : Measure (I → ℝ)))
    (hG_bd : ∀ v : I → ℝ, |G₁ (restrictIn U v) * G₂ (restrictOut U v)| ≤
      B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c)
    (h0 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat H v)
    (h1 : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat (H + Δ) v) :
    (∫ v : I → ℝ, G₁ (restrictIn U v) * G₂ (restrictOut U v) *
        Real.exp (-(1 / 2) * quadFormMat (H + Δ) v)) =
      (∫ x : {i // i ∈ U} → ℝ, G₁ x * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∈ U} ↦ i.1) (fun i ↦ i.1)) x)) *
      (∫ y : {i // i ∉ U} → ℝ, G₂ y * Real.exp (-(1 / 2) *
        quadFormMat (H.submatrix (fun i : {i // i ∉ U} ↦ i.1) (fun i ↦ i.1)) y)) +
      ∫ t in (0 : ℝ)..1, ∫ v : I → ℝ,
        G₁ (restrictIn U v) * G₂ (restrictOut U v) *
          (-(∑ u ∈ U, ∑ w ∈ Uᶜ, v u * Δ u w * v w)) *
            Real.exp (-(1 / 2) * quadFormMat (H + t • Δ) v) := by
  have hsupp' : ∀ i j, Δ i j ≠ 0 → (i ∈ U ∧ j ∈ Uᶜ) ∨ (i ∈ Uᶜ ∧ j ∈ U) := by
    intro i j hij
    rcases hsupp i j hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl ⟨hi, Finset.mem_compl.mpr hj⟩
    · exact Or.inr ⟨Finset.mem_compl.mpr hi, hj⟩
  have h := integral_gaussWeight_line_ftc_cross_poly H Δ U Uᶜ disjoint_compl_right hsymm
    hsupp' (fun v : I → ℝ ↦ G₁ (restrictIn U v) * G₂ (restrictOut U v)) hG_meas hG_bd hc
    h0 h1
  rw [integral_gaussWeight_of_block H U hblock G₁ G₂] at h
  exact h

end

end Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
