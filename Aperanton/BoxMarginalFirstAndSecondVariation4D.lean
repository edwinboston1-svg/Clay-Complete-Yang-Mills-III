/-
  Aperanton.BoxMarginalFirstAndSecondVariation4D
  The two variations of the marginal of a box in a parameter. For a potential `Φ τ x` on a
  box `[a, b]^D` with two derivatives in `τ`: the effective potential `- log ∫ exp (-Φ τ x) dx`
  has the first derivative the box mean of `∂Φ`, and that mean has the derivative the box
  mean of `∂²Φ` minus the box variance of `∂Φ`. So the second derivative of the effective
  potential is at most the mean of the second derivative of the potential.
-/
import Aperanton.BoxIterIntegralProductMeasureBridge4D
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/-!
# The first and the second variation of the marginal of a box

## What it binds

The iterated box integral `boxIterIntegral` of the chart boxes, the box mean `boxProbExpect`
under a potential, the effective potential `boxMarginalNegLog` of a parameter (root 848), and
the bridge of the box integral to the Lebesgue integral over the box
(`boxIterIntegral_eq_setIntegral`).

## What the module proves

* `BMV0` (`isCompact_boxSet`, `hasDerivAt_boxIterIntegral_param`). A PARAMETER UNDER THE BOX
  INTEGRAL. For `a ≤ b` and a family `F τ` continuous on `ℝ^D` with a derivative `F' τ` in the
  parameter, continuous in `x` and bounded by one constant: the box integral of `F τ` has the
  derivative the box integral of `F' t`.
* `BMV1` (`hasDerivAt_boxPartition_param`, `hasDerivAt_boxMarginalNegLog_param`). THE FIRST
  VARIATION. For a potential `Φ τ x` with `|Φ| ≤ C₀`, a derivative `Φ₁` in the parameter with
  `|Φ₁| ≤ C₁`, both continuous in `x`: the effective potential has the derivative the box mean
  of `Φ₁ t` under `Φ t`.
* `BMV2` (`hasDerivAt_boxProbExpect_param`). THE SECOND VARIATION. With a second derivative
  `Φ₂`, `|Φ₂| ≤ C₂`: the box mean of `Φ₁ τ` under `Φ τ` has the derivative the box mean of
  `Φ₂ t` minus the box variance of `Φ₁ t`.
* `BMV3` (`boxVariance_nonneg`, `boxMarginal_second_variation_le`). THE SOFTENING ON A BOX.
  The box variance is not negative; so the second derivative of the effective potential is
  at most the box mean of `Φ₂ t`.

## How it meets the other roots

It is the first lemma of part (d1) of the rung tool (Task B1 of the plan of the seven
statements): the exact identity `Hess G = E[Φ_yy] − Var(Φ_y)` on a box, along one parameter.
Roots 978 and 979 are the same identity for one coarse link of the lattice, under Wilson's
measure; here it stands for the chart boxes, where part (d1) reads the form of the
integrated free energy. The library's box theorems (roots 848, 853, 874, 889) are stated
with midpoints and carry no derivative; this module adds the derivative in a parameter. The
count read from root 961 stays seven.

## Its strength

`BMV0` to `BMV3` take the continuity in `x` of the potential and of its derivatives at every
parameter, one bound of each on `ℝ × ℝ^D`, and the derivatives in the parameter pointwise.
The bounds are asked at every point, not only on the box. Nothing is asked of convexity.

## The domain of the theorems

Every dimension `D` (`D = 0` included: the box is one point), every box with `a < b`
(`a ≤ b` in `BMV0`), every parameter value.
-/

set_option autoImplicit false

namespace Aperanton.BoxMarginalFirstAndSecondVariation4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

noncomputable section

/-! ## Section 0 (`BMV0`). A parameter under the box integral -/

/-- The box is compact. -/
theorem isCompact_boxSet (D : ℕ) (a b : ℝ) : IsCompact (boxSet D a b) := by
  unfold boxSet
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- **`BMV0` (`hasDerivAt_boxIterIntegral_param`).** A PARAMETER UNDER THE BOX INTEGRAL. -/
theorem hasDerivAt_boxIterIntegral_param {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {F F' : ℝ → (Fin D → ℝ) → ℝ} (hF : ∀ τ, Continuous (F τ)) (hF' : ∀ τ, Continuous (F' τ))
    {C : ℝ} (hC : ∀ τ x, |F' τ x| ≤ C)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ F σ x) (F' τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxIterIntegral D a b (F τ)) (boxIterIntegral D a b (F' t)) t := by
  have hfun : (fun τ : ℝ ↦ boxIterIntegral D a b (F τ)) =
      fun τ ↦ ∫ x in boxSet D a b, F τ x := by
    funext τ
    exact boxIterIntegral_eq_setIntegral hab D (hF τ)
  rw [hfun, boxIterIntegral_eq_setIntegral hab D (hF' t)]
  have hcomp := isCompact_boxSet D a b
  have : IsFiniteMeasure ((volume : Measure (Fin D → ℝ)).restrict (boxSet D a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcomp.measure_lt_top⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Fin D → ℝ)).restrict (boxSet D a b))
    (F := fun (τ : ℝ) (x : Fin D → ℝ) ↦ F τ x)
    (F' := fun (τ : ℝ) (x : Fin D → ℝ) ↦ F' τ x)
    (x₀ := t) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun τ ↦ (hF τ).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact hcomp)
    (hF' t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x τ _ ↦ by
      rw [Real.norm_eq_abs]
      exact hC τ x)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x τ _ ↦ hd τ x)).2

/-! ## Section 1 (`BMV1`). The first variation -/

/-- **`BMV1` (`hasDerivAt_boxPartition_param`).** The normaliser of the box in the parameter. -/
theorem hasDerivAt_boxPartition_param {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {Φ Φ₁ : ℝ → (Fin D → ℝ) → ℝ} (hΦ : ∀ τ, Continuous (Φ τ)) (hΦ₁ : ∀ τ, Continuous (Φ₁ τ))
    {C0 C1 : ℝ} (hC0 : ∀ τ x, |Φ τ x| ≤ C0) (hC1 : ∀ τ x, |Φ₁ τ x| ≤ C1)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxIterIntegral D a b (fun x ↦ Real.exp (-Φ τ x)))
      (boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x))) t := by
  refine hasDerivAt_boxIterIntegral_param hab D
    (F := fun τ x ↦ Real.exp (-Φ τ x)) (F' := fun τ x ↦ Real.exp (-Φ τ x) * (-Φ₁ τ x))
    (fun τ ↦ Real.continuous_exp.comp (hΦ τ).neg)
    (fun τ ↦ (Real.continuous_exp.comp (hΦ τ).neg).mul (hΦ₁ τ).neg)
    (C := Real.exp C0 * C1) (fun τ x ↦ ?_) (fun τ x ↦ ((hd τ x).neg).exp) t
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
  have h0 : -Φ τ x ≤ C0 := (neg_le_abs _).trans (hC0 τ x)
  exact mul_le_mul (Real.exp_le_exp.mpr h0) (hC1 τ x) (abs_nonneg _) (Real.exp_pos _).le

/-- **`BMV1` (`hasDerivAt_boxMarginalNegLog_param`).** THE FIRST VARIATION: the effective
    potential of the parameter has the derivative the box mean of `Φ₁ t` under `Φ t`. -/
theorem hasDerivAt_boxMarginalNegLog_param {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ : ℝ → (Fin D → ℝ) → ℝ} (hΦ : ∀ τ, Continuous (Φ τ)) (hΦ₁ : ∀ τ, Continuous (Φ₁ τ))
    {C0 C1 : ℝ} (hC0 : ∀ τ x, |Φ τ x| ≤ C0) (hC1 : ∀ τ x, |Φ₁ τ x| ≤ C1)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) τ)
      (boxProbExpect D a b (Φ t) (Φ₁ t)) t := by
  have hZ := hasDerivAt_boxPartition_param hlt.le D hΦ hΦ₁ hC0 hC1 hd t
  have hZpos : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) :=
    boxPartition_pos hlt (hΦ t)
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ t x) :=
    Real.continuous_exp.comp (hΦ t).neg
  have hnum : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
      -boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) := by
    have hfun : (fun x : Fin D → ℝ ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
        fun x ↦ (-1 : ℝ) * (Φ₁ t x * Real.exp (-Φ t x)) := by
      funext x
      ring
    have hc1 : Continuous fun x : Fin D → ℝ ↦ Φ₁ t x * Real.exp (-Φ t x) := (hΦ₁ t).mul hw
    rw [hfun, boxIterIntegral_const_mul_left D a b (-1)
      (f := fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) hc1]
    ring
  have h := (hZ.log hZpos.ne').neg
  have hval : -(boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) /
      boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) =
      boxProbExpect D a b (Φ t) (Φ₁ t) := by
    unfold boxProbExpect
    rw [hnum, neg_div, neg_neg]
  rw [hval] at h
  exact h

/-! ## Section 2 (`BMV2`). The second variation -/

/-- **`BMV2` (`hasDerivAt_boxProbExpect_param`).** THE SECOND VARIATION: the box mean of
    `Φ₁ τ` under `Φ τ` has the derivative the box mean of `Φ₂ t` minus the box variance of
    `Φ₁ t`. -/
theorem hasDerivAt_boxProbExpect_param {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ} (hΦ : ∀ τ, Continuous (Φ τ))
    (hΦ₁ : ∀ τ, Continuous (Φ₁ τ)) (hΦ₂ : ∀ τ, Continuous (Φ₂ τ))
    {C0 C1 C2 : ℝ} (hC0 : ∀ τ x, |Φ τ x| ≤ C0) (hC1 : ∀ τ x, |Φ₁ τ x| ≤ C1)
    (hC2 : ∀ τ x, |Φ₂ τ x| ≤ C2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ))
      (boxProbExpect D a b (Φ t) (Φ₂ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
          boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2)) t := by
  have hZ := hasDerivAt_boxPartition_param hlt.le D hΦ hΦ₁ hC0 hC1 hd t
  have hZpos : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) :=
    boxPartition_pos hlt (hΦ t)
  have hw : ∀ τ : ℝ, Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ τ x) := fun τ ↦
    Real.continuous_exp.comp (hΦ τ).neg
  have hC1_nn : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0 (fun _ ↦ 0))
  have hN : HasDerivAt
      (fun τ : ℝ ↦ boxIterIntegral D a b (fun x ↦ Φ₁ τ x * Real.exp (-Φ τ x)))
      (boxIterIntegral D a b (fun x ↦ Φ₂ t x * Real.exp (-Φ t x) +
        Φ₁ t x * (Real.exp (-Φ t x) * (-Φ₁ t x)))) t := by
    refine hasDerivAt_boxIterIntegral_param hlt.le D
      (F := fun τ x ↦ Φ₁ τ x * Real.exp (-Φ τ x))
      (F' := fun τ x ↦ Φ₂ τ x * Real.exp (-Φ τ x) +
        Φ₁ τ x * (Real.exp (-Φ τ x) * (-Φ₁ τ x)))
      (fun τ ↦ (hΦ₁ τ).mul (hw τ))
      (fun τ ↦ ((hΦ₂ τ).mul (hw τ)).add ((hΦ₁ τ).mul ((hw τ).mul (hΦ₁ τ).neg)))
      (C := C2 * Real.exp C0 + C1 * (Real.exp C0 * C1)) (fun τ x ↦ ?_)
      (fun τ x ↦ (hd1 τ x).mul (((hd τ x).neg).exp)) t
    have h0 : Real.exp (-Φ τ x) ≤ Real.exp C0 :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans (hC0 τ x))
    have hA : |Φ₂ τ x * Real.exp (-Φ τ x)| ≤ C2 * Real.exp C0 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hC2 τ x) h0 (Real.exp_pos _).le ((abs_nonneg _).trans (hC2 τ x))
    have hB : |Φ₁ τ x * (Real.exp (-Φ τ x) * (-Φ₁ τ x))| ≤ C1 * (Real.exp C0 * C1) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
      exact mul_le_mul (hC1 τ x)
        (mul_le_mul h0 (hC1 τ x) (abs_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hC1_nn
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  have hq := hN.div hZ hZpos.ne'
  have hI2 : Continuous fun x : Fin D → ℝ ↦ Φ₂ t x * Real.exp (-Φ t x) := (hΦ₂ t).mul (hw t)
  have hI11 : Continuous fun x : Fin D → ℝ ↦ Φ₁ t x ^ 2 * Real.exp (-Φ t x) :=
    ((hΦ₁ t).pow 2).mul (hw t)
  have hNval : boxIterIntegral D a b (fun x ↦ Φ₂ t x * Real.exp (-Φ t x) +
        Φ₁ t x * (Real.exp (-Φ t x) * (-Φ₁ t x))) =
      boxIterIntegral D a b (fun x ↦ Φ₂ t x * Real.exp (-Φ t x)) -
        boxIterIntegral D a b (fun x ↦ Φ₁ t x ^ 2 * Real.exp (-Φ t x)) := by
    have hfun : (fun x : Fin D → ℝ ↦ Φ₂ t x * Real.exp (-Φ t x) +
          Φ₁ t x * (Real.exp (-Φ t x) * (-Φ₁ t x))) =
        fun x ↦ Φ₂ t x * Real.exp (-Φ t x) +
          (-1 : ℝ) * (Φ₁ t x ^ 2 * Real.exp (-Φ t x)) := by
      funext x
      ring
    rw [hfun, boxIterIntegral_add_cont D (f := fun x ↦ Φ₂ t x * Real.exp (-Φ t x))
        (g := fun x ↦ (-1 : ℝ) * (Φ₁ t x ^ 2 * Real.exp (-Φ t x))) hI2
        (continuous_const.mul hI11),
      boxIterIntegral_const_mul_left D a b (-1)
        (f := fun x ↦ Φ₁ t x ^ 2 * Real.exp (-Φ t x)) hI11]
    ring
  have hZval : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
      -boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) := by
    have hfun : (fun x : Fin D → ℝ ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
        fun x ↦ (-1 : ℝ) * (Φ₁ t x * Real.exp (-Φ t x)) := by
      funext x
      ring
    have hc1 : Continuous fun x : Fin D → ℝ ↦ Φ₁ t x * Real.exp (-Φ t x) :=
      (hΦ₁ t).mul (hw t)
    rw [hfun, boxIterIntegral_const_mul_left D a b (-1)
      (f := fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) hc1]
    ring
  rw [hNval, hZval] at hq
  have hfinal : (boxIterIntegral D a b (fun x ↦ Φ₂ t x * Real.exp (-Φ t x)) -
        boxIterIntegral D a b (fun x ↦ Φ₁ t x ^ 2 * Real.exp (-Φ t x))) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) -
      boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) *
        -boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) =
      (boxProbExpect D a b (Φ t) (Φ₂ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
          boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2)) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) ^ 2 := by
    unfold boxProbExpect
    field_simp
    ring
  rw [hfinal, mul_div_cancel_right₀ _ (pow_ne_zero 2 hZpos.ne')] at hq
  exact hq

/-! ## Section 3 (`BMV3`). The softening on a box -/

/-- **`BMV3` (`boxVariance_nonneg`).** The box variance of a continuous function is not
    negative. -/
theorem boxVariance_nonneg {a b : ℝ} (hlt : a < b) {D : ℕ} {W f : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hf : Continuous f) :
    0 ≤ boxProbExpect D a b W (fun x ↦ f x ^ 2) - boxProbExpect D a b W f ^ 2 := by
  have h := boxProbExpect_centered_sq hlt hW hf (boxProbExpect D a b W f) rfl
  rw [← h]
  exact boxProbExpect_nonneg hlt hW ((hf.sub continuous_const).pow 2)
    (fun x _ ↦ sq_nonneg _)

/-- **`BMV3` (`boxMarginal_second_variation_le`).** THE SOFTENING ON A BOX: the second
    derivative of the effective potential of the parameter (the derivative of the box mean of
    `Φ₁`) exists and is at most the box mean of `Φ₂ t`. -/
theorem boxMarginal_second_variation_le {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ} (hΦ : ∀ τ, Continuous (Φ τ))
    (hΦ₁ : ∀ τ, Continuous (Φ₁ τ)) (hΦ₂ : ∀ τ, Continuous (Φ₂ τ))
    {C0 C1 C2 : ℝ} (hC0 : ∀ τ x, |Φ τ x| ≤ C0) (hC1 : ∀ τ x, |Φ₁ τ x| ≤ C1)
    (hC2 : ∀ τ x, |Φ₂ τ x| ≤ C2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ)) Dv t ∧
      Dv ≤ boxProbExpect D a b (Φ t) (Φ₂ t) := by
  refine ⟨_, hasDerivAt_boxProbExpect_param hlt D hΦ hΦ₁ hΦ₂ hC0 hC1 hC2 hd hd1 t, ?_⟩
  have hv := boxVariance_nonneg hlt (hΦ t) (hΦ₁ t)
  linarith

end

end Aperanton.BoxMarginalFirstAndSecondVariation4D
