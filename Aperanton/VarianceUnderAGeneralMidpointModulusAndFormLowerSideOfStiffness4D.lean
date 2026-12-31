/-
  Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D
  The variance bound on a box under a general midpoint modulus, and the lower side of the
  stiffness of the integrated slice in the sense of forms. For a potential that is midpoint
  convex with any nonnegative defect `q x y / 8` and a function that is `L`-Lipschitz in
  `√q`, the box variance of the function is at most `L²`. For the block kernel the stiffness of
  the marginal is then at least `α |c|² − α² L²`: with a quadratic form `q` the best `L²` is the
  Schur term of the form, where the scalar statement carries the smallest curvature.
-/
import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/-!
# The variance under a general midpoint modulus; the lower side of the stiffness for forms

## What it binds

The box mean `boxProbExpect` of the chart boxes, the midpoint law of the negative logarithm
of a box integral (root 848, `neg_log_boxIterIntegral_midpoint_le`: Prékopa–Leindler), the
block kernel `blockKernelPotential` with its block variable `blockVariable` (root 984).

## What the module proves

* `GMV0` (`maurey_box_product_of_general_modulus`). MAUREY'S PRODUCT UNDER A GENERAL MODULUS:
  FROM `W ((x + y) / 2) ≤ (W x + W y) / 2 − q x y / 8` with `0 ≤ q` on the box and
  `|f x − f y| ≤ L √(q x y)`, the product of the box means of `exp (t f)` and `exp (−t f)` is at
  most `exp (L² t²)`.
* `GMV1` (`boxProbExpect_variance_le_of_general_modulus`). THE VARIANCE: under the same
  hypotheses the box variance of `f` is at most `L²`.
* `GMV2` (`blockKernel_stiffness_lower_of_general_modulus`). THE LOWER SIDE OF THE STIFFNESS IN
  THE SENSE OF FORMS: FROM a general modulus `q` of the fibre potential and a block variable
  that is `L`-Lipschitz in `√q`, the stiffness `α |c|² − α² Var(h)` of the marginal of a box
  under a block kernel is at least `α |c|² − α² L²`.

## How it meets the other roots

Root 874 (`boxProbExpect_variance_le_of_midpoint_convex`) is the modulus `q x y = κ |x − y|²`:
the bound `L² / κ` with `L` the Euclidean Lipschitz constant. Roots 983 and 984 hold with it the
lower side `(κ₀ α / (κ₀ + α)) |c|²` of the stiffness, `κ₀` the SMALLEST curvature of the fine
weight. With a quadratic form `q (x − y)` the constant `L²` is the value of the inverse form at
the gradient of the block variable, so `α |c|² − α² L²` is the Schur complement of the form of
the fibre potential: on a mode of a form with a small smallest curvature the bound carries the
curvature along the mode. Part (d1) of the rung tool (Task B1 of the plan of the seven
statements) reads `Q_j` on the smooth modes: this is its lower side on a chart box; the upper
side is the lift formula (roots 993, 994). The count read from root 961 stays seven.

## Its strength

`GMV0` and `GMV1` take the modulus and the Lipschitz bound as hypotheses on the box; `q` is
any function of the pair of points, not negative on the box. No matrix is inverted: the
Schur term enters as the constant `L` of the hypothesis. `GMV2` does not compute `L` for a
lattice form.

## The domain of the theorems

Every dimension, every box with `a < b`, every continuous potential and function, every
modulus; `GMV2` for every continuous block map, every sharpness, every `y`, `c`, every time.
-/

set_option autoImplicit false

namespace Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

noncomputable section

/-! ## Section 0 (`GMV0`). Maurey's product under a general modulus -/

/-- **`GMV0` (`maurey_box_product_of_general_modulus`).** MAUREY'S PRODUCT UNDER A GENERAL
    MODULUS: FROM a midpoint defect `q x y / 8` of the potential, `0 ≤ q` on the box, and a
    function that is `L`-Lipschitz in `√q`, the product of the box means of `exp (t f)` and
    `exp (−t f)` is at most `exp (L² t²)`. -/
theorem maurey_box_product_of_general_modulus {a b : ℝ} (hlt : a < b) {D : ℕ} {L : ℝ}
    {W f : (Fin D → ℝ) → ℝ} {q : (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hf : Continuous f)
    (hq : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      0 ≤ q x y)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - q x y / 8)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L * Real.sqrt (q x y))
    (t : ℝ) :
    boxProbExpect D a b W (fun x ↦ Real.exp (t * f x)) *
        boxProbExpect D a b W (fun x ↦ Real.exp (-(t * f x))) ≤
      Real.exp (L ^ 2 * t ^ 2) := by
  have h₁ : Continuous fun x : Fin D → ℝ ↦ W x - t * f x := hW.sub (continuous_const.mul hf)
  have h₂ : Continuous fun x : Fin D → ℝ ↦ W x + t * f x := hW.add (continuous_const.mul hf)
  have hjoint : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) + -(L ^ 2 * t ^ 2 / 2) ≤
        ((W x - t * f x) + (W y + t * f y)) / 2 := by
    intro x y hx hy
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (q x y) := ⟨_, rfl⟩
    have hr_sq : r ^ 2 = q x y := by
      rw [hr]
      exact Real.sq_sqrt (hq x y hx hy)
    have hl := hlip x y hx hy
    rw [← hr] at hl
    have hlip_xy : t * (f x - f y) ≤ |t| * L * r := by
      calc t * (f x - f y) ≤ |t * (f x - f y)| := le_abs_self _
        _ = |t| * |f x - f y| := abs_mul t _
        _ ≤ |t| * (L * r) := mul_le_mul_of_nonneg_left hl (abs_nonneg t)
        _ = |t| * L * r := by ring
    have hquad_cap : (|t| * L) / 2 * r - (1 / 8) * r ^ 2 ≤ L ^ 2 * t ^ 2 / 2 := by
      have hsq_nn : 0 ≤ (r - 2 * |t| * L) ^ 2 / 8 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      have hexp : (r - 2 * |t| * L) ^ 2 / 8 =
          L ^ 2 * |t| ^ 2 / 2 - ((|t| * L) / 2 * r - (1 / 8) * r ^ 2) := by ring
      rw [sq_abs] at hexp
      linarith
    have hs := hsc x y hx hy
    rw [← hr_sq] at hs
    linarith
  have hPL : -Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-W x))) +
        -(L ^ 2 * t ^ 2 / 2) ≤
      (-Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-(W x - t * f x)))) +
        -Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-(W x + t * f x))))) / 2 :=
    neg_log_boxIterIntegral_midpoint_le hlt D h₁ h₂ hW (-(L ^ 2 * t ^ 2 / 2)) hjoint
  have hZ : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) :=
    boxIterIntegral_pos_of_continuous_pos hlt D (Real.continuous_exp.comp hW.neg)
      (fun x _ ↦ Real.exp_pos _)
  have e₁ : (fun x : Fin D → ℝ ↦ Real.exp (-(W x - t * f x))) =
      fun x ↦ Real.exp (t * f x) * Real.exp (-W x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  have e₂ : (fun x : Fin D → ℝ ↦ Real.exp (-(W x + t * f x))) =
      fun x ↦ Real.exp (-(t * f x)) * Real.exp (-W x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e₁, e₂] at hPL
  have hc₁ : Continuous fun x : Fin D → ℝ ↦ Real.exp (t * f x) * Real.exp (-W x) :=
    (Real.continuous_exp.comp (continuous_const.mul hf)).mul
      (Real.continuous_exp.comp hW.neg)
  have hc₂ : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(t * f x)) * Real.exp (-W x) :=
    (Real.continuous_exp.comp (continuous_const.mul hf).neg).mul
      (Real.continuous_exp.comp hW.neg)
  have hI₁ : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (t * f x) * Real.exp (-W x)) :=
    boxIterIntegral_pos_of_continuous_pos hlt D hc₁
      (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hI₂ : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-(t * f x)) * Real.exp (-W x)) :=
    boxIterIntegral_pos_of_continuous_pos hlt D hc₂
      (fun x _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hlog : Real.log (boxIterIntegral D a b
        (fun x ↦ Real.exp (t * f x) * Real.exp (-W x)) *
      boxIterIntegral D a b (fun x ↦ Real.exp (-(t * f x)) * Real.exp (-W x))) ≤
      L ^ 2 * t ^ 2 +
        Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) *
          boxIterIntegral D a b (fun x ↦ Real.exp (-W x))) := by
    rw [Real.log_mul hI₁.ne' hI₂.ne', Real.log_mul hZ.ne' hZ.ne']
    linarith
  have hprod : boxIterIntegral D a b (fun x ↦ Real.exp (t * f x) * Real.exp (-W x)) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-(t * f x)) * Real.exp (-W x)) ≤
      Real.exp (L ^ 2 * t ^ 2) *
        (boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) *
          boxIterIntegral D a b (fun x ↦ Real.exp (-W x))) := by
    have h3 := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (mul_pos hI₁ hI₂), Real.exp_add, Real.exp_log (mul_pos hZ hZ)] at h3
    exact h3
  change boxIterIntegral D a b (fun x ↦ Real.exp (t * f x) * Real.exp (-W x)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) *
      (boxIterIntegral D a b (fun x ↦ Real.exp (-(t * f x)) * Real.exp (-W x)) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-W x))) ≤ Real.exp (L ^ 2 * t ^ 2)
  rw [div_mul_div_comm]
  exact (div_le_iff₀ (mul_pos hZ hZ)).mpr hprod

/-! ## Section 1 (`GMV1`). The variance under a general modulus -/

/-- **`GMV1` (`boxProbExpect_variance_le_of_general_modulus`).** THE VARIANCE UNDER A GENERAL
    MODULUS: FROM a midpoint defect `q x y / 8` of the potential and a function that is
    `L`-Lipschitz in `√q` on the box, the box variance of the function is at most `L²`. -/
theorem boxProbExpect_variance_le_of_general_modulus {a b : ℝ} (hlt : a < b) {D : ℕ} {L : ℝ}
    {W f : (Fin D → ℝ) → ℝ} {q : (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hf : Continuous f)
    (hq : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      0 ≤ q x y)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - q x y / 8)
    (hlip : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L * Real.sqrt (q x y)) :
    boxProbExpect D a b W (fun x ↦ f x ^ 2) - (boxProbExpect D a b W f) ^ 2 ≤ L ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W f := ⟨_, rfl⟩
  rw [← hm, ← boxProbExpect_centered_sq hlt hW hf m hm]
  have hh : Continuous fun x : Fin D → ℝ ↦ f x - m := hf.sub continuous_const
  have hmean : boxProbExpect D a b W (fun x ↦ f x - m) = 0 := by
    rw [boxProbExpect_sub hW hf continuous_const, boxProbExpect_const hlt hW, ← hm, sub_self]
  refine le_of_one_add_sq_mul_le_exp (sq_nonneg L) fun t ↦ ?_
  have hh_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(f x - m) - (f y - m)| ≤ L * Real.sqrt (q x y) := by
    intro x y hx hy
    have e : (f x - m) - (f y - m) = f x - f y := by ring
    rw [e]
    exact hlip x y hx hy
  have hprod := maurey_box_product_of_general_modulus hlt hW hh hq hsc hh_lip t
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = boxProbExpect D a b W (fun x ↦ Real.exp (t * (f x - m))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = boxProbExpect D a b W (fun y ↦ Real.exp (-(t * (f y - m)))) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hprod
  have hcA : Continuous fun x : Fin D → ℝ ↦ Real.exp (t * (f x - m)) :=
    Real.continuous_exp.comp (continuous_const.mul hh)
  have hcB : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(t * (f x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul hh).neg
  have hA1 : 1 ≤ A := by
    have h1 : boxProbExpect D a b W (fun x ↦ t * (f x - m) + 1) ≤
        boxProbExpect D a b W (fun x ↦ Real.exp (t * (f x - m))) :=
      boxProbExpect_mono hlt hW ((continuous_const.mul hh).add continuous_const) hcA
        (fun x _ ↦ Real.add_one_le_exp _)
    rw [boxProbExpect_add (φ := fun x ↦ t * (f x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
        (continuous_const.mul hh) continuous_const,
      boxProbExpect_const_mul (φ := fun x ↦ f x - m) hW hh t, hmean, mul_zero, zero_add,
      boxProbExpect_const hlt hW, ← hA] at h1
    exact h1
  have hB1 : 1 ≤ B := by
    have h1 : boxProbExpect D a b W (fun x ↦ (-t) * (f x - m) + 1) ≤
        boxProbExpect D a b W (fun x ↦ Real.exp (-(t * (f x - m)))) :=
      boxProbExpect_mono hlt hW ((continuous_const.mul hh).add continuous_const) hcB
        (fun x _ ↦ by
          have h2 := Real.add_one_le_exp (-(t * (f x - m)))
          have e : (-t) * (f x - m) + 1 = -(t * (f x - m)) + 1 := by ring
          rw [e]
          exact h2)
    rw [boxProbExpect_add (φ := fun x ↦ (-t) * (f x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
        (continuous_const.mul hh) continuous_const,
      boxProbExpect_const_mul (φ := fun x ↦ f x - m) hW hh (-t), hmean, mul_zero, zero_add,
      boxProbExpect_const hlt hW, ← hB] at h1
    exact h1
  have hAB : 2 + t ^ 2 * boxProbExpect D a b W (fun x ↦ (f x - m) ^ 2) ≤ A + B := by
    have h1 : boxProbExpect D a b W (fun x ↦ 2 + t ^ 2 * (f x - m) ^ 2) ≤
        boxProbExpect D a b W
          (fun x ↦ Real.exp (t * (f x - m)) + Real.exp (-(t * (f x - m)))) :=
      boxProbExpect_mono hlt hW (continuous_const.add (continuous_const.mul (hh.pow 2)))
        (hcA.add hcB) (fun x _ ↦ by
          have h2 := two_add_sq_le_exp_add_exp_neg (t * (f x - m))
          have e : (t * (f x - m)) ^ 2 = t ^ 2 * (f x - m) ^ 2 := by ring
          rw [e] at h2
          exact h2)
    rw [boxProbExpect_add (φ := fun _ ↦ (2 : ℝ)) (ψ := fun x ↦ t ^ 2 * (f x - m) ^ 2) hW
        continuous_const (continuous_const.mul (hh.pow 2)),
      boxProbExpect_const hlt hW,
      boxProbExpect_const_mul (φ := fun x ↦ (f x - m) ^ 2) hW (hh.pow 2) (t ^ 2),
      boxProbExpect_add (φ := fun x ↦ Real.exp (t * (f x - m)))
        (ψ := fun x ↦ Real.exp (-(t * (f x - m)))) hW hcA hcB, ← hA, ← hB] at h1
    exact h1
  have hmul : A + B - 1 ≤ A * B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)]
  linarith

/-! ## Section 2 (`GMV2`). The lower side of the stiffness in the sense of forms -/

/-- **`GMV2` (`blockKernel_stiffness_lower_of_general_modulus`).** THE LOWER SIDE OF THE
    STIFFNESS IN THE SENSE OF FORMS: FROM a general modulus `q` of the fibre potential on the
    box and a block variable that is `L`-Lipschitz in `√q`, the stiffness
    `α |c|² − α² Var(h)` of the marginal of the box under the block kernel is at least
    `α |c|² − α² L²`. -/
theorem blockKernel_stiffness_lower_of_general_modulus {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j)) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) {L : ℝ}
    {q : (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    (hq : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      0 ≤ q x x')
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W B α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W B α y c t x + blockKernelPotential W B α y c t x') / 2 -
          q x x' / 8)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |blockVariable B c x - blockVariable B c x'| ≤ L * Real.sqrt (q x x')) :
    α * ∑ j : Fin m, c j ^ 2 - α ^ 2 * L ^ 2 ≤
      α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have hΦ := continuous_blockKernelPotential hW hB α y c
  have hU := continuous_param_slice (blockKernelPotential W B α y c) hΦ t
  have hh := continuous_blockVariable hB c
  have hup := boxProbExpect_variance_le_of_general_modulus hlt hU hh hq hsc hlip
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  have := mul_le_mul_of_nonneg_left hup hα2
  linarith

end

end Aperanton.VarianceUnderAGeneralMidpointModulusAndFormLowerSideOfStiffness4D
