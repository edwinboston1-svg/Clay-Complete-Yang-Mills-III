/-
  Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
  The response of a box mean and of a box variance to a parameter of the potential, for
  potentials that are jointly continuous (the quadratic model included); and the stiffness of
  the marginal of a box under a Gaussian kernel: on every box it lies between the parallel sum
  of the fine modulus with the kernel's sharpness, and the kernel's sharpness.
-/
import Aperanton.BoxMarginalFirstAndSecondVariation4D

/-!
# The mean response on a box, and the stiffness of a box marginal under a Gaussian kernel

## What it binds

The iterated box integral `boxIterIntegral` of the chart boxes, the box mean `boxProbExpect`,
the effective potential `boxMarginalNegLog` (root 848), the variance bound of a Lipschitz
function under a midpoint convex box density (`boxProbExpect_variance_le_of_midpoint_convex`,
root 874), and the quadratic two-block density `gaussianTwoBlock` of root 848.

## What the module proves

* `BMR0` (`continuous_param_slice`, `hasDerivAt_boxIterIntegral_param_of_continuous`,
  `hasDerivAt_boxPartition_of_continuous`). A PARAMETER UNDER THE BOX INTEGRAL, FROM JOINT
  CONTINUITY: for `a ≤ b`, a family `F τ` continuous in `x` with a derivative `F' τ x` in the
  parameter that is continuous in `(τ, x)`, the box integral of `F τ` has the derivative the
  box integral of `F' t`. No bound is asked: the derivative is bounded on the compact set
  `closedBall t 1 ×ˢ [a, b]^D`.
* `BMR1` (`hasDerivAt_boxProbExpect_observable`). THE RESPONSE OF A MEAN: for a potential
  `Φ τ x` and an observable `g τ x`, each with a derivative in the parameter, all four
  continuous in `(τ, x)`: the box mean of `g τ` under `Φ τ` has the derivative the mean of
  `g₁ t` minus the covariance of `g t` and `Φ₁ t`.
* `BMR2` (`hasDerivAt_boxMarginalNegLog_of_continuous`,
  `hasDerivAt_boxProbExpect_potentialDeriv`). The two variations of the effective potential
  under joint continuity: the first is the box mean of `Φ₁`, the second the mean of `Φ₂` minus
  the variance of `Φ₁`.
* `BMR3` (`boxMarginal_second_variation_sandwich`). THE TWO SIDES OF THE STIFFNESS: FROM the
  midpoint convexity of `Φ t` on the box with a modulus `κ > 0` and an `L`-Lipschitz `Φ₁ t` on
  the box, the second variation lies between the mean of `Φ₂ t` minus `L² / κ` and the mean of
  `Φ₂ t`.
* `BMR4` (`kernelLinePotential`, `kernelLineForce`, `hasDerivAt_kernelLinePotential`,
  `hasDerivAt_kernelLineForce`, `kernelLinePotential_midpoint`, `kernelLineForce_lipschitz`,
  `kernelLine_boxMarginal_first_variation`, `kernelLine_boxMarginal_stiffness_sandwich`). THE
  GAUSSIAN KERNEL ON A LINE: for a fine weight `W` that is midpoint convex on the box with a
  modulus `κ₀`, tied to the point `y + τ c` by a Gaussian kernel of the sharpness `α ≥ 0`,
  `κ₀ + α > 0`: the second variation of the marginal of the box along the line lies between
  `(κ₀ α / (κ₀ + α)) |c|²` and `α |c|²`. The modulus `κ₀` may be `0` or negative.
* `BMR5` (`quadraticFineWeight`, `quadraticFineWeight_midpoint`,
  `kernelLinePotential_quadratic_eq_gaussianTwoBlock`,
  `gaussianTwoBlock_line_stiffness_sandwich`). THE BED: for the quadratic two-block density of
  root 848 the two ends are the parallel sum `κ₀ α / (κ₀ + α)`, which is its exact stiffness
  on the whole space, and the sharpness `α`.
* `BMR6` (`hasDerivAt_boxVariance_param`). THE RESPONSE OF A VARIANCE: for an observable `h`
  that does not read the parameter, the box variance of `h` under `Φ τ` has the derivative
  minus the mixed third moment
  `(E[h² Φ₁] − E[h²] E[Φ₁]) − 2 E[h] (E[h Φ₁] − E[h] E[Φ₁])`.

## How it meets the other roots

Root 982 holds the two variations with one bound of the potential and of each derivative at
every point of `ℝ × ℝ^D`; a quadratic potential has no such bound, and the bed that Task B1
of the plan of the seven statements names is the Gaussian model. Here the hypothesis is joint
continuity, which the quadratic model has. Root 848 holds the lower side in the midpoint form
(`boxMarginalNegLog_strong_midpoint_convex_of_joint_schur`,
`gaussianTwoBlock_joint_midpoint_parallelSum`); `BMR4` is the derivative form with both sides.
Roots 978 and 979 are the upper side (the contact bound) for one coarse link of the lattice
under Wilson's measure. With a Gaussian kernel the second variation of the marginal along `c`
is `α |c|² − α² Var(⟨c, x⟩)`, so a statement about the stiffness of the integrated slice is a
statement about the fibre's variance of the block variable, and `BMR6` is its derivative in a
second parameter (a dial of the fine weight): the formula part (d3) of the rung tool reads.
The count read from root 961 stays seven.

## Its strength

`BMR0` to `BMR2` and `BMR6` take joint continuity and the pointwise derivatives. `BMR3` takes
the midpoint convexity of the potential and the Lipschitz constant of its derivative as
hypotheses, on the box. `BMR4` takes the midpoint convexity of the fine weight on the box
with the modulus `κ₀`; its lower end is the bound with ONE modulus for all directions. No
statement of the module resolves the stiffness mode by mode.

## The domain of the theorems

Every dimension `D`, every box with `a < b` (`a ≤ b` in `BMR0`), every parameter value;
`BMR4` at every `α ≥ 0` with `κ₀ + α > 0`, every `y` and `c`.
-/

set_option autoImplicit false

namespace Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D

noncomputable section

/-! ## Section 0 (`BMR0`). A parameter under the box integral, from joint continuity -/

/-- A function of `(τ, x)` that is jointly continuous is continuous in `x` at every `τ`. -/
theorem continuous_param_slice {D : ℕ} (u : ℝ → (Fin D → ℝ) → ℝ)
    (hu : Continuous fun p : ℝ × (Fin D → ℝ) ↦ u p.1 p.2) (τ : ℝ) : Continuous (u τ) :=
  hu.comp (continuous_const.prodMk continuous_id)

/-- **`BMR0` (`hasDerivAt_boxIterIntegral_param_of_continuous`).** A PARAMETER UNDER THE BOX
    INTEGRAL, FROM JOINT CONTINUITY OF THE DERIVATIVE. -/
theorem hasDerivAt_boxIterIntegral_param_of_continuous {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {F F' : ℝ → (Fin D → ℝ) → ℝ} (hF : ∀ τ, Continuous (F τ))
    (hF' : Continuous fun p : ℝ × (Fin D → ℝ) ↦ F' p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ F σ x) (F' τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxIterIntegral D a b (F τ)) (boxIterIntegral D a b (F' t)) t := by
  have hF't : Continuous (F' t) := continuous_param_slice F' hF' t
  have hfun : (fun τ : ℝ ↦ boxIterIntegral D a b (F τ)) =
      fun τ ↦ ∫ x in boxSet D a b, F τ x := by
    funext τ
    exact boxIterIntegral_eq_setIntegral hab D (hF τ)
  rw [hfun, boxIterIntegral_eq_setIntegral hab D hF't]
  have hcomp := isCompact_boxSet D a b
  have : IsFiniteMeasure ((volume : Measure (Fin D → ℝ)).restrict (boxSet D a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcomp.measure_lt_top⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hcomp).exists_bound_of_continuousOn
    hF'.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Fin D → ℝ)).restrict (boxSet D a b))
    (F := fun (τ : ℝ) (x : Fin D → ℝ) ↦ F τ x)
    (F' := fun (τ : ℝ) (x : Fin D → ℝ) ↦ F' τ x)
    (x₀ := t) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun τ ↦ (hF τ).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact hcomp)
    hF't.aestronglyMeasurable
    ((ae_restrict_iff' hcomp.measurableSet).mpr (Filter.Eventually.of_forall
      fun x hx τ hτ ↦ hC (τ, x) (Set.mk_mem_prod (Metric.ball_subset_closedBall hτ) hx)))
    (integrable_const _)
    (Filter.Eventually.of_forall fun x τ _ ↦ hd τ x)).2

/-- **`BMR0` (`hasDerivAt_boxPartition_of_continuous`).** The normaliser of the box in the
    parameter, from joint continuity. -/
theorem hasDerivAt_boxPartition_of_continuous {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {Φ Φ₁ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxIterIntegral D a b (fun x ↦ Real.exp (-Φ τ x)))
      (boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x))) t :=
  hasDerivAt_boxIterIntegral_param_of_continuous hab D
    (F := fun τ x ↦ Real.exp (-Φ τ x)) (F' := fun τ x ↦ Real.exp (-Φ τ x) * (-Φ₁ τ x))
    (fun τ ↦ Real.continuous_exp.comp (continuous_param_slice Φ hΦ τ).neg)
    ((Real.continuous_exp.comp hΦ.neg).mul hΦ₁.neg)
    (fun τ x ↦ ((hd τ x).neg).exp) t

/-! ## Section 1 (`BMR1`). The response of a mean -/

/-- **`BMR1` (`hasDerivAt_boxProbExpect_observable`).** THE RESPONSE OF A MEAN: the box mean of
    `g τ` under `Φ τ` has the derivative the mean of `g₁ t` minus the covariance of `g t` and
    `Φ₁ t`. -/
theorem hasDerivAt_boxProbExpect_observable {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ g g₁ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hg : Continuous fun p : ℝ × (Fin D → ℝ) ↦ g p.1 p.2)
    (hg₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ g₁ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hdg : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ g σ x) (g₁ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (g τ))
      (boxProbExpect D a b (Φ t) (g₁ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ g t x * Φ₁ t x) -
          boxProbExpect D a b (Φ t) (g t) * boxProbExpect D a b (Φ t) (Φ₁ t))) t := by
  have hΦs := continuous_param_slice Φ hΦ
  have hΦ₁s := continuous_param_slice Φ₁ hΦ₁
  have hgs := continuous_param_slice g hg
  have hg₁s := continuous_param_slice g₁ hg₁
  have hw : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Real.exp (-Φ p.1 p.2) :=
    Real.continuous_exp.comp hΦ.neg
  have hws : ∀ τ : ℝ, Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ τ x) := fun τ ↦
    Real.continuous_exp.comp (hΦs τ).neg
  have hZ := hasDerivAt_boxPartition_of_continuous hlt.le D hΦ hΦ₁ hd t
  have hZpos : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) :=
    boxPartition_pos hlt (hΦs t)
  have hN : HasDerivAt
      (fun τ : ℝ ↦ boxIterIntegral D a b (fun x ↦ g τ x * Real.exp (-Φ τ x)))
      (boxIterIntegral D a b (fun x ↦ g₁ t x * Real.exp (-Φ t x) +
        g t x * (Real.exp (-Φ t x) * (-Φ₁ t x)))) t :=
    hasDerivAt_boxIterIntegral_param_of_continuous hlt.le D
      (F := fun τ x ↦ g τ x * Real.exp (-Φ τ x))
      (F' := fun τ x ↦ g₁ τ x * Real.exp (-Φ τ x) +
        g τ x * (Real.exp (-Φ τ x) * (-Φ₁ τ x)))
      (fun τ ↦ (hgs τ).mul (hws τ))
      ((hg₁.mul hw).add (hg.mul (hw.mul hΦ₁.neg)))
      (fun τ x ↦ (hdg τ x).mul (((hd τ x).neg).exp)) t
  have hq := hN.div hZ hZpos.ne'
  have hI1 : Continuous fun x : Fin D → ℝ ↦ g₁ t x * Real.exp (-Φ t x) :=
    (hg₁s t).mul (hws t)
  have hIg : Continuous fun x : Fin D → ℝ ↦ g t x * Φ₁ t x * Real.exp (-Φ t x) :=
    ((hgs t).mul (hΦ₁s t)).mul (hws t)
  have hNval : boxIterIntegral D a b (fun x ↦ g₁ t x * Real.exp (-Φ t x) +
        g t x * (Real.exp (-Φ t x) * (-Φ₁ t x))) =
      boxIterIntegral D a b (fun x ↦ g₁ t x * Real.exp (-Φ t x)) -
        boxIterIntegral D a b (fun x ↦ g t x * Φ₁ t x * Real.exp (-Φ t x)) := by
    have hfun : (fun x : Fin D → ℝ ↦ g₁ t x * Real.exp (-Φ t x) +
          g t x * (Real.exp (-Φ t x) * (-Φ₁ t x))) =
        fun x ↦ g₁ t x * Real.exp (-Φ t x) +
          (-1 : ℝ) * (g t x * Φ₁ t x * Real.exp (-Φ t x)) := by
      funext x
      ring
    rw [hfun, boxIterIntegral_add_cont D (f := fun x ↦ g₁ t x * Real.exp (-Φ t x))
        (g := fun x ↦ (-1 : ℝ) * (g t x * Φ₁ t x * Real.exp (-Φ t x))) hI1
        (continuous_const.mul hIg),
      boxIterIntegral_const_mul_left D a b (-1)
        (f := fun x ↦ g t x * Φ₁ t x * Real.exp (-Φ t x)) hIg]
    ring
  have hZval : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
      -boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) := by
    have hfun : (fun x : Fin D → ℝ ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
        fun x ↦ (-1 : ℝ) * (Φ₁ t x * Real.exp (-Φ t x)) := by
      funext x
      ring
    have hc1 : Continuous fun x : Fin D → ℝ ↦ Φ₁ t x * Real.exp (-Φ t x) :=
      (hΦ₁s t).mul (hws t)
    rw [hfun, boxIterIntegral_const_mul_left D a b (-1)
      (f := fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) hc1]
    ring
  rw [hNval, hZval] at hq
  have hfinal : (boxIterIntegral D a b (fun x ↦ g₁ t x * Real.exp (-Φ t x)) -
        boxIterIntegral D a b (fun x ↦ g t x * Φ₁ t x * Real.exp (-Φ t x))) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) -
      boxIterIntegral D a b (fun x ↦ g t x * Real.exp (-Φ t x)) *
        -boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) =
      (boxProbExpect D a b (Φ t) (g₁ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ g t x * Φ₁ t x) -
          boxProbExpect D a b (Φ t) (g t) * boxProbExpect D a b (Φ t) (Φ₁ t))) *
        boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) ^ 2 := by
    unfold boxProbExpect
    field_simp
    ring
  rw [hfinal, mul_div_cancel_right₀ _ (pow_ne_zero 2 hZpos.ne')] at hq
  exact hq

/-! ## Section 2 (`BMR2`). The two variations of the effective potential -/

/-- **`BMR2` (`hasDerivAt_boxMarginalNegLog_of_continuous`).** THE FIRST VARIATION under joint
    continuity: the effective potential has the derivative the box mean of `Φ₁ t`. -/
theorem hasDerivAt_boxMarginalNegLog_of_continuous {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) τ)
      (boxProbExpect D a b (Φ t) (Φ₁ t)) t := by
  have hΦs := continuous_param_slice Φ hΦ
  have hΦ₁s := continuous_param_slice Φ₁ hΦ₁
  have hZ := hasDerivAt_boxPartition_of_continuous hlt.le D hΦ hΦ₁ hd t
  have hZpos : 0 < boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x)) :=
    boxPartition_pos hlt (hΦs t)
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ t x) :=
    Real.continuous_exp.comp (hΦs t).neg
  have hnum : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
      -boxIterIntegral D a b (fun x ↦ Φ₁ t x * Real.exp (-Φ t x)) := by
    have hfun : (fun x : Fin D → ℝ ↦ Real.exp (-Φ t x) * (-Φ₁ t x)) =
        fun x ↦ (-1 : ℝ) * (Φ₁ t x * Real.exp (-Φ t x)) := by
      funext x
      ring
    have hc1 : Continuous fun x : Fin D → ℝ ↦ Φ₁ t x * Real.exp (-Φ t x) := (hΦ₁s t).mul hw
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

/-- **`BMR2` (`hasDerivAt_boxProbExpect_potentialDeriv`).** THE SECOND VARIATION under joint
    continuity: the box mean of `Φ₁ τ` under `Φ τ` has the derivative the mean of `Φ₂ t` minus
    the variance of `Φ₁ t`. -/
theorem hasDerivAt_boxProbExpect_potentialDeriv {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hΦ₂ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₂ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ))
      (boxProbExpect D a b (Φ t) (Φ₂ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
          boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2)) t := by
  have h := hasDerivAt_boxProbExpect_observable hlt D hΦ hΦ₁ hΦ₁ hΦ₂ hd hd1 t
  have e1 : (fun x : Fin D → ℝ ↦ Φ₁ t x * Φ₁ t x) = fun x ↦ Φ₁ t x ^ 2 := by
    funext x
    ring
  rw [e1] at h
  exact h.congr_deriv (by ring)

/-! ## Section 3 (`BMR3`). The two sides of the stiffness -/

/-- **`BMR3` (`boxMarginal_second_variation_sandwich`).** THE TWO SIDES OF THE STIFFNESS: FROM
    the midpoint convexity of `Φ t` on the box with the modulus `κ` and an `L`-Lipschitz
    `Φ₁ t`, the second variation of the effective potential lies between the box mean of
    `Φ₂ t` minus `L² / κ` and the box mean of `Φ₂ t`. -/
theorem boxMarginal_second_variation_sandwich {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hΦ₂ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₂ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) (t : ℝ)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ t (fun i ↦ (x i + x' i) / 2) ≤
        (Φ t x + Φ t x') / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |Φ₁ t x - Φ₁ t x'| ≤ L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ)) Dv t ∧
      boxProbExpect D a b (Φ t) (Φ₂ t) - L ^ 2 / κ ≤ Dv ∧
      Dv ≤ boxProbExpect D a b (Φ t) (Φ₂ t) := by
  have hΦt := continuous_param_slice Φ hΦ t
  have hΦ₁t := continuous_param_slice Φ₁ hΦ₁ t
  have hup := boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hΦt hΦ₁t hsc hlip
  have hlo := boxVariance_nonneg hlt hΦt hΦ₁t
  refine ⟨_, hasDerivAt_boxProbExpect_potentialDeriv hlt D hΦ hΦ₁ hΦ₂ hd hd1 t, ?_, ?_⟩
  · linarith
  · linarith

/-! ## Section 4 (`BMR4`). The Gaussian kernel on a line -/

/-- A fine weight `W` tied to the point `y + τ c` of a line by a Gaussian kernel of the
    sharpness `α`. -/
def kernelLinePotential (D : ℕ) (W : (Fin D → ℝ) → ℝ) (α : ℝ) (y c : Fin D → ℝ) (τ : ℝ)
    (x : Fin D → ℝ) : ℝ :=
  W x + (α / 2) * ∑ i : Fin D, (y i + τ * c i - x i) ^ 2

/-- The derivative of `kernelLinePotential` in the parameter of the line. -/
def kernelLineForce (D : ℕ) (α : ℝ) (y c : Fin D → ℝ) (τ : ℝ) (x : Fin D → ℝ) : ℝ :=
  α * ∑ i : Fin D, c i * (y i + τ * c i - x i)

/-- The kernel's sum of squares as a polynomial of the parameter of the line. -/
theorem kernelLine_sum_expand {D : ℕ} (y c x : Fin D → ℝ) (σ : ℝ) :
    ∑ i : Fin D, (y i + σ * c i - x i) ^ 2 =
      ∑ i : Fin D, (y i - x i) ^ 2 + 2 * σ * ∑ i : Fin D, c i * (y i - x i) +
        σ * σ * ∑ i : Fin D, c i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `kernelLinePotential` as a polynomial of the parameter of the line. -/
theorem kernelLinePotential_expand {D : ℕ} (W : (Fin D → ℝ) → ℝ) (α : ℝ)
    (y c x : Fin D → ℝ) (σ : ℝ) :
    kernelLinePotential D W α y c σ x =
      W x + (α / 2) * (∑ i : Fin D, (y i - x i) ^ 2 +
        2 * σ * ∑ i : Fin D, c i * (y i - x i) + σ * σ * ∑ i : Fin D, c i ^ 2) := by
  unfold kernelLinePotential
  rw [kernelLine_sum_expand]

/-- `kernelLineForce` as a polynomial of the parameter of the line. -/
theorem kernelLineForce_expand {D : ℕ} (α : ℝ) (y c x : Fin D → ℝ) (σ : ℝ) :
    kernelLineForce D α y c σ x =
      α * (∑ i : Fin D, c i * (y i - x i) + σ * ∑ i : Fin D, c i ^ 2) := by
  unfold kernelLineForce
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **`BMR4` (`hasDerivAt_kernelLinePotential`).** The derivative of the kernel potential in
    the parameter of the line is the kernel force. -/
theorem hasDerivAt_kernelLinePotential {D : ℕ} (W : (Fin D → ℝ) → ℝ) (α : ℝ)
    (y c : Fin D → ℝ) (τ : ℝ) (x : Fin D → ℝ) :
    HasDerivAt (fun σ : ℝ ↦ kernelLinePotential D W α y c σ x)
      (kernelLineForce D α y c τ x) τ := by
  have hfun : (fun σ : ℝ ↦ kernelLinePotential D W α y c σ x) =
      fun σ ↦ W x + (α / 2) * (∑ i : Fin D, (y i - x i) ^ 2 +
        2 * σ * ∑ i : Fin D, c i * (y i - x i) + σ * σ * ∑ i : Fin D, c i ^ 2) := by
    funext σ
    exact kernelLinePotential_expand W α y c x σ
  rw [hfun, kernelLineForce_expand]
  have h1 : HasDerivAt (fun σ : ℝ ↦ 2 * σ * ∑ i : Fin D, c i * (y i - x i))
      (2 * 1 * ∑ i : Fin D, c i * (y i - x i)) τ :=
    ((hasDerivAt_id' τ).const_mul 2).mul_const _
  have h2 : HasDerivAt (fun σ : ℝ ↦ σ * σ * ∑ i : Fin D, c i ^ 2)
      ((1 * τ + τ * 1) * ∑ i : Fin D, c i ^ 2) τ :=
    ((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).mul_const _
  have h3 := (((h1.const_add (∑ i : Fin D, (y i - x i) ^ 2)).add h2).const_mul
    (α / 2)).const_add (W x)
  exact h3.congr_deriv (by ring)

/-- **`BMR4` (`hasDerivAt_kernelLineForce`).** The derivative of the kernel force in the
    parameter of the line is the constant `α |c|²`. -/
theorem hasDerivAt_kernelLineForce {D : ℕ} (α : ℝ) (y c : Fin D → ℝ) (τ : ℝ)
    (x : Fin D → ℝ) :
    HasDerivAt (fun σ : ℝ ↦ kernelLineForce D α y c σ x) (α * ∑ i : Fin D, c i ^ 2) τ := by
  have hfun : (fun σ : ℝ ↦ kernelLineForce D α y c σ x) =
      fun σ ↦ α * (∑ i : Fin D, c i * (y i - x i) + σ * ∑ i : Fin D, c i ^ 2) := by
    funext σ
    exact kernelLineForce_expand α y c x σ
  rw [hfun]
  have h := (((hasDerivAt_id' τ).mul_const (∑ i : Fin D, c i ^ 2)).const_add
    (∑ i : Fin D, c i * (y i - x i))).const_mul α
  exact h.congr_deriv (by ring)

/-- The kernel potential is jointly continuous for a continuous fine weight. -/
theorem continuous_kernelLinePotential {D : ℕ} {W : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (α : ℝ) (y c : Fin D → ℝ) :
    Continuous fun p : ℝ × (Fin D → ℝ) ↦ kernelLinePotential D W α y c p.1 p.2 := by
  unfold kernelLinePotential
  refine (hW.comp continuous_snd).add (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hi : Continuous fun p : ℝ × (Fin D → ℝ) ↦ y i + p.1 * c i - p.2 i :=
    (continuous_const.add (continuous_fst.mul continuous_const)).sub
      ((continuous_apply i).comp continuous_snd)
  exact hi.pow 2

/-- The kernel force is jointly continuous. -/
theorem continuous_kernelLineForce {D : ℕ} (α : ℝ) (y c : Fin D → ℝ) :
    Continuous fun p : ℝ × (Fin D → ℝ) ↦ kernelLineForce D α y c p.1 p.2 := by
  unfold kernelLineForce
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  exact continuous_const.mul ((continuous_const.add (continuous_fst.mul continuous_const)).sub
    ((continuous_apply i).comp continuous_snd))

/-- **`BMR4` (`kernelLinePotential_midpoint`).** A fine weight that is midpoint convex on the
    box with the modulus `κ₀`, plus the Gaussian kernel of the sharpness `α`, is midpoint
    convex on the box with the modulus `κ₀ + α`. -/
theorem kernelLinePotential_midpoint {D : ℕ} {a b : ℝ} {W : (Fin D → ℝ) → ℝ} {κ₀ : ℝ}
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤
        (W x + W x') / 2 - (κ₀ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) :
    ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      kernelLinePotential D W α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (kernelLinePotential D W α y c t x + kernelLinePotential D W α y c t x') / 2 -
          ((κ₀ + α) / 8) * ∑ i : Fin D, (x i - x' i) ^ 2 := by
  intro x x' hx hx'
  have h0 := hsc x x' hx hx'
  have h4 : 4 * ∑ i : Fin D, (y i + t * c i - (x i + x' i) / 2) ^ 2 +
      ∑ i : Fin D, (x i - x' i) ^ 2 =
      2 * ∑ i : Fin D, (y i + t * c i - x i) ^ 2 +
        2 * ∑ i : Fin D, (y i + t * c i - x' i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h5 : (α / 2) * ∑ i : Fin D, (y i + t * c i - (x i + x' i) / 2) ^ 2 =
      (α / 4) * ∑ i : Fin D, (y i + t * c i - x i) ^ 2 +
        (α / 4) * ∑ i : Fin D, (y i + t * c i - x' i) ^ 2 -
        (α / 8) * ∑ i : Fin D, (x i - x' i) ^ 2 := by
    linear_combination (α / 8) * h4
  unfold kernelLinePotential
  linarith [h0, h5]

/-- **`BMR4` (`kernelLineForce_lipschitz`).** The kernel force is Lipschitz in the fine
    variable with the constant `α |c|`. -/
theorem kernelLineForce_lipschitz {D : ℕ} {a b : ℝ} {α : ℝ} (hα : 0 ≤ α)
    (y c : Fin D → ℝ) (t : ℝ) :
    ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |kernelLineForce D α y c t x - kernelLineForce D α y c t x'| ≤
        (α * Real.sqrt (∑ i : Fin D, c i ^ 2)) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2) := by
  intro x x' _ _
  have hdiff : kernelLineForce D α y c t x - kernelLineForce D α y c t x' =
      α * ∑ i : Fin D, c i * (x' i - x i) := by
    unfold kernelLineForce
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i ↦ x' i - x i)
  have hsq : (∑ i : Fin D, (x' i - x i) ^ 2) = ∑ i : Fin D, (x i - x' i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hS : 0 ≤ ∑ i : Fin D, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  have habs : |∑ i : Fin D, c i * (x' i - x i)| ≤
      Real.sqrt (∑ i : Fin D, c i ^ 2) * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2) := by
    rw [← Real.sqrt_mul hS, ← hsq]
    exact Real.abs_le_sqrt hcs
  rw [hdiff, abs_mul, abs_of_nonneg hα, mul_assoc]
  exact mul_le_mul_of_nonneg_left habs hα

/-- **`BMR4` (`kernelLine_boxMarginal_first_variation`).** The first variation of the marginal
    of the box along the line is the box mean of the kernel force. -/
theorem kernelLine_boxMarginal_first_variation {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x σ ↦ kernelLinePotential D W α y c σ x) τ)
      (boxProbExpect D a b (kernelLinePotential D W α y c t) (kernelLineForce D α y c t)) t :=
  hasDerivAt_boxMarginalNegLog_of_continuous hlt D
    (Φ := kernelLinePotential D W α y c) (Φ₁ := kernelLineForce D α y c)
    (continuous_kernelLinePotential hW α y c) (continuous_kernelLineForce α y c)
    (hasDerivAt_kernelLinePotential W α y c) t

/-- **`BMR4` (`kernelLine_boxMarginal_stiffness_sandwich`).** THE STIFFNESS OF THE MARGINAL OF
    A BOX UNDER A GAUSSIAN KERNEL: for a fine weight that is midpoint convex on the box with
    the modulus `κ₀`, a sharpness `α ≥ 0` and `κ₀ + α > 0`, the second variation along the
    line lies between `(κ₀ α / (κ₀ + α)) |c|²` and `α |c|²`. -/
theorem kernelLine_boxMarginal_stiffness_sandwich {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) {κ₀ α : ℝ} (hα : 0 ≤ α) (hκα : 0 < κ₀ + α)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤
        (W x + W x') / 2 - (κ₀ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (kernelLinePotential D W α y c τ)
        (kernelLineForce D α y c τ)) Dv t ∧
      (κ₀ * α / (κ₀ + α)) * ∑ i : Fin D, c i ^ 2 ≤ Dv ∧
      Dv ≤ α * ∑ i : Fin D, c i ^ 2 := by
  have hΦ := continuous_kernelLinePotential hW α y c
  obtain ⟨Dv, hD, hlo, hhi⟩ := boxMarginal_second_variation_sandwich hlt D
    (Φ := kernelLinePotential D W α y c) (Φ₁ := kernelLineForce D α y c)
    (Φ₂ := fun _ _ ↦ α * ∑ i : Fin D, c i ^ 2)
    hΦ (continuous_kernelLineForce α y c) continuous_const
    (hasDerivAt_kernelLinePotential W α y c) (hasDerivAt_kernelLineForce α y c) t
    hκα (mul_nonneg hα (Real.sqrt_nonneg _))
    (kernelLinePotential_midpoint hsc α y c t) (kernelLineForce_lipschitz hα y c t)
  have hconst : boxProbExpect D a b (kernelLinePotential D W α y c t)
      (fun _ ↦ α * ∑ i : Fin D, c i ^ 2) = α * ∑ i : Fin D, c i ^ 2 :=
    boxProbExpect_const hlt (continuous_param_slice (kernelLinePotential D W α y c) hΦ t) _
  have hS : 0 ≤ ∑ i : Fin D, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  have hne : κ₀ + α ≠ 0 := hκα.ne'
  have hL2 : (α * Real.sqrt (∑ i : Fin D, c i ^ 2)) ^ 2 = α ^ 2 * ∑ i : Fin D, c i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS]
  have heq : κ₀ * α / (κ₀ + α) * ∑ i : Fin D, c i ^ 2 =
      α * ∑ i : Fin D, c i ^ 2 -
        (α * Real.sqrt (∑ i : Fin D, c i ^ 2)) ^ 2 / (κ₀ + α) := by
    rw [hL2, eq_sub_iff_add_eq, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  refine ⟨Dv, hD, ?_, ?_⟩
  · rw [heq]
    linarith [hlo, hconst]
  · linarith [hhi, hconst]

/-! ## Section 5 (`BMR5`). The bed: the quadratic two-block density -/

/-- The quadratic fine weight of the stiffness `κ₀`. -/
def quadraticFineWeight (D : ℕ) (κ₀ : ℝ) (x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, (κ₀ / 2) * x i ^ 2

/-- The quadratic fine weight is continuous. -/
theorem continuous_quadraticFineWeight (D : ℕ) (κ₀ : ℝ) :
    Continuous (quadraticFineWeight D κ₀) := by
  unfold quadraticFineWeight
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((continuous_apply i).pow 2)

/-- **`BMR5` (`quadraticFineWeight_midpoint`).** The midpoint identity of the quadratic fine
    weight: its modulus is exactly `κ₀`. -/
theorem quadraticFineWeight_midpoint (D : ℕ) (κ₀ : ℝ) (x x' : Fin D → ℝ) :
    quadraticFineWeight D κ₀ (fun i ↦ (x i + x' i) / 2) =
      (quadraticFineWeight D κ₀ x + quadraticFineWeight D κ₀ x') / 2 -
        (κ₀ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2 := by
  have h : 2 * ∑ i : Fin D, (κ₀ / 2) * ((x i + x' i) / 2) ^ 2 +
      (κ₀ / 4) * ∑ i : Fin D, (x i - x' i) ^ 2 =
      ∑ i : Fin D, (κ₀ / 2) * x i ^ 2 + ∑ i : Fin D, (κ₀ / 2) * x' i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold quadraticFineWeight
  linarith [h]

/-- **`BMR5` (`kernelLinePotential_quadratic_eq_gaussianTwoBlock`).** The kernel potential of
    the quadratic fine weight is the quadratic two-block density of root 848 at the point of
    the line. -/
theorem kernelLinePotential_quadratic_eq_gaussianTwoBlock (D : ℕ) (κ₀ α : ℝ)
    (y c : Fin D → ℝ) (τ : ℝ) (x : Fin D → ℝ) :
    kernelLinePotential D (quadraticFineWeight D κ₀) α y c τ x =
      gaussianTwoBlock D κ₀ α x (fun i ↦ y i + τ * c i) := by
  unfold kernelLinePotential quadraticFineWeight gaussianTwoBlock
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **`BMR5` (`gaussianTwoBlock_line_stiffness_sandwich`).** THE BED: on every box the second
    variation of the marginal of the quadratic two-block density along a line lies between
    the parallel sum `(κ₀ α / (κ₀ + α)) |c|²` and `α |c|²`. -/
theorem gaussianTwoBlock_line_stiffness_sandwich {a b : ℝ} (hlt : a < b) (D : ℕ)
    {κ₀ α : ℝ} (hα : 0 ≤ α) (hκα : 0 < κ₀ + α) (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b
        (fun x ↦ gaussianTwoBlock D κ₀ α x (fun i ↦ y i + τ * c i))
        (kernelLineForce D α y c τ)) Dv t ∧
      (κ₀ * α / (κ₀ + α)) * ∑ i : Fin D, c i ^ 2 ≤ Dv ∧
      Dv ≤ α * ∑ i : Fin D, c i ^ 2 := by
  have hfun : (fun τ : ℝ ↦ boxProbExpect D a b
        (fun x ↦ gaussianTwoBlock D κ₀ α x (fun i ↦ y i + τ * c i))
        (kernelLineForce D α y c τ)) =
      fun τ ↦ boxProbExpect D a b (kernelLinePotential D (quadraticFineWeight D κ₀) α y c τ)
        (kernelLineForce D α y c τ) := by
    funext τ
    have e : (fun x ↦ gaussianTwoBlock D κ₀ α x (fun i ↦ y i + τ * c i)) =
        kernelLinePotential D (quadraticFineWeight D κ₀) α y c τ := by
      funext x
      exact (kernelLinePotential_quadratic_eq_gaussianTwoBlock D κ₀ α y c τ x).symm
    rw [e]
  rw [hfun]
  exact kernelLine_boxMarginal_stiffness_sandwich hlt D (continuous_quadraticFineWeight D κ₀)
    hα hκα (fun x x' _ _ ↦ (quadraticFineWeight_midpoint D κ₀ x x').le) y c t

/-! ## Section 6 (`BMR6`). The response of a variance -/

/-- **`BMR6` (`hasDerivAt_boxVariance_param`).** THE RESPONSE OF A VARIANCE: for an observable
    `h` that does not read the parameter, the box variance of `h` under `Φ τ` has the
    derivative minus the mixed third moment of `h`, `h` and `Φ₁ t`. -/
theorem hasDerivAt_boxVariance_param {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    {h : (Fin D → ℝ) → ℝ} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (fun x ↦ h x ^ 2) -
        boxProbExpect D a b (Φ τ) h ^ 2)
      (-((boxProbExpect D a b (Φ t) (fun x ↦ h x ^ 2 * Φ₁ t x) -
            boxProbExpect D a b (Φ t) (fun x ↦ h x ^ 2) * boxProbExpect D a b (Φ t) (Φ₁ t)) -
          2 * boxProbExpect D a b (Φ t) h *
            (boxProbExpect D a b (Φ t) (fun x ↦ h x * Φ₁ t x) -
              boxProbExpect D a b (Φ t) h * boxProbExpect D a b (Φ t) (Φ₁ t)))) t := by
  have hΦt := continuous_param_slice Φ hΦ t
  have h2 := hasDerivAt_boxProbExpect_observable hlt D (Φ := Φ) (Φ₁ := Φ₁)
    (g := fun _ x ↦ h x ^ 2) (g₁ := fun _ _ ↦ 0) hΦ hΦ₁
    ((hh.comp continuous_snd).pow 2) continuous_const hd
    (fun τ x ↦ hasDerivAt_const τ (h x ^ 2)) t
  have h1 := hasDerivAt_boxProbExpect_observable hlt D (Φ := Φ) (Φ₁ := Φ₁)
    (g := fun _ ↦ h) (g₁ := fun _ _ ↦ 0) hΦ hΦ₁
    (hh.comp continuous_snd) continuous_const hd
    (fun τ x ↦ hasDerivAt_const τ (h x)) t
  have hfun : (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (fun x ↦ h x ^ 2) -
        boxProbExpect D a b (Φ τ) h ^ 2) =
      fun τ ↦ boxProbExpect D a b (Φ τ) (fun x ↦ h x ^ 2) -
        boxProbExpect D a b (Φ τ) h * boxProbExpect D a b (Φ τ) h := by
    funext τ
    ring
  rw [hfun]
  refine (h2.sub (h1.mul h1)).congr_deriv ?_
  rw [boxProbExpect_const hlt hΦt (0 : ℝ)]
  ring

end

end Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
