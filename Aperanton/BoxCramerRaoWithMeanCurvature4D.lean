/-
  Aperanton.BoxCramerRaoWithMeanCurvature4D
  On a box, for a potential whose force along the first coordinate points outward on the two
  faces of that coordinate, the box mean of the square of the force is at most the box mean of
  the curvature; with the exact virial, the variance of the first coordinate is at least the
  square of `1` minus the face defect, divided by the mean curvature.
-/
import Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

/-!
# Cramér-Rao on a box with the mean curvature

## What it binds

The iterated box integral `boxIterIntegral`, the box mean `boxProbExpect`, the integration by
parts on a box with its face terms and the exact virial (root 988).

## What the module proves

* `BCM0` (`boxIterIntegral_zero_fun`, `boxIterIntegral_nonneg_on_box`). The box integral of the
  zero function is `0`; the box integral of a continuous function that is not negative on the
  box is not negative.
* `BCM1` (`boxProbExpect_succ_force_sq_le_curvature`). THE FORCE AND THE CURVATURE: for a
  potential `u` with the first derivative `du` and the second derivative `d2u` in the first
  coordinate, FROM `0 ≤ du` on the face `x₀ = b` and `du ≤ 0` on the face `x₀ = a` (over the
  box of the other coordinates): `E[du²] ≤ E[d2u]`.
* `BCM2` (`boxProbExpect_succ_cramerRao_curvature`). CRAMÉR-RAO WITH THE MEAN CURVATURE: under
  the same hypotheses, with `m` the box mean of `x₀`:
  `(1 − ((b − m) W_b − (a − m) W_a) / Z)² ≤ E[(x₀ − m)²] E[d2u]`.
* `BCM3` (`boxProbExpect_succ_variance_mul_curvature_ge`). The same with the variance written
  `E[x₀²] − E[x₀]²`, the form the stiffness of a box marginal reads.

## How it meets the other roots

Root 988 holds the bound with the box mean of `(du − c)²`. For a potential that is convex in
the first coordinate with its minimiser along that coordinate inside `[a, b]`, the force has
the two signs asked here, and the bound reads the MEAN of the curvature under the box law.
With the stiffness of a box marginal under a Gaussian kernel, `α − α² Var(x₀)` along the first
coordinate (roots 983, 984), and the curvature `∂₀² W + α` of the fibre potential, this is the
upper side `α − α² (1 − δ)² / (E[∂₀² W] + α)`: the parallel sum of the kernel's sharpness with
the mean curvature of the fine weight, up to the face defect `δ`; roots 848 and 983 hold the
lower side with the smallest curvature. The count read from root 961 stays seven.

## Its strength

`BCM1` and `BCM2` take the two derivatives along the first coordinate at every point and the
sign of the force on the two faces as hypotheses. The module does not bound the face defect.

## The domain of the theorems

Every dimension `D + 1`, every box with `a < b`, the first coordinate.
-/

set_option autoImplicit false

namespace Aperanton.BoxCramerRaoWithMeanCurvature4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

noncomputable section

/-! ## Section 0 (`BCM0`). The zero function and a function that is not negative -/

/-- **`BCM0` (`boxIterIntegral_zero_fun`).** The box integral of the zero function is `0`. -/
theorem boxIterIntegral_zero_fun (D : ℕ) (a b : ℝ) :
    boxIterIntegral D a b (fun _ : Fin D → ℝ ↦ (0 : ℝ)) = 0 := by
  have h := boxIterIntegral_const_mul_left D a b (0 : ℝ) (f := fun _ : Fin D → ℝ ↦ (1 : ℝ))
    continuous_const
  have e : (fun _ : Fin D → ℝ ↦ (0 : ℝ) * 1) = fun _ ↦ 0 := by
    funext _
    ring
  rw [e, zero_mul] at h
  exact h

/-- **`BCM0` (`boxIterIntegral_nonneg_on_box`).** The box integral of a continuous function
    that is not negative on the box is not negative. -/
theorem boxIterIntegral_nonneg_on_box {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {f : (Fin D → ℝ) → ℝ} (hf : Continuous f)
    (h : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ f x) :
    0 ≤ boxIterIntegral D a b f := by
  have hm := boxIterIntegral_mono_on_box hab D (f := fun _ : Fin D → ℝ ↦ (0 : ℝ)) (g := f)
    continuous_const hf h
  rwa [boxIterIntegral_zero_fun D a b] at hm

/-! ## Section 1 (`BCM1`). The force and the curvature -/

/-- **`BCM1` (`boxProbExpect_succ_force_sq_le_curvature`).** THE FORCE AND THE CURVATURE: FROM
    the sign of the force on the two faces of the first coordinate, the box mean of the square
    of the force is at most the box mean of the curvature. -/
theorem boxProbExpect_succ_force_sq_le_curvature {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du d2u : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hd2u : Continuous d2u)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hdud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ du (Fin.cons s xs)) (d2u (Fin.cons x₀ xs)) x₀)
    (hb : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) → 0 ≤ du (Fin.cons b xs))
    (ha : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) → du (Fin.cons a xs) ≤ 0) :
    boxProbExpect (D + 1) a b u (fun x ↦ du x ^ 2) ≤ boxProbExpect (D + 1) a b u d2u := by
  have hZ : 0 < boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) :=
    boxPartition_pos hlt hu
  have hibp := boxProbExpect_succ_ibp hlt.le D (g := du) (dg := d2u) hu hdu hdu hd2u hud hdud
  have hfc : ∀ c : ℝ, Continuous fun xs : Fin D → ℝ ↦
      du (Fin.cons c xs) * Real.exp (-u (Fin.cons c xs)) := fun c ↦
    (hdu.comp (continuous_cons_fixed D c)).mul
      (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D c)).neg)
  have hFb : 0 ≤ boxIterIntegral D a b
      (fun xs ↦ du (Fin.cons b xs) * Real.exp (-u (Fin.cons b xs))) :=
    boxIterIntegral_nonneg_on_box hlt.le D (hfc b)
      (fun xs hxs ↦ mul_nonneg (hb xs hxs) (Real.exp_pos _).le)
  have hFa : 0 ≤ boxIterIntegral D a b
      (fun xs ↦ -(du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs)))) :=
    boxIterIntegral_nonneg_on_box hlt.le D (hfc a).neg
      (fun xs hxs ↦ by
        have h := mul_nonneg (neg_nonneg.mpr (ha xs hxs)) (Real.exp_pos (-u (Fin.cons a xs))).le
        linarith)
  have hFa' : boxIterIntegral D a b
      (fun xs ↦ -(du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs)))) =
      -boxIterIntegral D a b
        (fun xs ↦ du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs))) := by
    have e : (fun xs : Fin D → ℝ ↦ -(du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs)))) =
        fun xs ↦ (-1 : ℝ) * (du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs))) := by
      funext xs
      ring
    rw [e, boxIterIntegral_const_mul_left D a b (-1)
      (f := fun xs ↦ du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs))) (hfc a)]
    ring
  rw [hFa'] at hFa
  have hsplit : boxProbExpect (D + 1) a b u (fun x ↦ d2u x - du x * du x) =
      boxProbExpect (D + 1) a b u d2u - boxProbExpect (D + 1) a b u (fun x ↦ du x ^ 2) := by
    have e : (fun x : Fin (D + 1) → ℝ ↦ du x * du x) = fun x ↦ du x ^ 2 := by
      funext x
      ring
    rw [boxProbExpect_sub (φ := d2u) (ψ := fun x ↦ du x * du x) hu hd2u (hdu.mul hdu), e]
  rw [hsplit] at hibp
  have hnn : 0 ≤ (boxIterIntegral D a b
        (fun xs ↦ du (Fin.cons b xs) * Real.exp (-u (Fin.cons b xs))) -
      boxIterIntegral D a b
        (fun xs ↦ du (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs)))) /
      boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) :=
    div_nonneg (by linarith) hZ.le
  linarith

/-! ## Section 2 (`BCM2`). Cramér-Rao with the mean curvature -/

/-- **`BCM2` (`boxProbExpect_succ_cramerRao_curvature`).** CRAMÉR-RAO ON A BOX WITH THE MEAN
    CURVATURE: with `m` the box mean of the first coordinate, the square of `1` minus the face
    defect is at most the variance of the first coordinate times the box mean of the
    curvature. -/
theorem boxProbExpect_succ_cramerRao_curvature {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du d2u : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hd2u : Continuous d2u)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hdud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ du (Fin.cons s xs)) (d2u (Fin.cons x₀ xs)) x₀)
    (hb : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) → 0 ≤ du (Fin.cons b xs))
    (ha : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) → du (Fin.cons a xs) ≤ 0) :
    (1 - ((b - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) * faceWeight D a b u b -
          (a - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x))) ^ 2 ≤
      boxProbExpect (D + 1) a b u
          (fun x ↦ (x 0 - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) ^ 2) *
        boxProbExpect (D + 1) a b u d2u := by
  have hcr := boxProbExpect_succ_cramerRao hlt D hu hdu hud 0
  have e : (fun x : Fin (D + 1) → ℝ ↦ (du x - 0) ^ 2) = fun x ↦ du x ^ 2 := by
    funext x
    rw [sub_zero]
  rw [e] at hcr
  have hfc := boxProbExpect_succ_force_sq_le_curvature hlt D hu hdu hd2u hud hdud hb ha
  have hV : 0 ≤ boxProbExpect (D + 1) a b u
      (fun x ↦ (x 0 - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) ^ 2) :=
    boxProbExpect_nonneg hlt hu (((continuous_apply 0).sub continuous_const).pow 2)
      (fun x _ ↦ sq_nonneg _)
  exact hcr.trans (mul_le_mul_of_nonneg_left hfc hV)

/-- **`BCM3` (`boxProbExpect_succ_variance_mul_curvature_ge`).** THE VARIANCE OF THE FIRST
    COORDINATE TIMES THE MEAN CURVATURE: in the form `E[x₀²] − E[x₀]²` of the variance, which
    the stiffness of a box marginal under a Gaussian kernel reads (roots 983, 984):
    `(1 − δ)² ≤ (E[x₀²] − E[x₀]²) E[d2u]`. -/
theorem boxProbExpect_succ_variance_mul_curvature_ge {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du d2u : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hd2u : Continuous d2u)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hdud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ du (Fin.cons s xs)) (d2u (Fin.cons x₀ xs)) x₀)
    (hb : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) → 0 ≤ du (Fin.cons b xs))
    (ha : ∀ xs : Fin D → ℝ, (∀ i, xs i ∈ Set.Icc a b) → du (Fin.cons a xs) ≤ 0) :
    (1 - ((b - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) * faceWeight D a b u b -
          (a - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x))) ^ 2 ≤
      (boxProbExpect (D + 1) a b u (fun x ↦ x 0 ^ 2) -
          boxProbExpect (D + 1) a b u (fun x ↦ x 0) ^ 2) *
        boxProbExpect (D + 1) a b u d2u := by
  have h := boxProbExpect_succ_cramerRao_curvature hlt D hu hdu hd2u hud hdud hb ha
  have hc := boxProbExpect_centered_sq hlt hu (f := fun x : Fin (D + 1) → ℝ ↦ x 0)
    (continuous_apply 0) (boxProbExpect (D + 1) a b u (fun x ↦ x 0)) rfl
  rw [hc] at h
  exact h

end

end Aperanton.BoxCramerRaoWithMeanCurvature4D
