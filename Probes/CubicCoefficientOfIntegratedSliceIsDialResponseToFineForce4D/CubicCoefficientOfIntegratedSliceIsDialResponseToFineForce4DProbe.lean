import Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D

/-!
# Probe of the cubic coefficient of the integrated slice (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxCramerRaoWithMeanCurvature4D
open Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D
open Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D

/- PROBE 1 (the flat potential): the force is `0`, so its mean is `0`, and the mean force law
   reads that the two faces of the flat box have the same weight over the normaliser. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) :
    (faceWeight D a b (fun _ ↦ 0) b - faceWeight D a b (fun _ ↦ 0) a) /
        boxIterIntegral (D + 1) a b
          (fun x ↦ Real.exp (-(fun _ : Fin (D + 1) → ℝ ↦ (0 : ℝ)) x)) = 0 := by
  have h := boxProbExpect_succ_force_mean_eq hlt.le D (u := fun _ ↦ 0) (du := fun _ ↦ 0)
    continuous_const continuous_const (fun x₀ _ ↦ hasDerivAt_const x₀ 0)
  rw [boxProbExpect_const hlt continuous_const 0] at h
  linarith

/- PROBE 2 (the stiffness `0`): the law of the third centred moment at `κ = 0` reads that the
   covariance of the squared deviation with the force is the combination of the two face terms:
   the Stein identity of the box at the observable `(x₀ − m)²`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (m : ℝ) (hm : m = boxProbExpect (D + 1) a b u (fun x ↦ x 0)) :
    boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - 0 * x 0)) -
        boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) *
          boxProbExpect (D + 1) a b u (fun x ↦ du x - 0 * x 0) =
      (faceWeight D a b u b - faceWeight D a b u a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) *
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) -
        ((b - m) ^ 2 * faceWeight D a b u b - (a - m) ^ 2 * faceWeight D a b u a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) := by
  have h := boxProbExpect_succ_centredCube_mul_eq hlt D hu hdu hud 0 m hm
  rw [zero_mul] at h
  linarith

/- PROBE 3 (a centred cube): for the constant function `c` the centred third moment at
   `m = c` is `c³ − 3 c² c + 2 c³ = 0`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) {U : (Fin D → ℝ) → ℝ} (hU : Continuous U) (c : ℝ) :
    boxProbExpect D a b U (fun x ↦ ((fun _ : Fin D → ℝ ↦ c) x - c) ^ 3) = 0 := by
  have h := boxProbExpect_centred_cube hlt hU (f := fun _ ↦ c) continuous_const c
    (boxProbExpect_const hlt hU c).symm
  rw [h, boxProbExpect_const hlt hU (c ^ 3), boxProbExpect_const hlt hU (c ^ 2)]
  ring
