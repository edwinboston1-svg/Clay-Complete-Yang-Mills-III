import Aperanton.BoxCramerRaoWithMeanCurvature4D

/-!
# Probe of Cramér-Rao on a box with the mean curvature (known answers)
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
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxCramerRaoWithMeanCurvature4D

/- PROBE 1 (the flat potential): the curvature is `0`, so the bound forces `1` minus the face
   defect to be `0`: the face defect of the flat box is `1`, which the exact virial of root 988
   reads independently (the box of dimension `D + 1` has the volume `b − a` times its face). -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) :
    (1 - ((b - boxProbExpect (D + 1) a b (fun _ ↦ 0) (fun x ↦ x 0)) *
              faceWeight D a b (fun _ ↦ 0) b -
            (a - boxProbExpect (D + 1) a b (fun _ ↦ 0) (fun x ↦ x 0)) *
              faceWeight D a b (fun _ ↦ 0) a) /
          boxIterIntegral (D + 1) a b
            (fun x ↦ Real.exp (-(fun _ : Fin (D + 1) → ℝ ↦ (0 : ℝ)) x))) ^ 2 ≤ 0 := by
  have h := boxProbExpect_succ_cramerRao_curvature hlt D
    (u := fun _ ↦ 0) (du := fun _ ↦ 0) (d2u := fun _ ↦ 0)
    continuous_const continuous_const continuous_const
    (fun x₀ _ ↦ hasDerivAt_const x₀ 0) (fun x₀ _ ↦ hasDerivAt_const x₀ 0)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  rw [boxProbExpect_const hlt continuous_const 0, mul_zero] at h
  exact h

/- PROBE 2 (a function that is `1` on the box): its box integral is not negative. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ) :
    0 ≤ boxIterIntegral D a b (fun _ : Fin D → ℝ ↦ (1 : ℝ)) :=
  boxIterIntegral_nonneg_on_box hab D continuous_const (fun _ _ ↦ zero_le_one)
