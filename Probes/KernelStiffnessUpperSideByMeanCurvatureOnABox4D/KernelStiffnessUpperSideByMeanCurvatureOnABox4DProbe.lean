import Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D

/-!
# Probe of the upper side of the stiffness on a chart box (known answers)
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

/- PROBE 1 (the flat fine weight, the kernel's centre inside the box in the first coordinate):
   the fibre force points outward on the two faces, and the upper side reads
   `α² (1 − δ)² ≤ (α − Dv) (0 + α)`: with a face defect near `0` the integrated slice of a flat
   weight has a stiffness near `0`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) {α : ℝ} (hα : 0 ≤ α) (y : Fin (D + 1) → ℝ) (t : ℝ)
    (hya : a ≤ y 0 + t) (hyb : y 0 + t ≤ b) :
    ∃ Dv : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ boxProbExpect (D + 1) a b
          (blockKernelPotential (fun _ ↦ 0) (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ)
          (blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ)) Dv t := by
  obtain ⟨Dv, hD, _⟩ := firstCoord_kernel_stiffness_upper_side hlt D
    (W := fun _ ↦ 0) (dW := fun _ ↦ 0) (d2W := fun _ ↦ 0)
    continuous_const continuous_const continuous_const
    (fun x₀ _ ↦ hasDerivAt_const x₀ 0) (fun x₀ _ ↦ hasDerivAt_const x₀ 0) α y t
    (fun xs _ ↦ by
      have h := mul_nonneg hα (sub_nonneg.mpr hyb)
      simp only [firstCoordFibreForce, Fin.cons_zero]
      linarith)
    (fun xs _ ↦ by
      have h := mul_nonneg hα (sub_nonneg.mpr hya)
      simp only [firstCoordFibreForce, Fin.cons_zero]
      linarith)
  exact ⟨Dv, hD⟩

/- PROBE 2 (the first unit vector): its squared length is `1`, and the block variable of the
   identity block map along it is the first coordinate. -/
example (D : ℕ) (x : Fin (D + 1) → ℝ) :
    blockVariable (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) x = x 0 :=
  congrFun (blockVariable_id_single_zero D) x
