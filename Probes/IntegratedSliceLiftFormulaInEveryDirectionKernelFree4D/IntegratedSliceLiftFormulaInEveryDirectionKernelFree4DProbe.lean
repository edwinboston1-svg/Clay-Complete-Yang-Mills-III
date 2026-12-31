import Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D

/-!
# Probe of the lift formula along every direction of a block (known answers)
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
open Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
open Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D

/- PROBE 1 (no fine weight, no kernel): at the sharpness `0` and `dW = 0` the fibre force in
   every coordinate is `0`. -/
example {D : ℕ} (y c : Fin D → ℝ) (t : ℝ) (i : Fin D) (x : Fin D → ℝ) :
    fibreForceCoord (fun _ _ ↦ 0) 0 y c t i x = 0 := by
  unfold fibreForceCoord
  ring

/- PROBE 2 (the flat fine weight): the first variation of the integrated slice along every
   direction exists, and its value is tied to the face term alone (the mean fine force is the
   mean of `Σ_i c_i 0`). -/
example {a b : ℝ} (hlt : a < b) {D : ℕ} (α : ℝ) (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ boxMarginalNegLog D a b
          (fun x σ ↦ blockKernelPotential (fun _ ↦ 0)
            (fun (j : Fin D) (z : Fin D → ℝ) ↦ z j) α y c σ x) τ) Dv t := by
  obtain ⟨Dv, hD, _⟩ := dir_boxMarginal_first_variation hlt (W := fun _ ↦ 0)
    (dW := fun _ _ ↦ 0) continuous_const (fun _ ↦ continuous_const)
    (fun _ _ s ↦ hasDerivAt_const s 0) α y c t
  exact ⟨Dv, hD⟩
