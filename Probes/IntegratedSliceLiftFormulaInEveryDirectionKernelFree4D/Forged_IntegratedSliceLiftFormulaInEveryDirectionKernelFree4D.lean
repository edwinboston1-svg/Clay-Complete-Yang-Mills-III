import Aperanton.IntegratedSliceLiftFormulaInEveryDirectionKernelFree4D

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

/- FORGED CONTROL. A false claim that must be rejected: the fibre force along `c` claimed to be
   the fine force along `c` alone, the kernel force left out. By the module's law the fibre force
   along `c` is the fine force along `c` MINUS the kernel force; the two agree only where the
   kernel force is `0` (the sharpness `0`, or the fibre point at the kernel's centre along `c`).
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {D : ℕ} (dW : Fin D → (Fin D → ℝ) → ℝ) (α : ℝ) (y c : Fin D → ℝ) (t : ℝ)
    (x : Fin D → ℝ) :
    ∑ i, c i * fibreForceCoord dW α y c t i x = ∑ i, c i * dW i x := by
  have htrue := sum_mul_fibreForceCoord dW α y c t x
  exact htrue
