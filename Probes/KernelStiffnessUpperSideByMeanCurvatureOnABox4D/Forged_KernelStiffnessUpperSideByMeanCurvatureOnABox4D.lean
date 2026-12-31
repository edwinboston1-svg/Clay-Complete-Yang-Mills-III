import Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D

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

/- FORGED CONTROL. A false claim that must be rejected: the derivative of the fibre potential in
   the first coordinate claimed to be the derivative `dW` of the fine weight alone, the kernel's
   pull `−α (y₀ + t − x₀)` left out. By the module's law the derivative is the fibre force
   `dW − α (y₀ + t − x₀)`; the two agree only at the sharpness `0` or at the kernel's centre.
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {D : ℕ} {W dW : (Fin (D + 1) → ℝ) → ℝ}
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) (x₀ : ℝ) (xs : Fin D → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons s xs))
      (dW (Fin.cons x₀ xs)) x₀ := by
  have htrue := hasDerivAt_blockKernelPotential_firstCoord hWd α y t x₀ xs
  exact htrue
