import Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D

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

/- FORGED CONTROL. A false claim that must be rejected: `κ` times the third centred moment of
   the first coordinate claimed to be minus the covariance of the squared deviation with the
   anharmonic force, the two face terms left out. For `u = (κ / 2) (x₀ − c)²` in one variable the
   anharmonic force `∂₀u − κ x₀ = −κ c` is a constant and the covariance is `0`, while a Gaussian
   cut by a box that is not centred at `c` has a third centred moment that is not `0`: by the
   module's law it is the combination of the two face terms over `κ`. The statement that holds
   is taken from the module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (κ m : ℝ) (hm : m = boxProbExpect (D + 1) a b u (fun x ↦ x 0)) :
    κ * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 3) =
      -(boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0)) -
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) *
            boxProbExpect (D + 1) a b u (fun x ↦ du x - κ * x 0)) := by
  have htrue := boxProbExpect_succ_centredCube_mul_eq hlt D hu hdu hud κ m hm
  exact htrue
