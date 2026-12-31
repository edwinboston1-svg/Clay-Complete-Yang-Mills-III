import Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D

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
open Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
open Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D

/- FORGED CONTROL. A false claim that must be rejected: the mean force along a direction
   claimed to be `0`, the face term left out. In one variable with `u = −x` on `[0, 1]` the
   force is `−1` and its mean is `−1`. By the module's law the mean force along `w`, times
   `b − a`, is minus the sum of the face terms. The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) {D : ℕ} (w : Fin D → ℝ)
    {u : (Fin D → ℝ) → ℝ} {du : Fin D → (Fin D → ℝ) → ℝ}
    (hu : Continuous u) (hdu : ∀ i, Continuous (du i))
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ u (Function.update x i r)) (du i (Function.update x i s)) s) :
    (b - a) * boxProbExpect D a b u (fun x ↦ ∑ i, w i * du i x) = 0 := by
  have htrue := dir_force_mean_eq hlt w hu hdu hud
  exact htrue
