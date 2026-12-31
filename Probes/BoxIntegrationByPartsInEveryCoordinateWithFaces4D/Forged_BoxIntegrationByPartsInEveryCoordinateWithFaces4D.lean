import Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D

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

/- FORGED CONTROL. A false claim that must be rejected: the integration by parts in a
   coordinate claimed with no face term, `(b − a) E[dg − g du] = 0` for every observable. For the
   flat potential and `g = x_i − m` the mean of `dg − g du` is `1`. By the module's law the
   right side is the difference of the two frozen integrals over the normaliser. The statement
   that holds is taken from the module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hab : a ≤ b) {D : ℕ} (i : Fin D)
    {u du g dg : (Fin D → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (du (Function.update x i t)) t)
    (hgd : ∀ (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Function.update x i s)) (dg (Function.update x i t)) t) :
    (b - a) * boxProbExpect D a b u (fun x ↦ dg x - g x * du x) = 0 := by
  have htrue := boxProbExpect_coord_ibp hab i hu hdu hg hdg hud hgd
  exact htrue
