import Aperanton.BoxCramerRaoWithMeanCurvature4D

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

/- FORGED CONTROL. A false claim that must be rejected: the box mean of the square of the force
   claimed to be at most the box mean of the curvature with the sign of the force on the two
   faces left out. On the interval `[0, 1]` with `u x = -x` the force is `-1` and the curvature
   is `0`: the claim would read `1 ≤ 0`. By the module's law the bound holds FROM the two signs.
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du d2u : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hd2u : Continuous d2u)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hdud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ du (Fin.cons s xs)) (d2u (Fin.cons x₀ xs)) x₀) :
    boxProbExpect (D + 1) a b u (fun x ↦ du x ^ 2) ≤ boxProbExpect (D + 1) a b u d2u := by
  have htrue := boxProbExpect_succ_force_sq_le_curvature hlt D hu hdu hd2u hud hdud
  exact htrue
