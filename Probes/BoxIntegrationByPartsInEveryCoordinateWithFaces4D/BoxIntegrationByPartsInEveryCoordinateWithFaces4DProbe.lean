import Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D

/-!
# Probe of the integration by parts on a box in every coordinate (known answers)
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
open Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D

/- PROBE 1 (a constant function, any coordinate): its derivative along the coordinate is `0`
   and the two frozen integrals are equal, so `(b − a)` times the box integral of `0` is `0`. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ) (i : Fin D) (c : ℝ) :
    (b - a) * boxIterIntegral D a b (fun _ : Fin D → ℝ ↦ (0 : ℝ)) = 0 := by
  have h := boxIterIntegral_coord_deriv_eq_faces hab D i
    (G := fun _ ↦ c) (dG := fun _ ↦ 0) continuous_const continuous_const
    (fun _ t ↦ hasDerivAt_const t c)
  rw [h, sub_self]

/- PROBE 2 (the flat potential and the observable `1`): the Schwinger-Dyson identity along
   every direction reads `0 = 0` term by term: the two frozen integrals of the weight `1`
   are equal in every coordinate. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ) (i : Fin D) :
    (b - a) * boxProbExpect D a b (fun _ ↦ 0) (fun _ ↦ (0 : ℝ) - 1 * 0) =
      (boxIterIntegral D a b
          (fun _ : Fin D → ℝ ↦ (1 : ℝ) * Real.exp (-(0 : ℝ))) -
        boxIterIntegral D a b
          (fun _ : Fin D → ℝ ↦ (1 : ℝ) * Real.exp (-(0 : ℝ)))) /
        boxIterIntegral D a b (fun _ : Fin D → ℝ ↦ Real.exp (-(0 : ℝ))) :=
  boxProbExpect_coord_ibp hab i (u := fun _ ↦ 0) (du := fun _ ↦ 0) (g := fun _ ↦ 1)
    (dg := fun _ ↦ 0) continuous_const continuous_const continuous_const continuous_const
    (fun _ t ↦ hasDerivAt_const t 0) (fun _ t ↦ hasDerivAt_const t 1)
