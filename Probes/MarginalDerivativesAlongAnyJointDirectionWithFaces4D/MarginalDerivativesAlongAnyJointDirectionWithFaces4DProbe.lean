import Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D

/-!
# Probe of the derivatives of a marginal along any joint direction (known answers)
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
open Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D

/- PROBE 1 (a potential that does not read the parameter, the fine direction `0`): the
   effective potential has a derivative in the parameter (root 983's first variation is the
   case `w = 0` of the law along a joint direction). -/
example {a b : ℝ} (hlt : a < b) {D : ℕ} {U : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (t : ℝ) (dU : Fin D → (Fin D → ℝ) → ℝ) (hdU : ∀ i, Continuous (dU i))
    (hxd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ U (Function.update x i r)) (dU i (Function.update x i s)) s) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x _ ↦ U x) τ) Dv t := by
  obtain ⟨Dv, hD, _⟩ := boxMarginal_first_variation_along_joint_direction hlt
    (fun _ : Fin D ↦ (0 : ℝ)) (Φ := fun _ ↦ U) (Φ₁ := fun _ _ ↦ 0) (dΦ := dU)
    (hU.comp continuous_snd) continuous_const (fun τ x ↦ hasDerivAt_const τ (U x)) t hdU hxd
  exact ⟨Dv, hD⟩

/- PROBE 2 (the flat potential): the mean force along every direction is the face term, and
   the force is `0`: the law is an identity between the mean of a sum of zeros and the sum of
   the face terms of the flat box. -/
example {a b : ℝ} (hlt : a < b) {D : ℕ} (w : Fin D → ℝ) :
    (b - a) * boxProbExpect D a b (fun _ ↦ 0)
        (fun x ↦ ∑ i, w i * (fun (_ : Fin D) (_ : Fin D → ℝ) ↦ (0 : ℝ)) i x) =
      -∑ i, w i *
        ((boxIterIntegral D a b
              (fun x ↦ (1 : ℝ) * Real.exp
                (-(fun _ : Fin D → ℝ ↦ (0 : ℝ)) (Function.update x i b))) -
            boxIterIntegral D a b
              (fun x ↦ (1 : ℝ) * Real.exp
                (-(fun _ : Fin D → ℝ ↦ (0 : ℝ)) (Function.update x i a)))) /
          boxIterIntegral D a b
            (fun x ↦ Real.exp (-(fun _ : Fin D → ℝ ↦ (0 : ℝ)) x))) :=
  dir_force_mean_eq hlt w (u := fun _ ↦ 0) (du := fun _ _ ↦ 0) continuous_const
    (fun _ ↦ continuous_const) (fun _ _ s ↦ hasDerivAt_const s 0)
