import Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

/-!
# Probe of the integration by parts on a box with its face terms (known answers)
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

/- PROBE 1 (a constant function): its derivative in the first coordinate is `0` and its two
   face integrals are equal, so the box integral of `0` is `0`. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ) (c : ℝ) :
    boxIterIntegral (D + 1) a b (fun _ ↦ (0 : ℝ)) = 0 := by
  have h := boxIterIntegral_succ_deriv_eq_faces hab D
    (G := fun _ : Fin (D + 1) → ℝ ↦ c) (dG := fun _ ↦ 0) continuous_const continuous_const
    (fun x₀ _ ↦ hasDerivAt_const x₀ c)
  rw [sub_self] at h
  exact h

/- PROBE 2 (the flat potential): the virial reads that the box of dimension `D + 1` has the
   volume `b − a` times the volume of its face: `((b − m) W − (a − m) W) / Z = 1`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) (m : ℝ) :
    ((b - m) * faceWeight D a b (fun _ ↦ 0) b - (a - m) * faceWeight D a b (fun _ ↦ 0) a) /
      boxIterIntegral (D + 1) a b
        (fun x ↦ Real.exp (-(fun _ : Fin (D + 1) → ℝ ↦ (0 : ℝ)) x)) = 1 := by
  have h := boxProbExpect_succ_virial_eq hlt.le D (u := fun _ ↦ 0) (du := fun _ ↦ 0)
    continuous_const continuous_const (fun x₀ _ ↦ hasDerivAt_const x₀ 0) m
  have e : (fun x : Fin (D + 1) → ℝ ↦ 1 - (x 0 - m) * (0 : ℝ)) = fun _ ↦ 1 := by
    funext x
    ring
  rw [e, boxProbExpect_const hlt continuous_const 1] at h
  exact h.symm
