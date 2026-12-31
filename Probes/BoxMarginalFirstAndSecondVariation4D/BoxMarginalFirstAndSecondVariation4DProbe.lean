import Aperanton.BoxMarginalFirstAndSecondVariation4D

/-!
# Probe of the two variations of the marginal of a box (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D

/- PROBE 1 (a potential that does not read the box): for `Φ τ x = sin τ` the effective
   potential is `sin τ` plus a constant, and its derivative is `cos t`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun (_ : Fin D → ℝ) (σ : ℝ) ↦ Real.sin σ) τ)
      (Real.cos t) t := by
  have h := hasDerivAt_boxMarginalNegLog_param hlt D
    (Φ := fun τ (_ : Fin D → ℝ) ↦ Real.sin τ) (Φ₁ := fun τ (_ : Fin D → ℝ) ↦ Real.cos τ)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (C0 := 1) (C1 := 1)
    (fun τ _ ↦ Real.abs_sin_le_one τ) (fun τ _ ↦ Real.abs_cos_le_one τ)
    (fun τ _ ↦ Real.hasDerivAt_sin τ) t
  rw [boxProbExpect_const hlt continuous_const (Real.cos t)] at h
  exact h

/- PROBE 2 (the same potential, the second variation): the variance of a constant is 0, so
   the derivative of the box mean of `cos τ` is `- sin t`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxProbExpect D a b (fun (_ : Fin D → ℝ) ↦ Real.sin τ)
        (fun (_ : Fin D → ℝ) ↦ Real.cos τ)) (-Real.sin t) t := by
  have h := hasDerivAt_boxProbExpect_param hlt D
    (Φ := fun τ (_ : Fin D → ℝ) ↦ Real.sin τ) (Φ₁ := fun τ (_ : Fin D → ℝ) ↦ Real.cos τ)
    (Φ₂ := fun τ (_ : Fin D → ℝ) ↦ -Real.sin τ)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (C0 := 1) (C1 := 1) (C2 := 1)
    (fun τ _ ↦ Real.abs_sin_le_one τ) (fun τ _ ↦ Real.abs_cos_le_one τ)
    (fun τ _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one τ)
    (fun τ _ ↦ Real.hasDerivAt_sin τ) (fun τ _ ↦ Real.hasDerivAt_cos τ) t
  rw [boxProbExpect_const hlt continuous_const (-Real.sin t),
    boxProbExpect_const hlt continuous_const (Real.cos t ^ 2),
    boxProbExpect_const hlt continuous_const (Real.cos t)] at h
  simpa using h

/- PROBE 3 (the variance of a constant is 0 and the bound of the softening is met): for a
   constant `c` the box variance is `c ^ 2 - c ^ 2 = 0`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) (c : ℝ) :
    boxProbExpect D a b W (fun _ ↦ c ^ 2) - boxProbExpect D a b W (fun _ ↦ c) ^ 2 = 0 := by
  rw [boxProbExpect_const hlt hW (c ^ 2), boxProbExpect_const hlt hW c, sub_self]
