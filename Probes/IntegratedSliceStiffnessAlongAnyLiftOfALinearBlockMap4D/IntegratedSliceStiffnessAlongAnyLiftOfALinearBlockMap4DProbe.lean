import Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessAlongAnyLiftOfALinearBlockMap4D

/- PROBE. Known answers of the lift formula for a linear block map.
   (1) A linear block map along one coordinate is affine in the coordinate.
   (2) The identity matrix carries `c` to `c`: the hypothesis of a lift has an instance.
   (3) At the flat fine weight the fibre force along a lift is minus the kernel force.
   (4) The flat fine weight has a first variation along every lift. -/

example {D m : ℕ} (j : Fin m) (x : Fin D → ℝ) (i : Fin D) (r : ℝ) :
    linBlock (fun (_ : Fin m) (_ : Fin D) ↦ (2 : ℝ)) j (Function.update x i r) =
      linBlock (fun (_ : Fin m) (_ : Fin D) ↦ (2 : ℝ)) j x + 2 * (r - x i) :=
  linBlock_update _ j x i r

example {D : ℕ} (c : Fin D → ℝ) (j : Fin D) :
    ∑ i : Fin D, (if j = i then (1 : ℝ) else 0) * c i = c j := by
  simp

example {D m : ℕ} (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j) (t : ℝ) (x : Fin D → ℝ) :
    ∑ i, w i * fibreForceCoordLin (fun _ _ ↦ (0 : ℝ)) M α y c t i x =
      -blockKernelForce (linBlock M) α y c t x := by
  rw [sum_mul_fibreForceCoordLin (fun _ _ ↦ (0 : ℝ)) M α y c w hlift t x]
  simp

example {a b : ℝ} (hlt : a < b) {D m : ℕ} (M : Fin m → Fin D → ℝ) (α : ℝ)
    (y c : Fin m → ℝ) (w : Fin D → ℝ)
    (hlift : ∀ j : Fin m, ∑ i : Fin D, M j i * w i = c j) (t : ℝ) :
    ∃ Dv : ℝ, HasDerivAt (fun τ : ℝ ↦ boxMarginalNegLog D a b
      (fun x σ ↦ blockKernelPotential (fun _ ↦ (0 : ℝ)) (linBlock M) α y c σ x) τ) Dv t := by
  obtain ⟨Dv, hD, -⟩ := linBlock_boxMarginal_first_variation_along_lift hlt
    (W := fun _ ↦ (0 : ℝ)) (dW := fun _ _ ↦ (0 : ℝ)) continuous_const
    (fun _ ↦ continuous_const) (fun _ _ s ↦ hasDerivAt_const s 0) M α y c w hlift t
  exact ⟨Dv, hD⟩
