import Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

/- PROBE. Known answers of the stiffness on a mode.
   (1) The Schur value at `α = lam = 2` is `1 = 2 − 4 / 4`.
   (2) At `α = 4`, `lam = 2` the smooth-mode value `2 − 4 / 4 = 1` is at most the Schur value
       `8 / 6`.
   (3) A matrix block map takes midpoints to midpoints: the kernel's term of a matrix has the
       exact midpoint defect `(α / 8) |M x − M x'|²`.
   (4) A mode of curvature `0` (a fine weight that is midpoint convex and no more): the lower
       side reads `α |c|² − α² |c|² / (0 |c|² + α)`. -/

example : (2 : ℝ) * 2 / (2 + 2) = 2 - 2 ^ 2 / (2 + 2) :=
  schurValue_eq (by norm_num) (by norm_num)

example : (2 : ℝ) - 2 ^ 2 / 4 ≤ 4 * 2 / (4 + 2) :=
  schurValue_ge (by norm_num) (by norm_num)

example {D m : ℕ} (M : Fin m → Fin D → ℝ) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ)
    (x x' : Fin D → ℝ) :
    (α / 2) * ∑ j : Fin m, (y j + t * c j - ∑ i : Fin D, M j i * ((x i + x' i) / 2)) ^ 2 =
      ((α / 2) * ∑ j : Fin m, (y j + t * c j - ∑ i : Fin D, M j i * x i) ^ 2 +
        (α / 2) * ∑ j : Fin m, (y j + t * c j - ∑ i : Fin D, M j i * x' i) ^ 2) / 2 -
        (α / 8) *
          ∑ j : Fin m, (∑ i : Fin D, M j i * x i - ∑ i : Fin D, M j i * x' i) ^ 2 :=
  blockKernelTerm_midpoint_eq (B := fun j z ↦ ∑ i : Fin D, M j i * z i)
    (fun j z z' ↦ by
      change ∑ i : Fin D, M j i * ((z i + z' i) / 2) =
        (∑ i : Fin D, M j i * z i + ∑ i : Fin D, M j i * z' i) / 2
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring) α y c t x x'

example {a b : ℝ} (hlt : a < b) {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α : ℝ} (hα : 0 < α) (y c : Fin m → ℝ) (t : ℝ) (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hconv : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2) :
    α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * ((∑ j : Fin m, c j ^ 2) / (0 * (∑ j : Fin m, c j ^ 2) + α)) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) :=
  blockKernel_stiffness_lower_on_mode hlt hW hB hBmid hα le_rfl y c t hS
    (fun x x' hx hx' ↦ by
      have h := hconv x x' hx hx'
      have h0 : (0 : ℝ) / 8 * (blockVariable B c x - blockVariable B c x') ^ 2 = 0 := by ring
      rw [h0]
      linarith)
