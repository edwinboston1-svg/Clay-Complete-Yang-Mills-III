import Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/-!
# Probe of the stiffness under a block kernel and of its cumulant responses (known answers)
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
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D

/- PROBE 1 (the kernel switched off): at the sharpness `0` the box mean of the force does not
   move along the line. -/
example {a b : ℝ} (hlt : a < b) {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hB : ∀ j, Continuous (B j))
    (y c : Fin m → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxProbExpect D a b (blockKernelPotential W B 0 y c τ)
        (blockKernelForce B 0 y c τ)) 0 t := by
  have h := blockKernel_boxMarginal_second_variation hlt hW hB 0 y c t
  exact h.congr_deriv (by ring)

/- PROBE 2 (a block map that does not read the fine field): the block variable is a constant,
   its Lipschitz constant is `0`, and the stiffness is the kernel's `α |c|²` exactly. -/
example {a b : ℝ} (hlt : a < b) {D m : ℕ} {W : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (b₀ : Fin m → ℝ) (α : ℝ) (y c : Fin m → ℝ) (t : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      blockKernelPotential W (fun j _ ↦ b₀ j) α y c t (fun i ↦ (x i + x' i) / 2) ≤
        (blockKernelPotential W (fun j _ ↦ b₀ j) α y c t x +
            blockKernelPotential W (fun j _ ↦ b₀ j) α y c t x') / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2) :
    α * ∑ j : Fin m, c j ^ 2 -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W (fun j _ ↦ b₀ j) α y c t)
            (fun x ↦ blockVariable (fun j (_ : Fin D → ℝ) ↦ b₀ j) c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W (fun j _ ↦ b₀ j) α y c t)
            (blockVariable (fun j (_ : Fin D → ℝ) ↦ b₀ j) c) ^ 2) =
      α * ∑ j : Fin m, c j ^ 2 := by
  obtain ⟨hlo, hhi⟩ := blockKernel_stiffness_sandwich hlt hW
    (B := fun j (_ : Fin D → ℝ) ↦ b₀ j) (fun _ ↦ continuous_const) α y c t hκ le_rfl hsc
    (fun x x' _ _ ↦ by simp [blockVariable])
  have h0 : α ^ 2 * ((0 : ℝ) ^ 2 / κ) = 0 := by simp
  linarith

/- PROBE 3 (an affine image with the slope `0` is a constant): its variance is `0`. -/
example {a b : ℝ} (hlt : a < b) {D : ℕ} {U h : (Fin D → ℝ) → ℝ} (hU : Continuous U)
    (hh : Continuous h) (A : ℝ) :
    boxProbExpect D a b U (fun x ↦ (A + 0 * h x) ^ 2) -
      boxProbExpect D a b U (fun x ↦ A + 0 * h x) ^ 2 = 0 := by
  rw [boxVariance_affine hlt hU hh A 0]
  ring
