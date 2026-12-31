import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

/- FORGED CONTROL. A false claim that must be rejected: the second variation of the marginal
   of a box under a Gaussian kernel claimed to be at least the kernel's sharpness `α |c|²`,
   the softening by the fine weight left out. By the module's law it is at most `α |c|²`, so
   the claim would force the variance of the kernel force under the fibre to be `0`; the
   lower end that holds is the parallel sum `(κ₀ α / (κ₀ + α)) |c|²`. The statement that holds
   is taken from the module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    {κ₀ α : ℝ} (hα : 0 ≤ α) (hκα : 0 < κ₀ + α)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤
        (W x + W x') / 2 - (κ₀ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (kernelLinePotential D W α y c τ)
        (kernelLineForce D α y c τ)) Dv t ∧
      α * ∑ i : Fin D, c i ^ 2 ≤ Dv := by
  obtain ⟨Dv, hD, hlo, _⟩ :=
    kernelLine_boxMarginal_stiffness_sandwich hlt D hW hα hκα hsc y c t
  have htrue : κ₀ * α / (κ₀ + α) * ∑ i : Fin D, c i ^ 2 ≤ Dv := hlo
  have hclaim : α * ∑ i : Fin D, c i ^ 2 ≤ Dv := htrue
  exact ⟨Dv, hD, hclaim⟩
