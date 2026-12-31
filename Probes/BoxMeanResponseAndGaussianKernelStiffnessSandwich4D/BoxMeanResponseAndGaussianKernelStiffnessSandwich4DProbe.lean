import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

/-!
# Probe of the mean response on a box and of the stiffness under a Gaussian kernel (known answers)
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

/- PROBE 1 (the kernel switched off): at the sharpness `0` the marginal does not read the
   line, and the second variation is `0`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤
        (W x + W x') / 2 - ((1 : ℝ) / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (kernelLinePotential D W 0 y c τ)
        (kernelLineForce D 0 y c τ)) Dv t ∧ Dv = 0 := by
  obtain ⟨Dv, hD, hlo, hhi⟩ := kernelLine_boxMarginal_stiffness_sandwich hlt D hW
    (κ₀ := 1) (α := 0) le_rfl (by norm_num) hsc y c t
  refine ⟨Dv, hD, ?_⟩
  have h1 : (1 : ℝ) * 0 / (1 + 0) * ∑ i : Fin D, c i ^ 2 = 0 := by norm_num
  have h2 : (0 : ℝ) * ∑ i : Fin D, c i ^ 2 = 0 := zero_mul _
  linarith

/- PROBE 2 (the quadratic two-block density at `κ₀ = 1`, `α = 1`): on every box the second
   variation along `c` lies between the parallel sum `1/2` and the sharpness `1`, per unit of
   `|c|²`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) (y c : Fin D → ℝ) (t : ℝ) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b
        (fun x ↦ gaussianTwoBlock D 1 1 x (fun i ↦ y i + τ * c i))
        (kernelLineForce D 1 y c τ)) Dv t ∧
      (1 / 2 : ℝ) * ∑ i : Fin D, c i ^ 2 ≤ Dv ∧ Dv ≤ ∑ i : Fin D, c i ^ 2 := by
  obtain ⟨Dv, hD, hlo, hhi⟩ := gaussianTwoBlock_line_stiffness_sandwich hlt D
    (κ₀ := 1) (α := 1) zero_le_one (by norm_num) y c t
  refine ⟨Dv, hD, ?_, ?_⟩
  · have h : (1 : ℝ) * 1 / (1 + 1) * ∑ i : Fin D, c i ^ 2 =
        (1 / 2 : ℝ) * ∑ i : Fin D, c i ^ 2 := by norm_num
    linarith
  · linarith

/- PROBE 3 (a potential that does not read the parameter): the box variance of an observable
   does not move, its derivative is `0`. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ) {W h : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hh : Continuous h) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ boxProbExpect D a b W (fun x ↦ h x ^ 2) -
        boxProbExpect D a b W h ^ 2) 0 t := by
  have hres := hasDerivAt_boxVariance_param hlt D (Φ := fun _ ↦ W) (Φ₁ := fun _ _ ↦ 0)
    (hW.comp continuous_snd) continuous_const (fun τ x ↦ hasDerivAt_const τ (W x)) hh t
  have e0 : boxProbExpect D a b W (fun _ ↦ (0 : ℝ)) = 0 := boxProbExpect_const hlt hW 0
  simp only [mul_zero, e0, sub_zero, neg_zero] at hres
  exact hres
