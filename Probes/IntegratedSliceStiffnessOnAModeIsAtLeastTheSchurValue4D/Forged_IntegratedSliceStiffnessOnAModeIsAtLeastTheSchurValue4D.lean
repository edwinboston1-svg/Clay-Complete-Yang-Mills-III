import Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

/- FORGED CONTROL. A false claim that must be rejected: the stiffness of the marginal on a
   mode claimed to be at least the whole curvature `lam |c|²` of the mode, the error
   `lam² / (α + lam)` left out. The stiffness of the marginal under a block kernel of
   sharpness `α` is at most `α |c|²` (root 984), so at `lam > α` the claim fails. By the
   module's law the stiffness is at least `(lam − lam² / (α + lam)) |c|²`. The statement that
   holds is taken from the module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) {D m : ℕ} {W : (Fin D → ℝ) → ℝ}
    {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W) (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (y c : Fin m → ℝ) (t : ℝ)
    (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hWmod : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (lam / (∑ j : Fin m, c j ^ 2) / 8) *
          (blockVariable B c x - blockVariable B c x') ^ 2) :
    lam * (∑ j : Fin m, c j ^ 2) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have htrue := blockKernel_stiffness_lower_on_eigenmode hlt hW hB hBmid hα hlam y c t hS hWmod
  exact htrue
