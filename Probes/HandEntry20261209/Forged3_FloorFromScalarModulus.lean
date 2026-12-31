import Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

set_option autoImplicit false

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

/- FORGED CONTROL. A false claim that must be rejected: the floor of the stiffness FROM a scalar
   modulus `κ` claimed at the curvature `κ` itself, the constant `Λ` of the block map left
   out. For the fine weight `(κ / 2) x²` in one coordinate and the block map `B x = s x`, so
   `Λ = s²`, the stiffness on the whole line is the Schur value of the curvature `κ / s²`, which
   for `s > 1` is below the Schur value of `κ`; on a long box it is as near to it as wished
   (argued: the marginal of a Gaussian weight under a Gaussian kernel). By the module's law
   the curvature is `κ / Λ`. The statement that holds is taken from the module's law first;
   the false claim is then compared with it. -/
example {a b : ℝ} (hlt : a < b) {D m : ℕ}
    {W : (Fin D → ℝ) → ℝ} {B : Fin m → (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hB : ∀ j, Continuous (B j))
    (hBmid : ∀ (j : Fin m) (x x' : Fin D → ℝ),
      B j (fun i ↦ (x i + x' i) / 2) = (B j x + B j x') / 2)
    {α κ Λ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hΛ : 0 < Λ)
    (hBlip : ∀ x x' : Fin D → ℝ,
      ∑ j : Fin m, (B j x - B j x') ^ 2 ≤ Λ * ∑ i : Fin D, (x i - x' i) ^ 2)
    (y c : Fin m → ℝ) (t : ℝ) (hS : 0 < ∑ j : Fin m, c j ^ 2)
    (hWsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + x' i) / 2) ≤ (W x + W x') / 2 -
        (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2) :
    (κ - κ ^ 2 / (α + κ)) * (∑ j : Fin m, c j ^ 2) ≤
      α * (∑ j : Fin m, c j ^ 2) -
        α ^ 2 * (boxProbExpect D a b (blockKernelPotential W B α y c t)
            (fun x ↦ blockVariable B c x ^ 2) -
          boxProbExpect D a b (blockKernelPotential W B α y c t) (blockVariable B c) ^ 2) := by
  have htrue := blockKernel_stiffness_lower_of_scalarModulus hlt hW hB hBmid hα hκ hΛ hBlip
    y c t hS hWsc
  exact htrue
