import Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D

/-- The exchange of two nested box integrals, for a function of the two groups of
    coordinates. -/
example {a b : ℝ} (hab : a ≤ b) (D' D : ℕ) {f : (Fin D' → ℝ) → ℝ} {g : (Fin D → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    boxIterIntegral D' a b (fun y ↦ boxIterIntegral D a b (fun x ↦ f y * g x)) =
      boxIterIntegral D a b (fun x ↦ boxIterIntegral D' a b (fun y ↦ f y * g x)) :=
  boxIterIntegral_swap hab D' D (K := fun y x ↦ f y * g x)
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd))

/-- The known answer with no coupling (`A = 0`): the tower identity for two uncoupled boxes. -/
example {a b : ℝ} (hlt : a < b) {D' D : ℕ} {C : (Fin D' → ℝ) → ℝ} {E₀ ψ : (Fin D → ℝ) → ℝ}
    (hC : Continuous C) (hE : Continuous E₀) (hψ : Continuous ψ) :
    boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ 0 + E₀ x))
        (fun _ ↦ boxProbExpect D a b (fun x ↦ 0 + E₀ x) ψ) =
      boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + 0)) ψ :=
  boxProbExpect_tower (A := fun _ _ ↦ 0) hlt continuous_const hC hE hψ

/-- The known answer with the cross constant `0`: the factor of the contraction is `0`. -/
example (κ : ℝ) (hκ : 0 < κ) : (0 : ℝ) ^ 2 / ((0 : ℝ) ^ 2 + κ ^ 2) = 0 := by
  have h : (0 : ℝ) ^ 2 + κ ^ 2 ≠ 0 := by positivity
  simp

/-- The factor of the contraction is below one for every modulus `κ > 0`. -/
example (κ ℓ : ℝ) (hκ : 0 < κ) : ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2) < 1 := by
  have h : 0 < ℓ ^ 2 + κ ^ 2 := by positivity
  rw [div_lt_one h]
  nlinarith [pow_pos hκ 2]
