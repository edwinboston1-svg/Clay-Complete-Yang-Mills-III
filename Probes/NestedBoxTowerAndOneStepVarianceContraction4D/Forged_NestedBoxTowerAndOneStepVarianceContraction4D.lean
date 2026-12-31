import Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D

/- FORGED CONTROL. A false claim that must be rejected: the variance of the conditional mean is
   claimed with the factor `ℓ^2 / (ℓ^2 + 2 κ^2)`, smaller than the factor the module proves. -/
example {a b κ ℓ Bu : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) {D' D : ℕ}
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {C : (Fin D' → ℝ) → ℝ} {E₀ u : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hC : Continuous C)
    (hE : Continuous E₀) (hu : Continuous u)
    (hν : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      C (fun j ↦ (y j + y' j) / 2) +
          boxFreeEnergy D a b (fun x ↦ A (fun j ↦ (y j + y' j) / 2) x + E₀ x) ≤
        ((C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x)) +
            (C y' + boxFreeEnergy D a b (fun x ↦ A y' x + E₀ x))) / 2 -
          (κ / 8) * ∑ j : Fin D', (y j - y' j) ^ 2)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A y (fun i ↦ (x i + x' i) / 2) + E₀ (fun i ↦ (x i + x' i) / 2) ≤
        ((A y x + E₀ x) + (A y x' + E₀ x')) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hX : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hub : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |u x| ≤ Bu) :
    boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) -
        (boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u)) ^ 2 ≤
      ℓ ^ 2 / (ℓ ^ 2 + 2 * κ ^ 2) *
        (boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
            (fun x ↦ u x ^ 2) -
          (boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
            u) ^ 2) :=
  condMean_variance_contraction hlt hκ hℓ hA hC hE hu hν hsc hX hub
