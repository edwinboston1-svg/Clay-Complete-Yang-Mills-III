import Aperanton.LayerSchurModulusAndExteriorFadingRate4D

open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D

/- FORGED CONTROL. It must fail on its claim: the free energy of an integrated layer is claimed
   to keep the WHOLE modulus `m_y` of the coupling, without the Schur term `ℓ² / κ` that the
   integration takes away. -/
example {D D' : ℕ} {a b a' b' κ ℓ m_y : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H₀ : (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → Continuous fun x ↦ A y x + H₀ x)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') →
      MidConvexOn D a b (fun x ↦ A y x + H₀ x) κ)
    (hmy : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A (fun j ↦ (y j + y' j) / 2) x ≤
        (A y x + A y' x) / 2 - (m_y / 8) * ∑ j : Fin D', (y j - y' j) ^ 2)
    (hA : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    MidConvexOn D' a' b' (fun y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H₀ x)) m_y :=
  midConvexOn_boxFreeEnergy_of_layer hlt hκ hℓ hc hsc hmy hA
