import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

/- FORGED CONTROL. It must fail on its claim: the mixed difference of the free energy is
   claimed to be at most the mixed difference `m` of the density itself, WITHOUT the term
   `ℓ₁ * ℓ₂ / κ` that the integration over the box adds (the cross term of a Schur
   complement). -/
example {D : ℕ} {a b κ ℓ₁ ℓ₂ m : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂) {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Φ s t (fun i ↦ (x i + y i) / 2) ≤
        (Φ s t x + Φ s t y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s' t x - Φ s t x) - (Φ s' t y - Φ s t y)| ≤
        ℓ₁ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Φ s t' x - Φ s t x) - (Φ s t' y - Φ s t y)| ≤
        ℓ₂ * |t' - t| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      |(Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x)| ≤ m * |s' - s|) :
    |(boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
        (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0))| ≤ m :=
  boxFreeEnergy_abs_mixed_difference_le hlt hκ hℓ₁ hℓ₂ hc hsc h1 h2 h3
