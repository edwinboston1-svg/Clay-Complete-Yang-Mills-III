import Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D

open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D

/- FORGED CONTROL. It must fail on its claim: through `n` layers the coupling of the exterior is
   claimed with ONE FACTOR `ℓ / κ` MORE than the number of layers, `lam * (ℓ / κ)^(n + 1)`. The
   module proves `lam * (ℓ / κ)^n`: each integrated layer gives one factor. -/
example {D : ℕ} {a b κ ℓ lam : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    {B : ℝ → (Fin D → ℝ) → ℝ} (n : ℕ)
    (hc : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A k y x + layeredExterior D a b A B k t x)
    (hsc : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A k y (fun i ↦ (x i + x' i) / 2) +
          layeredExterior D a b A B k t (fun i ↦ (x i + x' i) / 2) ≤
        ((A k y x + layeredExterior D a b A B k t x) +
            (A k y x' + layeredExterior D a b A B k t x')) / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hB : PathCrossLipOn D a b B lam) :
    PathCrossLipOn D a b (layeredExterior D a b A B n) (lam * (ℓ / κ) ^ (n + 1)) :=
  pathCrossLipOn_layeredExterior hlt hκ hℓ hlam n hc hsc hA hB
