import Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D

/-- Through NO layer the exterior potential is the path itself. -/
example (D : ℕ) (a b : ℝ) (A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (B : ℝ → (Fin D → ℝ) → ℝ) : layeredExterior D a b A B 0 = B := rfl

/-- The known answer of `ILC3` at `n = 0`: the coupling is `lam * (ℓ / κ)^0`, the coupling of
    the path itself. -/
example {D : ℕ} {a b κ ℓ lam : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ} {B : ℝ → (Fin D → ℝ) → ℝ}
    (hB : PathCrossLipOn D a b B lam) :
    PathCrossLipOn D a b (layeredExterior D a b A B 0) (lam * (ℓ / κ) ^ 0) :=
  pathCrossLipOn_layeredExterior hlt hκ hℓ hlam 0
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hB

example (κ ℓ lam : ℝ) : lam * (ℓ / κ) ^ 0 = lam := by rw [pow_zero, mul_one]

/-- Layers that are NOT coupled to the layer behind them (`ℓ = 0`): through one layer or more
    the coupling of the exterior is `0`. -/
example (κ lam : ℝ) (n : ℕ) : lam * ((0 : ℝ) / κ) ^ (n + 1) = 0 := by
  rw [zero_div, zero_pow (Nat.succ_ne_zero n), mul_zero]

/-- The known answer of `ILC1`: a path that does not move the outer potential (`lam = 0`).
    The coupling behind the layer is `ℓ * 0 / κ = 0`. -/
example {D D' : ℕ} {a b a' b' κ ℓ : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H : ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A y x + H t x)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A y (fun i ↦ (x i + x' i) / 2) + H t (fun i ↦ (x i + x' i) / 2) ≤
        ((A y x + H t x) + (A y x' + H t x')) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hA : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hH : PathCrossLipOn D a b H 0) :
    PathCrossLipOn D' a' b' (fun t y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H t x))
      (ℓ * 0 / κ) :=
  pathCrossLipOn_boxFreeEnergy_of_layer hlt hκ hℓ le_rfl hc hsc hA hH
