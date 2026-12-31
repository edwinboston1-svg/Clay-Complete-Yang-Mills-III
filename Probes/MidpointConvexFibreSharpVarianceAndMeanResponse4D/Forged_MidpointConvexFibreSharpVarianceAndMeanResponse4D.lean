import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/- FORGED CONTROL. It must fail on its claim: the response of a mean along a family is claimed
   with HALF the constant, `L_g * ℓ / (2 * κ)`. The module proves `L_g * ℓ / κ`. -/
example {D : ℕ} {a b κ L_g ℓ : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLg : 0 ≤ L_g) (hℓ : 0 ≤ ℓ) {W : ℝ → (Fin D → ℝ) → ℝ} {g : (Fin D → ℝ) → ℝ}
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (W s)) (hg : Continuous g)
    (hW_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W s (fun i ↦ (x i + y i) / 2) ≤
        (W s x + W s y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(W s' x - W s x) - (W s' y - W s y)| ≤
        ℓ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g| ≤ L_g * ℓ / (2 * κ) :=
  boxProbExpect_mean_response_le_of_family hlt hκ hLg hℓ hW hg hW_sc hg_lip hcross
