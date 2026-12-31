import Aperanton.LayerSchurModulusAndExteriorFadingRate4D

open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D

/-- THE TEST BED: the chain `(m²/2)|x|² + (J/2)|y - x|²` with `J = 1`, `m² = 1/2`. Its layer
    data are `m_x = J + m² = 3/2`, `m_y = J = 1`, `ℓ = J = 1`, and `μ = 1/2` solves
    `μ = m_y - ℓ² / (m_x + μ)` with equality. -/
example : (1 / 2 : ℝ) = 1 - 1 ^ 2 / (3 / 2 + 1 / 2) := by norm_num

/-- The rate of the test bed is `ℓ / (m_x + μ) = 1/2`. -/
example : (1 : ℝ) / (3 / 2 + 1 / 2) = 1 / 2 := by norm_num

/-- `1/2 = e^{-θ}` with `cosh θ = 1 + m² / (2 J) = 5/4`: the decay rate of the chain's Green
    function (`(2 + 1/2) / 2 = 5/4`). -/
example : ((2 : ℝ) + 2⁻¹) / 2 = 1 + (1 / 2) / (2 * 1) := by norm_num

/-- The known answer of `LSM2` at `n = 0`: the coupling is `lam * (ℓ / (m_x + μ))^0`, the
    coupling of the path itself. -/
example {D : ℕ} {a b m_x m_y ℓ μ lam : ℝ} (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hκ : 0 < m_x + μ) (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ} {B : ℝ → (Fin D → ℝ) → ℝ}
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn D a b (B t) μ)
    (hB : PathCrossLipOn D a b B lam) :
    PathCrossLipOn D a b (layeredExterior D a b A B 0) (lam * (ℓ / (m_x + μ)) ^ 0) :=
  (layeredExterior_midConvexOn_and_coupling hlt hℓ hlam hκ hfix 0
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    hBc hBx hB).2

/-- The known answer of `LSM1`: a layer NOT coupled to the coordinates behind it (`ℓ = 0`).
    The modulus is `m_y - 0² / κ`: the integration takes nothing from it. -/
example {D D' : ℕ} {a b a' b' κ m_y : ℝ} (hlt : a < b) (hκ : 0 < κ)
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H₀ : (Fin D → ℝ) → ℝ}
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
        0 * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    MidConvexOn D' a' b' (fun y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H₀ x))
      (m_y - (0 : ℝ) ^ 2 / κ) :=
  midConvexOn_boxFreeEnergy_of_layer hlt hκ le_rfl hc hsc hmy hA
