import Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D

/- FORGED CONTROL. A false claim that must be rejected: with no integrated layer the bound is
   claimed with one fading factor `ℓ / (m_x + μ)`. -/
example {D : ℕ → ℕ} {a b m_x m_y m₀ ℓ μ lam L_g : ℝ} (hlt : a < b) (hℓ : 0 ≤ ℓ)
    (hlam : 0 ≤ lam) (hLg : 0 ≤ L_g) (hκ : 0 < m_x + μ) (hκ₀ : 0 < m₀ + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {A₀ g : (Fin (D 0) → ℝ) → ℝ}
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D 0) a b (B t) μ)
    (hB : PathCrossLipOn (D 0) a b B lam) (hA₀c : Continuous A₀)
    (hA₀x : MidConvexOn (D 0) a b A₀ m₀) (hg : Continuous g)
    (hg_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) :
    |boxProbExpect (D 0) a b (fun x ↦ A₀ x + layeredExteriorV D a b A B 0 1 x) g -
        boxProbExpect (D 0) a b (fun x ↦ A₀ x + layeredExteriorV D a b A B 0 0 x) g| ≤
      L_g * (lam * (ℓ / (m_x + μ)) ^ 1) / (m₀ + μ) :=
  boxProbExpect_response_behind_layersV (A := A) hlt hℓ hlam hLg hκ hκ₀ hfix 0
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    hBc hBx hB hA₀c hA₀x hg hg_lip
