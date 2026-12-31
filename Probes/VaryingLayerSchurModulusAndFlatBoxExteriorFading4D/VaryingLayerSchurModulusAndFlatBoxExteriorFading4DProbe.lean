import Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D

/-- The test bed of the chain (`J = 1`, `m² = 1/2`): the data `m_x = 3/2`, `m_y = 1`, `ℓ = 1`
    and `μ = 1/2` satisfy the condition of the theorems with equality, and the rate is `1/2`. -/
example : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) ^ 2 / (3 / 2 + 1 / 2) ∧ (1 : ℝ) / (3 / 2 + 1 / 2) = 1 / 2 := by
  constructor <;> norm_num

/-- The known answer with no layer: the exterior acts on the innermost coordinates directly, and
    the bound is the one-box bound `L_g * lam / (m₀ + μ)`. -/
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
    |boxProbExpect (D 0) a b (fun x ↦ A₀ x + B 1 x) g -
        boxProbExpect (D 0) a b (fun x ↦ A₀ x + B 0 x) g| ≤ L_g * lam / (m₀ + μ) := by
  have h := boxProbExpect_response_behind_layersV (A := A) hlt hℓ hlam hLg hκ hκ₀ hfix 0
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    hBc hBx hB hA₀c hA₀x hg hg_lip
  rw [pow_zero, mul_one] at h
  exact h

/-- The flat density through one layer depends only on the exterior potential at the
    parameter. -/
example {D : ℕ → ℕ} (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    {B B' : ℝ → (Fin (D 0) → ℝ) → ℝ} {t t' : ℝ} (h : B t = B' t') :
    flatLayeredDensity D A B 1 t = flatLayeredDensity D A B' 1 t' :=
  flatLayeredDensity_congr D A h 1
