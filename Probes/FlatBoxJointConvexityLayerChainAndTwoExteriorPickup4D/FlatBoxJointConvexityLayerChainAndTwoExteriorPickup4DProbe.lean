import Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D

/-- With no layer the convexity on the flat box is the convexity of the potential of the
    layer `0`. -/
example {D : ℕ → ℕ} {a b κ : ℝ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (C : (Fin (D 0) → ℝ) → ℝ) :
    FlatChainConvex D a b κ A B t 0 C ↔
      MidConvexOn (D 0) a b (fun x ↦ C x + B t x) κ := Iff.rfl

/-- The squared distance of two appended vectors with one coordinate each. -/
example (y y' w w' : Fin 1 → ℝ) :
    ∑ i : Fin (1 + 1), (Fin.append y w i - Fin.append y' w' i) ^ 2 =
      (y 0 - y' 0) ^ 2 + (w 0 - w' 0) ^ 2 := by
  rw [sum_sq_append, Fin.sum_univ_one, Fin.sum_univ_one]

/-- With no layer the chain's hypothesis follows from the convexity of the layer `0`. -/
example {D : ℕ → ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t))
    {C : (Fin (D 0) → ℝ) → ℝ} (hC : Continuous C)
    (hconv : MidConvexOn (D 0) a b (fun x ↦ C x + B t x) κ) :
    ChainConvex D a b κ A B t 0 C :=
  chainConvex_of_flatChainConvex hlt hκ hBc 0 C
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hC hconv

/-- Along the straight path the flat density with no layer is the convex combination of its
    two ends. -/
example {D : ℕ → ℕ} (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B₀ h : (Fin (D 0) → ℝ) → ℝ) (s : ℝ) (z : Fin (flatDim D 0) → ℝ) :
    flatLayeredDensity D A (linPath B₀ h) 0 s z =
      (1 - s) * flatLayeredDensity D A (linPath B₀ h) 0 0 z +
        s * flatLayeredDensity D A (linPath B₀ h) 0 1 z :=
  flatLayeredDensity_linPath_eq s 0 z

/-- The known answer of the pickup for two exteriors: when the difference of the two exterior
    potentials has the Lipschitz constant `0` on the box (it is constant there), the two means
    are equal. -/
example {D : ℕ → ℕ} {a b κ ℓ BG : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        0 * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤ 0 := by
  have h := boxProbExpect_flatLayered_bounded_pickup_two_exteriors (lam := 0) hlt hκ hℓ
    le_rfl N hAc hX hB₀c hB₁c hdiff hflat0 hflat1 hJ hG hGb
  have e : chainSlopeConst κ ℓ 0 N = 0 := by
    unfold chainSlopeConst
    rw [mul_zero, zero_div, zero_mul]
  rw [e, zero_mul, mul_zero, Real.exp_zero, sub_self (1 : ℝ), mul_zero] at h
  exact h
