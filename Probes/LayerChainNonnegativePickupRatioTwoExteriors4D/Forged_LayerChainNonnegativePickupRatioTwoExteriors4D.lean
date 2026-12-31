import Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D

/- FORGED CONTROL. A false claim that must be rejected: for two exterior potentials whose
   difference is `lam`-Lipschitz (any `lam`), the mean of a nonnegative function at the
   exterior `B₁` is claimed to be at most its mean at the exterior `B₀` (the factor `1` in
   the place of the proved factor). -/
example {D : ℕ → ℕ} {a b κ ℓ lam : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hlam : 0 ≤ lam)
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
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hG0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → 0 ≤ G y) :
    boxProbExpect (flatDim D (N + 1)) a b
        (fun z ↦ J (flatHead D (N + 1) z) +
          flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
        (fun z ↦ G (flatHead D (N + 1) z)) ≤
      boxProbExpect (flatDim D (N + 1)) a b
        (fun z ↦ J (flatHead D (N + 1) z) +
          flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
        (fun z ↦ G (flatHead D (N + 1) z)) :=
  (boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors hlt hκ hℓ hlam N hAc hX hB₀c
    hB₁c hdiff hflat0 hflat1 hJ hG hG0).1
