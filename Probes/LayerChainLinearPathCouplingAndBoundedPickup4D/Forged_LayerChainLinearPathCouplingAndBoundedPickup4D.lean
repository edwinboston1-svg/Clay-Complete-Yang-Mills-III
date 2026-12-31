import Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

/- FORGED CONTROL. A false claim that must be rejected: the bound of the bounded pickup is
   claimed with the exponent `chainSlopeConst * diameter` in the place of twice it. -/
example {D : ℕ → ℕ} {a b κ ℓ lam Bh BG : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) G -
        boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) G| ≤
      2 * BG * (Real.exp (chainSlopeConst κ ℓ lam N *
        (Real.sqrt (D (N + 1)) * (b - a))) - 1) :=
  boxProbExpect_bounded_pickup_behind_chain hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX hCC hJ
    hG hGb
