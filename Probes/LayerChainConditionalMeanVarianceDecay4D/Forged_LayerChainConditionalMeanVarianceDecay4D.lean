import Aperanton.LayerChainConditionalMeanVarianceDecay4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D

/- FORGED CONTROL. A false claim that must be rejected: with no layer the variance is claimed
   with one factor `ℓ^2 / (ℓ^2 + κ^2)` of decay. -/
example {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hlam : 0 ≤ lam) {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h C : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hCC : ChainConvex D a b κ A B t 0 C) :
    boxProbExpect (D 0) a b (fun y ↦ C y + layeredExteriorV D a b A B 0 t y)
          (fun y ↦ (condMeanV D a b A B t h 0 y) ^ 2) -
        (boxProbExpect (D 0) a b (fun y ↦ C y + layeredExteriorV D a b A B 0 t y)
          (condMeanV D a b A B t h 0)) ^ 2 ≤
      (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ 1 * (lam ^ 2 / κ) :=
  condMeanV_variance_decay (A := A) hlt hκ hℓ hlam hBc hh hhb hh_lip 0 C
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hCC
