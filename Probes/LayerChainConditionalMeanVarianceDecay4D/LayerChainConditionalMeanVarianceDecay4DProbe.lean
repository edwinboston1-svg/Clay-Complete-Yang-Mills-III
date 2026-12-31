import Aperanton.LayerChainConditionalMeanVarianceDecay4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D

/-- With no layer the conditional mean is the function itself. -/
example {D : ℕ → ℕ} {a b : ℝ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (h : (Fin (D 0) → ℝ) → ℝ) :
    condMeanV D a b A B t h 0 = h := rfl

/-- With no layer the hypothesis of the chain is: the inner potential is continuous and the
    potential of the layer `0` is midpoint convex with the modulus `κ`. -/
example {D : ℕ → ℕ} {a b κ : ℝ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (C : (Fin (D 0) → ℝ) → ℝ) :
    ChainConvex D a b κ A B t 0 C ↔
      Continuous C ∧ MidConvexOn (D 0) a b (fun x ↦ C x + B t x) κ := Iff.rfl

/-- The known answer with no layer: the bound is the sharp variance bound `lam^2 / κ`. -/
example {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    (hlam : 0 ≤ lam) {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h C : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hCC : ChainConvex D a b κ A B t 0 C) :
    boxProbExpect (D 0) a b (fun y ↦ C y + B t y) (fun y ↦ h y ^ 2) -
        (boxProbExpect (D 0) a b (fun y ↦ C y + B t y) h) ^ 2 ≤ lam ^ 2 / κ := by
  have key := condMeanV_variance_decay (A := A) hlt hκ hℓ hlam hBc hh hhb hh_lip 0 C
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hCC
  rw [pow_zero, one_mul] at key
  exact key

/-- The factor of the decay through two layers when the cross constant equals the modulus. -/
example : ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ^ 2 = 1 / 4 := by norm_num
