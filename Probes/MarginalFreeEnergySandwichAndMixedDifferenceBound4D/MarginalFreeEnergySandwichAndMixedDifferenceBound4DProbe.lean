import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

/-- The known answer of the sandwich: a density shifted by a CONSTANT `c`. Both fibre means are
    `c`, so the two bounds meet: the free energy is shifted by exactly `c`. -/
example {D : ℕ} {a b : ℝ} (hlt : a < b) {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) (c : ℝ) :
    boxFreeEnergy D a b (fun x ↦ W x + c) - boxFreeEnergy D a b W = c := by
  have hW' : Continuous fun x : Fin D → ℝ ↦ W x + c := hW.add continuous_const
  have hup := boxFreeEnergy_sub_le hlt hW hW'
  have hlow := le_boxFreeEnergy_sub hlt hW hW'
  have e : (fun x : Fin D → ℝ ↦ W x + c - W x) = fun _ ↦ c := by
    funext x
    ring
  rw [e, boxProbExpect_const hlt hW] at hup
  rw [e, boxProbExpect_const hlt hW'] at hlow
  linarith

/-- The known answer of the mixed difference: a family that does NOT depend on `t`
    (`ℓ₂ = 0`, `m = 0`). The mixed difference is `0` and the bound is `0 + ℓ₁ * 0 / κ`. -/
example {D : ℕ} {a b κ ℓ₁ : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ₁ : 0 ≤ ℓ₁)
    {Ψ : ℝ → (Fin D → ℝ) → ℝ} (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (Ψ s))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Ψ s (fun i ↦ (x i + y i) / 2) ≤
        (Ψ s x + Ψ s y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(Ψ s' x - Ψ s x) - (Ψ s' y - Ψ s y)| ≤
        ℓ₁ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |(boxFreeEnergy D a b (Ψ 1) - boxFreeEnergy D a b (Ψ 0)) -
        (boxFreeEnergy D a b (Ψ 1) - boxFreeEnergy D a b (Ψ 0))| ≤ 0 + ℓ₁ * 0 / κ :=
  boxFreeEnergy_abs_mixed_difference_le (m := 0) hlt hκ hℓ₁ le_rfl (Φ := fun s _ ↦ Ψ s)
    (fun s hs _ _ ↦ hc s hs) (fun s hs _ _ ↦ hsc s hs)
    (fun s hs s' hs' _ _ ↦ h1 s hs s' hs')
    (fun _ _ _ _ _ _ _ _ _ _ ↦ by
      rw [sub_self, sub_self, sub_self, abs_zero, zero_mul, zero_mul])
    (fun _ _ _ _ _ _ ↦ by rw [sub_self, abs_zero, zero_mul])
