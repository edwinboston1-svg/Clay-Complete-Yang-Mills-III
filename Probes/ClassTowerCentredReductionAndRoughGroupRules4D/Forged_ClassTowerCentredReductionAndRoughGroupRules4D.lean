import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/- FORGED CONTROL. A false claim that must be rejected: the centred reduction with the bound
   `ε₁` in the place of `2 ε₁` (the two terms of the difference, the conditional mean and the
   mean of the clean part, are each bounded by `ε₁` and can have opposite signs). -/
example {Ω : Type*} (T : ClassCondExpectTower Ω)
    {Φ χ₁ : Ω → ℝ} {B c ε₁ : ℝ} (hΦa : T.Adm Φ) (hχa : T.Adm χ₁)
    (hΦ : ∀ ω, |Φ ω| ≤ B) (hc : |c| ≤ B)
    (hχ : ∀ ω, 0 ≤ χ₁ ω ∧ χ₁ ω ≤ 1)
    (hclean : ∀ ω₀, |T.E 1 (fun ω ↦ (Φ ω - c) * χ₁ ω) ω₀| ≤ ε₁) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ ω₀ : Ω,
      |((T.E M Φ ω₀ - T.globalE Φ) -
        (T.E M (fun ω ↦ (Φ ω - c) * (1 - χ₁ ω)) ω₀ -
          T.globalE (fun ω ↦ (Φ ω - c) * (1 - χ₁ ω))))| ≤ ε₁ :=
  (cleanGroup_centered_reduction_on_class T hΦa hχa hΦ hc hχ hclean).2.2
