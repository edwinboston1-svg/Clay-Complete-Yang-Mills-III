import Aperanton.ThreeQuarterEntropyAndVirialSlack4D

set_option autoImplicit false

open Matrix
open Aperanton.ThreeQuarterEntropyAndVirialSlack4D

noncomputable section

-- Forged3 (negative slack forgery on `hasDerivAt_defect_le_entropy_plus_slack_of_oneSided`):
-- Weakens `0 ≤ δ` to `-1 ≤ δ` (genuinely false when `δ = -1` and `r_k` is small).
theorem forged3_oneSided_negative_slack {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β c₁ δ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀)
    (hc₁ : 0 ≤ c₁) (hδ_forged : -1 ≤ δ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hone : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤
        c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ))) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀,
          ((lam k / lam k₀) ^ L) * Real.log (1 / ((lam k / lam k₀) ^ L)) +
        2 * c₁ * δ * ∑ k ∈ Finset.univ.erase k₀, (lam k / lam k₀) ^ L :=
  hasDerivAt_defect_le_entropy_plus_slack_of_oneSided hM U lam hU hU' hspec L hL k₀
    hlam_pos hlam_le hc₁ hδ_forged hS1 hone

end
