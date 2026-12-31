import Aperanton.PairLawChainFormAndOneStepSlope4D

/-! Control 2 of `PairLawChainFormAndOneStepSlope4D`:
ONE-STEP with the exponent `L` in the place of `L - 1`. -/

set_option autoImplicit false

open Matrix Finset
open Aperanton.PairLawChainFormAndOneStepSlope4D

example {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β κ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hκ : 0 ≤ κ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hchain : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤ κ * (lam k₀ / lam k - 1)) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * κ * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ L - (lam k / lam k₀) ^ L) :=
  hasDerivAt_defect_le_oneStep_of_chainRate hM U lam hU hU' hspec L hL k₀ hlam_pos hlam_le
    hκ hS1 hchain
