import Aperanton.PairLawChainFormAndOneStepSlope4D

/-! Known answers of `PairLawChainFormAndOneStepSlope4D`:
PC8 at `κ = 1`, `a = b = 2`; PC2 with the array `[[1, -1], [-1, 1]]` and `f₀ = (1, 1)`;
ONE-STEP at `L = 1`; PC7 composed with KE2 at `L = 2`. -/

set_option autoImplicit false

open Matrix Finset
open Aperanton.PairLawChainFormAndOneStepSlope4D

/-- PC8 at `κ = 1`, `a = b = 2`: two rates at most `1` add to at most `3`. -/
example {ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ ≤ 1 * (2 - 1)) (h₂ : ρ₂ ≤ 1 * (2 - 1)) :
    ρ₁ + ρ₂ ≤ 1 * (2 * 2 - 1) :=
  chain_rate_add_le zero_le_one one_le_two one_le_two h₁ h₂

/-- PC2 with the array `[[1, -1], [-1, 1]]` and `f₀ = (1, 1)`. -/
example (g : Fin 2 → ℝ) :
    ∑ i, ∑ j, (g i * (1 : ℝ)) * (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j * (g j * 1) =
      -(1 / 2) * ∑ i, ∑ j, (g i - g j) ^ 2 *
        ((1 : ℝ) * (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j * 1) :=
  pairLaw_quadratic_form (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) g
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two])

/-- ONE-STEP at `L = 1`. -/
example {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β κ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hκ : 0 ≤ κ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ 1 ≤ 1)
    (hchain : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤ κ * (lam k₀ / lam k - 1)) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ 1).trace) - Real.log (((M b) ^ (2 * 1)).trace)) A' β ∧
      A' ≤ 2 * κ * ((1 : ℕ) : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ (1 - 1) - (lam k / lam k₀) ^ 1) :=
  hasDerivAt_defect_le_oneStep_of_chainRate hM U lam hU hU' hspec 1 one_pos k₀ hlam_pos hlam_le
    hκ hS1 hchain

/-- PC7 composed with KE2 at `L = 2`. -/
example {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β c₁ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hc₁ : 0 ≤ c₁)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ 2 ≤ 1)
    (hgf : GeneratorFormAt (Uᵀ * M' * U) lam k₀ c₁) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ 2).trace) - Real.log (((M b) ^ (2 * 2)).trace)) A' β ∧
      A' ≤ 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ 2) * Real.log (1 / ((lam k / lam k₀) ^ 2)) :=
  hasDerivAt_defect_le_entropy_of_generatorFormAt hM U lam hU hU' hspec 2 two_pos k₀ hlam_pos
    hlam_le hc₁ hS1 hgf
