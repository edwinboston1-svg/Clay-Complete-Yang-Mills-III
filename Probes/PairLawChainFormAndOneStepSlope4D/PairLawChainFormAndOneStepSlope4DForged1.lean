import Aperanton.PairLawChainFormAndOneStepSlope4D

/-! Control 1 of `PairLawChainFormAndOneStepSlope4D`:
PC4's conclusion with `κ log(lam k₀ / lam k)` in the place of `κ (lam k₀ / lam k - 1)`. -/

set_option autoImplicit false

open Matrix Finset
open Aperanton.PairLawChainFormAndOneStepSlope4D

example {I : Type*} [Fintype I] [DecidableEq I] {Mβ M' : Matrix I I ℝ} (U : Matrix I I ℝ)
    (lam : I → ℝ) (hU : Uᵀ * U = 1) (hspec : Mβ = U * diagonal lam * Uᵀ) (k₀ : I) {κ : ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hcf : ChainFormAt Mβ M' (lam k₀) ((Uᵀ * M' * U) k₀ k₀ / lam k₀) κ) (k : I) :
    (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤
      κ * Real.log (lam k₀ / lam k) :=
  chain_rate_of_chainFormAt U lam hU hspec k₀ hlam_pos hcf k
