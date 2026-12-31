import Aperanton.PairLawChainFormAndOneStepSlope4D

/-! Control 4 of `PairLawChainFormAndOneStepSlope4D`:
PC8 without `1 ≤ b`. -/

set_option autoImplicit false

open Matrix Finset
open Aperanton.PairLawChainFormAndOneStepSlope4D

example {κ a b ρ₁ ρ₂ : ℝ} (hκ : 0 ≤ κ) (ha : 1 ≤ a)
    (h₁ : ρ₁ ≤ κ * (a - 1)) (h₂ : ρ₂ ≤ κ * (b - 1)) : ρ₁ + ρ₂ ≤ κ * (a * b - 1) :=
  chain_rate_add_le hκ ha h₁ h₂
