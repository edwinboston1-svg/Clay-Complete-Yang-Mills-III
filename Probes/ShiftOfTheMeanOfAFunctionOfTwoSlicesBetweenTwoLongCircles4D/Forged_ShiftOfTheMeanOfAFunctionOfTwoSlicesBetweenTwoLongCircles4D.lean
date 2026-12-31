import Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

/-!
# A forged claim, staked to be refused

The bound of `abs_div_sub_div_le` with the constant `2` in the place of `3`. The claim is false:
at `q = c`, `E₂ = c η`, `E₁ = -(c η)`, `ρ₂ = 0`, `ρ₁ = η` the left side is
`c (3 η + η ^ 2) / (1 + η)`, above `2 c η` for `0 < η < 1` and `c > 0`. Staked before the run:
`LEAN_RC=1`, one error (a type mismatch between `3 * (c * η)` and `2 * (c * η)`).
-/

set_option autoImplicit false

open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

example {q E₁ E₂ ρ₁ ρ₂ c η : ℝ} (hq : |q| ≤ c) (hE₁ : |E₁| ≤ c * η) (hE₂ : |E₂| ≤ c * η)
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁ : ρ₁ ≤ η) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ ≤ η) :
    |(q + E₂) / (1 + ρ₂) - (q + E₁) / (1 + ρ₁)| ≤ 2 * (c * η) :=
  abs_div_sub_div_le hq hE₁ hE₂ hρ₁0 hρ₁ hρ₂0 hρ₂
