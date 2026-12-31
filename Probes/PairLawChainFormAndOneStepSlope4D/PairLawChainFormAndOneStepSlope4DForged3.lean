import Aperanton.PairLawChainFormAndOneStepSlope4D

/-! Control 3 of `PairLawChainFormAndOneStepSlope4D`:
PC2 without the hypothesis that `S` annihilates `f₀`. -/

set_option autoImplicit false

open Matrix Finset
open Aperanton.PairLawChainFormAndOneStepSlope4D

example {I : Type*} [Fintype I] (S : Matrix I I ℝ) (f₀ g : I → ℝ)
    (hS : ∀ i j, S i j = S j i) :
    ∑ i, ∑ j, (g i * f₀ i) * S i j * (g j * f₀ j) =
      -(1 / 2) * ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * S i j * f₀ j) :=
  pairLaw_quadratic_form S f₀ g hS
