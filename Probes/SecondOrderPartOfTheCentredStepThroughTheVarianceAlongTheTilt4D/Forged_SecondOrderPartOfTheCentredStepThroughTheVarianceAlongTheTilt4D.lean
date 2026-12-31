import Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

/-!
# A forged claim, staked to be refused

`le_taylor_two_of_deriv2_le` called for the bound `g ε ≤ g 0 + g' 0 * ε + v * ε ^ 2 / 4`, with
`1 / 4` in the place of `1 / 2`. The known answer K1 of the probe of this module attains the
constant `1 / 2`. Staked before the run: `LEAN_RC=1`, one error (a type mismatch of the term
with the stated bound).
-/

set_option autoImplicit false

open Aperanton
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

example {g g' g'' : ℝ → ℝ} {v : ℝ} (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t) (ε : ℝ)
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) ε, g'' t ≤ v) :
    g ε ≤ g 0 + g' 0 * ε + v * ε ^ 2 / 4 :=
  le_taylor_two_of_deriv2_le hg hg' ε hv
