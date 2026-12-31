import Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

/-!
# A forged claim, staked to be refused

`stageSide_le_two_pow` claimed with the growth `2 ^ ((10 + Jbar) k)` in the place of
`2 ^ ((11 + Jbar) k)`: a factor `1024 · 2 ^ Jbar` for each stage where a stage multiplies the side
by `2048 · 2 ^ J k`. Staked before the run: `LEAN_RC=1`, one error (a type mismatch).
-/

set_option autoImplicit false

open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

example (J : ℕ → ℕ) (M₀ : ℕ) {Jbar k : ℕ} (hJ : ∀ i : ℕ, i < k → J i ≤ Jbar) :
    stageSide J M₀ k ≤ M₀ * 2 ^ ((10 + Jbar) * k) :=
  stageSide_le_two_pow J M₀ hJ
