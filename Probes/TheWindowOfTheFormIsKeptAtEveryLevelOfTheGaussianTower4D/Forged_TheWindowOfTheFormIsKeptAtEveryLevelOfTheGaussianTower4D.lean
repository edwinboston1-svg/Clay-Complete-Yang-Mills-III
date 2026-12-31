/-
  A forged claim against root 1511, TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below asks the floor of one step to be at least
  `m` from `m ≤ a` alone, in the place of `m ≤ a (1 − p)`. At `m = a = 1`, `p = 1` the floor of
  one step is `1/2`, so the claim is false. The compile is to end with LEAN_RC=1 and one error,
  a type mismatch at the argument `hma` on the last line of the claim.
-/
import Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D

theorem forged_le_floor_step {m a p : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 < p)
    (hma : m ≤ a) : m ≤ a * m / (m + a * p) :=
  le_floor_step hm ha hp hma
