/-
  ExpKernelShiftForged1.lean -- G-ES1 (the slope page, 73.4): ES0 claimed WITHOUT THE SHIFT, with
  the sum on the right over `n ≤ N` in the place of `n ≤ N + 1`.  The shift is the content: the
  statement is false (at `N = 0` with `a 0 = 0`, `a 1 = 1`, `p 0 = 1` the right side is `0`).
  Predicted: NOT COMPILED, one type mismatch at the term `shift_seq …`, whose statement has
  `range (N + 1 + 1)` where this one writes `range (N + 1)`.
-/
import Aperanton.ExpKernelShift

open Finset Aperanton.ExpKernelShift

example {β b X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (N : ℕ) (a c p : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, c n ≤ b ^ (2 * n) * X)
    (hp : ∀ n, p n ^ 2 ≤ a (n + 1) * c n) :
    (∑ n ∈ range (N + 1), wt β n * p n) ^ 2 ≤
      gammaTrunc β b N * X * ∑ n ∈ range (N + 1), wt β n * a n :=
  shift_seq hβ hX N a c p ha hc hp
