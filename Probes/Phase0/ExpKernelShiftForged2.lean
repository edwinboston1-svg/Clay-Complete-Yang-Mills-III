/-
  ExpKernelShiftForged2.lean -- G-ES2 (the slope page, 73.4 and 75; one forgery per file since 76).
  ES0 handed a bound of the moments WITHOUT the factor of the features, `c n ≤ X` where
  `c n ≤ b ^ (2 * n) * X` is asked.  Predicted: NOT COMPILED, a type mismatch at `hc`.
-/
import Aperanton.ExpKernelShift

open Finset Aperanton.ExpKernelShift

example {β b X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (N : ℕ) (a c p : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, c n ≤ X)
    (hp : ∀ n, p n ^ 2 ≤ a (n + 1) * c n) :
    (∑ n ∈ range (N + 1), wt β n * p n) ^ 2 ≤
      gammaTrunc β b N * X * ∑ n ∈ range (N + 1 + 1), wt β n * a n :=
  shift_seq hβ hX N a c p ha hc hp
