import Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D

/-!
# A forged claim on `CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D`

The statement on real functions with the budget `a + s₀ + w / 2 ≤ B` in the place of the strict
`a + s₀ + w / 2 < B`. The claim is false (the cube `t ↦ t · t · t` with `a = s₀ = w = B = 0`; the
known-answer file proves that). Staked before the run: the kernel refuses it with one error, a
type mismatch at the argument on the budget.
-/

set_option autoImplicit false

open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D

example {f g h : ℝ → ℝ} {a s₀ w B : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : ∀ t : ℝ, HasDerivAt g (h t) t)
    (h0 : f 0 ≤ a) (hs : g 0 ≤ s₀) (hs0 : 0 ≤ s₀) (hw0 : 0 ≤ w)
    (hbud : a + s₀ + w / 2 ≤ B)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ B → h t ≤ w) :
    f 1 ≤ a + s₀ + w / 2 :=
  le_second_order_of_second_deriv_le_where_le hf hg h0 hs hs0 hw0 hbud hcurv
