import Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D

/-!
# A forged claim on `CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D`

The statement on the slope with the bound of its derivative asked where the slope is NEGATIVE
in the place of where it is positive. The claim is false (a slope that starts at `0` and rises
is nowhere negative, and nothing bounds it). Staked before the run: the kernel refuses it with
one error, a type mismatch at the argument that carries the bound of the derivative.
-/

set_option autoImplicit false

open Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D

example {g h : ℝ → ℝ} {s₀ c T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ t : ℝ, HasDerivAt g (h t) t) (hs : g 0 ≤ s₀) (hs0 : 0 ≤ s₀) (hc : 0 ≤ c)
    (hh : ∀ t ∈ Set.Ioo (0 : ℝ) T, g t < 0 → h t ≤ c) :
    g T ≤ s₀ + c * T :=
  slope_le_of_second_deriv_le_where_pos hT hg hs hs0 hc hh
