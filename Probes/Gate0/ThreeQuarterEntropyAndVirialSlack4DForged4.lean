import Aperanton.ThreeQuarterEntropyAndVirialSlack4D

set_option autoImplicit false

open Aperanton.ThreeQuarterEntropyAndVirialSlack4D

noncomputable section

-- Forged4 (zero critical exponent forgery on `powerLaw_transition_violates_linear_sublevel_slope`):
-- Weakens `0 < η` to `0 ≤ η` (false at `η = 0`, where `c₀ ≤ c₀ * (k + 1)` holds at `C = c₀`).
theorem forged4_powerLaw_zero_eta {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη_forged : 0 ≤ η) :
    ¬ ∃ C : ℝ, ∀ k : ℕ, c₀ * ((2 : ℝ) ^ k) ^ η ≤ C * ((k : ℝ) + 1) :=
  powerLaw_transition_violates_linear_sublevel_slope hc₀ hη_forged

end
