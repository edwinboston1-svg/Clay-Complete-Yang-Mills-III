import Aperanton.SU2DecimatedInterval

/-!
# Known answers of SU2DecimatedInterval

The statements of root 497 at the number 9973/10000 come back from the statements of this module
at `q = 9973/10000`, with the row `alphaD_le` of the library at `241/2000`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.SU2DecimatedInterval

/-- Known answer: the bound of root 497 (`swapDefect4D_le_decimated`) from the row form. -/
example (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 241 / 2000) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (4 * j + 7 + 1) ≤
      β * (393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        ((9973 / 10000) ^ j / (1 - 9973 / 10000))) :=
  swapDefect4D_le_decimated_row j hβ (by norm_num) (by norm_num)
    ((alphaD_mono hβ hβ1).trans alphaD_le)

/-- Known answer: the window of root 497 (`su2_cold_window_le_241`) from the row form. -/
example : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 →
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 :=
  cold_window_of_row (by norm_num) (by norm_num) (by norm_num) alphaD_le
