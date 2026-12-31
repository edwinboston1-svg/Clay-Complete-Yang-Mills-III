import Aperanton.SU2Interval2413

/-!
# Known answers of SU2Interval2413

The window of root 497 lies inside the window of this module, and the row at every smaller
coupling follows from the row at `2413/20000`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.SU2DecimatedInterval

/-- Known answer: `241/2000` is below `2413/20000`. -/
example : (241 : ℝ) / 2000 < 2413 / 20000 := by norm_num

/-- Known answer: the window of root 497 from `cold_window_2413`. -/
example : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 →
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  obtain ⟨N₁, h⟩ := cold_window_2413
  exact ⟨N₁, fun N hN β hβ hβ' ↦ h N hN β hβ (hβ'.trans (by norm_num))⟩

/-- Known answer: the row at every coupling of the window. -/
example {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 2413 / 20000) : alphaD t ≤ 9999 / 10000 :=
  (alphaD_mono ht ht1).trans alphaD_2413
