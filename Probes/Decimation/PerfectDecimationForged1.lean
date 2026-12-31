/-
  PerfectDecimationForged1.lean -- the first forgery of the stake (EXOTHEN II, section 31): the
  closing statement on `swapDefect4D` called at a coupling up to `121/1000`, which is ABOVE the
  window `241/2000 = 120.5/1000`.  It bends the hypothesis of the theorem on `swapDefect4D`.
  Predicted: NOT COMPILED, one type mismatch at the argument `hβ_forged`.
-/
import Aperanton.PerfectDecimation

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2OneLinkSharpRow4D Aperanton.PerfectCoverDecimation4D

example :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 121 / 1000 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  obtain ⟨N₁, h⟩ := su2_cold_window_le_241
  exact ⟨N₁, fun N hN β hβ hβ_forged ↦ h N hN β hβ hβ_forged⟩
