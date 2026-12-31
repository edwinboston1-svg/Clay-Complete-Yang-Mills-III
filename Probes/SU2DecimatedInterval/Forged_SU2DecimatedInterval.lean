import Aperanton.SU2DecimatedInterval

/-!
# A forged claim on SU2DecimatedInterval

THE CLAIM: a row that is at most one gives the cold window.  The module asks a row at most a
number `q` that is below one.

STAKED BEFORE THE RUN: one error, at the third argument of `cold_window_of_row` (the proof of
`1 < 1`), and `LEAN_RC=1`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.SU2DecimatedInterval

example {b : ℝ} (hb : 0 ≤ b) (hrow : alphaD b ≤ 1) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ b →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 :=
  cold_window_of_row hb (by norm_num) (by norm_num) hrow
