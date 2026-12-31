import Aperanton.SU2Interval2413

/-!
# A forged claim on SU2Interval2413

THE CLAIM: the cold window reaches the coupling `1/8`, from the row at `2413/20000`.  The
module holds the row at `2413/20000` and at no larger coupling.

STAKED BEFORE THE RUN: one error, a type mismatch at the term `alphaD_2413` (the row at
`2413/20000` where the row at `1/8` is asked), and `LEAN_RC=1`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.SU2DecimatedInterval

example : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 8 →
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 :=
  cold_window_of_row (q := 9999 / 10000) (by norm_num) (by norm_num) (by norm_num) alphaD_2413
