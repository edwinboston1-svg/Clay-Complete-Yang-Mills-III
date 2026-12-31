/-
  Forged1.lean -- Bent hypothesis check: calls `card_filter_rectBoundary_eq_18` at side `2`
  (`cube4 2`)
  instead of `3 ≤ N μ` (must fail with `LEAN_RC=1`).
-/
import Aperanton.DressedDobrushinColdBase4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.DressedDobrushinColdBase4D

theorem forged1_side_two (e : Link4D (cube4 2))
    (h2 : ∀ μ : Fin 4, 2 ≤ cube4 2 μ) :
    (Finset.univ.filter (fun r : Rect1x2_4D (cube4 2) ↦ e ∈ rectBoundary r)).card = 18 :=
  card_filter_rectBoundary_eq_18 h2 e
