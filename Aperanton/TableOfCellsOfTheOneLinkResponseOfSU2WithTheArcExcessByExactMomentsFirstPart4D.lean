/-
  Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D
  The table of cells of the numerical inequality of the one-link response of SU(2) with the arc
  excess bounded by exact Haar moments, first part: `Tfun4 κ a b v ≤ 667/2500` on the strips of
  `κ` up to `8/5`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

set_option linter.style.header false

/-!
# The table of cells of the one-link response of SU(2), exact moments: first part

## What it binds
`Tfun4`, `Adm4`, `cellA4`, `cellB4` and the bounds `shc_h…` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D`
and of root 1540.

## The statement it supplies
The strips of this module are the first 7 cases of `num_bound_exact` in
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D`.

## What it proves
* `strip_0` to `strip_6`: `Tfun4 κ a b v ≤ 667/2500` on the 7 strips of `κ` that end at
  `4/5`, `11/10`, `6/5`, `13/10`, `7/5`, `3/2`, `8/5`,
  each by cells of `a` (101 cells in all: 30 by `cellA4`, 71 by `cellB4`), each cell by rational
  arithmetic.

## How the table was found
By a search in exact rational arithmetic, with `1051272/1000000` for `exp (1/20)` and
`31415/10000` for `π`; the search and the program that wrote the cells are kept in
`hand_20261210b/krwindow_1219/w150/` (`n9_cells.py`, `mk_arc.py`). The largest bound of a cell
of this part is `0.26679`.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

/-- The strip `0 ≤ κ ≤ 4 / 5`: 3 cells of `a`. -/
lemma strip_0 {κ a b v : ℝ} (hκ1 : (0 : ℝ) ≤ κ) (hκ2 : κ ≤ (4 / 5 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (14 / 25 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (14 / 25 : ℝ))
      (vl := (487 / 2000 : ℝ)) (vb := (1 / 4 : ℝ)) (bb := (1 : ℝ)) (r := (529 / 5000 : ℝ))
      (z₁ := 9 / 20) (z₂ := 16 / 20) (S₂ := (5703 / 5000 : ℝ)) (S₃ := (5551 / 5000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (9 / 20) = 18 / 20 by norm_num]; exact shc_h18) shc_h16 (by norm_num)
      (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h1 | h1
  · exact cellA4 (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (14 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ))
      (vl := (487 / 2000 : ℝ)) (vb := (1 / 4 : ℝ)) (bb := (1657 / 2000 : ℝ)) (r := (529 / 5000 : ℝ))
      (z₁ := 12 / 20) (z₂ := 14 / 20) (S₂ := (629 / 500 : ℝ)) (S₃ := (5419 / 5000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h14 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (3 / 4 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (487 / 2000 : ℝ)) (vb := (1 / 4 : ℝ)) (bb := (1323 / 2000 : ℝ)) (r := (529 / 5000 : ℝ))
    (z₁ := 16 / 20) (z₂ := 11 / 20) (S₂ := (928 / 625 : ℝ)) (S₃ := (10513 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h1 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h11 (by norm_num)
    (by norm_num)

/-- The strip `4 / 5 ≤ κ ≤ 11 / 10`: 9 cells of `a`. -/
lemma strip_1 {κ a b v : ℝ} (hκ1 : (4 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (11 / 10 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (41 / 100 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (41 / 100 : ℝ))
      (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ)) (bb := (1 : ℝ)) (r := (124 / 625 : ℝ))
      (z₁ := 10 / 20) (z₂ := 22 / 20) (S₂ := (11753 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (10 / 20) = 20 / 20 by norm_num]; exact shc_h20) shc_h22 (by norm_num)
      (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h1 | h1
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (41 / 100 : ℝ))
      (a₂ := (1 / 2 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (9121 / 10000 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 11 / 20) (z₂ := 21 / 20)
      (S₂ := (12143 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0
      h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h21 (by norm_num)
      (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h2 | h2
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (1 / 2 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (8661 / 10000 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 13 / 20) (z₂ := 20 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1
      h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h20 (by norm_num)
      (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h3 | h3
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (1657 / 2000 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 14 / 20) (z₂ := 19 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2
      h3 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h19 (by norm_num)
      (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h4 | h4
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (33 / 50 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (317 / 400 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 15 / 20) (z₂ := 18 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h18 (by norm_num)
      (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h5 | h5
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (33 / 50 : ℝ))
      (a₂ := (18 / 25 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (7513 / 10000 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 16 / 20) (z₂ := 17 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (11249 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h17 (by norm_num)
      (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h6 | h6
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (18 / 25 : ℝ))
      (a₂ := (81 / 100 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (347 / 500 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 18 / 20) (z₂ := 16 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h16 (by norm_num)
      (by norm_num)
  rcases le_total a (91 / 100 : ℝ) with h7 | h7
  · exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (81 / 100 : ℝ))
      (a₂ := (91 / 100 : ℝ)) (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (1173 / 2000 : ℝ)) (r := (124 / 625 : ℝ)) (z₁ := 21 / 20) (z₂ := 13 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (134 / 125 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h13 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (91 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2381 / 10000 : ℝ)) (vb := (2437 / 10000 : ℝ)) (bb := (4147 / 10000 : ℝ))
    (r := (124 / 625 : ℝ)) (z₁ := 22 / 20) (z₂ := 10 / 20) (S₂ := (20261 / 10000 : ℝ))
    (S₃ := (10423 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h10 (by norm_num)
    (by norm_num)

/-- The strip `11 / 10 ≤ κ ≤ 6 / 5`: 9 cells of `a`. -/
lemma strip_2 {κ a b v : ℝ} (hκ1 : (11 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (6 / 5 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (2 / 5 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (2 / 5 : ℝ))
      (vl := (2361 / 10000 : ℝ)) (vb := (1193 / 5000 : ℝ)) (bb := (1 : ℝ)) (r := (1177 / 5000 : ℝ))
      (z₁ := 10 / 20) (z₂ := 24 / 20) (S₂ := (11753 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (10 / 20) = 20 / 20 by norm_num]; exact shc_h20) shc_h24 (by norm_num)
      (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h1 | h1
  · exact cellA4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (2 / 5 : ℝ))
      (a₂ := (49 / 100 : ℝ)) (vl := (2361 / 10000 : ℝ)) (vb := (1193 / 5000 : ℝ))
      (bb := (4583 / 5000 : ℝ)) (r := (1177 / 5000 : ℝ)) (z₁ := 12 / 20) (z₂ := 22 / 20)
      (S₂ := (629 / 500 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h22 (by norm_num)
      (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (49 / 100 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (2361 / 10000 : ℝ)) (bb := (4359 / 5000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (1177 / 5000 : ℝ)) (z₁ := 14 / 20) (z₂ := 21 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1
      h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h21 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (2361 / 10000 : ℝ)) (bb := (522 / 625 : ℝ)) (bl := (4 / 5 : ℝ))
      (r := (1177 / 5000 : ℝ)) (z₁ := 15 / 20) (z₂ := 21 / 20) (S₂ := (3549 / 2500 : ℝ))
      (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h21 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (2361 / 10000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (r := (1177 / 5000 : ℝ)) (z₁ := 16 / 20) (z₂ := 20 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h20 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (2361 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (1177 / 5000 : ℝ)) (z₁ := 17 / 20) (z₂ := 19 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h19 (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h6 | h6
  · exact cellA4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (19 / 25 : ℝ)) (vl := (2361 / 10000 : ℝ)) (vb := (1193 / 5000 : ℝ))
      (bb := (3571 / 5000 : ℝ)) (r := (1177 / 5000 : ℝ)) (z₁ := 19 / 20) (z₂ := 18 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h18 (by norm_num)
      (by norm_num)
  rcases le_total a (87 / 100 : ℝ) with h7 | h7
  · exact cellA4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (19 / 25 : ℝ))
      (a₂ := (87 / 100 : ℝ)) (vl := (2361 / 10000 : ℝ)) (vb := (1193 / 5000 : ℝ))
      (bb := (13 / 20 : ℝ)) (r := (1177 / 5000 : ℝ)) (z₁ := 21 / 20) (z₂ := 16 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h16 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (11 / 10 : ℝ)) (κ₂ := (6 / 5 : ℝ)) (a₁ := (87 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2361 / 10000 : ℝ)) (vb := (1193 / 5000 : ℝ)) (bb := (4931 / 10000 : ℝ))
    (r := (1177 / 5000 : ℝ)) (z₁ := 24 / 20) (z₂ := 12 / 20) (S₂ := (22777 / 10000 : ℝ))
    (S₃ := (2653 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h12 (by norm_num)
    (by norm_num)

/-- The strip `6 / 5 ≤ κ ≤ 13 / 10`: 12 cells of `a`. -/
lemma strip_3 {κ a b v : ℝ} (hκ1 : (6 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (19 / 50 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (19 / 50 : ℝ))
      (vl := (2339 / 10000 : ℝ)) (vb := (1183 / 5000 : ℝ)) (bb := (1 : ℝ)) (r := (2753 / 10000 : ℝ))
      (z₁ := 10 / 20) (z₂ := 26 / 20) (S₂ := (11753 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (10 / 20) = 20 / 20 by norm_num]; exact shc_h20) shc_h26 (by norm_num)
      (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (19 / 50 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (37 / 40 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 12 / 20) (z₂ := 25 / 20)
      (S₂ := (629 / 500 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h25 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (111 / 125 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 14 / 20) (z₂ := 24 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h24 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 23 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h23 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 22 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h22 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (8147 / 10000 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 22 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h22 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 21 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h21 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (69 / 100 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (3619 / 5000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 20 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h20 (by norm_num)
  rcases le_total a (73 / 100 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (69 / 100 : ℝ))
      (a₂ := (73 / 100 : ℝ)) (vl := (2339 / 10000 : ℝ)) (bb := (7239 / 10000 : ℝ))
      (bl := (3417 / 5000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 19 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h19 (by norm_num)
  rcases le_total a (4 / 5 : ℝ) with h9 | h9
  · exact cellA4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (73 / 100 : ℝ))
      (a₂ := (4 / 5 : ℝ)) (vl := (2339 / 10000 : ℝ)) (vb := (1183 / 5000 : ℝ))
      (bb := (1367 / 2000 : ℝ)) (r := (2753 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 18 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8
      h9 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h18 (by norm_num)
      (by norm_num)
  rcases le_total a (23 / 25 : ℝ) with h10 | h10
  · exact cellA4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (4 / 5 : ℝ))
      (a₂ := (23 / 25 : ℝ)) (vl := (2339 / 10000 : ℝ)) (vb := (1183 / 5000 : ℝ)) (bb := (3 / 5 : ℝ))
      (r := (2753 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 16 / 20) (S₂ := (22777 / 10000 : ℝ))
      (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h16 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (6 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (23 / 25 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2339 / 10000 : ℝ)) (vb := (1183 / 5000 : ℝ)) (bb := (49 / 125 : ℝ))
    (r := (2753 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 11 / 20) (S₂ := (25751 / 10000 : ℝ))
    (S₃ := (10513 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h11 (by norm_num)
    (by norm_num)

/-- The strip `13 / 10 ≤ κ ≤ 7 / 5`: 17 cells of `a`. -/
lemma strip_4 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (7 / 5 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (7 / 20 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (7 / 20 : ℝ))
      (vl := (463 / 2000 : ℝ)) (vb := (1173 / 5000 : ℝ)) (bb := (1 : ℝ)) (r := (1591 / 5000 : ℝ))
      (z₁ := 10 / 20) (z₂ := 28 / 20) (S₂ := (11753 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (10 / 20) = 20 / 20 by norm_num]; exact shc_h20) shc_h28 (by norm_num)
      (by norm_num)
  rcases le_total a (21 / 50 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (7 / 20 : ℝ))
      (a₂ := (21 / 50 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (1171 / 1250 : ℝ))
      (bl := (363 / 400 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 12 / 20) (z₂ := 27 / 20)
      (S₂ := (629 / 500 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h27 (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (21 / 50 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (2269 / 2500 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 13 / 20) (z₂ := 26 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h26 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (1 / 2 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (111 / 125 : ℝ)) (bl := (433 / 500 : ℝ))
      (r := (1591 / 5000 : ℝ)) (z₁ := 14 / 20) (z₂ := 25 / 20) (S₂ := (13603 / 10000 : ℝ))
      (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h25 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (1 / 2 : ℝ))
      (a₂ := (53 / 100 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (8661 / 10000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 15 / 20) (z₂ := 25 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h25 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (53 / 100 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 16 / 20) (z₂ := 24 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h24 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 17 / 20) (z₂ := 24 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h24 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (8147 / 10000 : ℝ)) (bl := (4 / 5 : ℝ))
      (r := (1591 / 5000 : ℝ)) (z₁ := 17 / 20) (z₂ := 23 / 20) (S₂ := (3891 / 2500 : ℝ))
      (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h23 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (31 / 50 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 18 / 20) (z₂ := 23 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h23 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (31 / 50 : ℝ))
      (a₂ := (16 / 25 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (7847 / 10000 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 18 / 20) (z₂ := 22 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8
      h9 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h22 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (16 / 25 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 19 / 20) (z₂ := 22 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9
      h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h22 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 21 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h21 (by norm_num)
  rcases le_total a (37 / 50 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (37 / 50 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (3363 / 5000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 21 / 20) (z₂ := 20 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h11 h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h20 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (37 / 50 : ℝ))
      (a₂ := (39 / 50 : ℝ)) (vl := (463 / 2000 : ℝ)) (bb := (6727 / 10000 : ℝ))
      (bl := (6257 / 10000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 22 / 20) (z₂ := 19 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h19 (by norm_num)
  rcases le_total a (17 / 20 : ℝ) with h14 | h14
  · exact cellA4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (39 / 50 : ℝ))
      (a₂ := (17 / 20 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (3129 / 5000 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 24 / 20) (z₂ := 18 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13
      h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h18 (by norm_num)
      (by norm_num)
  rcases le_total a (99 / 100 : ℝ) with h15 | h15
  · exact cellA4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (17 / 20 : ℝ))
      (a₂ := (99 / 100 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (1317 / 2500 : ℝ)) (r := (1591 / 5000 : ℝ)) (z₁ := 28 / 20) (z₂ := 15 / 20)
      (S₂ := (29259 / 10000 : ℝ)) (S₃ := (2193 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14
      h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h15 (by norm_num)
      (by norm_num)
  exact cellB4 (κ₁ := (13 / 10 : ℝ)) (κ₂ := (7 / 5 : ℝ)) (a₁ := (99 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (463 / 2000 : ℝ)) (bb := (1411 / 10000 : ℝ)) (bl := (0 : ℝ)) (r := (1591 / 5000 : ℝ))
    (z₁ := 28 / 20) (z₂ := 4 / 20) (S₂ := (29259 / 10000 : ℝ)) (S₃ := (10067 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h15 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h4 (by norm_num)

/-- The strip `7 / 5 ≤ κ ≤ 3 / 2`: 21 cells of `a`. -/
lemma strip_5 {κ a b v : ℝ} (hκ1 : (7 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (3 / 2 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (17 / 50 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (17 / 50 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (vb := (581 / 2500 : ℝ)) (bb := (1 : ℝ)) (r := (3639 / 10000 : ℝ))
      (z₁ := 11 / 20) (z₂ := 30 / 20) (S₂ := (12143 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h30 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (17 / 50 : ℝ)) (a₂ := (2 / 5 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (bb := (1881 / 2000 : ℝ)) (bl := (1833 / 2000 : ℝ))
      (r := (3639 / 10000 : ℝ)) (z₁ := 12 / 20) (z₂ := 29 / 20) (S₂ := (629 / 500 : ℝ))
      (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h29 (by norm_num)
  rcases le_total a (11 / 25 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (2 / 5 : ℝ)) (a₂ := (11 / 25 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (bb := (4583 / 5000 : ℝ)) (bl := (8979 / 10000 : ℝ))
      (r := (3639 / 10000 : ℝ)) (z₁ := 14 / 20) (z₂ := 28 / 20) (S₂ := (13603 / 10000 : ℝ))
      (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h28 (by norm_num)
  rcases le_total a (47 / 100 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (11 / 25 : ℝ))
      (a₂ := (47 / 100 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (449 / 500 : ℝ))
      (bl := (4413 / 5000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 27 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2
      h3 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h27 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (47 / 100 : ℝ))
      (a₂ := (1 / 2 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (8827 / 10000 : ℝ))
      (bl := (433 / 500 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 27 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3
      h4 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h27 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (1 / 2 : ℝ)) (a₂ := (13 / 25 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (bb := (8661 / 10000 : ℝ)) (bl := (8541 / 10000 : ℝ))
      (r := (3639 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 26 / 20) (S₂ := (928 / 625 : ℝ))
      (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h26 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (13 / 25 : ℝ))
      (a₂ := (27 / 50 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (526 / 625 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 26 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h26 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (27 / 50 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (8417 / 10000 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 26 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h26 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 25 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h25 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (29 / 50 : ℝ)) (a₂ := (3 / 5 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (bb := (8147 / 10000 : ℝ)) (bl := (4 / 5 : ℝ))
      (r := (3639 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 25 / 20) (S₂ := (8173 / 5000 : ℝ))
      (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h25 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 25 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h25 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 24 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h24 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 24 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11 h12
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h24 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 23 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h23 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h14 | h14
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 23 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13
      h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h23 (by norm_num)
  rcases le_total a (73 / 100 : ℝ) with h15 | h15
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (73 / 100 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (3417 / 5000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 22 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h14 h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h22 (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h16 | h16
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (73 / 100 : ℝ))
      (a₂ := (19 / 25 : ℝ)) (vl := (2291 / 10000 : ℝ)) (bb := (1367 / 2000 : ℝ))
      (bl := (6499 / 10000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 21 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15
      h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h21 (by norm_num)
  rcases le_total a (4 / 5 : ℝ) with h17 | h17
  · exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (19 / 25 : ℝ)) (a₂ := (4 / 5 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (bb := (13 / 20 : ℝ)) (bl := (5999 / 10000 : ℝ))
      (r := (3639 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 20 / 20) (S₂ := (22777 / 10000 : ℝ))
      (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16 h17 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h20 (by norm_num)
  rcases le_total a (43 / 50 : ℝ) with h18 | h18
  · exact cellA4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (4 / 5 : ℝ)) (a₂ := (43 / 50 : ℝ))
      (vl := (2291 / 10000 : ℝ)) (vb := (581 / 2500 : ℝ)) (bb := (3 / 5 : ℝ))
      (r := (3639 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 18 / 20) (S₂ := (25751 / 10000 : ℝ))
      (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17 h18 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h18 (by norm_num)
      (by norm_num)
  rcases le_total a (49 / 50 : ℝ) with h19 | h19
  · exact cellA4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (43 / 50 : ℝ))
      (a₂ := (49 / 50 : ℝ)) (vl := (2291 / 10000 : ℝ)) (vb := (581 / 2500 : ℝ))
      (bb := (5103 / 10000 : ℝ)) (r := (3639 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 16 / 20)
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h16 (by norm_num)
      (by norm_num)
  exact cellB4 (κ₁ := (7 / 5 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (49 / 50 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2291 / 10000 : ℝ)) (bb := (199 / 1000 : ℝ)) (bl := (0 : ℝ)) (r := (3639 / 10000 : ℝ))
    (z₁ := 30 / 20) (z₂ := 6 / 20) (S₂ := (6679 / 2000 : ℝ)) (S₃ := (10151 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h19 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h6 (by norm_num)

/-- The strip `3 / 2 ≤ κ ≤ 8 / 5`: 30 cells of `a`. -/
lemma strip_6 {κ a b v : ℝ} (hκ1 : (3 / 2 : ℝ) ≤ κ) (hκ2 : κ ≤ (8 / 5 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ))
      (vl := (1133 / 5000 : ℝ)) (vb := (1151 / 5000 : ℝ)) (bb := (1 : ℝ)) (r := (4123 / 10000 : ℝ))
      (z₁ := 11 / 20) (z₂ := 32 / 20) (S₂ := (12143 / 10000 : ℝ)) (S₃ := (928 / 625 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h32 (by norm_num)
      (by norm_num)
  rcases le_total a (39 / 100 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (33 / 100 : ℝ))
      (a₂ := (39 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1151 / 1250 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 13 / 20) (z₂ := 31 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h31 (by norm_num)
  rcases le_total a (43 / 100 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (39 / 100 : ℝ))
      (a₂ := (43 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (9209 / 10000 : ℝ))
      (bl := (2257 / 2500 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 14 / 20) (z₂ := 30 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1
      h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h30 (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (43 / 100 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (9029 / 10000 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 29 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h29 (by norm_num)
  rcases le_total a (12 / 25 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (12 / 25 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (111 / 125 : ℝ))
      (bl := (2193 / 2500 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 29 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h29 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (12 / 25 : ℝ)) (a₂ := (1 / 2 : ℝ))
      (vl := (1133 / 5000 : ℝ)) (bb := (8773 / 10000 : ℝ)) (bl := (433 / 500 : ℝ))
      (r := (4123 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 29 / 20) (S₂ := (928 / 625 : ℝ))
      (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h29 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (1 / 2 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (8661 / 10000 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 28 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5
      h6 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h28 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (13 / 25 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (8541 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 28 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h28 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (13 / 25 : ℝ))
      (a₂ := (53 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 28 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7
      h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h28 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (53 / 100 : ℝ))
      (a₂ := (27 / 50 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (526 / 625 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 28 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8
      h9 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h28 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (27 / 50 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (8417 / 10000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 27 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9
      h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h27 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 27 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h27 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 27 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 27 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h14 | h14
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (8147 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 27 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13
      h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h15 | h15
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (323 / 400 : ℝ)) (bl := (4 / 5 : ℝ))
      (r := (4123 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 26 / 20) (S₂ := (3627 / 2000 : ℝ))
      (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h26 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h16 | h16
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 26 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15
      h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h26 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h17 | h17
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (31 / 50 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 26 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h26 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h18 | h18
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (31 / 50 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (7847 / 10000 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 26 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h26 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h19 | h19
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (16 / 25 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 25 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h25 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h20 | h20
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (16 / 25 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 25 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h19
      h20 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h25 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h21 | h21
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (33 / 50 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (19 / 25 : ℝ)) (bl := (939 / 1250 : ℝ))
      (r := (4123 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 25 / 20) (S₂ := (20261 / 10000 : ℝ))
      (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h20 h21 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h25 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h22 | h22
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (33 / 50 : ℝ))
      (a₂ := (17 / 25 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (7513 / 10000 : ℝ))
      (bl := (1833 / 2500 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 25 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h21
      h22 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h25 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h23 | h23
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (17 / 25 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (7333 / 10000 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 24 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h22 h23
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h24 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h24 | h24
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (18 / 25 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (6939 / 10000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 23 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h23
      h24 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h23 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h25 | h25
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (18 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ))
      (vl := (1133 / 5000 : ℝ)) (bb := (347 / 500 : ℝ)) (bl := (3307 / 5000 : ℝ))
      (r := (4123 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 23 / 20) (S₂ := (22777 / 10000 : ℝ))
      (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h24 h25 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h23 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h26 | h26
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (3 / 4 : ℝ)) (a₂ := (39 / 50 : ℝ))
      (vl := (1133 / 5000 : ℝ)) (bb := (1323 / 2000 : ℝ)) (bl := (6257 / 10000 : ℝ))
      (r := (4123 / 10000 : ℝ)) (z₁ := 25 / 20) (z₂ := 22 / 20) (S₂ := (12101 / 5000 : ℝ))
      (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h25 h26 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h22 (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h27 | h27
  · exact cellB4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (39 / 50 : ℝ))
      (a₂ := (81 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (bb := (3129 / 5000 : ℝ))
      (bl := (733 / 1250 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 21 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h26
      h27 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h21 (by norm_num)
  rcases le_total a (87 / 100 : ℝ) with h28 | h28
  · exact cellA4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (81 / 100 : ℝ))
      (a₂ := (87 / 100 : ℝ)) (vl := (1133 / 5000 : ℝ)) (vb := (1151 / 5000 : ℝ))
      (bb := (1173 / 2000 : ℝ)) (r := (4123 / 10000 : ℝ)) (z₁ := 28 / 20) (z₂ := 19 / 20)
      (S₂ := (29259 / 10000 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h27
      h28 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h19 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (87 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (1133 / 5000 : ℝ)) (vb := (1151 / 5000 : ℝ)) (bb := (4931 / 10000 : ℝ))
    (r := (4123 / 10000 : ℝ)) (z₁ := 32 / 20) (z₂ := 16 / 20) (S₂ := (38271 / 10000 : ℝ))
    (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h28 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h16 (by norm_num)
    (by norm_num)

end Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D
