/-
  Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
  The numerical inequality of the one-link response with its first part kept exactly, by a
  table of cells. For `0 ≤ κ ≤ 1704/1000`, `a ≥ 0`, `b ≥ 0`, `a² + b² = 1`, `0 < v ≤ 1/4`,
  `(κ² + 4) v² + 3 v ≥ 1` and `(2/3) κ² v² + 4 v ≤ 1`: `Tfun3 κ a b v ≤ 2819/10000`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

/-!
# The table of cells of the one-link response of SU(2), anisotropy term kept

## What it binds
`Tfun3`, `Adm3`, `cellA`, `cellB` and the bounds `shc_h…` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D`.

## The statement it supplies
`num_bound_kept` closes the bound of `frame_bound_kept`
(`Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D`) at the constant `2819/10000`
for tilts of norm at most `852/1000 = 6 · (142/1000)`, and
`156 (2 · (2819/10000) · (142/1000))² < 1`:
`Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D`
passes it to the window up to `142/1000`.

## What it proves
* `strip_0` to `strip_6`: `Tfun3 κ a b v ≤ 2819/10000` on the 7 strips of `κ` that end at
  `4/5`, `13/10`, `3/2`, `8/5`, `33/20`, `42/25`, `213/125`,
  each by cells of `a` (112 cells in all: 38 by `cellA`, 74 by `cellB`), each cell by rational
  arithmetic.
* `num_bound_kept`: `Tfun3 κ a b v ≤ 2819/10000` on the whole range.

## How the table was found
By a search in exact rational arithmetic, with `1051272/1000000` for `exp (1/20)` and
`31415/10000` for `π`; the search and the program that wrote the cells are kept in
`hand_20261210b/krwindow_1219/w142/` (`n2_cells.py`, `n6_cells.py`, `mk_w2.py`). The largest
bound of a cell is `0.28188`.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

/-- The strip `0 ≤ κ ≤ 4 / 5`: 2 cells of `a`. -/
lemma strip_0 {κ a b v : ℝ} (hκ1 : (0 : ℝ) ≤ κ) (hκ2 : κ ≤ (4 / 5 : ℝ)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (4 / 5 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (4 / 5 : ℝ))
      (vl := (303 / 1250 : ℝ)) (vb := (1 / 4 : ℝ)) (bb := (1 : ℝ)) (z₁ := 13 / 20) (z₂ := 16 / 20)
      (S₁ := (134 / 125 : ℝ)) (S₂ := (2613 / 2000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1
      hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h13
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h16 (by norm_num)
      (by norm_num)
  exact cellA (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (4 / 5 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (303 / 1250 : ℝ)) (vb := (1 / 4 : ℝ)) (bb := (3 / 5 : ℝ)) (z₁ := 16 / 20) (z₂ := 10 / 20)
    (S₁ := (5551 / 5000 : ℝ)) (S₂ := (928 / 625 : ℝ)) (S₃ := (10423 / 10000 : ℝ)) (by norm_num) hκ1
    hκ2 (by norm_num) h0 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) shc_h16
    (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h10 (by norm_num)
    (by norm_num)

/-- The strip `4 / 5 ≤ κ ≤ 13 / 10`: 9 cells of `a`. -/
lemma strip_1 {κ a b v : ℝ} (hκ1 : (4 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (23 / 50 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (23 / 50 : ℝ))
      (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ)) (bb := (1 : ℝ)) (z₁ := 12 / 20)
      (z₂ := 26 / 20) (S₁ := (2653 / 2500 : ℝ)) (S₂ := (629 / 500 : ℝ)) (S₃ := (2613 / 2000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h12
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h26 (by norm_num)
      (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h1 | h1
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (111 / 125 : ℝ)) (z₁ := 15 / 20) (z₂ := 24 / 20) (S₁ := (2193 / 2000 : ℝ))
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h15 (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30)
      shc_h24 (by norm_num) (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h2 | h2
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (8217 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 22 / 20) (S₁ := (11249 / 10000 : ℝ))
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1
      h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h17 (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34)
      shc_h22 (by norm_num) (by norm_num)
  rcases le_total a (73 / 100 : ℝ) with h3 | h3
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (73 / 100 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (19 / 25 : ℝ)) (z₁ := 19 / 20) (z₂ := 20 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2
      h3 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h19 (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38)
      shc_h20 (by norm_num) (by norm_num)
  rcases le_total a (4 / 5 : ℝ) with h4 | h4
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (73 / 100 : ℝ))
      (a₂ := (4 / 5 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (1367 / 2000 : ℝ)) (z₁ := 21 / 20) (z₂ := 18 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3
      h4 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h21 (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42)
      shc_h18 (by norm_num) (by norm_num)
  rcases le_total a (22 / 25 : ℝ) with h5 | h5
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (4 / 5 : ℝ))
      (a₂ := (22 / 25 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ)) (bb := (3 / 5 : ℝ))
      (z₁ := 23 / 20) (z₂ := 16 / 20) (S₁ := (2471 / 2000 : ℝ)) (S₂ := (10733 / 5000 : ℝ))
      (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h16 (by norm_num)
      (by norm_num)
  rcases le_total a (23 / 25 : ℝ) with h6 | h6
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (22 / 25 : ℝ))
      (a₂ := (23 / 25 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (19 / 40 : ℝ)) (z₁ := 24 / 20) (z₂ := 13 / 20) (S₁ := (629 / 500 : ℝ))
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (134 / 125 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h24 (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48)
      shc_h13 (by norm_num) (by norm_num)
  rcases le_total a (24 / 25 : ℝ) with h7 | h7
  · exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (23 / 25 : ℝ))
      (a₂ := (24 / 25 : ℝ)) (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ))
      (bb := (49 / 125 : ℝ)) (z₁ := 25 / 20) (z₂ := 11 / 20) (S₁ := (801 / 625 : ℝ))
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (10513 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h25 (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50)
      shc_h11 (by norm_num) (by norm_num)
  exact cellA (κ₁ := (4 / 5 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (24 / 25 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (463 / 2000 : ℝ)) (vb := (2437 / 10000 : ℝ)) (bb := (7 / 25 : ℝ)) (z₁ := 26 / 20)
    (z₂ := 8 / 20) (S₁ := (2613 / 2000 : ℝ)) (S₂ := (25751 / 10000 : ℝ)) (S₃ := (10269 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h7 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
    (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h8 (by norm_num)
    (by norm_num)

/-- The strip `13 / 10 ≤ κ ≤ 3 / 2`: 14 cells of `a`. -/
lemma strip_2 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (3 / 2 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (2 / 5 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (2 / 5 : ℝ))
      (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ)) (bb := (1 : ℝ)) (z₁ := 12 / 20)
      (z₂ := 30 / 20) (S₁ := (2653 / 2500 : ℝ)) (S₂ := (629 / 500 : ℝ)) (S₃ := (3549 / 2500 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h12
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h30 (by norm_num)
      (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h1 | h1
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (2 / 5 : ℝ)) (a₂ := (1 / 2 : ℝ))
      (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ)) (bb := (4583 / 5000 : ℝ)) (z₁ := 15 / 20)
      (z₂ := 28 / 20) (S₁ := (2193 / 2000 : ℝ)) (S₂ := (3549 / 2500 : ℝ))
      (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h15
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h28 (by norm_num)
      (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h2 | h2
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (1 / 2 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (8661 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 26 / 20) (S₁ := (11249 / 10000 : ℝ))
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h17 (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34)
      shc_h26 (by norm_num) (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h3 | h3
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (1657 / 2000 : ℝ)) (z₁ := 18 / 20) (z₂ := 25 / 20) (S₁ := (5703 / 5000 : ℝ))
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h18 (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36)
      shc_h25 (by norm_num) (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h4 | h4
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (8001 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 25 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h19 (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38)
      shc_h25 (by norm_num) (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h5 | h5
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (33 / 50 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (3883 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 24 / 20) (S₁ := (11753 / 10000 : ℝ))
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h20 (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40)
      shc_h24 (by norm_num) (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h6 | h6
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (33 / 50 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (7513 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 23 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5
      h6 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h21 (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42)
      shc_h23 (by norm_num) (by norm_num)
  rcases le_total a (73 / 100 : ℝ) with h7 | h7
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (73 / 100 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (3571 / 5000 : ℝ)) (z₁ := 22 / 20) (z₂ := 22 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h22 (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44)
      shc_h22 (by norm_num) (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h8 | h8
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (73 / 100 : ℝ))
      (a₂ := (19 / 25 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (1367 / 2000 : ℝ)) (z₁ := 23 / 20) (z₂ := 21 / 20) (S₁ := (2471 / 2000 : ℝ))
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h23 (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46)
      shc_h21 (by norm_num) (by norm_num)
  rcases le_total a (4 / 5 : ℝ) with h9 | h9
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (19 / 25 : ℝ))
      (a₂ := (4 / 5 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ)) (bb := (13 / 20 : ℝ))
      (z₁ := 24 / 20) (z₂ := 20 / 20) (S₁ := (629 / 500 : ℝ)) (S₂ := (22777 / 10000 : ℝ))
      (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h24
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h20 (by norm_num)
      (by norm_num)
  rcases le_total a (43 / 50 : ℝ) with h10 | h10
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (4 / 5 : ℝ))
      (a₂ := (43 / 50 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ)) (bb := (3 / 5 : ℝ))
      (z₁ := 26 / 20) (z₂ := 18 / 20) (S₁ := (2613 / 2000 : ℝ)) (S₂ := (25751 / 10000 : ℝ))
      (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h18 (by norm_num)
      (by norm_num)
  rcases le_total a (9 / 10 : ℝ) with h11 | h11
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (43 / 50 : ℝ))
      (a₂ := (9 / 10 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (5103 / 10000 : ℝ)) (z₁ := 27 / 20) (z₂ := 16 / 20) (S₁ := (13327 / 10000 : ℝ))
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h27 (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54)
      shc_h16 (by norm_num) (by norm_num)
  rcases le_total a (24 / 25 : ℝ) with h12 | h12
  · exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (9 / 10 : ℝ))
      (a₂ := (24 / 25 : ℝ)) (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ))
      (bb := (4359 / 10000 : ℝ)) (z₁ := 29 / 20) (z₂ := 14 / 20) (S₁ := (3473 / 2500 : ℝ))
      (S₂ := (15621 / 5000 : ℝ)) (S₃ := (5419 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h29 (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58)
      shc_h14 (by norm_num) (by norm_num)
  exact cellA (κ₁ := (13 / 10 : ℝ)) (κ₂ := (3 / 2 : ℝ)) (a₁ := (24 / 25 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (283 / 1250 : ℝ)) (vb := (1173 / 5000 : ℝ)) (bb := (7 / 25 : ℝ)) (z₁ := 30 / 20)
    (z₂ := 9 / 20) (S₁ := (3549 / 2500 : ℝ)) (S₂ := (6679 / 2000 : ℝ)) (S₃ := (5171 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h12 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h30
    (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h9 (by norm_num)
    (by norm_num)

/-- The strip `3 / 2 ≤ κ ≤ 8 / 5`: 20 cells of `a`. -/
lemma strip_3 {κ a b v : ℝ} (hκ1 : (3 / 2 : ℝ) ≤ κ) (hκ2 : κ ≤ (8 / 5 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (39 / 100 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (39 / 100 : ℝ))
      (vl := (1119 / 5000 : ℝ)) (vb := (1151 / 5000 : ℝ)) (bb := (1 : ℝ)) (z₁ := 13 / 20)
      (z₂ := 32 / 20) (S₁ := (134 / 125 : ℝ)) (S₂ := (2613 / 2000 : ℝ)) (S₃ := (928 / 625 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h13
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h32 (by norm_num)
      (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h1 | h1
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (39 / 100 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (9209 / 10000 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 30 / 20) (S₁ := (2193 / 2000 : ℝ))
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h15
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h30 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h2 | h2
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (111 / 125 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 29 / 20) (S₁ := (11249 / 10000 : ℝ))
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h17
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h29 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h3 | h3
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (27 / 50 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (526 / 625 : ℝ)) (z₁ := 18 / 20) (z₂ := 28 / 20) (S₁ := (5703 / 5000 : ℝ))
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2
      h3 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h18
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h28 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h4 | h4
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (27 / 50 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (8417 / 10000 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (z₁ := 19 / 20) (z₂ := 27 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3
      h4 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h19
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h5 | h5
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (z₁ := 19 / 20) (z₂ := 27 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4
      h5 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h19
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h6 | h6
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (31 / 50 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 26 / 20) (S₁ := (11753 / 10000 : ℝ))
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h20
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h26 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h7 | h7
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (31 / 50 : ℝ))
      (a₂ := (16 / 25 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (7847 / 10000 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 26 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h26 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h8 | h8
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (16 / 25 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 25 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h25 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h9 | h9
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 25 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h25 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h10 | h10
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (17 / 25 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (1833 / 2500 : ℝ)) (z₁ := 22 / 20) (z₂ := 24 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h24 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h11 | h11
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (17 / 25 : ℝ)) (a₂ := (7 / 10 : ℝ))
      (vl := (1119 / 5000 : ℝ)) (bb := (7333 / 10000 : ℝ)) (bl := (7141 / 10000 : ℝ))
      (z₁ := 23 / 20) (z₂ := 24 / 20) (S₁ := (2471 / 2000 : ℝ)) (S₂ := (10733 / 5000 : ℝ))
      (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h24 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h12 | h12
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (7 / 10 : ℝ)) (a₂ := (18 / 25 : ℝ))
      (vl := (1119 / 5000 : ℝ)) (bb := (3571 / 5000 : ℝ)) (bl := (6939 / 10000 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 23 / 20) (S₁ := (629 / 500 : ℝ)) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h24 (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48)
      shc_h23 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h13 | h13
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (18 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ))
      (vl := (1119 / 5000 : ℝ)) (bb := (347 / 500 : ℝ)) (bl := (3307 / 5000 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 23 / 20) (S₁ := (629 / 500 : ℝ)) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h24 (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48)
      shc_h23 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h14 | h14
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (3 / 4 : ℝ)) (a₂ := (39 / 50 : ℝ))
      (vl := (1119 / 5000 : ℝ)) (bb := (1323 / 2000 : ℝ)) (bl := (6257 / 10000 : ℝ)) (z₁ := 25 / 20)
      (z₂ := 22 / 20) (S₁ := (801 / 625 : ℝ)) (S₂ := (12101 / 5000 : ℝ)) (S₃ := (12143 / 10000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h25 (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50)
      shc_h22 (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h15 | h15
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (39 / 50 : ℝ))
      (a₂ := (81 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (3129 / 5000 : ℝ))
      (bl := (733 / 1250 : ℝ)) (z₁ := 26 / 20) (z₂ := 21 / 20) (S₁ := (2613 / 2000 : ℝ))
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14
      h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h21 (by norm_num)
  rcases le_total a (21 / 25 : ℝ) with h16 | h16
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (81 / 100 : ℝ))
      (a₂ := (21 / 25 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (1173 / 2000 : ℝ))
      (bl := (217 / 400 : ℝ)) (z₁ := 27 / 20) (z₂ := 19 / 20) (S₁ := (13327 / 10000 : ℝ))
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15
      h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h27
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h19 (by norm_num)
  rcases le_total a (87 / 100 : ℝ) with h17 | h17
  · exact cellB (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (21 / 25 : ℝ))
      (a₂ := (87 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (bb := (2713 / 5000 : ℝ))
      (bl := (493 / 1000 : ℝ)) (z₁ := 28 / 20) (z₂ := 18 / 20) (S₁ := (13603 / 10000 : ℝ))
      (S₂ := (29259 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h28
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h18 (by norm_num)
  rcases le_total a (93 / 100 : ℝ) with h18 | h18
  · exact cellA (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (87 / 100 : ℝ))
      (a₂ := (93 / 100 : ℝ)) (vl := (1119 / 5000 : ℝ)) (vb := (1151 / 5000 : ℝ))
      (bb := (4931 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 16 / 20) (S₁ := (3549 / 2500 : ℝ))
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h30 (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60)
      shc_h16 (by norm_num) (by norm_num)
  exact cellA (κ₁ := (3 / 2 : ℝ)) (κ₂ := (8 / 5 : ℝ)) (a₁ := (93 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (1119 / 5000 : ℝ)) (vb := (1151 / 5000 : ℝ)) (bb := (919 / 2500 : ℝ)) (z₁ := 32 / 20)
    (z₂ := 12 / 20) (S₁ := (928 / 625 : ℝ)) (S₂ := (38271 / 10000 : ℝ)) (S₃ := (2653 / 2500 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h18 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h32
    (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h12 (by norm_num)
    (by norm_num)

/-- The strip `8 / 5 ≤ κ ≤ 33 / 20`: 21 cells of `a`. -/
lemma strip_4 {κ a b v : ℝ} (hκ1 : (8 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (33 / 20 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (39 / 100 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (39 / 100 : ℝ))
      (vl := (139 / 625 : ℝ)) (vb := (2279 / 10000 : ℝ)) (bb := (1 : ℝ)) (z₁ := 13 / 20)
      (z₂ := 33 / 20) (S₁ := (134 / 125 : ℝ)) (S₂ := (2613 / 2000 : ℝ)) (S₃ := (7599 / 5000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h13
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h33 (by norm_num)
      (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h1 | h1
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (39 / 100 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (9209 / 10000 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 31 / 20) (S₁ := (5551 / 5000 : ℝ))
      (S₂ := (928 / 625 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h16
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h31 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h2 | h2
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (111 / 125 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 30 / 20) (S₁ := (11249 / 10000 : ℝ))
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h17
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h30 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h3 | h3
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (27 / 50 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (526 / 625 : ℝ)) (z₁ := 18 / 20) (z₂ := 29 / 20) (S₁ := (5703 / 5000 : ℝ))
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h18
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h29 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h4 | h4
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (27 / 50 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (8417 / 10000 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (z₁ := 19 / 20) (z₂ := 28 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3
      h4 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h19
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h28 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h5 | h5
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 28 / 20) (S₁ := (11753 / 10000 : ℝ))
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4
      h5 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h20
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h28 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h6 | h6
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (z₁ := 21 / 20) (z₂ := 27 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5
      h6 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h27 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h7 | h7
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (z₁ := 21 / 20) (z₂ := 27 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h27 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h8 | h8
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 26 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7
      h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h26 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h9 | h9
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (33 / 50 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (19 / 25 : ℝ)) (bl := (939 / 1250 : ℝ))
      (z₁ := 22 / 20) (z₂ := 26 / 20) (S₁ := (12143 / 10000 : ℝ)) (S₂ := (20261 / 10000 : ℝ))
      (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h26 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h10 | h10
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (33 / 50 : ℝ))
      (a₂ := (17 / 25 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (7513 / 10000 : ℝ))
      (bl := (1833 / 2500 : ℝ)) (z₁ := 23 / 20) (z₂ := 25 / 20) (S₁ := (2471 / 2000 : ℝ))
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h25 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h11 | h11
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (17 / 25 : ℝ))
      (a₂ := (69 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (7333 / 10000 : ℝ))
      (bl := (3619 / 5000 : ℝ)) (z₁ := 23 / 20) (z₂ := 25 / 20) (S₁ := (2471 / 2000 : ℝ))
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h25 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h12 | h12
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (69 / 100 : ℝ))
      (a₂ := (18 / 25 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (7239 / 10000 : ℝ))
      (bl := (6939 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 24 / 20) (S₁ := (629 / 500 : ℝ))
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h24
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h24 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h13 | h13
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (18 / 25 : ℝ))
      (a₂ := (3 / 4 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (347 / 500 : ℝ)) (bl := (3307 / 5000 : ℝ))
      (z₁ := 25 / 20) (z₂ := 23 / 20) (S₁ := (801 / 625 : ℝ)) (S₂ := (12101 / 5000 : ℝ))
      (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h25
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h23 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h14 | h14
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (3 / 4 : ℝ))
      (a₂ := (39 / 50 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (1323 / 2000 : ℝ))
      (bl := (6257 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 22 / 20) (S₁ := (2613 / 2000 : ℝ))
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h13 h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h22 (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h15 | h15
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (39 / 50 : ℝ))
      (a₂ := (81 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (3129 / 5000 : ℝ))
      (bl := (733 / 1250 : ℝ)) (z₁ := 27 / 20) (z₂ := 21 / 20) (S₁ := (13327 / 10000 : ℝ))
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14
      h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h27
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h21 (by norm_num)
  rcases le_total a (21 / 25 : ℝ) with h16 | h16
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (81 / 100 : ℝ))
      (a₂ := (21 / 25 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (1173 / 2000 : ℝ))
      (bl := (217 / 400 : ℝ)) (z₁ := 28 / 20) (z₂ := 20 / 20) (S₁ := (13603 / 10000 : ℝ))
      (S₂ := (29259 / 10000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h15 h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h28
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h20 (by norm_num)
  rcases le_total a (87 / 100 : ℝ) with h17 | h17
  · exact cellB (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (21 / 25 : ℝ))
      (a₂ := (87 / 100 : ℝ)) (vl := (139 / 625 : ℝ)) (bb := (2713 / 5000 : ℝ))
      (bl := (493 / 1000 : ℝ)) (z₁ := 29 / 20) (z₂ := 18 / 20) (S₁ := (3473 / 2500 : ℝ))
      (S₂ := (15621 / 5000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h29
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h18 (by norm_num)
  rcases le_total a (9 / 10 : ℝ) with h18 | h18
  · exact cellA (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (87 / 100 : ℝ))
      (a₂ := (9 / 10 : ℝ)) (vl := (139 / 625 : ℝ)) (vb := (2279 / 10000 : ℝ))
      (bb := (4931 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 17 / 20) (S₁ := (3549 / 2500 : ℝ))
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (11249 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h30 (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60)
      shc_h17 (by norm_num) (by norm_num)
  rcases le_total a (24 / 25 : ℝ) with h19 | h19
  · exact cellA (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (9 / 10 : ℝ))
      (a₂ := (24 / 25 : ℝ)) (vl := (139 / 625 : ℝ)) (vb := (2279 / 10000 : ℝ))
      (bb := (4359 / 10000 : ℝ)) (z₁ := 32 / 20) (z₂ := 15 / 20) (S₁ := (928 / 625 : ℝ))
      (S₂ := (38271 / 10000 : ℝ)) (S₃ := (2193 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h32 (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64)
      shc_h15 (by norm_num) (by norm_num)
  exact cellA (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (24 / 25 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (139 / 625 : ℝ)) (vb := (2279 / 10000 : ℝ)) (bb := (7 / 25 : ℝ)) (z₁ := 33 / 20)
    (z₂ := 10 / 20) (S₁ := (7599 / 5000 : ℝ)) (S₂ := (41027 / 10000 : ℝ))
    (S₃ := (10423 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h19 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h33
    (by rw [show (2 : ℝ) * (33 / 20) = 66 / 20 by norm_num]; exact shc_h66) shc_h10 (by norm_num)
    (by norm_num)

/-- The strip `33 / 20 ≤ κ ≤ 42 / 25`: 20 cells of `a`. -/
lemma strip_5 {κ a b v : ℝ} (hκ1 : (33 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (42 / 25 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (19 / 50 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (19 / 50 : ℝ))
      (vl := (277 / 1250 : ℝ)) (vb := (2267 / 10000 : ℝ)) (bb := (1 : ℝ)) (z₁ := 13 / 20)
      (z₂ := 34 / 20) (S₁ := (134 / 125 : ℝ)) (S₂ := (2613 / 2000 : ℝ)) (S₃ := (3891 / 2500 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h13
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h34 (by norm_num)
      (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h1 | h1
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (19 / 50 : ℝ))
      (a₂ := (9 / 20 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (37 / 40 : ℝ)) (bl := (893 / 1000 : ℝ))
      (z₁ := 16 / 20) (z₂ := 32 / 20) (S₁ := (5551 / 5000 : ℝ)) (S₂ := (928 / 625 : ℝ))
      (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h16
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h32 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h2 | h2
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (9 / 20 : ℝ))
      (a₂ := (1 / 2 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (8931 / 10000 : ℝ))
      (bl := (433 / 500 : ℝ)) (z₁ := 17 / 20) (z₂ := 31 / 20) (S₁ := (11249 / 10000 : ℝ))
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h17
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h31 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h3 | h3
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (1 / 2 : ℝ))
      (a₂ := (53 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (8661 / 10000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 30 / 20) (S₁ := (5703 / 5000 : ℝ))
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h18
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h30 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h4 | h4
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (53 / 100 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (z₁ := 19 / 20) (z₂ := 29 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h19
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h29 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h5 | h5
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 28 / 20) (S₁ := (11753 / 10000 : ℝ))
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4
      h5 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h20
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h28 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h6 | h6
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (z₁ := 21 / 20) (z₂ := 28 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5
      h6 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h7 | h7
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (z₁ := 22 / 20) (z₂ := 27 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h27 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h8 | h8
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 27 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7
      h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h27 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h9 | h9
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 26 / 20) (S₁ := (2471 / 2000 : ℝ))
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h26 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h10 | h10
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (69 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (3619 / 5000 : ℝ)) (z₁ := 24 / 20) (z₂ := 25 / 20) (S₁ := (629 / 500 : ℝ))
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h24
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h25 (by norm_num)
  rcases le_total a (71 / 100 : ℝ) with h11 | h11
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (69 / 100 : ℝ))
      (a₂ := (71 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (7239 / 10000 : ℝ))
      (bl := (3521 / 5000 : ℝ)) (z₁ := 24 / 20) (z₂ := 25 / 20) (S₁ := (629 / 500 : ℝ))
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h24
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h25 (by norm_num)
  rcases le_total a (37 / 50 : ℝ) with h12 | h12
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (71 / 100 : ℝ))
      (a₂ := (37 / 50 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (7043 / 10000 : ℝ))
      (bl := (3363 / 5000 : ℝ)) (z₁ := 25 / 20) (z₂ := 24 / 20) (S₁ := (801 / 625 : ℝ))
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11 h12
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h25
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h24 (by norm_num)
  rcases le_total a (77 / 100 : ℝ) with h13 | h13
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (37 / 50 : ℝ))
      (a₂ := (77 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (6727 / 10000 : ℝ))
      (bl := (319 / 500 : ℝ)) (z₁ := 26 / 20) (z₂ := 23 / 20) (S₁ := (2613 / 2000 : ℝ))
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h23 (by norm_num)
  rcases le_total a (4 / 5 : ℝ) with h14 | h14
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (77 / 100 : ℝ))
      (a₂ := (4 / 5 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (6381 / 10000 : ℝ))
      (bl := (5999 / 10000 : ℝ)) (z₁ := 27 / 20) (z₂ := 22 / 20) (S₁ := (13327 / 10000 : ℝ))
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13
      h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h27
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h22 (by norm_num)
  rcases le_total a (83 / 100 : ℝ) with h15 | h15
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (4 / 5 : ℝ))
      (a₂ := (83 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (3 / 5 : ℝ)) (bl := (5577 / 10000 : ℝ))
      (z₁ := 28 / 20) (z₂ := 21 / 20) (S₁ := (13603 / 10000 : ℝ)) (S₂ := (29259 / 10000 : ℝ))
      (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h28
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h21 (by norm_num)
  rcases le_total a (43 / 50 : ℝ) with h16 | h16
  · exact cellB (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (83 / 100 : ℝ))
      (a₂ := (43 / 50 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (2789 / 5000 : ℝ))
      (bl := (2551 / 5000 : ℝ)) (z₁ := 29 / 20) (z₂ := 19 / 20) (S₁ := (3473 / 2500 : ℝ))
      (S₂ := (15621 / 5000 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15
      h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h29
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h19 (by norm_num)
  rcases le_total a (89 / 100 : ℝ) with h17 | h17
  · exact cellA (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (43 / 50 : ℝ))
      (a₂ := (89 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (vb := (2267 / 10000 : ℝ))
      (bb := (5103 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 18 / 20) (S₁ := (3549 / 2500 : ℝ))
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h30 (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60)
      shc_h18 (by norm_num) (by norm_num)
  rcases le_total a (19 / 20 : ℝ) with h18 | h18
  · exact cellA (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (89 / 100 : ℝ))
      (a₂ := (19 / 20 : ℝ)) (vl := (277 / 1250 : ℝ)) (vb := (2267 / 10000 : ℝ))
      (bb := (57 / 125 : ℝ)) (z₁ := 32 / 20) (z₂ := 16 / 20) (S₁ := (928 / 625 : ℝ))
      (S₂ := (38271 / 10000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h32 (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64)
      shc_h16 (by norm_num) (by norm_num)
  exact cellA (κ₁ := (33 / 20 : ℝ)) (κ₂ := (42 / 25 : ℝ)) (a₁ := (19 / 20 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (277 / 1250 : ℝ)) (vb := (2267 / 10000 : ℝ)) (bb := (3123 / 10000 : ℝ)) (z₁ := 34 / 20)
    (z₂ := 11 / 20) (S₁ := (3891 / 2500 : ℝ)) (S₂ := (44019 / 10000 : ℝ))
    (S₃ := (10513 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h34
    (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h11 (by norm_num)
    (by norm_num)

/-- The strip `42 / 25 ≤ κ ≤ 213 / 125`: 26 cells of `a`. -/
lemma strip_6 {κ a b v : ℝ} (hκ1 : (42 / 25 : ℝ) ≤ κ) (hκ2 : κ ≤ (213 / 125 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm3 κ a b v) : Tfun3 κ a b v ≤ 2819 / 10000 := by
  rcases le_total a (37 / 100 : ℝ) with h0 | h0
  · exact cellA (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (0 : ℝ))
      (a₂ := (37 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (vb := (113 / 500 : ℝ)) (bb := (1 : ℝ))
      (z₁ := 13 / 20) (z₂ := 35 / 20) (S₁ := (134 / 125 : ℝ)) (S₂ := (2613 / 2000 : ℝ))
      (S₃ := (7973 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h13
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h35 (by norm_num)
      (by norm_num)
  rcases le_total a (11 / 25 : ℝ) with h1 | h1
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (37 / 100 : ℝ))
      (a₂ := (11 / 25 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (9291 / 10000 : ℝ))
      (bl := (8979 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 32 / 20) (S₁ := (2193 / 2000 : ℝ))
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h15
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h32 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h2 | h2
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (11 / 25 : ℝ))
      (a₂ := (49 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (449 / 500 : ℝ))
      (bl := (8717 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 31 / 20) (S₁ := (11249 / 10000 : ℝ))
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h17
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h31 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h3 | h3
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (49 / 100 : ℝ))
      (a₂ := (13 / 25 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (4359 / 5000 : ℝ))
      (bl := (8541 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 30 / 20) (S₁ := (5703 / 5000 : ℝ))
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h18
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h30 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h4 | h4
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (13 / 25 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 30 / 20) (S₁ := (5787 / 5000 : ℝ))
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h19
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h30 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h5 | h5
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (z₁ := 20 / 20) (z₂ := 29 / 20) (S₁ := (11753 / 10000 : ℝ))
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h20
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h29 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h6 | h6
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 29 / 20) (S₁ := (11753 / 10000 : ℝ))
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h20
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h29 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h7 | h7
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (8147 / 10000 : ℝ)) (bl := (4 / 5 : ℝ))
      (z₁ := 21 / 20) (z₂ := 28 / 20) (S₁ := (5971 / 5000 : ℝ)) (S₂ := (19153 / 10000 : ℝ))
      (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h8 | h8
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (z₁ := 21 / 20) (z₂ := 28 / 20) (S₁ := (5971 / 5000 : ℝ))
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7
      h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h21
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h9 | h9
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (31 / 50 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (z₁ := 22 / 20) (z₂ := 28 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8
      h9 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h28 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h10 | h10
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (31 / 50 : ℝ))
      (a₂ := (16 / 25 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (7847 / 10000 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 27 / 20) (S₁ := (12143 / 10000 : ℝ))
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9
      h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h22
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h27 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h11 | h11
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (16 / 25 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 27 / 20) (S₁ := (2471 / 2000 : ℝ))
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h27 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h12 | h12
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 26 / 20) (S₁ := (2471 / 2000 : ℝ))
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h23
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h26 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h13 | h13
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (69 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (3619 / 5000 : ℝ)) (z₁ := 24 / 20) (z₂ := 26 / 20) (S₁ := (629 / 500 : ℝ))
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h24
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h26 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h14 | h14
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (69 / 100 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (7239 / 10000 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 25 / 20) (S₁ := (629 / 500 : ℝ))
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13
      h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h24
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h25 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h15 | h15
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (18 / 25 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (6939 / 10000 : ℝ)) (z₁ := 25 / 20) (z₂ := 25 / 20) (S₁ := (801 / 625 : ℝ))
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h25
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h25 (by norm_num)
  rcases le_total a (37 / 50 : ℝ) with h16 | h16
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (18 / 25 : ℝ))
      (a₂ := (37 / 50 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (347 / 500 : ℝ))
      (bl := (3363 / 5000 : ℝ)) (z₁ := 26 / 20) (z₂ := 24 / 20) (S₁ := (2613 / 2000 : ℝ))
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15
      h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h24 (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h17 | h17
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (37 / 50 : ℝ))
      (a₂ := (19 / 25 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (6727 / 10000 : ℝ))
      (bl := (6499 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 23 / 20) (S₁ := (2613 / 2000 : ℝ))
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h26
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h23 (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h18 | h18
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (19 / 25 : ℝ))
      (a₂ := (79 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (13 / 20 : ℝ))
      (bl := (6131 / 10000 : ℝ)) (z₁ := 27 / 20) (z₂ := 23 / 20) (S₁ := (13327 / 10000 : ℝ))
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h27
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h23 (by norm_num)
  rcases le_total a (41 / 50 : ℝ) with h19 | h19
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (79 / 100 : ℝ))
      (a₂ := (41 / 50 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (1533 / 2500 : ℝ))
      (bl := (5723 / 10000 : ℝ)) (z₁ := 28 / 20) (z₂ := 21 / 20) (S₁ := (13603 / 10000 : ℝ))
      (S₂ := (29259 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h28
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h21 (by norm_num)
  rcases le_total a (17 / 20 : ℝ) with h20 | h20
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (41 / 50 : ℝ))
      (a₂ := (17 / 20 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (1431 / 2500 : ℝ))
      (bl := (5267 / 10000 : ℝ)) (z₁ := 29 / 20) (z₂ := 20 / 20) (S₁ := (3473 / 2500 : ℝ))
      (S₂ := (15621 / 5000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h19
      h20 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h29
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h20 (by norm_num)
  rcases le_total a (22 / 25 : ℝ) with h21 | h21
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (17 / 20 : ℝ))
      (a₂ := (22 / 25 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (1317 / 2500 : ℝ))
      (bl := (4749 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 18 / 20) (S₁ := (3549 / 2500 : ℝ))
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h20
      h21 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h30
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h18 (by norm_num)
  rcases le_total a (9 / 10 : ℝ) with h22 | h22
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (22 / 25 : ℝ))
      (a₂ := (9 / 10 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (19 / 40 : ℝ))
      (bl := (2179 / 5000 : ℝ)) (z₁ := 31 / 20) (z₂ := 17 / 20) (S₁ := (2903 / 2000 : ℝ))
      (S₂ := (35733 / 10000 : ℝ)) (S₃ := (11249 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h21 h22 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h31
      (by rw [show (2 : ℝ) * (31 / 20) = 62 / 20 by norm_num]; exact shc_h62) shc_h17 (by norm_num)
  rcases le_total a (93 / 100 : ℝ) with h23 | h23
  · exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (9 / 10 : ℝ))
      (a₂ := (93 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (bb := (4359 / 10000 : ℝ))
      (bl := (147 / 400 : ℝ)) (z₁ := 32 / 20) (z₂ := 15 / 20) (S₁ := (928 / 625 : ℝ))
      (S₂ := (38271 / 10000 : ℝ)) (S₃ := (2193 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h22
      h23 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_h32
      (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h15 (by norm_num)
  rcases le_total a (99 / 100 : ℝ) with h24 | h24
  · exact cellA (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (93 / 100 : ℝ))
      (a₂ := (99 / 100 : ℝ)) (vl := (2209 / 10000 : ℝ)) (vb := (113 / 500 : ℝ))
      (bb := (919 / 2500 : ℝ)) (z₁ := 34 / 20) (z₂ := 13 / 20) (S₁ := (3891 / 2500 : ℝ))
      (S₂ := (44019 / 10000 : ℝ)) (S₃ := (134 / 125 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h23
      h24 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) shc_h34 (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68)
      shc_h13 (by norm_num) (by norm_num)
  exact cellB (κ₁ := (42 / 25 : ℝ)) (κ₂ := (213 / 125 : ℝ)) (a₁ := (99 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2209 / 10000 : ℝ)) (bb := (1411 / 10000 : ℝ)) (bl := (0 : ℝ)) (z₁ := 35 / 20)
    (z₂ := 5 / 20) (S₁ := (7973 / 5000 : ℝ)) (S₂ := (11817 / 2500 : ℝ)) (S₃ := (2021 / 2000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h24 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) shc_h35 (by rw [show (2 : ℝ) * (35 / 20) = 70 / 20 by norm_num]; exact shc_h70)
    shc_h5 (by norm_num)

/-- **The numerical inequality with the first part kept.** -/
theorem num_bound_kept {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1704 / 1000) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hv4 : v ≤ 1 / 4)
    (hvA : 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v) (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun3 κ a b v ≤ 2819 / 10000 := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have h : Adm3 κ a b v := ⟨hb, hab, hv0, hv4, hvA, hvan⟩
  rcases le_total κ (4 / 5 : ℝ) with g0 | g0
  · exact strip_0 hκ0 g0 ha ha1 h
  rcases le_total κ (13 / 10 : ℝ) with g1 | g1
  · exact strip_1 g0 g1 ha ha1 h
  rcases le_total κ (3 / 2 : ℝ) with g2 | g2
  · exact strip_2 g1 g2 ha ha1 h
  rcases le_total κ (8 / 5 : ℝ) with g3 | g3
  · exact strip_3 g2 g3 ha ha1 h
  rcases le_total κ (33 / 20 : ℝ) with g4 | g4
  · exact strip_4 g3 g4 ha ha1 h
  rcases le_total κ (42 / 25 : ℝ) with g5 | g5
  · exact strip_5 g4 g5 ha ha1 h
  exact strip_6 g5 (le_trans hκ (by norm_num)) ha ha1 h

end Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
