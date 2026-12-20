/-
  Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D
  The table of cells of the numerical inequality of the one-link response of SU(2) with the arc
  excess bounded by exact Haar moments, second part, and the inequality. For `0 ≤ κ ≤ 9/5`,
  `a ≥ 0`, `b ≥ 0`, `a² + b² = 1`, `0 < v ≤ 1/4`, `(κ² + 4) v² + 3 v ≥ 1`,
  `(4 + κ² / √(36 + κ²)) v ≥ 1` and `(2/3) κ² v² + 4 v ≤ 1`: `Tfun4 κ a b v ≤ 667/2500`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D

set_option linter.style.header false

/-!
# The table of cells of the one-link response of SU(2), exact moments: second part

## What it binds
`Tfun4`, `Adm4`, `cellA4`, `cellB4` and the bounds `shc_h…` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D`
and of root 1540; the strips of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D`.

## The statement it supplies
`num_bound_exact` closes the bound of `frame_bound_exact` of
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D`
at the constant `667/2500` for tilts of norm at most `9/10 = 6 · (15/100)`, and
`156 (2 · (667/2500) · (15/100))² < 1`:
`Aperanton.ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D`
passes it to the window up to `15/100`.

## What it proves
* `strip_7` to `strip_10`: `Tfun4 κ a b v ≤ 667/2500` on the 4 strips of `κ` that end at
  `33/20`, `17/10`, `7/4`, `9/5`,
  each by cells of `a` (105 cells: 15 by `cellA4`, 90 by `cellB4`).
* `num_bound_exact`: `Tfun4 κ a b v ≤ 667/2500` on the whole range, by the 11 strips of the two
  parts (206 cells in all: 45 by `cellA4`, 161 by `cellB4`).

## How the table was found
As the first part. The largest bound of a cell of the table is `0.26679`.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D

/-- The strip `8 / 5 ≤ κ ≤ 33 / 20`: 21 cells of `a`. -/
lemma strip_7 {κ a b v : ℝ} (hκ1 : (8 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (33 / 20 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ))
      (vl := (2253 / 10000 : ℝ)) (vb := (2279 / 10000 : ℝ)) (bb := (1 : ℝ)) (r := (547 / 1250 : ℝ))
      (z₁ := 11 / 20) (z₂ := 33 / 20) (S₂ := (12143 / 10000 : ℝ)) (S₃ := (7599 / 5000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h33 (by norm_num)
      (by norm_num)
  rcases le_total a (39 / 100 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (33 / 100 : ℝ))
      (a₂ := (39 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1151 / 1250 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 13 / 20) (z₂ := 32 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h32 (by norm_num)
  rcases le_total a (43 / 100 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (39 / 100 : ℝ))
      (a₂ := (43 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (9209 / 10000 : ℝ))
      (bl := (2257 / 2500 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 15 / 20) (z₂ := 31 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h31 (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (43 / 100 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (9029 / 10000 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 16 / 20) (z₂ := 30 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h30 (by norm_num)
  rcases le_total a (12 / 25 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (12 / 25 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (111 / 125 : ℝ))
      (bl := (2193 / 2500 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 16 / 20) (z₂ := 30 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h30 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (12 / 25 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (8773 / 10000 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 17 / 20) (z₂ := 29 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h29 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (53 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 18 / 20) (z₂ := 29 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h29 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (53 / 100 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 19 / 20) (z₂ := 28 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6
      h7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h28 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 19 / 20) (z₂ := 28 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7
      h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h28 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 20 / 20) (z₂ := 28 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8
      h9 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h28 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 21 / 20) (z₂ := 27 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9
      h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h27 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 21 / 20) (z₂ := 27 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h10 h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h27 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 22 / 20) (z₂ := 26 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h26 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 23 / 20) (z₂ := 26 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h26 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h14 | h14
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (69 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (3619 / 5000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 23 / 20) (z₂ := 25 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13 h14
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h25 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h15 | h15
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (69 / 100 : ℝ))
      (a₂ := (18 / 25 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (7239 / 10000 : ℝ))
      (bl := (6939 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 24 / 20) (z₂ := 24 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14
      h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h24 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h16 | h16
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (18 / 25 : ℝ))
      (a₂ := (3 / 4 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (347 / 500 : ℝ))
      (bl := (3307 / 5000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 25 / 20) (z₂ := 23 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15
      h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h23 (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h17 | h17
  · exact cellB4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (3 / 4 : ℝ))
      (a₂ := (79 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (bb := (1323 / 2000 : ℝ))
      (bl := (6131 / 10000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 27 / 20) (z₂ := 22 / 20)
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h22 (by norm_num)
  rcases le_total a (21 / 25 : ℝ) with h18 | h18
  · exact cellA4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (79 / 100 : ℝ))
      (a₂ := (21 / 25 : ℝ)) (vl := (2253 / 10000 : ℝ)) (vb := (2279 / 10000 : ℝ))
      (bb := (1533 / 2500 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 28 / 20) (z₂ := 21 / 20)
      (S₂ := (29259 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h21 (by norm_num)
      (by norm_num)
  rcases le_total a (93 / 100 : ℝ) with h19 | h19
  · exact cellA4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (21 / 25 : ℝ))
      (a₂ := (93 / 100 : ℝ)) (vl := (2253 / 10000 : ℝ)) (vb := (2279 / 10000 : ℝ))
      (bb := (2713 / 5000 : ℝ)) (r := (547 / 1250 : ℝ)) (z₁ := 31 / 20) (z₂ := 18 / 20)
      (S₂ := (35733 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (31 / 20) = 62 / 20 by norm_num]; exact shc_h62) shc_h18 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (8 / 5 : ℝ)) (κ₂ := (33 / 20 : ℝ)) (a₁ := (93 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2253 / 10000 : ℝ)) (vb := (2279 / 10000 : ℝ)) (bb := (919 / 2500 : ℝ))
    (r := (547 / 1250 : ℝ)) (z₁ := 33 / 20) (z₂ := 13 / 20) (S₂ := (41027 / 10000 : ℝ))
    (S₃ := (134 / 125 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h19 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (33 / 20) = 66 / 20 by norm_num]; exact shc_h66) shc_h13 (by norm_num)
    (by norm_num)

/-- The strip `33 / 20 ≤ κ ≤ 17 / 10`: 26 cells of `a`. -/
lemma strip_8 {κ a b v : ℝ} (hκ1 : (33 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (17 / 10 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (8 / 25 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (8 / 25 : ℝ))
      (vl := (28 / 125 : ℝ)) (vb := (2267 / 10000 : ℝ)) (bb := (1 : ℝ)) (r := (927 / 2000 : ℝ))
      (z₁ := 11 / 20) (z₂ := 34 / 20) (S₂ := (12143 / 10000 : ℝ)) (S₃ := (3891 / 2500 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h34 (by norm_num)
      (by norm_num)
  rcases le_total a (19 / 50 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (8 / 25 : ℝ))
      (a₂ := (19 / 50 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (379 / 400 : ℝ))
      (bl := (9249 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 13 / 20) (z₂ := 33 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h33 (by norm_num)
  rcases le_total a (21 / 50 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (19 / 50 : ℝ))
      (a₂ := (21 / 50 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (37 / 40 : ℝ)) (bl := (363 / 400 : ℝ))
      (r := (927 / 2000 : ℝ)) (z₁ := 15 / 20) (z₂ := 32 / 20) (S₂ := (3549 / 2500 : ℝ))
      (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h32 (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (21 / 50 : ℝ))
      (a₂ := (9 / 20 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (2269 / 2500 : ℝ)) (bl := (893 / 1000 : ℝ))
      (r := (927 / 2000 : ℝ)) (z₁ := 16 / 20) (z₂ := 31 / 20) (S₂ := (928 / 625 : ℝ))
      (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h31 (by norm_num)
  rcases le_total a (47 / 100 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (9 / 20 : ℝ))
      (a₂ := (47 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (8931 / 10000 : ℝ))
      (bl := (4413 / 5000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 16 / 20) (z₂ := 31 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h31 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (47 / 100 : ℝ))
      (a₂ := (49 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (8827 / 10000 : ℝ))
      (bl := (8717 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 17 / 20) (z₂ := 31 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h31 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (49 / 100 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (4359 / 5000 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 18 / 20) (z₂ := 30 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h30 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (13 / 25 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (8541 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 18 / 20) (z₂ := 30 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h30 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (13 / 25 : ℝ))
      (a₂ := (53 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 19 / 20) (z₂ := 30 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h30 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (53 / 100 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 19 / 20) (z₂ := 29 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h29 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (522 / 625 : ℝ)) (bl := (2071 / 2500 : ℝ))
      (r := (927 / 2000 : ℝ)) (z₁ := 20 / 20) (z₂ := 29 / 20) (S₂ := (3627 / 2000 : ℝ))
      (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h29 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 20 / 20) (z₂ := 29 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h29 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 20 / 20) (z₂ := 28 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h28 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (8147 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 21 / 20) (z₂ := 28 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h12 h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h14 | h14
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 21 / 20) (z₂ := 28 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h13 h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h15 | h15
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 22 / 20) (z₂ := 27 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h14 h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h27 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h16 | h16
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (16 / 25 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 22 / 20) (z₂ := 27 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h15 h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h27 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h17 | h17
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (16 / 25 : ℝ))
      (a₂ := (33 / 50 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (939 / 1250 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 23 / 20) (z₂ := 27 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h27 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h18 | h18
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (33 / 50 : ℝ))
      (a₂ := (17 / 25 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (7513 / 10000 : ℝ))
      (bl := (1833 / 2500 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 24 / 20) (z₂ := 26 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h26 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h19 | h19
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (17 / 25 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (7333 / 10000 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 24 / 20) (z₂ := 25 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h25 (by norm_num)
  rcases le_total a (73 / 100 : ℝ) with h20 | h20
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (73 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (3417 / 5000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 25 / 20) (z₂ := 25 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h19 h20
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h25 (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h21 | h21
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (73 / 100 : ℝ))
      (a₂ := (19 / 25 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (1367 / 2000 : ℝ))
      (bl := (6499 / 10000 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 26 / 20) (z₂ := 24 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h20
      h21 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h24 (by norm_num)
  rcases le_total a (4 / 5 : ℝ) with h22 | h22
  · exact cellB4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (19 / 25 : ℝ))
      (a₂ := (4 / 5 : ℝ)) (vl := (28 / 125 : ℝ)) (bb := (13 / 20 : ℝ)) (bl := (5999 / 10000 : ℝ))
      (r := (927 / 2000 : ℝ)) (z₁ := 28 / 20) (z₂ := 23 / 20) (S₂ := (29259 / 10000 : ℝ))
      (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h21 h22 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h23 (by norm_num)
  rcases le_total a (17 / 20 : ℝ) with h23 | h23
  · exact cellA4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (4 / 5 : ℝ))
      (a₂ := (17 / 20 : ℝ)) (vl := (28 / 125 : ℝ)) (vb := (2267 / 10000 : ℝ)) (bb := (3 / 5 : ℝ))
      (r := (927 / 2000 : ℝ)) (z₁ := 29 / 20) (z₂ := 21 / 20) (S₂ := (15621 / 5000 : ℝ))
      (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h22 h23 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h21 (by norm_num)
      (by norm_num)
  rcases le_total a (97 / 100 : ℝ) with h24 | h24
  · exact cellA4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (17 / 20 : ℝ))
      (a₂ := (97 / 100 : ℝ)) (vl := (28 / 125 : ℝ)) (vb := (2267 / 10000 : ℝ))
      (bb := (1317 / 2500 : ℝ)) (r := (927 / 2000 : ℝ)) (z₁ := 33 / 20) (z₂ := 18 / 20)
      (S₂ := (41027 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h23
      h24 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (33 / 20) = 66 / 20 by norm_num]; exact shc_h66) shc_h18 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (33 / 20 : ℝ)) (κ₂ := (17 / 10 : ℝ)) (a₁ := (97 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (28 / 125 : ℝ)) (vb := (2267 / 10000 : ℝ)) (bb := (152 / 625 : ℝ))
    (r := (927 / 2000 : ℝ)) (z₁ := 34 / 20) (z₂ := 9 / 20) (S₂ := (44019 / 10000 : ℝ))
    (S₃ := (5171 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h24 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h9 (by norm_num)
    (by norm_num)

/-- The strip `17 / 10 ≤ κ ≤ 7 / 4`: 27 cells of `a`. -/
lemma strip_9 {κ a b v : ℝ} (hκ1 : (17 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (7 / 4 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (8 / 25 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (8 / 25 : ℝ))
      (vl := (2227 / 10000 : ℝ)) (vb := (141 / 625 : ℝ)) (bb := (1 : ℝ)) (r := (49 / 100 : ℝ))
      (z₁ := 12 / 20) (z₂ := 35 / 20) (S₂ := (629 / 500 : ℝ)) (S₃ := (7973 / 5000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h35 (by norm_num)
      (by norm_num)
  rcases le_total a (19 / 50 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (8 / 25 : ℝ))
      (a₂ := (19 / 50 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (379 / 400 : ℝ))
      (bl := (9249 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 14 / 20) (z₂ := 34 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0
      h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h34 (by norm_num)
  rcases le_total a (21 / 50 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (19 / 50 : ℝ))
      (a₂ := (21 / 50 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (37 / 40 : ℝ)) (bl := (363 / 400 : ℝ))
      (r := (49 / 100 : ℝ)) (z₁ := 15 / 20) (z₂ := 33 / 20) (S₂ := (3549 / 2500 : ℝ))
      (S₃ := (7599 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h33 (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (21 / 50 : ℝ))
      (a₂ := (9 / 20 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (2269 / 2500 : ℝ))
      (bl := (893 / 1000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 16 / 20) (z₂ := 32 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h32 (by norm_num)
  rcases le_total a (47 / 100 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (9 / 20 : ℝ))
      (a₂ := (47 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (8931 / 10000 : ℝ))
      (bl := (4413 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 17 / 20) (z₂ := 32 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h32 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (47 / 100 : ℝ))
      (a₂ := (49 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (8827 / 10000 : ℝ))
      (bl := (8717 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 18 / 20) (z₂ := 31 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h31 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (49 / 100 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (4359 / 5000 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 18 / 20) (z₂ := 31 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h31 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (13 / 25 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (8541 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 19 / 20) (z₂ := 31 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h31 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (13 / 25 : ℝ))
      (a₂ := (27 / 50 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (526 / 625 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 19 / 20) (z₂ := 30 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h30 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (27 / 50 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (8417 / 10000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 20 / 20) (z₂ := 30 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h30 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 20 / 20) (z₂ := 30 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h30 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 20 / 20) (z₂ := 29 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h29 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 21 / 20) (z₂ := 29 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h29 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (8147 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 21 / 20) (z₂ := 29 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h29 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h14 | h14
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (323 / 400 : ℝ)) (bl := (4 / 5 : ℝ))
      (r := (49 / 100 : ℝ)) (z₁ := 21 / 20) (z₂ := 29 / 20) (S₂ := (19153 / 10000 : ℝ))
      (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h29 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h15 | h15
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 22 / 20) (z₂ := 29 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14
      h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h29 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h16 | h16
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (31 / 50 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 22 / 20) (z₂ := 28 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h15 h16 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h28 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h17 | h17
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (31 / 50 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (7847 / 10000 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 23 / 20) (z₂ := 28 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h28 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h18 | h18
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (13 / 20 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7599 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 23 / 20) (z₂ := 28 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h28 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h19 | h19
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (13 / 20 : ℝ))
      (a₂ := (67 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 24 / 20) (z₂ := 27 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h18 h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h27 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h20 | h20
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (67 / 100 : ℝ))
      (a₂ := (69 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (3619 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 25 / 20) (z₂ := 26 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h19
      h20 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h26 (by norm_num)
  rcases le_total a (71 / 100 : ℝ) with h21 | h21
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (69 / 100 : ℝ))
      (a₂ := (71 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (7239 / 10000 : ℝ))
      (bl := (3521 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 25 / 20) (z₂ := 26 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h20
      h21 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h26 (by norm_num)
  rcases le_total a (37 / 50 : ℝ) with h22 | h22
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (71 / 100 : ℝ))
      (a₂ := (37 / 50 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (7043 / 10000 : ℝ))
      (bl := (3363 / 5000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 26 / 20) (z₂ := 25 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h21
      h22 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h25 (by norm_num)
  rcases le_total a (77 / 100 : ℝ) with h23 | h23
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (37 / 50 : ℝ))
      (a₂ := (77 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (6727 / 10000 : ℝ))
      (bl := (319 / 500 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 27 / 20) (z₂ := 24 / 20)
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h22 h23
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h24 (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h24 | h24
  · exact cellB4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (77 / 100 : ℝ))
      (a₂ := (81 / 100 : ℝ)) (vl := (2227 / 10000 : ℝ)) (bb := (6381 / 10000 : ℝ))
      (bl := (733 / 1250 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 29 / 20) (z₂ := 23 / 20)
      (S₂ := (15621 / 5000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h23
      h24 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h23 (by norm_num)
  rcases le_total a (22 / 25 : ℝ) with h25 | h25
  · exact cellA4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (81 / 100 : ℝ))
      (a₂ := (22 / 25 : ℝ)) (vl := (2227 / 10000 : ℝ)) (vb := (141 / 625 : ℝ))
      (bb := (1173 / 2000 : ℝ)) (r := (49 / 100 : ℝ)) (z₁ := 31 / 20) (z₂ := 21 / 20)
      (S₂ := (35733 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h24
      h25 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (31 / 20) = 62 / 20 by norm_num]; exact shc_h62) shc_h21 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (17 / 10 : ℝ)) (κ₂ := (7 / 4 : ℝ)) (a₁ := (22 / 25 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2227 / 10000 : ℝ)) (vb := (141 / 625 : ℝ)) (bb := (19 / 40 : ℝ)) (r := (49 / 100 : ℝ))
    (z₁ := 35 / 20) (z₂ := 17 / 20) (S₂ := (11817 / 2500 : ℝ)) (S₃ := (11249 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) h25 ha1 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (35 / 20) = 70 / 20 by norm_num]; exact shc_h70) shc_h17 (by norm_num)
    (by norm_num)

/-- The strip `7 / 4 ≤ κ ≤ 9 / 5`: 31 cells of `a`. -/
lemma strip_10 {κ a b v : ℝ} (hκ1 : (7 / 4 : ℝ) ≤ κ) (hκ2 : κ ≤ (9 / 5 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun4 κ a b v ≤ 667 / 2500 := by
  rcases le_total a (31 / 100 : ℝ) with h0 | h0
  · exact cellA4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (31 / 100 : ℝ))
      (vl := (2213 / 10000 : ℝ)) (vb := (561 / 2500 : ℝ)) (bb := (1 : ℝ)) (r := (5173 / 10000 : ℝ))
      (z₁ := 12 / 20) (z₂ := 36 / 20) (S₂ := (629 / 500 : ℝ)) (S₃ := (8173 / 5000 : ℝ))
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h36 (by norm_num)
      (by norm_num)
  rcases le_total a (37 / 100 : ℝ) with h1 | h1
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (31 / 100 : ℝ))
      (a₂ := (37 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (2377 / 2500 : ℝ))
      (bl := (929 / 1000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 14 / 20) (z₂ := 35 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h0
      h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h35 (by norm_num)
  rcases le_total a (41 / 100 : ℝ) with h2 | h2
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (37 / 100 : ℝ))
      (a₂ := (41 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (9291 / 10000 : ℝ))
      (bl := (114 / 125 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 34 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h34 (by norm_num)
  rcases le_total a (11 / 25 : ℝ) with h3 | h3
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (41 / 100 : ℝ))
      (a₂ := (11 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (9121 / 10000 : ℝ))
      (bl := (8979 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 33 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h33 (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h4 | h4
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (11 / 25 : ℝ))
      (a₂ := (23 / 50 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (449 / 500 : ℝ))
      (bl := (8879 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 33 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h33 (by norm_num)
  rcases le_total a (12 / 25 : ℝ) with h5 | h5
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (23 / 50 : ℝ))
      (a₂ := (12 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (111 / 125 : ℝ))
      (bl := (2193 / 2500 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 32 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h32 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h6 | h6
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (12 / 25 : ℝ)) (a₂ := (1 / 2 : ℝ))
      (vl := (2213 / 10000 : ℝ)) (bb := (8773 / 10000 : ℝ)) (bl := (433 / 500 : ℝ))
      (r := (5173 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 32 / 20) (S₂ := (8173 / 5000 : ℝ))
      (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h32 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h7 | h7
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (1 / 2 : ℝ))
      (a₂ := (51 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (8661 / 10000 : ℝ))
      (bl := (8601 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 32 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h32 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h8 | h8
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (51 / 100 : ℝ))
      (a₂ := (13 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (4301 / 5000 : ℝ))
      (bl := (8541 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 31 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h31 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h9 | h9
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (13 / 25 : ℝ))
      (a₂ := (53 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 31 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h31 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h10 | h10
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (53 / 100 : ℝ))
      (a₂ := (27 / 50 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (526 / 625 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 31 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10
      h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h31 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h11 | h11
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (27 / 50 : ℝ))
      (a₂ := (11 / 20 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (8417 / 10000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 31 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h10
      h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h31 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h12 | h12
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (11 / 20 : ℝ))
      (a₂ := (14 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 31 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h11
      h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h31 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h13 | h13
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (14 / 25 : ℝ))
      (a₂ := (57 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 30 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h12
      h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h30 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h14 | h14
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (57 / 100 : ℝ))
      (a₂ := (29 / 50 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (8217 / 10000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 30 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h13
      h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h30 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h15 | h15
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (29 / 50 : ℝ))
      (a₂ := (59 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (8147 / 10000 : ℝ))
      (bl := (4037 / 5000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 30 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h14
      h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h30 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h16 | h16
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (59 / 100 : ℝ))
      (a₂ := (3 / 5 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (323 / 400 : ℝ)) (bl := (4 / 5 : ℝ))
      (r := (5173 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 30 / 20) (S₂ := (20261 / 10000 : ℝ))
      (S₃ := (3549 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h15 h16 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h30 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h17 | h17
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (3 / 5 : ℝ))
      (a₂ := (61 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (8001 / 10000 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 22 / 20) (z₂ := 29 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h16
      h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h29 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h18 | h18
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (61 / 100 : ℝ))
      (a₂ := (31 / 50 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 29 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h17
      h18 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h29 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h19 | h19
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (31 / 50 : ℝ))
      (a₂ := (63 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (7847 / 10000 : ℝ))
      (bl := (1553 / 2000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 23 / 20) (z₂ := 29 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h18
      h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h29 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h20 | h20
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (63 / 100 : ℝ))
      (a₂ := (16 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (3883 / 5000 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 28 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h19 h20 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h28 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h21 | h21
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (16 / 25 : ℝ))
      (a₂ := (33 / 50 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (939 / 1250 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 28 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h20 h21 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h28 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h22 | h22
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (33 / 50 : ℝ))
      (a₂ := (17 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (7513 / 10000 : ℝ))
      (bl := (1833 / 2500 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 25 / 20) (z₂ := 28 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h21
      h22 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h28 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h23 | h23
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (17 / 25 : ℝ))
      (a₂ := (7 / 10 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (7333 / 10000 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 27 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h22 h23 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h27 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h24 | h24
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (7 / 10 : ℝ))
      (a₂ := (18 / 25 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (6939 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 26 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h23
      h24 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h26 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h25 | h25
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (18 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ))
      (vl := (2213 / 10000 : ℝ)) (bb := (347 / 500 : ℝ)) (bl := (3307 / 5000 : ℝ))
      (r := (5173 / 10000 : ℝ)) (z₁ := 27 / 20) (z₂ := 25 / 20) (S₂ := (3429 / 1250 : ℝ))
      (S₃ := (801 / 625 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h24 h25 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h25 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h26 | h26
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (3 / 4 : ℝ)) (a₂ := (39 / 50 : ℝ))
      (vl := (2213 / 10000 : ℝ)) (bb := (1323 / 2000 : ℝ)) (bl := (6257 / 10000 : ℝ))
      (r := (5173 / 10000 : ℝ)) (z₁ := 29 / 20) (z₂ := 24 / 20) (S₂ := (15621 / 5000 : ℝ))
      (S₃ := (629 / 500 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h25 h26 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h24 (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h27 | h27
  · exact cellB4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (39 / 50 : ℝ))
      (a₂ := (81 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (bb := (3129 / 5000 : ℝ))
      (bl := (733 / 1250 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 23 / 20)
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h26
      h27 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h23 (by norm_num)
  rcases le_total a (43 / 50 : ℝ) with h28 | h28
  · exact cellA4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (81 / 100 : ℝ))
      (a₂ := (43 / 50 : ℝ)) (vl := (2213 / 10000 : ℝ)) (vb := (561 / 2500 : ℝ))
      (bb := (1173 / 2000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 31 / 20) (z₂ := 22 / 20)
      (S₂ := (35733 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num)
      h27 h28 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (31 / 20) = 62 / 20 by norm_num]; exact shc_h62) shc_h22 (by norm_num)
      (by norm_num)
  rcases le_total a (97 / 100 : ℝ) with h29 | h29
  · exact cellA4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (43 / 50 : ℝ))
      (a₂ := (97 / 100 : ℝ)) (vl := (2213 / 10000 : ℝ)) (vb := (561 / 2500 : ℝ))
      (bb := (5103 / 10000 : ℝ)) (r := (5173 / 10000 : ℝ)) (z₁ := 35 / 20) (z₂ := 19 / 20)
      (S₂ := (11817 / 2500 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h28
      h29 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (35 / 20) = 70 / 20 by norm_num]; exact shc_h70) shc_h19 (by norm_num)
      (by norm_num)
  exact cellA4 (κ₁ := (7 / 4 : ℝ)) (κ₂ := (9 / 5 : ℝ)) (a₁ := (97 / 100 : ℝ)) (a₂ := (1 : ℝ))
    (vl := (2213 / 10000 : ℝ)) (vb := (561 / 2500 : ℝ)) (bb := (152 / 625 : ℝ))
    (r := (5173 / 10000 : ℝ)) (z₁ := 36 / 20) (z₂ := 9 / 20) (S₂ := (50797 / 10000 : ℝ))
    (S₃ := (5171 / 5000 : ℝ)) (by norm_num) hκ1 hκ2 (by norm_num) h29 ha1 h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (36 / 20) = 72 / 20 by norm_num]; exact shc_h72) shc_h9 (by norm_num)
    (by norm_num)

/-- **The numerical inequality with the arc excess by exact Haar moments.** -/
theorem num_bound_exact {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 9 / 5) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hv4 : v ≤ 1 / 4)
    (hvA : 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v)
    (hvN : 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun4 κ a b v ≤ 667 / 2500 := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have h : Adm4 κ a b v := ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩
  rcases le_total κ (4 / 5 : ℝ) with g0 | g0
  · exact strip_0 hκ0 g0 ha ha1 h
  rcases le_total κ (11 / 10 : ℝ) with g1 | g1
  · exact strip_1 g0 g1 ha ha1 h
  rcases le_total κ (6 / 5 : ℝ) with g2 | g2
  · exact strip_2 g1 g2 ha ha1 h
  rcases le_total κ (13 / 10 : ℝ) with g3 | g3
  · exact strip_3 g2 g3 ha ha1 h
  rcases le_total κ (7 / 5 : ℝ) with g4 | g4
  · exact strip_4 g3 g4 ha ha1 h
  rcases le_total κ (3 / 2 : ℝ) with g5 | g5
  · exact strip_5 g4 g5 ha ha1 h
  rcases le_total κ (8 / 5 : ℝ) with g6 | g6
  · exact strip_6 g5 g6 ha ha1 h
  rcases le_total κ (33 / 20 : ℝ) with g7 | g7
  · exact strip_7 g6 g7 ha ha1 h
  rcases le_total κ (17 / 10 : ℝ) with g8 | g8
  · exact strip_8 g7 g8 ha ha1 h
  rcases le_total κ (7 / 4 : ℝ) with g9 | g9
  · exact strip_9 g8 g9 ha ha1 h
  exact strip_10 g9 hκ ha ha1 h

end Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D
