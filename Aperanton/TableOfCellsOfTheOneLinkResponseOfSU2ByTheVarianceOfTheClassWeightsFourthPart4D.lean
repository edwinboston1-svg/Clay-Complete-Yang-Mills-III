/-
  Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D
  The table of cells of the numerical inequality of the one-link response of SU(2) with the
  class weights compared by their variance, fourth part: `Tfun5 (3/5) κ a b v ≤ 2549/10000` on the
  strips of `κ` from `139/100` to `471/250`, and the inequality. For
  `0 ≤ κ ≤ 471/250`, `a ≥ 0`, `b ≥ 0`, `a² + b² = 1`, `0 < v ≤ 1/4`, `(κ² + 4) v² + 3 v ≥ 1`,
  `(4 + κ² / √(36 + κ²)) v ≥ 1` and `(2/3) κ² v² + 4 v ≤ 1`: `Tfun5 (3/5) κ a b v ≤ 2549/10000`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D

set_option linter.style.header false

/-!
# The table of cells of the one-link response of SU(2), class weights by their variance: fourth part

## What it binds
`Tfun5`, `cellA5`, `cellB5` and the bounds `shc_h…` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D`;
`Adm4` and the bounds `shc_h…` of roots 1550 and 1540; the strips of the earlier parts.

## The statement it supplies
`num_bound_var` closes the bound of `frame_bound_var` of
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D`
at `t = 3/5` and the constant `2549/10000` for tilts of norm at most `471/500 = 6 · (157/1000)`, and
`156 (2 · (2549/10000) · (157/1000))² < 1`:
`Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D`
passes it to the window up to `157/1000`.

## What it proves
* `strip_25` to `strip_29`: `Tfun5 (3/5) κ a b v ≤ 2549/10000` on the 5 strips of `κ` that end
  at `149/100`, `159/100`, `169/100`, `179/100`, `471/250`,
  each by cells of `a` (96 cells: 5 by `cellA5`, 91 by `cellB5`).
* `num_bound_var`: `Tfun5 (3/5) κ a b v ≤ 2549/10000` on the whole range, by the 30 strips of the
  four parts (481 cells in all: 35 by `cellA5`, 446 by `cellB5`).

## How the table was found
As the first part. The largest bound of a cell of the table is `0.25490`.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D

/-- The strip `139 / 100 ≤ κ ≤ 149 / 100`: 23 cells of `a`. -/
lemma strip_25 {κ a b v : ℝ} (hκ1 : (139 / 100 : ℝ) ≤ κ) (hκ2 : κ ≤ (149 / 100 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ)) (vb := (1163 / 5000 : ℝ))
      (bb := (1 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 10 / 20) (z₂ := 30 / 20)
      (S₂ := (11753 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (10 / 20) = 20 / 20 by norm_num]; exact shc_h20) shc_h30 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (33 / 100 : ℝ)) (a₂ := (2 / 5 : ℝ)) (vl := (2293 / 10000 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1833 / 2000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 12 / 20) (z₂ := 29 / 20)
      (S₂ := (629 / 500 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h29 (by norm_num)
  rcases le_total a (11 / 25 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (2 / 5 : ℝ)) (a₂ := (11 / 25 : ℝ)) (vl := (2293 / 10000 : ℝ)) (bb := (4583 / 5000 : ℝ))
      (bl := (8979 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 14 / 20) (z₂ := 28 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h28 (by norm_num)
  rcases le_total a (47 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (11 / 25 : ℝ)) (a₂ := (47 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (449 / 500 : ℝ)) (bl := (4413 / 5000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 15 / 20)
      (z₂ := 27 / 20) (S₂ := (3549 / 2500 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h27 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (47 / 100 : ℝ)) (a₂ := (1 / 2 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (8827 / 10000 : ℝ)) (bl := (433 / 500 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 15 / 20)
      (z₂ := 27 / 20) (S₂ := (3549 / 2500 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h27 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (1 / 2 : ℝ)) (a₂ := (13 / 25 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (8661 / 10000 : ℝ)) (bl := (8541 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 16 / 20)
      (z₂ := 26 / 20) (S₂ := (928 / 625 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h26 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (13 / 25 : ℝ)) (a₂ := (53 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (4271 / 5000 : ℝ)) (bl := (8479 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 16 / 20)
      (z₂ := 26 / 20) (S₂ := (928 / 625 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h26 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (53 / 100 : ℝ)) (a₂ := (11 / 20 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (106 / 125 : ℝ)) (bl := (8351 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 17 / 20)
      (z₂ := 26 / 20) (S₂ := (3891 / 2500 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h26 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (11 / 20 : ℝ)) (a₂ := (57 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (522 / 625 : ℝ)) (bl := (1027 / 1250 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 17 / 20)
      (z₂ := 25 / 20) (S₂ := (3891 / 2500 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h25 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (57 / 100 : ℝ)) (a₂ := (59 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (8217 / 10000 : ℝ)) (bl := (4037 / 5000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 18 / 20)
      (z₂ := 25 / 20) (S₂ := (8173 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h25 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (59 / 100 : ℝ)) (a₂ := (3 / 5 : ℝ)) (vl := (2293 / 10000 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (4 / 5 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 18 / 20) (z₂ := 25 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h25 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (3 / 5 : ℝ)) (a₂ := (31 / 50 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (8001 / 10000 : ℝ)) (bl := (3923 / 5000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 19 / 20)
      (z₂ := 24 / 20) (S₂ := (8601 / 5000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h24 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (31 / 50 : ℝ)) (a₂ := (63 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (7847 / 10000 : ℝ)) (bl := (1553 / 2000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 19 / 20)
      (z₂ := 24 / 20) (S₂ := (8601 / 5000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h24 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (63 / 100 : ℝ)) (a₂ := (13 / 20 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (3883 / 5000 : ℝ)) (bl := (7599 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 20 / 20)
      (z₂ := 24 / 20) (S₂ := (3627 / 2000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h24 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (13 / 20 : ℝ)) (a₂ := (67 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (7423 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 20 / 20) (z₂ := 23 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h23 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h15 | h15
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (67 / 100 : ℝ)) (a₂ := (69 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (464 / 625 : ℝ)) (bl := (3619 / 5000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 21 / 20)
      (z₂ := 23 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h23 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h16 | h16
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (69 / 100 : ℝ)) (a₂ := (18 / 25 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (7239 / 10000 : ℝ)) (bl := (6939 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 22 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h15 h16 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h22 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h17 | h17
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (18 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ)) (vl := (2293 / 10000 : ℝ)) (bb := (347 / 500 : ℝ))
      (bl := (3307 / 5000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 23 / 20) (z₂ := 21 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h16 h17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h21 (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h18 | h18
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (3 / 4 : ℝ)) (a₂ := (79 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (1323 / 2000 : ℝ)) (bl := (6131 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 20 / 20) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h17 h18 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h20 (by norm_num)
  rcases le_total a (83 / 100 : ℝ) with h19 | h19
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (79 / 100 : ℝ)) (a₂ := (83 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (1533 / 2500 : ℝ)) (bl := (5577 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 25 / 20)
      (z₂ := 19 / 20) (S₂ := (12101 / 5000 : ℝ)) (S₃ := (5787 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h18 h19 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h19 (by norm_num)
  rcases le_total a (9 / 10 : ℝ) with h20 | h20
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (83 / 100 : ℝ)) (a₂ := (9 / 10 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (2789 / 5000 : ℝ)) (bl := (2179 / 5000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 27 / 20)
      (z₂ := 17 / 20) (S₂ := (3429 / 1250 : ℝ)) (S₃ := (11249 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h19 h20 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h17 (by norm_num)
  rcases le_total a (97 / 100 : ℝ) with h21 | h21
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
      (a₁ := (9 / 10 : ℝ)) (a₂ := (97 / 100 : ℝ)) (vl := (2293 / 10000 : ℝ))
      (bb := (4359 / 10000 : ℝ)) (bl := (2431 / 10000 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 29 / 20)
      (z₂ := 13 / 20) (S₂ := (15621 / 5000 : ℝ)) (S₃ := (134 / 125 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h20 h21 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h13 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (139 / 100 : ℝ)) (κ₂ := (149 / 100 : ℝ))
    (a₁ := (97 / 100 : ℝ)) (a₂ := (1 : ℝ)) (vl := (2293 / 10000 : ℝ)) (bb := (152 / 625 : ℝ))
    (bl := (0 : ℝ)) (r := (449 / 1250 : ℝ)) (z₁ := 30 / 20) (z₂ := 8 / 20) (S₂ := (6679 / 2000 : ℝ))
    (S₃ := (10269 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h21
    ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h8 (by norm_num)

/-- The strip `149 / 100 ≤ κ ≤ 159 / 100`: 21 cells of `a`. -/
lemma strip_26 {κ a b v : ℝ} (hκ1 : (149 / 100 : ℝ) ≤ κ) (hκ2 : κ ≤ (159 / 100 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ)) (vl := (567 / 2500 : ℝ)) (vb := (144 / 625 : ℝ))
      (bb := (1 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 11 / 20) (z₂ := 32 / 20)
      (S₂ := (12143 / 10000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h32 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (33 / 100 : ℝ)) (a₂ := (2 / 5 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1833 / 2000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 13 / 20) (z₂ := 31 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h31 (by norm_num)
  rcases le_total a (11 / 25 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (2 / 5 : ℝ)) (a₂ := (11 / 25 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (4583 / 5000 : ℝ))
      (bl := (8979 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 14 / 20) (z₂ := 30 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h30 (by norm_num)
  rcases le_total a (47 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (11 / 25 : ℝ)) (a₂ := (47 / 100 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (449 / 500 : ℝ))
      (bl := (4413 / 5000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 29 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h29 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (47 / 100 : ℝ)) (a₂ := (1 / 2 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (8827 / 10000 : ℝ))
      (bl := (433 / 500 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 29 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h29 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (1 / 2 : ℝ)) (a₂ := (53 / 100 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (8661 / 10000 : ℝ))
      (bl := (8479 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 17 / 20) (z₂ := 28 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h28 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (53 / 100 : ℝ)) (a₂ := (11 / 20 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 27 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h27 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (11 / 20 : ℝ)) (a₂ := (57 / 100 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (1027 / 1250 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 19 / 20) (z₂ := 27 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (57 / 100 : ℝ)) (a₂ := (59 / 100 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (8217 / 10000 : ℝ)) (bl := (4037 / 5000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 19 / 20)
      (z₂ := 27 / 20) (S₂ := (8601 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h27 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (59 / 100 : ℝ)) (a₂ := (61 / 100 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (1981 / 2500 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 26 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h26 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (61 / 100 : ℝ)) (a₂ := (31 / 50 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (3923 / 5000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 20 / 20) (z₂ := 26 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h26 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (31 / 50 : ℝ)) (a₂ := (16 / 25 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (7847 / 10000 : ℝ)) (bl := (7683 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ))
      (z₁ := 21 / 20) (z₂ := 25 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h25 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (16 / 25 : ℝ)) (a₂ := (33 / 50 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (1921 / 2500 : ℝ))
      (bl := (939 / 1250 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 21 / 20) (z₂ := 25 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h25 (by norm_num)
  rcases le_total a (69 / 100 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (33 / 50 : ℝ)) (a₂ := (69 / 100 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (7513 / 10000 : ℝ)) (bl := (3619 / 5000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 24 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h24 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (69 / 100 : ℝ)) (a₂ := (18 / 25 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (7239 / 10000 : ℝ)) (bl := (6939 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ))
      (z₁ := 23 / 20) (z₂ := 24 / 20) (S₂ := (10733 / 5000 : ℝ)) (S₃ := (629 / 500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h24 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h15 | h15
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (18 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (347 / 500 : ℝ))
      (bl := (3307 / 5000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 24 / 20) (z₂ := 23 / 20)
      (S₂ := (22777 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h23 (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h16 | h16
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (3 / 4 : ℝ)) (a₂ := (79 / 100 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (1323 / 2000 : ℝ))
      (bl := (6131 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 22 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h15 h16 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h22 (by norm_num)
  rcases le_total a (21 / 25 : ℝ) with h17 | h17
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (79 / 100 : ℝ)) (a₂ := (21 / 25 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (1533 / 2500 : ℝ)) (bl := (217 / 400 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 27 / 20)
      (z₂ := 20 / 20) (S₂ := (3429 / 1250 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h16 h17 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h20 (by norm_num)
  rcases le_total a (91 / 100 : ℝ) with h18 | h18
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (21 / 25 : ℝ)) (a₂ := (91 / 100 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (2713 / 5000 : ℝ)) (bl := (2073 / 5000 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 29 / 20)
      (z₂ := 18 / 20) (S₂ := (15621 / 5000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h17 h18 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h18 (by norm_num)
  rcases le_total a (49 / 50 : ℝ) with h19 | h19
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
      (a₁ := (91 / 100 : ℝ)) (a₂ := (49 / 50 : ℝ)) (vl := (567 / 2500 : ℝ))
      (bb := (4147 / 10000 : ℝ)) (bl := (1989 / 10000 : ℝ)) (r := (4073 / 10000 : ℝ))
      (z₁ := 32 / 20) (z₂ := 14 / 20) (S₂ := (38271 / 10000 : ℝ)) (S₃ := (5419 / 5000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h18 h19 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h14 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (149 / 100 : ℝ)) (κ₂ := (159 / 100 : ℝ))
    (a₁ := (49 / 50 : ℝ)) (a₂ := (1 : ℝ)) (vl := (567 / 2500 : ℝ)) (bb := (199 / 1000 : ℝ))
    (bl := (0 : ℝ)) (r := (4073 / 10000 : ℝ)) (z₁ := 32 / 20) (z₂ := 7 / 20)
    (S₂ := (38271 / 10000 : ℝ)) (S₃ := (5103 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h19 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h7 (by norm_num)

/-- The strip `159 / 100 ≤ κ ≤ 169 / 100`: 19 cells of `a`. -/
lemma strip_27 {κ a b v : ℝ} (hκ1 : (159 / 100 : ℝ) ≤ κ) (hκ2 : κ ≤ (169 / 100 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (8 / 25 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (8 / 25 : ℝ)) (vl := (2243 / 10000 : ℝ)) (vb := (2281 / 10000 : ℝ))
      (bb := (1 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 11 / 20) (z₂ := 34 / 20)
      (S₂ := (12143 / 10000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (11 / 20) = 22 / 20 by norm_num]; exact shc_h22) shc_h34 (by norm_num)
      (by norm_num)
  rcases le_total a (39 / 100 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (8 / 25 : ℝ)) (a₂ := (39 / 100 : ℝ)) (vl := (2243 / 10000 : ℝ)) (bb := (379 / 400 : ℝ))
      (bl := (1151 / 1250 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 14 / 20) (z₂ := 33 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h33 (by norm_num)
  rcases le_total a (11 / 25 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (39 / 100 : ℝ)) (a₂ := (11 / 25 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (9209 / 10000 : ℝ)) (bl := (8979 / 10000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 15 / 20)
      (z₂ := 32 / 20) (S₂ := (3549 / 2500 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h32 (by norm_num)
  rcases le_total a (47 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (11 / 25 : ℝ)) (a₂ := (47 / 100 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (449 / 500 : ℝ)) (bl := (4413 / 5000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 16 / 20)
      (z₂ := 31 / 20) (S₂ := (928 / 625 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h31 (by norm_num)
  rcases le_total a (1 / 2 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (47 / 100 : ℝ)) (a₂ := (1 / 2 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (8827 / 10000 : ℝ)) (bl := (433 / 500 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 17 / 20)
      (z₂ := 30 / 20) (S₂ := (3891 / 2500 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h30 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (1 / 2 : ℝ)) (a₂ := (53 / 100 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (8661 / 10000 : ℝ)) (bl := (8479 / 10000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 18 / 20)
      (z₂ := 30 / 20) (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h30 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (53 / 100 : ℝ)) (a₂ := (14 / 25 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (106 / 125 : ℝ)) (bl := (2071 / 2500 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 19 / 20)
      (z₂ := 29 / 20) (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h29 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (14 / 25 : ℝ)) (a₂ := (29 / 50 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (1657 / 2000 : ℝ)) (bl := (4073 / 5000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 20 / 20)
      (z₂ := 29 / 20) (S₂ := (3627 / 2000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h29 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (29 / 50 : ℝ)) (a₂ := (3 / 5 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (8147 / 10000 : ℝ)) (bl := (4 / 5 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 21 / 20)
      (z₂ := 28 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (3 / 5 : ℝ)) (a₂ := (31 / 50 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (8001 / 10000 : ℝ)) (bl := (3923 / 5000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 21 / 20)
      (z₂ := 28 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h28 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (31 / 50 : ℝ)) (a₂ := (13 / 20 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (7847 / 10000 : ℝ)) (bl := (7599 / 10000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 27 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h27 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (13 / 20 : ℝ)) (a₂ := (17 / 25 : ℝ)) (vl := (2243 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (1833 / 2500 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 23 / 20) (z₂ := 26 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h26 (by norm_num)
  rcases le_total a (71 / 100 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (17 / 25 : ℝ)) (a₂ := (71 / 100 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (7333 / 10000 : ℝ)) (bl := (3521 / 5000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 25 / 20) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h25 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (71 / 100 : ℝ)) (a₂ := (3 / 4 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (7043 / 10000 : ℝ)) (bl := (3307 / 5000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 26 / 20)
      (z₂ := 24 / 20) (S₂ := (25751 / 10000 : ℝ)) (S₃ := (629 / 500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h24 (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (3 / 4 : ℝ)) (a₂ := (79 / 100 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (1323 / 2000 : ℝ)) (bl := (6131 / 10000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 27 / 20)
      (z₂ := 23 / 20) (S₂ := (3429 / 1250 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h23 (by norm_num)
  rcases le_total a (17 / 20 : ℝ) with h15 | h15
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (79 / 100 : ℝ)) (a₂ := (17 / 20 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (1533 / 2500 : ℝ)) (bl := (5267 / 10000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 29 / 20)
      (z₂ := 21 / 20) (S₂ := (15621 / 5000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h21 (by norm_num)
  rcases le_total a (23 / 25 : ℝ) with h16 | h16
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (17 / 20 : ℝ)) (a₂ := (23 / 25 : ℝ)) (vl := (2243 / 10000 : ℝ))
      (bb := (1317 / 2500 : ℝ)) (bl := (3919 / 10000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 32 / 20)
      (z₂ := 18 / 20) (S₂ := (38271 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h15 h16 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h18 (by norm_num)
  rcases le_total a (99 / 100 : ℝ) with h17 | h17
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
      (a₁ := (23 / 25 : ℝ)) (a₂ := (99 / 100 : ℝ)) (vl := (2243 / 10000 : ℝ)) (bb := (49 / 125 : ℝ))
      (bl := (141 / 1000 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 34 / 20) (z₂ := 14 / 20)
      (S₂ := (44019 / 10000 : ℝ)) (S₃ := (5419 / 5000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h16 h17 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h14 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (159 / 100 : ℝ)) (κ₂ := (169 / 100 : ℝ))
    (a₁ := (99 / 100 : ℝ)) (a₂ := (1 : ℝ)) (vl := (2243 / 10000 : ℝ)) (bb := (1411 / 10000 : ℝ))
    (bl := (0 : ℝ)) (r := (2291 / 5000 : ℝ)) (z₁ := 34 / 20) (z₂ := 5 / 20)
    (S₂ := (44019 / 10000 : ℝ)) (S₃ := (2021 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h17 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h5 (by norm_num)

/-- The strip `169 / 100 ≤ κ ≤ 179 / 100`: 17 cells of `a`. -/
lemma strip_28 {κ a b v : ℝ} (hκ1 : (169 / 100 : ℝ) ≤ κ) (hκ2 : κ ≤ (179 / 100 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ)) (vl := (277 / 1250 : ℝ)) (vb := (1129 / 5000 : ℝ))
      (bb := (1 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 12 / 20) (z₂ := 36 / 20)
      (S₂ := (629 / 500 : ℝ)) (S₃ := (8173 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (12 / 20) = 24 / 20 by norm_num]; exact shc_h24) shc_h36 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (33 / 100 : ℝ)) (a₂ := (2 / 5 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1833 / 2000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 15 / 20) (z₂ := 34 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h34 (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (2 / 5 : ℝ)) (a₂ := (9 / 20 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (4583 / 5000 : ℝ))
      (bl := (893 / 1000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 17 / 20) (z₂ := 33 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h33 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (9 / 20 : ℝ)) (a₂ := (49 / 100 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (8931 / 10000 : ℝ)) (bl := (8717 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 18 / 20)
      (z₂ := 32 / 20) (S₂ := (8173 / 5000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h32 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (49 / 100 : ℝ)) (a₂ := (13 / 25 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (4359 / 5000 : ℝ)) (bl := (8541 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 19 / 20)
      (z₂ := 32 / 20) (S₂ := (8601 / 5000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h32 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (13 / 25 : ℝ)) (a₂ := (11 / 20 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 20 / 20) (z₂ := 31 / 20)
      (S₂ := (3627 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h31 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (11 / 20 : ℝ)) (a₂ := (29 / 50 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 21 / 20) (z₂ := 30 / 20)
      (S₂ := (19153 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h30 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (29 / 50 : ℝ)) (a₂ := (61 / 100 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (8147 / 10000 : ℝ)) (bl := (1981 / 2500 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 30 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h30 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (61 / 100 : ℝ)) (a₂ := (16 / 25 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 23 / 20) (z₂ := 29 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h29 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (16 / 25 : ℝ)) (a₂ := (67 / 100 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (1921 / 2500 : ℝ)) (bl := (7423 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 28 / 20) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h28 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (67 / 100 : ℝ)) (a₂ := (7 / 10 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (7141 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 26 / 20) (z₂ := 27 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h27 (by norm_num)
  rcases le_total a (37 / 50 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (7 / 10 : ℝ)) (a₂ := (37 / 50 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (3571 / 5000 : ℝ))
      (bl := (3363 / 5000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 27 / 20) (z₂ := 26 / 20)
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h26 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (37 / 50 : ℝ)) (a₂ := (39 / 50 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (6727 / 10000 : ℝ)) (bl := (6257 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 28 / 20)
      (z₂ := 25 / 20) (S₂ := (29259 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h25 (by norm_num)
  rcases le_total a (83 / 100 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (39 / 50 : ℝ)) (a₂ := (83 / 100 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (3129 / 5000 : ℝ)) (bl := (5577 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 30 / 20)
      (z₂ := 23 / 20) (S₂ := (6679 / 2000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h23 (by norm_num)
  rcases le_total a (9 / 10 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (83 / 100 : ℝ)) (a₂ := (9 / 10 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (2789 / 5000 : ℝ))
      (bl := (2179 / 5000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 33 / 20) (z₂ := 20 / 20)
      (S₂ := (41027 / 10000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (33 / 20) = 66 / 20 by norm_num]; exact shc_h66) shc_h20 (by norm_num)
  rcases le_total a (97 / 100 : ℝ) with h15 | h15
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
      (a₁ := (9 / 10 : ℝ)) (a₂ := (97 / 100 : ℝ)) (vl := (277 / 1250 : ℝ))
      (bb := (4359 / 10000 : ℝ)) (bl := (2431 / 10000 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 35 / 20)
      (z₂ := 16 / 20) (S₂ := (11817 / 2500 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (35 / 20) = 70 / 20 by norm_num]; exact shc_h70) shc_h16 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (169 / 100 : ℝ)) (κ₂ := (179 / 100 : ℝ))
    (a₁ := (97 / 100 : ℝ)) (a₂ := (1 : ℝ)) (vl := (277 / 1250 : ℝ)) (bb := (152 / 625 : ℝ))
    (bl := (0 : ℝ)) (r := (2559 / 5000 : ℝ)) (z₁ := 36 / 20) (z₂ := 9 / 20)
    (S₂ := (50797 / 10000 : ℝ)) (S₃ := (5171 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h15 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (36 / 20) = 72 / 20 by norm_num]; exact shc_h72) shc_h9 (by norm_num)

/-- The strip `179 / 100 ≤ κ ≤ 471 / 250`: 16 cells of `a`. -/
lemma strip_29 {κ a b v : ℝ} (hκ1 : (179 / 100 : ℝ) ≤ κ) (hκ2 : κ ≤ (471 / 250 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ)) (vl := (219 / 1000 : ℝ)) (vb := (1117 / 5000 : ℝ))
      (bb := (1 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 13 / 20) (z₂ := 38 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (8601 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h38 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (33 / 100 : ℝ)) (a₂ := (2 / 5 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1833 / 2000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 16 / 20) (z₂ := 36 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (8173 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h36 (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (2 / 5 : ℝ)) (a₂ := (9 / 20 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (4583 / 5000 : ℝ))
      (bl := (893 / 1000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 17 / 20) (z₂ := 35 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h35 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (9 / 20 : ℝ)) (a₂ := (49 / 100 : ℝ)) (vl := (219 / 1000 : ℝ))
      (bb := (8931 / 10000 : ℝ)) (bl := (8717 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 19 / 20)
      (z₂ := 34 / 20) (S₂ := (8601 / 5000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h34 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (49 / 100 : ℝ)) (a₂ := (53 / 100 : ℝ)) (vl := (219 / 1000 : ℝ))
      (bb := (4359 / 5000 : ℝ)) (bl := (8479 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 20 / 20)
      (z₂ := 33 / 20) (S₂ := (3627 / 2000 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h33 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (53 / 100 : ℝ)) (a₂ := (14 / 25 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (106 / 125 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 22 / 20) (z₂ := 32 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h32 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (14 / 25 : ℝ)) (a₂ := (29 / 50 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (1657 / 2000 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 22 / 20) (z₂ := 32 / 20)
      (S₂ := (20261 / 10000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h32 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (29 / 50 : ℝ)) (a₂ := (61 / 100 : ℝ)) (vl := (219 / 1000 : ℝ))
      (bb := (8147 / 10000 : ℝ)) (bl := (1981 / 2500 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 23 / 20)
      (z₂ := 31 / 20) (S₂ := (10733 / 5000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h31 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (61 / 100 : ℝ)) (a₂ := (16 / 25 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 25 / 20) (z₂ := 30 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h30 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (16 / 25 : ℝ)) (a₂ := (67 / 100 : ℝ)) (vl := (219 / 1000 : ℝ))
      (bb := (1921 / 2500 : ℝ)) (bl := (7423 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 26 / 20)
      (z₂ := 29 / 20) (S₂ := (25751 / 10000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h29 (by norm_num)
  rcases le_total a (71 / 100 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (67 / 100 : ℝ)) (a₂ := (71 / 100 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (3521 / 5000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 27 / 20) (z₂ := 28 / 20)
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h28 (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (71 / 100 : ℝ)) (a₂ := (19 / 25 : ℝ)) (vl := (219 / 1000 : ℝ))
      (bb := (7043 / 10000 : ℝ)) (bl := (6499 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 29 / 20)
      (z₂ := 27 / 20) (S₂ := (15621 / 5000 : ℝ)) (S₃ := (13327 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h27 (by norm_num)
  rcases le_total a (41 / 50 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (19 / 25 : ℝ)) (a₂ := (41 / 50 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (13 / 20 : ℝ))
      (bl := (5723 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 31 / 20) (z₂ := 25 / 20)
      (S₂ := (35733 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (31 / 20) = 62 / 20 by norm_num]; exact shc_h62) shc_h25 (by norm_num)
  rcases le_total a (89 / 100 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (41 / 50 : ℝ)) (a₂ := (89 / 100 : ℝ)) (vl := (219 / 1000 : ℝ))
      (bb := (1431 / 2500 : ℝ)) (bl := (4559 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 34 / 20)
      (z₂ := 22 / 20) (S₂ := (44019 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h22 (by norm_num)
  rcases le_total a (24 / 25 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
      (a₁ := (89 / 100 : ℝ)) (a₂ := (24 / 25 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (57 / 125 : ℝ))
      (bl := (2799 / 10000 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 37 / 20) (z₂ := 18 / 20)
      (S₂ := (54629 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (37 / 20) = 74 / 20 by norm_num]; exact shc_h74) shc_h18 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (179 / 100 : ℝ)) (κ₂ := (471 / 250 : ℝ))
    (a₁ := (24 / 25 : ℝ)) (a₂ := (1 : ℝ)) (vl := (219 / 1000 : ℝ)) (bb := (7 / 25 : ℝ))
    (bl := (0 : ℝ)) (r := (1129 / 2000 : ℝ)) (z₁ := 38 / 20) (z₂ := 11 / 20)
    (S₂ := (7349 / 1250 : ℝ)) (S₃ := (10513 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h14 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (38 / 20) = 76 / 20 by norm_num]; exact shc_h76) shc_h11 (by norm_num)

/-- **The numerical inequality with the class weights compared by their variance.** -/
theorem num_bound_var {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 471 / 250) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hv4 : v ≤ 1 / 4)
    (hvA : 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v)
    (hvN : 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have h : Adm4 κ a b v := ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩
  rcases le_total κ (3 / 10 : ℝ) with g0 | g0
  · exact strip_0 hκ0 g0 ha ha1 h
  rcases le_total κ (7 / 20 : ℝ) with g1 | g1
  · exact strip_1 g0 g1 ha ha1 h
  rcases le_total κ (2 / 5 : ℝ) with g2 | g2
  · exact strip_2 g1 g2 ha ha1 h
  rcases le_total κ (9 / 20 : ℝ) with g3 | g3
  · exact strip_3 g2 g3 ha ha1 h
  rcases le_total κ (1 / 2 : ℝ) with g4 | g4
  · exact strip_4 g3 g4 ha ha1 h
  rcases le_total κ (53 / 100 : ℝ) with g5 | g5
  · exact strip_5 g4 g5 ha ha1 h
  rcases le_total κ (14 / 25 : ℝ) with g6 | g6
  · exact strip_6 g5 g6 ha ha1 h
  rcases le_total κ (59 / 100 : ℝ) with g7 | g7
  · exact strip_7 g6 g7 ha ha1 h
  rcases le_total κ (31 / 50 : ℝ) with g8 | g8
  · exact strip_8 g7 g8 ha ha1 h
  rcases le_total κ (13 / 20 : ℝ) with g9 | g9
  · exact strip_9 g8 g9 ha ha1 h
  rcases le_total κ (17 / 25 : ℝ) with g10 | g10
  · exact strip_10 g9 g10 ha ha1 h
  rcases le_total κ (71 / 100 : ℝ) with g11 | g11
  · exact strip_11 g10 g11 ha ha1 h
  rcases le_total κ (37 / 50 : ℝ) with g12 | g12
  · exact strip_12 g11 g12 ha ha1 h
  rcases le_total κ (79 / 100 : ℝ) with g13 | g13
  · exact strip_13 g12 g13 ha ha1 h
  rcases le_total κ (21 / 25 : ℝ) with g14 | g14
  · exact strip_14 g13 g14 ha ha1 h
  rcases le_total κ (89 / 100 : ℝ) with g15 | g15
  · exact strip_15 g14 g15 ha ha1 h
  rcases le_total κ (47 / 50 : ℝ) with g16 | g16
  · exact strip_16 g15 g16 ha ha1 h
  rcases le_total κ (99 / 100 : ℝ) with g17 | g17
  · exact strip_17 g16 g17 ha ha1 h
  rcases le_total κ (26 / 25 : ℝ) with g18 | g18
  · exact strip_18 g17 g18 ha ha1 h
  rcases le_total κ (109 / 100 : ℝ) with g19 | g19
  · exact strip_19 g18 g19 ha ha1 h
  rcases le_total κ (57 / 50 : ℝ) with g20 | g20
  · exact strip_20 g19 g20 ha ha1 h
  rcases le_total κ (119 / 100 : ℝ) with g21 | g21
  · exact strip_21 g20 g21 ha ha1 h
  rcases le_total κ (31 / 25 : ℝ) with g22 | g22
  · exact strip_22 g21 g22 ha ha1 h
  rcases le_total κ (129 / 100 : ℝ) with g23 | g23
  · exact strip_23 g22 g23 ha ha1 h
  rcases le_total κ (139 / 100 : ℝ) with g24 | g24
  · exact strip_24 g23 g24 ha ha1 h
  rcases le_total κ (149 / 100 : ℝ) with g25 | g25
  · exact strip_25 g24 g25 ha ha1 h
  rcases le_total κ (159 / 100 : ℝ) with g26 | g26
  · exact strip_26 g25 g26 ha ha1 h
  rcases le_total κ (169 / 100 : ℝ) with g27 | g27
  · exact strip_27 g26 g27 ha ha1 h
  rcases le_total κ (179 / 100 : ℝ) with g28 | g28
  · exact strip_28 g27 g28 ha ha1 h
  exact strip_29 g28 hκ ha ha1 h

end Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D
