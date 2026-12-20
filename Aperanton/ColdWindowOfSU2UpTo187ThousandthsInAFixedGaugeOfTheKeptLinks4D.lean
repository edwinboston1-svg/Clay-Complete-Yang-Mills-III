/-
  Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  The cold window of SU(2) up to the coupling `187/1000`, with no hypothesis:
  `SU2ColdWindowUpTo (187 / 1000)`, from the one-link Kantorovich statement
  `TiltKR (2549 / 10000) (561 / 500)` and the row of the fixed gauge. With it the statement `FS5`
  of root 1305, `FluxSurfaceGasWindowStatement`, the window up to `73/400`, and a cold box at a
  coupling above the one-loop slope `11 · 4 / (24 π²)` of SU(2).
-/
import Aperanton.FluxSurfaceGasStarTableAndColdWindowStatement4D
import Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D

set_option linter.style.header false

/-!
# The cold window of SU(2) up to 187/1000, in a fixed gauge of the kept links

## What it binds
`su2ColdWindowUpTo_of_tiltKR_fixed` of
`Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D`;
`FrameCov`, `tiltKR_of_frameCov` of root 1539; `frameCov_of_num5` of
`Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D`;
`num_bound_var` of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D`;
`Tfun5`, `cellA5`, `cellB5` of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D`;
`Adm4`, `exp_grid20` and the bounds `shc_h…` of roots 1550, 1540 and 1533; root 1305's
`SU2ColdWindowUpTo`, `SU2ColdWindowUpTo.anti`, `recordThreshold`, `FluxSurfaceGasWindowStatement`,
`exists_cold_box_of_window`, `anchor_of_window`; `faithfulOneLoopSlope`, `FaithfulGaugeCarrier`,
`killingRatio`, `killingRatio_su2_eq_kappaFund`, `dyadicLastColdSchedule` of the library.

## The statement it supplies
`su2ColdWindowUpTo_187_thousandths` is the hypothesis `h : SU2ColdWindowUpTo b` of root 1305's
`exists_cold_box_of_window` and `anchor_of_window` at `b = 187/1000`.
`fluxSurfaceGasWindowStatement_holds` is the statement `FS5` of root 1305, the hypothesis
`h : FluxSurfaceGasWindowStatement` of `anchor_of_fluxSurfaceGasWindowStatement`.
`su2_cold_box_above_oneLoopSlope` gives, for a carrier of SU(2) whose constant is the Killing
ratio `4`, the hypotheses `hβ`, `hcold` and `hc1` of root 1283's
`coldSequence_of_one_cold_box_and_sandwich` at `β = 187/1000` and `β_uv` the one-loop slope of the
carrier; root 1305's `su2_recordThreshold_lt_of_firstSizeCondition` places every such `β_uv`
above `73/400`.
Root 1553 holds the window up to `15/100`, root 1542 up to `142/1000`.

## What it proves
* `shc_h37`, `shc_h39`, `shc_h41`, `shc_h43`, `shc_h45`, `shc_h80`, `shc_h84`, `shc_h90`: `shc` at
  the further points `37/20`, `39/20`, `41/20`, `43/20`, `45/20`, `80/20`, `84/20`, `90/20` of the
  grid.
* `strip_30`, `strip_31`, `strip_32`: `Tfun5 (3/5) κ a b v ≤ 2549/10000` on the three strips of
  `κ` from `471/250` to `561/250`, each by cells of `a` (63 cells: 3 by `cellA5`,
  60 by `cellB5`), each cell by rational arithmetic.
* `num_bound_wide`: `Tfun5 (3/5) κ a b v ≤ 2549/10000` for `0 ≤ κ ≤ 561/250`.
* `frameCov_holds_wide`: `FrameCov (2549/10000) (2 · (561/500))`.
* `tiltKR_holds_wide`: `TiltKR (2549/10000) (561/500)`.
* `su2ColdWindowUpTo_187_thousandths`: `SU2ColdWindowUpTo (187/1000)`, by
  `su2ColdWindowUpTo_of_tiltKR_fixed` at `β_max = 187/1000`, `k = 2549/10000`, where
  `110 (2 k β_max)² = 0.999714`.
* `fluxSurfaceGasWindowStatement_holds`: `FluxSurfaceGasWindowStatement`.
* `faithfulOneLoopSlope_le_window`: for a carrier of SU(2) with `c_R` the Killing ratio of the
  group, `11 c_R / (24 π²) ≤ 187/1000`.
* `su2_cold_box_above_oneLoopSlope`, `su2_anchor_at_oneLoopSlope`: a box that is cold at the
  coupling `187/1000`, at least the one-loop slope of the carrier; a side whose last cold coupling
  is at least that slope.

## How the strips were found
By the search of the table of the window up to `157/1000`, in exact rational arithmetic; the
search and the programs are kept in `hand_20261210b/krwindow_1219/w187/` (`g7_ext.py`,
`mk_GF7.py`). The largest bound of a cell is `0.25484`.

## From which hypotheses
None.

## The domain of the theorems
SU(2) with its fundamental character; the window statement of root 1305 at `b = 187/1000`.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D
open Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D

/-! ## The table extended to tilts of norm `561/250` -/

/-! ### `shc` at further points of the grid `m / 20` -/

lemma shc_h37 : shc (37 / 20) ≤ 3353 / 2000 := by
  have h := exp_grid20 37
  rw [show ((37 : ℕ) : ℝ) / 20 = 37 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 37 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h39 : shc (39 / 20) ≤ 17659 / 10000 := by
  have h := exp_grid20 39
  rw [show ((39 : ℕ) : ℝ) / 20 = 39 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 39 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h41 : shc (41 / 20) ≤ 18633 / 10000 := by
  have h := exp_grid20 41
  rw [show ((41 : ℕ) : ℝ) / 20 = 41 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 41 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h43 : shc (43 / 20) ≤ 3939 / 2000 := by
  have h := exp_grid20 43
  rw [show ((43 : ℕ) : ℝ) / 20 = 43 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 43 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h45 : shc (45 / 20) ≤ 20851 / 10000 := by
  have h := exp_grid20 45
  rw [show ((45 : ℕ) : ℝ) / 20 = 45 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 45 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h80 : shc (80 / 20) ≤ 6823 / 1000 := by
  have h := exp_grid20 80
  rw [show ((80 : ℕ) : ℝ) / 20 = 80 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 80 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h84 : shc (84 / 20) ≤ 79377 / 10000 := by
  have h := exp_grid20 84
  rw [show ((84 : ℕ) : ℝ) / 20 = 84 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 84 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h90 : shc (90 / 20) ≤ 20003 / 2000 := by
  have h := exp_grid20 90
  rw [show ((90 : ℕ) : ℝ) / 20 = 90 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 90 / 20) (by norm_num) h).trans (by norm_num)

/-- The strip `471 / 250 ≤ κ ≤ 248 / 125`: 17 cells of `a`. -/
lemma strip_30 {κ a b v : ℝ} (hκ1 : (471 / 250 : ℝ) ≤ κ) (hκ2 : κ ≤ (248 / 125 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (8 / 25 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (8 / 25 : ℝ)) (vl := (2163 / 10000 : ℝ)) (vb := (2211 / 10000 : ℝ))
      (bb := (1 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 13 / 20) (z₂ := 40 / 20)
      (S₂ := (2613 / 2000 : ℝ)) (S₃ := (3627 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (13 / 20) = 26 / 20 by norm_num]; exact shc_h26) shc_h40 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (8 / 25 : ℝ)) (a₂ := (2 / 5 : ℝ)) (vl := (2163 / 10000 : ℝ)) (bb := (379 / 400 : ℝ))
      (bl := (1833 / 2000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 16 / 20) (z₂ := 38 / 20)
      (S₂ := (928 / 625 : ℝ)) (S₃ := (8601 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h38 (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (2 / 5 : ℝ)) (a₂ := (9 / 20 : ℝ)) (vl := (2163 / 10000 : ℝ)) (bb := (4583 / 5000 : ℝ))
      (bl := (893 / 1000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 37 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3353 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h37 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (9 / 20 : ℝ)) (a₂ := (49 / 100 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (8931 / 10000 : ℝ)) (bl := (8717 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ))
      (z₁ := 20 / 20) (z₂ := 36 / 20) (S₂ := (3627 / 2000 : ℝ)) (S₃ := (8173 / 5000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h36 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (49 / 100 : ℝ)) (a₂ := (13 / 25 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (4359 / 5000 : ℝ)) (bl := (8541 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 21 / 20)
      (z₂ := 35 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h35 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (13 / 25 : ℝ)) (a₂ := (11 / 20 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (4271 / 5000 : ℝ)) (bl := (8351 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 34 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h34 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (11 / 20 : ℝ)) (a₂ := (57 / 100 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (522 / 625 : ℝ)) (bl := (1027 / 1250 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 23 / 20)
      (z₂ := 34 / 20) (S₂ := (10733 / 5000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h34 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (57 / 100 : ℝ)) (a₂ := (3 / 5 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (8217 / 10000 : ℝ)) (bl := (4 / 5 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 33 / 20) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h33 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (3 / 5 : ℝ)) (a₂ := (63 / 100 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (8001 / 10000 : ℝ)) (bl := (1553 / 2000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 25 / 20)
      (z₂ := 32 / 20) (S₂ := (12101 / 5000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h32 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (63 / 100 : ℝ)) (a₂ := (33 / 50 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (3883 / 5000 : ℝ)) (bl := (939 / 1250 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 27 / 20)
      (z₂ := 31 / 20) (S₂ := (3429 / 1250 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h31 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (33 / 50 : ℝ)) (a₂ := (7 / 10 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (7513 / 10000 : ℝ)) (bl := (7141 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ))
      (z₁ := 28 / 20) (z₂ := 30 / 20) (S₂ := (29259 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h30 (by norm_num)
  rcases le_total a (37 / 50 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (7 / 10 : ℝ)) (a₂ := (37 / 50 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (3571 / 5000 : ℝ)) (bl := (3363 / 5000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 30 / 20)
      (z₂ := 29 / 20) (S₂ := (6679 / 2000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h29 (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (37 / 50 : ℝ)) (a₂ := (79 / 100 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (6727 / 10000 : ℝ)) (bl := (6131 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ))
      (z₁ := 32 / 20) (z₂ := 27 / 20) (S₂ := (38271 / 10000 : ℝ)) (S₃ := (13327 / 10000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h27 (by norm_num)
  rcases le_total a (17 / 20 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (79 / 100 : ℝ)) (a₂ := (17 / 20 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (1533 / 2500 : ℝ)) (bl := (5267 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 34 / 20)
      (z₂ := 25 / 20) (S₂ := (44019 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h25 (by norm_num)
  rcases le_total a (23 / 25 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (17 / 20 : ℝ)) (a₂ := (23 / 25 : ℝ)) (vl := (2163 / 10000 : ℝ))
      (bb := (1317 / 2500 : ℝ)) (bl := (3919 / 10000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 37 / 20)
      (z₂ := 21 / 20) (S₂ := (54629 / 10000 : ℝ)) (S₃ := (5971 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (37 / 20) = 74 / 20 by norm_num]; exact shc_h74) shc_h21 (by norm_num)
  rcases le_total a (99 / 100 : ℝ) with h15 | h15
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
      (a₁ := (23 / 25 : ℝ)) (a₂ := (99 / 100 : ℝ)) (vl := (2163 / 10000 : ℝ)) (bb := (49 / 125 : ℝ))
      (bl := (141 / 1000 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 40 / 20) (z₂ := 16 / 20)
      (S₂ := (6823 / 1000 : ℝ)) (S₃ := (5551 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (40 / 20) = 80 / 20 by norm_num]; exact shc_h80) shc_h16 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (471 / 250 : ℝ)) (κ₂ := (248 / 125 : ℝ))
    (a₁ := (99 / 100 : ℝ)) (a₂ := (1 : ℝ)) (vl := (2163 / 10000 : ℝ)) (bb := (1411 / 10000 : ℝ))
    (bl := (0 : ℝ)) (r := (6229 / 10000 : ℝ)) (z₁ := 40 / 20) (z₂ := 6 / 20)
    (S₂ := (6823 / 1000 : ℝ)) (S₃ := (10151 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h15 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (40 / 20) = 80 / 20 by norm_num]; exact shc_h80) shc_h6 (by norm_num)

/-- The strip `248 / 125 ≤ κ ≤ 521 / 250`: 16 cells of `a`. -/
lemma strip_31 {κ a b v : ℝ} (hκ1 : (248 / 125 : ℝ) ≤ κ) (hκ2 : κ ≤ (521 / 250 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (33 / 100 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (33 / 100 : ℝ)) (vl := (427 / 2000 : ℝ)) (vb := (2187 / 10000 : ℝ))
      (bb := (1 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 14 / 20) (z₂ := 42 / 20)
      (S₂ := (13603 / 10000 : ℝ)) (S₃ := (19153 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (14 / 20) = 28 / 20 by norm_num]; exact shc_h28) shc_h42 (by norm_num)
      (by norm_num)
  rcases le_total a (2 / 5 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (33 / 100 : ℝ)) (a₂ := (2 / 5 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (118 / 125 : ℝ))
      (bl := (1833 / 2000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 17 / 20) (z₂ := 40 / 20)
      (S₂ := (3891 / 2500 : ℝ)) (S₃ := (3627 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (17 / 20) = 34 / 20 by norm_num]; exact shc_h34) shc_h40 (by norm_num)
  rcases le_total a (9 / 20 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (2 / 5 : ℝ)) (a₂ := (9 / 20 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (4583 / 5000 : ℝ))
      (bl := (893 / 1000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 19 / 20) (z₂ := 39 / 20)
      (S₂ := (8601 / 5000 : ℝ)) (S₃ := (17659 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h39 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (9 / 20 : ℝ)) (a₂ := (49 / 100 : ℝ)) (vl := (427 / 2000 : ℝ))
      (bb := (8931 / 10000 : ℝ)) (bl := (8717 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 21 / 20)
      (z₂ := 38 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (8601 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h38 (by norm_num)
  rcases le_total a (13 / 25 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (49 / 100 : ℝ)) (a₂ := (13 / 25 : ℝ)) (vl := (427 / 2000 : ℝ))
      (bb := (4359 / 5000 : ℝ)) (bl := (8541 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 37 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3353 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h37 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (13 / 25 : ℝ)) (a₂ := (11 / 20 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (4271 / 5000 : ℝ))
      (bl := (8351 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 23 / 20) (z₂ := 36 / 20)
      (S₂ := (10733 / 5000 : ℝ)) (S₃ := (8173 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h36 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (11 / 20 : ℝ)) (a₂ := (29 / 50 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (4073 / 5000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 25 / 20) (z₂ := 35 / 20)
      (S₂ := (12101 / 5000 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h35 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (29 / 50 : ℝ)) (a₂ := (61 / 100 : ℝ)) (vl := (427 / 2000 : ℝ))
      (bb := (8147 / 10000 : ℝ)) (bl := (1981 / 2500 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 26 / 20)
      (z₂ := 34 / 20) (S₂ := (25751 / 10000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h34 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (61 / 100 : ℝ)) (a₂ := (16 / 25 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (317 / 400 : ℝ))
      (bl := (7683 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 27 / 20) (z₂ := 34 / 20)
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h34 (by norm_num)
  rcases le_total a (67 / 100 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (16 / 25 : ℝ)) (a₂ := (67 / 100 : ℝ)) (vl := (427 / 2000 : ℝ))
      (bb := (1921 / 2500 : ℝ)) (bl := (7423 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 28 / 20)
      (z₂ := 33 / 20) (S₂ := (29259 / 10000 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h33 (by norm_num)
  rcases le_total a (71 / 100 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (67 / 100 : ℝ)) (a₂ := (71 / 100 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (464 / 625 : ℝ))
      (bl := (3521 / 5000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 30 / 20) (z₂ := 31 / 20)
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (2903 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h31 (by norm_num)
  rcases le_total a (19 / 25 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (71 / 100 : ℝ)) (a₂ := (19 / 25 : ℝ)) (vl := (427 / 2000 : ℝ))
      (bb := (7043 / 10000 : ℝ)) (bl := (6499 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 32 / 20)
      (z₂ := 30 / 20) (S₂ := (38271 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h30 (by norm_num)
  rcases le_total a (81 / 100 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (19 / 25 : ℝ)) (a₂ := (81 / 100 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (13 / 20 : ℝ))
      (bl := (733 / 1250 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 34 / 20) (z₂ := 28 / 20)
      (S₂ := (44019 / 10000 : ℝ)) (S₃ := (13603 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h28 (by norm_num)
  rcases le_total a (22 / 25 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (81 / 100 : ℝ)) (a₂ := (22 / 25 : ℝ)) (vl := (427 / 2000 : ℝ))
      (bb := (1173 / 2000 : ℝ)) (bl := (4749 / 10000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 37 / 20)
      (z₂ := 25 / 20) (S₂ := (54629 / 10000 : ℝ)) (S₃ := (801 / 625 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (37 / 20) = 74 / 20 by norm_num]; exact shc_h74) shc_h25 (by norm_num)
  rcases le_total a (19 / 20 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
      (a₁ := (22 / 25 : ℝ)) (a₂ := (19 / 20 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (19 / 40 : ℝ))
      (bl := (1561 / 5000 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 40 / 20) (z₂ := 20 / 20)
      (S₂ := (6823 / 1000 : ℝ)) (S₃ := (11753 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (40 / 20) = 80 / 20 by norm_num]; exact shc_h80) shc_h20 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (248 / 125 : ℝ)) (κ₂ := (521 / 250 : ℝ))
    (a₁ := (19 / 20 : ℝ)) (a₂ := (1 : ℝ)) (vl := (427 / 2000 : ℝ)) (bb := (3123 / 10000 : ℝ))
    (bl := (0 : ℝ)) (r := (3419 / 5000 : ℝ)) (z₁ := 42 / 20) (z₂ := 14 / 20)
    (S₂ := (79377 / 10000 : ℝ)) (S₃ := (5419 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h14 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (42 / 20) = 84 / 20 by norm_num]; exact shc_h84) shc_h14 (by norm_num)

/-- The strip `521 / 250 ≤ κ ≤ 561 / 250`: 30 cells of `a`. -/
lemma strip_32 {κ a b v : ℝ} (hκ1 : (521 / 250 : ℝ) ≤ κ) (hκ2 : κ ≤ (561 / 250 : ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (8 / 25 : ℝ) with h0 | h0
  · exact cellA5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (0 : ℝ)) (a₂ := (8 / 25 : ℝ)) (vl := (2089 / 10000 : ℝ)) (vb := (1081 / 5000 : ℝ))
      (bb := (1 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 15 / 20) (z₂ := 45 / 20)
      (S₂ := (3549 / 2500 : ℝ)) (S₃ := (20851 / 10000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) ha0 h0 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (15 / 20) = 30 / 20 by norm_num]; exact shc_h30) shc_h45 (by norm_num)
      (by norm_num)
  rcases le_total a (39 / 100 : ℝ) with h1 | h1
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (8 / 25 : ℝ)) (a₂ := (39 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (379 / 400 : ℝ))
      (bl := (1151 / 1250 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 18 / 20) (z₂ := 43 / 20)
      (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3939 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h0 h1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (18 / 20) = 36 / 20 by norm_num]; exact shc_h36) shc_h43 (by norm_num)
  rcases le_total a (43 / 100 : ℝ) with h2 | h2
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (39 / 100 : ℝ)) (a₂ := (43 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (9209 / 10000 : ℝ)) (bl := (2257 / 2500 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 20 / 20)
      (z₂ := 42 / 20) (S₂ := (3627 / 2000 : ℝ)) (S₃ := (19153 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (20 / 20) = 40 / 20 by norm_num]; exact shc_h40) shc_h42 (by norm_num)
  rcases le_total a (23 / 50 : ℝ) with h3 | h3
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (43 / 100 : ℝ)) (a₂ := (23 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (9029 / 10000 : ℝ)) (bl := (8879 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ))
      (z₁ := 21 / 20) (z₂ := 41 / 20) (S₂ := (19153 / 10000 : ℝ)) (S₃ := (18633 / 10000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (21 / 20) = 42 / 20 by norm_num]; exact shc_h42) shc_h41 (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h4 | h4
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (23 / 50 : ℝ)) (a₂ := (49 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (111 / 125 : ℝ)) (bl := (8717 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 22 / 20)
      (z₂ := 40 / 20) (S₂ := (20261 / 10000 : ℝ)) (S₃ := (3627 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h40 (by norm_num)
  rcases le_total a (51 / 100 : ℝ) with h5 | h5
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (49 / 100 : ℝ)) (a₂ := (51 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (4359 / 5000 : ℝ)) (bl := (8601 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 23 / 20)
      (z₂ := 40 / 20) (S₂ := (10733 / 5000 : ℝ)) (S₃ := (3627 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (23 / 20) = 46 / 20 by norm_num]; exact shc_h46) shc_h40 (by norm_num)
  rcases le_total a (53 / 100 : ℝ) with h6 | h6
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (51 / 100 : ℝ)) (a₂ := (53 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (4301 / 5000 : ℝ)) (bl := (8479 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 24 / 20)
      (z₂ := 39 / 20) (S₂ := (22777 / 10000 : ℝ)) (S₃ := (17659 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (24 / 20) = 48 / 20 by norm_num]; exact shc_h48) shc_h39 (by norm_num)
  rcases le_total a (27 / 50 : ℝ) with h7 | h7
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (53 / 100 : ℝ)) (a₂ := (27 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (106 / 125 : ℝ)) (bl := (526 / 625 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 25 / 20)
      (z₂ := 39 / 20) (S₂ := (12101 / 5000 : ℝ)) (S₃ := (17659 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h39 (by norm_num)
  rcases le_total a (11 / 20 : ℝ) with h8 | h8
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (27 / 50 : ℝ)) (a₂ := (11 / 20 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (8417 / 10000 : ℝ)) (bl := (8351 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ))
      (z₁ := 25 / 20) (z₂ := 38 / 20) (S₂ := (12101 / 5000 : ℝ)) (S₃ := (8601 / 5000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h38 (by norm_num)
  rcases le_total a (14 / 25 : ℝ) with h9 | h9
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (11 / 20 : ℝ)) (a₂ := (14 / 25 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (522 / 625 : ℝ))
      (bl := (2071 / 2500 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 26 / 20) (z₂ := 38 / 20)
      (S₂ := (25751 / 10000 : ℝ)) (S₃ := (8601 / 5000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h38 (by norm_num)
  rcases le_total a (57 / 100 : ℝ) with h10 | h10
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (14 / 25 : ℝ)) (a₂ := (57 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (1657 / 2000 : ℝ)) (bl := (1027 / 1250 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 26 / 20)
      (z₂ := 38 / 20) (S₂ := (25751 / 10000 : ℝ)) (S₃ := (8601 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (26 / 20) = 52 / 20 by norm_num]; exact shc_h52) shc_h38 (by norm_num)
  rcases le_total a (29 / 50 : ℝ) with h11 | h11
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (57 / 100 : ℝ)) (a₂ := (29 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (8217 / 10000 : ℝ)) (bl := (4073 / 5000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 27 / 20)
      (z₂ := 37 / 20) (S₂ := (3429 / 1250 : ℝ)) (S₃ := (3353 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h10 h11 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h37 (by norm_num)
  rcases le_total a (59 / 100 : ℝ) with h12 | h12
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (29 / 50 : ℝ)) (a₂ := (59 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (8147 / 10000 : ℝ)) (bl := (4037 / 5000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 27 / 20)
      (z₂ := 37 / 20) (S₂ := (3429 / 1250 : ℝ)) (S₃ := (3353 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h11 h12 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h37 (by norm_num)
  rcases le_total a (3 / 5 : ℝ) with h13 | h13
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (59 / 100 : ℝ)) (a₂ := (3 / 5 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (323 / 400 : ℝ))
      (bl := (4 / 5 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 27 / 20) (z₂ := 37 / 20)
      (S₂ := (3429 / 1250 : ℝ)) (S₃ := (3353 / 2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h12 h13 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h37 (by norm_num)
  rcases le_total a (61 / 100 : ℝ) with h14 | h14
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (3 / 5 : ℝ)) (a₂ := (61 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (8001 / 10000 : ℝ)) (bl := (1981 / 2500 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 28 / 20)
      (z₂ := 36 / 20) (S₂ := (29259 / 10000 : ℝ)) (S₃ := (8173 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h13 h14 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h36 (by norm_num)
  rcases le_total a (31 / 50 : ℝ) with h15 | h15
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (61 / 100 : ℝ)) (a₂ := (31 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (317 / 400 : ℝ)) (bl := (3923 / 5000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 28 / 20)
      (z₂ := 36 / 20) (S₂ := (29259 / 10000 : ℝ)) (S₃ := (8173 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h14 h15 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (28 / 20) = 56 / 20 by norm_num]; exact shc_h56) shc_h36 (by norm_num)
  rcases le_total a (63 / 100 : ℝ) with h16 | h16
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (31 / 50 : ℝ)) (a₂ := (63 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (7847 / 10000 : ℝ)) (bl := (1553 / 2000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 29 / 20)
      (z₂ := 36 / 20) (S₂ := (15621 / 5000 : ℝ)) (S₃ := (8173 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h15 h16 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h36 (by norm_num)
  rcases le_total a (16 / 25 : ℝ) with h17 | h17
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (63 / 100 : ℝ)) (a₂ := (16 / 25 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (3883 / 5000 : ℝ)) (bl := (7683 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 29 / 20)
      (z₂ := 35 / 20) (S₂ := (15621 / 5000 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h16 h17 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (29 / 20) = 58 / 20 by norm_num]; exact shc_h58) shc_h35 (by norm_num)
  rcases le_total a (13 / 20 : ℝ) with h18 | h18
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (16 / 25 : ℝ)) (a₂ := (13 / 20 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (1921 / 2500 : ℝ)) (bl := (7599 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 30 / 20)
      (z₂ := 35 / 20) (S₂ := (6679 / 2000 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h17 h18 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h35 (by norm_num)
  rcases le_total a (33 / 50 : ℝ) with h19 | h19
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (13 / 20 : ℝ)) (a₂ := (33 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (19 / 25 : ℝ))
      (bl := (939 / 1250 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 30 / 20) (z₂ := 35 / 20)
      (S₂ := (6679 / 2000 : ℝ)) (S₃ := (7973 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h18 h19 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h35 (by norm_num)
  rcases le_total a (17 / 25 : ℝ) with h20 | h20
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (33 / 50 : ℝ)) (a₂ := (17 / 25 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (7513 / 10000 : ℝ)) (bl := (1833 / 2500 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 31 / 20)
      (z₂ := 34 / 20) (S₂ := (35733 / 10000 : ℝ)) (S₃ := (3891 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h19 h20 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (31 / 20) = 62 / 20 by norm_num]; exact shc_h62) shc_h34 (by norm_num)
  rcases le_total a (7 / 10 : ℝ) with h21 | h21
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (17 / 25 : ℝ)) (a₂ := (7 / 10 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (7333 / 10000 : ℝ)) (bl := (7141 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ))
      (z₁ := 32 / 20) (z₂ := 33 / 20) (S₂ := (38271 / 10000 : ℝ)) (S₃ := (7599 / 5000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h20 h21 h (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (32 / 20) = 64 / 20 by norm_num]; exact shc_h64) shc_h33 (by norm_num)
  rcases le_total a (18 / 25 : ℝ) with h22 | h22
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (7 / 10 : ℝ)) (a₂ := (18 / 25 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (3571 / 5000 : ℝ)) (bl := (6939 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 33 / 20)
      (z₂ := 33 / 20) (S₂ := (41027 / 10000 : ℝ)) (S₃ := (7599 / 5000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h21 h22 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (33 / 20) = 66 / 20 by norm_num]; exact shc_h66) shc_h33 (by norm_num)
  rcases le_total a (3 / 4 : ℝ) with h23 | h23
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (18 / 25 : ℝ)) (a₂ := (3 / 4 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (347 / 500 : ℝ))
      (bl := (3307 / 5000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 34 / 20) (z₂ := 32 / 20)
      (S₂ := (44019 / 10000 : ℝ)) (S₃ := (928 / 625 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      hκ1 hκ2 (by norm_num) h22 h23 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (34 / 20) = 68 / 20 by norm_num]; exact shc_h68) shc_h32 (by norm_num)
  rcases le_total a (39 / 50 : ℝ) with h24 | h24
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (3 / 4 : ℝ)) (a₂ := (39 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (1323 / 2000 : ℝ))
      (bl := (6257 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 36 / 20) (z₂ := 30 / 20)
      (S₂ := (50797 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) hκ1 hκ2 (by norm_num) h23 h24 h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (36 / 20) = 72 / 20 by norm_num]; exact shc_h72) shc_h30 (by norm_num)
  rcases le_total a (41 / 50 : ℝ) with h25 | h25
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (39 / 50 : ℝ)) (a₂ := (41 / 50 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (3129 / 5000 : ℝ)) (bl := (5723 / 10000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 37 / 20)
      (z₂ := 29 / 20) (S₂ := (54629 / 10000 : ℝ)) (S₃ := (3473 / 2500 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h24 h25 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (37 / 20) = 74 / 20 by norm_num]; exact shc_h74) shc_h29 (by norm_num)
  rcases le_total a (87 / 100 : ℝ) with h26 | h26
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (41 / 50 : ℝ)) (a₂ := (87 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (1431 / 2500 : ℝ)) (bl := (493 / 1000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 40 / 20)
      (z₂ := 26 / 20) (S₂ := (6823 / 1000 : ℝ)) (S₃ := (2613 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h25 h26 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (40 / 20) = 80 / 20 by norm_num]; exact shc_h80) shc_h26 (by norm_num)
  rcases le_total a (93 / 100 : ℝ) with h27 | h27
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (87 / 100 : ℝ)) (a₂ := (93 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (4931 / 10000 : ℝ)) (bl := (147 / 400 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 42 / 20)
      (z₂ := 23 / 20) (S₂ := (79377 / 10000 : ℝ)) (S₃ := (2471 / 2000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h26 h27 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (42 / 20) = 84 / 20 by norm_num]; exact shc_h84) shc_h23 (by norm_num)
  rcases le_total a (99 / 100 : ℝ) with h28 | h28
  · exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
      (a₁ := (93 / 100 : ℝ)) (a₂ := (99 / 100 : ℝ)) (vl := (2089 / 10000 : ℝ))
      (bb := (919 / 2500 : ℝ)) (bl := (141 / 1000 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 45 / 20)
      (z₂ := 17 / 20) (S₂ := (20003 / 2000 : ℝ)) (S₃ := (11249 / 10000 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h27 h28 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (45 / 20) = 90 / 20 by norm_num]; exact shc_h90) shc_h17 (by norm_num)
  exact cellB5 (t := (3 / 5 : ℝ)) (κ₁ := (521 / 250 : ℝ)) (κ₂ := (561 / 250 : ℝ))
    (a₁ := (99 / 100 : ℝ)) (a₂ := (1 : ℝ)) (vl := (2089 / 10000 : ℝ)) (bb := (1411 / 10000 : ℝ))
    (bl := (0 : ℝ)) (r := (7861 / 10000 : ℝ)) (z₁ := 45 / 20) (z₂ := 7 / 20)
    (S₂ := (20003 / 2000 : ℝ)) (S₃ := (5103 / 5000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hκ1 hκ2 (by norm_num) h28 ha1 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) * (45 / 20) = 90 / 20 by norm_num]; exact shc_h90) shc_h7 (by norm_num)

/-- **The numerical inequality up to `κ = 561/250`.** The table of the window up to `157/1000`
on `κ ≤ 471/250`, and three more strips. -/
theorem num_bound_wide {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 561 / 250) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hv4 : v ≤ 1 / 4)
    (hvA : 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v)
    (hvN : 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have h : Adm4 κ a b v := ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩
  rcases le_total κ (471 / 250) with g | g
  · exact num_bound_var hκ0 g ha hb hab hv0 hv4 hvA hvN hvan
  rcases le_total κ (248 / 125 : ℝ) with g0 | g0
  · exact strip_30 g g0 ha ha1 h
  rcases le_total κ (521 / 250 : ℝ) with g1 | g1
  · exact strip_31 g0 g1 ha ha1 h
  exact strip_32 g1 hκ ha ha1 h

/-! ## The window -/

/-- **The covariance bound in the frame at `2549/10000`, for tilts of norm at most `561/500`.** -/
theorem frameCov_holds_wide : FrameCov (2549 / 10000) (2 * (561 / 500)) :=
  frameCov_of_num5 (t := 3 / 5) (by norm_num) (by norm_num)
    fun κ a b v hκ0 hκ ha hb hab hv0 hv4 hvA hvN hvan ↦
      num_bound_wide hκ0 (le_trans hκ (by norm_num)) ha hb hab hv0 hv4 hvA hvN hvan

/-- **The one-link Kantorovich statement at `(2549/10000, 561/500)`.** -/
theorem tiltKR_holds_wide : TiltKR (2549 / 10000) (561 / 500) :=
  tiltKR_of_frameCov (by norm_num) frameCov_holds_wide

/-- **THE COLD WINDOW UP TO `187/1000`.** -/
theorem su2ColdWindowUpTo_187_thousandths : SU2ColdWindowUpTo (187 / 1000) :=
  su2ColdWindowUpTo_of_tiltKR_fixed (β_max := 187 / 1000) (k := 2549 / 10000) (by norm_num)
    (by norm_num)
    (by
      rw [show (6 : ℝ) * (187 / 1000) = 561 / 500 by norm_num]
      exact tiltKR_holds_wide)
    (by norm_num)

/-! ## What the window supplies to root 1305 -/

/-- **THE STATEMENT `FS5` OF ROOT 1305.** The window up to the threshold of the record,
`73/400`. -/
theorem fluxSurfaceGasWindowStatement_holds : FluxSurfaceGasWindowStatement :=
  SU2ColdWindowUpTo.anti (by norm_num [recordThreshold]) su2ColdWindowUpTo_187_thousandths

/-- The one-loop slope `11 c_R / (24 π²)` of a carrier of SU(2) whose constant is the Killing
ratio of the group, `4`, is at most `187/1000`. -/
theorem faithfulOneLoopSlope_le_window {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    (hcR : F.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup) :
    faithfulOneLoopSlope F ≤ 187 / 1000 := by
  have hpi := Real.pi_gt_d2
  have hpi2 : (314 / 100 : ℝ) * (314 / 100) < Real.pi ^ 2 := by nlinarith
  have hden : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
  unfold faithfulOneLoopSlope
  rw [hcR, Aperanton.CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1,
    div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

/-- **A COLD BOX AT A COUPLING ABOVE THE ONE-LOOP SLOPE.** For a carrier of SU(2) whose constant
is the Killing ratio of the group: a box that is cold at the coupling `187/1000`, which is at
least the one-loop slope of the carrier. With `β = 187/1000` and `β_uv` the slope, these are the
hypotheses `hβ`, `hcold` and `hc1` of root 1283's `coldSequence_of_one_cold_box_and_sandwich`. -/
theorem su2_cold_box_above_oneLoopSlope {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    (hcR : F.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup) :
    ∃ N : ℕ, 0 < N ∧ faithfulOneLoopSlope F ≤ 187 / 1000 ∧
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) (187 / 1000) N ≤ 1 / 80 := by
  obtain ⟨N, hN, hcold⟩ := exists_cold_box_of_window (by norm_num : (0 : ℝ) ≤ 187 / 1000)
    su2ColdWindowUpTo_187_thousandths
  exact ⟨N, hN, faithfulOneLoopSlope_le_window F hcR, hcold⟩

/-- **THE ANCHOR AT THE ONE-LOOP SLOPE.** For a carrier of SU(2) whose constant is the Killing
ratio of the group: a side whose last cold coupling is at least the one-loop slope of the
carrier, a threshold that meets the first size condition of root 1283. -/
theorem su2_anchor_at_oneLoopSlope {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    (hcR : F.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup) :
    ∃ N : ℕ, 0 < N ∧ faithfulOneLoopSlope F ≤
      dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window (by norm_num) (faithfulOneLoopSlope_le_window F hcR)
    su2ColdWindowUpTo_187_thousandths

end Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
