/-
  A forged claim against root 1552,
  TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the bound of the one-link response with
  the arc excess by exact moments is at most `666/2500` on `κ ≤ 9/5`. The module holds the
  constant `667/2500`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at
  the term of the claim.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

theorem forged_num_bound_exact {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 9 / 5) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hv4 : v ≤ 1 / 4)
    (hvA : 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v)
    (hvN : 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun4 κ a b v ≤ 666 / 2500 :=
  num_bound_exact hκ0 hκ ha hb hab hv0 hv4 hvA hvN hvan
