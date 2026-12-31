/-
  A forged claim against root 1541,
  TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that the bound of the one-link response with its first part kept is
  at most `2818/10000` on `κ ≤ 1704/1000`. The module holds the constant `2819/10000`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

theorem forged_num_bound_kept {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1704 / 1000) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hv4 : v ≤ 1 / 4)
    (hvA : 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v) (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun3 κ a b v ≤ 2818 / 10000 :=
  num_bound_kept hκ0 hκ ha hb hab hv0 hv4 hvA hvan
