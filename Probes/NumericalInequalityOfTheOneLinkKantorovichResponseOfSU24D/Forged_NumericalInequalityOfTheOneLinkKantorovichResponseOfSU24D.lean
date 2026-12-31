/-
  A forged claim against root 1533, NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the bound of the one-link response
  is at most `306/1000` on `κ ≤ 156/100`. The module holds the constant `307/1000`. The compile
  is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D

theorem forged_num_bound {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 156 / 100) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun κ a b v ≤ 306 / 1000 :=
  num_bound hκ0 hκ ha hb hab hv0 hvan
