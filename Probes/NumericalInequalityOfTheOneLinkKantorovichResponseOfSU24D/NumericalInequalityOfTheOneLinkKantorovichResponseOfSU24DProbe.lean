/-
  Known answers of root 1533,
  NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D.
  KA1: the numerical inequality at `κ = 1`, `a = 1`, `b = 0`, `v = 1/5`.
  KA2: `exp (1/10) ≤ 1105171/1000000`.
  KA3: `shc (4/10) ≤ 10269/10000`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D

namespace Aperanton.KantorovichRowProbe13

/-- KA1. -/
theorem ka1 : Tfun 1 1 0 (1 / 5) ≤ 307 / 1000 :=
  num_bound (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)

/-- KA2. -/
theorem ka2 : Real.exp (1 / 10) ≤ 1105171 / 1000000 :=
  exp_tenth

/-- KA3. -/
theorem ka3 : shc (4 / 10) ≤ 10269 / 10000 :=
  shc_g4

end Aperanton.KantorovichRowProbe13

#print axioms Aperanton.KantorovichRowProbe13.ka1
#print axioms Aperanton.KantorovichRowProbe13.ka2
#print axioms Aperanton.KantorovichRowProbe13.ka3
