/-
  Known answers of root 1541,
  TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D.
  KA1: the numerical inequality at `κ = 1`, `a = 1`, `b = 0`, `v = 6/25`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

namespace Aperanton.KantorovichRowProbe25

/-- KA1. -/
theorem ka1 : Tfun3 1 1 0 (6 / 25) ≤ 2819 / 10000 :=
  num_bound_kept (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Aperanton.KantorovichRowProbe25

#print axioms Aperanton.KantorovichRowProbe25.ka1
