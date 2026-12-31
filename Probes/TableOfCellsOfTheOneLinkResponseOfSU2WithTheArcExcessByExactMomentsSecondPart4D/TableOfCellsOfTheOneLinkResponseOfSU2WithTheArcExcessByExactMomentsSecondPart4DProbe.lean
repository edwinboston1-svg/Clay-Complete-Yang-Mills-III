/-
  Known answers of root 1552,
  TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D.
  KA1: the numerical inequality at `κ = 0`, `a = 1`, `b = 0`, `v = 1/4`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D

namespace Aperanton.KantorovichRowProbe37

/-- KA1. -/
theorem ka1 : Tfun4 0 1 0 (1 / 4) ≤ 667 / 2500 :=
  num_bound_exact le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num)

end Aperanton.KantorovichRowProbe37

#print axioms Aperanton.KantorovichRowProbe37.ka1
