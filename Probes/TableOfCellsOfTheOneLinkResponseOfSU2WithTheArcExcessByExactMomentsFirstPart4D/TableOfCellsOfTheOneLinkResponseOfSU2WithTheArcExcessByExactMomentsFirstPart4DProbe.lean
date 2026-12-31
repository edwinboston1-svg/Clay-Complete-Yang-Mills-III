/-
  Known answers of root 1551,
  TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D.
  KA1: the first strip at `κ = 0`, `a = 1`, `b = 0`, `v = 1/4`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D

namespace Aperanton.KantorovichRowProbe36

/-- KA1. -/
theorem ka1 : Tfun4 0 1 0 (1 / 4) ≤ 667 / 2500 :=
  strip_0 le_rfl (by norm_num) (by norm_num) le_rfl
    ⟨le_rfl, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num⟩

end Aperanton.KantorovichRowProbe36

#print axioms Aperanton.KantorovichRowProbe36.ka1
