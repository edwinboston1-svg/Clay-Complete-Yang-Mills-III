/-
  Known answers of root 1572,
  TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D.
  KA1: the first strip at `κ = 0`, `a = 1`, `b = 0`, `v = 1/4`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D

namespace Aperanton.KantorovichRowProbe47

/-- KA1. -/
theorem ka1 : Tfun5 (3 / 5) 0 1 0 (1 / 4) ≤ 2549 / 10000 :=
  strip_0 le_rfl (by norm_num) (by norm_num) le_rfl
    ⟨le_rfl, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num⟩

end Aperanton.KantorovichRowProbe47

#print axioms Aperanton.KantorovichRowProbe47.ka1
