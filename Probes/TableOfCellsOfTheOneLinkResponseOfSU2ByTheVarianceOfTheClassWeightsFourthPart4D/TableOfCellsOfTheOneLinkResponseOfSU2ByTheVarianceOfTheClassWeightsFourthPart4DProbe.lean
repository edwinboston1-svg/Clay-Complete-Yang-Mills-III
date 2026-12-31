/-
  Known answers of root 1575,
  TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D.
  KA1: the numerical inequality at `κ = 0`, `a = 1`, `b = 0`, `v = 1/4`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsThirdPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D

namespace Aperanton.KantorovichRowProbe50

/-- KA1. -/
theorem ka1 : Tfun5 (3 / 5) 0 1 0 (1 / 4) ≤ 2549 / 10000 :=
  num_bound_var le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num)

end Aperanton.KantorovichRowProbe50

#print axioms Aperanton.KantorovichRowProbe50.ka1
