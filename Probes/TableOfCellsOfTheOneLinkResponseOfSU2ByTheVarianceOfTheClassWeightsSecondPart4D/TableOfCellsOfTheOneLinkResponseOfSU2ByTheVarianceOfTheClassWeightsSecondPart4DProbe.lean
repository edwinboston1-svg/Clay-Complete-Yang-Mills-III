/-
  Known answers of root 1573,
  TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D.
  KA1: on the strip `17/25 ≤ κ ≤ 71/100` the bound is below `1/3`.
-/
import Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsSecondPart4D

namespace Aperanton.KantorovichRowProbe48

/-- KA1. -/
theorem ka1 {κ a b v : ℝ} (hκ1 : (17 / 25 : ℝ) ≤ κ) (hκ2 : κ ≤ (71 / 100 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v < 1 / 3 :=
  lt_of_le_of_lt (strip_11 hκ1 hκ2 ha0 ha1 h) (by norm_num)

end Aperanton.KantorovichRowProbe48

#print axioms Aperanton.KantorovichRowProbe48.ka1
