/-
  Known answers of root 1571,
  NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D.
  KA1: at `t = 1` the bound is `Tfun4` of root 1550.
  KA2: `shc (76/20) ≤ 7349/1250`.
  KA3: the comparison term at `t = 1`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D (exp_grid20)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D

namespace Aperanton.KantorovichRowProbe46

/-- KA1. -/
theorem ka1 (κ a b v : ℝ) : Tfun5 1 κ a b v = Tfun4 κ a b v :=
  Tfun5_one κ a b v

/-- KA2. -/
theorem ka2 : shc (76 / 20) ≤ 7349 / 1250 :=
  shc_h76

/-- KA3. -/
theorem ka3 {a b : ℝ} (ha0 : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    1 * (a * b ^ 3) ≤ (1 - 1) * a ^ 2 + 1 * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) :=
  ct_ge zero_le_one le_rfl ha0 hb hab

end Aperanton.KantorovichRowProbe46

#print axioms Aperanton.KantorovichRowProbe46.ka1
#print axioms Aperanton.KantorovichRowProbe46.ka2
#print axioms Aperanton.KantorovichRowProbe46.ka3
