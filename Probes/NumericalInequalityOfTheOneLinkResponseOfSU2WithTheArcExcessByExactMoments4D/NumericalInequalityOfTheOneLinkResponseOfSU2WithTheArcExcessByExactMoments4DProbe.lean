/-
  Known answers of root 1550,
  NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D.
  KA1: the polynomial of the arc excess is nonnegative at `(1, 1)`.
  KA2: `shc (72/20) ≤ 50797/10000`.
  KA3: at `κ = 0` the constraint of the next Turán level gives `v ≥ 1/4`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D (exp_grid20)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (lamK_nonneg)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

namespace Aperanton.KantorovichRowProbe35

/-- KA1. -/
theorem ka1 : 0 ≤ xpoly 1 1 :=
  xpoly_nonneg zero_le_one zero_le_one

/-- KA2. -/
theorem ka2 : shc (72 / 20) ≤ 50797 / 10000 :=
  shc_h72

/-- KA3. -/
theorem ka3 {v : ℝ} (hv0 : 0 < v)
    (h : 1 ≤ (4 + (0 : ℝ) ^ 2 / Real.sqrt (36 + (0 : ℝ) ^ 2)) * v) : 1 / 4 ≤ v :=
  vlow_of_next (κ := 0) (κ₂ := 0) (r := 0) le_rfl le_rfl hv0 h le_rfl (by norm_num)
    (by norm_num)

end Aperanton.KantorovichRowProbe35

#print axioms Aperanton.KantorovichRowProbe35.ka1
#print axioms Aperanton.KantorovichRowProbe35.ka2
#print axioms Aperanton.KantorovichRowProbe35.ka3
