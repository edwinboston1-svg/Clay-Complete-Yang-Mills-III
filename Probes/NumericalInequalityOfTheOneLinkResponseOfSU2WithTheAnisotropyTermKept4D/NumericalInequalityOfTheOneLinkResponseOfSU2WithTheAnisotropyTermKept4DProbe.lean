/-
  Known answers of root 1540,
  NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D.
  KA1: `exp (1/20) ≤ 1051272/1000000`.
  KA2: `shc (20/20) ≤ 11753/10000`.
  KA3: the point `κ = 1`, `a = 1`, `b = 0`, `v = 6/25` satisfies the constraints.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

namespace Aperanton.KantorovichRowProbe24

/-- KA1. -/
theorem ka1 : Real.exp (1 / 20) ≤ 1051272 / 1000000 :=
  exp_twentieth

/-- KA2. -/
theorem ka2 : shc (20 / 20) ≤ 11753 / 10000 :=
  shc_h20

/-- KA3. -/
theorem ka3 : Adm3 1 1 0 (6 / 25) :=
  ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Aperanton.KantorovichRowProbe24

#print axioms Aperanton.KantorovichRowProbe24.ka1
#print axioms Aperanton.KantorovichRowProbe24.ka2
#print axioms Aperanton.KantorovichRowProbe24.ka3
