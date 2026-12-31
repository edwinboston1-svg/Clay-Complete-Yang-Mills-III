/-
  A forged claim against root 1540,
  NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D. STAKED 2026-12-19
  BEFORE THE RUN: the claim below says that `exp (1/20) ≤ 1051271/1000000`. The module holds the
  bound `1051272/1000000`. The compile is to end with LEAN_RC=1 and one error, a type mismatch
  at the term of the claim.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

theorem forged_exp_twentieth : Real.exp (1 / 20) ≤ 1051271 / 1000000 :=
  exp_twentieth
