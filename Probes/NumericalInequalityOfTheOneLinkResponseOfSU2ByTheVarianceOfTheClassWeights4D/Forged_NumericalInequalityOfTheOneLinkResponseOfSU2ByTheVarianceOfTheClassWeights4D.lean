/-
  A forged claim against root 1571,
  NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the comparison term is at least `2 t a
  b³`. The module holds the bound by `t a b³`. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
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

theorem forged_ct_ge {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha0 : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) :
    2 * t * (a * b ^ 3) ≤ (1 - t) * a ^ 2 + t * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) :=
  ct_ge ht0 ht1 ha0 hb hab
