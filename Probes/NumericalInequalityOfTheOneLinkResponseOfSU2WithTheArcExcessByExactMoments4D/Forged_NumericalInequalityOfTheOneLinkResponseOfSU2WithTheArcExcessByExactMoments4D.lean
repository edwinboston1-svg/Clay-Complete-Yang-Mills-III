/-
  A forged claim against root 1550,
  NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that on a strip the transverse variance is at
  least `vl` as soon as `vl (3 + r) ≤ 1`. The module holds the hypothesis `vl (4 + r) ≤ 1`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the argument `hvl` (the
  inequality with `3 + r` where the one with `4 + r` is asked).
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

theorem forged_vlow_of_next {κ κ₂ v r vl : ℝ} (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ κ₂) (hv0 : 0 < v)
    (hvN : 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v)
    (hr0 : 0 ≤ r) (hr : κ₂ ^ 4 ≤ r ^ 2 * (36 + κ₂ ^ 2)) (hvl : vl * (3 + r) ≤ 1) : vl ≤ v :=
  vlow_of_next hκ0 hκ2 hv0 hvN hr0 hr hvl
