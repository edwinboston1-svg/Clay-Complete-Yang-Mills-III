/-
  A forged claim against root 1518, SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the second-order coefficient of
  the inverse of a matrix of jets is the second-order coefficient of the matrix, the sign of
  the kernel's statement dropped. The compile is to end with LEAN_RC=1 and one error, a type
  mismatch at the term of the claim.
-/
import Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

theorem forged_logDetJet2_inv {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Jet2 ℂ)) (h : det (M.map Jet2.c0) ≠ 0) :
    logDetJet2 M⁻¹ = logDetJet2 M :=
  logDetJet2_inv M h
