/-
  A forged claim against root 1510,
  FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the NEGATIVE of the vector
  operator of the instrument at zero amplitude has a form of positive real part. The form of
  the negative is minus the form, which is negative at every nonzero vector, so the claim is
  false. The compile is to end with LEAN_RC=1 and one error, a type mismatch on the last line
  of the claim (the statement of `posRe_vecOp_c0` is on the operator, the claim on its
  negative).
-/
import Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

theorem forged_posRe_neg_vecOp (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) :
    PosRe (-((vecOp (complexPhases N) N c s n2 n3 n4).map Jet2.c0)) :=
  posRe_vecOp_c0 N hN c s n2 n3 n4
