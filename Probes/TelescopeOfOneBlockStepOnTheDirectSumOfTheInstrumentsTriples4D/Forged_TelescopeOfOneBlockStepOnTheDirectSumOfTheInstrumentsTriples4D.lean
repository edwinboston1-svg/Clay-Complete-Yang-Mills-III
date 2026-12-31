/-
  A forged claim against root 1513, TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below asks a form of positive real part of a
  block-diagonal matrix from the positive form of ONE of its blocks. With the other blocks zero
  the form is zero at a vector that stands on them, so the claim is false. The compile is to
  end with LEAN_RC=1 and one error, a type mismatch at the argument `h` on the last line of the
  claim (one block where every block is asked).
-/
import Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

theorem forged_posRe_blockDiagonal_of_one_block {m o : Type*} [Fintype m] [Fintype o]
    [DecidableEq o] (M0 : o → Matrix m m ℂ) (k₀ : o) (h : PosRe (M0 k₀)) :
    PosRe (Matrix.blockDiagonal M0) :=
  posRe_blockDiagonal M0 h
