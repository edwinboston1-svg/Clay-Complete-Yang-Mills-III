/-
  A forged claim against root 1509,
  PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below hands `posRe_coarseOp` a sharpness that is
  only known to be at least zero. At `a = 0` the operator the coarse fluctuations are left with
  is the zero matrix, whose form is zero at every vector, so the claim is false. The compile is
  to end with LEAN_RC=1 and one error, a type mismatch at the argument `ha` on the last line
  of the claim (`0 ≤ a` where `0 < a` is asked).
-/
import Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

theorem forged_posRe_coarseOp_at_zero_sharpness {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ}
    (ha : 0 ≤ a) (h : PosRe H) : PosRe (coarseOp H P a) :=
  posRe_coarseOp H P ha h
