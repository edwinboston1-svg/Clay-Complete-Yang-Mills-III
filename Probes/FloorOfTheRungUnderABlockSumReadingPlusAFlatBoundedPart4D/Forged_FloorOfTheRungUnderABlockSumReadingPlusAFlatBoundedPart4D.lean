/-
  A forged claim against root 1515, FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says `‖u‖² ≤ 2 ‖u + v‖²`, the inequality
  of two matrices with the term `2 ‖v‖²` dropped. At `v = −u` with `u ≠ 0` the right side is
  zero and the left is positive, so the claim is false. The compile is to end with LEAN_RC=1
  and one error, a type mismatch at the term of the claim.
-/
import Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

theorem forged_frobNormSqC_le_two_add {d : ℕ} (u v : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC u ≤ 2 * frobNormSqC (u + v) :=
  frobNormSqC_le_two_add u v
