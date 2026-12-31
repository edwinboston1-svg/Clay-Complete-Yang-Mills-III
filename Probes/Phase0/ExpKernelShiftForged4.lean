/-
  ExpKernelShiftForged4.lean -- written for the landing of 2026-11-21 (the Phase 0 page, 5.3).
  ES4 from PF7 asked with the constant of NO shift, `shiftConst 0 β (b ^ 2) = exp (β b²)`, in the
  place of the constant of one shift, `shiftConst 1 β (b ^ 2)`.  The statement is false: at
  `N = 0` and `b = 0`, `gammaTrunc β 0 0 = 1 / β`, which is above `1` for `β < 1`.
  Predicted: NOT COMPILED, a type mismatch at the term `gammaTrunc_le_shiftConst …`.
-/
import Aperanton.ExpKernelShift

open Aperanton Aperanton.ExpKernelShift

example {β : ℝ} (hβ : 0 < β) (b : ℝ) (N : ℕ) :
    gammaTrunc β b N ≤ PositiveFormShift.shiftConst 0 β (b ^ 2) :=
  gammaTrunc_le_shiftConst hβ b N
