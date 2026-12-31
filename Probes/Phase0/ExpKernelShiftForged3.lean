/-
  ExpKernelShiftForged3.lean -- G-ES3 (the slope page, 73.4 and 75; a file of its own since 76, so
  that its refusal has a first error line of its own).
  ES4 handed `0 ≤ β` where `0 < β` is asked: the constant has no value at `β = 0`.
  Predicted: NOT COMPILED, a type mismatch at `hβ`.
-/
import Aperanton.ExpKernelShift

open Aperanton.ExpKernelShift

example {β : ℝ} (hβ : 0 ≤ β) (b : ℝ) (N : ℕ) :
    gammaTrunc β b N ≤ (1 + β * b ^ 2) * Real.exp (β * b ^ 2) / β :=
  gammaTrunc_le hβ b N
