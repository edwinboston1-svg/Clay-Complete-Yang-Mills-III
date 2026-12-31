/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

/-!
# Forged Negative Control 4 (`WFSI4`):
Claiming 4D logarithmic growth `Real.log (N + 1) ≤ S(5, N)` on the 5D shell sum (`S(5, N) = 1`)
in `shellLoopSum_dimensionalCriticality_and_wfsiCandor` must be refused.
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged4

open Finset
open Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

theorem forged4_fiveD_log_growth_foil (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N : ℝ) + 1) ≤
      ∑ m ∈ Finset.Icc 1 N, (((m : ℝ) / (N : ℝ)) ^ ((5 : ℤ) - 5)) * (1 / (N : ℝ)) :=
  (shellLoopSum_dimensionalCriticality_and_wfsiCandor N hN).2.1.2

end Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged4
