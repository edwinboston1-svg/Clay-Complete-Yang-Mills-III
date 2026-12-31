/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

/-!
# Forged Negative Control 2 (`WFSI2b`):
Dropping the unit-quaternion normalization `a² + ∑ v_i² = 1` in
`su2AdjointDiff_exactNormSq_and_opNorm` must be refused.
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged2

open Matrix Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

theorem forged2_drop_unit_quaternion_norm
    (a : ℝ) (v : Fin 3 → ℝ) (hbad : a ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ 2)
    (x : Fin 3 → ℝ) :
    (su2AdjointRotMatrix a v *ᵥ x) 0 ^ 2 + (su2AdjointRotMatrix a v *ᵥ x) 1 ^ 2 +
      (su2AdjointRotMatrix a v *ᵥ x) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  (su2AdjointDiff_exactNormSq_and_opNorm a v hbad).1 x

end Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged2
