import Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

set_option autoImplicit false

open Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

namespace Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

/-- **Forged4:** Weakens unit-axis normalization `n₁^2 + n₂^2 + n₃^2 = 1` to `≤ 1` in
    `su2_roughWall_orthogonalPolyakov_commutator_floor`. Must be rejected. -/
theorem forged4_subunit_axis
    {n₁ n₂ n₃ : ℝ} (hn_weak : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 ≤ 1) (t : ℝ) :
    4 * (Real.sin t) ^ 2 ≤
      quatDiffSq4 (quatConj4 (Real.cos t) (Real.sin t * n₁) (Real.sin t * n₂) (Real.sin t * n₃)
        0 1 0 0) (0, 1, 0, 0) +
      quatDiffSq4 (quatConj4 (Real.cos t) (Real.sin t * n₁) (Real.sin t * n₂) (Real.sin t * n₃)
        0 0 1 0) (0, 0, 1, 0) :=
  (su2_roughWall_orthogonalPolyakov_commutator_floor
    (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hn_weak t).2.1

end Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D
