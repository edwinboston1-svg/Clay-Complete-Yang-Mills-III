import Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

namespace Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

/-- **Forged1 (lattice-measure control on `linkHaar4D SU2Group (cube4 2)`):**
    Weakens `0 < ∫ (O ω)^2` to `0 ≤ ∫ (O ω)^2` in
    `cramerRao_uvOrthogonal_estimator_leaves_bare_contact_wall`. Must be rejected. -/
theorem forged1_zero_var_su2_linkHaar4D
    (H J_IR J_UV O : (Link4D (cube4 2) → SU2Group) → ℝ) {κ B_IR B_UV B_O : ℝ}
    (hIR_m : AEStronglyMeasurable J_IR (linkHaar4D SU2Group (cube4 2)))
    (hUV_m : AEStronglyMeasurable J_UV (linkHaar4D SU2Group (cube4 2)))
    (hO_m : AEStronglyMeasurable O (linkHaar4D SU2Group (cube4 2)))
    (hIR_b : ∀ ω, |J_IR ω| ≤ B_IR) (hUV_b : ∀ ω, |J_UV ω| ≤ B_UV) (hO_b : ∀ ω, |O ω| ≤ B_O)
    (hH_decomp : ∫ ω, H ω ∂(linkHaar4D SU2Group (cube4 2)) =
      κ + ∫ ω, (J_IR ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)) +
        ∫ ω, (J_UV ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)))
    (hO2_weak : 0 ≤ ∫ ω, (O ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)))
    (hUV_orth : ∫ ω, J_UV ω * O ω ∂(linkHaar4D SU2Group (cube4 2)) = 0) :
    κ + ∫ ω, (J_UV ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)) ≤
      ∫ ω, H ω ∂(linkHaar4D SU2Group (cube4 2)) -
        (∫ ω, (J_IR ω + J_UV ω) * O ω ∂(linkHaar4D SU2Group (cube4 2))) ^ 2 /
          (∫ ω, (O ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2))) :=
  cramerRao_uvOrthogonal_estimator_leaves_bare_contact_wall
    (linkHaar4D SU2Group (cube4 2)) H J_IR J_UV O hIR_m hUV_m hO_m hIR_b hUV_b hO_b
    hH_decomp hO2_weak hUV_orth

end Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D
