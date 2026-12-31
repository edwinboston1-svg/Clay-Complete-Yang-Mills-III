import Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

set_option autoImplicit false

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

namespace Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

/-- **Forged3:** Weakens `0 < τ` to `0 ≤ τ` in
    `flow_minGradSq_decay_vs_criticalBasin_action_floor` on `linkHaar4D SU2Group (cube4 2)`. -/
theorem forged3_zero_flow_time
    {s g : ℝ → ℝ} {τ s_star : ℝ}
    (hτ_weak : 0 ≤ τ) (hs_tau : 0 ≤ s τ) (hg_cont : Continuous g)
    (hds : ∀ σ : ℝ, HasDerivAt s (-g σ) σ)
    (B_star : Set (Link4D (cube4 2) → SU2Group)) (hB : MeasurableSet B_star)
    (S_tau : (Link4D (cube4 2) → SU2Group) → ℝ)
    (hS_int : Integrable S_tau (linkHaar4D SU2Group (cube4 2)))
    (hS_nn : ∀ ω, 0 ≤ S_tau ω) (hbasin : ∀ ω ∈ B_star, s_star ≤ S_tau ω) :
    (∃ σ ∈ Set.Icc 0 τ, g σ ≤ s 0 / τ) ∧
    (linkHaar4D SU2Group (cube4 2) B_star).toReal * s_star ≤
      ∫ ω, S_tau ω ∂(linkHaar4D SU2Group (cube4 2)) :=
  flow_minGradSq_decay_vs_criticalBasin_action_floor (linkHaar4D SU2Group (cube4 2))
    (s := s) (g := g) (τ := τ) (s_star := s_star)
    hτ_weak hs_tau hg_cont hds B_star hB S_tau hS_int hS_nn hbasin

end Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D
