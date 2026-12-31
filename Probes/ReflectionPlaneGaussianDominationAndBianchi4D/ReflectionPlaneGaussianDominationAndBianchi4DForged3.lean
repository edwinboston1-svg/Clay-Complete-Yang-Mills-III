import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

namespace Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D

/-- **Forged3:** Weakens `0 < β` to `0 ≤ β` in `su2_plaquette_deficit_mean_le_two_4D`.
    Must be rejected by the typechecker. -/
theorem forged3_beta_nonpos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {p : Plaquette4D N} (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ_weak : 0 ≤ β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) ≤ 2 :=
  su2_plaquette_deficit_mean_le_two_4D μ₀ hp_axis hN hm (β := β) hβ_weak

end Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D
