import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

namespace Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D

/-- **Forged4:** Weakens `2 ≤ N ρ` to `1 ≤ N ρ` in `su2_exp_plaquette_deficit_le_exp50_4D`,
    where `N ρ = 1` collapses the opposite 3-cube face `x + e_ρ` back onto `p`.
    Must be rejected by the typechecker. -/
theorem forged4_cube_face_collapse {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ_weak : 1 ≤ N ρ)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ Real.exp (θ * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤
      Real.exp 50 :=
  su2_exp_plaquette_deficit_le_exp50_4D p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ_weak hβ hθ0 hθβ

end Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D
