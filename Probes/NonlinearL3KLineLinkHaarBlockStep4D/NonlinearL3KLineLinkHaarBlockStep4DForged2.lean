/-
Forged control 2 of the module NonlinearL3KLineLinkHaarBlockStep4D (the dressed-blocked page,
section 100). Written 2026-11-30.
It must be refused by one type mismatch at the bent hypothesis `hθ_bad`.
-/
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

set_option autoImplicit false

namespace Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

/-- The exponent is only known to satisfy `-1 ≤ θ`, where
    `klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D` asks `0 ≤ θ`. -/
theorem forged2_theta_lower_bound_weakened_su3
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) {θ K_lf : ℝ} (hθ_bad : -1 ≤ θ) (V : Link4D M → SUNGroup 3)
    (hmom : ∀ p : Plaquette4D N,
      ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N
        (fun U' ↦ Real.exp (θ * (((3 : ℕ) : ℝ) -
          charPlaq (SUNGroup 3) (sunFundRep 3) (plaquetteHolonomy4D U' p)))) ≤ K_lf) :
    (∫ V' : Link4D M → SUNGroup 3,
      klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3) (N := N) β a ε V'
        ∂(linkHaar4D (SUNGroup 3) M)) /
      wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * K_lf * Real.exp (-(θ * ε)) :=
  (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D (SUNGroup 3) (sunFundRep 3)
    (N := N) (M := M) β a ε (θ := θ) (K_lf := K_lf) hθ_bad hmom V).2.2.2.2.2.2

end Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D
