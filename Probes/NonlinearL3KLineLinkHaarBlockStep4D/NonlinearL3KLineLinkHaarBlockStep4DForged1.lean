/-
Forged control 1 of the module NonlinearL3KLineLinkHaarBlockStep4D (the dressed-blocked page,
section 100). Written 2026-11-30. The control on the lattice measure.
It must be refused by one type mismatch at the bent hypothesis `hmom_bad`.
-/
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

set_option autoImplicit false

namespace Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

/-- The one-plaquette exponential moment under `ymExpect4D` is bounded only by `K_lf + 1`,
    where `klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D` asks `K_lf`. -/
theorem forged1_moment_bound_weakened_su3
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) {θ K_lf : ℝ} (hθ : 0 ≤ θ) (V : Link4D M → SUNGroup 3)
    (hmom_bad : ∀ p : Plaquette4D N,
      ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N
        (fun U' ↦ Real.exp (θ * (((3 : ℕ) : ℝ) -
          charPlaq (SUNGroup 3) (sunFundRep 3) (plaquetteHolonomy4D U' p)))) ≤ K_lf + 1) :
    (∫ V' : Link4D M → SUNGroup 3,
      klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3) (N := N) β a ε V'
        ∂(linkHaar4D (SUNGroup 3) M)) /
      wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * K_lf * Real.exp (-(θ * ε)) :=
  (klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D (SUNGroup 3) (sunFundRep 3)
    (N := N) (M := M) β a ε (θ := θ) (K_lf := K_lf) hθ hmom_bad V).2.2.2.2.2.2

end Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D
