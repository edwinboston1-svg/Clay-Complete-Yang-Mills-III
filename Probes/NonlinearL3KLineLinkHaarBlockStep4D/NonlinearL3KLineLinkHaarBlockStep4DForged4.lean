/-
Forged control 4 of the module NonlinearL3KLineLinkHaarBlockStep4D (the dressed-blocked page,
section 100). Written 2026-11-30.
It must be refused by one type mismatch at the bent hypothesis `hNM_bad`.
-/
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

set_option autoImplicit false

namespace Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open MeasureTheory

/-- The fine lattice is only twice the coarse one, where
    `klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D` asks three times. -/
theorem forged4_side_factor_two_su2
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hNM_bad : ∀ μ, N μ = 2 * M μ)
    (β a : ℝ) (g_c : Site4D M → SUNGroup 2) (U : Link4D N → SUNGroup 2)
    (V : Link4D M → SUNGroup 2) :
    ∫ V' : Link4D M → SUNGroup 2,
      klineBlockedEffBoltzmann4D (SUNGroup 2) (N := N)
        (charPlaq (SUNGroup 2) (sunFundRep 2)) β a V'
        ∂(linkHaar4D (SUNGroup 2) M) =
      wilsonPartition4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β N :=
  (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D (SUNGroup 2)
    (N := N) (M := M) hNM_bad
    (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
    (charPlaq_conj (SUNGroup 2) (sunFundRep 2))
    (charPlaq_inv (SUNGroup 2) (sunFundRep 2)) β a g_c U V).2.2.2.2.1

end Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D
