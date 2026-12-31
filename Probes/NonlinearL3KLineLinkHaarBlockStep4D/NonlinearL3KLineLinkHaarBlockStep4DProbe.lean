/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

set_option autoImplicit false

namespace Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open MeasureTheory

/-- Positive probe 1 (`KLNL1` + `KLNL2` on `SUNGroup 3` `linkHaar4D`). -/
theorem probe_klnl_global_and_tail_su3
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hNM : ∀ μ, N μ = 3 * M μ)
    (β a ε : ℝ) {θ K_lf : ℝ} (hθ : 0 ≤ θ)
    (g_c : Site4D M → SUNGroup 3) (U : Link4D N → SUNGroup 3) (V : Link4D M → SUNGroup 3)
    (hmom : ∀ p : Plaquette4D N,
      ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N
        (fun U' ↦ Real.exp (θ * ((3 : ℝ) -
          charPlaq (SUNGroup 3) (sunFundRep 3) (plaquetteHolonomy4D U' p)))) ≤ K_lf) :
    (∫ V' : Link4D M → SUNGroup 3,
      klineBlockedEffBoltzmann4D (SUNGroup 3) (N := N)
        (charPlaq (SUNGroup 3) (sunFundRep 3)) β a V'
        ∂(linkHaar4D (SUNGroup 3) M) =
      wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N) ∧
    klineBlockedEffBoltzmann4D (SUNGroup 3) (N := N)
      (charPlaq (SUNGroup 3) (sunFundRep 3)) β a (gaugeTransform4D g_c V) =
    klineBlockedEffBoltzmann4D (SUNGroup 3) (N := N)
      (charPlaq (SUNGroup 3) (sunFundRep 3)) β a V ∧
    (∫ V' : Link4D M → SUNGroup 3,
      klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3) (N := N) β a ε V'
        ∂(linkHaar4D (SUNGroup 3) M)) /
      wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * K_lf * Real.exp (-(θ * ε)) :=
  let h1 := klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D (SUNGroup 3) hNM
    (continuous_charPlaq (SUNGroup 3) (sunFundRep 3))
    (charPlaq_conj (SUNGroup 3) (sunFundRep 3))
    (charPlaq_inv (SUNGroup 3) (sunFundRep 3)) β a g_c U V
  let h2 := klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D (SUNGroup 3)
    (sunFundRep 3) β a ε hθ (fun p ↦ by simp only [Nat.cast_ofNat]; exact hmom p) V
  ⟨h1.2.2.2.2.1, h1.2.2.2.2.2, h2.2.2.2.2.2.2⟩

/-- Positive probe 2 (`KLNL3` non-perturbative saddle log-ratio sandwich on `SUNGroup 2`). -/
theorem probe_klnl_saddle_sandwich_su2
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → SUNGroup 2)
    (W_gauss : (Link4D N → SUNGroup 2) → ℝ) (hW_cont : Continuous W_gauss)
    (hW_pos : ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) (N := N) ε, 0 < W_gauss U)
    (hZg_pos : 0 < ∫ U in klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) (N := N) ε,
      W_gauss U ∂(linkHaar4D (SUNGroup 2) N))
    {η_sf : ℝ}
    (hrem : ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) (N := N) ε,
      |Real.log ((wilsonBoltzmann4D (charPlaq (SUNGroup 2) (sunFundRep 2)) β U *
        klineGlobalBlockKer4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) a U V) /
          W_gauss U)| ≤ η_sf) :
    Real.log (∫ U in klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) (N := N) ε,
      W_gauss U ∂(linkHaar4D (SUNGroup 2) N)) - η_sf ≤
      Real.log (klineBlockedEffBoltzmann4D (SUNGroup 2) (N := N)
        (charPlaq (SUNGroup 2) (sunFundRep 2)) β a V) :=
  (klineNonlinearSaddleLogRatio_sandwich_linkHaar4D (SUNGroup 2) (sunFundRep 2)
    β a ε V W_gauss hW_cont hW_pos hZg_pos hrem).2.2.1

end Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D
