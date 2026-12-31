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

/-- Forged probe 3: weakens `0 < Z_gauss^{sf}` to `0 ≤ Z_gauss^{sf}` in
    `klineNonlinearSaddleLogRatio_sandwich_linkHaar4D` on `SUNGroup 3`.
    Must fail with 1 error and `0 ?m`. -/
theorem forged3_weakens_zg_pos_su3
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → SUNGroup 3)
    (W_gauss : (Link4D N → SUNGroup 3) → ℝ) (hW_cont : Continuous W_gauss)
    (hW_pos : ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) (N := N) ε, 0 < W_gauss U)
    (hZg_bad : 0 ≤ ∫ U in klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) (N := N) ε,
      W_gauss U ∂(linkHaar4D (SUNGroup 3) N))
    {η_sf : ℝ}
    (hrem : ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) (N := N) ε,
      |Real.log ((wilsonBoltzmann4D (charPlaq (SUNGroup 3) (sunFundRep 3)) β U *
        klineGlobalBlockKer4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) a U V) /
          W_gauss U)| ≤ η_sf) :
    0 < klineSmallFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3) (N := N) β a ε V :=
  let f : (0 < ∫ U in klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) (N := N) ε,
      W_gauss U ∂(linkHaar4D (SUNGroup 3) N)) →
      0 < klineSmallFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3) (N := N) β a ε V :=
    fun hZg ↦ (klineNonlinearSaddleLogRatio_sandwich_linkHaar4D (SUNGroup 3) (sunFundRep 3)
      (N := N) (M := M) β a ε V W_gauss hW_cont hW_pos hZg (η_sf := η_sf) hrem).1
  f hZg_bad

end Aperanton.Probes.NonlinearL3KLineLinkHaarBlockStep4D
