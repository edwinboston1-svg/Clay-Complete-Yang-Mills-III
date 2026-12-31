/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

set_option autoImplicit false

namespace Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged2

open Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

/-- Forged2 (lattice-measure / `SU2Group` control): weakens tracelessness `Matrix.trace (ξ 0) = 0`
    to `(ξ 0)ᴴ = -(ξ 0)` (`hskew_bad`, allowing non-zero `u(2)` center `i * I_2`!) on
    `su2TwistEaterCfg 2` in `su2_abelian_zero_mode_vs_twistEater_trivial_kernel_foils`. Must fail
    with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_twistEater_without_traceless
    (ξ : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew_bad : (ξ 0)ᴴ = -(ξ 0))
    (hlap : orbitCovLap4D su2FundRep (su2TwistEaterCfg 2) ξ = 0) :
    ξ = 0 := by
  have hf := (su2_abelian_zero_mode_vs_twistEater_trivial_kernel_foils 2).2.2.2 ξ
  have hf1 := fun h ↦ hf h hlap
  exact hf1 hskew_bad

end Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged2
