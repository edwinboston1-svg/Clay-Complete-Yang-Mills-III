/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedSaddleCompositeOpRG4D

set_option autoImplicit false

namespace Aperanton.UVCurvedSaddleCompositeOpRG4DForged1

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedSaddleCompositeOpRG4D

/-- Forged1 (lattice-measure control): drops fine gauge-invariance `hF_ginv` on `pyrCondExpect` /
    `iterTrajExpect` of `SU2Group` (`hF_bad` only checks `g_top = 1`) in
    `iterTrajExpect_pyrCondExpect_absPow_gauge_inv`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_pyrCondExpect_non_gauge_invariant_obs
    {F_obs : (Link4D (scaleBox4D 1 (cube4 2)) → SU2Group) → ℝ}
    (hF_cont : Continuous F_obs)
    (hF_bad : ∀ U : Link4D (scaleBox4D 1 (cube4 2)) → SU2Group,
      F_obs (gaugeTransform4D 1 U) = F_obs U)
    (g : Site4D (cube4 2) → SU2Group) (V : Link4D (cube4 2) → SU2Group) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    iterTrajExpect SU2Group s (fun _ ↦ 8) 1 (cube4 2) 1 (gaugeTransform4D g V)
        (fun ω ↦ |pyrCondExpect SU2Group s (fun _ ↦ 8) 1 2 1 1 0 F_obs
          (gaugeTransform4D g V) ω| ^ 2) =
      iterTrajExpect SU2Group s (fun _ ↦ 8) 1 (cube4 2) 1 V
        (fun ω ↦ |pyrCondExpect SU2Group s (fun _ ↦ 8) 1 2 1 1 0 F_obs V ω| ^ 2) := by
  have hf := @iterTrajExpect_pyrCondExpect_absPow_gauge_inv SU2Group _ _ _ _ _ _ _ _
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_conj
    (fun _ ↦ 8) 1 2 1 1 2 inferInstance 0 F_obs hF_cont
  exact (hf hF_bad g V).2

end Aperanton.UVCurvedSaddleCompositeOpRG4DForged1
