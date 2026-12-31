/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

/-!
# Control `Forged1` for `Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D`

Bends the lattice-measure continuity hypothesis `hO : Continuous O` in
`mcFullyCenteredRenormTower_stress_trace_div_and_aniso_response` (`MCTA3a`) on `SU2Group`,
`cube4 4` (`β = 2`) to `hO_bad : ∃ U, O U = 0`. Dominated differentiation of the Haar-Wilson
expectation `anisoWilsonExpect4D` requires `O` to be continuous on the compact link configuration
space; Lean must refuse `hO_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged1

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ContinuumO4Restoration4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

theorem forged1_discontinuous_probe_in_mcta3a_on_su2
    (base : CurvatureRenormTower4D)
    (O : (Link4D (cube4 4) → SU2Group) → ℝ)
    (hO_bad : ∃ U : Link4D (cube4 4) → SU2Group, O U = 0) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let N_lat : ℕ → ℕ := fun _ ↦ 4
    let β_lat : ℕ → ℝ := fun _ ↦ 2
    let φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ :=
      fun _ x U ↦ plaqCubeCellField L2.carrier.wilsonPlaq x U
    let P_ctr := mcFullyCenteredRenormTower4D L2.carrier N_lat β_lat base
    HasDerivAt
      (fun ξ : ℝ ↦ P_ctr.Z_2pp_diag 0 *
        anisoWilsonExpect4D SU2Group L2.carrier.wilsonPlaq (2 + ξ) (2 - ξ) (cube4 4) O)
      (2 * L2.carrier.wilsonPlaq 1 *
        (ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
          (fun U ↦ (∑ x : Site4D (cube4 4),
            latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_ctr
              (embedTag4D (.stress2pp 0 0)) 0 x U) * O U) -
         (1 / 4 : ℝ) * P_ctr.Z_trace_mix 0 *
           ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
             (fun U ↦ (∑ x : Site4D (cube4 4), φ_0pp 0 x U) * O U)))
      0 :=
  (@mcFullyCenteredRenormTower_stress_trace_div_and_aniso_response SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
    su2IsCompactConnectedSimpleLieGroup.carrier
    su2IsCompactConnectedSimpleLieGroup.carrier.rep
    (fun _ ↦ 4) (fun _ ↦ inferInstance) (fun _ ↦ 2) base
    (fun _ x U ↦ plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x U)
    (fun _ x ↦ continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq x)
    0 2 (1 / 4) O hO_bad).2.2

end Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged1
