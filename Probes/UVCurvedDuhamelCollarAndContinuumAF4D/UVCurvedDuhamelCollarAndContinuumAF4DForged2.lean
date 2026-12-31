/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged2

open MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-- Forged2 (lattice-measure control): weakens `1 ≤ r` to `0 ≤ r` (`hr_bad`, permitting `r = 0`
    where `plaqCubeCellField 0` touches exterior shifted links!) on `SU2Group` `ballCondExpect` in
    `ballCondExpect_sub_eq_intervalIntegral_collarCov`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_ballCondExpect_radius_zero
    {r : ℕ} (hr_bad : 0 ≤ r)
    (W₀ W₁ : Link4D (cube4 8) → SU2Group) :
    duhamelCollarExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        1 8 r 0 (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0)
        W₀ W₁ 0 =
      ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        1 8 r 0 (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0)
        W₀ := by
  have hf := @ballCondExpect_sub_eq_intervalIntegral_collarCov SU2Group _ _ _ _ _ _ _ _
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 1 8 r inferInstance
  have hf1 := fun h ↦ (hf h 0
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0)
    (fun U₁ U₂ hloc ↦ plaqCubeCellField_local
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 U₁ U₂ hloc) W₀ W₁).1
  exact hf1 hr_bad

end Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged2
