/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

set_option autoImplicit false

namespace Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

/-- Forged1 (lattice-measure control): weakens `0 < a` to `0 ≤ a` (`ha_bad`) on `latticeSchwinger`
    of `SU2Group` (`F_sc : FaithfulGaugeCarrier SU2Group 2`) in
    `siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq`. Must fail with `LEAN_RC=1` and
    `0` `?m`. -/
theorem forged_signedPerm4_schwinger_zero_spacing
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {a : ℝ} (ha_bad : 0 ≤ a)
    (g : SignedPerm4) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    latticeSchwinger F_sc.wilsonPlaq 1 (cube4 4) a
        (faithfulRescaledCubeField F_sc 1 1 (cube4 4)) 2 (schwartzO4N 2 (toOrthogonal g) F) =
      latticeSchwinger F_sc.wilsonPlaq 1 (cube4 4) a
        (faithfulRescaledCubeField F_sc 1 1 (cube4 4)) 2 F := by
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  have hf := @siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq SU2Group _ _ _ _ _ _ _ _ 4
    inferInstance F_sc.wilsonPlaq hc_conj hc_inv 1 a
  have hf1 := fun h ↦ (hf h
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)).2.2.2 F_sc 1 g 2 F
  exact hf1 ha_bad

end Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged1
