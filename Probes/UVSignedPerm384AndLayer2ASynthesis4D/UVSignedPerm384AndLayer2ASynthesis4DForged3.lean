/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

set_option autoImplicit false

namespace Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

/-- Forged3 (lattice-measure control): weakens `2 ≤ L` to `1 ≤ L` (`hL_bad`) on `SU2Group` link
    configurations `Link4D (cube4 L) → SU2Group` in
    `corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils`. Must fail
    with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_corner_breaks_cellRefl0_side_one
    {L : ℕ} (hL_bad : 1 ≤ L) (x : Site4D (cube4 L)) :
    ∃ U : Link4D (cube4 L) → SU2Group,
      plaqSiteField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (cellRefl0 x) U ≠
        plaqSiteField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x
          (reflLinkConfig0 U) := by
  have hf := corner_cellRefl0_breaks_vs_cubeCell_signedPerm384_and_quartic_anisotropy_foils.1
    (L := L)
  have hf1 := fun h ↦ hf h x
  exact hf1 hL_bad

end Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged3
