/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

/-!
# Negative Control 1 (`Forged1`) for `SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`

Bends the load-bearing `swapDefect4D ≤ 1 / 75` sublevel hypothesis in `SBUC2`
(`defectSlope_le_of_middleHalfSlab_var_and_cutProj_var` on `SU2Group`, whose unbent copy
`unbent_forged1_middleHalfSlab_cutProj_slope` compiles in `Probe.lean`) to `≤ 1` (`exp(1) > 2`).
Must be rejected by Lean's kernel (`LEAN_RC ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

theorem forged1_middleHalfSlab_cutProj_slope_wide_sublevel
    {β : ℝ} {m : ℕ} [NeZero (m + 1)] (hm : 0 < m)
    (hβ : 0 ≤ β)
    (hsub_bad : swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (m + 1) ≤ 1) :
    defectSlope (G := SU2Group)
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (m + 1) ≤
      32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
        Real.sqrt (ymVar4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) *
        Real.sqrt (ymVar4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m)) :=
  ((defectSlope_le_of_middleHalfSlab_var_and_cutProj_var
    (continuous_charPlaq SU2Group su2FundRep) hm).2 hβ hsub_bad).1

end Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DForged1
