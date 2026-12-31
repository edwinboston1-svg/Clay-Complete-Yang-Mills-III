/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

/-!
# Negative Control 3 (`Forged3`) for `SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`

Bends the open susceptibility × cut-variance hypothesis in `SBUC3a.2`
(`unboundedCold_of_compact_ceiling_middleSlab_cutCov` on `SU2Group`, whose unbent copy
`unbent_forged3_susceptibility_cutVar_sublevel_unb` compiles in `Probe.lean`) by narrowing the
sublevel band `swapDefect4D ≤ 1 / 75` to `≤ 1 / 90`. Must be rejected (`LEAN_RC ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.Psychrotes
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

theorem forged3_susceptibility_cutVar_narrow_sublevel_unb
    {M : ℕ} (hM2 : 2 ≤ M)
    (hsusc_cut_bad : ∀ {B : ℝ}, 0 < B → ∃ (χ_B C_cut : ℝ), 0 < χ_B ∧ 0 < C_cut ∧
      ∀ (k m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
        m + 1 = 2 ^ k * M →
        ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
          β ≤ B →
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (2 ^ k * M) ≤ 1 / 90 →
          ymVar4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) ≤
            χ_B / ((2 ^ k * M : ℕ) : ℝ) ^ 4 ∧
          ymVar4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (spaceSides m) m) ≤
            C_cut * ((k : ℝ) + 1) ^ 2 /
              (1024 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_of_compact_ceiling_middleSlab_cutCov
    su2IsCompactConnectedSimpleLieGroup hM2).2 (fun {B} hB ↦ hsusc_cut_bad (B := B) hB)

end Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DForged3
