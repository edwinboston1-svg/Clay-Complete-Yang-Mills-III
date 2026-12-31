/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

/-!
# Negative Control 3 (`Forged3`) for `MiddleSlabCutTransferDecayAndCompactBandUNB4D`

Narrows the sublevel coverage band `swapDefect4D ≤ 1 / 75` in `MSCT3b`
(`unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap` on `SU2Group`, whose unbent
copy `msct_unbent_forged3_twoSlice_transfer_sublevel_unb` compiles in `Probe.lean`) to `≤ 1 / 90`,
leaving `(1 / 90, 1 / 75]` uncovered. Must be rejected by Lean's kernel (`LEAN_RC ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DForged3

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D
open Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

theorem msct_forged3_twoSlice_transfer_narrow_sublevel_unb
    {M : ℕ} (hM9 : 9 ≤ M)
    (hgap_bad : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (γ_B C_sw : ℝ),
        J_B.Infinite ∧ 0 < γ_B ∧ 0 < C_sw ∧
        ∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 90 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                Real.exp (-2 * γ_B) *
                  ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (cons4 (m + 1) (spaceSides m))
                    (condExpCollarDepth SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                      (spaceSides m) m (r + 1)
                      (middleHalfSlabAvgPlaq SU2Group
                        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8) :
    UnboundedCold (swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap
    su2IsCompactConnectedSimpleLieGroup hM9 (fun {B} hB ↦ hgap_bad (B := B) hB)).1

end Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DForged3
