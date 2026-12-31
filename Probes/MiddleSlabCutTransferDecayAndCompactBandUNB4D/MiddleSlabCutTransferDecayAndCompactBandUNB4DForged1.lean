/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

/-!
# Negative Control 1 (`Forged1`) for `MiddleSlabCutTransferDecayAndCompactBandUNB4D`

Bends the strict positive two-slice transfer rate `0 < γ_B` in `MSCT3b`
(`unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap` on `SU3Group`, whose unbent
copy `msct_unbent_forged1_twoSlice_transfer_gap_unb` compiles in `Probe.lean`) to `0 ≤ γ_B`
(allowing `γ_B = 0`, `exp(-2 * γ_B) = 1`). Must be rejected by Lean's kernel (`LEAN_RC ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DForged1

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D
open Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

theorem msct_forged1_twoSlice_transfer_zero_gap_unb
    {M : ℕ} (hM9 : 9 ≤ M)
    (hgap_bad : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (γ_B C_sw : ℝ),
        J_B.Infinite ∧ 0 ≤ γ_B ∧ 0 < C_sw ∧
        ∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU3Group
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU3Group
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                Real.exp (-2 * γ_B) *
                  ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (cons4 (m + 1) (spaceSides m))
                    (condExpCollarDepth SU3Group
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                      (spaceSides m) m (r + 1)
                      (middleHalfSlabAvgPlaq SU3Group
                        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap
    su3IsCompactConnectedSimpleLieGroup hM9 (fun {B} hB ↦ hgap_bad (B := B) hB)).1

end Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DForged1
