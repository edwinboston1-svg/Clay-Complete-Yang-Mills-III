/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

/-!
# Negative Control 2 (`Forged2`) for `MiddleSlabCutTransferDecayAndCompactBandUNB4D`

Bends the 4D volume power `((2 ^ k * M : ℕ) : ℝ) ^ 4` in `MSCT3a`
(`unboundedCold_of_compact_ceiling_collarTransfer_prod` on `SU2Group`, whose unbent copy
`msct_unbent_forged2_collarTransfer_prod_power_unb` compiles in `Probe.lean`) to `^ 3`.
Must be rejected by Lean's kernel (`LEAN_RC ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DForged2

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

theorem msct_forged2_collarTransfer_prod_wrong_power_unb
    {M : ℕ} (hM8 : 8 ≤ M)
    (htrans_bad : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B ρ_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k ∧ 0 ≤ ρ_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                ρ_B k * ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m (r + 1)
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            (ρ_B k) ^ (m / 4 - 1) *
                ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (middleHalfSlabAvgPlaq SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) *
                ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 3)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_collarTransfer_prod
    su2IsCompactConnectedSimpleLieGroup hM8 (fun {B} hB ↦ htrans_bad (B := B) hB)

end Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DForged2
