/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

/-!
# Negative Control 4 (`Forged4`) for `SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`

Bends the open divergent reciprocal series `atTop` in `SBUC3a.1`
(`unboundedCold_of_compact_ceiling_middleSlab_cutCov` on `#P1 SU3Group`, whose unbent copy
`unbent_forged4_sideAfterCeiling_divergent_sum_unb` compiles in `Probe.lean`) to convergence to
`𝓝 0`. Must be rejected (`LEAN_RC ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DForged4

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold Aperanton.Psychrotes
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

theorem forged4_sideAfterCeiling_convergent_sum_unb
    {M : ℕ} (hM2 : 2 ≤ M)
    (hgen_bad : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ,
            lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (2 ^ k * M) ≤ 1 / 75 →
            ymVar4D SU3Group
                su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (condExpCut SU3Group
                  su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m
                  (middleHalfSlabAvgPlaq SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) *
              ymVar4D SU3Group
                su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop (𝓝 0)) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_of_compact_ceiling_middleSlab_cutCov
    su3IsCompactConnectedSimpleLieGroup hM2).1 (fun {B} hB ↦ hgen_bad (B := B) hB)

end Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DForged4
