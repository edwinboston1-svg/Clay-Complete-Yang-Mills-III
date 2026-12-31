/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D

/-!
# Forged Control 2 for `Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D`

Weakens `J_B.Infinite` to `J_B.Nonempty` in `VTAC3b`
(`unboundedCold_of_compact_ceiling_frequent_virialTraceShift`) on `SU2Group` (a single doubling
`J_B = {0}` has finite sum `1 / (1200 * C_B)` and cannot force `lastColdOf → +∞`).
-/

set_option autoImplicit false

namespace Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4DForged2

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D

noncomputable section

theorem forged2_finite_doubling_set
    {M : ℕ} (hM : 0 < M)
    (hfreq : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (C_B : ℝ),
        J_B.Nonempty ∧ 0 < C_B ∧
        ∀ k ∈ J_B, ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
          swapDefect4D SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          virialTraceShiftDensity SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_frequent_virialTraceShift SU2Group
    su2IsCompactConnectedSimpleLieGroup hM (fun {B} hB ↦ hfreq hB)

end

end Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4DForged2
