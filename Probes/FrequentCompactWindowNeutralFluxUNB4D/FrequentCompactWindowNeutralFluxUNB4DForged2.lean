/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# Forged Control 2: Sublevel Bar `1 / 75` Bent to `1` in `FCWN1c`

Countermodel: on an analytic capped profile saturating at `1 / 2 > 1 / 80` (`¬ UnboundedCold`),
`defect ≤ 1` holds everywhere for `δ k = 1`, yet `lastColdOf` remains bounded.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged2

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

theorem forged2_divergent_steps_at_bar_one
    (hstep_bad : ∀ B : ℝ, 0 < B →
      ∃ (J : Set ℕ) (δ : ℕ → ℝ),
        (∀ k ∈ J,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) < B →
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) + δ k)
            (2 ^ k * 2) ≤ 1) ∧
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop atTop) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_divergent_steps SU2Group su2IsCompactConnectedSimpleLieGroup
    two_pos (fun {B} hB ↦ hstep_bad B hB)

end Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged2
