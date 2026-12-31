/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# Forged Control 1: `¬ UnboundedCold` Flipped to `UnboundedCold` in `FCWN1b`

Countermodel: when `UnboundedCold` holds, `lastColdOf G L (2 ^ k * M) → +∞`, so no finite `B` can
bound `lastColdOf G L (2 ^ k * M) < B` for all `k : ℕ`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

theorem forged1_strict_upper_under_unboundedCold
    (hunb_bad : UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ k : ℕ, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) < B :=
  exists_pos_strict_upper_of_not_unboundedCold SU2Group su2IsCompactConnectedSimpleLieGroup
    two_pos hunb_bad

end Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged1
