/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# Forged Control 3: Half-Box Flux Ceiling `1 / 3000` Bent to `8` in `FCWN2b`

Countermodel: on `SU2Group`, `su2FluxHalf ≤ 8` holds at every coupling (`CB5`), which does not force
`swapDefect4D ≤ 1 / 75` or advance `lastColdOf` when `su2FluxBracket` exceeds `1 / 1500`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

theorem forged3_step_with_flux_eight {δ : ℝ}
    (hb_nn : 0 ≤ lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ)
    (hneut : neutralStepDefect SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ) 2 su2Twist ≤ 19 / 1500)
    (hflux_bad : fluxSum SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ) (boxHalf4D 2) su2Twist ≤ 8) :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ) 2 ≤ 1 / 75 ∧
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 * 2) :=
  lastColdOf_step_of_target_neutral_and_flux SU2Group su2IsCompactConnectedSimpleLieGroup
    su2Twist su2Twist_zero su2Twist_add su2Twist_mem_center hb_nn hneut hflux_bad

end Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged3
