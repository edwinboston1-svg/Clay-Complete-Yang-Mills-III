/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# Forged Control 4: Divergent Sum `atTop` Bent to Bounded Limit `𝓝 1` in `FCWN3b`

Countermodel: steps `δ k = 2 ^ (-(k + 1))` have partial sums converging to `1` (`𝓝 1`), advancing
`lastColdOf` by at most `1` rather than sending `lastColdOf → +∞`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged4

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

theorem forged4_su2_summable_steps
    (hsteps_bad : ∀ B : ℝ, 0 < B →
      ∃ (J : Set ℕ) (δ : ℕ → ℝ),
        (∀ k ∈ J, 0 ≤ δ k) ∧
        (∀ k ∈ J, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) < B →
          su2NeutralDefect
              (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) + δ k)
              (2 ^ k * 2) ≤ 19 / 1500 ∧
            su2FluxHalf
              (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) + δ k)
              (2 ^ k * 2) ≤ 1 / 3000) ∧
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator δ j) atTop (𝓝 1)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  su2_unboundedCold_of_compact_ceiling_neutral_and_flux_steps 2 (fun {B} hB ↦ hsteps_bad B hB)

end Aperanton.FrequentCompactWindowNeutralFluxUNB4DForged4
