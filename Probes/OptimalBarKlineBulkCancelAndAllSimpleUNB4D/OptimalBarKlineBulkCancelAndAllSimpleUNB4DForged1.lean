/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

/-!
# Forged Control 1: Slack `2 * δ_half + δ_full ≤ 7 / 720` Bent to `≤ 1 / 10` in `OBKB2a`

Countermodel: at `swapDefect4D β_eff L = 1 / 80 = 0.0125` and `2 * δ_half + δ_full = 1 / 10 = 0.1`,
the transferred defect `0.1125 > 1 / 45` exceeds the contraction basin of `F_4d_opt`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

theorem forged_oversized_slack_fortyEight_cold
    (R : ContUnitaryRep SU2Group 2)
    {β β_eff : ℝ} (hβ : 0 ≤ β) (hβ_eff : 0 ≤ β_eff)
    (a c_bulk δ_half δ_full : ℝ) (L : ℕ) [NeZero L]
    (hcold_eff : swapDefect4D SU2Group (charPlaq SU2Group R) β_eff L ≤ 1 / 80)
    (hslack_bent : 2 * δ_half + δ_full ≤ 1 / 10)
    (h_half :
      (∫ V : Link4D (boxHalf4D L) → SU2Group,
        klineBlockedEffBoltzmann4D SU2Group (N := boxHalf4D (3 * L)) (charPlaq SU2Group R) β a V
          ∂(linkHaar4D SU2Group (boxHalf4D L))) ≤
        Real.exp (8 * (L : ℝ) ^ 4 * c_bulk + δ_half) *
          wilsonPartition4D SU2Group (charPlaq SU2Group R) β_eff (boxHalf4D L))
    (h_full :
      Real.exp (16 * (L : ℝ) ^ 4 * c_bulk - δ_full) *
          wilsonPartition4D SU2Group (charPlaq SU2Group R) β_eff (boxFull4D L) ≤
        ∫ V : Link4D (boxFull4D L) → SU2Group,
          klineBlockedEffBoltzmann4D SU2Group (N := boxFull4D (3 * L)) (charPlaq SU2Group R) β a V
            ∂(linkHaar4D SU2Group (boxFull4D L))) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β (3 * L) ≤ 1 / 45 ∧
    swapDefect4D SU2Group (charPlaq SU2Group R) β (48 * L) ≤ 1 / 80 :=
  @kline_fortyEight_step_cold_of_slack_seven_sevenTwentieths SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β β_eff hβ hβ_eff a c_bulk δ_half δ_full L inferInstance hcold_eff hslack_bent h_half h_full

end Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DForged1
