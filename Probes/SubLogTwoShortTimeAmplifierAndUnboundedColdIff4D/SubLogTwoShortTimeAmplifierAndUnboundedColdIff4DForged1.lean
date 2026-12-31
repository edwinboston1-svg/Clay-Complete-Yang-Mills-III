/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

/-!
# Forged Control 1: `0 < δ` Bent to `δ ≤ 0` in `SLTA1b` (`swapDefect4D_cold_of_subLogTwo_shortTime`)

Countermodel: at `δ = 0` (`log (2 - 0) = log 2`), a transfer matrix with two equal largest
eigenvalues (`#9 BC*` coexistence) has `exactAxis0Defect = log 2` at every time `N` and never
contracts below `1 / 80` (`1 - δ = 1`).

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

theorem forged_degenerate_logTwo_ceiling
    (R : ContUnitaryRep SU2Group 2) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ_bent : δ ≤ 0) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hratio : 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80)
    (hsub : exactAxis0Defect SU2Group R β n (cubeSlice4D N) ≤ Real.log (2 - δ)) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 80 :=
  @swapDefect4D_cold_of_subLogTwo_shortTime SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β δ hβ hδ_bent hδ1 N n inferInstance inferInstance hnN hratio hsub

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged1
