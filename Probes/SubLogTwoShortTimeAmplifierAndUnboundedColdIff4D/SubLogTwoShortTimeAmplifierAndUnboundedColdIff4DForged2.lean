/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

/-!
# Forged Control 2: `n ≤ N` Bent to `N ≤ n` in `SLTA1a` (`swapDefect4D_le_of_subLogTwo_shortTime`)

Countermodel: `exactAxis0Defect` decreases with time (`m ≥ n`), not backwards (`N < n`); smallness
at a long time `n ≫ N` does not prevent short-time excitations at `N = 1` from exceeding `1 / 80`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

theorem forged_backwards_time_amplification
    (R : ContUnitaryRep SU2Group 2) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hn_bent : N < n)
    (hsub : exactAxis0Defect SU2Group R β n (cubeSlice4D N) ≤ Real.log (2 - δ)) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) :=
  @swapDefect4D_le_of_subLogTwo_shortTime SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β δ hβ hδ0 hδ1 N n inferInstance inferInstance hn_bent hsub

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged2
