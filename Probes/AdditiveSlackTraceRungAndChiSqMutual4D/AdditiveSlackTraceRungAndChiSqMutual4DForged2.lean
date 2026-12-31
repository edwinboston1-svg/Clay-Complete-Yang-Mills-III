/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

/-!
# Forged Control 2: Same-Time Trace Slack `+ 7 / 100` Bent to `+ 1` in `TRHC1c`

Countermodel: if `normTrace β' K N - 1 = 1`, time-doubling squaring only bounds the doubled trace
`normTrace β' K (2N) - 1` by `1^2 = 1`, which allows `swapDefect4D β' (2N) > 1 / 80`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged2

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

theorem forged_sameTime_trace_slack_bent_to_one
    (R : ContUnitaryRep SU2Group 2) {β β' η_same : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (N : ℕ) [NeZero N]
    (hA : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 900)
    (hη_bent : η_same ≤ 1)
    (hcomp_bent : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (slice4 N) R β' K N ≤
        normTrace SU2Group (slice4 N) R β K N + η_same) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 9 / 800 ∧
      swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 1 / 80 :=
  @swapDefect4D_rung_of_sameTime_trace_slack SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β β' η_same hβ hβ' N inferInstance hA hη_bent hcomp_bent

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged2
