/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

/-!
# Forged Control 1 (`Rule 15.6`): Additive Trace Slack `+ 1 / 800` Bent to `+ 1` in `TRHC1b`

Countermodel: at `β = 0` (`swapDefect4D = 0`, `normTrace = 1`) and `β' = lastColdOf (2N) + 1`
where `swapDefect4D β' (2N) > 1 / 80`, `+ 1` trace slack allows `normTrace β' K (2N) ≤ 2` and fails
to force `swapDefect4D β' (2N) ≤ 1 / 80`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged1

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

theorem forged_additive_trace_slack_bent_to_one
    (R : ContUnitaryRep SU2Group 2) {β β' η_tr : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (N : ℕ) [NeZero N]
    (hA : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 900)
    (hη_bent : η_tr ≤ 1)
    (hcomp_bent : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (slice4 N) R β' K (2 * N) ≤
        normTrace SU2Group (slice4 N) R β K N + η_tr) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 1 / 80 :=
  @swapDefect4D_rung_of_additive_trace_slack SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β β' η_tr hβ hβ' N inferInstance hA hη_bent hcomp_bent

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged1
