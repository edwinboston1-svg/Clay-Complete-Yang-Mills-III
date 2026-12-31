/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

/-!
# Forged Control 3: Diverging Schedule `Tendsto βs atTop atTop` Dropped in `TRHC2c`

Countermodel: the constant zero schedule `βs ≡ 0` satisfies `βs 0 = 0`, `0 ≤ βs j`, and the
`+ 7 / 100` same-time comparison trivially (`normTrace ≤ normTrace + 7 / 100`), yet on an adjoint
`SO(3)` carrier with a finite critical coupling `β_c < ∞`, `UnboundedCold` is false.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged3

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

theorem forged_unboundedCold_without_tendsto_atTop
    (C : CompactNonAbelianGaugeCarrier SU2Group 2) (βs : ℕ → ℝ)
    (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j)
    (hcomp_same : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D SU2Group C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        normTrace SU2Group (slice4 N) C.rep (βs (j + 1)) K N ≤
          normTrace SU2Group (slice4 N) C.rep (βs j) K N + 7 / 100) :
    UnboundedCold (swapDefect4D SU2Group C.wilsonPlaq) :=
  @unboundedCold_of_sameTime_trace_slack_walk SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 C βs h0 hβs h0 hcomp_same

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged3
