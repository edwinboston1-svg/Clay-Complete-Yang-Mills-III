/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
# Control 3 of `AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`

Weakens `1 ≤ β` to `0 < β` in
`klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881`
(as `β → 0⁺`, `16 d^2 log β → -∞` makes `klineBalabanEpsilon4D < 0`).
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged3

open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

theorem forged3 {β : ℝ} (hβ_bad : 0 < β) :
    0 < klineBalabanEpsilon4D 3 1 β :=
  ((klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
    3 1 le_rfl hβ_bad).1

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged3
