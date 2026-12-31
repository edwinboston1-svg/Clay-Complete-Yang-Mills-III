/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 4: Coupling Radius `β' ≤ 1 / (430 * d)` Dropped in `TRHC3a`

Countermodel: at `β' = lastColdOf SU(2) 16` (`> 1 / 860`), `swapDefect4D SU(2) β' 16 = 1 / 80`,
strictly exceeding `1 / 900` and refuting `swapDefect4D β' (2 * (2 ^ 0 * 8)) ≤ 1 / 900`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

theorem forged_dyadic_defect_without_coupling_cap
    {β' : ℝ} (hβ'0 : 0 ≤ β') (m : ℕ) :
    swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq
        β' (2 * (2 ^ m * 8)) ≤ 1 / 900 ∧
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq
          β' (2 * (2 ^ m * 8)) ≤ 7 / 2000 :=
  @unconditional_sideUniform_dyadic_defect_from_zero (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier β' hβ'0 hβ'0 m

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DForged4
