/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-!
# Forged Control 3: `swapDefect4D ≤ 1 / 80` Bent to `≤ 1 / 2` in `RHFD3b`

Countermodel: at `swapDefect4D = 1 / 2` (hot disordered or coexistence regime), `F_4d_opt (1 / 2)`
exceeds `1 / 160` and `exactAxis0Defect` exceeds `17 / 160`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

theorem forged_hot_leftEndpoint_doubledFirst
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hcold_bent : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 2) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β (2 * N) ≤ 1 / 160 ∧
    exactAxis0Defect SU2Group R β N (slice4 N) ≤ 17 / 160 :=
  @doubledFirst_leftEndpoint_full_and_halfTime_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N inferInstance hcold_bent

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged3
