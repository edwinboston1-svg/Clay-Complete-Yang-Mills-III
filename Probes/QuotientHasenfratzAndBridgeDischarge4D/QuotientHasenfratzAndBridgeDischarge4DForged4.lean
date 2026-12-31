/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Control `Forged4` for `Aperanton.QuotientHasenfratzAndBridgeDischarge4D`

Claims naive zero-shift `hasenfratzOneLoopShift = 0` on `SU(2) → SO(3)` against
`coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths` (`= -5 / 8`). Lean must
refuse with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged4

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D

theorem forged4_su2_so3_zero_hasenfratz_shift_claim :
    hasenfratzOneLoopShift
      (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = 0 :=
  coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths.2.2.2.2.1

end Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged4
