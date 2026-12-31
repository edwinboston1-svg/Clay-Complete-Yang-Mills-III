/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicCirclePinByPinTwistBridge4D

/-!
# Forged Negative Control 3 (`PCPB2`):
Weakening `0 < Z₀` to `0 ≤ Z₀` in `pinByPin_defect_le_of_negLog_oscillation` must be refused.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicCirclePinByPinTwistBridge4DForged3

open Aperanton.PeriodicCirclePinByPinTwistBridge4D

theorem forged3_nonneg_Z0_rejected
    {Z₀ Z_π B : ℝ} (hZ₀_bad : 0 ≤ Z₀) (hZ_π : 0 < Z_π)
    (hosc : |(-Real.log Z_π) - (-Real.log Z₀)| ≤ B) :
    1 - Z_π / Z₀ ≤ B :=
  pinByPin_defect_le_of_negLog_oscillation (Z₀ := Z₀) (Z_π := Z_π) (B := B) hZ₀_bad hZ_π hosc

end Aperanton.PeriodicCirclePinByPinTwistBridge4DForged3
