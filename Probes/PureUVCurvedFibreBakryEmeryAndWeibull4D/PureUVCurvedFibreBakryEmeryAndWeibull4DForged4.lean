/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

/-!
# Forged control 4: `PUCF4` below its threshold

The second part of `pureUV_gd2_peierls_kpThreshold_204` asks `204 ≤ β`. Here it is given the
reversed inequality `β ≤ 204`.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged4

open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

theorem forged4_kp_threshold_below {β : ℝ} (hβ_bad : β ≤ 204) :
    96 * 16 * Real.exp (-β / 16) < 1 / (80 * Real.exp 1) :=
  pureUV_gd2_peierls_kpThreshold_204.2 β hβ_bad

end Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged4
