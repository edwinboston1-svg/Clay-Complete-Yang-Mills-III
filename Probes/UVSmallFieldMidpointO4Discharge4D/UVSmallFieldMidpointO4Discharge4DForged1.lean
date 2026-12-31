/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSmallFieldMidpointO4Discharge4D

/-!
# Forged Control for Small-Field Midpoint O(4) Discharge

Tests `forged_oneSided_symbol_claims_zero_real_defect`, which claims the one-sided forward
difference symbol has zero real phase defect at a = 1/5, u = 1; the forged claim is rejected by the
kernel.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldMidpointO4Forged1

open Aperanton.UVSmallFieldMidpointO4Discharge4D

/-- FORGED CONTROL: Claims `(cos((1/5) * 1) - 1) / (1/5) = 0`, contradicting the `< 0` conjunct of
    `centralDiff24Face_vs_oneSided_symbol_parity_foil`. -/
theorem forged_oneSided_symbol_claims_zero_real_defect :
    (Real.cos ((1 / 5 : ℝ) * 1) - 1) / (1 / 5 : ℝ) = 0 :=
  centralDiff24Face_vs_oneSided_symbol_parity_foil.2

end Aperanton.UVSmallFieldMidpointO4Forged1
