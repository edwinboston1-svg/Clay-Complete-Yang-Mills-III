/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicCirclePinByPinTwistBridge4D

/-!
# Forged Negative Control 4 (`PCPB4`):
The unit-axis normalization `n₁² + n₂² + n₃² = 1` weakened to `≤ 2` in
`su2AxisTwist_at_pi_eq_neg_one_and_periodic`, for the conjunct that needs it: `(n · σ) ^ 2 = 1`
(it is `(n₁² + n₂² + n₃²) • 1`). Lean must refuse the application at that one argument.

(Written on 2026-11-27 in the place of the control found here, which took the conjunct
`su2AxisExp n₁ n₂ n₃ Real.pi = -1`: that one holds for every axis, of any length, since
`Real.sin Real.pi = 0`, so the bent statement was true. That text is kept in
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.)
-/

set_option autoImplicit false

namespace Aperanton.PeriodicCirclePinByPinTwistBridge4DForged4

open Aperanton.PeriodicCirclePinByPinTwistBridge4D

theorem forged4_axis_of_length_up_to_sqrt_two
    (n₁ n₂ n₃ : ℝ) (hbad : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 ≤ 2) :
    su2PauliDot n₁ n₂ n₃ ^ 2 = 1 :=
  (su2AxisTwist_at_pi_eq_neg_one_and_periodic (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) hbad).1

end Aperanton.PeriodicCirclePinByPinTwistBridge4DForged4
