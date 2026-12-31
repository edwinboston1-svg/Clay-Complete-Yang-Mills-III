/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicCirclePinByPinTwistBridge4D

/-!
# Forged Negative Control 2 (`PCPB1`):
Dropping `2π`-periodicity (replacing `F(t + 2π) = F t` by `F(t + 4π) = F t`) in
`periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le` must be refused.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicCirclePinByPinTwistBridge4DForged2

open Aperanton.PeriodicCirclePinByPinTwistBridge4D

theorem forged2_drop_twoPi_periodicity
    (F F' F'' : ℝ → ℝ) (hper_bad : ∀ t : ℝ, F (t + 4 * Real.pi) = F t)
    (hdF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hdF' : ∀ t : ℝ, HasDerivAt F' (F'' t) t)
    (hF''_le : ∀ t : ℝ, F'' t ≤ 1) (t₁ t₂ : ℝ) :
    |F t₁ - F t₂| ≤ (Real.pi ^ 2 / 2) * 1 :=
  periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le
    (F := F) (F' := F') (F'' := F'') (h := 1)
    zero_le_one hper_bad hdF hdF' hF''_le t₁ t₂

end Aperanton.PeriodicCirclePinByPinTwistBridge4DForged2
