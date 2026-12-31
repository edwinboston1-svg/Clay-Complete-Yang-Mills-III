/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedTwoCutoffAndExponent4D

/-!
# Forged Control 4 (Borderline `θ = 3 / 2` Refusal in `ITCE4`)
-/

set_option autoImplicit false

namespace Aperanton.IntegratedTwoCutoffAndExponent4DForged4

open Aperanton.IntegratedTwoCutoffAndExponent4D

/-- Forged4: claims an admissible 4D terminal-box exponent `ρ ≥ 0` exists at the sharp borderline
    `θ = 3 / 2`, contradicting `integratedTwoCutoff_exponent_and_signedCover_foils.1`. Must fail
    with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_borderline_three_halves_exists :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (3 / 2 : ℝ) < 1 + ρ ∧ 4 * ρ < 2 :=
  integratedTwoCutoff_exponent_and_signedCover_foils.1

end Aperanton.IntegratedTwoCutoffAndExponent4DForged4
