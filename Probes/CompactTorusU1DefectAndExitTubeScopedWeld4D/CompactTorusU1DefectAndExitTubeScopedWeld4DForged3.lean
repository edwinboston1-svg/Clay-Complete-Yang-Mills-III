/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

/-!
# Forged Probe 3 (`CTEW2` — Zero Frequency Refusal)

Weakens `(hω : 0 < ω)` to `(hω_bad : 0 ≤ ω)` in `u1OscillatorDefect1Mode_eq_logCoth_pos`.
Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DForged3

open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

theorem forged3_zero_omega_rejected
    {T : ℕ} (hT : 1 ≤ T) {ω : ℝ} (hω_bad : 0 ≤ ω) :
    u1OscillatorDefect1Mode T ω =
      Real.log (Real.cosh (ω * (T : ℝ) / 2) / Real.sinh (ω * (T : ℝ) / 2)) ∧
    0 < u1OscillatorDefect1Mode T ω :=
  u1OscillatorDefect1Mode_eq_logCoth_pos (T := T) hT (ω := ω) hω_bad

end Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DForged3
