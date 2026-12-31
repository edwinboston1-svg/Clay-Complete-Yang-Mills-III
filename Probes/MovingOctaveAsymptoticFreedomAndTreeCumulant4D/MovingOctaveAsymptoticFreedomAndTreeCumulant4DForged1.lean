/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Control `Forged1` (Dropping `r ≤ movingOctaveRadiusCap` in `MOAF1a`) for
# `Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D`

Passes `hr_pos : 0 < r` where `hr_le : r ≤ movingOctaveRadiusCap ℓ_conf M₁` is required in
`movingOctaveSel_spacing_and_log_window` (refuted in `Probe.P1` at `ℓ_conf = 1, M₁ = 1, q_uv = 0,
r = 2`, where `movingOctaveSel 1 1 0 2 = 0 < 1`). Lean must reject `hr_pos` with `LEAN_RC=1` and
zero metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged1

open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

theorem forged1_drop_radius_cap_in_movingOctaveSel
    (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (M₁ : ℕ) (hM₁ : 0 < M₁) (q_uv : ℕ)
    (r : ℝ) (hr_pos : 0 < r) :
    let s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
    let a₁ := twoLoopSpacing ℓ_conf M₁ s₁
    0 < movingOctaveRadiusCap ℓ_conf M₁ ∧
    q_uv + 1 ≤ s₁ ∧
    a₁ ≤ r / (2 : ℝ) ^ q_uv ∧
    r / (2 : ℝ) ^ q_uv < 2 * a₁ ∧
    (q_uv : ℝ) * Real.log 2 ≤ Real.log (1 / a₁) - Real.log (1 / r) ∧
    Real.log (1 / a₁) - Real.log (1 / r) < ((q_uv : ℝ) + 1) * Real.log 2 ∧
    0 ≤ 1 - (Real.log (1 / r) / Real.log (1 / a₁)) ^ 2 ∧
    1 - (Real.log (1 / r) / Real.log (1 / a₁)) ^ 2 ≤
      2 * ((q_uv : ℝ) + 1) * Real.log 2 / Real.log (1 / r) :=
  @movingOctaveSel_spacing_and_log_window ℓ_conf hℓ M₁ hM₁ q_uv r hr_pos hr_pos

end Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged1
