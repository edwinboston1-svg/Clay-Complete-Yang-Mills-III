/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

set_option autoImplicit false

open Aperanton.TwoLoopRescaledSchedule4D Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

/- Forged3 (`QUAF3`): weakens `r ≤ ℓ_conf / 2` to `r ≤ ℓ_conf` (breaks `q_uv + 2 ≤ s₁`). -/

example {ℓ_conf r : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (q_uv : ℕ)
    (hr_pos : 0 < r) (hr_bad : r ≤ ℓ_conf) :
    ∃ s₁ : ℕ,
      q_uv + 2 ≤ s₁ ∧
      twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / (2 : ℝ) ^ q_uv ∧
      Real.log (ℓ_conf / r) + (q_uv : ℝ) * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2 ∧
      (s₁ : ℝ) * Real.log 2 ≤ Real.log (ℓ_conf / r) + ((q_uv : ℝ) + 1) * Real.log 2 :=
  exists_moving_octave_spacing_and_log_sandwich (ℓ_conf := ℓ_conf) hℓ M₁ q_uv
    (r := r) hr_pos hr_bad
