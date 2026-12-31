/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedTwoCutoffAndExponent4D

/-!
# Forged Control 3 (Non-Strict `θ ≤ 1 + (2 - υ) / 4` in `ITCE3`)
-/

set_option autoImplicit false

namespace Aperanton.IntegratedTwoCutoffAndExponent4DForged3

open Aperanton.IntegratedTwoCutoffAndExponent4D

/-- Forged3: weakens strict `θ < 1 + (2 - υ) / 4` to `θ ≤ 1 + (2 - υ) / 4` (`hθ_bad`) in
    `fourDim_exponent_threshold_exists_rho`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_fourDim_exponent_nonStrict
    {υ θ : ℝ} (hυ2 : υ < 2) (hθ_bad : θ ≤ 1 + (2 - υ) / ((4 : ℕ) : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ θ < 1 + ρ ∧ ((4 : ℕ) : ℝ) * ρ < 2 - υ := by
  have hκ : 0 < 2 - υ := by linarith
  have hf : θ < 1 + (2 - υ) / ((4 : ℕ) : ℝ) →
      ∃ ρ : ℝ, 0 < ρ ∧ θ < 1 + ρ ∧ ((4 : ℕ) : ℝ) * ρ < 2 - υ := fun hθ ↦ by
    obtain ⟨⟨ρ, hρ, h1, h2, _⟩, _, _⟩ :=
      fourDim_exponent_threshold_exists_rho (d := 4) (κ := 2 - υ) (θ := θ) (by decide) hκ hθ
    exact ⟨ρ, hρ, h1, h2⟩
  exact hf hθ_bad

end Aperanton.IntegratedTwoCutoffAndExponent4DForged3
