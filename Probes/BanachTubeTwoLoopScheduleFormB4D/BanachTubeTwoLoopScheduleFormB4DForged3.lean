/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BanachTubeTwoLoopScheduleFormB4D

/-!
# Forgery 3 (`BTTF`): Replaces `δ_win ≤ b_uv` with `0 ≤ b_uv`.
-/

set_option autoImplicit false

open Aperanton.BanachTubeTwoLoopScheduleFormB4D

namespace Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D

theorem forged3_missing_delta_le_b
    {S : Type*} (InTube : S → Prop) (step : S → S) (β_of : S → ℝ)
    (hinv : ∀ ⦃s : S⦄, InTube s → InTube (step s))
    {β_gkpd β_UV b_uv δ_win : ℝ}
    (hδ_win : 0 < δ_win) (hbad : 0 ≤ b_uv)
    (huv_step : ∀ ⦃s : S⦄, InTube s → β_UV ≤ β_of s → β_of (step s) ≤ β_of s - b_uv)
    (hwin_step : ∀ ⦃s : S⦄, InTube s → β_gkpd ≤ β_of s → β_of s ≤ β_UV →
      β_of (step s) ≤ β_of s - δ_win) :
    ∃ k_cross : ℕ, ∀ (m : ℕ) (s₀ : S),
      InTube s₀ → β_of s₀ ≤ β_UV + (m : ℝ) * b_uv →
      ∃ k ≤ m + k_cross,
        InTube (step^[k] s₀) ∧
        β_of (step^[k] s₀) < β_gkpd ∧
        ∀ M_gkpd : ℕ, 2 ^ k * M_gkpd ≤ 2 ^ m * (2 ^ k_cross * M_gkpd) :=
  banachTube_schedule_matched_formB_crossing InTube step β_of hinv
    (β_gkpd := β_gkpd) (β_UV := β_UV) (b_uv := b_uv) (δ_win := δ_win)
    hδ_win hbad huv_step hwin_step

end Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D
