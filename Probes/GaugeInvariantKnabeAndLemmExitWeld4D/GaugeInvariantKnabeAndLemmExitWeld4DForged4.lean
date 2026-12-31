/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

/-!
# Forged Control 4 for `GaugeInvariantKnabeAndLemmExitWeld4D`

Weakens `(hκ0 : 0 < κ_0)` to `(hκ0_bad : 0 ≤ κ_0)` in
`exists_logExitRadius_and_side_for_lemmKnabe`.
Real countermodel: at `κ_0 = 0` (`δ_site = 1`), `16 * M₀^4 * 2 * exp(0) = 32 M₀^4 ≥ 32 > 1 / 2560`
for every `M₀ ≥ 1` regardless of `r_exit`.
Expected: `LEAN_RC=1`, single application type mismatch at `hκ0_bad` with zero `?m.` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D

open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D

theorem forged4_zero_polymer_decay_in_lemmKnabe
    {κ_0 κ_wrap δ_site C_wrap Γ_gap b β_hi C_rect B_Φ : ℝ}
    (hκ0_bad : 0 ≤ κ_0) (hκw : 0 < κ_wrap)
    (hδ : 0 ≤ δ_site) (hCw : 0 ≤ C_wrap) (hΓ : 0 < Γ_gap)
    (hb : 0 ≤ b) (hβ : 0 ≤ β_hi) (hcr : 0 ≤ C_rect) (hBΦ : 0 ≤ B_Φ)
    (M_base : ℕ) :
    ∃ (r_exit m_patch M₀ : ℕ),
      M_base ≤ M₀ ∧
      sharpSiteReblockRadius ≤ r_exit ∧
      3 * r_exit + 1 ≤ M₀ ∧
      m_patch = M₀ / 2 - 1 ∧
      r_exit < m_patch ∧
      m_patch + 1 ≤ M₀ ∧
      16 * (M₀ : ℝ) ^ 4 * (2 * δ_site) * Real.exp (-κ_0 * ((r_exit + 1 : ℕ) : ℝ)) ≤
        1 / 2560 ∧
      8 * Real.log 2 ≤ κ_wrap * (M₀ : ℝ) ∧
      16 * C_wrap * (M₀ : ℝ) ^ 4 * Real.exp (-κ_wrap * (M₀ : ℝ) / 2) /
          (1 - Real.exp (-2)) ≤ 1 / 5120 ∧
      4 * (r_exit : ℝ) * (4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ) < Γ_gap ∧
      (∀ ⦃β_eff c_rect : ℝ⦄, |β_eff| ≤ β_hi → |c_rect| ≤ C_rect →
        let Δ_r := 4 * ((r_exit + 1 : ℕ) : ℝ) ^ 8
        let γ_LK := Γ_gap - 4 * (r_exit : ℝ) * Δ_r / (m_patch : ℝ)
        500 * (r_exit : ℝ) * Δ_r *
          Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) ≤
            (M₀ : ℝ) ∧
        1000 * (r_exit : ℝ) * Δ_r *
          Real.log (Real.exp 1 +
            (r_exit : ℝ) * (6 * b * |β_eff| + 12 * b * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3) /
            (M₀ : ℝ) ≤ γ_LK) :=
  exists_logExitRadius_and_side_for_lemmKnabe
    (κ_0 := κ_0) (κ_wrap := κ_wrap) (δ_site := δ_site) (C_wrap := C_wrap)
    (Γ_gap := Γ_gap) (b := b) (β_hi := β_hi) (C_rect := C_rect) (B_Φ := B_Φ)
    hκ0_bad hκw hδ hCw hΓ hb hβ hcr hBΦ M_base

end Aperanton.Probes.GaugeInvariantKnabeAndLemmExitWeld4D
