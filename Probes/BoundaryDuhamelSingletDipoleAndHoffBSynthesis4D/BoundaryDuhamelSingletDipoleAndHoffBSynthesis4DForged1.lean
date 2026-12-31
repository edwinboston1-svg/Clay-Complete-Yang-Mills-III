/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

/-!
# Forged Control 1 for `BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D`

Weakens strict positivity `0 < m₀` of the interior weight floor to `0 ≤ m₀` in
`duhamelExpect_diff_eq_cov_at_mid`.
Countermodel: `B₀ ≡ 0`, where `duhamelZ ≡ 0` and division by zero destroys `HasDerivAt.div`.

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged1

open MeasureTheory
open Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

theorem forged_duhamel_zero_floor
    (ν : Measure Bool) [IsProbabilityMeasure ν]
    (B₀ S₀ S₁ ψ : Bool → ℝ) (m₀ M₀ K_S K_ψ : ℝ)
    (hB₀ : Measurable B₀) (hS₀ : Measurable S₀) (hS₁ : Measurable S₁) (hψ : Measurable ψ)
    (hm₀_weak : 0 ≤ m₀) (hlo : ∀ ω, m₀ ≤ B₀ ω) (hhi : ∀ ω, B₀ ω ≤ M₀)
    (hS₀_bd : ∀ ω, |S₀ ω| ≤ K_S) (hS₁_bd : ∀ ω, |S₁ ω| ≤ K_S)
    (hψ_bd : ∀ ω, |ψ ω| ≤ K_ψ) (β : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      duhamelExpect ν B₀ S₀ S₁ β 1 ψ - duhamelExpect ν B₀ S₀ S₁ β 0 ψ =
        β * duhamelConnCov ν B₀ S₀ S₁ β c ψ (fun ω ↦ S₁ ω - S₀ ω) :=
  duhamelExpect_diff_eq_cov_at_mid
    (Ω := Bool) ν (m₀ := m₀) (M₀ := M₀) (K_S := K_S) (K_ψ := K_ψ)
    hB₀ hS₀ hS₁ hψ hm₀_weak hlo hhi hS₀_bd hS₁_bd hψ_bd β

end Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged1
