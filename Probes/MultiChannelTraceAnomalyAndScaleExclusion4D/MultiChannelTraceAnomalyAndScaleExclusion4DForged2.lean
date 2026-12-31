/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D`

Bends the strict mass-gap positivity hypothesis `hΔ : 0 < Δ` in
`mass_gap_refutes_ir_scale_invariance_and_power_law_tail` (`MCTA2a`) to `hΔ_bad : 0 ≤ Δ`. This is
mathematically sharp: at `Δ = 0` the constant function `F ≡ 1` satisfies `|F r| ≤ 1 * exp(-0 * r)`
AND exact IR scale homogeneity at `Δ_φ = 0`. Lean must refuse `hΔ_bad` with a single type mismatch
and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged2

open Filter
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

theorem forged2_nonneg_massGap_in_mcta2a
    (F : ℝ → ℝ) (r₀ C Δ : ℝ) (hΔ_bad : 0 ≤ Δ) (hC : 0 ≤ C)
    (hExp : ∀ r : ℝ, r₀ ≤ r → |F r| ≤ C * Real.exp (-Δ * r)) :
    ∀ (Δ_φ A : ℝ), 0 < A →
      ¬ (∀ᶠ r : ℝ in atTop, A * r ^ (-(2 * Δ_φ)) ≤ |F r|) :=
  (@mass_gap_refutes_ir_scale_invariance_and_power_law_tail F r₀ C Δ hΔ_bad hC hExp).1

end Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged2
