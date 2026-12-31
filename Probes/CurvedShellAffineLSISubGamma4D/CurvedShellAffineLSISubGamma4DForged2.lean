/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellAffineLSISubGamma4D

/-!
# Forged Control 2 for `Aperanton.CurvedShellAffineLSISubGamma4D`

**Bent hypothesis:** Replaces sub-pole condition `(|b₁| / (2 * κ_lsi)) * |t| < 1` with supercritical
`hθt_bad : (|b₁| / (2 * κ_lsi)) * |t| = 2` in `affine_carre_du_champ_lsi_subgamma_mgf_le`.
**Countermodel:** Take Rademacher `X ∈ {-1, 1}` (`P = 1/2` each), `κ_lsi = 1 / 2`, `σ₀_sq = 1`,
`b₁ = 1`, `t = 2`: `(|b₁| / (2 * κ_lsi)) * |t| = 2`, the RHS is `exp(4 / (1 - 2)) = exp(-4) < 1`,
while `E[exp(2 X)] = cosh 2 > 1`, falsifying the inequality!

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellAffineLSISubGamma4DForged2

open MeasureTheory
open Aperanton.CurvedShellAffineLSISubGamma4D

noncomputable section

theorem forged2_affine_lsi_past_bernstein_pole
    (Ω_f : Type) [instM : MeasurableSpace Ω_f] (μ_f : Measure Ω_f)
    [instP : IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X κ_lsi σ₀_sq b₁ t : ℝ} (hκ : 0 < κ_lsi)
    (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi_aff : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      (s ^ 2 / (2 * κ_lsi)) * ∫ x, (σ₀_sq + b₁ * X x) * Real.exp (s * X x) ∂μ_f)
    (hθt_bad : (|b₁| / (2 * κ_lsi)) * |t| = 2) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤
      Real.exp (((σ₀_sq / (2 * κ_lsi)) * t ^ 2) / (1 - (|b₁| / (2 * κ_lsi)) * |t|)) :=
  @affine_carre_du_champ_lsi_subgamma_mgf_le.{0} Ω_f instM μ_f instP X hX_m B_X κ_lsi σ₀_sq b₁
    hκ hX_b hmean hlsi_aff t hθt_bad

end

end Aperanton.CurvedShellAffineLSISubGamma4DForged2
