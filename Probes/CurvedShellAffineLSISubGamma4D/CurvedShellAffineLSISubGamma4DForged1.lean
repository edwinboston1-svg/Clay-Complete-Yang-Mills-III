/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellAffineLSISubGamma4D

/-!
# Forged Control 1 for `Aperanton.CurvedShellAffineLSISubGamma4D`

**Bent hypothesis:** Replaces `hmean : ∫ x, X x ∂μ_f = 0` with `hmean_bad : ∫ x, X x ∂μ_f = -1` in
`mgf_tilt_cov_mul_nonneg`.
**Countermodel:** Take `Ω_f = Unit`, `μ_f = Measure.dirac ()`, `X _ = -1`, and `s = 1`. Then
`∫ X ∂μ_f = -1` and `s * ∫ X * exp(s * X) ∂μ_f = -exp(-1) < 0`, falsifying `0 ≤ ...`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellAffineLSISubGamma4DForged1

open MeasureTheory
open Aperanton.CurvedShellAffineLSISubGamma4D

noncomputable section

theorem forged1_tilt_cov_without_zero_mean
    (Ω_f : Type) [instM : MeasurableSpace Ω_f] (μ_f : Measure Ω_f)
    [instP : IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean_bad : ∫ x, X x ∂μ_f = -1) :
    0 ≤ (1 : ℝ) * ∫ x, X x * Real.exp ((1 : ℝ) * X x) ∂μ_f :=
  @mgf_tilt_cov_mul_nonneg.{0} Ω_f instM μ_f instP X hX_m B_X hX_b hmean_bad 1

end

end Aperanton.CurvedShellAffineLSISubGamma4DForged1
