/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

/-!
# Forged Control 1: Zero-Mean `∫ X = 0` Bent to `∫ X = 1` in `herbst_lsi_subgamma_bernstein_mgf_le`

Countermodel: `μ_f = Measure.dirac 1`, `X ≡ 1`, `B_X = 1`, `c = 0`, `θ = 0`, `t = 1` satisfies
`∫ X ∂μ_f = 1` and zero entropy `s * e^s - e^s * s = 0 ≤ 0`, yet `∫ exp(X) ∂μ_f = e > 1 = exp(0)`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

example {Ω_f : Type} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X c θ : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean_bad : ∫ x, X x ∂μ_f = 1)
    (hlsi : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      c * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f) +
        θ * |s| * (s * ∫ x, X x * Real.exp (s * X x) ∂μ_f))
    {t : ℝ} (hθt : θ * |t| < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp (c * t ^ 2 / (1 - θ * |t|)) :=
  herbst_lsi_subgamma_bernstein_mgf_le (Ω_f := Ω_f) μ_f (X := X) hX_m
    (B_X := B_X) (c := c) (θ := θ) hX_b hmean_bad hlsi (t := t) hθt
