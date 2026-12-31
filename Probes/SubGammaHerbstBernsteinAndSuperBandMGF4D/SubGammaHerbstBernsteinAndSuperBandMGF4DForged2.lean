/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

/-!
# Forged Control 2: Pole Guard `θ * |t| < 1` Bent to `θ * |t| ≤ 2` in `SGHB1`

Countermodel: `μ_f = Measure.dirac 0`, `X ≡ 0`, `c = 1`, `θ = 2`, `t = 1` satisfies `θ * |t| = 2`,
yet `∫ exp(t * X) ∂μ_f = 1 > exp(-1) = exp(1 / (1 - 2))`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

example {Ω_f : Type} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X c θ : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      c * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f) +
        θ * |s| * (s * ∫ x, X x * Real.exp (s * X x) ∂μ_f))
    {t : ℝ} (hθt_bad : θ * |t| ≤ 2) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp (c * t ^ 2 / (1 - θ * |t|)) :=
  herbst_lsi_subgamma_bernstein_mgf_le (Ω_f := Ω_f) μ_f (X := X) hX_m
    (B_X := B_X) (c := c) (θ := θ) hX_b hmean hlsi (t := t) hθt_bad
