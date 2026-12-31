/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleShellGoodEventSubGammaRiccati4D

/-!
# Forged control 2: `SSGR3a` past the `χ²` pole (`lam * σ_max ^ 2 ≤ 1` vs `2 * lam * σ_max ^ 2 < 1`)

`herbst_hubbard_stratonovich_multi_sq_mgf_le` asks `2 * lam * σ_max ^ 2 < 1` (`B-Foil-1` `χ²`
sub-exponential barrier). Countermodel at `M = 1`, `σ_max = 1`, `lam = 1 / 2` (`lam * σ_max ^ 2 =
1 / 2 ≤ 1`, `2 * lam * σ_max ^ 2 = 1`): for a standard Gaussian `X ~ N(0, 1)`,
`exp ((1 / 2) * X ^ 2)` fails to be integrable while `1 - 2 * lam * σ_max ^ 2 = 0`.
-/
set_option autoImplicit false

namespace Aperanton.SingleShellGoodEventSubGammaRiccati4DForged2

open MeasureTheory Finset
open Aperanton.SingleShellGoodEventSubGammaRiccati4D

noncomputable section

theorem forged2_multi_sq_mgf_at_chi_sq_pole
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {M : ℕ} (μ_comp : Fin M → Ω_f → ℝ)
    (hm : ∀ j : Fin M, AEStronglyMeasurable (μ_comp j) μ_f)
    {B_comp σ_max lam : ℝ} (hσ : 0 < σ_max) (hlam_nn : 0 ≤ lam)
    (hlam_bad : lam * σ_max ^ 2 ≤ 1)
    (hb : ∀ (j : Fin M) (x : Ω_f), |μ_comp j x| ≤ B_comp)
    (hsubg : ∀ s : Fin M → ℝ,
      ∫ x, Real.exp (∑ j : Fin M, s j * μ_comp j x) ∂μ_f ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j : Fin M, (s j) ^ 2)) :
    ∫ x, Real.exp (lam * ∑ j : Fin M, (μ_comp j x) ^ 2) ∂μ_f ≤
      (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ M := by
  have h := herbst_hubbard_stratonovich_multi_sq_mgf_le μ_f μ_comp hm (B_comp := B_comp)
    (σ_max := σ_max) (lam := lam) hσ hlam_nn
  exact (h hlam_bad hb hsubg).1

end

end Aperanton.SingleShellGoodEventSubGammaRiccati4DForged2
