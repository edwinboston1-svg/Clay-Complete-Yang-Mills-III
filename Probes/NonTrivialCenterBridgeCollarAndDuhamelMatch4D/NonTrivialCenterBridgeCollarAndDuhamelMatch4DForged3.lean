/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

/-!
# Forged Control 3: `(d + 1) ^ 6` Shell Decay Weakened to `(d + 1) ^ 4` in `NTCB3b`

Replaces `((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6` with `^ 4` in `hgood_cov` of
`duhamelCov_shell_of_goodEvent_and_badTail` (`NTCB3b`). Refuted by the divergent shell series
`¬ Summable (fun d : ℕ ↦ (2 * d + 1)^4 / (d + 1)^4)` in
`k3_compiled_countermodels_for_all_four_controls.2.2.1`.
Must fail with `errors=1` (application type mismatch at `hgood_cov`).
-/

set_option autoImplicit false

namespace Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

noncomputable section

theorem forged_fourth_power_shell_in_place_of_sixth_power
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ Ψ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hΨ_m : AEStronglyMeasurable Ψ μ)
    {B₀ B₁ B_Ψ B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hΨ_b : ∀ ω, |Ψ ω| ≤ B_Ψ)
    {n M : ℕ} [NeZero M] (hn : 0 < n) (x : Fin n → Site4D (cube4 M))
    (Y_p : Plaquette4D (cube4 M) → Ω → ℝ)
    (hY_m : ∀ p, AEStronglyMeasurable (Y_p p) μ)
    (hY_b : ∀ (p : Plaquette4D (cube4 M)) (ω : Ω), |Y_p p ω| ≤ B_Y)
    (G_good : Plaquette4D (cube4 M) → Set Ω)
    (hG_meas : ∀ p, MeasurableSet (G_good p))
    {ε_good ε_tail : ℝ} (hε_good : 0 ≤ ε_good) (hε_tail : 0 ≤ ε_tail)
    (hgood_cov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M),
      |duhamelActionExpect μ A₀ A₁
        ((G_good p).indicator (fun ω ↦
          (Ψ ω - duhamelActionExpect μ A₀ A₁ Ψ t) *
            (Y_p p ω - duhamelActionExpect μ A₀ A₁ (Y_p p) t))) t| ≤
        ε_good / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 4)
    (hbad_tail : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M),
      4 * B_Ψ * B_Y * duhamelActionExpect μ A₀ A₁ ((G_good p)ᶜ.indicator (fun _ ↦ 1)) t ≤
        ε_tail / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6) :
    |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
      6 * (n : ℝ) *
        (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) *
        (ε_good + ε_tail) :=
  duhamelCov_shell_of_goodEvent_and_badTail μ hA₀_m hA₁_m hΨ_m hA₀_b hA₁_b hΨ_b
    hn x Y_p hY_m hY_b G_good hG_meas hε_good hε_tail hgood_cov hbad_tail

end

end Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged3
