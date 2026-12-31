/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalizedCollarCenterBridge4D

set_option autoImplicit false

namespace Aperanton.Probes.LocalizedCollarCenterBridge4DForged2

open MeasureTheory Finset
open Aperanton.LocalizedCollarCenterBridge4D

/-- Adversarial Forged2: bends `Finset.range K` to `Finset.range (K + 1)` in
    `localized_plaqByPlaq_twoPoint_telescope_eq_sum` (must fail with 1 error, `0 ?m.`). -/
theorem forged2_telescope_bent_range
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base : Ω → ℝ} (hA_m : AEStronglyMeasurable A_base μ)
    {B_A : ℝ} (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (Δ : ℕ → Ω → ℝ) (B_Δ : ℕ → ℝ)
    (hΔ_m : ∀ r : ℕ, AEStronglyMeasurable (Δ r) μ)
    (hΔ_b : ∀ (r : ℕ) (ω : Ω), |Δ r ω| ≤ B_Δ r)
    (Z_G : ℝ) {O : Fin 2 → Ω → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ ω, |O i ω| ≤ B_O) (K : ℕ) :
    let H_K := localizedStepAction A_base Δ K
    let H_0 := localizedStepAction A_base Δ 0
    discreteGibbsExpect μ H_K
        (fun ω ↦ discreteGibbsCentered μ H_K Z_G (O 0) ω *
          discreteGibbsCentered μ H_K Z_G (O 1) ω) -
      discreteGibbsExpect μ H_0
        (fun ω ↦ discreteGibbsCentered μ H_0 Z_G (O 0) ω *
          discreteGibbsCentered μ H_0 Z_G (O 1) ω) =
      ∑ r ∈ Finset.range (K + 1), localizedSinglePlaqStepTerm μ A_base Δ Z_G O r :=
  localized_plaqByPlaq_twoPoint_telescope_eq_sum μ hA_m hA_b Δ B_Δ hΔ_m hΔ_b Z_G hO_m hO_b K

end Aperanton.Probes.LocalizedCollarCenterBridge4DForged2
