/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalizedCollarCenterBridge4D

set_option autoImplicit false

namespace Aperanton.Probes.LocalizedCollarCenterBridge4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LocalizedCollarCenterBridge4D

/-- Adversarial Forged1 (genuine 4D `linkHaar4D SU2Group (cube4 2)` lattice-measure control):
    bends `/ m_Δ ^ 2` to `/ m_Δ` in `discrete_singlePlaq_twoPoint_anchor_step`
    (must fail with 1 error, `0 ?m.`). -/
theorem forged1_su2_linkHaar_bent_denom
    {H Δ : (Link4D (cube4 2) → SU2Group) → ℝ}
    (hH_m : AEStronglyMeasurable H (linkHaar4D SU2Group (cube4 2)))
    (hΔ_m : AEStronglyMeasurable Δ (linkHaar4D SU2Group (cube4 2)))
    {B_H B_Δ : ℝ} (hH_b : ∀ U, |H U| ≤ B_H) (hΔ_b : ∀ U, |Δ U| ≤ B_Δ)
    (Z_G : ℝ) {O : Fin 2 → (Link4D (cube4 2) → SU2Group) → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) (linkHaar4D SU2Group (cube4 2)))
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ U, |O i U| ≤ B_O) :
    let μ := linkHaar4D SU2Group (cube4 2)
    let H' : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦ H U + Δ U
    let Φ₀ := discreteGibbsCentered μ H Z_G (O 0)
    let Φ₁ := discreteGibbsCentered μ H Z_G (O 1)
    let Φ₀' := discreteGibbsCentered μ H' Z_G (O 0)
    let Φ₁' := discreteGibbsCentered μ H' Z_G (O 1)
    let E_Δ : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦ Real.exp (Δ U)
    let m_Δ : ℝ := discreteGibbsExpect μ H E_Δ
    discreteGibbsExpect μ H' (fun U ↦ Φ₀' U * Φ₁' U) -
        discreteGibbsExpect μ H (fun U ↦ Φ₀ U * Φ₁ U) =
      discreteGibbsCov μ H Φ₁ (fun U ↦ Φ₀ U * (E_Δ U - m_Δ)) / m_Δ -
        (discreteGibbsCov μ H Φ₀ (fun U ↦ E_Δ U - 1) *
          discreteGibbsCov μ H Φ₁ (fun U ↦ E_Δ U - 1)) / m_Δ :=
  (discrete_singlePlaq_twoPoint_anchor_step (linkHaar4D SU2Group (cube4 2))
    hH_m hΔ_m hH_b hΔ_b Z_G hO_m hO_b).2

end Aperanton.Probes.LocalizedCollarCenterBridge4DForged1
