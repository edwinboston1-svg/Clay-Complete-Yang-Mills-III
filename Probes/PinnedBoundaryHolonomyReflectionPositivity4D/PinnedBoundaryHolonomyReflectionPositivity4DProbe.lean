/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

/-!
# Positive Probe (`Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DProbe`)

Exercises `PBHR1`–`PBHR4` on concrete 4D lattice `(fun _ : Fin 4 ↦ 4)` and `SU2Group`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DProbe

open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

def N4Probe : Fin 4 → ℕ := fun _ ↦ 4

instance instNeZeroN4Probe (μ : Fin 4) : NeZero (N4Probe μ) := ⟨by unfold N4Probe; norm_num⟩

theorem probe_pbhr_all (β β_pin : ℝ) (g₁ g₂ k : SU2Group) :
    twoPinPartition4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe g₁ g₂ =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe (g₂⁻¹ * g₁) ∧
    0 < pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe g₁ ∧
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe (k * g₁ * k⁻¹) =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe g₁ ∧
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe g₁⁻¹ =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe g₁ ∧
    |pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe g₁| ≤
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe 1 ∧
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β 0 N4Probe g₁ =
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N4Probe ∧
    pinnedHolonomyZ4D SU2Group (fun _ ↦ (0 : ℝ)) β β_pin N4Probe su2NegOne =
      pinnedHolonomyZ4D SU2Group (fun _ ↦ (0 : ℝ)) β β_pin N4Probe 1 := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hs_conj := charPlaq_conj SU2Group su2FundRep
  have hs_inv := charPlaq_inv SU2Group su2FundRep
  have hN0 : N4Probe 0 = 2 * 2 := rfl
  have h2n : 2 ≤ 2 := le_rfl
  have hN1 : 2 ≤ N4Probe 1 := by decide
  refine ⟨twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv SU2Group hN1 hs hs_conj β β_pin g₁ g₂,
    pinnedHolonomyZ4D_pos SU2Group hs β β_pin g₁,
    pinnedHolonomyZ4D_conj SU2Group hs hs_conj β β_pin k g₁,
    pinnedHolonomyZ4D_inv SU2Group hN1 hs hs_conj hs_inv β β_pin g₁,
    abs_pinnedHolonomyZ4D_le_one_50_3_c SU2Group hN0 h2n hN1 hs hs_conj hs_inv β β_pin g₁,
    pinnedHolonomyZ4D_beta_pin_zero SU2Group _ β g₁,
    pinnedHolonomyZ4D_eq_of_blind SU2Group _ β β_pin (fun _ ↦ rfl)⟩

theorem probe_pbhr_posdef_and_54_3 (β β_pin : ℝ) (g : Fin 3 → SU2Group) (c : Fin 3 → ℝ)
    (hunit : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1) :
    (0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe
        ((g j)⁻¹ * g i)) ∧
    su2AxisGroup hunit 0 = 1 ∧
    su2AxisGroup hunit Real.pi = su2NegOne ∧
    (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N4Probe 1 ≤
      ∫ t in (0 : ℝ)..Real.pi, |su2PinnedMeanCurrent4D β β_pin N4Probe hunit t|) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hs_conj := charPlaq_conj SU2Group su2FundRep
  have hs_inv := charPlaq_inv SU2Group su2FundRep
  have hN0 : N4Probe 0 = 2 * 2 := rfl
  have h2n : 2 ≤ 2 := le_rfl
  have hN1 : 2 ≤ N4Probe 1 := by decide
  have hend := su2AxisGroup_endpoints_and_inv hunit 0
  exact ⟨pinnedHolonomyZ4D_posDef_50_3_b SU2Group hN0 h2n hN1 hs hs_conj hs_inv β β_pin g c,
    hend.1, hend.2.1,
    su2_pinned_mean_current_integral_bound_54_3 hN0 h2n hN1 β β_pin hunit⟩

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DProbe
