/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D

/-!
# Positive KAT and Axiom Probe for `NestedShellGroupRoughContractionAndDyadicRungSum4D`
-/

set_option autoImplicit false

namespace Aperanton.NestedShellGroupRoughContractionProbe

open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D

/-- Trivial identity conditional-expectation tower on `Unit` for KAT verification. -/
def unitCondTower : CondExpectTower Unit where
  E _ f := f
  globalE f := f ()
  E_const _ _ _ := rfl
  globalE_const _ := rfl
  E_add _ _ _ _ := rfl
  globalE_add _ _ := rfl
  E_smul _ _ _ _ := rfl
  globalE_smul _ _ := rfl
  E_mono := fun _ {_ _} h ω ↦ h ω
  globalE_mono := fun {_ _} h ↦ h ()
  E_tower _ _ _ := rfl
  globalE_tower _ _ := rfl

/-- `K1`: Degenerate `θ = 0` (`m₀ = 0`) and `θ = 1 / 2` checks of `exists_dyadicCutoff_pow_le`,
    `dyadicRungSum_le_quartic`, and `polylogShellCount_achieves_quartic_fading`. -/
theorem kat1_dyadic_rung_sum_and_polylog_shells :
    (∃ m₀ : ℕ, (1 / 2 : ℝ) ^ (2 ^ m₀) ≤ (1 / 256 : ℝ)) ∧
    ((∑ j ∈ Finset.range 5, ((1 / 16 : ℝ) ^ j) * dyadicRungFadingTerm 0 0 4 j) ≤
      ((16 / 15 : ℝ) * (((2 : ℝ) ^ 0) ^ 4) + 8 * 0 * ((128 : ℝ) ^ 0)) / ((4 : ℝ) ^ 4)) ∧
    ((1 / 2 : ℝ) ^ 16 ≤ 1 / ((2 : ℝ) ^ 4)) := by
  refine ⟨exists_dyadicCutoff_pow_le (by norm_num) (by norm_num),
    dyadicRungSum_le_quartic le_rfl le_rfl zero_le_one (by norm_num) (by norm_num) 5,
    polylogShellCount_achieves_quartic_fading (by norm_num) (by norm_num) (by norm_num) ?_⟩
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp 1
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ Real.exp 1)
    rwa [Real.log_exp] at hl
  push_cast
  linarith

/-- `K2`: Concrete check of `cleanShellGroup_centered_reduction` on `unitCondTower`. -/
theorem kat2_unit_tower_clean_reduction :
    let Φ : Unit → ℝ := fun _ ↦ 3
    let χ₁ : Unit → ℝ := fun _ ↦ 1
    let Ψ : Unit → ℝ := fun ω ↦ (Φ ω - 3) * (1 - χ₁ ω)
    (∀ ω, |Ψ ω| ≤ 2 * 3 * (1 - χ₁ ω)) ∧
    |((unitCondTower.E 1 Φ () - unitCondTower.globalE Φ) -
      (unitCondTower.E 1 Ψ () - unitCondTower.globalE Ψ))| ≤ 0 := by
  intro Φ χ₁ Ψ
  have h := cleanShellGroup_centered_reduction unitCondTower
    (Φ := Φ) (χ₁ := χ₁) (B := 3) (c := 3) (ε₁ := 0)
    (fun _ ↦ by norm_num [Φ]) (by norm_num) (fun _ ↦ by norm_num [χ₁])
    (fun _ ↦ by norm_num [unitCondTower, Φ, χ₁])
  refine ⟨h.1, ?_⟩
  have h2 := h.2 le_rfl ()
  refine h2.trans ?_
  norm_num

/-- `K3`: Degenerate `C_ball = 0, G_sub = G_span = Set.univ` check of
    `ymExpect4D_spanningCutSet_subexp_mgf_of_quartic_subEvent` on `SU2Group` (`ψ = 0`). -/
theorem kat3_su2_zero_field_subexp_mgf :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2)
      ((Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator fun U ↦
        Real.exp ((((1 : ℝ) * 1)⁻¹ * (((1 : ℕ) : ℝ) ^ 4)) *
          |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred
            SU2Group (charPlaq SU2Group su2FundRep) 0 2 1 (fun _ _ ↦ 0) 0 U|)) ≤
      Real.exp 1 + 0 := by
  have h := ymExpect4D_spanningCutSet_subexp_mgf_of_quartic_subEvent
    SU2Group (continuous_charPlaq SU2Group su2FundRep) 0 (M := 2) (R := 1) le_rfl
    (ψ := fun _ _ ↦ 0) (fun _ ↦ continuous_const) 0
    (B_ψ := 0) (C_ball := 0) (c_R := 1) (C_ann₀ := 1)
    (fun _ ↦ by simp) (fun _ ↦ by simp) zero_lt_one le_rfl (by norm_num)
    (G_span := Set.univ) (G_sub := Set.univ) MeasurableSet.univ MeasurableSet.univ
    (fun U _ ↦ annulusCondCentred_le_quartic_on_subEvent SU2Group
      (charPlaq SU2Group su2FundRep) 0 (M := 2) (R := 1) le_rfl (fun _ _ ↦ 0) 0
      (C_ball := 0) le_rfl (G_sub := Set.univ)
      (fun _ _ _ ↦ by
        unfold Aperanton.UVCompositeOperatorLocalization4D.ballCondExpect
          Aperanton.ClaySpecLatticeVariance4D.fieldMean ymExpect4D
        simp) (U := U) trivial)
  have hdiff : (Set.univ \ Set.univ : Set (Link4D (cube4 2) → SU2Group)) = ∅ :=
    Set.sdiff_self
  rw [hdiff] at h
  have hemp : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2)
      ((∅ : Set (Link4D (cube4 2) → SU2Group)).indicator fun _ ↦ (1 : ℝ)) = 0 := by
    unfold ymExpect4D; simp
  rw [hemp, zero_mul] at h
  exact h

#print axioms kat1_dyadic_rung_sum_and_polylog_shells
#print axioms kat2_unit_tower_clean_reduction
#print axioms kat3_su2_zero_field_subexp_mgf

end Aperanton.NestedShellGroupRoughContractionProbe
