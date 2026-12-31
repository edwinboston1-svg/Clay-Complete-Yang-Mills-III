/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedSliceStiffnessTwoLoopStep4D

/-!
# Consumer Probe for `IntegratedSliceStiffnessTwoLoopStep4D`

Instantiates Task B2 (`(d2)` Part 2)'s Caswell-Jones `51 / 121` ratio and two-loop continuum shell
integral on `SU2Group`, symmetric chart-box `[-1, 1]` background-subtracted parity two-loop shift,
downward `(d2)` invariant drift and two-ladder shared-base amplification bounds, and Task B2
SWITCH's uniqueness of `51 / 121`, and prints the kernel footprint of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.IntegratedSliceStiffnessTwoLoopStep4D

namespace Aperanton.IntegratedSliceStiffnessTwoLoopStepProbe

noncomputable section

/-- Concrete `SU(2)` instantiation of `caswellJones_34_div_3_over_two_11_div_3_sq_eq_51_div_121`
    and `continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq`. -/
theorem probe_su2_twoLoop_ratio_and_shell :
    let F_su2 : FaithfulGaugeCarrier SU2Group 2 :=
      FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        (fun _ _ h ↦ su2_ext_iff.mpr h)
    twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup = 51 / 121 ∧
    ((17 / (24 * Real.pi ^ 2)) *
        (killingRatio su2IsCompactConnectedSimpleLieGroup) ^ 2 *
        (∫ k in (1 / 2 : ℝ)..1, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) =
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_su2) ^ 2 * Real.log 2) := by
  intro F_su2
  have hr := (caswellJones_34_div_3_over_two_11_div_3_sq_eq_51_div_121
    su2IsCompactConnectedSimpleLieGroup).2
  have hs := (continuum4DShell_twoLoop_coeff_eq_51_div_121_mul_c1_sq
    su2IsCompactConnectedSimpleLieGroup F_su2 rfl
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).1
  have hlog : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  rw [hlog] at hs
  exact ⟨hr, hs⟩

/-- Concrete `1D` symmetric box `[-1, 1]` instantiation of
    `boxParity_backgroundSubtracted_freeEnergy_twoLoop_le` at zero cubic/quartic vertices. -/
theorem probe_boxParity_zero_vertices {κ : ℝ} (hκ : 4 * Real.exp 0 ≤ κ) :
    let H₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    let V0 : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let Z₀ := boxIterIntegral 1 (-1) 1 (fun x ↦ Real.exp (-H₀ x))
    let Z_κ := boxIterIntegral 1 (-1) 1
      (fun x ↦ Real.exp (-(H₀ x + V0 x / Real.sqrt κ + V0 x / κ)))
    |((-Real.log (Z_κ / Z₀)) - (-Real.log (Z_κ / Z₀))) - (-((1 / 2 : ℝ) * 0 * 1 ^ 2)) / κ| ≤
      (0 * 1 ^ 4) / κ + (10 * (0 + 0 + 1) ^ 4 * Real.exp (0 + 0)) / κ ^ 2 := by
  intro H₀ V0 Z₀ Z_κ
  have hκ_max : max 1 (4 * ((0 : ℝ) + 0 + 1) ^ 4 * Real.exp (0 + 0)) ≤ κ := by
    rw [max_le_iff]
    have h4 : (1 : ℝ) ≤ 4 * Real.exp 0 := by norm_num
    refine ⟨h4.trans hκ, ?_⟩
    simpa using hκ
  have hH_c : Continuous H₀ := ((continuous_apply 0).pow 2).div_const 2
  have hev : ∀ x : Fin 1 → ℝ, H₀ (-x) = H₀ x := fun x ↦ by
    dsimp only [H₀]; simp only [Pi.neg_apply]; ring
  exact boxParity_backgroundSubtracted_freeEnergy_twoLoop_le
    (R := 1) (M₃ := 0) (M₄ := 0) (F := 1) (c₂_quad := 0) (C_quart := 0)
    one_pos le_rfl le_rfl hκ_max
    hH_c continuous_const continuous_const hev (fun _ ↦ by simp [V0]) (fun _ ↦ rfl)
    (fun _ _ ↦ by simp [V0]) (fun _ _ ↦ by simp [V0])
    hH_c continuous_const continuous_const hev (fun _ ↦ by simp [V0]) (fun _ ↦ rfl)
    (fun _ _ ↦ by simp [V0]) (fun _ _ ↦ by simp [V0])
    (by simp [V0])

/-- Concrete instantiation of `twoLadder_sharedBase_stiffness_diff_bounds` for identity step. -/
theorem probe_twoLadder_identity (r : ℕ) :
    (∏ _j ∈ Finset.range r, (1 : ℝ)) * ((12 : ℝ) - 10) ≤ 12 - 10 ∧
    (∏ _j ∈ Finset.range r, (1 : ℝ)) ≤ Real.exp (∑ _j ∈ Finset.range r, ((1 : ℝ) - 1)) := by
  have h := twoLadder_sharedBase_stiffness_diff_bounds r (fun _ u ↦ u)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 10) (fun _ ↦ 12)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ {v u} _ ↦ ⟨by linarith, by linarith⟩)
  exact ⟨(h.1 (by norm_num)).1, h.2.2⟩

/-- Concrete `SU(2)` instantiation of
    `stepInvariant_and_twoPointMatch_uniquely_force_51_div_121`. -/
theorem probe_su2_stepInvariant_forces_51_div_121 :
    twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup = 51 / 121 := by
  refine (stepInvariant_and_twoPointMatch_uniquely_force_51_div_121
    su2IsCompactConnectedSimpleLieGroup (c_AF := 1) (Λ_YM := 1) (Λ' := 1)
    (κ' := twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup) (B := 0)
    one_pos one_pos one_pos
    (by rw [twoLoopRatio4D_eq]; norm_num) ?_).2
  exact Eventually.of_forall fun r ↦ by simp

end

end Aperanton.IntegratedSliceStiffnessTwoLoopStepProbe

#print axioms Aperanton.IntegratedSliceStiffnessTwoLoopStepProbe.probe_su2_twoLoop_ratio_and_shell
#print axioms Aperanton.IntegratedSliceStiffnessTwoLoopStepProbe.probe_boxParity_zero_vertices
#print axioms Aperanton.IntegratedSliceStiffnessTwoLoopStepProbe.probe_twoLadder_identity
#print axioms Aperanton.IntegratedSliceStiffnessTwoLoopStepProbe.probe_su2_stepInvariant_forces_51_div_121
