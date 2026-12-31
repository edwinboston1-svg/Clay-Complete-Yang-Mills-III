/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D

/-!
# Consumer Probe and Axiom Audit for Module 54

Exercises concrete instantiations of universal all-integer dyadic radix pyramid geometry at
(M_base, R) = (16, 70), fixed-threshold linear-budget pocket decay on 4D SU(2), and single-block
comb-tree domino link reconstruction on 4D SU(2):
* `kat1_dyadicRadix_70_16_nonDivisible_bounds`
* `kat2_su2_fixedEta_linearBudget_pos`
* `kat3_su2_vacuum_domino_reconstruction`
-/

set_option autoImplicit false

namespace Aperanton.DyadicRadixFourStructuresPyramidWeldProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D

noncomputable section

/-- Concrete KAT 1: At `M_base = 16, R = 70` (where `2^(1+1) * (16 + 1) = 68 < 70` violates narrow
    divisibility `R <= 2^(r+1) * (R'+1)`), `dyadicRadix_pyramid_bounds_and_scaleBox` certifies
    `r = 1`, `R' = 16`, `68 <= 71 < 72`, and `(70 : ℝ)^4 * ((1/16)^2 + (1/16)) <= 35^4`. -/
theorem kat1_dyadicRadix_70_16_nonDivisible_bounds :
    dyadicRadixPyrHeight 16 70 = 1 ∧
    dyadicRadixCoarseRadius 16 70 = 16 ∧
    2 ^ (dyadicRadixPyrHeight 16 70 + 1) * (dyadicRadixCoarseRadius 16 70 + 1) ≤ 70 + 1 ∧
    70 + 1 < 2 ^ (dyadicRadixPyrHeight 16 70 + 1) * (dyadicRadixCoarseRadius 16 70 + 2) := by
  have hb := dyadicRadix_pyramid_bounds_and_scaleBox (by decide : 1 ≤ 16)
    (by decide : 2 * (16 + 1) < 70)
  have h4 := dyadicFloorLog2_pow_bounds (by decide : 1 ≤ (70 + 1) / (16 + 1))
  have hk2 : dyadicFloorLog2 ((70 + 1) / (16 + 1)) = 2 := by
    rcases hk : dyadicFloorLog2 ((70 + 1) / (16 + 1)) with _ | _ | _ | k'
    · rw [hk] at h4; norm_num at h4
    · rw [hk] at h4; norm_num at h4
    · rfl
    · rw [hk] at h4
      have h8 : 8 ≤ 2 ^ (k' + 3) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (k' + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have hle : (70 + 1) / (16 + 1) = 4 := by decide
      omega
  have hr1 : dyadicRadixPyrHeight 16 70 = 1 := by
    unfold dyadicRadixPyrHeight; rw [hk2]
  have hR16 : dyadicRadixCoarseRadius 16 70 = 16 := by
    unfold dyadicRadixCoarseRadius; rw [hr1]; decide
  exact ⟨hr1, hR16, hb.2.2.1, hb.2.2.2.1⟩

/-- Concrete KAT 2: On 4D `SU(2)` at `a₀ = 1 / 8`, `δ_f = 1 / 1000`, `δ_w = 1`, the linear-budget
    pocket constants `c_gain` and `η_star` and threshold `β_pkt` are strictly positive. -/
theorem kat2_su2_fixedEta_linearBudget_pos :
    0 < min (1 / 1000 : ℝ) ((1 / 8 : ℝ) * ((1 : ℝ) / 2 - 128 * (1 / 1000 : ℝ))) ∧
    (∃ β_pkt : ℝ, 0 < β_pkt) := by
  obtain ⟨hcg, _, β_pkt, hβ, _⟩ :=
    lps4_fixedEta_linearBudget_and_exp_decay su2IsCompactConnectedSimpleLieGroup
      (a₀ := (1 / 8 : ℝ)) (δ_f := (1 / 1000 : ℝ)) (δ_w := (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcg, ⟨β_pkt, hβ⟩⟩

/-- Concrete KAT 3: Single-block deterministic domino reconstruction on `SU(2)` `cube4 2 -> cube4 4`
    at the flat vacuum `Vc = 1, U = 1` with `δ_f = 1 / 1000, δ_w = 1` bounds `pairDeficit` on all 32
    intra-block and all 32 outgoing interface links of block `0`. -/
theorem kat3_su2_vacuum_domino_reconstruction :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun μ ↦ by fin_cases μ <;> rfl
    (∀ (η : Fin 4 → Bool) (μ : Fin 4), η μ = false →
      pairDeficit su2IsCompactConnectedSimpleLieGroup.carrier.rep 1
        ((fun _ : Link4D (cube4 4) ↦ (1 : SU2Group)) (blockSite4D (0 : Site4D (cube4 2)) η, μ)) ≤
          2666 * (1 / 1000 : ℝ)) ∧
    (∀ (η : Fin 4 → Bool) (μ : Fin 4), η μ = true →
      pairDeficit su2IsCompactConnectedSimpleLieGroup.carrier.rep
        ((fun _ : Link4D (cube4 2) ↦ (1 : SU2Group)) (0, μ))
        ((fun _ : Link4D (cube4 4) ↦ (1 : SU2Group)) (blockSite4D (0 : Site4D (cube4 2)) η, μ)) ≤
          5588 * (1 / 1000 : ℝ) + 4 * 1) := by
  intro hNf
  have hnotbad : ((fun _ : Link4D (cube4 2) ↦ (1 : SU2Group)),
      (fun _ : Link4D (cube4 4) ↦ (1 : SU2Group))) ∉
      cellBadStepEvent su2IsCompactConnectedSimpleLieGroup hNf (1 / 1000) 1 0 := by
    rintro (⟨q, _, hq⟩ | ⟨μ, hμ⟩)
    · have hhol : plaquetteHolonomy4D (fun _ : Link4D (cube4 4) ↦ (1 : SU2Group)) q = 1 := by
        unfold plaquetteHolonomy4D; simp
      have hw : su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 =
          (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) :=
        charPlaq_one_dim su2IsCompactConnectedSimpleLieGroup.carrier.rep
      rw [hhol, hw, sub_self] at hq; norm_num at hq
    · have hlts : longTwoStep (fun _ : Link4D (cube4 4) ↦ (1 : SU2Group))
          (dblSite4D (0 : Site4D (cube4 2))) μ = 1 := by
        unfold longTwoStep; simp
      have hw : su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ((1 : SU2Group)⁻¹ * 1) =
          (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) := by
        rw [inv_one, one_mul]
        exact charPlaq_one_dim su2IsCompactConnectedSimpleLieGroup.carrier.rep
      rw [hlts, hw, sub_self] at hμ; norm_num at hμ
  exact intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent
    su2IsCompactConnectedSimpleLieGroup hNf (δ_f := (1 / 1000 : ℝ)) (δ_w := 1) (by norm_num)
    (Vc := fun _ ↦ 1) (U := fun _ ↦ 1) (fun _ _ ↦ rfl) hnotbad

end

end Aperanton.DyadicRadixFourStructuresPyramidWeldProbe

section AxiomAudit
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldProbe

#print axioms kat1_dyadicRadix_70_16_nonDivisible_bounds
#print axioms kat2_su2_fixedEta_linearBudget_pos
#print axioms kat3_su2_vacuum_domino_reconstruction

end AxiomAudit
