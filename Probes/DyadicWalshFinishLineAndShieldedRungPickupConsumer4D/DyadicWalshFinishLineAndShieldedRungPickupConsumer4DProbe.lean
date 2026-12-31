/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

/-!
# Consumer Probe for `DyadicWalshFinishLineAndShieldedRungPickupConsumer4D`

Instantiates `trajCondExpectW_denom_pos`, `trajCondExpectW_const_eq`,
`pyrCondExpect_finestSlice_shield_all_outsides`,
`trajCondExpect_signed_exp_le_step_of_roughProb`,
`foil_roughProb_breaks_exp_target`, and
`clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshRungTerms` on `SU2Group`, and prints the
kernel axioms of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

namespace Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerProbe

noncomputable section

/-- Concrete `SU(2)` check of `trajCondExpectW_denom_pos`, `trajCondExpectW_const_eq`, and
    `foil_roughProb_breaks_exp_target`. -/
theorem probe_su2_trajCondExpectW_and_foil
    (ω : TrajLink4D (cube4 2) 1 → SU2Group) :
    0 < (∫ _u_in : Subtype (fun _ : TrajLink4D (cube4 2) 1 ↦ True) → SU2Group,
      (1 : ℝ) ∂(trajSetHaar SU2Group (cube4 2) 1 (fun _ ↦ True))) ∧
    trajCondExpectW SU2Group (cube4 2) 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ True)
      (fun _ ↦ (7 : ℝ)) ω = 7 ∧
    Real.exp (1 * (0 + 0)) <
      (1 - (1 / 2 : ℝ)) * Real.exp (1 * 0) +
        (1 / 2 : ℝ) * Real.exp (1 * (0 + 2 * 1)) := by
  have hden := trajCondExpectW_denom_pos SU2Group (cube4 2) 1
    (weight := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_lt_one) (fun _ ↦ True) ω
  have hc := trajCondExpectW_const_eq SU2Group (cube4 2) 1
    (weight := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_lt_one) (fun _ ↦ True) 7 ω
  have hfoil : Real.exp (1 * (0 : ℝ)) < (1 / 2 : ℝ) * Real.exp (2 * 1 * 1) := by
    -- THE LIBRARY'S FORM (2026-12-10, the hand entry): the staged text proved `3 ≤ exp (2 * 1 * 1)`
    -- and closed with `linarith`, which failed: the step that clears the denominator of the
    -- negated goal rewrites its `exp (2 * 1 * 1)` to `exp 2`, a different atom from the one in
    -- the hypothesis. The argument is brought to `2` first, on both sides.
    have he : (2 * 1 * 1 : ℝ) = 2 := by norm_num
    rw [mul_zero, Real.exp_zero, he]
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  exact ⟨hden, hc, foil_roughProb_breaks_exp_target (by norm_num) hfoil⟩

/-- Concrete `SU(2)` check of `pyrCondExpect_finestSlice_shield_all_outsides` constants. -/
theorem probe_su2_pyrCondExpect_shield_constants :
    ∃ (D_sh : ℕ) (C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 := by
  have ha_max : (1 / (10 ^ 18 : ℝ)) ≤
      1 / (10 ^ 17 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) ^ 2) := by
    have hd : su2IsCompactConnectedSimpleLieGroup.repDim = 2 := rfl
    rw [hd]
    norm_num
  obtain ⟨D_sh, _, _, _, _, C_sh, θ_sh, hD, _, _, _, _, _, hC, hθ0, hθ1, _⟩ :=
    pyrCondExpect_finestSlice_shield_all_outsides su2IsCompactConnectedSimpleLieGroup
      (a_ker := 1 / (10 ^ 18 : ℝ)) (by norm_num) ha_max (C_lip := 1) zero_le_one
  exact ⟨D_sh, C_sh, θ_sh, hD, hC, hθ0, hθ1⟩

/-- Concrete `SU(2)` check of `trajCondExpect_signed_exp_le_step_of_roughProb` at `E = Set.univ`
    (`ε_rough = 0`). -/
theorem probe_su2_signed_exp_clean
    (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (V : Link4D (cube4 2) → SU2Group) (ω : TrajLink4D (cube4 2) 1 → SU2Group) :
    trajCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      aSeq β₀ (cube4 2) 1 (fun _ ↦ True) (fun _ ↦ Real.exp (2 * (1 / 16 : ℝ))) V ω ≤
      Real.exp (2 * ((1 / 16 : ℝ) + 0)) ∧
    trajCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      aSeq β₀ (cube4 2) 1 (fun _ ↦ True) (fun _ ↦ Real.exp (-2 * (1 / 16 : ℝ))) V ω ≤
      Real.exp (2 * ((1 / 16 : ℝ) + 0)) := by
  refine trajCondExpect_signed_exp_le_step_of_roughProb SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq aSeq β₀ (cube4 2) 1
    (fun _ ↦ True) (d_j := fun _ ↦ (1 / 16 : ℝ)) continuous_const
    (a := 2) (ε_sh := 1 / 16) (ε_rough := 0) (B := 1)
    (by norm_num) zero_le_one MeasurableSet.univ
    (fun _ ↦ by simp) V ω ?_
  have h0 : ((Set.univ : Set (TrajLink4D (cube4 2) 1 → SU2Group))ᶜ.indicator
      fun _ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := by
    funext _; simp
  rw [h0]
  have hc0 : trajCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      aSeq β₀ (cube4 2) 1 (fun _ ↦ True) (fun _ ↦ (0 : ℝ)) V ω = 0 :=
    trajCondExpect_const SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
      aSeq β₀ (cube4 2) 1 (fun _ ↦ True) V ω 0
  rw [hc0, mul_zero, mul_zero]

end

end Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerProbe

#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.trajCondExpectW_denom_pos
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.trajCondExpectW_const_eq
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.abs_trajCondExpectW_diff_le_of_event
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.pyrCondExpect_sub_lower_wideSliceRefPickup_le
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.smoothCoarseCollarSet
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.measurableSet_smoothCoarseCollarSet
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.stepSetCondExpect_near_wideSliceRefPickup_of_eq_cube4
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.pyrCondExpect_finestSlice_shield_all_outsides
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.trajCondExpect_exp_abs_le_of_shield_and_event
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.trajCondExpect_signed_exp_le_step_of_roughProb
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.foil_roughProb_breaks_exp_target
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.uvWindow_mgf_and_compl_of_walshRungTerms_public
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.clayComplete4D_of_lastCold_twoLoopLaw_and_walshRungTerms
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshRungTerms
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D.clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshRungTerms
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerProbe.probe_su2_trajCondExpectW_and_foil
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerProbe.probe_su2_pyrCondExpect_shield_constants
#print axioms Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumerProbe.probe_su2_signed_exp_clean
