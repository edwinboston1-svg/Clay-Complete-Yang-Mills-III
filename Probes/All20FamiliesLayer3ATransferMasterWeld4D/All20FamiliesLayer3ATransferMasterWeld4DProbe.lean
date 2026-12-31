/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

/-!
# Probe & Compiled Countermodels for `All20FamiliesLayer3ATransferMasterWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesLayer3ATransferMasterWeld4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

noncomputable section

/-- **K1:** Concrete `9 + 1 + 10 = 20` Layer-3A partition and sample tag checks across all three
    regimes (`SU(3)`, `Spin(8)`, `SO(3)`). -/
theorem k1_three_way_partition_and_sample_tags :
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦ isCyclicSCTag20 t = true)).card = 9 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isCyclicSCTag20 t = false ∧ isQuotientTag20 t = false)).card = 1 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isQuotientTag20 t = true)).card = 10 ∧
    isCyclicSCTag20 (CompactSimpleGaugeFamily.suSC 2 (by decide)).tag = true ∧
    isCyclicSCTag20 CompactSimpleGaugeFamily.e8.tag = true ∧
    (CompactSimpleGaugeFamily.spinDeven 2 le_rfl).tag = .spinDeven ∧
    isQuotientTag20 (CompactSimpleGaugeFamily.psp 1 le_rfl).tag = true := by
  have hp := card_all20_three_way_layer3A_partition
  exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, rfl, rfl, rfl⟩

/-- **K2:** Concrete `SU(2)` (`Δβ_1loop = 0`, `r_K = 1`, `ρ = 1`) versus `SU(2) → SO(3)`
    (`Δβ_1loop = -5 / 8 ≠ 0`, `r_K = 4`, `ρ = 32 / 3`) dichotomy. -/
theorem k2_su2_and_so3_concrete_dichotomy :
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    let hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
    SimplyConnectedSpace (SUNGroup 2) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    killingCouplingRatio F₂ L₂ = 1 ∧
    killingAmplitudeRatio F₂ L₂ = 1 ∧
    killingCouplingRatio F₂ L₃ = 4 ∧
    killingAmplitudeRatio F₂ L₃ = 32 / 3 ∧
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 = -5 / 8 := by
  have hd := su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1⟩

/-- **K3 (Compiled Countermodel to Forged 1):**
    `F = CompactSimpleGaugeFamily.spinDeven 2 le_rfl` (`Spin(8)`) satisfies `F.pi1Order = 1` yet
    `isCyclicSCTag20 F.tag = false ≠ true`, and its faithful Dirac carrier `F_dir` versus chiral
    `L_sp` has `killingCouplingRatio = 1 / 2 ≠ 1` and `killingAmplitudeRatio = 1 / 2 ≠ 1`. -/
theorem k3_forged1_countermodel_spin8_not_cyclicSC_and_ratio_half :
    let F := CompactSimpleGaugeFamily.spinDeven 2 le_rfl
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F_dir := spin4kDiracFaithfulCarrier 2 le_rfl
    F.pi1Order = 1 ∧
    isCyclicSCTag20 F.tag = false ∧
    killingCouplingRatio F_dir L_sp = 1 / 2 ∧
    killingCouplingRatio F_dir L_sp ≠ 1 ∧
    killingAmplitudeRatio F_dir L_sp = 1 / 2 ∧
    killingAmplitudeRatio F_dir L_sp ≠ 1 := by
  have hsp := spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero 2 le_rfl
  exact ⟨rfl, rfl, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩

/-- **K4 (Compiled Countermodel to Forged 2):**
    Along the continuous surjective non-injective cover `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3`,
    pulling back `F₃ = sonFaithfulGaugeCarrier 3 (by decide)` CANNOT yield any
    `FaithfulGaugeCarrier (SUNGroup 2) 3` agreeing with `F₃.rep.ρ ∘ sun2ToSO3Group`. -/
theorem k4_forged2_countermodel_so3_pullback_not_faithful :
    let F₃ := sonFaithfulGaugeCarrier 3 (by decide)
    Continuous sun2ToSO3Group ∧
    Function.Surjective sun2ToSO3Group ∧
    ¬ ∃ F_sc : FaithfulGaugeCarrier (SUNGroup 2) 3,
        ∀ u : SUNGroup 2, F_sc.rep.ρ u = F₃.rep.ρ (sun2ToSO3Group u) := by
  intro F₃
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  have hfinG : (sun2ToSO3Group.ker : Set (SUNGroup 2)).Finite := by
    refine L₂.hCenter_finite.subset ?_
    have hcl : IsClosed (sun2ToSO3Group.ker : Set (SUNGroup 2)) :=
      isClosed_eq hpG.1 continuous_const
    rcases L₂.hClosedNormal_dichotomy sun2ToSO3Group.ker
      (MonoidHom.normal_ker _) hcl with htop | hle
    · exfalso
      refine L₃.carrier.not_mul_comm fun a b ↦ ?_
      obtain ⟨ua, rfl⟩ := hpG.2.1 a
      obtain ⟨ub, rfl⟩ := hpG.2.1 b
      have ha1 : sun2ToSO3Group ua = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ua)
      have hb1 : sun2ToSO3Group ub = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ub)
      rw [ha1, hb1]
    · exact hle
  let _ : Fintype sun2ToSO3Group.ker := hfinG.fintype
  obtain ⟨⟨z, hz_ne⟩, _, _⟩ := nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0}
    so3_not_simplyConnectedSpace_and_guard_refusal.1 sun2ToSO3Group hpG.1 hpG.2.1
  refine ⟨hpG.1, hpG.2.1, ?_⟩
  rintro ⟨F_sc, hρ⟩
  have hz1 : sun2ToSO3Group z.1 = 1 := MonoidHom.mem_ker.mp z.2
  have heq : F_sc.rep.ρ z.1 = F_sc.rep.ρ 1 := by
    rw [hρ z.1, hρ 1, hz1, map_one]
  exact hz_ne (Subtype.ext (F_sc.faithful heq))

/-- **K5 (Compiled Countermodel to Forged 3):**
    On `SU(2) → SO(3)`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`, and replacing `-5 / 8` by `0` leaves
    a non-zero 1-loop Feynman-gauge plaquette tadpole residual on every `X ≠ 0` in `F₂.lieAlg`. -/
theorem k5_forged3_countermodel_su2_so3_shift_ne_zero :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    let hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 = -5 / 8 ∧
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 ≠ 0 ∧
    (∀ X : F₂.lieAlg, X ≠ 0 →
      let Φ := coverLieEquiv F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2
      ((1 : ℝ) / 24) * (1 / (2 * (1 : ℝ))) *
        (∑ i : Fin (Aperanton.KillingBasisForceIdentity4D.lieDim L₃),
          (killingCouplingRatio F₂ L₃ *
              (Matrix.trace (quarticTadpoleCross X.1 ((Φ.symm (canonicalLieBasis L₃ i)).1))).re -
            (Matrix.trace (quarticTadpoleCross (Φ X).1 (canonicalLieBasis L₃ i).1)).re)) ≠ 0) := by
  have hsh := coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths
  have hfoil := su2_so3_unshifted_quarticTadpole_nonzero_foil (β_G := 1) one_pos
  refine ⟨hsh.2.2.2.2.1, hsh.2.2.2.2.2, fun X hX h0 ↦
    hfoil.2.2 X hX ((hfoil.2.1 X).symm.trans h0)⟩

/-- **K6 (Compiled Countermodel to Forged 4):**
    At `ℓ_conf = 0` (`0 ≤ (0 : ℝ)`), `twoLoopSpacing 0 M₁ m = 0` for every `(M₁, m)`, violating
    `0 < twoLoopSpacing ℓ_conf M₁ m`. -/
theorem k6_forged4_countermodel_zero_confScale_collapses_spacing :
    (0 : ℝ) ≤ 0 ∧
    (∀ (M₁ m : ℕ), twoLoopSpacing 0 M₁ m = 0) ∧
    ¬ 0 < twoLoopSpacing 0 1 0 := by
  refine ⟨le_rfl, fun M₁ m ↦ ?_, ?_⟩
  · unfold twoLoopSpacing
    exact zero_div _
  · unfold twoLoopSpacing
    rw [zero_div]
    exact lt_irrefl 0

end

#print axioms isCyclicSCTag20
#print axioms card_all20_three_way_layer3A_partition
#print axioms pullbackFaithfulCarrierOfBijective
#print axioms pullbackFaithfulCarrierOfBijective_laws
#print axioms simplyConnected_faithful_layer3A_unconditional
#print axioms nineCyclicSC_families_layer3A_unconditional
#print axioms spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero
#print axioms bridgeIIPlaqSupBound
#print axioms sheetTamed_and_bridgeII_measurable_and_sup_bounds
#print axioms MinimalLayer3AGoodEventHyp
#print axioms hlayer3A_transfer_of_minimal_goodEvent_hyp
#print axioms all20_universalCover_layer3A_master_dichotomy
#print axioms spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A
#print axioms centralCover_clusterFree_clayComplete4D_of_minimal_layer3A
#print axioms su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld
#print axioms k1_three_way_partition_and_sample_tags
#print axioms k2_su2_and_so3_concrete_dichotomy
#print axioms k3_forged1_countermodel_spin8_not_cyclicSC_and_ratio_half
#print axioms k4_forged2_countermodel_so3_pullback_not_faithful
#print axioms k5_forged3_countermodel_su2_so3_shift_ne_zero
#print axioms k6_forged4_countermodel_zero_confScale_collapses_spacing

end Aperanton.All20FamiliesLayer3ATransferMasterWeld4DProbe
