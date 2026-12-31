/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

/-!
# Probe & Compiled Countermodels for `Spin4kAndQuotientBridgeIIDuhamelCollar4D`
-/

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DProbe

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
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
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
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

noncomputable section

/-- **K1:** Concrete `Spin(8)` (`Spin4kGroup 2`) pure representation-change collapse (`r_K = 1 / 2 ≠
    1`, `ρ = 1 / 2`, `bridgeIIPlaqActionDiff = pureRepChangePlaqDiff`, Bridge-I `= 0`),
    `SimplyConnectedSpace` on `UnivCover`, and explicit collar plaquette bound
    `(ballCollarPlaqFinset M 1 0).card ≤ 20736` (`768 * 3^3 = 20736`). -/
theorem k1_spin8_pure_bridgeII_collapse_and_collar_bound :
    SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≠ 1 ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    (∀ (β_G α β_sc : ℝ) (u : Spin4kGroup 2),
      @bridgeIIPlaqActionDiff (Spin4kGroup 2) (Spin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (MonoidHom.id (Spin4kGroup 2))
        (identityKerFin (Spin4kGroup 2)).fintype
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_G α β_sc u =
      pureRepChangePlaqDiff (spin4kDiracFaithfulCarrier 2 le_rfl) (MonoidHom.id (Spin4kGroup 2))
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β_G β_sc u) ∧
    (∀ (M : ℕ) [NeZero M], (ballCollarPlaqFinset M 1 0).card ≤ 20736) := by
  have hw := spin8_bridgeII_collarDuhamel_and_clayComplete4D_weld
  have hsp := spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl
  refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hsp.2.2.2.1, fun M _ ↦ ?_⟩
  have hc := hw.2.2.2.2.1 M 1 0
  omega

/-- **K2:** Concrete `SU(2)` verification at `t = 1 / 2` of `duhamelBridgePlaq` = `ymExpect4D`,
    `W₀ = W₁ = 1` exact vanishing (`= 0`) of `ballCondExpect` collar difference, and constant-`1`
    single-plaquette quartic defect variance domination on `SU(2) → SO(3)`. -/
theorem k2_su2_duhamelBridgePlaq_collarZero_and_singlePlaqVar :
    (∀ (M : ℕ) [NeZero M] (Φ : (Link4D (cube4 M) → SUNGroup 2) → ℝ),
      duhamelActionExpect (linkHaar4D (SUNGroup 2) (cube4 M))
        (wilsonAction4D (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 4)
        (wilsonAction4D (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) 1)
        Φ (1 / 2) =
      ymExpect4D (SUNGroup 2)
        (duhamelBridgePlaq (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) 4 1 (1 / 2))
        1 (cube4 M) Φ) ∧
    (ballCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 2 8 1 0
        (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (plaquetteHolonomy4D U (originPlaq4D 8))) (fun _ ↦ 1) -
      ballCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 2 8 1 0
        (fun U ↦ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (plaquetteHolonomy4D U (originPlaq4D 8))) (fun _ ↦ 1) = 0) ∧
    ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 5 (cube4 8)
        (fun U ↦ (cubeQuarticDefectField (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 0 U -
          fieldMean (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 5 (cube4 8)
            (cubeQuarticDefectField (sunFaithfulGaugeCarrier 2 le_rfl)
              so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1)) ^ 2) ≤
      plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 5 8 1 := by
  have hsF := (faithful_wilsonPlaq_laws (sunFaithfulGaugeCarrier 2 le_rfl)).2.1
  have hsP := so3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq.comp
    sun2ToSO3Group_continuous_surjective_compat.1
  refine ⟨fun M _ Φ ↦
      (duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq hsF hsP 4 1 (1 / 2)
        (M := M)).2.2 Φ,
    sub_self _,
    su2_so3_collarDuhamel_and_clayComplete4D_weld.2.2.2.2.2.1 5 8 1⟩

/-- **K3 (Compiled Countermodel to Forged 1):**
    Along the surjective cover `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3`, `sheetWeight ... 0 1 ≤
    1 / 2`, hence `sheetWeight ... 0 1 ≠ 1` (refuting replacing `∀ z : π_G.ker, z = 1` by
    `Function.Surjective π_G` in `B2DC1a`). -/
theorem k3_forged1_countermodel_su2_so3_sheetWeight_ne_one :
    Function.Surjective sun2ToSO3Group ∧
    @sheetWeight (SUNGroup 2) (SONGroup 3) _ _ _ 2
      (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype 0 1 ≤
        1 / 2 ∧
    @sheetWeight (SUNGroup 2) (SONGroup 3) _ _ _ 2
      (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype 0 1 ≠ 1 := by
  have hle := su2_so3_collarDuhamel_and_clayComplete4D_weld.2.2.2.2.1
  exact ⟨sun2ToSO3Group_continuous_surjective_compat.2.1, hle, fun h1 ↦ by linarith⟩

/-- **K4 (Compiled Countermodel to Forged 2):**
    At `R = 0` (`0 ≤ 0`, violating `1 ≤ R`) on `cube4 4`, edge `1` of `originPlaq4D 4` has base site
    `shiftSite4D 0 0` at `torusInfDist 4 0 = 1 > 0`, hence `¬ ballLinkPred 4 0 0 (plaqEdgeLink4D
    (originPlaq4D 4) 1)`. -/
theorem k4_forged2_countermodel_radius_zero_edge_outside_ball :
    0 ≤ (0 : ℕ) ∧
    ¬ ballLinkPred 4 0 0 (plaqEdgeLink4D (originPlaq4D 4) 1) := by
  refine ⟨le_rfl, ?_⟩
  unfold ballLinkPred plaqEdgeLink4D originPlaq4D torusInfDist
  intro hle
  have h0 : torusCoordDist 4 ((0 : Site4D (cube4 4)) 0)
      (shiftSite4D (0 : Site4D (cube4 4)) 0 0) ≤ 0 :=
    (Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist 4 ((0 : Site4D (cube4 4)) μ)
      (shiftSite4D (0 : Site4D (cube4 4)) 0 μ)) (Finset.mem_univ 0)).trans hle
  have hval : torusCoordDist 4 ((0 : Site4D (cube4 4)) 0)
      (shiftSite4D (0 : Site4D (cube4 4)) 0 0) = 1 := by decide
  omega

/-- **K5 (Compiled Countermodel to Forged 3):**
    On `SU(2) → SO(3)`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`, and replacing `-5 / 8` by `0` leaves
    a non-zero 1-loop Feynman-gauge plaquette tadpole residual on every `X ≠ 0` in `F₂.lieAlg`. -/
theorem k5_forged3_countermodel_su2_so3_shift_ne_zero :
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ≠ 0 ∧
    (∀ X : (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg, X ≠ 0 →
      ((1 : ℝ) / 24) * (1 / (2 * (1 : ℝ))) *
        (∑ i : Fin (Aperanton.KillingBasisForceIdentity4D.lieDim
            so3IsCompactConnectedSimpleLieGroup),
          (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
              so3IsCompactConnectedSimpleLieGroup *
              (Matrix.trace (quarticTadpoleCross X.1
                (((coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                  so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                  sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2).symm
                    (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i)).1))).re -
            (Matrix.trace (quarticTadpoleCross
              (coverLieEquiv (sunFaithfulGaugeCarrier 2 le_rfl)
                so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
                sun2ToSO3Carrier_continuous_surjective_finiteKer.1
                sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
                sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 X).1
              (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i).1)).re)) ≠ 0) := by
  have hsh := coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths
  have hfoil := su2_so3_unshifted_quarticTadpole_nonzero_foil (β_G := 1) one_pos
  exact ⟨hsh.2.2.2.2.1, hsh.2.2.2.2.2, fun X hX h0 ↦
    hfoil.2.2 X hX ((hfoil.2.1 X).symm.trans h0)⟩

/-- **K6 (Compiled Countermodel to Forged 4):**
    On `Spin(8)` (`Spin4kGroup 2`), `killingCouplingRatio F₈ L₈ = 1 / 2 ≠ 1` and
    `killingCouplingRatio F₈ L₈ * β + Δ ≠ 1 * β + Δ` at every `β ≠ 0` (refuting replacing
    `killingCouplingRatio F₈ L₈` by naive unit ratio `1` in `Spin(8)` `hcold_sc`). -/
theorem k6_forged4_countermodel_spin8_couplingRatio_ne_one :
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≠ 1 ∧
    ∀ (β Δ : ℝ), β ≠ 0 →
      killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) * β + Δ ≠ 1 * β + Δ := by
  have hr := (spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl).1
  refine ⟨hr, (by rw [hr]; norm_num), fun β Δ hβ heq ↦ hβ ?_⟩
  rw [hr] at heq
  linarith

/-- **K7 (`§9BK.4` Smooth Constant-Field `U_unif ∈ shiftedSpanningCutSetGoodEvent4D` Witness):**
    On `SU2Group`, for every `0 < ε₀`, there exist `M_min ≥ 3` and `c₀ > 0` such that for all
    `M ≥ M_min` and `R ≥ 1`, `SCHF4`'s smooth constant magnetic field `U_const` lies in
    `shiftedSpanningCutSetGoodEvent4D F_su2 ε₀ M (R + 2) 0` while keeping an `M, R`-uniform
    plaquette cell shift `c₀ / 48 > 0` (demonstrating why `B2DC2d` & `CollarDuhamelLayer3AHyp`
    integrate a `W`-dependent collar majorant `η_col W` in `L²` rather than demanding a
    `W`-uniform constant across `G_span`). -/
theorem k7_su2_constField_mem_shiftedSpanningCutSet_with_uniform_shift
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (M_min : ℕ) (c₀ : ℝ), 3 ≤ M_min ∧ 0 < c₀ ∧
      ∀ (M : ℕ) [NeZero M], M_min ≤ M → ∀ (R : ℕ),
        ∃ U_const : Link4D (cube4 M) → SU2Group,
          U_const ∈ shiftedSpanningCutSetGoodEvent4D
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              (fun _ _ h ↦ su2_ext_iff.mpr h)) ε₀ M (R + 2) 0 ∧
          c₀ / 48 ≤
            plaqCubeCellField
              (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
                (fun _ _ h ↦ su2_ext_iff.mpr h)).wilsonPlaq (0 : Site4D (cube4 M)) (fun _ ↦ 1) -
            plaqCubeCellField
              (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
                (fun _ _ h ↦ su2_ext_iff.mpr h)).wilsonPlaq (0 : Site4D (cube4 M)) U_const := by
  obtain ⟨M_min, c₀, hM3, hc₀_pos, _, hfoil⟩ :=
    spanningCutSet_zeroThreshold_and_constField_foils_4d.{0}.2 hε₀
  refine ⟨M_min, c₀, hM3, hc₀_pos, fun M _ hM R ↦ ?_⟩
  have hR2 : 1 ≤ R + 2 := by omega
  obtain ⟨_q, U_const, _, hmem, _, _, hgap⟩ := hfoil M hM hR2
  have hsh0 : Aperanton.Peristrophe.shiftConfig (-(0 : Site4D (cube4 M))) U_const = U_const := by
    funext e
    rcases e with ⟨x, μ⟩
    have h := Aperanton.Peristrophe.shiftConfig_apply (G := SU2Group)
      (-(0 : Site4D (cube4 M))) U_const x μ
    have hx : x + -(0 : Site4D (cube4 M)) = x := by rw [neg_zero, add_zero]
    rw [hx] at h
    exact h
  refine ⟨U_const, ?_, hgap 0⟩
  unfold shiftedSpanningCutSetGoodEvent4D
  simp only [Set.mem_ofPred_eq, hsh0]
  exact hmem

end

#print axioms k1_spin8_pure_bridgeII_collapse_and_collar_bound
#print axioms k2_su2_duhamelBridgePlaq_collarZero_and_singlePlaqVar
#print axioms k3_forged1_countermodel_su2_so3_sheetWeight_ne_one
#print axioms k4_forged2_countermodel_radius_zero_edge_outside_ball
#print axioms k5_forged3_countermodel_su2_so3_shift_ne_zero
#print axioms k6_forged4_countermodel_spin8_couplingRatio_ne_one
#print axioms k7_su2_constField_mem_shiftedSpanningCutSet_with_uniform_shift

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DProbe
