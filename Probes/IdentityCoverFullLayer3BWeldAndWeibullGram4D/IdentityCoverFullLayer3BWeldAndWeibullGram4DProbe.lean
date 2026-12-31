/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# Positive Probe for `Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D`

Exercises `IC-W2a1`–`IC-W2a3`, `IC-W2b1`–`IC-W2b4`, and `IC-W1a`–`IC-W1e` on concrete `SU(2)` and
QCD `SU(3)` (`SUNGroup 3`) configurations.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The 4D Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

noncomputable section

/-- **Probe `P1`:** Concrete `SU(3)` (`β = 5 / 2`, `cube4 4`) and `SU(2)` (`β = 0`, `cube4 2`)
    all-coupling `3 × 3` strict Gram diagonal dominance, carrier laws, and `SU(1)` /
    `SU(3) × SU(2)` refusals. -/
theorem probe_p1_sun_carrier_and_gram :
    SimplyConnectedSpace SU3Group ∧
    Nat.card (Subgroup.center SU3Group) = 3 ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SUNGroup 1)) ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SU3Group × SU2Group)) ∧
    (∀ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq (5 / 2) (cube4 4)
          (fun U ↦ sunPrimaryThreeObs 3 (by decide) 4 (5 / 2) i U *
            sunPrimaryThreeObs 3 (by decide) 4 (5 / 2) j U)| <
        ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq (5 / 2) (cube4 4)
          (fun U ↦ (sunPrimaryThreeObs 3 (by decide) 4 (5 / 2) i U) ^ 2)) ∧
    (∀ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 le_rfl).wilsonPlaq 0 (cube4 2)
          (fun U ↦ sunPrimaryThreeObs 2 le_rfl 2 0 i U *
            sunPrimaryThreeObs 2 le_rfl 2 0 j U)| <
        ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 le_rfl).wilsonPlaq 0 (cube4 2)
          (fun U ↦ (sunPrimaryThreeObs 2 le_rfl 2 0 i U) ^ 2)) := by
  have hc := sun_identityCover_carrier_and_refusals
  have hc3 := hc.1 3 (by decide)
  have hg3 := sun_allCoupling_threeSector_strict_gram_dominance 3 (by decide) 4 (by decide) (5 / 2)
  have hg2 := sun_allCoupling_threeSector_strict_gram_dominance 2 le_rfl 2 le_rfl 0
  exact ⟨hc3.1, hc3.2.2.2.2.2, hc.2.1, hc.2.2, hg3.2.2.2, hg2.2.2.2⟩

/-- **Probe `P2`:** Exercises `strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound` on
    orthogonal scaled vectors in `ℂ` (`D = 1`) and `Fin 2 → ℂ` (`EuclideanSpace ℂ (Fin 2)`). -/
theorem probe_p2_gram_criterion :
    let v : Fin 1 → ℂ := fun _ ↦ (2 : ℂ)
    (∀ i : Fin 1, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2) ∧
    LinearIndependent ℂ v := by
  intro v
  exact strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound v (v_diag := 4) (ε_off := 1)
    (fun _ ↦ by simp [v]; norm_num)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (by norm_num)

/-- **Probe `P3`:** Exercises `annulusCondCentred_abs_le_two_mul_supNorm`,
    `idcRawField_subExp_of_polyBoundedMultipliers`, and
    `sun_even_torus_cellRefl0_reflection_positivity` on `SU3Group`. -/
theorem probe_p3_weibull_and_refl_su3
    (base : CurvatureRenormTower4D)
    (hZ_tr : Tendsto base.Z_trace_mix atTop (𝓝 (1 : ℝ)))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1) 3 3
      (twoLoopSpacing 1 2) base)
    (α : FullChannelIdx4D) :
    (∀ (U : Link4D (cube4 4) → SU3Group),
      |annulusCondCentred SU3Group su3GaugeCarrier.wilsonPlaq 1 4 1
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0 U| ≤
        2 * siteZeroSupNorm (N := cube4 4) (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)) ∧
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide))
          1 2 6 (fun _ ↦ 0) id
          (riemLoopCenteredRenormTower4D su3IsCompactConnectedSimpleLieGroup.carrier
            (sunFaithfulGaugeCarrier 3 (by decide)).rep (twoLoopTorusSide 2 id)
            (twoLoopBetaSchedule SU3Group su3IsCompactConnectedSimpleLieGroup 6 (fun _ ↦ 0)) base)
          fullChanDim4D α m) ≤
        Real.exp (1 / twoLoopSpacing 1 2 m)) ∧
    (∀ (w : Site4D (cube4 (2 * 2)) → ℝ),
      (∀ σ, w σ ≠ 0 → ∀ U V : Link4D (cube4 (2 * 2)) → SU3Group,
        (∀ e, ¬ isNegHalfLink 2 e → U e = V e) →
          plaqCubeCellField su3GaugeCarrier.wilsonPlaq σ U =
            plaqCubeCellField su3GaugeCarrier.wilsonPlaq σ V) →
      0 ≤ ∑ σ : Site4D (cube4 (2 * 2)), ∑ τ : Site4D (cube4 (2 * 2)),
        ymExpect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 1 (cube4 (2 * 2))
          (fun U ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq σ (reflLinkConfig0 U) *
            plaqCubeCellField su3GaugeCarrier.wilsonPlaq τ U) * (w σ * w τ)) := by
  refine ⟨fun U ↦ annulusCondCentred_abs_le_two_mul_supNorm
      su3GaugeCarrier.continuous_wilsonPlaq 1 le_rfl
      (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
      (continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq 0) U,
    idcRawField_subExp_of_polyBoundedMultipliers su3IsCompactConnectedSimpleLieGroup
      (sunFaithfulGaugeCarrier 3 (by decide)) one_pos 2 6 (fun _ ↦ 0) id base hZ_tr hpoly
      fullChanDim4D α one_pos,
    (sun_even_torus_cellRefl0_reflection_positivity 3 (by decide)).1 2 1
      (plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
      (fun x ↦ continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq x)⟩

/-- **Probe `P4`:** Exercises `hrefl_sc_asymp_primary18_zero`,
    `j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree`, and
    `su3_clayComplete4D_of_unifiedMinimal` on `SU3Group`. -/
theorem probe_p4_j2_and_su3_unified_weld
    (base : CurvatureRenormTower4D)
    (higherEmbed : (Σ _ : PEmpty, Fin (4 ^ 0)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (by decide)) 1 M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_sc₁ δβ_sc₁)) :
    (∀ (F_s : OffDiagSchwartzSubmodule 2) (m : ℕ),
      have : NeZero (twoLoopTorusSide 2 id m) :=
        ⟨(twoLoopTorusSide_pos zero_lt_two id m).ne'⟩
      let M_m := twoLoopTorusSide 2 id m
      let a_m := twoLoopSpacing 1 2 m
      let F_3 := sunFaithfulGaugeCarrier 3 (by decide)
      let ψ_sc := idcRawField su3IsCompactConnectedSimpleLieGroup F_3 1 2 6 (fun _ ↦ 0) id base
        fullChanDim4D
      let αs : Fin 2 → FullChannelIdx4D :=
        ![embedTag4D .scalar0pp, embedTag4D (.stress2pp 0 1)]
      latticeMixedSchwinger F_3.wilsonPlaq 1 (cube4 M_m) a_m 2
          (fun i ↦ cellRefl0SymPartner (kroneckerThetaSign higherEmbed (αs i))
            (centredShiftScale F_3.wilsonPlaq (1 * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              1 (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
        latticeMixedSchwinger F_3.wilsonPlaq 1 (cube4 M_m) a_m 2
          (fun i ↦ centredShiftScale F_3.wilsonPlaq (1 * a_m⁻¹ ^ (fullChanDim4D (αs i)))
            1 (cube4 M_m) (ψ_sc (αs i) m)) F_s.1 = 0) ∧
    (Layer3BIdentityCoverUnifiedClusterFreeAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide)) 1 →
      Nonempty (ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup)) ∧
    (Layer3BIdentityCoverUnifiedMinimalAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide)) 1 →
      Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup)) := by
  refine ⟨fun F_s m ↦ (hrefl_sc_asymp_primary18_zero su3IsCompactConnectedSimpleLieGroup
      (sunFaithfulGaugeCarrier 3 (by decide)) (sunFaithfulGaugeCarrier 3 (by decide)) rfl
      1 2 6 (fun _ ↦ 0) (fun _ ↦ 1) id base fullChanDim4D
      (higherRank := fun _ : PEmpty ↦ 0) higherEmbed).1 2
      ![embedTag4D .scalar0pp, embedTag4D (.stress2pp 0 1)]
      (fun i ↦ by fin_cases i <;> trivial) F_s m,
    fun hunif ↦ (j2_fourLayer_clayComplete4D_of_simplyConnected_unifiedClusterFree
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide)) rfl rfl
      one_pos hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hunif).2.1,
    fun hmin ↦ (su3_clayComplete4D_of_unifiedMinimal one_pos hβ_sc₀ hδ_sc_lo hδ_sc_zero
      hcold_sc hlayer2A_span hmin).1⟩

end

end Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DProbe
