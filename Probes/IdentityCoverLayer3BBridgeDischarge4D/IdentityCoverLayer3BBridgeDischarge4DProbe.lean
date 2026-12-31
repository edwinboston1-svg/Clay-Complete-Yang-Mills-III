import Aperanton.IdentityCoverLayer3BBridgeDischarge4D

/-!
# Probe of round R8

K1: IB1 at a point. K2: IB3 at the scalar tag and the level five. K2b: below its switch level the
raw field is zero. K3: the statement of IC3 with its third hypothesis replaced by the reduced
one, proved by IB7.

Round R8 (the Clay-synthesis page, sections 9R and its landing record). 2026-11-28.
Written by the script s3/repair/r8/gen_r8.mjs from the text of the library.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3BBridgeDischarge4DProbe

open Filter Topology MeasureTheory Finset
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
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D

noncomputable section

/-- K1: at the identity cover the tamed plaquette function is the plaquette function. -/
theorem k1_tamed_plaquette_at_the_identity_cover
    {G : Type*} [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) [Fintype (MonoidHom.id G).ker]
    (s : G → ℝ) (β α : ℝ) (u : G) :
    sheetTamedCoverPlaq F_sc (MonoidHom.id G) s β α u = s u := by
  rw [sheetTamedCoverPlaq_monoidHom_id]

/-- K2: IB3 at the scalar tag and the level five. -/
theorem k2_ib3_at_the_scalar_tag_and_level_five
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hsw : idcSwitchLevel base (embedTag4D .scalar0pp) ≤ 5)
    (hmean : ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ 5)
      (cube4 (twoLoopTorusSide M₁ K 5))
      (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j)
          (cube4 (twoLoopTorusSide M₁ K j)))
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base) (embedTag4D .scalar0pp) 5 0) = 0) :
    centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ 5)⁻¹ ^ (p_uv (embedTag4D .scalar0pp)))
        (twoLoopBetaSchedule G L β_cross δβ 5) (cube4 (twoLoopTorusSide M₁ K 5))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv (embedTag4D .scalar0pp) 5) =
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j)
          (cube4 (twoLoopTorusSide M₁ K j)))
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base) (embedTag4D .scalar0pp) 5 :=
  centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K base p_uv hsw hmean

/-- K2b: below its switch level the raw field of a channel is zero. -/
theorem k2b_raw_field_zero_below_the_switch_level
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) (hlt : m < idcSwitchLevel base α)
    (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m x U = 0 := by
  unfold idcRawField
  simp only [ite_eq_right (not_le.mpr hlt)]

/-- K3: the statement of IC3 with its third hypothesis replaced by the reduced one. -/
theorem k3_ic3_statement_with_the_reduced_hypothesis
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_red : Layer3BIdentityCoverReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_reduced L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_red

end

end Aperanton.IdentityCoverLayer3BBridgeDischarge4DProbe
