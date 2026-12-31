import Aperanton.FarGeometryCorrelatorClayWeld4D

/-! # Probe of `FarGeometryCorrelatorClayWeld4D`: known answers

Each example has a definite content; a changed definition or theorem of the module makes it fail. -/

set_option autoImplicit false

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
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.UnboundedColdCorrelatorClayWeld4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryCorrelatorClayWeld4D

noncomputable section

/-- K1. The theory that the row `FGC3` gives has a positive gap and a positive scale. -/
example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target c_lo : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        ∀ (M_x : ℕ) [NeZero M_x],
        StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M_x →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          CoverFarGeometryLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
            (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
            (Real.log (20 / 17) / ℓ_conf)) →
        ∃ Q : ClayCompleteCorrelatorYangMills4D G L,
          0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_step_exit_farGeometry_and_layer3B_atLatticeLimit L hfaith
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo} hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x _ hS hX hfg
    h3B ↦ ?_⟩
  obtain ⟨Q⟩ := h F_faith hℓ F hplaq r₀ hr₀ hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x hS hX hfg h3B
  exact ⟨Q, Q.hΔ_pos, Q.jw2_asymptotic_freedom.hΛ_YM_pos⟩

/-- K2. The bundle `FGC0` holds the far-geometry increment bound at its constant, with
    `1 ≤ C_ann₀`. -/
example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf A_G : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : CoverFarGeometryLayer2AHyp L F ℓ_conf A_G M₁ K β_sc) :
    ∃ C_ann₀ δ_uv δ_band : ℝ, 1 ≤ C_ann₀ ∧
      FarGeometryIncrementHyp L F ℓ_conf C_ann₀ δ_uv δ_band A_G M₁ K β_sc := by
  obtain ⟨C_ann₀, δ_uv, δ_band, -, -, -, -, hC₀, -, -, -, -, hOL, -⟩ := h
  exact ⟨C_ann₀, δ_uv, δ_band, hC₀, hOL⟩

/-- K3. `FGC1` followed by the library's `J1` gives the Layer-2A bundle of the four-layer
    weld from the bundle `FGC0`. -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        CoverFarGeometryLayer2AHyp L F ℓ_conf A_G M₁ K β_sc →
        CoverSubExpMGFLayer2AHyp L F ℓ_conf M₁ K β_sc := by
  obtain ⟨A_G, hAG, h⟩ := coverSpanningCutSetLayer2AHyp_of_farGeometry L
  exact ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf} hℓ {M₁} _ {K} hK {β_sc} hβ hfg ↦
    coverSubExpMGFLayer2AHyp_of_spanningCutSet L F hβ (h F hplaq hℓ hK hβ hfg)⟩

end
