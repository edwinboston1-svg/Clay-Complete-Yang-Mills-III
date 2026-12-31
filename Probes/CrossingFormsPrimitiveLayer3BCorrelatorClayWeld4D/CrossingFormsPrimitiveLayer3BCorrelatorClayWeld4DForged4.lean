import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

/-! Control 4 of `CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D`:
the row `CFP3` offered records of a window with a higher ceiling. -/

set_option autoImplicit false

noncomputable section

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
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → β_floor ≤ β_target →
        0 < ρ → ρ < 1 → 0 < γ₀ → γ₀ ≤ 1 →
        gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀ →
        ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
          ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
            {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀],
            (∀ B : ℝ, ∃ M_x : ℕ, ∃ _ : NeZero M_x, M_min ≤ M_x ∧
              ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M_x,
                B ≤ T.β_bare ∧
                InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor (β_target + 1) C_rect T) →
            (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
              CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
                ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
            (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
              PrimitiveLayer3BAtLatticeLimitHyp L
                  (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
                  (dyadicLastColdSchedule G L M₀) ∨
                SpectralLayer3BAtLatticeLimitHyp L
                  (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
                  (dyadicLastColdSchedule G L M₀)) →
            Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_windowRecords_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d} F hplaq r₀ hr₀ {B_Φ C_rect β_floor β_target ρ γ₀} hBΦ hC_rect
    hfloor_nn hfl_t hρ0 hρ1 hγ₀ hγ₀_1 hsmall ↦ ?_⟩
  obtain ⟨M_min, h8, h3, hfin⟩ :=
    h F hplaq r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hρ0 hρ1 hγ₀ hγ₀_1 hsmall
  exact ⟨M_min, h8, h3, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ hbad hfg h3B ↦
    hfin F_faith hℓ hbad hfg h3B⟩

end
