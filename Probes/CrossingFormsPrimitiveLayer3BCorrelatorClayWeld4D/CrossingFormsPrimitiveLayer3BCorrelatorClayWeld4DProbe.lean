import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

/-! Probe of `CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D`: known answers.

Each example has a definite content; a changed definition or theorem of the module makes it fail. -/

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

/-- K1: a bound `C / (96 N ^ 4)` of the shift of the plaquette mean at every side `N = 2 ^ k * M`
    and every coupling meets the hypothesis of `CFP4` (with every doubling in the set). -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        ∀ {C : ℝ}, 0 < C →
        (∀ (k : ℕ) (β : ℝ),
          virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) →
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
    clayCompleteCorrelator_of_traceShift_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM {C} hC hτ hfg h3B ↦ ?_⟩
  exact h F_faith hℓ hM
    (fun {B} _ ↦ ⟨Set.univ, C, Set.infinite_univ, hC, fun k _ β _ _ _ ↦ hτ k β⟩) hfg h3B

/-- K2: the step `StepS` of the library at the large sides, with the smallness inequality of its
    tube, meets the hypotheses of `CFP2` at constant profiles: the route from the step with no
    exit. -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target c_lo ρ γ₀ : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        0 < ρ → ρ < 1 → 0 < γ₀ → γ₀ ≤ 1 →
        gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀ →
        (∀ (M_x : ℕ) [NeZero M_x], 3 * r₀ + 1 ≤ M_x →
          StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x) →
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
    clayCompleteCorrelator_of_profileStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo ρ γ₀} hBΦ hC_rect hfloor_nn hc_lo hfl_t hρ0 hρ1 hγ₀
    hγ₀_1 hsmall hS hfg h3B ↦ ?_⟩
  refine h F_faith hℓ F hplaq r₀ hr₀ (Bfun := fun _ ↦ B_Φ) (Cfun := fun _ ↦ C_rect)
    monotone_const monotone_const hBΦ hC_rect hfloor_nn hc_lo hfl_t hρ0 hρ1 hγ₀ hγ₀_1 hsmall
    (fun M_x _ hM ↦ ?_) hfg h3B
  intro β_bare hhot T hTb hT hgt
  obtain ⟨T', hb', hlen', hT', hlo⟩ :=
    hS M_x hM hhot T hTb (tube_of_profileTube G F hr₀ hBΦ hT le_rfl le_rfl) hgt
  exact ⟨T', hb', hlen', profileTube_of_tube G F hT' le_rfl le_rfl, hlo⟩

/-- K3: the theory that the row `CFP4` gives has a positive gap and a positive scale. -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        (∀ {B : ℝ}, 0 < B →
          ∃ (J_B : Set ℕ) (C_B : ℝ), J_B.Infinite ∧ 0 < C_B ∧
            ∀ k ∈ J_B, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
              swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
              virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤
                C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) →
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
        ∃ Q : ClayCompleteCorrelatorYangMills4D G L,
          0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_traceShift_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hfreq hfg h3B ↦ ?_⟩
  obtain ⟨Q⟩ := h F_faith hℓ hM hfreq hfg h3B
  exact ⟨Q, Q.hΔ_pos, Q.jw2_asymptotic_freedom.hΛ_YM_pos⟩

/-- K4: the cluster-free form alone meets the Layer-3B hypothesis of `CFP4`. -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        (∀ {B : ℝ}, 0 < B →
          ∃ (J_B : Set ℕ) (C_B : ℝ), J_B.Infinite ∧ 0 < C_B ∧
            ∀ k ∈ J_B, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
              swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
              virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤
                C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          PrimitiveLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_traceShift_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hfreq hfg h3B ↦ ?_⟩
  exact h F_faith hℓ hM hfreq hfg (fun K hK_top hKm ↦ Or.inl (h3B K hK_top hKm))

/-- K5: a step `δ > 0` with a defect of at most `1 / 75` at the coupling `δ` above the last cold
    coupling of EVERY side `2 ^ k * M` meets the hypothesis of `CFP5`. -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        ∀ {δ : ℝ}, 0 < δ →
        (∀ k : ℕ, swapDefect4D G L.carrier.wilsonPlaq
          (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) →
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
    clayCompleteCorrelator_of_defectStep_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM {δ} hδ hall hfg h3B ↦ ?_⟩
  exact h F_faith hℓ hM
    (fun {B} _ ↦ ⟨δ, hδ, Filter.Frequently.of_forall fun k ↦ Or.inr (hall k)⟩) hfg h3B

/-- K6: the kernel form at the lattice limits of a schedule gives the left side of the
    hypothesis of the rows (`CFP6` at the left disjunct). -/
example
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) {β_lat : ℕ → ℝ}
    (h : Aperanton.PrimitiveLayer3BCorrelatorRoutes4D.KernelLayer3BAtLatticeLimitHyp
      L F_sc F_faith ℓ_conf M₁ K β_lat) :
    PrimitiveLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat ∨
      SpectralLayer3BAtLatticeLimitHyp L F_sc F_faith hℓ M₁ K β_lat :=
  primitive_or_spectral_of_kernel_or_spectralAtLatticeLimit L F_sc F_faith hℓ hK_top
    (Or.inl h)

end
