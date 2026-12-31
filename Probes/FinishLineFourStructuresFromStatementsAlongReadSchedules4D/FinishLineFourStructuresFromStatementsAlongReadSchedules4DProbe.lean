import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

/- PROBE 1 (a known instance of the read family): the last cold schedule of the base `M₀` is
   read at `M₁ = M₀`, and its dyadic boxes are cold. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) {M₀ : ℕ} (hM₀ : 0 < M₀) (m : ℕ) :
    ColdReadSchedule L F_sc M₀ M₀ (dyadicLastColdSchedule G L M₀) ∧
    swapDefect4D G F_sc.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (dyadicConfBase M₀ m) ≤
      1 / 80 :=
  ⟨coldReadSchedule_lastCold L F_sc M₀,
    coldReadSchedule_cold_dyadic_boxes L F_sc hplaq hM₀ (coldReadSchedule_lastCold L F_sc M₀) m⟩

/- PROBE 2 (the list of root 960's weld has no instance): for a simply connected group whose
   carrier is faithful, S4 asked of every schedule that tends to infinity, as that weld asks
   it, is false. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ¬ (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc) :=
  not_condPlanarSquareBox_at_every_divergent_schedule L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ

/- PROBE 3 (the same for S6). -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ¬ (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc) :=
  not_logSubgridTwoLoopCoarse_at_every_divergent_schedule L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ

/- PROBE 4 (a faithful two-loop schedule whose dyadic boxes are cold is read at every base
   `M₀`). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ M₀' : ℕ) {M₁ : ℕ} {β₁ : ℝ} {δβ : ℕ → ℝ}
    (hβ₁ : 2 * faithfulOneLoopSlope F_sc ≤ β₁)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (hcold : ∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β₁ δβ m) (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ColdReadSchedule L F_sc M₀ M₁ (faithfulTwoLoopBetaSchedule F_sc β₁ δβ) ∧
    ColdReadSchedule L F_sc M₀' M₁ (faithfulTwoLoopBetaSchedule F_sc β₁ δβ) :=
  ⟨coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ_lo hδ_zero hcold,
    coldReadSchedule_of_cold_twoLoop L F_sc M₀' hβ₁ hδ_lo hδ_zero hcold⟩
