import Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D

/-!
# Probe of the finish line from the endpoint bounds and one cold box (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D

/- PROBE 1 (the bed of the tilt form at the forms 1 and 4, the middle tilt): the logarithm of
   the mixture is strictly above the mixture of the logarithms. -/
example :
    (1 - (1 / 2 : ℝ)) * Real.log 1 + (1 / 2 : ℝ) * Real.log 4 <
      Real.log ((1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 4) :=
  log_mixture_gt_of_ne one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/- PROBE 2 (the first two hypotheses of the weld hold root 958's conclusion): from the one
   cold box and the endpoint bounds as the weld types them, unbounded cold. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀) {C_rem : ℝ} {N₁ : ℕ} (hN₁ : 0 < N₁)
    (hbox :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ lastColdOf G L N₁)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  (unboundedCold_and_stepRow_of_one_cold_box_at_entrance_and_endpoint_bounds L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl (M₀ := M₀) hM₀_ge hN₁ hbox
    hend).1
