import Aperanton.FinishLineFromRungTermsOfThePyramid4D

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

/- PROBE 1 (the bed of root 953's pair of radius relations, a known answer): at the radius
   `4 * 3 + 1 = 13` the pair leaves the one ladder `r = 0`, `R' = 2 * 3 = 6`. -/
example {r R' : ℕ} (hlo : 2 ^ (r + 1) * (R' + 1) ≤ (4 * 3 + 1) + 1)
    (hhi : 4 * 3 + 1 ≤ 2 ^ (r + 1) * (R' + 1)) : r = 0 ∧ R' = 2 * 3 :=
  strict_rung_relations_pin_base_radius hlo hhi

/- PROBE 2 (with the base radius capped at 3, that pair has no ladder at the radius 13). -/
example : ¬ ∃ r R' : ℕ, R' ≤ 3 ∧ 2 ^ (r + 1) * (R' + 1) ≤ (4 * 3 + 1) + 1 ∧
    4 * 3 + 1 ≤ 2 ^ (r + 1) * (R' + 1) :=
  no_strict_ladder_of_capped_base_radius (by norm_num)

/- PROBE 3 (root 966's pair has a ladder at the radius 13 with base radius between 1 and 3). -/
example : ∃ r R' : ℕ, 1 ≤ R' ∧ R' ≤ 2 * 1 + 1 ∧ 2 ^ (r + 1) * (R' + 1) ≤ 13 + 1 ∧
    13 ≤ 2 ^ (r + 1) * (R' + 2) :=
  exists_ladder_shape_at_every_radius le_rfl (by norm_num)

/- PROBE 4 (the radii up to `R_small` need no ladder: root 965's pointwise bound, which is why
   S3′ asks its ladders above `R_small` only). -/
example {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) (β : ℝ)
    {M' R R_small : ℕ} [NeZero M'] (hR1 : 1 ≤ R) (hR_le : R ≤ R_small)
    {C_ann₀ : ℝ} (hC_pos : 0 < C_ann₀)
    (hC_small : 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀)
    (U : Link4D (cube4 M') → G_sc) :
    Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
      |annulusCondCentred G_sc F_sc.wilsonPlaq β M' R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 U|) ≤ Real.exp 1 :=
  (smallRadius_annulusCondCentred_exp_le F_sc β hR1 hR_le hC_pos hC_small
    (G_ev := Set.univ) MeasurableSet.univ).1 U

/- PROBE 5 (S3′ along the read schedules holds S3′ at the last cold schedule of the base, the
   schedule of the correlator structure). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₀ : ℕ} [NeZero M₀]
    (h : RungTermsAlongReadSchedulesHyp L F_sc ℓ_conf M₀) (K : ℕ → ℕ)
    (hK : Tendsto K atTop atTop) :
    RungTermsUVWindowHyp F_sc ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀) :=
  h K (dyadicLastColdSchedule G L M₀) hK (coldReadSchedule_lastCold L F_sc M₀)
