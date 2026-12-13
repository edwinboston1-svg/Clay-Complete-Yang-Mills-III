/-
  Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D
  The grounded theory with its gap along the chain of the matching form: from the cold two-loop
  schedule up to the four clauses, and the four structures with the gap of the first.
-/
import Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
import Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The grounded theory with the gap of the cold box, from the matching form

The welds between the cold two-loop schedule and the matching form S1★ are restated with the gap
of the grounded theory in the conclusion and without the Layer 3B hypothesis, which the grounded
theory does not use. Each statement is the statement of the weld named in it; each proof is the
weld's proof with its last call replaced by the call of the restated weld below it.

* `groundedGap_of_coldTwoLoopAsymptotic_schedule`, `groundedGap_of_lastCold_twoLoopAsymptotics`,
  `groundedGap_of_lastCold_forward_twoLoop_summable_steps`,
  `groundedGap_of_lastCold_oneStep_matching`, `groundedGap_of_lastCold_oneStep_matching_at_the_bar`,
  `groundedGap_of_lastCold_twoLadder_matching`,
  `groundedGap_of_lastCold_twoLadder_matching_self_growing`,
  `groundedGap_of_lastCold_twoLadder_matching_four_clauses`: the chain.
* `groundedGap_of_fourClauses`: **the matching form with the Layer 2A span gives a grounded theory
  whose gap is `log (20 / 17) / ℓ_conf`.**
* `clayComplete4D_four_structures_with_gap_of_fourClauses`: the four structures from the four
  clauses, the first with its gap.
-/

namespace Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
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
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
open Aperanton.LastColdOneStepSignFromTheWindow4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.CorrelatorFormOfTheMatchingFinishLine4D
open Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
open Aperanton.LastColdStepRemainderFromASecondOrderBound4D
open Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D
open Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D
open Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D
open Aperanton.LogSumOfLevelsCurvaturePlusSpread4D
open Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D
open Filter Topology
open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D

noncomputable section

/-- The grounded theory with its gap from a cold schedule with the two-loop law. -/
theorem groundedGap_of_coldTwoLoopAsymptotic_schedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {Λ : ℝ} (hΛ : 0 < Λ) (β_lat : ℕ → ℝ)
    (hasymp : Tendsto
      (fun m : ℕ ↦
        β_lat m / F_sc.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hcold_ev : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  obtain ⟨m₀, β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero, _, _, hcold_sc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F_sc hℓ hM₀_pos hΛ β_lat hasymp hcold_ev
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀_pos m₀).ne'⟩
  exact groundedGap_of_spanningCutSet_simplyConnected L F_sc hplaq hcR hℓ
    (M₀ := dyadicConfBase M₀ m₀) hβ_sc₀ hδ_lo hδ_zero hcold_sc hlayer2A_span

/-- The grounded theory with its gap from the two-loop law of the last cold schedule. -/
theorem groundedGap_of_lastCold_twoLoopAsymptotics
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hasymp_lastCold : Tendsto
      (fun m : ℕ ↦
        dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  have hcold_all : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    Eventually.of_forall fun m ↦ by
      rw [hplaq]
      exact dyadicLastColdSchedule_cold G L hM₀_pos m
  exact groundedGap_of_coldTwoLoopAsymptotic_schedule L F_sc hplaq hcR hℓ hΛ
    (dyadicLastColdSchedule G L M₀) hasymp_lastCold hcold_all hlayer2A_span

/-- The grounded theory with its gap from summable two-loop steps of the last cold schedule. -/
theorem groundedGap_of_lastCold_forward_twoLoop_summable_steps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (err : ℕ → ℝ) (hsum : Summable err)
    (hfloor : ∀ᶠ m : ℕ in atTop,
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m| ≤ err m)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨_, Λ, ⟨hΛ_pos, hhasymp⟩, _⟩ :=
    unboundedCold_and_transmutation_of_lastCold_summable_steps L F_sc hℓ hM₀ err hsum
      hfloor hstep
  exact groundedGap_of_lastCold_twoLoopAsymptotics L F_sc hplaq hcR hℓ hΛ_pos hhasymp
    hlayer2A_span

/-- The grounded theory with its gap from the one-step matching of the box tests. -/
theorem groundedGap_of_lastCold_oneStep_matching
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w c D : ℝ} (ε : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hc : 0 < c) (hD : 0 ≤ D) (hε0 : ∀ m, 0 ≤ ε m) (hεs : Summable ε)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hcross : ∀ m, m₀ ≤ m →
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) =
        1 / 80)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hwin : ∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w)
    (hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (dyadicLastColdSchedule G L M₀ (m + 1)))
          (2 ^ m * M₀)| ≤ ε m)
    (hgrow : ∀ m, m₀ ≤ m → c * ((m : ℝ) + 1) ≤ dyadicLastColdSchedule G L M₀ m)
    (hinc : ∀ m, m₀ ≤ m →
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m| ≤ D)
    (hfloor : ∀ m, m₀ ≤ m → faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hν
  have hstep_pt : ∀ m, m₀ ≤ m →
      |Lseq (m + 1) - Lseq m - faithfulOneLoopSlope F_sc * Real.log 2 - ν / Lseq m| ≤
        lastColdError Lseq r ν κ ε m₀ m := by
    intro m hm
    have hone : |S (Lseq (m + 1)) - Lseq m| ≤ ε m / κ :=
      abs_step_sub_le_of_matching
        (B := fun m β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
        (L := Lseq) (bar := 1 / 80) hκ (hcross m hm)
        (hcross (m + 1) (by omega)) (hslope m hm) (hwin m hm) (hmatch m hm)
    have hLm : 0 < Lseq m := lt_of_lt_of_le (by positivity) (hgrow m hm)
    have hLm1 : 0 < Lseq (m + 1) := lt_of_lt_of_le (by positivity) (hgrow (m + 1) (by omega))
    have h := abs_lastCold_twoLoop_step_le (L := Lseq) (S := S) (r := r)
      (γ := faithfulOneLoopSlope F_sc * Real.log 2) (ν := ν) hS hone hLm hLm1
    unfold lastColdError
    split_ifs
    exact h
  have hsum : Summable (lastColdError Lseq r ν κ ε m₀) :=
    summable_lastColdError hκ hc hD hε0 hεs hrs hgrow hinc
  have hfloor_ev : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F_sc ≤ Lseq m :=
    eventually_atTop.mpr ⟨m₀, fun m hm => hfloor m hm⟩
  have hstep_ev : ∀ᶠ m : ℕ in atTop,
      |Lseq (m + 1) - Lseq m - faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / Lseq m| ≤
          lastColdError Lseq r ν κ ε m₀ m :=
    eventually_atTop.mpr ⟨m₀, fun m hm => hstep_pt m hm⟩
  exact groundedGap_of_lastCold_forward_twoLoop_summable_steps L F_sc hplaq hcR hℓ
    (lastColdError Lseq r ν κ ε m₀) hsum hfloor_ev hstep_ev hlayer2A_span

/-- The grounded theory with its gap from the one-step matching at the exact bar. -/
theorem groundedGap_of_lastCold_oneStep_matching_at_the_bar
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w c D : ℝ} (ε : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hc : 0 < c) (hD : 0 ≤ D) (hε0 : ∀ m, 0 ≤ ε m) (hεs : Summable ε)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hwin : ∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w)
    (hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (dyadicLastColdSchedule G L M₀ (m + 1)))
          (2 ^ m * M₀)| ≤ ε m)
    (hgrow : ∀ m, m₀ ≤ m → c * ((m : ℝ) + 1) ≤ dyadicLastColdSchedule G L M₀ m)
    (hinc : ∀ m, m₀ ≤ m →
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m| ≤ D)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hcross : ∀ m, m₀ ≤ m →
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) =
        1 / 80 := fun m _ => swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    (eventually_floor_of_linear_growth (b := faithfulOneLoopSlope F_sc) hc hgrow)
  have hfloor : ∀ m, max m₀ m₁ ≤ m →
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m :=
    fun m hm => hm₁ m (le_trans (le_max_right _ _) hm)
  have up : ∀ m, max m₀ m₁ ≤ m → m₀ ≤ m := fun m hm => le_trans (le_max_left _ _) hm
  exact groundedGap_of_lastCold_oneStep_matching L F_sc hplaq hcR hℓ S r ε (max m₀ m₁)
    hκ hc hD hε0 hεs hrs hS (fun m hm => hcross m (up m hm)) (fun m hm => hslope m (up m hm))
    (fun m hm => hwin m (up m hm)) (fun m hm => hmatch m (up m hm))
    (fun m hm => hgrow m (up m hm)) (fun m hm => hinc m (up m hm)) hfloor hlayer2A_span
   

/-- The grounded theory with its gap from the two-ladder matching. -/
theorem groundedGap_of_lastCold_twoLadder_matching
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w c D : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hc : 0 < c) (hD : 0 ≤ D) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hwin : ∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w)
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
    (hgrow : ∀ m, m₀ ≤ m → c * ((m : ℝ) + 1) ≤ dyadicLastColdSchedule G L M₀ m)
    (hinc : ∀ m, m₀ ≤ m →
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m| ≤ D)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    (eventually_floor_of_linear_growth (b := w) hc hgrow)
  set m₂ := max m₀ m₁ with hm₂
  have up : ∀ m, m₂ ≤ m → m₀ ≤ m := fun m hm => le_trans (le_max_left _ _) hm
  have hmatch : ∀ m, m₂ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m := by
    intro m hm
    have hm0 := up m hm
    have hLm1 : 0 < Lseq (m + 1) :=
      lt_of_lt_of_le (by positivity) (hgrow (m + 1) (by omega))
    have hwL : w ≤ Lseq m := hm₁ m (le_trans (le_max_right _ _) hm)
    have hSnn : 0 ≤ S (Lseq (m + 1)) := by
      have := abs_le.mp (hwin m hm0)
      linarith [this.1]
    exact abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G L.carrier.continuous_wilsonPlaq m
      hLm1.le hSnn (htwo m hm0)
  exact groundedGap_of_lastCold_oneStep_matching_at_the_bar L F_sc hplaq hcR hℓ S r
    (fun m => 3 * δ m) m₂ hκ hc hD (fun m => by have := hδ0 m; positivity)
    (hδs.mul_left 3) hrs hS (fun m hm => hslope m (up m hm)) (fun m hm => hwin m (up m hm))
    hmatch (fun m hm => hgrow m (up m hm)) (fun m hm => hinc m (up m hm)) hlayer2A_span
   

/-- The grounded theory with its gap from the two-ladder matching, the schedule growing by
itself. -/
theorem groundedGap_of_lastCold_twoLadder_matching_self_growing
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hwin : ∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w)
    (hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (dyadicLastColdSchedule G L M₀ (m + 1)))
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  set γ : ℝ := faithfulOneLoopSlope F_sc * Real.log 2 with hγdef
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hνdef
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := mul_pos hc₁ hlog2
  have hν : 0 ≤ ν := by rw [hνdef]; exact mul_nonneg (by positivity) hlog2.le
  have hLpos : ∀ m, 0 < Lseq m := fun m => by
    have hN : 0 < 2 ^ m * M₀ := Nat.mul_pos (pow_pos two_pos m) hM₀
    exact lastColdOf_pos G L hN
  have hmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  -- the one-step matching and the one-step bound
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hone : ∀ m, m₀ ≤ m → |S (Lseq (m + 1)) - Lseq m| ≤ 3 * δ m / κ := fun m hm =>
    abs_step_sub_le_of_matching
      (B := fun m β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
      (L := Lseq) (bar := 1 / 80) (ε := fun m => 3 * δ m) hκ
      (swapDefect4D_dyadicLastCold_eq_bar L hM₀ m)
      (swapDefect4D_dyadicLastCold_eq_bar L hM₀ (m + 1)) (hslope m hm) (hwin m hm) (hmatch m hm)
  -- late increments
  have hδlim : ∀ᶠ m in atTop, δ m < κ * γ / 12 :=
    hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  have hrlim : ∀ᶠ m in atTop, |r (Lseq (m + 1))| < γ / 4 :=
    hrs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m₃, hm₃⟩ := eventually_atTop.mp (hδlim.and hrlim)
  set m₄ := max m₀ m₃ with hm₄
  have hinc_bounds : ∀ m, m₄ ≤ m →
      γ / 2 ≤ Lseq (m + 1) - Lseq m ∧ Lseq (m + 1) - Lseq m ≤ 3 * γ / 2 + ν / Lseq 0 := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm3 : m₃ ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨hδm, hrm⟩ := hm₃ m hm3
    have hb := increment_bounds_of_step (L := Lseq) (S := S) (r := r) (γ := γ) (ν := ν)
      (e := 3 * δ m / κ) hS hν (hLpos (m + 1)) (hone m hm0)
    have he : 3 * δ m / κ ≤ γ / 4 := by
      rw [div_le_iff₀ hκ]
      nlinarith
    have hνL : ν / Lseq (m + 1) ≤ ν / Lseq 0 :=
      div_le_div_of_nonneg_left hν (hLpos 0) (hmono (Nat.zero_le _))
    constructor <;> linarith [hb.1, hb.2]
  have hgrow : ∀ m, 2 * m₄ + 1 ≤ m → γ / 4 * ((m : ℝ) + 1) ≤ Lseq m :=
    linear_growth_of_increments hγ (fun m hm => (hinc_bounds m hm).1) (hLpos m₄)
  set m₅ := 2 * m₄ + 1 with hm₅
  have up : ∀ m, m₅ ≤ m → m₀ ≤ m := fun m hm => by
    have : m₀ ≤ m₄ := le_max_left _ _
    omega
  have up4 : ∀ m, m₅ ≤ m → m₄ ≤ m := fun m hm => by omega
  have hD : 0 ≤ 3 * γ / 2 + ν / Lseq 0 := by
    have := div_nonneg hν (hLpos 0).le
    linarith
  have hinc : ∀ m, m₅ ≤ m → |Lseq (m + 1) - Lseq m| ≤ 3 * γ / 2 + ν / Lseq 0 := by
    intro m hm
    obtain ⟨h1, h2⟩ := hinc_bounds m (up4 m hm)
    rw [abs_le]
    constructor <;> linarith
  exact groundedGap_of_lastCold_oneStep_matching_at_the_bar L F_sc hplaq hcR hℓ S r
    (fun m => 3 * δ m) m₅ hκ (by positivity : (0 : ℝ) < γ / 4) hD
    (fun m => by have := hδ0 m; positivity) (hδs.mul_left 3) hrs hS
    (fun m hm => hslope m (up m hm)) (fun m hm => hwin m (up m hm))
    (fun m hm => hmatch m (up m hm)) hgrow hinc hlayer2A_span

/-- The grounded theory with its gap from the four clauses of the matching form. -/
theorem groundedGap_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hwin : ∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) :=
    monotone_lastColdOf_dyadic G L (NeZero.pos M₀)
  exact groundedGap_of_lastCold_twoLadder_matching_self_growing L F_sc hplaq hcR hℓ S r δ m₀
    hκ hδ0 hδs hrs hS hslope hwin
    (fun m hm => nonneg_of_window_of_monotone hmono hm hw (hwin m hm))
    htwo (@hlayer2A_span)

/-- **THE GAP OF THE MATCHING FORM.** The four clauses of S1★ on the last cold schedule, with the
Layer 2A span, give a grounded theory whose gap is `log (20 / 17) / ℓ_conf`. The Layer 3B
hypothesis is not asked. -/
theorem groundedGap_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L F_sc M₀)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  obtain ⟨S, r, κ, w, δ, m₀, hκ, hδ0, hδs, hrs, hS, hslope, hwin, hw, htwo⟩ := h4
  exact groundedGap_of_lastCold_twoLadder_matching_four_clauses L F_sc hplaq hcR hℓ S r δ m₀ hκ
    hδ0 hδs hrs hS hslope hwin hw htwo (@hlayer2A_span)

/-- **THE FOUR STRUCTURES FROM THE FOUR CLAUSES, THE FIRST WITH ITS GAP.** The grounded theory
with gap `log (20 / 17) / ℓ_conf`, the complete theory, the complete theory for a faithful carrier
and the correlator form of asymptotic freedom. -/
theorem clayComplete4D_four_structures_with_gap_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L F_sc M₀)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf)
    (hmgf : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (dyadicLastColdSchedule G L M₀ m) (cube4 (twoLoopTorusSide M₀ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₀ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (dyadicLastColdSchedule G L M₀ m) (twoLoopTorusSide M₀ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hmidHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hmatchHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hfb3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    (∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F' : ℕ, ∃ F_faith' : FaithfulGaugeCarrier G d_F',
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith')) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨_, h2, h3, h4'⟩ := clayComplete4D_four_structures_of_fourClauses L hfaith F_faith F_sc
    hplaq hcR hℓ h4 (@hlayer2A_span) hlayer3B_cf hmgf hUrsHyp hmidHyp hmatchHyp hfb3B
  exact ⟨groundedGap_of_fourClauses L F_sc hplaq hcR hℓ h4 (@hlayer2A_span), h2, h3, h4'⟩

end

end Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D
