/-
  Aperanton.MainTheoremWithTheGapOfTheColdBoxFromTheNamedStatements4D
  The finish line of the seven named statements with the gap of the grounded theory in its
  conclusion: the four structures, the first with gap log (20/17) over the confinement scale.
-/
import Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The finish line of the named statements with the gap of the cold box

`clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules` gives the four structures
from the seven named statements S1 to S7 along the read schedules, the first as
`Nonempty (GroundedYangMills4D G L)`. Here the gap of that grounded theory is in the conclusion.

* `groundedGap_of_lastCold_forward_twoLoop_invSq_steps`,
  `groundedGap_of_uv_coldTilt_twoLoop_sandwich`: the two welds between the finish line and the
  two-loop law of the last cold schedule, restated with the gap and without Layer 3B.
* `groundedGap_of_uvSandwich_and_named_statements_along_read_schedules`: **S1, S2 and S3 to S6
  give a grounded theory whose gap is `log (20 / 17) / ℓ_conf`; S7 is not asked.**
* `clayComplete4D_with_gap_of_uvSandwich_and_named_statements_along_read_schedules`: the four
  structures from S1 to S7, the first with its gap.
-/

namespace Aperanton.MainTheoremWithTheGapOfTheColdBoxFromTheNamedStatements4D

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
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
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
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
open Aperanton.LastColdOneStepSignFromTheWindow4D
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
open Aperanton.Klitys
open Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D

noncomputable section

/-- The grounded theory with its gap from forward two-loop steps of the last cold schedule with
an inverse-square remainder. -/
theorem groundedGap_of_lastCold_forward_twoLoop_invSq_steps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {m_anchor : ℕ} {C_rem : ℝ}
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_uv :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ))
    (hstep_invSq : ∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ))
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
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀
      hanchor_c1 hanchor_uv hstep_invSq
  exact groundedGap_of_lastCold_twoLoopAsymptotics L F_sc hplaq hcR hℓ hΛ_pos hhasymp
    hlayer2A_span

/-- The grounded theory with its gap from the two-loop sandwich of the cold tilts above a
coupling. -/
theorem groundedGap_of_uv_coldTilt_twoLoop_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem)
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
  obtain ⟨hstep_invSq, _, _, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  have hanc_c1' : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    hanchor_c1.trans hanchor_uv_enter
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hβ_uv_pos : 0 < β_uv := lt_of_lt_of_le hc₁_pos hanchor_c1
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) := by
    have hsq : β_uv ^ (2 : ℕ) ≤ (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hβ_uv_pos.le hanchor_uv_enter 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact hanchor_rem.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  exact groundedGap_of_lastCold_forward_twoLoop_invSq_steps L F_sc hplaq hcR hℓ
    hanc_c1' hanc_uv' hstep_invSq hlayer2A_span

/-- **THE GAP FROM THE NAMED STATEMENTS.** For a simply connected compact connected simple Lie
group whose carrier is faithful: S1 (the sandwich above `β_uv`), S2 as one inequality on one box,
and S3, S4, S5, S6 at every read schedule give a grounded theory whose gap is
`log (20 / 17) / ℓ_conf`. The seventh statement is not asked. -/
theorem groundedGap_of_uvSandwich_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) atTop atTop :=
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
    have hread : ColdReadSchedule L F_sc M₀ M₁ (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) :=
      coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hK_top hread
    exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L F_sc rfl rfl
      hℓ M₁ K hβ_top hC₀ hMm huv huv1 hε₀ hmgf'
      (hUrsHyp (M₁ := M₁) K _ hK_top hread) (hmidHyp (M₁ := M₁) K _ hK_top hread)
      (hmatchHyp (M₁ := M₁) K _ hK_top hread)).2.2
  exact groundedGap_of_uv_coldTilt_twoLoop_sandwich L F_sc rfl rfl hℓ
    hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hlayer2A_span

/-- **THE FOUR STRUCTURES FROM THE SEVEN NAMED STATEMENTS, THE FIRST WITH ITS GAP.** The
conclusion of `clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules` with the
gap of the grounded theory: `log (20 / 17) / ℓ_conf`. -/
theorem clayComplete4D_with_gap_of_uvSandwich_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    (∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨_, h2, h3, h4⟩ :=
    clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules L hfaith hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand (@hmgf) (@hUrsHyp) (@hmidHyp)
      (@hmatchHyp) (@hfb3B_tl) hfb3B_lc
  exact ⟨groundedGap_of_uvSandwich_and_named_statements_along_read_schedules L hfaith hℓ
    hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand (@hmgf) (@hUrsHyp) (@hmidHyp)
    (@hmatchHyp), h2, h3, h4⟩

end

end Aperanton.MainTheoremWithTheGapOfTheColdBoxFromTheNamedStatements4D
