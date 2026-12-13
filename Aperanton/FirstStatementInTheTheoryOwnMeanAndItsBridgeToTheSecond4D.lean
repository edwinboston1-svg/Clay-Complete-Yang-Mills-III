/-
  Aperanton.FirstStatementInTheTheoryOwnMeanAndItsBridgeToTheSecond4D
  The first statement of the finish line, in its matching form, typed as one statement in the
  theory's own mean, and the bridge between it and the second statement in the same form.
-/
import Aperanton.SecondStatementInTheTheoryOwnMean4D
import Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D

set_option linter.style.header false

/-!
# The first statement in the theory's own mean, and its bridge to the second

## What it binds
The one-step comparison in the theory's own mean `meanMatching` (twice the log of Wilson's mean
of the exponential of the top-rung remainder on the half box, minus the same on the full box),
the second statement in the mean `SecondStatementInTheMean`, the last cold schedule
`dyadicLastColdSchedule`, the step law `LastColdSummableTwoLoopSteps`, the four clauses
`LastColdMatchingFourClauses`, the sandwich by cold tilts `UVColdTiltTwoLoopSandwichAboveHyp`.

## What it proves
* `FM1` (`meanMatching_lastCold_eq`). Along the last cold schedule, at every width and every
  coupling `β' ≥ 0`: the one-step comparison of `β'` on the doubled side against the last cold
  coupling `β_m` is the box test of the doubled side at `β'` minus the bar `1/80`.
* `FM2` (`FirstStatementInTheMean`, `firstStatementInTheMean_iff_summableTwoLoopSteps`). THE
  FIRST STATEMENT IS ONE STATEMENT IN THE MEAN: with
  `c_m = β_m + c₁ log 2 + (51/121) c₁² log 2 / β_m`, a summable `e` and, eventually, the floor
  `c₁ ≤ β_m`, the one-step comparison against `β_m` is `≤ 0` at some coupling `≥ c_m − e_m`
  and `> 0` at every coupling `> c_m + e_m`. It is EQUIVALENT to the step law.
* `FM3` (`fourClauses_iff_firstStatementInTheMean`). The four clauses of the matching form are
  that statement.
* `FM4` (`secondStatementInTheMean_of_firstStatementInTheMean`). THE FIRST STATEMENT IN THE MEAN
  GIVES THE SECOND, on the same base side.
* `FM5` (`firstStatementInTheMean_of_sandwich_and_secondStatementInTheMean`). WITH THE SANDWICH
  BY COLD TILTS IN HAND, THE SECOND STATEMENT IN THE MEAN GIVES THE FIRST.

## Its strength
`FM1` to `FM4` take no named hypothesis beyond the statement they start from: `FM2`, `FM3` are
equivalences and bound no mean. `FM5` takes the sandwich by cold tilts above a threshold as its
hypothesis. Both statements are read on ONE functional, the one-step comparison in Wilson's own
mean on the lattice of the shorter side: the second asks its sign `≤ 0` along some unbounded
schedule; the first asks, along the last cold schedule, the place where its sign changes. No
base field, no ladder below the top rung, no window and no slope is bound. The count read from
the finish line of the named statements stays seven.

## The domain of the theorems
Compact connected simple Lie groups in the library's sense; `FM3` with a faithful carrier of
the dimension of the group's carrier; base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.FirstStatementInTheTheoryOwnMeanAndItsBridgeToTheSecond4D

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
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D

noncomputable section

/-! ## Section 1 (`FM1`). The one-step comparison against the last cold coupling -/

/-- **`FM1` (`meanMatching_lastCold_eq`).** Along the last cold schedule, at every width and
    every coupling `β' ≥ 0`, the one-step comparison of `β'` against the last cold coupling of
    the side `2^m M₀` is the box test of the side `2^(m+1) M₀` at `β'` minus the bar. -/
theorem meanMatching_lastCold_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀] (m : ℕ) (aSeq : ℕ → ℝ)
    {β' : ℝ} (hβ' : 0 ≤ β') :
    meanMatching L.carrier.wilsonPlaq aSeq β' (dyadicLastColdSchedule G L M₀ m) M₀ m =
      swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀) - 1 / 80 := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have e := swapDefect4D_oneStep_sub_eq_meanMatching L.carrier.continuous_wilsonPlaq aSeq hβ'
    (dyadicLastColdSchedule_pos G L hM₀ m).le M₀ m
  rw [swapDefect4D_dyadicLastCold_eq_bar L hM₀ m] at e
  exact e.symm

/-! ## Section 2 (`FM2`, `FM3`). The first statement is one statement in the mean -/

/-- **`FM2` (`FirstStatementInTheMean`).** THE FIRST STATEMENT IN THE THEORY'S OWN MEAN, on the
    base side `M₀`: a summable `e` with, eventually, the floor `c₁ ≤ β_m`, the one-step
    comparison against the last cold coupling `β_m` `≤ 0` at some coupling
    `≥ β_m + c₁ log 2 + (51/121) c₁² log 2 / β_m − e_m`, at some width, and `> 0` at every
    coupling `> β_m + c₁ log 2 + (51/121) c₁² log 2 / β_m + e_m`, at some width. -/
def FirstStatementInTheMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) [NeZero M₀] : Prop :=
  ∃ e : ℕ → ℝ, Summable e ∧
    (∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m) ∧
    (∀ᶠ m : ℕ in atTop,
      (∃ (β' : ℝ) (aSeq : ℕ → ℝ), 0 ≤ β' ∧
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m - e m ≤ β' ∧
          meanMatching L.carrier.wilsonPlaq aSeq β' (dyadicLastColdSchedule G L M₀ m) M₀ m ≤
            0) ∧
      (∀ β' : ℝ,
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m + e m < β' →
          ∃ aSeq : ℕ → ℝ,
            0 < meanMatching L.carrier.wilsonPlaq aSeq β'
              (dyadicLastColdSchedule G L M₀ m) M₀ m))

/-- **`FM2` (`firstStatementInTheMean_iff_summableTwoLoopSteps`).** THE FIRST STATEMENT IN THE
    MEAN IS THE STEP LAW OF THE LAST COLD SCHEDULE. -/
theorem firstStatementInTheMean_iff_summableTwoLoopSteps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] :
    FirstStatementInTheMean L F_sc M₀ ↔ LastColdSummableTwoLoopSteps L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hpos : ∀ m, 0 < dyadicLastColdSchedule G L M₀ m :=
    fun m ↦ dyadicLastColdSchedule_pos G L hM₀ m
  have hN : ∀ m : ℕ, 0 < 2 ^ m * M₀ := fun m ↦ Nat.mul_pos (pow_pos two_pos m) hM₀
  have hbar : ∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq
      (dyadicLastColdSchedule G L M₀ (m + 1)) (2 ^ (m + 1) * M₀) = 1 / 80 :=
    fun m ↦ swapDefect4D_dyadicLastCold_eq_bar L hM₀ (m + 1)
  constructor
  · rintro ⟨e, hsum, hfloor, hbr⟩
    refine ⟨e, hsum, hfloor, hbr.mono fun m hm ↦ ?_⟩
    obtain ⟨⟨β', aSeq, hβ'0, hβ', hmm⟩, hhot⟩ := hm
    rw [meanMatching_lastCold_eq L m aSeq hβ'0] at hmm
    have hle : β' ≤ dyadicLastColdSchedule G L M₀ (m + 1) :=
      le_lastColdOf G L (hN (m + 1)) (by linarith)
    have hup : dyadicLastColdSchedule G L M₀ (m + 1) ≤
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
            dyadicLastColdSchedule G L M₀ m + e m := by
      by_contra hlt
      obtain ⟨aSeq', h0⟩ := hhot _ (not_le.mp hlt)
      rw [meanMatching_lastCold_eq L m aSeq' (hpos (m + 1)).le, hbar m] at h0
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨err, hsum, hfloor, hstep⟩
    refine ⟨err, hsum, hfloor, hstep.mono fun m hm ↦ ?_⟩
    obtain ⟨h1, h2⟩ := abs_le.mp hm
    refine ⟨⟨dyadicLastColdSchedule G L M₀ (m + 1), fun _ ↦ 0, (hpos (m + 1)).le,
      by linarith, ?_⟩, fun β' hβ' ↦ ⟨fun _ ↦ 0, ?_⟩⟩
    · rw [meanMatching_lastCold_eq L m _ (hpos (m + 1)).le, hbar m]
      linarith
    · have hgt : dyadicLastColdSchedule G L M₀ (m + 1) < β' := by linarith
      have hhot : 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀) :=
        hot_above_lastColdOf G L (hN (m + 1)) hgt
      rw [meanMatching_lastCold_eq L m _ ((hpos (m + 1)).le.trans hgt.le)]
      linarith

/-- **`FM3` (`fourClauses_iff_firstStatementInTheMean`).** THE FOUR CLAUSES OF THE MATCHING FORM
    ARE THE FIRST STATEMENT IN THE THEORY'S OWN MEAN. -/
theorem fourClauses_iff_firstStatementInTheMean
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀] :
    LastColdMatchingFourClauses L F_sc M₀ ↔ FirstStatementInTheMean L F_sc M₀ :=
  (fourClauses_iff_summableTwoLoopSteps L F_sc).trans
    (firstStatementInTheMean_iff_summableTwoLoopSteps L F_sc).symm

/-! ## Section 3 (`FM4`, `FM5`). The bridge between the two statements in the mean -/

/-- **`FM4` (`secondStatementInTheMean_of_firstStatementInTheMean`).** THE FIRST STATEMENT IN
    THE MEAN GIVES THE SECOND, on the same base side. -/
theorem secondStatementInTheMean_of_firstStatementInTheMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] (h : FirstStatementInTheMean L F_sc M₀) :
    SecondStatementInTheMean L M₀ :=
  secondStatementInTheMean_of_unboundedCold L M₀
    (twoLoopLaw_of_summableTwoLoopSteps L F_sc (ℓ_conf := 1) one_pos (NeZero.pos M₀)
      ((firstStatementInTheMean_iff_summableTwoLoopSteps L F_sc).mp h)).1

/-- **`FM5` (`firstStatementInTheMean_of_sandwich_and_secondStatementInTheMean`).** WITH THE
    SANDWICH BY COLD TILTS ABOVE `β_uv` IN HAND, THE SECOND STATEMENT IN THE MEAN GIVES THE
    FIRST. -/
theorem firstStatementInTheMean_of_sandwich_and_secondStatementInTheMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] {β_uv C_rem : ℝ}
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem)
    (h2 : SecondStatementInTheMean L M₀) :
    FirstStatementInTheMean L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hunb := unboundedCold_of_secondStatementInTheMean L M₀ h2
  have ht := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hunb
  obtain ⟨m_anchor, hm⟩ := (ht.eventually_ge_atTop β_uv).exists
  exact (firstStatementInTheMean_iff_summableTwoLoopSteps L F_sc).mpr
    (summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor L F_sc hm hanchor_c1 hanchor_rem
      huv_sand)

end

end Aperanton.FirstStatementInTheTheoryOwnMeanAndItsBridgeToTheSecond4D
