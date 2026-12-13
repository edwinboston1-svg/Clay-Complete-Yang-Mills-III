/-
  Aperanton.StepLawAsTheBracketOfTheDoubledBoxAndItsColdHalfGivesUnboundedCold4D
  The step law of the last cold coupling as two inequalities on the box test of the doubled
  box, and the unbounded cold couplings from the first of the two alone.
-/
import Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D

set_option linter.style.header false

/-!
# The step law as the bracket of the doubled box; its cold half gives the unbounded cold
# couplings

## What it binds
The box test `swapDefect4D`, the last cold coupling `lastColdOf`, its dyadic schedule
`dyadicLastColdSchedule`, the step law `LastColdSummableTwoLoopSteps`, the four clauses
`LastColdMatchingFourClauses`, and `UnboundedCold`.

## What it proves
* `DB1` (`abs_lastColdOf_sub_le_iff_bracket`). For a side `N ≠ 0`, a centre `c` and a radius
  `e`: the last cold coupling of the side `N` is within `e` of `c` exactly when the box of the
  side `N` passes the box test at some coupling `≥ c − e` and fails it at every coupling
  `> c + e`.
* `DB2` (`LastColdDoubledBoxBracket`, `summableTwoLoopSteps_iff_doubledBoxBracket`). THE STEP
  LAW IS THE BRACKET OF THE DOUBLED BOX: with `c_m = β_m + c₁ log 2 + (51/121) c₁² log 2 / β_m`,
  the step law holds exactly when there is a summable `e` with, eventually, the floor
  `c₁ ≤ β_m`, a COLD POINT of the box of the side `2^(m+1) M₀` at some coupling `≥ c_m − e_m`,
  and that box HOT at every coupling `> c_m + e_m`.
* `DB3` (`fourClauses_iff_doubledBoxBracket`). The four clauses of the matching form are the
  bracket of the doubled box.
* `DB4` (`unboundedCold_of_cold_points_of_doubled_boxes`). THE COLD HALF ALONE GIVES THE
  UNBOUNDED COLD COUPLINGS: if from a depth on the box of the side `2^(m+1) M₀` passes the box
  test at some coupling `≥ β_m + g_m`, and the gains `g_m` have divergent partial sums, the
  cold boxes are unbounded.
* `DB5` (`unboundedCold_of_cold_half_of_bracket`). The cold half of the bracket of the doubled
  box, with a summable `e`, gives the unbounded cold couplings.

## Its strength
`DB1` to `DB3` are equivalences with no named hypothesis. In `DB4`, `DB5` the cold points of
the doubled boxes are the hypothesis; no statement of the module produces one. The second
statement of the finish line (the anchor above a threshold) follows from the cold half; the
first statement in its matching form is the cold half with the hot half. The count read from
the finish line of the named statements stays seven.

## The domain of the theorems
Compact connected simple Lie groups in the library's sense; `DB3` with a faithful carrier of
the dimension of the group's carrier; base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.StepLawAsTheBracketOfTheDoubledBoxAndItsColdHalfGivesUnboundedCold4D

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

noncomputable section

/-! ## Section 1 (`DB1`). The last cold coupling within a radius of a centre -/

/-- **`DB1` (`abs_lastColdOf_sub_le_iff_bracket`).** The last cold coupling of the side `N` is
    within `e` of `c` exactly when the box passes the box test at some coupling `≥ c − e` and
    fails it at every coupling `> c + e`. -/
theorem abs_lastColdOf_sub_le_iff_bracket
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) (c e : ℝ) :
    |lastColdOf G L N - c| ≤ e ↔
      (∃ β' : ℝ, c - e ≤ β' ∧ swapDefect4D G L.carrier.wilsonPlaq β' N ≤ 1 / 80) ∧
      (∀ β' : ℝ, c + e < β' → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' N) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    refine ⟨⟨lastColdOf G L N, by linarith, lastColdOf_mem G L hN⟩, fun β' hβ' ↦ ?_⟩
    exact hot_above_lastColdOf G L hN (by linarith)
  · rintro ⟨⟨β', hβ', hcold⟩, hhot⟩
    have hle : β' ≤ lastColdOf G L N := le_lastColdOf G L hN hcold
    have hmem : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N ≤ 1 / 80 :=
      lastColdOf_mem G L hN
    have hup : lastColdOf G L N ≤ c + e := by
      by_contra hlt
      exact absurd (hhot _ (not_le.mp hlt)) (not_lt.mpr hmem)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 2 (`DB2`, `DB3`). The step law is the bracket of the doubled box -/

/-- **`DB2` (`LastColdDoubledBoxBracket`).** THE BRACKET OF THE DOUBLED BOX: a summable `e`
    with, eventually, the floor `c₁ ≤ β_m`, a cold point of the box of the side `2^(m+1) M₀`
    at some coupling `≥ β_m + c₁ log 2 + (51/121) c₁² log 2 / β_m − e_m`, and that box hot at
    every coupling `> β_m + c₁ log 2 + (51/121) c₁² log 2 / β_m + e_m`. -/
def LastColdDoubledBoxBracket
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) : Prop :=
  ∃ e : ℕ → ℝ, Summable e ∧
    (∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m) ∧
    (∀ᶠ m : ℕ in atTop,
      (∃ β' : ℝ,
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m - e m ≤ β' ∧
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀) ≤ 1 / 80) ∧
      (∀ β' : ℝ,
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m + e m < β' →
          1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀)))

/-- **`DB2` (`summableTwoLoopSteps_iff_doubledBoxBracket`).** THE STEP LAW OF THE LAST COLD
    SCHEDULE IS THE BRACKET OF THE DOUBLED BOX. -/
theorem summableTwoLoopSteps_iff_doubledBoxBracket
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] :
    LastColdSummableTwoLoopSteps L F_sc M₀ ↔ LastColdDoubledBoxBracket L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have key : ∀ (m : ℕ) (e : ℝ),
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
          faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
            dyadicLastColdSchedule G L M₀ m| ≤ e ↔
      ((∃ β' : ℝ,
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m - e ≤ β' ∧
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀) ≤ 1 / 80) ∧
      (∀ β' : ℝ,
        dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m + e < β' →
          1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀))) := by
    intro m e
    have hN : 0 < 2 ^ (m + 1) * M₀ := Nat.mul_pos (pow_pos two_pos _) hM₀
    have h := abs_lastColdOf_sub_le_iff_bracket L hN
      (dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m) e
    have e0 : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 ^ (m + 1) * M₀) := rfl
    have e1 : dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
          faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
            dyadicLastColdSchedule G L M₀ m =
        lastColdOf G L (2 ^ (m + 1) * M₀) -
          (dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 +
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
              dyadicLastColdSchedule G L M₀ m) := by
      rw [e0]
      ring
    rw [e1]
    exact h
  constructor
  · rintro ⟨err, hsum, hfloor, hstep⟩
    exact ⟨err, hsum, hfloor, hstep.mono fun m hm ↦ (key m (err m)).mp hm⟩
  · rintro ⟨e, hsum, hfloor, hbr⟩
    exact ⟨e, hsum, hfloor, hbr.mono fun m hm ↦ (key m (e m)).mpr hm⟩

/-- **`DB3` (`fourClauses_iff_doubledBoxBracket`).** THE FOUR CLAUSES OF THE MATCHING FORM ARE
    THE BRACKET OF THE DOUBLED BOX. -/
theorem fourClauses_iff_doubledBoxBracket
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀] :
    LastColdMatchingFourClauses L F_sc M₀ ↔ LastColdDoubledBoxBracket L F_sc M₀ :=
  (fourClauses_iff_summableTwoLoopSteps L F_sc).trans
    (summableTwoLoopSteps_iff_doubledBoxBracket L F_sc)

/-! ## Section 3 (`DB4`, `DB5`). The cold half alone gives the unbounded cold couplings -/

/-- **`DB4` (`unboundedCold_of_cold_points_of_doubled_boxes`).** THE COLD HALF ALONE GIVES THE
    UNBOUNDED COLD COUPLINGS: cold points of the doubled boxes at couplings `≥ β_m + g_m` from
    a depth on, with gains of divergent partial sums. -/
theorem unboundedCold_of_cold_points_of_doubled_boxes
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀] (g : ℕ → ℝ) (m₀ : ℕ)
    (hdiv : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, g (m₀ + i)) atTop atTop)
    (hcold : ∀ m, m₀ ≤ m → ∃ β' : ℝ, dyadicLastColdSchedule G L M₀ m + g m ≤ β' ∧
      swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀) ≤ 1 / 80) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hstep : ∀ m, m₀ ≤ m →
      dyadicLastColdSchedule G L M₀ m + g m ≤ dyadicLastColdSchedule G L M₀ (m + 1) := by
    intro m hm
    obtain ⟨β', h1, h2⟩ := hcold m hm
    exact h1.trans (le_lastColdOf G L (Nat.mul_pos (pow_pos two_pos _) hM₀) h2)
  have hsum : ∀ n : ℕ,
      dyadicLastColdSchedule G L M₀ m₀ + ∑ i ∈ Finset.range n, g (m₀ + i) ≤
        dyadicLastColdSchedule G L M₀ (m₀ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := hstep (m₀ + n) (Nat.le_add_right _ _)
      have e : m₀ + (n + 1) = m₀ + n + 1 := rfl
      rw [e]
      linarith
  have h1 : Tendsto (fun n : ℕ ↦ dyadicLastColdSchedule G L M₀ (m₀ + n)) atTop atTop :=
    tendsto_atTop_mono hsum (tendsto_atTop_add_const_left _ _ hdiv)
  have h2 : Tendsto (fun n : ℕ ↦ dyadicLastColdSchedule G L M₀ (n + m₀)) atTop atTop :=
    h1.congr fun n ↦ by rw [Nat.add_comm]
  exact (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mpr
    ((tendsto_add_atTop_iff_nat m₀).mp h2)

/-- **`DB5` (`unboundedCold_of_cold_half_of_bracket`).** The cold half of the bracket of the
    doubled box gives the unbounded cold couplings: from a depth on, a cold point of the box
    of the side `2^(m+1) M₀` at some coupling `≥ β_m + c₁ log 2 − e_m`, `e` summable. -/
theorem unboundedCold_of_cold_half_of_bracket
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] (e : ℕ → ℝ) (m₀ : ℕ) (hsum : Summable e)
    (hcold : ∀ m, m₀ ≤ m → ∃ β' : ℝ,
      dyadicLastColdSchedule G L M₀ m + faithfulOneLoopSlope F_sc * Real.log 2 - e m ≤ β' ∧
      swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ (m + 1) * M₀) ≤ 1 / 80) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hγ : 0 < faithfulOneLoopSlope F_sc * Real.log 2 :=
    mul_pos hc₁_pos (Real.log_pos (by norm_num))
  have habs : Summable fun i : ℕ ↦ |e (m₀ + i)| := by
    have h := (summable_nat_add_iff m₀).mpr hsum.abs
    exact h.congr fun i ↦ by rw [Nat.add_comm]
  refine unboundedCold_of_cold_points_of_doubled_boxes L (M₀ := M₀)
    (fun m ↦ faithfulOneLoopSlope F_sc * Real.log 2 - e m) m₀ ?_ ?_
  · have hlow : ∀ n : ℕ,
        (n : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) + -(∑' i : ℕ, |e (m₀ + i)|) ≤
          ∑ i ∈ Finset.range n, (faithfulOneLoopSlope F_sc * Real.log 2 - e (m₀ + i)) := by
      intro n
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : ∑ i ∈ Finset.range n, e (m₀ + i) ≤ ∑ i ∈ Finset.range n, |e (m₀ + i)| :=
        Finset.sum_le_sum fun i _ ↦ le_abs_self _
      have h2 : ∑ i ∈ Finset.range n, |e (m₀ + i)| ≤ ∑' i : ℕ, |e (m₀ + i)| :=
        habs.sum_le_tsum _ fun i _ ↦ abs_nonneg _
      linarith
    exact tendsto_atTop_mono hlow
      (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const hγ))
  · intro m hm
    obtain ⟨β', h1, h2⟩ := hcold m hm
    exact ⟨β', by linarith, h2⟩

end

end Aperanton.StepLawAsTheBracketOfTheDoubledBoxAndItsColdHalfGivesUnboundedCold4D
