/-
  Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D
  The four clauses of the matching form are the summable two-loop steps of the last cold
  schedule, and the kernel relations between the first statement in its two forms and the
  second statement.
-/
import Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
import Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D

set_option linter.style.header false

/-!
# The four clauses are the summable two-loop steps; the bridges to the first two statements

## What it binds
The last cold coupling `lastColdOf`, its dyadic schedule `dyadicLastColdSchedule`, the box
test `swapDefect4D`, the step law `LastColdSummableTwoLoopSteps`, the four clauses of the
matching form `LastColdMatchingFourClauses` (the first statement in its matching form, S1★),
the sandwich by cold tilts `UVColdTiltTwoLoopSandwichAboveHyp` (the first statement in its
original form, S1), and the anchor `β_uv ≤ dyadicLastColdSchedule G L M₀ m` (the second
statement, S2, in the form the finish line of the named statements asks).

## What it proves
* `FB1` (`summableTwoLoopSteps_of_lastCold_oneStep_matching` and the four theorems after it,
  ending in `summableTwoLoopSteps_of_fourClauses`). The chain of the matching form ends in the
  step law: each of its five forms gives the summable two-loop steps.
* `FB2` (`fourClauses_iff_summableTwoLoopSteps`). THE FOUR CLAUSES ARE THE STEP LAW: the two
  propositions are equivalent.
* `FB3` (`summableTwoLoopSteps_of_forward_twoLoop_invSq_steps`). Inverse-square two-loop steps
  from an anchor on give the step law.
* `FB4` (`summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor`,
  `fourClauses_of_uv_coldTilt_sandwich_and_anchor`). S1 WITH S2 GIVES S1★: the sandwich by cold
  tilts above a threshold, with the anchor at that threshold, gives the step law and the four
  clauses.
* `FB5` (`anchor_at_every_threshold_of_summableTwoLoopSteps`,
  `anchor_at_every_threshold_of_fourClauses`). S1★ GIVES S2 AT EVERY THRESHOLD.
* `FB6` (`anchor_of_one_cold_box`, `fourClauses_of_uv_coldTilt_sandwich_and_one_cold_box`).
  The anchor at a threshold is ONE cold box at one coupling above the threshold; S1 with one
  such box gives the four clauses.
* `FB7` (`fourClauses_iff_anchor_of_uv_coldTilt_sandwich`). WITH S1 IN HAND, S1★ AND S2 ARE ONE
  STATEMENT: under the sandwich above `β_uv`, the four clauses hold exactly when some last cold
  coupling of the dyadic ladder is at least `β_uv`.
* `FB8` (`uvColdTiltSandwich_of_lastCold_below`). THE SANDWICH ABOVE A THRESHOLD THAT NO LAST
  COLD COUPLING REACHES HOLDS WITH EVERY CONSTANT: S1 says nothing below its threshold, so it
  is S2 that carries the cold couplings up to it.

## Its strength
`FB1`, `FB2`, `FB5`, `FB6` (first part), `FB8` take no named hypothesis beyond the statement
they start from. `FB3`, `FB4`, `FB6` (second part), `FB7` take the inverse-square steps or the
sandwich as their hypothesis. No statement of the module derives the step law, the sandwich or
the anchor. The count read from the finish line of the named statements stays seven.

## The domain of the theorems
Compact connected simple Lie groups in the library's sense. The statements on the four clauses
take a faithful carrier of the dimension of the group's carrier and a base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D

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

noncomputable section

/-! ## Section 1 (`FB1`). The chain of the matching form ends in the step law -/

/-- The summable two-loop steps of the last cold schedule from the hypotheses of the form of
    the matching chain named in the theorem. -/
theorem summableTwoLoopSteps_of_lastCold_oneStep_matching
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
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
    (hfloor : ∀ m, m₀ ≤ m → faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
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
  exact ⟨lastColdError Lseq r ν κ ε m₀, hsum, hfloor_ev, hstep_ev⟩

/-- The summable two-loop steps of the last cold schedule from the hypotheses of the form of
    the matching chain named in the theorem. -/
theorem summableTwoLoopSteps_of_lastCold_oneStep_matching_at_the_bar
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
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
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m| ≤ D) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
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
  exact summableTwoLoopSteps_of_lastCold_oneStep_matching L F_sc S r ε (max m₀ m₁)
    hκ hc hD hε0 hεs hrs hS (fun m hm => hcross m (up m hm)) (fun m hm => hslope m (up m hm))
    (fun m hm => hwin m (up m hm)) (fun m hm => hmatch m (up m hm))
    (fun m hm => hgrow m (up m hm)) (fun m hm => hinc m (up m hm)) hfloor
   

/-- The summable two-loop steps of the last cold schedule from the hypotheses of the form of
    the matching chain named in the theorem. -/
theorem summableTwoLoopSteps_of_lastCold_twoLadder_matching_self_growing
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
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
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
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
  exact summableTwoLoopSteps_of_lastCold_oneStep_matching_at_the_bar L F_sc S r
    (fun m => 3 * δ m) m₅ hκ (by positivity : (0 : ℝ) < γ / 4) hD
    (fun m => by have := hδ0 m; positivity) (hδs.mul_left 3) hrs hS
    (fun m hm => hslope m (up m hm)) (fun m hm => hwin m (up m hm))
    (fun m hm => hmatch m (up m hm)) hgrow hinc

/-- The summable two-loop steps of the last cold schedule from the hypotheses of the form of
    the matching chain named in the theorem. -/
theorem summableTwoLoopSteps_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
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
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) :=
    monotone_lastColdOf_dyadic G L (NeZero.pos M₀)
  exact summableTwoLoopSteps_of_lastCold_twoLadder_matching_self_growing L F_sc S r δ m₀
    hκ hδ0 hδs hrs hS hslope hwin
    (fun m hm => nonneg_of_window_of_monotone hmono hm hw (hwin m hm))
    htwo

/-- The summable two-loop steps of the last cold schedule from the hypotheses of the form of
    the matching chain named in the theorem. -/
theorem summableTwoLoopSteps_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L F_sc M₀) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
  obtain ⟨S, r, κ, w, δ, m₀, hκ, hδ0, hδs, hrs, hS, hslope, hwin, hw, htwo⟩ := h4
  exact summableTwoLoopSteps_of_lastCold_twoLadder_matching_four_clauses L F_sc S r δ m₀ hκ
    hδ0 hδs hrs hS hslope hwin hw htwo

/-! ## Section 2 (`FB2`). The four clauses are the step law -/

/-- **`FB2` (`fourClauses_iff_summableTwoLoopSteps`).** THE FOUR CLAUSES OF THE MATCHING FORM
    ARE THE SUMMABLE TWO-LOOP STEPS OF THE LAST COLD SCHEDULE. -/
theorem fourClauses_iff_summableTwoLoopSteps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀] :
    LastColdMatchingFourClauses L F_sc M₀ ↔ LastColdSummableTwoLoopSteps L F_sc M₀ :=
  ⟨summableTwoLoopSteps_of_fourClauses L F_sc, fourClauses_of_summableTwoLoopSteps L F_sc⟩

/-! ## Section 3 (`FB3`). Inverse-square steps from an anchor on give the step law -/

/-- **`FB3` (`summableTwoLoopSteps_of_forward_twoLoop_invSq_steps`).** Two-loop steps with the
    remainder `C_rem / β_m ^ 2` from an anchor on, the anchor above the one-loop slope and
    above the root of `2 C_rem / (c₁ log 2)`, give the step law. -/
theorem summableTwoLoopSteps_of_forward_twoLoop_invSq_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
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
          C_rem / (L_seq m) ^ (2 : ℕ)) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
  set L_seq := dyadicLastColdSchedule G L M₀
  set c₁ := faithfulOneLoopSlope F_sc
  set step_half : ℝ := (1 / 2 : ℝ) * (c₁ * Real.log 2)
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hd_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsh_pos : 0 < step_half := by dsimp [step_half]; positivity
  have hmono : Monotone L_seq := monotone_lastColdOf_dyadic G L hM₀
  have hfl_all : ∀ m ≥ m_anchor, c₁ ≤ L_seq m := fun m hm ↦ hanchor_c1.trans (hmono hm)
  have hC_nn : 0 ≤ C_rem := by
    have h0 := hstep_invSq m_anchor le_rfl
    have hpos_sq : 0 < (L_seq m_anchor) ^ (2 : ℕ) :=
      pow_pos (lt_of_lt_of_le hc₁ hanchor_c1) 2
    have hdiv_nn : 0 ≤ C_rem / (L_seq m_anchor) ^ (2 : ℕ) := (abs_nonneg _).trans h0
    exact (div_nonneg_iff.mp hdiv_nn).resolve_right ( fun h ↦ absurd h.2 (not_le.mpr hpos_sq) ) |>.1
  have hlin_grow : ∀ k : ℕ, c₁ + (k : ℝ) * step_half ≤ L_seq (m_anchor + k) := by
    intro k
    induction k with
    | zero => simpa using hanchor_c1
    | succ k ih =>
      set m := m_anchor + k
      have hm_ge : m_anchor ≤ m := Nat.le_add_right m_anchor k
      have hLm_ge_anc : L_seq m_anchor ≤ L_seq m := hmono hm_ge
      have hanc_pos : 0 < L_seq m_anchor := lt_of_lt_of_le hc₁ hanchor_c1
      have hLm_pos : 0 < L_seq m := lt_of_lt_of_le hanc_pos hLm_ge_anc
      have hsq_le : (L_seq m_anchor) ^ (2 : ℕ) ≤ (L_seq m) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hanc_pos.le hLm_ge_anc 2
      have hrem_le : C_rem / (L_seq m) ^ (2 : ℕ) ≤ step_half := by
        have h1 : C_rem / (L_seq m) ^ (2 : ℕ) ≤ C_rem / (L_seq m_anchor) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_left hC_nn (pow_pos hanc_pos 2) hsq_le
        have h2 : C_rem / (L_seq m_anchor) ^ (2 : ℕ) ≤ step_half :=
          (div_le_iff₀ (pow_pos hanc_pos 2)).mpr hanchor_uv
        exact h1.trans h2
      have hst := hstep_invSq m hm_ge
      have hlo := (abs_le.mp hst).1
      have h2_nn : 0 ≤ ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m := by positivity
      have hinc : L_seq m + step_half ≤ L_seq (m + 1) := by
        dsimp [step_half] at hrem_le ⊢
        linarith
      have heq : m_anchor + (k + 1) = m + 1 := by dsimp [m]; omega
      rw [heq]
      push_cast
      linarith
  let err : ℕ → ℝ := fun m ↦ if m_anchor ≤ m then C_rem / (L_seq m) ^ (2 : ℕ) else 0
  have herr_sum : Summable err := by
    rw [← summable_nat_add_iff m_anchor]
    set α : ℝ := min c₁ step_half
    have hα_pos : 0 < α := lt_min hc₁ hsh_pos
    have hcomp : Summable (fun k : ℕ ↦
        (C_rem / α ^ (2 : ℕ)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
      have hp2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) := by
        simp
      exact ((summable_nat_add_iff 1).mpr hp2).mul_left (C_rem / α ^ (2 : ℕ))
    refine Summable.of_nonneg_of_le
      (fun k ↦ by dsimp [err]; split_ifs <;> positivity)
      (fun k ↦ ?_) hcomp
    have hge : m_anchor ≤ k + m_anchor := Nat.le_add_left m_anchor k
    have herr_eq : err (k + m_anchor) = C_rem / (L_seq (m_anchor + k)) ^ (2 : ℕ) := by
      dsimp [err]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h, Nat.add_comm]
    rw [herr_eq]
    have hlin := hlin_grow k
    have hα1 : α ≤ c₁ := min_le_left _ _
    have hα2 : α ≤ step_half := min_le_right _ _
    have hL_ge_α : α * ((k + 1 : ℕ) : ℝ) ≤ L_seq (m_anchor + k) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hα2 (Nat.cast_nonneg k)]
    have hpos_lhs : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq_le : (α * ((k + 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤ (L_seq (m_anchor + k)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hpos_lhs.le hL_ge_α 2
    have hdiv := div_le_div_of_nonneg_left hC_nn (pow_pos hpos_lhs 2) hsq_le
    refine hdiv.trans_eq ?_
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_one_div]
  have hfloor_ev : ∀ᶠ m : ℕ in atTop, c₁ ≤ L_seq m :=
    eventually_atTop.mpr ⟨m_anchor, hfl_all⟩
  have hstep_ev : ∀ᶠ m : ℕ in atTop,
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m| ≤ err m := by
    refine eventually_atTop.mpr ⟨m_anchor, fun m hm ↦ ?_⟩
    dsimp [err]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    exact hstep_invSq m hm
  exact ⟨err, herr_sum, hfloor_ev, hstep_ev⟩

/-! ## Section 4 (`FB4`). S1 with S2 gives S1★ -/

/-- **`FB4` (`summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor`).** The sandwich by cold
    tilts above `β_uv` with the anchor at `β_uv` gives the step law. -/
theorem summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem) :
    LastColdSummableTwoLoopSteps L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hβ_uv_pos : 0 < β_uv := lt_of_lt_of_le hc₁_pos hanchor_c1
  have hstep := (hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc
    (ℓ_conf := 1) one_pos hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand).1
  have hanc_c1' : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    hanchor_c1.trans hanchor_uv_enter
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) := by
    have hsq : β_uv ^ (2 : ℕ) ≤ (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hβ_uv_pos.le hanchor_uv_enter 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact hanchor_rem.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  exact summableTwoLoopSteps_of_forward_twoLoop_invSq_steps L F_sc hM₀ hanc_c1' hanc_uv' hstep

/-- **`FB4` (`fourClauses_of_uv_coldTilt_sandwich_and_anchor`).** S1 WITH S2 GIVES S1★: the
    sandwich by cold tilts above `β_uv` with the anchor at `β_uv` gives the four clauses of the
    matching form. -/
theorem fourClauses_of_uv_coldTilt_sandwich_and_anchor
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem) :
    LastColdMatchingFourClauses L F_sc M₀ :=
  fourClauses_of_summableTwoLoopSteps L F_sc
    (summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor L F_sc hanchor_uv_enter hanchor_c1
      hanchor_rem huv_sand)

/-! ## Section 5 (`FB5`). S1★ gives S2 at every threshold -/

/-- **`FB5` (`anchor_at_every_threshold_of_summableTwoLoopSteps`).** The step law puts some
    last cold coupling of the dyadic ladder above every threshold. -/
theorem anchor_at_every_threshold_of_summableTwoLoopSteps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {M₀ : ℕ} [NeZero M₀]
    (hH : LastColdSummableTwoLoopSteps L F_sc M₀) (β_uv : ℝ) :
    ∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hunb := (twoLoopLaw_of_summableTwoLoopSteps L F_sc (ℓ_conf := 1) one_pos hM₀ hH).1
  have ht := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hunb
  exact (ht.eventually_ge_atTop β_uv).exists

/-- **`FB5` (`anchor_at_every_threshold_of_fourClauses`).** S1★ GIVES S2 AT EVERY THRESHOLD. -/
theorem anchor_at_every_threshold_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L F_sc M₀) (β_uv : ℝ) :
    ∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
  anchor_at_every_threshold_of_summableTwoLoopSteps L F_sc
    (summableTwoLoopSteps_of_fourClauses L F_sc h4) β_uv

/-! ## Section 6 (`FB6`). The anchor is one cold box above the threshold -/

/-- **`FB6` (`anchor_of_one_cold_box`).** One box of the dyadic ladder that passes the box test
    at one coupling `β' ≥ β_uv` is the anchor at `β_uv`. -/
theorem anchor_of_one_cold_box
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    {β_uv β' : ℝ} {m : ℕ} (hβ : β_uv ≤ β')
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀) ≤ 1 / 80) :
    β_uv ≤ dyadicLastColdSchedule G L M₀ m :=
  hβ.trans (le_lastColdOf G L (Nat.mul_pos (pow_pos two_pos m) (NeZero.pos M₀)) hcold)

/-- **`FB6` (`fourClauses_of_uv_coldTilt_sandwich_and_one_cold_box`).** The sandwich by cold
    tilts above `β_uv` with one cold box of the dyadic ladder at one coupling above `β_uv`
    gives the four clauses of the matching form. -/
theorem fourClauses_of_uv_coldTilt_sandwich_and_one_cold_box
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem β' : ℝ} {m : ℕ} (hβ : β_uv ≤ β')
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀) ≤ 1 / 80)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem) :
    LastColdMatchingFourClauses L F_sc M₀ :=
  fourClauses_of_uv_coldTilt_sandwich_and_anchor L F_sc (anchor_of_one_cold_box L hβ hcold)
    hanchor_c1 hanchor_rem huv_sand

/-! ## Section 7 (`FB7`). With S1 in hand, S1★ and S2 are one statement -/

/-- **`FB7` (`fourClauses_iff_anchor_of_uv_coldTilt_sandwich`).** WITH THE SANDWICH ABOVE `β_uv`
    IN HAND, THE FOUR CLAUSES HOLD EXACTLY WHEN SOME LAST COLD COUPLING OF THE DYADIC LADDER IS
    AT LEAST `β_uv`. -/
theorem fourClauses_iff_anchor_of_uv_coldTilt_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ}
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem) :
    LastColdMatchingFourClauses L F_sc M₀ ↔
      ∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
  ⟨fun h4 ↦ anchor_at_every_threshold_of_fourClauses L F_sc h4 β_uv,
    fun ⟨_, hm⟩ ↦ fourClauses_of_uv_coldTilt_sandwich_and_anchor L F_sc hm hanchor_c1
      hanchor_rem huv_sand⟩

/-! ## Section 8 (`FB8`). The sandwich above a threshold that no last cold coupling reaches -/

/-- **`FB8` (`uvColdTiltSandwich_of_lastCold_below`).** If no last cold coupling reaches
    `β_uv`, the sandwich by cold tilts above `β_uv` holds with every constant `C_rem ≥ 0`. -/
theorem uvColdTiltSandwich_of_lastCold_below
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {β_uv C_rem : ℝ} (hC : 0 ≤ C_rem)
    (hbelow : ∀ (N : ℕ) [NeZero N], lastColdOf G L N < β_uv) :
    UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem :=
  ⟨hC, fun N _ hN ↦ absurd hN (not_le.mpr (hbelow N))⟩

end

end Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D
