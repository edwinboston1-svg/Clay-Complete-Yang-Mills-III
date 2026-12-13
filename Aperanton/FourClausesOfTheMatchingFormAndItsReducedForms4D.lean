/-
  Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
  The matching form S1* of the first statement as one proposition, the reductions of its reduced
  forms to it, and the four structures from it.
-/
import Aperanton.CorrelatorFormOfTheMatchingFinishLine4D
import Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D
import Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The four clauses of the matching form and its reduced forms

The library holds the matching form S1★ of the first statement at six strengths: the four clauses
and five reduced forms (the monotone box test, the second-order remainder, the log-concave steps
with the cold edge, the levels of the box test, the two readings). Each reduced form reaches the
four clauses inside its proof. Here the four clauses are one proposition and each reduction is a
lemma, so that whatever the four clauses give, every reduced form gives.

* `LastColdMatchingFourClauses`: S1★ in its four clauses on the last cold schedule.
* `fourClauses_of_four_clauses`, `fourClauses_of_monotone`, `fourClauses_of_second_order`,
  `fourClauses_of_logConcave`, `fourClauses_of_levels`, `fourClauses_of_two_readings`: the
  reductions; the proofs are those of the finish lines of the six forms up to their last step.
* `clayComplete4D_of_fourClauses`, `unboundedCold_of_fourClauses`,
  `clayCompleteCorrelator_of_fourClauses`, `clayComplete4D_four_structures_of_fourClauses`: the
  three structures, the unbounded cold couplings, the fourth structure, and all four, from the
  proposition.
-/

namespace Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D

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
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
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
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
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

noncomputable section

local instance fourClausesTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- **S1★ in its four clauses**, on the last cold schedule with the base `M₀`: from some `m₀` on,
the slope of the box test on a window of half-width `w` about the last cold coupling, the window,
the two-loop form of the coupling `S` of the shorter ladder with a summable remainder, and the
two-ladder base data with a summable oscillation. -/
def LastColdMatchingFourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) (M₀ : ℕ) [NeZero M₀] : Prop :=
  ∃ (S r : ℝ → ℝ) (κ w : ℝ) (δ : ℕ → ℝ) (m₀ : ℕ),
    0 < κ ∧ (∀ m, 0 ≤ δ m) ∧ Summable δ ∧
    (Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|) ∧
    (∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β) ∧
    (∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|) ∧
    (∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w) ∧
    w ≤ dyadicLastColdSchedule G L M₀ m₀ ∧
    (∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))

/-- The four clauses, bundled. -/
theorem fourClauses_of_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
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
    LastColdMatchingFourClauses L F_sc M₀ :=
  ⟨S, r, κ, w, δ, m₀, hκ, hδ0, hδs, hrs, hS, hslope, hwin, hw, htwo⟩

/-- **The monotone form reduces to the four clauses**: the window is derived from the monotone
box test and the matching. -/
theorem fourClauses_of_monotone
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
    (hw0 : 0 < w)
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (dyadicLastColdSchedule G L M₀ (m + 1)))
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hLpos : ∀ m, 0 < dyadicLastColdSchedule G L M₀ m := fun m =>
    lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos m) hM₀)
  have hLmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (dyadicLastColdSchedule G L M₀ (m + 1)))
          (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hδlim : ∀ᶠ m in atTop, δ m < κ * w / 3 :=
    hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hδlim
  have hwin : ∀ m, max m₀ m₁ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
    have hbar := swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
    have hbar' := swapDefect4D_dyadicLastCold_eq_bar L hM₀ (m + 1)
    have hwL : w ≤ dyadicLastColdSchedule G L M₀ m := le_trans hw (hLmono hm0)
    refine abs_sub_le_of_monotoneOn_of_slope
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw0.le (hmono m hm0)
      (by linarith) (hSnn m hm0) (hslope m hm0) ?_
    have h1 := hmatch m hm0
    rw [hbar', ← hbar, abs_sub_comm] at h1
    have h2 := hm₁ m hm1
    calc _ ≤ 3 * δ m := h1
      _ < κ * w := by linarith
  exact fourClauses_of_four_clauses L F_sc S r δ
    (max m₀ m₁) hκ hδ0 hδs hrs hS (fun m hm => hslope m (le_trans (le_max_left _ _) hm)) hwin
    (le_trans hw (hLmono (le_max_left _ _)))
    (fun m hm => htwo m (le_trans (le_max_left _ _) hm))

/-- **The second-order form reduces to the four clauses**: summability along the schedule is
derived from `|r b| ≤ K / b ^ 2` and one anchor. -/
theorem fourClauses_of_second_order
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : K / β₀ ^ 2 ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hw0 : 0 < w)
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (dyadicLastColdSchedule G L M₀ (m + 1)))
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  set γ : ℝ := faithfulOneLoopSlope F_sc * Real.log 2 with hγdef
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hνdef
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := mul_pos hc₁ hlog2
  have hν : 0 ≤ ν := by rw [hνdef]; exact mul_nonneg (by positivity) hlog2.le
  have hLpos : ∀ m, 0 < Lseq m := fun m =>
    lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos m) hM₀)
  have hLmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  have hK : 0 ≤ K := by
    have h := le_trans (abs_nonneg _) (hr β₀ le_rfl)
    have h3 : 0 < β₀ ^ 2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg h3
    linarith
  have hbar : ∀ m, swapDefect4D G L.carrier.wilsonPlaq (Lseq m) (2 ^ m * M₀) = 1 / 80 :=
    fun m => swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hδlim : ∀ᶠ m in atTop, δ m < κ * w / 3 ∧ δ m < κ * γ / 12 :=
    (hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))).and
      (hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity)))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hδlim
  set m₄ := max m₀ m₁ with hm₄
  have hwin : ∀ m, m₄ ≤ m → |S (Lseq (m + 1)) - Lseq m| ≤ w := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
    have hwL : w ≤ Lseq m := le_trans hw (hLmono hm0)
    refine abs_sub_le_of_monotoneOn_of_slope
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw0.le (hmono m hm0)
      (by linarith) (hSnn m hm0) (hslope m hm0) ?_
    have h1 := hmatch m hm0
    rw [hbar (m + 1)] at h1
    change |swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀) -
      swapDefect4D G L.carrier.wilsonPlaq (Lseq m) (2 ^ m * M₀)| < κ * w
    rw [hbar m, abs_sub_comm]
    linarith [(hm₁ m hm1).1]
  have hone : ∀ m, m₄ ≤ m → |S (Lseq (m + 1)) - Lseq m| ≤ 3 * δ m / κ := fun m hm =>
    abs_step_sub_le_of_matching
      (B := fun m β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
      (L := Lseq) (bar := 1 / 80) (ε := fun m => 3 * δ m) hκ (hbar m) (hbar (m + 1))
      (hslope m (le_trans (le_max_left _ _) hm)) (hwin m hm)
      (hmatch m (le_trans (le_max_left _ _) hm))
  have hLβ : ∀ m, m₀ ≤ m → β₀ ≤ Lseq (m + 1) := fun m hm =>
    le_trans hstart (hLmono (Nat.le_succ_of_le hm))
  have hrsmall : ∀ m, m₀ ≤ m → |r (Lseq (m + 1))| ≤ γ / 4 := by
    intro m hm
    have h1 := hr (Lseq (m + 1)) (hLβ m hm)
    have h2 : K / Lseq (m + 1) ^ 2 ≤ K / β₀ ^ 2 :=
      div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ hβ₀.le (hLβ m hm) 2)
    linarith
  have hinc : ∀ m, m₄ ≤ m → γ / 2 ≤ Lseq (m + 1) - Lseq m := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
    have hb := increment_bounds_of_step (L := Lseq) (S := S) (r := r) (γ := γ) (ν := ν)
      (e := 3 * δ m / κ) hS hν (hLpos (m + 1)) (hone m hm)
    have he : 3 * δ m / κ ≤ γ / 4 := by
      rw [div_le_iff₀ hκ]
      nlinarith [(hm₁ m hm1).2]
    linarith [hb.1, hrsmall m hm0]
  have hgrow : ∀ m, 2 * m₄ + 1 ≤ m → γ / 4 * ((m : ℝ) + 1) ≤ Lseq m :=
    linear_growth_of_increments hγ hinc (hLpos m₄)
  have hrs : Summable fun m => |r (Lseq (m + 1))| :=
    summable_remainder_of_second_order (c := γ / 4) (m₁ := 2 * m₄ + 1) (by positivity) hβ₀ hr
      (fun m hm => hLβ m (by have : m₀ ≤ m₄ := le_max_left _ _; omega)) hgrow
  exact fourClauses_of_monotone L F_sc S r δ m₀ hκ
    hδ0 hδs hrs hS hslope hw0 hmono hSnn hw htwo

/-- **The log-concave form reduces to the four clauses**: the slope, the window and the sign are
derived from the concavity of the logarithm of the box test across each step and one cold-edge
value. -/
theorem fourClauses_of_logConcave
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : K / β₀ ^ 2 ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hβ₀big : 5 / 4 * (faithfulOneLoopSlope F_sc * Real.log 2) +
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 / β₀ ≤ β₀)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hw0 : 0 < w) (hw2 : w ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 2)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hconc : ∀ m, m₀ ≤ m → ConcaveOn ℝ
      (Set.Icc (dyadicLastColdSchedule G L M₀ m - w) (dyadicLastColdSchedule G L M₀ (m + 1)))
      (fun β => Real.log (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))))
    (hedge : ∀ m, m₀ ≤ m → 1 / 80 - 1 / 2500 ≤
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m - w) (2 ^ m * M₀))
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  set γ : ℝ := faithfulOneLoopSlope F_sc * Real.log 2 with hγdef
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hνdef
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := mul_pos hc₁ hlog2
  have hν : 0 ≤ ν := by rw [hνdef]; exact mul_nonneg (by positivity) hlog2.le
  have hLpos : ∀ m, 0 < Lseq m := fun m =>
    lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos m) hM₀)
  have hLmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  have hK : 0 ≤ K := by
    have h := le_trans (abs_nonneg _) (hr β₀ le_rfl)
    have h3 : 0 < β₀ ^ 2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg h3
    linarith
  have hbar : ∀ m, swapDefect4D G L.carrier.wilsonPlaq (Lseq m) (2 ^ m * M₀) = 1 / 80 :=
    fun m => swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  have hdouble : ∀ m, (1 / 75 : ℝ) ≤
      swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ m * M₀) :=
    fun m => one_div_seventy_five_le_at_next_lastCold L hM₀ m
  have hLβ : ∀ m, m₀ ≤ m → β₀ ≤ Lseq (m + 1) := fun m hm =>
    le_trans hstart (hLmono (Nat.le_succ_of_le hm))
  have hrsmall : ∀ m, m₀ ≤ m → |r (Lseq (m + 1))| ≤ γ / 4 := by
    intro m hm
    have h1 := hr (Lseq (m + 1)) (hLβ m hm)
    have h2 : K / Lseq (m + 1) ^ 2 ≤ K / β₀ ^ 2 :=
      div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ hβ₀.le (hLβ m hm) 2)
    linarith
  set D : ℝ := 5 / 2 * γ + 2 * (ν / β₀) with hDdef
  have hνβ : 0 ≤ ν / β₀ := div_nonneg hν hβ₀.le
  have hD : 0 < D := by rw [hDdef]; linarith
  have hstep : ∀ m, S (Lseq (m + 1)) =
      Lseq (m + 1) - (γ + ν / Lseq (m + 1) - r (Lseq (m + 1))) := by
    intro m
    rw [hS]
    ring
  have hg : ∀ m, m₀ ≤ m → 3 / 4 * γ ≤ γ + ν / Lseq (m + 1) - r (Lseq (m + 1)) ∧
      2 * (γ + ν / Lseq (m + 1) - r (Lseq (m + 1))) ≤ D := by
    intro m hm
    have h1 := abs_le.mp (hrsmall m hm)
    have h2 : 0 ≤ ν / Lseq (m + 1) := div_nonneg hν (hLpos (m + 1)).le
    have h3 : ν / Lseq (m + 1) ≤ ν / β₀ := div_le_div_of_nonneg_left hν hβ₀ (hLβ m hm)
    refine ⟨by linarith, ?_⟩
    rw [hDdef]
    linarith
  have hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (Lseq (m + 1)) := by
    intro m hm
    rw [hstep m]
    have h1 := (hg m hm).2
    have h2 := hLβ m hm
    rw [hDdef] at h1
    linarith
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hBx : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀) - 1 / 80| ≤
        3 * δ m := by
    intro m hm
    have h1 := hmatch m hm
    rw [hbar (m + 1), abs_sub_comm] at h1
    exact h1
  have hc0 : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
  have hexp : 0 < 1 - Real.exp (-(w * Real.log (16 / 15) / D)) := by
    have h1 : 0 < w * Real.log (16 / 15) / D := by positivity
    have h2 : Real.exp (-(w * Real.log (16 / 15) / D)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at h2
    linarith
  have htend := hδs.tendsto_atTop_zero
  have hδlim : ∀ᶠ m in atTop, δ m < Real.log (16 / 15) / 480 ∧
      δ m < (1 - Real.exp (-(w * Real.log (16 / 15) / D))) / 240 ∧
      δ m < γ * Real.log (16 / 15) / (4 * 480 * D) :=
    (htend.eventually (eventually_lt_nhds (by positivity))).and
      ((htend.eventually (eventually_lt_nhds (div_pos hexp (by norm_num)))).and
        (htend.eventually (eventually_lt_nhds (by positivity))))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hδlim
  set m₅ := max m₀ m₁ with hm₅
  have key : ∀ m, m₅ ≤ m →
      Lseq (m + 1) - Lseq m ≤ D ∧ Lseq m + w ≤ Lseq (m + 1) := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    obtain ⟨hd1, hd2, hd3⟩ := hm₁ m (le_trans (le_max_right _ _) hm)
    have hwL : w ≤ Lseq m := le_trans hw (hLmono hm0)
    obtain ⟨hgl, hgD⟩ := hg m hm0
    obtain ⟨hinc, hxa⟩ := step_bounds_of_logConcave
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
      (a := Lseq m) (b := Lseq (m + 1)) (x := S (Lseq (m + 1))) (w := w) (D := D)
      (g := γ + ν / Lseq (m + 1) - r (Lseq (m + 1))) (δ := δ m)
      (hbar m) (hdouble m) (hLmono (Nat.le_succ m)) (hstep m) (by linarith) hgD
      (hδ0 m) (hBx m hm0) (by linarith) hw0 (by linarith) (hSnn m hm0) (hmono m hm0)
      (hconc m hm0) (by linarith)
    refine ⟨hinc, ?_⟩
    have hxa' : |S (Lseq (m + 1)) - Lseq m| ≤ γ / 4 := by
      refine le_trans hxa ?_
      rw [div_le_iff₀ hc0]
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * 480 * D)).mp hd3
      linarith
    have h1 := abs_le.mp hxa'
    have h2 := hstep m
    linarith
  have hκ : 0 < 29 / 2400 * (Real.log (32 / 31) / (D + w)) :=
    mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) (by linarith))
  have hslope : ∀ m, m₅ ≤ m → ∀ β β',
      |β - Lseq m| ≤ w → |β' - Lseq m| ≤ w →
      29 / 2400 * (Real.log (32 / 31) / (D + w)) * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)| := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    obtain ⟨hinc, hab⟩ := key m hm
    have hwL : w ≤ Lseq m := le_trans hw (hLmono hm0)
    exact lipschitz_below_of_logConcave_step
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw0.le (hbar m)
      (hdouble m) hab hinc
      (band_of_logConcave_edge (hbar m) hw0 (by linarith) hab (hmono m hm0) (hconc m hm0)
        (hedge m hm0))
      (hconc m hm0)
  exact fourClauses_of_second_order L F_sc S r δ m₅
    hκ hδ0 hδs hβ₀ hr (le_trans hstart (hLmono (le_max_left _ _))) hsmall hS hslope hw0
    (fun m hm => hmono m (le_trans (le_max_left _ _) hm))
    (fun m hm => hSnn m (le_trans (le_max_left _ _) hm))
    (le_trans hw (hLmono (le_max_left _ _)))
    (fun m hm => htwo m (le_trans (le_max_left _ _) hm))

/-- **The form of the levels reduces to the four clauses**: the concavity is derived from the
levels of the box test. -/
theorem fourClauses_of_levels
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : K / β₀ ^ 2 ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hβ₀big : 5 / 4 * (faithfulOneLoopSlope F_sc * Real.log 2) +
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 / β₀ ≤ β₀)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hw0 : 0 < w) (hw2 : w ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 2)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (ι : ℕ → Type) [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
    (f f' f'' : ∀ m, ι m → ℝ → ℝ)
    (hf : ∀ m i β, HasDerivAt (f m i) (f' m i β) β)
    (hf' : ∀ m i β, HasDerivAt (f' m i) (f'' m i β) β)
    (hrep : ∀ m, m₀ ≤ m → ∀ β ∈ Set.Icc (dyadicLastColdSchedule G L M₀ m - w)
        (dyadicLastColdSchedule G L M₀ (m + 1)),
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) = levelSum (f m) β)
    (hband : ∀ m, m₀ ≤ m → ∀ β ∈ Set.Ioo (dyadicLastColdSchedule G L M₀ m - w)
        (dyadicLastColdSchedule G L M₀ (m + 1)), ∃ lo hi κ₂ : ℝ,
      (∀ i, lo ≤ f' m i β ∧ f' m i β ≤ hi ∧ f'' m i β ≤ -κ₂) ∧ (hi - lo) ^ 2 ≤ 4 * κ₂)
    (hedge : ∀ m, m₀ ≤ m → 1 / 80 - 1 / 2500 ≤
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m - w) (2 ^ m * M₀))
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  exact fourClauses_of_logConcave L F_sc S r δ m₀
    hδ0 hδs hβ₀ hr hstart hsmall hβ₀big hS hw0 hw2 hw
    (fun m hm => concaveOn_log_of_levels (hf m) (hf' m) (hrep m hm) (hband m hm))
    hedge hmono htwo

/-- **The form of the two readings reduces to the four clauses**: the one-step coupling to second
order is derived from two readings that are regular changes. -/
theorem fourClauses_of_two_readings
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {M₀ : ℕ} [NeZero M₀]
    (S : ℝ → ℝ) {w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (φl φs : ℝ → ℝ) {β₀ β₁ K₁ K₂ E D₀ c₁ a₁ c₂ a₂ : ℝ} (hβ₁ : 0 < β₁)
    (hl : ∀ b, β₁ ≤ b → |φl b - b - c₁ - a₁ / b| ≤ K₁ / b ^ 2)
    (hs : ∀ x, β₁ ≤ x → |φs x - x - c₂ - a₂ / x| ≤ K₂ / x ^ 2)
    (hm : ∀ b, β₁ ≤ b → |φs (S b) - φl b| ≤ E / b ^ 2)
    (hD : ∀ b, β₁ ≤ b → |S b - b| ≤ D₀)
    (hγ : c₂ - c₁ = faithfulOneLoopSlope F_sc * Real.log 2)
    (hν : a₂ - a₁ = (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2)
    (hβ₀ : 0 < β₀) (hβ₀1 : 2 * β₁ ≤ β₀) (hβ₀D : 2 * D₀ ≤ β₀)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / β₀ ^ 2 ≤
      faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hβ₀big : 5 / 4 * (faithfulOneLoopSlope F_sc * Real.log 2) +
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 / β₀ ≤ β₀)
    (hw0 : 0 < w) (hw2 : w ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 2)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hconc : ∀ m, m₀ ≤ m → ConcaveOn ℝ
      (Set.Icc (dyadicLastColdSchedule G L M₀ m - w) (dyadicLastColdSchedule G L M₀ (m + 1)))
      (fun β => Real.log (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))))
    (hedge : ∀ m, m₀ ≤ m → 1 / 80 - 1 / 2500 ≤
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m - w) (2 ^ m * M₀))
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  have hr : ∀ b, β₀ ≤ b →
      |S b - (b - faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / b)| ≤
        (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / b ^ 2 := by
    intro b hb
    have h := abs_step_sub_le_of_two_regular_changes hβ₁ hl hs hm hD
      (le_trans hβ₀1 hb) (le_trans hβ₀D hb)
    have e : b + (c₁ - c₂) + (a₁ - a₂) / b =
        b - faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / b := by
      rw [← hγ, ← hν]
      ring
    rw [e] at h
    exact h
  exact fourClauses_of_logConcave L F_sc S
    (fun b => S b - (b - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / b)) δ m₀ hδ0 hδs hβ₀ hr
    hstart hsmall hβ₀big (fun β => by ring) hw0 hw2 hw hconc hedge hmono htwo
   

/-- **The three structures from the four clauses.** -/
theorem clayComplete4D_of_fourClauses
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
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨S, r, κ, w, δ, m₀, hκ, hδ0, hδs, hrs, hS, hslope, hwin, hw, htwo⟩ := h4
  exact clayComplete4D_of_lastCold_twoLadder_matching_four_clauses L F_sc hplaq hcR hℓ S r δ m₀
    hκ hδ0 hδs hrs hS hslope hwin hw htwo (@hlayer2A_span) hlayer3B_cf

/-- **The cold couplings are unbounded under the four clauses.** -/
theorem unboundedCold_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L F_sc M₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨S, r, κ, w, δ, m₀, hκ, _, hδs, hrs, hS, hslope, hwin, hw, htwo⟩ := h4
  exact unboundedCold_of_lastCold_twoLadder_matching_four_clauses L F_sc S r δ m₀ hκ hδs hrs hS
    hslope hwin hw htwo

/-- **The fourth structure from the four clauses.** -/
theorem clayCompleteCorrelator_of_fourClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L F_sc M₀)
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
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨S, r, κ, w, δ, m₀, hκ, _, hδs, hrs, hS, hslope, hwin, hw, htwo⟩ := h4
  exact clayCompleteCorrelator_of_lastCold_twoLadder_matching_four_clauses L hfaith F_faith F_sc
    hℓ S r δ m₀ hκ hδs hrs hS hslope hwin hw htwo hmgf hUrsHyp hmidHyp hmatchHyp hfb3B

/-- **THE FOUR STRUCTURES FROM THE FOUR CLAUSES**, hence from every reduced form of the matching
form: the grounded theory, the complete theory, the complete theory for a faithful carrier and
the correlator form of asymptotic freedom. -/
theorem clayComplete4D_four_structures_of_fourClauses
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
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F' : ℕ, ∃ F_faith' : FaithfulGaugeCarrier G d_F',
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith')) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨h1, h2, h3⟩ := clayComplete4D_of_fourClauses L F_sc hplaq hcR hℓ h4 (@hlayer2A_span)
    hlayer3B_cf
  exact ⟨h1, h2, h3, clayCompleteCorrelator_of_fourClauses L hfaith F_faith F_sc hℓ h4 hmgf
    hUrsHyp hmidHyp hmatchHyp hfb3B⟩

end

end Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
