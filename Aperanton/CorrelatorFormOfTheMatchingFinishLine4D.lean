/-
  Aperanton.CorrelatorFormOfTheMatchingFinishLine4D
  The fourth structure, the correlator form of asymptotic freedom, from the matching form S1*
  of the first statement: the last cold schedule grows linearly, the cold couplings are
  unbounded, and the correlator finish line of the named statements applies.
-/
import Aperanton.LastColdOneStepSignFromTheWindow4D
import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The correlator form of the matching finish line

The library holds the flow from the matching form S1★
(`clayComplete4D_of_lastCold_twoLadder_matching_four_clauses`) and the correlator structure from
the step row of unbounded cold couplings (`clayCompleteCorrelator_of_named_statements`). Here they
are composed.

* `linear_growth_of_lastCold_twoLadder_matching_four_clauses`: S1★ gives
  `(c₁ log 2 / 4)(m + 1) ≤ L m` from some rung on, `L` the last cold schedule.
* `tendsto_lastCold_of_twoLadder_matching_four_clauses`,
  `unboundedCold_of_lastCold_twoLadder_matching_four_clauses`: the last cold schedule tends to
  infinity and the cold couplings are unbounded.
* `clayCompleteCorrelator_of_lastCold_twoLadder_matching_four_clauses`: S1★ with the five
  hypotheses of the correlator finish line on the last cold schedule gives
  `ClayCompleteCorrelatorYangMills4D`.
* `clayComplete4D_four_structures_of_lastCold_twoLadder_matching_four_clauses`: the four
  structures from S1★, the weld's Layer 2A span and Layer 3B hypotheses, and the five hypotheses
  of the correlator finish line.
-/

namespace Aperanton.CorrelatorFormOfTheMatchingFinishLine4D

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

noncomputable section

local instance matchingTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- **Linear growth of the last cold schedule from the matching form.** From some rung on,
`(c₁ log 2 / 4)(m + 1) ≤ L m`. -/
theorem linear_growth_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδs : Summable δ)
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
    ∃ m₅ : ℕ, ∀ m, m₅ ≤ m →
      faithfulOneLoopSlope F_sc * Real.log 2 / 4 * ((m : ℝ) + 1) ≤
        dyadicLastColdSchedule G L M₀ m := by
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
  have hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (Lseq (m + 1)) := fun m hm =>
    nonneg_of_window_of_monotone hmono hm hw (hwin m hm)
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
  have hδlim : ∀ᶠ m in atTop, δ m < κ * γ / 12 :=
    hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  have hrlim : ∀ᶠ m in atTop, |r (Lseq (m + 1))| < γ / 4 :=
    hrs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m₃, hm₃⟩ := eventually_atTop.mp (hδlim.and hrlim)
  set m₄ := max m₀ m₃ with hm₄
  have hinc : ∀ m, m₄ ≤ m → γ / 2 ≤ Lseq (m + 1) - Lseq m := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm3 : m₃ ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨hδm, hrm⟩ := hm₃ m hm3
    have hb := increment_bounds_of_step (L := Lseq) (S := S) (r := r) (γ := γ) (ν := ν)
      (e := 3 * δ m / κ) hS hν (hLpos (m + 1)) (hone m hm0)
    have he : 3 * δ m / κ ≤ γ / 4 := by
      rw [div_le_iff₀ hκ]
      nlinarith
    linarith [hb.1]
  have hgrow : ∀ m, 2 * m₄ + 1 ≤ m → γ / 4 * ((m : ℝ) + 1) ≤ Lseq m :=
    linear_growth_of_increments hγ hinc (hLpos m₄)
  exact ⟨2 * m₄ + 1, hgrow⟩

/-- **The last cold schedule tends to infinity under the matching form.** -/
theorem tendsto_lastCold_of_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδs : Summable δ)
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
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
  obtain ⟨m₅, hgrow⟩ := linear_growth_of_lastCold_twoLadder_matching_four_clauses L F_sc S r δ m₀
    hκ hδs hrs hS hslope hwin hw htwo
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hγ : 0 < faithfulOneLoopSlope F_sc * Real.log 2 / 4 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine tendsto_atTop_mono' atTop
    (f₁ := fun m : ℕ => faithfulOneLoopSlope F_sc * Real.log 2 / 4 * ((m : ℝ) + 1)) ?_ ?_
  · exact eventually_atTop.mpr ⟨m₅, hgrow⟩
  · exact Tendsto.const_mul_atTop hγ
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- **The cold couplings are unbounded under the matching form.** -/
theorem unboundedCold_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδs : Summable δ)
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
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L (NeZero.pos M₀)).mpr
    (tendsto_lastCold_of_twoLadder_matching_four_clauses L F_sc S r δ m₀ hκ hδs hrs hS hslope
      hwin hw htwo)

/-- **THE CORRELATOR FORM OF THE MATCHING FINISH LINE.** For a simply connected compact connected
simple Lie group with a faithful carrier: the matching form S1★ on the last cold schedule, with
the five hypotheses of the correlator finish line on that schedule (the clause hmgf on the
spanning-cut-set event, the three named statements on the ensemble conditioned on it, and the
thirteen dynamical clauses of Layer 3B), gives `ClayCompleteCorrelatorYangMills4D`. -/
theorem clayCompleteCorrelator_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδs : Summable δ)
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
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hU := unboundedCold_of_lastCold_twoLadder_matching_four_clauses L F_sc S r δ m₀ hκ hδs
    hrs hS hslope hwin hw htwo
  exact clayCompleteCorrelator_of_named_statements L hfaith F_faith hℓ hM₀
    ((unboundedCold_iff_frequent_compact_ceiling_step G L hM₀).mp hU) hmgf hUrsHyp hmidHyp
    hmatchHyp hfb3B

/-- **THE FOUR STRUCTURES FROM THE MATCHING FORM.** The matching form S1★ on the last cold
schedule, the weld's Layer 2A span and Layer 3B hypotheses, and the five hypotheses of the
correlator finish line give the grounded theory, the complete theory, the complete theory for a
faithful carrier and the correlator form of asymptotic freedom. -/
theorem clayComplete4D_four_structures_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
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
  obtain ⟨h1, h2, h3⟩ := clayComplete4D_of_lastCold_twoLadder_matching_four_clauses L F_sc hplaq
    hcR hℓ S r δ m₀ hκ hδ0 hδs hrs hS hslope hwin hw htwo (@hlayer2A_span) hlayer3B_cf
  exact ⟨h1, h2, h3, clayCompleteCorrelator_of_lastCold_twoLadder_matching_four_clauses L hfaith
    F_faith F_sc hℓ S r δ m₀ hκ hδs hrs hS hslope hwin hw htwo hmgf hUrsHyp hmidHyp hmatchHyp
    hfb3B⟩

end

end Aperanton.CorrelatorFormOfTheMatchingFinishLine4D
