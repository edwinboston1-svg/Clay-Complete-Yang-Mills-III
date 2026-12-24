/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D
import Aperanton.OneRungNestedSetsClassTower4D
import Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

/-!
# One-rung means of a centre field at every outside, by the smooth screens of the coarse field

Namespace
`Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The one-rung conditional mean `stepSetCondExpect` of Wilson's plaquette weight with the stapled
block kernel at the sharpness `a_ker β`, over decidable sets of fine links, at EVERY coarse
field; the plaquette deficits `pairDeficit` of the coarse field on the collars of the stride
groups `strideShellGroup4D`; the shield of the set 1223wq.

## What it proves

1. `smoothScreenSet`: the coarse fields whose plaquettes on the `(D₀ + 4)`-collar of the
   3-collar of the stride group `q` have deficits at most `T_c`; `manySmoothScreens`: the
   coarse fields with `K₀` such stride indices in a finite set `Q₀`. Both are measurable
   (`measurableSet_smoothScreenSet`, `measurableSet_manySmoothScreens`).
2. `abs_stepSetCondExpect_sub_le_of_subset`: a bound `|E_{S₀} f - c| ≤ η` at every outside
   passes to every decidable set `S` that holds `S₀`, with the same `c` and `η`.
   `stepSetCondExpect_mem_Icc`: a one-rung mean of a function with values in `[a₀, b₀]` has its
   values in `[a₀, b₀]`.
3. `oneRung_centreField_sub_reference_le`: THE ONE-RUNG MEAN OF A CENTRE FIELD AT EVERY COARSE
   FIELD AND EVERY OUTSIDE. For a finite set `Q₀` of stride indices, each at least
   `3 (D₀ + 2)` and any two at least `2 (D₀ + 2)` apart, the set `S₀` of the non-tree links of
   the blocks within `ρS` of the centre, a measurable `F` with `a₀ ≤ F ≤ b₀` that reads the
   tree-gauge values of the blocks within `n + 3` of the centre, and a reference fine field
   `U_ref`: for EVERY coarse field `Vc`, every decidable `S` that holds `S₀` and every fine
   field `U`,
   `|E_S F Vc U - E_{S₀} F Vc U_ref| ≤ (b₀ - a₀) rate ^ K₀ + (b₀ - a₀) 1_{Vc ∉ manySmoothScreens}`.

## The row

The shield of the set 1223wq is a statement at a coarse field with smooth screens, with a
number `c` it does not name. Here it is put in the form the ball identity of the set 1223wr
takes: a bound at EVERY coarse field, with the function `m Vc = E_{S₀} F Vc U_ref` of the
coarse field in the place of `c` (continuous in `Vc` by root 953), the bad set the complement
of `manySmoothScreens`, and every larger set of fine links in the place of `S₀`.

## The constant at the values its hypotheses force

`ε = (b₀ - a₀) rate ^ K₀` and `C = b₀ - a₀` in the letters of the set 1223wr; the rate is that
of the set 1223wq. At a coarse field outside `manySmoothScreens` the bound is `b₀ - a₀` plus
`ε`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), in the form of the bundle `CoverSubExpMGFLayer2AHyp`: the hypothesis `hdet` of
`abs_ballCondExpect_sub_kernelMean_le` and of `abs_annulusCondCentred_sub_le_on_softEvent`
(the set 1223wr) for the cell field, at the sets `S` of the links of the balls of the radii
`R + j`.

## The controls

With `K₀ = 0` the set `manySmoothScreens` is the whole space and the bound is `b₀ - a₀`. With
`S = S₀` and `U = U_ref` the left side is zero.

## Domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_c`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D
open Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D
open Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.SwapDefectEnlargement
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

/-! ## Section 1. The coarse fields with smooth screens -/

/-- The coarse fields whose plaquettes on the `(D₀ + 4)`-collar of the 3-collar of the stride
    group `q` around `z₀` have deficits at most `T_c`. -/
def smoothScreenSet {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ : ℕ) (T_c : ℝ) (q : ℕ) : Set (Link4D Nc → G) :=
  {Vc | ∀ P_c : Plaquette4D Nc,
    P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)) →
    pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c}

/-- The set of the coarse fields with a smooth screen is closed, hence measurable. -/
theorem measurableSet_smoothScreenSet {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ : ℕ) (T_c : ℝ) (q : ℕ) :
    MeasurableSet (smoothScreenSet L z₀ n D₀ T_c q) := by
  have heq : smoothScreenSet L z₀ n D₀ T_c q =
      ⋂ P_c : Plaquette4D Nc, ⋂ (_ : P_c.1 ∈ regCollarBlocks Nc (D₀ + 4)
          (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q))),
        {Vc : Link4D Nc → G |
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c} := by
    ext Vc
    simp [smoothScreenSet]
  rw [heq]
  refine MeasurableSet.iInter fun P_c ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hhol_c : Continuous (fun Vc : Link4D Nc → G ↦ plaquetteHolonomy4D Vc P_c) :=
    continuous_plaquetteHolonomy4D G P_c
  have hdef_c : Continuous (fun g : G ↦ pairDeficit L.carrier.rep 1 g) := by
    unfold pairDeficit
    exact continuous_const.sub
      (L.carrier.continuous_wilsonPlaq.comp (continuous_const.mul continuous_id))
  exact (isClosed_le (hdef_c.comp hhol_c) continuous_const).measurableSet

/-- The coarse fields with `K₀` smooth screens among the stride indices of `Q₀`. -/
def manySmoothScreens {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ : ℕ) (T_c : ℝ) (Q₀ : Finset ℕ) (K₀ : ℕ) :
    Set (Link4D Nc → G) :=
  {Vc | ∃ Q : Finset ℕ, Q ⊆ Q₀ ∧ Q.card = K₀ ∧
    ∀ q ∈ Q, Vc ∈ smoothScreenSet L z₀ n D₀ T_c q}

/-- The set of the coarse fields with `K₀` smooth screens is measurable. -/
theorem measurableSet_manySmoothScreens {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ : ℕ) (T_c : ℝ) (Q₀ : Finset ℕ) (K₀ : ℕ) :
    MeasurableSet (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀) := by
  have heq : manySmoothScreens L z₀ n D₀ T_c Q₀ K₀ =
      ⋃ Q ∈ Q₀.powerset.filter (fun Q : Finset ℕ ↦ Q.card = K₀),
        ⋂ q ∈ Q, smoothScreenSet L z₀ n D₀ T_c q := by
    ext Vc
    constructor
    · rintro ⟨Q, hQs, hQc, hQ⟩
      exact Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQs, hQc⟩,
        Set.mem_iInter₂.mpr hQ⟩
    · intro h
      obtain ⟨Q, hQF, hQ⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hQF
      exact ⟨Q, Finset.mem_powerset.mp hp, hc, Set.mem_iInter₂.mp hQ⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun Q _ ↦
    Finset.measurableSet_biInter Q fun q _ ↦ measurableSet_smoothScreenSet L z₀ n D₀ T_c q

/-! ## Section 2. From a set of fine links to every larger set -/

/-- A one-rung mean of a function with values in `[a₀, b₀]` has its values in `[a₀, b₀]`. -/
theorem stepSetCondExpect_mem_Icc (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {a₀ b₀ : ℝ}
    (hfb : ∀ U, a₀ ≤ f U ∧ f U ≤ b₀) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    a₀ ≤ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U ∧
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U ≤ b₀ := by
  have hb : ∀ U', |f U'| ≤ max |a₀| |b₀| := fun U' ↦
    abs_le_max_abs_abs (hfb U').1 (hfb U').2
  have hlo := stepSetCondExpect_mono G hs a β S (measurable_const (a := a₀)) hf
    (B₁ := |a₀|) (fun _ ↦ le_rfl) hb (fun U' ↦ (hfb U').1) Vc U
  have hup := stepSetCondExpect_mono G hs a β S hf (measurable_const (a := b₀))
    hb (B₂ := |b₀|) (fun _ ↦ le_rfl) (fun U' ↦ (hfb U').2) Vc U
  rw [stepSetCondExpect_const G hs a β S a₀ Vc U] at hlo
  rw [stepSetCondExpect_const G hs a β S b₀ Vc U] at hup
  exact ⟨hlo, hup⟩

/-- A bound `|E_{S₀} f - c| ≤ η` at every outside passes to every decidable set that holds
    `S₀`, with the same `c` and `η`. -/
theorem abs_stepSetCondExpect_sub_le_of_subset (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S₀ S : Link4D Nf → Prop) [DecidablePred S₀] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S₀ e → S e)
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hfb : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) {c η : ℝ}
    (h₀ : ∀ U, |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S₀ f Vc U - c| ≤ η)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U - c| ≤ η := by
  have htow := stepSetCondExpect_tower G hs a β S₀ S hsub hf hfb Vc U
  have hm0 := measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S₀ hf Vc
  have hb0 : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S₀ f Vc U'| ≤ B :=
    fun U' ↦ abs_stepSetCondExpect_le G hs a β S₀ hf hfb Vc U'
  have hup := stepSetCondExpect_mono G hs a β S hm0 (measurable_const (a := c + η))
    hb0 (B₂ := |c + η|) (fun _ ↦ le_rfl)
    (fun U' ↦ by linarith [(abs_le.mp (h₀ U')).2]) Vc U
  have hlo := stepSetCondExpect_mono G hs a β S (measurable_const (a := c - η)) hm0
    (B₁ := |c - η|) (fun _ ↦ le_rfl) hb0
    (fun U' ↦ by linarith [(abs_le.mp (h₀ U')).1]) Vc U
  rw [stepSetCondExpect_const G hs a β S (c + η) Vc U, htow] at hup
  rw [stepSetCondExpect_const G hs a β S (c - η) Vc U, htow] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 3. The one-rung mean of a centre field at every coarse field -/

/-- **THE ONE-RUNG MEAN OF A CENTRE FIELD AT EVERY COARSE FIELD AND EVERY OUTSIDE.** Against
    its value over the non-tree links of the blocks within `ρS` at a reference fine field:
    within `(b₀ - a₀) rate ^ K₀` at a coarse field with `K₀` smooth screens among `Q₀`, and
    within `b₀ - a₀` at every coarse field. -/
theorem oneRung_centreField_sub_reference_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) (Q₀ : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q₀, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q')
        {g : ℝ} (_hg_nn : 0 ≤ g)
        (_hg : ∀ q ∈ Q₀,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)).card : ℝ) ≤ g)
        (ρS : ℕ)
        (_hρ0 : (D₀ + 2) * (n + 9) + n + 3 ≤ ρS)
        (_hρ : ∀ q ∈ Q₀, q * (n + 9) + n + 4 + D₀ ≤ ρS)
        {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        {β : ℝ} (_hβ : β_c ≤ β)
        (F : (Link4D Nf → G) → ℝ) {a₀ b₀ δ_max : ℝ}
        (_hF_m : Measurable F) (_hab : a₀ ≤ b₀) (_hFb : ∀ U, a₀ ≤ F U ∧ F U ≤ b₀)
        (_hF_reads : ReadsTreeGaugeOn hNf
          (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ n + 3) F)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ q ∈ Q₀,
          let r_in := q * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hhalf : g * Real.exp (-(c_gain * β / 4)) ≤ 1 / 2)
        (K₀ : ℕ) (U_ref : Link4D Nf → G)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS) e → S e)
        (Vc : Link4D Nc → G) (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S F Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf
                (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS))
              F Vc U_ref| ≤
          (b₀ - a₀) *
              (g * Real.exp (-(c_gain * β / 4)) + 2 * Real.exp δ_max *
                (screenB δ_max + screenA δ_max * (g * Real.exp (-(c_gain * β / 4))))) ^ K₀ +
            (b₀ - a₀) *
              (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) Vc := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hmain⟩ := oneRung_shield_of_screens_chosen_by_the_coarse_field L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ n Q₀ hQ0 hQsep g hg_nn hg ρS hρ0 hρ T_c hTc_nn hTc_le β hβ
    F a₀ b₀ δ_max hF_m hab hFb hF_reads hδ_max hδ_le hhalf K₀ U_ref S _ hS Vc U
  have hs := L.carrier.continuous_wilsonPlaq
  have hba : 0 ≤ b₀ - a₀ := by linarith
  have hFB : ∀ U', |F U'| ≤ max |a₀| |b₀| := fun U' ↦
    abs_le_max_abs_abs (hFb U').1 (hFb U').2
  obtain ⟨rate, hrate⟩ : ∃ rate : ℝ, rate = g * Real.exp (-(c_gain * β / 4)) +
      2 * Real.exp δ_max *
        (screenB δ_max + screenA δ_max * (g * Real.exp (-(c_gain * β / 4)))) := ⟨_, rfl⟩
  rw [← hrate]
  have hp_nn : 0 ≤ g * Real.exp (-(c_gain * β / 4)) := mul_nonneg hg_nn (Real.exp_pos _).le
  have hA0 : 0 ≤ screenA δ_max := by
    unfold screenA
    positivity
  have hB0 : 0 ≤ screenB δ_max := by
    unfold screenB
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ_max)) (by positivity)
  have hrate_nn : 0 ≤ rate := by
    rw [hrate]
    exact add_nonneg hp_nn (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
      (add_nonneg hB0 (mul_nonneg hA0 hp_nn)))
  by_cases hV : Vc ∈ manySmoothScreens L z₀ n D₀ T_c Q₀ K₀
  · -- a coarse field with `K₀` smooth screens
    have hind : (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) Vc = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV) _
    obtain ⟨Q, hQs, hQc, hQ⟩ := hV
    rw [hind, mul_zero, add_zero]
    obtain ⟨c, hc⟩ := hmain hNf z₀ n Q (fun q hq ↦ hQ0 q (hQs hq))
      (fun q hq q' hq' h ↦ hQsep q (hQs hq) q' (hQs hq') h) hg_nn
      (fun q hq ↦ hg q (hQs hq))
      (regNonTreeLinkSet hNf (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS))
      ρS (fun e hnt he ↦ ⟨hnt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩) hρ0
      (fun q hq ↦ hρ q (hQs hq)) Vc hTc_nn hTc_le (fun q hq ↦ hQ q hq) hβ F hF_m hab hFb
      hF_reads hδ_max (fun q hq ↦ hδ_le q (hQs hq)) hhalf
    rw [hQc, ← hrate] at hc
    have hS_bd := abs_stepSetCondExpect_sub_le_of_subset G hs (a_ker * β) β
      (regNonTreeLinkSet hNf (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS))
      S hS hF_m hFB Vc hc U
    have href := hc U_ref
    have e : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          F Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf
            (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS)) F Vc U_ref =
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          F Vc U - c) -
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf
            (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS)) F Vc U_ref - c) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  · -- every coarse field: both means lie in `[a₀, b₀]`
    have hind : (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) Vc = 1 :=
      Set.indicator_of_mem hV _
    rw [hind, mul_one]
    have hI1 := stepSetCondExpect_mem_Icc G hs (a_ker * β) β S hF_m hFb Vc U
    have hI2 := stepSetCondExpect_mem_Icc G hs (a_ker * β) β
      (regNonTreeLinkSet hNf (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ ρS))
      hF_m hFb Vc U_ref
    have hpow : 0 ≤ (b₀ - a₀) * rate ^ K₀ := mul_nonneg hba (pow_nonneg hrate_nn K₀)
    rw [abs_le]
    constructor <;> linarith [hI1.1, hI1.2, hI2.1, hI2.2]

end

end Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
