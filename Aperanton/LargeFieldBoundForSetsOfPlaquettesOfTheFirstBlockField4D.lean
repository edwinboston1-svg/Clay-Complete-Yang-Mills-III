/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D

/-!
# The large-field bound for sets of plaquettes of the first block field

Namespace `Aperanton.LargeFieldBoundForSetsOfPlaquettesOfTheFirstBlockField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` of the plaquette function of a compact connected simple datum `L` on
the doubled torus `scaleBox4D 1 Nc` at a coupling `β₀ ≥ 1`, the stapled block kernel at the
sharpness `a_ker β₀` through the kernel mean `kernelMean` (root 2357), the plaquette deficits
`d - s (plaquetteHolonomy4D V q)` of the first block field `V`, the bad cells
`cellBadStepEvent` of root 852 with their joint weight (root 869) and the bad cell next to a
rough coarse plaquette (root 927).

## What it proves

1. `shiftSite4D_left_injective`: the shift of a site along a direction is injective.
2. `PlaqCand`, `candSite`: the three cells next to a coarse plaquette: its base site and the
   two shifts of the base site along the directions of its plane.
3. `card_fibre_candSite_le`: for a set `S` of plaquettes with different base sites and a
   choice `e` of one of the three cells at each plaquette of `S`, at most 48 plaquettes of `S`
   have the same chosen cell.
4. `ymExpect4D_kernelMean_roughPlaquetteSet_le`: THE LARGE-FIELD BOUND OF THE FIRST BLOCK
   FIELD. With `C_bad`, `c_bad` the constants of root 869 at `(δ_f, δ_w)`: on every coarse box
   with even sides, for `β₀ ≥ 1`, a threshold `δ > 64 δ_f + 24 δ_w` and every set `S` of coarse
   plaquettes with different base sites, Wilson's mean of the kernel weight of the first block
   fields whose plaquettes of `S` all have deficit at least `δ` is at most
   `(3 max(1, C_bad) exp (-(c_bad / 48) β₀)) ^ card S`.

## The row

Root 863 bounds, under Wilson's weight, the weight of the fine fields whose plaquettes of a set
all have a large deficit by a product over the set. The weight of the coarse fields with few
smooth screens (root of the set 1223wt) is a statement on screens. At the second level the bad
cells of the pair (second block field, first block field) hold plaquettes of the FIRST block
field with a large deficit, and the product bound is asked of sets of such plaquettes under the
law of the first block field. Here it is proved: a coarse plaquette with deficit above
`64 δ_f + 24 δ_w` has a bad cell at its base site or at one of the two shifts along its plane
(root 927); a set of plaquettes with different base sites gives a set of bad cells with at
least a 48th of its number; the joint weight of a set of bad cells is the product (root 869).

## The constant at the values its hypotheses force

The rate is `c_bad / 48` per plaquette and the constant `3 max(1, C_bad)`: the bound is below
one once `β₀ ≥ 48 log (3 max(1, C_bad)) / c_bad`, a number of the group and of `(δ_f, δ_w)`.
The factor 48 is the count of the pairs (cell among three, plane directions) that a chosen
cell can serve; with plaquettes whose three cells are disjoint the same proof gives the rate
`c_bad`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of root 2371: at the step below the top step, the
weight of the second block fields with few smooth screens under two block steps. A screen of
the second block field that is not smooth has a bad cell of the pair (second block field,
first block field), which is a rough plaquette of the first block field in that cell or a
misaligned coupler; the first kind is bounded by this module, the second by the kernel of the
second step at every first block field (`stapledBlockKer_linkSet_wire_misalignment_le`, root
869).

## The controls

With `S` empty the bound is `1` and the kernel weight is that of every field. The hypothesis
`δ > 64 δ_f + 24 δ_w` is the one of root 927: at a threshold below it a plaquette with a large
deficit need not have a bad cell next to it.

## Domain of the theorems

`L` a compact connected simple Lie group with its carrier; `a_ker > 0`, `δ_f, δ_w > 0`,
`512 δ_f ≤ δ_w`; a coarse box with even sides and its doubled torus; `β₀ ≥ 1`; `S` a finite set
of coarse plaquettes with different base sites.
-/

set_option autoImplicit false

namespace Aperanton.LargeFieldBoundForSetsOfPlaquettesOfTheFirstBlockField4D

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
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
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
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
open Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
open Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
open Aperanton.MatchingFinishLineOnTheTwoLadderBoundsAndTheRungForms4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FinishLineOnTheStepLawOfTheLastColdCouplingAndTheNamedStatements4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
open Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D
open Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
open Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D

/-! ## Section 1. The three cells next to a coarse plaquette -/

/-- **(1) `shiftSite4D_left_injective`.** The shift of a site along a direction is
    injective. -/
theorem shiftSite4D_left_injective {N : Fin 4 → ℕ} (μ : Fin 4) {x y : Site4D N}
    (h : shiftSite4D x μ = shiftSite4D y μ) : x = y := by
  rw [Aperanton.ClayCompleteJaffeWittenTarget4D.shiftSite4D_eq_add_single,
    Aperanton.ClayCompleteJaffeWittenTarget4D.shiftSite4D_eq_add_single] at h
  exact add_right_cancel h

/-- **(2) `PlaqCand`.** The three places of a cell next to a coarse plaquette. -/
inductive PlaqCand : Type
  | base : PlaqCand
  | first : PlaqCand
  | second : PlaqCand
  deriving DecidableEq

instance : Fintype PlaqCand :=
  ⟨{PlaqCand.base, PlaqCand.first, PlaqCand.second}, fun x ↦ by cases x <;> simp⟩

/-- **(2) `candSite`.** The cell at a place next to a coarse plaquette: its base site, or the
    shift of the base site along the first or the second direction of its plane. -/
def candSite {N : Fin 4 → ℕ} (q : Plaquette4D N) : PlaqCand → Site4D N
  | PlaqCand.base => q.1
  | PlaqCand.first => shiftSite4D q.1 q.2.1.1
  | PlaqCand.second => shiftSite4D q.1 q.2.1.2

/-- The number of the places is three. -/
theorem card_plaqCand : Fintype.card PlaqCand = 3 := by
  decide

/-- **(3) `card_fibre_candSite_le`.** For a set `S` of plaquettes with different base sites and
    a choice `e` of a place at each plaquette of `S`: at most 48 plaquettes of `S` have the
    same chosen cell. -/
theorem card_fibre_candSite_le {N : Fin 4 → ℕ} (S : Finset (Plaquette4D N))
    (hS : ∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q') (e : S → PlaqCand) (w : Site4D N) :
    ((Finset.univ : Finset S).filter fun q ↦ candSite q.1 (e q) = w).card ≤ 48 := by
  classical
  have hcard : Fintype.card (PlaqCand × Fin 4 × Fin 4) = 48 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_plaqCand, Fintype.card_fin]
  have hinj : Set.InjOn (fun q : S ↦ (e q, q.1.2.1.1, q.1.2.1.2))
      (((Finset.univ : Finset S).filter fun q ↦ candSite q.1 (e q) = w) : Set S) := by
    intro q hq q' hq' hg
    have hq1 : candSite q.1 (e q) = w := (Finset.mem_filter.mp hq).2
    have hq2 : candSite q'.1 (e q') = w := (Finset.mem_filter.mp hq').2
    have he : e q = e q' := congrArg Prod.fst hg
    have hμ1 : q.1.2.1.1 = q'.1.2.1.1 := congrArg (fun t ↦ t.2.1) hg
    have hμ2 : q.1.2.1.2 = q'.1.2.1.2 := congrArg (fun t ↦ t.2.2) hg
    have hcc : candSite q.1 (e q') = candSite q'.1 (e q') := by
      rw [← he, hq1, he, hq2]
    have hbase : q.1.1 = q'.1.1 := by
      cases hi : e q' with
      | base =>
          rw [hi] at hcc
          exact hcc
      | first =>
          rw [hi] at hcc
          have h1 : shiftSite4D q.1.1 q.1.2.1.1 = shiftSite4D q'.1.1 q'.1.2.1.1 := hcc
          rw [hμ1] at h1
          exact shiftSite4D_left_injective _ h1
      | second =>
          rw [hi] at hcc
          have h1 : shiftSite4D q.1.1 q.1.2.1.2 = shiftSite4D q'.1.1 q'.1.2.1.2 := hcc
          rw [hμ2] at h1
          exact shiftSite4D_left_injective _ h1
    exact Subtype.ext (hS q.1 q.2 q'.1 q'.2 hbase)
  have h := Finset.card_le_card_of_injOn (fun q : S ↦ (e q, q.1.2.1.1, q.1.2.1.2))
    (fun q _ ↦ Finset.mem_univ _) hinj
  rw [Finset.card_univ, hcard] at h
  exact h

/-! ## Section 2. The large-field bound of the first block field -/

/-- **(4) `ymExpect4D_kernelMean_roughPlaquetteSet_le`.** THE LARGE-FIELD BOUND OF THE FIRST
    BLOCK FIELD. On every coarse box with even sides, for `β₀ ≥ 1`, a threshold
    `δ > 64 δ_f + 24 δ_w` and every set `S` of coarse plaquettes with different base sites:
    Wilson's mean of the kernel weight of the first block fields whose plaquettes of `S` all
    have deficit at least `δ` is at most `(C exp (-(c β₀))) ^ card S`, with
    `C = 3 max(1, C_bad)` and `c = c_bad / 48`, `C_bad`, `c_bad` the constants of root 869. -/
theorem ymExpect4D_kernelMean_roughPlaquetteSet_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ → ∀ {δ : ℝ}, 64 * δ_f + 24 * δ_w < δ →
        ∀ (S : Finset (Plaquette4D Nc)),
          (∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q') →
          ymExpect4D G L.carrier.wilsonPlaq β₀ (scaleBox4D 1 Nc)
              (kernelMean G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq
                (a_ker * β₀)
                ({V : Link4D Nc → G | ∀ q ∈ S, δ ≤ (L.repDim : ℝ) -
                  L.carrier.wilsonPlaq (plaquetteHolonomy4D V q)}.indicator
                    fun _ ↦ (1 : ℝ))) ≤
            (C * Real.exp (-c * β₀)) ^ S.card := by
  classical
  obtain ⟨C_bad, c_bad, hCb, hcb, h869⟩ :=
    iterTowerExpect4D_badCellSet_joint_weight_allClasses_le L ha hδf hδw h512
  have hCm1 : (1 : ℝ) ≤ max 1 C_bad := le_max_left _ _
  have hCm0 : (0 : ℝ) < max 1 C_bad := by linarith
  refine ⟨3 * max 1 C_bad, c_bad / 48, mul_pos (by norm_num) hCm0,
    div_pos hcb (by norm_num), ?_⟩
  intro Nc _ n' hn' β₀ hβ δ hδ S hS
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
  have hβ0 : 0 ≤ β₀ := by linarith
  -- the set of the first block fields with rough plaquettes on `S`
  obtain ⟨ES, hES⟩ : ∃ ES : Set (Link4D Nc → G), ES = {V : Link4D Nc → G | ∀ q ∈ S,
      δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D V q)} := ⟨_, rfl⟩
  rw [← hES]
  have hESm : MeasurableSet ES := by
    have e : ES = ⋂ q ∈ S, {V : Link4D Nc → G | δ ≤ (L.repDim : ℝ) -
        L.carrier.wilsonPlaq (plaquetteHolonomy4D V q)} := by
      rw [hES]
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    exact Finset.measurableSet_biInter S fun q _ ↦
      (isClosed_le continuous_const
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G q)))).measurableSet
  let E : Set ((Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G)) := Prod.fst ⁻¹' ES
  have hE : MeasurableSet E := measurable_fst hESm
  let Bset : (S → PlaqCand) → Finset (Site4D Nc) := fun e ↦
    (Finset.univ : Finset S).image fun q ↦ candSite q.1 (e q)
  let A : (S → PlaqCand) → Set ((Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G)) :=
    fun e ↦ ⋂ w ∈ Bset e,
      cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w w
  have hA : ∀ e ∈ (Finset.univ : Finset (S → PlaqCand)), MeasurableSet (A e) := fun e _ ↦
    Finset.measurableSet_biInter (Bset e) fun z _ ↦
      measurableSet_cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w z
  -- a rough plaquette has a bad cell at one of its three places
  have hsub : ∀ p ∈ E, ∃ e ∈ (Finset.univ : Finset (S → PlaqCand)), p ∈ A e := by
    intro p hp
    have hpS : ∀ q ∈ S, δ ≤ (L.repDim : ℝ) -
        L.carrier.wilsonPlaq (plaquetteHolonomy4D p.1 q) := by
      have h : p.1 ∈ ES := hp
      rw [hES] at h
      exact h
    have hex : ∀ q : S, ∃ i : PlaqCand,
        p ∈ cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w
          (candSite q.1 i) := by
      intro q
      have hbig : 64 * δ_f + 24 * δ_w <
          (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D p.1 q.1) :=
        lt_of_lt_of_le hδ (hpS q.1 q.2)
      rcases exists_badCell_of_coarsePlaquette_deficit_gt L hNf p.1 p.2 q.1 hbig with
        h | h | h
      · exact ⟨PlaqCand.base, h⟩
      · exact ⟨PlaqCand.first, h⟩
      · exact ⟨PlaqCand.second, h⟩
    choose e he using hex
    refine ⟨e, Finset.mem_univ e, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hw
    exact he q
  have hunion := oneRung_indicator_le_sum G hs (a_ker * β₀) β₀ Nc
    (Finset.univ : Finset (S → PlaqCand)) hE hA hsub
  -- one choice of the places
  obtain ⟨Ex, hEx⟩ : ∃ Ex : ℝ, Ex = Real.exp (-(c_bad / 48) * β₀) := ⟨_, rfl⟩
  have hEx0 : 0 < Ex := by
    rw [hEx]
    exact Real.exp_pos _
  have hterm : ∀ e ∈ (Finset.univ : Finset (S → PlaqCand)),
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
          ((A e).indicator fun _ ↦ (1 : ℝ)) ≤
        (max 1 C_bad) ^ S.card * Ex ^ S.card := by
    intro e _
    have h := h869 Nc n' hn' hβ (Bset e)
    refine h.trans ?_
    have hn_le : (Bset e).card ≤ S.card := by
      have h1 : (Bset e).card ≤ (Finset.univ : Finset S).card := Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_coe] at h1
      exact h1
    have hm_le : S.card ≤ 48 * (Bset e).card := by
      have h1 := Finset.card_le_mul_card_image (f := fun q : S ↦ candSite q.1 (e q))
        (Finset.univ : Finset S) 48
        (fun w _ ↦ card_fibre_candSite_le S hS e w)
      rw [Finset.card_univ, Fintype.card_coe] at h1
      exact h1
    rw [mul_pow]
    have hC1 : C_bad ^ (Bset e).card ≤ (max 1 C_bad) ^ S.card :=
      (pow_le_pow_left₀ hCb.le (le_max_right 1 C_bad) _).trans
        (pow_le_pow_right₀ hCm1 hn_le)
    have hE1 : Real.exp (-c_bad * β₀) ^ (Bset e).card ≤ Ex ^ S.card := by
      rw [hEx, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hcast : (S.card : ℝ) ≤ 48 * ((Bset e).card : ℝ) := by exact_mod_cast hm_le
      have hcβ : 0 ≤ c_bad * β₀ := mul_nonneg hcb.le hβ0
      nlinarith [hcast, hcβ]
    exact mul_le_mul hC1 hE1 (pow_nonneg (Real.exp_pos _).le _)
      (pow_nonneg hCm0.le _)
  -- the ladder of one block step against Wilson's mean of the kernel weight
  have hΨm : Measurable (E.indicator fun _ : (Link4D Nc → G) ×
      (Link4D (scaleBox4D 1 Nc) → G) ↦ (1 : ℝ)) := measurable_const.indicator hE
  have hΨb : ∀ p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G),
      |E.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
    by_cases h : p ∈ E
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact zero_le_one
  have hconv := oneRung_expect_eq_wilson_kernelMean_of_bdd G hs (a_ker * β₀) β₀ Nc hΨm hΨb
  have hfun : (fun U : Link4D (scaleBox4D 1 Nc) → G ↦
        ∫ V : Link4D Nc → G,
          stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq
              (a_ker * β₀) U V * E.indicator (fun _ ↦ (1 : ℝ)) (V, U)
          ∂(linkHaar4D G Nc)) =
      kernelMean G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀)
        (ES.indicator fun _ ↦ (1 : ℝ)) := by
    funext U
    unfold kernelMean
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    have hind : E.indicator (fun _ ↦ (1 : ℝ)) (V, U) = ES.indicator (fun _ ↦ (1 : ℝ)) V := by
      by_cases h : V ∈ ES
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (V, U) ∈ E from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (V, U) ∉ E from h)]
    change stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β₀) U V * E.indicator (fun _ ↦ (1 : ℝ)) (V, U) =
      stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β₀) U V * ES.indicator (fun _ ↦ (1 : ℝ)) V
    rw [hind]
  rw [hfun] at hconv
  rw [← hconv]
  have hcount : ((Finset.univ : Finset (S → PlaqCand)).card : ℝ) = 3 ^ S.card := by
    rw [Finset.card_univ, Fintype.card_fun, card_plaqCand, Fintype.card_coe]
    norm_num
  calc iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
        (E.indicator fun _ ↦ (1 : ℝ))
      ≤ ∑ e ∈ (Finset.univ : Finset (S → PlaqCand)),
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
            ((A e).indicator fun _ ↦ (1 : ℝ)) := hunion
    _ ≤ ∑ _e ∈ (Finset.univ : Finset (S → PlaqCand)),
          (max 1 C_bad) ^ S.card * Ex ^ S.card := Finset.sum_le_sum hterm
    _ = (3 * max 1 C_bad * Real.exp (-(c_bad / 48) * β₀)) ^ S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, hcount, hEx, mul_pow, mul_pow]
        ring

end

end Aperanton.LargeFieldBoundForSetsOfPlaquettesOfTheFirstBlockField4D
