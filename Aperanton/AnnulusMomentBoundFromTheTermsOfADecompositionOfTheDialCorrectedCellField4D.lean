/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D
import Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D

/-!
# The annulus moment bound from the terms of a decomposition of the dial corrected cell field

Namespace `Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The annulus moment bound from the ladder means of a field corrected at the top step
(`annulusCondCentred_mgf_and_compl_of_pyramid_topPairCorrection`, root 2276); the dial
observables of a set of coarse links `kernelDialOn`, their zero mean under the block kernel
and their continuity (root 2277); the pyramid's mean of a function of the pair
`pyrMeanOfPair`, the conditional mean of a constant plus a finite sum and the split of the
exponential of a sum under the ladder's mean (root 2206).

## What it proves

1. `pyrMeanOfPair_const_add_sum`: the pyramid's mean of a function of the pair that is a
   constant `K` plus a finite sum of continuous functions `Z i` of the pair is `K` plus the
   sum of the pyramid's means of the `Z i`.
2. `ladder_bound_of_pair_decomposition`: THE LADDER BOUND ALONG A DECOMPOSITION OF A FUNCTION
   OF THE PAIR. For a continuous weight `W ≥ 0` of the ladder, positive `θ i` of sum one,
   every real `a` and every reals `cs i`: the ladder's mean of
   `W exp (a (pyramid mean of Φ - (K + Σ cs i)))` is at most the sum over `i` of `θ i` times
   the ladder's mean of `W exp ((a / θ i) (pyramid mean of Z i - cs i))`.
3. `dialCorrection` (the function `c₀ kernelDialOn S c` of the top pair),
   `continuous_dialCorrection`, `integral_stapledBlockKer_mul_dialCorrection` (its mean under
   the kernel of the top step is zero at every finest configuration).
4. `annulusCondCentred_mgf_and_compl_of_dialCorrected_decomposition`: THE ANNULUS MOMENT BOUND
   FROM THE TERMS OF A DECOMPOSITION OF THE DIAL CORRECTED CELL FIELD. If the cell field at
   the top plus `c₀ kernelDialOn S c` at the top pair is a constant `K` plus the sum of
   continuous functions `Z 0, …, Z (N - 1)` of the pair, `K + Σ cs i` is the mean of the cell
   field, and for every `i` the two ladder means of the cutoff times
   `exp (± (a / θ i) (pyramid mean of Z i - cs i))` are at most `Mb i`, then the exponential
   moment of `a` times the annulus mean of the cell field on the soft event is at most
   `e (2 Σ θ i Mb i + 1)`, and the complement of the event weighs at most `R (a B + 1)` times
   the weight of `1 - χ`.

## The constant at the values its hypotheses force

The bound `Σ θ i Mb i` is a mean of the `Mb i`; the term `i` is asked at the parameter
`a / θ i`. No number of the lattice and no coupling enters.

## The field it works towards

`hpyr_large` of `coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements` (root 966),
whose conclusion is the moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second
premise of `complete_of_cold_schedule_and_spanning_cut_set`, root 1594): statement 4 has the
conclusion of root 2276, and its hypotheses are the two ladder means of each term of a
decomposition of the corrected field; the hypotheses `hΨ` and `hzero` of root 2276 are
discharged for the dial observables of any set of coarse links of the top step with any
weights.

## The controls

With `N = 1`, `θ 0 = 1`, `Z 0` the corrected field itself and `K = 0`, statement 4 is root
2276 at the dial correction. With `c₀ = 0` the corrected field is the cell field at the top.

## Domain of the theorems

Every compact Hausdorff second countable topological group with its Borel sigma algebra,
every continuous plaquette function, every ladder, every finite set of coarse links of the
top step, every real weights.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D

noncomputable section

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
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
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
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D

/-! ## Section 1. The dial correction of the top pair -/

/-- **The dial correction.** The function `c₀` times the dial observables of the set `S` of
    coarse links with the weights `c`, of the pair (coarse configuration, fine
    configuration) of one block step. -/
def dialCorrection (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {N₀ : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) (S : Finset (Link4D N₀)) (c : Link4D N₀ → ℝ) (c₀ : ℝ) :
    ScaleTower4D G N₀ 1 → ℝ :=
  fun p ↦ c₀ * kernelDialOn G s a S c p.1 p.2

/-- The dial correction is continuous. -/
theorem continuous_dialCorrection (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (S : Finset (Link4D N₀)) (c : Link4D N₀ → ℝ) (c₀ : ℝ) :
    Continuous (dialCorrection G s a S c c₀) := by
  unfold dialCorrection
  exact continuous_const.mul (continuous_kernelDialOn_pair G hs a S c)

/-- **THE MEAN OF THE DIAL CORRECTION UNDER THE KERNEL OF THE STEP IS ZERO**, at every fine
    configuration. -/
theorem integral_stapledBlockKer_mul_dialCorrection (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {r : ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (S : Finset (Link4D (scaleBox4D r Nc))) (c : Link4D (scaleBox4D r Nc) → ℝ) (c₀ : ℝ)
    (U : Link4D (scaleBox4D (r + 1) Nc) → G) :
    ∫ V : Link4D (scaleBox4D r Nc) → G,
      stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) s a U V *
        dialCorrection G s a S c c₀ (V, U) ∂(linkHaar4D G (scaleBox4D r Nc)) = 0 := by
  have h0 := integral_stapledBlockKer_mul_kernelDialOn G hs a U S c
  have e : (fun V : Link4D (scaleBox4D r Nc) → G ↦
      stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) s a U V *
        dialCorrection G s a S c c₀ (V, U)) =
      fun V : Link4D (scaleBox4D r Nc) → G ↦
        c₀ * (stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) s a U V *
          kernelDialOn G s a S c V U) := by
    funext V
    change stapledBlockKer G s a U V * (c₀ * kernelDialOn G s a S c V U) = _
    ring
  rw [e, integral_const_mul, h0, mul_zero]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The ladder bound along a decomposition of a function of the pair -/

/-- The pyramid's mean of a function of the pair that is a constant plus a finite sum of
    continuous functions of the pair. -/
theorem pyrMeanOfPair_const_add_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ} (N : ℕ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      Φ p = K + ∑ i ∈ Finset.range N, Z i p)
    (tr : ScaleTower4D G (cube4 M) r) :
    pyrMeanOfPair s aSeq β₀ M r R z Φ tr =
      K + ∑ i ∈ Finset.range N, pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr := by
  unfold pyrMeanOfPair
  have hfun : (fun ω' : TrajLink4D (cube4 M) r → G ↦
      Φ ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω')) =
      fun ω' ↦ K + ∑ i ∈ Finset.range N,
        Z i ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω') := by
    funext ω'
    exact hdec _
  rw [hfun]
  exact trajCondExpect_const_add_sum_range hs aSeq β₀ (cube4 M) r (pyrLinkPred M r R z)
    (towerToTrajHomeomorph G (cube4 M) r tr).1 K
    (fun i ω' ↦ Z i ((towerToTrajHomeomorph G (cube4 M) r tr).1, ω')) N
    (fun i hi ↦ (hZ i hi).comp (continuous_const.prodMk continuous_id)) _

/-- **THE LADDER BOUND ALONG A DECOMPOSITION OF A FUNCTION OF THE PAIR.** For a continuous
    weight `W ≥ 0` of the ladder, a function `Φ` of the pair that is a constant `K` plus the
    sum of continuous functions `Z 0, …, Z (N - 1)` of the pair, positive `θ i` of sum one,
    every real `a` and every reals `cs i`: the ladder's mean of
    `W exp (a (pyramid mean of Φ - (K + Σ cs i)))` is at most the sum over `i` of `θ i` times
    the ladder's mean of `W exp ((a / θ i) (pyramid mean of Z i - cs i))`. -/
theorem ladder_bound_of_pair_decomposition {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ}
    {W : ScaleTower4D G (cube4 M) r → ℝ} (hW : Continuous W) (hW0 : ∀ tr, 0 ≤ W tr)
    (N : ℕ) (θ : ℕ → ℝ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G),
      Φ p = K + ∑ i ∈ Finset.range N, Z i p)
    (a : ℝ) (cs : ℕ → ℝ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ W tr * Real.exp (a * (pyrMeanOfPair s aSeq β₀ M r R z Φ tr -
          (K + ∑ i ∈ Finset.range N, cs i)))) ≤
      ∑ i ∈ Finset.range N, θ i *
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ W tr * Real.exp (a / θ i *
            (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - cs i))) := by
  have hx : ∀ i < N, Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - cs i)) := fun i hi ↦
    continuous_const.mul ((continuous_pyrMeanOfPair hs aSeq β₀ M r R z (hZ i hi)).sub
      continuous_const)
  have h := iterTowerExpect4D_weight_mul_exp_sum_le hs aSeq β₀ (cube4 M) r hW hW0 N θ
    (fun i tr ↦ a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - cs i)) hx hθ hsum
  have e1 : (fun tr : ScaleTower4D G (cube4 M) r ↦ W tr * Real.exp (a *
      (pyrMeanOfPair s aSeq β₀ M r R z Φ tr - (K + ∑ i ∈ Finset.range N, cs i)))) =
      fun tr ↦ W tr * Real.exp (∑ i ∈ Finset.range N,
        a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - cs i)) := by
    funext tr
    rw [pyrMeanOfPair_const_add_sum hs aSeq β₀ M r R z N K Z hZ hdec tr, ← Finset.mul_sum,
      Finset.sum_sub_distrib,
      show K + ∑ i ∈ Finset.range N, pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          (K + ∑ i ∈ Finset.range N, cs i) =
        ∑ i ∈ Finset.range N, pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr -
          ∑ i ∈ Finset.range N, cs i by ring]
  have e2 : ∀ i : ℕ, (fun tr : ScaleTower4D G (cube4 M) r ↦ W tr * Real.exp
      (a * (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - cs i) / θ i)) =
      fun tr ↦ W tr * Real.exp (a / θ i *
        (pyrMeanOfPair s aSeq β₀ M r R z (Z i) tr - cs i)) := by
    intro i
    funext tr
    rw [mul_div_right_comm]
  rw [e1]
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e2 i]

/-! ## Section 3. The annulus moment bound from the terms of a decomposition -/

/-- **THE ANNULUS MOMENT BOUND FROM THE TERMS OF A DECOMPOSITION OF THE DIAL CORRECTED CELL
    FIELD.** If the cell field at the top plus the dial correction at the top pair is a
    constant `K` plus the sum of continuous functions `Z 0, …, Z (N - 1)` of the pair,
    `K + Σ cs i` is the mean of the cell field, and for every `i` the two ladder means of the
    cutoff times `exp (± (a / θ i) (pyramid mean of Z i - cs i))` are at most `Mb i`, then the
    exponential moment of `a` times the annulus mean of the cell field on the soft event is
    at most `e (2 Σ θ i Mb i + 1)` and the complement of the event weighs at most
    `R (a B + 1)` times the weight of `1 - χ`. -/
theorem annulusCondCentred_mgf_and_compl_of_dialCorrected_decomposition
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {a B : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (S : Finset (Link4D (scaleBox4D r (cube4 M))))
    (c : Link4D (scaleBox4D r (cube4 M)) → ℝ) (c₀ : ℝ)
    (N : ℕ) (θ Mb cs : ℕ → ℝ) (K : ℝ)
    (Z : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hZ : ∀ i < N, Continuous (Z i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      towerFnOnPair G (cube4 M) (r + 1)
          (fun tr' ↦ ψ 0 (castCfg h (towerTopConfig (r + 1) tr')) +
            dialCorrection G s (aSeq r) S c c₀ (topStepPairOfTower r tr')) p =
        K + ∑ i ∈ Finset.range N, Z i p)
    (hK : K + ∑ i ∈ Finset.range N, cs i = fieldMean s β₀ (cube4 M') ψ)
    (hpos : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a / θ i *
            (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0 (Z i) tr - cs i))) ≤ Mb i)
    (hneg : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a / θ i *
            (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0 (Z i) tr - cs i))) ≤ Mb i) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * (∑ i ∈ Finset.range N, θ i * Mb i) + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  have hcast : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have hW : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      χ (castCfg h (towerTopConfig (r + 1) tr))) :=
    hχ.comp (hcast.comp (continuous_towerTopConfig (r + 1)))
  have hW0 : ∀ tr : ScaleTower4D G (cube4 M) (r + 1),
      0 ≤ χ (castCfg h (towerTopConfig (r + 1) tr)) := fun tr ↦ hχ0 _
  have hp := ladder_bound_of_pair_decomposition hs aSeq β₀ M (r + 1) R' 0 hW hW0 N θ K Z hZ
    hθ hsum hdec a cs
  have hn := ladder_bound_of_pair_decomposition hs aSeq β₀ M (r + 1) R' 0 hW hW0 N θ K Z hZ
    hθ hsum hdec (-a) cs
  rw [hK] at hp hn
  have hsumle : ∀ F : ℕ → ℝ, (∀ i < N, F i ≤ Mb i) →
      ∑ i ∈ Finset.range N, θ i * F i ≤ ∑ i ∈ Finset.range N, θ i * Mb i := fun F hF ↦
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hF i (Finset.mem_range.mp hi))
        (hθ i (Finset.mem_range.mp hi)).le
  exact annulusCondCentred_mgf_and_compl_of_pyramid_topPairCorrection G hs aSeq β₀ h hR hρ hψ
    ha hB hχ hχ0 hχ1 hχ_ext (continuous_dialCorrection G hs (aSeq r) S c c₀)
    (integral_stapledBlockKer_mul_dialCorrection G hs (aSeq r) S c c₀)
    (hp.trans (hsumle _ hpos)) (hn.trans (hsumle _ hneg))

end

end Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
