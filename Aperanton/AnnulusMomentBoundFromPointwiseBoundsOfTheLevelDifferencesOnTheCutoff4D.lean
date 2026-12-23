/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D

/-!
# The annulus moment bound from pointwise bounds of the level differences on the cutoff

Namespace
`Aperanton.AnnulusMomentBoundFromPointwiseBoundsOfTheLevelDifferencesOnTheCutoff4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The ladder's mean `iterTowerExpect4D` with its monotonicity and its value at a constant; the
pyramid's mean of a function of the pair (root 2206); the level differences of a function of
the pair, the dial corrected cell field and the annulus moment bound from the two ladder means
of each level difference (the module of the set 1223wh).

## What it proves

1. `iterTowerExpect4D_cutoff_mul_exp_le_of_abs_le_on_support`: for a continuous weight `w ≤ 1`
   of the ladder and a continuous `X` with `|X| ≤ ε` at every point where `w` is not zero, the
   ladder's mean of `w exp (t X)` is at most `exp (|t| ε)`, for every real `t`.
2. `annulusCondCentred_mgf_and_compl_of_dialCorrected_pointwise_level_bounds`: THE ANNULUS
   MOMENT BOUND FROM POINTWISE BOUNDS ON THE SUPPORT OF THE CUTOFF. For the dial corrected
   cell field on a ladder of `r + 1` rungs: if its coarsest mean has values at any two
   coarsest fields that differ by at most `K₀`, and for every `k < r + 1` the pyramid mean of
   its level difference `k` is at most `ε (k + 1)` in absolute value at every point of the
   ladder where the cutoff is not zero, then the exponential moment of `a` times the annulus
   mean of the cell field on the soft event is at most `e (2 M₁ + 1)` with
   `M₁ = θ 0 exp ((a / θ 0) K₀) + Σ_{k < r + 1} θ (k + 1) exp ((a / θ (k + 1)) ε (k + 1))`,
   and the complement of the event weighs at most `R (a B + 1)` times the weight of `1 - χ`.

## The constant at the values its hypotheses force

`M₁` is at most `e` when `K₀ ≤ θ 0 / a` and `ε (k + 1) ≤ θ (k + 1) / a` for every `k`: with
`a` of the order `16 ^ (r + 1) R' ^ 4 / (c_R C_ann₀)` and the `θ` of sum one, the pyramid mean
of the level difference `k` is asked of the order `θ (k + 1) / 16 ^ (r + 1)` on the support
of the cutoff. A bound of the ladder's mean of `χ exp ((a / θ) X)` by the weight of an event
times `exp ((a / θ) sup |X|)` is of no use at that parameter; statement 2 asks the bound of
`X` itself, at every point of the support.

## The field it works towards

`hpyr_large` of root 966, whose conclusion is the moment clause of
`CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root 1594). After this
statement the two ladder bounds of the corrected field are left as: `hosc` (the oscillation
of its coarsest mean) and, for every level, a bound of the pyramid mean of the level
difference at the points of the support of the cutoff.

## The controls

With `ε = 0` the level differences have pyramid mean zero on the support and
`M₁ = θ 0 exp ((a / θ 0) K₀) + Σ θ (k + 1)`. In statement 1 with `w = 0` the left side is
zero.

## Domain of the theorems

Every compact Hausdorff second countable topological group with its Borel sigma algebra,
every continuous plaquette function, every ladder.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentBoundFromPointwiseBoundsOfTheLevelDifferencesOnTheCutoff4D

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
open Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a continuous weight `w ≤ 1` of the ladder and a continuous `X` with `|X| ≤ ε` at every
    point where `w` is not zero, the ladder's mean of `w exp (t X)` is at most
    `exp (|t| ε)`. -/
theorem iterTowerExpect4D_cutoff_mul_exp_le_of_abs_le_on_support {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (n : ℕ) {w X : ScaleTower4D G Nc n → ℝ} (hw : Continuous w) (hX : Continuous X)
    (hw1 : ∀ tr, w tr ≤ 1) {ε : ℝ} (hsupp : ∀ tr, w tr ≠ 0 → |X tr| ≤ ε) (t : ℝ) :
    iterTowerExpect4D G s aSeq β₀ Nc n (fun tr ↦ w tr * Real.exp (t * X tr)) ≤
      Real.exp (|t| * ε) := by
  have hpt : ∀ tr : ScaleTower4D G Nc n,
      w tr * Real.exp (t * X tr) ≤ Real.exp (|t| * ε) := by
    intro tr
    by_cases h0 : w tr = 0
    · rw [h0, zero_mul]
      exact (Real.exp_pos _).le
    · have h1 : t * X tr ≤ |t| * ε :=
        (le_abs_self _).trans ((abs_mul t (X tr)).le.trans
          (mul_le_mul_of_nonneg_left (hsupp tr h0) (abs_nonneg t)))
      calc w tr * Real.exp (t * X tr) ≤ 1 * Real.exp (t * X tr) :=
            mul_le_mul_of_nonneg_right (hw1 tr) (Real.exp_pos _).le
        _ = Real.exp (t * X tr) := one_mul _
        _ ≤ Real.exp (|t| * ε) := Real.exp_le_exp.mpr h1
  have hL : Continuous (fun tr : ScaleTower4D G Nc n ↦ w tr * Real.exp (t * X tr)) :=
    hw.mul (Real.continuous_exp.comp (continuous_const.mul hX))
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ Nc n hL
    (continuous_const : Continuous fun _ : ScaleTower4D G Nc n ↦ Real.exp (|t| * ε)) hpt
  rw [iterTowerExpect4D_const G hs aSeq β₀ Nc n] at hmono
  exact hmono

/-- **THE ANNULUS MOMENT BOUND FROM POINTWISE BOUNDS OF THE LEVEL DIFFERENCES ON THE SUPPORT
    OF THE CUTOFF.** For the dial corrected cell field on a ladder of `r + 1` rungs: if its
    coarsest mean has values at any two coarsest fields that differ by at most `K₀`, and for
    every `k < r + 1` the pyramid mean of its level difference `k` is at most `ε (k + 1)` in
    absolute value at every point of the ladder where the cutoff is not zero, then the
    exponential moment of `a` times the annulus mean of the cell field on the soft event is
    at most `e (2 M₁ + 1)`,
    `M₁ = θ 0 exp ((a / θ 0) K₀) + Σ θ (k + 1) exp ((a / θ (k + 1)) ε (k + 1))`, and the
    complement of the event weighs at most `R (a B + 1)` times the weight of `1 - χ`. -/
theorem annulusCondCentred_mgf_and_compl_of_dialCorrected_pointwise_level_bounds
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
    (θ ε : ℕ → ℝ) (hθ : ∀ i < r + 1 + 1, 0 < θ i)
    (hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1) {K₀ : ℝ}
    (hosc : ∀ V V' : Link4D (cube4 M) → G,
      coarsestMean s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) V -
        coarsestMean s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) V' ≤ K₀)
    (hpt : ∀ k < r + 1, ∀ tr : ScaleTower4D G (cube4 M) (r + 1),
      χ (castCfg h (towerTopConfig (r + 1) tr)) ≠ 0 →
        |pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
          (pairLevelDiff s aSeq β₀ M (r + 1)
            (correctedCellField s aSeq h ψ S c c₀) k) tr| ≤ ε (k + 1)) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * (θ 0 * Real.exp (a / θ 0 * K₀) +
        ∑ k ∈ Finset.range (r + 1),
          θ (k + 1) * Real.exp (a / θ (k + 1) * ε (k + 1))) + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  have hΦ := continuous_correctedCellField hs aSeq h hψ S c c₀
  have hw : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      χ (castCfg h (towerTopConfig (r + 1) tr))) :=
    hχ.comp ((continuous_castCfg h).comp (continuous_towerTopConfig (r + 1)))
  have hXc : ∀ k : ℕ, Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
        (pairLevelDiff s aSeq β₀ M (r + 1) (correctedCellField s aSeq h ψ S c c₀) k) tr) :=
    fun k ↦ continuous_pyrMeanOfPair hs aSeq β₀ M (r + 1) R' 0
      ((continuous_pairLevelMean hs aSeq β₀ M (r + 1) hΦ (k + 1)).sub
        (continuous_pairLevelMean hs aSeq β₀ M (r + 1) hΦ k))
  have hpos : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
        Real.exp (a / θ (k + 1) *
          pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
            (pairLevelDiff s aSeq β₀ M (r + 1)
              (correctedCellField s aSeq h ψ S c c₀) k) tr)) ≤
      Real.exp (a / θ (k + 1) * ε (k + 1)) := by
    intro k hk
    have hθk : 0 < θ (k + 1) := hθ (k + 1) (Nat.succ_lt_succ hk)
    have h1 := iterTowerExpect4D_cutoff_mul_exp_le_of_abs_le_on_support hs aSeq β₀ (cube4 M)
      (r + 1) hw (hXc k) (fun tr ↦ hχ1 _) (hpt k hk) (a / θ (k + 1))
    rw [abs_of_nonneg (div_nonneg ha hθk.le)] at h1
    exact h1
  have hneg : ∀ k < r + 1, iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
        Real.exp (-a / θ (k + 1) *
          pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
            (pairLevelDiff s aSeq β₀ M (r + 1)
              (correctedCellField s aSeq h ψ S c c₀) k) tr)) ≤
      Real.exp (a / θ (k + 1) * ε (k + 1)) := by
    intro k hk
    have hθk : 0 < θ (k + 1) := hθ (k + 1) (Nat.succ_lt_succ hk)
    have h1 := iterTowerExpect4D_cutoff_mul_exp_le_of_abs_le_on_support hs aSeq β₀ (cube4 M)
      (r + 1) hw (hXc k) (fun tr ↦ hχ1 _) (hpt k hk) (-a / θ (k + 1))
    have habs : |-a / θ (k + 1)| = a / θ (k + 1) := by
      rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg ha hθk.le)]
    rw [habs] at h1
    exact h1
  exact annulusCondCentred_mgf_and_compl_of_dialCorrected_level_differences hs aSeq β₀ h hR
    hρ hψ ha hB hχ hχ0 hχ1 hχ_ext S c c₀ θ (fun i ↦ Real.exp (a / θ i * ε i)) hθ hsum hosc
    hpos hneg

end

end Aperanton.AnnulusMomentBoundFromPointwiseBoundsOfTheLevelDifferencesOnTheCutoff4D
