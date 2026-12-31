/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelAgainstWeightsAtItsTwoLevelsFromTheRelativeMixingOfItsStep4D
import Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D

/-!
# The moments of the annulus mean from the relative mixing of every step of a ladder

Namespace `Aperanton.MomentsOfTheAnnulusMeanFromTheRelativeMixingOfEveryStepOfALadder4D`.

## What it proves

`levelMean`, `levelStep`, `towerBlock`, `levelCov` are the letters of root 2589; `RelativeW`
(root 2624) is the relative mixing of a step between the functions that read the tree gauge on
a region and the functions constant along a set of links.

THE DATA OF A LADDER OF `r` STEPS. For each level `i ≤ r` a set `T i` of links of the level
(the hole of the level) and a continuous function `P i` of the field of the level, with
`P 0 = 0`; for each `i < r` a region `ΛF i` of the level `i` that holds the two sites of every
link of `T i`, a measurable set `E i` of fields of the level `i`, a number `δ i ≥ 0` and a
bound `CP i` of `|P (i + 1)|`; the step from the level `i + 1` to the level `i` has the
relative mixing `RelativeW` between the region `ΛF i` and the set `T (i + 1)` with the number
`δ i` at every field of the level `i` off `E i`, and `P (i + 1)` reads the tree gauge on
`ΛF i`.

1. THE LETTERS. `mixingErr δ r i = exp (2 Σ_(i ≤ l < r) δ l) - 1`;
   `mixingUpWeight i = |towerBlock F i - P i| + mixingErr i |P i|`;
   `mixingDownWeight i = m |towerBlock F (i + 1) - P (i + 1)| + mixingErr i · m |P (i + 1)|`,
   `m` the mean of one step from the level `i + 1`; `mixingWeight i` is the upper weight plus,
   for `i < r`, the lower weight; `mixingExceptTotal` is the sum over `j < r` of
   `2 CP j (1 + exp (2 δ j)) exp (2 Σ_(j < l < r) δ l) Σ_(j < l < r) levelMean l 1_(E l) +
   2 CP j levelMean j 1_(E j)`. `mixingErr_nonneg`, `mixingErr_top`, `mixingErr_step`,
   `mixingWeight_nonneg`, `continuous_mixingWeight`.
2. THE PAIRING. `ymExpect4D_mul_le_sum_mixingWeight`: for continuous `H`, `F` of the finest
   field with `|H| ≤ Hb` and `H` constant along the links of `T r`:
   `E [H F] ≤ Σ_(i ≤ r) levelMean i (mixingWeight i · towerBlock |H| i) +
     mixingExceptTotal · Hb`.
3. THE MOMENTS OF THE ANNULUS MEAN.
   `ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing`: on a cube that is the finest
   box of the ladder, with every link of `T r` in the ball of the radius `R` about `z`, `F` the
   cell field at `z` less its mean, `θ i > 0` with the sum one and `S` a bound of the centred
   conditional mean: for every `n`,
   `E |annulusCondCentred R ψ z| ^ (n + 2) ≤
     Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ levelMean i (mixingWeight i ^ (n + 2)) +
     (n + 2) mixingExceptTotal S ^ (n + 1)`.
   THE LEFT SIDE OF THE MOMENT CLAUSE IS BOUNDED BY THE MOMENTS, AT EACH LEVEL OF THE LADDER,
   OF ONE WEIGHT BUILT FROM THE BLOCK OF THE CENTRED CELL FIELD, ITS LOCAL APPROXIMANT AND THE
   MIXING NUMBERS OF THE STEPS ABOVE THE LEVEL, PLUS THE WEIGHTS OF THE EXCEPTIONAL SETS.

## From which hypotheses

A continuous class function; the data of the ladder as stated. The relative mixing of a step
off a set of fields is the conclusion of `relativeW_of_annulus` (root 2624) at the fields
where the annulus of the level is clean; a level with no mixing asked enters with `E i` the
whole space and `P (i + 1) = 0`, `CP i = 0`: its exceptional term is zero and its weights are
`|towerBlock F (i + 1)|` and `m |towerBlock F (i + 1)|`.

## The row in the library

Root 2589 splits the pairing into the mean of the coarsest level and the covariances of the
levels. The module `CovarianceOfALevelAgainstWeightsAtItsTwoLevelsFromTheRelativeMixingOfItsStep4D`
bounds the covariance of a level by a weight at each of its two levels; root 2663 builds, for a
function of the outside, the function constant along the hole of each level; root 2656 takes a
weight at each level and gives the moments of the annulus mean. Here they are joined: the sum
over the levels is one weight at each level. Searched on 2026-12-25 at 19:06 with
`hand_20261210b/tools/allsearch/sg.mjs` by the conclusion: 28 statements of the library bound
a moment of `annulusCondCentred` (the second moment by the variance of the field; the moments
below the crossover, root 2380; the moments from weights that are given, roots 2511, 2587 and
2656), and the names of this module are new names of the library.

## The constants at the values the hypotheses force

With `Σ_(l < r) δ l ≤ 1/4`, `mixingErr δ r i ≤ 4 Σ_(i ≤ l < r) δ l` at every level and the
factor of `Σ levelMean l 1_(E l)` in the exceptional total is at most `8 CP j`. With
`θ i = 2 ^ (-(i + 1))` for `i < r` and `θ r = 2 ^ (-r)` the factor `(θ i ^ (n + 1))⁻¹` is
`2 ^ ((i + 1) (n + 1))`: a weight of the level `i` whose `(n + 2)`-th moment is at most
`(C 16 ^ (-i)) ^ (n + 2)` contributes `C ^ (n + 2) 2 ^ (n + 1) 2 ^ (-i (3 n + 7))`, summable
over the levels.

## The controls

For `r = 0` the ladder has one level, the weight is `|F - P 0| = |F|`, the exceptional total is
an empty sum, and statement 2 reads `E [H F] ≤ E [|F| |H|]`. With every `P (i + 1) = 0`,
`CP i = 0` and `E i` the whole space, statement 2 reads
`E [H F] ≤ Σ_i levelMean i ((|towerBlock F i| + m |towerBlock F (i + 1)|) towerBlock |H| i)`,
with no mixing asked.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374): its left side is the left side of
statement 3 at the cell field. The right side reads, at each level of the ladder, the moments
of the block of the centred cell field against its local approximant, the mixing numbers of
the steps, and the weights of the sets of fields where an annulus is not clean (root 2657 gives
such a weight from the one-step costs along a chain of sets).

## The names it supplies

`mixingErr`; `mixingErr_nonneg`; `mixingErr_top`; `mixingErr_step`; `mixingUpWeight`;
`mixingDownWeight`; `mixingWeight`; `mixingExceptTerm`; `mixingExceptTotal`;
`mixingWeight_nonneg`; `continuous_mixingUpWeight`; `continuous_mixingDownWeight`;
`continuous_mixingWeight`; `ymExpect4D_mul_le_sum_mixingWeight`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing`.

## Domain of the theorems

Every compact second countable Hausdorff group with a continuous class function, every
sharpness sequence and coupling, every ladder of block steps whose finest box is a cube, every
radius `R ≥ 1` and every order `n + 2`.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanFromTheRelativeMixingOfEveryStepOfALadder4D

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
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D
open Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D
open Aperanton.PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D

open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelMean_add levelStep_nonneg)
open Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
  (levelMean_mono)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_neg)
open Aperanton.BlockOfAFunctionOfTheOutsideAtEveryLevelUpToARelativeErrorConstantAlongAHole4D
  (exists_function_constant_along_the_hole abs_towerBlock_le_towerBlock_abs)
open Aperanton.CovarianceOfALevelAgainstWeightsAtItsTwoLevelsFromTheRelativeMixingOfItsStep4D
  (levelCov_le_of_relativeW_weighted)
open Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D
  (ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights)

/-! ## Section 1. The letters -/

/-- **(1) `mixingErr`.** THE RELATIVE ERROR OF THE LEVEL `i` of a ladder of `r` steps with the
    mixing numbers `δ`: `exp (2 Σ_(i ≤ l < r) δ l) - 1`. -/
def mixingErr (δ : ℕ → ℝ) (r i : ℕ) : ℝ := Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) - 1

/-- **(1) `mixingErr_nonneg`.** The relative error of a level is not negative. -/
theorem mixingErr_nonneg {δ : ℕ → ℝ} {r : ℕ} (hδ : ∀ i, i < r → 0 ≤ δ i) (i : ℕ) :
    0 ≤ mixingErr δ r i :=
  sub_nonneg.mpr (Real.one_le_exp (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun l hl ↦ hδ l (Finset.mem_Ico.mp hl).2)))

/-- **(1) `mixingErr_top`.** At the top level the relative error is zero. -/
theorem mixingErr_top (δ : ℕ → ℝ) (r : ℕ) : mixingErr δ r r = 0 := by
  unfold mixingErr
  rw [Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, sub_self]

/-- **(1) `mixingErr_step`.** The relative error of the level `j < r` from that of the level
    `j + 1` and the mixing number of the step:
    `exp (2 δ j) (1 + mixingErr (j + 1)) - 1 = mixingErr j`. -/
theorem mixingErr_step (δ : ℕ → ℝ) {r j : ℕ} (hj : j < r) :
    Real.exp (2 * δ j) * (1 + mixingErr δ r (j + 1)) - 1 = mixingErr δ r j := by
  unfold mixingErr
  have e : 2 * (δ j + ∑ l ∈ Finset.Ico (j + 1) r, δ l) =
      2 * δ j + 2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l := by ring
  rw [Finset.sum_eq_sum_Ico_succ_bot hj δ, e, Real.exp_add]
  ring

/-- **(1) `mixingUpWeight`.** THE UPPER WEIGHT OF THE LEVEL `i`: the distance of the block of `F`
    to `P i` plus the relative error of the level times `|P i|`. -/
def mixingUpWeight {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  |towerBlock s aSeq β₀ Nc r F i V - P i V| + mixingErr δ r i * |P i V|

/-- **(1) `mixingDownWeight`.** THE LOWER WEIGHT OF THE LEVEL `i`: the one-step mean of the
    distance of the block of `F` at the level `i + 1` to `P (i + 1)` plus the relative error of
    the level `i` times the one-step mean of `|P (i + 1)|`. -/
def mixingDownWeight {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  levelStep s aSeq β₀ Nc r i
      (fun U ↦ |towerBlock s aSeq β₀ Nc r F (i + 1) U - P (i + 1) U|) V +
    mixingErr δ r i * levelStep s aSeq β₀ Nc r i (fun U ↦ |P (i + 1) U|) V

/-- **(1) `mixingWeight`.** THE WEIGHT OF THE LEVEL `i`: the upper weight plus, below the top,
    the lower weight. -/
def mixingWeight {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  mixingUpWeight s aSeq β₀ Nc r δ F P i V +
    if i < r then mixingDownWeight s aSeq β₀ Nc r δ F P i V else 0

/-- **(1) `mixingExceptTerm`.** THE EXCEPTIONAL TERM OF THE STEP `j`: the weights of the
    exceptional sets of the levels above `j` and of the level `j`, with the bound of
    `P (j + 1)`. -/
def mixingExceptTerm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ CP : ℕ → ℝ) (E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)) (j : ℕ) : ℝ :=
  2 * CP j * (1 + Real.exp (2 * δ j)) *
      (Real.exp (2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l) *
        ∑ l ∈ Finset.Ico (j + 1) r,
          levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ))) +
    2 * CP j * levelMean s aSeq β₀ Nc r j ((E j).indicator fun _ ↦ (1 : ℝ))

/-- **(1) `mixingExceptTotal`.** THE EXCEPTIONAL TOTAL OF THE LADDER: the sum of the
    exceptional terms of its steps. -/
def mixingExceptTotal {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ CP : ℕ → ℝ) (E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)) : ℝ :=
  ∑ j ∈ Finset.range r, mixingExceptTerm s aSeq β₀ Nc r δ CP E j

/-- **(1) `mixingWeight_nonneg`.** The weight of a level is not negative. -/
theorem mixingWeight_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {δ : ℕ → ℝ} (hδ : ∀ i, i < r → 0 ≤ δ i)
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) :
    0 ≤ mixingWeight s aSeq β₀ Nc r δ F P i V := by
  have he := mixingErr_nonneg hδ i
  have hup : 0 ≤ mixingUpWeight s aSeq β₀ Nc r δ F P i V := by
    unfold mixingUpWeight
    exact add_nonneg (abs_nonneg _) (mul_nonneg he (abs_nonneg _))
  have hdn : 0 ≤ mixingDownWeight s aSeq β₀ Nc r δ F P i V := by
    unfold mixingDownWeight
    exact add_nonneg
      (levelStep_nonneg hs hs_conj aSeq β₀ Nc r i (fun U ↦ abs_nonneg _) V)
      (mul_nonneg he (levelStep_nonneg hs hs_conj aSeq β₀ Nc r i (fun U ↦ abs_nonneg _) V))
  unfold mixingWeight
  by_cases hir : i < r
  · rw [ite_eq_left hir]
    exact add_nonneg hup hdn
  · rw [ite_eq_right hir, add_zero]
    exact hup

/-- **(1) `continuous_mixingUpWeight`.** The upper weight of a level `i ≤ r` is continuous. -/
theorem continuous_mixingUpWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (δ : ℕ → ℝ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (i : ℕ) (hi : i < r + 1) :
    Continuous (fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V) := by
  have cF := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF i (Nat.lt_succ_iff.mp hi)
  exact (cF.sub (hPc i hi)).abs.add (continuous_const.mul (hPc i hi).abs)

/-- **(1) `continuous_mixingDownWeight`.** The lower weight of a level `i < r` is continuous. -/
theorem continuous_mixingDownWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (δ : ℕ → ℝ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (i : ℕ) (hi : i < r) :
    Continuous (fun V ↦ mixingDownWeight s aSeq β₀ Nc r δ F P i V) := by
  have cF1 := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (i + 1) hi
  have cP1 := hPc (i + 1) (Nat.succ_lt_succ hi)
  exact (continuous_levelStep hs hs_conj aSeq β₀ Nc r i (cF1.sub cP1).abs).add
    (continuous_const.mul (continuous_levelStep hs hs_conj aSeq β₀ Nc r i cP1.abs))

/-- **(1) `continuous_mixingWeight`.** The weight of a level `i ≤ r` is continuous. -/
theorem continuous_mixingWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (δ : ℕ → ℝ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (i : ℕ) (hi : i < r + 1) :
    Continuous (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V) := by
  have cup := continuous_mixingUpWeight hs hs_conj aSeq β₀ Nc r δ hF hPc i hi
  by_cases hir : i < r
  · have e : (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V) =
        fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V +
          mixingDownWeight s aSeq β₀ Nc r δ F P i V :=
      funext fun V ↦ by
        unfold mixingWeight
        rw [ite_eq_left hir]
    rw [e]
    exact cup.add (continuous_mixingDownWeight hs hs_conj aSeq β₀ Nc r δ hF hPc i hir)
  · have e : (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V) =
        fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V :=
      funext fun V ↦ by
        unfold mixingWeight
        rw [ite_eq_right hir, add_zero]
    rw [e]
    exact cup

/-! ## Section 2. The pairing -/

/-- The mean of the level `i` of the upper weight against the block of `|H|`. -/
private def mixingUpMean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) (i : ℕ) : ℝ :=
  levelMean s aSeq β₀ Nc r i (fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V *
    towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V)

/-- The mean of the level `i` of the lower weight against the block of `|H|`. -/
private def mixingDownMean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) (i : ℕ) : ℝ :=
  levelMean s aSeq β₀ Nc r i (fun V ↦ mixingDownWeight s aSeq β₀ Nc r δ F P i V *
    towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V)

/-- **(2) `ymExpect4D_mul_le_sum_mixingWeight`.** THE PAIRING FROM THE RELATIVE MIXING OF EVERY
    STEP: under the data of the ladder, for continuous `H`, `F` of the finest field with
    `|H| ≤ Hb` and `H` constant along the links of `T r`, Wilson's mean of `H F` is at most the
    sum over the levels of the mean of the level of its weight times the block of `|H|`, plus
    the exceptional total times `Hb`. -/
theorem ymExpect4D_mul_le_sum_mixingWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {T : (i : ℕ) → Link4D (scaleBox4D i Nc) → Prop} [∀ i, DecidablePred (T i)]
    {ΛF : (i : ℕ) → Finset (Site4D (scaleBox4D i Nc))}
    {E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {δ : ℕ → ℝ}
    (hT : ∀ i, i < r → ∀ ℓ : Link4D (scaleBox4D i Nc), T i ℓ →
      ℓ.1 ∈ ΛF i ∧ shiftSite4D ℓ.1 ℓ.2 ∈ ΛF i)
    (hδ : ∀ i, i < r → 0 ≤ δ i) (hE : ∀ i, i < r → MeasurableSet (E i))
    (hrel : ∀ i, i < r → ∀ V : Link4D (scaleBox4D i Nc) → G, V ∉ E i →
      RelativeW G (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) s
        (aSeq i) (towerLevelWeight G s aSeq β₀ Nc r (i + 1)) (ΛF i) (T (i + 1)) (δ i) V)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {CP : ℕ → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (hP0 : ∀ V, P 0 V = 0)
    (hPb : ∀ i, i < r → ∀ U, |P (i + 1) U| ≤ CP i)
    (hP_reads : ∀ i, i < r →
      ReadsTreeGaugeOn (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        (ΛF i) (P (i + 1)))
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {Hb : ℝ} (hHb : ∀ U, |H U| ≤ Hb)
    (hH_off : ∀ (U : Link4D (scaleBox4D r Nc) → G) (u : Subtype (T r) → G),
      H (patchLinks (T r) u U) = H U) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ H U * F U) ≤
      ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r i
          (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V *
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V) +
        mixingExceptTotal s aSeq β₀ Nc r δ CP E * Hb := by
  obtain ⟨U₀⟩ : Nonempty (Link4D (scaleBox4D r Nc) → G) := ⟨fun _ ↦ 1⟩
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hHb U₀)
  have cH : ∀ k, k ≤ r → Continuous (towerBlock s aSeq β₀ Nc r H k) := fun k hk ↦
    continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH k hk
  have cF : ∀ k, k ≤ r → Continuous (towerBlock s aSeq β₀ Nc r F k) := fun k hk ↦
    continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF k hk
  have ctH : ∀ k, k ≤ r →
      Continuous (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) k) := fun k hk ↦
    continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH.abs k hk
  have cUp : ∀ i, i < r + 1 →
      Continuous (fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V) := fun i hi ↦
    continuous_mixingUpWeight hs hs_conj aSeq β₀ Nc r δ hF hPc i hi
  have cDn : ∀ j, j < r →
      Continuous (fun V ↦ mixingDownWeight s aSeq β₀ Nc r δ F P j V) := fun j hj ↦
    continuous_mixingDownWeight hs hs_conj aSeq β₀ Nc r δ hF hPc j hj
  -- the covariance of each level
  have hlev : ∀ j, j < r →
      levelCov s aSeq β₀ Nc r H F j ≤
        mixingUpMean s aSeq β₀ Nc r δ F P H (j + 1) + mixingDownMean s aSeq β₀ Nc r δ F P H j +
          mixingExceptTerm s aSeq β₀ Nc r δ CP E j * Hb := by
    intro j hj
    obtain ⟨Up⟩ : Nonempty (Link4D (scaleBox4D (j + 1) Nc) → G) := ⟨fun _ ↦ 1⟩
    have hCP0 : 0 ≤ CP j := (abs_nonneg _).trans (hPb j hj Up)
    obtain ⟨Q, hQc, hQb, hQoff, η, hηm, hη0, ⟨Cη, hηb⟩, hηmean, hBQ⟩ :=
      exists_function_constant_along_the_hole hs hs_conj aSeq β₀ Nc r hT hδ hE hrel hH hHb
        hH_off (r - (j + 1)) (j + 1) (by omega)
    have hε0 : 0 ≤ mixingErr δ r (j + 1) := mixingErr_nonneg hδ (j + 1)
    have h := levelCov_le_of_relativeW_weighted hs hs_conj aSeq β₀ Nc hj (fun _ ↦ rfl) hH hF
      (hPc (j + 1) (Nat.succ_lt_succ hj)) hQc hηm hHb (hPb j hj) hQb hη0 hηb hε0 hBQ (ΛF j)
      (T (j + 1)) (hδ j hj) (hP_reads j hj) hQoff (hE j hj) (hrel j hj)
    rw [mixingErr_step δ hj] at h
    have hx : 2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
          levelMean s aSeq β₀ Nc r (j + 1) η ≤
        2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
          (Real.exp (2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l) *
            ∑ l ∈ Finset.Ico (j + 1) r,
              levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hηmean
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hHb0) hCP0)
          (add_nonneg zero_le_one (Real.exp_pos _).le))
    have hexc : 2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
            levelMean s aSeq β₀ Nc r (j + 1) η +
          2 * (CP j * Hb) * levelMean s aSeq β₀ Nc r j ((E j).indicator fun _ ↦ (1 : ℝ)) ≤
        mixingExceptTerm s aSeq β₀ Nc r δ CP E j * Hb := by
      have e1 : mixingExceptTerm s aSeq β₀ Nc r δ CP E j * Hb =
          2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
              (Real.exp (2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l) *
                ∑ l ∈ Finset.Ico (j + 1) r,
                  levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ))) +
            2 * (CP j * Hb) *
              levelMean s aSeq β₀ Nc r j ((E j).indicator fun _ ↦ (1 : ℝ)) := by
        unfold mixingExceptTerm
        ring
      rw [e1]
      linarith [hx]
    have h' : levelCov s aSeq β₀ Nc r H F j ≤
        mixingUpMean s aSeq β₀ Nc r δ F P H (j + 1) +
            mixingDownMean s aSeq β₀ Nc r δ F P H j +
          (2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
              levelMean s aSeq β₀ Nc r (j + 1) η +
            2 * (CP j * Hb) *
              levelMean s aSeq β₀ Nc r j ((E j).indicator fun _ ↦ (1 : ℝ))) := h
    linarith [h', hexc]
  -- the mean of the coarsest level
  have hbase : levelMean s aSeq β₀ Nc r 0
        (fun X ↦ towerBlock s aSeq β₀ Nc r H 0 X * (towerBlock s aSeq β₀ Nc r F 0 X - 0)) ≤
      mixingUpMean s aSeq β₀ Nc r δ F P H 0 := by
    have hpt0 : ∀ X : Link4D (scaleBox4D 0 Nc) → G,
        towerBlock s aSeq β₀ Nc r H 0 X * (towerBlock s aSeq β₀ Nc r F 0 X - 0) ≤
          mixingUpWeight s aSeq β₀ Nc r δ F P 0 X *
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) 0 X := fun X ↦ by
      have h1 : |towerBlock s aSeq β₀ Nc r H 0 X| ≤
          towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) 0 X :=
        abs_towerBlock_le_towerBlock_abs hs hs_conj aSeq β₀ Nc r hH r 0 (Nat.zero_add r) X
      have h2 : mixingUpWeight s aSeq β₀ Nc r δ F P 0 X =
          |towerBlock s aSeq β₀ Nc r F 0 X| := by
        unfold mixingUpWeight
        rw [hP0 X, sub_zero, abs_zero, mul_zero, add_zero]
      rw [h2, sub_zero]
      calc towerBlock s aSeq β₀ Nc r H 0 X * towerBlock s aSeq β₀ Nc r F 0 X
          ≤ |towerBlock s aSeq β₀ Nc r H 0 X * towerBlock s aSeq β₀ Nc r F 0 X| :=
            le_abs_self _
        _ = |towerBlock s aSeq β₀ Nc r H 0 X| * |towerBlock s aSeq β₀ Nc r F 0 X| :=
            abs_mul _ _
        _ ≤ towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) 0 X *
              |towerBlock s aSeq β₀ Nc r F 0 X| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |towerBlock s aSeq β₀ Nc r F 0 X| *
              towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) 0 X := mul_comm _ _
    exact levelMean_mono hs hs_conj aSeq β₀ Nc r 0
      (f := fun X ↦ towerBlock s aSeq β₀ Nc r H 0 X * (towerBlock s aSeq β₀ Nc r F 0 X - 0))
      (g := fun X ↦ mixingUpWeight s aSeq β₀ Nc r δ F P 0 X *
        towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) 0 X)
      ((cH 0 (Nat.zero_le r)).mul ((cF 0 (Nat.zero_le r)).sub continuous_const))
      ((cUp 0 (Nat.succ_pos r)).mul (ctH 0 (Nat.zero_le r))) hpt0
  -- the weight of a level against the block of `|H|`
  have hw : ∀ i, i < r + 1 →
      levelMean s aSeq β₀ Nc r i (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V *
          towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V) =
        mixingUpMean s aSeq β₀ Nc r δ F P H i +
          if i < r then mixingDownMean s aSeq β₀ Nc r δ F P H i else 0 := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.mp hi
    have hup : levelMean s aSeq β₀ Nc r i (fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V *
          towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V) =
        mixingUpMean s aSeq β₀ Nc r δ F P H i := rfl
    by_cases hir : i < r
    · have e : (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V *
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V) =
          fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V *
              towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V +
            mixingDownWeight s aSeq β₀ Nc r δ F P i V *
              towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V :=
        funext fun V ↦ by
          unfold mixingWeight
          rw [ite_eq_left hir, add_mul]
      rw [e, ite_eq_left hir]
      exact levelMean_add hs hs_conj aSeq β₀ Nc r i ((cUp i hi).mul (ctH i hi'))
        ((cDn i hir).mul (ctH i hi'))
    · have e : (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V *
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V) =
          fun V ↦ mixingUpWeight s aSeq β₀ Nc r δ F P i V *
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V :=
        funext fun V ↦ by
          unfold mixingWeight
          rw [ite_eq_right hir, add_zero]
      rw [e, ite_eq_right hir, add_zero, hup]
  -- the sums over the levels
  have hsplit := ymExpect4D_mul_sub_eq_sum_levelCov hs hs_conj aSeq β₀ Nc r hH hF 0
  have e0 : (fun U ↦ H U * F U) = fun U ↦ H U * (F U - 0) :=
    funext fun U ↦ by rw [sub_zero]
  have h5 : ∑ j ∈ Finset.range r, levelCov s aSeq β₀ Nc r H F j ≤
      ∑ j ∈ Finset.range r, (mixingUpMean s aSeq β₀ Nc r δ F P H (j + 1) +
        mixingDownMean s aSeq β₀ Nc r δ F P H j +
          mixingExceptTerm s aSeq β₀ Nc r δ CP E j * Hb) :=
    Finset.sum_le_sum fun j hj ↦ hlev j (Finset.mem_range.mp hj)
  have hexcT : mixingExceptTotal s aSeq β₀ Nc r δ CP E =
      ∑ j ∈ Finset.range r, mixingExceptTerm s aSeq β₀ Nc r δ CP E j := rfl
  have h6 : ∑ j ∈ Finset.range r, (mixingUpMean s aSeq β₀ Nc r δ F P H (j + 1) +
        mixingDownMean s aSeq β₀ Nc r δ F P H j +
          mixingExceptTerm s aSeq β₀ Nc r δ CP E j * Hb) =
      ∑ j ∈ Finset.range r, mixingUpMean s aSeq β₀ Nc r δ F P H (j + 1) +
          ∑ j ∈ Finset.range r, mixingDownMean s aSeq β₀ Nc r δ F P H j +
        mixingExceptTotal s aSeq β₀ Nc r δ CP E * Hb := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hexcT]
  have h1 : ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r i
        (fun V ↦ mixingWeight s aSeq β₀ Nc r δ F P i V *
          towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V) =
      ∑ i ∈ Finset.range (r + 1), (mixingUpMean s aSeq β₀ Nc r δ F P H i +
        if i < r then mixingDownMean s aSeq β₀ Nc r δ F P H i else 0) :=
    Finset.sum_congr rfl fun i hi ↦ hw i (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.range (r + 1), (mixingUpMean s aSeq β₀ Nc r δ F P H i +
        if i < r then mixingDownMean s aSeq β₀ Nc r δ F P H i else 0) =
      ∑ i ∈ Finset.range (r + 1), mixingUpMean s aSeq β₀ Nc r δ F P H i +
        ∑ i ∈ Finset.range (r + 1),
          (if i < r then mixingDownMean s aSeq β₀ Nc r δ F P H i else 0) :=
    Finset.sum_add_distrib
  have h3 : ∑ i ∈ Finset.range (r + 1), mixingUpMean s aSeq β₀ Nc r δ F P H i =
      ∑ j ∈ Finset.range r, mixingUpMean s aSeq β₀ Nc r δ F P H (j + 1) +
        mixingUpMean s aSeq β₀ Nc r δ F P H 0 :=
    Finset.sum_range_succ' (fun i ↦ mixingUpMean s aSeq β₀ Nc r δ F P H i) r
  have h4 : ∑ i ∈ Finset.range (r + 1),
        (if i < r then mixingDownMean s aSeq β₀ Nc r δ F P H i else 0) =
      ∑ j ∈ Finset.range r, mixingDownMean s aSeq β₀ Nc r δ F P H j := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl r), add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  rw [e0, hsplit, h1, h2, h3, h4]
  linarith [hbase, h5, h6]

/-! ## Section 3. The moments of the annulus mean -/

/-- **(3) `ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing`.** THE MOMENTS OF THE
    ANNULUS MEAN FROM THE RELATIVE MIXING OF EVERY STEP OF A LADDER: on a cube that is the
    finest box of the ladder, under the data of the ladder with every link of `T r` in the ball
    of the radius `R` about `z`, with `F` the cell field at `z` less its mean, `θ i > 0` with
    the sum one and `S` a bound of the centred conditional mean: Wilson's mean of the
    `(n + 2)`-th power of the centred annulus mean is at most
    `Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ levelMean i (mixingWeight i ^ (n + 2)) +
      (n + 2) mixingExceptTotal S ^ (n + 1)`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r M' R : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    {T : (i : ℕ) → Link4D (scaleBox4D i Nc) → Prop} [∀ i, DecidablePred (T i)]
    {ΛF : (i : ℕ) → Finset (Site4D (scaleBox4D i Nc))}
    {E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {δ : ℕ → ℝ}
    (hT : ∀ i, i < r → ∀ ℓ : Link4D (scaleBox4D i Nc), T i ℓ →
      ℓ.1 ∈ ΛF i ∧ shiftSite4D ℓ.1 ℓ.2 ∈ ΛF i)
    (hδ : ∀ i, i < r → 0 ≤ δ i) (hE : ∀ i, i < r → MeasurableSet (E i))
    (hrel : ∀ i, i < r → ∀ V : Link4D (scaleBox4D i Nc) → G, V ∉ E i →
      RelativeW G (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) s
        (aSeq i) (towerLevelWeight G s aSeq β₀ Nc r (i + 1)) (ΛF i) (T (i + 1)) (δ i) V)
    (hTball : ∀ e : Link4D (scaleBox4D r Nc), T r e → ballLinkPred M' R z (castLink h e))
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {CP : ℕ → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (hP0 : ∀ V, P 0 V = 0)
    (hPb : ∀ i, i < r → ∀ U, |P (i + 1) U| ≤ CP i)
    (hP_reads : ∀ i, i < r →
      ReadsTreeGaugeOn (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        (ΛF i) (P (i + 1)))
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β₀ M' R z (ψ z) U - fieldMean s β₀ (cube4 M') ψ| ≤ S)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          levelMean s aSeq β₀ Nc r i
            (fun V ↦ mixingWeight s aSeq β₀ Nc r δ
              (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P i V ^ (n + 2)) +
        ((n : ℝ) + 2) * (mixingExceptTotal s aSeq β₀ Nc r δ CP E * S ^ (n + 1)) := by
  have hF : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦
      ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) :=
    (hψ.comp (continuous_castCfg h)).sub continuous_const
  refine ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights hs hs_conj aSeq β₀ h hR z hψ
    (g := fun i V ↦ mixingWeight s aSeq β₀ Nc r δ
      (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P i V)
    (fun i hi ↦ continuous_mixingWeight hs hs_conj aSeq β₀ Nc r δ hF hPc i hi)
    (fun i _ V ↦ mixingWeight_nonneg hs hs_conj aSeq β₀ Nc r hδ _ P i V) hθ hθ1 hS ?_ n
  intro H hHc hHag Hb hHb
  have hH' : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ H (castCfg h U)) :=
    hHc.comp (continuous_castCfg h)
  have hoff : ∀ (U : Link4D (scaleBox4D r Nc) → G) (u : Subtype (T r) → G),
      H (castCfg h (patchLinks (T r) u U)) = H (castCfg h U) := fun U u ↦
    hHag _ _ (castCfg_agree_of_agree h (P := ballLinkPred M' R z) fun e he ↦
      patchLinks_of_neg (T r) u U fun hTe ↦ he (hTball e hTe))
  have hW1 := ymExpect4D_mul_le_sum_mixingWeight hs hs_conj aSeq β₀ Nc r hT hδ hE hrel hPc
    hP0 hPb hP_reads hH' hF (fun U ↦ hHb (castCfg h U)) hoff
  exact (ymExpect4D_castCfg G s β₀ h
    (fun U' ↦ H U' * (ψ z U' - fieldMean s β₀ (cube4 M') ψ))).symm.le.trans hW1

end

end Aperanton.MomentsOfTheAnnulusMeanFromTheRelativeMixingOfEveryStepOfALadder4D
