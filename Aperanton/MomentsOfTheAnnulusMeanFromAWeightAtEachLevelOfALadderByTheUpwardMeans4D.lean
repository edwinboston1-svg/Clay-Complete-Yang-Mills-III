/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D
import Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
import Aperanton.SourceThroughTwoWilsonBlocks4D

/-!
# The moments of the annulus mean from a weight at each level of a ladder, by the upward means

Namespace `Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D`.

## What it proves

`levelMean`, `levelStep`, `towerBlock` are the letters of root 2589: the mean of a level of a
ladder of `r` block steps, the mean of one block step at the weight of the level above, the
blocks of a function of the finest field.

1. THE UPWARD MEAN OF ONE BLOCK STEP. `levelBack s aSeq Nc j g U`: the mean of a function `g`
   of the field of the level `j` under the law of the stapled kernel at a field `U` of the
   level `j + 1`. `continuous_levelBack`, `levelBack_nonneg`; `levelBack_pow_succ_le` (JENSEN):
   for `g ≥ 0`, `(levelBack g U) ^ (p + 1) ≤ levelBack (g ^ (p + 1)) U`.
2. THE TRANSPOSITION. `levelMean_mul_levelStep_eq_levelBack`: for `j < r` and continuous `g`
   of the field of the level `j`, `P` of the field of the level `j + 1`:
   `levelMean j (g · levelStep j P) = levelMean (j + 1) (levelBack j g · P)`.
   `levelMean_levelBack_eq`: `levelMean (j + 1) (levelBack j g) = levelMean j g`.
3. A WEIGHT OF A LEVEL CARRIED TO THE FINEST FIELD. `exists_weight_on_the_finest_field`: for a
   continuous `g ≥ 0` of the field of a level `j ≤ r` there is a continuous `Gf ≥ 0` of the
   finest field with: for every continuous `F` of the finest field
   `levelMean j (g · towerBlock F j) = levelMean r (Gf · F)`, and for every `p`
   `levelMean r (Gf ^ (p + 1)) ≤ levelMean j (g ^ (p + 1))`.
4. THE MOMENTS FROM A WEIGHT AT EACH LEVEL.
   `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights`: let `g i ≥ 0` be continuous of
   the field of the level `i`, `i ≤ r`, and `θ i > 0` with `Σ_i θ i = 1`. If for every
   continuous `H` of the links outside a ball, bounded by `Hb`,
   `E [H (Φ - c)] ≤ Σ_i levelMean i (g i · towerBlock |H| i) + δ Hb`,
   then with `Y` the conditional mean of `Φ` given the links outside the ball, less `c`, and
   `|Y| ≤ S`:
   `E |Y| ^ (n + 2) ≤ Σ_i (θ i ^ (n + 1))⁻¹ levelMean i (g i ^ (n + 2)) + (n + 2) δ S ^ (n + 1)`.
   `ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights`: the same bound of the mean of
   `|annulusCondCentred R ψ z| ^ (n + 2)`, the left side of the moment clause.
5. RULES. `pow_succ_tangent_le` (`x ^ (p + 1) + (p + 1) x ^ p (y - x) ≤ y ^ (p + 1)` for
   `x, y ≥ 0`); `sum_pow_succ_le_sum_weight` (`(Σ_i a i) ^ (m + 1) ≤ Σ_i (θ i ^ m)⁻¹ a i ^ (m + 1)`
   for `a i ≥ 0`, `θ i > 0`, `Σ_i θ i = 1`); `levelMean_sum_range` (the mean of a level of a
   finite sum of continuous functions is the sum of the means).

## From which hypotheses

Statements 1 to 3 and 5: a continuous class function `s`, continuity and the signs stated.
Statement 4: the weighted bound of the pairing with every function of the outside; `g i`,
`θ i`, `δ`, `S` are free.

## The row in the library

Root 2511 gives the moments from a pairing weighted by ONE function of the finest field. Root
2587 takes a weight on the tower point of the ladder's pairs for each level and ends with the
ladder's mean of the power of their sum. Roots 2589, 2612, 2629, 2638, 2649 hold the pairing as
covariances of the levels in the letters `levelMean`, `levelStep`, `towerBlock`. This module
joins the two: a weight that is a function of the field of ONE level, against the block of
`|H|` at that level, is carried to the finest field by the upward means of the steps above it,
and its moments do not grow on the way. `transpose_step` (root 1589) transposes the stapled
kernel under the Haar integral; `integrate_step` (root 1690) is the same for SU(2). The tangent
of a power stands as a private lemma of root 647, where it gives Jensen for the conditional
mean over a ball; it is stated here as a theorem and gives Jensen for the upward mean.
Searched on 2026-12-25 with `hand_20261210b/tools/allsearch/sg.mjs` by the
conclusion: no statement of a Lean file equates a mean `levelMean` of a product with a one-step
mean to a mean one level up, and none equates `iterTowerExpect4D` with `levelMean`.

## The constants at the values the hypotheses force

With numbers `N i > 0`, `levelMean i (g i ^ (n + 2)) ≤ N i ^ (n + 2)` and
`θ i = N i / Σ_k N k`, the first term of statement 4 is at most `(Σ_i N i) ^ (n + 2)`: the
weights of the levels add before the power is taken, each in the norm of its own level.

## The controls

At `r = 0` the sum has the one term `i = 0` with `θ 0 = 1`, the blocks are the functions
(`towerBlock_top`), and statement 4 is the statement of root 2511 with the weight `g 0`. With
`g i = 0` for every `i` statement 4 reads `E |Y| ^ (n + 2) ≤ (n + 2) δ S ^ (n + 1)`. In
statement 2 with `g = 1` the upward mean is `1` and the statement is `levelMean_succ` of root
2589. In `sum_pow_succ_le_sum_weight` with one term and `θ = 1` both sides are `a ^ (m + 1)`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374): its left side is the left side of
the last statement at the cell field. By root 2589 the pairing of the cell field with a
function of the outside is the sum over the levels of the covariances `levelCov`; a bound of
the covariance of a level by the mean, at a level, of a weight times the block of `|H|` enters
statement 4 with the moment of that weight in the norm of its own level.

## The names it supplies

`pow_succ_tangent_le`; `sum_pow_succ_le_sum_weight`; `levelBack`; `continuous_levelBack`;
`levelBack_nonneg`; `levelBack_pow_succ_le`; `levelMean_mul_levelStep_eq_levelBack`;
`levelMean_levelBack_eq`; `exists_weight_on_the_finest_field`; `levelMean_sum_range`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights`.

## Domain of the theorems

Every compact second countable Hausdorff group with a continuous class function, every
sharpness sequence and coupling, every ladder of block steps and every level.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D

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
  (levelMean_add levelMean_const_mul levelMean_nonneg)
open Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
  (levelMean_mono)
open Aperanton.SourceThroughTwoWilsonBlocks4D (transpose_step)

/-! ## Section 1. Rules of numbers -/

/-- `a (g (b / a)) = b g` for `a ≠ 0`. -/
private lemma mul_mul_div_cancel_aux {a b g : ℝ} (ha : a ≠ 0) : a * (g * (b / a)) = b * g := by
  have h : a * (b / a) = b := mul_div_cancel₀ b ha
  calc a * (g * (b / a)) = g * (a * (b / a)) := by ring
    _ = b * g := by rw [h, mul_comm]

/-- **(5) `pow_succ_tangent_le`.** THE TANGENT OF A POWER LIES BELOW IT: for `x, y ≥ 0`,
    `x ^ (p + 1) + (p + 1) x ^ p (y - x) ≤ y ^ (p + 1)`. -/
theorem pow_succ_tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    x ^ (p + 1) + ((p : ℝ) + 1) * x ^ p * (y - x) ≤ y ^ (p + 1) := by
  induction p with
  | zero =>
    have e : x ^ (0 + 1) + (((0 : ℕ) : ℝ) + 1) * x ^ 0 * (y - x) = y ^ (0 + 1) := by
      push_cast
      ring
    exact e.le
  | succ p ih =>
    have key : y ^ (p + 1 + 1) -
          (x ^ (p + 1 + 1) + (((p + 1 : ℕ) : ℝ) + 1) * x ^ (p + 1) * (y - x)) =
        y * (y ^ (p + 1) - (x ^ (p + 1) + ((p : ℝ) + 1) * x ^ p * (y - x))) +
          ((p : ℝ) + 1) * x ^ p * (y - x) ^ 2 := by
      push_cast
      ring
    have h1 : 0 ≤ y * (y ^ (p + 1) - (x ^ (p + 1) + ((p : ℝ) + 1) * x ^ p * (y - x))) :=
      mul_nonneg hy (sub_nonneg.mpr ih)
    have h2 : 0 ≤ ((p : ℝ) + 1) * x ^ p * (y - x) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx p)) (sq_nonneg _)
    linarith

/-- **(5) `sum_pow_succ_le_sum_weight`.** THE POWER OF A SUM AGAINST WEIGHTS: for `a i ≥ 0`
    and weights `θ i > 0` with `Σ_i θ i = 1`,
    `(Σ_i a i) ^ (m + 1) ≤ Σ_i (θ i ^ m)⁻¹ a i ^ (m + 1)`. -/
theorem sum_pow_succ_le_sum_weight (t : Finset ℕ) {θ a : ℕ → ℝ} (hθ : ∀ i ∈ t, 0 < θ i)
    (hθ1 : ∑ i ∈ t, θ i = 1) (ha : ∀ i ∈ t, 0 ≤ a i) (m : ℕ) :
    (∑ i ∈ t, a i) ^ (m + 1) ≤ ∑ i ∈ t, (θ i ^ m)⁻¹ * a i ^ (m + 1) := by
  have hconv := (convexOn_pow (m + 1)).map_sum_le (t := t) (w := θ) (p := fun i ↦ a i / θ i)
    (fun i hi ↦ (hθ i hi).le) hθ1
    (fun i hi ↦ Set.mem_Ici.mpr (div_nonneg (ha i hi) (hθ i hi).le))
  simp only [smul_eq_mul] at hconv
  have e1 : ∑ i ∈ t, θ i * (a i / θ i) = ∑ i ∈ t, a i :=
    Finset.sum_congr rfl fun i hi ↦ mul_div_cancel₀ (a i) (hθ i hi).ne'
  have e2 : ∑ i ∈ t, θ i * (a i / θ i) ^ (m + 1) = ∑ i ∈ t, (θ i ^ m)⁻¹ * a i ^ (m + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hc : θ i * (θ i)⁻¹ = 1 := mul_inv_cancel₀ (hθ i hi).ne'
      linear_combination (a i ^ (m + 1) * (θ i)⁻¹ ^ m) * hc
  rw [e1, e2] at hconv
  exact hconv

/-! ## Section 2. The upward mean of one block step -/

/-- **(1) `levelBack`.** THE UPWARD MEAN OF ONE BLOCK STEP: the mean of a function `g` of the
    field of the level `j` under the law of the stapled kernel at a field `U` of the level
    `j + 1`. -/
def levelBack
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (j : ℕ)
    (g : (Link4D (scaleBox4D j Nc) → G) → ℝ) (U : Link4D (scaleBox4D (j + 1) Nc) → G) : ℝ :=
  ∫ V : Link4D (scaleBox4D j Nc) → G,
    stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j) U V * g V
    ∂(linkHaar4D G (scaleBox4D j Nc))

/-- **(1) `continuous_levelBack`.** The upward mean of a continuous function is continuous in
    the field of the upper level. -/
theorem continuous_levelBack
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (j : ℕ) {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g) :
    Continuous (fun U ↦ levelBack s aSeq Nc j g U) :=
  continuous_integral_compact (linkHaar4D G (scaleBox4D j Nc))
    (fun (U : Link4D (scaleBox4D (j + 1) Nc) → G) (V : Link4D (scaleBox4D j Nc) → G) ↦
      stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j) U V *
        g V)
    ((continuous_stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) hs
      (aSeq j)).mul (hg.comp continuous_snd))

/-- **(1) `levelBack_nonneg`.** The upward mean of a nonnegative function is nonnegative. -/
theorem levelBack_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (j : ℕ) {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg0 : ∀ V, 0 ≤ g V)
    (U : Link4D (scaleBox4D (j + 1) Nc) → G) : 0 ≤ levelBack s aSeq Nc j g U := by
  unfold levelBack
  exact integral_nonneg fun V ↦ mul_nonneg (stapledBlockKer_pos G hs (aSeq j) U V).le (hg0 V)

/-- **(1) `levelBack_pow_succ_le`.** JENSEN FOR THE UPWARD MEAN: for a continuous `g ≥ 0`,
    `(levelBack g U) ^ (p + 1) ≤ levelBack (g ^ (p + 1)) U`. -/
theorem levelBack_pow_succ_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (j : ℕ) {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    (hg0 : ∀ V, 0 ≤ g V) (p : ℕ) (U : Link4D (scaleBox4D (j + 1) Nc) → G) :
    levelBack s aSeq Nc j g U ^ (p + 1) ≤ levelBack s aSeq Nc j (fun V ↦ g V ^ (p + 1)) U := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = levelBack s aSeq Nc j g U := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact levelBack_nonneg hs aSeq Nc j hg0 U
  let K : (Link4D (scaleBox4D j Nc) → G) → ℝ := fun V ↦
    stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j) U V
  have hKc : Continuous K :=
    (continuous_stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) hs
      (aSeq j)).comp (continuous_const.prodMk continuous_id)
  have hK0 : ∀ V, 0 ≤ K V := fun V ↦ (stapledBlockKer_pos G hs (aSeq j) U V).le
  have hK1 : ∫ V, K V ∂(linkHaar4D G (scaleBox4D j Nc)) = 1 :=
    integral_stapledBlockKer G hs (aSeq j) U
  have hKg : ∫ V, K V * g V ∂(linkHaar4D G (scaleBox4D j Nc)) = x := hx.symm
  have hi1 : Integrable (fun V ↦ x ^ (p + 1) * K V) (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hKc)
  have hi2 : Integrable (fun V ↦ ((p : ℝ) + 1) * x ^ p * (K V * g V))
      (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hKc.mul hg))
  have hi3 : Integrable (fun V ↦ ((p : ℝ) + 1) * x ^ p * x * K V)
      (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hKc)
  have hi12 : Integrable (fun V ↦ x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V))
      (linkHaar4D G (scaleBox4D j Nc)) := hi1.add hi2
  have hiL : Integrable
      (fun V ↦ x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
        ((p : ℝ) + 1) * x ^ p * x * K V) (linkHaar4D G (scaleBox4D j Nc)) := hi12.sub hi3
  have hi4 : Integrable (fun V ↦ K V * g V ^ (p + 1)) (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (hKc.mul (hg.pow (p + 1)))
  have hpt : ∀ V, x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
      ((p : ℝ) + 1) * x ^ p * x * K V ≤ K V * g V ^ (p + 1) := by
    intro V
    have ht := pow_succ_tangent_le hx0 (hg0 V) p
    calc x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
          ((p : ℝ) + 1) * x ^ p * x * K V
        = K V * (x ^ (p + 1) + ((p : ℝ) + 1) * x ^ p * (g V - x)) := by ring
      _ ≤ K V * g V ^ (p + 1) := mul_le_mul_of_nonneg_left ht (hK0 V)
  have I1 : ∫ V, x ^ (p + 1) * K V ∂(linkHaar4D G (scaleBox4D j Nc)) = x ^ (p + 1) := by
    rw [integral_const_mul, hK1, mul_one]
  have I2 : ∫ V, ((p : ℝ) + 1) * x ^ p * (K V * g V) ∂(linkHaar4D G (scaleBox4D j Nc)) =
      ((p : ℝ) + 1) * x ^ p * x := by
    rw [integral_const_mul, hKg]
  have I3 : ∫ V, ((p : ℝ) + 1) * x ^ p * x * K V ∂(linkHaar4D G (scaleBox4D j Nc)) =
      ((p : ℝ) + 1) * x ^ p * x := by
    rw [integral_const_mul, hK1, mul_one]
  have hL : ∫ V, (x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
      ((p : ℝ) + 1) * x ^ p * x * K V) ∂(linkHaar4D G (scaleBox4D j Nc)) = x ^ (p + 1) := by
    rw [integral_sub hi12 hi3, integral_add hi1 hi2, I1, I2, I3]
    ring
  have hm := integral_mono hiL hi4 hpt
  rw [hL] at hm
  rw [← hx]
  exact hm

/-! ## Section 3. The transposition of a function of the lower level across one step -/

/-- **(2) `levelMean_mul_levelStep_eq_levelBack`.** THE TRANSPOSITION: for `j < r`, a
    continuous `g` of the field of the level `j` and a continuous `P` of the field of the level
    `j + 1`, the mean at the level `j` of `g` times the one-step mean of `P` is the mean at the
    level `j + 1` of the upward mean of `g` times `P`. -/
theorem levelMean_mul_levelStep_eq_levelBack
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) :
    levelMean s aSeq β₀ Nc r j (fun V ↦ g V * levelStep s aSeq β₀ Nc r j P V) =
      levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ levelBack s aSeq Nc j g U * P U) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hstep := towerLevelWeight_step G s aSeq β₀ Nc hj
  have hWP : Continuous (fun U : Link4D (scaleBox4D (j + 1) Nc) → G ↦
      towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * P U) := hW1c.mul hP
  have hden : (∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    rw [hstep]
    exact (integral_stepStapledWeight G hs (aSeq j) hW1c).symm
  have hpt : ∀ X : Link4D (scaleBox4D j Nc) → G,
      towerLevelWeight G s aSeq β₀ Nc r j X * (g X * levelStep s aSeq β₀ Nc r j P X) =
        stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
          (aSeq j) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * P U) X * g X := by
    intro X
    have hpos := stepStapledWeight_pos G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos X
    have hWk : towerLevelWeight G s aSeq β₀ Nc r j X =
        stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
          (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X := by
      rw [hstep]
    have hLS : levelStep s aSeq β₀ Nc r j P X =
        stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
            (aSeq j) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * P U) X /
          stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
            (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X := rfl
    rw [hLS, hWk]
    exact mul_mul_div_cancel_aux hpos.ne'
  have hnum : (∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X * (g X * levelStep s aSeq β₀ Nc r j P X)
        ∂(linkHaar4D G (scaleBox4D j Nc))) =
      ∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * (levelBack s aSeq Nc j g U * P U)
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc)) := by
    calc (∫ X : Link4D (scaleBox4D j Nc) → G,
          towerLevelWeight G s aSeq β₀ Nc r j X * (g X * levelStep s aSeq β₀ Nc r j P X)
          ∂(linkHaar4D G (scaleBox4D j Nc)))
        = ∫ X : Link4D (scaleBox4D j Nc) → G,
            stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
              (aSeq j) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * P U) X * g X
            ∂(linkHaar4D G (scaleBox4D j Nc)) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
            (towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * P U) *
              (∫ V : Link4D (scaleBox4D j Nc) → G,
                stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
                  (aSeq j) U V * g V ∂(linkHaar4D G (scaleBox4D j Nc)))
            ∂(linkHaar4D G (scaleBox4D (j + 1) Nc)) :=
          transpose_step hs (aSeq j) hWP hg
      _ = ∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
            towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * (levelBack s aSeq Nc j g U * P U)
            ∂(linkHaar4D G (scaleBox4D (j + 1) Nc)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
            change (towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * P U) *
                levelBack s aSeq Nc j g U =
              towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * (levelBack s aSeq Nc j g U * P U)
            ring)
  exact congrArg₂ (fun a b : ℝ ↦ a / b) hnum hden.symm

/-- **(2) `levelMean_levelBack_eq`.** For `j < r` the mean at the level `j + 1` of the upward
    mean of a continuous `g` is the mean at the level `j` of `g`. -/
theorem levelMean_levelBack_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g) :
    levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ levelBack s aSeq Nc j g U) =
      levelMean s aSeq β₀ Nc r j g := by
  obtain ⟨hW1c, _, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hstep := towerLevelWeight_step G s aSeq β₀ Nc hj
  have hden : (∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    rw [hstep]
    exact (integral_stepStapledWeight G hs (aSeq j) hW1c).symm
  have hnum : (∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X * g X ∂(linkHaar4D G (scaleBox4D j Nc))) =
      ∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * levelBack s aSeq Nc j g U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc)) := by
    rw [hstep]
    exact transpose_step hs (aSeq j) hW1c hg
  exact congrArg₂ (fun a b : ℝ ↦ a / b) hnum.symm hden

/-! ## Section 4. A weight of a level carried to the finest field -/

/-- **(3) `exists_weight_on_the_finest_field`.** A WEIGHT OF A LEVEL CARRIED TO THE FINEST
    FIELD: for a continuous `g ≥ 0` of the field of a level `j` with `j + d = r` there is a
    continuous `Gf ≥ 0` of the finest field with: the mean at the level `j` of `g` times the
    block of any continuous `F` is the mean at the level `r` of `Gf F`, and the mean of
    `Gf ^ (p + 1)` is at most the mean at the level `j` of `g ^ (p + 1)`. -/
theorem exists_weight_on_the_finest_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    ∀ (d j : ℕ), j + d = r → ∀ {g : (Link4D (scaleBox4D j Nc) → G) → ℝ}, Continuous g →
      (∀ V, 0 ≤ g V) →
      ∃ Gf : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous Gf ∧ (∀ U, 0 ≤ Gf U) ∧
        (∀ F : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous F →
          levelMean s aSeq β₀ Nc r j (fun V ↦ g V * towerBlock s aSeq β₀ Nc r F j V) =
            levelMean s aSeq β₀ Nc r r (fun U ↦ Gf U * F U)) ∧
        (∀ p : ℕ, levelMean s aSeq β₀ Nc r r (fun U ↦ Gf U ^ (p + 1)) ≤
          levelMean s aSeq β₀ Nc r j (fun V ↦ g V ^ (p + 1))) := by
  intro d
  induction d with
  | zero =>
    intro j hjr g hg hg0
    obtain rfl : j = r := by omega
    refine ⟨g, hg, hg0, fun F _ ↦ ?_, fun p ↦ le_rfl⟩
    rw [towerBlock_top]
  | succ d ih =>
    intro j hjr g hg hg0
    have hj : j < r := by omega
    have hjr' : j + 1 + d = r := by omega
    have hbc : Continuous (fun U ↦ levelBack s aSeq Nc j g U) :=
      continuous_levelBack hs aSeq Nc j hg
    have hb0 : ∀ U, 0 ≤ levelBack s aSeq Nc j g U := fun U ↦
      levelBack_nonneg hs aSeq Nc j hg0 U
    obtain ⟨Gf, hGc, hG0, hGpair, hGmom⟩ := ih (j + 1) hjr' hbc hb0
    refine ⟨Gf, hGc, hG0, fun F hF ↦ ?_, fun p ↦ ?_⟩
    · have hBc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (j + 1) hj
      have e : (fun V ↦ g V * towerBlock s aSeq β₀ Nc r F j V) =
          fun V ↦ g V * levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r F (j + 1)) V := by
        rw [towerBlock_step s aSeq β₀ Nc hj F]
      rw [e]
      exact (levelMean_mul_levelStep_eq_levelBack hs hs_conj aSeq β₀ Nc hj hg hBc).trans
        (hGpair F hF)
    · have hJ : ∀ U, levelBack s aSeq Nc j g U ^ (p + 1) ≤
          levelBack s aSeq Nc j (fun V ↦ g V ^ (p + 1)) U := fun U ↦
        levelBack_pow_succ_le hs aSeq Nc j hg hg0 p U
      have hmono : levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ levelBack s aSeq Nc j g U ^ (p + 1)) ≤
          levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ levelBack s aSeq Nc j (fun V ↦ g V ^ (p + 1)) U) :=
        levelMean_mono hs hs_conj aSeq β₀ Nc r (j + 1) (hbc.pow (p + 1))
          (continuous_levelBack hs aSeq Nc j (hg.pow (p + 1))) hJ
      exact (hGmom p).trans (hmono.trans
        (levelMean_levelBack_eq hs hs_conj aSeq β₀ Nc hj (hg.pow (p + 1))).le)

/-! ## Section 5. The mean of a level of a finite sum -/

/-- **(5) `levelMean_sum_range`.** The mean of a level of a finite sum of continuous functions
    is the sum of the means. -/
theorem levelMean_sum_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k m : ℕ) {f : ℕ → (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : ∀ i < m, Continuous (f i)) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ ∑ i ∈ Finset.range m, f i X) =
      ∑ i ∈ Finset.range m, levelMean s aSeq β₀ Nc r k (f i) := by
  induction m with
  | zero =>
    have h0 := levelMean_const_mul s aSeq β₀ Nc r k 0 (fun _ ↦ (0 : ℝ))
    simp only [zero_mul] at h0
    simpa only [Finset.range_zero, Finset.sum_empty] using h0
  | succ m ih =>
    have hc : Continuous (fun X : Link4D (scaleBox4D k Nc) → G ↦
        ∑ i ∈ Finset.range m, f i X) :=
      continuous_finsetSum _ fun i hi ↦ hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have e : (fun X : Link4D (scaleBox4D k Nc) → G ↦ ∑ i ∈ Finset.range (m + 1), f i X) =
        fun X ↦ (∑ i ∈ Finset.range m, f i X) + f m X := by
      funext X
      exact Finset.sum_range_succ (fun i ↦ f i X) m
    calc levelMean s aSeq β₀ Nc r k (fun X ↦ ∑ i ∈ Finset.range (m + 1), f i X)
        = levelMean s aSeq β₀ Nc r k (fun X ↦ (∑ i ∈ Finset.range m, f i X) + f m X) := by
          rw [e]
      _ = levelMean s aSeq β₀ Nc r k (fun X ↦ ∑ i ∈ Finset.range m, f i X) +
            levelMean s aSeq β₀ Nc r k (f m) :=
          levelMean_add hs hs_conj aSeq β₀ Nc r k hc (hf m (Nat.lt_succ_self m))
      _ = ∑ i ∈ Finset.range m, levelMean s aSeq β₀ Nc r k (f i) +
            levelMean s aSeq β₀ Nc r k (f m) := by
          rw [ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)]
      _ = ∑ i ∈ Finset.range (m + 1), levelMean s aSeq β₀ Nc r k (f i) :=
          (Finset.sum_range_succ (fun i ↦ levelMean s aSeq β₀ Nc r k (f i)) m).symm

/-! ## Section 6. The moments from a weight at each level -/

/-- **(4) `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights`.** THE MOMENTS OF THE
    CONDITIONAL MEAN FROM A WEIGHT AT EACH LEVEL. Let `g i ≥ 0` be continuous of the field of
    the level `i` for `i ≤ r`, and `θ i > 0` with `Σ_i θ i = 1`. If the pairing of `Φ - c` with
    every continuous `H` of the links outside the ball is at most the sum over the levels of
    the mean at the level `i` of `g i` times the block of `|H|`, plus `δ` times a bound of
    `|H|`, then Wilson's mean of `|Y| ^ (n + 2)` is at most
    `Σ_i (θ i ^ (n + 1))⁻¹ levelMean i (g i ^ (n + 2)) + (n + 2) δ S ^ (n + 1)`, `S` a bound of
    `|Y|`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r M' ρ : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (z : Site4D (cube4 M'))
    {Φ : (Link4D (cube4 M') → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {g : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hgc : ∀ i < r + 1, Continuous (g i)) (hg0 : ∀ i < r + 1, ∀ V, 0 ≤ g i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {δ S : ℝ} (hS : ∀ U, |ballCondExpect G s β₀ M' ρ z Φ U - c| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c)) ≤
          ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r i
            (fun V ↦ g i V *
              towerBlock s aSeq β₀ Nc r (fun U ↦ |H (castCfg h U)|) i V) + δ * Hb)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          levelMean s aSeq β₀ Nc r i (fun V ↦ g i V ^ (n + 2)) +
        ((n : ℝ) + 2) * (δ * S ^ (n + 1)) := by
  have hex : ∀ i, i < r + 1 → ∃ Gf : (Link4D (scaleBox4D r Nc) → G) → ℝ,
      Continuous Gf ∧ (∀ U, 0 ≤ Gf U) ∧
      (∀ F : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous F →
        levelMean s aSeq β₀ Nc r i (fun V ↦ g i V * towerBlock s aSeq β₀ Nc r F i V) =
          levelMean s aSeq β₀ Nc r r (fun U ↦ Gf U * F U)) ∧
      (∀ p : ℕ, levelMean s aSeq β₀ Nc r r (fun U ↦ Gf U ^ (p + 1)) ≤
        levelMean s aSeq β₀ Nc r i (fun V ↦ g i V ^ (p + 1))) :=
    fun i hi ↦ exists_weight_on_the_finest_field hs hs_conj aSeq β₀ Nc r (r - i) i (by omega)
      (hgc i hi) (hg0 i hi)
  choose! Gf hGc hG0 hGpair hGmom using hex
  have hGtc : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦
      ∑ i ∈ Finset.range (r + 1), Gf i U) :=
    continuous_finsetSum _ fun i hi ↦ hGc i (Finset.mem_range.mp hi)
  have hGt0 : ∀ U : Link4D (scaleBox4D r Nc) → G, 0 ≤ ∑ i ∈ Finset.range (r + 1), Gf i U :=
    fun U ↦ Finset.sum_nonneg fun i hi ↦ hG0 i (Finset.mem_range.mp hi) U
  have hGfc : Continuous (fun U' : Link4D (cube4 M') → G ↦
      ∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U')) :=
    hGtc.comp (continuous_castCfg (G := G) h.symm)
  have hGf0 : ∀ U' : Link4D (cube4 M') → G,
      0 ≤ ∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U') := fun U' ↦ hGt0 _
  -- the weighted pairing with the one weight on the finest field
  have hpair' : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c)) ≤
          ymExpect4D G s β₀ (cube4 M')
            (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) * |H U|) +
          δ * Hb := by
    intro H hH hHext Hb hHb
    have hAc : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ |H (castCfg h U)|) :=
      (hH.comp (continuous_castCfg (G := G) h)).abs
    have h2 : levelMean s aSeq β₀ Nc r r
          (fun U ↦ ∑ i ∈ Finset.range (r + 1), Gf i U * |H (castCfg h U)|) =
        ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r r
          (fun U ↦ Gf i U * |H (castCfg h U)|) :=
      levelMean_sum_range hs hs_conj aSeq β₀ Nc r r (r + 1)
        (f := fun i U ↦ Gf i U * |H (castCfg h U)|) (fun i hi ↦ (hGc i hi).mul hAc)
    have h3 : (fun U : Link4D (scaleBox4D r Nc) → G ↦
          ∑ i ∈ Finset.range (r + 1), Gf i U * |H (castCfg h U)|) =
        fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) *
          |H (castCfg h U)| := by
      funext U
      rw [castCfg_symm_castCfg h U]
      exact (Finset.sum_mul (Finset.range (r + 1)) (fun i ↦ Gf i U) _).symm
    have hsum : ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r i
          (fun V ↦ g i V * towerBlock s aSeq β₀ Nc r (fun U ↦ |H (castCfg h U)|) i V) =
        ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) * |H U|) := by
      calc ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r i
            (fun V ↦ g i V * towerBlock s aSeq β₀ Nc r (fun U ↦ |H (castCfg h U)|) i V)
          = ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r r
              (fun U ↦ Gf i U * |H (castCfg h U)|) :=
            Finset.sum_congr rfl fun i hi ↦ hGpair i (Finset.mem_range.mp hi) _ hAc
        _ = levelMean s aSeq β₀ Nc r r
              (fun U ↦ ∑ i ∈ Finset.range (r + 1), Gf i U * |H (castCfg h U)|) := h2.symm
        _ = levelMean s aSeq β₀ Nc r r
              (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) *
                |H (castCfg h U)|) := by rw [h3]
        _ = ymExpect4D G s β₀ (scaleBox4D r Nc)
              (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) *
                |H (castCfg h U)|) := levelMean_top s aSeq β₀ Nc r _
        _ = ymExpect4D G s β₀ (cube4 M')
              (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) * |H U|) :=
            ymExpect4D_castCfg G s β₀ h
              (fun U' ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U')) * |H U'|)
    rw [← hsum]
    exact hpair H hH hHext Hb hHb
  -- the moments from the one weight (root 2511)
  have hmain : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (n + 2)) ≤
      ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2)) +
        ((n : ℝ) + 2) * (δ * S ^ (n + 1)) :=
    ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings hs β₀ z hΦ c hGfc hGf0 hS
      hpair' n
  -- the power of the sum of the carried weights
  have hpow : ∀ U : Link4D (scaleBox4D r Nc) → G,
      (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2) ≤
        ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2) := fun U ↦
    sum_pow_succ_le_sum_weight (Finset.range (r + 1)) (θ := θ) (a := fun i ↦ Gf i U)
      (fun i hi ↦ hθ i (Finset.mem_range.mp hi)) hθ1
      (fun i hi ↦ hG0 i (Finset.mem_range.mp hi) U) (n + 1)
  have hgc2 : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) :=
    continuous_finsetSum _ fun i hi ↦
      continuous_const.mul ((hGc i (Finset.mem_range.mp hi)).pow (n + 2))
  have e3 : (fun U : Link4D (scaleBox4D r Nc) → G ↦
        (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) ^ (n + 2)) =
      fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2) := by
    funext U
    rw [castCfg_symm_castCfg h U]
  have e0 : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2)) =
      levelMean s aSeq β₀ Nc r r
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) := by
    calc ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2))
        = ymExpect4D G s β₀ (scaleBox4D r Nc)
            (fun U ↦ (∑ i ∈ Finset.range (r + 1),
              Gf i (castCfg h.symm (castCfg h U))) ^ (n + 2)) :=
          (ymExpect4D_castCfg G s β₀ h
            (fun U' ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U')) ^ (n + 2))).symm
      _ = ymExpect4D G s β₀ (scaleBox4D r Nc)
            (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) := by rw [e3]
      _ = levelMean s aSeq β₀ Nc r r
            (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) :=
          (levelMean_top s aSeq β₀ Nc r _).symm
  have hm1 : levelMean s aSeq β₀ Nc r r
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) ≤
      levelMean s aSeq β₀ Nc r r
        (fun U ↦ ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) :=
    levelMean_mono hs hs_conj aSeq β₀ Nc r r (hGtc.pow (n + 2)) hgc2 hpow
  have hs2 : levelMean s aSeq β₀ Nc r r
        (fun U ↦ ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) =
      ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r r
        (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) :=
    levelMean_sum_range hs hs_conj aSeq β₀ Nc r r (r + 1)
      (f := fun i U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2))
      (fun i hi ↦ continuous_const.mul ((hGc i hi).pow (n + 2)))
  have hterm : ∀ i ∈ Finset.range (r + 1),
      levelMean s aSeq β₀ Nc r r (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) ≤
        (θ i ^ (n + 1))⁻¹ * levelMean s aSeq β₀ Nc r i (fun V ↦ g i V ^ (n + 2)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    calc levelMean s aSeq β₀ Nc r r (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2))
        = (θ i ^ (n + 1))⁻¹ * levelMean s aSeq β₀ Nc r r (fun U ↦ Gf i U ^ (n + 2)) :=
          levelMean_const_mul s aSeq β₀ Nc r r ((θ i ^ (n + 1))⁻¹) (fun U ↦ Gf i U ^ (n + 2))
      _ ≤ (θ i ^ (n + 1))⁻¹ * levelMean s aSeq β₀ Nc r i (fun V ↦ g i V ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hGmom i hi' (n + 1))
            (inv_nonneg.mpr (pow_nonneg (hθ i hi').le _))
  have hC : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
        levelMean s aSeq β₀ Nc r i (fun V ↦ g i V ^ (n + 2)) := by
    rw [e0]
    exact hm1.trans (hs2.le.trans (Finset.sum_le_sum hterm))
  linarith

/-- **(4) `ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights`.** THE LEFT SIDE OF THE
    MOMENT CLAUSE FROM A WEIGHT AT EACH LEVEL. For a field `ψ` with `ψ z` continuous and
    `1 ≤ R`: under the hypothesis of the statement before at the ball of the radius `R`, with
    `ψ z` and its mean, Wilson's mean of `|annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)` is
    at most `Σ_i (θ i ^ (n + 1))⁻¹ levelMean i (g i ^ (n + 2)) + (n + 2) δ S ^ (n + 1)`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r M' R : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    {g : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hgc : ∀ i < r + 1, Continuous (g i)) (hg0 : ∀ i < r + 1, ∀ V, 0 ≤ g i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {δ S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β₀ M' R z (ψ z) U - fieldMean s β₀ (cube4 M') ψ| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M')
            (fun U ↦ H U * (ψ z U - fieldMean s β₀ (cube4 M') ψ)) ≤
          ∑ i ∈ Finset.range (r + 1), levelMean s aSeq β₀ Nc r i
            (fun V ↦ g i V *
              towerBlock s aSeq β₀ Nc r (fun U ↦ |H (castCfg h U)|) i V) + δ * Hb)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          levelMean s aSeq β₀ Nc r i (fun V ↦ g i V ^ (n + 2)) +
        ((n : ℝ) + 2) * (δ * S ^ (n + 1)) :=
  (ymExpect4D_abs_pow_annulusCondCentred_le G hs β₀ hR z hψ (n + 2)).trans
    (ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights hs hs_conj aSeq β₀ h z hψ
      (fieldMean s β₀ (cube4 M') ψ) hgc hg0 hθ hθ1 hS hpair n)

end

end Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D
