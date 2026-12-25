/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D

/-!
# The moments of the annulus mean from weighted pairings of the field with functions of the outside

Namespace
`Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` on a box `cube4 M`; the conditional mean `ballCondExpect` of a
continuous function `Φ` given the links outside a ball (root 552), its rule under a product with
a function of the outside (`ymExpect4D_mul_ballCondExpect_eq`), its affine rule
(`ballCondExpect_affine`), the fact that it reads the outside alone
(`ballCondExpect_congr_exterior`, root 641); the annulus mean `annulusCondCentred` of the moment
clause with its bound by the ball of the inner radius
(`ymExpect4D_abs_pow_annulusCondCentred_le`); the tangent line of a power
(`pow_tangent_nonneg`, root 2455).

## What it proves

Write `Y U := ballCondExpect G s β M ρ z Φ U - c` for a number `c`.

1. `mul_abs_pow_mul_self`, `abs_mul_abs_pow`: `y |y|^k y = |y|^(k+2)` and
   `|y |y|^k| = |y|^(k+1)`; `mul_pow_le_young`: for `g, y ≥ 0`:
   `(n + 2) (g y^(n+1)) ≤ g^(n+2) + (n + 1) y^(n+2)`.
2. `ymExpect4D_comp_mul_field_eq`: THE PAIRING IS A MEAN OF THE CONDITIONAL MEAN. For every
   continuous `φ : ℝ → ℝ`: Wilson's mean of `φ (Y U) * (Φ U - c)` is Wilson's mean of
   `φ (Y U) * Y U`.
3. `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings`: EVERY ORDER FROM TWO ON.
   Let `Gf` be a continuous nonnegative function of the field and `|Y| ≤ S`. If for every
   continuous `H` that reads only the links outside the ball and every bound `Hb` of `|H|`
   Wilson's mean of `H U * (Φ U - c)` is at most the mean of `Gf U * |H U|` plus `δ Hb`, then
   the mean of `|Y|^(k+2)` is at most the mean of `Gf^(k+2)` plus `(k + 2) δ S^(k+1)`.
4. `ymExpect4D_abs_ballCondExpect_sub_le_of_weighted_pairings`: THE FIRST ORDER. Under the same
   hypothesis: the mean of `|Y|` is at most the mean of `Gf` plus `δ`.
5. `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_pairings`: with a number `A ≥ 0` in the place
   of the weight (the pairing at most `A` times the mean of `|H|` plus `δ Hb`): the mean of
   `|Y|^(k+2)` is at most `A^(k+2) + (k + 2) δ S^(k+1)`.
6. `ymExpect4D_abs_pow_annulusCondCentred_le_of_weighted_pairings`: THE LEFT SIDE OF THE MOMENT
   CLAUSE. For a field `ψ` with `ψ z` continuous, `1 ≤ R`, under the hypothesis of statement 3
   at the ball of the radius `R` with `Φ = ψ z` and `c = fieldMean s β (cube4 M) ψ`: Wilson's
   mean of `|annulusCondCentred G s β M R ψ z U|^(k+2)` is at most the mean of `Gf^(k+2)` plus
   `(k + 2) δ S^(k+1)`.

## The row

The moment clause of the second premise asks the moments of the annulus mean of the cell field,
a mean of conditional means given the links outside balls. Roots 2455 to 2488 reach it through
Jensen's inequality onto the pyramid of a ladder, where the level differences below the top are
conditional means at given links of the FINER levels off the pyramid: a weight of a level that
is integrated over a cone of finer links at every finer exterior, which a statement on the
marginal weight of the level does not hold. Here no ladder stands in the statement: the moment
of the order `k + 2` of `Y` IS the pairing of the field with the function `Y |Y|^k` of the
outside (statement 2), and a pairing is linear in the field, so it splits along any
decomposition of the field into the differences of its blocks at the levels of a ladder; the
pairing of a function of the finest field with a block of a level is a mean under the marginal
weights (root 1258). A bound of the pairings by a weight function gives every moment from the
moments of the weight (statement 3, Young's inequality under the mean).

## Why the weight is a function and not a number

Given the links outside the ball of the radius `R`, the conditional mean of the cell energy
exceeds `t R^-4` on an event whose weight falls like `exp (-c β t)`, with no factor that falls
in `R`: a smooth field of the strength `sqrt t / R^2` across the ball. So no number `A` of the
order `R^-4` bounds `|Y|` outside an event of a weight that falls in `R`, and the factorial of
the clause is the moment of that tail. The weight `Gf` holds, level by level, the size of the
block of the level times the conditional weight of the event that no smooth screen of the level
stands between the cell and the outside.

## The constants at the values the hypotheses force

No constant stands in statements 2 to 6. With `Gf` a sum over the levels `j` of
`C 16^-j (ε j + b j U)`, `b j` the conditional weight of the event with no screen at the level
`j`, and the shares `θ j` of the convexity of the power, the mean of `Gf^(k+2)` is at most the
sum of `θ j^-(k+1) (C 16^-j)^(k+2)` times the mean of `(ε j + b j)^(k+2)`; the term
`(k + 2) δ S^(k+1)` holds what is bounded by the supremum of `H` alone.

## The controls

With `δ = 0` and `Gf = A`: the mean of `|Y|^(k+2)` is at most `A^(k+2)`, the bound of a
function with `|Y| ≤ A`. With `Gf = 0` and `δ = 0` every moment vanishes. Statement 3 with
`H = Y |Y|^k` and `Gf` the conditional mean of `|Φ - c|` is Jensen's inequality for the
conditional mean.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end
theorems in the form of root 2374: its left side is the left side of statement 6 at
`ψ = plaqCubeCellField` and `z = 0`. FROM: the bound of the pairings of the cell field with the
functions of the outside by a weight, which is a hypothesis here.

## The names it supplies

`mul_abs_pow_mul_self`; `abs_mul_abs_pow`; `mul_pow_le_young`; `ymExpect4D_comp_mul_field_eq`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings`;
`ymExpect4D_abs_ballCondExpect_sub_le_of_weighted_pairings`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_pairings`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_weighted_pairings`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous `s`, every coupling, every
box `cube4 M`, every ball and every continuous `Φ`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. Three inequalities of real numbers -/

/-- `y |y|^k y = |y|^(k+2)`. -/
theorem mul_abs_pow_mul_self (y : ℝ) (k : ℕ) : y * |y| ^ k * y = |y| ^ (k + 2) := by
  have h2 : y * y = |y| ^ 2 := by
    rw [sq_abs, sq]
  calc y * |y| ^ k * y = y * y * |y| ^ k := by ring
    _ = |y| ^ 2 * |y| ^ k := by rw [h2]
    _ = |y| ^ (k + 2) := by rw [← pow_add, add_comm]

/-- `|y |y|^k| = |y|^(k+1)`. -/
theorem abs_mul_abs_pow (y : ℝ) (k : ℕ) : |y * |y| ^ k| = |y| ^ (k + 1) := by
  rw [abs_mul, abs_pow, abs_abs, ← pow_succ']

/-- Young's inequality for a product with a power: for `g, y ≥ 0`,
    `(n + 2) (g y^(n+1)) ≤ g^(n+2) + (n + 1) y^(n+2)`; the tangent line of the power at `y`. -/
theorem mul_pow_le_young {g y : ℝ} (hg : 0 ≤ g) (hy : 0 ≤ y) (n : ℕ) :
    ((n : ℝ) + 2) * (g * y ^ (n + 1)) ≤ g ^ (n + 2) + ((n : ℝ) + 1) * y ^ (n + 2) := by
  have ht : y ^ (n + 2) + ((n : ℝ) + 2) * y ^ (n + 1) * (g - y) ≤ g ^ (n + 2) :=
    pow_tangent_nonneg hy hg n
  have e : ((n : ℝ) + 2) * y ^ (n + 1) * (g - y) =
      ((n : ℝ) + 2) * (g * y ^ (n + 1)) - ((n : ℝ) + 2) * y ^ (n + 2) := by ring
  linarith only [ht, e]

/-! ## Section 2. The pairing is a mean of the conditional mean -/

/-- **(2) `ymExpect4D_comp_mul_field_eq`.** THE PAIRING OF THE FIELD WITH A FUNCTION OF ITS OWN
    CONDITIONAL MEAN. For a continuous `φ`: Wilson's mean of `φ (Y U) * (Φ U - c)` is Wilson's
    mean of `φ (Y U) * Y U`, `Y U` the conditional mean of `Φ` given the links outside the ball,
    less `c`. -/
theorem ymExpect4D_comp_mul_field_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M ρ : ℕ}
    [NeZero M] (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c) * (Φ U - c)) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c) *
          (ballCondExpect G s β M ρ z Φ U - c)) := by
  have hYc : Continuous (fun U ↦ ballCondExpect G s β M ρ z Φ U - c) :=
    (continuous_ballCondExpect G hs β M ρ z hΦ).2.sub continuous_const
  have hHc : Continuous (fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c)) := hφ.comp hYc
  have hHext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) →
      φ (ballCondExpect G s β M ρ z Φ U₁ - c) = φ (ballCondExpect G s β M ρ z Φ U₂ - c) := by
    intro U₁ U₂ h
    rw [ballCondExpect_congr_exterior G s β z Φ h]
  have haff : Continuous (fun U ↦ -c + 1 * Φ U) :=
    continuous_const.add (continuous_const.mul hΦ)
  have e : (fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c) * (Φ U - c)) =
      fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c) * (-c + 1 * Φ U) := by
    funext U
    ring
  have h2 : ymExpect4D G s β (cube4 M)
        (fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c) * (-c + 1 * Φ U)) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ φ (ballCondExpect G s β M ρ z Φ U - c) *
          ballCondExpect G s β M ρ z (fun U ↦ -c + 1 * Φ U) U) :=
    ymExpect4D_mul_ballCondExpect_eq G hs β (r := ρ) z hHc haff hHext
  rw [e]
  refine h2.trans ?_
  refine congrArg (ymExpect4D G s β (cube4 M)) (funext fun U ↦ ?_)
  rw [ballCondExpect_affine G hs β (r := ρ) z hΦ (-c) 1 U]
  ring

/-! ## Section 3. Every order from two on -/

/-- **(3) `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings`.** EVERY ORDER OF THE
    CONDITIONAL MEAN FROM THE WEIGHTED PAIRINGS WITH THE FUNCTIONS OF THE OUTSIDE. If the
    pairing of `Φ - c` with every continuous function `H` of the links outside the ball is at
    most the mean of `Gf |H|` plus `δ` times a bound of `|H|`, `Gf` continuous and nonnegative,
    then the mean of `|Y|^(k+2)` is at most the mean of `Gf^(k+2)` plus `(k + 2) δ S^(k+1)`,
    `S` a bound of `|Y|`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {M ρ : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {Gf : (Link4D (cube4 M) → G) → ℝ} (hGc : Continuous Gf) (hG0 : ∀ U, 0 ≤ Gf U) {δ S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β M ρ z Φ U - c| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M) → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β (cube4 M) (fun U ↦ H U * (Φ U - c)) ≤
          ymExpect4D G s β (cube4 M) (fun U ↦ Gf U * |H U|) + δ * Hb)
    (k : ℕ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ Gf U ^ (k + 2)) +
        ((k : ℝ) + 2) * (δ * S ^ (k + 1)) := by
  have hφ : Continuous (fun y : ℝ ↦ y * |y| ^ k) := continuous_id.mul (continuous_abs.pow k)
  have hYc : Continuous (fun U ↦ ballCondExpect G s β M ρ z Φ U - c) :=
    (continuous_ballCondExpect G hs β M ρ z hΦ).2.sub continuous_const
  have hHc : Continuous (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) *
      |ballCondExpect G s β M ρ z Φ U - c| ^ k) := hφ.comp hYc
  have hHext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) →
      (ballCondExpect G s β M ρ z Φ U₁ - c) * |ballCondExpect G s β M ρ z Φ U₁ - c| ^ k =
        (ballCondExpect G s β M ρ z Φ U₂ - c) * |ballCondExpect G s β M ρ z Φ U₂ - c| ^ k := by
    intro U₁ U₂ h
    rw [ballCondExpect_congr_exterior G s β z Φ h]
  have hHb : ∀ U, |(ballCondExpect G s β M ρ z Φ U - c) *
      |ballCondExpect G s β M ρ z Φ U - c| ^ k| ≤ S ^ (k + 1) := by
    intro U
    rw [abs_mul_abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hS U) (k + 1)
  have h1 : ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) *
          |ballCondExpect G s β M ρ z Φ U - c| ^ k * (Φ U - c)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Gf U * |(ballCondExpect G s β M ρ z Φ U - c) *
          |ballCondExpect G s β M ρ z Φ U - c| ^ k|) + δ * S ^ (k + 1) :=
    hpair _ hHc hHext (S ^ (k + 1)) hHb
  have hid : ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) *
          |ballCondExpect G s β M ρ z Φ U - c| ^ k * (Φ U - c)) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) *
          |ballCondExpect G s β M ρ z Φ U - c| ^ k *
            (ballCondExpect G s β M ρ z Φ U - c)) :=
    ymExpect4D_comp_mul_field_eq hs β z hΦ c hφ
  have e1 : (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) *
        |ballCondExpect G s β M ρ z Φ U - c| ^ k *
          (ballCondExpect G s β M ρ z Φ U - c)) =
      fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2) := by
    funext U
    exact mul_abs_pow_mul_self _ k
  have e2 : (fun U ↦ Gf U * |(ballCondExpect G s β M ρ z Φ U - c) *
        |ballCondExpect G s β M ρ z Φ U - c| ^ k|) =
      fun U ↦ Gf U * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1) := by
    funext U
    rw [abs_mul_abs_pow]
  rw [hid, e1, e2] at h1
  -- Young's inequality under the mean
  have hYk1 : Continuous (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1)) :=
    hYc.abs.pow (k + 1)
  have hYk2 : Continuous (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) :=
    hYc.abs.pow (k + 2)
  have hGk2 : Continuous (fun U ↦ Gf U ^ (k + 2)) := hGc.pow (k + 2)
  have hGY : Continuous (fun U ↦ Gf U * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1)) :=
    hGc.mul hYk1
  have hyoung : ∀ U, ((k : ℝ) + 2) *
      (Gf U * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1)) ≤
      Gf U ^ (k + 2) + ((k : ℝ) + 1) * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2) :=
    fun U ↦ mul_pow_le_young (hG0 U) (abs_nonneg _) k
  have hm : ymExpect4D G s β (cube4 M) (fun U ↦ ((k : ℝ) + 2) *
        (Gf U * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1))) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ Gf U ^ (k + 2) +
        ((k : ℝ) + 1) * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      (continuous_const.mul hGY) (hGk2.add (continuous_const.mul hYk2)) hyoung
  have hL : ymExpect4D G s β (cube4 M) (fun U ↦ ((k : ℝ) + 2) *
        (Gf U * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1))) =
      ((k : ℝ) + 2) * ymExpect4D G s β (cube4 M)
        (fun U ↦ Gf U * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 1)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) ((k : ℝ) + 2) _
  have hR1 : ymExpect4D G s β (cube4 M) (fun U ↦ Gf U ^ (k + 2) +
        ((k : ℝ) + 1) * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) =
      ymExpect4D G s β (cube4 M) (fun U ↦ Gf U ^ (k + 2)) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ ((k : ℝ) + 1) * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M) hGk2
      (continuous_const.mul hYk2)
  have hR2 : ymExpect4D G s β (cube4 M)
        (fun U ↦ ((k : ℝ) + 1) * |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) =
      ((k : ℝ) + 1) * ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) ((k : ℝ) + 1) _
  have hk2 : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have h1a := mul_le_mul_of_nonneg_left h1 hk2
  linarith only [h1a, hm, hL, hR1, hR2]

/-! ## Section 4. The first order -/

/-- **(4) `ymExpect4D_abs_ballCondExpect_sub_le_of_weighted_pairings`.** THE FIRST ORDER. Under
    the hypothesis of statement 3: the mean of `|Y|` is at most the mean of `Gf` plus `δ`. -/
theorem ymExpect4D_abs_ballCondExpect_sub_le_of_weighted_pairings {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {M ρ : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {Gf : (Link4D (cube4 M) → G) → ℝ} (hGc : Continuous Gf) (hG0 : ∀ U, 0 ≤ Gf U) {δ : ℝ}
    (hpair : ∀ H : (Link4D (cube4 M) → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β (cube4 M) (fun U ↦ H U * (Φ U - c)) ≤
          ymExpect4D G s β (cube4 M) (fun U ↦ Gf U * |H U|) + δ * Hb) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c|) ≤
      ymExpect4D G s β (cube4 M) Gf + δ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden : ∀ y : ℝ, 0 < |y| + ε := fun y ↦ add_pos_of_nonneg_of_pos (abs_nonneg y) hε
  have hφ : Continuous (fun y : ℝ ↦ y / (|y| + ε)) :=
    continuous_id.div (continuous_abs.add continuous_const) fun y ↦ (hden y).ne'
  have hYc : Continuous (fun U ↦ ballCondExpect G s β M ρ z Φ U - c) :=
    (continuous_ballCondExpect G hs β M ρ z hΦ).2.sub continuous_const
  have hHc : Continuous (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) /
      (|ballCondExpect G s β M ρ z Φ U - c| + ε)) := hφ.comp hYc
  have hHext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) →
      (ballCondExpect G s β M ρ z Φ U₁ - c) / (|ballCondExpect G s β M ρ z Φ U₁ - c| + ε) =
        (ballCondExpect G s β M ρ z Φ U₂ - c) /
          (|ballCondExpect G s β M ρ z Φ U₂ - c| + ε) := by
    intro U₁ U₂ h
    rw [ballCondExpect_congr_exterior G s β z Φ h]
  have hH1 : ∀ U, |(ballCondExpect G s β M ρ z Φ U - c) /
      (|ballCondExpect G s β M ρ z Φ U - c| + ε)| ≤ 1 := by
    intro U
    rw [abs_div, abs_of_pos (hden _), div_le_one (hden _)]
    linarith
  have h1 : ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) /
          (|ballCondExpect G s β M ρ z Φ U - c| + ε) * (Φ U - c)) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ Gf U * |(ballCondExpect G s β M ρ z Φ U - c) /
          (|ballCondExpect G s β M ρ z Φ U - c| + ε)|) + δ * 1 :=
    hpair _ hHc hHext 1 hH1
  have hid : ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) /
          (|ballCondExpect G s β M ρ z Φ U - c| + ε) * (Φ U - c)) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) /
          (|ballCondExpect G s β M ρ z Φ U - c| + ε) *
            (ballCondExpect G s β M ρ z Φ U - c)) :=
    ymExpect4D_comp_mul_field_eq hs β z hΦ c hφ
  rw [hid] at h1
  -- the mean of `Gf |H|` is at most the mean of `Gf`
  have habsc : Continuous (fun U ↦ |(ballCondExpect G s β M ρ z Φ U - c) /
      (|ballCondExpect G s β M ρ z Φ U - c| + ε)|) := hHc.abs
  have hGle : ymExpect4D G s β (cube4 M)
        (fun U ↦ Gf U * |(ballCondExpect G s β M ρ z Φ U - c) /
          (|ballCondExpect G s β M ρ z Φ U - c| + ε)|) ≤
      ymExpect4D G s β (cube4 M) Gf :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) (hGc.mul habsc) hGc
      fun U ↦ mul_le_of_le_one_right (hG0 U) (hH1 U)
  -- the mean of `|Y| - ε` is at most the mean of `H Y`
  have hlow : ∀ U, |ballCondExpect G s β M ρ z Φ U - c| - ε ≤
      (ballCondExpect G s β M ρ z Φ U - c) / (|ballCondExpect G s β M ρ z Φ U - c| + ε) *
        (ballCondExpect G s β M ρ z Φ U - c) := by
    intro U
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ballCondExpect G s β M ρ z Φ U - c := ⟨_, rfl⟩
    rw [← hy, div_mul_eq_mul_div, le_div_iff₀ (hden y)]
    nlinarith [sq_abs y, sq_nonneg ε, abs_nonneg y]
  have habsY : Continuous (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c|) := hYc.abs
  have hHYc : Continuous (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) /
      (|ballCondExpect G s β M ρ z Φ U - c| + ε) * (ballCondExpect G s β M ρ z Φ U - c)) :=
    hHc.mul hYc
  have hm2 : ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| - ε) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M ρ z Φ U - c) /
          (|ballCondExpect G s β M ρ z Φ U - c| + ε) *
            (ballCondExpect G s β M ρ z Φ U - c)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      (habsY.sub (continuous_const (y := ε))) hHYc hlow
  have hsub : ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| - ε) =
      ymExpect4D G s β (cube4 M) (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c|) -
        ymExpect4D G s β (cube4 M) (fun _ ↦ ε) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) habsY
      (continuous_const (y := ε))
  have hεc : ymExpect4D G s β (cube4 M) (fun _ ↦ ε) = ε :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) ε
  linarith only [hm2, hsub, hεc, h1, hGle]

/-! ## Section 5. A number in the place of the weight -/

/-- **(5) `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_pairings`.** With a number `A ≥ 0` in
    the place of the weight: if the pairing of `Φ - c` with every continuous function `H` of
    the outside is at most `A` times the mean of `|H|` plus `δ` times a bound of `|H|`, the
    mean of `|Y|^(k+2)` is at most `A^(k+2) + (k + 2) δ S^(k+1)`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_pairings {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {M ρ : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) {A δ S : ℝ} (hA : 0 ≤ A)
    (hS : ∀ U, |ballCondExpect G s β M ρ z Φ U - c| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M) → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β (cube4 M) (fun U ↦ H U * (Φ U - c)) ≤
          A * ymExpect4D G s β (cube4 M) (fun U ↦ |H U|) + δ * Hb)
    (k : ℕ) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) ≤
      A ^ (k + 2) + ((k : ℝ) + 2) * (δ * S ^ (k + 1)) := by
  have hpairW : ∀ H : (Link4D (cube4 M) → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β (cube4 M) (fun U ↦ H U * (Φ U - c)) ≤
          ymExpect4D G s β (cube4 M) (fun U ↦ A * |H U|) + δ * Hb := by
    intro H hH hext Hb hHb
    have hc : ymExpect4D G s β (cube4 M) (fun U ↦ A * |H U|) =
        A * ymExpect4D G s β (cube4 M) (fun U ↦ |H U|) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) A _
    rw [hc]
    exact hpair H hH hext Hb hHb
  have h : ymExpect4D G s β (cube4 M)
        (fun U ↦ |ballCondExpect G s β M ρ z Φ U - c| ^ (k + 2)) ≤
      ymExpect4D G s β (cube4 M) (fun _ ↦ A ^ (k + 2)) +
        ((k : ℝ) + 2) * (δ * S ^ (k + 1)) :=
    ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings hs β z hΦ c
      (Gf := fun _ ↦ A) continuous_const (fun _ ↦ hA) hS hpairW k
  have hc2 : ymExpect4D G s β (cube4 M) (fun _ ↦ A ^ (k + 2)) = A ^ (k + 2) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) (A ^ (k + 2))
  rw [hc2] at h
  exact h

/-! ## Section 6. The annulus mean of the moment clause -/

/-- **(6) `ymExpect4D_abs_pow_annulusCondCentred_le_of_weighted_pairings`.** THE LEFT SIDE OF
    THE MOMENT CLAUSE FROM THE WEIGHTED PAIRINGS. For a field `ψ` with `ψ z` continuous and
    `1 ≤ R`: under the hypothesis of statement 3 at the ball of the radius `R`, with `ψ z` and
    its mean, Wilson's mean of `|annulusCondCentred G s β M R ψ z U|^(k+2)` is at most the mean
    of `Gf^(k+2)` plus `(k + 2) δ S^(k+1)`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_weighted_pairings {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z))
    {Gf : (Link4D (cube4 M) → G) → ℝ} (hGc : Continuous Gf) (hG0 : ∀ U, 0 ≤ Gf U) {δ S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β M R z (ψ z) U - fieldMean s β (cube4 M) ψ| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M) → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β (cube4 M) (fun U ↦ H U * (ψ z U - fieldMean s β (cube4 M) ψ)) ≤
          ymExpect4D G s β (cube4 M) (fun U ↦ Gf U * |H U|) + δ * Hb)
    (k : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |annulusCondCentred G s β M R ψ z U| ^ (k + 2)) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ Gf U ^ (k + 2)) +
        ((k : ℝ) + 2) * (δ * S ^ (k + 1)) :=
  (ymExpect4D_abs_pow_annulusCondCentred_le G hs β hR z hψ (k + 2)).trans
    (ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings hs β z hψ
      (fieldMean s β (cube4 M) ψ) hGc hG0 hS hpair k)

end

end Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D
