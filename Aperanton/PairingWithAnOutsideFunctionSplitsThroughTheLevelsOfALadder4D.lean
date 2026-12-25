/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D

/-!
# The pairing of a field with a function of the outside splits through the levels of a ladder

Namespace `Aperanton.PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D`, the ladder of `r` block steps and its mean `iterTowerExpect4D`, the
pair of a tower point `towerToTrajHomeomorph`, the conditional mean over a set of the ladder's
links `trajCondExpect` with its law at a fixed coarsest field
(`iterTrajExpect_mul_trajCondExpect_eq`, root 893), the level blocks `levelBlockOfPair` and the
level differences `levelDiffOfPair` (root 2213), the pinned block (root 970), the conditional
mean of a field given the links outside a ball `ballCondExpect`, the annulus mean
`annulusCondCentred`, and the moments of the annulus mean from weighted pairings (root 2511).

## What it defines

`levelPairing s aSeq β₀ M r F H c i`, THE TERM OF THE LEVEL `i` OF THE PAIRING of `F - c` with
`H`: at `i = 0` the ladder's mean of the pinned block of `H` times the pinned block of `F` less
`c`; at `i = k + 1` the ladder's mean of the level block of `H` at the level `k + 1` times the
level difference `k` of `F`. The second is the mean, over the fields of the level `k`, of the
conditional covariance given that level of the level blocks of `F` and `H` at the level `k + 1`:
a covariance under ONE block step.

## What it proves

1. `iterTowerExpect4D_pair_mul_trajCondExpect_eq`: THE LADDER'S LAW OF A SET OF ITS LINKS FOR A
   FACTOR THAT READS THE COARSEST FIELD. For a jointly continuous `Γ` that reads no link of a
   set `P` of the ladder's links (it may read the coarsest field) and a jointly continuous `Φ`:
   the ladder's mean of `Γ Φ` is its mean of `Γ` times the conditional mean of `Φ` over `P`.
2. `levelDiffOfPair_congr_off`: the level difference `k` reads no link of the levels above
   `k + 1`. `iterTowerExpect4D_top_mul_levelDiff_eq`: against the level difference `k` of `F`,
   a function `H` of the finest configuration and its level block at the level `k + 1` have the
   same ladder mean. `iterTowerExpect4D_top_mul_coarsest_eq`: against a function of the
   coarsest field, `H` and its pinned block have the same ladder mean.
3. `ymExpect4D_mul_sub_eq_sum_levelPairing`: THE SPLIT. For continuous `F`, `H` of the finest
   configuration and every real `c`: Wilson's mean of `H (F - c)` is the sum over
   `i = 0, …, r` of `levelPairing F H c i`. `ymExpect4D_mul_sub_eq_sum_levelPairing_cast`: the
   same on a lattice equal to the finest one.
4. `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_ladder_weighted_pairings`: THE MOMENTS FROM
   PAIRINGS WEIGHTED ON THE LADDER. If the pairing of `Φ - c` with every continuous `H` of the
   links outside a ball is at most the LADDER's mean of `Gt |H|`, `Gt` a continuous nonnegative
   function of the tower point, plus `δ` times a bound of `|H|`, then Wilson's mean of
   `|Y| ^ (k + 2)`, `Y` the conditional mean of `Φ` given the links outside the ball less `c`,
   is at most the ladder's mean of `Gt ^ (k + 2)` plus `(k + 2) δ S ^ (k + 1)`, `S` a bound of
   `|Y|`.
5. `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_pairings`: THE MOMENTS FROM THE LEVELS.
   If for every `i ≤ r` and every such `H` the term of the level `i` of the pairing is at most
   the ladder's mean of `Gw i |H|` plus `δw i` times a bound of `|H|`, then Wilson's mean of
   `|Y| ^ (n + 2)` is at most the ladder's mean of `(Σ_i Gw i) ^ (n + 2)` plus
   `(n + 2) (Σ_i δw i) S ^ (n + 1)`.
   `ymExpect4D_abs_pow_annulusCondCentred_le_of_level_pairings`: the same bound of Wilson's
   mean of `|annulusCondCentred R ψ z| ^ (n + 2)`, the left side of the moment clause.

## From which hypotheses

Statements 1 to 3 are identities; they take the continuity of the functions and nothing else.
Statements 4 and 5 take the bounds of the pairings as hypotheses.

## The row in the library

Root 2511 bounds the moments of the annulus mean from the pairings of the field with the
functions of the outside, weighted by a function of the FINEST configuration. Roots 2455, 2467
and 2480 split the pyramid's mean of the field along the level differences; there the
conditional mean of a level block over the links of a pyramid is taken at given links of the
finer levels off the pyramid, so the weight of its law is the ladder's weight with the finer
links inside a cone integrated, not the weight of a level. Here the pairing itself is split: the
function of the outside is carried down the levels by its level blocks, and the term of a level
is the mean of a covariance under one block step, whose law is the kernel of the step times the
weight of the level. No statement of a Lean file of III splits a pairing through the levels of a
ladder (searched on 2026-12-25 with `hand_20261210b/tools/allsearch/sg.mjs` by the conclusion).
`iterTowerExpect4D_mul_trajCondExpect_eq` (root 899) is statement 1 for a factor that reads
the trajectory alone.

## The constants at the values the hypotheses force

No constant enters statements 1 to 3. In statement 5 the weights of the levels add before the
power is taken: with weights of the size `w_i` the first term is of the size `(Σ_i w_i) ^ (n + 2)`.

## The controls

At `r = 0` the sum of statement 3 has the one term `levelPairing F H c 0`, which is Wilson's
mean of `H (F - c)`. For `H = 1` every term of a level `k + 1` is the ladder's mean of a level
difference, which is zero (root 2467), and the term at `0` is Wilson's mean of `F` less `c`.
With `Gw i = 0` and `δw i = 0` for `i ≥ 1` statement 5 is statement 4.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end
theorems in the form of root 2374: its left side is the left side of the last statement at the
cell field. After this module that clause stands on one bound for each level of a ladder: the
term of the level of the pairing of the cell field with a function of the outside, a covariance
under one block step from the weight of that level. Those bounds are hypotheses here.

## The names it supplies

`iterTowerExpect4D_pair_mul_trajCondExpect_eq`; `levelDiffOfPair_congr_off`;
`iterTowerExpect4D_top_mul_levelDiff_eq`; `iterTowerExpect4D_top_mul_coarsest_eq`;
`levelPairing`; `levelPairing_zero`; `levelPairing_succ`;
`ymExpect4D_mul_sub_eq_sum_levelPairing`; `ymExpect4D_mul_sub_eq_sum_levelPairing_cast`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_ladder_weighted_pairings`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_pairings`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_level_pairings`.

## The domain of the statements

Every compact second countable Hausdorff group, every continuous `s`, every sharpness sequence
and coupling, every ladder over a cube and every level.
-/

set_option autoImplicit false

namespace Aperanton.PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The ladder's law of a set of its links for a factor of the pair -/

/-- **(1) `iterTowerExpect4D_pair_mul_trajCondExpect_eq`.** THE LADDER'S LAW OF A SET OF ITS
    LINKS FOR A FACTOR THAT READS THE COARSEST FIELD: for a jointly continuous `Γ` that reads
    no link of `P` and a jointly continuous `Φ`, the ladder's mean of `Γ Φ` is its mean of `Γ`
    times the conditional mean of `Φ` over `P`. -/
theorem iterTowerExpect4D_pair_mul_trajCondExpect_eq {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    {Γ Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ}
    (hΓ : Continuous Γ) (hΦ : Continuous Φ)
    (hΓ_ext : ∀ (V : Link4D Nc → G) (ω₁ ω₂ : TrajLink4D Nc r → G),
      (∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) → Γ (V, ω₁) = Γ (V, ω₂)) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ Γ (towerToTrajHomeomorph G Nc r tr) *
          Φ (towerToTrajHomeomorph G Nc r tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ Γ (towerToTrajHomeomorph G Nc r tr) *
          trajCondExpect G s aSeq β₀ Nc r P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc r tr).1, ω'))
            (towerToTrajHomeomorph G Nc r tr).1
            (towerToTrajHomeomorph G Nc r tr).2) := by
  have hcoarse :=
    (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect G hs aSeq β₀).1
  have hΨ₁c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      Γ q * Φ q) := hΓ.mul hΦ
  have hΨ₂c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      Γ q * trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (q.1, ω')) q.1 q.2) :=
    hΓ.mul (continuous_trajCondExpect_joint G hs aSeq β₀ Nc r P hΦ)
  have h1 : iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ Γ (towerToTrajHomeomorph G Nc r tr) *
          Φ (towerToTrajHomeomorph G Nc r tr)) =
      (∫ V : Link4D Nc → G,
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
          iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Γ (V, ω) * Φ (V, ω))
        ∂(linkHaar4D G Nc)) / wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    hcoarse Nc r hΨ₁c
  have h2 : iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ Γ (towerToTrajHomeomorph G Nc r tr) *
          trajCondExpect G s aSeq β₀ Nc r P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc r tr).1, ω'))
            (towerToTrajHomeomorph G Nc r tr).1
            (towerToTrajHomeomorph G Nc r tr).2) =
      (∫ V : Link4D Nc → G,
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
          iterTrajExpect G s aSeq β₀ Nc r V
            (fun ω ↦ Γ (V, ω) * trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (V, ω')) V ω)
        ∂(linkHaar4D G Nc)) / wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    hcoarse Nc r hΨ₂c
  have hfun : (fun V : Link4D Nc → G ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
        iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Γ (V, ω) * Φ (V, ω))) =
      fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
        iterTrajExpect G s aSeq β₀ Nc r V
          (fun ω ↦ Γ (V, ω) *
            trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (V, ω')) V ω) := by
    funext V
    have hΓV : Continuous (fun ω : TrajLink4D Nc r → G ↦ Γ (V, ω)) :=
      hΓ.comp (continuous_const.prodMk continuous_id)
    have hΦV : Continuous (fun ω : TrajLink4D Nc r → G ↦ Φ (V, ω)) :=
      hΦ.comp (continuous_const.prodMk continuous_id)
    rw [iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P V hΓV hΦV (hΓ_ext V)]
  rw [h1, h2, hfun]

/-! ## Section 2. A function of the finest configuration against a level difference -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **(2) `levelDiffOfPair_congr_off`.** The level difference `k` reads no link of the levels
    above `k + 1`. -/
theorem levelDiffOfPair_congr_off (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (k : ℕ) (V : Link4D (cube4 M) → G)
    {ω₁ ω₂ : TrajLink4D (cube4 M) r → G}
    (h : ∀ q : TrajLink4D (cube4 M) r, ¬ levelAbovePred (cube4 M) r (k + 1) q → ω₁ q = ω₂ q) :
    levelDiffOfPair s aSeq β₀ M r F k (V, ω₁) = levelDiffOfPair s aSeq β₀ M r F k (V, ω₂) := by
  have e1 := trajCondExpect_congr_off G s aSeq β₀ (cube4 M) r
    (levelAbovePred (cube4 M) r (k + 1)) (fun ω' ↦ F (trajTopConfig V ω')) V h
  have e0 := trajCondExpect_congr_off G s aSeq β₀ (cube4 M) r
    (levelAbovePred (cube4 M) r k) (fun ω' ↦ F (trajTopConfig V ω')) V
    (fun q hq ↦ h q (fun (hq' : k + 1 ≤ q.1.1) ↦ hq (Nat.le_of_succ_le hq')))
  exact congrArg₂ (fun a b : ℝ ↦ a - b) e1 e0

/-- **(2) `iterTowerExpect4D_top_mul_levelDiff_eq`.** Against the level difference `k` of `F`,
    a continuous function `H` of the finest configuration and its level block at the level
    `k + 1` have the same ladder mean. -/
theorem iterTowerExpect4D_top_mul_levelDiff_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r : ℕ) [NeZero M] {F H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (k : ℕ) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ H (towerTopConfig r tr) *
          levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ levelBlockOfPair s aSeq β₀ M r H (k + 1)
            (towerToTrajHomeomorph G (cube4 M) r tr) *
          levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) := by
  have hΓc : Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      levelDiffOfPair s aSeq β₀ M r F k q) := continuous_levelDiffOfPair hs aSeq β₀ M r hF k
  have hΦc : Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      H (trajTopConfig q.1 q.2)) := hH.comp (continuous_trajTopConfig_joint G (cube4 M) r)
  have hpull := iterTowerExpect4D_pair_mul_trajCondExpect_eq hs aSeq β₀ (cube4 M) r
    (levelAbovePred (cube4 M) r (k + 1)) hΓc hΦc
    (fun V _ _ h ↦ levelDiffOfPair_congr_off s aSeq β₀ M r F k V h)
  have eL : (fun tr : ScaleTower4D G (cube4 M) r ↦ H (towerTopConfig r tr) *
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
      fun tr ↦ levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr) *
        H (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2) := by
    funext tr
    rw [(towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r tr).2.1]
    exact mul_comm _ _
  have eR : (fun tr : ScaleTower4D G (cube4 M) r ↦ levelBlockOfPair s aSeq β₀ M r H (k + 1)
          (towerToTrajHomeomorph G (cube4 M) r tr) *
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
      fun tr ↦ levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr) *
        trajCondExpect G s aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r (k + 1))
          (fun ω' ↦ H (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1 ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2 := by
    funext tr
    exact mul_comm _ _
  rw [eL, eR]
  exact hpull

/-- **(2) `iterTowerExpect4D_top_mul_coarsest_eq`.** Against a continuous function of the
    coarsest field, a continuous function `H` of the finest configuration and its pinned block
    (its level block at the level `0`) have the same ladder mean. -/
theorem iterTowerExpect4D_top_mul_coarsest_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r : ℕ) [NeZero M] {H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hH : Continuous H) {g : (Link4D (cube4 M) → G) → ℝ} (hg : Continuous g) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ H (towerTopConfig r tr) * g (towerToTrajHomeomorph G (cube4 M) r tr).1) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ levelBlockOfPair s aSeq β₀ M r H 0
            (towerToTrajHomeomorph G (cube4 M) r tr) *
          g (towerToTrajHomeomorph G (cube4 M) r tr).1) := by
  have hΓc : Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      g q.1) := hg.comp continuous_fst
  have hΦc : Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      H (trajTopConfig q.1 q.2)) := hH.comp (continuous_trajTopConfig_joint G (cube4 M) r)
  have hpull := iterTowerExpect4D_pair_mul_trajCondExpect_eq hs aSeq β₀ (cube4 M) r
    (levelAbovePred (cube4 M) r 0) hΓc hΦc (fun _ _ _ _ ↦ rfl)
  have eL : (fun tr : ScaleTower4D G (cube4 M) r ↦ H (towerTopConfig r tr) *
        g (towerToTrajHomeomorph G (cube4 M) r tr).1) =
      fun tr ↦ g (towerToTrajHomeomorph G (cube4 M) r tr).1 *
        H (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2) := by
    funext tr
    rw [(towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r tr).2.1]
    exact mul_comm _ _
  have eR : (fun tr : ScaleTower4D G (cube4 M) r ↦ levelBlockOfPair s aSeq β₀ M r H 0
          (towerToTrajHomeomorph G (cube4 M) r tr) *
        g (towerToTrajHomeomorph G (cube4 M) r tr).1) =
      fun tr ↦ g (towerToTrajHomeomorph G (cube4 M) r tr).1 *
        trajCondExpect G s aSeq β₀ (cube4 M) r (levelAbovePred (cube4 M) r 0)
          (fun ω' ↦ H (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1 ω'))
          (towerToTrajHomeomorph G (cube4 M) r tr).1
          (towerToTrajHomeomorph G (cube4 M) r tr).2 := by
    funext tr
    exact mul_comm _ _
  rw [eL, eR]
  exact hpull

/-! ## Section 3. The terms of the levels and the split -/

/-- THE TERM OF THE LEVEL `i` OF THE PAIRING of `F - c` with `H` in a ladder of `r` block
    steps: at `0` the ladder's mean of the pinned block of `H` times the pinned block of `F`
    less `c`; at `k + 1` the ladder's mean of the level block of `H` at the level `k + 1` times
    the level difference `k` of `F`. -/
def levelPairing (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => iterTowerExpect4D G s aSeq β₀ (cube4 M) r
      (fun tr ↦ levelBlockOfPair s aSeq β₀ M r H 0 (towerToTrajHomeomorph G (cube4 M) r tr) *
        (pinnedBlock s aSeq β₀ (cube4 M) r F (towerToTrajHomeomorph G (cube4 M) r tr).1 - c))
  | k + 1 => iterTowerExpect4D G s aSeq β₀ (cube4 M) r
      (fun tr ↦ levelBlockOfPair s aSeq β₀ M r H (k + 1)
          (towerToTrajHomeomorph G (cube4 M) r tr) *
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr))

omit [T2Space G] [SecondCountableTopology G] in
/-- The term of the level `0`. -/
theorem levelPairing_zero (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (c : ℝ) :
    levelPairing s aSeq β₀ M r F H c 0 =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ levelBlockOfPair s aSeq β₀ M r H 0
            (towerToTrajHomeomorph G (cube4 M) r tr) *
          (pinnedBlock s aSeq β₀ (cube4 M) r F (towerToTrajHomeomorph G (cube4 M) r tr).1 -
            c)) := rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- The term of the level `k + 1`. -/
theorem levelPairing_succ (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M]
    (F H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ) (c : ℝ) (k : ℕ) :
    levelPairing s aSeq β₀ M r F H c (k + 1) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ levelBlockOfPair s aSeq β₀ M r H (k + 1)
            (towerToTrajHomeomorph G (cube4 M) r tr) *
          levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) := rfl

/-- **(3) `ymExpect4D_mul_sub_eq_sum_levelPairing`.** THE SPLIT OF THE PAIRING THROUGH THE
    LEVELS OF A LADDER. For continuous `F`, `H` of the finest configuration of a ladder of `r`
    block steps and every real `c`: Wilson's mean of `H (F - c)` is the sum of the terms of the
    levels `0, …, r`. -/
theorem ymExpect4D_mul_sub_eq_sum_levelPairing {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r : ℕ) [NeZero M] {F H : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ H U * (F U - c)) =
      ∑ i ∈ Finset.range (r + 1), levelPairing s aSeq β₀ M r F H c i := by
  have hτ : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      towerToTrajHomeomorph G (cube4 M) r tr) := (towerToTrajHomeomorph G (cube4 M) r).continuous
  have htop : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ H (towerTopConfig r tr)) :=
    hH.comp (continuous_towerTopConfig r)
  have hg0 : Continuous (fun V : Link4D (cube4 M) → G ↦
      pinnedBlock s aSeq β₀ (cube4 M) r F V - c) :=
    (continuous_pinnedBlock_coarsest hs aSeq β₀ M r hF).sub continuous_const
  have hA : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ H (towerTopConfig r tr) *
      (pinnedBlock s aSeq β₀ (cube4 M) r F (towerToTrajHomeomorph G (cube4 M) r tr).1 - c)) :=
    htop.mul (hg0.comp (continuous_fst.comp hτ))
  have hB : ∀ k : ℕ, Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      H (towerTopConfig r tr) *
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) :=
    fun k ↦ htop.mul ((continuous_levelDiffOfPair hs aSeq β₀ M r hF k).comp hτ)
  have hSumC : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      ∑ k ∈ Finset.range r, H (towerTopConfig r tr) *
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) :=
    continuous_finsetSum _ fun k _ ↦ hB k
  -- the telescope at a point of the ladder
  have hpt : ∀ tr : ScaleTower4D G (cube4 M) r,
      H (towerTopConfig r tr) * (F (towerTopConfig r tr) - c) =
        H (towerTopConfig r tr) *
            (pinnedBlock s aSeq β₀ (cube4 M) r F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 - c) +
          ∑ k ∈ Finset.range r, H (towerTopConfig r tr) *
            levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr) := by
    intro tr
    have h1 : ∑ k ∈ Finset.range r,
        (levelBlockOfPair s aSeq β₀ M r F (k + 1) (towerToTrajHomeomorph G (cube4 M) r tr) -
          levelBlockOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
        levelBlockOfPair s aSeq β₀ M r F r (towerToTrajHomeomorph G (cube4 M) r tr) -
          levelBlockOfPair s aSeq β₀ M r F 0 (towerToTrajHomeomorph G (cube4 M) r tr) :=
      Finset.sum_range_sub (fun j ↦ levelBlockOfPair s aSeq β₀ M r F j
        (towerToTrajHomeomorph G (cube4 M) r tr)) r
    rw [levelBlockOfPair_top hs aSeq β₀ M r F, levelBlockOfPair_zero hs aSeq β₀ M r hF,
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r tr).2.1] at h1
    have htel : ∑ k ∈ Finset.range r,
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr) =
        F (towerTopConfig r tr) -
          pinnedBlock s aSeq β₀ (cube4 M) r F (towerToTrajHomeomorph G (cube4 M) r tr).1 := h1
    rw [← Finset.mul_sum, htel]
    ring
  have hstep1 : ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ H U * (F U - c)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ H (towerTopConfig r tr) * (F (towerTopConfig r tr) - c)) :=
    (iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) r
      (hH.mul (hF.sub continuous_const))).symm
  have hfun : (fun tr : ScaleTower4D G (cube4 M) r ↦
        H (towerTopConfig r tr) * (F (towerTopConfig r tr) - c)) =
      fun tr ↦ H (towerTopConfig r tr) *
            (pinnedBlock s aSeq β₀ (cube4 M) r F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 - c) +
          ∑ k ∈ Finset.range r, H (towerTopConfig r tr) *
            levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr) :=
    funext hpt
  have hadd : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ H (towerTopConfig r tr) *
            (pinnedBlock s aSeq β₀ (cube4 M) r F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 - c) +
          ∑ k ∈ Finset.range r, H (towerTopConfig r tr) *
            levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ H (towerTopConfig r tr) *
            (pinnedBlock s aSeq β₀ (cube4 M) r F
              (towerToTrajHomeomorph G (cube4 M) r tr).1 - c)) +
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ ∑ k ∈ Finset.range r, H (towerTopConfig r tr) *
            levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) := by
    have h := iterTowerExpect4D_add_const_mul G hs aSeq β₀ (cube4 M) r hA hSumC 1
    simp only [one_mul] at h
    exact h
  have hsum : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ ∑ k ∈ Finset.range r, H (towerTopConfig r tr) *
          levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) =
      ∑ k ∈ Finset.range r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ H (towerTopConfig r tr) *
          levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) := by
    have h := iterTowerExpect4D_sum_range hs aSeq β₀ (cube4 M) r (fun _ ↦ (1 : ℝ))
      (fun k tr ↦ H (towerTopConfig r tr) *
        levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) r
      (fun k _ ↦ hB k)
    simp only [one_mul] at h
    exact h
  calc ymExpect4D G s β₀ (scaleBox4D r (cube4 M)) (fun U ↦ H U * (F U - c))
      = iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ H (towerTopConfig r tr) *
              (pinnedBlock s aSeq β₀ (cube4 M) r F
                (towerToTrajHomeomorph G (cube4 M) r tr).1 - c)) +
          ∑ k ∈ Finset.range r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ H (towerTopConfig r tr) *
              levelDiffOfPair s aSeq β₀ M r F k (towerToTrajHomeomorph G (cube4 M) r tr)) := by
        rw [hstep1, hfun, hadd, hsum]
    _ = levelPairing s aSeq β₀ M r F H c 0 +
          ∑ k ∈ Finset.range r, levelPairing s aSeq β₀ M r F H c (k + 1) :=
        congrArg₂ (fun a b : ℝ ↦ a + b)
          (iterTowerExpect4D_top_mul_coarsest_eq hs aSeq β₀ M r hH hg0)
          (Finset.sum_congr rfl fun k _ ↦
            iterTowerExpect4D_top_mul_levelDiff_eq hs aSeq β₀ M r hF hH k)
    _ = ∑ i ∈ Finset.range (r + 1), levelPairing s aSeq β₀ M r F H c i :=
        ((Finset.sum_range_succ' (levelPairing s aSeq β₀ M r F H c) r).trans
          (add_comm _ _)).symm

/-- **(3) `ymExpect4D_mul_sub_eq_sum_levelPairing_cast`.** The split on a lattice equal to the
    finest one of the ladder. -/
theorem ymExpect4D_mul_sub_eq_sum_levelPairing_cast {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r : ℕ) [NeZero M] {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)]
    (h : scaleBox4D r (cube4 M) = N₂) {ψ H : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ)
    (hH : Continuous H) (c : ℝ) :
    ymExpect4D G s β₀ N₂ (fun U ↦ H U * (ψ U - c)) =
      ∑ i ∈ Finset.range (r + 1), levelPairing s aSeq β₀ M r (fun U ↦ ψ (castCfg h U))
        (fun U ↦ H (castCfg h U)) c i := by
  have hc := continuous_castCfg (G := G) h
  have hψ' : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ ψ (castCfg h U)) :=
    hψ.comp hc
  have hH' : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ H (castCfg h U)) :=
    hH.comp hc
  have hcast := ymExpect4D_castCfg G s β₀ h (fun U ↦ H U * (ψ U - c))
  rw [← hcast]
  exact ymExpect4D_mul_sub_eq_sum_levelPairing hs aSeq β₀ M r hψ' hH' c

/-! ## Section 4. The moments from pairings weighted on the ladder -/

private lemma iterTowerExpect4D_const_mul_left {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (a : ℝ)
    {X : ScaleTower4D G Nc r → ℝ} (hX : Continuous X) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ a * X tr) =
      a * iterTowerExpect4D G s aSeq β₀ Nc r X := by
  have h := iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc r
    (continuous_const : Continuous fun _ : ScaleTower4D G Nc r ↦ (0 : ℝ)) hX a
  simp only [zero_add] at h
  rw [iterTowerExpect4D_const G hs aSeq β₀ Nc r 0, zero_add] at h
  exact h

/-- **(4) `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_ladder_weighted_pairings`.** THE MOMENTS
    OF THE CONDITIONAL MEAN FROM PAIRINGS WEIGHTED ON THE LADDER. If the pairing of `Φ - c`
    with every continuous `H` of the links outside the ball is at most the ladder's mean of
    `Gt |H|` plus `δ` times a bound of `|H|`, `Gt` a continuous nonnegative function of the
    tower point, then Wilson's mean of `|Y| ^ (k + 2)` is at most the ladder's mean of
    `Gt ^ (k + 2)` plus `(k + 2) δ S ^ (k + 1)`, `S` a bound of `|Y|`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_ladder_weighted_pairings {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r M' ρ : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D r (cube4 M) = cube4 M') (z : Site4D (cube4 M'))
    {Φ : (Link4D (cube4 M') → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {Gt : ScaleTower4D G (cube4 M) r → ℝ} (hGc : Continuous Gt) (hG0 : ∀ tr, 0 ≤ Gt tr)
    {δ S : ℝ} (hS : ∀ U, |ballCondExpect G s β₀ M' ρ z Φ U - c| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c)) ≤
          iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ Gt tr * |H (castCfg h (towerTopConfig r tr))|) + δ * Hb)
    (k : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (k + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r (fun tr ↦ Gt tr ^ (k + 2)) +
        ((k : ℝ) + 2) * (δ * S ^ (k + 1)) := by
  have hφ : Continuous (fun y : ℝ ↦ y * |y| ^ k) := continuous_id.mul (continuous_abs.pow k)
  have hYc : Continuous (fun U ↦ ballCondExpect G s β₀ M' ρ z Φ U - c) :=
    (continuous_ballCondExpect G hs β₀ M' ρ z hΦ).2.sub continuous_const
  have hHc : Continuous (fun U ↦ (ballCondExpect G s β₀ M' ρ z Φ U - c) *
      |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ k) := hφ.comp hYc
  have hHext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) →
      (ballCondExpect G s β₀ M' ρ z Φ U₁ - c) * |ballCondExpect G s β₀ M' ρ z Φ U₁ - c| ^ k =
        (ballCondExpect G s β₀ M' ρ z Φ U₂ - c) *
          |ballCondExpect G s β₀ M' ρ z Φ U₂ - c| ^ k := by
    intro U₁ U₂ hag
    rw [ballCondExpect_congr_exterior G s β₀ z Φ hag]
  have hHb : ∀ U, |(ballCondExpect G s β₀ M' ρ z Φ U - c) *
      |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ k| ≤ S ^ (k + 1) := by
    intro U
    rw [abs_mul_abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hS U) (k + 1)
  have h1 : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (ballCondExpect G s β₀ M' ρ z Φ U - c) *
          |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ k * (Φ U - c)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ Gt tr *
          |(ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c) *
            |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ k|) +
        δ * S ^ (k + 1) :=
    hpair _ hHc hHext (S ^ (k + 1)) hHb
  have hid : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (ballCondExpect G s β₀ M' ρ z Φ U - c) *
          |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ k * (Φ U - c)) =
      ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (ballCondExpect G s β₀ M' ρ z Φ U - c) *
          |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ k *
            (ballCondExpect G s β₀ M' ρ z Φ U - c)) :=
    ymExpect4D_comp_mul_field_eq hs β₀ z hΦ c hφ
  have e1 : (fun U ↦ (ballCondExpect G s β₀ M' ρ z Φ U - c) *
        |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ k *
          (ballCondExpect G s β₀ M' ρ z Φ U - c)) =
      fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (k + 2) := by
    funext U
    exact mul_abs_pow_mul_self _ k
  have e2 : (fun tr : ScaleTower4D G (cube4 M) r ↦ Gt tr *
        |(ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c) *
          |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ k|) =
      fun tr ↦ Gt tr *
        |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 1) := by
    funext tr
    rw [abs_mul_abs_pow]
  rw [hid, e1, e2] at h1
  -- Young's inequality under the ladder's mean
  have hT : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      castCfg h (towerTopConfig r tr)) :=
    (continuous_castCfg (G := G) h).comp (continuous_towerTopConfig r)
  have hYT : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c) := hYc.comp hT
  have hYk1 : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 1)) :=
    hYT.abs.pow (k + 1)
  have hYk2 : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 2)) :=
    hYT.abs.pow (k + 2)
  have hGk2 : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ Gt tr ^ (k + 2)) :=
    hGc.pow (k + 2)
  have hGY : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ Gt tr *
      |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 1)) :=
    hGc.mul hYk1
  have hGYm : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ ((k : ℝ) + 2) * (Gt tr *
      |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 1))) :=
    continuous_const.mul hGY
  have hRc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦ Gt tr ^ (k + 2) +
      ((k : ℝ) + 1) *
        |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 2)) :=
    hGk2.add (continuous_const.mul hYk2)
  have hyoung : ∀ tr : ScaleTower4D G (cube4 M) r, ((k : ℝ) + 2) * (Gt tr *
        |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 1)) ≤
      Gt tr ^ (k + 2) + ((k : ℝ) + 1) *
        |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^ (k + 2) :=
    fun tr ↦ mul_pow_le_young (hG0 tr) (abs_nonneg _) k
  have hm := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) r hGYm hRc hyoung
  have hL := iterTowerExpect4D_const_mul_left hs aSeq β₀ (cube4 M) r ((k : ℝ) + 2) hGY
  have hR1 := iterTowerExpect4D_add_const_mul G hs aSeq β₀ (cube4 M) r hGk2 hYk2 ((k : ℝ) + 1)
  have hTop : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ |ballCondExpect G s β₀ M' ρ z Φ (castCfg h (towerTopConfig r tr)) - c| ^
          (k + 2)) =
      ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (k + 2)) := by
    have hFc : Continuous (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦
        |ballCondExpect G s β₀ M' ρ z Φ (castCfg h U) - c| ^ (k + 2)) :=
      (hYc.comp (continuous_castCfg (G := G) h)).abs.pow (k + 2)
    have ht := iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) r hFc
    have hcast := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ |ballCondExpect G s β₀ M' ρ z Φ U' - c| ^ (k + 2))
    exact ht.trans hcast
  rw [hL] at hm
  rw [hR1, hTop] at hm
  have hk2 : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have h1a := mul_le_mul_of_nonneg_left h1 hk2
  linarith only [h1a, hm]

/-! ## Section 5. The moments from the terms of the levels -/

/-- **(5) `ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_pairings`.** THE MOMENTS OF THE
    CONDITIONAL MEAN FROM THE TERMS OF THE LEVELS. If for every level `i ≤ r` and every
    continuous `H` of the links outside the ball the term of the level `i` of the pairing of
    `Φ - c` with `H` is at most the ladder's mean of `Gw i |H|` plus `δw i` times a bound of
    `|H|`, then Wilson's mean of `|Y| ^ (n + 2)` is at most the ladder's mean of
    `(Σ_i Gw i) ^ (n + 2)` plus `(n + 2) (Σ_i δw i) S ^ (n + 1)`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_pairings {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r M' ρ : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D r (cube4 M) = cube4 M') (z : Site4D (cube4 M'))
    {Φ : (Link4D (cube4 M') → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {Gw : ℕ → ScaleTower4D G (cube4 M) r → ℝ} (hGc : ∀ i < r + 1, Continuous (Gw i))
    (hG0 : ∀ i < r + 1, ∀ tr, 0 ≤ Gw i tr) {δw : ℕ → ℝ} {S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β₀ M' ρ z Φ U - c| ≤ S)
    (hlev : ∀ i < r + 1, ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        levelPairing s aSeq β₀ M r (fun U ↦ Φ (castCfg h U)) (fun U ↦ H (castCfg h U)) c i ≤
          iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ Gw i tr * |H (castCfg h (towerTopConfig r tr))|) + δw i * Hb)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (n + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ (∑ i ∈ Finset.range (r + 1), Gw i tr) ^ (n + 2)) +
        ((n : ℝ) + 2) * ((∑ i ∈ Finset.range (r + 1), δw i) * S ^ (n + 1)) := by
  have hGtc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      ∑ i ∈ Finset.range (r + 1), Gw i tr) :=
    continuous_finsetSum _ fun i hi ↦ hGc i (Finset.mem_range.mp hi)
  have hGt0 : ∀ tr : ScaleTower4D G (cube4 M) r, 0 ≤ ∑ i ∈ Finset.range (r + 1), Gw i tr :=
    fun tr ↦ Finset.sum_nonneg fun i hi ↦ hG0 i (Finset.mem_range.mp hi) tr
  refine ymExpect4D_abs_pow_ballCondExpect_sub_le_of_ladder_weighted_pairings hs aSeq β₀ h z
    hΦ c hGtc hGt0 hS ?_ n
  intro H hH hHext Hb hHb
  have hTc : Continuous (fun tr : ScaleTower4D G (cube4 M) r ↦
      |H (castCfg h (towerTopConfig r tr))|) :=
    (hH.comp ((continuous_castCfg (G := G) h).comp (continuous_towerTopConfig r))).abs
  have hsum : iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ (∑ i ∈ Finset.range (r + 1), Gw i tr) *
          |H (castCfg h (towerTopConfig r tr))|) =
      ∑ i ∈ Finset.range (r + 1), iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ Gw i tr * |H (castCfg h (towerTopConfig r tr))|) := by
    have hfun : (fun tr : ScaleTower4D G (cube4 M) r ↦
          (∑ i ∈ Finset.range (r + 1), Gw i tr) * |H (castCfg h (towerTopConfig r tr))|) =
        fun tr ↦ ∑ i ∈ Finset.range (r + 1),
          Gw i tr * |H (castCfg h (towerTopConfig r tr))| := by
      funext tr
      exact Finset.sum_mul _ _ _
    have hs1 := iterTowerExpect4D_sum_range hs aSeq β₀ (cube4 M) r (fun _ ↦ (1 : ℝ))
      (fun i tr ↦ Gw i tr * |H (castCfg h (towerTopConfig r tr))|) (r + 1)
      (fun i hi ↦ (hGc i hi).mul hTc)
    simp only [one_mul] at hs1
    rw [hfun]
    exact hs1
  rw [ymExpect4D_mul_sub_eq_sum_levelPairing_cast hs aSeq β₀ M r h hΦ hH c, hsum]
  calc ∑ i ∈ Finset.range (r + 1),
        levelPairing s aSeq β₀ M r (fun U ↦ Φ (castCfg h U)) (fun U ↦ H (castCfg h U)) c i
      ≤ ∑ i ∈ Finset.range (r + 1), (iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ Gw i tr * |H (castCfg h (towerTopConfig r tr))|) + δw i * Hb) :=
        Finset.sum_le_sum fun i hi ↦ hlev i (Finset.mem_range.mp hi) H hH hHext Hb hHb
    _ = ∑ i ∈ Finset.range (r + 1), iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ Gw i tr * |H (castCfg h (towerTopConfig r tr))|) +
          (∑ i ∈ Finset.range (r + 1), δw i) * Hb := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- **(5) `ymExpect4D_abs_pow_annulusCondCentred_le_of_level_pairings`.** THE LEFT SIDE OF THE
    MOMENT CLAUSE FROM THE TERMS OF THE LEVELS. For a field `ψ` with `ψ z` continuous and
    `1 ≤ R`: under the hypothesis of the statement before at the ball of the radius `R`, with
    `ψ z` and its mean, Wilson's mean of `|annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)` is
    at most the ladder's mean of `(Σ_i Gw i) ^ (n + 2)` plus
    `(n + 2) (Σ_i δw i) S ^ (n + 1)`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_level_pairings {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D r (cube4 M) = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    {Gw : ℕ → ScaleTower4D G (cube4 M) r → ℝ} (hGc : ∀ i < r + 1, Continuous (Gw i))
    (hG0 : ∀ i < r + 1, ∀ tr, 0 ≤ Gw i tr) {δw : ℕ → ℝ} {S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β₀ M' R z (ψ z) U - fieldMean s β₀ (cube4 M') ψ| ≤ S)
    (hlev : ∀ i < r + 1, ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        levelPairing s aSeq β₀ M r (fun U ↦ ψ z (castCfg h U)) (fun U ↦ H (castCfg h U))
            (fieldMean s β₀ (cube4 M') ψ) i ≤
          iterTowerExpect4D G s aSeq β₀ (cube4 M) r
            (fun tr ↦ Gw i tr * |H (castCfg h (towerTopConfig r tr))|) + δw i * Hb)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦ (∑ i ∈ Finset.range (r + 1), Gw i tr) ^ (n + 2)) +
        ((n : ℝ) + 2) * ((∑ i ∈ Finset.range (r + 1), δw i) * S ^ (n + 1)) :=
  (ymExpect4D_abs_pow_annulusCondCentred_le G hs β₀ hR z hψ (n + 2)).trans
    (ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_pairings hs aSeq β₀ h z hψ
      (fieldMean s β₀ (cube4 M') ψ) hGc hG0 hS hlev n)

end

end Aperanton.PairingWithAnOutsideFunctionSplitsThroughTheLevelsOfALadder4D
