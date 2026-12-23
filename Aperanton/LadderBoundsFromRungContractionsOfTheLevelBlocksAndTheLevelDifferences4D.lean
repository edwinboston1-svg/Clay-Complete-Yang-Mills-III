/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
/-!
# The ladder bounds from contractions of the level blocks at the rungs and the level differences

Namespace
`Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`levelBlock`, `OscLe`, `levelBlock_oscLe_of_range`, `levelBlock_oscLe_of_rungs`,
`pinnedBlock_eq_levelBlock_zero` (root 971); `pinnedBlock` (root 970); `levelDiffOfPair`,
`two_ladder_bounds_of_pinnedBlock_osc_and_level_differences` (root 2213); `pyrMeanOfPair`,
`towerMeanOfPair` (root 2206).

## What it proves

1. `pinnedBlock_sub_le_of_rung_contractions`: THE OSCILLATION OF THE PINNED BLOCK FROM
   CONTRACTIONS AT THE RUNGS. For a continuous `F` of the finest configuration with values in
   `[m, Mx]`: if at every rung `j < r` a bound `K` of the oscillation of the level block of
   `F` at the level `j + 1` gives the bound `Θ j K` at the level `j`, the values of the pinned
   block of `F` at any two coarsest fields differ by at most `(Mx - m) ∏_{j < r} Θ j`.
2. `two_ladder_bounds_of_rung_contractions_and_level_differences`: THE TWO LADDER BOUNDS. For
   a ladder of `r` rungs, a pyramid, a continuous `ψ` with values in `[m, Mx]` and a continuous
   cutoff with values in `[0, 1]` on a lattice equal to the finest one: from the contractions
   `Θ j` at the rungs and, for `k < r`, bounds `Mb (k + 1)` of the two ladder means of the
   cutoff times
   `exp (± (a / θ (k + 1)) (pyramid mean of the level difference k - its ladder's mean))`, with
   positive `θ 0, …, θ r` of sum one: the two means of the cutoff times
   `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most
   `θ 0 exp ((|a| / θ 0) (Mx - m) ∏ Θ j) + Σ_{k < r} θ (k + 1) Mb (k + 1)`.

## The field it works towards

`hpyr_large` of `coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements` (root 966)
and of `bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid` (root 965): the two
means at one ladder of the cutoff times `exp (± a (pyrCondExpect of the cell field - fieldMean))`.
The statement is `hosc` of root 2213 discharged by the consumer of root 971 for one function
at every level: what is asked at a rung is the contraction of the oscillation of the level
block of the cell field itself. Wilson's weight enters through `levelBlock`, `pinnedBlock`,
`iterTowerExpect4D` at every continuous `s` and every coupling.

## The constant at the values its hypotheses force

With `n` rungs, `a ≤ 16 ^ n (R' + 2) ^ 4 / (c_R C_ann₀)` and `Θ j = (1 / 16) (1 + ε j)` the
exponent of the first term is `(Mx - m) ∏ (1 + ε j) (R' + 2) ^ 4 / (c_R C_ann₀ θ 0)`: of the
order one where the product of the `1 + ε j` is bounded. No number of the lattice enters.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid; factors `Θ j ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The oscillation of the pinned block from contractions at the rungs -/

/-- **THE OSCILLATION OF THE PINNED BLOCK FROM CONTRACTIONS AT THE RUNGS.** For a continuous
    function `F` of the finest configuration with values in `[m, Mx]`: if at every rung
    `j < r` a bound `K` of the oscillation of the level block of `F` at the level `j + 1` gives
    the bound `Θ j K` at the level `j`, then the values of the pinned block of `F` at any two
    coarsest fields differ by at most `(Mx - m) ∏_{j < r} Θ j`. -/
theorem pinnedBlock_sub_le_of_rung_contractions {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) {m Mx : ℝ}
    (hrange : ∀ U, m ≤ F U ∧ F U ≤ Mx) (Θ : ℕ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j)
    (hrung : ∀ j, j < r → ∀ K : ℝ, 0 ≤ K →
      OscLe (levelBlock s aSeq β₀ Nc r (j + 1) F) K →
      OscLe (levelBlock s aSeq β₀ Nc r j F) (Θ j * K))
    (V V' : Link4D Nc → G) :
    pinnedBlock s aSeq β₀ Nc r F V - pinnedBlock s aSeq β₀ Nc r F V' ≤
      (Mx - m) * ∏ j ∈ Finset.range r, Θ j := by
  have hmM : 0 ≤ Mx - m := by
    have h0 := hrange (fun _ ↦ 1)
    linarith [h0.1, h0.2]
  have hfine : ∀ _ : Unit, OscLe (levelBlock s aSeq β₀ Nc r r F) (Mx - m) :=
    fun _ ↦ levelBlock_oscLe_of_range hs aSeq β₀ Nc r r hF hrange
  have h0 := levelBlock_oscLe_of_rungs (s := s) aSeq β₀ Nc r (fun _ ↦ Unit) (fun _ _ ↦ F) Θ hΘ
    hmM hfine (fun j hj K hK hch _ ↦ hrung j hj K hK (hch ())) ()
  have e1 := pinnedBlock_eq_levelBlock_zero hs aSeq β₀ Nc r hF V (fun _ ↦ 1)
  have e2 := pinnedBlock_eq_levelBlock_zero hs aSeq β₀ Nc r hF V' (fun _ ↦ 1)
  rw [e1, e2]
  exact h0 V (fun _ ↦ 1) V' (fun _ ↦ 1)

/-! ## Section 2. The two ladder bounds -/

/-- **THE TWO LADDER BOUNDS FROM CONTRACTIONS AT THE RUNGS AND THE LEVEL DIFFERENCES.** For a
    ladder of `r` rungs, a pyramid, a continuous function `ψ` with values in `[m, Mx]` and a
    continuous cutoff `χ` with values in `[0, 1]` of the configurations of a lattice `N₂` equal
    to the finest lattice of the ladder: if at every rung `j < r` a bound `K` of the
    oscillation of the level block of `ψ` at the level `j + 1` gives the bound `Θ j K` at the
    level `j`, and for every `k < r` the two ladder means of the cutoff times
    `exp (± (a / θ (k + 1)) (pyramid mean of the level difference k - its ladder's mean))` are
    at most `Mb (k + 1)`, with positive `θ 0, …, θ r` of sum one, then the two means of the
    cutoff times `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most
    `θ 0 exp ((|a| / θ 0) (Mx - m) ∏ Θ j) + Σ_{k < r} θ (k + 1) Mb (k + 1)`. -/
theorem two_ladder_bounds_of_rung_contractions_and_level_differences {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ χ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1) {m Mx : ℝ}
    (hrange : ∀ U, m ≤ ψ U ∧ ψ U ≤ Mx) (Θ : ℕ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j)
    (hrung : ∀ j, j < r → ∀ K : ℝ, 0 ≤ K →
      OscLe (levelBlock s aSeq β₀ (cube4 M) r (j + 1) (fun U ↦ ψ (castCfg h U))) K →
      OscLe (levelBlock s aSeq β₀ (cube4 M) r j (fun U ↦ ψ (castCfg h U))) (Θ j * K))
    (θ Mb : ℕ → ℝ) (hθ : ∀ i < r + 1, 0 < θ i) (hsum : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    (a : ℝ)
    (hpos : ∀ k < r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a / θ (k + 1) *
            (pyrMeanOfPair s aSeq β₀ M r R z
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k) tr -
              towerMeanOfPair s aSeq β₀ M r
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k)))) ≤ Mb (k + 1))
    (hneg : ∀ k < r, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a / θ (k + 1) *
            (pyrMeanOfPair s aSeq β₀ M r R z
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k) tr -
              towerMeanOfPair s aSeq β₀ M r
                (levelDiffOfPair s aSeq β₀ M r (fun U ↦ ψ (castCfg h U)) k)))) ≤ Mb (k + 1)) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        θ 0 * Real.exp (|a| / θ 0 * ((Mx - m) * ∏ j ∈ Finset.range r, Θ j)) +
          ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) ∧
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        θ 0 * Real.exp (|a| / θ 0 * ((Mx - m) * ∏ j ∈ Finset.range r, Θ j)) +
          ∑ k ∈ Finset.range r, θ (k + 1) * Mb (k + 1) :=
  two_ladder_bounds_of_pinnedBlock_osc_and_level_differences hs aSeq β₀ M r R z h hψ hχ hχ0 hχ1
    θ Mb hθ hsum
    (fun V V' ↦ pinnedBlock_sub_le_of_rung_contractions hs aSeq β₀ (cube4 M) r
      (hψ.comp (continuous_castCfg (G := G) h)) (fun U ↦ hrange (castCfg h U)) Θ hΘ hrung V V')
    a hpos hneg

end

end Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D
