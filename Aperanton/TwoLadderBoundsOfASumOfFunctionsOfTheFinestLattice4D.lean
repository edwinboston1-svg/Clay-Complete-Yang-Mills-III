/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
/-!
# The two ladder bounds of a sum of functions of the finest lattice

Namespace `Aperanton.TwoLadderBoundsOfASumOfFunctionsOfTheFinestLattice4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`pyrMeanOfPair`, `towerMeanOfPair`, `two_ladder_bounds_of_decomposition` (root 2206);
`pyrCondExpect_eq_trajCondExpect` (root 893); `towerToTrajHomeomorph_bot_top_and_boltzmann_eq`
(root 852); `iterTowerExpect4D_topConfig_eq_ymExpect4D`, `continuous_trajTopConfig_joint`
(root 890); `ymExpect4D_castCfg`, `continuous_castCfg` (root 892).

## What it proves

1. `pyrMeanOfPair_top_eq`: the pyramid's mean of a function of the finest configuration, read
   through the transport to a lattice equal to the finest one, is the pyramid's conditional
   mean `pyrCondExpect`. `towerMeanOfPair_top_eq`: its ladder's mean is Wilson's mean on that
   lattice.
2. `two_ladder_bounds_of_sum`: THE TWO LADDER BOUNDS OF A SUM. If a continuous function `ψ` of
   the configurations of the lattice is a constant plus the sum of continuous functions
   `zf 0, …, zf (N - 1)`, and for every `i` the two ladder means of the cutoff times
   `exp (± (a / θ i) (pyramid mean of zf i - Wilson's mean of zf i))` are at most `Mb i`, with
   positive `θ i` of sum one and a continuous cutoff `χ ≥ 0`, then the two means of the cutoff
   times `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most `Σ θ i Mb i`.

## The field it works towards

`hpyr_large` of `coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements` (root 966)
and of `bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid` (root 965). Its
hypotheses and its conclusion have one shape, the two ladder means of `hpyr_large` for a
function of the finest lattice: the statement for the cell field follows from the same
statement for the parts of a decomposition of the cell field (the block sum of its coarsest
cell over the number of its cells, and the differences of the block means at consecutive
scales), each at the parameter `a / θ i`; each part is then a function to which roots 2213 and
2215 apply. Wilson's weight enters through `iterTowerExpect4D`, `pyrCondExpect` and
`ymExpect4D` at every continuous `s` and every coupling.

## The constant at the values its hypotheses force

The bound `Σ θ i Mb i` is a mean of the `Mb i`; the part `i` is asked at the parameter
`a / θ i`. No number of the lattice enters.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness
sequence, coupling, ladder and pyramid; every number of parts.
-/

set_option autoImplicit false

namespace Aperanton.TwoLadderBoundsOfASumOfFunctionsOfTheFinestLattice4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The pyramid's mean and the ladder's mean of a function of the finest lattice -/

omit [T2Space G] [SecondCountableTopology G] in
/-- The pyramid's mean of a function of the finest configuration, read through the transport
    to a lattice equal to the finest one, is the pyramid's conditional mean. -/
theorem pyrMeanOfPair_top_eq {s : G → ℝ} (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) {N₂ : Fin 4 → ℕ} (h : scaleBox4D r (cube4 M) = N₂)
    (zf : (Link4D N₂ → G) → ℝ) (tr : ScaleTower4D G (cube4 M) r) :
    pyrMeanOfPair s aSeq β₀ M r R z (fun p ↦ zf (castCfg h (trajTopConfig p.1 p.2))) tr =
      pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ zf (castCfg h U)) (towerBotConfig r tr)
        (towerToTrajHomeomorph G (cube4 M) r tr).2 := by
  have hid := towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r
  unfold pyrMeanOfPair
  rw [pyrCondExpect_eq_trajCondExpect, ← (hid tr).1]

/-- The ladder's mean of a continuous function of the finest configuration, read through the
    transport to a lattice equal to the finest one, is Wilson's mean on that lattice. -/
theorem towerMeanOfPair_top_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r : ℕ) [NeZero M] {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)]
    (h : scaleBox4D r (cube4 M) = N₂) {zf : (Link4D N₂ → G) → ℝ} (hz : Continuous zf) :
    towerMeanOfPair s aSeq β₀ M r (fun p ↦ zf (castCfg h (trajTopConfig p.1 p.2))) =
      ymExpect4D G s β₀ N₂ zf := by
  have hid := towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r
  have hc := continuous_castCfg (G := G) h
  unfold towerMeanOfPair
  have hfun : (fun tr : ScaleTower4D G (cube4 M) r ↦
      (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
        zf (castCfg h (trajTopConfig p.1 p.2))) (towerToTrajHomeomorph G (cube4 M) r tr)) =
      fun tr ↦ (fun U : Link4D (scaleBox4D r (cube4 M)) → G ↦ zf (castCfg h U))
        (towerTopConfig r tr) := by
    funext tr
    change zf (castCfg h (trajTopConfig (towerToTrajHomeomorph G (cube4 M) r tr).1
      (towerToTrajHomeomorph G (cube4 M) r tr).2)) = zf (castCfg h (towerTopConfig r tr))
    rw [(hid tr).2.1]
  rw [hfun]
  exact (iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) r
    (F := fun U ↦ zf (castCfg h U)) (hz.comp hc)).trans (ymExpect4D_castCfg G s β₀ h zf)

/-! ## Section 2. The two ladder bounds of a sum of functions of the finest lattice -/

/-- **THE TWO LADDER BOUNDS OF A SUM.** For a ladder, a pyramid and a continuous cutoff
    `χ ≥ 0` of the configurations of a lattice `N₂` equal to the finest lattice of the ladder:
    if a continuous function `ψ` of the configurations of `N₂` is a constant plus the sum of
    continuous functions `zf 0, …, zf (N - 1)`, and for every `i` the two ladder means of the
    cutoff times `exp (± (a / θ i) (pyramid mean of zf i - Wilson's mean of zf i))` are at most
    `Mb i`, with positive `θ i` of sum one, then the two means of the cutoff times
    `exp (± a (pyramid mean of ψ - Wilson's mean of ψ))` are at most `Σ θ i Mb i`. -/
theorem two_ladder_bounds_of_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₂ μ)] (h : scaleBox4D r (cube4 M) = N₂)
    {ψ χ : (Link4D N₂ → G) → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (N : ℕ) (θ Mb : ℕ → ℝ) (K : ℝ)
    (zf : ℕ → (Link4D N₂ → G) → ℝ) (hz : ∀ i < N, Continuous (zf i))
    (hθ : ∀ i < N, 0 < θ i) (hsum : ∑ i ∈ Finset.range N, θ i = 1)
    (hdec : ∀ U : Link4D N₂ → G, ψ U = K + ∑ i ∈ Finset.range N, zf i U)
    (a : ℝ)
    (hpos : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a / θ i *
            (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ zf i (castCfg h U))
                (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ (zf i)))) ≤ Mb i)
    (hneg : ∀ i < N, iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a / θ i *
            (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ zf i (castCfg h U))
                (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ (zf i)))) ≤ Mb i) :
    iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        ∑ i ∈ Finset.range N, θ i * Mb i ∧
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
        (fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ ψ (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
              ymExpect4D G s β₀ N₂ ψ))) ≤
        ∑ i ∈ Finset.range N, θ i * Mb i := by
  have hc := continuous_castCfg (G := G) h
  have hZ : ∀ i < N, Continuous (fun p : (Link4D (cube4 M) → G) ×
      (TrajLink4D (cube4 M) r → G) ↦ zf i (castCfg h (trajTopConfig p.1 p.2))) :=
    fun i hi ↦ (hz i hi).comp (hc.comp (continuous_trajTopConfig_joint G (cube4 M) r))
  have hrw : ∀ (i : ℕ), i < N → ∀ t : ℝ,
      (fun tr : ScaleTower4D G (cube4 M) r ↦ χ (castCfg h (towerTopConfig r tr)) *
        Real.exp (t * (pyrMeanOfPair s aSeq β₀ M r R z
            (fun p ↦ zf i (castCfg h (trajTopConfig p.1 p.2))) tr -
          towerMeanOfPair s aSeq β₀ M r
            (fun p ↦ zf i (castCfg h (trajTopConfig p.1 p.2)))))) =
      fun tr ↦ χ (castCfg h (towerTopConfig r tr)) *
        Real.exp (t * (pyrCondExpect G s aSeq β₀ M r R z (fun U ↦ zf i (castCfg h U))
            (towerBotConfig r tr) (towerToTrajHomeomorph G (cube4 M) r tr).2 -
          ymExpect4D G s β₀ N₂ (zf i))) := by
    intro i hi t
    funext tr
    rw [pyrMeanOfPair_top_eq aSeq β₀ M r R z h (zf i) tr,
      towerMeanOfPair_top_eq hs aSeq β₀ M r h (hz i hi)]
  exact two_ladder_bounds_of_decomposition hs aSeq β₀ M r R z h hψ hχ hχ0 N θ Mb K
    (fun i p ↦ zf i (castCfg h (trajTopConfig p.1 p.2))) hZ hθ hsum
    (fun p ↦ hdec (castCfg h (trajTopConfig p.1 p.2))) a
    (fun i hi ↦ by
      rw [hrw i hi (a / θ i)]
      exact hpos i hi)
    (fun i hi ↦ by
      rw [hrw i hi (-a / θ i)]
      exact hneg i hi)

end

end Aperanton.TwoLadderBoundsOfASumOfFunctionsOfTheFinestLattice4D
