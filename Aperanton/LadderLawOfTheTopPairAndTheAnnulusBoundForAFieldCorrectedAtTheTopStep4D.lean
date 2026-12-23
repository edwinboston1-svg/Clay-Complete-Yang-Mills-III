/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
/-!
# The ladder's law of the top pair, and the annulus bound for a field corrected at the top step

Namespace
`Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`iterTowerExpect4D`, `iterTowerBoltzmann4D`, `iterTowerBoltzmann4D_partition_eq`,
`towerHaar4D`, `ScaleTower4D` (root 845's ladder); `stapledBlockKer` (the kernel of a block
step, a product over the coarse links of densities of integral one);
`topStepPairOfTower`, `iterTowerExpect4D_topStep_bddMeasurable_eq` (root 911);
`iterTowerExpect4D_add_const_mul`, `integrable_iterTowerBoltzmann4D_mul` (root 890);
`towerToTrajHomeomorph`; `pyrMeanOfPair` (root 2206);
`annulusCondCentred_mgf_and_compl_of_pyramid_pairMean` (root 2275).

## What it proves

1. `oneRung_expect_eq_wilson_kernelMean`: the expectation of the ladder of ONE block step of a
   continuous function `Ψ` of the pair (coarse configuration, fine configuration) is Wilson's
   mean over the fine configuration `U` of `∫ V, stapledBlockKer U V * Ψ (V, U)`.
2. `ladder_topPair_eq_wilson_kernelMean`: THE LADDER'S LAW OF THE TOP PAIR. For a ladder of
   `r + 1` block steps and a continuous `Ψ` of the pair (configuration of the level `r`, finest
   configuration): the ladder's expectation of `Ψ (topStepPairOfTower r tr)` is Wilson's mean
   over the finest configuration `U` of the kernel mean
   `∫ V, stapledBlockKer G s (aSeq r) U V * Ψ (V, U)`.
3. `ladder_top_mul_topPair_eq_zero`: if that kernel mean is zero at every `U`, the ladder's
   expectation of `g (top) Ψ (top pair)` is zero for every continuous `g` of the finest
   configuration.
4. `towerFnOnPair`, `towerFnOnPair_apply`, `continuous_towerFnOnPair`: a function of the
   ladder's point read on the pair (coarsest field, trajectory) through the inverse of
   `towerToTrajHomeomorph`. `continuous_topStepPairOfTower`.
5. `topLaw_of_topPair_correction`: for a continuous `ψ'` of the finest configuration and a
   continuous `Ψ` of the top pair with kernel mean zero: against every continuous `g` of the
   finest configuration the ladder's expectation of `ψ' (top) + Ψ (top pair)` is that of
   `ψ' (top)`. This is the hypothesis `hΦtop` of root 2275 for the function
   `towerFnOnPair (ψ' (top) + Ψ (top pair))`.
6. `annulusCondCentred_mgf_and_compl_of_pyramid_topPairCorrection`: THE ANNULUS MEAN OF A FIELD
   CORRECTED AT THE TOP STEP. With `Ψ` as in 5: if the two ladder means of `χ (top)` times
   `exp (± a (pyrMeanOfPair R' (towerFnOnPair (ψ 0 (top) + Ψ (top pair))) - fieldMean ψ))` are
   at most `M₁`, then the soft event is measurable, the exponential moment of `a` times the
   annulus mean of `ψ` on it is at most `e (2 M₁ + 1)` and its complement weighs at most
   `R (a B + 1)` times the weight of `1 - χ`: the conclusion of
   `ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid` (root 892) word for word.

## The row

The kernel of the top step is, at every finest configuration, a product over the links of the
level below of densities of integral one. A function of the top pair of the form
`h (V, U) - (its kernel mean at U)` therefore has kernel mean zero; so has every sum of such
functions, one for each coarse link. The derivative of the logarithm of the fibre integral of
the top step in a dial that also moves the sharpness of the kernel is the fibre mean of the
plaquette sum plus such a sum (the link actions less their kernel means); 6 lets the two ladder
bounds of the moment clause be proved for the cell field plus that sum, and concludes for the
cell field.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the end
theorem, root 1594), through `hpyr_large` (roots 965, 966): 6 has the conclusion of root 892's
annulus statement, which `hpyr_large` is read through.

## The constant

No constant enters.

## The names it supplies

`oneRung_expect_eq_wilson_kernelMean`; `continuous_topStepPairOfTower`;
`ladder_topPair_eq_wilson_kernelMean`; `ladder_top_mul_topPair_eq_zero`; `towerFnOnPair`;
`towerFnOnPair_apply`; `continuous_towerFnOnPair`; `topLaw_of_topPair_correction`;
`annulusCondCentred_mgf_and_compl_of_pyramid_topPairCorrection`.
-/

set_option autoImplicit false

namespace Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D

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

noncomputable section

/-! ## Section 1. The one-rung ladder as Wilson's mean of the kernel mean -/

/-- **THE ONE-RUNG LADDER.** The expectation of the ladder of one block step of sharpness `a`,
    of a continuous function `Ψ` of the pair (coarse configuration, fine configuration), is
    Wilson's mean over the fine configuration `U` of the mean of `Ψ (·, U)` over the coarse
    configuration under the kernel of the step at `U`. -/
theorem oneRung_expect_eq_wilson_kernelMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {Ψ : ScaleTower4D G N 1 → ℝ} (hΨ : Continuous Ψ) :
    iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1 Ψ =
      ymExpect4D G s β₀ (scaleBox4D 1 N)
        (fun U ↦ ∫ V : Link4D N → G,
          stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V * Ψ (V, U)
            ∂(linkHaar4D G N)) := by
  unfold iterTowerExpect4D ymExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ a) β₀ N 1]
  congr 1
  have hprobV : IsProbabilityMeasure (linkHaar4D G N) := linkHaar4D_isProbabilityMeasure G N
  have hprobU : IsProbabilityMeasure (linkHaar4D G (scaleBox4D 1 N)) :=
    linkHaar4D_isProbabilityMeasure G (scaleBox4D 1 N)
  have hint : Integrable (fun p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) ↦
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 p * Ψ p)
      ((linkHaar4D G N).prod (linkHaar4D G (scaleBox4D 1 N))) :=
    integrable_iterTowerBoltzmann4D_mul G hs (fun _ ↦ a) β₀ N 1 hΨ
  have hswap := MeasureTheory.integral_prod_symm
    (fun p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) ↦
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 p * Ψ p) hint
  refine hswap.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_))
  have hstep : (∫ V : Link4D N → G,
        iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 (V, U) * Ψ (V, U) ∂(linkHaar4D G N)) =
      ∫ V : Link4D N → G, wilsonBoltzmann4D s β₀ U *
        (stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V * Ψ (V, U))
          ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    have e : iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 (V, U) =
        (1 * stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V) *
          wilsonBoltzmann4D s β₀ U := rfl
    change iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 (V, U) * Ψ (V, U) =
      wilsonBoltzmann4D s β₀ U *
        (stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V * Ψ (V, U))
    rw [e]
    ring
  exact hstep.trans (MeasureTheory.integral_const_mul _ _)

/-! ## Section 2. The ladder's law of the top pair -/

/-- The pair of the top step is a continuous function of the ladder's point. -/
theorem continuous_topStepPairOfTower
    (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) (r : ℕ) :
    Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦ topStepPairOfTower r tr) := by
  unfold topStepPairOfTower
  exact ((continuous_towerTopConfig r).comp continuous_fst).prodMk continuous_snd

/-- **THE LADDER'S LAW OF THE TOP PAIR.** For a ladder of `r + 1` block steps and a continuous
    function `Ψ` of the pair (configuration of the level `r`, finest configuration): the
    ladder's expectation of `Ψ` is Wilson's mean over the finest configuration `U` of the mean
    of `Ψ (·, U)` over the configuration of the level `r` under the kernel of the top step at
    `U`. -/
theorem ladder_topPair_eq_wilson_kernelMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ : ScaleTower4D G (scaleBox4D r Nc) 1 → ℝ} (hΨ : Continuous Ψ) :
    iterTowerExpect4D G s aSeq β₀ Nc (r + 1) (fun tr ↦ Ψ (topStepPairOfTower r tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ ∫ V : Link4D (scaleBox4D r Nc) → G,
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U V * Ψ (V, U) ∂(linkHaar4D G (scaleBox4D r Nc))) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
  have hb : ∀ p, |Ψ p| ≤ C := fun p ↦ by
    have h1 := hC p (Set.mem_univ p)
    rwa [Real.norm_eq_abs] at h1
  exact (iterTowerExpect4D_topStep_bddMeasurable_eq G hs aSeq β₀ Nc r hΨ.measurable hb).trans
    (oneRung_expect_eq_wilson_kernelMean G hs (aSeq r) β₀ (scaleBox4D r Nc) hΨ)

/-- **A FUNCTION OF THE TOP PAIR WITH KERNEL MEAN ZERO.** If the mean of `Ψ (·, U)` under the
    kernel of the top step is zero at every finest configuration `U`, then for every continuous
    `g` of the finest configuration the ladder's expectation of `g (top) Ψ (top pair)` is
    zero. -/
theorem ladder_top_mul_topPair_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {g : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hg : Continuous g)
    {Ψ : ScaleTower4D G (scaleBox4D r Nc) 1 → ℝ} (hΨ : Continuous Ψ)
    (hzero : ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G,
      ∫ V : Link4D (scaleBox4D r Nc) → G,
        stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) U V * Ψ (V, U) ∂(linkHaar4D G (scaleBox4D r Nc)) = 0) :
    iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ g (towerTopConfig (r + 1) tr) * Ψ (topStepPairOfTower r tr)) = 0 := by
  have hΨg : Continuous (fun p : ScaleTower4D G (scaleBox4D r Nc) 1 ↦ g p.2 * Ψ p) :=
    (hg.comp continuous_snd).mul hΨ
  have h1 := ladder_topPair_eq_wilson_kernelMean G hs aSeq β₀ Nc r hΨg
  have hfun : (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
        ∫ V : Link4D (scaleBox4D r Nc) → G,
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U V * (g U * Ψ (V, U)) ∂(linkHaar4D G (scaleBox4D r Nc))) =
      fun _ ↦ (0 : ℝ) := by
    funext U
    have e : (∫ V : Link4D (scaleBox4D r Nc) → G,
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U V * (g U * Ψ (V, U)) ∂(linkHaar4D G (scaleBox4D r Nc))) =
        ∫ V : Link4D (scaleBox4D r Nc) → G, g U *
          (stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U V * Ψ (V, U)) ∂(linkHaar4D G (scaleBox4D r Nc)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      change stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) U V * (g U * Ψ (V, U)) =
        g U * (stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) U V * Ψ (V, U))
      ring
    rw [e, MeasureTheory.integral_const_mul, hzero U, mul_zero]
  have h2 : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun _ ↦ (0 : ℝ)) = 0 := by
    unfold ymExpect4D
    have e0 : (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
        wilsonBoltzmann4D s β₀ U * (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      funext U
      exact mul_zero _
    rw [e0, MeasureTheory.integral_zero, zero_div]
  exact h1.trans ((congrArg (ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)) hfun).trans h2)

/-! ## Section 3. A function of the ladder's point read on the pair -/

/-- A function of the ladder's point, read on the pair (coarsest field, trajectory). -/
def towerFnOnPair (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) (r : ℕ)
    (F : ScaleTower4D G Nc r → ℝ) : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ :=
  fun q ↦ F ((towerToTrajHomeomorph G Nc r).symm q)

/-- The function read on the pair, at the pair of a point of the ladder, is the function at
    that point. -/
theorem towerFnOnPair_apply (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) (r : ℕ)
    (F : ScaleTower4D G Nc r → ℝ) (tr : ScaleTower4D G Nc r) :
    towerFnOnPair G Nc r F (towerToTrajHomeomorph G Nc r tr) = F tr := by
  unfold towerFnOnPair
  rw [Homeomorph.symm_apply_apply]

/-- The function read on the pair is continuous when the function of the ladder's point is. -/
theorem continuous_towerFnOnPair (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) (r : ℕ)
    {F : ScaleTower4D G Nc r → ℝ} (hF : Continuous F) :
    Continuous (towerFnOnPair G Nc r F) :=
  hF.comp (towerToTrajHomeomorph G Nc r).symm.continuous

/-- **THE TOP LAW OF A FIELD CORRECTED AT THE TOP STEP.** For a continuous `ψ'` of the finest
    configuration and a continuous `Ψ` of the top pair whose mean under the kernel of the top
    step is zero at every finest configuration: against every continuous `g` of the finest
    configuration, the ladder's expectation of `ψ' (top) + Ψ (top pair)` is that of
    `ψ' (top)`. -/
theorem topLaw_of_topPair_correction
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ψ' : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hψ' : Continuous ψ')
    {Ψ : ScaleTower4D G (scaleBox4D r Nc) 1 → ℝ} (hΨ : Continuous Ψ)
    (hzero : ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G,
      ∫ V : Link4D (scaleBox4D r Nc) → G,
        stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) U V * Ψ (V, U) ∂(linkHaar4D G (scaleBox4D r Nc)) = 0)
    {g : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hg : Continuous g) :
    iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ g (towerTopConfig (r + 1) tr) *
          towerFnOnPair G Nc (r + 1)
            (fun tr' ↦ ψ' (towerTopConfig (r + 1) tr') + Ψ (topStepPairOfTower r tr'))
            (towerToTrajHomeomorph G Nc (r + 1) tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ g (towerTopConfig (r + 1) tr) * ψ' (towerTopConfig (r + 1) tr)) := by
  have htopc : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦ towerTopConfig (r + 1) tr) :=
    continuous_towerTopConfig (r + 1)
  have hA : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      g (towerTopConfig (r + 1) tr) * ψ' (towerTopConfig (r + 1) tr)) :=
    (hg.comp htopc).mul (hψ'.comp htopc)
  have hB : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      g (towerTopConfig (r + 1) tr) * Ψ (topStepPairOfTower r tr)) :=
    (hg.comp htopc).mul (hΨ.comp (continuous_topStepPairOfTower G Nc r))
  have hfun : (fun tr : ScaleTower4D G Nc (r + 1) ↦ g (towerTopConfig (r + 1) tr) *
        towerFnOnPair G Nc (r + 1)
          (fun tr' ↦ ψ' (towerTopConfig (r + 1) tr') + Ψ (topStepPairOfTower r tr'))
          (towerToTrajHomeomorph G Nc (r + 1) tr)) =
      fun tr ↦ g (towerTopConfig (r + 1) tr) * ψ' (towerTopConfig (r + 1) tr) +
        1 * (g (towerTopConfig (r + 1) tr) * Ψ (topStepPairOfTower r tr)) := by
    funext tr
    rw [towerFnOnPair_apply]
    ring
  rw [hfun, iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc (r + 1) hA hB 1,
    ladder_top_mul_topPair_eq_zero G hs aSeq β₀ Nc r hg hΨ hzero, mul_zero, add_zero]

/-! ## Section 4. The annulus mean of a field corrected at the top step -/

/-- **THE ANNULUS MEAN FROM THE LADDER MEANS OF A FIELD CORRECTED AT THE TOP STEP.** `Ψ` a
    continuous function of the top pair whose mean under the kernel of the top step is zero at
    every finest configuration. If the ladder's `χ`-weighted exponential moments of `a` times
    and of `-a` times the centred pyramid mean of `ψ 0 (top) + Ψ (top pair)` are at most `M₁`,
    the exponential moment of `a` times the annulus mean of `ψ` on the soft event is at most
    `e (2 M₁ + 1)` and the complement of the event weighs at most `R (a B + 1)` times the
    weight of `1 - χ`. -/
theorem annulusCondCentred_mgf_and_compl_of_pyramid_topPairCorrection
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {a B M₁ : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    {Ψ : ScaleTower4D G (scaleBox4D r (cube4 M)) 1 → ℝ} (hΨ : Continuous Ψ)
    (hzero : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      ∫ V : Link4D (scaleBox4D r (cube4 M)) → G,
        stapledBlockKer G (Nf := scaleBox4D (r + 1) (cube4 M)) (Nc := scaleBox4D r (cube4 M))
          s (aSeq r) U V * Ψ (V, U) ∂(linkHaar4D G (scaleBox4D r (cube4 M))) = 0)
    (hpyr_pos : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
            (towerFnOnPair G (cube4 M) (r + 1)
              (fun tr' ↦ ψ 0 (castCfg h (towerTopConfig (r + 1) tr')) +
                Ψ (topStepPairOfTower r tr'))) tr -
            fieldMean s β₀ (cube4 M') ψ))) ≤ M₁)
    (hpyr_neg : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrMeanOfPair s aSeq β₀ M (r + 1) R' 0
            (towerFnOnPair G (cube4 M) (r + 1)
              (fun tr' ↦ ψ 0 (castCfg h (towerTopConfig (r + 1) tr')) +
                Ψ (topStepPairOfTower r tr'))) tr -
            fieldMean s β₀ (cube4 M') ψ))) ≤ M₁) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * M₁ + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  have hcast : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have hψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ψ 0 (castCfg h U)) := hψ.comp hcast
  have htopc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      towerTopConfig (r + 1) tr) := continuous_towerTopConfig (r + 1)
  have hF : Continuous (fun tr' : ScaleTower4D G (cube4 M) (r + 1) ↦
      ψ 0 (castCfg h (towerTopConfig (r + 1) tr')) + Ψ (topStepPairOfTower r tr')) :=
    (hψc.comp htopc).add (hΨ.comp (continuous_topStepPairOfTower G (cube4 M) r))
  exact annulusCondCentred_mgf_and_compl_of_pyramid_pairMean G hs aSeq β₀ h hR hρ hψ ha hB hχ
    hχ0 hχ1 hχ_ext (continuous_towerFnOnPair G (cube4 M) (r + 1) hF)
    (fun g hg ↦ topLaw_of_topPair_correction G hs aSeq β₀ (cube4 M) r
      (ψ' := fun U ↦ ψ 0 (castCfg h U)) hψc hΨ hzero hg)
    hpyr_pos hpyr_neg

end

end Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D
