/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FadingOfTheVarianceOfAMeanThroughAChainOfBlocksOfABoxWithAnyCouplings4D
import Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D

/-!
# The relative mixing of a block step across a ring of blocks, for any couplings of the weight

Namespace `Aperanton.RelativeMixingAcrossARingOfBlocksWithAnyCouplings4D`.

## What it binds

`Γ` and `Λ_i` are two disjoint sets of blocks of the coarse lattice: a ring and its inside.
`insideOf hNf Λ U`, `outsideOf hNf Λ U`: the links of the field `U` inside and outside the blocks of
`Λ`, off the trees of the blocks, in the tree gauge (`treeGaugeFixedNonTree`). `IsCutoff`: a
measurable function with values in `[0, 1]`. `ringCutoff`: the indicator of the chart set of the
links of `Γ` times a cutoff `χ_in` of the links inside and a cutoff `χ_out` of the links outside.
`chartMass`: the integral of `exp` of minus the chart potential of the step (`stepChartPot`, root
2591) over the box of the chart coordinates of the links of `Γ`, at given links outside `Γ`.
`RelativeW` (root 2624): the relative mixing of a mean over a set of links at any fine weight.

## What it proves

1. FROM A FOUR-POINT INEQUALITY OF THE CHART TO THE RELATIVE MIXING (`relativeW_of_fourPoint`):
   for any two disjoint sets of blocks and any two cutoffs, if
   `Z(i, o) Z(i', o') ≤ exp c Z(i, o') Z(i', o)` for the chart integrals `Z` at all links `i`, `i'`
   inside and `o`, `o'` outside at which the cutoffs are positive (`ChartFourPoint`), and the mean
   of the cutoff over the links of a set `Λ₁` is at least `1 - q ≥ exp (-η)` at every
   configuration of the others, then the step has the relative mixing with the number `c + η`
   between the functions of the links in `Λ_F ⊆ Λ_i` and the links off the set `T`.
2. THE FOUR-POINT INEQUALITY FROM THE COUPLINGS (`chartFourPoint_of_ringData`): with the data
   `RingData` of the chart potential (a chain of `n` sets of chart coordinates from the inside to
   the outside of the ring; the modulus `κ`; the coupling `ℓ` of each set to its outside and `τ`
   across one set; the constants `Λg`, `lg` of a change inside and `Λh`, `lh` of a change outside;
   the bound `M` of the mixed difference) it holds with
   `c = M + (lg Λh + lh Λg + √(θ ^ n + 2 (τ / κ)²) Λg Λh) / κ`, `θ = 2 ℓ² / (κ² + 2 ℓ²)`.
3. BOTH TOGETHER (`relativeW_of_ringData`).

## The proof

The integral of kernel times weight times cutoff over the links of `Γ` factors into the two cutoffs
at the pieces inside and outside and one constant times the chart integral
(`regTreeGaugeIntegral_ringCutoff_eq`), because the links of a glued field in the tree gauge are its
pieces (`insideOf_glue`, `outsideOf_glue`). Where a cutoff vanishes both sides of the inequality are
zero. The passage to every larger set of links and the price of the cutoff are statement (2) of root
2599 and statements (2), (3) of root 2616. The four-point inequality is `fourPoint_integrals_le` of
root 2846.

## The row

Roots 2599, 2616 and 2624 hold the relative mixing for a concentric annulus whose shells are the
layers, with collars two blocks thick and couplings that fall like `γ ^ k` along the shells; the
number of shells for one halving of the exponent is a multiple of `expLayerMacroStep`. Here the ring
is any set of blocks, the cutoffs are any measurable functions of the links inside and outside, so
that the clean collars can have any thickness, and the couplings enter through the two numbers `ℓ`
and `τ` of a chain of sets of any widths.

## The constants at the values the hypotheses force

For the weight of a level of sharpness `κ` with second derivatives at most `C κ (1 + d) ^ (-s)` at
the distance `d` and sets of the width `m`: `ℓ` is a multiple of `κ`, `τ / κ` at most a multiple of
`m ^ (4 - s)`, `Λg`, `Λh` at most `κ` times a power of the side of the ring; with `s = 20`,
`m = κ ^ (1 / 10)` and `n` a multiple of `log κ` the root of the share is of the order
`κ ^ (-8 / 5)`, so the number `c - M` is at most `κ ^ (-3 / 5)` times a power of the side of the
ring. AGAINST THE QUANTITY IT STANDS BESIDE: the relative error is `exp (± (c + η)) - 1`.

## The controls

With `χ_in = χ_out = 1` and a weight that does not couple the ring to its outside, `Λh = lh = 0`,
`M = 0` and `c = 0`. The forged claim leaves the price `η` of the cutoff out of the number of the
relative mixing.

## The field it works towards

The hypothesis of the chain of regions of root 2738 on one region, and the hypothesis `KerMixing` of
the moments of the annulus mean for a ladder with any link kernel (`kerMixing_of_relativeW` reads a
relative mixing at the sharpness zero for the weight that holds the kernel): the first clause of
the statement on annulus orders (root 2371), the second premise of the end theorem of SU(2) (root
2769).

## The names it supplies

`insideOf`; `outsideOf`; `measurable_insideOf`; `measurable_outsideOf`; `insideOf_gauge`;
`outsideOf_gauge`; `insideOf_glue`; `outsideOf_glue`; `IsCutoff`; `ringCutoff`;
`isCutoff_ringCutoff`; `ringCutoff_gauge`; `chartMass`; `continuous_chartPot`;
`regTreeGaugeIntegral_chartSet_eq`; `setIntegral_weight_pos`; `setIntegral_weight_mul_eq`;
`regTreeGaugeIntegral_ringCutoff_eq`; `cutoff_products_le`; `ChartFourPoint`;
`relativeW_of_fourPoint`; `RingData`; `chartFourPoint_of_ringData`; `relativeW_of_ringData`.

## The domain of the statements

Every compact connected simple Lie group in the frame of the library, every pair of lattices with
`Nf = 2 Nc`, every sharpness of the stapled kernel (zero included, for a weight that holds another
kernel), every continuous positive fine weight that is invariant under the gauge transformations
inside the blocks.
-/

set_option autoImplicit false

namespace Aperanton.RelativeMixingAcrossARingOfBlocksWithAnyCouplings4D

noncomputable section

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.ChartFormOfARegionalConditionalMeanForAnyPositiveFineWeight4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.AnnulusChartMeanRatioAtTwoExteriorsForAnyPositiveFineWeight4D
open Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D
open Aperanton.QuotientOfTwoPickupsOfAnAnnulusAtTwoExteriorsAndTwoCoarseFields4D
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral
  stepSetPartition_pos stepSetCondExpect_eq_div)
open Aperanton.RegionalFourPointInnerSideStep4D (regTreeGaugeIntegral regGlueOut
  regGlueOut_of_mem regGlueOut_of_notMem)
open Aperanton.RegionalChartIntegralAtFixedExterior4D (regTreeGauge_chartEvent_numerator_eq)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D (wOnGroup
  stepSetCondExpectW stepSetCondExpectW_eq_div stepChartPot stepChartPot_eq)
open Aperanton.PyramidFinestSliceIntegratedWeight4D (stepSetPartition)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect patchLinks)
open Aperanton.TwoSidedRatioOfTheMeanOverASetOfLinksAcrossACleanAnnulusAtAnyFineWeight4D
  (stepSetCondExpectW_two_sided_of_mixed_cutoff)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpect_zero_weight_pos stepSetCondExpectW_nonneg)
open Aperanton.MixedDifferenceOfTheWeightOfAStepAcrossACleanAnnulusAtAnyFineWeight4D
  (stepSetCondExpectW_cutoff_removal stepSetCondExpectW_two_sided_of_cutoff_ratio_and_set_cost
  readsTreeGaugeOn_patchLinks_regNonTree)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D (patchNonTree_apply_notMem)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.FadingAcrossBlocksOfABoxWithAnyCouplings4D (SetChain FallsOn covAcross
  covAcross_nonneg fourPoint_integrals_le)

section Ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-! ## Section 1. The links inside and outside a region, and cutoffs that read them -/

/-- The links of a region off the trees of its blocks, in the tree gauge. -/
def insideOf (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    NonTreeIn4D Nc Nf hNf Λ → G := fun u ↦ treeGaugeFixedNonTree hNf U u.1

/-- The links outside a region off the trees of their blocks, in the tree gauge. -/
def outsideOf (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    NonTreeOut4D Nc Nf hNf Λ → G := fun v ↦ treeGaugeFixedNonTree hNf U v.1

omit [CompactSpace G] [T2Space G] in
theorem measurable_insideOf (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Measurable (insideOf (G := G) hNf Λ) :=
  Measurable.of_eval fun u ↦
    ((continuous_apply u.1).comp (treeGaugeFixedNonTree_props G hNf).1).measurable

omit [CompactSpace G] [T2Space G] in
theorem measurable_outsideOf (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Measurable (outsideOf (G := G) hNf Λ) :=
  Measurable.of_eval fun u ↦
    ((continuous_apply u.1).comp (treeGaugeFixedNonTree_props G hNf).1).measurable

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem insideOf_gauge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {g : Site4D Nf → G} (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) :
    insideOf hNf Λ (gaugeTransform4D g U) = insideOf hNf Λ U :=
  funext fun u ↦ congrFun ((treeGaugeFixedNonTree_props G hNf).2.1 g hg U) u.1

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem outsideOf_gauge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {g : Site4D Nf → G} (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) :
    outsideOf hNf Λ (gaugeTransform4D g U) = outsideOf hNf Λ U :=
  funext fun u ↦ congrFun ((treeGaugeFixedNonTree_props G hNf).2.1 g hg U) u.1

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The links inside `Λ_i` of the field glued from three pieces are the piece inside `Λ_i`. -/
theorem insideOf_glue (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)}
    (hd : Disjoint Γ Λ_i) (W : NonTreeIn4D Nc Nf hNf Γ → G)
    (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) :
    insideOf hNf Λ_i (extendTreeOne (patchNonTree hNf Γ W (regGlueOut hNf Γ Λ_i W_i W_o))) =
      W_i := by
  funext u
  have h : fineBlock4D hNf u.1.1.1 ∉ Γ := Finset.disjoint_right.mp hd u.2
  exact (congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) u.1).trans
    ((patchNonTree_apply_notMem hNf Γ W _ h).trans
      (regGlueOut_of_mem hNf Γ Λ_i W_i W_o ⟨u.1, h⟩ u.2))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The links outside of the field glued from three pieces are the outer piece. -/
theorem outsideOf_glue (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (W : NonTreeIn4D Nc Nf hNf Γ → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) :
    outsideOf hNf (Γ ∪ Λ_i)
      (extendTreeOne (patchNonTree hNf Γ W (regGlueOut hNf Γ Λ_i W_i W_o))) = W_o := by
  funext v
  have h : fineBlock4D hNf v.1.1.1 ∉ Γ := fun h' ↦ v.2 (Finset.mem_union_left _ h')
  have hi : fineBlock4D hNf v.1.1.1 ∉ Λ_i := fun h' ↦ v.2 (Finset.mem_union_right _ h')
  exact (congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) v.1).trans
    ((patchNonTree_apply_notMem hNf Γ W _ h).trans
      (regGlueOut_of_notMem hNf Γ Λ_i W_i W_o ⟨v.1, h⟩ hi))

/-- A measurable cutoff. -/
structure IsCutoff {X : Type*} [MeasurableSpace X] (χ : X → ℝ) : Prop where
  meas : Measurable χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1

/-- **THE CUTOFF OF A RING OF BLOCKS**: the indicator of the chart set of the links of `Γ`, times
    a cutoff that reads the links inside, times a cutoff that reads the links outside. -/
def ringCutoff (L : IsCompactConnectedSimpleLieGroup G) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Γ Λ_i : Finset (Site4D Nc)) (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) (r : ℝ)
    (χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ)
    (χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ) (U : Link4D Nf → G) : ℝ :=
  (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ)) U *
    χ_in (insideOf hNf Λ_i U) * χ_out (outsideOf hNf (Γ ∪ Λ_i) U)

theorem isCutoff_ringCutoff (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ} (hin : IsCutoff χ_in)
    (hout : IsCutoff χ_out) : IsCutoff (ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out) := by
  have h1 : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg r) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ 0 0 W_bg hr_pos hr_lt).1
  have h0 : ∀ U : Link4D Nf → G,
      0 ≤ (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  have h2 : ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := fun U ↦ by
    by_cases h : U ∈ regNonTreeChartEvent4D L hNf Γ W_bg r
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le_one
  refine ⟨?_, fun U ↦ mul_nonneg (mul_nonneg (h0 U) (hin.nonneg _)) (hout.nonneg _), fun U ↦ ?_⟩
  · exact ((measurable_const.indicator h1).mul (hin.meas.comp (measurable_insideOf hNf Λ_i))).mul
      (hout.meas.comp (measurable_outsideOf hNf (Γ ∪ Λ_i)))
  · exact (mul_le_of_le_one_right (mul_nonneg (h0 U) (hin.nonneg _)) (hout.le_one _)).trans
      ((mul_le_of_le_one_right (h0 U) (hin.le_one _)).trans (h2 U))

theorem ringCutoff_gauge (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) (r : ℝ) (χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ)
    (χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ) {g : Site4D Nf → G}
    (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) :
    ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out (gaugeTransform4D g U) =
      ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U := by
  have hiff : gaugeTransform4D g U ∈ regNonTreeChartEvent4D L hNf Γ W_bg r ↔
      U ∈ regNonTreeChartEvent4D L hNf Γ W_bg r := by
    have htg : treeGaugeFixedNonTree hNf (gaugeTransform4D g U) =
        treeGaugeFixedNonTree hNf U := (treeGaugeFixedNonTree_props G hNf).2.1 g hg U
    unfold regNonTreeChartEvent4D
    change (∀ u : NonTreeIn4D Nc Nf hNf Γ, _) ↔ ∀ u : NonTreeIn4D Nc Nf hNf Γ, _
    simp only [htg]
  have hind : (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ))
      (gaugeTransform4D g U) =
      (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ)) U := by
    by_cases h : U ∈ regNonTreeChartEvent4D L hNf Γ W_bg r
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem fun hm ↦ h (hiff.mp hm), Set.indicator_of_notMem h]
  unfold ringCutoff
  rw [hind, insideOf_gauge hNf Λ_i hg U, outsideOf_gauge hNf (Γ ∪ Λ_i) hg U]

/-! ## Section 2. The integral of a step over the chart set of a region -/

/-- **THE INTEGRAL OF A STEP OVER THE CHART OF A REGION**: of `exp` of minus the chart potential
    of the step at a fine weight, over the box of the chart coordinates of the links of `Γ`, at
    given links outside `Γ`. -/
def chartMass (L : IsCompactConnectedSimpleLieGroup G) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Γ : Finset (Site4D Nc)) (a : ℝ) (W_H : (Link4D Nf → carrierRange L) → ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) (Vc : Link4D Nc → G) (r : ℝ)
    (W : NonTreeOut4D Nc Nf hNf Γ → G) : ℝ :=
  boxIterIntegral (regBlockFibreDim L hNf Γ) (-r) r fun x ↦
    Real.exp (-stepChartPot L hNf Γ a W_H W_bg W Vc x)

theorem continuous_chartPot (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ : Finset (Site4D Nc)) (a : ℝ)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H) (hW0 : ∀ U, 0 < W_H U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W : NonTreeOut4D Nc Nf hNf Γ → G) (Vc : Link4D Nc → G) :
    Continuous (stepChartPot L hNf Γ a W_H W_bg W Vc) := by
  have hgc : Continuous (fun x : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
        (embedRegChartVec L hNf Γ x)) :=
    (continuous_blockFibreGroupField_chart L Nc Nf _).comp (embedRegChartVec_laws L hNf Γ).1
  obtain ⟨_, _, hprops, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ a 0 W_bg hr_pos hr_lt
  have heq : stepChartPot L hNf Γ a W_H W_bg W Vc =
      fun x ↦ regStapledChartNegLogDensity L hNf Γ a 0 W_bg W Vc x -
        Real.log (W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
          (embedRegChartVec L hNf Γ x))) :=
    funext fun x ↦ stepChartPot_eq L hNf Γ a W_H W_bg W Vc x
  rw [heq]
  exact (hprops W Vc).2.sub ((hW.comp hgc).log fun x ↦ (hW0 _).ne')

/-- The integral of kernel times fine weight over the chart set of `Γ`, at given links outside, is
    one constant times the integral of the chart. -/
theorem regTreeGaugeIntegral_chartSet_eq (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ : Finset (Site4D Nc)) (a : ℝ)
    {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H) (hW0 : ∀ U, 0 < W_H U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W : NonTreeOut4D Nc Nf hNf Γ → G) (Vc : Link4D Nc → G) :
    regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
        (fun U ↦ wOnGroup L W_H U *
          (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ)) U) Vc W =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Γ) *
        chartMass L hNf Γ a W_H W_bg Vc r W := by
  have h := regTreeGauge_chartEvent_numerator_eq L hNf Γ a 0 W_bg hr_pos hr_lt W Vc
    (Ψ := W_H) hW
  have hfun : (fun x_Γ : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦
        W_H (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg W))
          (embedRegChartVec L hNf Γ x_Γ)) *
        Real.exp (-regStapledChartNegLogDensity L hNf Γ a 0 W_bg W Vc x_Γ)) =
      fun x_Γ ↦ Real.exp (-stepChartPot L hNf Γ a W_H W_bg W Vc x_Γ) := by
    funext x_Γ
    rw [stepChartPot_eq, neg_sub, Real.exp_sub, Real.exp_log (hW0 _), Real.exp_neg,
      div_eq_mul_inv]
  rw [hfun] at h
  have hind : (fun U : Link4D Nf → G ↦ wOnGroup L W_H U *
        (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator (fun _ ↦ (1 : ℝ)) U) =
      fun U ↦ (regNonTreeChartEvent4D L hNf Γ W_bg r).indicator
        (fun U ↦ W_H (fun ℓ ↦ carrierOnto L (U ℓ))) U := by
    funext U
    by_cases hm : U ∈ regNonTreeChartEvent4D L hNf Γ W_bg r
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, mul_one]
      rfl
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  rw [hind]
  exact h

/-! ## Section 3. The relative mixing across a ring from the four-point inequality of its chart -/

/-- The integral of a continuous positive weight over the links of a set is positive. -/
theorem setIntegral_weight_pos {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U := by
  have h := stepSetCondExpect_zero_weight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos S Vc U
  rw [stepSetCondExpect_eq_div] at h
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a 0 S Vc U
  have e1 : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U /
          stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U *
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a 0 S Vc U :=
    (div_mul_cancel₀ _ hZ.ne').symm
  rw [e1]
  exact mul_pos h hZ

/-- The integral of the weight times a function is the mean of the function times the integral of
    the weight. -/
theorem setIntegral_weight_mul_eq {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (f : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S (fun U' ↦ W U' * f U') Vc U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f Vc U *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a 0 S W Vc U := by
  rw [stepSetCondExpectW_eq_div G hs a W S f Vc U,
    div_mul_cancel₀ _ (setIntegral_weight_pos hs a hW hWpos S Vc U).ne']

/-- With the cutoff of a ring the integral over the links of `Γ` is the two cutoffs at the pieces
    inside and outside times the integral of the chart. -/
theorem regTreeGaugeIntegral_ringCutoff_eq (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)} (hd : Disjoint Γ Λ_i)
    (a : ℝ) {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U) (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) (Vc : Link4D Nc → G)
    (χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ)
    (χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ)
    (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) :
    regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
        (fun U ↦ wOnGroup L W_H U * ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U) Vc
        (regGlueOut hNf Γ Λ_i W_i W_o) =
      χ_in W_i * χ_out W_o * ((haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Γ) *
        chartMass L hNf Γ a W_H W_bg Vc r (regGlueOut hNf Γ Λ_i W_i W_o)) := by
  rw [← regTreeGaugeIntegral_chartSet_eq L hNf Γ a hW hW0 W_bg hr_pos hr_lt]
  unfold regTreeGaugeIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W_Γ ↦ ?_)
  simp only [ringCutoff]
  rw [insideOf_glue hNf hd, outsideOf_glue hNf]
  ring

/-- Four products with cutoffs: the inequality is asked where the four cutoffs are positive. -/
theorem cutoff_products_le {i i' o o' K A B C D e : ℝ} (hK : 0 ≤ K) (hi : 0 ≤ i) (hi' : 0 ≤ i')
    (ho : 0 ≤ o) (ho' : 0 ≤ o')
    (h : 0 < i → 0 < i' → 0 < o → 0 < o' → A * B ≤ e * (C * D)) :
    i * o * (K * A) * (i' * o' * (K * B)) ≤ e * (i * o' * (K * C) * (i' * o * (K * D))) := by
  rcases hi.eq_or_lt with h1 | h1
  · rw [← h1]
    simp
  rcases hi'.eq_or_lt with h2 | h2
  · rw [← h2]
    simp
  rcases ho.eq_or_lt with h3 | h3
  · rw [← h3]
    simp
  rcases ho'.eq_or_lt with h4 | h4
  · rw [← h4]
    simp
  have h5 := mul_le_mul_of_nonneg_left (h h1 h2 h3 h4)
    (by positivity : 0 ≤ i * i' * (o * o') * (K * K))
  calc i * o * (K * A) * (i' * o' * (K * B)) = i * i' * (o * o') * (K * K) * (A * B) := by ring
    _ ≤ i * i' * (o * o') * (K * K) * (e * (C * D)) := h5
    _ = e * (i * o' * (K * C) * (i' * o * (K * D))) := by ring

/-- **THE FOUR-POINT INEQUALITY OF THE CHART OF A RING** with the number `c`, at all links inside
    and outside at which the two cutoffs are positive. -/
def ChartFourPoint (L : IsCompactConnectedSimpleLieGroup G) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Γ Λ_i : Finset (Site4D Nc)) (a : ℝ) (W_H : (Link4D Nf → carrierRange L) → ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) (Vc : Link4D Nc → G) (r : ℝ)
    (χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ)
    (χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ) (c : ℝ) : Prop :=
  ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
    0 < χ_in W_i → 0 < χ_in W_i' → 0 < χ_out W_o → 0 < χ_out W_o' →
    chartMass L hNf Γ a W_H W_bg Vc r (regGlueOut hNf Γ Λ_i W_i W_o) *
        chartMass L hNf Γ a W_H W_bg Vc r (regGlueOut hNf Γ Λ_i W_i' W_o') ≤
      Real.exp c * (chartMass L hNf Γ a W_H W_bg Vc r (regGlueOut hNf Γ Λ_i W_i W_o') *
        chartMass L hNf Γ a W_H W_bg Vc r (regGlueOut hNf Γ Λ_i W_i' W_o))

/-- **THE RELATIVE MIXING OF A MEAN OVER A SET OF LINKS ACROSS A RING OF BLOCKS**, for any two
    disjoint sets of blocks `Γ` (the ring) and `Λ_i` (its inside) and any measurable cutoffs of the
    links inside and outside: from the four-point inequality of the chart of the ring with the
    number `c`, and from the mean `1 - q` of the cutoff over the links of a set `Λ₁`,
    `exp (-η) ≤ 1 - q`, every bounded measurable function `≥ 0` of the links in `Λ_F ⊆ Λ_i` has its
    mean over the set `T` within the factors `exp (± (c + η))` of one number at every
    configuration of the links off `T`. -/
theorem relativeW_of_fourPoint (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)} (hd : Disjoint Γ Λ_i)
    (a : ℝ) {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, wOnGroup L W_H (gaugeTransform4D g U) = wOnGroup L W_H U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) (Vc : Link4D Nc → G)
    {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ} (hin : IsCutoff χ_in)
    (hout : IsCutoff χ_out) {c : ℝ}
    (hfour : ChartFourPoint L hNf Γ Λ_i a W_H W_bg Vc r χ_in χ_out c)
    {Λ_F Λ₁ : Finset (Site4D Nc)} (T : Link4D Nf → Prop) [DecidablePred T] (hΛF : Λ_F ⊆ Λ_i)
    (hdisj : Disjoint Λ_F Λ₁)
    (hT : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (Γ ∪ Λ_i) e → T e)
    (hT₁ : ∀ e : Link4D Nf, regNonTreeLinkSet hNf Λ₁ e → T e) {q η : ℝ}
    (hη : Real.exp (-η) ≤ 1 - q)
    (hcost : ∀ U : Link4D Nf → G, 1 - q ≤
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H)
        (regNonTreeLinkSet hNf Λ₁) (ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out) Vc U) :
    RelativeW G hNf L.carrier.wilsonPlaq a (wOnGroup L W_H) Λ_F T (c + η) Vc := by
  intro F hF_m hF_bd hF0 hF_reads
  obtain ⟨BF, hF_b⟩ := hF_bd
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hWg_c : Continuous (wOnGroup L W_H (N := Nf)) :=
    hW.comp (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hWg_pos : ∀ U' : Link4D Nf → G, 0 < wOnGroup L W_H U' := fun U' ↦ hW0 _
  have hWg_m : Measurable (wOnGroup L W_H (N := Nf)) := hWg_c.measurable
  obtain ⟨BW, hBW⟩ := isCompact_univ.exists_bound_of_continuousOn hWg_c.continuousOn
  have hWg_b : ∀ U' : Link4D Nf → G, |wOnGroup L W_H U'| ≤ BW := fun U' ↦ by
    have h := hBW U' (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at h
  -- the cutoff
  obtain ⟨χ, hχe⟩ : ∃ χ : (Link4D Nf → G) → ℝ,
      χ = ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out := ⟨_, rfl⟩
  have hχ : IsCutoff χ := by
    rw [hχe]
    exact isCutoff_ringCutoff L hNf Γ Λ_i W_bg hr_pos hr_lt hin hout
  rw [← hχe] at hcost
  have hχ01 : ∀ U' : Link4D Nf → G, 0 ≤ χ U' ∧ χ U' ≤ 1 := fun U' ↦
    ⟨hχ.nonneg U', hχ.le_one U'⟩
  have hχ_b : ∀ U' : Link4D Nf → G, |χ U'| ≤ 1 := fun U' ↦
    abs_le.mpr ⟨by linarith [hχ.nonneg U'], hχ.le_one U'⟩
  have hχ_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G, χ (gaugeTransform4D g U') = χ U' := fun g hg U' ↦ by
    rw [hχe]
    exact ringCutoff_gauge L hNf Γ Λ_i W_bg r χ_in χ_out hg U'
  -- the mixed inequality of the cutoff
  have hK : 0 ≤ (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Γ) :=
    (pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _).le
  have hmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U ↦ wOnGroup L W_H U * χ U) Vc (regGlueOut hNf Γ Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U ↦ wOnGroup L W_H U * χ U) Vc (regGlueOut hNf Γ Λ_i W_i' W_o') ≤
        Real.exp c * (regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U ↦ wOnGroup L W_H U * χ U) Vc (regGlueOut hNf Γ Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq a 0
            (fun U ↦ wOnGroup L W_H U * χ U) Vc (regGlueOut hNf Γ Λ_i W_i' W_o)) :=
    fun W_i W_i' W_o W_o' ↦ by
      have e := regTreeGaugeIntegral_ringCutoff_eq L hNf hd a hW hW0 W_bg hr_pos hr_lt Vc χ_in
        χ_out
      rw [hχe, e W_i W_o, e W_i' W_o', e W_i W_o', e W_i' W_o]
      exact cutoff_products_le hK (hin.nonneg W_i) (hin.nonneg W_i') (hout.nonneg W_o)
        (hout.nonneg W_o') (hfour W_i W_i' W_o W_o')
  -- the function: gauge invariant inside blocks, a function of the inside, constant along `Λ₁`
  have hF_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G, F (gaugeTransform4D g U') = F U' := fun g hg U' ↦
    hF_reads _ _ fun w _ ↦ by rw [(treeGaugeFixedNonTree_props G hNf).2.1 g hg U']
  have hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Γ → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Γ W_m (regGlueOut hNf Γ Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Γ W_m' (regGlueOut hNf Γ Λ_i W_i W_o'))) :=
    fun W_m W_m' W_i W_o W_o' ↦ hF_reads _ _ fun w hw ↦ by
      have h1 := congrFun (insideOf_glue hNf hd W_m W_i W_o) ⟨w, hΛF hw⟩
      have h2 := congrFun (insideOf_glue hNf hd W_m' W_i W_o') ⟨w, hΛF hw⟩
      exact h1.trans h2.symm
  have hF_off : ∀ (U' : Link4D Nf → G) (u : Subtype (regNonTreeLinkSet hNf Λ₁) → G),
      F (patchLinks (regNonTreeLinkSet hNf Λ₁) u U') = F U' := fun U' u ↦
    readsTreeGaugeOn_patchLinks_regNonTree hNf hdisj hF_reads U' u
  -- the mean of the cutoff over `T` and the positivity of its integral
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D Nf → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  have hq1 : 0 < 1 - q := lt_of_lt_of_le (Real.exp_pos _) hη
  have hEχ := stepSetCondExpectW_cutoff_removal G hs a hWg_c hWg_pos
    (regNonTreeLinkSet hNf Λ₁) T hT₁ hF_m hF_b hF0 hF_off hχ.meas hχ01 Vc hcost U₀
  have hIW := setIntegral_weight_pos (Nc := Nc) hs a hWg_c hWg_pos T Vc U₀
  have hpos : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
      (fun U' ↦ wOnGroup L W_H U' * χ U') Vc U₀ := by
    rw [setIntegral_weight_mul_eq hs a hWg_c hWg_pos T χ Vc U₀]
    exact mul_pos (lt_of_lt_of_le hq1 hEχ.2.2.1) hIW
  have hFχ_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * χ U') := hF_m.mul hχ.meas
  have hFχ_b : ∀ U' : Link4D Nf → G, |F U' * χ U'| ≤ BF * 1 := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hF_b U') (hχ_b U') (abs_nonneg _) ((abs_nonneg _).trans (hF_b U'))
  have hFχ0 : ∀ U' : Link4D Nf → G, 0 ≤ F U' * χ U' := fun U' ↦
    mul_nonneg (hF0 U') (hχ.nonneg U')
  have hμ₀ : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
        (fun U' ↦ wOnGroup L W_H U' * (F U' * χ U')) Vc U₀ /
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 T
        (fun U' ↦ wOnGroup L W_H U' * χ U') Vc U₀ := by
    refine div_nonneg ?_ hpos.le
    rw [setIntegral_weight_mul_eq hs a hWg_c hWg_pos T (fun U' ↦ F U' * χ U') Vc U₀]
    exact mul_nonneg
      (stepSetCondExpectW_nonneg G hs a hWg_c hWg_pos T hFχ_m hFχ_b hFχ0 Vc U₀) hIW.le
  refine ⟨_, hμ₀, fun U ↦ ?_⟩
  have h2s := stepSetCondExpectW_two_sided_of_mixed_cutoff G hNf Γ Λ_i hd hs hs_conj a hWg_m
    hF_m hχ.meas hWg_b hF_b hχ_b (fun U' ↦ (hWg_pos U').le) hF0 hW_inv hF_inv hχ_inv hF_loc Vc
    (Real.exp c) hmix T hT U₀ hpos U
  exact stepSetCondExpectW_two_sided_of_cutoff_ratio_and_set_cost G hs a hWg_c hWg_pos
    (regNonTreeLinkSet hNf Λ₁) T hT₁ hF_m hF_b hF0 hF_off hχ.meas hχ01 Vc hcost hμ₀ le_rfl hη U
    h2s.1 h2s.2

/-! ## Section 4. The four-point inequality of a ring from the couplings of its chart potential -/

/-- **THE DATA OF THE CHART POTENTIAL OF A RING**, at the links inside and outside at which the
    cutoffs are positive: a chain of sets of chart coordinates `S 1 ⊆ .. ⊆ S n` from the inside to
    the outside of the ring, with the modulus `κ`, the coupling at most `ℓ` of each set to its
    outside and at most `τ` of each set to the outside of the next one; a change of the links inside
    changes the potential by a function with the constant `Λg`, and `lg` off `S 1`; a change of the
    links outside by a function with the constant `Λh`, and `lh` on `S n`; the mixed difference of
    the potential in the two changes is at most `M`. -/
structure RingData (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc)) (a : ℝ)
    (W_H : (Link4D Nf → carrierRange L) → ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Γ → G)
    (Vc : Link4D Nc → G) (r : ℝ) (χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ)
    (χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ)
    (S : ℕ → Finset (Fin (regBlockFibreDim L hNf Γ))) (n : ℕ)
    (κ ℓ τ Λg lg Λh lh M : ℝ) : Prop where
  chain : ∀ W_i W_o, 0 < χ_in W_i → 0 < χ_out W_o → SetChain S n (-r) r κ ℓ τ
    (stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc)
  inner : ∀ W_i W_i' W_o, 0 < χ_in W_i → 0 < χ_in W_i' → 0 < χ_out W_o →
    FallsOn (S 1)ᶜ (-r) r Λg lg fun x ↦
      stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc x -
        stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i' W_o) Vc x
  outer : ∀ W_i W_o W_o', 0 < χ_in W_i → 0 < χ_out W_o → 0 < χ_out W_o' →
    FallsOn (S n) (-r) r Λh lh fun x ↦
      stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc x -
        stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i W_o') Vc x
  mixed : ∀ W_i W_i' W_o W_o', 0 < χ_in W_i → 0 < χ_in W_i' → 0 < χ_out W_o → 0 < χ_out W_o' →
    ∀ x : Fin (regBlockFibreDim L hNf Γ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |(stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i W_o) Vc x -
            stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i' W_o) Vc x) -
          (stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i W_o') Vc x -
            stepChartPot L hNf Γ a W_H W_bg (regGlueOut hNf Γ Λ_i W_i' W_o') Vc x)| ≤ M

/-- **THE FOUR-POINT INEQUALITY OF THE CHART OF A RING FROM ITS DATA**, for any couplings. -/
theorem chartFourPoint_of_ringData (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)} {a : ℝ}
    {W_H : (Link4D Nf → carrierRange L) → ℝ} {W_bg : NonTreeIn4D Nc Nf hNf Γ → G}
    {Vc : Link4D Nc → G} {r : ℝ} (hr_pos : 0 < r) {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ}
    {S : ℕ → Finset (Fin (regBlockFibreDim L hNf Γ))} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh M : ℝ} (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    (h : RingData L hNf Γ Λ_i a W_H W_bg Vc r χ_in χ_out S n κ ℓ τ Λg lg Λh lh M) :
    ChartFourPoint L hNf Γ Λ_i a W_H W_bg Vc r χ_in χ_out
      (M + covAcross κ ℓ τ Λg lg Λh lh n) := fun W_i W_i' W_o W_o' i₁ i₂ o₁ o₂ ↦
  fourPoint_integrals_le (by linarith) hS0 hmono hκ hℓ hτ hΛg hlg hΛh hlh
    (h.chain W_i' W_o' i₂ o₂) (h.chain W_i' W_o i₂ o₁) (h.chain W_i W_o' i₁ o₂)
    (h.chain W_i W_o i₁ o₁) (h.inner W_i W_i' W_o' i₁ i₂ o₂) (h.inner W_i W_i' W_o i₁ i₂ o₁)
    (h.outer W_i' W_o W_o' i₂ o₁ o₂) (h.outer W_i W_o W_o' i₁ o₁ o₂)
    (h.mixed W_i W_i' W_o W_o' i₁ i₂ o₁ o₂)

/-- **THE RELATIVE MIXING OF A STEP ACROSS A RING OF BLOCKS, FOR ANY COUPLINGS OF THE WEIGHT**: with
    the data `RingData` of the chart potential of the ring and the mean `1 - q` of its cutoff over
    the links of `Λ₁`, the relative mixing holds with the number `M + covAcross + η`,
    `exp (-η) ≤ 1 - q`. -/
theorem relativeW_of_ringData (L : IsCompactConnectedSimpleLieGroup G)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)} (hd : Disjoint Γ Λ_i)
    (a : ℝ) {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, wOnGroup L W_H (gaugeTransform4D g U) = wOnGroup L W_H U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) (Vc : Link4D Nc → G)
    {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ} (hin : IsCutoff χ_in)
    (hout : IsCutoff χ_out) {S : ℕ → Finset (Fin (regBlockFibreDim L hNf Γ))} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh M : ℝ} (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    (h : RingData L hNf Γ Λ_i a W_H W_bg Vc r χ_in χ_out S n κ ℓ τ Λg lg Λh lh M)
    {Λ_F Λ₁ : Finset (Site4D Nc)} (T : Link4D Nf → Prop) [DecidablePred T] (hΛF : Λ_F ⊆ Λ_i)
    (hdisj : Disjoint Λ_F Λ₁)
    (hT : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (Γ ∪ Λ_i) e → T e)
    (hT₁ : ∀ e : Link4D Nf, regNonTreeLinkSet hNf Λ₁ e → T e) {q η : ℝ}
    (hη : Real.exp (-η) ≤ 1 - q)
    (hcost : ∀ U : Link4D Nf → G, 1 - q ≤
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a (wOnGroup L W_H)
        (regNonTreeLinkSet hNf Λ₁) (ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out) Vc U) :
    RelativeW G hNf L.carrier.wilsonPlaq a (wOnGroup L W_H) Λ_F T
      (M + covAcross κ ℓ τ Λg lg Λh lh n + η) Vc :=
  relativeW_of_fourPoint L hNf hd a hW hW0 hW_inv W_bg hr_pos hr_lt Vc hin hout
    (chartFourPoint_of_ringData L hNf hr_pos hS0 hmono hκ hℓ hτ hΛg hlg hΛh hlh h) T hΛF hdisj
    hT hT₁ hη hcost

end Ring

end

end Aperanton.RelativeMixingAcrossARingOfBlocksWithAnyCouplings4D
