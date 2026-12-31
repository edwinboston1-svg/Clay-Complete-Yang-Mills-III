/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
import Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
import Aperanton.RelativeMixingOfAMeanAcrossARingOfBlocksWithAnyCouplingsOfTheWeight4D

/-!
# The mixed difference of a weight passes to the next level with the factor one across a ring

Namespace `Aperanton.MixedDifferencePassesToTheNextLevelAcrossARing4D`.

## What it binds

`Γ` and `Λ_i` are two disjoint sets of blocks: a ring and its inside. `glued hNf Γ Λ_i W W_i W_o`:
the field in the tree gauge with the links `W` in the ring, `W_i` inside and `W_o` outside.
`ringMass`: the integral of a function of the field over the links of the ring at given links inside
and outside. `RingDensity hNf Γ Λ_i D c`: a bounded density `D ≥ 0`, unchanged under the gauge
changes inside the blocks, whose ring masses have
`Z(i, o) Z(i', o') ≤ exp c Z(i, o') Z(i', o)` at all links `i`, `i'` inside and `o`, `o'` outside.
`OutsideUpTo hNf Λ D b B`: a function `B ≥ 0` that is constant along the blocks of `Λ` up to the
factor `exp b` where `D` is not zero. `kerStepWeight`, `kerStepMean`, `heldWeight` (root 2803): the
weight of the next level of a step with any link kernel, its mean at a coarse field, and the kernel
at a coarse field times the fine weight. `RingData`, `ringCutoff`, `covAcross` (root 2857).

## What it proves

1. THE HAAR MEASURE OF THE FINE LINKS is the product over the ring, its inside, its outside and the
   links of the trees (`integral_eq_ringMass`, `integral_eq_massIn`).
2. A DENSITY WITH A FOUR-POINT INEQUALITY ACROSS A RING, with the number `c`: for functions `A`,
   `A'` of the inside and a function `B` constant up to `exp b` along the ring and its inside
   (`RingDensity.ratio`, `RingDensity.cov`)

       ∫ A B D ∫ A' D ≤ exp (c + b) ∫ A' B D ∫ A D ,
       |∫ A B D ∫ D - ∫ A D ∫ B D| ≤ (exp (c + b) - 1) ∫ |A| D ∫ B D .

   With a cutoff `χ` whose mean UNDER THE LAW OF THE DENSITY ITSELF is at least `1 - q` the
   covariance under that law is at most `(exp (c + b) - 1 + q) / (1 - q)` times the product of the
   two means, plus three means over the place where the cutoff fails (`densMean_cov_le`).
3. A STEP WITH ANY LINK KERNEL, with `exp (-η) ≤ 1 - q` and `1 - q` a lower bound of the mean of the
   cutoff under the step at the coarse fields in question and at no other field:
   (a) THE MEAN OF A CUT FUNCTION IS CONSTANT ALONG THE HOLE OF THE NEXT LEVEL
   (`kerStepMean_cut_le_of_ring`): at two coarse fields that differ on links read inside the ring
   the means of `χ B` differ by a factor at most `exp (c + b + η)`;
   (b) THE COVARIANCE (`abs_kerStepMean_cov_le_of_ring`);
   (c) THE MIXED DIFFERENCE OF THE LOGARITHM OF THE WEIGHT OF THE NEXT LEVEL
   (`abs_log_kerStepWeight_fourPoint_le_of_ring`), for a change of coarse links read inside the ring
   and a change of coarse links read outside it, is at most `c + 2 η`.
4. FROM THE CHART OF THE RING (`ringDensity_held_of_ringData`,
   `abs_log_kerStepWeight_fourPoint_le_of_ringData`): with the data of the chart potential of the
   ring at the weight that holds the kernel, `M` the bound of its mixed difference, the density has
   the number `M + covAcross`, and the mixed difference of the next level is at most
   `M + covAcross + 2 η`: THE NUMBER `M` PASSES WITH THE FACTOR ONE. A factor of the coarse field
   that splits across the ring leaves the number unchanged (`abs_log_mul_fourPoint_le`), and numbers
   that pass so add up along a ladder (`le_top_add_sum`).

## The proof

The integral over all links is the integral over the links inside of the mass at given links inside.
The ratio of the masses with `B` and without at two places inside is within `exp (c + b)`: at the
same links outside `B` moves by `exp b`, and the exchange of the links outside costs `exp c`; no
value of `B` or of the density outside the support is read. The quotient of the kernel at two coarse
fields reads the links of the blocks where they differ (root 2803), so a change of the coarse field
inside the ring is a function of the inside and one outside is a function of the outside; the four
weights are the four integrals of one density, the held weight at one of them. The price of the
cutoff is asked under each of the four laws alone.

## The row

Root 2616 has the mixed difference of the next level at most `2 (4 blockRatioOsc + 4 ε + η)` across
an annulus whose shells are layers, with the price of the cutoff at every configuration of the other
links; root 2738 has it along a chain of regions with the number of the fine level a multiple of the
one asked. Both pass through the relative mixing at every configuration outside. Here the four
integrals of one density are compared directly: the number of the fine level enters once, with the
factor one, and the price is a mean under the step itself, which a cost of the rough places supplies
at a clean coarse field.

## The constants at the values the hypotheses force

For a ladder whose level `l` has the number `M l` across its ring and the terms `covAcross l`,
`η l`: `M 0 ≤ M r + Σ (covAcross l + 2 η l)`, with `M r = 0` for a weight of the finest level that
does not couple the inside of the ring to its outside (Wilson's weight). AGAINST THE QUANTITY IT
STANDS BESIDE: at `q < 1 / 2` the covariance number is at most `2 (exp (c + b) - 1 + q)`.

## The controls

For a density that is a product of a function of the inside and one of the outside `c = 0`, and with
the cutoff one `q = η = 0`: every bound is zero and the two sides are equal. The forged claim leaves
the price of the cutoff out of the bound of the four integrals.

## The field it works towards

The first clause of the statement on annulus orders (root 2371), the second premise of the end
theorem of SU(2) (root 2769): the block of a function of the links outside a ball, cut at every
level where the field is rough near the hole, is constant along the hole of every level up to the
sum of the numbers of the steps, and the covariance of a step against it is bounded by the same
numbers.

## The names it supplies

`mul_integral_le`; `abs_mul_integral_sub_le`; `abs_sub_le_of_ratio`; `bddMeas_row`;
`bddMeas_abs'`; `bddMeas_integral_right`; `integral_comp_of_measurePreserving`;
`measurePreserving_sumGlue`; `measurePreserving_patchNonTree`; `glueIdxEquiv`;
`measurePreserving_regGlueOut`; `measurePreserving_treeGauge`; `glued`; `continuous_glued`;
`ringMass`; `isProb_in`; `isProb_out`; `bddMeas_ringMass`; `integral_eq_ringMass`; `massIn`;
`bddMeas_massIn`; `integral_eq_massIn`; `RegionFn`; `regionFn_const`; `RegionFn.abs`;
`bddMeas_of_continuous`; `readIn`; `readIn_insideOf`; `bddMeas_readIn`; `gauge_of_reads`;
`OutsideUpTo`; `outsideUpTo_of_regionFn`; `outsideUpTo_of_links`; `RingDensity`;
`RingDensity.massIn_ratio`; `RingDensity.integral_eq`; `RingDensity.integral_eq'`;
`RingDensity.ratio`; `RingDensity.cov`; `densMean`; `densMean_add`; `densMean_mono`;
`abs_densMean_le`; `densMean_nonneg`; `cov_cutoff_arith`; `densMean_cov_le`;
`abs_log_fourPoint_arith`; `abs_log_integrals_fourPoint_le`; `exp_mul_kerStepWeight_le`;
`densMean_held`; `regionFn_kerQuot`; `kerQuot_mul_held`; `kerStepMean_cut_le_of_ring`;
`abs_kerStepMean_cov_le_of_ring`; `abs_log_kerStepWeight_fourPoint_le_of_ring`;
`abs_log_mul_fourPoint_le`; `le_top_add_sum`; `ringDensity_of_chartFourPoint`;
`ringDensity_held_of_ringData`; `abs_log_kerStepWeight_fourPoint_le_of_ringData`.

## The domain of the statements

Every compact group with a countable base for sections 1 to 6, every compact connected simple Lie
group in the frame of the library for section 7; every pair of lattices with `Nf = 2 Nc`; every link
kernel with the laws of root 2803; every continuous positive fine weight invariant under the gauge
transformations inside the blocks.
-/

set_option autoImplicit false

namespace Aperanton.MixedDifferencePassesToTheNextLevelAcrossARing4D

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
  regGlueOut_of_mem regGlueOut_of_notMem patchNonTree_of_mem patchNonTree_of_notMem
  continuous_patchNonTree_pair continuous_regGlueOut_pair continuous_extendTreeOne_field)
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

open Aperanton.RelativeMixingAcrossARingOfBlocksWithAnyCouplings4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_mul bddMeas_add bddMeas_const_mul bddMeas_sub_const
  integrable_of_bddMeas)

/-! ## Section 1. Products of two integrals, and two numbers within a factor of each other -/

section Pairing

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Two products of two integrals compare when the products of the integrands do. -/
theorem mul_integral_le {ν : Measure Y} [SFinite ν] {a b a' b' : Y → ℝ} (ha : Integrable a ν)
    (hb : Integrable b ν) (ha' : Integrable a' ν) (hb' : Integrable b' ν)
    (h : ∀ y y', a y * b y' ≤ a' y * b' y') :
    (∫ y, a y ∂ν) * ∫ y, b y ∂ν ≤ (∫ y, a' y ∂ν) * ∫ y, b' y ∂ν := by
  rw [← integral_prod_mul a b, ← integral_prod_mul a' b']
  exact integral_mono (ha.mul_prod hb) (ha'.mul_prod hb') fun p ↦ h p.1 p.2

/-- Two products of two integrals are near each other when the products of the integrands are. -/
theorem abs_mul_integral_sub_le {ν : Measure Y} [SFinite ν] {a b a' b' p q : Y → ℝ}
    (ha : Integrable a ν) (hb : Integrable b ν) (ha' : Integrable a' ν) (hb' : Integrable b' ν)
    (hp : Integrable p ν) (hq : Integrable q ν)
    (h : ∀ y y', |a y * b y' - a' y * b' y'| ≤ p y * q y') :
    |(∫ y, a y ∂ν) * (∫ y, b y ∂ν) - (∫ y, a' y ∂ν) * ∫ y, b' y ∂ν| ≤
      (∫ y, p y ∂ν) * ∫ y, q y ∂ν := by
  rw [← integral_prod_mul a b, ← integral_prod_mul a' b', ← integral_prod_mul p q,
    ← integral_sub (ha.mul_prod hb) (ha'.mul_prod hb')]
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  exact integral_mono ((ha.mul_prod hb).sub (ha'.mul_prod hb')).abs (hp.mul_prod hq)
    fun r ↦ h r.1 r.2

/-- Two nonnegative numbers within the factor `C` of each other. -/
theorem abs_sub_le_of_ratio {A B C : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (h1 : A ≤ C * B) (h2 : B ≤ C * A) : |A - B| ≤ (C - 1) * B := by
  rw [abs_le]
  constructor
  · have h3 : C * ((2 - C) * B) ≤ C * A := by
      nlinarith [mul_nonneg hB (sq_nonneg (C - 1))]
    have h4 := le_of_mul_le_mul_left h3 (by linarith)
    linarith
  · linarith

theorem bddMeas_row {m : X → Y → ℝ} (hm : BddMeas (Function.uncurry m)) (x : X) :
    BddMeas (m x) :=
  ⟨hm.1.comp measurable_prodMk_left, hm.2.choose, fun y ↦ hm.2.choose_spec (x, y)⟩

theorem bddMeas_abs' {f : X → ℝ} (hf : BddMeas f) : BddMeas fun x ↦ |f x| := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.abs, C, fun x ↦ by rw [abs_abs]; exact hC x⟩

/-- The integral over the second variable of a bounded measurable function is one. -/
theorem bddMeas_integral_right (ν : Measure Y) [IsProbabilityMeasure ν] {m : X → Y → ℝ}
    (hm : BddMeas (Function.uncurry m)) : BddMeas fun x ↦ ∫ y, m x y ∂ν := by
  obtain ⟨hm1, C, hC⟩ := hm
  refine ⟨(hm1.stronglyMeasurable.integral_prod_right).measurable, C, fun x ↦ ?_⟩
  have h2 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := ν) (f := m x) (C := C)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]
      exact hC (x, y))
  rw [Real.norm_eq_abs] at h2
  simpa using h2

end Pairing

/-! ## Section 2. The Haar measure of the fine links as the product over a ring, its inside and
the rest -/

section Glue

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- The integral of a measurable function read through a map that keeps the measures. -/
theorem integral_comp_of_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'}
    (hf : MeasurePreserving f μ ν) {g : Ω' → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

omit [T2Space G] [SecondCountableTopology G] in
/-- Two families of independent Haar variables put together along an equivalence of the indices. -/
theorem measurePreserving_sumGlue {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (e : ι₁ ⊕ ι₂ ≃ κ) :
    MeasurePreserving (fun (p : (ι₁ → G) × (ι₂ → G)) (i : κ) ↦ Sum.elim p.1 p.2 (e.symm i))
      ((Measure.pi fun _ : ι₁ ↦ probHaar G).prod (Measure.pi fun _ : ι₂ ↦ probHaar G))
      (Measure.pi fun _ : κ ↦ probHaar G) := by
  have h : MeasurePreserving
      (⇑(MeasurableEquiv.piCongrLeft (fun _ : κ ↦ G) e) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ G)).symm)
      ((Measure.pi fun _ : ι₁ ↦ probHaar G).prod (Measure.pi fun _ : ι₂ ↦ probHaar G))
      (Measure.pi fun _ : κ ↦ probHaar G) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : κ ↦ probHaar G) e).comp
      (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm fun _ : ι₁ ⊕ ι₂ ↦ probHaar G)
  have e1 : (fun (p : (ι₁ → G) × (ι₂ → G)) (i : κ) ↦ Sum.elim p.1 p.2 (e.symm i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : κ ↦ G) e) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ G)).symm := by
    funext p i
    obtain ⟨t, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    change Sum.elim p.1 p.2 t = Equiv.piCongrLeft (fun _ : κ ↦ G) e
      ((Equiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ G)).symm p) (e t)
    rw [Equiv.piCongrLeft_apply_apply]
    cases t <;> rfl
  rw [e1]
  exact h

omit [T2Space G] [SecondCountableTopology G] in
/-- The links off the trees from those based inside a region and those based outside it. -/
theorem measurePreserving_patchNonTree (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) :
    MeasurePreserving
      (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
        patchNonTree hNf Λ p.1 p.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ).prod (nonTreeOutHaar4D G Nc Nf hNf Λ))
      (nonTreeHaar4D G Nc Nf) := by
  have h := measurePreserving_sumGlue (G := G)
    (Equiv.sumCompl fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ)
  have e1 : (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
      patchNonTree hNf Λ p.1 p.2) = fun p (w : NonTreeLink4D Nc Nf) ↦ Sum.elim p.1 p.2
        ((Equiv.sumCompl fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ).symm w) := by
    funext p w
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · have k := Equiv.sumCompl_symm_apply_of_pos (a := w)
        (p := fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ) hw
      rw [patchNonTree_of_mem hNf Λ p.1 p.2 hw, k]
      rfl
    · have k := Equiv.sumCompl_symm_apply_of_neg (a := w)
        (p := fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ) hw
      rw [patchNonTree_of_notMem hNf Λ p.1 p.2 hw, k]
      rfl
  rw [e1]
  exact h

/-- The links off a ring `Γ` are those of its inside `Λ_i` and those off both. -/
def glueIdxEquiv (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)}
    (hd : Disjoint Γ Λ_i) :
    NonTreeIn4D Nc Nf hNf Λ_i ⊕ NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) ≃ NonTreeOut4D Nc Nf hNf Γ where
  toFun := Sum.elim (fun u ↦ ⟨u.1, Finset.disjoint_right.mp hd u.2⟩)
    fun v ↦ ⟨v.1, fun h ↦ v.2 (Finset.mem_union_left _ h)⟩
  invFun := fun v ↦ if h : fineBlock4D hNf v.1.1.1 ∈ Λ_i then Sum.inl ⟨v.1, h⟩ else
    Sum.inr ⟨v.1, fun h' ↦ (Finset.mem_union.mp h').elim v.2 h⟩
  left_inv := fun s ↦ by
    rcases s with u | v
    · have h : fineBlock4D hNf u.1.1.1 ∈ Λ_i := u.2
      simp only [Sum.elim_inl, h, ↓reduceDIte]
    · have h : fineBlock4D hNf v.1.1.1 ∉ Λ_i := fun h' ↦ v.2 (Finset.mem_union_right _ h')
      simp only [Sum.elim_inr, h, ↓reduceDIte]
  right_inv := fun v ↦ by
    by_cases h : fineBlock4D hNf v.1.1.1 ∈ Λ_i
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]

omit [T2Space G] [SecondCountableTopology G] in
theorem measurePreserving_regGlueOut (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Γ Λ_i : Finset (Site4D Nc)} (hd : Disjoint Γ Λ_i) :
    MeasurePreserving
      (fun q : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) ↦
        regGlueOut hNf Γ Λ_i q.1 q.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i)))
      (nonTreeOutHaar4D G Nc Nf hNf Γ) := by
  have h := measurePreserving_sumGlue (G := G) (glueIdxEquiv hNf hd)
  have e1 : (fun q : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) ↦
      regGlueOut hNf Γ Λ_i q.1 q.2) =
        fun q v ↦ Sum.elim q.1 q.2 ((glueIdxEquiv hNf hd).symm v) := by
    funext q v
    change _ = Sum.elim q.1 q.2 (if h : fineBlock4D hNf v.1.1.1 ∈ Λ_i then Sum.inl ⟨v.1, h⟩ else
      Sum.inr ⟨v.1, fun h' ↦ (Finset.mem_union.mp h').elim v.2 h⟩)
    by_cases hv : fineBlock4D hNf v.1.1.1 ∈ Λ_i
    · rw [regGlueOut_of_mem hNf Γ Λ_i q.1 q.2 v hv]
      simp only [hv, ↓reduceDIte, Sum.elim_inl]
    · rw [regGlueOut_of_notMem hNf Γ Λ_i q.1 q.2 v hv]
      simp only [hv, ↓reduceDIte, Sum.elim_inr]
  rw [e1]
  exact h

/-- **THE TREE GAUGE CARRIES THE HAAR MEASURE OF THE LINKS TO THAT OF THE LINKS OFF THE TREES.** -/
theorem measurePreserving_treeGauge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    MeasurePreserving (treeGaugeFixedNonTree (H_grp := G) hNf) (linkHaar4D G Nf)
      (nonTreeHaar4D G Nc Nf) := by
  have hm : Measurable (treeGaugeFixedNonTree (H_grp := G) hNf) :=
    (treeGaugeFixedNonTree_props G hNf).1.measurable
  refine ⟨hm, Measure.ext fun S hS ↦ ?_⟩
  have h := (integral_linkHaar4D_treePreimage_eq_nonTree_integral G hNf hS
    (Φ := fun _ ↦ (1 : ℝ)) continuous_const fun _ _ _ ↦ rfl).2
  rw [Measure.map_apply hm hS]
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-- **THE FIELD GLUED FROM THREE PIECES**: the links off the trees of a ring `Γ`, of its inside
    `Λ_i` and of the rest; the links of the trees are the unit. -/
def glued (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (W : NonTreeIn4D Nc Nf hNf Γ → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) : Link4D Nf → G :=
  extendTreeOne (patchNonTree hNf Γ W (regGlueOut hNf Γ Λ_i W_i W_o))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem continuous_glued (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc)) :
    Continuous fun p : ((NonTreeIn4D Nc Nf hNf Λ_i → G) ×
        (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G)) × (NonTreeIn4D Nc Nf hNf Γ → G) ↦
      glued hNf Γ Λ_i p.2 p.1.1 p.1.2 :=
  (continuous_extendTreeOne_field G).comp ((continuous_patchNonTree_pair G hNf Γ).comp
    (continuous_snd.prodMk ((continuous_regGlueOut_pair G hNf Γ Λ_i).comp continuous_fst)))

/-- **THE RING MASS** of a density: its integral over the links of the ring, at given links inside
    and outside. -/
def ringMass (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (D : (Link4D Nf → G) → ℝ) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) : ℝ :=
  ∫ W : NonTreeIn4D Nc Nf hNf Γ → G, D (glued hNf Γ Λ_i W W_i W_o)
    ∂(nonTreeInHaar4D G Nc Nf hNf Γ)

omit [T2Space G] [SecondCountableTopology G] in
theorem isProb_in (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
  unfold nonTreeInHaar4D
  infer_instance

omit [T2Space G] [SecondCountableTopology G] in
theorem isProb_out (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    IsProbabilityMeasure (nonTreeOutHaar4D G Nc Nf hNf Λ) := by
  unfold nonTreeOutHaar4D
  infer_instance

omit [T2Space G] in
theorem bddMeas_ringMass (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    {D : (Link4D Nf → G) → ℝ} (hD : BddMeas D) :
    BddMeas (Function.uncurry (ringMass hNf Γ Λ_i D)) := by
  have _ := isProb_in (G := G) hNf Γ
  have h : BddMeas (Function.uncurry fun (q : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
      (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G)) (W : NonTreeIn4D Nc Nf hNf Γ → G) ↦
        D (glued hNf Γ Λ_i W q.1 q.2)) :=
    ⟨hD.1.comp (continuous_glued hNf Γ Λ_i).measurable, hD.2.choose,
      fun p ↦ hD.2.choose_spec _⟩
  exact bddMeas_integral_right (nonTreeInHaar4D G Nc Nf hNf Γ) h

/-- **THE INTEGRAL OF A DENSITY** that keeps its value under the gauge changes inside the blocks is
    the integral of its ring mass over the links inside and outside. -/
theorem integral_eq_ringMass (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)}
    (hd : Disjoint Γ Λ_i) {D : (Link4D Nf → G) → ℝ} (hD : BddMeas D)
    (hDi : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, D (gaugeTransform4D g U) = D U) :
    ∫ U, D U ∂(linkHaar4D G Nf) =
      ∫ q, ringMass hNf Γ Λ_i D q.1 q.2 ∂((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod
        (nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i))) := by
  have _ := isProb_in (G := G) hNf Γ
  have _ := isProb_out (G := G) hNf Γ
  have hext : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) :=
    continuous_extendTreeOne_field G
  have e0 : ∀ U : Link4D Nf → G, D U = D (extendTreeOne (treeGaugeFixedNonTree hNf U)) :=
    fun U ↦ by
      rw [← (treeGaugeFixedNonTree_props G hNf).2.2.2 U]
      exact (hDi _ (coarseGaugeOf_intraBlockTreeGauge hNf _) U).symm
  have hDe : Measurable fun w : NonTreeLink4D Nc Nf → G ↦ D (extendTreeOne w) :=
    hD.1.comp hext.measurable
  have hp : BddMeas fun p : (NonTreeIn4D Nc Nf hNf Γ → G) × (NonTreeOut4D Nc Nf hNf Γ → G) ↦
      D (extendTreeOne (patchNonTree hNf Γ p.1 p.2)) :=
    ⟨hDe.comp (continuous_patchNonTree_pair G hNf Γ).measurable, hD.2.choose,
      fun p ↦ hD.2.choose_spec _⟩
  have h1 : ∫ U, D U ∂(linkHaar4D G Nf) =
      ∫ w : NonTreeLink4D Nc Nf → G, D (extendTreeOne w) ∂(nonTreeHaar4D G Nc Nf) :=
    (integral_congr_ae (Eventually.of_forall e0)).trans
      (integral_comp_of_measurePreserving (measurePreserving_treeGauge hNf) hDe)
  have h2' := integral_comp_of_measurePreserving
    (measurePreserving_patchNonTree (G := G) hNf Γ) hDe
  have h2 : ∫ p : (NonTreeIn4D Nc Nf hNf Γ → G) × (NonTreeOut4D Nc Nf hNf Γ → G),
      D (extendTreeOne (patchNonTree hNf Γ p.1 p.2))
        ∂((nonTreeInHaar4D G Nc Nf hNf Γ).prod (nonTreeOutHaar4D G Nc Nf hNf Γ)) =
      ∫ w : NonTreeLink4D Nc Nf → G, D (extendTreeOne w) ∂(nonTreeHaar4D G Nc Nf) := h2'
  have h3 : ∫ p : (NonTreeIn4D Nc Nf hNf Γ → G) × (NonTreeOut4D Nc Nf hNf Γ → G),
      D (extendTreeOne (patchNonTree hNf Γ p.1 p.2))
        ∂((nonTreeInHaar4D G Nc Nf hNf Γ).prod (nonTreeOutHaar4D G Nc Nf hNf Γ)) =
      ∫ v : NonTreeOut4D Nc Nf hNf Γ → G, ∫ W : NonTreeIn4D Nc Nf hNf Γ → G,
        D (extendTreeOne (patchNonTree hNf Γ W v)) ∂(nonTreeInHaar4D G Nc Nf hNf Γ)
          ∂(nonTreeOutHaar4D G Nc Nf hNf Γ) :=
    integral_prod_symm _ (integrable_of_bddMeas
      ((nonTreeInHaar4D G Nc Nf hNf Γ).prod (nonTreeOutHaar4D G Nc Nf hNf Γ)) hp)
  have hJ : Measurable fun v : NonTreeOut4D Nc Nf hNf Γ → G ↦
      ∫ W : NonTreeIn4D Nc Nf hNf Γ → G, D (extendTreeOne (patchNonTree hNf Γ W v))
        ∂(nonTreeInHaar4D G Nc Nf hNf Γ) :=
    (hp.1.stronglyMeasurable.integral_prod_left').measurable
  have h4' := integral_comp_of_measurePreserving
    (measurePreserving_regGlueOut (G := G) hNf hd) hJ
  have h4 : ∫ q, ringMass hNf Γ Λ_i D q.1 q.2 ∂((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod
        (nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i))) =
      ∫ v : NonTreeOut4D Nc Nf hNf Γ → G, ∫ W : NonTreeIn4D Nc Nf hNf Γ → G,
        D (extendTreeOne (patchNonTree hNf Γ W v)) ∂(nonTreeInHaar4D G Nc Nf hNf Γ)
          ∂(nonTreeOutHaar4D G Nc Nf hNf Γ) := h4'
  exact h1.trans (h2.symm.trans (h3.trans h4.symm))

/-- **THE MASS OF A DENSITY AT GIVEN LINKS INSIDE**: its ring mass integrated over the links
    outside. -/
def massIn (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (D : (Link4D Nf → G) → ℝ) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) : ℝ :=
  ∫ W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G, ringMass hNf Γ Λ_i D W_i W_o
    ∂(nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i))

omit [T2Space G] in
theorem bddMeas_massIn (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    {D : (Link4D Nf → G) → ℝ} (hD : BddMeas D) : BddMeas (massIn hNf Γ Λ_i D) := by
  have _ := isProb_out (G := G) hNf (Γ ∪ Λ_i)
  exact bddMeas_integral_right (nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i))
    (bddMeas_ringMass hNf Γ Λ_i hD)

/-- **THE INTEGRAL OF A FUNCTION OF THE LINKS INSIDE** under a density is its integral under the
    mass at given links inside. -/
theorem integral_eq_massIn (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {Γ Λ_i : Finset (Site4D Nc)}
    (hd : Disjoint Γ Λ_i) {D : (Link4D Nf → G) → ℝ} (hD : BddMeas D)
    (hDi : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, D (gaugeTransform4D g U) = D U)
    {f : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ} (hf : BddMeas f) :
    ∫ U, f (insideOf hNf Λ_i U) * D U ∂(linkHaar4D G Nf) =
      ∫ W_i, f W_i * massIn hNf Γ Λ_i D W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  have _ := isProb_in (G := G) hNf Λ_i
  have _ := isProb_out (G := G) hNf (Γ ∪ Λ_i)
  have hf1 : BddMeas fun U : Link4D Nf → G ↦ f (insideOf hNf Λ_i U) :=
    ⟨hf.1.comp (measurable_insideOf hNf Λ_i), hf.2.choose, fun U ↦ hf.2.choose_spec _⟩
  have h1 := integral_eq_ringMass hNf hd (bddMeas_mul hf1 hD) fun γ hγ U ↦ by
    rw [insideOf_gauge hNf Λ_i hγ U, hDi γ hγ U]
  have h2 : ∀ q : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      ringMass hNf Γ Λ_i (fun U ↦ f (insideOf hNf Λ_i U) * D U) q.1 q.2 =
        f q.1 * ringMass hNf Γ Λ_i D q.1 q.2 := fun q ↦ by
    unfold ringMass
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
    change f (insideOf hNf Λ_i (glued hNf Γ Λ_i W q.1 q.2)) * D (glued hNf Γ Λ_i W q.1 q.2) =
      f q.1 * D (glued hNf Γ Λ_i W q.1 q.2)
    have a1 : insideOf hNf Λ_i (glued hNf Γ Λ_i W q.1 q.2) = q.1 :=
      insideOf_glue hNf hd W q.1 q.2
    rw [a1]
  have h3 : BddMeas fun q : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
      (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) ↦ f q.1 * ringMass hNf Γ Λ_i D q.1 q.2 :=
    bddMeas_mul ⟨hf.1.comp measurable_fst, hf.2.choose, fun q ↦ hf.2.choose_spec _⟩
      (bddMeas_ringMass hNf Γ Λ_i hD)
  refine h1.trans ((integral_congr_ae (Eventually.of_forall h2)).trans ?_)
  rw [integral_prod _ (integrable_of_bddMeas _ h3)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact integral_const_mul (f x) _

end Glue

/-! ## Section 3. A density with a four-point inequality across a ring, and its covariances -/

section Ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **A FUNCTION OF A REGION**: bounded, measurable, and it reads the tree gauge on the links of
    the blocks of `Λ`. -/
def RegionFn (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (A : (Link4D Nf → G) → ℝ) : Prop :=
  BddMeas A ∧ ReadsTreeGaugeOn hNf Λ A

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [BorelSpace G] in
theorem regionFn_const (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (c : ℝ) :
    RegionFn (G := G) hNf Λ fun _ ↦ c :=
  ⟨bddMeas_const c, fun _ _ _ ↦ rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [BorelSpace G] in
theorem RegionFn.abs {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {A : (Link4D Nf → G) → ℝ} (h : RegionFn hNf Λ A) : RegionFn hNf Λ fun U ↦ |A U| :=
  ⟨bddMeas_abs' h.1, fun U₁ U₂ hU ↦ congrArg _ (h.2 U₁ U₂ hU)⟩

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem bddMeas_of_continuous {A : (Link4D Nf → G) → ℝ} (hA : Continuous A) : BddMeas A := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨hA.measurable, C, fun U ↦ ?_⟩
  have h := hC U (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at h

/-- A function read at the fields whose links outside `Λ` are the unit. -/
def readIn (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (A : (Link4D Nf → G) → ℝ) (W : NonTreeIn4D Nc Nf hNf Λ → G) : ℝ :=
  A (extendTreeOne (patchNonTree hNf Λ W fun _ ↦ 1))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem readIn_insideOf {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {A : (Link4D Nf → G) → ℝ} (hA : ReadsTreeGaugeOn hNf Λ A) (U : Link4D Nf → G) :
    readIn hNf Λ A (insideOf hNf Λ U) = A U :=
  hA _ _ fun w hw ↦ (congrFun ((treeGaugeFixedNonTree_props G hNf).2.2.1 _) w).trans
    (patchNonTree_of_mem hNf Λ _ _ hw)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem bddMeas_readIn (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {A : (Link4D Nf → G) → ℝ} (hA : BddMeas A) : BddMeas (readIn hNf Λ A) := by
  have h1 : Continuous fun _ : NonTreeIn4D Nc Nf hNf Λ → G ↦
      (fun _ : NonTreeOut4D Nc Nf hNf Λ ↦ (1 : G)) := continuous_const
  have h : Continuous fun W : NonTreeIn4D Nc Nf hNf Λ → G ↦
      extendTreeOne (patchNonTree hNf Λ W fun _ ↦ 1) :=
    (continuous_extendTreeOne_field G).comp ((continuous_patchNonTree_pair G hNf Λ).comp
      (continuous_id.prodMk h1))
  exact ⟨hA.1.comp h.measurable, hA.2.choose, fun _ ↦ hA.2.choose_spec _⟩

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
/-- A function that reads the tree gauge of a region is unchanged under the gauge changes inside
    the blocks. -/
theorem gauge_of_reads {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {A : (Link4D Nf → G) → ℝ} (hA : ReadsTreeGaugeOn hNf Λ A) {g : Site4D Nf → G}
    (hg : coarseGaugeOf (Nc := Nc) g = 1) (U : Link4D Nf → G) :
    A (gaugeTransform4D g U) = A U :=
  hA _ _ fun w _ ↦ congrFun ((treeGaugeFixedNonTree_props G hNf).2.1 g hg U) w

/-- **A FUNCTION CONSTANT UP TO THE FACTOR `exp b` ALONG A REGION `Λ`** at the fields where `D` is
    not zero: bounded, measurable, nonnegative, unchanged under the gauge changes inside the
    blocks, and at two such fields with the same links outside `Λ` within the factor `exp b`. -/
structure OutsideUpTo (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (D : (Link4D Nf → G) → ℝ) (b : ℝ) (B : (Link4D Nf → G) → ℝ) : Prop where
  meas : BddMeas B
  nonneg : ∀ U, 0 ≤ B U
  gauge : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
    ∀ U : Link4D Nf → G, B (gaugeTransform4D g U) = B U
  osc : ∀ U U' : Link4D Nf → G, D U ≠ 0 → D U' ≠ 0 →
    outsideOf hNf Λ U = outsideOf hNf Λ U' → B U ≤ Real.exp b * B U'

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- A nonnegative function of the links outside a region is constant along it. -/
theorem outsideUpTo_of_regionFn {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {B : (Link4D Nf → G) → ℝ} (hB : RegionFn hNf Λᶜ B) (hB0 : ∀ U, 0 ≤ B U)
    (D : (Link4D Nf → G) → ℝ) : OutsideUpTo hNf Λ D 0 B :=
  ⟨hB.1, hB0, fun _ hg U ↦ gauge_of_reads hB.2 hg U, fun U U' _ _ h ↦ by
    rw [Real.exp_zero, one_mul]
    exact le_of_eq (hB.2 U U' fun w hw ↦ congrFun h ⟨w, Finset.mem_compl.mp hw⟩)⟩

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- **FROM THE LINKS OF A REGION TO THE TREE GAUGE**: a function that is unchanged under the gauge
    changes inside the blocks, and within the factor `exp b` at two fields that differ on the
    links of the blocks of `Λ` alone, is constant up to this factor along `Λ`. -/
theorem outsideUpTo_of_links {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Λ : Finset (Site4D Nc)}
    {D B : (Link4D Nf → G) → ℝ} {b : ℝ} (hB : BddMeas B) (hB0 : ∀ U, 0 ≤ B U)
    (hBi : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, B (gaugeTransform4D g U) = B U)
    (hDi : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, D (gaugeTransform4D g U) = D U)
    (h : ∀ U U' : Link4D Nf → G, D U ≠ 0 → D U' ≠ 0 →
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U e = U' e) → B U ≤ Real.exp b * B U') :
    OutsideUpTo hNf Λ D b B := by
  refine ⟨hB, hB0, hBi, fun U U' hU hU' ho ↦ ?_⟩
  have c := fun V : Link4D Nf → G ↦ coarseGaugeOf_intraBlockTreeGauge hNf V
  rw [← hBi _ (c U) U, ← hBi _ (c U') U']
  refine h _ _ (by rw [hDi _ (c U) U]; exact hU) (by rw [hDi _ (c U') U']; exact hU')
    fun e he ↦ ?_
  rw [(treeGaugeFixedNonTree_props G hNf).2.2.2 U, (treeGaugeFixedNonTree_props G hNf).2.2.2 U']
  unfold extendTreeOne
  by_cases ht : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_eq_right (not_not.mpr ht), dite_eq_right (not_not.mpr ht)]
  · rw [dite_eq_left ht, dite_eq_left ht]
    exact congrFun ho ⟨⟨e, ht⟩, he⟩

/-- **A DENSITY WITH A FOUR-POINT INEQUALITY ACROSS THE RING `Γ`** with the inside `Λ_i`: bounded,
    measurable, nonnegative, unchanged under the gauge changes inside the blocks, and with
    `Z(i, o) Z(i', o') ≤ exp c Z(i, o') Z(i', o)` for its integrals `Z` over the links of the ring
    at all links `i`, `i'` inside and `o`, `o'` outside. -/
structure RingDensity (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Γ Λ_i : Finset (Site4D Nc))
    (D : (Link4D Nf → G) → ℝ) (c : ℝ) : Prop where
  disj : Disjoint Γ Λ_i
  meas : BddMeas D
  nonneg : ∀ U, 0 ≤ D U
  gauge : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
    ∀ U : Link4D Nf → G, D (gaugeTransform4D g U) = D U
  four : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
    ringMass hNf Γ Λ_i D W_i W_o * ringMass hNf Γ Λ_i D W_i' W_o' ≤
      Real.exp c * (ringMass hNf Γ Λ_i D W_i W_o' * ringMass hNf Γ Λ_i D W_i' W_o)

variable {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {Γ Λ_i : Finset (Site4D Nc)}
  {D : (Link4D Nf → G) → ℝ} {c : ℝ}

omit [T2Space G] in
/-- **THE MASSES AT TWO PLACES INSIDE** of a density and of the density times a function `B ≥ 0`
    constant up to the factor `exp b` along the ring and its inside: the two ratios differ by the
    factor `exp (c + b)`. -/
theorem RingDensity.massIn_ratio (h : RingDensity hNf Γ Λ_i D c) {B : (Link4D Nf → G) → ℝ}
    {b : ℝ} (hB : OutsideUpTo hNf (Γ ∪ Λ_i) D b B) (x x' : NonTreeIn4D Nc Nf hNf Λ_i → G) :
    massIn hNf Γ Λ_i (fun U ↦ B U * D U) x * massIn hNf Γ Λ_i D x' ≤
      Real.exp (c + b) * (massIn hNf Γ Λ_i (fun U ↦ B U * D U) x' * massIn hNf Γ Λ_i D x) := by
  have _ := isProb_in (G := G) hNf Γ
  have _ := isProb_out (G := G) hNf (Γ ∪ Λ_i)
  have hBD : BddMeas fun U ↦ B U * D U := bddMeas_mul hB.meas h.meas
  have ig : ∀ {F : (Link4D Nf → G) → ℝ}, BddMeas F → ∀ x y,
      Integrable (fun W ↦ F (glued hNf Γ Λ_i W x y)) (nonTreeInHaar4D G Nc Nf hNf Γ) :=
    fun {F} hF x y ↦ integrable_of_bddMeas _
      ⟨hF.1.comp ((continuous_glued hNf Γ Λ_i).comp
        (continuous_const.prodMk continuous_id : Continuous fun W ↦ ((x, y), W))).measurable,
        hF.2.choose, fun _ ↦ hF.2.choose_spec _⟩
  have m0 : ∀ x y, 0 ≤ ringMass hNf Γ Λ_i D x y := fun _ _ ↦ integral_nonneg fun _ ↦ h.nonneg _
  have mB0 : ∀ x y, 0 ≤ ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y := fun _ _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (hB.nonneg _) (h.nonneg _)
  -- at the same links outside
  have s1 : ∀ x x' y, ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y * ringMass hNf Γ Λ_i D x' y ≤
      ringMass hNf Γ Λ_i D x y *
        (Real.exp b * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y) := fun x x' y ↦ by
    have k := mul_integral_le (ν := nonTreeInHaar4D G Nc Nf hNf Γ) (ig hBD x y) (ig h.meas x' y)
      (ig h.meas x y) ((ig hBD x' y).const_mul (Real.exp b)) fun W W' ↦ by
        obtain ⟨U, hU⟩ : ∃ U, U = glued hNf Γ Λ_i W x y := ⟨_, rfl⟩
        obtain ⟨U', hU'⟩ : ∃ U', U' = glued hNf Γ Λ_i W' x' y := ⟨_, rfl⟩
        rw [← hU, ← hU']
        by_cases hD0 : D U = 0
        · rw [hD0, mul_zero, zero_mul, zero_mul]
        by_cases hD0' : D U' = 0
        · rw [hD0', mul_zero, mul_zero, mul_zero, mul_zero]
        have o1 : outsideOf hNf (Γ ∪ Λ_i) U = y := by
          rw [hU]
          exact outsideOf_glue hNf Γ Λ_i W x y
        have o2 : outsideOf hNf (Γ ∪ Λ_i) U' = y := by
          rw [hU']
          exact outsideOf_glue hNf Γ Λ_i W' x' y
        have k1 := mul_le_mul_of_nonneg_right (hB.osc U U' hD0 hD0' (o1.trans o2.symm))
          (mul_nonneg (h.nonneg U) (h.nonneg U'))
        calc B U * D U * D U' = B U * (D U * D U') := by ring
          _ ≤ Real.exp b * B U' * (D U * D U') := k1
          _ = D U * (Real.exp b * (B U' * D U')) := by ring
    rw [integral_const_mul] at k
    exact k
  -- a zero of the mass is a zero of the mass with the function
  obtain ⟨Cb, hCb⟩ := hB.meas.2
  have z1 : ∀ x y, ringMass hNf Γ Λ_i D x y = 0 →
      ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y = 0 := fun x y hz ↦ by
    refine le_antisymm ?_ (mB0 x y)
    have k : ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y ≤ Cb * ringMass hNf Γ Λ_i D x y := by
      unfold ringMass
      rw [← integral_const_mul]
      exact integral_mono (ig hBD x y) ((ig h.meas x y).const_mul Cb) fun W ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hCb _)) (h.nonneg _)
    rwa [hz, mul_zero] at k
  -- at two places outside
  have s2 : ∀ x x' y y', ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y * ringMass hNf Γ Λ_i D x' y' ≤
      Real.exp (c + b) * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y *
        ringMass hNf Γ Λ_i D x y' := fun x x' y y' ↦ by
    have k4 := h.four x x' y y'
    have r0 : 0 ≤ Real.exp (c + b) * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y *
        ringMass hNf Γ Λ_i D x y' :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (mB0 _ _)) (m0 _ _)
    rcases (m0 x' y).eq_or_lt with hz | hz
    · rw [← hz, mul_zero, mul_zero] at k4
      rcases mul_eq_zero.mp (le_antisymm k4 (mul_nonneg (m0 _ _) (m0 _ _))) with h0 | h0
      · rw [z1 x y h0, zero_mul]
        exact r0
      · rw [h0, mul_zero]
        exact r0
    · refine le_of_mul_le_mul_right ?_ hz
      calc ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y * ringMass hNf Γ Λ_i D x' y' *
            ringMass hNf Γ Λ_i D x' y =
          ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x y * ringMass hNf Γ Λ_i D x' y *
            ringMass hNf Γ Λ_i D x' y' := by ring
        _ ≤ ringMass hNf Γ Λ_i D x y *
            (Real.exp b * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y) *
              ringMass hNf Γ Λ_i D x' y' := mul_le_mul_of_nonneg_right (s1 x x' y) (m0 _ _)
        _ = Real.exp b * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y *
            (ringMass hNf Γ Λ_i D x y * ringMass hNf Γ Λ_i D x' y') := by ring
        _ ≤ Real.exp b * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y *
            (Real.exp c * (ringMass hNf Γ Λ_i D x y' * ringMass hNf Γ Λ_i D x' y)) :=
          mul_le_mul_of_nonneg_left k4 (mul_nonneg (Real.exp_pos _).le (mB0 _ _))
        _ = Real.exp (c + b) * ringMass hNf Γ Λ_i (fun U ↦ B U * D U) x' y *
            ringMass hNf Γ Λ_i D x y' * ringMass hNf Γ Λ_i D x' y := by
          rw [Real.exp_add]
          ring
  have io : ∀ {F : (Link4D Nf → G) → ℝ}, BddMeas F → ∀ x,
      Integrable (fun y ↦ ringMass hNf Γ Λ_i F x y) (nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i)) :=
    fun hF x ↦ integrable_of_bddMeas _ (bddMeas_row (bddMeas_ringMass hNf Γ Λ_i hF) x)
  have k := mul_integral_le (ν := nonTreeOutHaar4D G Nc Nf hNf (Γ ∪ Λ_i)) (io hBD x)
    (io h.meas x') ((io hBD x').const_mul (Real.exp (c + b))) (io h.meas x) (s2 x x')
  rw [integral_const_mul] at k
  exact k.trans (le_of_eq (mul_assoc _ _ _))

theorem RingDensity.integral_eq (h : RingDensity hNf Γ Λ_i D c) {A B : (Link4D Nf → G) → ℝ}
    (hA : RegionFn hNf Λ_i A) {b : ℝ} (hB : OutsideUpTo hNf (Γ ∪ Λ_i) D b B) :
    ∫ U, A U * (B U * D U) ∂(linkHaar4D G Nf) =
      ∫ x, readIn hNf Λ_i A x * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  rw [← integral_eq_massIn hNf h.disj (bddMeas_mul hB.meas h.meas) (fun g hg U ↦ by
    rw [hB.gauge g hg U, h.gauge g hg U]) (bddMeas_readIn hNf Λ_i hA.1)]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change A U * (B U * D U) = readIn hNf Λ_i A (insideOf hNf Λ_i U) * (B U * D U)
  rw [readIn_insideOf hA.2 U]

theorem RingDensity.integral_eq' (h : RingDensity hNf Γ Λ_i D c) {A : (Link4D Nf → G) → ℝ}
    (hA : RegionFn hNf Λ_i A) :
    ∫ U, A U * D U ∂(linkHaar4D G Nf) =
      ∫ x, readIn hNf Λ_i A x * massIn hNf Γ Λ_i D x ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  rw [← integral_eq_massIn hNf h.disj h.meas h.gauge (bddMeas_readIn hNf Λ_i hA.1)]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change A U * D U = readIn hNf Λ_i A (insideOf hNf Λ_i U) * D U
  rw [readIn_insideOf hA.2 U]

/-- **THE FOUR INTEGRALS** of two functions `A`, `A'` of the inside, with and without a function
    `B` that is constant up to the factor `exp b` along the ring and its inside. -/
theorem RingDensity.ratio (h : RingDensity hNf Γ Λ_i D c) {A A' B : (Link4D Nf → G) → ℝ}
    (hA : RegionFn hNf Λ_i A) (hA' : RegionFn hNf Λ_i A') (hA0 : ∀ U, 0 ≤ A U)
    (hA0' : ∀ U, 0 ≤ A' U) {b : ℝ} (hB : OutsideUpTo hNf (Γ ∪ Λ_i) D b B) :
    (∫ U, A U * (B U * D U) ∂(linkHaar4D G Nf)) * (∫ U, A' U * D U ∂(linkHaar4D G Nf)) ≤
      Real.exp (c + b) * ((∫ U, A' U * (B U * D U) ∂(linkHaar4D G Nf)) *
        ∫ U, A U * D U ∂(linkHaar4D G Nf)) := by
  have _ := isProb_in (G := G) hNf Λ_i
  have hBD : BddMeas fun U ↦ B U * D U := bddMeas_mul hB.meas h.meas
  have ii : ∀ {F E : (Link4D Nf → G) → ℝ}, RegionFn hNf Λ_i F → BddMeas E →
      Integrable (fun x ↦ readIn hNf Λ_i F x * massIn hNf Γ Λ_i E x)
        (nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun hF hE ↦
    integrable_of_bddMeas _ (bddMeas_mul (bddMeas_readIn hNf Λ_i hF.1)
      (bddMeas_massIn hNf Γ Λ_i hE))
  rw [h.integral_eq hA hB, h.integral_eq hA' hB, h.integral_eq' hA, h.integral_eq' hA']
  have k := mul_integral_le (ν := nonTreeInHaar4D G Nc Nf hNf Λ_i) (ii hA hBD) (ii hA' h.meas)
    ((ii hA h.meas).const_mul (Real.exp (c + b))) (ii hA' hBD) fun x x' ↦ by
      have k1 := mul_le_mul_of_nonneg_left (h.massIn_ratio hB x x')
        (mul_nonneg (hA0 (extendTreeOne (patchNonTree hNf Λ_i x fun _ ↦ 1)))
          (hA0' (extendTreeOne (patchNonTree hNf Λ_i x' fun _ ↦ 1))))
      calc readIn hNf Λ_i A x * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x *
            (readIn hNf Λ_i A' x' * massIn hNf Γ Λ_i D x') =
          readIn hNf Λ_i A x * readIn hNf Λ_i A' x' *
            (massIn hNf Γ Λ_i (fun U ↦ B U * D U) x * massIn hNf Γ Λ_i D x') := by ring
        _ ≤ readIn hNf Λ_i A x * readIn hNf Λ_i A' x' * (Real.exp (c + b) *
            (massIn hNf Γ Λ_i (fun U ↦ B U * D U) x' * massIn hNf Γ Λ_i D x)) := k1
        _ = Real.exp (c + b) * (readIn hNf Λ_i A x * massIn hNf Γ Λ_i D x) *
            (readIn hNf Λ_i A' x' * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x') := by ring
  rw [integral_const_mul] at k
  refine k.trans (le_of_eq ?_)
  ring

/-- **THE COVARIANCE ACROSS THE RING** of a function `A` of the inside and a function `B` that is
    constant up to the factor `exp b` along the ring and its inside. -/
theorem RingDensity.cov (h : RingDensity hNf Γ Λ_i D c) {A B : (Link4D Nf → G) → ℝ}
    (hA : RegionFn hNf Λ_i A) {b : ℝ} (hcb : 0 ≤ c + b)
    (hB : OutsideUpTo hNf (Γ ∪ Λ_i) D b B) :
    |(∫ U, A U * (B U * D U) ∂(linkHaar4D G Nf)) * (∫ U, D U ∂(linkHaar4D G Nf)) -
        (∫ U, A U * D U ∂(linkHaar4D G Nf)) * ∫ U, B U * D U ∂(linkHaar4D G Nf)| ≤
      (Real.exp (c + b) - 1) * ((∫ U, |A U| * D U ∂(linkHaar4D G Nf)) *
        ∫ U, B U * D U ∂(linkHaar4D G Nf)) := by
  have _ := isProb_in (G := G) hNf Λ_i
  have _ := isProb_out (G := G) hNf (Γ ∪ Λ_i)
  have hBD : BddMeas fun U ↦ B U * D U := bddMeas_mul hB.meas h.meas
  have i1 := regionFn_const (G := G) hNf Λ_i 1
  have ii : ∀ {F E : (Link4D Nf → G) → ℝ}, RegionFn hNf Λ_i F → BddMeas E →
      Integrable (fun x ↦ readIn hNf Λ_i F x * massIn hNf Γ Λ_i E x)
        (nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun hF hE ↦
    integrable_of_bddMeas _ (bddMeas_mul (bddMeas_readIn hNf Λ_i hF.1)
      (bddMeas_massIn hNf Γ Λ_i hE))
  have e0 : ∫ U, D U ∂(linkHaar4D G Nf) = ∫ U, 1 * D U ∂(linkHaar4D G Nf) := by
    simp only [one_mul]
  have e1 : ∫ U, B U * D U ∂(linkHaar4D G Nf) = ∫ U, 1 * (B U * D U) ∂(linkHaar4D G Nf) := by
    simp only [one_mul]
  rw [e0, e1, h.integral_eq hA hB, h.integral_eq i1 hB, h.integral_eq' hA,
    h.integral_eq' i1, h.integral_eq' hA.abs]
  have M0 : ∀ x, 0 ≤ massIn hNf Γ Λ_i D x := fun _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ h.nonneg _
  have MB0 : ∀ x, 0 ≤ massIn hNf Γ Λ_i (fun U ↦ B U * D U) x := fun _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hB.nonneg _) (h.nonneg _)
  have k := abs_mul_integral_sub_le (ν := nonTreeInHaar4D G Nc Nf hNf Λ_i) (ii hA hBD)
    (ii i1 h.meas) (ii hA h.meas) (ii i1 hBD)
    ((ii hA.abs h.meas).const_mul (Real.exp (c + b) - 1)) (ii i1 hBD) fun x x' ↦ by
      change |readIn hNf Λ_i A x * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x *
          (1 * massIn hNf Γ Λ_i D x') - readIn hNf Λ_i A x * massIn hNf Γ Λ_i D x *
            (1 * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x')| ≤
        (Real.exp (c + b) - 1) * (|readIn hNf Λ_i A x| * massIn hNf Γ Λ_i D x) *
          (1 * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x')
      have e : readIn hNf Λ_i A x * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x *
          (1 * massIn hNf Γ Λ_i D x') - readIn hNf Λ_i A x * massIn hNf Γ Λ_i D x *
            (1 * massIn hNf Γ Λ_i (fun U ↦ B U * D U) x') =
          readIn hNf Λ_i A x * (massIn hNf Γ Λ_i (fun U ↦ B U * D U) x * massIn hNf Γ Λ_i D x' -
            massIn hNf Γ Λ_i (fun U ↦ B U * D U) x' * massIn hNf Γ Λ_i D x) := by ring
      have k1 := abs_sub_le_of_ratio (mul_nonneg (MB0 x) (M0 x')) (mul_nonneg (MB0 x') (M0 x))
        (Real.one_le_exp hcb) (h.massIn_ratio hB x x') (h.massIn_ratio hB x' x)
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left k1 (abs_nonneg _)).trans (le_of_eq ?_)
      ring
  rw [integral_const_mul] at k
  refine k.trans (le_of_eq ?_)
  ring

/-! ## Section 4. The covariance under the law of a density with a cutoff -/

/-- The mean of a function under the law of a density. -/
def densMean (ρ f : (Link4D Nf → G) → ℝ) : ℝ :=
  (∫ U, f U * ρ U ∂(linkHaar4D G Nf)) / ∫ U, ρ U ∂(linkHaar4D G Nf)

variable {ρ χ : (Link4D Nf → G) → ℝ}

omit [T2Space G] [SecondCountableTopology G] in
theorem densMean_add (hρ : BddMeas ρ) {f g : (Link4D Nf → G) → ℝ} (hf : BddMeas f)
    (hg : BddMeas g) : densMean ρ (fun U ↦ f U + g U) = densMean ρ f + densMean ρ g := by
  have h : ∫ U, (f U + g U) * ρ U ∂(linkHaar4D G Nf) =
      (∫ U, f U * ρ U ∂(linkHaar4D G Nf)) + ∫ U, g U * ρ U ∂(linkHaar4D G Nf) := by
    rw [← integral_add (integrable_of_bddMeas _ (bddMeas_mul hf hρ))
      (integrable_of_bddMeas _ (bddMeas_mul hg hρ))]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ add_mul _ _ _)
  unfold densMean
  rw [h, add_div]

omit [T2Space G] [SecondCountableTopology G] in
theorem densMean_mono (hρ : BddMeas ρ) (hρ0 : ∀ U, 0 ≤ ρ U) {f g : (Link4D Nf → G) → ℝ}
    (hf : BddMeas f) (hg : BddMeas g) (hfg : ∀ U, f U ≤ g U) : densMean ρ f ≤ densMean ρ g := by
  unfold densMean
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg hρ0)
  exact integral_mono (integrable_of_bddMeas _ (bddMeas_mul hf hρ))
    (integrable_of_bddMeas _ (bddMeas_mul hg hρ))
    fun U ↦ mul_le_mul_of_nonneg_right (hfg U) (hρ0 U)

omit [T2Space G] [SecondCountableTopology G] in
theorem abs_densMean_le (hρ0 : ∀ U, 0 ≤ ρ U) (f : (Link4D Nf → G) → ℝ) :
    |densMean ρ f| ≤ densMean ρ fun U ↦ |f U| := by
  have h0 : 0 ≤ ∫ U, ρ U ∂(linkHaar4D G Nf) := integral_nonneg hρ0
  unfold densMean
  rw [abs_div, abs_of_nonneg h0]
  refine div_le_div_of_nonneg_right ?_ h0
  refine (MeasureTheory.abs_integral_le_integral_abs).trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun U ↦ by
    change |f U * ρ U| = |f U| * ρ U
    rw [abs_mul, abs_of_nonneg (hρ0 U)])

omit [T2Space G] [SecondCountableTopology G] in
theorem densMean_nonneg (hρ0 : ∀ U, 0 ≤ ρ U) {f : (Link4D Nf → G) → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ densMean ρ f :=
  div_nonneg (integral_nonneg fun U ↦ mul_nonneg (hf U) (hρ0 U)) (integral_nonneg hρ0)

/-- The arithmetic of a covariance with a cutoff. -/
theorem cov_cutoff_arith {x xc xw a ac aw b bc bw e q K A' B' w wa wb : ℝ} (hx : x = xc + xw)
    (ha : a = ac + aw) (hb : b = bc + bw) (hxw : |xw| ≤ w) (haw : |aw| ≤ wa) (hbw : |bw| ≤ wb)
    (hac : |ac| ≤ A') (hbc : |bc| ≤ B') (hbB : |b| ≤ B') (hq : q < 1) (he : 1 - q ≤ e)
    (he1 : e ≤ 1) (hK : 0 ≤ K) (hR : |xc * e - ac * bc| ≤ K * (A' * B')) :
    |x - a * b| ≤ (K + q) / (1 - q) * (A' * B') + w + (wa * B' + A' * wb) := by
  have hq0 : 0 < 1 - q := by linarith
  have he0 : 0 < e := hq0.trans_le he
  have hen : e ≠ 0 := he0.ne'
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans hac
  have hB0 : 0 ≤ B' := (abs_nonneg _).trans hbc
  have hAB : 0 ≤ A' * B' := mul_nonneg hA0 hB0
  have hacbc : |ac * bc| ≤ A' * B' := by
    rw [abs_mul]
    exact mul_le_mul hac hbc (abs_nonneg _) hA0
  have h1 : |xc - ac * bc / e| ≤ K * (A' * B') / (1 - q) := by
    have e1 : xc - ac * bc / e = (xc * e - ac * bc) / e :=
      eq_div_of_mul_eq hen (by rw [sub_mul, div_mul_cancel₀ _ hen])
    rw [e1, abs_div, abs_of_pos he0]
    exact div_le_div₀ (mul_nonneg hK hAB) hR hq0 he
  have h2 : |ac * bc / e - ac * bc| ≤ q * (A' * B') / (1 - q) := by
    have e1 : ac * bc / e - ac * bc = ac * bc * (1 - e) / e :=
      eq_div_of_mul_eq hen (by
        rw [sub_mul, div_mul_cancel₀ _ hen]
        ring)
    rw [e1, abs_div, abs_of_pos he0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - e)]
    refine div_le_div₀ (mul_nonneg (by linarith) hAB) ?_ hq0 he
    calc |ac * bc| * (1 - e) ≤ A' * B' * q :=
          mul_le_mul hacbc (by linarith) (by linarith) hAB
      _ = q * (A' * B') := by ring
  have h3 : |ac * bc - a * b| ≤ wa * B' + A' * wb := by
    have e1 : ac * bc - a * b = -(aw * b) - ac * bw := by
      rw [ha, hb]
      ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul]
      exact mul_le_mul haw hbB (abs_nonneg _) ((abs_nonneg _).trans haw)
    · rw [abs_mul]
      exact mul_le_mul hac hbw (abs_nonneg _) hA0
  have e2 : x - a * b = (xc - ac * bc / e) + (ac * bc / e - ac * bc) + xw + (ac * bc - a * b) := by
    rw [hx]
    ring
  have e3 : (K + q) / (1 - q) * (A' * B') = K * (A' * B') / (1 - q) + q * (A' * B') / (1 - q) := by
    ring
  rw [e2, e3]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) hxw)) h3)

/-- **THE COVARIANCE OF A FUNCTION `A` OF THE INSIDE AND A FUNCTION `B` CONSTANT UP TO `exp b`
    ALONG THE RING AND ITS INSIDE, UNDER THE LAW OF A DENSITY `ρ`**, when `ρ` times a cutoff `χ` has
    a four-point inequality across the ring with the number `c` and the mean of the cutoff UNDER
    THIS LAW is at least `1 - q`: the number `(exp (c + b) - 1 + q) / (1 - q)` times the product of
    the means of `|A|` and `B`, and three means over the place where the cutoff fails. -/
theorem densMean_cov_le (hρ : BddMeas ρ) (hρ0 : ∀ U, 0 ≤ ρ U)
    (hZ : 0 < ∫ U, ρ U ∂(linkHaar4D G Nf)) (hχ : IsCutoff χ)
    (h : RingDensity hNf Γ Λ_i (fun U ↦ ρ U * χ U) c) {b : ℝ} (hcb : 0 ≤ c + b) {q : ℝ}
    (hq : q < 1) (hcost : 1 - q ≤ densMean ρ χ) {A B : (Link4D Nf → G) → ℝ}
    (hA : RegionFn hNf Λ_i A)
    (hB : OutsideUpTo hNf (Γ ∪ Λ_i) (fun U ↦ ρ U * χ U) b B) :
    |densMean ρ (fun U ↦ A U * B U) - densMean ρ A * densMean ρ B| ≤
      (Real.exp (c + b) - 1 + q) / (1 - q) * (densMean ρ (fun U ↦ |A U|) * densMean ρ B) +
        densMean ρ (fun U ↦ (1 - χ U) * (|A U| * B U)) +
        (densMean ρ (fun U ↦ (1 - χ U) * |A U|) * densMean ρ B +
          densMean ρ (fun U ↦ |A U|) * densMean ρ fun U ↦ (1 - χ U) * B U) := by
  have hBabs : (fun U ↦ |B U|) = B := funext fun U ↦ abs_of_nonneg (hB.nonneg U)
  have hχb : BddMeas χ := ⟨hχ.meas, 1, fun U ↦ by
    rw [abs_of_nonneg (hχ.nonneg U)]
    exact hχ.le_one U⟩
  have hωb : BddMeas fun U ↦ 1 - χ U := by
    have k := bddMeas_add (bddMeas_const (Ω := Link4D Nf → G) 1) (bddMeas_const_mul (-1) hχb)
    have e : (fun U ↦ 1 - χ U) = fun U ↦ 1 + -1 * χ U := funext fun U ↦ by ring
    rw [e]
    exact k
  have hω0 : ∀ U, 0 ≤ 1 - χ U := fun U ↦ by linarith [hχ.le_one U]
  -- a function splits into its parts where the cutoff holds and where it fails
  have hsplit : ∀ {F : (Link4D Nf → G) → ℝ}, BddMeas F →
      densMean ρ F = densMean ρ (fun U ↦ F U * χ U) + densMean ρ fun U ↦ (1 - χ U) * F U :=
    fun {F} hF ↦ by
      rw [← densMean_add hρ (bddMeas_mul hF hχb) (bddMeas_mul hωb hF)]
      exact congrArg _ (funext fun U ↦ by ring)
  have hfail : ∀ F : (Link4D Nf → G) → ℝ,
      |densMean ρ fun U ↦ (1 - χ U) * F U| ≤ densMean ρ fun U ↦ (1 - χ U) * |F U| := fun F ↦ by
    refine (abs_densMean_le hρ0 _).trans (le_of_eq (congrArg _ (funext fun U ↦ ?_)))
    rw [abs_mul, abs_of_nonneg (hω0 U)]
  have hhold : ∀ {F : (Link4D Nf → G) → ℝ}, BddMeas F →
      densMean ρ (fun U ↦ |F U| * χ U) ≤ densMean ρ fun U ↦ |F U| := fun {F} hF ↦
    densMean_mono hρ hρ0 (bddMeas_mul (bddMeas_abs' hF) hχb) (bddMeas_abs' hF)
      fun U ↦ mul_le_of_le_one_right (abs_nonneg _) (hχ.le_one U)
  have hhold' : ∀ {F : (Link4D Nf → G) → ℝ}, BddMeas F →
      |densMean ρ fun U ↦ F U * χ U| ≤ densMean ρ fun U ↦ |F U| := fun {F} hF ↦ by
    refine ((abs_densMean_le hρ0 _).trans (le_of_eq (congrArg _ (funext fun U ↦ ?_)))).trans
      (hhold hF)
    rw [abs_mul, abs_of_nonneg (hχ.nonneg U)]
  have hAB : BddMeas fun U ↦ A U * B U := bddMeas_mul hA.1 hB.meas
  have he1 : densMean ρ χ ≤ 1 := by
    unfold densMean
    rw [div_le_one hZ]
    exact integral_mono (integrable_of_bddMeas _ (bddMeas_mul hχb hρ)) (integrable_of_bddMeas _ hρ)
      fun U ↦ mul_le_of_le_one_left (hρ0 U) (hχ.le_one U)
  -- the covariance where the cutoff holds
  have hR : |densMean ρ (fun U ↦ A U * B U * χ U) * densMean ρ χ -
      densMean ρ (fun U ↦ A U * χ U) * densMean ρ fun U ↦ B U * χ U| ≤
        (Real.exp (c + b) - 1) *
          (densMean ρ (fun U ↦ |A U|) * densMean ρ fun U ↦ |B U|) := by
    have k := h.cov hA hcb hB
    have hK : 0 ≤ Real.exp (c + b) - 1 := by linarith [Real.one_le_exp hcb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul (hhold hA.1) (hhold hB.meas)
      (densMean_nonneg hρ0 fun U ↦ mul_nonneg (abs_nonneg _) (hχ.nonneg U))
      (densMean_nonneg hρ0 fun U ↦ abs_nonneg _)) hK)
    have t : ∀ F : (Link4D Nf → G) → ℝ, ∫ U, F U * (ρ U * χ U) ∂(linkHaar4D G Nf) =
        ∫ U, F U * χ U * ρ U ∂(linkHaar4D G Nf) := fun F ↦
      integral_congr_ae (Eventually.of_forall fun U ↦ by ring)
    have t0 : ∫ U, ρ U * χ U ∂(linkHaar4D G Nf) = ∫ U, χ U * ρ U ∂(linkHaar4D G Nf) :=
      integral_congr_ae (Eventually.of_forall fun U ↦ mul_comm _ _)
    have t2 : ∫ U, A U * (B U * (ρ U * χ U)) ∂(linkHaar4D G Nf) =
        ∫ U, A U * B U * χ U * ρ U ∂(linkHaar4D G Nf) :=
      integral_congr_ae (Eventually.of_forall fun U ↦ by ring)
    have t3 : ∫ U, B U * (ρ U * χ U) ∂(linkHaar4D G Nf) =
        ∫ U, |B U| * χ U * ρ U ∂(linkHaar4D G Nf) := by
      rw [t B]
      exact integral_congr_ae (Eventually.of_forall fun U ↦ by
        change B U * χ U * ρ U = |B U| * χ U * ρ U
        rw [abs_of_nonneg (hB.nonneg U)])
    have t4 : ∫ U, |B U| * χ U * ρ U ∂(linkHaar4D G Nf) =
        ∫ U, B U * χ U * ρ U ∂(linkHaar4D G Nf) := t3.symm.trans (t B)
    rw [t2, t A, t fun U ↦ |A U|, t3, t0] at k
    nth_rewrite 1 [t4] at k
    unfold densMean
    obtain ⟨Z, hZe⟩ : ∃ Z, Z = ∫ U, ρ U ∂(linkHaar4D G Nf) := ⟨_, rfl⟩
    rw [← hZe] at hZ ⊢
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← sub_div, abs_div,
      abs_of_pos (mul_pos hZ hZ), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right k (mul_pos hZ hZ).le
  have hK : 0 ≤ Real.exp (c + b) - 1 := by linarith [Real.one_le_exp hcb]
  have hxw : |densMean ρ fun U ↦ (1 - χ U) * (A U * B U)| ≤
      densMean ρ fun U ↦ (1 - χ U) * (|A U| * |B U|) := by
    refine (hfail _).trans (le_of_eq (congrArg _ (funext fun U ↦ ?_)))
    rw [abs_mul]
  have main := cov_cutoff_arith (hsplit hAB) (hsplit hA.1) (hsplit hB.meas) hxw (hfail A)
    (hfail B) (hhold' hA.1) (hhold' hB.meas) (abs_densMean_le hρ0 B) hq hcost he1 hK hR
  have hw : (fun U ↦ (1 - χ U) * |B U|) = fun U ↦ (1 - χ U) * B U := funext fun U ↦ by
    rw [abs_of_nonneg (hB.nonneg U)]
  have hw' : (fun U ↦ (1 - χ U) * (|A U| * |B U|)) = fun U ↦ (1 - χ U) * (|A U| * B U) :=
    funext fun U ↦ by rw [abs_of_nonneg (hB.nonneg U)]
  rw [hBabs, hw, hw'] at main
  exact main

/-! ## Section 5. The four-point inequality of the weight of the next level -/

/-- The arithmetic of four numbers, each within the factor `exp (-η)` of a second one. -/
theorem abs_log_fourPoint_arith {z00 z10 z01 z11 y00 y10 y01 y11 c η : ℝ} (h00 : 0 < z00)
    (h10 : 0 < z10) (h01 : 0 < z01) (h11 : 0 < z11) (l00 : Real.exp (-η) * z00 ≤ y00)
    (l10 : Real.exp (-η) * z10 ≤ y10) (l01 : Real.exp (-η) * z01 ≤ y01)
    (l11 : Real.exp (-η) * z11 ≤ y11) (u00 : y00 ≤ z00) (u10 : y10 ≤ z10) (u01 : y01 ≤ z01)
    (u11 : y11 ≤ z11) (h1 : y11 * y00 ≤ Real.exp c * (y10 * y01))
    (h2 : y10 * y01 ≤ Real.exp c * (y11 * y00)) :
    |Real.log z11 - Real.log z10 - Real.log z01 + Real.log z00| ≤ c + 2 * η := by
  have low : ∀ {z y : ℝ}, 0 < z → Real.exp (-η) * z ≤ y → 0 < y ∧ Real.log z - η ≤ Real.log y :=
    fun {z y} hz hy ↦ by
      have k := Real.log_le_log (mul_pos (Real.exp_pos _) hz) hy
      rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp] at k
      exact ⟨(mul_pos (Real.exp_pos _) hz).trans_le hy, by linarith⟩
  obtain ⟨p00, a00⟩ := low h00 l00
  obtain ⟨p10, a10⟩ := low h10 l10
  obtain ⟨p01, a01⟩ := low h01 l01
  obtain ⟨p11, a11⟩ := low h11 l11
  have b00 := Real.log_le_log p00 u00
  have b10 := Real.log_le_log p10 u10
  have b01 := Real.log_le_log p01 u01
  have b11 := Real.log_le_log p11 u11
  have k1 := Real.log_le_log (mul_pos p11 p00) h1
  have k2 := Real.log_le_log (mul_pos p10 p01) h2
  rw [Real.log_mul p11.ne' p00.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos p10 p01).ne',
    Real.log_exp, Real.log_mul p10.ne' p01.ne'] at k1
  rw [Real.log_mul p10.ne' p01.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos p11 p00).ne',
    Real.log_exp, Real.log_mul p11.ne' p00.ne'] at k2
  rw [abs_le]
  constructor <;> linarith

/-- **FROM THE FOUR-POINT INEQUALITY OF A DENSITY ACROSS A RING TO THAT OF ITS FOUR INTEGRALS** with
    a function `f` of the inside and a function `g` constant up to `exp b` along the ring and its
    inside: the number `c` passes with the factor one, and the price of the cutoff, asked under
    each of the four laws, enters twice. -/
theorem abs_log_integrals_fourPoint_le (hρ : BddMeas ρ) (hρ0 : ∀ U, 0 ≤ ρ U) (hχ : IsCutoff χ)
    (h : RingDensity hNf Γ Λ_i (fun U ↦ ρ U * χ U) c) {f g : (Link4D Nf → G) → ℝ}
    (hf : RegionFn hNf Λ_i f) (hf0 : ∀ U, 0 ≤ f U) {b : ℝ}
    (hg : OutsideUpTo hNf (Γ ∪ Λ_i) (fun U ↦ ρ U * χ U) b g) {η : ℝ}
    (hz00 : 0 < ∫ U, ρ U ∂(linkHaar4D G Nf)) (hz10 : 0 < ∫ U, f U * ρ U ∂(linkHaar4D G Nf))
    (hz01 : 0 < ∫ U, g U * ρ U ∂(linkHaar4D G Nf))
    (hz11 : 0 < ∫ U, f U * (g U * ρ U) ∂(linkHaar4D G Nf))
    (hc00 : Real.exp (-η) * ∫ U, ρ U ∂(linkHaar4D G Nf) ≤ ∫ U, ρ U * χ U ∂(linkHaar4D G Nf))
    (hc10 : Real.exp (-η) * ∫ U, f U * ρ U ∂(linkHaar4D G Nf) ≤
      ∫ U, f U * (ρ U * χ U) ∂(linkHaar4D G Nf))
    (hc01 : Real.exp (-η) * ∫ U, g U * ρ U ∂(linkHaar4D G Nf) ≤
      ∫ U, g U * (ρ U * χ U) ∂(linkHaar4D G Nf))
    (hc11 : Real.exp (-η) * ∫ U, f U * (g U * ρ U) ∂(linkHaar4D G Nf) ≤
      ∫ U, f U * (g U * (ρ U * χ U)) ∂(linkHaar4D G Nf)) :
    |Real.log (∫ U, f U * (g U * ρ U) ∂(linkHaar4D G Nf)) -
        Real.log (∫ U, f U * ρ U ∂(linkHaar4D G Nf)) -
        Real.log (∫ U, g U * ρ U ∂(linkHaar4D G Nf)) +
        Real.log (∫ U, ρ U ∂(linkHaar4D G Nf))| ≤ c + b + 2 * η := by
  have i1 := regionFn_const (G := G) hNf Λ_i 1
  have n1 : ∀ _ : Link4D Nf → G, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hχb : BddMeas χ := ⟨hχ.meas, 1, fun U ↦ by
    rw [abs_of_nonneg (hχ.nonneg U)]
    exact hχ.le_one U⟩
  have hD : BddMeas fun U ↦ ρ U * χ U := bddMeas_mul hρ hχb
  have le1 : ∀ U, ρ U * χ U ≤ ρ U := fun U ↦ mul_le_of_le_one_right (hρ0 U) (hχ.le_one U)
  have u00 : ∫ U, ρ U * χ U ∂(linkHaar4D G Nf) ≤ ∫ U, ρ U ∂(linkHaar4D G Nf) :=
    integral_mono (integrable_of_bddMeas _ hD) (integrable_of_bddMeas _ hρ) le1
  have u10 : ∫ U, f U * (ρ U * χ U) ∂(linkHaar4D G Nf) ≤ ∫ U, f U * ρ U ∂(linkHaar4D G Nf) :=
    integral_mono (integrable_of_bddMeas _ (bddMeas_mul hf.1 hD))
      (integrable_of_bddMeas _ (bddMeas_mul hf.1 hρ)) fun U ↦
        mul_le_mul_of_nonneg_left (le1 U) (hf0 U)
  have u01 : ∫ U, g U * (ρ U * χ U) ∂(linkHaar4D G Nf) ≤ ∫ U, g U * ρ U ∂(linkHaar4D G Nf) :=
    integral_mono (integrable_of_bddMeas _ (bddMeas_mul hg.meas hD))
      (integrable_of_bddMeas _ (bddMeas_mul hg.meas hρ)) fun U ↦
        mul_le_mul_of_nonneg_left (le1 U) (hg.nonneg U)
  have u11 : ∫ U, f U * (g U * (ρ U * χ U)) ∂(linkHaar4D G Nf) ≤
      ∫ U, f U * (g U * ρ U) ∂(linkHaar4D G Nf) :=
    integral_mono (integrable_of_bddMeas _ (bddMeas_mul hf.1 (bddMeas_mul hg.meas hD)))
      (integrable_of_bddMeas _ (bddMeas_mul hf.1 (bddMeas_mul hg.meas hρ))) fun U ↦
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le1 U) (hg.nonneg U)) (hf0 U)
  have e0 : ∫ U, 1 * (ρ U * χ U) ∂(linkHaar4D G Nf) = ∫ U, ρ U * χ U ∂(linkHaar4D G Nf) := by
    simp only [one_mul]
  have e1 : ∫ U, 1 * (g U * (ρ U * χ U)) ∂(linkHaar4D G Nf) =
      ∫ U, g U * (ρ U * χ U) ∂(linkHaar4D G Nf) := by
    simp only [one_mul]
  have k1 := h.ratio hf i1 hf0 n1 hg
  have k2 := h.ratio i1 hf n1 hf0 hg
  rw [e0, e1] at k1 k2
  refine abs_log_fourPoint_arith hz00 hz10 hz01 hz11 hc00 hc10 hc01 hc11 u00 u10 u01 u11 ?_ ?_
  · rw [mul_comm (∫ U, f U * (ρ U * χ U) ∂(linkHaar4D G Nf))]
    exact k1
  · rw [mul_comm (∫ U, f U * (ρ U * χ U) ∂(linkHaar4D G Nf))]
    exact k2

/-! ## Section 6. A step with any link kernel -/

variable {k : Link4D Nc → (Link4D Nf → G) → G → ℝ} {R : Link4D Nc → Finset (Site4D Nc)}

/-- The price of a cutoff at a coarse field, read on the integrals. -/
theorem exp_mul_kerStepWeight_le (hk : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {q η : ℝ} (hη : Real.exp (-η) ≤ 1 - q)
    {V : Link4D Nc → G} (hcost : 1 - q ≤ kerStepMean G k W χ V) :
    Real.exp (-η) * kerStepWeight G k W V ≤
      ∫ U, kerOf k U V * W U * χ U ∂(linkHaar4D G Nf) := by
  have hz := hk.kerStepWeight_pos G hW hWpos V
  unfold kerStepMean at hcost
  rw [le_div_iff₀ hz] at hcost
  exact (mul_le_mul_of_nonneg_right hη hz.le).trans hcost

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean under the law of the held weight is the mean of the step. -/
theorem densMean_held (W F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    densMean (heldWeight k W V) F = kerStepMean G k W F V := by
  unfold densMean kerStepMean
  have e : ∫ U, F U * heldWeight k W V U ∂(linkHaar4D G Nf) =
      ∫ U, kerOf k U V * W U * F U ∂(linkHaar4D G Nf) :=
    integral_congr_ae (Eventually.of_forall fun U ↦ mul_comm _ _)
  rw [e]
  rfl

omit [IsTopologicalGroup G] [T2Space G] in
/-- The quotient of the kernel at two coarse fields that differ on links read inside a region is a
    nonnegative function of the region. -/
theorem regionFn_kerQuot (hk : LinkKernel hNf k R) {V V' : Link4D Nc → G}
    {Λ : Finset (Site4D Nc)} (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → R ℓ ⊆ Λ) :
    RegionFn hNf Λ (fun U : Link4D Nf → G ↦ kerOf k U V' / kerOf k U V) ∧
      ∀ U : Link4D Nf → G, 0 ≤ kerOf k U V' / kerOf k U V :=
  ⟨⟨bddMeas_of_continuous ((hk.continuous_kerOf V').div (hk.continuous_kerOf V)
    fun U ↦ (hk.kerOf_pos U V).ne'), hk.kerQuot_reads Λ hV⟩,
    fun U ↦ (div_pos (hk.kerOf_pos U V') (hk.kerOf_pos U V)).le⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
/-- The quotient of the kernel at `V'` and `V` times the held weight at `V` is the held weight at
    `V'`. -/
theorem kerQuot_mul_held (hk : LinkKernel hNf k R) (W : (Link4D Nf → G) → ℝ)
    (V V' : Link4D Nc → G) (U : Link4D Nf → G) :
    kerOf k U V' / kerOf k U V * heldWeight k W V U = heldWeight k W V' U := by
  unfold heldWeight
  rw [← mul_assoc, div_mul_cancel₀ _ (hk.kerOf_pos U V).ne']

/-- **THE MEAN OF A STEP OF A CUT FUNCTION IS CONSTANT ALONG THE HOLE OF THE NEXT LEVEL, UP TO THE
    SUM OF THE NUMBERS**: for a function `B` constant up to `exp b` along the ring and its inside,
    and two coarse fields `V`, `V'` that differ on links read inside the ring alone, the mean of
    `χ B` at `V'` is at most `exp (c + b + η)` times that at `V`, with `c` the number of the
    density at `V` with the cutoff `χ` and `1 - q ≥ exp (-η)`, `1 - q` a lower bound of the mean of
    the cutoff under the step AT `V`. -/
theorem kerStepMean_cut_le_of_ring (hk : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {V V' : Link4D Nc → G} (hχ : IsCutoff χ)
    (h : RingDensity hNf Γ Λ_i (fun U ↦ heldWeight k W V U * χ U) c)
    {B : (Link4D Nf → G) → ℝ} {b : ℝ}
    (hB : OutsideUpTo hNf (Γ ∪ Λ_i) (fun U ↦ heldWeight k W V U * χ U) b B) {q η : ℝ}
    (hη : Real.exp (-η) ≤ 1 - q) (hcost : 1 - q ≤ kerStepMean G k W χ V)
    (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → R ℓ ⊆ Λ_i) :
    kerStepMean G k W (fun U ↦ χ U * B U) V' ≤
      Real.exp (c + b + η) * kerStepMean G k W (fun U ↦ χ U * B U) V := by
  obtain ⟨hf, hf0⟩ := regionFn_kerQuot hk hV
  have i1 := regionFn_const (G := G) hNf Λ_i 1
  have hχb : BddMeas χ := ⟨hχ.meas, 1, fun U ↦ by
    rw [abs_of_nonneg (hχ.nonneg U)]
    exact hχ.le_one U⟩
  have hρ : ∀ X : Link4D Nc → G, BddMeas (heldWeight k W X) := fun X ↦
    bddMeas_of_continuous (hk.continuous_held hW X)
  have hz := hk.kerStepWeight_pos G hW hWpos V
  have hz' := hk.kerStepWeight_pos G hW hWpos V'
  have k0 := h.ratio hf i1 hf0 (fun _ ↦ zero_le_one) hB
  -- the four integrals
  have a1 : ∫ U, kerOf k U V' / kerOf k U V * (B U * (heldWeight k W V U * χ U))
      ∂(linkHaar4D G Nf) = ∫ U, kerOf k U V' * W U * (χ U * B U) ∂(linkHaar4D G Nf) :=
    integral_congr_ae (Eventually.of_forall fun U ↦ by
      have e := kerQuot_mul_held hk W V V' U
      change kerOf k U V' / kerOf k U V * (B U * (heldWeight k W V U * χ U)) =
        heldWeight k W V' U * (χ U * B U)
      rw [← e]
      ring)
  have a2 : ∫ U, 1 * (heldWeight k W V U * χ U) ∂(linkHaar4D G Nf) =
      ∫ U, kerOf k U V * W U * χ U ∂(linkHaar4D G Nf) := by
    simp only [one_mul]
    rfl
  have a3 : ∫ U, 1 * (B U * (heldWeight k W V U * χ U)) ∂(linkHaar4D G Nf) =
      ∫ U, kerOf k U V * W U * (χ U * B U) ∂(linkHaar4D G Nf) :=
    integral_congr_ae (Eventually.of_forall fun U ↦ by
      change 1 * (B U * (heldWeight k W V U * χ U)) = heldWeight k W V U * (χ U * B U)
      ring)
  have a4 : ∫ U, kerOf k U V' / kerOf k U V * (heldWeight k W V U * χ U) ∂(linkHaar4D G Nf) ≤
      kerStepWeight G k W V' := by
    refine integral_mono (integrable_of_bddMeas _ (bddMeas_mul hf.1 (bddMeas_mul (hρ V) hχb)))
      (integrable_of_bddMeas _ (hρ V')) fun U ↦ ?_
    change kerOf k U V' / kerOf k U V * (heldWeight k W V U * χ U) ≤ heldWeight k W V' U
    rw [← mul_assoc, kerQuot_mul_held hk W V V' U]
    exact mul_le_of_le_one_right (hk.held_pos hWpos V' U).le (hχ.le_one U)
  have hI0 : 0 ≤ ∫ U, kerOf k U V * W U * (χ U * B U) ∂(linkHaar4D G Nf) :=
    integral_nonneg fun U ↦ mul_nonneg (hk.held_pos hWpos V U).le
      (mul_nonneg (hχ.nonneg U) (hB.nonneg U))
  have hI0' : 0 ≤ ∫ U, kerOf k U V' * W U * (χ U * B U) ∂(linkHaar4D G Nf) :=
    integral_nonneg fun U ↦ mul_nonneg (hk.held_pos hWpos V' U).le
      (mul_nonneg (hχ.nonneg U) (hB.nonneg U))
  rw [a1, a2, a3] at k0
  have price := exp_mul_kerStepWeight_le (χ := χ) hk hW hWpos hη hcost
  unfold kerStepMean
  rw [div_le_iff₀ hz', ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hz]
  have e1 : Real.exp (c + b + η) = Real.exp η * Real.exp (c + b) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (∫ U, kerOf k U V' * W U * (χ U * B U) ∂(linkHaar4D G Nf)) * kerStepWeight G k W V =
        Real.exp η * ((∫ U, kerOf k U V' * W U * (χ U * B U) ∂(linkHaar4D G Nf)) *
          (Real.exp (-η) * kerStepWeight G k W V)) := by
        rw [mul_left_comm (∫ U, kerOf k U V' * W U * (χ U * B U) ∂(linkHaar4D G Nf)),
          ← mul_assoc (Real.exp η), e2, one_mul]
    _ ≤ Real.exp η * (Real.exp (c + b) *
          ((∫ U, kerOf k U V * W U * (χ U * B U) ∂(linkHaar4D G Nf)) *
            kerStepWeight G k W V')) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left price hI0').trans (k0.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 hI0) (Real.exp_pos _).le))
    _ = Real.exp (c + b + η) *
          (∫ U, kerOf k U V * W U * (χ U * B U) ∂(linkHaar4D G Nf)) * kerStepWeight G k W V' := by
        rw [e1]
        ring

/-- **THE COVARIANCE ACROSS THE RING UNDER A STEP WITH ANY LINK KERNEL**: a function `A` of the
    inside against a function `B` constant up to `exp b` along the ring and its inside, at a coarse
    field at which the mean of the cutoff is at least `1 - q`. -/
theorem abs_kerStepMean_cov_le_of_ring (hk : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {V : Link4D Nc → G} (hχ : IsCutoff χ)
    (h : RingDensity hNf Γ Λ_i (fun U ↦ heldWeight k W V U * χ U) c)
    {A B : (Link4D Nf → G) → ℝ} (hA : RegionFn hNf Λ_i A) {b : ℝ} (hcb : 0 ≤ c + b)
    (hB : OutsideUpTo hNf (Γ ∪ Λ_i) (fun U ↦ heldWeight k W V U * χ U) b B) {q : ℝ}
    (hq : q < 1) (hcost : 1 - q ≤ kerStepMean G k W χ V) :
    |kerStepMean G k W (fun U ↦ A U * B U) V - kerStepMean G k W A V * kerStepMean G k W B V| ≤
      (Real.exp (c + b) - 1 + q) / (1 - q) *
          (kerStepMean G k W (fun U ↦ |A U|) V * kerStepMean G k W B V) +
        kerStepMean G k W (fun U ↦ (1 - χ U) * (|A U| * B U)) V +
        (kerStepMean G k W (fun U ↦ (1 - χ U) * |A U|) V * kerStepMean G k W B V +
          kerStepMean G k W (fun U ↦ |A U|) V *
            kerStepMean G k W (fun U ↦ (1 - χ U) * B U) V) := by
  have main := densMean_cov_le (bddMeas_of_continuous (hk.continuous_held hW V))
    (fun U ↦ (hk.held_pos hWpos V U).le) (hk.kerStepWeight_pos G hW hWpos V) hχ h hcb hq
    (by rw [densMean_held]; exact hcost) hA hB
  simp only [densMean_held] at main
  exact main

/-- **THE MIXED DIFFERENCE OF THE LOGARITHM OF THE WEIGHT OF A STEP WITH ANY LINK KERNEL FROM THE
    FOUR-POINT INEQUALITY OF ITS DENSITY ACROSS A RING, WITH THE SAME NUMBER**: for a change `V10`
    of the coarse links whose blocks lie inside the ring and a change `V01` of the coarse links
    whose blocks lie off the ring and its inside, it is at most `c + 2 η`, `c` the number of the
    density at `V00` with a cutoff whose mean under the step AT THE FOUR COARSE FIELDS is at least
    `1 - q ≥ exp (-η)`. -/
theorem abs_log_kerStepWeight_fourPoint_le_of_ring (hk : LinkKernel hNf k R)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {V00 V10 V01 V11 : Link4D Nc → G} (hχ : IsCutoff χ)
    (h : RingDensity hNf Γ Λ_i (fun U ↦ heldWeight k W V00 U * χ U) c) {q η : ℝ}
    (hη : Real.exp (-η) ≤ 1 - q) (h00 : 1 - q ≤ kerStepMean G k W χ V00)
    (h10 : 1 - q ≤ kerStepMean G k W χ V10) (h01 : 1 - q ≤ kerStepMean G k W χ V01)
    (h11 : 1 - q ≤ kerStepMean G k W χ V11)
    (hV10 : ∀ ℓ : Link4D Nc, V10 ℓ ≠ V00 ℓ → R ℓ ⊆ Λ_i)
    (hV01 : ∀ ℓ : Link4D Nc, V01 ℓ ≠ V00 ℓ → Disjoint (R ℓ) (Γ ∪ Λ_i))
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    |Real.log (kerStepWeight G k W V11) - Real.log (kerStepWeight G k W V10) -
        Real.log (kerStepWeight G k W V01) + Real.log (kerStepWeight G k W V00)| ≤
      c + 2 * η := by
  have hρ : BddMeas (heldWeight k W V00) := bddMeas_of_continuous (hk.continuous_held hW V00)
  have hρ0 : ∀ U, 0 ≤ heldWeight k W V00 U := fun U ↦ (hk.held_pos hWpos V00 U).le
  obtain ⟨hf, hf0⟩ := regionFn_kerQuot hk hV10
  obtain ⟨hg, hg0⟩ := regionFn_kerQuot (Λ := (Γ ∪ Λ_i)ᶜ) hk fun ℓ hℓ x hx ↦
    Finset.mem_compl.mpr (Finset.disjoint_left.mp (hV01 ℓ hℓ) hx)
  have hgo := outsideUpTo_of_regionFn hg hg0 fun U ↦ heldWeight k W V00 U * χ U
  -- the densities at the three other fields
  have a10 := kerQuot_mul_held hk W V00 V10
  have a01 := kerQuot_mul_held hk W V00 V01
  have a11 : ∀ U : Link4D Nf → G, kerOf k U V10 / kerOf k U V00 *
      (kerOf k U V01 / kerOf k U V00 * heldWeight k W V00 U) = heldWeight k W V11 U := fun U ↦ by
    have e := kerOf_mul_eq_of_exchange k U hex
    have p0 : kerOf k U V00 ≠ 0 := (hk.kerOf_pos U V00).ne'
    rw [a01 U]
    unfold heldWeight
    rw [← mul_assoc, div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ p0]
  have full : ∀ {u : (Link4D Nf → G) → ℝ} {V : Link4D Nc → G},
      (∀ U, u U = heldWeight k W V U) →
      ∫ U, u U ∂(linkHaar4D G Nf) = kerStepWeight G k W V := fun hu ↦
    integral_congr_ae (Eventually.of_forall hu)
  have cut : ∀ {u : (Link4D Nf → G) → ℝ} {V : Link4D Nc → G},
      (∀ U, u U = heldWeight k W V U * χ U) →
      ∫ U, u U ∂(linkHaar4D G Nf) = ∫ U, kerOf k U V * W U * χ U ∂(linkHaar4D G Nf) := fun hu ↦
    integral_congr_ae (Eventually.of_forall hu)
  have b00 := full (V := V00) fun U ↦ rfl
  have b10 := full a10
  have b01 := full a01
  have b11 := full a11
  have c00 := cut (V := V00) fun U ↦ rfl
  have c10 := cut (V := V10) (u := fun U ↦ kerOf k U V10 / kerOf k U V00 *
    (heldWeight k W V00 U * χ U)) fun U ↦ by rw [← mul_assoc, a10 U]
  have c01 := cut (V := V01) (u := fun U ↦ kerOf k U V01 / kerOf k U V00 *
    (heldWeight k W V00 U * χ U)) fun U ↦ by rw [← mul_assoc, a01 U]
  have c11 := cut (V := V11) (u := fun U ↦ kerOf k U V10 / kerOf k U V00 *
    (kerOf k U V01 / kerOf k U V00 * (heldWeight k W V00 U * χ U))) fun U ↦ by
      rw [← a11 U]
      ring
  have pos := fun V ↦ hk.kerStepWeight_pos G hW hWpos V
  have price := fun {V : Link4D Nc → G} (hV : 1 - q ≤ kerStepMean G k W χ V) ↦
    exp_mul_kerStepWeight_le (χ := χ) hk hW hWpos hη hV
  have main := abs_log_integrals_fourPoint_le hρ hρ0 hχ h hf hf0 hgo (η := η)
    (by rw [b00]; exact pos V00) (by rw [b10]; exact pos V10) (by rw [b01]; exact pos V01)
    (by rw [b11]; exact pos V11) (by rw [b00, c00]; exact price h00)
    (by rw [b10, c10]; exact price h10) (by rw [b01, c01]; exact price h01)
    (by rw [b11, c11]; exact price h11)
  rw [b00, b10, b01, b11, add_zero] at main
  exact main

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [∀ (μ : Fin 4), NeZero (Nc μ)] in
/-- **A STEP WITH A FACTOR OF THE COARSE FIELD** whose mixed difference is zero: a cost of the
    coarse field that splits across the ring leaves the number of the step unchanged. -/
theorem abs_log_mul_fourPoint_le {E Z : (Link4D Nc → G) → ℝ} {V00 V10 V01 V11 : Link4D Nc → G}
    (hE : ∀ V, 0 < E V) (hZ : ∀ V, 0 < Z V) (hex : E V11 * E V00 = E V10 * E V01) {b : ℝ}
    (h : |Real.log (Z V11) - Real.log (Z V10) - Real.log (Z V01) + Real.log (Z V00)| ≤ b) :
    |Real.log (E V11 * Z V11) - Real.log (E V10 * Z V10) - Real.log (E V01 * Z V01) +
      Real.log (E V00 * Z V00)| ≤ b := by
  have e := congrArg Real.log hex
  rw [Real.log_mul (hE _).ne' (hE _).ne', Real.log_mul (hE _).ne' (hE _).ne'] at e
  rw [Real.log_mul (hE V11).ne' (hZ V11).ne', Real.log_mul (hE V10).ne' (hZ V10).ne',
    Real.log_mul (hE V01).ne' (hZ V01).ne', Real.log_mul (hE V00).ne' (hZ V00).ne']
  have e1 : Real.log (E V11) + Real.log (Z V11) - (Real.log (E V10) + Real.log (Z V10)) -
      (Real.log (E V01) + Real.log (Z V01)) + (Real.log (E V00) + Real.log (Z V00)) =
        Real.log (Z V11) - Real.log (Z V10) - Real.log (Z V01) + Real.log (Z V00) := by
    linarith
  rw [e1]
  exact h

/-- **THE SUM DOWN A LADDER**: numbers that pass from each level to the next with the factor one and
    one more term are at most the number of the top plus the sum of the terms. -/
theorem le_top_add_sum {N x : ℕ → ℝ} {r : ℕ} (h : ∀ j, j < r → N j ≤ N (j + 1) + x j) :
    N 0 ≤ N r + ∑ j ∈ Finset.range r, x j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have h2 := h r (Nat.lt_succ_self r)
    rw [Finset.sum_range_succ]
    linarith

/-! ## Section 7. From the data of the chart potential of the ring -/

/-- **THE DENSITY OF A STEP TIMES THE CUTOFF OF A RING HAS THE FOUR-POINT INEQUALITY OF THE CHART OF
    THE RING.** -/
theorem ringDensity_of_chartFourPoint (L : IsCompactConnectedSimpleLieGroup G)
    (hd : Disjoint Γ Λ_i) (a : ℝ) {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW : Continuous W_H)
    (hW0 : ∀ U, 0 < W_H U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, wOnGroup L W_H (gaugeTransform4D g U) = wOnGroup L W_H U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) (Vc : Link4D Nc → G)
    {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ} (hin : IsCutoff χ_in)
    (hout : IsCutoff χ_out) (hfour : ChartFourPoint L hNf Γ Λ_i a W_H W_bg Vc r χ_in χ_out c) :
    RingDensity hNf Γ Λ_i (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
      U Vc * wOnGroup L W_H U * ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U) c := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hconj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hWc : Continuous (wOnGroup L W_H (N := Nf)) :=
    hW.comp (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hχ := isCutoff_ringCutoff L hNf Γ Λ_i W_bg hr_pos hr_lt hin hout
  have hχb : BddMeas (ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out) := ⟨hχ.meas, 1, fun U ↦ by
    rw [abs_of_nonneg (hχ.nonneg U)]
    exact hχ.le_one U⟩
  have hk0 : ∀ U : Link4D Nf → G,
      0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vc := fun U ↦
    (stapledBlockKer_pos G hs a U Vc).le
  have hK : 0 ≤ (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Γ) :=
    (pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _).le
  refine ⟨hd, bddMeas_mul (bddMeas_mul (bddMeas_of_continuous
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc))
      (bddMeas_of_continuous hWc)) hχb,
    fun U ↦ mul_nonneg (mul_nonneg (hk0 U) (hW0 _).le) (hχ.nonneg U), fun g hg U ↦ ?_,
    fun W_i W_i' W_o W_o' ↦ ?_⟩
  · rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hconj a hg U Vc, hW_inv g hg U,
      ringCutoff_gauge L hNf Γ Λ_i W_bg r χ_in χ_out hg U]
  · have e : ∀ (V_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
        (V_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
        ringMass hNf Γ Λ_i (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          U Vc * wOnGroup L W_H U * ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U) V_i V_o =
        χ_in V_i * χ_out V_o * ((haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Γ) *
            chartMass L hNf Γ a W_H W_bg Vc r (regGlueOut hNf Γ Λ_i V_i V_o)) := fun V_i V_o ↦ by
      rw [← regTreeGaugeIntegral_ringCutoff_eq L hNf hd a hW hW0 W_bg hr_pos hr_lt Vc χ_in χ_out
        V_i V_o]
      unfold regTreeGaugeIntegral
      refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
      change stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (glued hNf Γ Λ_i W V_i V_o) Vc * wOnGroup L W_H (glued hNf Γ Λ_i W V_i V_o) *
            ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out (glued hNf Γ Λ_i W V_i V_o) =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (glued hNf Γ Λ_i W V_i V_o) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq 0 (glued hNf Γ Λ_i W V_i V_o) *
          (wOnGroup L W_H (glued hNf Γ Λ_i W V_i V_o) *
            ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out (glued hNf Γ Λ_i W V_i V_o))
      rw [wilsonBoltzmann4D_beta_zero]
      ring
    rw [e W_i W_o, e W_i' W_o', e W_i W_o', e W_i' W_o]
    exact cutoff_products_le hK (hin.nonneg W_i) (hin.nonneg W_i') (hout.nonneg W_o)
      (hout.nonneg W_o') (hfour W_i W_i' W_o W_o')

/-- **THE DENSITY OF A STEP WITH ANY LINK KERNEL TIMES THE CUTOFF OF A RING, FROM THE DATA OF THE
    CHART POTENTIAL OF THE RING** at the weight that holds the kernel: the number is the bound `M`
    of the mixed difference of the potential plus `covAcross`. -/
theorem ringDensity_held_of_ringData (L : IsCompactConnectedSimpleLieGroup G)
    (hd : Disjoint Γ Λ_i) (hk : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    {V : Link4D Nc → G} {W_H : (Link4D Nf → carrierRange L) → ℝ} (hWH : Continuous W_H)
    (hWH0 : ∀ U, 0 < W_H U)
    (held : ∀ U : Link4D Nf → G, wOnGroup L W_H U = heldWeight k W V U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) (Vc : Link4D Nc → G)
    {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ} (hin : IsCutoff χ_in)
    (hout : IsCutoff χ_out) {S : ℕ → Finset (Fin (regBlockFibreDim L hNf Γ))} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh M : ℝ} (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    (h : RingData L hNf Γ Λ_i 0 W_H W_bg Vc r χ_in χ_out S n κ ℓ τ Λg lg Λh lh M) :
    RingDensity hNf Γ Λ_i
      (fun U ↦ heldWeight k W V U * ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U)
      (M + covAcross κ ℓ τ Λg lg Λh lh n) := by
  have h4 := chartFourPoint_of_ringData L hNf hr_pos hS0 hmono hκ hℓ hτ hΛg hlg hΛh hlh h
  have hd1 := ringDensity_of_chartFourPoint L hd 0 hWH hWH0 (fun g hg U ↦ by
    rw [held, held]
    exact hk.held_inv hW_inv V g hg U) W_bg hr_pos hr_lt Vc hin hout h4
  have e : (fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq 0
      U Vc * wOnGroup L W_H U * ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U) =
        fun U ↦ heldWeight k W V U * ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out U :=
    funext fun U ↦ by
      rw [stapledBlockKer_zero, one_mul, held]
  rw [e] at hd1
  exact hd1

/-- **THE MIXED DIFFERENCE PASSES TO THE NEXT LEVEL WITH THE FACTOR ONE**: from the data of the
    chart potential of the ring at the held weight of the step at `V00`, whose mixed difference in a
    change inside and a change outside is at most `M`, the mixed difference of the logarithm of the
    weight of the step at the next level is at most `M + covAcross + 2 η`. -/
theorem abs_log_kerStepWeight_fourPoint_le_of_ringData (L : IsCompactConnectedSimpleLieGroup G)
    (hd : Disjoint Γ Λ_i) (hk : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (hWpos : ∀ U, 0 < W U)
    (hW_inv : ∀ g : Site4D Nf → G, coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, W (gaugeTransform4D g U) = W U)
    {V00 V10 V01 V11 : Link4D Nc → G} {W_H : (Link4D Nf → carrierRange L) → ℝ}
    (hWH : Continuous W_H) (hWH0 : ∀ U, 0 < W_H U)
    (held : ∀ U : Link4D Nf → G, wOnGroup L W_H U = heldWeight k W V00 U)
    (W_bg : NonTreeIn4D Nc Nf hNf Γ → G) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) (Vc : Link4D Nc → G)
    {χ_in : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ}
    {χ_out : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → ℝ} (hin : IsCutoff χ_in)
    (hout : IsCutoff χ_out) {S : ℕ → Finset (Fin (regBlockFibreDim L hNf Γ))} (hS0 : S 0 = ∅)
    (hmono : ∀ i, S i ⊆ S (i + 1)) {n : ℕ} {κ ℓ τ Λg lg Λh lh M : ℝ} (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ) (hΛg : 0 ≤ Λg) (hlg : 0 ≤ lg) (hΛh : 0 ≤ Λh) (hlh : 0 ≤ lh)
    (h : RingData L hNf Γ Λ_i 0 W_H W_bg Vc r χ_in χ_out S n κ ℓ τ Λg lg Λh lh M) {q η : ℝ}
    (hη : Real.exp (-η) ≤ 1 - q)
    (hcost : ∀ V ∈ ({V00, V10, V01, V11} : Set (Link4D Nc → G)),
      1 - q ≤ kerStepMean G k W (ringCutoff L hNf Γ Λ_i W_bg r χ_in χ_out) V)
    (hV10 : ∀ ℓ : Link4D Nc, V10 ℓ ≠ V00 ℓ → R ℓ ⊆ Λ_i)
    (hV01 : ∀ ℓ : Link4D Nc, V01 ℓ ≠ V00 ℓ → Disjoint (R ℓ) (Γ ∪ Λ_i))
    (hex : ∀ ℓ : Link4D Nc,
      (V11 ℓ = V10 ℓ ∧ V00 ℓ = V01 ℓ) ∨ (V11 ℓ = V01 ℓ ∧ V00 ℓ = V10 ℓ)) :
    |Real.log (kerStepWeight G k W V11) - Real.log (kerStepWeight G k W V10) -
        Real.log (kerStepWeight G k W V01) + Real.log (kerStepWeight G k W V00)| ≤
      M + covAcross κ ℓ τ Λg lg Λh lh n + 2 * η := by
  have hd1 := ringDensity_held_of_ringData L hd hk hW_inv hWH hWH0 held W_bg hr_pos hr_lt Vc hin
    hout hS0 hmono hκ hℓ hτ hΛg hlg hΛh hlh h
  exact abs_log_kerStepWeight_fourPoint_le_of_ring hk hW hWpos
    (isCutoff_ringCutoff L hNf Γ Λ_i W_bg hr_pos hr_lt hin hout) hd1 hη
    (hcost V00 (by simp)) (hcost V10 (by simp)) (hcost V01 (by simp)) (hcost V11 (by simp)) hV10
    hV01 hex

end Ring

end

end Aperanton.MixedDifferencePassesToTheNextLevelAcrossARing4D
