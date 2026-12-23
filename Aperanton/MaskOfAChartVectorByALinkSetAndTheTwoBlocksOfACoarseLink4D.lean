/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
import Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
import Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
/-!
# The mask of a chart vector by a set of links, and the two blocks of a coarse link

Namespace `Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The chart of the whole lattice (`blockFibreGroupField`, `blockFibreEuclField`,
`coordBlockSlice`, `nonTreeIndexEquiv`, `extendTreeZero`); the stapled paths and the link
action of a coarse link (`stapledPathHolonomy`, `stapledLinkAct`,
`stapledPathHolonomy_congr_pair` of root 886, `stapledLinkAct_congr_of_twoBlocks` of root
1052); the radius of the paths (`chartPathRadius`, `pathPairMean`, root 2111) and the gauge of
the links (`linkGauge`, `linkGauge_ofReal_le`, root 2109).

## What it proves

1. `lieDim_pos`, `chartIdxLink`, `chartIdxLink_slice`: the non-tree link of a coordinate of
   the chart; the coordinates of the slice of a link are the coordinates of that link.
2. `maskChart`, `maskChart_pos`, `maskChart_neg`, `abs_maskChart_le`, `maskChart_comb`,
   `abs_maskChart_le_sqrt_sum`: the mask of a chart vector by a set `P` of non-tree links keeps
   the coordinates of the links of `P` and is zero at the others; the mask of a combination
   `f (u i) (e i) (h i)` with `f 0 0 0 = 0` is the combination of the masks; a coordinate of the
   mask is at most the root of the sum of the squares of the mask.
3. `coordBlockSlice_maskChart_pos`, `blockFibreEuclField_maskChart`,
   `blockFibreGroupField_maskChart`, `linkGauge_maskChart_le`: the chart field at the mask is
   the chart field at the vector on every link that is a tree link or a link of `P`; the gauge
   of the links at the mask is at most `sqrt m` times the root of the sum of the squares of the
   mask, `m` the dimension of the Lie algebra.
4. `TwoBlock`, `stapledPathHolonomy_maskChart`, `stapledLinkAct_maskChart`,
   `chartPathRadius_maskChart`: the stapled paths of a coarse link, its link action and the
   radius of its paths take, at the mask by the links that start in the block of the coarse
   link or in the next block, the value they take at the vector.
5. `card_filter_twoBlock_le`, `sum_sum_sq_maskChart_twoBlock_le`: a non-tree link lies in the
   two blocks of at most eight coarse links, and the sum over the coarse links of a set of the
   sums of the squares of the masks by their two blocks is at most eight times the sum of the
   squares of the vector. The number eight holds no size of the lattice.

## The field it works towards

The hypothesis `hT3` of `layerForceOn_secondDiff` and of
`second_difference_of_chain_growth_points` (root 2162) for the classical part of the chart of
a ring group: the mixed third difference of the link action and of the radius of a coarse link
at three chart vectors is the difference at their masks (statements 2 and 4), whose sizes are
sums of squares over the two blocks (statement 3), and the sum over the coarse links costs the
factor eight of statement 5 and no number of the coarse links. Through root 2162 it works
towards the second differences of the frames of three coarse fields and the hypothesis `hchart`
of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every compact connected simple Lie group with its faithful representation, every coarse and
fine torus of four dimensions; statements 4 and 5 with the fine sides twice the coarse sides.
-/

set_option autoImplicit false

namespace Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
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
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D

open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The mask of a chart vector by a set of its links -/

/-- The dimension of the Lie algebra of the carrier is positive. -/
theorem lieDim_pos (L : IsCompactConnectedSimpleLieGroup G) : 0 < blockFibreLieDim L := by
  have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
    three_le_finrank_lieTangent L
  change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
  omega

/-- The non-tree link of a coordinate of the chart of the whole lattice. -/
def chartIdxLink (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (idx : Fin (blockFibreDim L Nc Nf)) :
    NonTreeLink4D Nc Nf :=
  (nonTreeIndexEquiv Nc Nf).symm
    ⟨idx.1 / blockFibreLieDim L, (Nat.div_lt_iff_lt_mul (lieDim_pos L)).mpr idx.2⟩

/-- The link of a coordinate of the slice of a non-tree link is that link. -/
theorem chartIdxLink_slice (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (w : NonTreeLink4D Nc Nf)
    (j : Fin (blockFibreLieDim L))
    (h : (nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1 < blockFibreDim L Nc Nf) :
    chartIdxLink L Nc Nf ⟨(nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1, h⟩ = w := by
  unfold chartIdxLink
  refine (nonTreeIndexEquiv Nc Nf).symm_apply_eq.mpr (Fin.ext ?_)
  change ((nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1) / blockFibreLieDim L =
    (nonTreeIndexEquiv Nc Nf w).1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lieDim_pos L), Nat.div_eq_of_lt j.2,
    Nat.zero_add]

open Classical in
/-- The chart vector of the whole lattice with its coordinates off the links of a set replaced
    by zero. -/
def maskChart (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) : Fin (blockFibreDim L Nc Nf) → ℝ :=
  fun idx ↦ if P (chartIdxLink L Nc Nf idx) then y idx else 0

theorem maskChart_pos (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {P : NonTreeLink4D Nc Nf → Prop}
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) {idx : Fin (blockFibreDim L Nc Nf)}
    (hP : P (chartIdxLink L Nc Nf idx)) : maskChart L Nc Nf P y idx = y idx :=
  ite_eq_left hP

theorem maskChart_neg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {P : NonTreeLink4D Nc Nf → Prop}
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) {idx : Fin (blockFibreDim L Nc Nf)}
    (hP : ¬ P (chartIdxLink L Nc Nf idx)) : maskChart L Nc Nf P y idx = 0 :=
  ite_eq_right hP

/-- A coordinate of the mask is at most the coordinate in size. -/
theorem abs_maskChart_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) (idx : Fin (blockFibreDim L Nc Nf)) :
    |maskChart L Nc Nf P y idx| ≤ |y idx| := by
  by_cases hP : P (chartIdxLink L Nc Nf idx)
  · rw [maskChart_pos L Nc Nf y hP]
  · rw [maskChart_neg L Nc Nf y hP, abs_zero]
    exact abs_nonneg _

/-- The mask of a combination, coordinate by coordinate, of three chart vectors that vanishes
    at zero is the combination of the masks. -/
theorem maskChart_comb (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (f : ℝ → ℝ → ℝ → ℝ) (hf : f 0 0 0 = 0) (u e h : Fin (blockFibreDim L Nc Nf) → ℝ) :
    maskChart L Nc Nf P (fun i ↦ f (u i) (e i) (h i)) =
      fun i ↦ f (maskChart L Nc Nf P u i) (maskChart L Nc Nf P e i)
        (maskChart L Nc Nf P h i) := by
  funext idx
  by_cases hP : P (chartIdxLink L Nc Nf idx)
  · rw [maskChart_pos L Nc Nf _ hP, maskChart_pos L Nc Nf u hP, maskChart_pos L Nc Nf e hP,
      maskChart_pos L Nc Nf h hP]
  · rw [maskChart_neg L Nc Nf _ hP, maskChart_neg L Nc Nf u hP, maskChart_neg L Nc Nf e hP,
      maskChart_neg L Nc Nf h hP, hf]

/-- Every coordinate of the mask is at most the root of the sum of the squares of the mask. -/
theorem abs_maskChart_le_sqrt_sum (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) (idx : Fin (blockFibreDim L Nc Nf)) :
    |maskChart L Nc Nf P y idx| ≤ Real.sqrt (∑ j, maskChart L Nc Nf P y j ^ 2) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j ↦ maskChart L Nc Nf P y j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx))

/-- The slice of the mask at a link of the set is the slice of the vector. -/
theorem coordBlockSlice_maskChart_pos (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {P : NonTreeLink4D Nc Nf → Prop} (w : NonTreeLink4D Nc Nf) (hP : P w)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    coordBlockSlice (maskChart L Nc Nf P y) (nonTreeIndexEquiv Nc Nf w) =
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) := by
  funext j
  unfold coordBlockSlice
  exact maskChart_pos L Nc Nf y (by rw [chartIdxLink_slice L Nc Nf w j]; exact hP)

/-- The field of the chart at the mask agrees with the field at the vector on every link that
    is a tree link or a link of the set. -/
theorem blockFibreEuclField_maskChart (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (P : NonTreeLink4D Nc Nf → Prop) (y : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf)
    (he : ∀ hne : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf), P ⟨e, hne⟩) :
    blockFibreEuclField L Nc Nf (maskChart L Nc Nf P y) e = blockFibreEuclField L Nc Nf y e := by
  unfold blockFibreEuclField
  by_cases hne : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : extendTreeZero (nonTreeVecToEucl L Nc Nf (maskChart L Nc Nf P y)) e =
        nonTreeVecToEucl L Nc Nf (maskChart L Nc Nf P y) ⟨e, hne⟩ :=
      extendTreeZero_nonTree _ ⟨e, hne⟩
    have h2 : extendTreeZero (nonTreeVecToEucl L Nc Nf y) e =
        nonTreeVecToEucl L Nc Nf y ⟨e, hne⟩ := extendTreeZero_nonTree _ ⟨e, hne⟩
    rw [h1, h2]
    unfold nonTreeVecToEucl
    rw [coordBlockSlice_maskChart_pos L Nc Nf ⟨e, hne⟩ (he hne)]
  · have ht : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := not_not.mp hne
    rw [extendTreeZero_mem_tree _ ht, extendTreeZero_mem_tree _ ht]

theorem blockFibreGroupField_maskChart (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (P : NonTreeLink4D Nc Nf → Prop)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf)
    (he : ∀ hne : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf), P ⟨e, hne⟩) :
    blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf P y) e =
      blockFibreGroupField L Nc Nf V_bg y e := by
  change V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf (maskChart L Nc Nf P y) e) =
    V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf y e)
  rw [blockFibreEuclField_maskChart L Nc Nf P y e he]

/-- The gauge of the links at the mask of a real chart vector is at most `sqrt m` times the
    root of the sum of the squares of the mask. -/
theorem linkGauge_maskChart_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkGauge L Nc Nf (fun i ↦ ((maskChart L Nc Nf P y i : ℝ) : ℂ)) ≤
      Real.sqrt (blockFibreLieDim L : ℝ) *
        Real.sqrt (∑ j, maskChart L Nc Nf P y j ^ 2) :=
  linkGauge_ofReal_le L Nc Nf (Real.sqrt_nonneg _) (maskChart L Nc Nf P y)
    (abs_maskChart_le_sqrt_sum L Nc Nf P y)

/-! ## Section 2. The two blocks of a coarse link -/

/-- A non-tree link starts in the block of a coarse link or in the next block. -/
def TwoBlock {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) (w : NonTreeLink4D Nc Nf) : Prop :=
  fineBlock4D hNf w.1.1 = ℓ.1 ∨ fineBlock4D hNf w.1.1 = shiftSite4D ℓ.1 ℓ.2

/-- A stapled path of a coarse link at the chart field of the mask by its two blocks is the
    path at the chart field. -/
theorem stapledPathHolonomy_maskChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy
        (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) y)) ℓ η σ =
      stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg y) ℓ η σ :=
  stapledPathHolonomy_congr_pair hNf ℓ
    (fun e he ↦ blockFibreGroupField_maskChart L Nc Nf V_bg _ y e (fun _ ↦ he)) hη σ

/-- The link action of a coarse link reads the mask by its two blocks. -/
theorem stapledLinkAct_maskChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (r : carrierRange L → ℝ) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    stapledLinkAct r a
        (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) y)) ℓ v =
      stapledLinkAct r a (blockFibreGroupField L Nc Nf V_bg y) ℓ v :=
  stapledLinkAct_congr_of_twoBlocks hNf r a ℓ
    (fun e he ↦ blockFibreGroupField_maskChart L Nc Nf V_bg _ y e (fun _ ↦ he)) v

/-- The radius of the paths of a coarse link reads the mask by its two blocks. -/
theorem chartPathRadius_maskChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    chartPathRadius L Nc Nf V_bg ℓ (maskChart L Nc Nf (TwoBlock hNf ℓ) y) =
      chartPathRadius L Nc Nf V_bg ℓ y := by
  have h : pathPairMean (matrixPlaq L)
        (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) y)) ℓ =
      pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg y) ℓ := by
    unfold pathPairMean
    refine congrArg (fun s : ℝ ↦ 1 / 192 ^ 2 * s) ?_
    refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦
      Finset.sum_congr rfl fun η' hη' ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [stapledPathHolonomy_maskChart L hNf V_bg ℓ y hη σ,
      stapledPathHolonomy_maskChart L hNf V_bg ℓ y hη' σ']
  unfold chartPathRadius rangePathRadius
  rw [h]

open Classical in
/-- **At most eight coarse links have a given link in their two blocks.** -/
theorem card_filter_twoBlock_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Finset (Link4D Nc))
    (w : NonTreeLink4D Nc Nf) :
    ((S.filter fun ℓ ↦ TwoBlock hNf ℓ w).card : ℝ) ≤ 8 := by
  have hinj : Set.InjOn
      (fun ℓ : Link4D Nc ↦
        ((if fineBlock4D hNf w.1.1 = ℓ.1 then (0 : Fin 2) else 1, ℓ.2) : Fin 2 × Fin 4))
      (S.filter fun ℓ ↦ TwoBlock hNf ℓ w : Finset (Link4D Nc)) := by
    intro ℓ hℓ ℓ' hℓ' hf
    obtain ⟨h1, h2'⟩ := Prod.ext_iff.mp hf
    have h2 : ℓ.2 = ℓ'.2 := h2'
    have hT : TwoBlock hNf ℓ w := (Finset.mem_filter.mp (Finset.mem_coe.mp hℓ)).2
    have hT' : TwoBlock hNf ℓ' w := (Finset.mem_filter.mp (Finset.mem_coe.mp hℓ')).2
    refine Prod.ext ?_ h2
    by_cases hb : fineBlock4D hNf w.1.1 = ℓ.1
    · by_cases hb' : fineBlock4D hNf w.1.1 = ℓ'.1
      · exact hb.symm.trans hb'
      · exfalso
        change (if fineBlock4D hNf w.1.1 = ℓ.1 then (0 : Fin 2) else 1) =
          (if fineBlock4D hNf w.1.1 = ℓ'.1 then (0 : Fin 2) else 1) at h1
        rw [ite_eq_left hb, ite_eq_right hb'] at h1
        exact absurd h1 (by decide)
    · by_cases hb' : fineBlock4D hNf w.1.1 = ℓ'.1
      · exfalso
        change (if fineBlock4D hNf w.1.1 = ℓ.1 then (0 : Fin 2) else 1) =
          (if fineBlock4D hNf w.1.1 = ℓ'.1 then (0 : Fin 2) else 1) at h1
        rw [ite_eq_right hb, ite_eq_left hb'] at h1
        exact absurd h1 (by decide)
      · have hs : fineBlock4D hNf w.1.1 = shiftSite4D ℓ.1 ℓ.2 := hT.resolve_left hb
        have hs' : fineBlock4D hNf w.1.1 = shiftSite4D ℓ'.1 ℓ'.2 := hT'.resolve_left hb'
        rw [← h2] at hs'
        exact shiftSite4D_inj ℓ.2 (hs.symm.trans hs')
  have hcard := Finset.card_le_card_of_injOn
    (fun ℓ : Link4D Nc ↦
      ((if fineBlock4D hNf w.1.1 = ℓ.1 then (0 : Fin 2) else 1, ℓ.2) : Fin 2 × Fin 4))
    (fun ℓ _ ↦ Finset.mem_univ _) hinj
  have h8 : (Finset.univ : Finset (Fin 2 × Fin 4)).card = 8 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [h8] at hcard
  exact_mod_cast hcard

open Classical in
/-- **The sum over the coarse links of a set of the squares of the masks by their two blocks is
    at most eight times the sum of the squares of the vector.** -/
theorem sum_sum_sq_maskChart_twoBlock_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (S : Finset (Link4D Nc))
    (h : Fin (blockFibreDim L Nc Nf) → ℝ) :
    ∑ ℓ ∈ S, ∑ idx, maskChart L Nc Nf (TwoBlock hNf ℓ) h idx ^ 2 ≤ 8 * ∑ idx, h idx ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have hterm : ∀ ℓ ∈ S, maskChart L Nc Nf (TwoBlock hNf ℓ) h idx ^ 2 =
      if TwoBlock hNf ℓ (chartIdxLink L Nc Nf idx) then h idx ^ 2 else 0 := by
    intro ℓ _
    by_cases hP : TwoBlock hNf ℓ (chartIdxLink L Nc Nf idx)
    · rw [maskChart_pos L Nc Nf h hP, ite_eq_left hP]
    · rw [maskChart_neg L Nc Nf h hP, ite_eq_right hP]
      norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_filter_twoBlock_le hNf S _) (sq_nonneg _)

end

end Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
