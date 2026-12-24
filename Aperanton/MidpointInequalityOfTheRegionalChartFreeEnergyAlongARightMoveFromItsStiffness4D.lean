/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
import Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
import Aperanton.MidpointInequalityOfABoxMarginalFromItsSecondVariationWithTheFibreVariance4D
import Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D
/-!
# The midpoint inequality of the regional chart free energy along a right move, from its
stiffness

Namespace
`Aperanton.MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The force and the stiffness of a right move of the coarse field on the chart of a region,
`regMoveForce`, `regMoveStiff`, with their derivatives and their continuity (the set 1222mx);
the regular one-parameter subgroups of the tangent vectors, `simpleGroupOneParamRegular` (root
1048), with the second derivative function `Re tr (X X V)`; the link action
`stapledLinkAct` of the 192 paths of a coarse link (root 469); the midpoint inequality of a
box marginal from a floor of the means of the second derivative and a ceiling of the variances
of the first (root 2414, `boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le`); the
monotone law of the box mean (root 865).

## What it proves

1. `re_trace_skew_sq_mul_le`: for a skew-Hermitian `X` and every matrix `g`,
   `Re tr (X X g) ≤ -|X|² + |X|² |g - 1|`. `simpleGroup_secondDeriv_le`: the second derivative
   function of the subgroup of a tangent vector `X` at a member `g` of the range is at most
   `-|X|² + |X|² |g - 1|`.
2. `stapledLinkAct_secondDeriv_le`: if every path of a coarse link, closed by the coarse
   value, is within `δ` of the unit, the link action of that function is at most
   `-a |X|² (1 - δ)`, for `0 ≤ a`.
3. `regMoveStiff_ge_of_aligned`: THE FLOOR OF THE STIFFNESS OF A MOVE. For weights `B` that
   vanish off a set `S` of coarse links: if at the chart point and the parameter the paths of
   the links of `S`, closed by the moved coarse values, are within `δ` of the unit, the
   stiffness of the move is at least `a (1 - δ) Σ_S B ℓ² |X ℓ|²`.
4. `regBoxFreeEnergy_midpoint_rightMove`: THE MIDPOINT INEQUALITY ALONG A RIGHT MOVE. If the
   alignment of 3 holds at every parameter of `[-1, 1]` and every point of the box, and the
   box variance of the force of the move is at most `v` at every parameter of `[-1, 1]`, the
   negative logarithms `G` of the box integrals of the regional chart density at the
   parameters `-1`, `0`, `1` satisfy
   `G 0 + (a (1 - δ) Σ_S B ℓ² |X ℓ|² - v) / 2 ≤ (G (-1) + G 1) / 2`.

## The row

Roots 984 to 999 hold the lower side of the stiffness of a block step for a kernel of the
second degree in real coordinates, `(α / 2) |y + t c - B x|²`, with the chart density of the
lattice as the fine weight (root 999, `stapledChart_blockKernel_stiffness_lower`). Roots 2377
to 2403 hold the lower side for the stapled kernel of the lattice at the triples of a chart,
from inequalities that hold at every pair of points of the box. Here the stapled kernel
itself is moved along one-parameter subgroups, and the lower side is the exact second
variation: the mean of the stiffness, which the alignment of the paths bounds from below at
every point, less the variance of the force, which enters as it is.

## The constants at the values the hypotheses force

No constant is chosen. At `δ = 1/10` the floor of the stiffness is `(9 / 10) a Σ_S B ℓ² |X ℓ|²`:
the kernel of the sharpness `a` has, along a move of the squared size `Σ B ℓ² |X ℓ|²`, the
second derivative `a` times that size at perfectly aligned paths.

## The controls

At `B = 0` the force and the stiffness vanish, `v = 0` is admitted, and statement 4 reads
`G 0 ≤ (G (-1) + G 1) / 2` with the three coarse fields equal in their carrier matrices. With
`δ ≥ 1` the floor is not positive: the statement then holds no stiffness, as it must for
paths that are not aligned with the coarse value. The variance `v` is not bounded here: for
a fine weight with no convexity along the block variable of the move it is as large as
`a² Σ B ℓ² |X ℓ|²` times a number of the order one, and the defect is then not positive.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
second difference of the chart free energy of a region along a move of the coarse field from
below, with the fibre variance of the force as the one loss.

## The names it supplies

`re_trace_skew_sq_mul_le`; `simpleGroup_secondDeriv_le`; `stapledLinkAct_secondDeriv_le`;
`mul_sum_le_neg_sum_of_le`; `regMoveStiff_ge_of_aligned`;
`regBoxFreeEnergy_midpoint_rightMove`.

## The proofs

(1) `X X = -(Xᴴ X)`, the trace of `Xᴴ X` is the squared norm, and the trace of a product is
at most the product of the norms (root 1016). (2) (1) at each of the 192 paths. (3) (2) at
the links of `S`, with the weights `B ℓ²`. (4) Root 2414 with the three functions and the two
derivatives of the set 1222mx; the floor of the means of the stiffness is (3) under the
monotone law of the box mean.
-/

set_option autoImplicit false

namespace Aperanton.MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D
open Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.MidpointInequalityOfABoxMarginalFromItsSecondVariationWithTheFibreVariance4D
open Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D

noncomputable section

/-! ## Section 1. The square of a skew-Hermitian matrix against a matrix near the unit -/

/-- **The square of a skew-Hermitian matrix against a matrix near the unit.** For `Xᴴ = -X`
    and every `g`: `Re tr (X X g) ≤ -|X|² + |X|² |g - 1|`. -/
theorem re_trace_skew_sq_mul_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (g : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (X * (X * g))).re ≤
      -(frobNorm X ^ 2) + frobNorm X ^ 2 * frobNorm (g - 1) := by
  have h1 : X * (X * g) = X * X + X * X * (g - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have h2 : (Matrix.trace (X * X)).re = -(frobNorm X ^ 2) := by
    have e : X * X = -(Xᴴ * X) := by rw [hX, Matrix.neg_mul, neg_neg]
    rw [e, Matrix.trace_neg, Complex.neg_re]
    exact congrArg Neg.neg (frobInner_self_eq_frobNorm_sq X)
  have h3 := abs_re_trace_mul_le_frobNorm (X * X) (g - 1)
  have h4 : frobNorm (X * X) ≤ frobNorm X * frobNorm X := frobNorm_mul_le X X
  have h5 : 0 ≤ frobNorm (g - 1) := frobNorm_nonneg _
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  rw [h1, Matrix.trace_add, Complex.add_re, h2]
  nlinarith [(abs_le.mp h3).2, h6]

/-- The second derivative function of the subgroup of a tangent vector at a member of the
    range: at most `-|X|² + |X|² |g - 1|`. -/
theorem simpleGroup_secondDeriv_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent L) (g : carrierRange L) :
    (simpleGroupOneParamRegular L X).s₂ g ≤
      -(frobNorm X.1 ^ 2) + frobNorm X.1 ^ 2 * frobNorm (g.1.1 - 1) := by
  have h := re_trace_skew_sq_mul_le (X := X.1) X.2.1 g.1.1
  have e : (simpleGroupOneParamRegular L X).s₂ g =
      (Matrix.trace (X.1 * (X.1 * g.1.1))).re := by
    change trPair L (X.1 * (X.1 * 1)) g = (Matrix.trace (X.1 * (X.1 * g.1.1))).re
    unfold trPair
    rw [Matrix.mul_one, Matrix.mul_assoc]
  rw [e]
  exact h

/-! ## Section 2. The link action of the second derivative function at aligned paths -/

/-- **The link action of the second derivative function at aligned paths.** If every path of
    the coarse link, closed by the coarse value, is within `δ` of the unit, the link action of
    the second derivative function of the subgroup of `X` is at most `-a |X|² (1 - δ)`, for
    `0 ≤ a`. -/
theorem stapledLinkAct_secondDeriv_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ} (X : rangeTangent L)
    {a δ : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L)
    (hal : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - 1) ≤ δ) :
    stapledLinkAct (simpleGroupOneParamRegular L X).s₂ a U ℓ v ≤
      -(a * (frobNorm X.1 ^ 2 * (1 - δ))) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      (simpleGroupOneParamRegular L X).s₂ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) ≤
        -(frobNorm X.1 ^ 2 * (1 - δ)) := fun η hη σ ↦ by
    have h1 := simpleGroup_secondDeriv_le L X ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)
    have h2 := hal η hη σ
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (frobNorm X.1))
    linarith [h1, h3]
  have hsum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      (simpleGroupOneParamRegular L X).s₂ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) ≤
      192 * -(frobNorm X.1 ^ 2 * (1 - δ)) := by
    calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (simpleGroupOneParamRegular L X).s₂ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))
        ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            -(frobNorm X.1 ^ 2 * (1 - δ)) :=
          Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hterm η hη σ
      _ = 192 * -(frobNorm X.1 ^ 2 * (1 - δ)) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          push_cast
          ring
  rw [stapledLinkAct_def]
  have h192 : a / 192 * (192 * -(frobNorm X.1 ^ 2 * (1 - δ))) =
      -(a * (frobNorm X.1 ^ 2 * (1 - δ))) := by ring
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg ha (by norm_num))).trans (le_of_eq h192)

/-! ## Section 3. A weighted sum with weights supported in a set -/

/-- For weights `w ≥ 0` that vanish off a finite set `S` and numbers `A i ≤ -(K c i)` on `S`:
    `K Σ_S w c ≤ -Σ w A`. -/
theorem mul_sum_le_neg_sum_of_le {ι : Type*} [Fintype ι] (S : Finset ι) (w A c : ι → ℝ)
    (K : ℝ) (hw0 : ∀ i, 0 ≤ w i) (hz : ∀ i, i ∉ S → w i = 0)
    (hA : ∀ i ∈ S, A i ≤ -(K * c i)) :
    K * ∑ i ∈ S, w i * c i ≤ -∑ i, w i * A i := by
  have h1 : ∑ i, w i * A i = ∑ i ∈ S, w i * A i :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hz i hi, zero_mul]).symm
  have h2 : ∑ i ∈ S, w i * A i ≤ ∑ i ∈ S, -(K * (w i * c i)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have h := mul_le_mul_of_nonneg_left (hA i hi) (hw0 i)
      have e : w i * -(K * c i) = -(K * (w i * c i)) := by ring
      exact h.trans (le_of_eq e)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
  rw [h1]
  linarith [h2]

/-! ## Section 4. The floor of the stiffness of a move at aligned fields -/

/-- **THE FLOOR OF THE STIFFNESS OF A MOVE.** For the subgroups of tangent vectors `X ℓ`,
    weights `B` that vanish off a set `S` of coarse links and `0 ≤ a`: if at the chart point
    and the parameter every path of every link of `S`, closed by the moved coarse value, is
    within `δ` of the unit, the stiffness of the move is at least
    `a (1 - δ) Σ_S B ℓ² |X ℓ|²`. -/
theorem regMoveStiff_ge_of_aligned
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a δ : ℝ} (ha : 0 ≤ a)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (X : Link4D Nc → rangeTangent L) (B : Link4D Nc → ℝ) (S : Finset (Link4D Nc))
    (hB : ∀ ℓ : Link4D Nc, ℓ ∉ S → B ℓ = 0) (V : Link4D Nc → G) (τ : ℝ)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hal : ∀ ℓ ∈ S, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy (regChartField L hNf Λ W_bg W_out x) ℓ η σ)⁻¹ *
        (carrierOnto L (V ℓ) *
          (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ)))).1.1 -
          1) ≤ δ) :
    a * (1 - δ) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 ≤
      regMoveStiff L hNf Λ a W_bg W_out (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V τ
        x := by
  have key := mul_sum_le_neg_sum_of_le S (fun ℓ ↦ B ℓ * B ℓ)
    (fun ℓ ↦ stapledLinkAct (simpleGroupOneParamRegular L (X ℓ)).s₂ a
      (regChartField L hNf Λ W_bg W_out x) ℓ
      (carrierOnto L (V ℓ) *
        (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ))))
    (fun ℓ ↦ frobNorm (X ℓ).1 ^ 2) (a * (1 - δ)) (fun ℓ ↦ mul_self_nonneg (B ℓ))
    (fun ℓ hℓ ↦ by
      show B ℓ * B ℓ = 0
      rw [hB ℓ hℓ, zero_mul])
    (fun ℓ hℓ ↦ by
      show stapledLinkAct (simpleGroupOneParamRegular L (X ℓ)).s₂ a
          (regChartField L hNf Λ W_bg W_out x) ℓ
          (carrierOnto L (V ℓ) *
            (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ))) ≤
        -(a * (1 - δ) * frobNorm (X ℓ).1 ^ 2)
      have h := stapledLinkAct_secondDeriv_le L (X ℓ) ha
        (regChartField L hNf Λ W_bg W_out x) ℓ _ (hal ℓ hℓ)
      have e : -(a * (frobNorm (X ℓ).1 ^ 2 * (1 - δ))) =
          -(a * (1 - δ) * frobNorm (X ℓ).1 ^ 2) := by ring
      exact h.trans (le_of_eq e))
  exact key

/-! ## Section 5. The midpoint inequality of the chart free energy along a move -/

/-- **THE MIDPOINT INEQUALITY OF THE CHART FREE ENERGY OF A REGION ALONG A RIGHT MOVE.** For
    the subgroups of tangent vectors `X ℓ`, weights `B` that vanish off `S`, `0 ≤ a`, a curve
    of coarse fields with the moved carrier matrices: if at every parameter of `[-1, 1]` and
    every point of the box the paths of the links of `S`, closed by the moved coarse values,
    are within `δ` of the unit, and the box variance of the force of the move is at most `v`
    at every parameter of `[-1, 1]`, then the negative logarithms of the box integrals of the
    regional chart density at the parameters `-1`, `0`, `1` obey the midpoint inequality with
    the defect `(a (1 - δ) Σ_S B ℓ² |X ℓ|² - v) / 2`. -/
theorem regBoxFreeEnergy_midpoint_rightMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a β r_sf δ v : ℝ}
    (ha : 0 ≤ a)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (X : Link4D Nc → rangeTangent L) (B : Link4D Nc → ℝ) (S : Finset (Link4D Nc))
    (hB : ∀ ℓ : Link4D Nc, ℓ ∉ S → B ℓ = 0) (V : Link4D Nc → G) (Vc : ℝ → Link4D Nc → G)
    (hVc : ∀ (τ : ℝ) (ℓ : Link4D Nc), carrierOnto L (Vc τ ℓ) =
      carrierOnto L (V ℓ) *
        (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ)))
    (hal : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ ℓ ∈ S, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm (((stapledPathHolonomy (regChartField L hNf Λ W_bg W_out x) ℓ η σ)⁻¹ *
          (carrierOnto L (V ℓ) *
            (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * t)))).1.1 -
            1) ≤ δ)
    (hv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
          (fun x ↦ regMoveForce L hNf Λ a W_bg W_out
            (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V t x ^ 2) -
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
          (regMoveForce L hNf Λ a W_bg W_out
            (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V t) ^ 2 ≤ v) :
    boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) 0 +
        (a * (1 - δ) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 - v) / 2 ≤
      (boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) (-1) +
        boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) 1) / 2 := by
  have hlt : -r_sf < r_sf := by linarith only [hr_pos]
  obtain ⟨-, -, hc, -⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg hr_pos hr_lt
  have hφ : ∀ ℓ : Link4D Nc, Continuous fun ε : ℝ ↦
      (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd ε) :=
    fun ℓ ↦ continuous_simpleGroupOneParam L (X ℓ)
  have hΦ := continuous_regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out
    (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) hφ B V (hc W_out V).2 Vc hVc
  have hΦ₁ := continuous_regMoveForce L hNf Λ a W_bg W_out
    (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) hφ B V
  have hΦ₂ := continuous_regMoveStiff L hNf Λ a W_bg W_out
    (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) hφ B V
  have he : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      a * (1 - δ) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 ≤
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t))
          (regMoveStiff L hNf Λ a W_bg W_out
            (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V t) := fun t ht ↦ by
    have hWt : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc t)) :=
      (hc W_out (Vc t)).2
    have hSt : Continuous (regMoveStiff L hNf Λ a W_bg W_out
        (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V t) :=
      continuous_param_slice (regMoveStiff L hNf Λ a W_bg W_out
        (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V) hΦ₂ t
    have hmono := boxProbExpect_mono hlt hWt
      (continuous_const : Continuous fun _ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        a * (1 - δ) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2) hSt
      (fun x hx ↦ regMoveStiff_ge_of_aligned L hNf Λ ha W_bg W_out X B S hB V t x
        (hal t ht x hx))
    rw [boxProbExpect_const hlt hWt] at hmono
    exact hmono
  exact boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le hlt (regBlockFibreDim L hNf Λ)
    (Φ := fun σ x ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x)
    (Φ₁ := fun σ x ↦ regMoveForce L hNf Λ a W_bg W_out
      (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V σ x)
    (Φ₂ := fun σ x ↦ regMoveStiff L hNf Λ a W_bg W_out
      (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V σ x)
    hΦ hΦ₁ hΦ₂
    (fun τ x ↦ hasDerivAt_regStapledChartNegLogDensity_rightMove L hNf Λ a β W_bg W_out
      (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V Vc hVc x τ)
    (fun τ x ↦ hasDerivAt_regMoveForce L hNf Λ a W_bg W_out
      (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V x τ)
    he hv

end

end Aperanton.MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D
