/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D
import Aperanton.AlignmentOfThePathsOfARegionalChartWithACoarseValueMovedAlongASubgroup4D
/-!
# The floor of the stiffness of a right move with the loss of the second order at unitary paths

Namespace
`Aperanton.FloorOfTheStiffnessOfARightMoveWithTheLossOfTheSecondOrderAtUnitaryPaths4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The second derivative function `s₂` of the subgroup of a tangent vector
(`simpleGroupOneParamRegular`), the link action `stapledLinkAct`, the stiffness `regMoveStiff`
and the force `regMoveForce` of a right move of the coarse field of a region (root 2424); the
midpoint inequality of the chart free energy along a right move (root 2431) and its form from
the hypotheses of a chart (root 2438); the members of the range of the group are unitary.

## What it proves

1. `two_re_trace_skew_sq_mul_unitary_sub_one`: for `Xᴴ = -X` and `gᴴ g = 1`:
   `2 Re tr (X X (g - 1)) = |(g - 1) X|²`.
2. `re_trace_skew_sq_mul_unitary_le`: THE SQUARE OF A SKEW-HERMITIAN MATRIX AGAINST A UNITARY
   MATRIX. For `Xᴴ = -X` and `gᴴ g = 1`: `Re tr (X X g) ≤ -|X|² + |X|² |g - 1|² / 2`.
   `simpleGroup_secondDeriv_le_sq`: the same for the second derivative function of the
   subgroup of a tangent vector at a member of the range.
3. `stapledLinkAct_secondDeriv_le_sq`: if every path of a coarse link, closed by the coarse
   value, is within `δ` of the unit, the link action of the second derivative function is at
   most `-a |X|² (1 - δ² / 2)`, for `0 ≤ a`.
4. `regMoveStiff_ge_of_aligned_sq`: THE FLOOR OF THE STIFFNESS: under the alignment `δ` of the
   paths of the links of the support `S` of the weights:
   `a (1 - δ² / 2) Σ_S B ℓ² |X ℓ|² ≤ regMoveStiff`.
5. `regBoxFreeEnergy_midpoint_rightMove_sq`, `regBoxFreeEnergy_midpoint_rightMove_of_chart_sq`:
   THE MIDPOINT INEQUALITY ALONG A RIGHT MOVE: the statements of roots 2431 and 2438 with the
   defect `(a (1 - δ² / 2) Σ_S B ℓ² |X ℓ|² - v) / 2`; in the second,
   `δ = 11 (ρ + 2 r') + 2 r'`, `r' = 2 √m r_sf`, under `132 (ρ + 2 r') ≤ 1`.

## The row

Root 2431 holds the floor `a (1 - δ) Σ_S B ℓ² |X ℓ|²` from
`Re tr (X X g) ≤ -|X|² + |X|² |g - 1|`, which holds for every matrix `g`. The paths of a
coarse link closed by a coarse value are members of the range, so they are unitary, and for a
unitary `g` the part of the first order in `g - 1` is the square of statement 1: the loss of
the floor is `a δ² / 2` in the place of `a δ`. In the second variation of the chart free
energy along a right move (the mean of the stiffness less the variance of the force, root
2414) the mean of the stiffness is then `a Σ_S B ℓ² |X ℓ|²` within the factor `1 - δ² / 2`.

## The constants at the values the hypotheses force

At `ρ = r' = 10⁻³`: `δ = 0.035`, the floor of root 2431 is `0.965 a Σ_S B ℓ² |X ℓ|²` and the
floor here is `0.99939 a Σ_S B ℓ² |X ℓ|²`. On the whole range `132 (ρ + 2 r') ≤ 1` of the
statement of a chart `δ ≤ 1 / 11` (at `ρ = 0`, `r' = 1 / 264`) and the factor is at least
`241 / 242`.

## The controls

In dimension one, `X = i θ` and `g = exp (i φ)`: both sides of statement 2 are `-θ² cos φ`, so
the constant `1 / 2` is attained at every `g`. At `g = 1` statements 1 and 2 are equalities.
With `S` empty the midpoint statements have the defect `-v / 2`.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
second difference of the chart free energy of a region along a move of the coarse field from
below, where the loss of the floor of the stiffness enters against the curvature of the move.

## The names it supplies

`two_re_trace_skew_sq_mul_unitary_sub_one`; `re_trace_skew_sq_mul_unitary_le`;
`simpleGroup_secondDeriv_le_sq`; `stapledLinkAct_secondDeriv_le_sq`;
`regMoveStiff_ge_of_aligned_sq`; `regBoxFreeEnergy_midpoint_rightMove_sq`;
`regBoxFreeEnergy_midpoint_rightMove_of_chart_sq`.

## The proofs

(1) `E = g - 1` has `Eᴴ E = -(E + Eᴴ)` for a unitary `g`; `(E X)ᴴ (E X) = -(X Eᴴ E X)`; the
trace is cyclic; and `tr (X X Eᴴ)` is the conjugate of `tr (X X E)`, as `(X X)ᴴ = X X`.
(2) (1) and the norm of a product. (3) to (5): the texts of the statements of roots 2431 and
2438, with (2) at each of the 192 paths.
-/

set_option autoImplicit false

namespace Aperanton.FloorOfTheStiffnessOfARightMoveWithTheLossOfTheSecondOrderAtUnitaryPaths4D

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
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
open Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D
open Aperanton.MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
open Aperanton.AlignmentOfThePathsOfARegionalChartWithACoarseValueMovedAlongASubgroup4D

noncomputable section

/-! ## Section 1. The square of a skew-Hermitian matrix against a unitary matrix -/

/-- **THE SQUARE OF A SKEW-HERMITIAN MATRIX AGAINST A UNITARY MATRIX.** For `Xᴴ = -X` and
    `gᴴ g = 1`: `2 Re tr (X X (g - 1)) = |(g - 1) X|²`. -/
theorem two_re_trace_skew_sq_mul_unitary_sub_one {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) {g : Matrix (Fin d) (Fin d) ℂ} (hu : gᴴ * g = 1) :
    2 * (Matrix.trace (X * X * (g - 1))).re = frobNorm ((g - 1) * X) ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d) (Fin d) ℂ, E = g - 1 := ⟨_, rfl⟩
  rw [← hE]
  have hEE : Eᴴ * E = -(E + Eᴴ) := by
    rw [hE]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hu]
    abel
  have hA : (X * X)ᴴ = X * X := by
    rw [Matrix.conjTranspose_mul, hX, neg_mul_neg]
  have h1 : (E * X)ᴴ * (E * X) = -(X * (Eᴴ * (E * X))) := by
    simp only [Matrix.conjTranspose_mul, hX, Matrix.neg_mul, Matrix.mul_assoc]
  have e2 : Eᴴ * (E * X) * X = Eᴴ * E * (X * X) := by
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (X * (Eᴴ * (E * X))) = Matrix.trace (X * X * (Eᴴ * E)) := by
    calc Matrix.trace (X * (Eᴴ * (E * X)))
        = Matrix.trace (Eᴴ * (E * X) * X) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Eᴴ * E * (X * X)) := by rw [e2]
      _ = Matrix.trace (X * X * (Eᴴ * E)) := Matrix.trace_mul_comm _ _
  have h3 : Matrix.trace (X * X * (Eᴴ * E)) =
      -(Matrix.trace (X * X * E) + Matrix.trace (X * X * Eᴴ)) := by
    rw [hEE, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add, Matrix.trace_add]
  have e4 : X * X * Eᴴ = (E * (X * X))ᴴ := by
    rw [Matrix.conjTranspose_mul, hA]
  have h4 : Matrix.trace (X * X * Eᴴ) = star (Matrix.trace (X * X * E)) := by
    rw [e4, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  have h5 : (Matrix.trace ((E * X)ᴴ * (E * X))).re = frobNorm (E * X) ^ 2 :=
    frobInner_self_eq_frobNorm_sq (E * X)
  have h6 : (star (Matrix.trace (X * X * E))).re = (Matrix.trace (X * X * E)).re := by
    rw [Complex.star_def, Complex.conj_re]
  rw [h1, Matrix.trace_neg, h2, h3, h4, neg_neg, Complex.add_re, h6] at h5
  linarith only [h5]

/-- **THE SQUARE OF A SKEW-HERMITIAN MATRIX AGAINST A UNITARY MATRIX NEAR THE UNIT.** For
    `Xᴴ = -X` and `gᴴ g = 1`: `Re tr (X X g) ≤ -|X|² + |X|² |g - 1|² / 2`. -/
theorem re_trace_skew_sq_mul_unitary_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    {g : Matrix (Fin d) (Fin d) ℂ} (hu : gᴴ * g = 1) :
    (Matrix.trace (X * (X * g))).re ≤
      -(frobNorm X ^ 2) + frobNorm X ^ 2 * frobNorm (g - 1) ^ 2 / 2 := by
  have h1 : X * (X * g) = X * X + X * X * (g - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have h2 : (Matrix.trace (X * X)).re = -(frobNorm X ^ 2) := by
    have e : X * X = -(Xᴴ * X) := by rw [hX, Matrix.neg_mul, neg_neg]
    rw [e, Matrix.trace_neg, Complex.neg_re]
    exact congrArg Neg.neg (frobInner_self_eq_frobNorm_sq X)
  have h3 := two_re_trace_skew_sq_mul_unitary_sub_one hX hu
  have h4 : frobNorm ((g - 1) * X) ≤ frobNorm (g - 1) * frobNorm X := frobNorm_mul_le _ _
  have h5 := pow_le_pow_left₀ (frobNorm_nonneg ((g - 1) * X)) h4 2
  have e5 : (frobNorm (g - 1) * frobNorm X) ^ 2 = frobNorm X ^ 2 * frobNorm (g - 1) ^ 2 := by
    ring
  rw [e5] at h5
  rw [h1, Matrix.trace_add, Complex.add_re, h2]
  linarith only [h3, h5]

/-- The second derivative function of the subgroup of a tangent vector at a member of the
    range: at most `-|X|² + |X|² |g - 1|² / 2`. -/
theorem simpleGroup_secondDeriv_le_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent L) (g : carrierRange L) :
    (simpleGroupOneParamRegular L X).s₂ g ≤
      -(frobNorm X.1 ^ 2) + frobNorm X.1 ^ 2 * frobNorm (g.1.1 - 1) ^ 2 / 2 := by
  have hu : (g.1.1)ᴴ * g.1.1 = 1 := by
    have h0 := Matrix.mem_unitaryGroup_iff'.mp g.1.2
    rw [Matrix.star_eq_conjTranspose] at h0
    exact h0
  have h := re_trace_skew_sq_mul_unitary_le (X := X.1) X.2.1 hu
  have e : (simpleGroupOneParamRegular L X).s₂ g =
      (Matrix.trace (X.1 * (X.1 * g.1.1))).re := by
    change trPair L (X.1 * (X.1 * 1)) g = (Matrix.trace (X.1 * (X.1 * g.1.1))).re
    unfold trPair
    rw [Matrix.mul_one, Matrix.mul_assoc]
  rw [e]
  exact h

/-! ## Section 2. The link action of the second derivative function at aligned paths -/

/-- **The link action of the second derivative function at aligned paths, to the second
    order.** If every path of the coarse link, closed by the coarse value, is within `δ` of
    the unit, the link action of the second derivative function of the subgroup of `X` is at
    most `-a |X|² (1 - δ² / 2)`, for `0 ≤ a`. -/
theorem stapledLinkAct_secondDeriv_le_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ} (X : rangeTangent L)
    {a δ : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L)
    (hal : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - 1) ≤ δ) :
    stapledLinkAct (simpleGroupOneParamRegular L X).s₂ a U ℓ v ≤
      -(a * (frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2))) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      (simpleGroupOneParamRegular L X).s₂ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) ≤
        -(frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2)) := fun η hη σ ↦ by
    have h1 := simpleGroup_secondDeriv_le_sq L X ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)
    have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) (hal η hη σ) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (frobNorm X.1))
    linarith [h1, h3]
  have hsum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      (simpleGroupOneParamRegular L X).s₂ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) ≤
      192 * -(frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2)) := by
    calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (simpleGroupOneParamRegular L X).s₂ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))
        ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            -(frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2)) :=
          Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hterm η hη σ
      _ = 192 * -(frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          push_cast
          ring
  rw [stapledLinkAct_def]
  have h192 : a / 192 * (192 * -(frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2))) =
      -(a * (frobNorm X.1 ^ 2 * (1 - δ ^ 2 / 2))) := by ring
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg ha (by norm_num))).trans (le_of_eq h192)

/-! ## Section 3. The floor of the stiffness of a move at aligned fields -/

/-- **THE FLOOR OF THE STIFFNESS OF A MOVE, TO THE SECOND ORDER.** For the subgroups of
    tangent vectors `X ℓ`, weights `B` that vanish off a set `S` of coarse links and `0 ≤ a`:
    if at the chart point and the parameter every path of every link of `S`, closed by the
    moved coarse value, is within `δ` of the unit, the stiffness of the move is at least
    `a (1 - δ² / 2) Σ_S B ℓ² |X ℓ|²`. -/
theorem regMoveStiff_ge_of_aligned_sq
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
    a * (1 - δ ^ 2 / 2) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 ≤
      regMoveStiff L hNf Λ a W_bg W_out (fun ℓ ↦ simpleGroupOneParamRegular L (X ℓ)) B V τ
        x := by
  have key := mul_sum_le_neg_sum_of_le S (fun ℓ ↦ B ℓ * B ℓ)
    (fun ℓ ↦ stapledLinkAct (simpleGroupOneParamRegular L (X ℓ)).s₂ a
      (regChartField L hNf Λ W_bg W_out x) ℓ
      (carrierOnto L (V ℓ) *
        (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ))))
    (fun ℓ ↦ frobNorm (X ℓ).1 ^ 2) (a * (1 - δ ^ 2 / 2)) (fun ℓ ↦ mul_self_nonneg (B ℓ))
    (fun ℓ hℓ ↦ by
      show B ℓ * B ℓ = 0
      rw [hB ℓ hℓ, zero_mul])
    (fun ℓ hℓ ↦ by
      show stapledLinkAct (simpleGroupOneParamRegular L (X ℓ)).s₂ a
          (regChartField L hNf Λ W_bg W_out x) ℓ
          (carrierOnto L (V ℓ) *
            (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ))) ≤
        -(a * (1 - δ ^ 2 / 2) * frobNorm (X ℓ).1 ^ 2)
      have h := stapledLinkAct_secondDeriv_le_sq L (X ℓ) ha
        (regChartField L hNf Λ W_bg W_out x) ℓ _ (hal ℓ hℓ)
      have e : -(a * (frobNorm (X ℓ).1 ^ 2 * (1 - δ ^ 2 / 2))) =
          -(a * (1 - δ ^ 2 / 2) * frobNorm (X ℓ).1 ^ 2) := by ring
      exact h.trans (le_of_eq e))
  exact key

/-! ## Section 4. The midpoint inequality of the chart free energy along a move -/

/-- **THE MIDPOINT INEQUALITY OF THE CHART FREE ENERGY OF A REGION ALONG A RIGHT MOVE, WITH THE
    LOSS OF THE SECOND ORDER.** The statement `regBoxFreeEnergy_midpoint_rightMove` of root
    2431 with the defect `(a (1 - δ² / 2) Σ_S B ℓ² |X ℓ|² - v) / 2`. -/
theorem regBoxFreeEnergy_midpoint_rightMove_sq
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
        (a * (1 - δ ^ 2 / 2) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 - v) / 2 ≤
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
      a * (1 - δ ^ 2 / 2) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 ≤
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
        a * (1 - δ ^ 2 / 2) * ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2) hSt
      (fun x hx ↦ regMoveStiff_ge_of_aligned_sq L hNf Λ ha W_bg W_out X B S hB V t x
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

/-- **THE SAME FROM THE HYPOTHESES OF A CHART.** The statement
    `regBoxFreeEnergy_midpoint_rightMove_of_chart` of the module of the alignment with the
    defect `(a (1 - δ² / 2) Σ_S B ℓ² |X ℓ|² - v) / 2`, `δ = 11 (ρ + 2 r') + 2 r'`,
    `r' = 2 √m r_sf`. -/
theorem regBoxFreeEnergy_midpoint_rightMove_of_chart_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a β r_sf ρ v : ℝ}
    (ha : 0 ≤ a)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hρr : 132 * (ρ + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ≤ 1)
    (X : Link4D Nc → rangeTangent L) (B : Link4D Nc → ℝ) (S : Finset (Link4D Nc))
    (hB : ∀ ℓ : Link4D Nc, ℓ ∉ S → B ℓ = 0) (V : Link4D Nc → G) (Vc : ℝ → Link4D Nc → G)
    (hVc : ∀ (τ : ℝ) (ℓ : Link4D Nc), carrierOnto L (Vc τ ℓ) =
      carrierOnto L (V ℓ) *
        (simpleGroupOneParamRegular L (X ℓ)).φ (Multiplicative.ofAdd (B ℓ * τ)))
    (hbg : ∀ ℓ ∈ S, ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ρ)
    (hcbg : ∀ ℓ ∈ S, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ρ)
    (hBX : ∀ ℓ ∈ S, |B ℓ| * frobNorm (X ℓ).1 ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)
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
        (a * (1 - (11 * (ρ + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) +
              2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 / 2) *
            ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 - v) / 2 ≤
      (boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) (-1) +
        boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) 1) / 2 := by
  refine regBoxFreeEnergy_midpoint_rightMove_sq L hNf Λ ha W_bg W_out hr_pos hr_lt X B S hB V Vc
    hVc ?_ hv
  intro t ht x hx ℓ hℓ η hη σ
  have hs : frobNorm ((B ℓ * t) • (X ℓ).1) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := by
    rw [frobNorm_smul, abs_mul]
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    have h1 : |B ℓ| * |t| * frobNorm (X ℓ).1 ≤ |B ℓ| * 1 * frobNorm (X ℓ).1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht1 (abs_nonneg (B ℓ))) (frobNorm_nonneg _)
    linarith [h1, hBX ℓ hℓ]
  have h := frobNorm_regChart_path_moved_sub_one_le L hNf Λ hr_pos.le hρr W_bg W_out x hx ℓ
    (hbg ℓ hℓ) (carrierOnto L (V ℓ)) (hcbg ℓ hℓ) (X ℓ) (B ℓ * t) hs hη σ
  exact h.trans (by linarith [hs])

end

end Aperanton.FloorOfTheStiffnessOfARightMoveWithTheLossOfTheSecondOrderAtUnitaryPaths4D
