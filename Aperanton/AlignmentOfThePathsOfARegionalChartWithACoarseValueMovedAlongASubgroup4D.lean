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
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
import Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
import Aperanton.ShiftAndCurvatureOfTheRegionalChartFreeEnergyAlongARightMoveOfTheCoarseField4D
import Aperanton.MidpointInequalityOfTheRegionalChartFreeEnergyAlongARightMoveFromItsStiffness4D
/-!
# The alignment of the paths of a regional chart with a coarse value moved along a subgroup

Namespace
`Aperanton.AlignmentOfThePathsOfARegionalChartWithACoarseValueMovedAlongASubgroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The three fields of a regional chart in the form of a chart of matrices
(`regChart_three_fields_chart`, root 2377) and the half difference `regChartHalfDiff` (root
2358); the distance from the unit of a path of a coarse link closed by a coarse value at three
fine fields and three coarse values (`frobNorm_path_sub_one_le` of the set 1222mw); the
subgroup `oneParam` of a tangent vector (root 456); the midpoint inequality of the chart free
energy along a right move from the alignment of the paths
(`regBoxFreeEnergy_midpoint_rightMove` of the set 1222my).

## What it proves

1. `carrierRange_mul_val`, `oneParam_val`: the matrix of a product of two members of the range
   is the product of the matrices; the matrix of the subgroup of `X` at `t` is `exp (t X)`.
   `regChartHalfDiff_self`: the half difference of a chart point against itself is zero.
2. `frobNorm_regChart_path_moved_sub_one_le`: THE PATHS OF A CHART POINT CLOSED BY A MOVED
   COARSE VALUE. With the radius `r' = 2 √m r_sf` of the chart, the background within `ρ` of
   the unit on the two blocks of a coarse link, a coarse value `Vc` within `ρ` of the unit,
   `|s X| ≤ r'` and `132 (ρ + 2 r') ≤ 1`: at every point of the box every path of the link at
   the chart field, closed by `Vc exp (s X)`, is within `11 (ρ + 2 r') + 2 |s X|` of the unit.
3. `regBoxFreeEnergy_midpoint_rightMove_of_chart`: THE MIDPOINT INEQUALITY ALONG A RIGHT MOVE
   FROM THE HYPOTHESES OF A CHART. If at every link of the support `S` of the weights the
   background is within `ρ` of the unit on the two blocks, the coarse field is within `ρ` of
   the unit and `|B ℓ| |X ℓ| ≤ r'`, and the box variance of the force of the move is at most
   `v` at every parameter of `[-1, 1]`, then
   `G 0 + (a (1 - δ) Σ_S B ℓ² |X ℓ|² - v) / 2 ≤ (G (-1) + G 1) / 2`, `δ = 11 (ρ + 2 r') + 2 r'`,
   for the negative logarithms `G` of the box integrals of the regional chart density at the
   parameters `-1`, `0`, `1` of the move.

## The row

The set 1222my takes the alignment of the paths with the moved coarse values as a hypothesis
at every parameter and every point of the box. Here it is a statement: the chart of a region
is a chart of matrices around a background (root 2377), and the paths of a coarse link are
words of ten links of the two blocks of the link and the coarse value (the set 1222mw).

## The constants at the values the hypotheses force

At `ρ = r' = 10⁻³` the distance is at most `11 · 0.003 + 0.002 = 0.035` and the floor of the
stiffness is `0.965 a Σ_S B ℓ² |X ℓ|²`. The condition `132 (ρ + 2 r') ≤ 1` reads `0.396 ≤ 1`
there.

## The controls

At `s = 0` the bound of statement 2 is `11 (ρ + 2 r')`, the bound of the middle pair of the set
1222mw. With `S` empty statement 3 has the defect `-v / 2` and holds with `v = 0` at the
constant curve: `G 0 ≤ (G 0 + G 0) / 2`.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
second difference of the chart free energy of a region along a move of the coarse field from
below, from the hypotheses of a chart and the fibre variance of the force.

## The names it supplies

`carrierRange_mul_val`; `oneParam_val`; `regChartHalfDiff_self`;
`frobNorm_regChart_path_moved_sub_one_le`; `regBoxFreeEnergy_midpoint_rightMove_of_chart`.

## The proofs

(1) By the definitions; the sum of the squared norms of the half difference is a quarter of the
squared distance of the two points (root 2377). (2) The statement of the set 1222mw at the
chart point taken three times, the half difference zero, the coarse values `Vc exp (± s X)` and
`Vc`. (3) (2) at the parameters `B ℓ t`, `|t| ≤ 1`, in the statement of the set 1222my.
-/

set_option autoImplicit false

namespace Aperanton.AlignmentOfThePathsOfARegionalChartWithACoarseValueMovedAlongASubgroup4D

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

noncomputable section

/-! ## Section 1. The matrices of a product and of a member of a subgroup -/

/-- The matrix of a product of two members of the range is the product of the matrices. -/
theorem carrierRange_mul_val
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (u v : carrierRange L) :
    (u * v).1.1 = u.1.1 * v.1.1 := rfl

/-- The matrix of the subgroup of a tangent vector at the parameter `t` is `exp (t X)`. -/
theorem oneParam_val
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent L) (t : ℝ) :
    (oneParam L X t).1.1 = NormedSpace.exp (t • X.1) := rfl

/-! ## Section 2. The half difference of a chart point against itself -/

/-- The half difference of a point of a regional chart against itself is zero at every
    link. -/
theorem regChartHalfDiff_self
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf : ℝ}
    (hrsf : 0 ≤ r_sf)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (e : Link4D Nf) :
    regChartHalfDiff L hNf Λ x x e = 0 := by
  obtain ⟨_Mf, -, -, -, -, -, -, hsum⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg W_out x x hx hx
  have h0 : (∑ e : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x x e) ^ 2) = 0 := by
    rw [hsum]
    simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ sq_nonneg (frobNorm (regChartHalfDiff L hNf Λ x x e)))).mp h0 e
    (Finset.mem_univ e)
  exact frobNorm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)

/-! ## Section 3. The paths of a chart point closed by a moved coarse value -/

/-- **THE PATHS OF A CHART POINT CLOSED BY A MOVED COARSE VALUE ARE NEAR THE UNIT.** For a
    point of the box of a regional chart, with the background within `ρ` of the unit on the two
    blocks of the coarse link, a coarse value `Vc` within `ρ` of the unit, a tangent vector `X`
    and a parameter `s` with `|s X|` at most the radius `2 √m r_sf` of the chart, and
    `132 (ρ + 2 · 2 √m r_sf) ≤ 1`: every path of the link at the chart field, closed by
    `Vc exp (s X)`, is within `11 (ρ + 2 · 2 √m r_sf) + 2 |s X|` of the unit. -/
theorem frobNorm_regChart_path_moved_sub_one_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf ρ : ℝ}
    (hrsf : 0 ≤ r_sf)
    (hρr : 132 * (ρ + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ≤ 1)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (ℓ : Link4D Nc)
    (hbg : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ρ)
    (Vc : carrierRange L) (hcbg : frobNorm (Vc.1.1 - 1) ≤ ρ)
    (X : rangeTangent L) (s : ℝ)
    (hsX : frobNorm (s • X.1) ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    frobNorm (((stapledPathHolonomy (regChartField L hNf Λ W_bg W_out x) ℓ η σ)⁻¹ *
        (Vc * oneParam L X s)).1.1 - 1) ≤
      11 * (ρ + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) +
        2 * frobNorm (s • X.1) := by
  obtain ⟨Mf, hMH, -, hxv, hyv, hmv, -, -⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg W_out x x hx hx
  have hH0 : ∀ e : Link4D Nf, regChartHalfDiff L hNf Λ x x e = 0 :=
    fun e ↦ regChartHalfDiff_self L hNf Λ hrsf W_bg W_out x hx e
  have hHR : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm (regChartHalfDiff L hNf Λ x x e) ≤ 0 := fun e _ ↦
    le_of_eq (by rw [hH0 e, frobNorm_zero])
  have hMHc : frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + frobNorm (s • X.1) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := by
    rw [frobNorm_zero, zero_add]
    exact hsX
  have hvp : (Vc * oneParam L X s).1.1 = Vc.1.1 * NormedSpace.exp (0 + s • X.1) := by
    rw [carrierRange_mul_val, oneParam_val, zero_add]
  have hv0 : Vc.1.1 = Vc.1.1 * NormedSpace.exp (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
    rw [NormedSpace.exp_zero, Matrix.mul_one]
  have hvm : (Vc * oneParam L X (-s)).1.1 = Vc.1.1 * NormedSpace.exp (0 - s • X.1) := by
    rw [carrierRange_mul_val, oneParam_val, zero_sub, neg_smul]
  have key := frobNorm_path_sub_one_le L hNf
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
    (regChartField L hNf Λ W_bg W_out x) (regChartField L hNf Λ W_bg W_out x)
    (regChartField L hNf Λ W_bg W_out (fun i ↦ (x i + x i) / 2)) Mf
    (regChartHalfDiff L hNf Λ x x) (R := 0) le_rfl hρr hMH hxv hyv hmv ℓ hbg hHR
    Vc (Vc * oneParam L X s) (Vc * oneParam L X (-s)) Vc 0 (s • X.1) hcbg hMHc hvp hv0 hvm
    hη σ
  have h2 := key.2.1
  linarith [h2]

/-! ## Section 4. The midpoint inequality along a move from the hypotheses of a chart -/

/-- **THE MIDPOINT INEQUALITY OF THE CHART FREE ENERGY ALONG A RIGHT MOVE, FROM THE HYPOTHESES
    OF A CHART.** With the radius `r' = 2 √m r_sf` of the chart: if at every link of `S` the
    background is within `ρ` of the unit on the two blocks of the link, the coarse field is
    within `ρ` of the unit, `|B ℓ| |X ℓ| ≤ r'`, and `132 (ρ + 2 r') ≤ 1`, and the box variance
    of the force of the move is at most `v` at every parameter of `[-1, 1]`, then the negative
    logarithms `G` of the box integrals of the regional chart density at the parameters
    `-1`, `0`, `1` satisfy `G 0 + (a (1 - δ) Σ_S B ℓ² |X ℓ|² - v) / 2 ≤ (G (-1) + G 1) / 2` with
    `δ = 11 (ρ + 2 r') + 2 r'`. -/
theorem regBoxFreeEnergy_midpoint_rightMove_of_chart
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
              2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))) *
            ∑ ℓ ∈ S, B ℓ * B ℓ * frobNorm (X ℓ).1 ^ 2 - v) / 2 ≤
      (boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) (-1) +
        boxMarginalNegLog (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x σ ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg W_out (Vc σ) x) 1) / 2 := by
  refine regBoxFreeEnergy_midpoint_rightMove L hNf Λ ha W_bg W_out hr_pos hr_lt X B S hB V Vc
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

end Aperanton.AlignmentOfThePathsOfARegionalChartWithACoarseValueMovedAlongASubgroup4D
