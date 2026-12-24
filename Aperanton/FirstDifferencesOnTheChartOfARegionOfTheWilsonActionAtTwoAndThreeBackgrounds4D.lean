/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstDifferenceInTheChartOfTheWilsonActionOverThreeBackgrounds4D

/-!
# First differences on the chart of a region of the Wilson action at two and three backgrounds

Namespace
`Aperanton.FirstDifferencesOnTheChartOfARegionOfTheWilsonActionAtTwoAndThreeBackgrounds4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's action `wilsonAction4D (matrixPlaq L) β` of the chart field of the block step at the
chart vector `embedRegChartVec L hNf Λ x` of a region `Λ` (the Wilson part of the regional
chart potential `regStapledChartNegLogDensity`), the change of that action between two
backgrounds (the set 1223xm) and its second difference `wilsonThreeBg` over three backgrounds
(the set 1223xn).

## What it proves

1. `embedRegChartVec_abs_le`: the chart vector of a region of a vector with coordinates of
   size at most `r` has coordinates of size at most `r`.
2. `sq_wilsonAction_regChart_change_first_diff_le`: THE CHANGE BETWEEN TWO BACKGROUNDS, ON THE
   CHART OF A REGION. For `u`, `v` with coordinates of size at most `r`, `sqrt m r ≤ 1/16`:
   the square of the first difference between `u + v` and `u` of the change of the Wilson
   action between the two backgrounds is at most
   `2304 β² (∑_e frobNorm (V'_e - V_e)²) (∑_i v_i²)`.
3. `sq_half_wilsonAction_regChart_change_sub_le`: THE ODD DIFFERENCE. For two points `x`,
   `x'` of the box of the radius `r`, `sqrt m (2 r) ≤ 1/16`, and `s` half the change of the
   Wilson action between the two backgrounds:
   `(s x - s x')² ≤ 576 β² (∑_e frobNorm (V'_e - V_e)²) (∑_i (x_i - x'_i)²)`.
4. `sq_wilsonThreeBg_regChart_first_diff_le`: THE SECOND DIFFERENCE OVER THREE BACKGROUNDS, ON
   THE CHART OF A REGION: the square of its first difference between `u + v` and `u` is at
   most `96 β² (∑_p bgWordSecond V p ²) (∑_i v_i²)`.
5. `sq_half_wilsonThreeBg_regChart_sub_le`: THE ENVELOPE. For two points of the box and `lam`
   half the second difference of the Wilson action over the three backgrounds:
   `(lam x - lam x')² ≤ 24 β² (∑_p bgWordSecond V p ²) (∑_i (x_i - x'_i)²)`.

## The row

The sets 1223xm and 1223xn hold the two bounds on the chart of the whole lattice. The chart
potential of a region reads the Wilson action at the chart vector of the region
(`embedRegChartVec`), which is additive, keeps the box and keeps the sum of the squares of the
coordinates. Statements 3 and 5 are the two bounds in the form in which a marginal step
takes them: the square of the difference of the odd difference, and of the envelope, at two
points of the box against the sum of the squares of the differences of their coordinates.

## The constant at the values its hypotheses force

For the fibre form `q_fib dx = c β ∑_i dx_i²` statement 3 is `(s x - s x')² ≤ V_s q_fib (x - x')`
with `V_s = (576 β / c) ∑_e frobNorm (V'_e - V_e)²`, and statement 5 is
`(lam x - lam x')² ≤ V_lam q_fib (x - x')` with `V_lam = (24 β / c) ∑_p bgWordSecond V p ²`.

## The controls

With equal backgrounds both sides of 2 to 5 are zero. With `x = x'` both sides of 3 and 5 are
zero.

## The field it works towards

The constants `C_cross` (statement 3) and `C_lam` (statement 5) of the stage step of root 872
for the Wilson part of the regional chart potential, on the way to the stiffness of the
integrated slices at the rungs below the top (part (d) of the rung theorem; the fields
`hrung`, `hpos`, `hneg` of root 2215; the moment clause of root 626).

## Domain of the theorems

Every compact connected simple Lie group, all four-dimensional periodic lattices with
`Nf = 2 Nc`, every region of the coarse lattice, every pair and every triple of background
fields with values in the matrix range.
-/

set_option autoImplicit false

namespace Aperanton.FirstDifferencesOnTheChartOfARegionOfTheWilsonActionAtTwoAndThreeBackgrounds4D

noncomputable section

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
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D
open Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D
open Aperanton.FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D
open Aperanton.FirstDifferenceInTheChartOfTheWilsonActionOverThreeBackgrounds4D

/-! ## Section 1. The chart vector of a region -/

/-- **(1) `embedRegChartVec_abs_le`.** The chart vector of a region of a vector with
    coordinates of size at most `r` has coordinates of size at most `r`. -/
theorem embedRegChartVec_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r : ℝ} (hr0 : 0 ≤ r)
    {x : Fin (regBlockFibreDim L hNf Λ) → ℝ} (hx : ∀ i, |x i| ≤ r) :
    ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := by
  obtain ⟨_, _, _, hbox, _, _⟩ := embedRegChartVec_laws L hNf Λ
  intro j
  have h := hbox hr0 x (fun i ↦ Set.mem_Icc.mpr (abs_le.mp (hx i))) j
  exact abs_le.mpr (Set.mem_Icc.mp h)

/-- The square of a difference of two halves. -/
theorem half_sub_half_sq_le {A B c : ℝ} (h : (A - B) ^ 2 ≤ c) :
    (A / 2 - B / 2) ^ 2 ≤ c / 4 := by
  have e : (A / 2 - B / 2) ^ 2 = (A - B) ^ 2 / 4 := by ring
  rw [e]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The difference of two vectors of the box of the radius `r` has coordinates of size at most
    `2 r`. -/
theorem abs_sub_apply_le_two_mul {D : ℕ} {r : ℝ} {x x' : Fin D → ℝ}
    (hx : ∀ i, |x i| ≤ r) (hx' : ∀ i, |x' i| ≤ r) : ∀ i, |(x - x') i| ≤ 2 * r := by
  intro i
  change |x i - x' i| ≤ 2 * r
  have h1 := abs_le.mp (hx i)
  have h2 := abs_le.mp (hx' i)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-! ## Section 2. The change between two backgrounds -/

/-- **(2) `sq_wilsonAction_regChart_change_first_diff_le`.** THE FIRST DIFFERENCE OF THE CHANGE
    OF THE WILSON ACTION BETWEEN TWO BACKGROUNDS, ON THE CHART OF A REGION. -/
theorem sq_wilsonAction_regChart_change_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg V_bg' : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hu : ∀ i, |u i| ≤ r) (hv : ∀ i, |v i| ≤ r) :
    ((wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg' (embedRegChartVec L hNf Λ (u + v))) -
          wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (u + v)))) -
        (wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg' (embedRegChartVec L hNf Λ u)) -
          wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ u)))) ^ 2 ≤
      2304 * β ^ 2 *
        (∑ e : Link4D Nf,
          frobNorm (((V_bg' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (V_bg e).1.1) ^ 2) *
        ∑ i, v i ^ 2 := by
  obtain ⟨_, hadd, _, _, hnorm, _⟩ := embedRegChartVec_laws L hNf Λ
  have h := sq_wilsonAction_chart_change_first_diff_le L Nc Nf V_bg V_bg' β hr0 hr
    (embedRegChartVec L hNf Λ u) (embedRegChartVec L hNf Λ v)
    (embedRegChartVec_abs_le L hNf Λ hr0 hu) (embedRegChartVec_abs_le L hNf Λ hr0 hv)
  rw [← hadd u v, hnorm v] at h
  exact h

/-- **(3) `sq_half_wilsonAction_regChart_change_sub_le`.** THE ODD DIFFERENCE: half the change of
    the Wilson action between two backgrounds, at two points of the box of the chart of a
    region. -/
theorem sq_half_wilsonAction_regChart_change_sub_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg V_bg' : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r) ≤ 1 / 16)
    (x x' : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, |x i| ≤ r) (hx' : ∀ i, |x' i| ≤ r) :
    ((wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg' (embedRegChartVec L hNf Λ x)) -
          wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x))) / 2 -
        (wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg' (embedRegChartVec L hNf Λ x')) -
          wilsonAction4D (matrixPlaq L) β
            (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x'))) / 2) ^ 2 ≤
      576 * β ^ 2 *
        (∑ e : Link4D Nf,
          frobNorm (((V_bg' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (V_bg e).1.1) ^ 2) *
        ∑ i, (x i - x' i) ^ 2 := by
  have h2r : (0 : ℝ) ≤ 2 * r := by linarith
  have hu : ∀ i, |x' i| ≤ 2 * r := fun i ↦ (hx' i).trans (by linarith)
  have hv := abs_sub_apply_le_two_mul hx hx'
  have h := sq_wilsonAction_regChart_change_first_diff_le L hNf Λ V_bg V_bg' β h2r hr
    x' (x - x') hu hv
  have e : x' + (x - x') = x := by abel
  have hT : ∑ i, (x - x') i ^ 2 = ∑ i, (x i - x' i) ^ 2 := rfl
  rw [e, hT] at h
  refine (half_sub_half_sq_le h).trans_eq ?_
  ring

/-! ## Section 3. The second difference over three backgrounds -/

/-- **(4) `sq_wilsonThreeBg_regChart_first_diff_le`.** THE FIRST DIFFERENCE OF THE SECOND
    DIFFERENCE OF THE WILSON ACTION OVER THREE BACKGROUNDS, ON THE CHART OF A REGION. -/
theorem sq_wilsonThreeBg_regChart_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Fin 3 → Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hu : ∀ i, |u i| ≤ r) (hv : ∀ i, |v i| ≤ r) :
    (wilsonThreeBg L Nc Nf V β (embedRegChartVec L hNf Λ (u + v)) -
        wilsonThreeBg L Nc Nf V β (embedRegChartVec L hNf Λ u)) ^ 2 ≤
      96 * β ^ 2 * (∑ p : Plaquette4D Nf, bgWordSecond L V p ^ 2) * ∑ i, v i ^ 2 := by
  obtain ⟨_, hadd, _, _, hnorm, _⟩ := embedRegChartVec_laws L hNf Λ
  have h := sq_wilsonThreeBg_first_diff_le L Nc Nf V β hr0 hr
    (embedRegChartVec L hNf Λ u) (embedRegChartVec L hNf Λ v)
    (embedRegChartVec_abs_le L hNf Λ hr0 hu) (embedRegChartVec_abs_le L hNf Λ hr0 hv)
  rw [← hadd u v, hnorm v] at h
  exact h

/-- **(5) `sq_half_wilsonThreeBg_regChart_sub_le`.** THE ENVELOPE: half the second difference of
    the Wilson action over three backgrounds, at two points of the box of the chart of a
    region. -/
theorem sq_half_wilsonThreeBg_regChart_sub_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Fin 3 → Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r) ≤ 1 / 16)
    (x x' : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, |x i| ≤ r) (hx' : ∀ i, |x' i| ≤ r) :
    (wilsonThreeBg L Nc Nf V β (embedRegChartVec L hNf Λ x) / 2 -
        wilsonThreeBg L Nc Nf V β (embedRegChartVec L hNf Λ x') / 2) ^ 2 ≤
      24 * β ^ 2 * (∑ p : Plaquette4D Nf, bgWordSecond L V p ^ 2) *
        ∑ i, (x i - x' i) ^ 2 := by
  have h2r : (0 : ℝ) ≤ 2 * r := by linarith
  have hu : ∀ i, |x' i| ≤ 2 * r := fun i ↦ (hx' i).trans (by linarith)
  have hv := abs_sub_apply_le_two_mul hx hx'
  have h := sq_wilsonThreeBg_regChart_first_diff_le L hNf Λ V β h2r hr x' (x - x') hu hv
  have e : x' + (x - x') = x := by abel
  have hT : ∑ i, (x - x') i ^ 2 = ∑ i, (x i - x' i) ^ 2 := rfl
  rw [e, hT] at h
  refine (half_sub_half_sq_le h).trans_eq ?_
  ring

end

end Aperanton.FirstDifferencesOnTheChartOfARegionOfTheWilsonActionAtTwoAndThreeBackgrounds4D
