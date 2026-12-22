/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D
import Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D
/-!
# Second differences of the Wilson action of the chart field at one and at two backgrounds

Namespace
`Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D`.

## What it binds

The Wilson action (`wilsonAction4D`) of the chart field of the block step
(`blockFibreGroupField`), the chart of a region (`embedRegChartVec`, `regBlockFibreDim`), the
four links of a plaquette (`plaqFourLinks4D`, root 1336) with the count of the plaquettes
through a link (root 1337), the plaquette bounds of root 2028 (`plaqLinkSq`, `plaqBgDist`), the
forms and the bounds of second differences of root 2022, and the terms with no linear part of
root 2031 (`noLinear`).

## What it proves

1. `secondDiffLe_const_mul`, `secondDiffLe_mono_set`, `secondDiffLe_comp_additive`,
   `isQuadForm_comp_linear`: a bound of second differences passes to a multiple, to a smaller
   set and to the composition with an additive map; a form of the second degree composed with
   a linear map is one.
2. `convex_boxSet`, `zero_mem_boxSet`, `zero_add_half_sub_mem_boxSet`,
   `abs_noLinear_zero_le_on_box`, `abs_noLinear_zero_sub_le_on_box`: on the box of a radius `r`
   a term less its value and its first variation at the centre is at most `q y / 2`, and
   between two points of the box it changes by at most
   `sqrt (q y * q (y' - y)) + q (y' - y) / 2`.
3. `plaqLinkWeight`, `sum_plaq_weight_four_links`, `plaqLinkWeight_one`, `plaqLinkWeight_nonneg`,
   `plaqLinkWeight_le`: a sum over the plaquettes of a weight times a sum over their four links
   is a sum over the links with the weight of a link the sum of the weights of the plaquettes
   through it; the weight one gives six.
4. `plaqLinkSq_eq_sum`, `sum_weight_plaqLinkSq`, `sum_plaqLinkSq`, `plaqBgDist_nonneg`,
   `isQuadForm_weighted_plaqLinkSq`: the forms of the plaquettes summed, link by link.
5. `secondDiffLe_wilsonAction_chart`: THE WILSON ACTION AT ONE BACKGROUND. Its second
   differences in the chart coordinates are at most `|beta| 15 sqrt d` times the sum over the
   plaquettes of `plaqLinkSq`, six times the sum over the links of `|v_e| ^ 2`.
6. `secondDiffLe_wilsonAction_chart_change`: THE CHANGE OF THE WILSON ACTION BETWEEN TWO
   BACKGROUNDS. Its second differences are at most `|beta| 15` times the sum over the
   plaquettes of `plaqBgDist` times `plaqLinkSq`.
7. `plaquetteChange_noLinear_abs_le`, `plaquetteChange_noLinear_sub_abs_le`: the change of one
   plaquette term less its linear part at the centre, with its supremum and its change between
   two points of the box.
8. `embedRegChartVec_sub`, `embedRegChartVec_mem_boxSet`, `isQuadForm_plaqLinkSq_regChart`,
   `secondDiffLe_plaquette_regChart_change`, `secondDiffLe_wilsonAction_regChart`,
   `secondDiffLe_wilsonAction_regChart_change`: the same on the box of the chart of a region.

## The field it works towards

The chart potential of the block step is the Wilson action of the chart field plus the kernel
and the Jacobian terms. Statements 5 and 6 are the hypotheses `SecondDiffLe` of root 2022 for
its Wilson part at one background and for the change of that part between two backgrounds;
statement 7 is the local change with its linear part removed, the term that root 2031 sums.
With the weights of statement 3 the form of the change is a sum over the links whose weight at
a link reads the distances of the two backgrounds on the plaquettes through that link alone.
It works towards the dial share errors `hε` of `multiRung_dialShare_product_invSq_bounds`
(root 1010) and, through them, the rung terms of `RungMomentSignProductsUVWindowHyp`
(root 1180).

## Domain of the theorems

Every compact connected simple Lie group, all four-dimensional periodic lattices, every pair of
background fields with values in the matrix range, every region of blocks, every coupling.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D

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
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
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

noncomputable section

/-! ## Section 1. A multiple, a smaller set and an additive map -/

/-- A multiple of a function with second differences at most `q`. -/
theorem secondDiffLe_const_mul {E : Type*} [AddCommGroup E] {S : Set E} {f q : E → ℝ}
    (hf : SecondDiffLe S f q) (c : ℝ) :
    SecondDiffLe S (fun y ↦ c * f y) (fun v ↦ |c| * q v) := by
  intro u v h1 h2
  have h := hf u v h1 h2
  have e : c * f (u + v) + c * f (u - v) - 2 * (c * f u) =
      c * (f (u + v) + f (u - v) - 2 * f u) := by ring
  change |c * f (u + v) + c * f (u - v) - 2 * (c * f u)| ≤ |c| * q v
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

/-- A bound of second differences on a set holds on every smaller set. -/
theorem secondDiffLe_mono_set {E : Type*} [AddCommGroup E] {S S' : Set E} {f q : E → ℝ}
    (hf : SecondDiffLe S f q) (hS : S' ⊆ S) : SecondDiffLe S' f q :=
  fun u v h1 h2 ↦ hf u v (hS h1) (hS h2)

/-- A bound of second differences composed with an additive map. -/
theorem secondDiffLe_comp_additive {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (T : E → F) (hadd : ∀ u w, T (u + w) = T u + T w) (hsub : ∀ u w, T (u - w) = T u - T w)
    {S : Set F} {f q : F → ℝ} (hf : SecondDiffLe S f q) :
    SecondDiffLe (T ⁻¹' S) (fun y ↦ f (T y)) (fun v ↦ q (T v)) := by
  intro u v h1 h2
  have h1' : T u + T v ∈ S := by rw [← hadd]; exact h1
  have h2' : T u - T v ∈ S := by rw [← hsub]; exact h2
  have h := hf (T u) (T v) h1' h2'
  change |f (T (u + v)) + f (T (u - v)) - 2 * f (T u)| ≤ q (T v)
  rw [hadd, hsub]
  exact h

/-- A form of the second degree composed with a linear map. -/
theorem isQuadForm_comp_linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (T : E → F) (hadd : ∀ u w, T (u + w) = T u + T w)
    (hsub : ∀ u w, T (u - w) = T u - T w)
    (hhalf : ∀ v, T ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • T v) {q : F → ℝ} (hq : IsQuadForm q) :
    IsQuadForm (fun v ↦ q (T v)) where
  nonneg v := hq.nonneg (T v)
  half v := by
    show q (T ((1 / 2 : ℝ) • v)) = q (T v) / 4
    rw [hhalf, hq.half]
  para u w := by
    show q (T (u + w)) + q (T (u - w)) = 2 * q (T u) + 2 * q (T w)
    rw [hadd, hsub, hq.para]

/-! ## Section 2. A term with no linear part at the centre of a box -/

/-- The box is convex. -/
theorem convex_boxSet (D : ℕ) (a b : ℝ) : Convex ℝ (boxSet D a b) :=
  convex_pi fun _ _ ↦ convex_Icc a b

/-- The centre of the box of a radius `r`. -/
theorem zero_mem_boxSet {D : ℕ} {r : ℝ} (hr : 0 ≤ r) : (0 : Fin D → ℝ) ∈ boxSet D (-r) r :=
  fun _ _ ↦ ⟨neg_nonpos.mpr hr, hr⟩

/-- Half the difference of two points of the box of a radius `r` is a point of it. -/
theorem zero_add_half_sub_mem_boxSet {D : ℕ} {r : ℝ} {y y' : Fin D → ℝ}
    (hy : y ∈ boxSet D (-r) r) (hy' : y' ∈ boxSet D (-r) r) :
    (0 : Fin D → ℝ) + (1 / 2 : ℝ) • (y' - y) ∈ boxSet D (-r) r := by
  intro i _
  have a := hy i (Set.mem_univ i)
  have b := hy' i (Set.mem_univ i)
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zero_add,
    Set.mem_Icc] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **A term with no linear part at the centre of the box is at most half the form.** -/
theorem abs_noLinear_zero_le_on_box {D : ℕ} {r : ℝ} (hr : 0 ≤ r) {f q : (Fin D → ℝ) → ℝ}
    (hq : IsQuadForm q) (hf : SecondDiffLe (boxSet D (-r) r) f q) {y : Fin D → ℝ}
    (hy : y ∈ boxSet D (-r) r) : |noLinear f 0 y| ≤ q y / 2 := by
  have h := abs_noLinear_le (convex_boxSet D (-r) r) hq hf (zero_mem_boxSet hr) hy
  rwa [sub_zero] at h

/-- **The change between two points of the box of a term with no linear part at the centre.** -/
theorem abs_noLinear_zero_sub_le_on_box {D : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f q : (Fin D → ℝ) → ℝ} (hq : IsQuadForm q) (hf : SecondDiffLe (boxSet D (-r) r) f q)
    {y y' : Fin D → ℝ} (hy : y ∈ boxSet D (-r) r) (hy' : y' ∈ boxSet D (-r) r) :
    |noLinear f 0 y' - noLinear f 0 y| ≤ Real.sqrt (q y * q (y' - y)) + q (y' - y) / 2 := by
  have h := abs_noLinear_sub_le (convex_boxSet D (-r) r) hq hf (zero_mem_boxSet hr) hy hy'
    (zero_add_half_sub_mem_boxSet hy hy')
  rwa [sub_zero] at h

/-! ## Section 3. Sums over the plaquettes and over the links -/

/-- The weight of a link: the sum of the weights of the plaquettes through it, a plaquette
    counted once for each of its corners at the link. -/
def plaqLinkWeight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : Plaquette4D N → ℝ)
    (e : Link4D N) : ℝ :=
  ∑ p : Plaquette4D N, ∑ k : Fin 4, if plaqFourLinks4D p k = e then c p else 0

/-- **A weighted sum over the plaquettes of a sum over their four links is a sum over the links
    with the weights of the links.** -/
theorem sum_plaq_weight_four_links {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (c : Plaquette4D N → ℝ) (g : Link4D N → ℝ) :
    ∑ p : Plaquette4D N, c p * ∑ k : Fin 4, g (plaqFourLinks4D p k) =
      ∑ e : Link4D N, plaqLinkWeight c e * g e := by
  have e1 : ∑ e : Link4D N, plaqLinkWeight c e * g e =
      ∑ e : Link4D N, ∑ p : Plaquette4D N, ∑ k : Fin 4,
        (if plaqFourLinks4D p k = e then c p else 0) * g e := by
    unfold plaqLinkWeight
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
  have e2 : ∀ p : Plaquette4D N, ∑ e : Link4D N, ∑ k : Fin 4,
      (if plaqFourLinks4D p k = e then c p else 0) * g e =
      c p * ∑ k : Fin 4, g (plaqFourLinks4D p k) := by
    intro p
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [ite_mul]
  rw [e1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ (e2 p).symm

/-- The weight one of every plaquette gives the weight six of every link. -/
theorem plaqLinkWeight_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e : Link4D N) :
    plaqLinkWeight (fun _ : Plaquette4D N ↦ (1 : ℝ)) e = 6 :=
  plaquette_incidence_count_eq_six e

/-- The weight of a link is not negative when the weights of the plaquettes are not. -/
theorem plaqLinkWeight_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c : Plaquette4D N → ℝ}
    (hc : ∀ p, 0 ≤ c p) (e : Link4D N) : 0 ≤ plaqLinkWeight c e := by
  unfold plaqLinkWeight
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact hc p
  · exact le_rfl

/-- The weight of a link is at most six times a bound of the weights of the plaquettes. -/
theorem plaqLinkWeight_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {c : Plaquette4D N → ℝ} {M : ℝ}
    (hc : ∀ p, c p ≤ M) (e : Link4D N) : plaqLinkWeight c e ≤ 6 * M := by
  have h1 : plaqLinkWeight c e ≤ plaqLinkWeight (fun _ : Plaquette4D N ↦ M) e := by
    unfold plaqLinkWeight
    refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · exact hc p
    · exact le_rfl
  have h2 : plaqLinkWeight (fun _ : Plaquette4D N ↦ M) e =
      M * plaqLinkWeight (fun _ : Plaquette4D N ↦ (1 : ℝ)) e := by
    unfold plaqLinkWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  rw [h2, plaqLinkWeight_one] at h1
  linarith

/-- The form of a plaquette as a sum over its four links. -/
theorem plaqLinkSq_eq_sum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) (p : Plaquette4D Nf) :
    plaqLinkSq L Nc Nf v p =
      ∑ k : Fin 4, ‖blockFibreEuclField L Nc Nf v (plaqFourLinks4D p k)‖ ^ 2 := by
  rw [Fin.sum_univ_four]
  rfl

/-- **The weighted sum of the forms of the plaquettes, link by link.** -/
theorem sum_weight_plaqLinkSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (c : Plaquette4D Nf → ℝ) (v : Fin (blockFibreDim L Nc Nf) → ℝ) :
    ∑ p : Plaquette4D Nf, c p * plaqLinkSq L Nc Nf v p =
      ∑ e : Link4D Nf, plaqLinkWeight c e * ‖blockFibreEuclField L Nc Nf v e‖ ^ 2 := by
  rw [← sum_plaq_weight_four_links c (fun e ↦ ‖blockFibreEuclField L Nc Nf v e‖ ^ 2)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [plaqLinkSq_eq_sum]

/-- **The sum of the forms of the plaquettes is six times the sum over the links.** -/
theorem sum_plaqLinkSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) :
    ∑ p : Plaquette4D Nf, plaqLinkSq L Nc Nf v p =
      6 * ∑ e : Link4D Nf, ‖blockFibreEuclField L Nc Nf v e‖ ^ 2 := by
  have h := sum_weight_plaqLinkSq L Nc Nf (fun _ ↦ (1 : ℝ)) v
  simp only [one_mul, plaqLinkWeight_one] at h
  rw [h, Finset.mul_sum]

/-- The distance of two backgrounds on a plaquette is not negative. -/
theorem plaqBgDist_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V V' : Link4D N → carrierRange L) (p : Plaquette4D N) : 0 ≤ plaqBgDist L V V' p := by
  unfold plaqBgDist
  exact add_nonneg (add_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
    (frobNorm_nonneg _)) (frobNorm_nonneg _)

/-- A nonnegative multiple of a sum of nonnegative multiples of the forms of the plaquettes is
    a form of the second degree. -/
theorem isQuadForm_weighted_plaqLinkSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {b : ℝ} (hb : 0 ≤ b) {c : Plaquette4D Nf → ℝ} (hc : ∀ p, 0 ≤ c p) :
    IsQuadForm (fun v : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      b * ∑ p : Plaquette4D Nf, c p * plaqLinkSq L Nc Nf v p) :=
  isQuadForm_const_mul hb (isQuadForm_sum Finset.univ fun p _ ↦
    isQuadForm_const_mul (hc p) (isQuadForm_plaqLinkSq L Nc Nf p))

/-! ## Section 4. The Wilson action of the chart field -/

/-- **The second differences of the Wilson action of the chart field at one background.** -/
theorem secondDiffLe_wilsonAction_chart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (blockFibreDim L Nc Nf) (-r) r)
      (fun x ↦ wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x))
      (fun v ↦ |β| * ∑ p : Plaquette4D Nf,
        15 * Real.sqrt (L.repDim : ℝ) * plaqLinkSq L Nc Nf v p) := by
  unfold wilsonAction4D
  exact secondDiffLe_const_mul (secondDiffLe_sum Finset.univ fun p _ ↦
    secondDiffLe_plaquette_chart L Nc Nf V_bg p hr0 hr) β

/-- **The second differences of the change of the Wilson action of the chart field between two
    backgrounds.** -/
theorem secondDiffLe_wilsonAction_chart_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (blockFibreDim L Nc Nf) (-r) r)
      (fun x ↦ wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' x) -
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x))
      (fun v ↦ |β| * ∑ p : Plaquette4D Nf,
        15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf v p) := by
  have h := secondDiffLe_const_mul (secondDiffLe_sum Finset.univ fun p _ ↦
    secondDiffLe_plaquette_chart_change L Nc Nf V_bg V_bg' p hr0 hr) β
  have key : ∀ x : Fin (blockFibreDim L Nc Nf) → ℝ,
      wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' x) -
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x) =
      β * ∑ p : Plaquette4D Nf,
        (matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' x) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) := by
    intro x
    unfold wilsonAction4D
    rw [Finset.sum_sub_distrib, mul_sub]
  intro u v h1 h2
  have h' := h u v h1 h2
  change |(wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' (u + v)) -
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg (u + v))) +
      (wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' (u - v)) -
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg (u - v))) -
      2 * (wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' u) -
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg u))| ≤
    |β| * ∑ p : Plaquette4D Nf, 15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf v p
  rw [key (u + v), key (u - v), key u]
  exact h'

/-- **The change of a plaquette term between two backgrounds, less its linear part at the
    centre of the chart, is at most half its form.** -/
theorem plaquetteChange_noLinear_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    {y : Fin (blockFibreDim L Nc Nf) → ℝ} (hy : y ∈ boxSet (blockFibreDim L Nc Nf) (-r) r) :
    |noLinear (fun x ↦
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' x) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) 0 y| ≤
      15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf y p / 2 :=
  abs_noLinear_zero_le_on_box hr0
    (isQuadForm_const_mul (mul_nonneg (by norm_num) (plaqBgDist_nonneg L V_bg V_bg' p))
      (isQuadForm_plaqLinkSq L Nc Nf p))
    (secondDiffLe_plaquette_chart_change L Nc Nf V_bg V_bg' p hr0 hr) hy

/-- **The change between two points of the box of the change of a plaquette term less its
    linear part at the centre.** -/
theorem plaquetteChange_noLinear_sub_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    {y y' : Fin (blockFibreDim L Nc Nf) → ℝ}
    (hy : y ∈ boxSet (blockFibreDim L Nc Nf) (-r) r)
    (hy' : y' ∈ boxSet (blockFibreDim L Nc Nf) (-r) r) :
    |noLinear (fun x ↦
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' x) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) 0 y' -
      noLinear (fun x ↦
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' x) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) 0 y| ≤
      Real.sqrt ((15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf y p) *
        (15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf (y' - y) p)) +
        15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf (y' - y) p / 2 :=
  abs_noLinear_zero_sub_le_on_box hr0
    (isQuadForm_const_mul (mul_nonneg (by norm_num) (plaqBgDist_nonneg L V_bg V_bg' p))
      (isQuadForm_plaqLinkSq L Nc Nf p))
    (secondDiffLe_plaquette_chart_change L Nc Nf V_bg V_bg' p hr0 hr) hy hy'

/-! ## Section 5. The chart of a region -/

/-- The chart vector of a region of a difference of two vectors. -/
theorem embedRegChartVec_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (u w : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    embedRegChartVec L hNf Λ (u - w) =
      embedRegChartVec L hNf Λ u - embedRegChartVec L hNf Λ w := by
  obtain ⟨_, hadd, hsmul, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
  have e : u - w = u + (-1 : ℝ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, hadd, hsmul, neg_one_smul, sub_eq_add_neg]

/-- The chart vector of a region of a point of the box is a point of the box. -/
theorem embedRegChartVec_mem_boxSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r : ℝ} (hr0 : 0 ≤ r)
    {x : Fin (regBlockFibreDim L hNf Λ) → ℝ}
    (hx : x ∈ boxSet (regBlockFibreDim L hNf Λ) (-r) r) :
    embedRegChartVec L hNf Λ x ∈ boxSet (blockFibreDim L Nc Nf) (-r) r := by
  obtain ⟨_, _, _, hbox, _, _⟩ := embedRegChartVec_laws L hNf Λ
  intro i _
  exact hbox hr0 x (fun j ↦ hx j (Set.mem_univ j)) i

/-- The form of a plaquette on the chart of a region is a form of the second degree. -/
theorem isQuadForm_plaqLinkSq_regChart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (p : Plaquette4D Nf) :
    IsQuadForm (fun v : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p) := by
  obtain ⟨_, hadd, hsmul, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
  exact isQuadForm_comp_linear (embedRegChartVec L hNf Λ) hadd (embedRegChartVec_sub L hNf Λ)
    (fun v ↦ hsmul (1 / 2) v) (isQuadForm_plaqLinkSq L Nc Nf p)

/-- **The second differences of the change of a plaquette term between two backgrounds, on the
    box of the chart of a region.** -/
theorem secondDiffLe_plaquette_regChart_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg V_bg' : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (regBlockFibreDim L hNf Λ) (-r) r)
      (fun x ↦ matrixPlaq L (plaquetteHolonomy4D
          (blockFibreGroupField L Nc Nf V_bg' (embedRegChartVec L hNf Λ x)) p) -
        matrixPlaq L (plaquetteHolonomy4D
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)) p))
      (fun v ↦ 15 * plaqBgDist L V_bg V_bg' p *
        plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p) := by
  obtain ⟨_, hadd, _, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
  exact secondDiffLe_mono_set
    (secondDiffLe_comp_additive (embedRegChartVec L hNf Λ) hadd (embedRegChartVec_sub L hNf Λ)
      (secondDiffLe_plaquette_chart_change L Nc Nf V_bg V_bg' p hr0 hr))
    fun _ hx ↦ embedRegChartVec_mem_boxSet L hNf Λ hr0 hx

/-- **The second differences of the Wilson action on the box of the chart of a region.** -/
theorem secondDiffLe_wilsonAction_regChart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (regBlockFibreDim L hNf Λ) (-r) r)
      (fun x ↦ wilsonAction4D (matrixPlaq L) β
        (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)))
      (fun v ↦ |β| * ∑ p : Plaquette4D Nf, 15 * Real.sqrt (L.repDim : ℝ) *
        plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p) := by
  obtain ⟨_, hadd, _, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
  exact secondDiffLe_mono_set
    (secondDiffLe_comp_additive (embedRegChartVec L hNf Λ) hadd (embedRegChartVec_sub L hNf Λ)
      (secondDiffLe_wilsonAction_chart L Nc Nf V_bg β hr0 hr))
    fun _ hx ↦ embedRegChartVec_mem_boxSet L hNf Λ hr0 hx

/-- **The second differences of the change of the Wilson action between two backgrounds, on
    the box of the chart of a region.** -/
theorem secondDiffLe_wilsonAction_regChart_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg V_bg' : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (regBlockFibreDim L hNf Λ) (-r) r)
      (fun x ↦ wilsonAction4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf V_bg' (embedRegChartVec L hNf Λ x)) -
        wilsonAction4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)))
      (fun v ↦ |β| * ∑ p : Plaquette4D Nf, 15 * plaqBgDist L V_bg V_bg' p *
        plaqLinkSq L Nc Nf (embedRegChartVec L hNf Λ v) p) := by
  obtain ⟨_, hadd, _, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
  exact secondDiffLe_mono_set
    (secondDiffLe_comp_additive (embedRegChartVec L hNf Λ) hadd (embedRegChartVec_sub L hNf Λ)
      (secondDiffLe_wilsonAction_chart_change L Nc Nf V_bg V_bg' β hr0 hr))
    fun _ hx ↦ embedRegChartVec_mem_boxSet L hNf Λ hr0 hx

end

end Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
