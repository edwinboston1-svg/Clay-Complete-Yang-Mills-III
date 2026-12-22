/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D
/-!
# Jets of the stapled path and its differences at one, two and three backgrounds

Namespace
`Aperanton.JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D`.

## What it binds

The nested jets of roots 2037 and 2039 (`NormPair`, `jet2`, `jet3`, `matNormPair`, the jets of
a link at one, two and three backgrounds), the triples of unitary matrices of root 2025, the
second difference in both variables `mixed22` of root 2042, and the stapled path of a coarse
link of the block kernel (`condStepHol`, `condStepSite`, `dblSite4D`, `blockSite4D`; the path is
`fwdTransPath * longTwoStep * fwdTransPath⁻¹` in a group).

## What it proves

1. `SJet`, `sjet_nonneg`, `sjet_mono`, `sjet_one`, `sjet_star`, `sjet_mul`: a member of a star
   ring whose multiplier bound and that of its adjoint are at most `c`; the unit, the adjoint
   and the product (the bounds multiply).
2. `list_prod_le_exp_sum`, `list_sum_jet_exponent`, `list_jetProd_le_exp_five`,
   `list_sum_map_zero`, `list_sum_map_nonneg`, `list_sum_const_mul`, `list_two_mul_sum_le`,
   `list_sq_sum_le`, `list_sum_sq_le_sq_sum`, `list_chart_sums`: sums and products over the
   links of a list; the product of the numbers of the links at the parameters `1 / σ`, `1 / a`
   is at most `exp 5`; the square of a sum is at most the length times the sum of the squares.
3. `le_of_forall_pos_le_continuous`, `le_of_scaled_pair_le`, `le_of_scaled_single_le`,
   `nu_mixed22_le_of_forall_jet`, `mixed12`, `nu_mixed12_le_of_forall_jet`, `secondDiff3`,
   `nu_second_le_of_forall_jet`: THE DIFFERENCES OF A WORD READ OFF ITS JETS, FOR EVERY LIST OF
   LINKS. A family whose jet at all parameters is at most the product over a list of the
   numbers of its links has its difference of the order (2, 2) at most `4 exp 5 σ ^ 2 a ^ 2`,
   of the order (1, 2) at most `2 exp 5 Δ a ^ 2`, of the order (0, 2) at most
   `2 exp 5 a ^ 2`, with `σ`, `σ ^ 2`, `Δ`, `2 a`, `3 a ^ 2` bounds of the sums over the list.
4. `fwdTransStar`, `stapledPathStar`, `fwdTransLinks`, `stapledPathLinks`,
   `stapledPathLinks_length`, `map_condStepHol`, `map_fwdTransStar`, `map_stapledPathStar`,
   `stapledPathStar_apply_one`, `stapledPathStar_apply_two`, `sjet_condStepHol`,
   `sjet_fwdTransStar`, `sjet_stapledPathStar`: THE STAPLED PATH IN A MONOID WITH A STAR and its
   ten links; it commutes with the homomorphisms that keep the star; for a field of links with
   the bounds `m`, each at least one, the path has the product of the bounds of its ten links.
5. `jet2_const`, `one_le_jetNumber`, `one_le_mul_of_parts`, `sjet_const_one`, `sjet_const_two`,
   `sjet_const_three`, `sjet_link_one`, `sjet_link_two`, `sjet_link_three`,
   `abs_re_trace_le_sqrt_mul_frobNorm`: the constant unitary families and the links
   `W b * F k` of unitary matrices at one, two and three backgrounds.
6. `frobNorm_mixed22_stapledPath_le`, `frobNorm_mixed12_stapledPath_le`,
   `frobNorm_second_stapledPath_le`: THE ADJOINT OF THE STAPLED PATH TIMES A UNITARY MATRIX. With
   chart triples of the bounds `2 n x`, `3 n x ^ 2` on the links: its second difference in the
   chart has the Frobenius norm at most `20 exp 5` times the sum of the `n x ^ 2` over the ten
   links; the second difference of its change between two backgrounds at most `20 exp 5 Δ`
   times that sum; its second difference in both variables over three backgrounds at most
   `40 exp 5 σ ^ 2` times that sum.

## Its place

The link action of the block kernel is an average over 192 stapled paths of the real trace of
the adjoint of the path times the coarse value. Statement 6 is its part in the three forms that
the frame which moves with the background asks of the chart potential (the orders (0, 2),
(1, 2) and (2, 2)). It works towards the dial share errors `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Statements 1 to 3 for every ring with a star and every list; statement 4 for every monoid with
a star and all four-dimensional periodic lattices; statements 5 and 6 for the complex square
matrices of every size.
-/

set_option autoImplicit false

namespace Aperanton.JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D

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
open Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D
open Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D
open Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D

noncomputable section

/-! ## Section 1. A member of a star ring with its adjoint -/

/-- A member of a star ring whose multiplier bound and that of its adjoint are at most `c`. -/
structure SJet {F : Type*} [Ring F] [StarRing F] (Q : NormPair F) (x : F) (c : ℝ) : Prop where
  fwd : Q.mu x ≤ c
  adj : Q.mu (star x) ≤ c

theorem sjet_nonneg {F : Type*} [Ring F] [StarRing F] {Q : NormPair F} {x : F} {c : ℝ}
    (h : SJet Q x c) : 0 ≤ c := (Q.mu_nonneg x).trans h.fwd

theorem sjet_mono {F : Type*} [Ring F] [StarRing F] {Q : NormPair F} {x : F} {c c' : ℝ}
    (h : SJet Q x c) (hc : c ≤ c') : SJet Q x c' := ⟨h.fwd.trans hc, h.adj.trans hc⟩

/-- The unit. -/
theorem sjet_one {F : Type*} [Ring F] [StarRing F] (Q : NormPair F) : SJet Q 1 1 :=
  ⟨Q.mu_one, by rw [star_one]; exact Q.mu_one⟩

/-- The adjoint. -/
theorem sjet_star {F : Type*} [Ring F] [StarRing F] {Q : NormPair F} {x : F} {c : ℝ}
    (h : SJet Q x c) : SJet Q (star x) c := ⟨h.adj, by rw [star_star]; exact h.fwd⟩

/-- **The product.** The bounds multiply. -/
theorem sjet_mul {F : Type*} [Ring F] [StarRing F] {Q : NormPair F} {x y : F} {c c' : ℝ}
    (h : SJet Q x c) (h' : SJet Q y c') : SJet Q (x * y) (c * c') := by
  refine ⟨(Q.mu_mul x y).trans (mul_le_mul h.fwd h'.fwd (Q.mu_nonneg y) (sjet_nonneg h)), ?_⟩
  rw [star_mul, mul_comm c c']
  exact (Q.mu_mul _ _).trans (mul_le_mul h'.adj h.adj (Q.mu_nonneg _) (sjet_nonneg h'))

/-! ## Section 2. Sums and products over the links of a list -/

/-- A product over a list of numbers that are each at most an exponential. -/
theorem list_prod_le_exp_sum {α : Type*} (l : List α) (m z : α → ℝ) (h0 : ∀ x ∈ l, 0 ≤ m x)
    (h : ∀ x ∈ l, m x ≤ Real.exp (z x)) : (l.map m).prod ≤ Real.exp (l.map z).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Real.exp_add]
    have hl0 : ∀ y ∈ l, 0 ≤ m y := fun y hy ↦ h0 y (List.mem_cons.mpr (Or.inr hy))
    have hl : ∀ y ∈ l, m y ≤ Real.exp (z y) := fun y hy ↦ h y (List.mem_cons.mpr (Or.inr hy))
    have hp : 0 ≤ (l.map m).prod := by
      refine List.prod_nonneg fun b hb ↦ ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact hl0 y hy
    exact mul_le_mul (h x (List.mem_cons.mpr (Or.inl rfl))) (ih hl0 hl) hp (Real.exp_pos _).le

/-- The sum over a list of the parts of the numbers of its links. -/
theorem list_sum_jet_exponent {α : Type*} (l : List α) (ε φ e f : α → ℝ) (s t : ℝ) :
    (l.map fun x ↦ s * ε x + s ^ 2 * φ x / 2 + (t * e x + t ^ 2 * f x / 2)).sum =
      s * (l.map ε).sum + s ^ 2 * (l.map φ).sum / 2 +
        (t * (l.map e).sum + t ^ 2 * (l.map f).sum / 2) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **The product of the numbers of the links of a list is at most `exp 5`** at the parameters
    `1 / σ` and `1 / a`, when the sums of the four bounds over the list are at most `σ`,
    `σ ^ 2`, `2 a` and `3 a ^ 2`. -/
theorem list_jetProd_le_exp_five {α : Type*} (l : List α) (ε φ e f : α → ℝ)
    (hε : ∀ x ∈ l, 0 ≤ ε x) (hφ : ∀ x ∈ l, 0 ≤ φ x) (he : ∀ x ∈ l, 0 ≤ e x)
    (hf : ∀ x ∈ l, 0 ≤ f x) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (h1 : (l.map ε).sum ≤ σ)
    (h2 : (l.map φ).sum ≤ σ ^ 2) (h3 : (l.map e).sum ≤ 2 * a)
    (h4 : (l.map f).sum ≤ 3 * a ^ 2) :
    (l.map fun x ↦ (1 + 1 / σ * ε x + (1 / σ) ^ 2 * φ x / 2) *
      (1 + 1 / a * e x + (1 / a) ^ 2 * f x / 2)).prod ≤ Real.exp 5 := by
  have hs : (0 : ℝ) ≤ 1 / σ := by positivity
  have ht : (0 : ℝ) ≤ 1 / a := by positivity
  have key := list_prod_le_exp_sum l
    (fun x ↦ (1 + 1 / σ * ε x + (1 / σ) ^ 2 * φ x / 2) *
      (1 + 1 / a * e x + (1 / a) ^ 2 * f x / 2))
    (fun x ↦ 1 / σ * ε x + (1 / σ) ^ 2 * φ x / 2 + (1 / a * e x + (1 / a) ^ 2 * f x / 2))
    (fun x hx ↦ by
      have a1 : 0 ≤ 1 / σ * ε x := mul_nonneg hs (hε x hx)
      have a2 : 0 ≤ (1 / σ) ^ 2 * φ x / 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (hφ x hx)) (by norm_num)
      have a3 : 0 ≤ 1 / a * e x := mul_nonneg ht (he x hx)
      have a4 : 0 ≤ (1 / a) ^ 2 * f x / 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (hf x hx)) (by norm_num)
      exact mul_nonneg (by linarith) (by linarith))
    (fun x hx ↦ jetProd_le_exp (mul_nonneg ht (he x hx))
      (div_nonneg (mul_nonneg (sq_nonneg _) (hf x hx)) (by norm_num)))
  refine key.trans (Real.exp_le_exp.mpr ?_)
  rw [list_sum_jet_exponent l ε φ e f (1 / σ) (1 / a)]
  have q1 : 1 / σ * (l.map ε).sum ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h1 hs
    rwa [one_div_mul_cancel hσ.ne'] at h
  have q2 : (1 / σ) ^ 2 * (l.map φ).sum ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 / σ))
    rwa [← mul_pow, one_div_mul_cancel hσ.ne', one_pow] at h
  have q3 : 1 / a * (l.map e).sum ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left h3 ht
    have e' : 1 / a * (2 * a) = 2 := by field_simp
    rwa [e'] at h
  have q4 : (1 / a) ^ 2 * (l.map f).sum ≤ 3 := by
    have h := mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 / a))
    have e' : (1 / a) ^ 2 * (3 * a ^ 2) = 3 := by field_simp
    rwa [e'] at h
  linarith only [q1, q2, q3, q4]

theorem list_sum_map_zero {α : Type*} (l : List α) : (l.map fun _ ↦ (0 : ℝ)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

theorem list_sum_map_nonneg {α : Type*} (l : List α) (n : α → ℝ) (hn : ∀ x ∈ l, 0 ≤ n x) :
    0 ≤ (l.map n).sum := by
  refine List.sum_nonneg fun b hb ↦ ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact hn y hy

theorem list_sum_const_mul {α : Type*} (l : List α) (c : ℝ) (n : α → ℝ) :
    (l.map fun x ↦ c * n x).sum = c * (l.map n).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem list_two_mul_sum_le {α : Type*} (l : List α) (n : α → ℝ) (a : ℝ) :
    2 * a * (l.map n).sum ≤ l.length * a ^ 2 + (l.map fun x ↦ n x ^ 2).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (a - n x)]

/-- The square of a sum over a list is at most the length times the sum of the squares. -/
theorem list_sq_sum_le {α : Type*} (l : List α) (n : α → ℝ) :
    (l.map n).sum ^ 2 ≤ l.length * (l.map fun x ↦ n x ^ 2).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [list_two_mul_sum_le l n (n x)]

/-- The sum of the squares of numbers that are not negative is at most the square of the
    sum. -/
theorem list_sum_sq_le_sq_sum {α : Type*} (l : List α) (n : α → ℝ) (hn : ∀ x ∈ l, 0 ≤ n x) :
    (l.map fun x ↦ n x ^ 2).sum ≤ (l.map n).sum ^ 2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : 0 ≤ n x := hn x (List.mem_cons.mpr (Or.inl rfl))
    have hl : ∀ y ∈ l, 0 ≤ n y := fun y hy ↦ hn y (List.mem_cons.mpr (Or.inr hy))
    have hS := list_sum_map_nonneg l n hl
    have h := ih hl
    simp only [List.map_cons, List.sum_cons]
    nlinarith [mul_nonneg hx hS]

/-- The sums over a list of the bounds `2 n` and `3 n ^ 2` of the chart triples. -/
theorem list_chart_sums {α : Type*} (l : List α) (n : α → ℝ) (hn : ∀ x ∈ l, 0 ≤ n x) :
    (l.map fun x ↦ 2 * n x).sum ≤ 2 * (l.map n).sum ∧
      (l.map fun x ↦ 3 * n x ^ 2).sum ≤ 3 * (l.map n).sum ^ 2 :=
  ⟨le_of_eq (list_sum_const_mul l 2 n),
    (le_of_eq (list_sum_const_mul l 3 fun x ↦ n x ^ 2)).trans
      (mul_le_mul_of_nonneg_left (list_sum_sq_le_sq_sum l n hn) (by norm_num))⟩

/-! ## Section 3. The differences of a word read off its jets, for every list of links -/

/-- A bound at every larger argument of a continuous function holds at the argument. -/
theorem le_of_forall_pos_le_continuous {x : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ η : ℝ, 0 < η → x ≤ g η) : x ≤ g 0 := by
  have ht : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η hη ↦ h η hη)

theorem le_of_scaled_pair_le {X Y N E : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (h : 1 / X * ((1 / Y) ^ 2 * N / 2) ≤ E) : N ≤ 2 * E * X * Y ^ 2 := by
  have hX1 : X * (1 / X) = 1 := mul_one_div_cancel hX.ne'
  have hY1 : Y * (1 / Y) = 1 := mul_one_div_cancel hY.ne'
  have hid : 2 * X * Y ^ 2 * (1 / X * ((1 / Y) ^ 2 * N / 2)) =
      X * (1 / X) * (Y * (1 / Y)) ^ 2 * N := by ring
  rw [hX1, hY1, one_mul, one_pow, one_mul] at hid
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * X * Y ^ 2)
  rw [hid] at hmul
  linarith

theorem le_of_scaled_single_le {Y N E : ℝ} (hY : 0 < Y) (h : (1 / Y) ^ 2 * N / 2 ≤ E) :
    N ≤ 2 * E * Y ^ 2 := by
  have hY1 : Y * (1 / Y) = 1 := mul_one_div_cancel hY.ne'
  have hid : 2 * Y ^ 2 * ((1 / Y) ^ 2 * N / 2) = (Y * (1 / Y)) ^ 2 * N := by ring
  rw [hY1, one_pow, one_mul] at hid
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * Y ^ 2)
  rw [hid] at hmul
  linarith

/-- **Three backgrounds and three points of the chart: the second difference in both variables
    of a word.** For a family whose nested jet at all parameters is at most the product over a
    list of links of their numbers, with the sums of the bounds of the links at most `σ`,
    `σ ^ 2`, `2 a` and `3 a ^ 2`. -/
theorem nu_mixed22_le_of_forall_jet {A : Type*} [Ring A] (P : NormPair A) {α : Type*}
    (l : List α) (ε φ e f : α → ℝ) (hε : ∀ x ∈ l, 0 ≤ ε x) (hφ : ∀ x ∈ l, 0 ≤ φ x)
    (he : ∀ x ∈ l, 0 ≤ e x) (hf : ∀ x ∈ l, 0 ≤ f x) (R : Fin 3 → Fin 3 → A)
    (hjet : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t), (jet3 (jet3 P t ht) s hs).mu R ≤
      (l.map fun x ↦ (1 + s * ε x + s ^ 2 * φ x / 2) * (1 + t * e x + t ^ 2 * f x / 2)).prod)
    {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (h1 : (l.map ε).sum ≤ σ)
    (h2 : (l.map φ).sum ≤ σ ^ 2) (h3 : (l.map e).sum ≤ 2 * a)
    (h4 : (l.map f).sum ≤ 3 * a ^ 2) :
    P.nu (mixed22 R) ≤ 4 * Real.exp 5 * σ ^ 2 * a ^ 2 := by
  refine le_of_forall_pos_le_mul_sq_mul_sq fun η hη ↦ ?_
  have hσ' : 0 < σ + η := by linarith
  have ha' : 0 < a + η := by linarith
  have hs : (0 : ℝ) ≤ 1 / (σ + η) := by positivity
  have ht : (0 : ℝ) ≤ 1 / (a + η) := by positivity
  have hnum := list_jetProd_le_exp_five l ε φ e f hε hφ he hf hσ' ha' (by linarith)
    (by nlinarith [mul_nonneg hσ hη.le, sq_nonneg η]) (by linarith)
    (by nlinarith [mul_nonneg ha hη.le, sq_nonneg η])
  exact nu_mixed22_le_of_jet P hσ' ha' hs ht R ((hjet _ _ hs ht).trans hnum)

/-- The second difference in the inner variable of the first difference in the outer one, for
    a family on two times three nodes. -/
def mixed12 {A : Type*} [AddCommGroup A] (R : Fin 2 → Fin 3 → A) : A :=
  (R 1 2 - R 0 2) + (R 1 0 - R 0 0) - (R 1 1 - R 0 1) - (R 1 1 - R 0 1)

/-- **Two backgrounds and three points of the chart: the second difference in the chart of the
    change of a word.** With the sum of the distances of the backgrounds at most `Δ` and the
    sums of the bounds of the chart triples at most `2 a` and `3 a ^ 2`. -/
theorem nu_mixed12_le_of_forall_jet {A : Type*} [Ring A] (P : NormPair A) {α : Type*}
    (l : List α) (δ e f : α → ℝ) (hδ : ∀ x ∈ l, 0 ≤ δ x) (he : ∀ x ∈ l, 0 ≤ e x)
    (hf : ∀ x ∈ l, 0 ≤ f x) (R : Fin 2 → Fin 3 → A)
    (hjet : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t), (jet2 (jet3 P t ht) s hs).mu R ≤
      (l.map fun x ↦ (1 + s * δ x) * (1 + t * e x + t ^ 2 * f x / 2)).prod)
    {Δ a : ℝ} (hΔ : 0 ≤ Δ) (ha : 0 ≤ a) (h1 : (l.map δ).sum ≤ Δ)
    (h3 : (l.map e).sum ≤ 2 * a) (h4 : (l.map f).sum ≤ 3 * a ^ 2) :
    P.nu (mixed12 R) ≤ 2 * Real.exp 5 * Δ * a ^ 2 := by
  have hg : Continuous fun η : ℝ ↦ 2 * Real.exp 5 * (Δ + η) * (a + η) ^ 2 := by fun_prop
  have key := le_of_forall_pos_le_continuous hg (x := P.nu (mixed12 R)) fun η hη ↦ by
    have hΔ' : 0 < Δ + η := by linarith
    have ha' : 0 < a + η := by linarith
    have hs : (0 : ℝ) ≤ 1 / (Δ + η) := by positivity
    have ht : (0 : ℝ) ≤ 1 / (a + η) := by positivity
    have hnum := list_jetProd_le_exp_five l δ (fun _ ↦ 0) e f hδ (fun _ _ ↦ le_rfl) he hf hΔ'
      ha' (by linarith) (by rw [list_sum_map_zero]; positivity) (by linarith)
      (by nlinarith [mul_nonneg ha hη.le, sq_nonneg η])
    simp only [mul_zero, zero_div, add_zero] at hnum
    have hread : 1 / (Δ + η) * ((1 / (a + η)) ^ 2 * P.nu (mixed12 R) / 2) ≤ Real.exp 5 :=
      (jet2_jet3_read P hs ht R).trans ((hjet _ _ hs ht).trans hnum)
    exact le_of_scaled_pair_le hΔ' ha' hread
  simpa using key

/-- The second difference of a family on three nodes. -/
def secondDiff3 {A : Type*} [AddCommGroup A] (R : Fin 3 → A) : A := R 2 + R 0 - R 1 - R 1

/-- **One background and three points of the chart: the second difference of a word.** -/
theorem nu_second_le_of_forall_jet {A : Type*} [Ring A] (P : NormPair A) {α : Type*}
    (l : List α) (e f : α → ℝ) (he : ∀ x ∈ l, 0 ≤ e x) (hf : ∀ x ∈ l, 0 ≤ f x)
    (R : Fin 3 → A)
    (hjet : ∀ (t : ℝ) (ht : 0 ≤ t), (jet3 P t ht).mu R ≤
      (l.map fun x ↦ 1 + t * e x + t ^ 2 * f x / 2).prod)
    {a : ℝ} (ha : 0 ≤ a) (h3 : (l.map e).sum ≤ 2 * a) (h4 : (l.map f).sum ≤ 3 * a ^ 2) :
    P.nu (secondDiff3 R) ≤ 2 * Real.exp 5 * a ^ 2 := by
  have hg : Continuous fun η : ℝ ↦ 2 * Real.exp 5 * (a + η) ^ 2 := by fun_prop
  have key := le_of_forall_pos_le_continuous hg (x := P.nu (secondDiff3 R)) fun η hη ↦ by
    have ha' : 0 < a + η := by linarith
    have ht : (0 : ℝ) ≤ 1 / (a + η) := by positivity
    have hnum := list_jetProd_le_exp_five l (fun _ ↦ 0) (fun _ ↦ 0) e f (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) he hf one_pos ha' (by rw [list_sum_map_zero]; exact zero_le_one)
      (by rw [list_sum_map_zero]; positivity) (by linarith)
      (by nlinarith [mul_nonneg ha hη.le, sq_nonneg η])
    simp only [mul_zero, zero_div, add_zero, one_mul] at hnum
    have hread : (1 / (a + η)) ^ 2 * P.nu (secondDiff3 R) / 2 ≤ Real.exp 5 :=
      ((jet3_parts_le P ht R).2.2.1).trans ((hjet _ ht).trans hnum)
    exact le_of_scaled_single_le ha' hread
  simpa using key

/-! ## Section 4. The stapled path in a monoid with a star -/

/-- The transverse path of four conditional steps, in a monoid. -/
def fwdTransStar {F : Type*} [Monoid F] {Nf : Fin 4 → ℕ} (M : Link4D Nf → F) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : F :=
  condStepHol M z (σ 0) (η (σ 0)) *
    condStepHol M (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) *
    condStepHol M (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
      (η (σ 2)) *
    condStepHol M (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1)
      (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3))

/-- The stapled path of a coarse link, in a monoid with a star: the transverse path at the
    doubled site, the two steps along the link at the block site, and the star of the
    transverse path at the doubled site of the end of the link. -/
def stapledPathStar {F : Type*} [Monoid F] [Star F] {Nf Nc : Fin 4 → ℕ} (M : Link4D Nf → F)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : F :=
  fwdTransStar M (dblSite4D ℓ.1) η σ *
    (M ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2) *
      M (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2)) *
    star (fwdTransStar M (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)

/-- The four links of the transverse path, a link also where the step is not taken. -/
def fwdTransLinks {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : List (Link4D Nf) :=
  [(z, σ 0), (condStepSite z (σ 0) (η (σ 0)), σ 1),
    (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)), σ 2),
    (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
      (η (σ 2)), σ 3)]

/-- The ten links of the stapled path of a coarse link. -/
def stapledPathLinks {Nc : Fin 4 → ℕ} (Nf : Fin 4 → ℕ) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : List (Link4D Nf) :=
  fwdTransLinks (dblSite4D ℓ.1) η σ ++
    ([((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2),
        (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2)] ++
      fwdTransLinks (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)

theorem stapledPathLinks_length {Nc : Fin 4 → ℕ} (Nf : Fin 4 → ℕ) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : (stapledPathLinks Nf ℓ η σ).length = 10 :=
  rfl

/-- A map that keeps the unit commutes with a conditional step. -/
theorem map_condStepHol {F F' : Type*} [One F] [One F'] (φ : F → F') (h1 : φ 1 = 1)
    {Nf : Fin 4 → ℕ} (M : Link4D Nf → F) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    φ (condStepHol M y ν b) = condStepHol (fun e ↦ φ (M e)) y ν b := by
  cases b
  · exact h1
  · rfl

/-- A homomorphism of monoids commutes with the transverse path. -/
theorem map_fwdTransStar {F F' : Type*} [Monoid F] [Monoid F'] (φ : F →* F')
    {Nf : Fin 4 → ℕ} (M : Link4D Nf → F) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    φ (fwdTransStar M z η σ) = fwdTransStar (fun e ↦ φ (M e)) z η σ := by
  unfold fwdTransStar
  rw [map_mul, map_mul, map_mul, map_condStepHol φ (map_one φ), map_condStepHol φ (map_one φ),
    map_condStepHol φ (map_one φ), map_condStepHol φ (map_one φ)]

/-- A homomorphism of monoids that commutes with the star commutes with the stapled path. -/
theorem map_stapledPathStar {F F' : Type*} [Monoid F] [Star F] [Monoid F'] [Star F']
    (φ : F →* F') (hstar : ∀ x, φ (star x) = star (φ x)) {Nf Nc : Fin 4 → ℕ}
    (M : Link4D Nf → F) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    φ (stapledPathStar M ℓ η σ) = stapledPathStar (fun e ↦ φ (M e)) ℓ η σ := by
  unfold stapledPathStar
  rw [map_mul, map_mul, map_mul, hstar, map_fwdTransStar, map_fwdTransStar]

/-- The stapled path of a field of families in one variable, at a point. -/
theorem stapledPathStar_apply_one {F κ : Type*} [Monoid F] [Star F] {Nf Nc : Fin 4 → ℕ}
    (M : Link4D Nf → κ → F) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (k : κ) : stapledPathStar M ℓ η σ k = stapledPathStar (fun e ↦ M e k) ℓ η σ :=
  map_stapledPathStar (Pi.evalMonoidHom (fun _ : κ ↦ F) k) (fun _ ↦ rfl) M ℓ η σ

/-- The stapled path of a field of families in two variables, at a point. -/
theorem stapledPathStar_apply_two {F ι κ : Type*} [Monoid F] [Star F] {Nf Nc : Fin 4 → ℕ}
    (M : Link4D Nf → ι → κ → F) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (b : ι) (k : κ) : stapledPathStar M ℓ η σ b k = stapledPathStar (fun e ↦ M e b k) ℓ η σ :=
  map_stapledPathStar ((Pi.evalMonoidHom (fun _ : κ ↦ F) k).comp
    (Pi.evalMonoidHom (fun _ : ι ↦ κ → F) b)) (fun _ ↦ rfl) M ℓ η σ

/-- A conditional step of a field whose links have the bounds `m`, each at least one. -/
theorem sjet_condStepHol {F : Type*} [Ring F] [StarRing F] {Q : NormPair F} {Nf : Fin 4 → ℕ}
    {M : Link4D Nf → F} {m : Link4D Nf → ℝ} (hM : ∀ e, SJet Q (M e) (m e))
    (hm : ∀ e, 1 ≤ m e) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    SJet Q (condStepHol M y ν b) (m (y, ν)) := by
  cases b
  · exact sjet_mono (sjet_one Q) (hm _)
  · exact hM _

/-- The transverse path: the product of the bounds of its four links. -/
theorem sjet_fwdTransStar {F : Type*} [Ring F] [StarRing F] {Q : NormPair F} {Nf : Fin 4 → ℕ}
    {M : Link4D Nf → F} {m : Link4D Nf → ℝ} (hM : ∀ e, SJet Q (M e) (m e))
    (hm : ∀ e, 1 ≤ m e) (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    SJet Q (fwdTransStar M z η σ) ((fwdTransLinks z η σ).map m).prod := by
  have h := sjet_mul (sjet_mul (sjet_mul (sjet_condStepHol hM hm z (σ 0) (η (σ 0)))
    (sjet_condStepHol hM hm (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))))
    (sjet_condStepHol hM hm (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))))
    (sjet_condStepHol hM hm (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0)))
      (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)))
  refine sjet_mono h (le_of_eq ?_)
  simp only [fwdTransLinks, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc]

/-- **The stapled path: the product of the bounds of its ten links.** -/
theorem sjet_stapledPathStar {F : Type*} [Ring F] [StarRing F] {Q : NormPair F}
    {Nf Nc : Fin 4 → ℕ} {M : Link4D Nf → F} {m : Link4D Nf → ℝ}
    (hM : ∀ e, SJet Q (M e) (m e)) (hm : ∀ e, 1 ≤ m e) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    SJet Q (stapledPathStar M ℓ η σ) ((stapledPathLinks Nf ℓ η σ).map m).prod := by
  have h := sjet_mul (sjet_mul (sjet_fwdTransStar hM hm (dblSite4D ℓ.1) η σ)
    (sjet_mul (hM ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2))
      (hM (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2))))
    (sjet_star (sjet_fwdTransStar hM hm (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))
  refine sjet_mono h (le_of_eq ?_)
  simp only [stapledPathLinks, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-! ## Section 5. Families of unitary matrices: the constants and the links -/

/-- The jets on two nodes of the constant families are the two functions themselves. -/
theorem jet2_const {A : Type*} [Ring A] (P : NormPair A) {s : ℝ} (hs : 0 ≤ s) (a : A) :
    (jet2 P s hs).mu (fun _ ↦ a) = P.mu a ∧ (jet2 P s hs).nu (fun _ ↦ a) = P.nu a :=
  ⟨jet2Val_const P.nu_zero s a, jet2Val_const P.nu_zero s a⟩

theorem one_le_jetNumber {s e f : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (hf : 0 ≤ f) :
    1 ≤ 1 + s * e + s ^ 2 * f / 2 := by
  have h1 := mul_nonneg hs he
  have h2 : 0 ≤ s ^ 2 * f / 2 := div_nonneg (mul_nonneg (sq_nonneg s) hf) (by norm_num)
  linarith

theorem one_le_mul_of_parts {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by nlinarith

/-- A constant unitary matrix, on three nodes. -/
theorem sjet_const_one {d : ℕ} {w : Matrix (Fin d) (Fin d) ℂ}
    (hw : w ∈ Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    SJet (jet3 (matNormPair d) t ht) (fun _ ↦ w) 1 := by
  have h : ∀ x : Matrix (Fin d) (Fin d) ℂ, x ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (jet3 (matNormPair d) t ht).mu (fun _ ↦ x) ≤ 1 := by
    intro x hx
    rw [(jet3_const (matNormPair d) ht x).1]
    exact (unitaryMu_of_mem hx).le
  exact ⟨h w hw, h (star w) (Unitary.star_mem hw)⟩

/-- A constant unitary matrix, on two times three nodes. -/
theorem sjet_const_two {d : ℕ} {w : Matrix (Fin d) (Fin d) ℂ}
    (hw : w ∈ Matrix.unitaryGroup (Fin d) ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    SJet (jet2 (jet3 (matNormPair d) t ht) s hs) (fun _ _ ↦ w) 1 := by
  have h : ∀ x : Matrix (Fin d) (Fin d) ℂ, x ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (jet2 (jet3 (matNormPair d) t ht) s hs).mu (fun _ _ ↦ x) ≤ 1 := by
    intro x hx
    rw [(jet2_const (jet3 (matNormPair d) t ht) hs (fun _ ↦ x)).1,
      (jet3_const (matNormPair d) ht x).1]
    exact (unitaryMu_of_mem hx).le
  exact ⟨h w hw, h (star w) (Unitary.star_mem hw)⟩

/-- A constant unitary matrix, on three times three nodes. -/
theorem sjet_const_three {d : ℕ} {w : Matrix (Fin d) (Fin d) ℂ}
    (hw : w ∈ Matrix.unitaryGroup (Fin d) ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    SJet (jet3 (jet3 (matNormPair d) t ht) s hs) (fun _ _ ↦ w) 1 := by
  have h : ∀ x : Matrix (Fin d) (Fin d) ℂ, x ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (jet3 (jet3 (matNormPair d) t ht) s hs).mu (fun _ _ ↦ x) ≤ 1 := by
    intro x hx
    rw [(jet3_const (jet3 (matNormPair d) t ht) hs (fun _ ↦ x)).1,
      (jet3_const (matNormPair d) ht x).1]
    exact (unitaryMu_of_mem hx).le
  exact ⟨h w hw, h (star w) (Unitary.star_mem hw)⟩

/-- A link at one background and three points of the chart. -/
theorem sjet_link_one {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ}
    {F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {e f : ℝ} (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hF : UTriple (F 2) (F 1) (F 0) e f) {t : ℝ} (ht : 0 ≤ t) :
    SJet (jet3 (matNormPair d) t ht) (fun k ↦ W * F k) (1 + t * e + t ^ 2 * f / 2) :=
  ⟨jet3_mu_le_of_utriple (F := fun k ↦ W * F k) (utriple_const_mul hW hF) ht,
    jet3_mu_le_of_utriple (F := fun k ↦ (W * F k)ᴴ)
      (utriple_conjTranspose (utriple_const_mul hW hF)) ht⟩

/-- A link at two backgrounds and three points of the chart. -/
theorem sjet_link_two {d : ℕ} {W : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {δ e f : ℝ}
    (h0 : W 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (h1 : W 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : frobNorm (W 1 - W 0) ≤ δ) (hF : UTriple (F 2) (F 1) (F 0) e f) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    SJet (jet2 (jet3 (matNormPair d) t ht) s hs) (fun b k ↦ W b * F k)
      ((1 + s * δ) * (1 + t * e + t ^ 2 * f / 2)) :=
  ⟨link_jet2_jet3_le h0 h1 hδ hF hs ht, link_conjTranspose_jet2_jet3_le h0 h1 hδ hF hs ht⟩

/-- A link at three backgrounds and three points of the chart. -/
theorem sjet_link_three {d : ℕ} {W F : Fin 3 → Matrix (Fin d) (Fin d) ℂ} {e₀ f₀ e f : ℝ}
    (hW : UTriple (W 2) (W 1) (W 0) e₀ f₀) (hF : UTriple (F 2) (F 1) (F 0) e f) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    SJet (jet3 (jet3 (matNormPair d) t ht) s hs) (fun b k ↦ W b * F k)
      ((1 + s * e₀ + s ^ 2 * f₀ / 2) * (1 + t * e + t ^ 2 * f / 2)) :=
  ⟨link_jet3_jet3_le hW hF hs ht, link_conjTranspose_jet3_jet3_le hW hF hs ht⟩

/-- The real trace of a matrix is at most `sqrt d` times its Frobenius norm. -/
theorem abs_re_trace_le_sqrt_mul_frobNorm {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace X).re| ≤ Real.sqrt (d : ℝ) * frobNorm X := by
  have h := abs_re_trace_mul_le_frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) X
  rwa [Matrix.one_mul, frobNorm_one] at h

/-! ## Section 6. The stapled path of links of unitary matrices against a unitary matrix -/

/-- **Three backgrounds and three points of the chart.** For links `W x b * F x k` with
    background triples of the bounds `ε x`, `φ x` and chart triples of the bounds `2 n x`,
    `3 n x ^ 2`, and a unitary matrix `w`: when the sums of `ε` and of `φ` over the ten links
    of the path are at most `σ` and `σ ^ 2`, the second difference in both variables of the
    adjoint of the path times `w` has the Frobenius norm at most `40 exp 5 σ ^ 2` times the sum
    of the `n x ^ 2` over the ten links. -/
theorem frobNorm_mixed22_stapledPath_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4))
    {w : Matrix (Fin d) (Fin d) ℂ} (hw : w ∈ Matrix.unitaryGroup (Fin d) ℂ) {σ : ℝ}
    (hσ : 0 ≤ σ) (h1 : ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ)
    (h2 : ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2) :
    frobNorm (mixed22 fun b k ↦ star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) ≤
      40 * Real.exp 5 * σ ^ 2 * ((stapledPathLinks Nf ℓ η τ).map fun x ↦ n x ^ 2).sum := by
  have hlen : (((stapledPathLinks Nf ℓ η τ).length : ℕ) : ℝ) = 10 := by
    rw [stapledPathLinks_length]
    norm_num
  have hn : ∀ x, 0 ≤ n x := fun x ↦ by
    have h := utriple_first_nonneg (hF x)
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = stapledPathLinks Nf ℓ η τ := ⟨_, rfl⟩
  rw [← hl] at h1 h2 hlen ⊢
  have hS : 0 ≤ (l.map n).sum := list_sum_map_nonneg l n fun x _ ↦ hn x
  have hjet : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      (jet3 (jet3 (matNormPair d) t ht) s hs).mu
        (fun b k ↦ star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) ≤
      (l.map fun x ↦ (1 + s * ε x + s ^ 2 * φ x / 2) *
        (1 + t * (2 * n x) + t ^ 2 * (3 * n x ^ 2) / 2)).prod := by
    intro s t hs ht
    have hR : (fun (b k : Fin 3) ↦
        star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) =
        star (stapledPathStar (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ η τ) *
          (fun _ _ ↦ w) := by
      funext b k
      exact congrArg (fun X ↦ star X * w)
        (stapledPathStar_apply_two (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ η τ b k).symm
    rw [hR]
    have hpath := sjet_stapledPathStar (Q := jet3 (jet3 (matNormPair d) t ht) s hs)
      (M := fun x (b k : Fin 3) ↦ W x b * F x k)
      (m := fun x ↦ (1 + s * ε x + s ^ 2 * φ x / 2) *
        (1 + t * (2 * n x) + t ^ 2 * (3 * n x ^ 2) / 2))
      (fun x ↦ sjet_link_three (hW x) (hF x) hs ht)
      (fun x ↦ one_le_mul_of_parts
        (one_le_jetNumber hs (utriple_first_nonneg (hW x)) (utriple_second_nonneg (hW x)))
        (one_le_jetNumber ht (utriple_first_nonneg (hF x)) (utriple_second_nonneg (hF x))))
      ℓ η τ
    rw [← hl] at hpath
    have h := (sjet_mul (sjet_star hpath) (sjet_const_three hw hs ht)).fwd
    rwa [mul_one] at h
  have hc := list_chart_sums l n fun x _ ↦ hn x
  have hkey : frobNorm (mixed22 fun b k ↦
      star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) ≤
      4 * Real.exp 5 * σ ^ 2 * (l.map n).sum ^ 2 :=
    nu_mixed22_le_of_forall_jet (matNormPair d) l ε φ (fun x ↦ 2 * n x)
      (fun x ↦ 3 * n x ^ 2) (fun x _ ↦ utriple_first_nonneg (hW x))
      (fun x _ ↦ utriple_second_nonneg (hW x)) (fun x _ ↦ utriple_first_nonneg (hF x))
      (fun x _ ↦ utriple_second_nonneg (hF x))
      (fun b k ↦ star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) hjet hσ hS h1 h2
      hc.1 hc.2
  have hcs := list_sq_sum_le l n
  rw [hlen] at hcs
  have hpos : 0 ≤ 4 * Real.exp 5 * σ ^ 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left hcs hpos
  linarith

/-- **Two backgrounds and three points of the chart.** For links `W x b * F x k` with unitary
    backgrounds at the distances `δ x` and chart triples of the bounds `2 n x`, `3 n x ^ 2`, and
    a unitary matrix `w`: when the sum of `δ` over the ten links of the path is at most `Δ`,
    the second difference in the chart of the change of the adjoint of the path times `w` has
    the Frobenius norm at most `20 exp 5 Δ` times the sum of the `n x ^ 2` over the ten
    links. -/
theorem frobNorm_mixed12_stapledPath_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (δ n : Link4D Nf → ℝ)
    (hW0 : ∀ x, W x 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW1 : ∀ x, W x 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : ∀ x, frobNorm (W x 1 - W x 0) ≤ δ x)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4))
    {w : Matrix (Fin d) (Fin d) ℂ} (hw : w ∈ Matrix.unitaryGroup (Fin d) ℂ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h1 : ((stapledPathLinks Nf ℓ η τ).map δ).sum ≤ Δ) :
    frobNorm (mixed12 fun b k ↦ star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) ≤
      20 * Real.exp 5 * Δ * ((stapledPathLinks Nf ℓ η τ).map fun x ↦ n x ^ 2).sum := by
  have hlen : (((stapledPathLinks Nf ℓ η τ).length : ℕ) : ℝ) = 10 := by
    rw [stapledPathLinks_length]
    norm_num
  have hn : ∀ x, 0 ≤ n x := fun x ↦ by
    have h := utriple_first_nonneg (hF x)
    linarith
  have hδ0 : ∀ x, 0 ≤ δ x := fun x ↦ (frobNorm_nonneg _).trans (hδ x)
  obtain ⟨l, hl⟩ : ∃ l, l = stapledPathLinks Nf ℓ η τ := ⟨_, rfl⟩
  rw [← hl] at h1 hlen ⊢
  have hS : 0 ≤ (l.map n).sum := list_sum_map_nonneg l n fun x _ ↦ hn x
  have hjet : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      (jet2 (jet3 (matNormPair d) t ht) s hs).mu
        (fun b k ↦ star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) ≤
      (l.map fun x ↦ (1 + s * δ x) *
        (1 + t * (2 * n x) + t ^ 2 * (3 * n x ^ 2) / 2)).prod := by
    intro s t hs ht
    have hR : (fun (b : Fin 2) (k : Fin 3) ↦
        star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) =
        star (stapledPathStar (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ η τ) *
          (fun _ _ ↦ w) := by
      funext b k
      exact congrArg (fun X ↦ star X * w) (stapledPathStar_apply_two
        (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ η τ b k).symm
    rw [hR]
    have hpath := sjet_stapledPathStar (Q := jet2 (jet3 (matNormPair d) t ht) s hs)
      (M := fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k)
      (m := fun x ↦ (1 + s * δ x) * (1 + t * (2 * n x) + t ^ 2 * (3 * n x ^ 2) / 2))
      (fun x ↦ sjet_link_two (hW0 x) (hW1 x) (hδ x) (hF x) hs ht)
      (fun x ↦ one_le_mul_of_parts (by nlinarith [mul_nonneg hs (hδ0 x)])
        (one_le_jetNumber ht (utriple_first_nonneg (hF x)) (utriple_second_nonneg (hF x))))
      ℓ η τ
    rw [← hl] at hpath
    have h := (sjet_mul (sjet_star hpath) (sjet_const_two hw hs ht)).fwd
    rwa [mul_one] at h
  have hc := list_chart_sums l n fun x _ ↦ hn x
  have hkey : frobNorm (mixed12 fun b k ↦
      star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) ≤
      2 * Real.exp 5 * Δ * (l.map n).sum ^ 2 :=
    nu_mixed12_le_of_forall_jet (matNormPair d) l δ (fun x ↦ 2 * n x)
      (fun x ↦ 3 * n x ^ 2) (fun x _ ↦ hδ0 x) (fun x _ ↦ utriple_first_nonneg (hF x))
      (fun x _ ↦ utriple_second_nonneg (hF x))
      (fun b k ↦ star (stapledPathStar (fun x ↦ W x b * F x k) ℓ η τ) * w) hjet hΔ hS h1
      hc.1 hc.2
  have hcs := list_sq_sum_le l n
  rw [hlen] at hcs
  have hpos : 0 ≤ 2 * Real.exp 5 * Δ := by positivity
  have hstep := mul_le_mul_of_nonneg_left hcs hpos
  linarith

/-- **One background and three points of the chart.** For links `W x * F x k` with unitary
    backgrounds and chart triples of the bounds `2 n x`, `3 n x ^ 2`, and a unitary matrix `w`:
    the second difference in the chart of the adjoint of the path times `w` has the Frobenius
    norm at most `20 exp 5` times the sum of the `n x ^ 2` over the ten links. -/
theorem frobNorm_second_stapledPath_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (n : Link4D Nf → ℝ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4))
    {w : Matrix (Fin d) (Fin d) ℂ} (hw : w ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm (secondDiff3 fun k ↦ star (stapledPathStar (fun x ↦ W x * F x k) ℓ η τ) * w) ≤
      20 * Real.exp 5 * ((stapledPathLinks Nf ℓ η τ).map fun x ↦ n x ^ 2).sum := by
  have hlen : (((stapledPathLinks Nf ℓ η τ).length : ℕ) : ℝ) = 10 := by
    rw [stapledPathLinks_length]
    norm_num
  have hn : ∀ x, 0 ≤ n x := fun x ↦ by
    have h := utriple_first_nonneg (hF x)
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = stapledPathLinks Nf ℓ η τ := ⟨_, rfl⟩
  rw [← hl] at hlen ⊢
  have hS : 0 ≤ (l.map n).sum := list_sum_map_nonneg l n fun x _ ↦ hn x
  have hjet : ∀ (t : ℝ) (ht : 0 ≤ t),
      (jet3 (matNormPair d) t ht).mu
        (fun k ↦ star (stapledPathStar (fun x ↦ W x * F x k) ℓ η τ) * w) ≤
      (l.map fun x ↦ 1 + t * (2 * n x) + t ^ 2 * (3 * n x ^ 2) / 2).prod := by
    intro t ht
    have hR : (fun (k : Fin 3) ↦ star (stapledPathStar (fun x ↦ W x * F x k) ℓ η τ) * w) =
        star (stapledPathStar (fun x (k : Fin 3) ↦ W x * F x k) ℓ η τ) * (fun _ ↦ w) := by
      funext k
      exact congrArg (fun X ↦ star X * w)
        (stapledPathStar_apply_one (fun x (k : Fin 3) ↦ W x * F x k) ℓ η τ k).symm
    rw [hR]
    have hpath := sjet_stapledPathStar (Q := jet3 (matNormPair d) t ht)
      (M := fun x (k : Fin 3) ↦ W x * F x k)
      (m := fun x ↦ 1 + t * (2 * n x) + t ^ 2 * (3 * n x ^ 2) / 2)
      (fun x ↦ sjet_link_one (hW x) (hF x) ht)
      (fun x ↦ one_le_jetNumber ht (utriple_first_nonneg (hF x))
        (utriple_second_nonneg (hF x))) ℓ η τ
    rw [← hl] at hpath
    have h := (sjet_mul (sjet_star hpath) (sjet_const_one hw ht)).fwd
    rwa [mul_one] at h
  have hc := list_chart_sums l n fun x _ ↦ hn x
  have hkey : frobNorm (secondDiff3 fun k ↦
      star (stapledPathStar (fun x ↦ W x * F x k) ℓ η τ) * w) ≤
      2 * Real.exp 5 * (l.map n).sum ^ 2 :=
    nu_second_le_of_forall_jet (matNormPair d) l (fun x ↦ 2 * n x)
      (fun x ↦ 3 * n x ^ 2) (fun x _ ↦ utriple_first_nonneg (hF x))
      (fun x _ ↦ utriple_second_nonneg (hF x))
      (fun k ↦ star (stapledPathStar (fun x ↦ W x * F x k) ℓ η τ) * w) hjet hS hc.1 hc.2
  have hcs := list_sq_sum_le l n
  rw [hlen] at hcs
  have hpos : 0 ≤ 2 * Real.exp 5 := by positivity
  have hstep := mul_le_mul_of_nonneg_left hcs hpos
  linarith

end

end Aperanton.JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D
