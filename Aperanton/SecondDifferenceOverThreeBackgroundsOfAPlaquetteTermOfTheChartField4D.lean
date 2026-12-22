/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D
/-!
# The second difference over three backgrounds of a plaquette term of the chart field

Namespace
`Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D`.

## What it binds

The nested jets of a link at three backgrounds and three points of the chart (root 2039), the
plaquette word and the triples of root 2025, the chart field of the block step with the
plaquette bounds of root 2028 (`plaqLinkSq`, `chartLink_utriple`), and the bounds of second
differences of root 2022.

## What it proves

1. `mixed22`, `normPair_mu_mul4_le`, `jetProd_le_exp`, `le_of_forall_pos_le_mul_sq_mul_sq`:
   the second difference in both variables of a family on three times three nodes; the
   multiplier bound of a product of four members; a product of two jets is at most the
   exponential of the sum of their parts; a bound at every pair of larger numbers holds at the
   numbers.
2. `frobNorm_mixed22_plaqWord_le_of_pos`, `frobNorm_mixed22_plaqWord_le`,
   `abs_re_trace_mixed22_plaqWord_le`: THE PLAQUETTE WORD AT THREE BACKGROUNDS AND THREE POINTS
   OF THE CHART. For links `W_i b * F_i k` with background triples of the bounds `ε_i`, `φ_i`
   and chart triples of the bounds `e_i`, `f_i`, with `ε₁ + ε₂ + ε₃ + ε₄ <= σ`,
   `φ₁ + φ₂ + φ₃ + φ₄ <= σ ^ 2`, `e₁ + e₂ + e₃ + e₄ <= 2 a` and `f₁ + f₂ + f₃ + f₄ <= 3 a ^ 2`:
   the second difference in both variables of the plaquette word has the Frobenius norm at
   most `4 exp 5 σ ^ 2 a ^ 2`, and its real trace is at most `sqrt d` times that.
3. `chartNode`, `plaqThreeBg`, `bgFirst`, `bgSecond`, `bg_utriple`: the three points
   `u - v`, `u`, `u + v` of the chart; the second difference of a plaquette term over three
   backgrounds; the first-order and the second-order distance of three backgrounds on a link.
4. `plaquette_chart_threeBg_second_diff_le`, `secondDiffLe_plaquette_chart_threeBg`: THE
   SECOND DIFFERENCE IN THE CHART COORDINATES OF THE SECOND DIFFERENCE OVER THREE BACKGROUNDS.
   With `σ` a bound of the sum over the four links of a plaquette of the first-order distances
   and `σ ^ 2` of the sum of the second-order distances, it is at most
   `16 exp 5 sqrt d σ ^ 2` times `plaqLinkSq v p`.

## The field it works towards

For the second difference at a base point with the step `tau`, root 2021 takes the sum of the
two changes of the potential divided by `tau ^ 2`. In the frame of three backgrounds its
Wilson part is the sum over the plaquettes of `plaqThreeBg`, and statement 4 is the hypothesis
`SecondDiffLe` of root 2022 for each of them with a form of the size of the second-order
distance of the backgrounds: for backgrounds that move by `tau` with a second difference of
the order `tau ^ 2`, `σ ^ 2` is of the order `tau ^ 2`. It works towards the dial share errors
`hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung
terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Statements 1 and 2 for the complex square matrices of every size; statements 3 and 4 for every
compact connected simple Lie group, all four-dimensional periodic lattices and every three
background fields with values in the matrix range.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D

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

noncomputable section

/-! ## Section 1. The second difference in both variables, and two bounds of numbers -/

/-- The second difference in both variables of a family on three times three nodes. -/
def mixed22 {A : Type*} [AddCommGroup A] (R : Fin 3 → Fin 3 → A) : A :=
  (R 2 2 + R 0 2 - R 1 2 - R 1 2) + (R 2 0 + R 0 0 - R 1 0 - R 1 0) -
    (R 2 1 + R 0 1 - R 1 1 - R 1 1) - (R 2 1 + R 0 1 - R 1 1 - R 1 1)

/-- The multiplier bound of a product of four members from bounds of the four. -/
theorem normPair_mu_mul4_le {A : Type*} [Ring A] (P : NormPair A) {a b c d : A}
    {ma mb mc md : ℝ} (ha : P.mu a ≤ ma) (hb : P.mu b ≤ mb) (hc : P.mu c ≤ mc)
    (hd : P.mu d ≤ md) : P.mu (a * b * c * d) ≤ ma * mb * mc * md := by
  have h1 : P.mu (a * b) ≤ ma * mb :=
    (P.mu_mul a b).trans (mul_le_mul ha hb (P.mu_nonneg b) ((P.mu_nonneg a).trans ha))
  have h2 : P.mu (a * b * c) ≤ ma * mb * mc :=
    (P.mu_mul _ c).trans (mul_le_mul h1 hc (P.mu_nonneg c) ((P.mu_nonneg _).trans h1))
  exact (P.mu_mul _ d).trans (mul_le_mul h2 hd (P.mu_nonneg d) ((P.mu_nonneg _).trans h2))

/-- A product of two jets is at most the exponential of the sum of their parts. -/
theorem jetProd_le_exp {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    (1 + x₁ + x₂) * (1 + y₁ + y₂) ≤ Real.exp (x₁ + x₂ + (y₁ + y₂)) := by
  rw [Real.exp_add]
  have h1 : 1 + x₁ + x₂ ≤ Real.exp (x₁ + x₂) := by linarith [Real.add_one_le_exp (x₁ + x₂)]
  have h2 : 1 + y₁ + y₂ ≤ Real.exp (y₁ + y₂) := by linarith [Real.add_one_le_exp (y₁ + y₂)]
  exact mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le

/-- A bound at every pair of larger numbers holds at the numbers. -/
theorem le_of_forall_pos_le_mul_sq_mul_sq {x C p q : ℝ}
    (h : ∀ η : ℝ, 0 < η → x ≤ C * (p + η) ^ 2 * (q + η) ^ 2) : x ≤ C * p ^ 2 * q ^ 2 := by
  have hc : Continuous fun η : ℝ ↦ C * (p + η) ^ 2 * (q + η) ^ 2 := by fun_prop
  have ht : Filter.Tendsto (fun η : ℝ ↦ C * (p + η) ^ 2 * (q + η) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * (p + 0) ^ 2 * (q + 0) ^ 2)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hg := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η hη ↦ h η hη)
  simpa using hg

/-! ## Section 2. The plaquette word at three backgrounds and three points of the chart -/

/-- **The second difference in both variables is read off the nested jet** at the parameters
    `1 / σ` and `1 / a`. -/
theorem nu_mixed22_le_of_jet {A : Type*} [Ring A] (P : NormPair A) {σ a B : ℝ} (hσ : 0 < σ)
    (ha : 0 < a) (hs : (0 : ℝ) ≤ 1 / σ) (ht : (0 : ℝ) ≤ 1 / a) (R : Fin 3 → Fin 3 → A)
    (hB : (jet3 (jet3 P (1 / a) ht) (1 / σ) hs).mu R ≤ B) :
    P.nu (mixed22 R) ≤ 4 * B * σ ^ 2 * a ^ 2 := by
  have hread : (1 / σ) ^ 2 * ((1 / a) ^ 2 * P.nu (mixed22 R) / 2) / 2 ≤ B :=
    (jet3_jet3_read P hs ht R).trans hB
  have e : (1 / σ) ^ 2 * ((1 / a) ^ 2 * P.nu (mixed22 R) / 2) / 2 =
      P.nu (mixed22 R) / (4 * σ ^ 2 * a ^ 2) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)] at hread
  linarith

/-- **The product of the numbers of four links is at most `exp 5`** at the parameters `1 / σ`
    and `1 / a`. -/
theorem four_jetProd_le_exp_five {σ a ε₁ ε₂ ε₃ ε₄ φ₁ φ₂ φ₃ φ₄ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃) (hε₄ : 0 ≤ ε₄)
    (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) (hφ₃ : 0 ≤ φ₃) (hφ₄ : 0 ≤ φ₄) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) (hf₄ : 0 ≤ f₄)
    (h1 : ε₁ + ε₂ + ε₃ + ε₄ ≤ σ) (h2 : φ₁ + φ₂ + φ₃ + φ₄ ≤ σ ^ 2)
    (h3 : e₁ + e₂ + e₃ + e₄ ≤ 2 * a) (h4 : f₁ + f₂ + f₃ + f₄ ≤ 3 * a ^ 2) :
    (1 + 1 / σ * ε₁ + (1 / σ) ^ 2 * φ₁ / 2) * (1 + 1 / a * e₁ + (1 / a) ^ 2 * f₁ / 2) *
        ((1 + 1 / σ * ε₂ + (1 / σ) ^ 2 * φ₂ / 2) * (1 + 1 / a * e₂ + (1 / a) ^ 2 * f₂ / 2)) *
        ((1 + 1 / σ * ε₃ + (1 / σ) ^ 2 * φ₃ / 2) * (1 + 1 / a * e₃ + (1 / a) ^ 2 * f₃ / 2)) *
        ((1 + 1 / σ * ε₄ + (1 / σ) ^ 2 * φ₄ / 2) * (1 + 1 / a * e₄ + (1 / a) ^ 2 * f₄ / 2)) ≤
      Real.exp 5 := by
  have hs : (0 : ℝ) ≤ 1 / σ := by positivity
  have ht : (0 : ℝ) ≤ 1 / a := by positivity
  have key : ∀ {ε φ e f : ℝ}, 0 ≤ ε → 0 ≤ φ → 0 ≤ e → 0 ≤ f →
      (1 + 1 / σ * ε + (1 / σ) ^ 2 * φ / 2) * (1 + 1 / a * e + (1 / a) ^ 2 * f / 2) ≤
          Real.exp (1 / σ * ε + (1 / σ) ^ 2 * φ / 2 + (1 / a * e + (1 / a) ^ 2 * f / 2)) ∧
        0 ≤ (1 + 1 / σ * ε + (1 / σ) ^ 2 * φ / 2) * (1 + 1 / a * e + (1 / a) ^ 2 * f / 2) := by
    intro ε φ e f hε hφ he hf
    have a1 : 0 ≤ 1 / σ * ε := mul_nonneg hs hε
    have a2 : 0 ≤ (1 / σ) ^ 2 * φ / 2 := div_nonneg (mul_nonneg (sq_nonneg _) hφ) (by norm_num)
    have a3 : 0 ≤ 1 / a * e := mul_nonneg ht he
    have a4 : 0 ≤ (1 / a) ^ 2 * f / 2 := div_nonneg (mul_nonneg (sq_nonneg _) hf) (by norm_num)
    exact ⟨jetProd_le_exp a3 a4, mul_nonneg (by linarith) (by linarith)⟩
  obtain ⟨x₁, -⟩ := key hε₁ hφ₁ he₁ hf₁
  obtain ⟨x₂, m₂⟩ := key hε₂ hφ₂ he₂ hf₂
  obtain ⟨x₃, m₃⟩ := key hε₃ hφ₃ he₃ hf₃
  obtain ⟨x₄, m₄⟩ := key hε₄ hφ₄ he₄ hf₄
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul x₁ x₂ m₂ (Real.exp_pos _).le) x₃ m₃
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) x₄ m₄
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have q1 : 1 / σ * (ε₁ + ε₂ + ε₃ + ε₄) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h1 hs
    rwa [one_div_mul_cancel hσ.ne'] at h
  have q2 : (1 / σ) ^ 2 * (φ₁ + φ₂ + φ₃ + φ₄) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 / σ))
    rwa [← mul_pow, one_div_mul_cancel hσ.ne', one_pow] at h
  have q3 : 1 / a * (e₁ + e₂ + e₃ + e₄) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left h3 ht
    have e : 1 / a * (2 * a) = 2 := by field_simp
    rwa [e] at h
  have q4 : (1 / a) ^ 2 * (f₁ + f₂ + f₃ + f₄) ≤ 3 := by
    have h := mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 / a))
    have e : (1 / a) ^ 2 * (3 * a ^ 2) = 3 := by field_simp
    rwa [e] at h
  linarith only [q1, q2, q3, q4]

/-- **The second difference in both variables of a plaquette word, for positive bounds.** The
    four links are `W_i b * F_i k` with the background triples `W_i` (bounds `ε_i`, `φ_i`) and
    the chart triples `F_i` (bounds `e_i`, `f_i`). -/
theorem frobNorm_mixed22_plaqWord_le_of_pos {d : ℕ}
    {W₁ W₂ W₃ W₄ F₁ F₂ F₃ F₄ : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {ε₁ ε₂ ε₃ ε₄ φ₁ φ₂ φ₃ φ₄ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ σ a : ℝ}
    (hW₁ : UTriple (W₁ 2) (W₁ 1) (W₁ 0) ε₁ φ₁) (hW₂ : UTriple (W₂ 2) (W₂ 1) (W₂ 0) ε₂ φ₂)
    (hW₃ : UTriple (W₃ 2) (W₃ 1) (W₃ 0) ε₃ φ₃) (hW₄ : UTriple (W₄ 2) (W₄ 1) (W₄ 0) ε₄ φ₄)
    (hF₁ : UTriple (F₁ 2) (F₁ 1) (F₁ 0) e₁ f₁) (hF₂ : UTriple (F₂ 2) (F₂ 1) (F₂ 0) e₂ f₂)
    (hF₃ : UTriple (F₃ 2) (F₃ 1) (F₃ 0) e₃ f₃) (hF₄ : UTriple (F₄ 2) (F₄ 1) (F₄ 0) e₄ f₄)
    (hσ : 0 < σ) (ha : 0 < a) (h1 : ε₁ + ε₂ + ε₃ + ε₄ ≤ σ) (h2 : φ₁ + φ₂ + φ₃ + φ₄ ≤ σ ^ 2)
    (h3 : e₁ + e₂ + e₃ + e₄ ≤ 2 * a) (h4 : f₁ + f₂ + f₃ + f₄ ≤ 3 * a ^ 2) :
    frobNorm (mixed22 fun b k ↦
      plaqWord (W₁ b * F₁ k) (W₂ b * F₂ k) (W₃ b * F₃ k) (W₄ b * F₄ k)) ≤
      4 * Real.exp 5 * σ ^ 2 * a ^ 2 := by
  have hs : (0 : ℝ) ≤ 1 / σ := by positivity
  have ht : (0 : ℝ) ≤ 1 / a := by positivity
  have hmu := normPair_mu_mul4_le (jet3 (jet3 (matNormPair d) (1 / a) ht) (1 / σ) hs)
    (link_jet3_jet3_le hW₁ hF₁ hs ht) (link_jet3_jet3_le hW₂ hF₂ hs ht)
    (link_conjTranspose_jet3_jet3_le hW₃ hF₃ hs ht)
    (link_conjTranspose_jet3_jet3_le hW₄ hF₄ hs ht)
  have hnum := four_jetProd_le_exp_five hσ ha (utriple_first_nonneg hW₁)
    (utriple_first_nonneg hW₂) (utriple_first_nonneg hW₃) (utriple_first_nonneg hW₄)
    (utriple_second_nonneg hW₁) (utriple_second_nonneg hW₂) (utriple_second_nonneg hW₃)
    (utriple_second_nonneg hW₄) (utriple_first_nonneg hF₁) (utriple_first_nonneg hF₂)
    (utriple_first_nonneg hF₃) (utriple_first_nonneg hF₄) (utriple_second_nonneg hF₁)
    (utriple_second_nonneg hF₂) (utriple_second_nonneg hF₃) (utriple_second_nonneg hF₄)
    h1 h2 h3 h4
  have h := nu_mixed22_le_of_jet (matNormPair d) hσ ha hs ht _ (hmu.trans hnum)
  have hR : (fun (b k : Fin 3) ↦
      plaqWord (W₁ b * F₁ k) (W₂ b * F₂ k) (W₃ b * F₃ k) (W₄ b * F₄ k)) =
      (fun b k ↦ W₁ b * F₁ k) * (fun b k ↦ W₂ b * F₂ k) * (fun b k ↦ (W₃ b * F₃ k)ᴴ) *
        (fun b k ↦ (W₄ b * F₄ k)ᴴ) := by
    funext b k
    rfl
  rw [hR]
  exact h

/-- **The second difference in both variables of a plaquette word.** For the bounds `σ` of the
    background triples and `a` of the chart triples, zero admitted. -/
theorem frobNorm_mixed22_plaqWord_le {d : ℕ}
    {W₁ W₂ W₃ W₄ F₁ F₂ F₃ F₄ : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {ε₁ ε₂ ε₃ ε₄ φ₁ φ₂ φ₃ φ₄ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ σ a : ℝ}
    (hW₁ : UTriple (W₁ 2) (W₁ 1) (W₁ 0) ε₁ φ₁) (hW₂ : UTriple (W₂ 2) (W₂ 1) (W₂ 0) ε₂ φ₂)
    (hW₃ : UTriple (W₃ 2) (W₃ 1) (W₃ 0) ε₃ φ₃) (hW₄ : UTriple (W₄ 2) (W₄ 1) (W₄ 0) ε₄ φ₄)
    (hF₁ : UTriple (F₁ 2) (F₁ 1) (F₁ 0) e₁ f₁) (hF₂ : UTriple (F₂ 2) (F₂ 1) (F₂ 0) e₂ f₂)
    (hF₃ : UTriple (F₃ 2) (F₃ 1) (F₃ 0) e₃ f₃) (hF₄ : UTriple (F₄ 2) (F₄ 1) (F₄ 0) e₄ f₄)
    (hσ : 0 ≤ σ) (ha : 0 ≤ a) (h1 : ε₁ + ε₂ + ε₃ + ε₄ ≤ σ) (h2 : φ₁ + φ₂ + φ₃ + φ₄ ≤ σ ^ 2)
    (h3 : e₁ + e₂ + e₃ + e₄ ≤ 2 * a) (h4 : f₁ + f₂ + f₃ + f₄ ≤ 3 * a ^ 2) :
    frobNorm (mixed22 fun b k ↦
      plaqWord (W₁ b * F₁ k) (W₂ b * F₂ k) (W₃ b * F₃ k) (W₄ b * F₄ k)) ≤
      4 * Real.exp 5 * σ ^ 2 * a ^ 2 := by
  refine le_of_forall_pos_le_mul_sq_mul_sq fun η hη ↦ ?_
  refine frobNorm_mixed22_plaqWord_le_of_pos hW₁ hW₂ hW₃ hW₄ hF₁ hF₂ hF₃ hF₄
    (by linarith) (by linarith) (by linarith) ?_ (by linarith) ?_
  · nlinarith [mul_nonneg hσ hη.le, sq_nonneg η]
  · nlinarith [mul_nonneg ha hη.le, sq_nonneg η]

/-- **The real trace of the second difference in both variables of a plaquette word.** -/
theorem abs_re_trace_mixed22_plaqWord_le {d : ℕ}
    {W₁ W₂ W₃ W₄ F₁ F₂ F₃ F₄ : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    {ε₁ ε₂ ε₃ ε₄ φ₁ φ₂ φ₃ φ₄ e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ σ a : ℝ}
    (hW₁ : UTriple (W₁ 2) (W₁ 1) (W₁ 0) ε₁ φ₁) (hW₂ : UTriple (W₂ 2) (W₂ 1) (W₂ 0) ε₂ φ₂)
    (hW₃ : UTriple (W₃ 2) (W₃ 1) (W₃ 0) ε₃ φ₃) (hW₄ : UTriple (W₄ 2) (W₄ 1) (W₄ 0) ε₄ φ₄)
    (hF₁ : UTriple (F₁ 2) (F₁ 1) (F₁ 0) e₁ f₁) (hF₂ : UTriple (F₂ 2) (F₂ 1) (F₂ 0) e₂ f₂)
    (hF₃ : UTriple (F₃ 2) (F₃ 1) (F₃ 0) e₃ f₃) (hF₄ : UTriple (F₄ 2) (F₄ 1) (F₄ 0) e₄ f₄)
    (hσ : 0 ≤ σ) (ha : 0 ≤ a) (h1 : ε₁ + ε₂ + ε₃ + ε₄ ≤ σ) (h2 : φ₁ + φ₂ + φ₃ + φ₄ ≤ σ ^ 2)
    (h3 : e₁ + e₂ + e₃ + e₄ ≤ 2 * a) (h4 : f₁ + f₂ + f₃ + f₄ ≤ 3 * a ^ 2) :
    |(Matrix.trace (mixed22 fun b k ↦
      plaqWord (W₁ b * F₁ k) (W₂ b * F₂ k) (W₃ b * F₃ k) (W₄ b * F₄ k))).re| ≤
      Real.sqrt (d : ℝ) * (4 * Real.exp 5 * σ ^ 2 * a ^ 2) := by
  have h := abs_re_trace_mul_le_frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)
    (mixed22 fun b k ↦ plaqWord (W₁ b * F₁ k) (W₂ b * F₂ k) (W₃ b * F₃ k) (W₄ b * F₄ k))
  rw [Matrix.one_mul, frobNorm_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (frobNorm_mixed22_plaqWord_le hW₁ hW₂ hW₃ hW₄ hF₁ hF₂ hF₃ hF₄ hσ ha h1 h2 h3 h4)
    (Real.sqrt_nonneg _))

/-! ## Section 3. A plaquette term of the chart field at three backgrounds -/

/-- The three points `u - v`, `u`, `u + v` of the chart. -/
def chartNode {D : ℕ} (u v : Fin D → ℝ) : Fin 3 → (Fin D → ℝ)
  | ⟨0, _⟩ => u - v
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => u + v

theorem chartNode_zero {D : ℕ} (u v : Fin D → ℝ) : chartNode u v 0 = u - v := rfl

theorem chartNode_one {D : ℕ} (u v : Fin D → ℝ) : chartNode u v 1 = u := rfl

theorem chartNode_two {D : ℕ} (u v : Fin D → ℝ) : chartNode u v 2 = u + v := rfl

/-- The second difference of a plaquette term over three backgrounds: the term at the
    backgrounds `V 2` and `V 0` less twice the term at `V 1`. -/
def plaqThreeBg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (V 2) x) p) +
    matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (V 0) x) p) -
    2 * matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (V 1) x) p)

/-- The first-order distance of three backgrounds on a link: the larger of the Frobenius
    distances of the two outer backgrounds from the middle one. -/
def bgFirst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (e : Link4D N) : ℝ :=
  max (frobNorm (((V 2 e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V 1 e).1.1))
    (frobNorm (((V 0 e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V 1 e).1.1))

/-- The second-order distance of three backgrounds on a link. -/
def bgSecond
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (e : Link4D N) : ℝ :=
  frobNorm (((V 2 e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + (V 0 e).1.1 -
    ((V 1 e).1.1 + (V 1 e).1.1))

/-- The three backgrounds on a link are a triple of unitary matrices. -/
theorem bg_utriple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (e : Link4D N) :
    UTriple ((V 2 e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V 1 e).1.1 (V 0 e).1.1
      (bgFirst L V e) (bgSecond L V e) :=
  ⟨(V 2 e).1.2, (V 1 e).1.2, (V 0 e).1.2, le_max_left _ _, le_max_right _ _, le_rfl⟩

/-- **The second difference in the chart coordinates of the second difference of a plaquette
    term over three backgrounds.** With `σ` a bound of the sum over the four links of the
    first-order distances of the backgrounds and `σ ^ 2` of the sum of the second-order
    distances. -/
theorem plaquette_chart_threeBg_second_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) {σ : ℝ} (hσ : 0 ≤ σ)
    (h1 : bgFirst L V (p.1, p.2.1.1) + bgFirst L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgFirst L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgFirst L V (p.1, p.2.1.2) ≤ σ)
    (h2 : bgSecond L V (p.1, p.2.1.1) + bgSecond L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgSecond L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgSecond L V (p.1, p.2.1.2) ≤ σ ^ 2)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |plaqThreeBg L Nc Nf V p (u + v) + plaqThreeBg L Nc Nf V p (u - v) -
        2 * plaqThreeBg L Nc Nf V p u| ≤
      16 * Real.exp 5 * Real.sqrt (L.repDim : ℝ) * σ ^ 2 * plaqLinkSq L Nc Nf v p := by
  -- the chart triples of the four links at the three points
  have t := chartLink_utriple L Nc Nf u v hr0 hr hu hv
  have n := fun e : Link4D Nf ↦ norm_nonneg (blockFibreEuclField L Nc Nf v e)
  have key := abs_re_trace_mixed22_plaqWord_le
    (W₁ := fun b ↦ ((V b (p.1, p.2.1.1)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (W₂ := fun b ↦ (V b (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1)
    (W₃ := fun b ↦ (V b (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1)
    (W₄ := fun b ↦ (V b (p.1, p.2.1.2)).1.1)
    (F₁ := fun k ↦ (expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf (chartNode u v k) (p.1, p.2.1.1))).1.1)
    (F₂ := fun k ↦ (expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf (chartNode u v k) (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1.1)
    (F₃ := fun k ↦ (expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf (chartNode u v k) (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1.1)
    (F₄ := fun k ↦ (expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf (chartNode u v k) (p.1, p.2.1.2))).1.1)
    (bg_utriple L V _) (bg_utriple L V _) (bg_utriple L V _) (bg_utriple L V _)
    (t (p.1, p.2.1.1)) (t (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (t (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (t (p.1, p.2.1.2)) hσ
    (a := ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ +
      ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ +
      ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ +
      ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖)
    (add_nonneg (add_nonneg (add_nonneg (n _) (n _)) (n _)) (n _)) h1 h2 (by linarith)
    (by nlinarith [mul_nonneg (n (p.1, p.2.1.1)) (n (shiftSite4D p.1 p.2.1.1, p.2.1.2)),
      mul_nonneg (n (p.1, p.2.1.1)) (n (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
      mul_nonneg (n (p.1, p.2.1.1)) (n (p.1, p.2.1.2)),
      mul_nonneg (n (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (n (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
      mul_nonneg (n (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (n (p.1, p.2.1.2)),
      mul_nonneg (n (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (n (p.1, p.2.1.2))])
  -- the left side is the real trace of the second difference in both variables
  have hval : plaqThreeBg L Nc Nf V p (u + v) + plaqThreeBg L Nc Nf V p (u - v) -
      2 * plaqThreeBg L Nc Nf V p u =
      (Matrix.trace (mixed22 fun (b k : Fin 3) ↦ plaqWord
        (((V b (p.1, p.2.1.1)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf (chartNode u v k) (p.1, p.2.1.1))).1.1)
        ((V b (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1 *
          (expEucl (carrierRange L) (isClosed_carrierRange L) (blockFibreEuclField L Nc Nf
            (chartNode u v k) (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1.1)
        ((V b (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1 *
          (expEucl (carrierRange L) (isClosed_carrierRange L) (blockFibreEuclField L Nc Nf
            (chartNode u v k) (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1.1)
        ((V b (p.1, p.2.1.2)).1.1 *
          (expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf (chartNode u v k) (p.1, p.2.1.2))).1.1))).re := by
    unfold plaqThreeBg mixed22
    simp only [matrixPlaq_plaquetteHolonomy4D_eq, blockFibreGroupField_link_matrix,
      Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, chartNode_zero,
      chartNode_one, chartNode_two]
    ring
  rw [hval]
  refine key.trans ?_
  · have hq : (‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ +
        ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ +
        ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ +
        ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖) ^ 2 ≤
        4 * plaqLinkSq L Nc Nf v p := by
      unfold plaqLinkSq
      nlinarith [sq_nonneg (‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ -
          ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖),
        sq_nonneg (‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ -
          ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖),
        sq_nonneg (‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ -
          ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖),
        sq_nonneg (‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ -
          ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖),
        sq_nonneg (‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ -
          ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖),
        sq_nonneg (‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ -
          ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖)]
    have hc : 0 ≤ Real.sqrt (L.repDim : ℝ) * (4 * Real.exp 5 * σ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hq hc]

/-- **The bound of the second differences on the box of the second difference of a plaquette
    term over three backgrounds.** -/
theorem secondDiffLe_plaquette_chart_threeBg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) {σ : ℝ} (hσ : 0 ≤ σ)
    (h1 : bgFirst L V (p.1, p.2.1.1) + bgFirst L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgFirst L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgFirst L V (p.1, p.2.1.2) ≤ σ)
    (h2 : bgSecond L V (p.1, p.2.1.1) + bgSecond L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgSecond L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgSecond L V (p.1, p.2.1.2) ≤ σ ^ 2) :
    SecondDiffLe (boxSet (blockFibreDim L Nc Nf) (-r) r) (plaqThreeBg L Nc Nf V p)
      (fun v ↦ 16 * Real.exp 5 * Real.sqrt (L.repDim : ℝ) * σ ^ 2 * plaqLinkSq L Nc Nf v p) := by
  intro u v k1 k2
  exact plaquette_chart_threeBg_second_diff_le L Nc Nf V p hr0 hr hσ h1 h2 u v
    (fun j ↦ (abs_le_of_add_sub_mem_boxSet k1 k2 j).1)
    (fun j ↦ (abs_le_of_add_sub_mem_boxSet k1 k2 j).2)

end

end Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D
