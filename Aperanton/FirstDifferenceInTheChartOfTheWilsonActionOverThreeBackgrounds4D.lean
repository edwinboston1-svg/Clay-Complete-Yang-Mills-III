/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D
import Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D

/-!
# The first difference in the chart of the second difference of the Wilson action over three
backgrounds

Namespace
`Aperanton.FirstDifferenceInTheChartOfTheWilsonActionOverThreeBackgrounds4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's action `wilsonAction4D (matrixPlaq L) β` of the chart field of the block step
(`blockFibreGroupField`), the plaquette words and the triples of unitary matrices of root
2025, the second difference `plaqThreeBg` of a plaquette term over three backgrounds with the
distances `bgFirst`, `bgSecond` of three backgrounds on a link (root 2042), and `plaqLinkAbs`
of the set 1223xm.

## What it proves

1. `re_trace_plaqWord_conjTranspose`: the real trace of the plaquette word of four matrices
   is the real trace of the plaquette word of their conjugate transposes in the order
   `2, 1, 4, 3`.
2. `abs_re_trace_plaqWord_right_sub_second_le`: THE SECOND DIFFERENCE ALONG FOUR TRIPLES OF
   LEFT FACTORS OF THE CHANGE OF A PLAQUETTE WORD UNDER A CHANGE OF ITS CONSTANT RIGHT
   FACTORS: at most the sum of the Frobenius norms of the changes of the four right factors
   times the second bound of the word of the four triples.
3. `bgWordSecond`, `bgWordSecond_nonneg`, `bgWordSecond_le`: the second bound of the word of
   three backgrounds on a plaquette (the sum of the four second-order distances and twice the
   products of the pairs of the first-order distances); it is at most `2 σ²` when the sum of
   the first-order distances is at most `σ` and that of the second-order distances at most
   `σ²`.
4. `plaquette_chart_threeBg_first_diff_le`: THE FIRST DIFFERENCE IN THE CHART COORDINATES OF
   THE SECOND DIFFERENCE OF A PLAQUETTE TERM OVER THREE BACKGROUNDS: for `u`, `v` of the box,
   `|plaqThreeBg V p (u + v) - plaqThreeBg V p u| ≤ 2 plaqLinkAbs v p * bgWordSecond V p`.
5. `wilsonThreeBg`, `wilsonThreeBg_eq_sum`, `abs_wilsonThreeBg_first_diff_le`,
   `sq_wilsonThreeBg_first_diff_le`: THE WILSON ACTION. The second difference of the Wilson
   action over three backgrounds is `β` times the sum of `plaqThreeBg`; its first difference
   in the chart coordinates is at most `|β| ∑_p 2 plaqLinkAbs v p * bgWordSecond V p`, and the
   square of that first difference at most `96 β² (∑_p bgWordSecond V p ²) (∑_j v_j²)`.

## The row

For a two-level density whose fine chart moves with the coarse variable, the even part of the
Wilson term in the coarse variable is, at three coarse points, half the second difference of
the Wilson action over the three backgrounds, a function of the fine chart coordinates. Root
2042 holds the second differences of that function in the chart coordinates (per plaquette).
The marginal steps of root 864, of root 872 and of the sets 1223xk, 1223xl take the envelope
of the even part through the square of its FIRST differences in the fine coordinates (the
constant `V_lam`). Statement (5) is that square for the Wilson term: of the first order in
the displacement of the chart coordinates and of the second order in the move of the
backgrounds.

## The constant at the values its hypotheses force

With the sums of the first-order distances at most `σ` and of the second-order distances at
most `σ²` on every plaquette where the backgrounds differ, `n` such plaquettes, and the fibre
form `q_fib dx = c β ∑_j dx_j²`: the envelope `lam = (wilsonThreeBg x - wilsonThreeBg 0) / 2`
has `(lam x - lam x')² ≤ V_lam q_fib (x - x')` with `V_lam = (24 β / c) * 4 n σ⁴`: of the
fourth order in the move of the backgrounds, where the even part itself is of the second
order (`β σ²` per plaquette).

## The controls

With the three backgrounds equal `bgWordSecond` is zero and both sides of (4), (5) are zero.
With `v = 0` both sides are zero.

## The field it works towards

The constant `C_lam` of the stage step of root 872 (and of the sets 1223xk, 1223xl) for the
Wilson part of a two-level density whose fine chart moves with the coarse variable, on the
way to the stiffness of the integrated slices at the rungs below the top (part (d) of the
rung theorem; the fields `hrung`, `hpos`, `hneg` of root 2215; the moment clause of root 626).

## Domain of the theorems

Every compact connected simple Lie group, all four-dimensional periodic lattices, every
triple of background fields with values in the matrix range, chart vectors of the whole
lattice with coordinates of size at most `r`, `sqrt m r ≤ 1/16`.
-/

set_option autoImplicit false

namespace Aperanton.FirstDifferenceInTheChartOfTheWilsonActionOverThreeBackgrounds4D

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
open Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D
open Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D
open Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D

/-! ## Section 1. Plaquette words with triples as left factors -/

/-- **(1) `re_trace_plaqWord_conjTranspose`.** The real trace of the plaquette word of the
    conjugate transposes in the order `2, 1, 4, 3` is the real trace of the plaquette word. -/
theorem re_trace_plaqWord_conjTranspose {d : ℕ} (b₁ b₂ b₃ b₄ : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (plaqWord b₂ᴴ b₁ᴴ b₄ᴴ b₃ᴴ)).re = (Matrix.trace (plaqWord b₁ b₂ b₃ b₄)).re := by
  have h1 : plaqWord b₂ᴴ b₁ᴴ b₄ᴴ b₃ᴴ = b₂ᴴ * b₁ᴴ * (b₄ * b₃) := by
    unfold plaqWord
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 : (plaqWord b₁ b₂ b₃ b₄)ᴴ = b₄ * b₃ * (b₂ᴴ * b₁ᴴ) := by
    unfold plaqWord
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : Matrix.trace (plaqWord b₂ᴴ b₁ᴴ b₄ᴴ b₃ᴴ) =
      Matrix.trace ((plaqWord b₁ b₂ b₃ b₄)ᴴ) := by
    rw [h1, h2, Matrix.trace_mul_comm]
  rw [h3, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- **(2) `abs_re_trace_plaqWord_right_sub_second_le`.** THE SECOND DIFFERENCE ALONG FOUR
    TRIPLES OF LEFT FACTORS OF THE CHANGE OF A PLAQUETTE WORD UNDER A CHANGE OF ITS CONSTANT
    RIGHT FACTORS. Of the first order in the change of the constants and of the second order
    along the triples. -/
theorem abs_re_trace_plaqWord_right_sub_second_le {d : ℕ}
    {P₁ Z₁ M₁ P₂ Z₂ M₂ P₃ Z₃ M₃ P₄ Z₄ M₄ X₁ X₂ X₃ X₄ X₁' X₂' X₃' X₄' :
      Matrix (Fin d) (Fin d) ℂ}
    {e₁ f₁ e₂ f₂ e₃ f₃ e₄ f₄ : ℝ}
    (h₁ : UTriple P₁ Z₁ M₁ e₁ f₁) (h₂ : UTriple P₂ Z₂ M₂ e₂ f₂)
    (h₃ : UTriple P₃ Z₃ M₃ e₃ f₃) (h₄ : UTriple P₄ Z₄ M₄ e₄ f₄)
    (hX₁ : X₁ ∈ Matrix.unitaryGroup (Fin d) ℂ) (hX₂ : X₂ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hX₄ : X₄ ∈ Matrix.unitaryGroup (Fin d) ℂ) (hX₁' : X₁' ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hX₃' : X₃' ∈ Matrix.unitaryGroup (Fin d) ℂ) (hX₄' : X₄' ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    |((Matrix.trace (plaqWord (P₁ * X₁') (P₂ * X₂') (P₃ * X₃') (P₄ * X₄'))).re -
          (Matrix.trace (plaqWord (P₁ * X₁) (P₂ * X₂) (P₃ * X₃) (P₄ * X₄))).re) +
        ((Matrix.trace (plaqWord (M₁ * X₁') (M₂ * X₂') (M₃ * X₃') (M₄ * X₄'))).re -
          (Matrix.trace (plaqWord (M₁ * X₁) (M₂ * X₂) (M₃ * X₃) (M₄ * X₄))).re) -
        2 * ((Matrix.trace (plaqWord (Z₁ * X₁') (Z₂ * X₂') (Z₃ * X₃') (Z₄ * X₄'))).re -
          (Matrix.trace (plaqWord (Z₁ * X₁) (Z₂ * X₂) (Z₃ * X₃) (Z₄ * X₄))).re)| ≤
      (frobNorm (X₁' - X₁) + frobNorm (X₂' - X₂) + frobNorm (X₃' - X₃) +
          frobNorm (X₄' - X₄)) *
        (f₁ + f₂ + f₃ + f₄ +
          2 * (e₁ * e₂ + e₁ * e₃ + e₁ * e₄ + e₂ * e₃ + e₂ * e₄ + e₃ * e₄)) := by
  have hd : ∀ Y : Matrix (Fin d) (Fin d) ℂ, Y ∈ Matrix.unitaryGroup (Fin d) ℂ →
      Yᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := fun Y hY ↦
    ((⟨Y, hY⟩ : Matrix.unitaryGroup (Fin d) ℂ)⁻¹).2
  have key := abs_re_trace_plaqWord_sub_second_le
    (hd X₂ hX₂) (hd X₁ hX₁) (hd X₄ hX₄) (hd X₁' hX₁') (hd X₄' hX₄') (hd X₃' hX₃')
    (W₄ := X₃ᴴ) (W₁' := X₂'ᴴ)
    (utriple_conjTranspose h₂) (utriple_conjTranspose h₁)
    (utriple_conjTranspose h₄) (utriple_conjTranspose h₃)
  have w : ∀ (A₁ A₂ A₃ A₄ Y₁ Y₂ Y₃ Y₄ : Matrix (Fin d) (Fin d) ℂ),
      (Matrix.trace (plaqWord (Y₂ᴴ * A₂ᴴ) (Y₁ᴴ * A₁ᴴ) (Y₄ᴴ * A₄ᴴ) (Y₃ᴴ * A₃ᴴ))).re =
        (Matrix.trace (plaqWord (A₁ * Y₁) (A₂ * Y₂) (A₃ * Y₃) (A₄ * Y₄))).re :=
    fun A₁ A₂ A₃ A₄ Y₁ Y₂ Y₃ Y₄ ↦ by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
        ← Matrix.conjTranspose_mul]
      exact re_trace_plaqWord_conjTranspose _ _ _ _
  have nn : ∀ Y Y' : Matrix (Fin d) (Fin d) ℂ, frobNorm (Y'ᴴ - Yᴴ) = frobNorm (Y' - Y) :=
    fun Y Y' ↦ by rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
  rw [w P₁ P₂ P₃ P₄ X₁' X₂' X₃' X₄', w P₁ P₂ P₃ P₄ X₁ X₂ X₃ X₄,
    w M₁ M₂ M₃ M₄ X₁' X₂' X₃' X₄', w M₁ M₂ M₃ M₄ X₁ X₂ X₃ X₄,
    w Z₁ Z₂ Z₃ Z₄ X₁' X₂' X₃' X₄', w Z₁ Z₂ Z₃ Z₄ X₁ X₂ X₃ X₄,
    nn X₂ X₂', nn X₁ X₁', nn X₄ X₄', nn X₃ X₃'] at key
  refine key.trans (le_of_eq ?_)
  ring

/-! ## Section 2. Three backgrounds on a plaquette -/

/-- **(3) `bgWordSecond`.** The second bound of the word of three backgrounds on a plaquette:
    the sum of the second-order distances on its four links and twice the sum of the products
    of the pairs of the first-order distances. -/
def bgWordSecond
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (p : Plaquette4D N) : ℝ :=
  bgSecond L V (p.1, p.2.1.1) + bgSecond L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgSecond L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgSecond L V (p.1, p.2.1.2) +
    2 * (bgFirst L V (p.1, p.2.1.1) * bgFirst L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgFirst L V (p.1, p.2.1.1) * bgFirst L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) +
      bgFirst L V (p.1, p.2.1.1) * bgFirst L V (p.1, p.2.1.2) +
      bgFirst L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        bgFirst L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) +
      bgFirst L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) * bgFirst L V (p.1, p.2.1.2) +
      bgFirst L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) * bgFirst L V (p.1, p.2.1.2))

/-- The first-order distance of three backgrounds on a link is not negative. -/
theorem bgFirst_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (e : Link4D N) : 0 ≤ bgFirst L V e := by
  unfold bgFirst
  exact le_max_of_le_left (frobNorm_nonneg _)

/-- The second-order distance of three backgrounds on a link is not negative. -/
theorem bgSecond_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (e : Link4D N) : 0 ≤ bgSecond L V e := by
  unfold bgSecond
  exact frobNorm_nonneg _

/-- A sum of four numbers and twice the products of their pairs: the bounds used below. -/
theorem word_second_arith {k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hh₃ : 0 ≤ h₃) (hh₄ : 0 ≤ h₄) :
    0 ≤ k₁ + k₂ + k₃ + k₄ +
        2 * (h₁ * h₂ + h₁ * h₃ + h₁ * h₄ + h₂ * h₃ + h₂ * h₄ + h₃ * h₄) ∧
      ∀ σ : ℝ, h₁ + h₂ + h₃ + h₄ ≤ σ → k₁ + k₂ + k₃ + k₄ ≤ σ ^ 2 →
        k₁ + k₂ + k₃ + k₄ +
          2 * (h₁ * h₂ + h₁ * h₃ + h₁ * h₄ + h₂ * h₃ + h₂ * h₄ + h₃ * h₄) ≤ 2 * σ ^ 2 := by
  have p12 := mul_nonneg hh₁ hh₂
  have p13 := mul_nonneg hh₁ hh₃
  have p14 := mul_nonneg hh₁ hh₄
  have p23 := mul_nonneg hh₂ hh₃
  have p24 := mul_nonneg hh₂ hh₄
  have p34 := mul_nonneg hh₃ hh₄
  refine ⟨by linarith, fun σ hσ hk ↦ ?_⟩
  have hs0 : 0 ≤ h₁ + h₂ + h₃ + h₄ := by linarith
  have hsq : (h₁ + h₂ + h₃ + h₄) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hs0 hσ 2
  have e : (h₁ + h₂ + h₃ + h₄) ^ 2 = h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2 + h₄ ^ 2 +
      2 * (h₁ * h₂ + h₁ * h₃ + h₁ * h₄ + h₂ * h₃ + h₂ * h₄ + h₃ * h₄) := by ring
  rw [e] at hsq
  linarith [sq_nonneg h₁, sq_nonneg h₂, sq_nonneg h₃, sq_nonneg h₄, hsq, hk]

/-- **(3) `bgWordSecond_nonneg`.** -/
theorem bgWordSecond_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (p : Plaquette4D N) : 0 ≤ bgWordSecond L V p := by
  unfold bgWordSecond
  exact (word_second_arith (bgSecond_nonneg L V _) (bgSecond_nonneg L V _)
    (bgSecond_nonneg L V _) (bgSecond_nonneg L V _) (bgFirst_nonneg L V _)
    (bgFirst_nonneg L V _) (bgFirst_nonneg L V _) (bgFirst_nonneg L V _)).1

/-- **(3) `bgWordSecond_le`.** With the sum of the first-order distances on the four links at
    most `σ` and the sum of the second-order distances at most `σ²`: at most `2 σ²`. -/
theorem bgWordSecond_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V : Fin 3 → Link4D N → carrierRange L) (p : Plaquette4D N) {σ : ℝ}
    (h1 : bgFirst L V (p.1, p.2.1.1) + bgFirst L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgFirst L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgFirst L V (p.1, p.2.1.2) ≤ σ)
    (h2 : bgSecond L V (p.1, p.2.1.1) + bgSecond L V (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      bgSecond L V (shiftSite4D p.1 p.2.1.2, p.2.1.1) + bgSecond L V (p.1, p.2.1.2) ≤ σ ^ 2) :
    bgWordSecond L V p ≤ 2 * σ ^ 2 := by
  unfold bgWordSecond
  exact (word_second_arith (bgSecond_nonneg L V _) (bgSecond_nonneg L V _)
    (bgSecond_nonneg L V _) (bgSecond_nonneg L V _) (bgFirst_nonneg L V _)
    (bgFirst_nonneg L V _) (bgFirst_nonneg L V _) (bgFirst_nonneg L V _)).2 σ h1 h2

/-! ## Section 3. One plaquette term over three backgrounds -/

/-- **(4) `plaquette_chart_threeBg_first_diff_le`.** THE FIRST DIFFERENCE IN THE CHART
    COORDINATES OF THE SECOND DIFFERENCE OF A PLAQUETTE TERM OVER THREE BACKGROUNDS. -/
theorem plaquette_chart_threeBg_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |plaqThreeBg L Nc Nf V p (u + v) - plaqThreeBg L Nc Nf V p u| ≤
      2 * plaqLinkAbs L Nc Nf v p * bgWordSecond L V p := by
  have t := chartLink_utriple L Nc Nf u v hr0 hr hu hv
  have key := abs_re_trace_plaqWord_right_sub_second_le
    (bg_utriple L V (p.1, p.2.1.1)) (bg_utriple L V (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (bg_utriple L V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (bg_utriple L V (p.1, p.2.1.2))
    (t (p.1, p.2.1.1)).memZ (t (shiftSite4D p.1 p.2.1.1, p.2.1.2)).memZ
    (t (p.1, p.2.1.2)).memZ (t (p.1, p.2.1.1)).memP
    (t (shiftSite4D p.1 p.2.1.2, p.2.1.1)).memP (t (p.1, p.2.1.2)).memP
    (X₃ := (expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf u (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1.1)
    (X₂' := (expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf (u + v) (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1.1)
  have hG0 := bgWordSecond_nonneg L V p
  have hsum : frobNorm (((expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (u + v) (p.1, p.2.1.1))).1.1 :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf u (p.1, p.2.1.1))).1.1) +
        frobNorm (((expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (u + v) (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1.1 :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf u (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1.1) +
        frobNorm (((expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (u + v) (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1.1 :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf u (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1.1) +
        frobNorm (((expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (u + v) (p.1, p.2.1.2))).1.1 :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf u (p.1, p.2.1.2))).1.1) ≤
      2 * plaqLinkAbs L Nc Nf v p := by
    unfold plaqLinkAbs
    linarith [(t (p.1, p.2.1.1)).firstP, (t (shiftSite4D p.1 p.2.1.1, p.2.1.2)).firstP,
      (t (shiftSite4D p.1 p.2.1.2, p.2.1.1)).firstP, (t (p.1, p.2.1.2)).firstP]
  have key2 := key.trans (mul_le_mul_of_nonneg_right hsum (by
    have h := hG0
    unfold bgWordSecond at h
    exact h))
  unfold plaqThreeBg
  rw [matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq,
    matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq,
    matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq]
  simp only [blockFibreGroupField_link_matrix]
  unfold bgWordSecond
  rw [abs_le] at key2 ⊢
  constructor <;> linarith [key2.1, key2.2]

/-! ## Section 4. The Wilson action over three backgrounds -/

/-- **(5) `wilsonThreeBg`.** The second difference of the Wilson action of the chart field over
    three backgrounds: the action at the backgrounds `V 2` and `V 0` less twice the action at
    `V 1`. -/
def wilsonThreeBg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (β : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf (V 2) x) +
    wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf (V 0) x) -
    2 * wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf (V 1) x)

/-- **(5) `wilsonThreeBg_eq_sum`.** It is `β` times the sum over the plaquettes of the second
    differences of the plaquette terms. -/
theorem wilsonThreeBg_eq_sum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (β : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    wilsonThreeBg L Nc Nf V β x = β * ∑ p : Plaquette4D Nf, plaqThreeBg L Nc Nf V p x := by
  unfold wilsonThreeBg wilsonAction4D plaqThreeBg
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **(5) `abs_wilsonThreeBg_first_diff_le`.** THE FIRST DIFFERENCE IN THE CHART COORDINATES OF
    THE SECOND DIFFERENCE OF THE WILSON ACTION OVER THREE BACKGROUNDS. -/
theorem abs_wilsonThreeBg_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |wilsonThreeBg L Nc Nf V β (u + v) - wilsonThreeBg L Nc Nf V β u| ≤
      |β| * ∑ p : Plaquette4D Nf, 2 * plaqLinkAbs L Nc Nf v p * bgWordSecond L V p := by
  rw [wilsonThreeBg_eq_sum, wilsonThreeBg_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
    plaquette_chart_threeBg_first_diff_le L Nc Nf V p hr0 hr u v hu hv)

/-- **(5) `sq_wilsonThreeBg_first_diff_le`.** The square of that first difference is at most
    `96 β²` times the sum over the plaquettes of the squares of `bgWordSecond` times the sum of
    the squares of the coordinates of the displacement. -/
theorem sq_wilsonThreeBg_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Fin 3 → Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    (wilsonThreeBg L Nc Nf V β (u + v) - wilsonThreeBg L Nc Nf V β u) ^ 2 ≤
      96 * β ^ 2 * (∑ p : Plaquette4D Nf, bgWordSecond L V p ^ 2) * ∑ j, v j ^ 2 := by
  have h1 := abs_wilsonThreeBg_first_diff_le L Nc Nf V β hr0 hr u v hu hv
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = wilsonThreeBg L Nc Nf V β (u + v) - wilsonThreeBg L Nc Nf V β u := ⟨_, rfl⟩
  rw [← hX] at h1
  rw [← hX]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p * bgWordSecond L V p := ⟨_, rfl⟩
  have hsum : ∑ p : Plaquette4D Nf, 2 * plaqLinkAbs L Nc Nf v p * bgWordSecond L V p =
      2 * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum] at h1
  obtain ⟨Gs, hGs⟩ : ∃ Gs : ℝ, Gs = ∑ p : Plaquette4D Nf, bgWordSecond L V p ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ j, v j ^ 2 := ⟨_, rfl⟩
  rw [← hGs, ← hT]
  have hGs0 : 0 ≤ Gs := by
    rw [hGs]
    exact Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hCS : S ^ 2 ≤
      (∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2) * Gs := by
    rw [hS, hGs]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Plaquette4D Nf))
      (fun p ↦ plaqLinkAbs L Nc Nf v p) (fun p ↦ bgWordSecond L V p)
  have hA : ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2 ≤ 24 * T := by
    rw [hT]
    exact sum_plaqLinkAbs_sq_le L Nc Nf v
  have hprod : S ^ 2 ≤ 24 * T * Gs := hCS.trans (mul_le_mul_of_nonneg_right hA hGs0)
  have hXsq : X ^ 2 ≤ (|β| * (2 * S)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg X) h1 2
    rw [sq_abs] at h
    exact h
  have hb2 : (|β| * (2 * S)) ^ 2 = 4 * β ^ 2 * S ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  have hβ0 : 0 ≤ 4 * β ^ 2 := by positivity
  calc X ^ 2 ≤ (|β| * (2 * S)) ^ 2 := hXsq
    _ = 4 * β ^ 2 * S ^ 2 := hb2
    _ ≤ 4 * β ^ 2 * (24 * T * Gs) := mul_le_mul_of_nonneg_left hprod hβ0
    _ = 96 * β ^ 2 * Gs * T := by ring

end

end Aperanton.FirstDifferenceInTheChartOfTheWilsonActionOverThreeBackgrounds4D
