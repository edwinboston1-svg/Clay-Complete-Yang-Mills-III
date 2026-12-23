/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D

/-!
# The Jacobian terms of the dilation defect as local terms of the chart of a ring group

Namespace
`Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The Jacobian sum `haarJacobianChartSum` of the chart potentials (the sum over the non-tree
links of the logarithm of the Jacobian of the exponential chart at the slice of the link), its
change along a ray in the centred dilation defect of the regional chart potential
(`famDefect_regPotentialFam_eq_local_terms`, root 2141), `negLogJac`, `jacDefect` and
`abs_jacDefect_sub_le` (root 2105); the regional chart `embedRegChartVec` of a punctured ring
group; `ReadsShells` (root 2160), `LipOnBox`, `ShellTerms` (root 2164).

## What it proves

1. `norm_toLp_slice_le_sqrt_sum`: a slice of a chart vector has a norm of at most the root of
   the sum of the squares of the vector. `abs_jacDefect_zero_sub_le`: for two points `s`, `s'`
   of the ball of the radius `q`, `(μ₀ + 2) q ≤ 1 / 10`, `1 ≤ μ ≤ μ₀`:
   `|jacDefect 0 μ s - jacDefect 0 μ s'| ≤ (μ - 1) (jacFormConst ((μ₀ + 3) q)) d` for
   `‖s - s'‖ ≤ d`.
2. `jacLinkLog` (the term of one link of the Jacobian sum), `haarJacobianChartSum_eq_sum`,
   `jacTerm` (minus the change of that term along the ray), `jacTerm_zero`,
   `neg_haarJacobianChartSum_smul_sub` (THE CHANGE OF THE JACOBIAN SUM ALONG A RAY IS A SUM OF
   TERMS OF ONE LINK EACH, at every chart vector), `continuous_jacLinkLog`,
   `continuous_jacTerm`, `jacLinkLog_congr`, `jacTerm_congr`, `jacTerm_zero_slice`,
   `jacTerm_eq_jacDefect` (on the ball of the radius `1 / 10` the term is `jacDefect` at the
   slice of the link).
3. `lipOnBox_jacTerm`: THE LIPSCHITZ CONSTANT OF THE TERM OF ONE LINK on the box of the radius
   `r`, `(μ₀ + 2) (sqrt m r) ≤ 1 / 10`: `(μ - 1) (jacFormConst ((μ₀ + 3) (sqrt m r)))`;
   `lipOnBox_jacTerm_embed`, `continuous_jacTerm_embed` on a regional chart.
4. ON A PUNCTURED RING GROUP: `ntShell`, `ringNonTree`, `readsShells_jacTerm` (the term of a
   link reads the shell of the block of the link alone), `jacTerm_embed_eq_zero`,
   `sum_jacTerm_embed_eq`, `neg_jacobianSum_smul_sub_embed_eq`, `card_ringNonTree_shell_le`
   (at most `64 (2 r_in + 3) ^ 4 (k + 1) ^ 4` links have the shell `k`), `shellTerms_jacTerm`
   (THE JACOBIAN TERMS ARE A FAMILY OF LOCAL TERMS OF THE CHART OF A RING GROUP, at every
   window).

## The fields it works towards

The local terms `g` of `LocalStepData` (root 2164) for the Jacobian part of the centred
dilation defect of the regional chart potential: the Jacobian sum is the same at every frame,
so it enters the terms `g` alone, with the Lipschitz constant `Lg`. Through root 2164 the
hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every compact connected simple group, every pair of lattices with `Nf = 2 Nc`, every punctured
ring group, every `1 ≤ μ ≤ μ₀`.
-/

set_option autoImplicit false

namespace Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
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
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
open Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D

/-! ## Section 1. A slice of a chart vector, and the dilation defect of the Jacobian at two
points -/

/-- A slice of a chart vector has a norm of at most the root of the sum of the squares of the
    vector. -/
theorem norm_toLp_slice_le_sqrt_sum {K m : ℕ} (z : Fin (K * m) → ℝ) (k : Fin K) :
    ‖(WithLp.toLp 2 (coordBlockSlice z k) : EuclideanSpace ℝ (Fin m))‖ ≤
      Real.sqrt (∑ i, z i ^ 2) := by
  have h1 : ∑ i, z i ^ 2 = ∑ i : Fin (K * m),
      coordBlockSlice z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← apply_eq_coordBlockSlice z i]
  have h2 : ∑ i : Fin (K * m),
      coordBlockSlice z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 ^ 2 =
      ∑ p : Fin K × Fin m, coordBlockSlice z p.1 p.2 ^ 2 :=
    Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin K × Fin m ↦ coordBlockSlice z p.1 p.2 ^ 2)
  have e : ∑ i, z i ^ 2 = ∑ k' : Fin K, ∑ j : Fin m, coordBlockSlice z k' j ^ 2 :=
    h1.trans (h2.trans (Fintype.sum_prod_type'
      (fun (k' : Fin K) (j : Fin m) ↦ coordBlockSlice z k' j ^ 2)))
  have hk : ∑ j : Fin m, coordBlockSlice z k j ^ 2 ≤ ∑ i, z i ^ 2 := by
    rw [e]
    exact Finset.single_le_sum
      (f := fun k' : Fin K ↦ ∑ j : Fin m, coordBlockSlice z k' j ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hsq : ‖(WithLp.toLp 2 (coordBlockSlice z k) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
      ∑ i, z i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hk
  have h3 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

section Jac

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- **The dilation defect of the term of the Jacobian at two points of a ball.** For
    `1 ≤ μ ≤ μ₀`, two points of the ball of the radius `q` with `(μ₀ + 2) q ≤ 1 / 10` and
    `‖s - s'‖ ≤ dd`: the defects at the centre zero differ by at most
    `(μ - 1) (jacFormConst ((μ₀ + 3) q)) dd`. -/
theorem abs_jacDefect_zero_sub_le
    {s s' : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))} {μ μ₀ q dd : ℝ}
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hq0 : 0 ≤ q) (hρ : (μ₀ + 2) * q ≤ 1 / 10)
    (hn : ‖s‖ ≤ q) (hn' : ‖s'‖ ≤ q) (hd : ‖s - s'‖ ≤ dd) :
    |jacDefect H hClosed 0 μ s - jacDefect H hClosed 0 μ s'| ≤
      (μ - 1) * (jacFormConst H hClosed * ((μ₀ + 3) * q)) * dd := by
  have hμ0 : 0 ≤ μ := by linarith only [hμ]
  have hμ₀0 : 0 ≤ μ₀ := by linarith only [hμ, hμ₀]
  have hμ₀q : 0 ≤ μ₀ * q := mul_nonneg hμ₀0 hq0
  have hμn : μ * ‖s‖ ≤ μ₀ * q := mul_le_mul hμ₀ hn (norm_nonneg _) hμ₀0
  have hμn' : μ * ‖s'‖ ≤ μ₀ * q := mul_le_mul hμ₀ hn' (norm_nonneg _) hμ₀0
  have h1 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) + s'‖ ≤ (μ₀ + 2) * q := by
    rw [zero_add]
    linarith only [hn', hμ₀q, hq0]
  have h2 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) + μ • s'‖ ≤
      (μ₀ + 2) * q := by
    rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    linarith only [hμn', hq0]
  have h3 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) + s' + (s - s')‖ ≤
      (μ₀ + 2) * q := by
    rw [zero_add, add_sub_cancel]
    linarith only [hn, hμ₀q, hq0]
  have h4 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) + μ • s' + (s - s')‖ ≤
      (μ₀ + 2) * q := by
    rw [zero_add]
    have a1 := norm_add_le (μ • s') (s - s')
    have a2 := norm_sub_le s s'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0] at a1
    linarith only [a1, a2, hμn', hn, hn']
  have h5 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) + μ • (s' + (s - s'))‖ ≤
      (μ₀ + 2) * q := by
    rw [zero_add, add_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    linarith only [hμn, hq0]
  have key := abs_jacDefect_sub_le H hClosed (c := 0) (x := s') (v := s - s') hμ hρ h1 h2 h3
    h4 h5
  rw [add_sub_cancel] at key
  have hC := jacFormConst_nonneg H hClosed
  have hb : (‖s'‖ + (μ₀ + 2) * q) * ‖s - s'‖ ≤ ((μ₀ + 3) * q) * dd :=
    mul_le_mul (by linarith only [hn']) hd (norm_nonneg _) (by linarith only [hμ₀q, hq0])
  calc |jacDefect H hClosed 0 μ s - jacDefect H hClosed 0 μ s'|
      ≤ (μ - 1) * (jacFormConst H hClosed * (‖s'‖ + (μ₀ + 2) * q) * ‖s - s'‖) := key
    _ = (μ - 1) * (jacFormConst H hClosed * ((‖s'‖ + (μ₀ + 2) * q) * ‖s - s'‖)) := by ring
    _ ≤ (μ - 1) * (jacFormConst H hClosed * (((μ₀ + 3) * q) * dd)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC) (by linarith only [hμ])
    _ = (μ - 1) * (jacFormConst H hClosed * ((μ₀ + 3) * q)) * dd := by ring

end Jac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The term of one link of the Jacobian sum and its dilation defect -/

/-- The term of one non-tree link of the Jacobian sum of the chart. -/
def jacLinkLog (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Fin (Fintype.card (NonTreeLink4D Nc Nf)))
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  Real.log (max ((1 / 2 : ℝ) ^ blockFibreLieDim L)
    (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
      (WithLp.toLp 2 (coordBlockSlice y k)))))

/-- The Jacobian sum is the sum of the terms of the links. -/
theorem haarJacobianChartSum_eq_sum (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    haarJacobianChartSum L Nc Nf y = ∑ k, jacLinkLog L Nc Nf k y := rfl

/-- The term of one link of the dilation defect of the Jacobian sum: minus the change of the
    term of the link along the ray. -/
def jacTerm (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) (y : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  -(jacLinkLog L Nc Nf k (μ • y) - jacLinkLog L Nc Nf k y)

theorem jacTerm_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) : jacTerm L Nc Nf μ k 0 = 0 := by
  unfold jacTerm
  rw [smul_zero, sub_self, neg_zero]

/-- **THE CHANGE OF THE JACOBIAN SUM ALONG A RAY IS A SUM OF TERMS OF ONE LINK EACH**, at every
    chart vector. -/
theorem neg_haarJacobianChartSum_smul_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    -(haarJacobianChartSum L Nc Nf (μ • y) - haarJacobianChartSum L Nc Nf y) =
      ∑ k, jacTerm L Nc Nf μ k y := by
  rw [haarJacobianChartSum_eq_sum, haarJacobianChartSum_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  rfl

/-- The term of one link of the Jacobian sum is continuous. -/
theorem continuous_jacLinkLog (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) :
    Continuous (jacLinkLog L Nc Nf k) := by
  have hs : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      (WithLp.toLp 2 (coordBlockSlice y k) : EuclideanSpace ℝ (Fin (blockFibreLieDim L))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    unfold coordBlockSlice
    exact continuous_apply _
  have hj : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      jacEucl (carrierRange L) (isClosed_carrierRange L)
        (WithLp.toLp 2 (coordBlockSlice y k)) :=
    (continuous_jacEucl (carrierRange L) (isClosed_carrierRange L)).comp hs
  have hm : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      max ((1 / 2 : ℝ) ^ blockFibreLieDim L)
        (jacEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice y k))) := continuous_const.max hj
  have hpos : ∀ y : Fin (blockFibreDim L Nc Nf) → ℝ,
      max ((1 / 2 : ℝ) ^ blockFibreLieDim L)
        (jacEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice y k))) ≠ 0 := fun y ↦
    (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'
  exact hm.log hpos

theorem continuous_jacTerm (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) : Continuous (jacTerm L Nc Nf μ k) := by
  have h1 := continuous_jacLinkLog L Nc Nf k
  have hsm : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦ μ • y :=
    continuous_const_smul μ
  have h : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      -(jacLinkLog L Nc Nf k (μ • y) - jacLinkLog L Nc Nf k y) := ((h1.comp hsm).sub h1).neg
  exact h

/-- The term of one link of the Jacobian sum reads the slice of the link. -/
theorem jacLinkLog_congr (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Fin (Fintype.card (NonTreeLink4D Nc Nf)))
    {y y' : Fin (blockFibreDim L Nc Nf) → ℝ}
    (h : coordBlockSlice y k = coordBlockSlice y' k) :
    jacLinkLog L Nc Nf k y = jacLinkLog L Nc Nf k y' := by
  unfold jacLinkLog
  rw [h]

theorem jacTerm_congr (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) {y y' : Fin (blockFibreDim L Nc Nf) → ℝ}
    (h : coordBlockSlice y k = coordBlockSlice y' k) :
    jacTerm L Nc Nf μ k y = jacTerm L Nc Nf μ k y' := by
  have h2 : coordBlockSlice (μ • y) k = coordBlockSlice (μ • y') k := by
    rw [coordBlockSlice_smul, coordBlockSlice_smul, h]
  unfold jacTerm
  rw [jacLinkLog_congr L Nc Nf k h, jacLinkLog_congr L Nc Nf k h2]

/-- The term of a link at a chart vector whose slice at the link is zero is zero. -/
theorem jacTerm_zero_slice (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) {y : Fin (blockFibreDim L Nc Nf) → ℝ}
    (h : coordBlockSlice y k = 0) : jacTerm L Nc Nf μ k y = 0 := by
  have h2 : coordBlockSlice (μ • y) k = coordBlockSlice y k := by
    rw [coordBlockSlice_smul, h, smul_zero]
  unfold jacTerm
  rw [jacLinkLog_congr L Nc Nf k h2, sub_self, neg_zero]

/-- **On the ball of the radius `1 / 10` the term of a link is the dilation defect of the
    negative logarithm of the Jacobian at the slice of the link.** -/
theorem jacTerm_eq_jacDefect (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {μ : ℝ}
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) (y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h1 : ‖(WithLp.toLp 2 (coordBlockSlice y k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10)
    (h2 : ‖μ • (WithLp.toLp 2 (coordBlockSlice y k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10) :
    jacTerm L Nc Nf μ k y =
      jacDefect (carrierRange L) (isClosed_carrierRange L) 0 μ
        (WithLp.toLp 2 (coordBlockSlice y k)) := by
  have e : (WithLp.toLp 2 (coordBlockSlice (μ • y) k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L))) =
      μ • (WithLp.toLp 2 (coordBlockSlice y k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L))) := rfl
  have a1 := negLogJac_eq_chartTerm (carrierRange L) (isClosed_carrierRange L) h2
  have a2 := negLogJac_eq_chartTerm (carrierRange L) (isClosed_carrierRange L) h1
  unfold jacTerm jacLinkLog jacDefect
  rw [zero_add, zero_add, ← a1, ← a2, e]
  ring

/-! ## Section 3. The Lipschitz constant of the term of one link on a box -/

/-- **THE LIPSCHITZ CONSTANT OF THE TERM OF ONE LINK OF THE JACOBIAN ON THE BOX.** For
    `1 ≤ μ ≤ μ₀` and `(μ₀ + 2) (sqrt m r) ≤ 1 / 10`: on the box of the radius `r` of the chart
    of the whole lattice the term is Lipschitz with the constant
    `(μ - 1) (jacFormConst ((μ₀ + 3) (sqrt m r)))`. -/
theorem lipOnBox_jacTerm (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Fin (Fintype.card (NonTreeLink4D Nc Nf)))
    {μ μ₀ r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hr : 0 ≤ r)
    (hρ : (μ₀ + 2) * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10) :
    LipOnBox (blockFibreDim L Nc Nf) r (jacTerm L Nc Nf μ k)
      ((μ - 1) * (jacFormConst (carrierRange L) (isClosed_carrierRange L) *
        ((μ₀ + 3) * (Real.sqrt (blockFibreLieDim L : ℝ) * r)))) := by
  intro x x' hx hx'
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := mul_nonneg (Real.sqrt_nonneg _) hr
  have hμ0 : 0 ≤ μ := by linarith only [hμ]
  have hμ₀0 : 0 ≤ μ₀ := by linarith only [hμ, hμ₀]
  have hμ₀q : 0 ≤ μ₀ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := mul_nonneg hμ₀0 hq0
  have hax : ∀ i, |x i| ≤ r := fun i ↦ abs_le.mpr (hx i)
  have hax' : ∀ i, |x' i| ≤ r := fun i ↦ abs_le.mpr (hx' i)
  have hn : ‖(WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r := norm_toLp_slice_le x hr hax k
  have hn' : ‖(WithLp.toLp 2 (coordBlockSlice x' k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r := norm_toLp_slice_le x' hr hax' k
  have hsx : ‖(WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10 := by
    linarith only [hn, hρ, hμ₀q, hq0]
  have hsx' : ‖(WithLp.toLp 2 (coordBlockSlice x' k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10 := by
    linarith only [hn', hρ, hμ₀q, hq0]
  have hμsx : ‖μ • (WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h := mul_le_mul hμ₀ hn (norm_nonneg _) hμ₀0
    linarith only [h, hρ, hq0]
  have hμsx' : ‖μ • (WithLp.toLp 2 (coordBlockSlice x' k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h := mul_le_mul hμ₀ hn' (norm_nonneg _) hμ₀0
    linarith only [h, hρ, hq0]
  have e0 : coordBlockSlice (x - x') k = coordBlockSlice x k - coordBlockSlice x' k := by
    funext j
    rfl
  have hd : ‖(WithLp.toLp 2 (coordBlockSlice x k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L))) -
      WithLp.toLp 2 (coordBlockSlice x' k)‖ ≤ Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    have h := norm_toLp_slice_le_sqrt_sum (x - x') k
    rw [e0, WithLp.toLp_sub] at h
    exact h
  rw [jacTerm_eq_jacDefect L Nc Nf k x hsx hμsx, jacTerm_eq_jacDefect L Nc Nf k x' hsx' hμsx']
  exact abs_jacDefect_zero_sub_le (carrierRange L) (isClosed_carrierRange L) hμ hμ₀ hq0 hρ hn
    hn' hd

/-- The same on the box of a regional chart. -/
theorem lipOnBox_jacTerm_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) {μ μ₀ r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hr : 0 ≤ r) (hρ : (μ₀ + 2) * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ jacTerm L Nc Nf μ k (embedRegChartVec L hNf Λ x))
      ((μ - 1) * (jacFormConst (carrierRange L) (isClosed_carrierRange L) *
        ((μ₀ + 3) * (Real.sqrt (blockFibreLieDim L : ℝ) * r)))) :=
  LipOnBox.comp_embed L hNf Λ hr (lipOnBox_jacTerm L Nc Nf k hμ hμ₀ hr hρ)

theorem continuous_jacTerm_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (μ : ℝ)
    (k : Fin (Fintype.card (NonTreeLink4D Nc Nf))) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      jacTerm L Nc Nf μ k (embedRegChartVec L hNf Λ x) :=
  (continuous_jacTerm L Nc Nf μ k).comp (embedRegChartVec_laws L hNf Λ).1

/-! ## Section 4. The Jacobian terms as a family of local terms of a ring group -/

/-- The shell of a non-tree link in a ring group, counted from the inside: the distance of the
    block of its base site from the centre, less the inner radius. -/
def ntShell {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ)
    (w : NonTreeLink4D Nc Nf) : ℕ :=
  siteInfDist z₀ (fineBlock4D hNf w.1.1) - r_in

/-- The non-tree links whose block lies in the ring of the shells `0, …, M`. -/
def ringNonTree {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ) :
    Finset (NonTreeLink4D Nc Nf) :=
  Finset.univ.filter fun w ↦ r_in ≤ siteInfDist z₀ (fineBlock4D hNf w.1.1) ∧
    siteInfDist z₀ (fineBlock4D hNf w.1.1) ≤ r_in + M

/-- **THE TERM OF A LINK READS THE SHELL OF THE BLOCK OF THE LINK ALONE.** -/
theorem readsShells_jacTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (μ : ℝ) (w : NonTreeLink4D Nc Nf) :
    ReadsShells L hNf z₀ r_in M H (ntShell hNf z₀ r_in w) (ntShell hNf z₀ r_in w)
      (fun x ↦ jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  intro x x' h
  refine regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H)
    (jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)) (fun w' ↦ w' = w)
    (fun y y' hy ↦ jacTerm_congr L Nc Nf μ _ (hy w rfl)) x x' fun u hu r ↦ ?_
  obtain ⟨hr1, -, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
  have hu' : u.1 = w := hu
  refine h u ?_ ?_ r
  · unfold ntShell
    rw [← hu']
    omega
  · unfold ntShell
    rw [← hu']
    omega

/-- **The term of a link whose block is not in the ring is zero on the regional chart.** -/
theorem jacTerm_embed_eq_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (μ : ℝ) (w : NonTreeLink4D Nc Nf)
    (hw : w ∉ ringNonTree hNf z₀ r_in M)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
      (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) = 0 := by
  have hout : fineBlock4D hNf w.1.1 ∉ puncturedAnnulus4D z₀ r_in M H := fun hm ↦ by
    obtain ⟨h1, h2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H hm
    apply hw
    unfold ringNonTree
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, h1, h2⟩
  exact jacTerm_zero_slice L Nc Nf μ _
    (coordBlockSlice_embedRegChartVec_out L hNf (puncturedAnnulus4D z₀ r_in M H) x w hout)

/-- **The sum over all the links of the lattice is the sum over the links of the ring.** -/
theorem sum_jacTerm_embed_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (μ : ℝ)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)), jacTerm L Nc Nf μ k
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
      ∑ w ∈ ringNonTree hNf z₀ r_in M, jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := by
  have h1 : ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)), jacTerm L Nc Nf μ k
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
      ∑ w : NonTreeLink4D Nc Nf, jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) :=
    (Equiv.sum_comp (nonTreeIndexEquiv Nc Nf) (fun k ↦ jacTerm L Nc Nf μ k
      (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))).symm
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  exact jacTerm_embed_eq_zero L hNf z₀ r_in M H μ w hw x

/-- **THE CHANGE OF THE JACOBIAN SUM ALONG A RAY ON THE REGIONAL CHART OF A RING GROUP** is the
    sum of the terms of the links of the ring. -/
theorem neg_jacobianSum_smul_sub_embed_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (μ : ℝ)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    -(haarJacobianChartSum L Nc Nf
          (μ • embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
        haarJacobianChartSum L Nc Nf
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) =
      ∑ w ∈ ringNonTree hNf z₀ r_in M, jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := by
  rw [neg_haarJacobianChartSum_smul_sub, sum_jacTerm_embed_eq]

/-- At most `64 (2 r_in + 3) ^ 4 (k + 1) ^ 4` non-tree links of the ring have the shell
    `k`. -/
theorem card_ringNonTree_shell_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    (r_in M k : ℕ) :
    (((ringNonTree hNf z₀ r_in M).filter fun w ↦ ntShell hNf z₀ r_in w = k).card : ℝ) ≤
      64 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
  have hmap : ((ringNonTree hNf z₀ r_in M).filter fun w ↦ ntShell hNf z₀ r_in w = k).card ≤
      ((Finset.univ.filter fun y : Site4D Nf ↦
        siteInfDist z₀ (fineBlock4D hNf y) ≤ r_in + k) ×ˢ
          (Finset.univ : Finset (Fin 4))).card := by
    refine Finset.card_le_card_of_injOn (fun w : NonTreeLink4D Nc Nf ↦ w.1) (fun w hw ↦ ?_)
      (fun a _ b _ hab ↦ Subtype.ext hab)
    have hw' : w ∈ (ringNonTree hNf z₀ r_in M).filter fun w ↦ ntShell hNf z₀ r_in w = k := hw
    obtain ⟨-, hk⟩ := Finset.mem_filter.mp hw'
    unfold ntShell at hk
    have hgoal : w.1 ∈ (Finset.univ.filter fun y : Site4D Nf ↦
        siteInfDist z₀ (fineBlock4D hNf y) ≤ r_in + k) ×ˢ (Finset.univ : Finset (Fin 4)) := by
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
    exact hgoal
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hmap
  have h1 := card_fineSites_blockDist_le hNf z₀ (r_in + k)
  have h0 : 2 * (r_in + k) + 1 ≤ (2 * r_in + 3) * (k + 1) := by
    nlinarith [Nat.zero_le (r_in * k)]
  have h2 : (2 * (r_in + k) + 1) ^ 4 ≤ ((2 * r_in + 3) * (k + 1)) ^ 4 :=
    Nat.pow_le_pow_left h0 4
  have h3 : ((ringNonTree hNf z₀ r_in M).filter fun w ↦ ntShell hNf z₀ r_in w = k).card ≤
      64 * ((2 * r_in + 3) * (k + 1)) ^ 4 :=
    calc ((ringNonTree hNf z₀ r_in M).filter fun w ↦ ntShell hNf z₀ r_in w = k).card
        ≤ (Finset.univ.filter fun y : Site4D Nf ↦
            siteInfDist z₀ (fineBlock4D hNf y) ≤ r_in + k).card * 4 := hmap
      _ ≤ (16 * (2 * (r_in + k) + 1) ^ 4) * 4 := Nat.mul_le_mul_right 4 h1
      _ ≤ (16 * ((2 * r_in + 3) * (k + 1)) ^ 4) * 4 :=
          Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 h2)
      _ = 64 * ((2 * r_in + 3) * (k + 1)) ^ 4 := by ring
  have h5 : ((64 * ((2 * r_in + 3) * (k + 1)) ^ 4 : ℕ) : ℝ) =
      64 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
    push_cast
    ring
  rw [← h5]
  exact_mod_cast h3

/-- **THE JACOBIAN TERMS OF THE DILATION DEFECT ARE A FAMILY OF LOCAL TERMS OF THE CHART OF A
    RING GROUP.** For every coefficient `c` and every window `wn`: the functions
    `x ↦ c jacTerm μ w (embed x)` over the non-tree links of the ring are continuous, read the
    shell of the link, and at most `64 (2 r_in + 3) ^ 4 (k + 1) ^ 4` of them have the shell
    `k`. -/
theorem shellTerms_jacTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (wn : ℕ) (c μ : ℝ) :
    ShellTerms L hNf z₀ r_in M H wn (ringNonTree hNf z₀ r_in M) (ntShell hNf z₀ r_in)
      (fun p x ↦ c * jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf p)
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
      (64 * (2 * (r_in : ℝ) + 3) ^ 4) 4 := by
  refine ⟨fun p hp ↦ ⟨?_, ?_, ?_⟩, fun k ↦ card_ringNonTree_shell_le hNf z₀ r_in M k⟩
  · unfold ringNonTree at hp
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.mp hp
    unfold ntShell
    omega
  · exact continuous_const.mul
      (continuous_jacTerm_embed L hNf (puncturedAnnulus4D z₀ r_in M H) μ _)
  · intro x x' h
    have h' : jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf p)
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
        jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf p)
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x') :=
      readsShells_mono L hNf z₀ r_in M H (le_refl _) (Nat.le_add_right _ wn)
        (readsShells_jacTerm L hNf z₀ r_in M H μ p) x x' h
    change c * _ = c * _
    rw [h']

end

end Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
