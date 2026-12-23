/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D

/-!
# The link action of a coarse link over one, two and three frames on the regional box

Namespace
`Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`stapledLinkAct` with the plaquette function `matrixPlaq L` of the carrier at the chart field
`blockFibreGroupField`, `linkActLinear` and `linkActDefect` (root 2104), at a background `V`
(the frame) and at the backgrounds `blockFibreGroupField L Nc Nf V dp`,
`blockFibreGroupField L Nc Nf V dm` (the frames moved by the real chart vectors `dp`, `dm`),
with three coarse values `v0`, `vp`, `vm` of the carrier at the three frames; the regional
chart `embedRegChartVec`; `LipOnBox` (root 2164); the term `dblLinkAct` of the doubled chart
(root 2178) and the Lipschitz constants of root 2184.

## What it proves

1. `continuous_ofReal_chart`, `continuous_reVal`, `continuous_reTaylor2`,
   `continuous_reDefect`, `differentiable_frameSlice`, `LipOnBox.comp_embed` (a function that
   is Lipschitz on the box of the chart of the whole lattice is Lipschitz, with the same
   constant, on the box of a regional chart), `maskChart_add`, `maskChart_zero`,
   `linkGauge_kit`, `norm_carrierMatrix` (the matrix of a member of the carrier has the norm
   of the unit matrix).
2. `linkActBound L a = |a| (pathDblBound L ‖1‖)`, `dblLinkAct_kit`,
   `dblLinkAct_slice_zero_kit`, `reTaylor2_slice_dblLinkAct_sub`,
   `reTaylor2_slice_dblLinkAct_add`, `reDefect_slice_dblLinkAct_sub`,
   `reDefect_slice_dblLinkAct_add`.
3. `linkActT2` (the link action less its value and its linear part at the centre),
   `linkActT2_base_eq`, `linkActT2_moved_eq`, `linkActDefect_base_eq`,
   `readsTwoBlocks_linkActT2`, `continuous_linkActT2_embed`,
   `continuous_linkActDefect_embed`, `linkActT2_frame_sub_eq`,
   `linkActT2_frame_add_sub_two_eq`, `linkActDefect_frame_sub_eq`,
   `linkActDefect_frame_add_sub_two_eq`.
4. THE BOUNDS ON THE BOX OF THE RADIUS `r` OF THE REGIONAL CHART, for moves whose masks by the
   two blocks of the link have the gauge of the links at most `am`, the mask of their sum at
   most `a₂`, coarse values with `‖vp - v0‖, ‖vm - v0‖ ≤ e₁` and
   `‖(vp - v0) + (vm - v0)‖ ≤ e₂`, with `M = linkActBound L a`, `K = |a| pathDblBound L`:
   `lipOnBox_linkActT2_frame_sub_embed`
   (`(2 (8 M am) / R ^ 2 + 2 (K e₁) / R ^ 2) / (2 r)`),
   `abs_linkActT2_frame_sub_embed_le` (`2 (8 M am) / ρ ^ 2 + 2 (K e₁) / ρ ^ 2`),
   `lipOnBox_linkActT2_frame_add_sub_two_embed`
   (`(2 (8 M a₂ + 256 M am ^ 2) / R ^ 2 + 2 (2 (8 (K e₁) am) / R ^ 2) + 2 (K e₂) / R ^ 2) /
   (2 r)`), `lipOnBox_linkActDefect_embed` (`(μ - 1) (2 M μ₀ ^ 2 / R ^ 3) / (2 r)`),
   `lipOnBox_linkActDefect_frame_sub_embed`, `abs_linkActDefect_frame_sub_embed_le`,
   `abs_linkActDefect_frame_add_sub_two_embed_le`.

## The fields it works towards

The local terms `g`, `u±`, `u2` and the functions `δ±`, `φ₂` of `LocalStepData` (root 2164)
for the link actions of the active coarse links of the regional chart potential, with the
constants `Lg`, `Lu`, `Lu₂`, `bu`, `Lδ`, `a₁`, `m₂`. Through root 2164 the hypothesis
`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every compact connected simple group `L`, every pair of lattices with `Nf = 2 Nc`, every
background, every region, every coarse link, every sharpness `a`.
-/

set_option autoImplicit false

namespace Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D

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
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D

/-! ## Section 1. Continuity of the real functionals, and the regional chart -/

section Real

variable {D : ℕ}

theorem continuous_ofReal_chart :
    Continuous fun y : Fin D → ℝ ↦ (fun i ↦ (y i : ℂ) : Fin D → ℂ) :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

theorem continuous_reVal {W : (Fin D → ℂ) → ℂ} (hW : Continuous W) : Continuous (reVal W) :=
  Complex.continuous_re.comp (hW.comp continuous_ofReal_chart)

theorem continuous_reTaylor2 {W : (Fin D → ℂ) → ℂ} (hW : Differentiable ℂ W) :
    Continuous (reTaylor2 W) := by
  unfold reTaylor2 taylor2
  exact Complex.continuous_re.comp
    (((hW.continuous.comp continuous_ofReal_chart).sub continuous_const).sub
      ((fderiv ℂ W 0).continuous.comp continuous_ofReal_chart))

theorem continuous_reDefect {W : (Fin D → ℂ) → ℂ} (hW : Differentiable ℂ W) (μ : ℝ) :
    Continuous (reDefect W μ) :=
  continuous_re_chartDefect_ofReal hW μ

/-- The slice at a real move of a term that is differentiable on the doubled chart is
    differentiable. -/
theorem differentiable_frameSlice {W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ}
    (hW : Differentiable ℂ W₂) (d : Fin D → ℝ) : Differentiable ℂ (frameSlice W₂ d) := by
  intro w
  have h1 : DifferentiableAt ℂ
      (fun w : Fin D → ℂ ↦ (((fun i ↦ (d i : ℂ)), w) : (Fin D → ℂ) × (Fin D → ℂ))) w :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact (hW _).comp w h1

end Real

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A function that is Lipschitz on the box of the chart of the whole lattice is Lipschitz,
    with the same constant, on the box of a regional chart.** -/
theorem LipOnBox.comp_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r c : ℝ} (hr0 : 0 ≤ r)
    {τ : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ}
    (h : LipOnBox (blockFibreDim L Nc Nf) r τ c) :
    LipOnBox (regBlockFibreDim L hNf Λ) r (fun x ↦ τ (embedRegChartVec L hNf Λ x)) c := by
  obtain ⟨-, hadd, hsmul, hbox, hsq, -⟩ := embedRegChartVec_laws L hNf Λ
  intro x x' hx hx'
  have key := h _ _ (hbox hr0 x hx) (hbox hr0 x' hx')
  have hsub : embedRegChartVec L hNf Λ (x - x') =
      embedRegChartVec L hNf Λ x - embedRegChartVec L hNf Λ x' := by
    have e : x - x' = x + (-1 : ℝ) • x' := by rw [neg_one_smul, sub_eq_add_neg]
    rw [e, hadd, hsmul, neg_one_smul, sub_eq_add_neg]
  have e : ∑ i, (embedRegChartVec L hNf Λ x i - embedRegChartVec L hNf Λ x' i) ^ 2 =
      ∑ i, (x i - x' i) ^ 2 := by
    have h1 := hsq (x - x')
    rw [hsub] at h1
    exact h1
  rw [e] at key
  exact key

theorem maskChart_add (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ) :
    maskChart L Nc Nf P (y + y') = maskChart L Nc Nf P y + maskChart L Nc Nf P y' := by
  funext idx
  by_cases hP : P (chartIdxLink L Nc Nf idx)
  · rw [Pi.add_apply, maskChart_pos L Nc Nf _ hP, maskChart_pos L Nc Nf y hP,
      maskChart_pos L Nc Nf y' hP, Pi.add_apply]
  · rw [Pi.add_apply, maskChart_neg L Nc Nf _ hP, maskChart_neg L Nc Nf y hP,
      maskChart_neg L Nc Nf y' hP, add_zero]

theorem maskChart_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop) :
    maskChart L Nc Nf P (0 : Fin (blockFibreDim L Nc Nf) → ℝ) = 0 := by
  funext idx
  by_cases hP : P (chartIdxLink L Nc Nf idx)
  · exact maskChart_pos L Nc Nf _ hP
  · exact maskChart_neg L Nc Nf _ hP

/-- The gauge of the links is homogeneous, nonnegative and subadditive, and at most `sqrt m r`
    at the real vectors of the box of the radius `r`. -/
theorem linkGauge_kit (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    (∀ (z : ℂ) (y : Fin (blockFibreDim L Nc Nf) → ℂ),
        linkGauge L Nc Nf (z • y) = ‖z‖ * linkGauge L Nc Nf y) ∧
      (∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, 0 ≤ linkGauge L Nc Nf y) ∧
      (∀ y y' : Fin (blockFibreDim L Nc Nf) → ℂ,
        linkGauge L Nc Nf (y + y') ≤ linkGauge L Nc Nf y + linkGauge L Nc Nf y') ∧
      (0 : ℝ) ≤ Real.sqrt (blockFibreLieDim L : ℝ) ∧
      ∀ (r' : ℝ) (x : Fin (blockFibreDim L Nc Nf) → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
        linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' :=
  ⟨linkGauge_smul L Nc Nf, linkGauge_nonneg L Nc Nf, linkGauge_add_le L Nc Nf,
    Real.sqrt_nonneg _, fun _ x hr' hx ↦ linkGauge_ofReal_le L Nc Nf hr' x hx⟩

/-- The matrix of a member of the carrier has the norm of the unit matrix. -/
theorem norm_carrierMatrix (L : IsCompactConnectedSimpleLieGroup G) (v : carrierRange L) :
    ‖(v.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ =
      ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ := by
  have h := frobNorm_unitary_mul_left v.1 (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
  rw [Matrix.mul_one, frobNorm_eq_frob, frobNorm_eq_frob] at h
  exact h

/-! ## Section 2. The term of the link action on the doubled chart and its linearity -/

/-- The bound of the link action at a moved frame for a coarse value of the carrier. -/
def linkActBound (L : IsCompactConnectedSimpleLieGroup G) (a : ℝ) : ℝ :=
  |a| * (pathDblBound L * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)

theorem linkActBound_nonneg (L : IsCompactConnectedSimpleLieGroup G) (a : ℝ) :
    0 ≤ linkActBound L a :=
  mul_nonneg (abs_nonneg a) (mul_nonneg (pathDblBound_nonneg L) (norm_nonneg _))

/-- `dblLinkAct` with a matrix of the norm at most `e` is differentiable and at most
    `|a| (pathDblBound L e)` where the gauges of the links sum to at most `1 / 2`. -/
theorem dblLinkAct_kit (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) {e : ℝ} (he : ‖A‖ ≤ e) :
    (∀ D' w : Fin (blockFibreDim L Nc Nf) → ℂ,
        linkGauge L Nc Nf D' + linkGauge L Nc Nf w ≤ 1 / 2 →
        DifferentiableAt ℂ (dblLinkAct L Nc Nf V a ℓ A) (D', w)) ∧
      ∀ D' w : Fin (blockFibreDim L Nc Nf) → ℂ,
        linkGauge L Nc Nf D' + linkGauge L Nc Nf w ≤ 1 / 2 →
        ‖dblLinkAct L Nc Nf V a ℓ A (D', w)‖ ≤ |a| * (pathDblBound L * e) :=
  ⟨fun D' w _ ↦ differentiable_dblLinkAct L Nc Nf V a ℓ A (D', w),
    fun D' w h ↦ (norm_dblLinkAct_le L Nc Nf V a ℓ A D' w h).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (pathDblBound_nonneg L))
        (abs_nonneg a))⟩

/-- The slice of `dblLinkAct` at the move zero is a term on the ball of the gauge of the links
    of the radius `1 / 2`. -/
theorem dblLinkAct_slice_zero_kit (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) {e : ℝ} (he : ‖A‖ ≤ e) :
    (∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, linkGauge L Nc Nf y ≤ 1 / 2 →
        DifferentiableAt ℂ (frameSlice (dblLinkAct L Nc Nf V a ℓ A) 0) y) ∧
      ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ, linkGauge L Nc Nf y ≤ 1 / 2 →
        ‖frameSlice (dblLinkAct L Nc Nf V a ℓ A) 0 y‖ ≤ |a| * (pathDblBound L * e) := by
  refine ⟨fun y _ ↦ differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ A) 0 y,
    fun y hy ↦ ?_⟩
  rw [frameSlice_zero]
  exact (dblLinkAct_kit L Nc Nf V a ℓ A he).2 0 y (by
    rw [gauge_zero (linkGauge_smul L Nc Nf), zero_add]
    exact hy)

theorem reTaylor2_slice_dblLinkAct_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (d y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (A - A')) d) y =
      reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ A) d) y -
        reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ A') d) y := by
  have e : frameSlice (dblLinkAct L Nc Nf V a ℓ (A - A')) d =
      fun w ↦ frameSlice (dblLinkAct L Nc Nf V a ℓ A) d w -
        frameSlice (dblLinkAct L Nc Nf V a ℓ A') d w := by
    funext w
    exact dblLinkAct_sub L Nc Nf V a ℓ A A' _
  have h1 := differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ A) d 0
  have h2 := differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ A') d 0
  unfold reTaylor2
  rw [e, taylor2_sub h1 h2, Complex.sub_re]

theorem reTaylor2_slice_dblLinkAct_add (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (d y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (A + A')) d) y =
      reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ A) d) y +
        reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ A') d) y := by
  have h := reTaylor2_slice_dblLinkAct_sub L Nc Nf V a ℓ (A + A') A' d y
  rw [add_sub_cancel_right] at h
  linarith

theorem reDefect_slice_dblLinkAct_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (μ : ℝ)
    (d y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (A - A')) d) μ y =
      reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ A) d) μ y -
        reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ A') d) μ y := by
  have e : frameSlice (dblLinkAct L Nc Nf V a ℓ (A - A')) d =
      fun w ↦ frameSlice (dblLinkAct L Nc Nf V a ℓ A) d w -
        frameSlice (dblLinkAct L Nc Nf V a ℓ A') d w := by
    funext w
    exact dblLinkAct_sub L Nc Nf V a ℓ A A' _
  have h1 := differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ A) d 0
  have h2 := differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ A') d 0
  unfold reDefect
  rw [e, chartDefect_sub h1 h2, Complex.sub_re]

theorem reDefect_slice_dblLinkAct_add (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (μ : ℝ)
    (d y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (A + A')) d) μ y =
      reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ A) d) μ y +
        reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ A') d) μ y := by
  have h := reDefect_slice_dblLinkAct_sub L Nc Nf V a ℓ (A + A') A' μ d y
  rw [add_sub_cancel_right] at h
  linarith

/-! ## Section 3. The link action less its value and its linear part at the centre -/

/-- The link action of a coarse link at the chart field, less its value and its linear part at
    the centre of the chart. -/
def linkActT2 (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V y) ℓ v -
    stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V 0) ℓ v -
    linkActLinear L Nc Nf V a ℓ v y

/-- At the frame the link action less its value and its linear part is the remainder of the
    second order of the slice of `dblLinkAct` at the move zero. -/
theorem linkActT2_base_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActT2 L Nc Nf V a ℓ v y =
      reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v.1.1) 0) y := by
  have h1 : reVal (linkActHol L Nc Nf V a ℓ v) y =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V y) ℓ v :=
    re_linkActHol_ofReal L Nc Nf V a ℓ v y
  have h2 : reVal (linkActHol L Nc Nf V a ℓ v) 0 =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V 0) ℓ v :=
    re_linkActHol_ofReal L Nc Nf V a ℓ v 0
  rw [frameSlice_dblLinkAct_zero L hNf, reTaylor2_eq, h1, h2, re_fderiv_linkActHol_zero]
  rfl

/-- At a moved frame the link action less its value and its linear part is the remainder of
    the second order of the slice of `dblLinkAct` at the move masked by the two blocks of the
    link. -/
theorem linkActT2_moved_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (dv y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dv) a ℓ v y =
      reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v.1.1)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) y :=
  (reTaylor2_dblLinkAct_mask L hNf V a ℓ v dv y).symm

/-- At the frame the dilation defect of the link action is the dilation defect of the slice of
    `dblLinkAct` at the move zero. -/
theorem linkActDefect_base_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ) (y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActDefect L Nc Nf V a ℓ v μ y =
      reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ v.1.1) 0) μ y := by
  rw [frameSlice_dblLinkAct_zero L hNf, reDefect_linkActHol]

/-- The link action less its value and its linear part reads the two blocks of the link. -/
theorem readsTwoBlocks_linkActT2 (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) :
    ReadsTwoBlocks L hNf ℓ (linkActT2 L Nc Nf V a ℓ v) := by
  intro y y' hy
  have h1 : stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V y) ℓ v =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V y') ℓ v :=
    readsTwoBlocks_stapledLinkAct L hNf V (matrixPlaq L) a ℓ v y y' hy
  have h2 : linkActLinear L Nc Nf V a ℓ v y = linkActLinear L Nc Nf V a ℓ v y' :=
    readsTwoBlocks_linkActLinear L hNf V a ℓ v y y' hy
  unfold linkActT2
  rw [h1, h2]

theorem continuous_linkActT2_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      linkActT2 L Nc Nf V a ℓ v (embedRegChartVec L hNf Λ x) := by
  obtain ⟨hemb, -, -, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have e : linkActT2 L Nc Nf V a ℓ v =
      reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v.1.1) 0) :=
    funext fun y ↦ linkActT2_base_eq L hNf V a ℓ v y
  rw [e]
  exact (continuous_reTaylor2
    (differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ v.1.1) 0)).comp hemb

theorem continuous_linkActDefect_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      linkActDefect L Nc Nf V a ℓ v μ (embedRegChartVec L hNf Λ x) := by
  obtain ⟨hemb, -, -, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have e : linkActDefect L Nc Nf V a ℓ v μ =
      reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ v.1.1) 0) μ :=
    funext fun y ↦ linkActDefect_base_eq L hNf V a ℓ v μ y
  rw [e]
  exact (continuous_reDefect
    (differentiable_frameSlice (differentiable_dblLinkAct L Nc Nf V a ℓ v.1.1) 0) μ).comp hemb

/-- **The change between two frames of the link action**, with the coarse value `vp` at the
    moved frame and `v0` at the frame: the change over the frames at the coarse value `vp`,
    plus the term at the frame with the matrix `vp - v0`. -/
theorem linkActT2_frame_sub_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (vp v0 : carrierRange L) (dp y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp y -
        linkActT2 L Nc Nf V a ℓ v0 y =
      (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1)
          (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) y -
        reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1) 0) y) +
      reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0) y := by
  rw [linkActT2_moved_eq L hNf, linkActT2_base_eq L hNf, reTaylor2_slice_dblLinkAct_sub]
  ring

/-- **The second difference over three frames of the link action**, with the coarse values
    `vp`, `vm` at the moved frames and `v0` at the frame. -/
theorem linkActT2_frame_add_sub_two_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (vp vm v0 : carrierRange L)
    (dp dm y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp y +
        linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dm) a ℓ vm y -
        2 * linkActT2 L Nc Nf V a ℓ v0 y =
      (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1)
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) y +
          reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1)
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dm)) y -
          2 * reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1) 0) y) +
        (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1))
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) y -
          reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0) y) +
        (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vm.1.1 - v0.1.1))
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dm)) y -
          reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vm.1.1 - v0.1.1)) 0) y) +
        reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ
          ((vp.1.1 - v0.1.1) + (vm.1.1 - v0.1.1))) 0) y := by
  have hp := reTaylor2_slice_dblLinkAct_sub L Nc Nf V a ℓ vp.1.1 v0.1.1
    (maskChart L Nc Nf (TwoBlock hNf ℓ) dp) y
  have hm := reTaylor2_slice_dblLinkAct_sub L Nc Nf V a ℓ vm.1.1 v0.1.1
    (maskChart L Nc Nf (TwoBlock hNf ℓ) dm) y
  have hadd := reTaylor2_slice_dblLinkAct_add L Nc Nf V a ℓ (vp.1.1 - v0.1.1)
    (vm.1.1 - v0.1.1) 0 y
  rw [linkActT2_moved_eq L hNf, linkActT2_moved_eq L hNf, linkActT2_base_eq L hNf]
  linarith

/-- **The change between two frames of the dilation defect of the link action.** -/
theorem linkActDefect_frame_sub_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (vp v0 : carrierRange L) (μ : ℝ)
    (dp y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp μ y -
        linkActDefect L Nc Nf V a ℓ v0 μ y =
      (reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1)
          (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) μ y -
        reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1) 0) μ y) +
      reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0) μ y := by
  rw [← reDefect_dblLinkAct_mask L hNf, linkActDefect_base_eq L hNf,
    reDefect_slice_dblLinkAct_sub]
  ring

/-- **The second difference over three frames of the dilation defect of the link action.** -/
theorem linkActDefect_frame_add_sub_two_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (vp vm v0 : carrierRange L) (μ : ℝ)
    (dp dm y : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp μ y +
        linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dm) a ℓ vm μ y -
        2 * linkActDefect L Nc Nf V a ℓ v0 μ y =
      (reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1)
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) μ y +
          reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1)
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dm)) μ y -
          2 * reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1) 0) μ y) +
        (reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1))
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) μ y -
          reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0) μ y) +
        (reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (vm.1.1 - v0.1.1))
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dm)) μ y -
          reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (vm.1.1 - v0.1.1)) 0) μ y) +
        reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ
          ((vp.1.1 - v0.1.1) + (vm.1.1 - v0.1.1))) 0) μ y := by
  have hp := reDefect_slice_dblLinkAct_sub L Nc Nf V a ℓ vp.1.1 v0.1.1 μ
    (maskChart L Nc Nf (TwoBlock hNf ℓ) dp) y
  have hm := reDefect_slice_dblLinkAct_sub L Nc Nf V a ℓ vm.1.1 v0.1.1 μ
    (maskChart L Nc Nf (TwoBlock hNf ℓ) dm) y
  have hadd := reDefect_slice_dblLinkAct_add L Nc Nf V a ℓ (vp.1.1 - v0.1.1)
    (vm.1.1 - v0.1.1) μ 0 y
  rw [← reDefect_dblLinkAct_mask L hNf, ← reDefect_dblLinkAct_mask L hNf,
    linkActDefect_base_eq L hNf]
  linarith

/-! ## Section 4. The bounds on the box of the regional chart -/

/-- **THE LIPSCHITZ CONSTANT OF THE CHANGE OF THE LINK ACTION BETWEEN TWO FRAMES.** -/
theorem lipOnBox_linkActT2_frame_sub_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (vp v0 : carrierRange L)
    {am e₁ R r : ℝ} (ham : 0 < am) (ham8 : 8 * am ≤ 1)
    (dp : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (he₁ : ‖(vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁) (hr : 0 < r)
    (hR : 2 ≤ R) (hRr : R * (5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp
          (embedRegChartVec L hNf Λ x) -
        linkActT2 L Nc Nf V a ℓ v0 (embedRegChartVec L hNf Λ x))
      ((2 * (8 * linkActBound L a * am) / R ^ 2 +
        2 * (|a| * (pathDblBound L * e₁)) / R ^ 2) / (2 * r)) := by
  obtain ⟨hN, hN0, hNadd, hcN, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hW, hM⟩ := dblLinkAct_kit L Nc Nf V a ℓ vp.1.1 (norm_carrierMatrix L vp).le
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ (vp.1.1 - v0.1.1) he₁
  have h1 := lipOnBox_reTaylor2_frame_sub hN hN0 hNadd hcN hNbox hW hM ham
    (by linarith : 4 * am ≤ 1 / 2) _ hdp hr hR (by linarith)
  have h2 := lipOnBox_reTaylor2 hN hN0 hNadd hcN hNbox hF hMF hr hR (by linarith)
  have h3 := LipOnBox.comp_embed L hNf Λ hr.le (LipOnBox.add h1 h2)
  have e : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp
            (embedRegChartVec L hNf Λ x) -
          linkActT2 L Nc Nf V a ℓ v0 (embedRegChartVec L hNf Λ x)) =
      fun x ↦ (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1)
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) (embedRegChartVec L hNf Λ x) -
          reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1) 0)
            (embedRegChartVec L hNf Λ x)) +
        reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0)
          (embedRegChartVec L hNf Λ x) :=
    funext fun x ↦ linkActT2_frame_sub_eq L hNf V a ℓ vp v0 dp _
  rw [e]
  refine h3.mono (le_of_eq ?_)
  unfold linkActBound
  ring

/-- **The supremum of the change of the link action between two frames on the box.** -/
theorem abs_linkActT2_frame_sub_embed_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (vp v0 : carrierRange L)
    {am e₁ ρ r : ℝ} (ham : 0 < am) (ham8 : 8 * am ≤ 1)
    (dp : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (he₁ : ‖(vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁) (hr0 : 0 ≤ r)
    (hρ : 2 ≤ ρ) (hρr : ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 4)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp
          (embedRegChartVec L hNf Λ x) -
        linkActT2 L Nc Nf V a ℓ v0 (embedRegChartVec L hNf Λ x)| ≤
      2 * (8 * linkActBound L a * am) / ρ ^ 2 +
        2 * (|a| * (pathDblBound L * e₁)) / ρ ^ 2 := by
  obtain ⟨hN, hN0, hNadd, -, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hW, hM⟩ := dblLinkAct_kit L Nc Nf V a ℓ vp.1.1 (norm_carrierMatrix L vp).le
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ (vp.1.1 - v0.1.1) he₁
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hy : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦ abs_le.mpr (hbox hr0 x hx j)
  have h1 := abs_reTaylor2_frame_sub_le_on_box hN hN0 hNadd hNbox hW hM ham
    (by linarith : 4 * am ≤ 1 / 2) _ hdp hr0 hρ (by linarith) _ hy
  have h2 := abs_reTaylor2_le_on_box hN hN0 hNbox hF hMF hr0 hρ (by linarith) _ hy
  rw [linkActT2_frame_sub_eq L hNf]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold linkActBound
  ring

/-- **THE LIPSCHITZ CONSTANT OF THE SECOND DIFFERENCE OVER THREE FRAMES OF THE LINK
    ACTION.** -/
theorem lipOnBox_linkActT2_frame_add_sub_two_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (vp vm v0 : carrierRange L)
    {am a₂ e₁ e₂ R r : ℝ} (ham : 0 < am) (ham16 : 16 * am ≤ 1) (ha₂ : 0 < a₂)
    (ha₂8 : 8 * a₂ ≤ 1) (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hdm : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dm i : ℝ) : ℂ)) ≤ am)
    (hsum : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) (dp + dm) i : ℝ) : ℂ)) ≤ a₂)
    (hep : ‖(vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁)
    (hem : ‖(vm.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁)
    (he₂ : ‖((vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1) +
      (vm.1.1 - v0.1.1)‖ ≤ e₂) (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp
          (embedRegChartVec L hNf Λ x) +
        linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dm) a ℓ vm
          (embedRegChartVec L hNf Λ x) -
        2 * linkActT2 L Nc Nf V a ℓ v0 (embedRegChartVec L hNf Λ x))
      ((2 * (8 * linkActBound L a * a₂ + 256 * linkActBound L a * am ^ 2) / R ^ 2 +
        2 * (2 * (8 * (|a| * (pathDblBound L * e₁)) * am) / R ^ 2) +
        2 * (|a| * (pathDblBound L * e₂)) / R ^ 2) / (2 * r)) := by
  obtain ⟨hN, hN0, hNadd, hcN, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hW0, hM0⟩ := dblLinkAct_kit L Nc Nf V a ℓ v0.1.1 (norm_carrierMatrix L v0).le
  obtain ⟨hWp, hMp⟩ := dblLinkAct_kit L Nc Nf V a ℓ (vp.1.1 - v0.1.1) hep
  obtain ⟨hWm, hMm⟩ := dblLinkAct_kit L Nc Nf V a ℓ (vm.1.1 - v0.1.1) hem
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ
    ((vp.1.1 - v0.1.1) + (vm.1.1 - v0.1.1)) he₂
  rw [maskChart_add] at hsum
  have ham4 : 4 * am ≤ 1 / 2 := by linarith
  have h0 := lipOnBox_reTaylor2_frame_add_sub_two hN hN0 hNadd hcN hNbox hW0 hM0 ham
    (by linarith : 8 * am ≤ 1 / 2) ha₂ (by linarith : 4 * a₂ ≤ 1 / 2) _ _ hdp hdm hsum hr hR
    (by linarith)
  have h1 := lipOnBox_reTaylor2_frame_sub hN hN0 hNadd hcN hNbox hWp hMp ham ham4 _ hdp hr hR
    (by linarith)
  have h2 := lipOnBox_reTaylor2_frame_sub hN hN0 hNadd hcN hNbox hWm hMm ham ham4 _ hdm hr hR
    (by linarith)
  have h3 := lipOnBox_reTaylor2 hN hN0 hNadd hcN hNbox hF hMF hr hR (by linarith)
  have h4 := LipOnBox.comp_embed L hNf Λ hr.le
    (LipOnBox.add (LipOnBox.add (LipOnBox.add h0 h1) h2) h3)
  have e : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp
            (embedRegChartVec L hNf Λ x) +
          linkActT2 L Nc Nf (blockFibreGroupField L Nc Nf V dm) a ℓ vm
            (embedRegChartVec L hNf Λ x) -
          2 * linkActT2 L Nc Nf V a ℓ v0 (embedRegChartVec L hNf Λ x)) =
      fun x ↦ (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1)
              (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) (embedRegChartVec L hNf Λ x) +
            reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1)
              (maskChart L Nc Nf (TwoBlock hNf ℓ) dm)) (embedRegChartVec L hNf Λ x) -
            2 * reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ v0.1.1) 0)
              (embedRegChartVec L hNf Λ x)) +
          (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1))
              (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) (embedRegChartVec L hNf Λ x) -
            reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0)
              (embedRegChartVec L hNf Λ x)) +
          (reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vm.1.1 - v0.1.1))
              (maskChart L Nc Nf (TwoBlock hNf ℓ) dm)) (embedRegChartVec L hNf Λ x) -
            reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ (vm.1.1 - v0.1.1)) 0)
              (embedRegChartVec L hNf Λ x)) +
          reTaylor2 (frameSlice (dblLinkAct L Nc Nf V a ℓ
            ((vp.1.1 - v0.1.1) + (vm.1.1 - v0.1.1))) 0) (embedRegChartVec L hNf Λ x) :=
    funext fun x ↦ linkActT2_frame_add_sub_two_eq L hNf V a ℓ vp vm v0 dp dm _
  rw [e]
  refine h4.mono (le_of_eq ?_)
  unfold linkActBound
  ring

/-- **THE LIPSCHITZ CONSTANT OF THE DILATION DEFECT OF THE LINK ACTION AT ONE FRAME.** -/
theorem lipOnBox_linkActDefect_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ linkActDefect L Nc Nf V a ℓ v μ (embedRegChartVec L hNf Λ x))
      ((μ - 1) * (2 * linkActBound L a * μ₀ ^ 2 / R ^ 3) / (2 * r)) := by
  obtain ⟨hN, hN0, hNadd, hcN, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ v.1.1
    (norm_carrierMatrix L v).le
  have h1 := LipOnBox.comp_embed L hNf Λ hr.le
    (lipOnBox_reDefect hN hN0 hNadd hcN hNbox hF hMF hr hμ hμ₀ hR hRr)
  have e : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        linkActDefect L Nc Nf V a ℓ v μ (embedRegChartVec L hNf Λ x)) =
      fun x ↦ reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ v.1.1) 0) μ
        (embedRegChartVec L hNf Λ x) :=
    funext fun x ↦ linkActDefect_base_eq L hNf V a ℓ v μ _
  rw [e]
  exact h1

/-- **THE LIPSCHITZ CONSTANT OF THE CHANGE BETWEEN TWO FRAMES OF THE DILATION DEFECT OF THE
    LINK ACTION.** -/
theorem lipOnBox_linkActDefect_frame_sub_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (vp v0 : carrierRange L)
    {am e₁ μ μ₀ R r : ℝ} (ham : 0 < am) (ham8 : 8 * am ≤ 1)
    (dp : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (he₁ : ‖(vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp μ
          (embedRegChartVec L hNf Λ x) -
        linkActDefect L Nc Nf V a ℓ v0 μ (embedRegChartVec L hNf Λ x))
      (((μ - 1) * (2 * (8 * linkActBound L a * am) * μ₀ ^ 2 / R ^ 3) +
        (μ - 1) * (2 * (|a| * (pathDblBound L * e₁)) * μ₀ ^ 2 / R ^ 3)) / (2 * r)) := by
  obtain ⟨hN, hN0, hNadd, hcN, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hW, hM⟩ := dblLinkAct_kit L Nc Nf V a ℓ vp.1.1 (norm_carrierMatrix L vp).le
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ (vp.1.1 - v0.1.1) he₁
  have h1 := lipOnBox_reDefect_frame_sub hN hN0 hNadd hcN hNbox hW hM ham
    (by linarith : 4 * am ≤ 1 / 2) _ hdp hr hμ hμ₀ hR (by linarith)
  have h2 := lipOnBox_reDefect hN hN0 hNadd hcN hNbox hF hMF hr hμ hμ₀ hR (by linarith)
  have h3 := LipOnBox.comp_embed L hNf Λ hr.le (LipOnBox.add h1 h2)
  have e : (fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp μ
            (embedRegChartVec L hNf Λ x) -
          linkActDefect L Nc Nf V a ℓ v0 μ (embedRegChartVec L hNf Λ x)) =
      fun x ↦ (reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1)
            (maskChart L Nc Nf (TwoBlock hNf ℓ) dp)) μ (embedRegChartVec L hNf Λ x) -
          reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ vp.1.1) 0) μ
            (embedRegChartVec L hNf Λ x)) +
        reDefect (frameSlice (dblLinkAct L Nc Nf V a ℓ (vp.1.1 - v0.1.1)) 0) μ
          (embedRegChartVec L hNf Λ x) :=
    funext fun x ↦ linkActDefect_frame_sub_eq L hNf V a ℓ vp v0 μ dp _
  rw [e]
  refine h3.mono (le_of_eq ?_)
  unfold linkActBound
  ring

/-- **The supremum of the change between two frames of the dilation defect of the link
    action on the box.** -/
theorem abs_linkActDefect_frame_sub_embed_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (vp v0 : carrierRange L)
    {am e₁ μ μ₀ R r : ℝ} (ham : 0 < am) (ham8 : 8 * am ≤ 1)
    (dp : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (he₁ : ‖(vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 4)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp μ
          (embedRegChartVec L hNf Λ x) -
        linkActDefect L Nc Nf V a ℓ v0 μ (embedRegChartVec L hNf Λ x)| ≤
      (μ - 1) * (2 * (8 * linkActBound L a * am) * μ₀ ^ 2 / R ^ 3) +
        (μ - 1) * (2 * (|a| * (pathDblBound L * e₁)) * μ₀ ^ 2 / R ^ 3) := by
  obtain ⟨hN, hN0, hNadd, -, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hW, hM⟩ := dblLinkAct_kit L Nc Nf V a ℓ vp.1.1 (norm_carrierMatrix L vp).le
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ (vp.1.1 - v0.1.1) he₁
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hy : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦ abs_le.mpr (hbox hr0 x hx j)
  have h1 := abs_reDefect_frame_sub_le_on_box hN hN0 hNadd hNbox hW hM ham
    (by linarith : 4 * am ≤ 1 / 2) _ hdp hr0 hμ hμ₀ hR (by linarith) _ hy
  have h2 := abs_reDefect_le_on_box hN hN0 hNbox hF hMF hr0 hμ hμ₀ hR (by linarith) _ hy
  rw [linkActDefect_frame_sub_eq L hNf]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold linkActBound
  ring

/-- **The supremum of the second difference over three frames of the dilation defect of the
    link action on the box.** -/
theorem abs_linkActDefect_frame_add_sub_two_embed_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (vp vm v0 : carrierRange L)
    {am a₂ e₁ e₂ μ μ₀ R r : ℝ} (ham : 0 < am) (ham16 : 16 * am ≤ 1) (ha₂ : 0 < a₂)
    (ha₂8 : 8 * a₂ ≤ 1) (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hdm : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dm i : ℝ) : ℂ)) ≤ am)
    (hsum : linkGauge L Nc Nf
      (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) (dp + dm) i : ℝ) : ℂ)) ≤ a₂)
    (hep : ‖(vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁)
    (hem : ‖(vm.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1‖ ≤ e₁)
    (he₂ : ‖((vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v0.1.1) +
      (vm.1.1 - v0.1.1)‖ ≤ e₂) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 4)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dp) a ℓ vp μ
          (embedRegChartVec L hNf Λ x) +
        linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V dm) a ℓ vm μ
          (embedRegChartVec L hNf Λ x) -
        2 * linkActDefect L Nc Nf V a ℓ v0 μ (embedRegChartVec L hNf Λ x)| ≤
      (μ - 1) * (2 * (8 * linkActBound L a * a₂ + 256 * linkActBound L a * am ^ 2) * μ₀ ^ 2 /
          R ^ 3) +
        2 * ((μ - 1) * (2 * (8 * (|a| * (pathDblBound L * e₁)) * am) * μ₀ ^ 2 / R ^ 3)) +
        (μ - 1) * (2 * (|a| * (pathDblBound L * e₂)) * μ₀ ^ 2 / R ^ 3) := by
  obtain ⟨hN, hN0, hNadd, -, hNbox⟩ := linkGauge_kit L Nc Nf
  obtain ⟨hW0, hM0⟩ := dblLinkAct_kit L Nc Nf V a ℓ v0.1.1 (norm_carrierMatrix L v0).le
  obtain ⟨hWp, hMp⟩ := dblLinkAct_kit L Nc Nf V a ℓ (vp.1.1 - v0.1.1) hep
  obtain ⟨hWm, hMm⟩ := dblLinkAct_kit L Nc Nf V a ℓ (vm.1.1 - v0.1.1) hem
  obtain ⟨hF, hMF⟩ := dblLinkAct_slice_zero_kit L Nc Nf V a ℓ
    ((vp.1.1 - v0.1.1) + (vm.1.1 - v0.1.1)) he₂
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hy : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦ abs_le.mpr (hbox hr0 x hx j)
  rw [maskChart_add] at hsum
  have ham4 : 4 * am ≤ 1 / 2 := by linarith
  have h0 := abs_reDefect_frame_add_sub_two_le_on_box hN hN0 hNadd hNbox hW0 hM0 ham
    (by linarith : 8 * am ≤ 1 / 2) ha₂ (by linarith : 4 * a₂ ≤ 1 / 2) _ _ hdp hdm hsum hr0
    hμ hμ₀ hR (by linarith) _ hy
  have h1 := abs_reDefect_frame_sub_le_on_box hN hN0 hNadd hNbox hWp hMp ham ham4 _ hdp hr0
    hμ hμ₀ hR (by linarith) _ hy
  have h2 := abs_reDefect_frame_sub_le_on_box hN hN0 hNadd hNbox hWm hMm ham ham4 _ hdm hr0
    hμ hμ₀ hR (by linarith) _ hy
  have h3 := abs_reDefect_le_on_box hN hN0 hNbox hF hMF hr0 hμ hμ₀ hR (by linarith) _ hy
  rw [linkActDefect_frame_add_sub_two_eq L hNf]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)) h3).trans (le_of_eq ?_))
  unfold linkActBound
  ring

end

end Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D
