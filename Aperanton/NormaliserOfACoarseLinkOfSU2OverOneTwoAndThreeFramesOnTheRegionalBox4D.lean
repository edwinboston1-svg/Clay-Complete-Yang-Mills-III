/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D
import Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D

/-!
# The normaliser of a coarse link of SU(2) over one, two and three frames on the regional box

Namespace
`Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The normaliser `stapledLinkNorm` of the kernel of a block step at the chart field
`blockFibreGroupField`, at a background `V` (the frame) and at the backgrounds
`blockFibreGroupField L Nc Nf V dp`, `blockFibreGroupField L Nc Nf V dm` (the frames moved by
real chart vectors); `normBracket` (root 2141), the radius of the paths `chartPathRadius`,
its term `radHol` (root 2111), the terms `radDbl`, `logRadDbl` of the doubled chart
(root 2179); the regional chart `embedRegChartVec`; `LipOnBox` (root 2164); the model of
root 2193.

## What it proves

1. `normT2` (the logarithm of the normaliser at the chart field, less its value at the centre
   and `2 a` times the linear part of the radius), `bracketT` (the bracket of the normaliser
   in the dial plus `2 a μ (μ - 1)` times the linear part of the radius),
   `continuous_log_stapledLinkNorm_chart`, `continuous_re_fderiv_ofReal`,
   `continuous_normT2`, `continuous_bracketT`, `continuous_normT2_embed`,
   `continuous_bracketT_embed`, `readsTwoBlocks_normT2`, `readsTwoBlocks_bracketT`,
   `linkGauge_ofReal_zero`, `linkGauge_embed_le`, `normT2_of_closedForms`.
2. FOR SU(2): `radBallDbl_su2`, `radDblBound_su2_le`, `su2_radiusPair` (the terms `radDbl`,
   `logRadDbl` of a background whose pair mean is at least one are a `RadiusPair`),
   `su2_normT2_moved_eq_model`, `su2_normT2_base_eq_model`, `su2_bracketT_moved_eq_model`,
   `su2_bracketT_base_eq_model`: ON THE GAUGE BALL THE NORMALISER AT A MOVED FRAME IS THE
   MODEL at the move masked by the two blocks of the link.
3. THE BOUNDS ON THE BOX OF THE REGIONAL CHART, with the constants `normFrameLip`,
   `normFrameSup`, `normSecondLip`, `bracketLip`, `bracketFrameLip`, `bracketSecondSup`:
   `su2_lipOnBox_normT2_frame_sub_embed`, `su2_abs_normT2_frame_sub_embed_le`,
   `su2_lipOnBox_normT2_frame_add_sub_two_embed`, `su2_lipOnBox_bracketT_embed`,
   `su2_lipOnBox_bracketT_frame_sub_embed`,
   `su2_abs_bracketT_frame_add_sub_two_embed_le`.

## The fields it works towards

The local terms `u±`, `u2` and `g`, `δ±`, `φ₂` of `LocalStepData` (root 2164) for the
normalisers of the active coarse links of SU(2), with the constants `Lu`, `Lu₂`, `bu`, `Lg`,
`Lδ`, `m₂`. Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Sections 1: every compact connected simple group. Sections 2 and 3: SU(2), every pair of
lattices with `Nf = 2 Nc`, every region, every coarse link, backgrounds whose mean over the
pairs of the paths of the link is at least one at the frame and at the moved frames.
-/

set_option autoImplicit false

namespace Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D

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
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
open Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D
open Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D
open Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D

/-! ## Section 1. The terms of the normaliser of a coarse link on the chart -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The logarithm of the normaliser of a coarse link at the chart field, less its value at the
    centre of the chart and `2 a` times the linear part of the radius of the paths. -/
def normT2 (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (y : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
      (blockFibreGroupField L Nc Nf V y) ℓ) -
    Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
      (blockFibreGroupField L Nc Nf V 0) ℓ) -
    2 * a * (fderiv ℂ (radHol L Nc Nf V ℓ) 0 (fun i ↦ (y i : ℂ))).re

/-- The bracket of the normaliser of a coarse link in the dial, plus `2 a μ (μ - 1)` times the
    linear part of the radius of the paths. -/
def bracketT (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a μ : ℝ)
    (ℓ : Link4D Nc) (y : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  normBracket L Nc Nf V a μ ℓ y +
    2 * a * (μ * (μ - 1)) * (fderiv ℂ (radHol L Nc Nf V ℓ) 0 (fun i ↦ (y i : ℂ))).re

/-- The logarithm of the normaliser at the chart field is a continuous function of the chart
    vector. -/
theorem continuous_log_stapledLinkNorm_chart (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V y) ℓ) := by
  have hs : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have h1 : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      stapledLinkNorm (carrierRange L) (matrixPlaq L) a (blockFibreGroupField L Nc Nf V y) ℓ :=
    (continuous_stapledLinkNorm (carrierRange L) Nf Nc hs a ℓ).comp
      (continuous_blockFibreGroupField_chart L Nc Nf V)
  exact h1.log fun y ↦ (stapledLinkNorm_pos (carrierRange L) hs a _ ℓ).ne'

/-- The real part of the linear part of a term is a continuous function of the real chart
    vector. -/
theorem continuous_re_fderiv_ofReal {D : ℕ} (W : (Fin D → ℂ) → ℂ) :
    Continuous fun y : Fin D → ℝ ↦ (fderiv ℂ W 0 (fun i ↦ (y i : ℂ))).re :=
  Complex.continuous_re.comp ((fderiv ℂ W 0).continuous.comp continuous_ofReal_chart)

theorem continuous_normT2 (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) : Continuous (normT2 L Nc Nf V a ℓ) := by
  have h : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V y) ℓ) -
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V 0) ℓ) -
        2 * a * (fderiv ℂ (radHol L Nc Nf V ℓ) 0 (fun i ↦ (y i : ℂ))).re :=
    ((continuous_log_stapledLinkNorm_chart L Nc Nf V a ℓ).sub continuous_const).sub
      (continuous_const.mul (continuous_re_fderiv_ofReal _))
  exact h

theorem continuous_bracketT (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a μ : ℝ)
    (ℓ : Link4D Nc) : Continuous (bracketT L Nc Nf V a μ ℓ) := by
  have hsm : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦ μ • y :=
    continuous_const_smul μ
  have h : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V (μ • y)) ℓ) -
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
            (blockFibreGroupField L Nc Nf V y) ℓ) -
          (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V 0) ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
              (blockFibreGroupField L Nc Nf V 0) ℓ)) +
        2 * a * (μ * (μ - 1)) *
          (fderiv ℂ (radHol L Nc Nf V ℓ) 0 (fun i ↦ (y i : ℂ))).re :=
    ((((continuous_log_stapledLinkNorm_chart L Nc Nf V a ℓ).comp hsm).sub
      (continuous_log_stapledLinkNorm_chart L Nc Nf V (μ ^ 2 * a) ℓ)).sub
        continuous_const).add (continuous_const.mul (continuous_re_fderiv_ofReal _))
  exact h

theorem continuous_normT2_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      normT2 L Nc Nf V a ℓ (embedRegChartVec L hNf Λ x) :=
  (continuous_normT2 L Nc Nf V a ℓ).comp (embedRegChartVec_laws L hNf Λ).1

theorem continuous_bracketT_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V : Link4D Nf → carrierRange L) (a μ : ℝ) (ℓ : Link4D Nc) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      bracketT L Nc Nf V a μ ℓ (embedRegChartVec L hNf Λ x) :=
  (continuous_bracketT L Nc Nf V a μ ℓ).comp (embedRegChartVec_laws L hNf Λ).1

/-- The term of the normaliser reads the two blocks of its coarse link. -/
theorem readsTwoBlocks_normT2 (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V 0) ℓ) :
    ReadsTwoBlocks L hNf ℓ (normT2 L Nc Nf V a ℓ) :=
  ((readsTwoBlocks_log_stapledLinkNorm L hNf V (matrixPlaq L) a ℓ).sub
    (readsTwoBlocks_const L hNf ℓ
      (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V 0) ℓ)))).sub
    ((readsTwoBlocks_re_fderiv_radHol L hNf V ℓ hbg).const_mul (2 * a))

/-- The bracket of the normaliser with the linear part of the radius reads the two blocks of
    its coarse link. -/
theorem readsTwoBlocks_bracketT (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nf → carrierRange L) (a μ : ℝ)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V 0) ℓ) :
    ReadsTwoBlocks L hNf ℓ (bracketT L Nc Nf V a μ ℓ) :=
  ((((readsTwoBlocks_log_stapledLinkNorm L hNf V (matrixPlaq L) a ℓ).smul_arg μ).sub
    (readsTwoBlocks_log_stapledLinkNorm L hNf V (matrixPlaq L) (μ ^ 2 * a) ℓ)).sub
      (readsTwoBlocks_const L hNf ℓ
        (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V 0) ℓ) -
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (μ ^ 2 * a)
            (blockFibreGroupField L Nc Nf V 0) ℓ)))).add
    ((readsTwoBlocks_re_fderiv_radHol L hNf V ℓ hbg).const_mul (2 * a * (μ * (μ - 1))))

/-- The gauge of the links at the real zero of the chart is zero. -/
theorem linkGauge_ofReal_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    linkGauge L Nc Nf (fun i ↦ (((0 : Fin (blockFibreDim L Nc Nf) → ℝ) i : ℝ) : ℂ)) = 0 := by
  rw [ofReal_zero_chart, gauge_zero (linkGauge_smul L Nc Nf)]

/-- A vector of the box of a regional chart, read on the chart of the whole lattice, lies in
    the box of the same radius and has the gauge of the links at most `sqrt m r`. -/
theorem linkGauge_embed_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    (∀ j, |embedRegChartVec L hNf Λ x j| ≤ r) ∧
      linkGauge L Nc Nf (fun i ↦ ((embedRegChartVec L hNf Λ x i : ℝ) : ℂ)) ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hy : ∀ j, |embedRegChartVec L hNf Λ x j| ≤ r := fun j ↦ abs_le.mpr (hbox hr0 x hx j)
  exact ⟨hy, linkGauge_ofReal_le L Nc Nf hr0 _ hy⟩

end General

/-! ## Section 2. The constants -/

/-- The Lipschitz constant of the change of the term of the normaliser between two frames. -/
def normFrameLip (M Ml r₀ a am R r : ℝ) : ℝ :=
  2 * a * (2 * (4 * M * am / r₀) / R ^ 2 / (2 * r)) + 3 / 2 * (4 * Ml * am / r₀ / (2 * r)) +
    a⁻¹ * (peakLip * (4 * M * am / r₀ / (2 * r)) +
      peakMix * (2 * (4 * M * am / r₀) * (M / (2 * r))))

/-- The supremum of the change of the term of the normaliser between two frames. -/
def normFrameSup (M Ml r₀ a am ρ : ℝ) : ℝ :=
  2 * a * (2 * (4 * M * am / r₀) / ρ ^ 2) + 3 / 2 * (2 * (4 * Ml * am / r₀)) +
    a⁻¹ * (2 * (peakLip * (4 * M * am / r₀)))

/-- The Lipschitz constant of the second difference over three frames of the term of the
    normaliser. -/
def normSecondLip (M Ml r₀ a am a₂ R r : ℝ) : ℝ :=
  2 * a * (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) / R ^ 2 / (2 * r)) +
    3 / 2 * ((4 * Ml * a₂ / r₀ + 64 * Ml * am ^ 2 / r₀ ^ 2) / (2 * r)) +
    a⁻¹ * ((4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) / (2 * r) * slopeSup +
      (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) *
        (slopeLip * (M / (2 * r) + M / (2 * r))) +
      (4 * M * am / r₀ / (2 * r) * (slopeLip * (2 * (4 * M * am / r₀))) +
        4 * M * am / r₀ * (slopeLip * (2 * (4 * M * am / r₀ / (2 * r))) +
          slopeMix * (2 * (2 * (4 * M * am / r₀)) * (M / (2 * r) + M / (2 * r))))))

/-- The constant of the bracket of the normaliser at one frame, without its factor
    `μ - 1`. -/
def bracketLip (M Ml a μ₀ R r : ℝ) : ℝ :=
  2 * a * (2 * M * μ₀ ^ 2 / R ^ 3 / (2 * r)) + 3 / 2 * (2 * Ml / R / (2 * r)) +
    a⁻¹ * dialConst M μ₀ R r

/-- The constant of the change of the bracket of the normaliser between two frames, without
    its factor `μ - 1`. -/
def bracketFrameLip (M Ml r₀ a am μ₀ R r : ℝ) : ℝ :=
  2 * a * (2 * (4 * M * am / r₀) * μ₀ ^ 2 / R ^ 3 / (2 * r)) +
    3 / 2 * (2 * (4 * Ml * am / r₀) / R / (2 * r)) +
    a⁻¹ * dialFrameConst M (4 * M * am / r₀) μ₀ R r

/-- The constant of the second difference over three frames of the bracket of the normaliser,
    without its factor `μ - 1`. -/
def bracketSecondSup (M Ml r₀ a am a₂ μ₀ R : ℝ) : ℝ :=
  2 * a * (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) * μ₀ ^ 2 / R ^ 3) +
    3 / 2 * (2 * (4 * Ml * a₂ / r₀ + 64 * Ml * am ^ 2 / r₀ ^ 2) / R) +
    a⁻¹ * (2 * dialSecondConst M (4 * M * am / r₀)
      (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) μ₀ R)

/-- The arithmetic of the term of the normaliser from two closed forms `A = 2 (a r) - k` with
    `k = k₀ + 3 / 2 l + a⁻¹ w`. -/
theorem normT2_of_closedForms {a p c A₁ A₀ k₁ k₀ ka l₁ l₀ w₁ w₀ lin : ℝ}
    (h1 : A₁ = 2 * (a * p) - k₁) (h0 : A₀ = 2 * (a * c) - k₀)
    (e1 : k₁ = ka + 3 / 2 * l₁ + a⁻¹ * w₁) (e0 : k₀ = ka + 3 / 2 * l₀ + a⁻¹ * w₀) :
    A₁ - A₀ - 2 * a * lin =
      2 * a * (p - c - lin) - 3 / 2 * (l₁ - l₀) - a⁻¹ * (w₁ - w₀) := by
  rw [h1, h0, e1, e0]
  ring

/-! ## Section 3. SU(2): the radius terms, and the normaliser at a moved frame is the model -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

theorem radBallDbl_su2 : radBallDbl su2d = 1 / 4032 := by
  have h2 : su2d = 2 := rfl
  rw [h2]
  unfold radBallDbl
  norm_num

theorem radDblBound_su2_le : radDblBound su2d ≤ 3 := by
  have h2 : su2d = 2 := rfl
  rw [h2]
  unfold radDblBound
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- **THE RADIUS TERMS OF SU(2) ARE A `RadiusPair`.** -/
theorem su2_radiusPair (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ) :
    RadiusPair (linkGauge su2L Nc Nf) (Real.sqrt (blockFibreLieDim su2L : ℝ))
      (radBallDbl su2d) (radDblBound su2d) (logRadDblBound su2d) (radDbl su2L Nc Nf V ℓ)
      (logRadDbl su2L Nc Nf V ℓ) where
  smul := linkGauge_smul su2L Nc Nf
  nonneg := linkGauge_nonneg su2L Nc Nf
  add_le := linkGauge_add_le su2L Nc Nf
  cN_nonneg := Real.sqrt_nonneg _
  box := fun _ x hr' hx ↦ linkGauge_ofReal_le su2L Nc Nf hr' x hx
  diff := fun D' w h ↦ (radDbl_ball su2L hNf V ℓ hbg D' w h).1
  bound := fun D' w h ↦ (radDbl_ball su2L hNf V ℓ hbg D' w h).2
  diffl := fun D' w h ↦ (logRadDbl_ball su2L hNf V ℓ hbg D' w h).1
  boundl := fun D' w h ↦ (logRadDbl_ball su2L hNf V ℓ hbg D' w h).2
  range := fun d y h ↦ by
    have hreal := radDbl_real su2L hNf V ℓ hbg d y h
    have hv : reVal (frameSlice (radDbl su2L Nc Nf V ℓ) d) y =
        chartPathRadius su2L Nc Nf (blockFibreGroupField su2L Nc Nf V d) ℓ y := by
      unfold reVal frameSlice
      rw [hreal, Complex.ofReal_re]
    rw [hv]
    constructor
    · exact rangePathRadius_ge_half su2L _ ℓ (pathPairMean_moved_ge su2L hNf V ℓ hbg d y h)
    · have hb := (radDbl_ball su2L hNf V ℓ hbg _ _ h).2
      rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans (hb.trans radDblBound_su2_le)

set_option maxHeartbeats 800000 in
-- The proof welds the closed form of the normaliser of root 2114 with five identities of the
-- radius terms of root 2179 at a moved frame; its elaboration exceeds the default limit.
/-- **ON THE GAUGE BALL THE TERM OF THE NORMALISER OF SU(2) AT A MOVED FRAME IS THE MODEL** at
    the move masked by the two blocks of the link. -/
theorem su2_normT2_moved_eq_model (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dv y : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbg' : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) 0) ℓ)
    (hdv : linkGauge su2L Nc Nf (fun i ↦ (dv i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmv : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) ≤ radBallDbl su2d / 2)
    (hy : linkGauge su2L Nc Nf (fun i ↦ (y i : ℂ)) ≤ radBallDbl su2d / 2) {a : ℝ}
    (ha : 0 < a) :
    normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) a ℓ y =
      normModel (radDbl su2L Nc Nf V ℓ) (logRadDbl su2L Nc Nf V ℓ) a
        (maskChart su2L Nc Nf (TwoBlock hNf ℓ) dv) y := by
  have hr₀ : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hz := linkGauge_ofReal_zero su2L Nc Nf
  have hsy : linkGauge su2L Nc Nf
        (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) +
      linkGauge su2L Nc Nf (fun i ↦ (y i : ℂ)) ≤ radBallDbl su2d := by
    linarith only [hmv, hy]
  have hs0 : linkGauge su2L Nc Nf
        (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) +
      linkGauge su2L Nc Nf
        (fun i ↦ (((0 : Fin (blockFibreDim su2L Nc Nf) → ℝ) i : ℝ) : ℂ)) ≤
      radBallDbl su2d := by
    rw [hz]
    linarith only [hmv, hr₀]
  have c1 := reVal_radDbl_mask su2L hNf V ℓ hbg dv y hsy
  have c0 := reVal_radDbl_mask su2L hNf V ℓ hbg dv 0 hs0
  have l1 := reVal_logRadDbl_mask su2L hNf V ℓ hbg dv y hsy
  have l0 := reVal_logRadDbl_mask su2L hNf V ℓ hbg dv 0 hs0
  have d1 := re_fderiv_radDbl_mask su2L hNf V ℓ hbg dv y hmv hdv
  have hyb : linkGauge su2L Nc Nf (fun i ↦ (y i : ℂ)) ≤ radBall su2d := by
    rw [radBall_su2]
    linarith only [hy, hr₀]
  have h0b : linkGauge su2L Nc Nf
      (fun i ↦ (((0 : Fin (blockFibreDim su2L Nc Nf) → ℝ) i : ℝ) : ℂ)) ≤ radBall su2d := by
    rw [hz, radBall_su2]
    norm_num
  have my := su2_chartPathRadius_mem Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ hbg' y hyb
  have m0 := su2_chartPathRadius_mem Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ hbg' 0 h0b
  have N1 := su2_log_stapledLinkNorm_gaugeBall Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ
    hbg' y hyb a
  have N0 := su2_log_stapledLinkNorm_gaugeBall Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ
    hbg' 0 h0b a
  have E1 := peak_mul_eq ha my.1
  have E0 := peak_mul_eq ha m0.1
  unfold peakPart at E1 E0
  unfold normT2 normModel
  rw [reTaylor2_eq, c1, c0, l1, l0, d1]
  exact normT2_of_closedForms N1 N0 E1 E0

/-- The same at the frame itself. -/
theorem su2_normT2_base_eq_model (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (y : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hy : linkGauge su2L Nc Nf (fun i ↦ (y i : ℂ)) ≤ radBallDbl su2d / 2) {a : ℝ}
    (ha : 0 < a) :
    normT2 su2L Nc Nf V a ℓ y =
      normModel (radDbl su2L Nc Nf V ℓ) (logRadDbl su2L Nc Nf V ℓ) a 0 y := by
  have hz := linkGauge_ofReal_zero su2L Nc Nf
  have hr₀ : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have e0 : blockFibreGroupField su2L Nc Nf V 0 = V := blockFibreGroupField_zero su2L hNf V
  have hm0 : maskChart su2L Nc Nf (TwoBlock hNf ℓ)
      (0 : Fin (blockFibreDim su2L Nc Nf) → ℝ) = 0 := maskChart_zero su2L Nc Nf _
  have h := su2_normT2_moved_eq_model hNf V ℓ hbg 0 y (by rw [e0]; exact hbg)
    (by rw [hz, hr₀]; norm_num) (by rw [hm0, hz, hr₀]; norm_num) hy ha
  rw [e0, hm0] at h
  exact h

set_option maxHeartbeats 800000 in
-- The proof welds the normaliser in the dial of root 2114 with six identities of the radius
-- terms of root 2179 at a moved frame; its elaboration exceeds the default limit.
/-- **ON THE BOX THE BRACKET OF THE NORMALISER OF SU(2) AT A MOVED FRAME, WITH THE LINEAR PART
    OF THE RADIUS, IS THE MODEL** at the move masked by the two blocks of the link. -/
theorem su2_bracketT_moved_eq_model (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dv x : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbg' : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) 0) ℓ)
    (hdv : linkGauge su2L Nc Nf (fun i ↦ (dv i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmv : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) ≤ radBallDbl su2d / 2)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2)
    (hx : ∀ j, |x j| ≤ r) {a : ℝ} (ha : 0 < a) :
    bracketT su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) a μ ℓ x =
      bracketModel (radDbl su2L Nc Nf V ℓ) (logRadDbl su2L Nc Nf V ℓ) a μ
        (maskChart su2L Nc Nf (TwoBlock hNf ℓ) dv) x := by
  have hr₀ : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hz := linkGauge_ofReal_zero su2L Nc Nf
  have hμ0 : 0 < μ := by linarith
  have hR0 : 0 < R := by linarith
  have hgx := linkGauge_ofReal_le su2L Nc Nf hr0 x hx
  have hg0 := linkGauge_nonneg su2L Nc Nf (fun i ↦ (x i : ℂ))
  have hgμ : linkGauge su2L Nc Nf (fun i ↦ (((μ • x) i : ℝ) : ℂ)) =
      μ * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) := linkGauge_real_smul su2L Nc Nf hμ0.le x
  have t1 : linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      R * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) := le_mul_of_one_le_left hg0 (by linarith)
  have t2 : μ * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      R * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hg0
  have t3 : R * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) := mul_le_mul_of_nonneg_left hgx hR0.le
  have hbox' : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 2016 := by linarith
  have h2114 := su2_dial_log_stapledLinkNorm_chartField_realDefect Nc Nf
    (blockFibreGroupField su2L Nc Nf V dv) ℓ hbg' hμ hμ₀ hR hr0 hbox' x hx ha
  have cx := reVal_radDbl_mask su2L hNf V ℓ hbg dv x (by linarith)
  have cμ := reVal_radDbl_mask su2L hNf V ℓ hbg dv (μ • x) (by rw [hgμ]; linarith)
  have c0 := reVal_radDbl_mask su2L hNf V ℓ hbg dv 0 (by rw [hz]; linarith)
  have lx := reVal_logRadDbl_mask su2L hNf V ℓ hbg dv x (by linarith)
  have lμ := reVal_logRadDbl_mask su2L hNf V ℓ hbg dv (μ • x) (by rw [hgμ]; linarith)
  have d1 := re_fderiv_radDbl_mask su2L hNf V ℓ hbg dv x hmv hdv
  unfold bracketT
  rw [show normBracket su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) a μ ℓ x = _ from h2114]
  simp only [bracketModel, dialAt, reDefect_eq, reRay_eq, smul_zero]
  rw [cx, cμ, c0, lx, lμ, d1, peakDial_eq_slopes hμ0, peakDial_eq_slopes hμ0]
  unfold realDefect
  have e1 : chartPathRadius su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ x +
      (chartPathRadius su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ (μ • x) -
        chartPathRadius su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ x) =
      chartPathRadius su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dv) ℓ (μ • x) := by ring
  rw [e1]
  ring

/-- The same at the frame itself. -/
theorem su2_bracketT_base_eq_model (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (x : Fin (blockFibreDim su2L Nc Nf) → ℝ) {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2)
    (hx : ∀ j, |x j| ≤ r) {a : ℝ} (ha : 0 < a) :
    bracketT su2L Nc Nf V a μ ℓ x =
      bracketModel (radDbl su2L Nc Nf V ℓ) (logRadDbl su2L Nc Nf V ℓ) a μ 0 x := by
  have hz := linkGauge_ofReal_zero su2L Nc Nf
  have hr₀ : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have e0 : blockFibreGroupField su2L Nc Nf V 0 = V := blockFibreGroupField_zero su2L hNf V
  have hm0 : maskChart su2L Nc Nf (TwoBlock hNf ℓ)
      (0 : Fin (blockFibreDim su2L Nc Nf) → ℝ) = 0 := maskChart_zero su2L Nc Nf _
  have h := su2_bracketT_moved_eq_model hNf V ℓ hbg 0 x (by rw [e0]; exact hbg)
    (by rw [hz, hr₀]; norm_num) (by rw [hm0, hz, hr₀]; norm_num) hμ hμ₀ hR hr0 hbox hx ha
  rw [e0, hm0] at h
  exact h

/-! ## Section 4. SU(2): the bounds on the box of the regional chart -/

/-- **THE CHANGE OF THE TERM OF THE NORMALISER BETWEEN TWO FRAMES IS LIPSCHITZ ON THE BOX OF
    THE REGIONAL CHART.** -/
theorem su2_lipOnBox_normT2_frame_sub_embed (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dp : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ)
    {a am R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham4 : 4 * am ≤ radBallDbl su2d)
    (hfp : linkGauge su2L Nc Nf (fun i ↦ (dp i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2) :
    LipOnBox (regBlockFibreDim su2L hNf Λ) r
      (fun x ↦ normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a ℓ
          (embedRegChartVec su2L hNf Λ x) -
        normT2 su2L Nc Nf V a ℓ (embedRegChartVec su2L hNf Λ x))
      (normFrameLip (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) a am R r) := by
  have hP := su2_radiusPair hNf V ℓ hbg
  have hmod := hP.lipOnBox_normModel_frame_sub ha ham ham4
    (maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp) hmp hr hR hRr
  have hreg := LipOnBox.comp_embed su2L hNf Λ hr.le hmod
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have h5 : 5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) hq0) (by linarith)).trans hRr
  have ha0 : 0 < a := by linarith
  refine LipOnBox.congr_on_box hreg (fun x hx ↦ ?_)
  obtain ⟨-, hgy⟩ := linkGauge_embed_le su2L hNf Λ hr.le x hx
  have e1 := su2_normT2_moved_eq_model hNf V ℓ hbg dp (embedRegChartVec su2L hNf Λ x) hbgp hfp
    (by linarith) (by linarith) ha0
  have e0 := su2_normT2_base_eq_model hNf V ℓ hbg (embedRegChartVec su2L hNf Λ x)
    (by linarith) ha0
  change normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a ℓ
      (embedRegChartVec su2L hNf Λ x) -
    normT2 su2L Nc Nf V a ℓ (embedRegChartVec su2L hNf Λ x) = _
  rw [e1, e0]

/-- **The supremum of the change of the term of the normaliser between two frames on the box
    of the regional chart.** -/
theorem su2_abs_normT2_frame_sub_embed_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dp : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ)
    {a am ρ r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham4 : 4 * am ≤ radBallDbl su2d)
    (hfp : linkGauge su2L Nc Nf (fun i ↦ (dp i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hr0 : 0 ≤ r) (hρ : 2 ≤ ρ)
    (hρr : ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2)
    (x : Fin (regBlockFibreDim su2L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a ℓ
          (embedRegChartVec su2L hNf Λ x) -
        normT2 su2L Nc Nf V a ℓ (embedRegChartVec su2L hNf Λ x)| ≤
      normFrameSup (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) a am ρ := by
  have hP := su2_radiusPair hNf V ℓ hbg
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr0
  have h1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * r ≤ radBallDbl su2d / 2 :=
    (le_mul_of_one_le_left hq0 (by linarith)).trans hρr
  have ha0 : 0 < a := by linarith
  obtain ⟨hy, hgy⟩ := linkGauge_embed_le su2L hNf Λ hr0 x hx
  rw [su2_normT2_moved_eq_model hNf V ℓ hbg dp (embedRegChartVec su2L hNf Λ x) hbgp hfp
      (by linarith) (by linarith) ha0,
    su2_normT2_base_eq_model hNf V ℓ hbg (embedRegChartVec su2L hNf Λ x) (by linarith) ha0]
  exact hP.abs_normModel_frame_sub_le ha ham ham4 _ hmp hr0 hρ hρr _ hy

/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF THE TERM OF THE NORMALISER IS LIPSCHITZ ON
    THE BOX OF THE REGIONAL CHART.** -/
theorem su2_lipOnBox_normT2_frame_add_sub_two_embed (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dp dm : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ)
    (hbgm : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) 0) ℓ)
    {a am a₂ R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham8 : 8 * am ≤ radBallDbl su2d)
    (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ radBallDbl su2d)
    (hfp : linkGauge su2L Nc Nf (fun i ↦ (dp i : ℂ)) ≤ radBallDbl su2d / 2)
    (hfm : linkGauge su2L Nc Nf (fun i ↦ (dm i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hmm : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dm i : ℝ) : ℂ)) ≤ am)
    (hsum : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) (dp + dm) i : ℝ) : ℂ)) ≤ a₂)
    (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2) :
    LipOnBox (regBlockFibreDim su2L hNf Λ) r
      (fun x ↦ normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a ℓ
          (embedRegChartVec su2L hNf Λ x) +
        normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) a ℓ
          (embedRegChartVec su2L hNf Λ x) -
        2 * normT2 su2L Nc Nf V a ℓ (embedRegChartVec su2L hNf Λ x))
      (normSecondLip (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) a am a₂ R
        r) := by
  have hP := su2_radiusPair hNf V ℓ hbg
  rw [maskChart_add] at hsum
  have hmod := hP.lipOnBox_normModel_frame_add_sub_two ha ham ham8 ha₂ ha₂4
    (maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp) (maskChart su2L Nc Nf (TwoBlock hNf ℓ) dm) hmp
    hmm hsum hr hR hRr
  have hreg := LipOnBox.comp_embed su2L hNf Λ hr.le hmod
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have h5 : 5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) hq0) (by linarith)).trans hRr
  have ha0 : 0 < a := by linarith
  refine LipOnBox.congr_on_box hreg (fun x hx ↦ ?_)
  obtain ⟨-, hgy⟩ := linkGauge_embed_le su2L hNf Λ hr.le x hx
  have ep := su2_normT2_moved_eq_model hNf V ℓ hbg dp (embedRegChartVec su2L hNf Λ x) hbgp hfp
    (by linarith) (by linarith) ha0
  have em := su2_normT2_moved_eq_model hNf V ℓ hbg dm (embedRegChartVec su2L hNf Λ x) hbgm hfm
    (by linarith) (by linarith) ha0
  have e0 := su2_normT2_base_eq_model hNf V ℓ hbg (embedRegChartVec su2L hNf Λ x)
    (by linarith) ha0
  change normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a ℓ
      (embedRegChartVec su2L hNf Λ x) +
    normT2 su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) a ℓ
      (embedRegChartVec su2L hNf Λ x) -
    2 * normT2 su2L Nc Nf V a ℓ (embedRegChartVec su2L hNf Λ x) = _
  rw [ep, em, e0]

/-- **THE BRACKET OF THE NORMALISER AT ONE FRAME IS LIPSCHITZ ON THE BOX OF THE REGIONAL
    CHART WITH `(μ - 1)` TIMES A CONSTANT.** -/
theorem su2_lipOnBox_bracketT_embed (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    {a μ μ₀ R r : ℝ} (ha : 1 ≤ a) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2) :
    LipOnBox (regBlockFibreDim su2L hNf Λ) r
      (fun x ↦ bracketT su2L Nc Nf V a μ ℓ (embedRegChartVec su2L hNf Λ x))
      ((μ - 1) * bracketLip (radDblBound su2d) (logRadDblBound su2d) a μ₀ R r) := by
  have hP := su2_radiusPair hNf V ℓ hbg
  have hr₀ : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hmod := hP.lipOnBox_bracketModel (by rw [hr₀]; norm_num) ha hμ hμ₀ hR hr hRr
  have hreg := LipOnBox.comp_embed su2L hNf Λ hr.le hmod
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hR0 : 0 < R := by linarith
  have hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) hR0.le).trans hRr
  have ha0 : 0 < a := by linarith
  refine LipOnBox.congr_on_box hreg (fun x hx ↦ ?_)
  obtain ⟨hy, -⟩ := linkGauge_embed_le su2L hNf Λ hr.le x hx
  exact su2_bracketT_base_eq_model hNf V ℓ hbg (embedRegChartVec su2L hNf Λ x) hμ hμ₀ hR hr.le
    hbox hy ha0

/-- **THE CHANGE BETWEEN TWO FRAMES OF THE BRACKET OF THE NORMALISER IS LIPSCHITZ ON THE BOX
    OF THE REGIONAL CHART WITH `(μ - 1)` TIMES A CONSTANT OF THE FIRST ORDER IN THE MOVE.** -/
theorem su2_lipOnBox_bracketT_frame_sub_embed (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dp : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ)
    {a am μ μ₀ R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham4 : 4 * am ≤ radBallDbl su2d)
    (hfp : linkGauge su2L Nc Nf (fun i ↦ (dp i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2) :
    LipOnBox (regBlockFibreDim su2L hNf Λ) r
      (fun x ↦ bracketT su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a μ ℓ
          (embedRegChartVec su2L hNf Λ x) -
        bracketT su2L Nc Nf V a μ ℓ (embedRegChartVec su2L hNf Λ x))
      ((μ - 1) * bracketFrameLip (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) a
        am μ₀ R r) := by
  have hP := su2_radiusPair hNf V ℓ hbg
  have hmod := hP.lipOnBox_bracketModel_frame_sub ha ham ham4
    (maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp) hmp hμ hμ₀ hR hr hRr
  have hreg := LipOnBox.comp_embed su2L hNf Λ hr.le hmod
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hR0 : 0 < R := by linarith
  have hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) hR0.le).trans hRr
  have ha0 : 0 < a := by linarith
  refine LipOnBox.congr_on_box hreg (fun x hx ↦ ?_)
  obtain ⟨hy, -⟩ := linkGauge_embed_le su2L hNf Λ hr.le x hx
  have e1 := su2_bracketT_moved_eq_model hNf V ℓ hbg dp (embedRegChartVec su2L hNf Λ x) hbgp
    hfp (by linarith) hμ hμ₀ hR hr.le hbox hy ha0
  have e0 := su2_bracketT_base_eq_model hNf V ℓ hbg (embedRegChartVec su2L hNf Λ x) hμ hμ₀ hR
    hr.le hbox hy ha0
  change bracketT su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a μ ℓ
      (embedRegChartVec su2L hNf Λ x) -
    bracketT su2L Nc Nf V a μ ℓ (embedRegChartVec su2L hNf Λ x) = _
  rw [e1, e0]

/-- **THE SUPREMUM ON THE BOX OF THE REGIONAL CHART OF THE SECOND DIFFERENCE OVER THREE FRAMES
    OF THE BRACKET OF THE NORMALISER: `(μ - 1)` TIMES A CONSTANT OF THE SECOND ORDER IN THE
    MOVES.** -/
theorem su2_abs_bracketT_frame_add_sub_two_embed_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (V : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ)
    (dp dm : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ)
    (hbgm : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) 0) ℓ)
    {a am a₂ μ μ₀ R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham8 : 8 * am ≤ radBallDbl su2d)
    (ha₂ : 0 < a₂) (ha₂4 : 4 * a₂ ≤ radBallDbl su2d)
    (hfp : linkGauge su2L Nc Nf (fun i ↦ (dp i : ℂ)) ≤ radBallDbl su2d / 2)
    (hfm : linkGauge su2L Nc Nf (fun i ↦ (dm i : ℂ)) ≤ radBallDbl su2d / 2)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ am)
    (hmm : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dm i : ℝ) : ℂ)) ≤ am)
    (hsum : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) (dp + dm) i : ℝ) : ℂ)) ≤ a₂)
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2)
    (x : Fin (regBlockFibreDim su2L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |bracketT su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) a μ ℓ
          (embedRegChartVec su2L hNf Λ x) +
        bracketT su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) a μ ℓ
          (embedRegChartVec su2L hNf Λ x) -
        2 * bracketT su2L Nc Nf V a μ ℓ (embedRegChartVec su2L hNf Λ x)| ≤
      (μ - 1) * bracketSecondSup (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) a
        am a₂ μ₀ R := by
  have hP := su2_radiusPair hNf V ℓ hbg
  rw [maskChart_add] at hsum
  have ha0 : 0 < a := by linarith
  obtain ⟨hy, -⟩ := linkGauge_embed_le su2L hNf Λ hr0 x hx
  rw [su2_bracketT_moved_eq_model hNf V ℓ hbg dp (embedRegChartVec su2L hNf Λ x) hbgp hfp
      (by linarith) hμ hμ₀ hR hr0 hRr hy ha0,
    su2_bracketT_moved_eq_model hNf V ℓ hbg dm (embedRegChartVec su2L hNf Λ x) hbgm hfm
      (by linarith) hμ hμ₀ hR hr0 hRr hy ha0,
    su2_bracketT_base_eq_model hNf V ℓ hbg (embedRegChartVec su2L hNf Λ x) hμ hμ₀ hR hr0 hRr hy
      ha0]
  exact hP.abs_bracketModel_frame_add_sub_two_le ha ham ham8 ha₂ ha₂4 _ _ hmp hmm hsum hμ hμ₀
    hR hr0 hRr _ hy

end SU2

end

end Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D
