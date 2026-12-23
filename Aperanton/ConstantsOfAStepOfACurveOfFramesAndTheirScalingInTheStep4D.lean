/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D

/-!
# The constants of a step of a curve of frames, and their scaling in the step

Namespace
`Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The constants of the terms of the chart potential and of its dilation defect over one, two and
three frames: the plaquette terms (roots 2168, 2173), the link actions (root 2186), the
normaliser (`normFrameLip`, `normFrameSup`, `normSecondLip`, `bracketLip`, `bracketFrameLip`,
`bracketSecondSup` of root 2194, `dialFrameConst`, `dialSecondConst` of root 2193), the
Jacobian terms (root 2196). Real numbers only: no lattice enters.

## What it proves

1. THE CONSTANTS OF A STEP, as functions of the coupling, the dial, the dilation, the ray
   parameter `R` and the radius `r` of the box: `stepGP`, `stepGL`, `stepGJ` (the Lipschitz
   constants of the terms of the defect at one frame), `stepUP`, `stepUL` (the Lipschitz
   constants of the changes of the terms of the potential between two frames, for a move of
   the unit size), `stepBP`, `stepBL` (their suprema), `stepU2P`, `stepU2L` (the second
   differences over three frames), `stepDP`, `stepDL` (the changes of the terms of the defect
   between two frames), `stepMP`, `stepML` (their second differences).
2. THE SCALING IN THE STEP. A move of the size `τ θ` (first order) and `τ ^ 2 θ` (second
   order), `0 ≤ θ ≤ 1`, has the constants of the unit move times `τ θ`, respectively at most
   times `τ ^ 2 θ`: `normFrameLip_mul`, `normFrameSup_mul`, `bracketFrameLip_mul` (the
   constants of the first order are linear in the move); `normSecondLip_scale_le`,
   `bracketSecondSup_scale_le` (the constants of the second order are a linear part in the
   second-order move plus a quadratic part in the first-order move, with no mixed term);
   `stepUP_scale`, `stepBP_scale`, `stepU2P_scale_le`, `stepUL_scale`, `stepBL_scale`,
   `stepU2L_scale_le`, `stepDP_scale`, `stepDL_scale`, `stepMP_scale_le`, `stepML_scale_le`,
   in the forms that the bounds of the terms take at the gauges
   `τ (b ϑ ^ shell)`, `τ ^ 2 (b₂ ϑ ^ shell)` of a curve of frames.
3. `bracketFrameLip_nonneg`, `bracketSecondSup_nonneg`, `stepDP_nonneg`, `stepMP_nonneg`,
   `stepDL_nonneg`, `stepML_nonneg`: the constants of the changes of the defect are not
   negative (the sums over the shells take them as weights).

## The fields it works towards

The hypotheses `hTL`, `hδL`, `h2` of `localStepData_of_frame_terms` (root 2200), which ask
the constants of the changes between frames as `τ (Lu ϑ ^ shell)`, `τ ^ 2 (Lu₂ ϑ ^ shell)`,
`τ cδ`, `τ ^ 2 mδ`; through it the local step data that `lawInTheDial_of_localStepData`
(root 2195) takes.

## Domain of the theorems

Real numbers; the scaling identities hold with no hypothesis, the scaling inequalities for
nonnegative constants and `0 ≤ θ ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D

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
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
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
open Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D

/-! ## Section 1. The constants of a step -/

/-- The Lipschitz constant of the plaquette term of the defect at one frame (`T` the constant
    of the word of a plaquette). -/
def stepGP (T κ μ μ₀ R r : ℝ) : ℝ := κ * ((μ - 1) * (2 * T * μ₀ ^ 2 / R ^ 3) / (2 * r))

/-- The Lipschitz constant of the term of a coarse link of the defect at one frame (`a` the
    sharpness of the bracket). -/
def stepGL (M Ml Lb a κ μ μ₀ R r : ℝ) : ℝ :=
  (μ - 1) * bracketLip M Ml a μ₀ R r + κ * ((μ - 1) * (2 * Lb * μ₀ ^ 2 / R ^ 3) / (2 * r))

/-- The Lipschitz constant of the Jacobian term of the defect (`J` the constant of the
    Jacobian, `m` the root of the dimension of the group). -/
def stepGJ (J m μ μ₀ r : ℝ) : ℝ := (μ - 1) * (J * ((μ₀ + 3) * (m * r)))

/-- The Lipschitz constant of the change of the plaquette term of the potential between two
    frames, for a move of the plaquette gauge `bP`. -/
def stepUP (Pd β bP R r : ℝ) : ℝ := β * (2 * (8 * Pd * bP) / R ^ 2 / (2 * r))

/-- The supremum of the change of the plaquette term of the potential between two frames. -/
def stepBP (Pd β bP ρ : ℝ) : ℝ := β * (2 * (8 * Pd * bP) / ρ ^ 2)

/-- The Lipschitz constant of the second difference over three frames of the plaquette term
    of the potential. -/
def stepU2P (Pd β bP b₂P R r : ℝ) : ℝ :=
  β * (2 * (8 * Pd * b₂P + 256 * Pd * bP ^ 2) / R ^ 2 / (2 * r))

/-- The Lipschitz constant of the change of the term of a coarse link of the potential
    between two frames (`A` the absolute value of the sharpness of the kernel, `a` the
    sharpness of the normaliser). -/
def stepUL (M Ml r₀ Lb A pd β a bL e₁ R r : ℝ) : ℝ :=
  β * ((2 * (8 * Lb * bL) / R ^ 2 + 2 * (A * (pd * e₁)) / R ^ 2) / (2 * r)) +
    normFrameLip M Ml r₀ a bL R r

/-- The supremum of the change of the term of a coarse link of the potential between two
    frames. -/
def stepBL (M Ml r₀ Lb A pd β a bL e₁ ρ : ℝ) : ℝ :=
  β * (2 * (8 * Lb * bL) / ρ ^ 2 + 2 * (A * (pd * e₁)) / ρ ^ 2) + normFrameSup M Ml r₀ a bL ρ

/-- The Lipschitz constant of the second difference over three frames of the term of a coarse
    link of the potential. -/
def stepU2L (M Ml r₀ Lb A pd β a bL b₂L e₁ e₂ R r : ℝ) : ℝ :=
  β * ((2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) / R ^ 2 +
      2 * (2 * (8 * (A * (pd * e₁)) * bL) / R ^ 2) + 2 * (A * (pd * e₂)) / R ^ 2) / (2 * r)) +
    normSecondLip M Ml r₀ a bL b₂L R r

/-- The Lipschitz constant of the change of the plaquette term of the defect between two
    frames. -/
def stepDP (Pd κ μ μ₀ bP R r : ℝ) : ℝ :=
  κ * ((μ - 1) * (2 * (8 * Pd * bP) * μ₀ ^ 2 / R ^ 3) / (2 * r))

/-- The Lipschitz constant of the change of the term of a coarse link of the defect between
    two frames. -/
def stepDL (M Ml r₀ Lb A pd a κ μ μ₀ bL e₁ R r : ℝ) : ℝ :=
  (μ - 1) * bracketFrameLip M Ml r₀ a bL μ₀ R r +
    κ * (((μ - 1) * (2 * (8 * Lb * bL) * μ₀ ^ 2 / R ^ 3) +
      (μ - 1) * (2 * (A * (pd * e₁)) * μ₀ ^ 2 / R ^ 3)) / (2 * r))

/-- The supremum of the second difference over three frames of the plaquette term of the
    defect. -/
def stepMP (Pd κ μ μ₀ bP b₂P R : ℝ) : ℝ :=
  κ * ((μ - 1) * (2 * (8 * Pd * b₂P + 256 * Pd * bP ^ 2) * μ₀ ^ 2 / R ^ 3))

/-- The supremum of the second difference over three frames of the term of a coarse link of
    the defect. -/
def stepML (M Ml r₀ Lb A pd a κ μ μ₀ bL b₂L e₁ e₂ R : ℝ) : ℝ :=
  (μ - 1) * bracketSecondSup M Ml r₀ a bL b₂L μ₀ R +
    κ * ((μ - 1) * (2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) * μ₀ ^ 2 / R ^ 3) +
      2 * ((μ - 1) * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2 / R ^ 3)) +
      (μ - 1) * (2 * (A * (pd * e₂)) * μ₀ ^ 2 / R ^ 3))

/-! ## Section 2. The constants of the normaliser: linear and quadratic in the move -/

/-- A linear part plus `θ` times a nonnegative quadratic part is at most their sum, for
    `θ ≤ 1`, after the factor `x ^ 2 θ`. -/
theorem scale_le_of_split {x θ Lp Qp : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hQ : 0 ≤ Qp) :
    x ^ 2 * θ * (Lp + θ * Qp) ≤ x ^ 2 * θ * (Lp + Qp) :=
  mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left hQ hθ1) Lp)
    (mul_nonneg (sq_nonneg x) hθ0)

theorem normFrameLip_mul (M Ml r₀ a am R r x : ℝ) :
    normFrameLip M Ml r₀ a (x * am) R r = x * normFrameLip M Ml r₀ a am R r := by
  unfold normFrameLip
  ring

theorem normFrameSup_mul (M Ml r₀ a am ρ x : ℝ) :
    normFrameSup M Ml r₀ a (x * am) ρ = x * normFrameSup M Ml r₀ a am ρ := by
  unfold normFrameSup
  ring

theorem bracketFrameLip_mul (M Ml r₀ a am μ₀ R r x : ℝ) :
    bracketFrameLip M Ml r₀ a (x * am) μ₀ R r = x * bracketFrameLip M Ml r₀ a am μ₀ R r := by
  unfold bracketFrameLip dialFrameConst
  ring

theorem normSecondLip_scale (M Ml r₀ a am a₂ R r x θ : ℝ) :
    normSecondLip M Ml r₀ a (x * (am * θ)) (x ^ 2 * (a₂ * θ)) R r =
      x ^ 2 * θ * (normSecondLip M Ml r₀ a 0 a₂ R r +
        θ * normSecondLip M Ml r₀ a am 0 R r) := by
  unfold normSecondLip
  ring

theorem normSecondLip_split (M Ml r₀ a am a₂ R r : ℝ) :
    normSecondLip M Ml r₀ a am a₂ R r =
      normSecondLip M Ml r₀ a 0 a₂ R r + normSecondLip M Ml r₀ a am 0 R r := by
  unfold normSecondLip
  ring

theorem normSecondLip_quad_nonneg {M Ml r₀ a am R r : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (ha : 0 ≤ a) (ham : 0 ≤ am) (hr : 0 ≤ r) :
    0 ≤ normSecondLip M Ml r₀ a am 0 R r := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  unfold normSecondLip
  positivity

/-- **THE CONSTANT OF THE SECOND ORDER OF THE NORMALISER UNDER A MOVE OF THE SIZE `x θ`,
    `x ^ 2 θ`.** -/
theorem normSecondLip_scale_le {M Ml r₀ a am a₂ R r x θ : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (ha : 0 ≤ a) (ham : 0 ≤ am) (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    normSecondLip M Ml r₀ a (x * (am * θ)) (x ^ 2 * (a₂ * θ)) R r ≤
      x ^ 2 * θ * normSecondLip M Ml r₀ a am a₂ R r := by
  rw [normSecondLip_scale, normSecondLip_split M Ml r₀ a am a₂ R r]
  exact scale_le_of_split hθ0 hθ1 (normSecondLip_quad_nonneg hM hMl hr₀ ha ham hr)

theorem bracketSecondSup_scale (M Ml r₀ a am a₂ μ₀ R x θ : ℝ) :
    bracketSecondSup M Ml r₀ a (x * (am * θ)) (x ^ 2 * (a₂ * θ)) μ₀ R =
      x ^ 2 * θ * (bracketSecondSup M Ml r₀ a 0 a₂ μ₀ R +
        θ * bracketSecondSup M Ml r₀ a am 0 μ₀ R) := by
  unfold bracketSecondSup dialSecondConst
  ring

theorem bracketSecondSup_split (M Ml r₀ a am a₂ μ₀ R : ℝ) :
    bracketSecondSup M Ml r₀ a am a₂ μ₀ R =
      bracketSecondSup M Ml r₀ a 0 a₂ μ₀ R + bracketSecondSup M Ml r₀ a am 0 μ₀ R := by
  unfold bracketSecondSup dialSecondConst
  ring

theorem bracketSecondSup_quad_nonneg {M Ml r₀ a am μ₀ R : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (ha : 0 ≤ a) (ham : 0 ≤ am) (hμ₀ : 1 ≤ μ₀) (hR : 0 ≤ R) :
    0 ≤ bracketSecondSup M Ml r₀ a am 0 μ₀ R := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨d1, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  unfold bracketSecondSup dialSecondConst
  positivity

/-- **THE CONSTANT OF THE SECOND ORDER OF THE BRACKET UNDER A MOVE OF THE SIZE `x θ`,
    `x ^ 2 θ`.** -/
theorem bracketSecondSup_scale_le {M Ml r₀ a am a₂ μ₀ R x θ : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (ha : 0 ≤ a) (ham : 0 ≤ am) (hμ₀ : 1 ≤ μ₀) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    bracketSecondSup M Ml r₀ a (x * (am * θ)) (x ^ 2 * (a₂ * θ)) μ₀ R ≤
      x ^ 2 * θ * bracketSecondSup M Ml r₀ a am a₂ μ₀ R := by
  rw [bracketSecondSup_scale, bracketSecondSup_split M Ml r₀ a am a₂ μ₀ R]
  exact scale_le_of_split hθ0 hθ1 (bracketSecondSup_quad_nonneg hM hMl hr₀ ha ham hμ₀ hR)

/-! ## Section 3. The constants of a step under a move of the size `τ θ`, `τ ^ 2 θ` -/

theorem stepUP_scale (Pd β bP R r τ θ : ℝ) :
    β * (2 * (8 * Pd * (τ * (bP * θ))) / R ^ 2 / (2 * r)) = τ * (stepUP Pd β bP R r * θ) := by
  unfold stepUP
  ring

theorem stepBP_scale (Pd β bP ρ τ θ : ℝ) :
    β * (2 * (8 * Pd * (τ * (bP * θ))) / ρ ^ 2) = τ * (stepBP Pd β bP ρ * θ) := by
  unfold stepBP
  ring

theorem stepU2P_scale_le {Pd β bP b₂P R r τ θ : ℝ} (hPd : 0 ≤ Pd) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    β * (2 * (8 * Pd * (τ ^ 2 * (b₂P * θ)) + 256 * Pd * (τ * (bP * θ)) ^ 2) / R ^ 2 /
        (2 * r)) ≤ τ ^ 2 * (stepU2P Pd β bP b₂P R r * θ) := by
  have hQ : 0 ≤ β * (2 * (256 * Pd * bP ^ 2) / R ^ 2 / (2 * r)) := by positivity
  have e1 : β * (2 * (8 * Pd * (τ ^ 2 * (b₂P * θ)) + 256 * Pd * (τ * (bP * θ)) ^ 2) / R ^ 2 /
      (2 * r)) = τ ^ 2 * θ * (β * (2 * (8 * Pd * b₂P) / R ^ 2 / (2 * r)) +
        θ * (β * (2 * (256 * Pd * bP ^ 2) / R ^ 2 / (2 * r)))) := by ring
  have e2 : τ ^ 2 * (stepU2P Pd β bP b₂P R r * θ) =
      τ ^ 2 * θ * (β * (2 * (8 * Pd * b₂P) / R ^ 2 / (2 * r)) +
        β * (2 * (256 * Pd * bP ^ 2) / R ^ 2 / (2 * r))) := by
    unfold stepU2P
    ring
  rw [e1, e2]
  exact scale_le_of_split hθ0 hθ1 hQ

theorem stepUL_scale (M Ml r₀ Lb A pd β a bL e₁ R r τ θ : ℝ) :
    β * ((2 * (8 * Lb * (τ * (bL * θ))) / R ^ 2 + 2 * (A * (pd * (τ * (e₁ * θ)))) / R ^ 2) /
        (2 * r)) + normFrameLip M Ml r₀ a (τ * (bL * θ)) R r =
      τ * (stepUL M Ml r₀ Lb A pd β a bL e₁ R r * θ) := by
  have e : τ * (bL * θ) = (τ * θ) * bL := by ring
  rw [e, normFrameLip_mul]
  unfold stepUL
  ring

theorem stepBL_scale (M Ml r₀ Lb A pd β a bL e₁ ρ τ θ : ℝ) :
    β * (2 * (8 * Lb * (τ * (bL * θ))) / ρ ^ 2 + 2 * (A * (pd * (τ * (e₁ * θ)))) / ρ ^ 2) +
        normFrameSup M Ml r₀ a (τ * (bL * θ)) ρ =
      τ * (stepBL M Ml r₀ Lb A pd β a bL e₁ ρ * θ) := by
  have e : τ * (bL * θ) = (τ * θ) * bL := by ring
  rw [e, normFrameSup_mul]
  unfold stepBL
  ring

theorem stepU2L_scale_le {M Ml r₀ Lb A pd β a bL b₂L e₁ e₂ R r τ θ : ℝ} (hM : 0 ≤ M)
    (hMl : 0 ≤ Ml) (hr₀ : 0 ≤ r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    β * ((2 * (8 * Lb * (τ ^ 2 * (b₂L * θ)) + 256 * Lb * (τ * (bL * θ)) ^ 2) / R ^ 2 +
          2 * (2 * (8 * (A * (pd * (τ * (e₁ * θ)))) * (τ * (bL * θ))) / R ^ 2) +
          2 * (A * (pd * (τ ^ 2 * (e₂ * θ)))) / R ^ 2) / (2 * r)) +
        normSecondLip M Ml r₀ a (τ * (bL * θ)) (τ ^ 2 * (b₂L * θ)) R r ≤
      τ ^ 2 * (stepU2L M Ml r₀ Lb A pd β a bL b₂L e₁ e₂ R r * θ) := by
  have hN := normSecondLip_scale_le (x := τ) (a₂ := b₂L) (R := R) hM hMl hr₀ ha hbL hr hθ0
    hθ1
  have hQ : 0 ≤ β * ((2 * (256 * Lb * bL ^ 2) / R ^ 2 +
      2 * (2 * (8 * (A * (pd * e₁)) * bL) / R ^ 2)) / (2 * r)) := by positivity
  have e1 : β * ((2 * (8 * Lb * (τ ^ 2 * (b₂L * θ)) + 256 * Lb * (τ * (bL * θ)) ^ 2) / R ^ 2 +
        2 * (2 * (8 * (A * (pd * (τ * (e₁ * θ)))) * (τ * (bL * θ))) / R ^ 2) +
        2 * (A * (pd * (τ ^ 2 * (e₂ * θ)))) / R ^ 2) / (2 * r)) =
      τ ^ 2 * θ * (β * ((2 * (8 * Lb * b₂L) / R ^ 2 + 2 * (A * (pd * e₂)) / R ^ 2) / (2 * r)) +
        θ * (β * ((2 * (256 * Lb * bL ^ 2) / R ^ 2 +
          2 * (2 * (8 * (A * (pd * e₁)) * bL) / R ^ 2)) / (2 * r)))) := by ring
  have h1 := scale_le_of_split (x := τ)
    (Lp := β * ((2 * (8 * Lb * b₂L) / R ^ 2 + 2 * (A * (pd * e₂)) / R ^ 2) / (2 * r)))
    hθ0 hθ1 hQ
  have e2 : τ ^ 2 * (stepU2L M Ml r₀ Lb A pd β a bL b₂L e₁ e₂ R r * θ) =
      τ ^ 2 * θ * (β * ((2 * (8 * Lb * b₂L) / R ^ 2 + 2 * (A * (pd * e₂)) / R ^ 2) / (2 * r)) +
        β * ((2 * (256 * Lb * bL ^ 2) / R ^ 2 +
          2 * (2 * (8 * (A * (pd * e₁)) * bL) / R ^ 2)) / (2 * r))) +
      τ ^ 2 * θ * normSecondLip M Ml r₀ a bL b₂L R r := by
    unfold stepU2L
    ring
  rw [e1, e2]
  exact add_le_add h1 hN

theorem stepDP_scale (Pd κ μ μ₀ bP R r τ θ : ℝ) :
    κ * ((μ - 1) * (2 * (8 * Pd * (τ * (bP * θ))) * μ₀ ^ 2 / R ^ 3) / (2 * r)) =
      τ * (stepDP Pd κ μ μ₀ bP R r * θ) := by
  unfold stepDP
  ring

theorem stepDL_scale (M Ml r₀ Lb A pd a κ μ μ₀ bL e₁ R r τ θ : ℝ) :
    (μ - 1) * bracketFrameLip M Ml r₀ a (τ * (bL * θ)) μ₀ R r +
        κ * (((μ - 1) * (2 * (8 * Lb * (τ * (bL * θ))) * μ₀ ^ 2 / R ^ 3) +
          (μ - 1) * (2 * (A * (pd * (τ * (e₁ * θ)))) * μ₀ ^ 2 / R ^ 3)) / (2 * r)) =
      τ * (stepDL M Ml r₀ Lb A pd a κ μ μ₀ bL e₁ R r * θ) := by
  have e : τ * (bL * θ) = (τ * θ) * bL := by ring
  rw [e, bracketFrameLip_mul]
  unfold stepDL
  ring

theorem stepMP_scale_le {Pd κ μ μ₀ bP b₂P R τ θ : ℝ} (hPd : 0 ≤ Pd) (hκ : 0 ≤ κ)
    (hμ : 1 ≤ μ) (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    κ * ((μ - 1) * (2 * (8 * Pd * (τ ^ 2 * (b₂P * θ)) + 256 * Pd * (τ * (bP * θ)) ^ 2) *
        μ₀ ^ 2 / R ^ 3)) ≤ τ ^ 2 * (stepMP Pd κ μ μ₀ bP b₂P R * θ) := by
  have hd : 0 ≤ μ - 1 := by linarith only [hμ]
  have hQ : 0 ≤ κ * ((μ - 1) * (2 * (256 * Pd * bP ^ 2) * μ₀ ^ 2 / R ^ 3)) := by positivity
  have e1 : κ * ((μ - 1) * (2 * (8 * Pd * (τ ^ 2 * (b₂P * θ)) +
        256 * Pd * (τ * (bP * θ)) ^ 2) * μ₀ ^ 2 / R ^ 3)) =
      τ ^ 2 * θ * (κ * ((μ - 1) * (2 * (8 * Pd * b₂P) * μ₀ ^ 2 / R ^ 3)) +
        θ * (κ * ((μ - 1) * (2 * (256 * Pd * bP ^ 2) * μ₀ ^ 2 / R ^ 3)))) := by ring
  have e2 : τ ^ 2 * (stepMP Pd κ μ μ₀ bP b₂P R * θ) =
      τ ^ 2 * θ * (κ * ((μ - 1) * (2 * (8 * Pd * b₂P) * μ₀ ^ 2 / R ^ 3)) +
        κ * ((μ - 1) * (2 * (256 * Pd * bP ^ 2) * μ₀ ^ 2 / R ^ 3))) := by
    unfold stepMP
    ring
  rw [e1, e2]
  exact scale_le_of_split hθ0 hθ1 hQ

theorem stepML_scale_le {M Ml r₀ Lb A pd a κ μ μ₀ bL b₂L e₁ e₂ R τ θ : ℝ} (hM : 0 ≤ M)
    (hMl : 0 ≤ Ml) (hr₀ : 0 ≤ r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) (hμ₀ : 1 ≤ μ₀) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hR : 0 ≤ R)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (μ - 1) * bracketSecondSup M Ml r₀ a (τ * (bL * θ)) (τ ^ 2 * (b₂L * θ)) μ₀ R +
        κ * ((μ - 1) * (2 * (8 * Lb * (τ ^ 2 * (b₂L * θ)) + 256 * Lb * (τ * (bL * θ)) ^ 2) *
            μ₀ ^ 2 / R ^ 3) +
          2 * ((μ - 1) * (2 * (8 * (A * (pd * (τ * (e₁ * θ)))) * (τ * (bL * θ))) * μ₀ ^ 2 /
            R ^ 3)) +
          (μ - 1) * (2 * (A * (pd * (τ ^ 2 * (e₂ * θ)))) * μ₀ ^ 2 / R ^ 3)) ≤
      τ ^ 2 * (stepML M Ml r₀ Lb A pd a κ μ μ₀ bL b₂L e₁ e₂ R * θ) := by
  have hd : 0 ≤ μ - 1 := by linarith only [hμ]
  have hN := mul_le_mul_of_nonneg_left
    (bracketSecondSup_scale_le (x := τ) (a₂ := b₂L) hM hMl hr₀ ha hbL hμ₀ hR hθ0 hθ1) hd
  have hQ : 0 ≤ κ * ((μ - 1) * (2 * (256 * Lb * bL ^ 2) * μ₀ ^ 2 / R ^ 3) +
      2 * ((μ - 1) * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2 / R ^ 3))) := by positivity
  have e1 : κ * ((μ - 1) * (2 * (8 * Lb * (τ ^ 2 * (b₂L * θ)) +
          256 * Lb * (τ * (bL * θ)) ^ 2) * μ₀ ^ 2 / R ^ 3) +
        2 * ((μ - 1) * (2 * (8 * (A * (pd * (τ * (e₁ * θ)))) * (τ * (bL * θ))) * μ₀ ^ 2 /
          R ^ 3)) +
        (μ - 1) * (2 * (A * (pd * (τ ^ 2 * (e₂ * θ)))) * μ₀ ^ 2 / R ^ 3)) =
      τ ^ 2 * θ * (κ * ((μ - 1) * (2 * (8 * Lb * b₂L) * μ₀ ^ 2 / R ^ 3) +
          (μ - 1) * (2 * (A * (pd * e₂)) * μ₀ ^ 2 / R ^ 3)) +
        θ * (κ * ((μ - 1) * (2 * (256 * Lb * bL ^ 2) * μ₀ ^ 2 / R ^ 3) +
          2 * ((μ - 1) * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2 / R ^ 3))))) := by ring
  have h1 := scale_le_of_split (x := τ)
    (Lp := κ * ((μ - 1) * (2 * (8 * Lb * b₂L) * μ₀ ^ 2 / R ^ 3) +
      (μ - 1) * (2 * (A * (pd * e₂)) * μ₀ ^ 2 / R ^ 3))) hθ0 hθ1 hQ
  have e2 : τ ^ 2 * (stepML M Ml r₀ Lb A pd a κ μ μ₀ bL b₂L e₁ e₂ R * θ) =
      (μ - 1) * (τ ^ 2 * θ * bracketSecondSup M Ml r₀ a bL b₂L μ₀ R) +
        τ ^ 2 * θ * (κ * ((μ - 1) * (2 * (8 * Lb * b₂L) * μ₀ ^ 2 / R ^ 3) +
            (μ - 1) * (2 * (A * (pd * e₂)) * μ₀ ^ 2 / R ^ 3)) +
          κ * ((μ - 1) * (2 * (256 * Lb * bL ^ 2) * μ₀ ^ 2 / R ^ 3) +
            2 * ((μ - 1) * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2 / R ^ 3)))) := by
    unfold stepML
    ring
  rw [e1, e2]
  exact add_le_add hN h1

/-! ## Section 4. The constants of the changes of the defect are not negative -/

theorem bracketFrameLip_nonneg {M Ml r₀ a am μ₀ R r : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (ha : 0 ≤ a) (ham : 0 ≤ am) (hμ₀ : 1 ≤ μ₀) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    0 ≤ bracketFrameLip M Ml r₀ a am μ₀ R r := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨-, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  unfold bracketFrameLip dialFrameConst
  positivity

theorem bracketSecondSup_nonneg {M Ml r₀ a am a₂ μ₀ R : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (ha : 0 ≤ a) (ham : 0 ≤ am) (ha₂ : 0 ≤ a₂) (hμ₀ : 1 ≤ μ₀) (hR : 0 ≤ R) :
    0 ≤ bracketSecondSup M Ml r₀ a am a₂ μ₀ R := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨-, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  unfold bracketSecondSup dialSecondConst
  positivity

theorem stepDP_nonneg {Pd κ μ μ₀ bP R r : ℝ} (hPd : 0 ≤ Pd) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (hbP : 0 ≤ bP) (hR : 0 ≤ R) (hr : 0 ≤ r) : 0 ≤ stepDP Pd κ μ μ₀ bP R r := by
  have hd : 0 ≤ μ - 1 := by linarith only [hμ]
  unfold stepDP
  positivity

theorem stepMP_nonneg {Pd κ μ μ₀ bP b₂P R : ℝ} (hPd : 0 ≤ Pd) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (hb₂P : 0 ≤ b₂P) (hR : 0 ≤ R) : 0 ≤ stepMP Pd κ μ μ₀ bP b₂P R := by
  have hd : 0 ≤ μ - 1 := by linarith only [hμ]
  unfold stepMP
  positivity

theorem stepDL_nonneg {M Ml r₀ Lb A pd a κ μ μ₀ bL e₁ R r : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 ≤ r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hμ : 1 ≤ μ) (hμ₀ : 1 ≤ μ₀) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    0 ≤ stepDL M Ml r₀ Lb A pd a κ μ μ₀ bL e₁ R r := by
  have hd : 0 ≤ μ - 1 := by linarith only [hμ]
  have hB := bracketFrameLip_nonneg hM hMl hr₀ ha hbL hμ₀ hR hr
  unfold stepDL
  positivity

theorem stepML_nonneg {M Ml r₀ Lb A pd a κ μ μ₀ bL b₂L e₁ e₂ R : ℝ} (hM : 0 ≤ M)
    (hMl : 0 ≤ Ml) (hr₀ : 0 ≤ r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) (hμ₀ : 1 ≤ μ₀) (hbL : 0 ≤ bL) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂) (hR : 0 ≤ R) : 0 ≤ stepML M Ml r₀ Lb A pd a κ μ μ₀ bL b₂L e₁ e₂ R := by
  have hd : 0 ≤ μ - 1 := by linarith only [hμ]
  have hB := bracketSecondSup_nonneg hM hMl hr₀ ha hbL hb₂L hμ₀ hR
  unfold stepML
  positivity

end

end Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
