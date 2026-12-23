/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
import Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D

/-!
# The constants of a step in the dial, and the constant of the step law

Namespace `Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The thirteen constants of a step `stepGP`, …, `stepML` (root 2208) and the constants of the
normaliser under them (roots 2193, 2194); `localStepConst` and `shellConst` (roots 2164, 1984).
Real numbers alone: no lattice and no group enters.

## The dial

A dial `κ = σ ^ 2` with `σ ≥ 1`, a coupling `β = s ^ 2` with `σ ≤ s ≤ 2 σ` (for `β = μ ^ 2 κ`
and `1 ≤ μ ≤ 2`), the sharpness `ak β` on the side of the potential and `ak κ` on the side of
the dilation defect, the ray parameter `c s` and the box of the radius `ρ / s`.

## What it proves

1. Homogeneity of the first degree in the inverse radius of the box of `normFrameLip`,
   `normSecondLip`, `dialConst`, `dialFrameConst` (`…_radius`).
2. THE SIDE OF THE POTENTIAL: `normFrameLip`, `normFrameSup`, `normSecondLip` do not grow
   under `(a, R) ↦ (a s ^ 2, R s)` (`…_coupling_le`); `stepUP_dial`, `stepBP_dial`,
   `stepU2P_dial` (identities) and `stepUL_dial_le`, `stepBL_dial_le`, `stepU2L_dial_le`: THE
   CONSTANTS OF THE CHANGES OF THE POTENTIAL AT THE COUPLING `s ^ 2` ARE AT MOST `s` TIMES,
   AND THEIR SUPREMA AT MOST ONE TIMES, THE SAME CONSTANTS AT THE COUPLING ONE.
3. THE SIDE OF THE DEFECT: `dialConst`, `dialFrameConst`, `dialSecondConst` do not grow in the
   ray parameter (`…_anti`); `bracketLip_dial_le`, `bracketFrameLip_dial_le` (at most twice
   the constant at the dial one), `bracketSecondSup_dial_le` (at most `1 / σ` times the
   constant at the dial one); `stepGP_dial_le`, `stepGL_dial_le`, `stepGJ_dial_le`,
   `stepDP_dial_le`, `stepDL_dial_le` (`(μ - 1)` times a constant free of the dial),
   `stepMP_dial_le`, `stepML_dial_le` (`(μ - 1) / σ` times a constant free of the dial).
4. `dialG`, `dialU`, `dialU2`, `dialB`, `dialD`, `dialM` (the constants at the dial one) with
   their signs, and `step_constants_in_the_dial`: the eleven bounds that the local step data
   of a curve of frames ask of `Lg = (μ - 1) dialG`, `Lu = s dialU`, `Lu₂ = s dialU2`,
   `bu = dialB`, `Lδ = (μ - 1) dialD`, `m₂ = (μ - 1) dialM / σ`.
5. `localStepConst_dial_le`: THE CONSTANT OF THE STEP LAW AT THESE CONSTANTS, at a modulus
   `κs ≥ k s ^ 2` and a cross constant with `ℓ / κs ≤ l / k`, IS AT MOST `(μ - 1) / σ` TIMES
   THE CONSTANT OF THE STEP LAW AT THE MODULUS `k`, THE CROSS CONSTANT `l` AND THE CONSTANTS
   AT THE DIAL ONE; `sqrt_ratio_le`, `sqrt_ratio_pos`, `sqrt_ratio_lt_one` (the rate of the
   fading from a bound of the ratio of the cross constant to the modulus).

## The field it works towards

The hypothesis `localStepConst … * t ^ 2 ≤ (μ - 1) * (A / sqrt κ)` of
`lawInTheDial_of_localStepData` (root 2195), with `A` free of the dial and of the dilation;
through it `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Real numbers under the stated signs and orders.
-/

set_option autoImplicit false

namespace Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D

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
open Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D

/-! ## Section 1. Scalar steps -/

theorem div_two_mul_div (x : ℝ) {r s : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    x / (2 * (r / s)) = s * (x / (2 * r)) := by
  field_simp

theorem inv_mul_sq_le {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) : (a * s ^ 2)⁻¹ ≤ a⁻¹ :=
  inv_anti₀ ha (le_mul_of_one_le_right ha.le (one_le_pow₀ hs))

/-- A term with the dial in the numerator and the cube of the ray parameter and the radius of
    the box in the denominator does not exceed its value at the dial one. -/
theorem kappa_term_dial {σ s c ρ U : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (hρ : 0 < ρ) (hσ0 : 0 < σ)
    (hσs : σ ≤ s) : σ ^ 2 * (U / (c * s) ^ 3 / (2 * (ρ / s))) ≤ U / c ^ 3 / (2 * ρ) := by
  have hs0 : 0 < s := lt_of_lt_of_le hσ0 hσs
  have e : s ^ 2 * (U / (c * s) ^ 3 / (2 * (ρ / s))) = U / c ^ 3 / (2 * ρ) := by
    field_simp
  have hW : 0 ≤ U / (c * s) ^ 3 / (2 * (ρ / s)) := by positivity
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ0.le hσs 2) hW
  linarith only [h, e]

/-- A term with the dial in the numerator and the cube of the ray parameter in the denominator
    is at most `1 / σ` times its value at the dial one. -/
theorem kappa_term_dial_second {σ s c U : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (hσ0 : 0 < σ)
    (hσs : σ ≤ s) : σ ^ 2 * (U / (c * s) ^ 3) ≤ σ⁻¹ * (U / c ^ 3) := by
  have hs0 : 0 < s := lt_of_lt_of_le hσ0 hσs
  have e : s ^ 3 * (U / (c * s) ^ 3) = U / c ^ 3 := by
    field_simp
  have hW : 0 ≤ U / (c * s) ^ 3 := by positivity
  have h3 : σ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hσ0.le hσs 3
  have e' : σ ^ 2 = σ⁻¹ * σ ^ 3 := by
    field_simp
  have h : σ ^ 2 ≤ σ⁻¹ * s ^ 3 := by
    rw [e']
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc σ ^ 2 * (U / (c * s) ^ 3) ≤ σ⁻¹ * s ^ 3 * (U / (c * s) ^ 3) :=
        mul_le_mul_of_nonneg_right h hW
    _ = σ⁻¹ * (s ^ 3 * (U / (c * s) ^ 3)) := by ring
    _ = σ⁻¹ * (U / c ^ 3) := by rw [e]

/-- **Three terms of a bracket constant of the first order in the dial**: at the sharpness
    `ak σ ^ 2`, the ray parameter `c s` and the radius `ρ / s`, with a third term whose factor
    is at most `s` times its value `D`, the sum is at most twice its value at the dial one. -/
theorem three_term_dial {ak σ s c ρ U V D' D : ℝ} (hak : 0 < ak) (hσ : 1 ≤ σ) (hσs : σ ≤ s)
    (hs2 : s ≤ 2 * σ) (hc : 0 < c) (hρ : 0 < ρ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hD0 : 0 ≤ D)
    (hD : D' ≤ s * D) :
    2 * (ak * σ ^ 2) * (U / (c * s) ^ 3 / (2 * (ρ / s))) +
        3 / 2 * (V / (c * s) / (2 * (ρ / s))) + (ak * σ ^ 2)⁻¹ * D' ≤
      2 * (2 * ak * (U / c ^ 3 / (2 * ρ)) + 3 / 2 * (V / c / (2 * ρ)) + ak⁻¹ * D) := by
  have hσ0 : 0 < σ := by linarith only [hσ]
  have hs0 : 0 < s := lt_of_lt_of_le hσ0 hσs
  have k1 := kappa_term_dial hU hc hρ hσ0 hσs
  have e2 : V / (c * s) / (2 * (ρ / s)) = V / c / (2 * ρ) := by
    field_simp
  have hcoef : (ak * σ ^ 2)⁻¹ * s ≤ 2 * ak⁻¹ := by
    have h' : σ * 1 ≤ σ * σ := mul_le_mul_of_nonneg_left hσ hσ0.le
    have h : s ≤ 2 * σ ^ 2 := by
      rw [pow_two]
      linarith only [h', hs2]
    have h'' : (ak * σ ^ 2)⁻¹ * s ≤ (ak * σ ^ 2)⁻¹ * (2 * σ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have e3 : (ak * σ ^ 2)⁻¹ * (2 * σ ^ 2) = 2 * ak⁻¹ := by
      field_simp
    exact h''.trans (le_of_eq e3)
  have a1 : (ak * σ ^ 2)⁻¹ * D' ≤ (ak * σ ^ 2)⁻¹ * (s * D) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have a2 := mul_le_mul_of_nonneg_right hcoef hD0
  have a3 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 2 * ak by positivity)
  have hT1 : 0 ≤ 2 * ak * (U / c ^ 3 / (2 * ρ)) := by positivity
  have hT2 : 0 ≤ 3 / 2 * (V / c / (2 * ρ)) := by positivity
  rw [e2]
  linarith only [a1, a2, a3, hT1, hT2]

/-- **Three terms of a bracket constant of the second order in the dial**: the sum is at most
    `1 / σ` times its value at the dial one. -/
theorem three_term_dial_second {ak σ s c U V D' D : ℝ} (hak : 0 < ak) (hσ : 1 ≤ σ)
    (hσs : σ ≤ s) (hc : 0 < c) (hU : 0 ≤ U) (hV : 0 ≤ V) (hD0 : 0 ≤ D) (hD : D' ≤ D) :
    2 * (ak * σ ^ 2) * (U / (c * s) ^ 3) + 3 / 2 * (V / (c * s)) +
        (ak * σ ^ 2)⁻¹ * (2 * D') ≤
      σ⁻¹ * (2 * ak * (U / c ^ 3) + 3 / 2 * (V / c) + ak⁻¹ * (2 * D)) := by
  have hσ0 : 0 < σ := by linarith only [hσ]
  have hs0 : 0 < s := lt_of_lt_of_le hσ0 hσs
  have k2 := kappa_term_dial_second hU hc hσ0 hσs
  have a3 := mul_le_mul_of_nonneg_left k2 (show (0 : ℝ) ≤ 2 * ak by positivity)
  have e2 : V / (c * s) = s⁻¹ * (V / c) := by
    field_simp
  have hinv : s⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ0 hσs
  have b2 := mul_le_mul_of_nonneg_right hinv (show 0 ≤ V / c by positivity)
  have hI : (ak * σ ^ 2)⁻¹ ≤ σ⁻¹ * ak⁻¹ := by
    have e : (ak * σ ^ 2)⁻¹ = ak⁻¹ * σ⁻¹ * σ⁻¹ := by
      rw [pow_two, mul_inv, mul_inv]
      ring
    have h := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hσ)
      (show 0 ≤ ak⁻¹ * σ⁻¹ by positivity)
    rw [e]
    linarith only [h]
  have c1 : (ak * σ ^ 2)⁻¹ * (2 * D') ≤ (ak * σ ^ 2)⁻¹ * (2 * D) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD]) (by positivity)
  have c2 := mul_le_mul_of_nonneg_right hI (show 0 ≤ 2 * D by positivity)
  rw [e2]
  linarith only [a3, b2, c1, c2]

/-! ## Section 2. Homogeneity in the radius of the box -/

theorem normFrameLip_radius (M Ml r₀ a am R : ℝ) {r s : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    normFrameLip M Ml r₀ a am R (r / s) = s * normFrameLip M Ml r₀ a am R r := by
  have h : ∀ x : ℝ, x / (2 * (r / s)) = s * (x / (2 * r)) := fun x ↦ div_two_mul_div x hs hr
  unfold normFrameLip
  simp only [h]
  ring

theorem normSecondLip_radius (M Ml r₀ a am a₂ R : ℝ) {r s : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    normSecondLip M Ml r₀ a am a₂ R (r / s) = s * normSecondLip M Ml r₀ a am a₂ R r := by
  have h : ∀ x : ℝ, x / (2 * (r / s)) = s * (x / (2 * r)) := fun x ↦ div_two_mul_div x hs hr
  unfold normSecondLip
  simp only [h]
  ring

theorem dialConst_radius (M μ₀ R : ℝ) {r s : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    dialConst M μ₀ R (r / s) = s * dialConst M μ₀ R r := by
  have h : ∀ x : ℝ, x / (2 * (r / s)) = s * (x / (2 * r)) := fun x ↦ div_two_mul_div x hs hr
  unfold dialConst
  simp only [h]
  ring

theorem dialFrameConst_radius (M b μ₀ R : ℝ) {r s : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    dialFrameConst M b μ₀ R (r / s) = s * dialFrameConst M b μ₀ R r := by
  have h : ∀ x : ℝ, x / (2 * (r / s)) = s * (x / (2 * r)) := fun x ↦ div_two_mul_div x hs hr
  unfold dialFrameConst
  simp only [h]
  ring

/-! ## Section 3. The side of the potential -/

/-- The Lipschitz constant of the change of the term of the normaliser does not grow when the
    sharpness is multiplied by `s ^ 2` and the ray parameter by `s`, at a fixed radius. -/
theorem normFrameLip_coupling_le {M r₀ a am R r s : ℝ} (Ml : ℝ) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (ha : 0 < a) (ham : 0 ≤ am) (hR : 0 < R) (hr : 0 < r) (hs : 1 ≤ s) :
    normFrameLip M Ml r₀ (a * s ^ 2) am (R * s) r ≤ normFrameLip M Ml r₀ a am R r := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hp := peakLip_nonneg
  have hq := peakMix_nonneg
  have e : 2 * (a * s ^ 2) * (2 * (4 * M * am / r₀) / (R * s) ^ 2 / (2 * r)) =
      2 * a * (2 * (4 * M * am / r₀) / R ^ 2 / (2 * r)) := by
    field_simp
  unfold normFrameLip
  rw [e]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (inv_mul_sq_le ha hs) ?_)
  positivity

theorem normFrameSup_coupling_le {M r₀ a am ρ s : ℝ} (Ml : ℝ) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (ha : 0 < a) (ham : 0 ≤ am) (hρ : 0 < ρ) (hs : 1 ≤ s) :
    normFrameSup M Ml r₀ (a * s ^ 2) am (ρ * s) ≤ normFrameSup M Ml r₀ a am ρ := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hp := peakLip_nonneg
  have e : 2 * (a * s ^ 2) * (2 * (4 * M * am / r₀) / (ρ * s) ^ 2) =
      2 * a * (2 * (4 * M * am / r₀) / ρ ^ 2) := by
    field_simp
  unfold normFrameSup
  rw [e]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (inv_mul_sq_le ha hs) ?_)
  positivity

theorem normSecondLip_coupling_le {M r₀ a am a₂ R r s : ℝ} (Ml : ℝ) (hM : 0 ≤ M)
    (hr₀ : 0 < r₀) (ha : 0 < a) (ham : 0 ≤ am) (ha₂ : 0 ≤ a₂) (hR : 0 < R) (hr : 0 < r)
    (hs : 1 ≤ s) :
    normSecondLip M Ml r₀ (a * s ^ 2) am a₂ (R * s) r ≤ normSecondLip M Ml r₀ a am a₂ R r := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  have e : 2 * (a * s ^ 2) *
        (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) / (R * s) ^ 2 / (2 * r)) =
      2 * a * (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) / R ^ 2 / (2 * r)) := by
    field_simp
  unfold normSecondLip
  rw [e]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (inv_mul_sq_le ha hs) ?_)
  positivity

/-- **The Lipschitz constant of the change of the term of the normaliser in the dial** is at
    most `s` times the constant at the coupling one. -/
theorem normFrameLip_dial_le {M r₀ a am R r s : ℝ} (Ml : ℝ) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (ha : 0 < a) (ham : 0 ≤ am) (hR : 0 < R) (hr : 0 < r) (hs : 1 ≤ s) :
    normFrameLip M Ml r₀ (a * s ^ 2) am (R * s) (r / s) ≤
      s * normFrameLip M Ml r₀ a am R r := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  rw [normFrameLip_radius M Ml r₀ (a * s ^ 2) am (R * s) hs0.ne' hr.ne']
  exact mul_le_mul_of_nonneg_left (normFrameLip_coupling_le Ml hM hr₀ ha ham hR hr hs) hs0.le

theorem normSecondLip_dial_le {M r₀ a am a₂ R r s : ℝ} (Ml : ℝ) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (ha : 0 < a) (ham : 0 ≤ am) (ha₂ : 0 ≤ a₂) (hR : 0 < R) (hr : 0 < r) (hs : 1 ≤ s) :
    normSecondLip M Ml r₀ (a * s ^ 2) am a₂ (R * s) (r / s) ≤
      s * normSecondLip M Ml r₀ a am a₂ R r := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  rw [normSecondLip_radius M Ml r₀ (a * s ^ 2) am a₂ (R * s) hs0.ne' hr.ne']
  exact mul_le_mul_of_nonneg_left
    (normSecondLip_coupling_le Ml hM hr₀ ha ham ha₂ hR hr hs) hs0.le

theorem stepUP_dial (Pd bP : ℝ) {β c ρ s : ℝ} (hβ : β = s ^ 2) (hc : 0 < c) (hρ : 0 < ρ)
    (hs : 0 < s) : stepUP Pd β bP (c * s) (ρ / s) = s * stepUP Pd 1 bP c ρ := by
  subst hβ
  unfold stepUP
  field_simp

theorem stepBP_dial (Pd bP : ℝ) {β c s : ℝ} (hβ : β = s ^ 2) (hc : 0 < c) (hs : 0 < s) :
    stepBP Pd β bP (c * s) = stepBP Pd 1 bP c := by
  subst hβ
  unfold stepBP
  field_simp

theorem stepU2P_dial (Pd bP b₂P : ℝ) {β c ρ s : ℝ} (hβ : β = s ^ 2) (hc : 0 < c)
    (hρ : 0 < ρ) (hs : 0 < s) :
    stepU2P Pd β bP b₂P (c * s) (ρ / s) = s * stepU2P Pd 1 bP b₂P c ρ := by
  subst hβ
  unfold stepU2P
  field_simp

/-- **THE LIPSCHITZ CONSTANT OF THE CHANGE OF THE TERM OF A COARSE LINK OF THE POTENTIAL IN THE
    DIAL** is at most `s` times the constant at the coupling one. -/
theorem stepUL_dial_le {M r₀ ak bL c ρ s β : ℝ} (Ml Lb A pd e₁ : ℝ) (hβ : β = s ^ 2)
    (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hak : 0 < ak) (hbL : 0 ≤ bL) (hc : 0 < c) (hρ : 0 < ρ)
    (hs : 1 ≤ s) :
    stepUL M Ml r₀ Lb A pd β (ak * β) bL e₁ (c * s) (ρ / s) ≤
      s * stepUL M Ml r₀ Lb A pd 1 ak bL e₁ c ρ := by
  subst hβ
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have e : s ^ 2 * ((2 * (8 * Lb * bL) / (c * s) ^ 2 + 2 * (A * (pd * e₁)) / (c * s) ^ 2) /
        (2 * (ρ / s))) =
      s * (1 * ((2 * (8 * Lb * bL) / c ^ 2 + 2 * (A * (pd * e₁)) / c ^ 2) / (2 * ρ))) := by
    field_simp
  have hN := normFrameLip_dial_le Ml hM hr₀ hak hbL hc hρ hs
  unfold stepUL
  linarith only [hN, e]

theorem stepBL_dial_le {M r₀ ak bL c s β : ℝ} (Ml Lb A pd e₁ : ℝ) (hβ : β = s ^ 2)
    (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hak : 0 < ak) (hbL : 0 ≤ bL) (hc : 0 < c) (hs : 1 ≤ s) :
    stepBL M Ml r₀ Lb A pd β (ak * β) bL e₁ (c * s) ≤ stepBL M Ml r₀ Lb A pd 1 ak bL e₁ c := by
  subst hβ
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have e : s ^ 2 * (2 * (8 * Lb * bL) / (c * s) ^ 2 + 2 * (A * (pd * e₁)) / (c * s) ^ 2) =
      1 * (2 * (8 * Lb * bL) / c ^ 2 + 2 * (A * (pd * e₁)) / c ^ 2) := by
    field_simp
  have hN := normFrameSup_coupling_le Ml hM hr₀ hak hbL hc hs
  unfold stepBL
  linarith only [hN, e]

theorem stepU2L_dial_le {M r₀ ak bL b₂L c ρ s β : ℝ} (Ml Lb A pd e₁ e₂ : ℝ) (hβ : β = s ^ 2)
    (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hak : 0 < ak) (hbL : 0 ≤ bL) (hb₂L : 0 ≤ b₂L) (hc : 0 < c)
    (hρ : 0 < ρ) (hs : 1 ≤ s) :
    stepU2L M Ml r₀ Lb A pd β (ak * β) bL b₂L e₁ e₂ (c * s) (ρ / s) ≤
      s * stepU2L M Ml r₀ Lb A pd 1 ak bL b₂L e₁ e₂ c ρ := by
  subst hβ
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have e : s ^ 2 * ((2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) / (c * s) ^ 2 +
        2 * (2 * (8 * (A * (pd * e₁)) * bL) / (c * s) ^ 2) +
        2 * (A * (pd * e₂)) / (c * s) ^ 2) / (2 * (ρ / s))) =
      s * (1 * ((2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) / c ^ 2 +
        2 * (2 * (8 * (A * (pd * e₁)) * bL) / c ^ 2) + 2 * (A * (pd * e₂)) / c ^ 2) /
          (2 * ρ))) := by
    field_simp
  have hN := normSecondLip_dial_le Ml hM hr₀ hak hbL hb₂L hc hρ hs
  unfold stepU2L
  linarith only [hN, e]

/-! ## Section 4. The side of the defect -/

theorem dialConst_anti {M μ₀ R R' r : ℝ} (hM : 0 ≤ M) (hμ₀ : 1 ≤ μ₀) (hR : 0 < R)
    (hRR' : R ≤ R') (hr : 0 < r) : dialConst M μ₀ R' r ≤ dialConst M μ₀ R r := by
  obtain ⟨h1, h2, -, -, -⟩ := slope_spec
  obtain ⟨-, d2, -, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  have hR' : 0 < R' := lt_of_lt_of_le hR hRR'
  unfold dialConst
  gcongr

theorem dialFrameConst_anti {M b μ₀ R R' r : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hμ₀ : 1 ≤ μ₀)
    (hR : 0 < R) (hRR' : R ≤ R') (hr : 0 < r) :
    dialFrameConst M b μ₀ R' r ≤ dialFrameConst M b μ₀ R r := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨-, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  have hR' : 0 < R' := lt_of_lt_of_le hR hRR'
  unfold dialFrameConst
  gcongr

theorem dialSecondConst_anti {M b b₂ μ₀ R R' : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (hμ₀ : 1 ≤ μ₀) (hR : 0 < R) (hRR' : R ≤ R') :
    dialSecondConst M b b₂ μ₀ R' ≤ dialSecondConst M b b₂ μ₀ R := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨-, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  have hR' : 0 < R' := lt_of_lt_of_le hR hRR'
  unfold dialSecondConst
  gcongr

theorem dialConst_nonneg {M μ₀ R r : ℝ} (hM : 0 ≤ M) (hμ₀ : 1 ≤ μ₀) (hR : 0 < R)
    (hr : 0 < r) : 0 ≤ dialConst M μ₀ R r := by
  obtain ⟨h1, h2, -, -, -⟩ := slope_spec
  obtain ⟨-, d2, -, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  unfold dialConst
  positivity

theorem dialFrameConst_nonneg {M b μ₀ R r : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hμ₀ : 1 ≤ μ₀)
    (hR : 0 < R) (hr : 0 < r) : 0 ≤ dialFrameConst M b μ₀ R r := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨-, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  unfold dialFrameConst
  positivity

theorem dialSecondConst_nonneg {M b b₂ μ₀ R : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (hμ₀ : 1 ≤ μ₀) (hR : 0 < R) : 0 ≤ dialSecondConst M b b₂ μ₀ R := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  obtain ⟨-, d2, d3, -, -⟩ := dial_spec
  have hd : 0 ≤ μ₀ - 1 := by linarith only [hμ₀]
  unfold dialSecondConst
  positivity

/-- **The constant of the bracket of the normaliser at one frame, in the dial**, is at most
    twice the constant at the dial one. -/
theorem bracketLip_dial_le {M Ml ak μ₀ c ρ s σ : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hak : 0 < ak) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c) (hρ : 0 < ρ) (hσ : 1 ≤ σ) (hσs : σ ≤ s)
    (hs2 : s ≤ 2 * σ) :
    bracketLip M Ml (ak * σ ^ 2) μ₀ (c * s) (ρ / s) ≤ 2 * bracketLip M Ml ak μ₀ c ρ := by
  have hs1 : 1 ≤ s := hσ.trans hσs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hD : dialConst M μ₀ (c * s) (ρ / s) ≤ s * dialConst M μ₀ c ρ := by
    rw [dialConst_radius M μ₀ (c * s) hs0.ne' hρ.ne']
    exact mul_le_mul_of_nonneg_left
      (dialConst_anti hM hμ₀ hc (le_mul_of_one_le_right hc.le hs1) hρ) hs0.le
  unfold bracketLip
  exact three_term_dial hak hσ hσs hs2 hc hρ (by positivity) (by positivity)
    (dialConst_nonneg hM hμ₀ hc hρ) hD

/-- **The constant of the change of the bracket between two frames, in the dial**, is at most
    twice the constant at the dial one. -/
theorem bracketFrameLip_dial_le {M Ml r₀ ak am μ₀ c ρ s σ : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 < r₀) (hak : 0 < ak) (ham : 0 ≤ am) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c) (hρ : 0 < ρ)
    (hσ : 1 ≤ σ) (hσs : σ ≤ s) (hs2 : s ≤ 2 * σ) :
    bracketFrameLip M Ml r₀ (ak * σ ^ 2) am μ₀ (c * s) (ρ / s) ≤
      2 * bracketFrameLip M Ml r₀ ak am μ₀ c ρ := by
  have hs1 : 1 ≤ s := hσ.trans hσs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hb : 0 ≤ 4 * M * am / r₀ := by positivity
  have hD : dialFrameConst M (4 * M * am / r₀) μ₀ (c * s) (ρ / s) ≤
      s * dialFrameConst M (4 * M * am / r₀) μ₀ c ρ := by
    rw [dialFrameConst_radius M (4 * M * am / r₀) μ₀ (c * s) hs0.ne' hρ.ne']
    exact mul_le_mul_of_nonneg_left
      (dialFrameConst_anti hM hb hμ₀ hc (le_mul_of_one_le_right hc.le hs1) hρ) hs0.le
  unfold bracketFrameLip
  exact three_term_dial hak hσ hσs hs2 hc hρ (by positivity) (by positivity)
    (dialFrameConst_nonneg hM hb hμ₀ hc hρ) hD

/-- **The constant of the second difference of the bracket over three frames, in the dial**,
    is at most `1 / σ` times the constant at the dial one. -/
theorem bracketSecondSup_dial_le {M Ml r₀ ak am a₂ μ₀ c s σ : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hr₀ : 0 < r₀) (hak : 0 < ak) (ham : 0 ≤ am) (ha₂ : 0 ≤ a₂) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c)
    (hσ : 1 ≤ σ) (hσs : σ ≤ s) :
    bracketSecondSup M Ml r₀ (ak * σ ^ 2) am a₂ μ₀ (c * s) ≤
      σ⁻¹ * bracketSecondSup M Ml r₀ ak am a₂ μ₀ c := by
  have hs1 : 1 ≤ s := hσ.trans hσs
  have hb : 0 ≤ 4 * M * am / r₀ := by positivity
  have hB : 0 ≤ 4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2 := by positivity
  unfold bracketSecondSup
  exact three_term_dial_second hak hσ hσs hc (by positivity) (by positivity)
    (dialSecondConst_nonneg hM hb hB hμ₀ hc)
    (dialSecondConst_anti hM hb hB hμ₀ hc (le_mul_of_one_le_right hc.le hs1))

theorem stepGP_dial_le {T κ μ μ₀ c ρ s σ : ℝ} (hκ : κ = σ ^ 2) (hT : 0 ≤ T) (hμ : 1 ≤ μ)
    (hc : 0 < c) (hρ : 0 < ρ) (hσ0 : 0 < σ) (hσs : σ ≤ s) :
    stepGP T κ μ μ₀ (c * s) (ρ / s) ≤ (μ - 1) * (2 * T * μ₀ ^ 2 / c ^ 3 / (2 * ρ)) := by
  subst hκ
  have e : stepGP T (σ ^ 2) μ μ₀ (c * s) (ρ / s) =
      (μ - 1) * (σ ^ 2 * (2 * T * μ₀ ^ 2 / (c * s) ^ 3 / (2 * (ρ / s)))) := by
    unfold stepGP
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (kappa_term_dial (by positivity) hc hρ hσ0 hσs)
    (sub_nonneg.mpr hμ)

theorem stepGL_dial_le {M Ml Lb ak κ μ μ₀ c ρ s σ : ℝ} (hκ : κ = σ ^ 2) (hM : 0 ≤ M)
    (hMl : 0 ≤ Ml) (hLb : 0 ≤ Lb) (hak : 0 < ak) (hμ : 1 ≤ μ) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c)
    (hρ : 0 < ρ) (hσ : 1 ≤ σ) (hσs : σ ≤ s) (hs2 : s ≤ 2 * σ) :
    stepGL M Ml Lb (ak * κ) κ μ μ₀ (c * s) (ρ / s) ≤
      (μ - 1) * (2 * bracketLip M Ml ak μ₀ c ρ + 2 * Lb * μ₀ ^ 2 / c ^ 3 / (2 * ρ)) := by
  subst hκ
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have e : stepGL M Ml Lb (ak * σ ^ 2) (σ ^ 2) μ μ₀ (c * s) (ρ / s) =
      (μ - 1) * (bracketLip M Ml (ak * σ ^ 2) μ₀ (c * s) (ρ / s) +
        σ ^ 2 * (2 * Lb * μ₀ ^ 2 / (c * s) ^ 3 / (2 * (ρ / s)))) := by
    unfold stepGL
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (bracketLip_dial_le hM hMl hak hμ₀ hc hρ hσ hσs hs2)
      (kappa_term_dial (by positivity) hc hρ hσ0 hσs)) (sub_nonneg.mpr hμ)

theorem stepGJ_dial_le {J m μ μ₀ ρ s : ℝ} (hJ : 0 ≤ J) (hm : 0 ≤ m) (hμ : 1 ≤ μ)
    (hμ₀ : 1 ≤ μ₀) (hρ : 0 < ρ) (hs : 1 ≤ s) :
    stepGJ J m μ μ₀ (ρ / s) ≤ (μ - 1) * (J * ((μ₀ + 3) * (m * ρ))) := by
  have hμ₀3 : 0 ≤ μ₀ + 3 := by linarith only [hμ₀]
  have h : ρ / s ≤ ρ := div_le_self hρ.le hs
  unfold stepGJ
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hm) hμ₀3) hJ) (sub_nonneg.mpr hμ)

theorem stepDP_dial_le {Pd κ μ μ₀ bP c ρ s σ : ℝ} (hκ : κ = σ ^ 2) (hPd : 0 ≤ Pd)
    (hbP : 0 ≤ bP) (hμ : 1 ≤ μ) (hc : 0 < c) (hρ : 0 < ρ) (hσ0 : 0 < σ) (hσs : σ ≤ s) :
    stepDP Pd κ μ μ₀ bP (c * s) (ρ / s) ≤
      (μ - 1) * (2 * (8 * Pd * bP) * μ₀ ^ 2 / c ^ 3 / (2 * ρ)) := by
  subst hκ
  have e : stepDP Pd (σ ^ 2) μ μ₀ bP (c * s) (ρ / s) =
      (μ - 1) * (σ ^ 2 * (2 * (8 * Pd * bP) * μ₀ ^ 2 / (c * s) ^ 3 / (2 * (ρ / s)))) := by
    unfold stepDP
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (kappa_term_dial (by positivity) hc hρ hσ0 hσs)
    (sub_nonneg.mpr hμ)

theorem stepDL_dial_le {M Ml r₀ Lb A pd ak κ μ μ₀ bL e₁ c ρ s σ : ℝ} (hκ : κ = σ ^ 2)
    (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd)
    (hak : 0 < ak) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hμ : 1 ≤ μ) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c)
    (hρ : 0 < ρ) (hσ : 1 ≤ σ) (hσs : σ ≤ s) (hs2 : s ≤ 2 * σ) :
    stepDL M Ml r₀ Lb A pd (ak * κ) κ μ μ₀ bL e₁ (c * s) (ρ / s) ≤
      (μ - 1) * (2 * bracketFrameLip M Ml r₀ ak bL μ₀ c ρ +
        (2 * (8 * Lb * bL) * μ₀ ^ 2 + 2 * (A * (pd * e₁)) * μ₀ ^ 2) / c ^ 3 / (2 * ρ)) := by
  subst hκ
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have e : stepDL M Ml r₀ Lb A pd (ak * σ ^ 2) (σ ^ 2) μ μ₀ bL e₁ (c * s) (ρ / s) =
      (μ - 1) * (bracketFrameLip M Ml r₀ (ak * σ ^ 2) bL μ₀ (c * s) (ρ / s) +
        σ ^ 2 * ((2 * (8 * Lb * bL) * μ₀ ^ 2 + 2 * (A * (pd * e₁)) * μ₀ ^ 2) / (c * s) ^ 3 /
          (2 * (ρ / s)))) := by
    unfold stepDL
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (bracketFrameLip_dial_le hM hMl hr₀ hak hbL hμ₀ hc hρ hσ hσs hs2)
      (kappa_term_dial (by positivity) hc hρ hσ0 hσs)) (sub_nonneg.mpr hμ)

theorem stepMP_dial_le {Pd κ μ μ₀ bP b₂P c s σ : ℝ} (hκ : κ = σ ^ 2) (hPd : 0 ≤ Pd)
    (hb₂P : 0 ≤ b₂P) (hμ : 1 ≤ μ) (hc : 0 < c) (hσ0 : 0 < σ) (hσs : σ ≤ s) :
    stepMP Pd κ μ μ₀ bP b₂P (c * s) ≤
      (μ - 1) * (σ⁻¹ * (2 * (8 * Pd * b₂P + 256 * Pd * bP ^ 2) * μ₀ ^ 2 / c ^ 3)) := by
  subst hκ
  have e : stepMP Pd (σ ^ 2) μ μ₀ bP b₂P (c * s) =
      (μ - 1) * (σ ^ 2 * (2 * (8 * Pd * b₂P + 256 * Pd * bP ^ 2) * μ₀ ^ 2 / (c * s) ^ 3)) := by
    unfold stepMP
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (kappa_term_dial_second (by positivity) hc hσ0 hσs)
    (sub_nonneg.mpr hμ)

theorem stepML_dial_le {M Ml r₀ Lb A pd ak κ μ μ₀ bL b₂L e₁ e₂ c s σ : ℝ} (hκ : κ = σ ^ 2)
    (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd)
    (hak : 0 < ak) (hbL : 0 ≤ bL) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hμ : 1 ≤ μ)
    (hμ₀ : 1 ≤ μ₀) (hc : 0 < c) (hσ : 1 ≤ σ) (hσs : σ ≤ s) :
    stepML M Ml r₀ Lb A pd (ak * κ) κ μ μ₀ bL b₂L e₁ e₂ (c * s) ≤
      (μ - 1) * (σ⁻¹ * (bracketSecondSup M Ml r₀ ak bL b₂L μ₀ c +
        (2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) * μ₀ ^ 2 +
          2 * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2) + 2 * (A * (pd * e₂)) * μ₀ ^ 2) /
          c ^ 3)) := by
  subst hκ
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have e : stepML M Ml r₀ Lb A pd (ak * σ ^ 2) (σ ^ 2) μ μ₀ bL b₂L e₁ e₂ (c * s) =
      (μ - 1) * (bracketSecondSup M Ml r₀ (ak * σ ^ 2) bL b₂L μ₀ (c * s) +
        σ ^ 2 * ((2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) * μ₀ ^ 2 +
          2 * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2) + 2 * (A * (pd * e₂)) * μ₀ ^ 2) /
          (c * s) ^ 3)) := by
    unfold stepML
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add (bracketSecondSup_dial_le hM hMl hr₀ hak hbL hb₂L hμ₀ hc hσ hσs)
      (kappa_term_dial_second (by positivity) hc hσ0 hσs)).trans
      (le_of_eq (mul_add _ _ _).symm)) (sub_nonneg.mpr hμ)

/-! ## Section 5. The constants at the dial one, and the eleven bounds of a step -/

/-- The constant of the terms of the defect at one frame, at the dial one. -/
def dialG (T M Ml Lb J m ak μ₀ c ρ : ℝ) : ℝ :=
  2 * T * μ₀ ^ 2 / c ^ 3 / (2 * ρ) +
    (2 * bracketLip M Ml ak μ₀ c ρ + 2 * Lb * μ₀ ^ 2 / c ^ 3 / (2 * ρ)) +
    J * ((μ₀ + 3) * (m * ρ)) + 1

/-- The Lipschitz constant of the changes of the terms of the potential, at the coupling
    one. -/
def dialU (Pd M Ml r₀ Lb A pd ak bP bL e₁ c ρ : ℝ) : ℝ :=
  stepUP Pd 1 bP c ρ + stepUL M Ml r₀ Lb A pd 1 ak bL e₁ c ρ + 1

/-- The Lipschitz constant of the second differences of the terms of the potential, at the
    coupling one. -/
def dialU2 (Pd M Ml r₀ Lb A pd ak bP bL b₂P b₂L e₁ e₂ c ρ : ℝ) : ℝ :=
  stepU2P Pd 1 bP b₂P c ρ + stepU2L M Ml r₀ Lb A pd 1 ak bL b₂L e₁ e₂ c ρ + 1

/-- The supremum of the changes of the terms of the potential, at the coupling one. -/
def dialB (Pd M Ml r₀ Lb A pd ak bP bL e₁ c : ℝ) : ℝ :=
  stepBP Pd 1 bP c + stepBL M Ml r₀ Lb A pd 1 ak bL e₁ c + 1

/-- The constant of the changes of the terms of the defect, at the dial one, summed over the
    shells with the counts `nP`, `nL` and the shell constant `S`. -/
def dialD (Pd M Ml r₀ Lb A pd ak μ₀ bP bL e₁ c ρ nP nL S : ℝ) : ℝ :=
  2 * (8 * Pd * bP) * μ₀ ^ 2 / c ^ 3 / (2 * ρ) * nP * S +
    (2 * bracketFrameLip M Ml r₀ ak bL μ₀ c ρ +
      (2 * (8 * Lb * bL) * μ₀ ^ 2 + 2 * (A * (pd * e₁)) * μ₀ ^ 2) / c ^ 3 / (2 * ρ)) * nL * S +
    1

/-- The constant of the second differences of the terms of the defect, at the dial one,
    summed over the shells. -/
def dialM (Pd M Ml r₀ Lb A pd ak μ₀ bP bL b₂P b₂L e₁ e₂ c nP nL S : ℝ) : ℝ :=
  2 * (8 * Pd * b₂P + 256 * Pd * bP ^ 2) * μ₀ ^ 2 / c ^ 3 * nP * S +
    (bracketSecondSup M Ml r₀ ak bL b₂L μ₀ c +
      (2 * (8 * Lb * b₂L + 256 * Lb * bL ^ 2) * μ₀ ^ 2 +
        2 * (2 * (8 * (A * (pd * e₁)) * bL) * μ₀ ^ 2) + 2 * (A * (pd * e₂)) * μ₀ ^ 2) /
        c ^ 3) * nL * S

theorem bracketLip_nonneg {M Ml ak μ₀ c ρ : ℝ} (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hak : 0 < ak)
    (hμ₀ : 1 ≤ μ₀) (hc : 0 < c) (hρ : 0 < ρ) : 0 ≤ bracketLip M Ml ak μ₀ c ρ := by
  have hD := dialConst_nonneg hM hμ₀ hc hρ
  have hμ₀0 : 0 < μ₀ := lt_of_lt_of_le one_pos hμ₀
  unfold bracketLip
  positivity

theorem dialG_pos {T M Ml Lb J m ak μ₀ c ρ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hMl : 0 ≤ Ml)
    (hLb : 0 ≤ Lb) (hJ : 0 ≤ J) (hm : 0 ≤ m) (hak : 0 < ak) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c)
    (hρ : 0 < ρ) : 0 < dialG T M Ml Lb J m ak μ₀ c ρ := by
  have hB := bracketLip_nonneg hM hMl hak hμ₀ hc hρ
  have hμ₀0 : 0 < μ₀ := lt_of_lt_of_le one_pos hμ₀
  unfold dialG
  positivity

theorem dialU_pos {Pd M Ml r₀ Lb A pd ak bP bL e₁ c ρ : ℝ} (hPd : 0 ≤ Pd) (hM : 0 ≤ M)
    (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd) (hak : 0 < ak)
    (hbP : 0 ≤ bP) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hc : 0 < c) (hρ : 0 < ρ) :
    0 < dialU Pd M Ml r₀ Lb A pd ak bP bL e₁ c ρ := by
  have hp := peakLip_nonneg
  have hq := peakMix_nonneg
  unfold dialU stepUP stepUL normFrameLip
  positivity

theorem dialU2_pos {Pd M Ml r₀ Lb A pd ak bP bL b₂P b₂L e₁ e₂ c ρ : ℝ} (hPd : 0 ≤ Pd)
    (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd)
    (hak : 0 < ak) (hbL : 0 ≤ bL) (hb₂P : 0 ≤ b₂P) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂) (hc : 0 < c) (hρ : 0 < ρ) :
    0 < dialU2 Pd M Ml r₀ Lb A pd ak bP bL b₂P b₂L e₁ e₂ c ρ := by
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  unfold dialU2 stepU2P stepU2L normSecondLip
  positivity

theorem dialB_pos {Pd M Ml r₀ Lb A pd ak bP bL e₁ c : ℝ} (hPd : 0 ≤ Pd) (hM : 0 ≤ M)
    (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd) (hak : 0 < ak)
    (hbP : 0 ≤ bP) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hc : 0 < c) :
    0 < dialB Pd M Ml r₀ Lb A pd ak bP bL e₁ c := by
  have hp := peakLip_nonneg
  unfold dialB stepBP stepBL normFrameSup
  positivity

theorem dialD_pos {Pd M Ml r₀ Lb A pd ak μ₀ bP bL e₁ c ρ nP nL S : ℝ} (hPd : 0 ≤ Pd)
    (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd)
    (hak : 0 < ak) (hμ₀ : 1 ≤ μ₀) (hbP : 0 ≤ bP) (hbL : 0 ≤ bL) (he₁ : 0 ≤ e₁) (hc : 0 < c)
    (hρ : 0 < ρ) (hnP : 0 ≤ nP) (hnL : 0 ≤ nL) (hS : 0 ≤ S) :
    0 < dialD Pd M Ml r₀ Lb A pd ak μ₀ bP bL e₁ c ρ nP nL S := by
  have hb : 0 ≤ 4 * M * bL / r₀ := by positivity
  have hD := dialFrameConst_nonneg hM hb hμ₀ hc hρ
  have hμ₀0 : 0 < μ₀ := lt_of_lt_of_le one_pos hμ₀
  unfold dialD bracketFrameLip
  positivity

/-- **THE ELEVEN BOUNDS OF A STEP IN THE DIAL.** At a dial `κ = σ ^ 2` with `σ ≥ 1`, a
    coupling `β = s ^ 2` with `σ ≤ s ≤ 2 σ`, a dilation `μ ≥ 1`, the ray parameter `c s` and
    the box of the radius `ρ / s`: the constants of a step are bounded by `(μ - 1) dialG`,
    `s dialU`, `dialB`, `s dialU2`, `(μ - 1) dialD` and `(μ - 1) dialM / σ`. -/
theorem step_constants_in_the_dial {T Pd M Ml r₀ Lb A pd J m ak κ β μ μ₀ c ρ s σ bP bL b₂P b₂L
    e₁ e₂ nP nL S : ℝ} (hκ : κ = σ ^ 2) (hβ : β = s ^ 2) (hT : 0 ≤ T) (hPd : 0 ≤ Pd)
    (hM : 0 ≤ M) (hMl : 0 ≤ Ml) (hr₀ : 0 < r₀) (hLb : 0 ≤ Lb) (hA : 0 ≤ A) (hpd : 0 ≤ pd)
    (hJ : 0 ≤ J) (hm : 0 ≤ m) (hak : 0 < ak) (hμ : 1 ≤ μ) (hμ₀ : 1 ≤ μ₀) (hc : 0 < c)
    (hρ : 0 < ρ) (hσ : 1 ≤ σ) (hσs : σ ≤ s) (hs2 : s ≤ 2 * σ) (hbP : 0 ≤ bP) (hbL : 0 ≤ bL)
    (hb₂P : 0 ≤ b₂P) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hnP : 0 ≤ nP)
    (hnL : 0 ≤ nL) (hS : 0 ≤ S) :
    stepGP T κ μ μ₀ (c * s) (ρ / s) ≤ (μ - 1) * dialG T M Ml Lb J m ak μ₀ c ρ ∧
    stepGL M Ml Lb (ak * κ) κ μ μ₀ (c * s) (ρ / s) ≤ (μ - 1) * dialG T M Ml Lb J m ak μ₀ c ρ ∧
    stepGJ J m μ μ₀ (ρ / s) ≤ (μ - 1) * dialG T M Ml Lb J m ak μ₀ c ρ ∧
    stepUP Pd β bP (c * s) (ρ / s) ≤ s * dialU Pd M Ml r₀ Lb A pd ak bP bL e₁ c ρ ∧
    stepUL M Ml r₀ Lb A pd β (ak * β) bL e₁ (c * s) (ρ / s) ≤
      s * dialU Pd M Ml r₀ Lb A pd ak bP bL e₁ c ρ ∧
    stepBP Pd β bP (c * s) ≤ dialB Pd M Ml r₀ Lb A pd ak bP bL e₁ c ∧
    stepBL M Ml r₀ Lb A pd β (ak * β) bL e₁ (c * s) ≤
      dialB Pd M Ml r₀ Lb A pd ak bP bL e₁ c ∧
    stepU2P Pd β bP b₂P (c * s) (ρ / s) ≤
      s * dialU2 Pd M Ml r₀ Lb A pd ak bP bL b₂P b₂L e₁ e₂ c ρ ∧
    stepU2L M Ml r₀ Lb A pd β (ak * β) bL b₂L e₁ e₂ (c * s) (ρ / s) ≤
      s * dialU2 Pd M Ml r₀ Lb A pd ak bP bL b₂P b₂L e₁ e₂ c ρ ∧
    stepDP Pd κ μ μ₀ bP (c * s) (ρ / s) * nP * S +
        stepDL M Ml r₀ Lb A pd (ak * κ) κ μ μ₀ bL e₁ (c * s) (ρ / s) * nL * S ≤
      (μ - 1) * dialD Pd M Ml r₀ Lb A pd ak μ₀ bP bL e₁ c ρ nP nL S ∧
    stepMP Pd κ μ μ₀ bP b₂P (c * s) * nP * S +
        stepML M Ml r₀ Lb A pd (ak * κ) κ μ μ₀ bL b₂L e₁ e₂ (c * s) * nL * S ≤
      (μ - 1) * (σ⁻¹ * dialM Pd M Ml r₀ Lb A pd ak μ₀ bP bL b₂P b₂L e₁ e₂ c nP nL S) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have hs1 : 1 ≤ s := hσ.trans hσs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hμ1 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
  have hμ₀0 : 0 < μ₀ := lt_of_lt_of_le one_pos hμ₀
  have hp := peakLip_nonneg
  have hq := peakMix_nonneg
  obtain ⟨h1, h2, h3, -, -⟩ := slope_spec
  have hBL := bracketLip_nonneg hM hMl hak hμ₀ hc hρ
  -- the side of the defect at one frame
  have g1 := stepGP_dial_le (μ₀ := μ₀) hκ hT hμ hc hρ hσ0 hσs
  have g2 := stepGL_dial_le hκ hM hMl hLb hak hμ hμ₀ hc hρ hσ hσs hs2
  have g3 := stepGJ_dial_le hJ hm hμ hμ₀ hρ hs1
  have p1 : 0 ≤ 2 * T * μ₀ ^ 2 / c ^ 3 / (2 * ρ) := by positivity
  have p2 : 0 ≤ 2 * bracketLip M Ml ak μ₀ c ρ + 2 * Lb * μ₀ ^ 2 / c ^ 3 / (2 * ρ) := by
    positivity
  have p3 : 0 ≤ J * ((μ₀ + 3) * (m * ρ)) := by positivity
  have q1 := mul_nonneg hμ1 p1
  have q2 := mul_nonneg hμ1 p2
  have q3 := mul_nonneg hμ1 p3
  -- the side of the potential
  have u1 := stepUP_dial Pd bP hβ hc hρ hs0
  have u2 := stepUL_dial_le Ml Lb A pd e₁ hβ hM hr₀ hak hbL hc hρ hs1
  have b1 := stepBP_dial Pd bP hβ hc hs0
  have b2 := stepBL_dial_le Ml Lb A pd e₁ hβ hM hr₀ hak hbL hc hs1
  have v1 := stepU2P_dial Pd bP b₂P hβ hc hρ hs0
  have v2 := stepU2L_dial_le Ml Lb A pd e₁ e₂ hβ hM hr₀ hak hbL hb₂L hc hρ hs1
  have w1 : 0 ≤ stepUP Pd 1 bP c ρ := by
    unfold stepUP
    positivity
  have w2 : 0 ≤ stepUL M Ml r₀ Lb A pd 1 ak bL e₁ c ρ := by
    unfold stepUL normFrameLip
    positivity
  have w3 : 0 ≤ stepBP Pd 1 bP c := by
    unfold stepBP
    positivity
  have w4 : 0 ≤ stepBL M Ml r₀ Lb A pd 1 ak bL e₁ c := by
    unfold stepBL normFrameSup
    positivity
  have w5 : 0 ≤ stepU2P Pd 1 bP b₂P c ρ := by
    unfold stepU2P
    positivity
  have w6 : 0 ≤ stepU2L M Ml r₀ Lb A pd 1 ak bL b₂L e₁ e₂ c ρ := by
    unfold stepU2L normSecondLip
    positivity
  have x1 := mul_nonneg hs0.le w1
  have x2 := mul_nonneg hs0.le w2
  have x5 := mul_nonneg hs0.le w5
  have x6 := mul_nonneg hs0.le w6
  -- the changes and the second differences of the defect
  have d1 := stepDP_dial_le (μ₀ := μ₀) hκ hPd hbP hμ hc hρ hσ0 hσs
  have d2 := stepDL_dial_le hκ hM hMl hr₀ hLb hA hpd hak hbL he₁ hμ hμ₀ hc hρ hσ hσs hs2
  have m1 := stepMP_dial_le (μ₀ := μ₀) (bP := bP) hκ hPd hb₂P hμ hc hσ0 hσs
  have m2 := stepML_dial_le hκ hM hMl hr₀ hLb hA hpd hak hbL hb₂L he₁ he₂ hμ hμ₀ hc hσ hσs
  have D1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d1 hnP) hS
  have D2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d2 hnL) hS
  have M1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 hnP) hS
  have M2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 hnL) hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dialG
    linarith only [g1, q2, q3, hμ1]
  · unfold dialG
    linarith only [g2, q1, q3, hμ1]
  · unfold dialG
    linarith only [g3, q1, q2, hμ1]
  · unfold dialU
    linarith only [u1, x2, hs0]
  · unfold dialU
    linarith only [u2, x1, hs0]
  · unfold dialB
    linarith only [b1, w4]
  · unfold dialB
    linarith only [b2, w3]
  · unfold dialU2
    linarith only [v1, x6, hs0]
  · unfold dialU2
    linarith only [v2, x5, hs0]
  · unfold dialD
    linarith only [D1, D2, hμ1]
  · unfold dialM
    linarith only [M1, M2]

/-! ## Section 6. The constant of the step law in the dial -/

/-- **THE CONSTANT OF THE STEP LAW IN THE DIAL.** At a modulus `κs ≥ k s ^ 2`, a cross constant
    `ℓ` with `ℓ / κs ≤ l / k`, and the constants `(μ - 1) G`, `s U`, `s U₂`, `B`, `(μ - 1) D`,
    `(μ - 1) Mc / σ` with `0 < σ ≤ s`: the constant of the step law is at most `(μ - 1) / σ`
    times the constant at the modulus `k`, the cross constant `l` and `G`, `U`, `U₂`, `B`,
    `D`, `Mc`. -/
theorem localStepConst_dial_le {κs ℓ k l θ ϑ G U U₂ B D Mc N N' s σ μ : ℝ} (w P P' : ℕ)
    (hk : 0 < k) (hκs : k * s ^ 2 ≤ κs) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ / κs ≤ l / k) (hθ : 0 < θ)
    (hθ1 : θ < 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hG : 0 ≤ G) (hU : 0 ≤ U) (hU₂ : 0 ≤ U₂)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hN : 0 ≤ N) (hN' : 0 ≤ N') (hσ : 0 < σ) (hσs : σ ≤ s)
    (hμ : 1 ≤ μ) :
    localStepConst κs ℓ θ ϑ ((μ - 1) * G) (s * U) (s * U₂) B ((μ - 1) * D)
        ((μ - 1) * (σ⁻¹ * Mc)) N N' w P P' ≤
      (μ - 1) * (σ⁻¹ * localStepConst k l θ ϑ G U U₂ B D Mc N N' w P P') := by
  have hs0 : 0 < s := lt_of_lt_of_le hσ hσs
  have hks : 0 < k * s ^ 2 := by positivity
  have hκs0 : 0 < κs := lt_of_lt_of_le hks hκs
  have hSθ : 0 ≤ shellConst P θ := zero_le_one.trans (one_le_shellConst P hθ.le hθ1)
  have hS1 : 0 ≤ shellConst (P + P') ϑ := zero_le_one.trans (one_le_shellConst _ hϑ0 hϑ1)
  have hS2 : 0 ≤ shellConst (P + 1 + P') ϑ := zero_le_one.trans (one_le_shellConst _ hϑ0 hϑ1)
  have hS3 : 0 ≤ shellConst P' ϑ := zero_le_one.trans (one_le_shellConst _ hϑ0 hϑ1)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ =
      2 * (G * U₂) * N * N' * shellConst P θ * shellConst (P + P') ϑ +
        2 * (G * (2 * B * U)) * N * shellConst P θ * (N' * shellConst (P + 1 + P') ϑ) ^ 2 +
        2 * (B * N' * shellConst P' ϑ) *
          (2 * (G * U) * N * N' * shellConst P θ * shellConst (P + P') ϑ) := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 2 * (D * (U * N' * shellConst P' ϑ)) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  have hC₅0 : 0 ≤ C₅ := by
    rw [hC₅]
    positivity
  have hA : 1 + (ℓ / κs) ^ 2 ≤ 1 + (l / k) ^ 2 := by
    have h := pow_le_pow_left₀ (div_nonneg hℓ0 hκs0.le) hℓ 2
    linarith only [h]
  have hl0 : 0 ≤ l / k := (div_nonneg hℓ0 hκs0.le).trans hℓ
  have hBk : 1 / κs ≤ 1 / (k * s ^ 2) := one_div_le_one_div_of_le hks hκs
  have hAB : (1 + (ℓ / κs) ^ 2) * (1 / κs) ≤ (1 + (l / k) ^ 2) * (1 / (k * s ^ 2)) :=
    mul_le_mul hA hBk (by positivity) (by positivity)
  have hXs : (1 + (ℓ / κs) ^ 2) / κs / θ ^ (w + 3) * s ≤
      (1 + (l / k) ^ 2) / k / θ ^ (w + 3) * σ⁻¹ := by
    have e1 : (1 + (ℓ / κs) ^ 2) / κs / θ ^ (w + 3) * s =
        (1 + (ℓ / κs) ^ 2) * (1 / κs) * (s / θ ^ (w + 3)) := by ring
    have e2 : (1 + (l / k) ^ 2) * (1 / (k * s ^ 2)) * (s / θ ^ (w + 3)) =
        (1 + (l / k) ^ 2) / k / θ ^ (w + 3) * s⁻¹ := by
      field_simp
    have h1 := mul_le_mul_of_nonneg_right hAB (show 0 ≤ s / θ ^ (w + 3) by positivity)
    have h2 : (1 + (l / k) ^ 2) / k / θ ^ (w + 3) * s⁻¹ ≤
        (1 + (l / k) ^ 2) / k / θ ^ (w + 3) * σ⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hσ hσs) (by positivity)
    rw [e1]
    exact (h1.trans (le_of_eq e2)).trans h2
  have hYs : s / κs ≤ σ⁻¹ / k := by
    have h1 : s / κs ≤ s / (k * s ^ 2) := div_le_div_of_nonneg_left hs0.le hks hκs
    have e : s / (k * s ^ 2) = s⁻¹ / k := by
      field_simp
    have h2 : s⁻¹ / k ≤ σ⁻¹ / k := div_le_div_of_nonneg_right (inv_anti₀ hσ hσs) hk.le
    exact (h1.trans (le_of_eq e)).trans h2
  have eL : localStepConst κs ℓ θ ϑ ((μ - 1) * G) (s * U) (s * U₂) B ((μ - 1) * D)
        ((μ - 1) * (σ⁻¹ * Mc)) N N' w P P' =
      (μ - 1) * ((1 + (ℓ / κs) ^ 2) / κs / θ ^ (w + 3) * s * C₁ + σ⁻¹ * Mc +
        s / κs * C₅) := by
    rw [hC₁, hC₅]
    unfold localStepConst
    ring
  have eR : (μ - 1) * (σ⁻¹ * localStepConst k l θ ϑ G U U₂ B D Mc N N' w P P') =
      (μ - 1) * ((1 + (l / k) ^ 2) / k / θ ^ (w + 3) * σ⁻¹ * C₁ + σ⁻¹ * Mc +
        σ⁻¹ / k * C₅) := by
    rw [hC₁, hC₅]
    unfold localStepConst
    ring
  rw [eL, eR]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hμ)
  have a1 := mul_le_mul_of_nonneg_right hXs hC₁0
  have a2 := mul_le_mul_of_nonneg_right hYs hC₅0
  linarith only [a1, a2]

/-- **The rate of the fading from a bound of the ratio of the cross constant to the
    modulus.** -/
theorem sqrt_ratio_le {ℓ κs q : ℝ} (hℓ : 0 ≤ ℓ) (hκ : 0 < κs) (h : ℓ ≤ q * κs) :
    Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κs ^ 2)) ≤ Real.sqrt (q ^ 2 / (q ^ 2 + 1)) := by
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : ℓ ^ 2 ≤ q ^ 2 * κs ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hℓ h 2
  linarith only [h2]

theorem sqrt_ratio_pos {q : ℝ} (h : 0 < q) : 0 < Real.sqrt (q ^ 2 / (q ^ 2 + 1)) :=
  Real.sqrt_pos.mpr (by positivity)

theorem sqrt_ratio_lt_one (q : ℝ) : Real.sqrt (q ^ 2 / (q ^ 2 + 1)) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith only [sq_nonneg q]

end

end Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D
