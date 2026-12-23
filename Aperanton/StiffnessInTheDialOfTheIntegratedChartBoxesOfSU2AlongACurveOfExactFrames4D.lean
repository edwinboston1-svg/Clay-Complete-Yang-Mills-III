/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
import Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

/-!
# The stiffness in the dial of the integrated chart boxes of SU(2) along a curve of exact frames

Namespace
`Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The regional chart potential in the dial `regPotentialFam` (root 2116) and its dial form
(`regStapledChartNegLogDensity_eq_dial` of root 2113); the free energies `freeSecondDiffFam`
(root 2057) and `natFreeSecondDiffFam` (root 2066); the closed form of the normaliser of SU(2)
(`su2_log_stapledLinkNorm_gaugeBall` of root 2114, `peak` of root 1520); the law in the dial of
SU(2) along a curve of exact frames (root 2223).

## What it proves

1. `frameLevel`, `offKernelSum`, `regPotentialFam_zero` (every group, every region): THE VALUE OF
   THE REGIONAL CHART POTENTIAL AT THE CENTRE OF THE CHART at the dial `κ` is `κ` times the level
   of the frame (minus Wilson's action of the background at the coupling one, minus the link
   actions of the active coarse links at the sharpness `a_ker`), plus the logarithms of the
   normalisers of the active coarse links at the sharpness `a_ker κ`, minus the logarithms of
   the link kernels of the other coarse links, minus the Jacobian sum at zero.
   `offKernelSum_congr`: the kernels of the coarse links that are not active do not read the
   background inside the region.
2. `linkGauge_zero_real`, `su2_log_stapledLinkNorm_bg`, `su2ClassicalLevel`, `su2PeakSum`,
   `su2_regPotentialFam_zero`: FOR SU(2), at a background whose pair means at the active coarse
   links are at least one, that value is `κ` times the classical level (the level of the frame
   plus `2 a_ker` times the radii of the paths) minus the sum over the active coarse links of
   `peak (a_ker κ radius)`, minus the kernels of the other links, minus the Jacobian sum.
3. `su2ClassicalStiffness`, `su2PeakSecondDiff`, `su2_centre_secondDiff`: the second difference
   over three frames `-t`, `0`, `t` of the values at the centres is `κ` times the second
   difference of the classical levels minus the second difference of the sums of the peaks,
   for coarse fields that agree on the coarse links that are not active.
4. `freeSecondDiffFam_eq_nat_add`, `inv_sqrt_sub_le`, `abs_add_sub_add_le`,
   `abs_add_sub_sub_add_sub_le`, `su2BoxStiffness`.
5. `su2_boxStiffness_in_the_dial`: THE STIFFNESS OF THE INTEGRATED CHART BOXES IN THE DIAL.
   Under the hypotheses of the law in the dial of root 2223 and for coarse fields that agree
   on the coarse links that are not active, there is a number `Gl` with: at every dial
   `κ ≥ κ₀` the second difference of the free energies of the three chart boxes of the radius
   `R / sqrt κ` is `κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl` up to
   `2 su2StepLawConst / sqrt κ`; and between two dials `κ₀ ≤ κ ≤ κ₁` that second difference
   less `κ su2ClassicalStiffness - su2PeakSecondDiff κ` moves by at most
   `su2StepLawConst (κ₁ - κ) / (κ sqrt κ)`.

## The field it works towards

Part (d) of the rung tool for the top rung, in the form of a second difference along a curve
of coarse fields: the free energy of the integrated slice in the coarse chart is the dial
times the classical form plus a remainder, and its slope in the dial is the classical
stiffness up to the order `κ ^ (-3/2)`; the share of a rung (root 2057) and the moment clause
of `CoverSpanningCutSetLayer2AHyp` (root 626) read it.

## Domain of the theorems

Section 1: every compact connected simple group, every region. The other sections: SU(2),
every pair of lattices with `Nf = 2 Nc`; Section 4 and the main theorem: every punctured ring
group and every curve of exact frames.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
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
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D
open Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D
open Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
open Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
open Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
open Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
open Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D
open Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D
open Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D
open Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D

/-! ## Section 0. Real numbers -/

/-- For `0 < κ ≤ κ₁`: `1 / sqrt κ - 1 / sqrt κ₁ ≤ (κ₁ - κ) / (2 κ sqrt κ)`. -/
theorem inv_sqrt_sub_le {κ κ₁ : ℝ} (hκ : 0 < κ) (h : κ ≤ κ₁) :
    1 / Real.sqrt κ - 1 / Real.sqrt κ₁ ≤ (κ₁ - κ) / (2 * (κ * Real.sqrt κ)) := by
  have key : ∀ x y : ℝ, 0 < x → x ≤ y →
      1 / x - 1 / y ≤ (y ^ 2 - x ^ 2) / (2 * (x ^ 2 * x)) := by
    intro x y hx hxy
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    have hd : (0 : ℝ) < 2 * (x ^ 2 * x) := by positivity
    rw [div_sub_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (mul_pos hx hy) hd]
    nlinarith [mul_nonneg (mul_nonneg hx.le (sq_nonneg (y - x)))
      (add_nonneg hy.le (mul_nonneg zero_le_two hx.le))]
  have hx : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have h1 := key (Real.sqrt κ) (Real.sqrt κ₁) hx (Real.sqrt_le_sqrt h)
  rw [Real.sq_sqrt (hκ.le.trans h), Real.sq_sqrt hκ.le] at h1
  exact h1

theorem abs_add_sub_add_le {n c g B : ℝ} (h : |g - n| ≤ B) : |n + c - (c + g)| ≤ B := by
  have e : n + c - (c + g) = -(g - n) := by ring
  rw [e, abs_neg]
  exact h

theorem abs_add_sub_sub_add_sub_le {n₁ n c₁ c B : ℝ} (h : |n₁ - n| ≤ B) :
    |n₁ + c₁ - c₁ - (n + c - c)| ≤ B := by
  have e : n₁ + c₁ - c₁ - (n + c - c) = n₁ - n := by ring
  rw [e]
  exact h

/-- The second difference of the free energies of three families on the box of the radius
    `R / sqrt κ` is `natFreeSecondDiffFam` plus the second difference of the values at the
    centre. -/
theorem freeSecondDiffFam_eq_nat_add {D : ℕ} (R : ℝ) (Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ)
    (κ : ℝ) :
    freeSecondDiffFam D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) Φm Φ₀ Φp κ =
      natFreeSecondDiffFam D R Φm Φ₀ Φp κ + (Φp κ 0 + Φm κ 0 - 2 * Φ₀ κ 0) := by
  unfold natFreeSecondDiffFam
  ring

/-! ## Section 1. The value of the regional chart potential at the centre of the chart -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The level of a frame: minus Wilson's action of the background at the coupling one, minus
    the link actions of the active coarse links at the sharpness `a_ker`. It holds no dial. -/
def frameLevel (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G) : ℝ :=
  -wilsonAction4D (matrixPlaq L) 1 (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) -
    ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledLinkAct (matrixPlaq L) a_ker
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ (carrierOnto L (V ℓ))

/-- The sum of the logarithms of the link kernels, at a sharpness `a`, of the coarse links
    that are not active for the region. -/
def offKernelSum (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G) : ℝ :=
  ∑ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ (carrierOnto L (V ℓ)))

/-- **THE VALUE OF THE REGIONAL CHART POTENTIAL AT THE CENTRE OF THE CHART, AT EVERY DIAL.**
    `κ` times the level of the frame, plus the logarithms of the normalisers of the active
    coarse links at the sharpness `a_ker κ`, minus the logarithms of the link kernels of the
    other coarse links, minus the Jacobian sum at zero. -/
theorem regPotentialFam_zero (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker κ : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G) :
    regPotentialFam L hNf Λ a_ker W_bg W_out V κ 0 =
      κ * frameLevel L hNf Λ a_ker W_bg W_out V +
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * κ)
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ) -
        offKernelSum L hNf Λ (a_ker * κ) W_bg W_out V -
        haarJacobianChartSum L Nc Nf 0 := by
  change regStapledChartNegLogDensity L hNf Λ (a_ker * κ) κ W_bg W_out V 0 = _
  unfold frameLevel offKernelSum
  rw [regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker κ W_bg W_out V 0,
    regChartField_zero L hNf Λ W_bg W_out, embedRegChartVec_zero L hNf Λ]

/-- **The kernels of the coarse links that are not active do not read the background inside
    the region**: at two backgrounds inside the region with one exterior, and two coarse
    fields that agree on the coarse links that are not active, the sums are equal. -/
theorem offKernelSum_congr (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a : ℝ) (W₁ W₂ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V₁ V₂ : Link4D Nc → G)
    (hV : ∀ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, V₁ ℓ = V₂ ℓ) :
    offKernelSum L hNf Λ a W₁ W_out V₁ = offKernelSum L hNf Λ a W₂ W_out V₂ := by
  unfold offKernelSum
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [hV ℓ hℓ]
  exact congrArg Real.log (stapledLinkKer_congr_off_region (carrierRange L) hNf
    (matrixPlaq L) a Λ
    (U₁ := nonTreeBgToGroupField L (patchNonTree hNf Λ W₁ W_out))
    (U₂ := nonTreeBgToGroupField L (patchNonTree hNf Λ W₂ W_out))
    (fun e he ↦ nonTreeBgToGroupField_congr_link L fun hnt ↦ by
      rw [patchNonTree_of_not_mem hNf Λ W₁ W_out ⟨e, hnt⟩ he,
        patchNonTree_of_not_mem hNf Λ W₂ W_out ⟨e, hnt⟩ he])
    (Finset.mem_compl.mp hℓ) (carrierOnto L (V₂ ℓ)))

/-- The gauge of the links at the zero of the chart is zero. -/
theorem linkGauge_zero_real (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    linkGauge L Nc Nf
      (fun i ↦ (((0 : Fin (blockFibreDim L Nc Nf) → ℝ) i : ℝ) : ℂ)) = 0 := by
  have h := linkGauge_real_smul L Nc Nf (le_refl (0 : ℝ))
    (0 : Fin (blockFibreDim L Nc Nf) → ℝ)
  rw [zero_smul, zero_mul] at h
  exact h

end General

/-! ## Section 2. SU(2): the closed form of the value at the centre -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- The closed form of the normaliser of SU(2) at a background whose pair mean at the link is
    at least one: `2 a` times the radius of the paths, minus `peak` at `a` times the radius. -/
theorem su2_log_stapledLinkNorm_bg (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) V_bg ℓ) (a : ℝ) :
    Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) a V_bg ℓ) =
      2 * (a * chartPathRadius su2L Nc Nf V_bg ℓ 0) -
        SU2StapledNormalizer4D.peak (a * chartPathRadius su2L Nc Nf V_bg ℓ 0) := by
  have hbg' : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbg
  have hr : (0 : ℝ) ≤ radBall su2d := by
    rw [radBall_su2]
    norm_num
  have h := su2_log_stapledLinkNorm_gaugeBall Nc Nf V_bg ℓ hbg' 0
    ((le_of_eq (linkGauge_zero_real su2L Nc Nf)).trans hr) a
  rw [blockFibreGroupField_zero su2L hNf] at h
  exact h

/-- The classical level of a frame of SU(2): the level of the frame plus `2 a_ker` times the
    sum over the active coarse links of the radii of their paths at the background. -/
def su2ClassicalLevel (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (V : Link4D Nc → SU2Group) : ℝ :=
  frameLevel su2L hNf Λ a_ker W_bg W_out V +
    2 * a_ker * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      chartPathRadius su2L Nc Nf (nonTreeBgToGroupField su2L (patchNonTree hNf Λ W_bg W_out))
        ℓ 0

/-- The sum over the active coarse links of `peak` at `a_ker κ` times the radius of the paths
    at the background. -/
def su2PeakSum (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker κ : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) : ℝ :=
  ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
    SU2StapledNormalizer4D.peak (a_ker * κ *
      chartPathRadius su2L Nc Nf (nonTreeBgToGroupField su2L (patchNonTree hNf Λ W_bg W_out))
        ℓ 0)

/-- **THE VALUE OF THE CHART POTENTIAL OF SU(2) AT THE CENTRE OF THE CHART, IN CLOSED FORM.**
    At a background whose pair means at the active coarse links are at least one: `κ` times
    the classical level, minus the sum of the peaks, minus the kernels of the coarse links
    that are not active, minus the Jacobian sum at zero. -/
theorem su2_regPotentialFam_zero (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker κ : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (V : Link4D Nc → SU2Group)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      1 ≤ pathPairMean (matrixPlaq su2L)
        (nonTreeBgToGroupField su2L (patchNonTree hNf Λ W_bg W_out)) ℓ) :
    regPotentialFam su2L hNf Λ a_ker W_bg W_out V κ 0 =
      κ * su2ClassicalLevel hNf Λ a_ker W_bg W_out V - su2PeakSum hNf Λ a_ker κ W_bg W_out -
        offKernelSum su2L hNf Λ (a_ker * κ) W_bg W_out V -
        haarJacobianChartSum su2L Nc Nf 0 := by
  have hN : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) (a_ker * κ)
          (nonTreeBgToGroupField su2L (patchNonTree hNf Λ W_bg W_out)) ℓ) =
      κ * (2 * a_ker * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        chartPathRadius su2L Nc Nf
          (nonTreeBgToGroupField su2L (patchNonTree hNf Λ W_bg W_out)) ℓ 0) -
        su2PeakSum hNf Λ a_ker κ W_bg W_out := by
    unfold su2PeakSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [su2_log_stapledLinkNorm_bg hNf _ ℓ (hbg ℓ hℓ) (a_ker * κ)]
    ring
  rw [regPotentialFam_zero, hN]
  unfold su2ClassicalLevel
  ring

/-! ## Section 3. SU(2): the second difference of the values at the centres of three frames -/

/-- The second difference of the classical levels of the frames at `-t`, `0`, `t` of a curve:
    the classical stiffness of the curve. It holds no dial. -/
def su2ClassicalStiffness (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker : ℝ) (Bg : ℝ → NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (Vc : ℝ → Link4D Nc → SU2Group)
    (t : ℝ) : ℝ :=
  su2ClassicalLevel hNf Λ a_ker (Bg t) W_out (Vc t) +
    su2ClassicalLevel hNf Λ a_ker (Bg (-t)) W_out (Vc (-t)) -
    2 * su2ClassicalLevel hNf Λ a_ker (Bg 0) W_out (Vc 0)

/-- The second difference of the sums of the peaks of the frames at `-t`, `0`, `t`. -/
def su2PeakSecondDiff (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker κ : ℝ) (Bg : ℝ → NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (t : ℝ) : ℝ :=
  su2PeakSum hNf Λ a_ker κ (Bg t) W_out + su2PeakSum hNf Λ a_ker κ (Bg (-t)) W_out -
    2 * su2PeakSum hNf Λ a_ker κ (Bg 0) W_out

/-- **THE SECOND DIFFERENCE OF THE VALUES AT THE CENTRES OF THREE FRAMES OF SU(2).** For
    backgrounds whose pair means at the active coarse links are at least one and coarse
    fields that agree on the coarse links that are not active: `κ` times the classical
    stiffness minus the second difference of the sums of the peaks. The kernels of the other
    links and the Jacobian sums leave. -/
theorem su2_centre_secondDiff (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker κ t : ℝ) (Bg : ℝ → NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → SU2Group) (Vc : ℝ → Link4D Nc → SU2Group)
    (hbg : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      1 ≤ pathPairMean (matrixPlaq su2L)
        (nonTreeBgToGroupField su2L (patchNonTree hNf Λ (Bg s) W_out)) ℓ)
    (hoff : ∀ s : ℝ, ∀ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, Vc s ℓ = Vc 0 ℓ) :
    regPotentialFam su2L hNf Λ a_ker (Bg t) W_out (Vc t) κ 0 +
        regPotentialFam su2L hNf Λ a_ker (Bg (-t)) W_out (Vc (-t)) κ 0 -
        2 * regPotentialFam su2L hNf Λ a_ker (Bg 0) W_out (Vc 0) κ 0 =
      κ * su2ClassicalStiffness hNf Λ a_ker Bg W_out Vc t -
        su2PeakSecondDiff hNf Λ a_ker κ Bg W_out t := by
  rw [su2_regPotentialFam_zero hNf Λ a_ker κ (Bg t) W_out (Vc t)
      (hbg t (Or.inr (Or.inr rfl))),
    su2_regPotentialFam_zero hNf Λ a_ker κ (Bg (-t)) W_out (Vc (-t)) (hbg (-t) (Or.inl rfl)),
    su2_regPotentialFam_zero hNf Λ a_ker κ (Bg 0) W_out (Vc 0) (hbg 0 (Or.inr (Or.inl rfl))),
    offKernelSum_congr su2L hNf Λ (a_ker * κ) (Bg t) (Bg 0) W_out (Vc t) (Vc 0) (hoff t),
    offKernelSum_congr su2L hNf Λ (a_ker * κ) (Bg (-t)) (Bg 0) W_out (Vc (-t)) (Vc 0)
      (hoff (-t))]
  unfold su2ClassicalStiffness su2PeakSecondDiff
  ring

/-! ## Section 4. SU(2): the stiffness of the integrated chart boxes in the dial -/

/-- The second difference of the free energies of the chart boxes of the three frames at
    `-t`, `0`, `t` of a curve, at the dial `κ`, on the boxes of the radius `R / sqrt κ`. -/
def su2BoxStiffness (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (a_ker R t : ℝ)
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group) (κ : ℝ) : ℝ :=
  freeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H))
    (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
    (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg (-t)) W_out
      (Vc (-t)))
    (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg 0) W_out (Vc 0))
    (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg t) W_out (Vc t)) κ

end SU2

section SU2Main

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

set_option maxHeartbeats 800000 in
-- The statement of the law in the dial of root 2223 is unified with the hypotheses of this
-- statement; the elaboration exceeds the default limit.
/-- **THE STIFFNESS OF THE INTEGRATED CHART BOXES OF SU(2) IN THE DIAL.** There is one
    `r_0 > 0`, below the radius of the Haar chart and at most `1 / 100`, such that for every
    pair of lattices, every punctured ring group and every curve of exact frames with moves of
    the first order, under the hypotheses of the law in the dial on the curve, the gauges of
    the moves, the box and the collar, and for coarse fields that agree on the coarse links
    that are not active: there is a number `Gl` such that at every dial `κ ≥ κ₀` the second
    difference `su2BoxStiffness` of the free energies of the three chart boxes of the radius
    `R / sqrt κ` is `κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl` up to
    `2 su2StepLawConst / sqrt κ`, and between two dials `κ₀ ≤ κ ≤ κ₁` the difference
    `su2BoxStiffness - (κ su2ClassicalStiffness - su2PeakSecondDiff κ)` moves by at most
    `su2StepLawConst (κ₁ - κ) / (κ sqrt κ)`. -/
theorem su2_boxStiffness_in_the_dial :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 0 < R →
        0 ≤ t → 0 ≤ rp → 0 ≤ ra → 0 < ϑ → ϑ < 1 →
        0 < bP → 0 < bL → 0 < b₂P → 0 < b₂L → 0 ≤ e₁ → 0 ≤ e₂ →
        16 * (t * bP) ≤ 1 → 8 * (t ^ 2 * b₂P) ≤ 1 →
        8 * (t * bL) ≤ radBallDbl su2d → 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d →
        8 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 * Real.sqrt κ₀ →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) + rp + ra ≤
          a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) ≤
          cleanCollarPathRadius su2L →
        (∀ s : ℝ, ∀ ℓ ∈ (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))ᶜ,
          Vc s ℓ = Vc 0 ℓ) →
        ∃ Gl : ℝ,
          (∀ κ : ℝ, κ₀ ≤ κ →
            |su2BoxStiffness hNf z₀ r_in M H a_ker R t Bg W_out Vc κ -
                (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in M H) a_ker Bg W_out
                    Vc t -
                  su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ Bg W_out t +
                  Gl)| ≤
              2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ) ∧
          ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ →
            |su2BoxStiffness hNf z₀ r_in M H a_ker R t Bg W_out Vc κ₁ -
                (κ₁ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in M H) a_ker Bg
                    W_out Vc t -
                  su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ₁ Bg W_out t) -
                (su2BoxStiffness hNf z₀ r_in M H a_ker R t Bg W_out Vc κ -
                  (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in M H) a_ker Bg
                      W_out Vc t -
                    su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ Bg W_out
                      t))| ≤
              su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in * (κ₁ - κ) /
                (κ * Real.sqrt κ) := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hmain⟩ := su2_lawInTheDial_of_frameCurve_rate_two
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Bg W_out Vc hF ha0
    ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hbox hc1 hc2
    hc3 hoff
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hra4 : ra ≤ 1 / 4 := by
    have h18 : a_ker / 10 ^ 18 ≤ 1 / 4 :=
      (div_le_div_of_nonneg_right ha1 (by positivity)).trans (by norm_num)
    have hm0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ₀) := by
      positivity
    linarith only [h18, hm0, hc2, hrp]
  have habs3 : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → |s| ≤ t := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [abs_neg, abs_of_nonneg ht]
    · rw [abs_zero]
      exact ht
    · rw [abs_of_nonneg ht]
  obtain ⟨⟨Gl, -, hrate⟩, hcauchy⟩ := hmain hNf z₀ r_in M H Bg W_out Vc hF ha0 ha1 h4 hR ht hrp
    hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hbox hc1 hc2 hc3
  have hA := su2StepLawConst_nonneg (t := t) r_in ha0 hκ₀0 hR hϑ0.le hϑ1 hbP.le hbL.le hb₂P.le
    hb₂L.le he₁ he₂
  have hfree : ∀ κ : ℝ, su2BoxStiffness hNf z₀ r_in M H a_ker R t Bg W_out Vc κ =
      natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg (-t)) W_out
            (Vc (-t)))
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg 0) W_out (Vc 0))
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg t) W_out (Vc t))
          κ +
        (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in M H) a_ker Bg W_out Vc t -
          su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ Bg W_out t) := by
    intro κ
    unfold su2BoxStiffness
    rw [freeSecondDiffFam_eq_nat_add, su2_centre_secondDiff hNf
      (puncturedAnnulus4D z₀ r_in M H) a_ker κ t Bg W_out Vc
      (fun s hs ↦ frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra hra4
        (habs3 s hs)) hoff]
  refine ⟨Gl, fun κ hκ ↦ ?_, fun κ κ₁ hκ hκ₁ ↦ ?_⟩
  · rw [hfree κ]
    exact abs_add_sub_add_le (hrate κ hκ)
  · have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀0 hκ
    have h1 := inv_sqrt_sub_le hκ0 hκ₁
    have e : 2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ -
          2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ₁ =
        2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in *
          (1 / Real.sqrt κ - 1 / Real.sqrt κ₁) := by ring
    have e2 : su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in * (κ₁ - κ) /
          (κ * Real.sqrt κ) =
        2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in *
          ((κ₁ - κ) / (2 * (κ * Real.sqrt κ))) := by ring
    have hslope : 2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ -
          2 * su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in / Real.sqrt κ₁ ≤
        su2StepLawConst a_ker κ₀ R t ϑ bP bL e₁ b₂P b₂L e₂ r_in * (κ₁ - κ) /
          (κ * Real.sqrt κ) := by
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hA)
    rw [hfree κ, hfree κ₁]
    exact abs_add_sub_sub_add_sub_le ((hcauchy κ κ₁ hκ hκ₁).trans hslope)

end SU2Main

end

end Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D
