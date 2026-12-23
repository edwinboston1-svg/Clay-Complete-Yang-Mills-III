/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D
/-!
# The second difference of the classical levels of a curve of frames is at most the kernel's

Namespace `Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`classicalField`, `classicalChain_eq_classicalField` (the module of the exact frame of the
classical chain at the moved background); `movedBg`, `nonTreeBgToGroupField_movedBg`
(root 2118); `regChartField_zero`, `blockFibreGroupField_zero`; `linkActM`,
`stapledLinkAct_eq_linkActM`, `linkActM_add`, `linkActM_sub`, `abs_pathSum_le`,
`norm_chartWordTrace_pathWordM_le` (root 2176); `frobNorm_oneParam_curve_second_diff_le`
(root 2190); `IsRegionCurve` (root 2255); `FrameCurve` (root 2205) and the proof of
`frameCurve_of_regionCurve` (root 2256).

## What it proves

1. `frameClassical L hNf Λ a_ker W_bg W_out V`: the classical level of a frame, the classical
   field of the coarse field at the background field of the frame (minus Wilson's action,
   minus the link actions, plus `2 a_ker` times the radii of the paths).
   `frameClassical_movedBg_chain`: at the background moved to a point of the chain it is the
   level of the background plus the centred classical part of the chain at the point.
2. `frameActSecondDiff`, `frameClassical_secondDiff_coarse`: at ONE frame the second
   difference of the classical levels of three coarse fields is the second difference of the
   link actions; Wilson's action and the radii do not read the coarse field.
3. `frameClassical_secondDiff_le_linkActs`: THREE FRAMES OF ONE CHART. For three points `x`,
   `xp`, `xm` of the chain and three coarse fields, if the classical chain of the second field
   is at `xp` at most its value at `x` and that of the third is at `xm` at most its value at
   `x`, the second difference of the classical levels of the three frames is at most
   `frameActSecondDiff` at the frame at `x`.
4. `abs_linkActM_zero_le`, `abs_stapledLinkAct_secondDiff_le`: the link action is additive in
   the matrix of the coarse element, with the bound `|a| traceNorm d 2 ^ 10 ‖M‖`.
   `kernelStiffConst L a = |a| traceNorm d 2 ^ 10 4`. `frameActSecondDiff_regionCurve_le`:
   along a curve that moves every link, at ANY frame, `frameActSecondDiff` at the members
   `s`, `s + τ`, `s - τ` is at most `kernelStiffConst L a_ker τ ^ 2` times the sum over the
   active coarse links of the squares of the speeds.
5. `frameCurve_of_regionCurve_points`: the statement of `frameCurve_of_regionCurve` with the
   points of its frames: points `Xc s` of the chain of the background, with coordinates at
   most `r'`, from which the classical chain at `Vc s` grows on the box of the radius `r_sf`,
   and `FrameCurve` for every curve of backgrounds `Bg` with `Bg s` the background moved to
   `Xc s`.
6. `frameCurve_of_regionCurve_kernel`: THE SECOND DIFFERENCE OF THE CLASSICAL LEVELS OF THE
   FRAMES IS AT MOST THE STIFFNESS OF THE KERNEL, AT EVERY CENTRE. There is a curve of
   backgrounds `Bg` that is a `FrameCurve` with the constants of root 2256 and such that for
   every centre `s` and every step `τ > 0` with `|s| + τ ≤ t`:
   `frameClassical (Bg (s + τ)) (Vc (s + τ)) + frameClassical (Bg (s - τ)) (Vc (s - τ)) -
   2 frameClassical (Bg s) (Vc s) ≤ kernelStiffConst L a_ker τ ^ 2 Σ_ℓ |X ℓ| ^ 2`.

## The field it works towards

The classical term of the laws in the dial along a curve of exact frames: the stiffness of
the fibre integral of the stapled step is `κ` times the classical stiffness (the second
difference of the classical levels of the frames at `-t`, `0`, `t`) less the second
difference of the peaks, up to the errors of roots 2226, 2236 and 2240. With 6 the classical
term of those laws is at most `κ kernelStiffConst t ^ 2 Σ_ℓ |X ℓ| ^ 2` along every curve
that moves the links of a region, at every centre: the stiffness of the integrated slice is
at most the kernel's in every direction of the coarse chart, the upper half of part (d1) of
the rung, and the bound of the minimal classical value in the weld of the second difference
of the plaquette sums of the frames with the stiff clause of `ThreeRegimeRungsHyp`
(root 971). The frames are the points of minimum of their own classical chains on one box,
so 3 holds with any other test points in the place of the middle frame: 5 hands them out.

## The constant at the values its hypotheses force

`traceNorm d = 2 sqrt d`. At SU(2): `kernelStiffConst = 8 sqrt 2 * 2 ^ 10 |a_ker|`, about
`1.16 * 10 ^ 4 |a_ker|`; at `a_ker = 1 / (10 ^ 17 * 4)` about `2.9 * 10 ^ -14`. The factor
`2 ^ 10` is the bound of the ten letters of a path on the complex chart; the value of the
second difference of a link action at an aligned frame is of the order `a_ker τ ^ 2 |X| ^ 2`.
No number of shells, no side of the lattice, no coupling and no constant of the frames
enters the bound.

## Domain of the theorems

1 to 4: every compact connected simple group, every region, every frame, every fine field.
5 and 6: groups with `SharpChartConvexity` and the law of the radius (SU(2) has both), under
the hypotheses of `frameCurve_of_regionCurve`.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D

open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
open Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D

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
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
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
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D

open Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
open Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D
open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The classical level of a frame and the frames of one chart -/

/-- **THE CLASSICAL LEVEL OF A FRAME.** The classical field of a coarse field at the background
    field of a frame: minus Wilson's action of the background at the coupling one, minus the
    link actions of the active coarse links at the sharpness `a_ker`, plus `2 a_ker` times the
    radii of their paths. -/
def frameClassical (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G) : ℝ :=
  classicalField L Λ a_ker V (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))

/-- **The classical level of the background moved to a point of the chain** is the classical
    level of the background plus the centred classical part of the chain at the point. -/
theorem frameClassical_movedBg_chain (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
        (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V =
      frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out V +
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z := by
  unfold frameClassical
  rw [nonTreeBgToGroupField_movedBg, classicalChain_eq_classicalField, regChartField_zero]
  ring

/-- **The second difference of the link actions of three coarse fields at one frame**, with the
    sign of the classical level: minus the sum over the active coarse links of the link action
    at the second field plus the link action at the third less twice the link action at the
    first. -/
def frameActSecondDiff (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker : ℝ) (W_bg : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V Vp Vm : Link4D Nc → G) : ℝ :=
  -∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
    (stapledLinkAct (matrixPlaq L) a_ker
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ (carrierOnto L (Vp ℓ)) +
      stapledLinkAct (matrixPlaq L) a_ker
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ (carrierOnto L (Vm ℓ)) -
      2 * stapledLinkAct (matrixPlaq L) a_ker
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ (carrierOnto L (V ℓ)))

/-- **At one frame the second difference of the classical levels of three coarse fields is the
    second difference of the link actions**: Wilson's action and the radii of the paths do not
    read the coarse field. -/
theorem frameClassical_secondDiff_coarse (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V Vp Vm : Link4D Nc → G) :
    frameClassical L hNf Λ a_ker W_bg W_out Vp + frameClassical L hNf Λ a_ker W_bg W_out Vm -
        2 * frameClassical L hNf Λ a_ker W_bg W_out V =
      frameActSecondDiff L hNf Λ a_ker W_bg W_out V Vp Vm := by
  have e : ∀ (f g h k : Link4D Nc → ℝ) (S : Finset (Link4D Nc)) (w : ℝ),
      (w - ∑ ℓ ∈ S, (f ℓ - k ℓ)) + (w - ∑ ℓ ∈ S, (g ℓ - k ℓ)) -
          2 * (w - ∑ ℓ ∈ S, (h ℓ - k ℓ)) =
        -∑ ℓ ∈ S, (f ℓ + g ℓ - 2 * h ℓ) := by
    intro f g h k S w
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold frameClassical classicalField frameActSecondDiff
  exact e _ _ _ _ _ _

/-- **THE SECOND DIFFERENCE OF THE CLASSICAL LEVELS OF THREE FRAMES OF ONE CHART IS AT MOST THE
    SECOND DIFFERENCE OF THE LINK ACTIONS AT THE MIDDLE FRAME.** For three points `x`, `xp`,
    `xm` of the chain of a background and three coarse fields: if the classical chain at the
    second field is at `xp` at most its value at `x`, and the classical chain at the third
    field is at `xm` at most its value at `x`, the classical levels of the frames at `xp`,
    `xm`, `x` with their fields have a second difference at most `frameActSecondDiff` at the
    frame at `x`. -/
theorem frameClassical_secondDiff_le_linkActs (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V Vp Vm : Link4D Nc → G)
    (x xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hp : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vp xp ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vp x)
    (hm : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vm xm ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vm x) :
    frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ xp (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out Vp +
        frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ xm (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out Vm -
        2 * frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V ≤
      frameActSecondDiff L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
        (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
          (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V Vp Vm := by
  have e1 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out Vp xp
  have e2 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out Vm xm
  have e3 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out Vp x
  have e4 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out Vm x
  have hsd := frameClassical_secondDiff_coarse L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
      (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V Vp Vm
  linarith only [e1, e2, e3, e4, hsd, hp, hm]

/-! ## Section 2. The link action in the matrix of the coarse element -/

/-- **The link action with a matrix at the background** is at most
    `|a| traceNorm d 2 ^ 10 ‖M‖`. -/
theorem abs_linkActM_zero_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (U : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (a : ℝ) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    |linkActM L Nc Nf U ℓ a M 0| ≤ |a| * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) := by
  unfold linkActM
  refine HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D.abs_pathSum_le
    a ℓ.2 _ fun η σ ↦ ?_
  have h := chartWordGauge_pathPrefix_le L Nc Nf U ℓ η σ (le_refl (0 : ℝ))
    (0 : Fin (blockFibreDim L Nc Nf) → ℝ) (fun j ↦ by simp)
  rw [mul_zero, mul_zero] at h
  unfold pathRe
  exact (Complex.abs_re_le_norm _).trans
    (norm_chartWordTrace_pathWordM_le L Nc Nf U ℓ η σ M _ (h.trans (by norm_num)))

/-- **The second difference of the link action of a coarse link in its coarse element**, at
    any fine field: at most `|a| traceNorm d 2 ^ 10` times the norm of the second difference
    of the matrices of the elements. -/
theorem abs_stapledLinkAct_secondDiff_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (a : ℝ) (v vp vm : carrierRange L) :
    |stapledLinkAct (matrixPlaq L) a U ℓ vp + stapledLinkAct (matrixPlaq L) a U ℓ vm -
        2 * stapledLinkAct (matrixPlaq L) a U ℓ v| ≤
      |a| * (traceNorm L.repDim * (2 ^ 10 *
        ‖((vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v.1.1) +
          (vm.1.1 - v.1.1)‖)) := by
  have e : ∀ w : carrierRange L, stapledLinkAct (matrixPlaq L) a U ℓ w =
      linkActM L Nc Nf U ℓ a w.1.1 0 := by
    intro w
    have h := stapledLinkAct_eq_linkActM L Nc Nf U ℓ a w 0
    rwa [blockFibreGroupField_zero L hNf] at h
  rw [e vp, e vm, e v]
  have hlin : linkActM L Nc Nf U ℓ a vp.1.1 0 + linkActM L Nc Nf U ℓ a vm.1.1 0 -
      2 * linkActM L Nc Nf U ℓ a v.1.1 0 =
      linkActM L Nc Nf U ℓ a
        (((vp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - v.1.1) + (vm.1.1 - v.1.1)) 0 := by
    rw [linkActM_add, linkActM_sub, linkActM_sub]
    ring
  rw [hlin]
  exact abs_linkActM_zero_le L Nc Nf U ℓ a _

/-- The constant of the stiffness of the kernel: `|a| traceNorm d 2 ^ 10 4`. -/
def kernelStiffConst (L : IsCompactConnectedSimpleLieGroup G) (a : ℝ) : ℝ :=
  |a| * (traceNorm L.repDim * 2 ^ 10 * 4)

/-- **THE SECOND DIFFERENCE OF THE LINK ACTIONS ALONG A CURVE THAT MOVES EVERY LINK**, at any
    frame: at most `kernelStiffConst L a_ker τ ^ 2` times the sum over the active coarse links
    of the squares of the speeds, for `τ E ≤ 1 / 2`, `E` a bound of the speed of every link. -/
theorem frameActSecondDiff_regionCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {v : Link4D Nc → carrierRange L} {X : Link4D Nc → rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsRegionCurve L v X Vc) {E : ℝ}
    (hE : ∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) (s τ : ℝ) (hτ : 0 < τ)
    (hX : τ * E ≤ 1 / 2) :
    frameActSecondDiff L hNf Λ a_ker W_bg W_out (Vc s) (Vc (s + τ)) (Vc (s - τ)) ≤
      kernelStiffConst L a_ker * τ ^ 2 *
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm (X ℓ).1 ^ 2 := by
  unfold frameActSecondDiff
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have h1 := abs_stapledLinkAct_secondDiff_le L hNf
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ a_ker
    (carrierOnto L (Vc s ℓ)) (carrierOnto L (Vc (s + τ) ℓ)) (carrierOnto L (Vc (s - τ) ℓ))
  have h2 := (frobNorm_oneParam_curve_second_diff_le L (v ℓ) (X ℓ) s τ hτ
    ((mul_le_mul_of_nonneg_left (hE ℓ) hτ.le).trans hX)).1
  rw [hc (s + τ) ℓ, hc (s - τ) ℓ, hc s ℓ, ← frobNorm_eq_frob] at h1
  have h3 := (neg_le_abs _).trans h1
  have hk : 0 ≤ |a_ker| * (traceNorm L.repDim * 2 ^ 10) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (traceNorm_nonneg _) (by positivity))
  have h4 := mul_le_mul_of_nonneg_left h2 hk
  unfold kernelStiffConst
  rw [hc (s + τ) ℓ, hc (s - τ) ℓ, hc s ℓ]
  linarith only [h3, h4]

/-! ## Section 3. The curve of exact frames with the points of its frames -/

/-- **THE CURVE OF EXACT FRAMES OF A CURVE THAT MOVES THE LINKS OF A REGION, WITH THE POINTS OF
    ITS FRAMES.** Under the hypotheses of `frameCurve_of_regionCurve` there are points `Xc s` of
    the chain of the background such that for `|s| ≤ t` the coordinates of `Xc s` are at most
    `r'` and the classical chain at `Vc s` grows from `Xc s` on the box of the radius `r_sf`,
    and every curve of backgrounds `Bg` with `Bg s` the background moved to `Xc s` is a
    `FrameCurve` with the constants of `frameCurve_of_regionCurve`. -/
theorem frameCurve_of_regionCurve_points (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t E Ew C₂ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (v : Link4D Nc → carrierRange L) (X : Link4D Nc → rangeTangent L)
        (Vc : ℝ → Link4D Nc → G) (ρ : ℕ),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → 0 ≤ E → (∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) → t * E ≤ 1 / 4 →
        r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        r_align + E * t ≤ r_al →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_s) ≤ radBall L.repDim / 24 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_al ≤ a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc 0 ℓ)).1.1) - 1) ≤ 2 * r_align) →
        IsRegionCurve L v X Vc →
        (∀ ℓ : Link4D Nc, ρ < linkShell z₀ r_in ℓ → frobNorm (X ℓ).1 = 0) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          regionSpeed L z₀ r_in n H X r ≤ Ew →
          2 * linkForceConst L a_ker * Ew * t /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          0 ≤ C₂ →
          regionCurveSecondConst L a_ker E Ew
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r ≤ C₂ →
          ∃ Xc : ℝ → Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ s : ℝ, |s| ≤ t →
              (∀ i, |Xc s i| ≤ r') ∧
              ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
                    a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
                  classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
            ∀ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
              (∀ s : ℝ, Bg s = movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) →
              FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t
                (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))
                (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) r⁻¹
                (8 * linkForceConst L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
                (2 * linkForceConst L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
                (2 * E * r ^ ρ)
                (4 * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
                (C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
                (4 * E ^ 2 * r ^ ρ) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hfr⟩ := frames_of_regionCurve L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hex⟩ := exactFrame_of_classical_minimum_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t E Ew C₂ W_bg W_out
    v X Vc ρ ha_pos ha_max ht0 hEE hEX htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s
    hrad h6sf h6s hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hsupp hzero r hr hδ hEw hr'
    hC₂0 hC₂
  have hE0 : 0 ≤ E := hEE
  have hr0 : 0 < r := by linarith only [hr]
  have hr1 : 1 ≤ r := hr.le
  have hEw0 : 0 ≤ Ew := (regionSpeed_nonneg L z₀ r_in n H X hr0.le).trans hEw
  have hκ : 0 < a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by
    linarith only [hδ]
  have hϑ0 : 0 ≤ r⁻¹ := (inv_pos.mpr hr0).le
  have hral0 : 0 ≤ r_al := le_trans (add_nonneg hralign (mul_nonneg hE0 ht0)) hral
  have hr'0 : 0 ≤ r' :=
    le_trans (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (linkForceConst_nonneg L a_ker)) hEw0) ht0) hκ.le) hr'
  obtain ⟨Xc, hXc⟩ := hfr hNf z₀ r_in n H W_bg W_out v X Vc ha_pos ha_max ht0 hEE hEX htX hr'sf
    hrs_pos hrplaq hralign hral (hrm_sf.trans (min_le_left _ _))
    (hrm_s.trans (min_le_left _ _)) hrad h6sf h6s hcap1 hcol1 hcap2 hcol2 hplaq_col halign0
    hc hzero r hr hδ hEw hr'
  -- the statement for every curve of backgrounds that is the moved background at `Xc`
  have key : ∀ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
      (∀ s : ℝ, Bg s = movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) →
      FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t
        (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))
        (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) r⁻¹
        (8 * linkForceConst L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (2 * linkForceConst L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (2 * E * r ^ ρ)
        (4 * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (4 * E ^ 2 * r ^ ρ) := by
    intro Bg hBg
    refine ⟨fun s hs ↦ ?_, fun s hs p hp ↦ ?_, fun s hs ℓ hℓ η hη σ ↦ ?_,
      fun s τ hτ hsτ ↦ ?_⟩
    · -- the local point of minimum at the frame
      obtain ⟨hXs, hgs, -, -, -, -⟩ := hXc s hs
      have hsX : |s| * E ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_right hs hE0
        linarith only [h, htX]
      have halign_s : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_al := by
        intro ℓ hℓ η hη σ
        have h := regionCurve_aligned_le L hc hEX s hsX ℓ _ (halign0 ℓ hℓ η hη σ)
        have h2 : E * |s| ≤ E * t := mul_le_mul_of_nonneg_left hs hE0
        linarith only [h, h2, hral]
      rw [hBg s]
      exact (hex hNf z₀ r_in n H W_bg W_out (Vc s) (Xc s) ha_pos ha_max hr'0 hr'sf hrs_pos
        hrplaq hral0 (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hcap2
        hcol2 hplaq_col halign_s hXs
        (fun z hz ↦ le_trans (le_add_of_nonneg_right (mul_nonneg
          (div_nonneg (div_nonneg ha_pos.le (by norm_num)) (by norm_num))
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))) (hgs z hz))).2.1
    · -- the collar
      obtain ⟨-, -, -, hcl, -, -⟩ := hXc s hs
      rw [hBg s]
      exact hcl p hp
    · -- the alignment
      obtain ⟨-, -, -, -, hal, -⟩ := hXc s hs
      rw [hBg s]
      exact hal ℓ hℓ η hη σ
    · -- the moves
      have hs : |s| ≤ t := by linarith only [hsτ, hτ]
      have hτt : τ ≤ t := by linarith only [hsτ, abs_nonneg s]
      have hτX : τ * E ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_right hτt hE0
        linarith only [h, htX]
      obtain ⟨-, -, -, -, -, hmv⟩ := hXc s hs
      obtain ⟨dp, dm, e1, e2, hdp, hdm, hsum⟩ := hmv τ hτ hsτ
      -- the bounds of the shells in the format of the gauges
      have hB1 : 0 ≤ 2 * linkForceConst L a_ker * Ew * τ / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (linkForceConst_nonneg L a_ker)) hEw0) hτ.le) hκ.le
      have hB2 : 0 ≤ C₂ * τ ^ 2 / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) :=
        div_nonneg (mul_nonneg hC₂0 (sq_nonneg τ)) hκ.le
      have hnum : 2 * linkForceConst L a_ker * Ew * τ ≤
          2 * linkForceConst L a_ker * Ew * τ := le_refl _
      have hden : ∀ m : ℕ, 0 < (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m := fun m ↦
        mul_pos hκ (pow_pos hr0 m)
      have hdecp : ∀ m ≤ n + 1,
          layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (n + 1 - m) dp ≤
            2 * linkForceConst L a_ker * Ew * τ / (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ m := fun m hm ↦ by
        rw [div_div]
        exact (hdp m hm).trans (div_le_div_of_nonneg_right hnum (hden m).le)
      have hdecm : ∀ m ≤ n + 1,
          layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (n + 1 - m) dm ≤
            2 * linkForceConst L a_ker * Ew * τ / (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ m := fun m hm ↦ by
        rw [div_div]
        exact (hdm m hm).trans (div_le_div_of_nonneg_right hnum (hden m).le)
      have hdec2 : ∀ m ≤ n + 1,
          layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (n + 1 - m) (fun i ↦ dp i + dm i) ≤
            C₂ * τ ^ 2 / (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ m := fun m hm ↦ by
        rw [div_div]
        exact (hsum m hm).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg τ)) (hden m).le)
      have eadd : chainToFull L hNf z₀ r_in (n + 1) H dp +
          chainToFull L hNf z₀ r_in (n + 1) H dm =
          chainToFull L hNf z₀ r_in (n + 1) H (fun i ↦ dp i + dm i) :=
        (chainToFull_add L hNf z₀ r_in (n + 1) H dp dm).symm
      -- the two scalar identities of the bounds
      have sc1 : ∀ (c : ℝ) (k : ℕ),
          c * (2 * linkForceConst L a_ker * Ew * τ / (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ k) =
          τ * (c * (2 * linkForceConst L a_ker * Ew) / (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r⁻¹ ^ k) := fun c k ↦ by
        rw [inv_pow]
        ring
      have sc2 : ∀ (c : ℝ) (k : ℕ), c * (C₂ * τ ^ 2 / (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ k) =
          τ ^ 2 * (c * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r⁻¹ ^ k) := fun c k ↦ by
        rw [inv_pow]
        ring
      -- the changes of the carrier matrices
      have hXb : ∀ ℓ : Link4D Nc,
          frobNorm (X ℓ).1 ≤ E * (r ^ ρ * r⁻¹ ^ linkShell z₀ r_in ℓ) := by
        intro ℓ
        by_cases hℓ : linkShell z₀ r_in ℓ ≤ ρ
        · exact (hEX ℓ).trans (le_mul_of_one_le_right hEE (one_le_pow_mul_inv_pow hr1 hℓ))
        · rw [hsupp ℓ (not_le.mp hℓ)]
          exact mul_nonneg hEE (mul_nonneg (pow_nonneg hr0.le ρ) (pow_nonneg hϑ0 _))
      have hXb2 : ∀ ℓ : Link4D Nc,
          frobNorm (X ℓ).1 ^ 2 ≤ E ^ 2 * (r ^ ρ * r⁻¹ ^ linkShell z₀ r_in ℓ) := by
        intro ℓ
        by_cases hℓ : linkShell z₀ r_in ℓ ≤ ρ
        · exact (pow_le_pow_left₀ (frobNorm_nonneg _) (hEX ℓ) 2).trans
            (le_mul_of_one_le_right (sq_nonneg E) (one_le_pow_mul_inv_pow hr1 hℓ))
        · rw [hsupp ℓ (not_le.mp hℓ), zero_pow two_ne_zero]
          exact mul_nonneg (sq_nonneg E)
            (mul_nonneg (pow_nonneg hr0.le ρ) (pow_nonneg hϑ0 _))
      have hval : ∀ (s' : ℝ) (ℓ : Link4D Nc), |s' - s| = τ →
          ‖((carrierOnto L (Vc s' ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (Vc s ℓ)).1.1‖ ≤
            τ * (2 * E * r ^ ρ * r⁻¹ ^ linkShell z₀ r_in ℓ) := by
        intro s' ℓ hs'
        rw [hc s' ℓ, hc s ℓ, ← frobNorm_eq_frob]
        have h := frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) s s' (by
          rw [hs']
          exact (mul_le_mul_of_nonneg_left (hEX ℓ) hτ.le).trans hτX)
        rw [hs'] at h
        have h2 := mul_le_mul_of_nonneg_left (hXb ℓ) hτ.le
        linarith only [h, h2]
      have habsp : |s + τ - s| = τ := by rw [add_sub_cancel_left, abs_of_pos hτ]
      have habsm : |s - τ - s| = τ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
      refine ⟨chainToFull L hNf z₀ r_in (n + 1) H dp, chainToFull L hNf z₀ r_in (n + 1) H dm,
        ?_, ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, ?_, ?_,
        fun ℓ ↦ hval (s + τ) ℓ habsp, fun ℓ ↦ hval (s - τ) ℓ habsm, fun ℓ ↦ ?_⟩
      · rw [hBg (s + τ), hBg s, ← e1, nonTreeBgToGroupField_movedBg]
        rfl
      · rw [hBg (s - τ), hBg s, ← e2, nonTreeBgToGroupField_movedBg]
        rfl
      · refine (plaqGauge_chainToFull_le L hNf z₀ r_in (n + 1) H dp hB1 hr1 hdecp p).trans
          (le_of_eq ?_)
        rw [sc1 4]
        ring
      · refine (plaqGauge_chainToFull_le L hNf z₀ r_in (n + 1) H dm hB1 hr1 hdecm p).trans
          (le_of_eq ?_)
        rw [sc1 4]
        ring
      · rw [eadd]
        refine (plaqGauge_chainToFull_le L hNf z₀ r_in (n + 1) H _ hB2 hr1 hdec2 p).trans
          (le_of_eq ?_)
        rw [sc2 4]
      · refine (linkGauge_maskChart_chainToFull_le L hNf z₀ r_in (n + 1) H dp hB1 hr1 hdecp
          ℓ).trans (le_of_eq ?_)
        have h := sc1 1 (linkShell z₀ r_in ℓ)
        rw [one_mul, one_mul] at h
        exact h
      · refine (linkGauge_maskChart_chainToFull_le L hNf z₀ r_in (n + 1) H dm hB1 hr1 hdecm
          ℓ).trans (le_of_eq ?_)
        have h := sc1 1 (linkShell z₀ r_in ℓ)
        rw [one_mul, one_mul] at h
        exact h
      · rw [eadd]
        refine (linkGauge_maskChart_chainToFull_le L hNf z₀ r_in (n + 1) H _ hB2 hr1 hdec2
          ℓ).trans (le_of_eq ?_)
        have h := sc2 1 (linkShell z₀ r_in ℓ)
        rw [one_mul, one_mul] at h
        exact h
      · refine (linkGauge_chainToFull_le L hNf z₀ r_in (n + 1) H dp hB1 hr1 hdecp).trans
          (le_of_eq ?_)
        ring
      · refine (linkGauge_chainToFull_le L hNf z₀ r_in (n + 1) H dm hB1 hr1 hdecm).trans
          (le_of_eq ?_)
        ring
      · rw [hc (s + τ) ℓ, hc (s - τ) ℓ, hc s ℓ, ← frobNorm_eq_frob]
        have h := (frobNorm_oneParam_curve_second_diff_le L (v ℓ) (X ℓ) s τ hτ
          ((mul_le_mul_of_nonneg_left (hEX ℓ) hτ.le).trans hτX)).1
        have h3 := mul_le_mul_of_nonneg_left (hXb2 ℓ) (sq_nonneg τ)
        linarith only [h, h3]
  exact ⟨Xc, fun s hs ↦ ⟨(hXc s hs).1, (hXc s hs).2.1⟩, key⟩

/-! ## Section 4. The second difference of the classical levels of the frames of the curve -/

/-- **THE SECOND DIFFERENCE OF THE CLASSICAL LEVELS OF THE FRAMES OF A CURVE THAT MOVES THE LINKS
    OF A REGION IS AT MOST THE STIFFNESS OF THE KERNEL, AT EVERY CENTRE.** Under the hypotheses
    of `frameCurve_of_regionCurve` there is a curve of backgrounds `Bg` that is a `FrameCurve`
    with the same constants and such that for every centre `s` and every step `τ > 0` with
    `|s| + τ ≤ t` the classical levels of the frames at `s + τ`, `s - τ`, `s` have a second
    difference at most `kernelStiffConst L a_ker τ ^ 2` times the sum over the active coarse
    links of the squares of the speeds. -/
theorem frameCurve_of_regionCurve_kernel (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t E Ew C₂ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (v : Link4D Nc → carrierRange L) (X : Link4D Nc → rangeTangent L)
        (Vc : ℝ → Link4D Nc → G) (ρ : ℕ),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → 0 ≤ E → (∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) → t * E ≤ 1 / 4 →
        r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        r_align + E * t ≤ r_al →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_s) ≤ radBall L.repDim / 24 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_al ≤ a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc 0 ℓ)).1.1) - 1) ≤ 2 * r_align) →
        IsRegionCurve L v X Vc →
        (∀ ℓ : Link4D Nc, ρ < linkShell z₀ r_in ℓ → frobNorm (X ℓ).1 = 0) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          regionSpeed L z₀ r_in n H X r ≤ Ew →
          2 * linkForceConst L a_ker * Ew * t /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          0 ≤ C₂ →
          regionCurveSecondConst L a_ker E Ew
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r ≤ C₂ →
          ∃ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
            FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t
              (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))
              (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) r⁻¹
              (8 * linkForceConst L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (2 * linkForceConst L a_ker * Ew / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (2 * E * r ^ ρ)
              (4 * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (4 * E ^ 2 * r ^ ρ) ∧
            ∀ s τ : ℝ, 0 < τ → |s| + τ ≤ t →
              frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg (s + τ)) W_out (Vc (s + τ)) +
                frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg (s - τ)) W_out (Vc (s - τ)) -
                2 * frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                  (Bg s) W_out (Vc s) ≤
                kernelStiffConst L a_ker * τ ^ 2 *
                  ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
                    frobNorm (X ℓ).1 ^ 2 := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hpts⟩ := frameCurve_of_regionCurve_points L hS hlaw
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t E Ew C₂ W_bg W_out
    v X Vc ρ ha_pos ha_max ht0 hEE hEX htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s
    hrad h6sf h6s hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hsupp hzero r hr hδ hEw hr'
    hC₂0 hC₂
  obtain ⟨Xc, hXc, key⟩ := hpts hNf z₀ r_in n H W_bg W_out v X Vc ρ ha_pos ha_max ht0 hEE hEX
    htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s hrad h6sf h6s hcap1 hcol1 hcap2 hcol2
    hplaq_col halign0 hc hsupp hzero r hr hδ hEw hr' hC₂0 hC₂
  refine ⟨fun s ↦ movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
    (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)),
    key _ (fun _ ↦ rfl), ?_⟩
  intro s τ hτ hsτ
  have hs : |s| ≤ t := by linarith only [hτ, hsτ]
  have hsp : |s + τ| ≤ t := by
    have h := abs_add_le s τ
    rw [abs_of_pos hτ] at h
    linarith only [h, hsτ]
  have hsm : |s - τ| ≤ t := by
    have h := abs_sub s τ
    rw [abs_of_pos hτ] at h
    linarith only [h, hsτ]
  have hτt : τ ≤ t := by linarith only [abs_nonneg s, hsτ]
  have hτX : τ * E ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hτt hEE
    linarith only [h, htX]
  obtain ⟨hXs, -⟩ := hXc s hs
  obtain ⟨-, hgp⟩ := hXc (s + τ) hsp
  obtain ⟨-, hgm⟩ := hXc (s - τ) hsm
  have hbox : ∀ i, Xc s i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    abs_le.mp ((hXs i).trans hr'sf.le)
  have hκ0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 := by positivity
  have hp := le_trans (le_add_of_nonneg_right
    (mul_nonneg hκ0 (Finset.sum_nonneg fun i _ ↦ sq_nonneg (Xc s i - Xc (s + τ) i))))
    (hgp (Xc s) hbox)
  have hm := le_trans (le_add_of_nonneg_right
    (mul_nonneg hκ0 (Finset.sum_nonneg fun i _ ↦ sq_nonneg (Xc s i - Xc (s - τ) i))))
    (hgm (Xc s) hbox)
  have main := frameClassical_secondDiff_le_linkActs L hNf z₀ r_in (n + 1) H a_ker W_bg W_out
    (Vc s) (Vc (s + τ)) (Vc (s - τ)) (Xc s) (Xc (s + τ)) (Xc (s - τ)) hp hm
  have hK := frameActSecondDiff_regionCurve_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
    a_ker (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out hc hEX
    s τ hτ hτX
  exact main.trans hK

end

end Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D
