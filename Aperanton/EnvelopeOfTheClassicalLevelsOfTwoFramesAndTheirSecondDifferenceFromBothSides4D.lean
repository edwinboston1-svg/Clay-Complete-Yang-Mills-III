/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D
/-!
# The envelope of the classical levels of two frames, and their second difference from both sides

Namespace
`Aperanton.EnvelopeOfTheClassicalLevelsOfTwoFramesAndTheirSecondDifferenceFromBothSides4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`frameClassical`, `frameActSecondDiff`, `frameClassical_movedBg_chain`,
`frameClassical_secondDiff_coarse` (root 2264); `classicalChain_sub_eq_linkActM`, `linkActM`,
`abs_linkActM_firstDiff_le` (root 2176); `chainToFull`, `chainToFull_sub`,
`abs_chainToFull_le` (root 2171); `abs_sub_le_layerDist` (root 2127), `layerNorm`, `flatLay`;
`frobNorm_oneParam_curve_sub_le` (root 2190); `IsRegionCurve`, `linkForceConst` (roots 2255,
2247); `FrameCurve` and the proof of `frameCurve_of_regionCurve` (root 2256).

## What it proves

1. `chainActDiff`: minus the sum over the active coarse links of the link action, at the chart
   point of a point of the chain, with the difference of the matrices of two coarse elements.
   `frameClassical_movedBg_sub_coarse`: at ONE frame the classical levels of two coarse
   fields differ by exactly `chainActDiff` at the point of the frame.
2. `frameClassical_envelope`: THE ENVELOPE. For two points `x`, `x'` of the chain and two
   coarse fields `V`, `V'`, each point a point of minimum of the classical chain of its field
   among the two: `chainActDiff V V' x' ≤ level (x', V') - level (x, V) ≤ chainActDiff V V' x`.
3. `abs_chainActDiff_sub_le`: on the box of the radius `r`, `sqrt m r ≤ 1 / 240`, the values
   of `chainActDiff` at two points whose coordinates differ by at most `ρ` differ by at most
   `|a_ker| (120 traceNorm d 2 ^ 10 sqrt m ρ)` times the sum of the norms of the differences of
   the coarse matrices.
4. `frameClassical_secondDiff_two_sided`: THREE FRAMES OF ONE CHART, FROM BOTH SIDES. The
   second difference of the classical levels of the frames at `xp`, `xm`, `x` with their
   fields is at most `frameActSecondDiff` at the frame at `x`, and at least that less
   `|a_ker| (120 traceNorm d 2 ^ 10 sqrt m)` times the sum over the active coarse links of
   `ρp |Vp - V| + ρm |Vm - V|`, `ρp`, `ρm` bounds of the coordinates of `xp - x`, `xm - x`.
5. `frameCurve_of_regionCurve_points_decay`: the statement of root 2256 with the points of
   its frames, their growth, and their size `2 linkForceConst Ew |s| / (κ₂ r ^ m)` on the
   `m`-th shell.
6. `softenConst`, `frameCurve_of_regionCurve_two_sided`: THE SECOND DIFFERENCE OF THE
   CLASSICAL LEVELS OF THE FRAMES OF A CURVE OF A REGION IS THE SECOND DIFFERENCE OF THE LINK
   ACTIONS AT THE MIDDLE FRAME, UP TO THE SOFTENING. There is a curve of backgrounds `Bg`, a
   `FrameCurve` with the constants of root 2256, such that for every `0 < τ ≤ t`:
   `frameActSecondDiff (Bg 0) (Vc 0) (Vc τ) (Vc (-τ)) - softenConst τ ^ 2 Σ_ℓ |X ℓ| ≤
   level τ + level (-τ) - 2 level 0 ≤ frameActSecondDiff (Bg 0) (Vc 0) (Vc τ) (Vc (-τ))`,
   `softenConst = |a_ker| (120 traceNorm d 2 ^ 10 sqrt m) (2 linkForceConst Ew / κ₂) 4`.

## The field it works towards

The classical energy of the weight of a level below the top rung. That weight is the fibre
integral of the level above; by the laws in the dial (roots 2226, 2236, 2240) its logarithm
holds `κ` times the classical level of the frame of the coarse field. The rung statements
`hrung`, `hpos`, `hneg` of root 2215 at a rung below the top read that weight, so their
classical chain is built on the classical level as a function of the coarse field. 2 and 4
are its calculus of the first and of the second order: the level is the lower envelope of the
link actions at the frames, its change between two coarse fields lies between the changes of
the link actions at the two frames, and its second difference along a curve is the kernel's
at the middle frame less a softening of the second order in the step. At the top rung, 6 is
the two-sided form of the classical term of those laws.

## The constant at the values its hypotheses force

`softenConst` holds `2 linkForceConst Ew / κ₂`, the bound of the move of the frame over the
step: at SU(2), `a_ker = 1`, `κ₂ = 1 / (64 * 10 ^ 8)`, `linkForceConst` about
`6.0 * 10 ^ 5`: `softenConst` is about `1.5 * 10 ^ 25 Ew`. The softening itself is at most
the kernel's second difference (the level is a minimum over the fine field); the bound does
not show that. No number of shells, no side of the lattice and no coupling enters.

## Domain of the theorems

1 to 4: every compact connected simple group, every punctured ring group, every frame.
5 and 6: groups with `SharpChartConvexity` and the law of the radius (SU(2) has both), under
the hypotheses of `frameCurve_of_regionCurve`.
-/

set_option autoImplicit false

namespace Aperanton.EnvelopeOfTheClassicalLevelsOfTwoFramesAndTheirSecondDifferenceFromBothSides4D

open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
open Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D
open Aperanton.SecondDifferenceOfTheClassicalLevelsOfACurveOfFramesIsAtMostTheKernels4D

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

/-! ## Section 1. The change of the classical level at one frame under a change of the coarse
field -/

/-- **The change of the link actions at a point of the chain under a change of the coarse
    field**: minus the sum over the active coarse links of the link action, at the chart point
    of the point of the chain, with the difference of the matrices of the two coarse
    elements. -/
def chainActDiff (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) : ℝ :=
  -∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
    linkActM L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
      ℓ a_ker
      ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
      (chainToFull L hNf z₀ r_in n H z)

/-- **AT ONE FRAME THE CLASSICAL LEVELS OF TWO COARSE FIELDS DIFFER BY THE CHANGE OF THE LINK
    ACTIONS**: Wilson's action and the radii of the paths of the frame do not read the coarse
    field. -/
theorem frameClassical_movedBg_sub_coarse (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V' -
        frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V =
      chainActDiff L hNf z₀ r_in n H a_ker W_bg W_out V V' z := by
  have e : ∀ W' : Link4D Nc → G,
      classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out W'
          0 =
        frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out W' := by
    intro W'
    unfold frameClassical
    rw [classicalChart_radiusTerm, regChartField_zero]
  have h := classicalChain_sub_eq_linkActM L hNf z₀ r_in n H a_ker W_bg W_out V V' z
  rw [e V', e V] at h
  rw [frameClassical_movedBg_chain, frameClassical_movedBg_chain]
  unfold chainActDiff
  linarith only [h]

/-- **THE ENVELOPE OF THE CLASSICAL LEVELS OF TWO FRAMES OF ONE CHART.** For two points `x`,
    `x'` of the chain and two coarse fields `V`, `V'`: if the classical chain at `V` is at `x`
    at most its value at `x'`, and the classical chain at `V'` is at `x'` at most its value at
    `x`, the classical level of the frame at `x'` with `V'` less the classical level of the
    frame at `x` with `V` lies between the changes of the link actions at `x'` and at `x`. -/
theorem frameClassical_envelope (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G)
    (x x' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hx : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V x ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V x')
    (hx' : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' x' ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' x) :
    chainActDiff L hNf z₀ r_in n H a_ker W_bg W_out V V' x' ≤
        frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ x' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V' -
          frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V ∧
      frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ x' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V' -
          frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V ≤
        chainActDiff L hNf z₀ r_in n H a_ker W_bg W_out V V' x := by
  have e1 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out V' x'
  have e2 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out V x
  have e3 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out V' x
  have e4 := frameClassical_movedBg_chain L hNf z₀ r_in n H a_ker W_bg W_out V x'
  have a1 := frameClassical_movedBg_sub_coarse L hNf z₀ r_in n H a_ker W_bg W_out V V' x
  have a2 := frameClassical_movedBg_sub_coarse L hNf z₀ r_in n H a_ker W_bg W_out V V' x'
  constructor
  · linarith only [e1, e2, e4, a2, hx]
  · linarith only [e1, e2, e3, a1, hx']

/-- **The change of the link actions at two points of the chain.** On the box of the radius
    `r`, `sqrt m r ≤ 1 / 240`, for two points whose coordinates differ by at most `ρ ≤ r`:
    `|a_ker| (120 traceNorm d 2 ^ 10 sqrt m ρ)` times the sum over the active coarse links of
    the norms of the differences of the matrices of the two coarse elements. -/
theorem abs_chainActDiff_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G)
    (x x' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) {r ρ : ℝ}
    (hr0 : 0 ≤ r) (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240)
    (hx : ∀ i, |x i| ≤ r) (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r) (hd : ∀ i, |x' i - x i| ≤ ρ) :
    |chainActDiff L hNf z₀ r_in n H a_ker W_bg W_out V V' x' -
        chainActDiff L hNf z₀ r_in n H a_ker W_bg W_out V V' x| ≤
      |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
          Real.sqrt (blockFibreLieDim L : ℝ) * ρ) *
        ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
          ‖((carrierOnto L (V' ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (V ℓ)).1.1‖ := by
  unfold chainActDiff
  rw [neg_sub_neg, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  have e : chainToFull L hNf z₀ r_in n H x' =
      chainToFull L hNf z₀ r_in n H x +
        chainToFull L hNf z₀ r_in n H (fun i ↦ x' i - x i) := by
    rw [chainToFull_sub]
    funext j
    simp only [Pi.add_apply]
    ring
  rw [e, abs_sub_comm]
  exact abs_linkActM_firstDiff_le L Nc Nf _ ℓ a_ker _ (chainToFull L hNf z₀ r_in n H x)
    (chainToFull L hNf z₀ r_in n H (fun i ↦ x' i - x i)) hr0 hr
    (abs_chainToFull_le L hNf z₀ r_in n H hr0 x hx)
    (abs_chainToFull_le L hNf z₀ r_in n H hr0 _ (fun i ↦ (hd i).trans hρr)) hρ0
    (abs_chainToFull_le L hNf z₀ r_in n H hρ0 _ hd)

/-! ## Section 2. The second difference of the classical levels of three frames, from both
sides -/

/-- **THE SECOND DIFFERENCE OF THE CLASSICAL LEVELS OF THREE FRAMES OF ONE CHART, FROM BOTH
    SIDES.** For three points `x`, `xp`, `xm` of the chain in the box of the radius `r`,
    `sqrt m r ≤ 1 / 240`, and three coarse fields `V`, `Vp`, `Vm`, each point a point of
    minimum of the classical chain of its field among the three points: the second difference
    of the classical levels of the three frames is at most the second difference of the link
    actions at the frame at `x`, and at least that less
    `|a_ker| (120 traceNorm d 2 ^ 10 sqrt m)` times the sum over the active coarse links of
    `ρp |Vp - V| + ρm |Vm - V|`, with `ρp`, `ρm` bounds of the coordinates of `xp - x`,
    `xm - x`. -/
theorem frameClassical_secondDiff_two_sided (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V Vp Vm : Link4D Nc → G)
    (x xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) {r ρp ρm : ℝ}
    (hr0 : 0 ≤ r) (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240)
    (hx : ∀ i, |x i| ≤ r) (hρp0 : 0 ≤ ρp) (hρpr : ρp ≤ r) (hdp : ∀ i, |xp i - x i| ≤ ρp)
    (hρm0 : 0 ≤ ρm) (hρmr : ρm ≤ r) (hdm : ∀ i, |xm i - x i| ≤ ρm)
    (h1 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vp xp ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vp x)
    (h2 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vm xm ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vm x)
    (h3 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V x ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V xp)
    (h4 : classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V x ≤
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V xm) :
    frameActSecondDiff L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V Vp Vm -
        |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
            Real.sqrt (blockFibreLieDim L : ℝ)) *
          ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
            (ρp * ‖((carrierOnto L (Vp ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
                (carrierOnto L (V ℓ)).1.1‖ +
              ρm * ‖((carrierOnto L (Vm ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
                (carrierOnto L (V ℓ)).1.1‖) ≤
        frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ xp (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out Vp +
          frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ xm (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out Vm -
          2 * frameClassical L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
              (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V ∧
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
  obtain ⟨lp, up⟩ := frameClassical_envelope L hNf z₀ r_in n H a_ker W_bg W_out V Vp x xp h3 h1
  obtain ⟨lm, um⟩ := frameClassical_envelope L hNf z₀ r_in n H a_ker W_bg W_out V Vm x xm h4 h2
  have cp := abs_le.mp (abs_chainActDiff_sub_le L hNf z₀ r_in n H a_ker W_bg W_out V Vp x xp
    hr0 hr hx hρp0 hρpr hdp)
  have cm := abs_le.mp (abs_chainActDiff_sub_le L hNf z₀ r_in n H a_ker W_bg W_out V Vm x xm
    hr0 hr hx hρm0 hρmr hdm)
  have ap := frameClassical_movedBg_sub_coarse L hNf z₀ r_in n H a_ker W_bg W_out V Vp x
  have am := frameClassical_movedBg_sub_coarse L hNf z₀ r_in n H a_ker W_bg W_out V Vm x
  have hsd := frameClassical_secondDiff_coarse L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
      (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V Vp Vm
  have hsum : |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
        Real.sqrt (blockFibreLieDim L : ℝ)) *
      ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
        (ρp * ‖((carrierOnto L (Vp ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (V ℓ)).1.1‖ +
          ρm * ‖((carrierOnto L (Vm ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (V ℓ)).1.1‖) =
      |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
          Real.sqrt (blockFibreLieDim L : ℝ) * ρp) *
        ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
          ‖((carrierOnto L (Vp ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (V ℓ)).1.1‖ +
      |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
          Real.sqrt (blockFibreLieDim L : ℝ) * ρm) *
        ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
          ‖((carrierOnto L (Vm ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (V ℓ)).1.1‖ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  constructor
  · rw [hsum]
    linarith only [lp, lm, cp.1, cm.1, ap, am, hsd]
  · linarith only [up, um, ap, am, hsd]

/-! ## Section 3. The curve of exact frames with the points of its frames and their decay -/

/-- **THE CURVE OF EXACT FRAMES OF A CURVE THAT MOVES THE LINKS OF A REGION, WITH THE POINTS OF
    ITS FRAMES AND THEIR SIZE.** Under the hypotheses of `frameCurve_of_regionCurve` there are
    points `Xc s` of the chain of the background such that for `|s| ≤ t` the coordinates of
    `Xc s` are at most `r'`, the classical chain at `Vc s` grows from `Xc s` on the box of the
    radius `r_sf`, on the `m`-th shell `Xc s` is at most
    `2 linkForceConst Ew |s| / (κ₂ r ^ m)`, and every curve of backgrounds `Bg` with `Bg s` the
    background moved to `Xc s` is a `FrameCurve` with the constants of
    `frameCurve_of_regionCurve`. -/
theorem frameCurve_of_regionCurve_points_decay (L : IsCompactConnectedSimpleLieGroup G)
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
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
                    a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
                  classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
              ∀ m ≤ n + 1,
                layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (Xc s) ≤
                  2 * linkForceConst L a_ker * Ew * |s| /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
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
  exact ⟨Xc, fun s hs ↦ ⟨(hXc s hs).1, (hXc s hs).2.1, (hXc s hs).2.2.1⟩, key⟩

/-! ## Section 4. The classical levels of the frames of a curve of a region, from both sides -/

/-- The constant of the softening: the second difference of the classical levels of the frames
    of a curve is below the second difference of the link actions at the middle frame by at
    most this constant times `τ ^ 2` times the sum of the speeds of the links. -/
def softenConst (L : IsCompactConnectedSimpleLieGroup G) (a_ker Ew κ₂ : ℝ) : ℝ :=
  |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ)) *
    (2 * linkForceConst L a_ker * Ew / κ₂) * 4

/-- **THE SECOND DIFFERENCE OF THE CLASSICAL LEVELS OF THE FRAMES OF A CURVE OF A REGION IS THE
    SECOND DIFFERENCE OF THE LINK ACTIONS AT THE MIDDLE FRAME, UP TO THE SOFTENING.** Under the
    hypotheses of `frameCurve_of_regionCurve` there is a curve of backgrounds `Bg` that is a
    `FrameCurve` with the same constants such that for every step `0 < τ ≤ t` the second
    difference of the classical levels of the frames at `τ`, `-τ`, `0` is at most
    `frameActSecondDiff` at the frame at `0`, and at least that less
    `softenConst L a_ker Ew κ₂ τ ^ 2` times the sum over the active coarse links of the
    speeds. -/
theorem frameCurve_of_regionCurve_two_sided (L : IsCompactConnectedSimpleLieGroup G)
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
            ∀ τ : ℝ, 0 < τ → τ ≤ t →
                frameActSecondDiff L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg 0)
                    W_out (Vc 0) (Vc τ) (Vc (-τ)) -
                  softenConst L a_ker Ew
                      (a_ker / (16 * 10 ^ 8) / 2 -
                        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * τ ^ 2 *
                    ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
                      frobNorm (X ℓ).1 ≤
                  frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                      (Bg τ) W_out (Vc τ) +
                    frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                      (Bg (-τ)) W_out (Vc (-τ)) -
                    2 * frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                      (Bg 0) W_out (Vc 0) ∧
                frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                    (Bg τ) W_out (Vc τ) +
                  frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                    (Bg (-τ)) W_out (Vc (-τ)) -
                  2 * frameClassical L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker
                    (Bg 0) W_out (Vc 0) ≤
                  frameActSecondDiff L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker (Bg 0)
                      W_out (Vc 0) (Vc τ) (Vc (-τ)) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hpts⟩ :=
    frameCurve_of_regionCurve_points_decay L hS hlaw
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
  intro τ hτ hτt
  have hr1 : 1 ≤ r := hr.le
  have hrp : 0 ≤ r := by linarith only [hr]
  have hκ : 0 < a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) :=
    sub_pos.mpr hδ
  have hEw0 : 0 ≤ Ew := (regionSpeed_nonneg L z₀ r_in n H X hrp).trans hEw
  have hK0 : 0 ≤ 2 * linkForceConst L a_ker * Ew :=
    mul_nonneg (mul_nonneg (by norm_num) (linkForceConst_nonneg L a_ker)) hEw0
  have hτX : τ * E ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hτt hEE
    linarith only [h, htX]
  have h0t : |(0 : ℝ)| ≤ t := by
    rw [abs_zero]
    exact ht0
  have hpt : |τ| ≤ t := by
    rw [abs_of_pos hτ]
    exact hτt
  have hmt : |-τ| ≤ t := by
    rw [abs_neg, abs_of_pos hτ]
    exact hτt
  obtain ⟨hX0, hg0, hd0⟩ := hXc 0 h0t
  obtain ⟨hXp, hgp, hdp⟩ := hXc τ hpt
  obtain ⟨hXm, hgm, hdm⟩ := hXc (-τ) hmt
  -- the coordinates of a point of the frames are of the first order in its parameter
  have hcoord : ∀ s : ℝ,
      (∀ m ≤ n + 1,
        layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (n + 1 - m) (Xc s) ≤
          2 * linkForceConst L a_ker * Ew * |s| /
            ((a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) →
      ∀ i, |Xc s i| ≤ 2 * linkForceConst L a_ker * Ew * |s| /
        (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
    intro s hd i
    have h1 := abs_sub_le_layerDist
      (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (Xc s) 0 i
    rw [Pi.zero_apply, sub_zero] at h1
    have hle := flatLay_le (D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i
    have h2 := hd (n + 1 - flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i)
      (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hle] at h2
    unfold layerNorm at h2
    refine (h1.trans h2).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg hK0 (abs_nonneg s)) hκ
      (le_mul_of_one_le_right hκ.le (one_le_pow₀ hr1))
  have hc0 := hcoord 0 hd0
  rw [abs_zero, mul_zero, zero_div] at hc0
  have hcp := hcoord τ hdp
  have hcm := hcoord (-τ) hdm
  rw [abs_of_pos hτ] at hcp
  rw [abs_neg, abs_of_pos hτ] at hcm
  obtain ⟨ρ₁, hρ₁⟩ : ∃ c : ℝ, c = 2 * linkForceConst L a_ker * Ew * τ /
      (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := ⟨_, rfl⟩
  rw [← hρ₁] at hcp hcm
  have hρ0 : 0 ≤ ρ₁ := by
    rw [hρ₁]
    exact div_nonneg (mul_nonneg hK0 hτ.le) hκ.le
  have hρr' : ρ₁ ≤ r' := by
    rw [hρ₁]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτt hK0) hκ.le).trans hr'
  have hr'0 : 0 ≤ r' := hρ0.trans hρr'
  have hrsf0 : 0 ≤ r_sf := hr'0.trans hr'sf.le
  have hbox : ∀ s : ℝ, (∀ i, |Xc s i| ≤ r') → ∀ i, Xc s i ∈ Set.Icc (-r_sf) r_sf :=
    fun s hs i ↦ abs_le.mp ((hs i).trans hr'sf.le)
  have hκ0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 := by positivity
  have hdrop : ∀ (s s' : ℝ),
      (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
        (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
            a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) →
      (∀ i, |Xc s' i| ≤ r') →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s') :=
    fun s s' hg hs' ↦ le_trans (le_add_of_nonneg_right
      (mul_nonneg hκ0 (Finset.sum_nonneg fun i _ ↦ sq_nonneg (Xc s' i - Xc s i))))
      (hg (Xc s') (hbox s' hs'))
  have hdifp : ∀ i, |Xc τ i - Xc 0 i| ≤ ρ₁ := fun i ↦ by
    have h := abs_sub (Xc τ i) (Xc 0 i)
    linarith only [h, hcp i, hc0 i]
  have hdifm : ∀ i, |Xc (-τ) i - Xc 0 i| ≤ ρ₁ := fun i ↦ by
    have h := abs_sub (Xc (-τ) i) (Xc 0 i)
    linarith only [h, hcm i, hc0 i]
  have hrbox : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 240 := by
    have h : r_0 ≤ 1 / 240 := hr0_le.trans (by norm_num)
    exact hrm_sf.trans h
  obtain ⟨hlow, hup⟩ := frameClassical_secondDiff_two_sided L hNf z₀ r_in (n + 1) H a_ker
    W_bg W_out (Vc 0) (Vc τ) (Vc (-τ)) (Xc 0) (Xc τ) (Xc (-τ)) hrsf0 hrbox
    (fun i ↦ (hX0 i).trans hr'sf.le) hρ0 (hρr'.trans hr'sf.le) hdifp hρ0
    (hρr'.trans hr'sf.le) hdifm (hdrop τ 0 hgp hX0) (hdrop (-τ) 0 hgm hX0)
    (hdrop 0 τ hg0 hXp) (hdrop 0 (-τ) hg0 hXm)
  have hlink : ∀ ℓ : Link4D Nc,
      ρ₁ * ‖((carrierOnto L (Vc τ ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (Vc 0 ℓ)).1.1‖ +
          ρ₁ * ‖((carrierOnto L (Vc (-τ) ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (Vc 0 ℓ)).1.1‖ ≤
        ρ₁ * (4 * τ) * frobNorm (X ℓ).1 := by
    intro ℓ
    have hXp' : |τ - 0| * frobNorm (X ℓ).1 ≤ 1 / 2 := by
      rw [sub_zero, abs_of_pos hτ]
      exact (mul_le_mul_of_nonneg_left (hEX ℓ) hτ.le).trans hτX
    have hXm' : |-τ - 0| * frobNorm (X ℓ).1 ≤ 1 / 2 := by
      rw [sub_zero, abs_neg, abs_of_pos hτ]
      exact (mul_le_mul_of_nonneg_left (hEX ℓ) hτ.le).trans hτX
    have b1 := frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) 0 τ hXp'
    have b2 := frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) 0 (-τ) hXm'
    rw [sub_zero, abs_of_pos hτ] at b1
    rw [sub_zero, abs_neg, abs_of_pos hτ] at b2
    rw [hc τ ℓ, hc (-τ) ℓ, hc 0 ℓ, ← frobNorm_eq_frob, ← frobNorm_eq_frob]
    have m1 := mul_le_mul_of_nonneg_left b1 hρ0
    have m2 := mul_le_mul_of_nonneg_left b2 hρ0
    linarith only [m1, m2]
  have hc0' : 0 ≤ |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
      Real.sqrt (blockFibreLieDim L : ℝ)) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (traceNorm_nonneg _)) (by positivity)) (Real.sqrt_nonneg _))
  have hsum := Finset.sum_le_sum
    (fun ℓ (_ : ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) ↦ hlink ℓ)
  rw [← Finset.mul_sum] at hsum
  have hsoft := mul_le_mul_of_nonneg_left hsum hc0'
  have hsoft' : |a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
        Real.sqrt (blockFibreLieDim L : ℝ)) *
      (ρ₁ * (4 * τ) *
        ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          frobNorm (X ℓ).1) =
      softenConst L a_ker Ew
          (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
        τ ^ 2 *
        ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          frobNorm (X ℓ).1 := by
    unfold softenConst
    rw [hρ₁]
    ring
  rw [hsoft'] at hsoft
  exact ⟨by linarith only [hlow, hsoft], hup⟩

end

end Aperanton.EnvelopeOfTheClassicalLevelsOfTwoFramesAndTheirSecondDifferenceFromBothSides4D
