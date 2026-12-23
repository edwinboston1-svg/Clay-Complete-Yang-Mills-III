/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
import Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
import Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
import Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
/-!
# The law in the dial of a curve of frames of a clean ring group from its local step data

Namespace
`Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`abs_meanSecondDiff3_le_of_localStepData`, `LocalStepData`, `localStepConst` (root 2164);
`CleanSharpExterior` (root 2160); `abs_famDefect_le_on_dial_box_of_chain_frame`,
`continuous_regPotentialFam` (root 2152); `dialSupConst`, `DialBracketLaw` (root 2141);
`regPotentialFam` (root 2116); `famDefect`, `natFreeSecondDiffFam`,
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066);
`exists_limit_natFreeSecondDiffFam_of_chart_laws_inv_sqrt` (root 2155); `meanSecondDiff3`
(root 2057); `boxProbExpect_zero` (root 2051); `SharpChartConvexity` (root 2132).

## What it proves

`lawInTheDial_of_localStepData`: THE LAW IN THE DIAL OF THE THREE REGIONAL CHART POTENTIALS AT
THE FRAMES `-t`, `0`, `t` OF A CURVE. For a group with `SharpChartConvexity` and
`DialBracketLaw L Cb` there is `r_0 > 0`, at most `1 / 100`, such that for a punctured ring
group, a curve of backgrounds `Bg` and of coarse fields `Vc`, `t ≥ 0`, `κ₀ > 0`,
`1 < μ₀ ≤ 2`, `R > 0`, `A, B, K ≥ 0`, `(μ₀ - 1) K ≤ 1 / 8`, `0 < c₀ ≤ 1 / 2016`,
`c₀ ≤ radBall d`, `8 sqrt m R ≤ c₀ sqrt κ₀`:

* if the centred classical part of the chain at `(Bg s, Vc s)` has a local point of minimum at
  zero and `dialSupConst` at `(Bg s, Vc s)` is at most `K`, at `s = -t, 0, t`;
* and if at every dial `κ ≥ κ₀` and every dilation `1 < μ ≤ μ₀` there are constants with: the
  clean exterior `CleanSharpExterior` of `(Bg s, Vc s)` at the coupling `μ ^ 2 κ` on the box of
  the radius `R / sqrt (μ ^ 2 κ)` for `|s| ≤ t`; `LocalStepData` of the chart potentials at
  the coupling `μ ^ 2 κ` and of the centred dilation defects `famDefect … κ μ` at every base
  point and step; and `localStepConst t ^ 2 ≤ (μ - 1) (A / sqrt κ) + (μ - 1) ^ 2 B`;

then `natFreeSecondDiffFam` of the three families `regPotentialFam` at `(Bg (-t), Vc (-t))`,
`(Bg 0, Vc 0)`, `(Bg t, Vc t)` has a limit `Gl` at the infinite dial, is within
`μ₀ A / sqrt κ` of it at every dial `κ ≥ κ₀`, and between two dials `κ₀ ≤ κ ≤ κ₁` it moves
by at most `μ₀ A / sqrt κ - μ₀ A / sqrt κ₁`.

At the dilation `μ = 1` the three defects vanish and the second difference of their means is
zero; the local step data are asked at the dilations above one, where every constant of
root 2164 is positive.

## The field it works towards

The hypotheses `hchart` and `hsup` of `exists_limit_natFreeSecondDiffFam_of_chart_laws_inv_sqrt`
(root 2155) and of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066), for
the three regional chart potentials at the frames of a curve: `hchart` from
`abs_meanSecondDiff3_le_of_localStepData` (root 2164), `hsup` from the frames (root 2152). The
curve of root 2190 (`frames_of_linkCurve_sharp`) is an instance of `Bg`, `Vc`: its frames are
exact by `exactFrame_of_classical_minimum_sharp` (root 2150).

## The constant at the values its hypotheses force

The module has no constant of its own: `A`, `B`, `K` are those of the hypotheses and the
conclusion is `μ₀ A / sqrt κ`. In `localStepConst` at the coupling `μ ^ 2 κ`, with the
convexity `kappaSharpChart` of the order `κ`, the Lipschitz constants `Lu`, `Lu₂` of the
changes of the potential between frames of the order `sqrt κ R` (root 2184) and the constants
`Lg`, `Lδ`, `m₂` of the defect of the order `μ - 1` (`m₂` with the factor `R ^ 3 / sqrt κ`),
each of the five summands is of the order `(μ - 1) / sqrt κ`: the form the hypothesis asks.

## Domain of the theorem

Every compact connected simple group with the two named laws, every punctured ring group,
every curve of backgrounds and coarse fields.
-/

set_option autoImplicit false

namespace Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

noncomputable section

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
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D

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

open private puncturedOuterShells4D puncturedOuterShells4D_top puncturedOuterPairToFlatEquiv
  puncturedOuterPairEquiv_reads_flatLayerProj flatLayerProj_succ_pos_pasr
  flatLayerProj_succ_neg_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
open Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D

open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## The law in the dial of a curve of frames from its local step data -/

/-- **THE LAW IN THE DIAL OF THE THREE FAMILIES OF A CURVE OF FRAMES, FROM THE LOCAL STEP
    DATA.** For a group with `SharpChartConvexity` and the law of the bracket there is
    `r_0 > 0` such that: for a punctured ring group, a curve of backgrounds `Bg` and of coarse
    fields `Vc`, a step `t ≥ 0`, with the centred classical part of the chain at a local point
    of minimum at zero at the three frames `-t`, `0`, `t`, the constant of the supremum of the
    defect at most `K` at the three frames, `(μ₀ - 1) K ≤ 1 / 8`, and, at every dial `κ ≥ κ₀`
    and every dilation `1 < μ ≤ μ₀`, a clean exterior of every frame between `-t` and `t` at
    the coupling `μ ^ 2 κ` on the box of the radius `R / sqrt (μ ^ 2 κ)`, the local step data
    of the chart potentials and of their centred dilation defects there, and
    `localStepConst t ^ 2 ≤ (μ - 1) (A / sqrt κ) + (μ - 1) ^ 2 B`: the second difference
    `natFreeSecondDiffFam` of the free energies of the three regional chart potentials at
    `-t`, `0`, `t` has a limit at the infinite dial, is within `μ₀ A / sqrt κ` of it at every
    dial `κ ≥ κ₀`, and moves by at most `μ₀ A / sqrt κ - μ₀ A / sqrt κ₁` between two dials
    `κ₀ ≤ κ ≤ κ₁`. -/
theorem lawInTheDial_of_localStepData {ι ι' : Type*}
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L)
    {Cb : ℝ} (hbr : DialBracketLaw L Cb) (hCb : 0 ≤ Cb) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ μ₀ R A B K t r_plaq r_align c₀ : ℝ} {w P P' : ℕ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (Vc : ℝ → Link4D Nc → G) (S : Finset ι) (T : Finset ι'),
        0 < κ₀ → 1 < μ₀ → μ₀ ≤ 2 → 0 < R → 0 ≤ A → 0 ≤ B → 0 ≤ K →
        (μ₀ - 1) * K ≤ 1 / 8 → 0 ≤ t →
        0 < c₀ → c₀ ≤ 1 / 2016 → c₀ ≤ radBall L.repDim →
        8 * (Real.sqrt (blockFibreLieDim L : ℝ) * R) ≤ c₀ * Real.sqrt κ₀ →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          IsLocalMin (classicalChain L hNf z₀ r_in M H a_ker (Bg s) W_out (Vc s)) 0) →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          dialSupConst L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
              (Bg s) W_out))
            (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
            (fun ℓ ↦ carrierOnto L (Vc s ℓ)) a_ker Cb κ₀
            (Real.sqrt (blockFibreLieDim L : ℝ) * R) c₀ ≤ K) →
        (∀ κ μ : ℝ, κ₀ ≤ κ → 1 < μ → μ ≤ μ₀ →
          ∃ θ ϑ Lg Lu Lu₂ bu Lδ a a₁ m₂ N N' : ℝ,
            (∀ s : ℝ, |s| ≤ t → CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H)
              a_ker (μ ^ 2 * κ) (R / Real.sqrt (μ ^ 2 * κ)) r_plaq r_align r_0 (Bg s) W_out
              (Vc s)) ∧
            0 < θ ∧ θ < 1 ∧
            Real.sqrt (annulusCleanCrossConst L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 /
              (annulusCleanCrossConst L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 +
                kappaSharpChart L a_ker (μ ^ 2 * κ) ^ 2)) ≤ θ ∧
            0 < ϑ ∧ ϑ < 1 ∧ 0 < Lg ∧ 0 < Lu ∧ 0 < Lu₂ ∧ 0 < bu ∧ 0 < Lδ ∧ 0 ≤ N ∧ 0 < N' ∧
            (∀ s : ℝ, |s| ≤ t →
              ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H))
                  (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
                |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg s) W_out (Vc s)) κ μ x| ≤ a) ∧
            (∀ s τ : ℝ, 0 < τ → τ ≤ 1 / (8 * (bu * N' * shellConst P' ϑ)) → |s| + τ ≤ t →
              LocalStepData L hNf z₀ r_in M H (R / Real.sqrt (μ ^ 2 * κ)) w S T
                (fun s' ↦ regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
                  (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) (Bg s') W_out (Vc s'))
                (fun s' ↦ famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H)
                  a_ker (Bg s') W_out (Vc s')) κ μ)
                s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' P P') ∧
            localStepConst (kappaSharpChart L a_ker (μ ^ 2 * κ))
                (annulusCleanCrossConst L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ)) θ ϑ Lg Lu Lu₂ bu Lδ
                m₂ N N' w P P' * t ^ 2 ≤
              (μ - 1) * (A / Real.sqrt κ) + (μ - 1) ^ 2 * B) →
        (∃ Gl : ℝ,
          Filter.Tendsto
            (natFreeSecondDiffFam (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t))) Filter.atTop (nhds Gl) ∧
          ∀ κ : ℝ, κ₀ ≤ κ →
            |Gl - natFreeSecondDiffFam
                (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
                (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg (-t)) W_out (Vc (-t)))
                (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg 0) W_out (Vc 0))
                (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg t) W_out (Vc t)) κ| ≤ μ₀ * A / Real.sqrt κ) ∧
        ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ →
          |natFreeSecondDiffFam (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ₁ -
            natFreeSecondDiffFam (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ| ≤
            μ₀ * A / Real.sqrt κ - μ₀ * A / Real.sqrt κ₁ := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hstep⟩ :=
    abs_meanSecondDiff3_le_of_localStepData (ι := ι) (ι' := ι') L hS
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ μ₀ R A B K t r_plaq r_align c₀ w P P' Bg W_out Vc S T
    hκ₀ hμ₀ hμ₀2 hR hA hB hK hK8 ht hc₀ hc1 hc2 hbox hloc hKs hdata
  have hΦc : ∀ s k : ℝ, Continuous (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H)
      a_ker (Bg s) W_out (Vc s) k) := fun s k ↦
    continuous_regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
      (Vc s) k
  -- the clean exterior at the dial `μ₀ ^ 2 κ₀`
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hclean₁, -⟩ := hdata κ₀ μ₀ le_rfl hμ₀ le_rfl
  have habs3 : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → |s| ≤ t := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [abs_neg, abs_of_nonneg ht]
    · rw [abs_zero]; exact ht
    · rw [abs_of_nonneg ht]
  have hsup_s : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
      ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
        ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H))
            (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
          |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg s) W_out (Vc s)) κ μ x| ≤ (μ - 1) * K := by
    intro s hs κ μ hκ hμ hμ' x hx
    obtain ⟨ha_pos, ha_max, h4, hrsf, hrplaq, hralign, -, hcap, -, -, halign⟩ :=
      hclean₁ s (habs3 s hs)
    have hm0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * (R / Real.sqrt (μ₀ ^ 2 * κ₀)) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf.le
    have hal4 : r_align ≤ 1 / 4 := by
      have h18 : a_ker / 10 ^ 18 ≤ 1 / 4 :=
        (div_le_div_of_nonneg_right ha_max (by positivity)).trans (by norm_num)
      linarith
    have haκ : 1 ≤ a_ker * κ₀ := by
      have hμsq : μ₀ ^ 2 ≤ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hμ₀2) (show (0 : ℝ) ≤ 2 + μ₀ by linarith)]
      have h5 : a_ker * (μ₀ ^ 2 * κ₀) ≤ a_ker * (4 * κ₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμsq hκ₀.le) ha_pos.le
      linarith
    have h := abs_famDefect_le_on_dial_box_of_chain_frame L hbr hCb hNf z₀ r_in M H
      (Bg s) W_out (Vc s) ha_pos.le hκ₀ haκ hμ₀2 hR hc₀ hc1 hc2 hbox hralign hal4
      halign (hloc s hs) κ μ hκ hμ hμ' x hx
    exact h.trans (mul_le_mul_of_nonneg_left (hKs s hs) (by linarith))
  have hchart : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      |meanSecondDiff3 (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H))
          (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ))
          (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg (-t)) W_out (Vc (-t)) (μ ^ 2 * κ))
          (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg 0) W_out (Vc 0) (μ ^ 2 * κ))
          (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg t) W_out (Vc t) (μ ^ 2 * κ))
          (famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg (-t)) W_out (Vc (-t))) κ μ)
          (famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg 0) W_out (Vc 0)) κ μ)
          (famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg t) W_out (Vc t)) κ μ)| ≤
        (μ - 1) * (A / Real.sqrt κ) + (μ - 1) ^ 2 * B := by
    intro κ μ hκ hμ hμ'
    rcases eq_or_lt_of_le hμ with h1 | h1
    · -- at the dilation one the three defects vanish
      subst h1
      have e0 : ∀ Φ : ℝ →
          (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ,
          famDefect Φ κ 1 = fun _ ↦ 0 := by
        intro Φ
        funext x
        change Φ κ ((1 : ℝ) • x) - Φ ((1 : ℝ) ^ 2 * κ) x -
          (Φ κ 0 - Φ ((1 : ℝ) ^ 2 * κ) 0) = 0
        rw [one_smul, one_pow, one_mul]
        ring
      rw [e0, e0, e0]
      unfold meanSecondDiff3
      rw [boxProbExpect_zero (hΦc t (1 ^ 2 * κ)), boxProbExpect_zero (hΦc (-t) (1 ^ 2 * κ)),
        boxProbExpect_zero (hΦc 0 (1 ^ 2 * κ))]
      rw [show (0 : ℝ) + 0 - 2 * 0 = 0 by ring, abs_zero]
      exact le_of_eq (by ring)
    obtain ⟨θ, ϑ, Lg, Lu, Lu₂, bu, Lδ, a, a₁, m₂, N, N', hclean, hθ, hθ1, hθθ, hϑ, hϑ1, hLg,
      hLu, hLu₂, hbu, hLδ, hN, hN', ha, hld, hconst⟩ := hdata κ μ hκ h1 hμ'
    have h := hstep hNf z₀ r_in M H Bg W_out Vc
      (fun s' ↦ famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H)
        a_ker (Bg s') W_out (Vc s')) κ μ) S T ht hclean hθ hθ1 hθθ hϑ hϑ1 hLg hLu hLu₂ hbu
      hLδ hN hN' (fun s' ↦ hΦc s' (μ ^ 2 * κ))
      (fun s' ↦ continuous_famDefect (hΦc s') κ μ) ha hld
    exact h.trans hconst
  have hsup3 : ∀ κ μ : ℝ, κ₀ ≤ κ → 1 ≤ μ → μ ≤ μ₀ →
      ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H))
          (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
        |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg (-t)) W_out (Vc (-t))) κ μ x| ≤ (μ - 1) * K ∧
          |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg 0) W_out (Vc 0)) κ μ x| ≤ (μ - 1) * K ∧
          |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
            (Bg t) W_out (Vc t)) κ μ x| ≤ (μ - 1) * K := fun κ μ hκ hμ hμ' x hx ↦
    ⟨hsup_s (-t) (Or.inl rfl) κ μ hκ hμ hμ' x hx,
      hsup_s 0 (Or.inr (Or.inl rfl)) κ μ hκ hμ hμ' x hx,
      hsup_s t (Or.inr (Or.inr rfl)) κ μ hκ hμ hμ' x hx⟩
  refine ⟨exists_limit_natFreeSecondDiffFam_of_chart_laws_inv_sqrt hκ₀ hμ₀ hR hA hB hK hK8
    (hΦc (-t)) (hΦc 0) (hΦc t) hchart hsup3, fun κ κ₁ hκ hκ₁ ↦ ?_⟩
  exact abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt (lt_of_lt_of_le hκ₀ hκ) hκ₁
    hμ₀ hR hA hB hK hK8 (hΦc (-t)) (hΦc 0) (hΦc t)
    (fun κ' μ h1 h2 h3 _ ↦ hchart κ' μ (hκ.trans h1) h2 h3)
    (fun κ' μ h1 h2 h3 _ ↦ hsup3 κ' μ (hκ.trans h1) h2 h3)

end

end Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D
