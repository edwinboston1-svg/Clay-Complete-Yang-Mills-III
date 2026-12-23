/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
import Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D
/-!
# A curve of exact frames from a curve that moves the links of the innermost shell

Namespace
`Aperanton.CurveOfExactFramesFromACurveThatMovesTheLinksOfTheInnermostShell4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The structure `FrameCurve`, `linkShell_eq_zero_of_max` and `linkGauge_chainToFull_le`
(root 2205); the frames and moves of a curve of the innermost shell, `IsShellCurve`,
`shellSpeed`, `shellCurve_aligned_le` (the module
`FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D`); the exact
frame of a classical point of minimum (root 2150); the gauges of a point of the chain with
decay over the shells (root 2185); the bounds of a one-parameter curve of the carrier
(root 2190).

## What it proves

`frameCurve_of_shellCurve`: A CURVE OF THE INNERMOST SHELL IS A `FrameCurve`. Under
`SharpChartConvexity` and `RadiusNormaliserLaw` there is `r_0 > 0`, at most `1 / 4032`, such
that for a punctured ring group of `n + 2` shells with a clean collar at a background `W`
that is an exact frame of `Vc 0`, a curve `Vc` that moves every coarse link of the innermost
shell along its own one-parameter subgroup (`IsShellCurve L z₀ r_in v X Vc`), a bound `E` of
its speed with `t E ≤ 1 / 4`, `r > 1` with `κ₂ = κ₀ / 2 - ℓ₁ (r - r⁻¹) > 0`,
`30 a_ker E t / κ₂ ≤ r'` and `linkCurveSecondConst L a_ker E κ₂ r ≤ C₂`: there is a curve of
backgrounds `Bg` with
`FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t (r_plaq + 3 sqrt m r')
(r_al + 15 / 2 sqrt m r') r⁻¹ (120 a_ker E / κ₂) (30 a_ker E / κ₂) (2 E) (4 C₂ / κ₂)
(C₂ / κ₂) (4 E ^ 2)`.

## The field it works towards

The hypothesis `FrameCurve` of `su2_lawInTheDial_of_frameCurve_ray_rate_two` and of
`su2_boxStiffness_in_the_dial_ray` (root 2228): with this curve the law in the dial and the
stiffness of the integrated chart boxes hold along every direction of the innermost shell
of a punctured ring group. The second difference of the free energy of the chart boxes
along `X + Y`, along `X` and along `Y` gives the mixed second difference between two fields
of tangent vectors of the shell: the entries, between the links of one shell, of the form
that the rung below the top reads as the second differences of its fine potential (the
integrated slice of the rung above).

## The constant at the values its hypotheses force

The constants of root 2205 with `E` the sum over the links of the shell of the norms of the
tangent vectors: at SU(2), `a_ker = 1`, `κ₂ = 1 / (64 · 10 ^ 8)`: `bP = 120 E / κ₂ =
7.7 · 10 ^ 11 E`, `bL = 30 E / κ₂ = 1.92 · 10 ^ 11 E`, `e₁ = 2 E`, `e₂ = 4 E ^ 2`. No number
of shells, no side of the lattice and no coupling enters.

## Domain of the theorem

Every compact connected simple group with `SharpChartConvexity` and `RadiusNormaliserLaw`,
every pair of lattices with `Nf = 2 Nc`, every punctured ring group with at least one shell,
every curve of the innermost shell.
-/

set_option autoImplicit false

namespace Aperanton.CurveOfExactFramesFromACurveThatMovesTheLinksOfTheInnermostShell4D

open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## The curve of exact frames of a curve of the innermost shell -/

/-- **A CURVE OF COARSE FIELDS THAT MOVES THE LINKS OF THE INNERMOST SHELL GIVES A `FrameCurve`.**
    Under the law of the radius and the hypotheses of `frames_of_shellCurve_sharp`, with a
    bound `E` of the speed of the curve and `linkCurveSecondConst L a_ker E κ₂ r ≤ C₂`: there
    is a curve of backgrounds `Bg` with
    `FrameCurve … Bg W_out Vc t (r_plaq + 3 sqrt m r') (r_al + 15 / 2 sqrt m r') r⁻¹
    (120 a_ker E / κ₂) (30 a_ker E / κ₂) (2 E) (4 C₂ / κ₂) (C₂ / κ₂) (4 E ^ 2)`: the carrier
    matrix of every link of the innermost shell moves by at most `2 E τ` over a step `τ`, with
    a second difference of at most `4 E ^ 2 τ ^ 2`, and the other links do not move. -/
theorem frameCurve_of_shellCurve (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t E C₂ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (v : Link4D Nc → carrierRange L) (X : Link4D Nc → rangeTangent L)
        (Vc : ℝ → Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → shellSpeed L z₀ r_in X ≤ E → t * E ≤ 1 / 4 →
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
        IsShellCurve L z₀ r_in v X Vc →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          30 * a_ker * E * t /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          0 ≤ C₂ →
          linkCurveSecondConst L a_ker (E)
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r ≤ C₂ →
          ∃ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
            FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t
              (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))
              (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) r⁻¹
              (120 * a_ker * E / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (30 * a_ker * E / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (2 * E)
              (4 * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
              (4 * E ^ 2) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hfr⟩ := frames_of_shellCurve_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hex⟩ := exactFrame_of_classical_minimum_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t E C₂ W_bg W_out v
    X Vc ha_pos ha_max ht0 hE htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s hrad h6sf h6s
    hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hzero r hr hδ hr' hC₂0 hC₂
  have hEE : 0 ≤ E := (shellSpeed_nonneg L z₀ r_in X).trans hE
  have hE0 : 0 ≤ E := hEE
  have hr0 : 0 < r := by linarith only [hr]
  have hr1 : 1 ≤ r := hr.le
  have hκ : 0 < a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by
    linarith only [hδ]
  have hϑ0 : 0 ≤ r⁻¹ := (inv_pos.mpr hr0).le
  have hral0 : 0 ≤ r_al := le_trans (add_nonneg hralign (mul_nonneg hE0 ht0)) hral
  have hr'0 : 0 ≤ r' :=
    le_trans (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) hE0)
      ht0) hκ.le) hr'
  obtain ⟨Xc, hXc⟩ := hfr hNf z₀ r_in n H W_bg W_out v X Vc ha_pos ha_max ht0 hE htX hr'sf
    hrs_pos hrplaq hralign hral (hrm_sf.trans (min_le_left _ _))
    (hrm_s.trans (min_le_left _ _)) hrad h6sf h6s hcap1 hcol1 hcap2 hcol2 hplaq_col halign0
    hc hzero r hr hδ hr'
  -- the statement for every curve of backgrounds that is the moved background at `Xc`
  have key : ∀ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
      (∀ s : ℝ, Bg s = movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) →
      FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t
        (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))
        (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) r⁻¹
        (120 * a_ker * E / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (30 * a_ker * E / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (2 * E)
        (4 * C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (C₂ / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)))
        (4 * E ^ 2) := by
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
        have h := shellCurve_aligned_le L hc hE s hsX ℓ _ (halign0 ℓ hℓ η hη σ)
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
      have hB1 : 0 ≤ 30 * a_ker * E * τ / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) hEE) hτ.le)
          hκ.le
      have hB2 : 0 ≤ C₂ * τ ^ 2 / (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) :=
        div_nonneg (mul_nonneg hC₂0 (sq_nonneg τ)) hκ.le
      have hnum : 30 * a_ker * E * τ ≤ 30 * a_ker * E * τ := le_refl _
      have hden : ∀ m : ℕ, 0 < (a_ker / (16 * 10 ^ 8) / 2 -
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m := fun m ↦
        mul_pos hκ (pow_pos hr0 m)
      have hdecp : ∀ m ≤ n + 1,
          layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (n + 1 - m) dp ≤
            30 * a_ker * E * τ / (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ m := fun m hm ↦ by
        rw [div_div]
        exact (hdp m hm).trans (div_le_div_of_nonneg_right hnum (hden m).le)
      have hdecm : ∀ m ≤ n + 1,
          layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (n + 1 - m) dm ≤
            30 * a_ker * E * τ / (a_ker / (16 * 10 ^ 8) / 2 -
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
      have sc1 : ∀ (c : ℝ) (k : ℕ), c * (30 * a_ker * E * τ / (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / r ^ k) =
          τ * (c * (30 * a_ker * E) / (a_ker / (16 * 10 ^ 8) / 2 -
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
      have hval : ∀ (s' : ℝ) (ℓ : Link4D Nc), |s' - s| = τ →
          ‖((carrierOnto L (Vc s' ℓ)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (carrierOnto L (Vc s ℓ)).1.1‖ ≤ τ * (2 * E * r⁻¹ ^ linkShell z₀ r_in ℓ) := by
        intro s' ℓ hs'
        by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
        · have hXℓ : frobNorm (X ℓ).1 ≤ E :=
            (frobNorm_le_shellSpeed L z₀ r_in X hℓ).trans hE
          rw [hc.2 s' ℓ hℓ, hc.2 s ℓ hℓ, linkShell_eq_zero_of_max z₀ r_in ℓ hℓ, pow_zero,
            mul_one, ← frobNorm_eq_frob]
          have h := frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) s s' (by
            rw [hs']
            exact (mul_le_mul_of_nonneg_left hXℓ hτ.le).trans hτX)
          rw [hs'] at h
          have h2 := mul_le_mul_of_nonneg_left hXℓ hτ.le
          linarith only [h, h2]
        · rw [hc.1 s' ℓ hℓ, hc.1 s ℓ hℓ, sub_self, norm_zero]
          exact mul_nonneg hτ.le (mul_nonneg (mul_nonneg (by norm_num) hEE)
            (pow_nonneg hϑ0 _))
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
      · by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
        · have hXℓ : frobNorm (X ℓ).1 ≤ E :=
            (frobNorm_le_shellSpeed L z₀ r_in X hℓ).trans hE
          rw [hc.2 (s + τ) ℓ hℓ, hc.2 (s - τ) ℓ hℓ, hc.2 s ℓ hℓ,
            linkShell_eq_zero_of_max z₀ r_in ℓ hℓ, pow_zero, mul_one, ← frobNorm_eq_frob]
          have h := (frobNorm_oneParam_curve_second_diff_le L (v ℓ) (X ℓ) s τ hτ
            ((mul_le_mul_of_nonneg_left hXℓ hτ.le).trans hτX)).1
          have h2 : frobNorm (X ℓ).1 ^ 2 ≤ E ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) hXℓ 2
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
          linarith only [h, h3]
        · rw [hc.1 (s + τ) ℓ hℓ, hc.1 (s - τ) ℓ hℓ, hc.1 s ℓ hℓ, sub_self, add_zero,
            norm_zero]
          exact mul_nonneg (sq_nonneg τ) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg E))
            (pow_nonneg hϑ0 _))
  exact ⟨fun s ↦ movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
    (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)),
    key _ fun _ ↦ rfl⟩

end

end Aperanton.CurveOfExactFramesFromACurveThatMovesTheLinksOfTheInnermostShell4D
