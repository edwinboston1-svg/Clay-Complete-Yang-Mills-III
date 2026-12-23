/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
import Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D
/-!
# The curve of exact frames of a curve of coarse fields that moves the links of a region

Namespace `Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`FrameCurve`, `exactFrame_of_classical_minimum_sharp` and the proof of
`frameCurve_of_linkCurve` (root 2205); `frames_of_regionCurve`, `IsRegionCurve`,
`regionSpeed`, `regionCurveSecondConst`, `regionCurve_aligned_le` (root 2255);
`linkForceConst` (root 2247); `linkShell`, `plaqGauge_chainToFull_le`,
`linkGauge_maskChart_chainToFull_le` (roots 2182, 2185);
`frobNorm_oneParam_curve_sub_le`, `frobNorm_oneParam_curve_second_diff_le` (root 2190);
`movedBg`, `nonTreeBgToGroupField_movedBg` (roots 2118, 2121).

## What it proves

1. `one_le_pow_mul_inv_pow`: for `r ≥ 1` and `k ≤ ρ`, `1 ≤ r ^ ρ (r⁻¹) ^ k`.
2. `frameCurve_of_regionCurve`: THE CURVE OF COARSE FIELDS THAT MOVES THE LINKS OF A REGION
   IS A CURVE OF EXACT FRAMES WITH MOVES OF THE FIRST ORDER. Under `SharpChartConvexity` and
   the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a punctured
   ring group of `n + 2` shells with a clean collar at a background that is an exact frame
   of the member at zero of a curve `Vc` that moves every coarse link `ℓ` along its own
   one-parameter subgroup with the vector `X ℓ`, the links of a shell beyond `ρ` at rest,
   `E` a bound of the speed of every link with `t E ≤ 1 / 4`, `Ew` a bound of
   `regionSpeed L z₀ r_in n H X r`, and `regionCurveSecondConst L a_ker E Ew κ₂ r ≤ C₂`:
   there is a curve of backgrounds `Bg` with
   `FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t rp ra r⁻¹ bP bL e₁ b₂P b₂L e₂`,
   `rp = r_plaq + 3 sqrt m r'`, `ra = r_al + 15 / 2 sqrt m r'`,
   `bP = 8 linkForceConst Ew / κ₂`, `bL = 2 linkForceConst Ew / κ₂`, `e₁ = 2 E r ^ ρ`,
   `b₂P = 4 C₂ / κ₂`, `b₂L = C₂ / κ₂`, `e₂ = 4 E ^ 2 r ^ ρ`,
   `κ₂ = a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 (r - r⁻¹)`, `r > 1`.
   The inner radius `r_in` is any number, zero included: no block is at rest at the centre.

## The field it works towards

The hypothesis `FrameCurve` of the laws in the dial along a curve of exact frames: the
local step data (root 2214), the law of the chart potentials of SU(2) (roots 2223, 2228),
the stiffness of the integrated chart boxes (root 2226), of the whole chart boxes
(root 2231), of the fibre integral of the stapled step (root 2236) and its slope along
the ray (root 2240). Roots 2205 and 2235 supply it for a curve that
moves one innermost link and the links of the innermost shell. With this root the same
laws hold along every curve that moves the links of the shells up to `ρ`, for every `ρ`,
with the decay `ϑ = 1 / r` and the constants above. Part (d1) of the rung asks the
stiffness of the integrated slice in every direction of the coarse chart of a region.

## The constant at the values its hypotheses force

For speeds of the sum `Σ` on the links with ends on the shells up to `ρ`:
`Ew = 2 r ^ ρ Σ` serves, so `bL = 4 linkForceConst r ^ ρ Σ / κ₂` and `bP = 4 bL`; at SU(2)
with `a_ker = 1`, `κ₂ = 1 / (64 * 10 ^ 8)`, `linkForceConst` about `6.0 * 10 ^ 5`:
`bL` about `1.5 * 10 ^ 16 r ^ ρ Σ`. The laws in the dial hold a constant that is a
polynomial of degree two in `(bP, bL, e₁)` and of degree one in `(b₂P, b₂L, e₂)` times
`t ^ 2`; at the step `t = 1 / (16 bP)` it does not grow with `ρ`. No number of shells
beyond `ρ`, no side of the lattice and no coupling enters.

## Domain of the theorems

Groups with `SharpChartConvexity` and the law of the radius (SU(2) has both); punctured
ring groups of `n + 2` shells with a clean collar, every inner radius; `0 < a_ker ≤ 1`;
`r > 1` with `annulusCleanCrossConst L a_ker 1 (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2`.
-/

set_option autoImplicit false

namespace Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D

open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D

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

/-! ## Section 1. A power against the powers of its inverse -/

/-- For `r ≥ 1` and `k ≤ ρ`: `1 ≤ r ^ ρ (r⁻¹) ^ k`. -/
theorem one_le_pow_mul_inv_pow {r : ℝ} (hr : 1 ≤ r) {k ρ : ℕ} (h : k ≤ ρ) :
    1 ≤ r ^ ρ * r⁻¹ ^ k := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have e : r ^ ρ * r⁻¹ ^ k = r ^ (ρ - k) := by
    rw [← pow_sub_mul_pow r h, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow,
      mul_one]
  rw [e]
  exact one_le_pow₀ hr

/-! ## Section 2. The curve of exact frames of a curve that moves the links of a region -/

/-- **THE CURVE OF COARSE FIELDS THAT MOVES THE LINKS OF A REGION IS A CURVE OF EXACT FRAMES WITH
    MOVES OF THE FIRST ORDER.** Under the law of the radius there is `r_0 > 0`,
    `r_0 ≤ 1 / 4032`, such that under the hypotheses of `frames_of_regionCurve`, for a curve
    whose links of a shell beyond `ρ` are at rest, with `regionCurveSecondConst ≤ C₂`, there
    is a curve of backgrounds `Bg` that is a `FrameCurve` with the collar radius
    `r_plaq + 3 sqrt m r'`, the alignment radius `r_al + 15 / 2 sqrt m r'`, the decay `r⁻¹`
    and the constants `8 linkForceConst Ew / κ₂`, `2 linkForceConst Ew / κ₂`, `2 E r ^ ρ`,
    `4 C₂ / κ₂`, `C₂ / κ₂`, `4 E ^ 2 r ^ ρ`. -/
theorem frameCurve_of_regionCurve (L : IsCompactConnectedSimpleLieGroup G)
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
  exact ⟨fun s ↦ movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
    (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)),
    key _ fun _ ↦ rfl⟩

end

end Aperanton.CurveOfExactFramesFromACurveOfCoarseFieldsThatMovesTheLinksOfARegion4D
