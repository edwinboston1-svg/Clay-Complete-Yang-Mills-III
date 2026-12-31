/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D
/-!
# The chart midpoint of the first block level at a pair whose half difference has small sums

Namespace
`Aperanton.FirstBlockLevelChartMidpointAtAPairWhoseHalfDifferenceHasSmallSums4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

Everything the statement of root 2429 binds: `regTreeGaugePartition` (root 898),
`regOffChartRatio` (root 911), `regStapledChartNegLogDensity` (root 852) at the coupling zero,
the fields `regChartField` of a regional chart, `RegChartCoarseDefect` (root 2377) through
`regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple` (root 2417), `RegChartKernelDefect`
(root 2402), and the two arithmetic statements `exp_mul_cosh_sub_one_le` and
`level_alone_arith` of root 2429; `regChartHalfDiff` (root 2358), the half difference of a
chart triple.

## What it proves

`firstBlockLevel_chart_midpoint_of_small_pair`: THE STATEMENT OF ROOT 2429 WITH ITS HYPOTHESIS
OF SMALLNESS READ AT THE PAIR. With `F1 V = -log (regTreeGaugePartition … Λ1 … a1 β V W_out)`
the free energy of the fine field of the region `Λ1` at the outside `W_out`, `D2` the chart
potential of the region `Λ2` of the second block lattice at the sharpness `a2` and the
coupling zero, three first-block fields whose carrier values are the chart fields of `Λ2`
at `y`, `y'` and at the midpoint, and `H = regChartHalfDiff` the half difference of the
triple: under the hypotheses of root 2429 with
`(6 |a1| ‖1‖ + a1 / 408) Σ ‖H ℓ‖² + 4 |a1| ‖1‖ Σ ‖H ℓ‖ ≤ 1/2`
in the place of `(6 |a1| ‖1‖ + a1 / 408) n r² + 4 |a1| ‖1‖ n r ≤ 1/2` (`r = 2 √m r2`):
`F1 V10 + D2 ((y + y') / 2) ≤ (F1 V1p + F1 V1m + D2 y + D2 y') / 2 - (κ / 8) Σ (y - y')²`.

## The row

Root 2429 holds this inequality at every pair of the box of the half side `r2` under a
smallness of the box: its proof bounds the off-chart part of the regional partition by
`exp x cosh (x + 2 K₁) - 1 ≤ 6 x + 32 K₁²` on `x + 2 K₁ ≤ 1/2`, with `K₁ = 2 |a1| ‖1‖ Σ ‖H ℓ‖`
and `x` of the order `(6 |a1| ‖1‖ + a1 / 408) Σ ‖H ℓ‖²`, and it bounds the two sums by
`n r` and `n r²`. The sums are those of the pair. Here the hypothesis is the smallness of
the two sums themselves, so the half side `r2 ≤ r1` of the box enters no inequality with
the number `n` of the links; root 2636 (`midConvexOn_of_near`) passes from the near pairs of
a box to all its pairs with the same modulus.

## The constants at the values the hypotheses force

With `S = Σ (y - y')²`: `Σ ‖H ℓ‖² = S / 4` and `Σ ‖H ℓ‖ ≤ √(n S) / 2` (root 2635). The
hypothesis of smallness holds at every pair with `S ≤ 1 / (64 (|a1| ‖1‖ + 1)² (n + 1))`: then
`4 |a1| ‖1‖ Σ ‖H ℓ‖ ≤ 1/4` and `(6 |a1| ‖1‖ + a1 / 408) S / 4 ≤ 7 / 256` (`a1 / 408` is at
most `|a1| ‖1‖`, the norm of the unit matrix being at least one). The hypothesis of root 2429
forces `2 √m r2 ≤ 1 / (8 |a1| ‖1‖ n)` for the whole box, at `a1 = a β` a half side at most
`1 / (8 a β ‖1‖ n)`. Here `r2` is bounded by `r1` and the radii of the mass errors alone,
which hold no coupling.

## The controls

`y = y'`: the half difference is zero, the hypothesis reads `0 ≤ 1/2`, and both sides of the
conclusion are equal. The statement of root 2429 follows from this one: the two sums are at
most `n r²` and `n r` at every pair of the box.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): at the level
below the top, `MidConvexOn` (root 868) of the chart potential `stepChartPot` (root 2591) of
the second step at the whole weight of the first block level on the chart box of a region
with a half side free of the coupling, which root 2593 and the member (a1) of the class of
a level take as their hypothesis. This statement is its regional input at the outsides of
the good fields, at near pairs. For the first clause of `CoverAnnulusOrdersLayer2AHyp` (root
2371), the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`firstBlockLevel_chart_midpoint_of_small_pair`.

## The proofs

The proof of root 2429 with the sums of the pair in the place of their bounds by the half
side. The text is taken letter for letter from the source of root 2429 by the generator
`proofplan_1219/vf/gen_of_body.cjs`, with exact replacements: the name, the head comment,
the four lines of the hypothesis, the blocks that bound the sums by the half side (taken
out), and the derivation of `x + 2 K₁ ≤ 1/2` from the hypothesis at the pair.

## The domain of the statements

As in root 2429: a compact connected simple Lie group in the frame of the library with
`RegChartCoarseDefect` and `RegChartKernelDefect` (roots 2377 and 2402 hold them for the
groups of the representation dimension two with `PeakNormaliserLaw`), three lattices
`Nf = 2 N1`, `N1 = 2 N2`, two regions with the sites of the blocks of `Λ2` in `Λ1`.
-/

set_option autoImplicit false

namespace Aperanton.FirstBlockLevelChartMidpointAtAPairWhoseHalfDifferenceHasSmallSums4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
open Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
open Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D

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
open private NormMidTuple_lbrc normMidTuple_mul_lbrc normMidTuple_weaken_lbrc
  MidpointBounded_lbrc link_normMidTuple_fwd_inv_lbrc lassoPlaq_midpointBounded_lbrc
  stapledRibbon_midpointBounded_lbrc twoCellPlaqRms_lbrc twoCellLinkRms_lbrc
  twoCellRms_sum_sq_eq_lbrc wire1Curl_lbrc covPlaqCurl_lbrc
  fwdTransPath_one_of_tree_one_lbrc stapledPathHolonomy_congr_twoCells_lbrc
  wilsonAction4D_collar_midpoint_lbrc stapledLinkAct_active_midpoint_lbrc
  nonTree_covPlaq_wire1_coercive_lbrc blockFibreFields_basic_lbrc
  extendTreeOne_mem_tree_lbrc frobNorm_smul_real_lbrc shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The chart potential of the first block level alone at a pair with small sums -/

set_option maxHeartbeats 3200000 in
-- Two regional statements are instantiated at the three fields of a regional chart; the
-- elaboration exceeds the default limit as the welds of those statements do.
/-- **THE MIDPOINT INEQUALITY OF THE CHART POTENTIAL OF THE FIRST BLOCK LEVEL ALONE AT A PAIR
    WHOSE HALF DIFFERENCE HAS SMALL SUMS.** The statement of root 2429
    (`firstBlockLevel_chart_midpoint`) with its hypothesis of smallness read at the pair:
    with `H = regChartHalfDiff` the half difference of the chart triple of `y`, `y'` it asks
    `(6 |a1| ‖1‖ + a1 / 408) Σ ‖H ℓ‖² + 4 |a1| ‖1‖ Σ ‖H ℓ‖ ≤ 1/2`, where root 2429 asks
    `(6 |a1| ‖1‖ + a1 / 408) n r² + 4 |a1| ‖1‖ n r ≤ 1/2` with `r = 2 √m r2` the bound of
    every `‖H ℓ‖` on the box. The conclusion is that of root 2429:
    `F1 V10 + D2 ((y + y') / 2) ≤ (F1 V1p + F1 V1m + D2 y + D2 y') / 2 - (κ / 8) Σ (y - y')²`.
    The half side `r2 ≤ r1` of the box enters no inequality with the number `n` of the
    links. -/
theorem firstBlockLevel_chart_midpoint_of_small_pair (L : IsCompactConnectedSimpleLieGroup G)
    (hS : RegChartCoarseDefect L) (hK : RegChartKernelDefect L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
        [∀ μ, NeZero (Nf μ)]
        (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * N1 μ)
        (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
        {a1 a2 β r1 r2 rp1 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ϑ1 ϑ2 σ2 ω2 κ e1 p0 n : ℝ}
        (W_bg_Λ : NonTreeIn4D N1 Nf hNf Λ1 → G) (W_out : NonTreeOut4D N1 Nf hNf Λ1 → G)
        (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
        (V1p V1m V10 : Link4D N1 → G) (V2 : Link4D N2 → G)
        (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ),
        (∀ z : Site4D N1, fineBlock4D hN1 z ∈ Λ2 → z ∈ Λ1) →
        4 ≤ a1 → 373280 * a1 ≤ β → 0 < r1 → 0 ≤ rp1 → 0 ≤ ra1 → 0 ≤ ϑ1 → ϑ1 ≤ 1 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ r_0 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1 ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ϑ1 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1) ^ 2 ≤
          ϑ1 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) ^ 2 ≤ ϑ1 / 10 ^ 13 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks N1 1 Λ1 →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ1 W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * rp1) →
        AlignedOnActive L hNf Λ1 W_bg_Λ W_out ra1 V1p →
        AlignedOnActive L hNf Λ1 W_bg_Λ W_out ra1 V1m →
        AlignedOnActive L hNf Λ1 W_bg_Λ W_out ra1 V10 →
        (∀ ℓ : Link4D N1, ℓ ∉ regActiveCoarseLinks N1 Λ1 → V1p ℓ = V10 ℓ ∧ V1m ℓ = V10 ℓ) →
        (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks N1 2 Λ1 → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ1 W_bg_Λ W_out) e).1.1 - 1) ≤ ρ1) →
        (∀ ℓ ∈ regActiveCoarseLinks N1 Λ1, frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤
            ρc1) →
        (∀ ℓ : Link4D N1,
          carrierOnto L (V1p ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y ℓ) →
        (∀ ℓ : Link4D N1,
          carrierOnto L (V1m ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y' ℓ) →
        (∀ ℓ : Link4D N1, carrierOnto L (V10 ℓ) =
          regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2) ℓ) →
        fineMassErr a1 β ρ1
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
            (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 ≤ a1 / 17408 →
        0 ≤ 128 * fineMassErr a1 β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr a1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 →
        128 * fineMassErr a1 β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr a1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 ≤
          6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) →
        4 ≤ a2 → 0 ≤ σ2 → σ2 < 1 → 0 ≤ ω2 → σ2 * (1 + ω2) ≤ ω2 →
        0 ≤ r2 → r2 ≤ r1 → 0 ≤ rp2 → 0 ≤ ra2 → 0 ≤ ϑ2 → ϑ2 ≤ 1 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) + 10 * rp2 ≤ 1 / 10 ^ 8 →
        2 * ra2 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ 1 / 10 ^ 8 →
        2 * ra2 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ ϑ2 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) + 10 * rp2) ^ 2 ≤
          ϑ2 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) ^ 2 ≤ ϑ2 / 10 ^ 13 →
        (∀ p : Plaquette4D N1,
          fineBlock4D hN1 p.1 ∈ regCollarBlocks N2 1 Λ2 →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) p).1.1 - 1) ≤
            2 * rp2) →
        AlignedOnActive L hN1 Λ2 W1_bg_Λ W1_out ra2 V2 →
        (∀ e : Link4D N1, fineBlock4D hN1 e.1 ∈ regCollarBlocks N2 2 Λ2 → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) e).1.1 - 1) ≤
            ρ2) →
        (∀ ℓ ∈ regActiveCoarseLinks N2 Λ2,
          frobNorm ((carrierOnto L (V2 ℓ)).1.1 - 1) ≤ ρc2) →
        regOffChartRatio L hNf Λ1 a1 β W_bg_Λ r1 V10 W_out ≤ p0 →
        (((Finset.univ.filter fun ℓ : Link4D N1 ↦ fineBlock4D hN1 ℓ.1 ∈ Λ2).card : ℝ) ≤ n) →
        (6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + a1 / 408) *
            (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ^ 2) +
          4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ 1 / 2 →
        128 * fineMassErr a1 β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr a1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 +
            kernelMassErr a2 ρ2
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
              ϑ2 ω2 + κ / 2 +
            p0 * (6 * (6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) +
              32 * (2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ^ 2 *
                n) ≤ e1 →
        0 ≤ e1 →
        65900 * e1 + 186640 * a2 ≤ (1 - 6 * p0) * (a1 / 9792) →
        256 * e1 ≤ a2 / 17 * σ2 →
        (∀ j, y j ∈ Set.Icc (-r2) r2) → (∀ j, y' j ∈ Set.Icc (-r2) r2) →
        -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V10 W_out) +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
              (fun j ↦ (y j + y' j) / 2) ≤
          (-Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1p W_out) +
              -Real.log (regTreeGaugePartition G hNf Λ1 L.carrier.wilsonPlaq a1 β V1m W_out) +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 -
            κ / 8 * ∑ j, (y j - y' j) ^ 2 := by
  obtain ⟨rQ, hrQ_pos, hrQ_lt, hrQ_100, hQmain⟩ :=
    regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple L hS
  obtain ⟨rK, hrK_pos, -, -, hKmain⟩ := hK
  refine ⟨min rQ rK, lt_min hrQ_pos hrK_pos, lt_of_le_of_lt (min_le_left _ _) hrQ_lt,
    (min_le_left _ _).trans hrQ_100, ?_⟩
  intro N2 N1 Nf _ _ _ hN1 hNf Λ1 Λ2 a1 a2 β r1 r2 rp1 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ϑ1 ϑ2
    σ2 ω2 κ e1 p0 n W_bg_Λ W_out W1_bg_Λ W1_out V1p V1m V10 V2 y y'
    hΛ ha1 hβa hr1 hrp1 hra1 hϑ0 hϑ1 hrm1 hρ8 hεn8 hεϑ hρϑ hsϑ
    hplaq1 hal_p hal_m hal_0 heq hbg1 hcbg1 hV1p hV1m hV10 hEh hE0 hE6
    ha2 hσ0' hσ1' hω0' hσω' hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ'
    hplaq2 hal_2 hbg2 hcbg2 hp0 hn hsmall he1 hc1 hq hW hy hy'
  obtain ⟨M1, hM1_norm, -, hY_val, hY'_val, hY0_val, hH1_out, hH1_pars⟩ :=
    regChart_three_fields_chart L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  have ha10 : 0 ≤ a1 := by linarith only [ha1]
  have hrr : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1 :=
    mul_le_mul_of_nonneg_left hr21 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  -- the displacement of the first block field
  obtain ⟨Yc, hYc⟩ : ∃ Yc : Link4D N1 → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      Yc = extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y') := ⟨_, rfl⟩
  have hYmat : ∀ ℓ : Link4D N1, regChartHalfDiff L hN1 Λ2 y y' ℓ = lieMat L (Yc ℓ) :=
    fun ℓ ↦ by
      rw [hYc]
      exact regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' ℓ
  have hYout : ∀ ℓ : Link4D N1, fineBlock4D hN1 ℓ.1 ∉ Λ2 → Yc ℓ = 0 := fun ℓ hz ↦ by
    have h0 := hH1_out ℓ hz
    rw [hYmat ℓ] at h0
    have hn0 : ‖Yc ℓ‖ = 0 := by
      rw [← frobNorm_lieMat L (Yc ℓ), h0, frobNorm_zero]
    exact norm_eq_zero.mp hn0
  -- the sums of the displacement
  obtain ⟨s, hs⟩ : ∃ s : Finset (Link4D N1),
      s = Finset.univ.filter fun ℓ : Link4D N1 ↦ fineBlock4D hN1 ℓ.1 ∈ Λ2 := ⟨_, rfl⟩
  have hsupp : ∀ ℓ : Link4D N1, ℓ ∉ s → Yc ℓ = 0 := fun ℓ hℓ ↦
    hYout ℓ fun hz ↦ hℓ (by
      rw [hs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have eS1 : (∑ ℓ : Link4D N1, ‖Yc ℓ‖) = ∑ ℓ ∈ s, ‖Yc ℓ‖ :=
    (Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by
      rw [hsupp ℓ hℓ, norm_zero]).symm
  have eS2 : (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) = ∑ ℓ ∈ s, ‖Yc ℓ‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by
      rw [hsupp ℓ hℓ, norm_zero, zero_pow two_ne_zero]).symm
  have hcard : ((s.card : ℝ)) ≤ n := by
    rw [hs]
    exact hn
  have hS2n : 0 ≤ ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS1n : 0 ≤ ∑ ℓ : Link4D N1, ‖Yc ℓ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS1sq : (∑ ℓ : Link4D N1, ‖Yc ℓ‖) ^ 2 ≤ n * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    rw [eS1, eS2]
    have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun ℓ ↦ ‖Yc ℓ‖)
    have h2 := mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun ℓ (_ : ℓ ∈ s) ↦ sq_nonneg ‖Yc ℓ‖)
    exact h.trans h2
  -- the curl form of the displacement against its squared norm
  have hq1n : 0 ≤ ∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq24 : (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) ≤
      24 * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    have hpt : ∀ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2 ≤
        4 * (‖Yc (P.1, P.2.1.1)‖ ^ 2 + ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ ^ 2 +
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ ^ 2 + ‖Yc (P.1, P.2.1.2)‖ ^ 2) := by
      intro P
      have h1 : ‖linPlaqCurl Yc P‖ ≤ ‖Yc (P.1, P.2.1.1)‖ +
          ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ +
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ + ‖Yc (P.1, P.2.1.2)‖ := by
        unfold linPlaqCurl
        dsimp only
        have t1 := norm_sub_le (Yc (P.1, P.2.1.1) + Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
          Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)) (Yc (P.1, P.2.1.2))
        have t2 := norm_sub_le (Yc (P.1, P.2.1.1) + Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2))
          (Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1))
        have t3 := norm_add_le (Yc (P.1, P.2.1.1)) (Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2))
        linarith only [t1, t2, t3]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith only [h2, sq_nonneg (‖Yc (P.1, P.2.1.1)‖ -
          ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖),
        sq_nonneg (‖Yc (P.1, P.2.1.1)‖ - ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖),
        sq_nonneg (‖Yc (P.1, P.2.1.1)‖ - ‖Yc (P.1, P.2.1.2)‖),
        sq_nonneg (‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ -
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖),
        sq_nonneg (‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ - ‖Yc (P.1, P.2.1.2)‖),
        sq_nonneg (‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ - ‖Yc (P.1, P.2.1.2)‖)]
    have h6 : (∑ P : Plaquette4D N1, (‖Yc (P.1, P.2.1.1)‖ ^ 2 +
          ‖Yc (shiftSite4D P.1 P.2.1.1, P.2.1.2)‖ ^ 2 +
          ‖Yc (shiftSite4D P.1 P.2.1.2, P.2.1.1)‖ ^ 2 + ‖Yc (P.1, P.2.1.2)‖ ^ 2)) =
        6 * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 :=
      sum_plaq_four_links_eq (fun ℓ ↦ ‖Yc ℓ‖ ^ 2)
    have hsum := Finset.sum_le_sum
      fun P (_ : P ∈ (Finset.univ : Finset (Plaquette4D N1))) ↦ hpt P
    rw [← Finset.mul_sum, h6] at hsum
    linarith only [hsum]
  -- the numbers of the first level
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ, E' = 128 * fineMassErr a1 β ρ1
        (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
        (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
      coarseMassErr a1
        (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
        ϑ1 := ⟨_, rfl⟩
  rw [← hE'] at hE0 hE6 he1
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℝ,
      k1 = |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := ⟨_, rfl⟩
  have hk10 : 0 ≤ k1 := by
    rw [hk1]
    exact mul_nonneg (abs_nonneg a1) (frobNorm_nonneg _)
  have e6 : 6 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 6 * k1 := by
    rw [hk1]
    ring
  have e2 : 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 2 * k1 := by
    rw [hk1]
    ring
  have e4 : 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 4 * k1 := by
    rw [hk1]
    ring
  rw [e6] at hE6 hsmall he1
  rw [e2] at he1
  rw [e4] at hsmall
  have hA1 : 0 ≤ a1 / 9792 := by linarith only [ha10]
  -- the second difference of the free energy of the first level
  have hcK : -(a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
        E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2)) ≤
      6 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hE6 hS2n
    have h2 := mul_nonneg hA1 hq1n
    linarith only [h1, h2]
  have hfree := hQmain hN1 hNf Λ1
    (c := a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
      E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2))
    W_bg_Λ W_out V1p V1m V10
    (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) M1 Yc
    ha1 hβa hr1.le hrp1 hra1 hϑ0 hϑ1
    (hrm1.trans (min_le_left _ _)) hρ8 hεn8 hεϑ hρϑ hsϑ hplaq1 hal_p hal_m hal_0 heq
    hbg1 hcbg1
    (fun ℓ ↦ by
      have h := hM1_norm ℓ
      rw [hYmat ℓ, frobNorm_lieMat] at h
      linarith only [h, hrr])
    (fun ℓ ↦ by
      rw [hV1p ℓ, ← hYmat ℓ]
      exact hY_val ℓ)
    (fun ℓ ↦ by
      rw [hV1m ℓ, ← hYmat ℓ]
      exact hY'_val ℓ)
    (fun ℓ ↦ by
      rw [hV10 ℓ]
      exact hY0_val ℓ)
    (fun ℓ hℓ ↦ hYout ℓ fun h ↦
      hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hΛ ℓ.1 h)⟩))
    hEh hr1
    (by rw [hE'])
    (by
      rw [e6]
      exact hcK)
  rw [e6, e2] at hfree
  unfold regFreeSecondDiff at hfree
  -- the kernel form of the second level
  have hK2 := hKmain hN1 Λ2 W1_bg_Λ W1_out V2 ha2 hσ0' hσ1' hω0' hσω' hr2 hrp2 hra2
    hϑ0' hϑ1'
    ((mul_le_mul_of_nonneg_left hr21 (Real.sqrt_nonneg _)).trans
      (hrm1.trans (min_le_right _ _)))
    hρ8' hεn8' hεϑ' hρϑ' hsϑ' hplaq2 hal_2 hbg2 hcbg2 y y' hy hy'
  rw [← hYc] at hK2
  -- the squared norm from the curl form and the wire
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : Link4D N2 → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      ∀ ℓ, Y0 ℓ = 0 := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  have hF3 := fine_norm_le_curl_add_wire_add_coarse hN1
    (regChartHalfDiffEucl L hN1 Λ2 y y') Y0
  rw [← hYc] at hF3
  have eW : (∑ ℓ : Link4D N2,
        ‖Y0 ℓ - linLongTwoStep Yc (dblSite4D (Nf := N1) ℓ.1) ℓ.2‖ ^ 2) =
      ∑ ℓ : Link4D N2, ‖linLongTwoStep Yc (dblSite4D (Nf := N1) ℓ.1) ℓ.2‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [hY0 ℓ, zero_sub, norm_neg]
  have eK : (∑ ℓ : Link4D N2, ‖Y0 ℓ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [hY0 ℓ, norm_zero, zero_pow two_ne_zero]
  rw [eW, eK] at hF3
  have eS1' : (∑ w : NonTreeLink4D N2 N1, ‖regChartHalfDiffEucl L hN1 Λ2 y y' w‖ ^ 2) =
      ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    rw [hYc]
    exact (sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y')).symm
  rw [eS1'] at hK2
  -- the squared distance of the points
  have hy4 : (∑ j, (y j - y' j) ^ 2) = 4 * ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 := by
    have hE : (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) =
        ∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [hYmat ℓ, frobNorm_lieMat]
    rw [hE, hH1_pars]
    ring
  -- the loss of the chart complement
  have hpn := (regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ1 a1 β W_bg_Λ hr1
    (lt_of_le_of_lt (hrm1.trans (min_le_left _ _)) hrQ_lt) V10 W_out).2.1
  have hx0 : 0 ≤ 6 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) +
      (a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
        E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2)) := by linarith only [hcK]
  have hK10 : 0 ≤ 2 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖) :=
    mul_nonneg (by linarith only [hk10]) hS1n
  have hsm : 6 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2) +
        (a1 / 9792 * (∑ P : Plaquette4D N1, ‖linPlaqCurl Yc P‖ ^ 2) -
          E' * (∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2)) +
        2 * (2 * k1 * (∑ ℓ : Link4D N1, ‖Yc ℓ‖)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hq24 hA1
    have h2 := mul_nonneg hE0 hS2n
    have eY2 : (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ^ 2) =
        ∑ ℓ : Link4D N1, ‖Yc ℓ‖ ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [hYmat ℓ, frobNorm_lieMat]
    have eY1 : (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) =
        ∑ ℓ : Link4D N1, ‖Yc ℓ‖ :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [hYmat ℓ, frobNorm_lieMat]
    rw [eY2, eY1] at hsmall
    linarith only [h1, h2, hsmall]
  have hG := exp_mul_cosh_sub_one_le hx0 hK10 hsm
  exact level_alone_arith (A1 := a1 / 9792) (B2 := a2 / 17 * σ2) (R2 := 186640 * a2)
    (κ := κ) (e1 := e1) (p0 := p0) (k6 := 6 * k1) (k2 := 2 * k1) (n := n)
    hq1n (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS2n hA1 hE0
    (by linarith only [hk10]) hpn hp0 hS1sq he1 hc1 hq hW (by linarith only [hF3])
    (by linarith only [hG]) hfree hK2 hy4

end

end Aperanton.FirstBlockLevelChartMidpointAtAPairWhoseHalfDifferenceHasSmallSums4D
