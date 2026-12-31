/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D
import Aperanton.FirstBlockLevelChartMidpointAtAPairWhoseHalfDifferenceHasSmallSums4D
/-!
# The midpoint clause of the first block level from the collar, at a pair with small sums

Namespace
`Aperanton.FirstBlockLevelMidpointClauseFromTheCollarAtAPairWithSmallSums4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`firstBlockLevel_chart_midpoint_of_small_pair` (module
`FirstBlockLevelChartMidpointAtAPairWhoseHalfDifferenceHasSmallSums4D`); the statements of
root 2627 on the fields with no bad cell: `exists_thresholds_of_radii`,
`weightCondFluctExpect_cellsBadInd_le`, `exists_good_field_cut`, `collar_of_no_bad_cell`,
`alignedOnActive_of_near`, `frobNorm_regChart_triple_sub_le`;
`stepChartPot_firstBlockWeight_midpoint_of_relative` of root 2618; `Relative` of root 1704;
`stepChartPot` of root 2591; `regChartHalfDiff` of root 2358.

## What it proves

`stepChartPot_firstBlockWeight_midpoint_of_clean_collar_of_small_pair`: THE CLOSING STATEMENT
OF ROOT 2627 WITH THE HYPOTHESIS OF SMALLNESS OF ROOT 2429 READ AT THE PAIR. For a group with
`RegChartCoarseDefect` and `RegChartKernelDefect`, `0 < a ≤ 1 / (10¹⁷ d²)`: there is `r_0`
and, for radii `r1`, `rp1`, `ral` with `√m r1 ≤ r_0`, there are `D₀`, `c_gain`, `T_c_max`,
`β_c` with: for lattices `Nf = 2 N1`, `N1 = 2 N2`, regions `Λ2`, `Λ1` and three first-block
fields that are the chart fields of `Λ2` at `y`, `y'` and at their midpoint `V10`, under the
hypotheses of root 2627 with
`(6 |a β| ‖1‖ + a β / 408) Σ ‖H ℓ‖² + 4 |a β| ‖1‖ Σ ‖H ℓ‖ ≤ 1/2`
(`H = regChartHalfDiff`, the half difference of the triple) in the place of the smallness in
the half side of the box: with `P = stepChartPot` of `Λ2` at the fine weight of the first
block level, `w = 4 · 8 (1/2)^J (exp K₁ - exp (-K₁)) exp K₁`,
`p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4))` and `x = max (K + K₁² / 2 + sd) 0`:
`P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
p (exp x cosh (x + w / 2 + 2 K₁) - 1)`.

## The row

Root 2627 holds this inequality with the hypotheses of root 2429 that do not read the
outside of `Λ1`, the smallness in the half side of the box among them. The statement of root
2429 with that smallness read at the pair is on file
(`firstBlockLevel_chart_midpoint_of_small_pair`). Here the closing statement of root 2627 is
proved from it, so that its hypotheses hold no inequality between the half side `r2` of the
chart box of `Λ2` and the number `n` of the links.

## The constants at the values the hypotheses force

As in root 2627: `p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4))`, the cells those of the
`3`-collar of the `2`-collar of `Λ1`; `c_gain = 22 a b² / 9000` at the thresholds of root
2627 for `a ≤ 1/22`. The hypothesis at the pair holds at every pair with
`Σ (y - y')² ≤ 1 / (64 (|a β| ‖1‖ + 1)² (n + 1))`.

## The controls

`y = y'`: `K₁ = 0`, `w = 0`, the hypothesis at the pair reads `0 ≤ 1/2`, and the statement
reads `P y ≤ P y + p (exp x cosh x - 1)`, `x = max (K + sd) 0`. The statement of root 2627
follows from this one: the two sums are at most `n r²` and `n r` at every pair of the box.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): at the level
below the top, `MidConvexOn` (root 868) of `stepChartPot` (root 2591) of the second step at
the whole weight of the first block level on the chart box of a region with a half side
free of the coupling, by root 2636 from this inequality at near pairs. For the first clause
of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`stepChartPot_firstBlockWeight_midpoint_of_clean_collar_of_small_pair`.

## The proofs

The proof of the closing statement of root 2627, with the regional statement at the pair in
the place of that of root 2429. The text is written by the generator
`proofplan_1219/vf/gen_og_body.cjs` from the generator of the fourth part of root 2627
(`gen_oc_p4.cjs`): the hypothesis lines of root 2429 letter for letter from its source with
`a1` written `a β`, the four lines of the smallness replaced by the sums of the pair, the
name, the head comment and the regional statement called.

## The domain of the statements

As in root 2627: a compact connected simple Lie group in the frame of the library with
`RegChartCoarseDefect` and `RegChartKernelDefect`, the sharpness `a β` with
`0 < a ≤ 1 / (10¹⁷ d²)` and `β ≥ β_c`, three lattices `Nf = 2 N1`, `N1 = 2 N2`.
-/

set_option autoImplicit false

namespace Aperanton.FirstBlockLevelMidpointClauseFromTheCollarAtAPairWithSmallSums4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet regOutProj
  regTreeGaugePartition regTreeGaugeCondExpect stepSetCondExpect_regNonTree_eq_treeGauge)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect)
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D (regOffChartRatio)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_wilson stepChartPot)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.WeightOfTheOutsidesWhereTheConditionalShareOfAnEventIsLargeByMarkovsInequality4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (AlignedOnActive regChartHalfDiff)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (pairDeficit)
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
  (measurableSet_badCellSection)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChart_three_fields_chart RegChartCoarseDefect fineMassErr coarseMassErr)
open Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
  (RegChartKernelDefect kernelMassErr)
open Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D
  (firstBlockLevel_chart_midpoint)
open Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D
  (stepChartPot_firstBlockWeight_midpoint_of_relative)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D (concentricBlockBall4D)
open Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D
open Aperanton.FirstBlockLevelChartMidpointAtAPairWhoseHalfDifferenceHasSmallSums4D
  (firstBlockLevel_chart_midpoint_of_small_pair)

/-! ## Section 1. The midpoint inequality at the whole first-level weight at a small pair -/

set_option maxHeartbeats 3200000 in
-- The statements of roots 2429 and 2618 are instantiated with about sixty hypotheses each;
-- the elaboration exceeds the default limit as the welds of those statements do.
/-- **THE MIDPOINT INEQUALITY OF THE CHART POTENTIAL OF THE SECOND STEP AT THE WHOLE WEIGHT OF
    THE FIRST BLOCK LEVEL, FROM THE COLLAR OF THE REGION, AT A PAIR WHOSE HALF DIFFERENCE HAS
    SMALL SUMS.** The statement of root 2627
    (`stepChartPot_firstBlockWeight_midpoint_of_clean_collar`) with the hypothesis of smallness
    of root 2429 read at the pair: with `H = regChartHalfDiff` the half difference of the chart
    triple of `y`, `y'` it asks
    `(6 |a β| ‖1‖ + a β / 408) Σ ‖H ℓ‖² + 4 |a β| ‖1‖ Σ ‖H ℓ‖ ≤ 1/2`. The conclusion is that of
    root 2627: with `P = stepChartPot` of `Λ2` at the fine weight of the first block level and
    `w = 4 · 8 (1/2)^J (exp K₁ - exp (-K₁)) exp K₁`:
    `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
    p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, `x = max (K + K₁² / 2 + sd) 0`,
    `p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4))`. The half side `r2 ≤ r1` of the box
    enters no inequality with the number `n` of the links. -/
theorem stepChartPot_firstBlockWeight_midpoint_of_clean_collar_of_small_pair
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hS : RegChartCoarseDefect L) (hK : RegChartKernelDefect L)
    {a : ℝ} (ha_pos : 0 < a) (ha_max : a ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {r1 rp1 ral : ℝ}, 0 < r1 → Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ r_0 →
        0 < rp1 → 0 < ral →
      ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
        0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
        [∀ μ, NeZero (Nf μ)]
        (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * N1 μ)
        (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
        {a2 β r2 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ρV ϑ1 ϑ2 σ2 ω2 κ e1 p0 n K₁ K sd T_c : ℝ}
        (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
        (V1p V1m V10 : Link4D N1 → G) (V2 : Link4D N2 → G)
        (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ)
        {z : Site4D N1} {I R J : ℕ},
        (∀ z : Site4D N1, fineBlock4D hN1 z ∈ Λ2 → z ∈ Λ1) →
        4 ≤ a * β → 373280 * (a * β) ≤ β → 0 ≤ ϑ1 → ϑ1 ≤ 1 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1 ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ϑ1 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1) ^ 2 ≤
          ϑ1 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) ^ 2 ≤ ϑ1 / 10 ^ 13 →
        (∀ ℓ : Link4D N1, ℓ ∉ regActiveCoarseLinks N1 Λ1 → V1p ℓ = V10 ℓ ∧ V1m ℓ = V10 ℓ) →
        (∀ ℓ ∈ regActiveCoarseLinks N1 Λ1, frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤
            ρc1) →
        (∀ ℓ : Link4D N1,
          carrierOnto L (V1p ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y ℓ) →
        (∀ ℓ : Link4D N1,
          carrierOnto L (V1m ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y' ℓ) →
        (∀ ℓ : Link4D N1, carrierOnto L (V10 ℓ) =
          regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2) ℓ) →
        fineMassErr (a * β) β ρ1
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
            (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 ≤ (a * β) / 17408 →
        0 ≤ 128 * fineMassErr (a * β) β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr (a * β)
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 →
        128 * fineMassErr (a * β) β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr (a * β)
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 ≤
          6 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) →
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
        (((Finset.univ.filter fun ℓ : Link4D N1 ↦ fineBlock4D hN1 ℓ.1 ∈ Λ2).card : ℝ) ≤ n) →
        (6 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + (a * β) / 408) *
            (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ^ 2) +
          4 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ 1 / 2 →
        128 * fineMassErr (a * β) β ρ1
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
            coarseMassErr (a * β)
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
              ϑ1 +
            kernelMassErr a2 ρ2
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
              ϑ2 ω2 + κ / 2 +
            p0 * (6 * (6 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) +
              32 * (2 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ^ 2 *
                n) ≤ e1 →
        0 ≤ e1 →
        65900 * e1 + 186640 * a2 ≤ (1 - 6 * p0) * ((a * β) / 9792) →
        256 * e1 ≤ a2 / 17 * σ2 →
        (∀ j, y j ∈ Set.Icc (-r2) r2) → (∀ j, y' j ∈ Set.Icc (-r2) r2) →
        2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ K₁ →
        3 / 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ j, (y j - y' j) ^ 2) ≤ K →
        sd = regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
              (fun j ↦ (y j + y' j) / 2) -
            (regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 +
            κ / 8 * ∑ j, (y j - y' j) ^ 2 →
        Relative L a β hNf z I R J V10 →
        (∀ x : Site4D N1, x ∈ concentricBlockBall4D z R → x ∈ Λ1) →
        (∀ e : Link4D N1, I + 2 < siteInfDist z e.1 → V1p e = V10 e) →
        2 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁ ≤ 1 →
        ral + 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ ra1 →
        0 ≤ ρV → ρV + 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ρ1 →
        (∀ ℓ : Link4D N1, ℓ.1 ∈ regCollarBlocks N1 2 Λ1 →
          frobNorm ((carrierOnto L (V10 ℓ)).1.1 - 1) ≤ ρV) →
        0 ≤ T_c → T_c ≤ T_c_max →
        (∀ P_c : Plaquette4D N1,
          P_c.1 ∈ regCollarBlocks N1 (D₀ + 4)
            (regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V10 P_c) ≤ T_c) →
        β_c ≤ β → 0 < p0 →
        (1 + 1 / p0) * (((regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)).card : ℝ) *
          Real.exp (-(c_gain * β / 4))) < 1 →
        stepChartPot L hN1 Λ2 a2
            (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
              (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2
            (fun j ↦ (y j + y' j) / 2) ≤
          (stepChartPot L hN1 Λ2 a2
              (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
                (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y +
            stepChartPot L hN1 Λ2 a2
              (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
                (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2 y') / 2 -
            κ / 8 * ∑ j, (y j - y' j) ^ 2 +
            (4 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁) ^ 2 / 8 +
            (1 + 1 / p0) * (((regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)).card : ℝ) *
                Real.exp (-(c_gain * β / 4))) *
              (Real.exp (max (K + K₁ ^ 2 / 2 + sd) 0) *
                Real.cosh (max (K + K₁ ^ 2 / 2 + sd) 0 +
                  (4 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁) / 2 +
                  2 * K₁) - 1) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hmain⟩ :=
    firstBlockLevel_chart_midpoint_of_small_pair L hS hK
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro r1 rp1 ral hr1 hrm1 hrp1 hral
  obtain ⟨δ_f, δ_w, hδf, hδw, hgap, hdel, hrsf_b, hrplaq_b, hralign_b⟩ :=
    exists_thresholds_of_radii L hr1 hrp1 hral
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc, hβc, hcost⟩ :=
    weightCondFluctExpect_cellsBadInd_le L ha_pos ha_max hδf hgap
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc, hβc, ?_⟩
  intro N2 N1 Nf _ _ _ hN1 hNf Λ1 Λ2 a2 β r2 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ρV ϑ1 ϑ2 σ2 ω2 κ e1 p0 n
    K₁ K sd T_c W1_bg_Λ W1_out V1p V1m V10 V2 y y' z I R J
    hΛ ha1 hβa hϑ0 hϑ1 hρ8 hεn8 hεϑ hρϑ hsϑ heq hcbg1 hV1p hV1m hV10 hEh hE0 hE6
    ha2 hσ0' hσ1' hω0' hσω' hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ'
    hplaq2 hal_2 hbg2 hcbg2 hn hsmall he1 hc1 hq hW hy hy'
    hK₁ hKk hsd hrel hΛ1 hloc hsmall' hra hρV hρ1 hVnear hTc0 hTcle hVdef hβ hp0 hp1
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  -- the radii
  have hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r1 <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) := lt_of_le_of_lt hrm1 hr0_lt
  have hrm10 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ 1 / 10 := by
    linarith only [hrm1, hr0_100]
  have hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ 1 / 4 := by
    have h1 : Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r1 := mul_le_mul_of_nonneg_left hr21 hsq0
    linarith only [h1, hrm1, hr0_100]
  have hδ0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 :=
    mul_nonneg (mul_nonneg zero_le_two hsq0) hr2
  have hra1 : 0 ≤ ra1 := by linarith only [hra, hral, hδ0]
  -- the cut of the good fields and its mean
  have hP := hcost hNf (regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)) V10 hTc0 hTcle hVdef hβ
  obtain ⟨χ, hχm, hχ01, hχp, hχgood⟩ := exists_good_field_cut L hNf Λ1
    (regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)) (regCollarBlocks_three_subset_three_two Λ1)
    hδf hδw hdel hrsf_b hr1 hr_lt hp0 V10 hP
  have hWc := continuous_wilsonBoltzmann4D G (N := Nf) hs β
  have hWpos : ∀ U : Link4D Nf → G, 0 < wilsonBoltzmann4D L.carrier.wilsonPlaq β U := fun U ↦
    wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β U
  have hex : ∃ U, χ U = 0 := by
    by_contra hne
    have hall : ∀ U, χ U = 1 := fun U ↦ (hχ01 U).resolve_left fun h0 ↦ hne ⟨U, h0⟩
    have hfun : χ = fun _ ↦ (1 : ℝ) := funext hall
    have hone : weightCondFluctExpect G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq (a * β)
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) χ V10 = 1 := by
      rw [hfun, ← stepSetCondExpectW_true_eq G hs (a * β)
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (fun _ ↦ (1 : ℝ)) V10
        (fun _ : Link4D Nf ↦ (1 : G))]
      exact stepSetCondExpectW_const G hs (a * β) hWc hWpos (fun _ : Link4D Nf ↦ True) 1 V10
        (fun _ : Link4D Nf ↦ (1 : G))
    linarith only [hχp, hone, hp1]
  have hp : 0 ≤ (1 + 1 / p0) *
      (((regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)).card : ℝ) *
        Real.exp (-(c_gain * β / 4))) := by positivity
  refine stepChartPot_firstBlockWeight_midpoint_of_relative L hN1 hNf Λ1 Λ2 hr2 hr4 W1_bg_Λ
    W1_out V1p V1m V10 V2 y y' hy hy' hV1p hV1m hV10 hK₁ hKk hsd hrel hΛ1 hloc hsmall' hχm hχ01
    hex hp hχp fun U hU ↦ ?_
  -- root 2429 at the outside of a good field
  obtain ⟨hnb, hoff⟩ := hχgood U hU
  obtain ⟨-, hpl, hal0, hbg⟩ := collar_of_no_bad_cell L hNf Λ1 hδf hδw hdel hrsf_b hrplaq_b
    hralign_b hrm10 hρV hVnear hnb
  have hnear := fun ℓ : Link4D N1 ↦ frobNorm_regChart_triple_sub_le L hN1 Λ2 hr2 hr4 W1_bg_Λ
    W1_out V1p V1m V10 y y' hy hy' hV1p hV1m hV10 ℓ
  have halp := alignedOnActive_of_near L hNf Λ1 (fun u ↦ canonicalCoarseBg hNf V10 u.1)
    (regOutProj hNf Λ1 U) hal0 (fun ℓ _ ↦ (hnear ℓ).1) hra
  have halm := alignedOnActive_of_near L hNf Λ1 (fun u ↦ canonicalCoarseBg hNf V10 u.1)
    (regOutProj hNf Λ1 U) hal0 (fun ℓ _ ↦ (hnear ℓ).2) hra
  have hal0' := alignedOnActive_of_near L hNf Λ1 (fun u ↦ canonicalCoarseBg hNf V10 u.1)
    (regOutProj hNf Λ1 U) hal0 (V' := V10)
    (δ := 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)
    (fun ℓ _ ↦ by
      rw [sub_self, frobNorm_zero]
      linarith only [hδ0]) hra
  exact hmain hN1 hNf Λ1 Λ2 (fun u ↦ canonicalCoarseBg hNf V10 u.1) (regOutProj hNf Λ1 U)
    W1_bg_Λ W1_out V1p V1m V10 V2 y y'
    hΛ ha1 hβa hr1 hrp1.le hra1 hϑ0 hϑ1 hrm1 hρ8 hεn8 hεϑ hρϑ hsϑ hpl halp halm hal0' heq
    (fun e he ↦ (hbg e he).trans hρ1) hcbg1 hV1p hV1m hV10 hEh hE0 hE6 ha2 hσ0' hσ1' hω0' hσω'
    hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ' hplaq2 hal_2 hbg2 hcbg2 hoff hn
    hsmall he1 hc1 hq hW hy hy'

end

end Aperanton.FirstBlockLevelMidpointClauseFromTheCollarAtAPairWithSmallSums4D
