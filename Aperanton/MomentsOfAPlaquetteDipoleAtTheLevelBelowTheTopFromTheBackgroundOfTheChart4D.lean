/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
import Aperanton.ChartModulusOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevelOnTheChartBox4D
import Aperanton.ChartModulusAtTheLevelBelowTheTopInTheLettersOfTheLadder4D

/-!
# The moments of a plaquette dipole at the level below the top of a ladder, from the background
# of the chart

Namespace
`Aperanton.MomentsOfAPlaquetteDipoleAtTheLevelBelowTheTopFromTheBackgroundOfTheChart4D`.

## What it binds

The centred hyperbolic cosine of a weighted sum of functions of the plaquettes under the weight
of a level of a ladder, from a modulus of the regional chart potential of the step
(`ladderLevel_regChart_plaqDipole_cosh_centred_le`, with the two integrals `regChartNumW`,
`regChartDenW` over the chart set of a region, root 2593); the modulus `κ / 2` of the chart
potential of the second step at the whole weight of the first block level, from hypotheses on
the background of the chart (`stepChartPot_firstBlockWeight_midConvexOn`, root 2645); that
modulus in the letters of the ladder
(`midConvexOn_stepChartPot_towerLevelWeight_below_top`, root 2646).

## What it holds

`belowTop_regChart_plaqDipole_cosh_centred_le`. For a group with `RegChartCoarseDefect` and
`RegChartKernelDefect` and `0 < a ≤ 1 / (10¹⁷ d²)` there are the constants `r_0`, `D`, `A`,
`r`, `c`, `τ`, `b` of root 2645, and for radii `r1`, `rp1`, `ral` with `√m r1 ≤ r_0` the
constants `D₀`, `c_gain`, `T_c_max`, `β_c` of root 2645, such that for EVERY ladder of block
steps (every sharpness sequence `aSeq`, every coarsest lattice `Nc`, every `k`), with the three
lattices `scaleBox4D k Nc`, `scaleBox4D (k + 1) Nc`, `scaleBox4D (k + 1 + 1) Nc` in the places
of the three lattices of root 2645, a region `Λ2` of the lattice of the level `k`, a background
`(W1_bg_Λ, W1_out)` of its chart and a field `V2` of the level `k`:

IF the hypotheses of root 2645 hold (its 64 lines, taken letter for letter from its source),
the top sharpness of the ladder of `k + 1 + 1` steps is `aSeq (k + 1) = a β`, `0 < r2` and
`0 < κ`, THEN for every continuous `F_H` of the field of the level `k + 1` that is the sum over
the plaquettes of `W_p p` times a function `φ p` of the plaquette holonomy, `1`-Lipschitz in
the Frobenius norm, and every real `t`:

    E (cosh (t (F_H - E F_H))) ≤ exp (384 (∑ W_p²) t² / (κ / 2)),

`E F = regChartNumW F / regChartDenW` the conditional mean on the chart set of the region `Λ2`
of the half side `r2`, at the fine weight `towerLevelWeight … (k + 1 + 1) (k + 1)` of the
level `k + 1`, the level below the top of the ladder.

Beside it, `const_div_half`: `384 S t² / (κ / 2) = 768 S t² / κ`, the exponent of the bound in
the letters of `κ`.

## From which hypotheses

Those of root 2645 on the constants of the two levels, on the background of the chart of `Λ2`
and on the field `V2`; `aSeq (k + 1) = a β`; `0 < r2`; `0 < κ`. No hypothesis names a modulus of
a chart potential, a field of the level `k + 1` or a field of the top level. The two conditions
of root 2593 on the half side follow from the hypotheses: `√m r2 ≤ √m r1 ≤ r_0`, with
`r_0` below the radius of the Haar chart and `r_0 ≤ 1/100 ≤ 1/44`.

## The constants at the values the hypotheses force

The bound is `exp (768 (∑ W_p²) t² / κ)` (`const_div_half`). By the hypotheses of root 2645,
`κ / 2 ≤ e1 ≤ a2 σ2 / 4352` and `a2 ≤ a β / 1.8276 · 10⁹`; at the setting of the head of root
2645 (`a2 = a β / (4 · 10⁹)`, `κ = 10⁻⁴ a2`) the bound reads
`exp (3.072 · 10¹⁶ (∑ W_p²) t² / (a β))`: for one plaquette with the weight one, a Gaussian
bound with the variance proxy `6.144 · 10¹⁶ / (a β)`, below one for
`a β ≥ 6.144 · 10¹⁶`. (`κ / 2 ≤ e1`: the other terms of the sum that `e1` bounds are not
negative, `kernelMassErr a2 ρ2 η ϑ2 ω2 = (6 a2 / 17) ω2 η² + 14 a2 ϑ2 + 161256960 a2 ρ2²` with
`a2 ≥ 4`, `ω2 ≥ 0`, `ϑ2 ≥ 0`; `186640 a2 ≤ a β / 9792` from the line of `e1`.) The half
side `r2` of the chart box is at most `r1`. The constants stand before the ladder: they
hold no sharpness sequence, no lattice and no depth.

## The controls

`W_p = 0`: `F_H = 0` and the statement reads `1 ≤ 1`. `t = 0`: the same. The statement at a
ladder whose top sharpness is another number than `a β` is not made: the hypothesis
`aSeq (k + 1) = a β` ties the fine weight of the statement to the weight of root 2645.

## The row

Root 2593 holds the bound for the weight of every level of a ladder from a modulus of the
regional chart potential of the step at that weight. Root 2645 holds the modulus at the whole
weight of the first block level from hypotheses on the background alone, and root 2646 writes
that weight as the weight of the level below the top of a ladder. Searched on 2026-12-25: the
modules that name `ladderLevel_regChart_plaqDipole_cosh_centred_le` are roots 2593 and 2646 (in
its header); no module applies it.

## The field it works towards

The moments of the fields of a level under the weight of that level: for the four-point
conjunct of the second premise (`StressExcessAtLargeRungs`, root 2489) the covariance of the
level below it of two smeared fields is bounded by second and fourth moments of local functions
under the weight of the level (roots 2638, 2647); for the moment clause, the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371). Here the centred exponential moments of a weighted
sum of functions of the plaquettes stand at the level below the top of every ladder of depth at
least two, on the chart set of a region.

## The names it supplies

`const_div_half`; `belowTop_regChart_plaqDipole_cosh_centred_le`.

## The domain of the statement

Every compact connected simple Lie group in the frame of the library with
`RegChartCoarseDefect` and `RegChartKernelDefect` (roots 2377 and 2402 hold them for the groups
of the representation dimension two with `PeakNormaliserLaw`); every ladder of block steps of
depth at least two; the level below its top.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfAPlaquetteDipoleAtTheLevelBelowTheTopFromTheBackgroundOfTheChart4D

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
open Aperanton.FirstBlockLevelMidpointClauseFromTheCollarAtAPairWithSmallSums4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
open Aperanton.MidpointConvexityOnABoxFromTheMidpointInequalityAtItsNearPairs4D
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (relative_selection)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (collar)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D
  (exp_mul_cosh_sub_one_le)
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D (regCollarBlocks_mono
  mem_regCollarBlocks_of_shift)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChartHalfDiffEucl)
open Aperanton.GaussianBoundOfALipschitzPickupOnTheChartSetOfARegionForAnyPositiveFineWeight4D
  (regChartNumW regChartDenW ladderLevel_regChart_plaqDipole_cosh_centred_le)
open Aperanton.ChartModulusOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevelOnTheChartBox4D
  (stepChartPot_firstBlockWeight_midConvexOn)
open Aperanton.ChartModulusAtTheLevelBelowTheTopInTheLettersOfTheLadder4D
  (midConvexOn_stepChartPot_towerLevelWeight_below_top)

noncomputable section

/-! ## Section 1. The constant of the bound -/

/-- **`const_div_half`.** `384 S t² / (κ / 2) = 768 S t² / κ`: the exponent of the bound of
    Section 2 in the letters of `κ`. -/
theorem const_div_half (S t κ : ℝ) :
    384 * S * t ^ 2 / (κ / 2) = 768 * S * t ^ 2 / κ := by
  rw [div_div_eq_mul_div]
  ring

/-! ## Section 2. The level below the top of a ladder -/

/-- **`belowTop_regChart_plaqDipole_cosh_centred_le`.** THE CENTRED HYPERBOLIC COSINE OF A
    WEIGHTED SUM OF FUNCTIONS OF THE PLAQUETTES AT THE LEVEL BELOW THE TOP OF A LADDER, FROM
    HYPOTHESES ON THE BACKGROUND OF THE CHART ALONE. With the constants of root 2645 (they
    stand before the ladder), for a ladder of `k + 1 + 1` block steps whose top sharpness is
    `aSeq (k + 1) = a β`, a region `Λ2` of the lattice of the level `k`, a background of its
    chart and a field `V2` of the level `k` under the hypotheses of root 2645, `0 < r2` and
    `0 < κ`: for a continuous `F_H` that is the sum over the plaquettes of the level `k + 1`
    of `W_p p` times a `1`-Lipschitz function `φ p` of the plaquette holonomy, the conditional
    mean on the chart set of the region, at the weight of the level `k + 1`, of
    `cosh (t (F_H - E F_H))` is at most `exp (384 ∑ W_p² t² / (κ / 2))`. -/
theorem belowTop_regChart_plaqDipole_cosh_centred_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hS : RegChartCoarseDefect L) (hK : RegChartKernelDefect L)
    {a : ℝ} (ha_pos : 0 < a) (ha_max : a ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_0 : ℝ) (D : ℕ) (A r c τ b : ℝ), 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧ 0 < D ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c ∧ 0 < τ ∧ 1 ≤ b ∧
      ∀ {r1 rp1 ral : ℝ}, 0 < r1 → Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ r_0 →
        0 < rp1 → 0 < ral →
      ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
        0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (k : ℕ)
        (hN1 : ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ)
        (Λ1 : Finset (Site4D (scaleBox4D (k + 1) Nc))) (Λ2 : Finset (Site4D (scaleBox4D k Nc)))
        {a2 β r2 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ρb ρV ϑ1 ϑ2 σ2 ω2 κ e1 p0 n c₁ cx : ℝ}
        (W1_bg_Λ : NonTreeIn4D (scaleBox4D k Nc) (scaleBox4D (k + 1) Nc) hN1 Λ2 → G)
        (W1_out : NonTreeOut4D (scaleBox4D k Nc) (scaleBox4D (k + 1) Nc) hN1 Λ2 → G)
        (V2 : Link4D (scaleBox4D k Nc) → G)
        {z : Site4D (scaleBox4D (k + 1) Nc)} {I R J ns : ℕ} (idx : ℕ → ℕ),
        (∀ μ : Fin 4, scaleBox4D (k + 1 + 1) Nc μ = 2 * scaleBox4D (k + 1) Nc μ) →
        (∀ z : Site4D (scaleBox4D (k + 1) Nc), fineBlock4D hN1 z ∈ Λ2 → z ∈ Λ1) →
        4 ≤ a * β →
        373280 * (a * β) ≤ β →
        0 ≤ ϑ1 →
        ϑ1 ≤ 1 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1 ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ϑ1 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1) ^ 2 ≤ ϑ1 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) ^ 2 ≤ ϑ1 / 10 ^ 13 →
        (∀ ℓ ∈ regActiveCoarseLinks (scaleBox4D (k + 1) Nc) Λ1, frobNorm ((nonTreeBgToGroupField L
          (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤ ρc1) →
        fineMassErr (a * β) β ρ1 (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 *
          ρ1 + 2 * ρc1) (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 ≤ (a * β) / 17408 →
        0 ≤ 128 * fineMassErr (a * β) β ρ1 (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) *
          r1)) + 6 * ρ1 + 2 * ρc1) (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 +
          coarseMassErr (a * β) (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1
          + 2 * ρc1) ϑ1 →
        128 * fineMassErr (a * β) β ρ1 (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) +
          6 * ρ1 + 2 * ρc1) (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 + coarseMassErr (a
          * β) (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1) ϑ1 ≤
          6 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) →
        4 ≤ a2 →
        0 ≤ σ2 →
        σ2 < 1 →
        0 ≤ ω2 →
        σ2 * (1 + ω2) ≤ ω2 →
        0 ≤ r2 →
        r2 ≤ r1 →
        0 ≤ rp2 →
        0 ≤ ra2 →
        0 ≤ ϑ2 →
        ϑ2 ≤ 1 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) + 10 * rp2 ≤ 1 / 10 ^ 8 →
        2 * ra2 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ 1 / 10 ^ 8 →
        2 * ra2 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ ϑ2 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) + 10 * rp2) ^ 2 ≤ ϑ2 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) ^ 2 ≤ ϑ2 / 10 ^ 13 →
        (∀ p : Plaquette4D (scaleBox4D (k + 1) Nc), fineBlock4D hN1 p.1 ∈ regCollarBlocks
          (scaleBox4D k Nc) 1 Λ2 → frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
          (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) p).1.1 - 1) ≤ 2 * rp2) →
        AlignedOnActive L hN1 Λ2 W1_bg_Λ W1_out ra2 V2 →
        (∀ e : Link4D (scaleBox4D (k + 1) Nc), fineBlock4D hN1 e.1 ∈ regCollarBlocks (scaleBox4D k
          Nc) 2 Λ2 → frobNorm ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) e).1.1
          - 1) ≤ ρ2) →
        (∀ ℓ ∈ regActiveCoarseLinks (scaleBox4D k Nc) Λ2, frobNorm ((carrierOnto L (V2 ℓ)).1.1 - 1)
          ≤ ρc2) →
        (((Finset.univ.filter fun ℓ : Link4D (scaleBox4D (k + 1) Nc) ↦ fineBlock4D hN1 ℓ.1 ∈
          Λ2).card : ℝ) ≤ n) →
        128 * fineMassErr (a * β) β ρ1 (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) +
          6 * ρ1 + 2 * ρc1) (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) rp1 ϑ1 + coarseMassErr (a
          * β) (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1) ϑ1 +
          kernelMassErr a2 ρ2 (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 +
          2 * ρc2) ϑ2 ω2 + κ / 2 + p0 * (6 * (6 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim)
          (Fin L.repDim) ℂ)) + 32 * (2 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin
          L.repDim) ℂ)) ^ 2 * n) ≤ e1 →
        0 ≤ e1 →
        65900 * e1 + 186640 * a2 ≤ (1 - 6 * p0) * ((a * β) / 9792) →
        256 * e1 ≤ a2 / 17 * σ2 →
        (∀ x : Site4D (scaleBox4D (k + 1) Nc), x ∈ concentricBlockBall4D z R → x ∈ Λ1) →
        (∀ x : Site4D (scaleBox4D (k + 1) Nc), fineBlock4D hN1 x ∈ Λ2 → siteInfDist z x ≤ I + 2) →
        ral + 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ ra1 →
        0 ≤ ρb →
        ρb + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ ρV →
        ρV + 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ρ1 →
        8 * ρV ^ 2 ≤ T_c_max →
        8 * ρV ^ 2 ≤ τ →
        (∀ ℓ : Link4D (scaleBox4D (k + 1) Nc), ℓ.1 ∈ regCollarBlocks (scaleBox4D (k + 1) Nc) (D₀ +
          5) (regCollarBlocks (scaleBox4D (k + 1) Nc) 3 (regCollarBlocks (scaleBox4D (k + 1) Nc) 2
          Λ1)) → frobNorm ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1)
          ≤ ρb) →
        (∀ i < 3 * (J + 1) + 1, ∀ ℓ : Link4D (scaleBox4D (k + 1) Nc), ℓ.1 ∈ regCollarBlocks
          (scaleBox4D (k + 1) Nc) 1 (collar z ns D (idx i)) → frobNorm ((nonTreeBgToGroupField L
          (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤ ρb) →
        β_c ≤ β →
        b ≤ β →
        D + 2 ≤ idx 0 →
        (∀ i, idx i + (D + 2) ≤ idx (i + 1)) →
        (∀ i < 3 * (J + 1) + 1, idx i * (ns + 9) + ns + 4 ≤ R) →
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c * β / 4)) ≤ 1 / 16 →
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ ns ≤ 1 / 16 →
        I ≤ idx 0 * (ns + 9) + ns →
        0 < p0 →
        (1 + 1 / p0) * (((regCollarBlocks (scaleBox4D (k + 1) Nc) 3 (regCollarBlocks (scaleBox4D (k
          + 1) Nc) 2 Λ1)).card : ℝ) * Real.exp (-(c_gain * β / 4))) < 1 →
        0 ≤ κ →
        (a * β) ^ 2 * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ 2 * n ≤ c₁ →
        3 / 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + c₁ / 2 + 1119840 *
          a2 + kernelMassErr a2 ρ2 (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 *
          ρ2 + 2 * ρc2) ϑ2 ω2 / 4 + κ / 8 ≤ cx →
        2592 * ((1 / 2 : ℝ) ^ J) ^ 2 * c₁ + (1 + 1 / p0) * (((regCollarBlocks (scaleBox4D (k + 1)
          Nc) 3 (regCollarBlocks (scaleBox4D (k + 1) Nc) 2 Λ1)).card : ℝ) * Real.exp (-(c_gain * β /
          4))) * (6 * cx + 32 * (1 + 36 * (1 / 2 : ℝ) ^ J) ^ 2 * c₁) ≤ κ / 16 →
        aSeq (k + 1) = a * β → 0 < r2 → 0 < κ →
        ∀ {F_H : (Link4D (scaleBox4D (k + 1) Nc) → carrierRange L) → ℝ}, Continuous F_H →
        ∀ (W_p : Plaquette4D (scaleBox4D (k + 1) Nc) → ℝ)
          (φ : Plaquette4D (scaleBox4D (k + 1) Nc) → carrierRange L → ℝ),
        (∀ (p : Plaquette4D (scaleBox4D (k + 1) Nc)) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        (∀ U : Link4D (scaleBox4D (k + 1) Nc) → carrierRange L,
          F_H U = ∑ p : Plaquette4D (scaleBox4D (k + 1) Nc),
            W_p p * φ p (plaquetteHolonomy4D U p)) →
        ∀ t : ℝ,
          regChartNumW L hN1 Λ2 a2 0 W1_bg_Λ r2 V2 W1_out
              (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β Nc (k + 1 + 1) (k + 1))
              (fun U ↦ Real.cosh (t * (F_H U -
                regChartNumW L hN1 Λ2 a2 0 W1_bg_Λ r2 V2 W1_out
                    (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β Nc (k + 1 + 1)
                      (k + 1)) F_H /
                  regChartDenW L hN1 Λ2 a2 0 W1_bg_Λ r2 V2 W1_out
                    (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β Nc (k + 1 + 1)
                      (k + 1))))) /
              regChartDenW L hN1 Λ2 a2 0 W1_bg_Λ r2 V2 W1_out
                (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β Nc (k + 1 + 1) (k + 1)) ≤
            Real.exp (384 * (∑ p : Plaquette4D (scaleBox4D (k + 1) Nc), (W_p p) ^ 2) * t ^ 2 /
              (κ / 2)) := by
  obtain ⟨r_0, D, A, r, c, τ, b, hr0, hr0lt, hr0le, hD, hA, hr, hr1, hc, hτ, hb, hmain⟩ :=
    stepChartPot_firstBlockWeight_midConvexOn L hS hK ha_pos ha_max
  refine ⟨r_0, D, A, r, c, τ, b, hr0, hr0lt, hr0le, hD, hA, hr, hr1, hc, hτ, hb, ?_⟩
  intro r1 rp1 ral hr1p hr1r0 hrp1 hral
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hT, hβc, hmain2⟩ := hmain hr1p hr1r0 hrp1 hral
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hT, hβc, ?_⟩
  intro aSeq Nc _ k hN1 Λ1 Λ2 a2 β r2 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ρb ρV ϑ1 ϑ2 σ2 ω2 κ e1 p0 n c₁ cx
    W1_bg_Λ W1_out V2 z I R J ns idx g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18
    g19 g20 g21 hr2r1 g23 g24 g25 g26 g27 g28 g29 g30 g31 g32 g33 g34 g35 g36 g37 g38 g39 g40 g41
    g42 g43 g44 g45 g46 g47 g48 g49 g50 g51 g52 g53 g54 g55 g56 g57 g58 g59 g60 g61 g62 g63 g64 hseq
    hr2 hκ F_H hF W_p φ hφ hFH t
  have hm := hmain2 hN1 Λ1 Λ2 W1_bg_Λ W1_out V2 idx g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
    g15 g16 g17 g18 g19 g20 g21 hr2r1 g23 g24 g25 g26 g27 g28 g29 g30 g31 g32 g33 g34 g35 g36 g37
    g38 g39 g40 g41 g42 g43 g44 g45 g46 g47 g48 g49 g50 g51 g52 g53 g54 g55 g56 g57 g58 g59 g60 g61
    g62 g63 g64
  have hle : Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ r_0 :=
    (mul_le_mul_of_nonneg_left hr2r1 (Real.sqrt_nonneg _)).trans hr1r0
  have h44 : Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ 1 / 44 :=
    hle.trans (hr0le.trans (by norm_num))
  exact ladderLevel_regChart_plaqDipole_cosh_centred_le L aSeq β Nc (k + 1 + 1) k hN1 Λ2 a2
    W1_bg_Λ hr2 (lt_of_le_of_lt hle hr0lt) V2 W1_out hF (half_pos hκ)
    (midConvexOn_stepChartPot_towerLevelWeight_below_top L aSeq β Nc k hseq hN1 Λ2 a2 W1_bg_Λ
      W1_out V2 hm) W_p φ hφ h44 hFH t

end

end Aperanton.MomentsOfAPlaquetteDipoleAtTheLevelBelowTheTopFromTheBackgroundOfTheChart4D
