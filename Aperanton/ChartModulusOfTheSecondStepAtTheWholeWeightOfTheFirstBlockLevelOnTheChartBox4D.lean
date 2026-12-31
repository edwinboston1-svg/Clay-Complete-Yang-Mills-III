/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstBlockLevelMidpointClauseFromTheCollarAtAPairWithSmallSums4D
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.MidpointConvexityOnABoxFromTheMidpointInequalityAtItsNearPairs4D
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
import Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
import Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
/-!
# The chart modulus of the second step at the whole weight of the first block level, on the
chart box

Namespace
`Aperanton.ChartModulusOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevelOnTheChartBox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`MidConvexOn` (root 868) and `midConvexOn_of_near` (root 2636); `stepChartPot` (root 2591) at
the fine weight `stepStapledWeight (carrierRange L) (matrixPlaq L) (a β)
(wilsonBoltzmann4D (matrixPlaq L) β)` of the first block level;
`stepChartPot_firstBlockWeight_midpoint_of_clean_collar_of_small_pair` (module
`FirstBlockLevelMidpointClauseFromTheCollarAtAPairWithSmallSums4D`); `relative_selection`
and `Relative` (root 1704) with `collar` (root 1696); `RegChartKernelDefect` and
`kernelMassErr` (root 2402); `exp_mul_cosh_sub_one_le` (root 2429); the statements of root
2635 on a chart triple; `regCollarBlocks_mono`, `mem_regCollarBlocks_of_shift` (root 924).

## What it proves

1. `sub_le_of_kernel_form`: from `D0 + (B W - R q - E S2) ≤ M` with `0 ≤ B`, `0 ≤ W`:
   `D0 - M ≤ R q + E S2`.
2. `stepChartPot_firstBlockWeight_midConvexOn`: THE CHART POTENTIAL OF THE SECOND STEP AT THE
   WHOLE WEIGHT OF THE FIRST BLOCK LEVEL HAS THE MODULUS `κ / 2` ON THE CHART BOX OF A REGION.
   For a group with `RegChartCoarseDefect` and `RegChartKernelDefect` and
   `0 < a ≤ 1 / (10¹⁷ d²)` there are `r_0` and the constants `D`, `A`, `r`, `c`, `τ`, `b` of
   the selection of root 1704, and for radii `r1`, `rp1`, `ral` with `√m r1 ≤ r_0` there are
   `D₀`, `c_gain`, `T_c_max`, `β_c`, with: for three lattices `Nf = 2 N1`, `N1 = 2 N2`, a
   region `Λ2` of the second block lattice whose blocks lie within `I + 2` of a site `z`, a
   region `Λ1` of the first block lattice that holds the sites of the blocks of `Λ2` and the
   ball of the radius `R` about `z`, a background `(W1_bg_Λ, W1_out)` of the chart of `Λ2`
   and a second-level field `V2`:
   IF the hypotheses of root 2429 on the constants and on the background of the second
   level hold (the lines of its statement that read neither the outside of `Λ1`, nor the
   three first-block fields, nor the pair), `ral + 2 √m r2 ≤ ra1`, the background is within
   `ρb` of the unit on the links based in the `(D₀ + 5)`-collar of the `3`-collar of the
   `2`-collar of `Λ1` and in the `1`-collars of the selected collars `collar z ns D (idx i)`,
   `i < 3 (J + 1) + 1`, with `ρb + 2 (2 √m r2) ≤ ρV`, `ρV + (3/2) √m r1 ≤ ρ1`,
   `8 ρV² ≤ T_c_max`, `8 ρV² ≤ τ`; `β ≥ β_c`, `β ≥ b`, and the conditions of the selection
   on `idx`, `ns`, `R`, `J`, `I`; and with `u = (1/2)^J`, `c₁ ≥ (a β)² ‖1‖² n`,
   `cx ≥ (3/2) |a β| ‖1‖ + c₁ / 2 + 1119840 a2 + kernelMassErr / 4 + κ / 8`,
   `p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4)) < 1` and `κ ≥ 0`:
   `2592 u² c₁ + p (6 cx + 32 (1 + 36 u)² c₁) ≤ κ / 16`,
   THEN `MidConvexOn (regBlockFibreDim L hN1 Λ2) (-r2) r2 (stepChartPot L hN1 Λ2 a2
   (stepStapledWeight …) W1_bg_Λ W1_out V2) (κ / 2)`.

The hypotheses name no first-block field, no fine field and no pair of points. The half side
`r2` stands in `r2 ≤ r1`, in the radius conditions of the second level of root 2429, in
`ral + 2 √m r2 ≤ ra1` and in `ρb + 2 (2 √m r2) ≤ ρV`: in no inequality with the number `n`
of the links or with the coupling.

## The row

On file before this module, each read with its proof on 2026-12-25. Root 2627 holds the
midpoint inequality of this chart potential at a chart triple, with the loss
`w² / 8 + p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, from the relative form, the nearness to
the unit and the pair deficits of the midpoint field, the numbers `K₁`, `K`, `sd` of the
triple and a smallness in the half side of the box; the module of the set 1222og holds it
with that smallness asked of the pair. Root 2636 passes from the near pairs of a box to all
its pairs. Root 2635 holds the lifts of a chart triple, its sums, and the pair deficits of
the plaquettes of a chart field from the nearness of the background to the unit. Root 1704
holds the relative form from pair deficits on selected collars. Root 2402 holds the kernel
form of the second level, read here as an upper bound of `sd`. This module joins them: at
the pairs within a distance fixed by the constants the loss is at most `(κ / 16)` times the
squared distance, and the modulus `κ / 2` passes to the box.

## The constants at the values the hypotheses force

THE HALF SIDE. `r2 ≤ r1`, and `r1` is bounded by the mass errors of root 2429 alone: the
term `96 β (68400 (2 √m r1) + 8 rp1)` of `fineMassErr` enters `e1` with the factor `128`,
`e1 ≤ a2 σ2 / 4352` and `a2 ≤ a β / (1.8276 · 10⁹)`, so `2 √m r1 ≤ a / (6.7 · 10²¹)`, at
`a = 10⁻¹⁷ / d²` at most `1.5 · 10⁻³⁹ / d²`: a number that holds no coupling and no number
of links. With the smallness of root 2429 in the box the half side was at most
`1 / (16 a β ‖1‖ n √m)`.
THE MODULUS. `κ / 2 ≤ e1 ≤ a2 σ2 / 4352 ≤ a β / (7.95 · 10¹²)`; at the setting of the head of
root 2429 (`a2 = a β / (4 · 10⁹)`, `e1 = 2 · 10⁻⁴ a2`) `κ = 10⁻⁴ a2` is admitted and the
modulus is `1.25 · 10⁻¹⁴ a β`: a fixed multiple of the coupling. The standard deviation
`√(2 / κ)` of the law of a potential with that modulus is `9 · 10⁶ / √(a β)`; the half side
`7.5 · 10⁻⁴⁰ / (d² √m)` exceeds it for `a β ≥ 1.5 · 10⁹² d⁴ m`.
THE DEPTH OF THE SELECTION. The first term of the loss asks
`4^(-J) ≤ κ / (82944 (a β)² ‖1‖² n)` (half of the budget): at `κ = 2.5 · 10⁻¹⁴ a β`,
`J ≥ 31 + log_4 (a β d n)`.
THE WEIGHT OF THE BAD FIELDS. For `u ≤ 2⁻³⁰` and `a β` large the second term asks about
`p ≤ κ / (1120 (a β)² d n)`, that is `p ≤ 2.2 · 10⁻¹⁷ / (a β d n)`; with
`p0 = 10⁻¹⁶ / (a β d n)` (the inequality of `e1` admits `p0 ≤ 3.9 · 10⁻¹⁶ / (a β d n)`) it
holds for `β ≥ (4 / c_gain) (76 + 2 log (a β d n) + log card (cells))`.

## The controls

`Λ2` empty: the chart box has no coordinate and the conclusion reads `P ≤ P`. `κ = 0`: the
inequality of the loss has no solution (`cx ≥ (3/2) |a β| ‖1‖ > 0` and `p > 0`, the ball
about `z` lying in `Λ1`), so the statement is one of a positive modulus. With `p` set to
zero the inequality of the loss reads `2592 u² c₁ ≤ κ / 16`, the range of the relative form
alone. The unit background
and `V2` the unit field (at the desk): every distance to the unit in the hypotheses on the
background is zero, so `ρb`, `ρc1`, `ρ2`, `ρc2`, `rp2`, `ra2` may be zero. The inequality
at a pair within the distance of the proof is the statement of the set 1222og with its loss
bounded by `(κ / 16) Σ (y - y')²`.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3). This is that
modulus at the level below the top: `towerLevelWeight … r (r - 1)` is
`stepStapledWeight (aSeq (r - 1)) (wilsonBoltzmann4D β₀)` (root 845, `towerLevelWeight_step`
and `towerLevelWeight_top`), and the conclusion is the hypothesis `hmid` of root 2593
(`stepChartPot_plaqDipole_cosh_centred_le`) and the member (a1) of the class of a level at
the weight of the first block level. For the first clause of `CoverAnnulusOrdersLayer2AHyp`
(root 2371), the second premise of `complete_of_cold_schedule_and_annulus_orders` (root
2374).

## The names it supplies

`sub_le_of_kernel_form`; `stepChartPot_firstBlockWeight_midConvexOn`.

## The proofs

(2) By `midConvexOn_of_near` at the distance
`δ = min (1 / (4 (cx + 1))) (1 / (Q + 1)) (4 t² / (n + 1))`, `Q = 6 |a β| ‖1‖ + a β / 408`,
`t = 1 / (592 (|a β| ‖1‖ + 1))`. At a pair `y`, `y'` with `S = Σ (y - y')² ≤ δ`: the three
chart fields are lifted to the group so that the lifts agree where the chart fields agree
(root 2635), which gives the two hypotheses on the fields outside `Λ2`; the midpoint field
is within `ρV` of the unit where the background is within `ρb` (root 2635), so its
plaquettes have pair deficits at most `8 ρV²` on the collar of the cost and on the selected
collars, and `relative_selection` gives its relative form; `Σ ‖H ℓ‖ ≤ t` from
`(Σ ‖H ℓ‖)² ≤ n S / 4`, so `K₁ = 2 |a β| ‖1‖ Σ ‖H ℓ‖ ≤ 1/296` and the smallness at the pair
holds; `K₁² ≤ c₁ S`; `sd ≤ (1119840 a2 + kernelMassErr / 4 + κ / 8) S` from (1) at the
kernel form of root 2402 with the curl form at most `24` times the squared norm (root
2635); `x = max (K + K₁² / 2 + sd) 0 ≤ cx S ≤ 1/4`; `w ≤ 144 u K₁` from
`exp K₁ - exp (-K₁) ≤ 3 K₁` and `exp K₁ ≤ 3/2`; `x + 2 (K₁ + w / 4) ≤ 1/2`, so
`exp x cosh (x + w / 2 + 2 K₁) - 1 ≤ 6 x + 32 (K₁ + w / 4)²` (root 2429), at most
`(6 cx + 32 (1 + 36 u)² c₁) S`; `w² / 8 ≤ 2592 u² c₁ S`; the inequality of the loss gives
the loss at most `(κ / 16) S`, and the statement of the set 1222og gives the midpoint
inequality with the modulus `κ / 2` at the pair.

## The domain of the statements

A compact connected simple Lie group in the frame of the library with `RegChartCoarseDefect`
and `RegChartKernelDefect` (roots 2377 and 2402 hold them for the groups of the
representation dimension two with `PeakNormaliserLaw`), the sharpness `a β` with
`0 < a ≤ 1 / (10¹⁷ d²)`, three lattices `Nf = 2 N1`, `N1 = 2 N2`.
-/

set_option autoImplicit false

namespace Aperanton.ChartModulusOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevelOnTheChartBox4D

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

/-! ## Section 1. The kernel form of a level read as an upper bound -/

/-- From the kernel form of a level at a chart triple, `D0 + (B W - R q - E S2) ≤ M` with
    `0 ≤ B`, `0 ≤ W`: the value at the midpoint less the mean of the outer values is at most
    the curl term and the mass term, `D0 - M ≤ R q + E S2`. -/
theorem sub_le_of_kernel_form {D0 M B W R q E S2 : ℝ}
    (h : D0 + (B * W - R * q - E * S2) ≤ M) (hB : 0 ≤ B) (hW : 0 ≤ W) :
    D0 - M ≤ R * q + E * S2 := by
  have h1 := mul_nonneg hB hW
  linarith only [h, h1]

/-! ## Section 2. The modulus of the chart potential on the chart box -/

set_option maxHeartbeats 3200000 in
-- The closing statement of the first block level at a pair is instantiated with about sixty
-- hypotheses; the elaboration exceeds the default limit as the welds of those statements do.
/-- **THE CHART POTENTIAL OF THE SECOND STEP AT THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL HAS
    THE MODULUS `κ / 2` ON THE CHART BOX OF A REGION.** Three lattices `Nf = 2 N1`,
    `N1 = 2 N2`, a region `Λ2` of the second block lattice whose blocks lie within `I + 2` of
    a site `z`, a region `Λ1` of the first block lattice that holds the sites of the blocks of
    `Λ2` and the ball of the radius `R` about `z`, and a background of the chart of `Λ2`
    within `ρb` of the unit on the links based in the `(D₀ + 5)`-collar of the `3`-collar of
    the `2`-collar of `Λ1` and in the `1`-collars of the selected collars of root 1704. Under
    the hypotheses of root 2429 on the constants and on the background of the second level,
    the conditions of the selection of root 1704, `β ≥ β_c`, `β ≥ b`, and the two
    inequalities `8 ρV² ≤ T_c_max`, `8 ρV² ≤ τ` for `ρV ≥ ρb + 2 (2 √m r2)`: IF with
    `u = (1/2)^J`, `c₁ ≥ (a β)² ‖1‖² n`,
    `cx ≥ (3/2) |a β| ‖1‖ + c₁ / 2 + 1119840 a2 + kernelMassErr / 4 + κ / 8` and
    `p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4)) < 1`:
    `2592 u² c₁ + p (6 cx + 32 (1 + 36 u)² c₁) ≤ κ / 16`, THEN
    `MidConvexOn` of `stepChartPot` of `Λ2` at the fine weight of the first block level, on
    the box of the half side `r2`, with the modulus `κ / 2`. No inequality ties the half side
    `r2 ≤ r1` to the number `n` of the links or to the coupling. -/
theorem stepChartPot_firstBlockWeight_midConvexOn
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
      ∀ {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
        [∀ μ, NeZero (Nf μ)]
        (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ)
        (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
        {a2 β r2 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ρb ρV ϑ1 ϑ2 σ2 ω2 κ e1 p0 n c₁ cx : ℝ}
        (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
        (V2 : Link4D N2 → G)
        {z : Site4D N1} {I R J ns : ℕ} (idx : ℕ → ℕ),
        (∀ μ : Fin 4, Nf μ = 2 * N1 μ) →
        (∀ z : Site4D N1, fineBlock4D hN1 z ∈ Λ2 → z ∈ Λ1) →
        4 ≤ a * β → 373280 * (a * β) ≤ β → 0 ≤ ϑ1 → ϑ1 ≤ 1 →
        120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1 ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ 1 / 10 ^ 8 →
        2 * ra1 + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ϑ1 / 10 ^ 7 →
        (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1) + 10 * rp1) ^ 2 ≤
          ϑ1 / 10 ^ 7 →
        (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) ^ 2 ≤ ϑ1 / 10 ^ 13 →
        (∀ ℓ ∈ regActiveCoarseLinks N1 Λ1, frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤
            ρc1) →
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
        (∀ x : Site4D N1, x ∈ concentricBlockBall4D z R → x ∈ Λ1) →
        (∀ x : Site4D N1, fineBlock4D hN1 x ∈ Λ2 → siteInfDist z x ≤ I + 2) →
        ral + 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ ra1 →
        0 ≤ ρb → ρb + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ≤ ρV →
        ρV + 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) ≤ ρ1 →
        8 * ρV ^ 2 ≤ T_c_max → 8 * ρV ^ 2 ≤ τ →
        (∀ ℓ : Link4D N1, ℓ.1 ∈ regCollarBlocks N1 (D₀ + 5)
            (regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)) → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤ ρb) →
        (∀ i < 3 * (J + 1) + 1, ∀ ℓ : Link4D N1,
          ℓ.1 ∈ regCollarBlocks N1 1 (collar z ns D (idx i)) → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤ ρb) →
        β_c ≤ β → b ≤ β →
        D + 2 ≤ idx 0 → (∀ i, idx i + (D + 2) ≤ idx (i + 1)) →
        (∀ i < 3 * (J + 1) + 1, idx i * (ns + 9) + ns + 4 ≤ R) →
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c * β / 4)) ≤ 1 / 16 →
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ ns ≤ 1 / 16 →
        I ≤ idx 0 * (ns + 9) + ns →
        0 < p0 →
        (1 + 1 / p0) * (((regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)).card : ℝ) *
          Real.exp (-(c_gain * β / 4))) < 1 →
        0 ≤ κ →
        (a * β) ^ 2 * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ 2 * n ≤ c₁ →
        3 / 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + c₁ / 2 +
            1119840 * a2 +
            kernelMassErr a2 ρ2
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
              ϑ2 ω2 / 4 + κ / 8 ≤ cx →
        2592 * ((1 / 2 : ℝ) ^ J) ^ 2 * c₁ +
            (1 + 1 / p0) * (((regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)).card : ℝ) *
                Real.exp (-(c_gain * β / 4))) *
              (6 * cx + 32 * (1 + 36 * (1 / 2 : ℝ) ^ J) ^ 2 * c₁) ≤ κ / 16 →
        MidConvexOn (regBlockFibreDim L hN1 Λ2) (-r2) r2
          (stepChartPot L hN1 Λ2 a2
            (stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := N1) (matrixPlaq L) (a * β)
              (wilsonBoltzmann4D (matrixPlaq L) β)) W1_bg_Λ W1_out V2) (κ / 2) := by
  obtain ⟨rC, hrC_pos, hrC_lt, hrC_100, hC⟩ :=
    stepChartPot_firstBlockWeight_midpoint_of_clean_collar_of_small_pair L hS hK ha_pos ha_max
  obtain ⟨rK, hrK_pos, -, -, hKmain⟩ := hK
  obtain ⟨D, A, r, c, τ, b, hD, hA, hr, hr1', hc, hτ, hb, hsel⟩ :=
    relative_selection L ha_pos ha_max
  refine ⟨min rC rK, D, A, r, c, τ, b, lt_min hrC_pos hrK_pos,
    lt_of_le_of_lt (min_le_left _ _) hrC_lt, (min_le_left _ _).trans hrC_100,
    hD, hA, hr, hr1', hc, hτ, hb, ?_⟩
  intro r1 rp1 ral hr1 hrm1 hrp1 hral
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc, hβc, hmain⟩ :=
    hC hr1 (hrm1.trans (min_le_left _ _)) hrp1 hral
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc, hβc, ?_⟩
  intro N2 N1 Nf _ _ _ hN1 Λ1 Λ2 a2 β r2 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ρb ρV ϑ1 ϑ2 σ2 ω2 κ e1 p0 n
    c₁ cx W1_bg_Λ W1_out V2 z I R J ns idx hNf
    hΛ ha1 hβa hϑ0 hϑ1 hρ8 hεn8 hεϑ hρϑ hsϑ hcbg1 hEh hE0 hE6
    ha2 hσ0' hσ1' hω0' hσω' hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ'
    hplaq2 hal_2 hbg2 hcbg2 hn he1 hc1 hq hW
    hΛ1 hnearz hra hρb0 hρbV hρ1 hTV hτV hU1 hU2 hβ hbβ h₀ hstep hR hcap hsel0 hI hp0 hp1
    hκ0 hc₁ hcx hloss
  -- the radii
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hrm2 : Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r1 := mul_le_mul_of_nonneg_left hr21 hsq0
  have hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ 1 / 4 := by
    have h := (hrm1.trans (min_le_left _ _)).trans hrC_100
    linarith only [hrm2, h]
  have hrmK : Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ rK :=
    hrm2.trans (hrm1.trans (min_le_right _ _))
  have hδ0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 :=
    mul_nonneg (mul_nonneg zero_le_two hsq0) hr2
  have hρV0 : 0 ≤ ρV := by linarith only [hρb0, hρbV, hδ0]
  -- the numbers of the statement
  obtain ⟨Nu, hNu⟩ : ∃ Nu : ℝ,
      Nu = frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := ⟨_, rfl⟩
  have hNu0 : 0 ≤ Nu := by
    rw [hNu]
    exact frobNorm_nonneg _
  rw [← hNu] at hc₁ hcx
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℝ, k1 = |a * β| * Nu := ⟨_, rfl⟩
  have hk10 : 0 ≤ k1 := by
    rw [hk1]
    exact mul_nonneg (abs_nonneg _) hNu0
  have hab0 : 0 ≤ a * β := by linarith only [ha1]
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have hc₁0 : 0 ≤ c₁ :=
    (mul_nonneg (mul_nonneg (sq_nonneg (a * β)) (sq_nonneg Nu)) hn0).trans hc₁
  have hcx0 : 0 ≤ cx := by
    have hkME : 0 ≤ kernelMassErr a2 ρ2
        (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
        ϑ2 ω2 := by
      unfold kernelMassErr
      have h1 := mul_nonneg (mul_nonneg (by linarith only [ha2] : (0 : ℝ) ≤ 6 * a2 / 17) hω0')
        (sq_nonneg
          (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2))
      have h2 := mul_nonneg (by linarith only [ha2] : (0 : ℝ) ≤ 14 * a2) hϑ0'
      have h3 := mul_nonneg (by linarith only [ha2] : (0 : ℝ) ≤ 161256960 * a2) (sq_nonneg ρ2)
      linarith only [h1, h2, h3]
    have h4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hk10
    rw [hk1] at h4
    linarith only [hcx, hkME, h4, hc₁0, hκ0, ha2]
  obtain ⟨pw, hpw⟩ : ∃ pw : ℝ, pw = (1 + 1 / p0) *
      (((regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)).card : ℝ) *
        Real.exp (-(c_gain * β / 4))) := ⟨_, rfl⟩
  have hpw0 : 0 ≤ pw := by
    rw [hpw]
    positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = (1 / 2 : ℝ) ^ J := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hudef]
    positivity
  have hu1 : u ≤ 1 := by
    rw [hudef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [← hudef, ← hpw] at hloss
  -- the least distance of the near pairs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 6 * |a * β| * Nu + (a * β) / 408 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (abs_nonneg (a * β))) hNu0
    linarith only [h, hab0]
  have hk11 : 0 < 592 * (k1 + 1) := by linarith only [hk10]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (592 * (k1 + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact one_div_pos.mpr hk11
  have htk : k1 * t ≤ 1 / 592 := by
    have e : t * (592 * (k1 + 1)) = 1 := by
      rw [ht]
      exact one_div_mul_cancel hk11.ne'
    linarith only [e, ht0]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min (1 / (4 * (cx + 1))) (1 / (Q + 1)))
      (4 * t ^ 2 / (n + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min (one_div_pos.mpr (by linarith only [hcx0]))
      (one_div_pos.mpr (by linarith only [hQ0])))
      (div_pos (mul_pos (by norm_num) (pow_pos ht0 2)) (by linarith only [hn0]))
  refine midConvexOn_of_near hδ fun y y' hy hy' hSδ ↦ ?_
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ j, (y j - y' j) ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hSδ ⊢
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSa : S ≤ 1 / (4 * (cx + 1)) := hSδ.trans (by
    rw [hδdef]
    exact (min_le_left _ _).trans (min_le_left _ _))
  have hSb : S ≤ 1 / (Q + 1) := hSδ.trans (by
    rw [hδdef]
    exact (min_le_left _ _).trans (min_le_right _ _))
  have hSc : S ≤ 4 * t ^ 2 / (n + 1) := hSδ.trans (by
    rw [hδdef]
    exact min_le_right _ _)
  have hcxS : cx * S ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by linarith only [hcx0] : (0 : ℝ) < 4 * (cx + 1))).mp hSa
    linarith only [h, hS0]
  have hQS : Q * S ≤ 1 := by
    have h := (le_div_iff₀ (by linarith only [hQ0] : (0 : ℝ) < Q + 1)).mp hSb
    linarith only [h, hS0]
  have hnS : n * S ≤ 4 * t ^ 2 := by
    have h := (le_div_iff₀ (by linarith only [hn0] : (0 : ℝ) < n + 1)).mp hSc
    linarith only [h, hS0]
  -- the three fields of the chart triple and their lifts
  have hmb : ∀ j, (y j + y' j) / 2 ∈ Set.Icc (-r2) r2 := fun j ↦
    ⟨by linarith only [(hy j).1, (hy' j).1], by linarith only [(hy j).2, (hy' j).2]⟩
  obtain ⟨V1p, V1m, V10, hV1p, hV1m, hV10, hagp, hagm⟩ := exists_lifts_of_three_fields L
    (regChartField L hN1 Λ2 W1_bg_Λ W1_out y) (regChartField L hN1 Λ2 W1_bg_Λ W1_out y')
    (regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2))
  have hout : ∀ e : Link4D N1, fineBlock4D hN1 e.1 ∉ Λ2 →
      V1p e = V10 e ∧ V1m e = V10 e := fun e he ↦ by
    obtain ⟨g1, g2⟩ := regChartField_eq_midpoint_of_block_notMem L hN1 Λ2 hr2 W1_bg_Λ W1_out
      y y' hy hy' he
    exact ⟨hagp e g1, hagm e g2⟩
  have heq : ∀ ℓ : Link4D N1, ℓ ∉ regActiveCoarseLinks N1 Λ1 →
      V1p ℓ = V10 ℓ ∧ V1m ℓ = V10 ℓ := fun ℓ hℓ ↦ hout ℓ fun h ↦
    hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hΛ ℓ.1 h)⟩)
  have hloc : ∀ e : Link4D N1, I + 2 < siteInfDist z e.1 → V1p e = V10 e := fun e he ↦
    (hout e fun h ↦ absurd (hnearz e.1 h) (not_le.mpr he)).1
  -- the midpoint field against the unit, and the pair deficits of its plaquettes
  have hnearV : ∀ ℓ : Link4D N1, frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤ ρb →
      frobNorm ((carrierOnto L (V10 ℓ)).1.1 - 1) ≤ ρV := fun ℓ hℓ ↦ by
    have h1 := frobNorm_regChartField_sub_bg_le L hN1 Λ2 hr2 hr4 W1_bg_Λ W1_out
      (fun j ↦ (y j + y' j) / 2) hmb ℓ
    rw [← hV10 ℓ] at h1
    have e : (carrierOnto L (V10 ℓ)).1.1 - 1 =
        ((carrierOnto L (V10 ℓ)).1.1 -
            (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1) +
          ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) := by
      abel
    rw [e]
    have h2 := frobNorm_add_le
      ((carrierOnto L (V10 ℓ)).1.1 -
        (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1)
      ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1)
    linarith only [h1, h2, hℓ, hρbV]
  have hdefT : ∀ T : Finset (Site4D N1),
      (∀ ℓ : Link4D N1, ℓ.1 ∈ T → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out) ℓ).1.1 - 1) ≤ ρb) →
      ∀ P : Plaquette4D N1, P.1 ∈ T → (∀ ρ : Fin 4, shiftSite4D P.1 ρ ∈ T) →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V10 P) ≤ 8 * ρV ^ 2 :=
    fun T hT P hP hPs ↦ by
      have h := pairDeficit_one_plaquetteHolonomy4D_le L V10 P
        (pairDeficit_one_le_of_frobNorm_sub_one_le L (hnearV _ (hT (P.1, P.2.1.1) hP)))
        (pairDeficit_one_le_of_frobNorm_sub_one_le L
          (hnearV _ (hT (shiftSite4D P.1 P.2.1.1, P.2.1.2) (hPs P.2.1.1))))
        (pairDeficit_one_le_of_frobNorm_sub_one_le L
          (hnearV _ (hT (shiftSite4D P.1 P.2.1.2, P.2.1.1) (hPs P.2.1.2))))
        (pairDeficit_one_le_of_frobNorm_sub_one_le L (hnearV _ (hT (P.1, P.2.1.2) hP)))
      linarith only [h]
  have hVnear : ∀ ℓ : Link4D N1, ℓ.1 ∈ regCollarBlocks N1 2 Λ1 →
      frobNorm ((carrierOnto L (V10 ℓ)).1.1 - 1) ≤ ρV := fun ℓ hℓ ↦
    hnearV ℓ (hU1 ℓ (subset_regCollarBlocks (D₀ + 5) _ (subset_regCollarBlocks 3 _ hℓ)))
  have hVdef : ∀ P_c : Plaquette4D N1,
      P_c.1 ∈ regCollarBlocks N1 (D₀ + 4)
        (regCollarBlocks N1 3 (regCollarBlocks N1 2 Λ1)) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V10 P_c) ≤ 8 * ρV ^ 2 :=
    fun P hP ↦ hdefT _ hU1 P (regCollarBlocks_mono _ (by omega) hP)
      (fun ρ ↦ mem_regCollarBlocks_of_shift _ (by omega) hP ρ)
  have hrel : Relative L a β hNf z I R J V10 :=
    hsel hNf z hbβ ns R J idx h₀ hstep hR hcap hsel0 V10
      (fun i hi P hP ↦ (hdefT _ (hU2 i hi) P (subset_regCollarBlocks 1 _ hP)
        (fun ρ ↦ mem_regCollarBlocks_of_shift _ (by omega)
          (subset_regCollarBlocks 0 _ hP) ρ)).trans hτV) I hI
  -- the sums of the triple
  obtain ⟨-, hSHsq⟩ := sum_frobNorm_regChartHalfDiff_le L hN1 Λ2 hr2 W1_bg_Λ W1_out y y'
    hy hy' hn
  obtain ⟨Mf, -, -, -, -, -, -, hpars⟩ :=
    regChart_three_fields_chart L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  obtain ⟨SH, hSHdef⟩ : ∃ SH : ℝ,
      SH = ∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) := ⟨_, rfl⟩
  rw [← hSHdef, ← hSdef] at hSHsq
  rw [← hSdef] at hpars
  have hSH0 : 0 ≤ SH := by
    rw [hSHdef]
    exact Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
  have hSHt : SH ≤ t := by
    have hsq : SH ^ 2 ≤ t ^ 2 := by linarith only [hSHsq, hnS]
    exact (le_abs_self SH).trans (abs_le_of_sq_le_sq hsq ht0.le)
  have hkSH : k1 * SH ≤ k1 * t := mul_le_mul_of_nonneg_left hSHt hk10
  -- the three numbers of the triple
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = 2 * |a * β| * Nu * SH := ⟨_, rfl⟩
  obtain ⟨Kk, hKdef⟩ : ∃ Kk : ℝ, Kk = 3 / 2 * |a * β| * Nu * S := ⟨_, rfl⟩
  obtain ⟨sd, hsddef⟩ : ∃ sd : ℝ,
      sd = regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
            (fun j ↦ (y j + y' j) / 2) -
          (regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 +
          κ / 8 * S := ⟨_, rfl⟩
  have hK₁e : K₁ = 2 * (k1 * SH) := by
    rw [hK₁def, hk1]
    ring
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁e]
    exact mul_nonneg zero_le_two (mul_nonneg hk10 hSH0)
  have hK₁296 : K₁ ≤ 1 / 296 := by linarith only [hK₁e, hkSH, htk]
  have hK₁sq : K₁ ^ 2 ≤ c₁ * S := by
    have e : K₁ ^ 2 = 4 * ((a * β) ^ 2 * Nu ^ 2) * SH ^ 2 := by
      rw [hK₁def, ← sq_abs (a * β)]
      ring
    have h1 := mul_le_mul_of_nonneg_left hSHsq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (mul_nonneg (sq_nonneg (a * β)) (sq_nonneg Nu)))
    have h2 := mul_le_mul_of_nonneg_right hc₁ hS0
    linarith only [e, h1, h2]
  -- the kernel part of the second level
  have hK2 := hKmain hN1 Λ2 W1_bg_Λ W1_out V2 ha2 hσ0' hσ1' hω0' hσω' hr2 hrp2 hra2 hϑ0' hϑ1'
    hrmK hρ8' hεn8' hεϑ' hρϑ' hsϑ' hplaq2 hal_2 hbg2 hcbg2 y y' hy hy'
  have hkp := sub_le_of_kernel_form hK2
    (mul_nonneg (by linarith only [ha2] : (0 : ℝ) ≤ a2 / 17) hσ0')
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq24 := sum_norm_sq_linPlaqCurl_extendTreeZero_le (regChartHalfDiffEucl L hN1 Λ2 y y')
  have hS2E := sum_norm_sq_regChartHalfDiffEucl_eq L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  rw [← hSdef] at hS2E
  have hsdle : sd ≤ (1119840 * a2 +
      kernelMassErr a2 ρ2
        (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
        ϑ2 ω2 / 4 + κ / 8) * S := by
    have h1 := mul_le_mul_of_nonneg_left hq24
      (by linarith only [ha2] : (0 : ℝ) ≤ 186640 * a2)
    rw [hS2E] at hkp h1
    rw [hsddef]
    linarith only [hkp, h1]
  -- the number x
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = max (Kk + K₁ ^ 2 / 2 + sd) 0 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hxdef]
    exact le_max_right _ _
  have hxle : x ≤ cx * S := by
    rw [hxdef]
    refine max_le ?_ (mul_nonneg hcx0 hS0)
    have h1 := mul_le_mul_of_nonneg_right hcx hS0
    rw [hKdef]
    linarith only [h1, hK₁sq, hsdle]
  -- the range w
  obtain ⟨hE1, hE3⟩ := exp_le_and_exp_sub_exp_neg_le hK₁0
    (by linarith only [hK₁296] : K₁ ≤ 1 / 2)
  have hEpos : 0 < Real.exp K₁ := Real.exp_pos K₁
  have hEm : Real.exp (-K₁) ≤ Real.exp K₁ :=
    Real.exp_le_exp.mpr (by linarith only [hK₁0])
  have hE32 : Real.exp K₁ ≤ 3 / 2 := by linarith only [hE1, hK₁296]
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ,
      w = 4 * (8 * u * (Real.exp K₁ - Real.exp (-K₁))) * Real.exp K₁ := ⟨_, rfl⟩
  have hprod : 8 * u * (Real.exp K₁ - Real.exp (-K₁)) * Real.exp K₁ ≤
      8 * u * (3 * K₁) * (3 / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hE3 (by linarith only [hu0])) hE32 hEpos.le
      (mul_nonneg (by linarith only [hu0]) (by linarith only [hK₁0]))
  have hw0 : 0 ≤ w := by
    rw [hwdef]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (by linarith only [hu0]) (by linarith only [hEm]))) hEpos.le
  have hwle : w ≤ 144 * (u * K₁) := by
    rw [hwdef]
    linarith only [hprod]
  have huK : u * K₁ ≤ K₁ := mul_le_of_le_one_left hK₁0 hu1
  have hsmall' : 2 * (8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))) *
      Real.exp K₁ ≤ 1 := by
    rw [← hudef]
    linarith only [hprod, huK, hK₁296]
  -- the loss
  have hK'0 : 0 ≤ K₁ + w / 4 := by linarith only [hK₁0, hw0]
  have hK'le : K₁ + w / 4 ≤ (1 + 36 * u) * K₁ := by linarith only [hwle]
  have hsm : x + 2 * (K₁ + w / 4) ≤ 1 / 2 := by
    linarith only [hxle, hcxS, hwle, huK, hK₁296]
  have hG := exp_mul_cosh_sub_one_le hx0 hK'0 hsm
  have hK'sq : (K₁ + w / 4) ^ 2 ≤ (1 + 36 * u) ^ 2 * (c₁ * S) := by
    have h1 := pow_le_pow_left₀ hK'0 hK'le 2
    have h2 := mul_le_mul_of_nonneg_left hK₁sq (sq_nonneg (1 + 36 * u))
    have e : ((1 + 36 * u) * K₁) ^ 2 = (1 + 36 * u) ^ 2 * K₁ ^ 2 := by ring
    linarith only [h1, h2, e]
  have hwsq : w ^ 2 ≤ 20736 * u ^ 2 * (c₁ * S) := by
    have h1 := pow_le_pow_left₀ hw0 hwle 2
    have h2 := mul_le_mul_of_nonneg_left hK₁sq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20736) (sq_nonneg u))
    have e : (144 * (u * K₁)) ^ 2 = 20736 * u ^ 2 * K₁ ^ 2 := by ring
    linarith only [h1, h2, e]
  have hlossS : w ^ 2 / 8 +
      pw * (Real.exp x * Real.cosh (x + 2 * (K₁ + w / 4)) - 1) ≤ κ / 16 * S := by
    have h1 := mul_le_mul_of_nonneg_left hG hpw0
    have h2 : 6 * x + 32 * (K₁ + w / 4) ^ 2 ≤
        6 * (cx * S) + 32 * ((1 + 36 * u) ^ 2 * (c₁ * S)) := by
      linarith only [hxle, hK'sq]
    have h3 := mul_le_mul_of_nonneg_left h2 hpw0
    have h4 := mul_le_mul_of_nonneg_right hloss hS0
    linarith only [h1, h3, h4, hwsq]
  -- the hypotheses of the statement at the pair
  have htk' := htk
  rw [hk1] at htk' hkSH
  have hpair : (6 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) +
        (a * β) / 408) *
          (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ^ 2) +
        4 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ 1 / 2 := by
    rw [hpars, ← hNu, ← hSHdef, ← hQ]
    linarith only [hQS, hkSH, htk']
  have hK₁ : 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
      (∑ ℓ : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ)) ≤ K₁ := by
    rw [← hNu, ← hSHdef]
    exact hK₁def.ge
  have hKk : 3 / 2 * |a * β| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
      (∑ j, (y j - y' j) ^ 2) ≤ Kk := by
    rw [← hNu, ← hSdef]
    exact hKdef.ge
  have hsd' := hsddef
  rw [hSdef] at hsd'
  have hconc := hmain hN1 hNf Λ1 Λ2 W1_bg_Λ W1_out V1p V1m V10 V2 y y'
    hΛ ha1 hβa hϑ0 hϑ1 hρ8 hεn8 hεϑ hρϑ hsϑ heq hcbg1 hV1p hV1m hV10 hEh hE0 hE6
    ha2 hσ0' hσ1' hω0' hσω' hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ'
    hplaq2 hal_2 hbg2 hcbg2 hn hpair he1 hc1 hq hW hy hy'
    hK₁ hKk hsd' hrel hΛ1 hloc hsmall' hra hρV0 hρ1 hVnear
    (by positivity : (0 : ℝ) ≤ 8 * ρV ^ 2) hTV hVdef hβ hp0 hp1
  rw [← hSdef, ← hudef, ← hwdef, ← hxdef, ← hpw] at hconc
  have ecosh : x + w / 2 + 2 * K₁ = x + 2 * (K₁ + w / 4) := by ring
  rw [ecosh] at hconc
  linarith only [hconc, hlossS]

end

end Aperanton.ChartModulusOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevelOnTheChartBox4D
