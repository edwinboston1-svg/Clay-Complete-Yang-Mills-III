/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D
import Aperanton.WeightOfTheOutsidesWhereTheConditionalShareOfAnEventIsLargeByMarkovsInequality4D
import Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
import Aperanton.MidpointConvexityOfTheChartPotentialOfTheFirstBlockLevelAloneOnARegion4D
/-!
# The midpoint clause of the first block level at the fields with no bad cell on the collar,
and their weight

Namespace
`Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`cellBadStepEvent`, `regPatchedCollarEvent`, `regExteriorCollarSet`, `regNonTreeChartEvent4D`
and `polymerBufferComplement_satisfies_collar_hyp` of root 852; `canonicalCoarseBg` of root
847; the private statement `badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3` of root
1008 with its private set and indicator, opened by name as roots 1197 and 1696 open them;
`measurableSet_badCellSection` of root 932; `regOutProj`, `regNonTreeLinkSet` and
`stepSetCondExpect_regNonTree_eq_treeGauge` of root 898; `regOffChartRatio` of root 911;
`stepSetCondExpectW` and `stepSetCondExpectW_wilson` of root 2591; the rules of root 2604;
`weightCondFluctExpect_cutoff_of_small_share_le` of root 2626; `AlignedOnActive` of root 2358;
`regChart_three_fields_chart` of root 2377; `expEucl_sub_one_le` and `frobNorm_exp_sub_exp_le`
of root 480; `firstBlockLevel_chart_midpoint` of root 2429; `Relative` of root 1704;
`stepChartPot_firstBlockWeight_midpoint_of_relative` of root 2618.

## What it proves

1. `cellsBadSet`, `cellsBadInd`, `cellsBadInd_props`: the fine fields with a bad cell in a set
   `Γ` of cells at a coarse field (root 852's bad step event of a cell), their indicator, its
   measurability and its values `0` and `1`.
2. `stepSetCondExpect_cellsBadInd_le`: THE COST OF A SET OF CELLS AT EVERY OUTSIDE. For
   thresholds `0 < δ_f`, `256 δ_f < δ_w` and `0 < a ≤ 1 / (10¹⁷ d²)` there are `D₀`, `c_gain`,
   `T_c_max`, `β_c` with: for EVERY set `Γ` of cells, every set `S` of fine links that holds
   the non-tree links of the `D₀`-collar of `Γ`, a coarse field with pair deficits at most
   `T_c ≤ T_c_max` on the `(D₀ + 4)`-collar of `Γ`, `β ≥ β_c` and every fine field `U`: the
   mean over `S` of `cellsBadInd`, given the coarse field and the links of `U` off `S`, is at
   most `card Γ · exp (-(c_gain β / 4))`.
3. `weightCondFluctExpect_cellsBadInd_le`: the same bound for the mean of one step at the
   coarse field (`weightCondFluctExpect` at Wilson's weight), with the same constants.
4. `exists_thresholds_of_radii`: thresholds `δ_f`, `δ_w` from three positive radii, with the
   five inequalities root 852 asks.
5. `regCollarBlocks_three_subset_three_two`,
   `mem_regPatchedCollarEvent_of_no_bad_cell`: a fine field with no bad cell in a set of cells
   that holds the `3`-collar of a region is in `regPatchedCollarEvent` of the region.
6. `collar_of_no_bad_cell`: THE COLLAR OF A REGION AT A FIELD WITH NO BAD CELL. A coarse field
   `V` within `ρV` of the unit on the links based in the `2`-collar of a region `Λ`, a fine
   field `U` with no bad cell in the `3`-collar of the `2`-collar of `Λ`, the canonical
   background of `V` inside `Λ` and the tree-gauge values of `U` outside: `U` is in the chart
   event of `Λ`; the plaquettes of the patched background on the `1`-collar are within
   `2 r_plaq` of the unit; the patched background is aligned with `V` on the active links at
   the radius `r_align`; every link of the patched background based in a block of the
   `2`-collar is within `ρV + (3/2) √m r_sf` of the unit.
7. `alignedOnActive_of_near`: alignment with `V` at the radius `r` and `V'` within `2 δ` of `V`
   on the active links give alignment with `V'` at every radius `r' ≥ r + δ`.
8. `frobNorm_regChart_triple_sub_le`: the carrier matrices of the chart fields of a region at
   two points of the box are within `2 (2 √m r_sf)` of the carrier matrix at their midpoint.
9. `stepSetCondExpectW_offChart_eq_regOffChartRatio`: at Wilson's weight the mean over the
   non-tree links of a region of the indicator of the fields off its chart, given the coarse
   field and the other links of `U`, is `regOffChartRatio` at the outside `regOutProj` of `U`.
10. `exists_good_field_cut`: THE CUT OF THE GOOD FIELDS. For a region `Λ`, a set `Γ` of cells
   that holds its `3`-collar, a bound `p0 > 0` and a bound `P` of the one-step mean of
   `cellsBadInd`: there is a measurable `χ` with the values `0` and `1`, of one-step mean at
   most `(1 + 1 / p0) P`, with at every fine field `U` where `χ U = 0`: no bad cell in `Γ`, and
   the share off the chart of `Λ` at the outside of `U` at most `p0`.
11. `stepChartPot_firstBlockWeight_midpoint_of_clean_collar`: THE MIDPOINT INEQUALITY OF THE
   CHART POTENTIAL OF THE SECOND STEP AT THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL, FROM THE
   COLLAR. `P` is `stepChartPot` of a region `Λ2` of the second block lattice at the fine
   weight `stepStapledWeight (carrierRange L) (matrixPlaq L) (a β)
   (wilsonBoltzmann4D (matrixPlaq L) β)`. For three first-block fields that are the chart
   fields of `Λ2` at `y`, `y'` and at their midpoint `V10`: IF `V10` has the relative form
   about `z` (root 1704), is within `ρV` of the unit on the links based in the `2`-collar of
   the region `Λ1` of the first block lattice, and has pair deficits at most `T_c ≤ T_c_max`
   on the `(D₀ + 4)`-collar of the `3`-collar of the `2`-collar of `Λ1`, with `β ≥ β_c`, the
   hypotheses of root 2429 that do not read the outside of `Λ1`, `ral + 2 √m r2 ≤ ra1`,
   `ρV + (3/2) √m r1 ≤ ρ1` and `p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4)) < 1`,
   THEN with `w = 4 · 8 (1/2)^J (exp K₁ - exp (-K₁)) exp K₁`:
   `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
   p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, `x = max (K + K₁² / 2 + sd) 0`.

## The row

Root 2618 holds statement 11 with two hypotheses on a function `χ` of the fine field: its
one-step mean is at most `p`, and at the fields with `χ = 0` the conclusion of root 2429 holds
at the outside of the field. Root 2429 reads the outside of `Λ1` in five hypotheses: the
plaquettes of the patched background on the `1`-collar, its alignment with the three coarse
fields on the active links, its links on the `2`-collar against the unit, and the share off
the chart at the midpoint field. Root 852 gives the first two, at the canonical background,
from the absence of bad cells on the `3`-collar; here the same statement at the `2`-collar of
the region gives the third (the chart event of the `2`-collar holds every tree-gauge link of
its blocks within `(3/2) √m r_sf` of the canonical background), and statements 7 and 8 carry
the alignment from the midpoint field to the two outer fields. The share off the chart is a
mean over the links of the region (statement 9), so root 2626 bounds the weight of the fields
whose share exceeds `p0` by the weight of the fields off the chart over `p0`, and a field off
the chart has a bad cell. The weight of the fields with a bad cell is the private statement of
root 1008 at the set of all the links: in statements 2 and 3 it stands in public letters, for
every set of cells; roots 1197 (a ball, through the clean-ball cutoff) and 1696 (a stride
group) hold its two earlier public forms; root 2505 holds the joint weight of several bad
cells in the integrated form at any fine weight.

## The constants at the values the hypotheses force

`p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4))`, the cells those of the `3`-collar of
the `2`-collar of `Λ1`: at most `(s + 10)⁴` for a region inside a cube of the side `s`. In
the proof of root 1008 `c_gain` is defined as `min δ_f (a (δ_w / 2 - 128 δ_f))`; with the
thresholds of statement 4, `δ_f = b² / 9000`, `δ_w = 300 δ_f`,
`b = min (frobLogRadius / 2) (r1 / 2) (2 rp1 / 7) (ral / 5)`: `c_gain = 22 a b² / 9000` for
`a ≤ 1 / 22`. Root 2429 asks `120000 (2 √m r1) + 10 rp1 ≤ 10⁻⁸`, so `r1 ≤ 4.2 · 10⁻¹⁴ / √m`,
`b ≤ 2.1 · 10⁻¹⁴ / √m`, and at `a = 10⁻¹⁷ / d²`: `c_gain ≤ 1.1 · 10⁻⁴⁷ / (d² m)`. The
hypothesis `p < 1` asks `β > (4 / c_gain) (log card (cells) + log (1 + 1 / p0))`, at least
`3.6 · 10⁴⁷ d² m` times that sum of logarithms; the radii that the mass-error hypotheses of
root 2429 admit are smaller than `4.2 · 10⁻¹⁴ / √m` and raise it. In statement 6 the bound of
a link is `ρV + (3/2) √m r_sf`: at `√m r_sf ≤ 1/100` it is at most `ρV + 0.015`.

## The controls

`Λ` empty: its collars are empty, no cell is bad, the cut of statement 10 is zero where the
share off the chart, which is zero, is at most `p0`: `χ = 0` and the bound reads
`0 ≤ (1 + 1 / p0) P`. In statement 7 with `V' = V` and `δ = 0`: the alignment at every
`r' ≥ r`. In statement 8 with `x = y`: both distances are zero. In statement 11 with `y = y'`:
`K₁ = 0`, `w = 0`, and it reads `P y ≤ P y + p (exp x cosh x - 1)`, `x = max (K + sd) 0`.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem): at the level below the top it is `MidConvexOn` (root 868) of
the function `P` of statement 11 on the chart box of a clean region; statement 11 gives its
midpoint inequality from hypotheses on the coarse field of the second level alone (the
relative form, the nearness to the unit, the pair deficits), the coupling, and the numbers of
the chart triple. For the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`cellsBadSet`; `cellsBadInd`; `cellsBadInd_props`; `stepSetCondExpect_cellsBadInd_le`;
`weightCondFluctExpect_cellsBadInd_le`; `exists_thresholds_of_radii`;
`regCollarBlocks_three_subset_three_two`; `mem_regPatchedCollarEvent_of_no_bad_cell`;
`collar_of_no_bad_cell`; `alignedOnActive_of_near`; `frobNorm_regChart_triple_sub_le`;
`stepSetCondExpectW_offChart_eq_regOffChartRatio`; `exists_good_field_cut`;
`stepChartPot_firstBlockWeight_midpoint_of_clean_collar`.

## The domain of the statements

Every compact connected simple Lie group in the frame of the library, lattices with
`Nf = 2 Nc` (statement 11: `Nf = 2 N1`, `N1 = 2 N2`), every region. Statements 2, 3, 11: the
sharpness `a β` with `0 < a ≤ 1 / (10¹⁷ d²)` and `β ≥ β_c`. Statement 11: a group with
`RegChartCoarseDefect` and `RegChartKernelDefect` (roots 2377 and 2402 hold them for the
groups of the representation dimension two with `PeakNormaliserLaw`).
-/

set_option autoImplicit false

namespace Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D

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
open private badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 badRegionInd_oswp3
  badRegionSet_oswp3 from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private eucl_norm_le_sqrt_mul_of_abs_le from
  Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-! ## Section 1. The fine fields with a bad cell in a set of cells, and their weight -/

/-- The fine fields with a bad cell in the set `Γ` of cells, at the coarse field `Vc`
    (`cellBadStepEvent` of root 852 at the thresholds `δ_f`, `δ_w`). -/
def cellsBadSet {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) : Set (Link4D Nf → G) :=
  { U' | ∃ w ∈ Γ, (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w w }

/-- The indicator of the fine fields with a bad cell in `Γ`. -/
def cellsBadInd {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) : (Link4D Nf → G) → ℝ :=
  (cellsBadSet L hNf δ_f δ_w Vc Γ).indicator fun _ ↦ (1 : ℝ)

/-- The set of the fine fields with a bad cell is measurable, its indicator is measurable and
    has the values `0` and `1`. -/
theorem cellsBadInd_props {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) :
    MeasurableSet (cellsBadSet L hNf δ_f δ_w Vc Γ) ∧
      Measurable (cellsBadInd L hNf δ_f δ_w Vc Γ) ∧
      ∀ U, cellsBadInd L hNf δ_f δ_w Vc Γ U = 0 ∨ cellsBadInd L hNf δ_f δ_w Vc Γ U = 1 := by
  have hm_set : MeasurableSet (cellsBadSet L hNf δ_f δ_w Vc Γ) := by
    have heq : cellsBadSet L hNf δ_f δ_w Vc Γ =
        ⋃ w ∈ Γ, { U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w w } := by
      ext U'
      simp [cellsBadSet]
    rw [heq]
    exact Finset.measurableSet_biUnion Γ fun w _ ↦
      measurableSet_badCellSection L hNf δ_f δ_w Vc w
  refine ⟨hm_set, measurable_const.indicator hm_set, fun U ↦ ?_⟩
  unfold cellsBadInd
  by_cases h : U ∈ cellsBadSet L hNf δ_f δ_w Vc Γ
  · right
    exact Set.indicator_of_mem h _
  · left
    exact Set.indicator_of_notMem h _

/-- **THE COST OF A SET OF CELLS AT EVERY OUTSIDE.** For thresholds `0 < δ_f`,
    `256 δ_f < δ_w` and `0 < a_ker ≤ 1 / (10¹⁷ d²)` there are `D₀`, `c_gain`, `T_c_max`, `β_c`
    with: for every set `Γ` of cells, every set `S` of fine links that holds the non-tree links
    of the `D₀`-collar of `Γ`, a coarse field with pair deficits at most `T_c ≤ T_c_max` on the
    `(D₀ + 4)`-collar of `Γ`, `β ≥ β_c` and EVERY fine field `U`: the mean over `S`, given the
    coarse field and the links of `U` off `S`, of the indicator of the fields with a bad cell
    in `Γ` is at most `card Γ · exp (-(c_gain β / 4))`. -/
theorem stepSetCondExpect_cellsBadInd_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {δ_f δ_w : ℝ} (hδf_pos : 0 < δ_f) (hgap_lt : 256 * δ_f < δ_w) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Γ : Finset (Site4D Nc))
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ Γ → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) Γ →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (U : Link4D Nf → G),
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
            (cellsBadInd L hNf δ_f δ_w Vc Γ) Vc U ≤
          (Γ.card : ℝ) * Real.exp (-(c_gain * β / 4)) := by
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hpkt⟩ :=
    badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 L ha_pos ha_max hδf_pos hgap_lt
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf Γ S _ hS Vc T_c hTc_nn hTc_le hVc β hβ U
  obtain ⟨q, _, hq, hb⟩ := hpkt hNf Γ S hS Vc hTc_nn hTc_le hVc hβ U
  have hb' : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
      (cellsBadInd L hNf δ_f δ_w Vc Γ) Vc U ≤ (Γ.card : ℝ) * (2 * q) := hb
  exact hb'.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))

/-- **THE WEIGHT OF THE FIELDS WITH A BAD CELL UNDER ONE STEP.** With the constants of
    `stepSetCondExpect_cellsBadInd_le`: for every set `Γ` of cells, a coarse field with pair
    deficits at most `T_c ≤ T_c_max` on the `(D₀ + 4)`-collar of `Γ` and `β ≥ β_c`, the mean
    under one step at the coarse field, at Wilson's weight, of the indicator of the fields
    with a bad cell in `Γ` is at most `card Γ · exp (-(c_gain β / 4))`. -/
theorem weightCondFluctExpect_cellsBadInd_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {δ_f δ_w : ℝ} (hδf_pos : 0 < δ_f) (hgap_lt : 256 * δ_f < δ_w) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Γ : Finset (Site4D Nc))
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) Γ →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β),
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (cellsBadInd L hNf δ_f δ_w Vc Γ) Vc ≤
          (Γ.card : ℝ) * Real.exp (-(c_gain * β / 4)) := by
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hcost⟩ :=
    stepSetCondExpect_cellsBadInd_le L ha_pos ha_max hδf_pos hgap_lt
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf Γ Vc T_c hTc_nn hTc_le hVc β hβ
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have h := hcost hNf Γ (fun _ : Link4D Nf ↦ True) (fun _ _ _ ↦ trivial) Vc hTc_nn hTc_le hVc
    hβ (fun _ : Link4D Nf ↦ (1 : G))
  rw [← stepSetCondExpectW_true_eq G hs (a_ker * β) (wilsonBoltzmann4D L.carrier.wilsonPlaq β)
      (cellsBadInd L hNf δ_f δ_w Vc Γ) Vc (fun _ : Link4D Nf ↦ (1 : G)),
    stepSetCondExpectW_wilson G hs (a_ker * β) β (fun _ : Link4D Nf ↦ True)
      (cellsBadInd L hNf δ_f δ_w Vc Γ) Vc (fun _ : Link4D Nf ↦ (1 : G))]
  exact h

/-! ## Section 2. The thresholds of the cells from the radii, and the collar of a collar -/

/-- **THRESHOLDS FROM THE RADII.** For positive radii of the chart, of the plaquettes and of
    the alignment there are thresholds `0 < δ_f`, `0 < δ_w` with `256 δ_f < δ_w` whose radius
    `ε = √(6112 δ_f + 8 δ_w)` is below the radius of the logarithm and has `2 ε ≤ r_sf`,
    `7 ε ≤ 2 r_plaq`, `5 ε ≤ r_align`. -/
theorem exists_thresholds_of_radii {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {r_sf r_plaq r_align : ℝ} (hrsf_pos : 0 < r_sf) (hrplaq_pos : 0 < r_plaq)
    (hralign_pos : 0 < r_align) :
    ∃ δ_f δ_w : ℝ, 0 < δ_f ∧ 0 < δ_w ∧ 256 * δ_f < δ_w ∧
      Real.sqrt (6112 * δ_f + 8 * δ_w) <
        frobLogRadius (carrierRange L) (isClosed_carrierRange L) ∧
      2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf ∧
      7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq ∧
      5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align := by
  have hlog_pos : 0 < frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    frobLogRadius_pos (carrierRange L) (isClosed_carrierRange L)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (frobLogRadius (carrierRange L)
      (isClosed_carrierRange L) / 2) (min (r_sf / 2) (min (2 * r_plaq / 7) (r_align / 5))) :=
    ⟨_, rfl⟩
  have hb_pos : 0 < b := by
    rw [hb]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  have hb1 : b ≤ frobLogRadius (carrierRange L) (isClosed_carrierRange L) / 2 := by
    rw [hb]
    exact min_le_left _ _
  have hb2 : b ≤ r_sf / 2 := by
    rw [hb]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hb3 : b ≤ 2 * r_plaq / 7 := by
    rw [hb]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hb4 : b ≤ r_align / 5 := by
    rw [hb]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδf_pos : 0 < b ^ 2 / 9000 := by positivity
  have hsq_le : Real.sqrt (6112 * (b ^ 2 / 9000) + 8 * (300 * (b ^ 2 / 9000))) ≤ b := by
    rw [Real.sqrt_le_left hb_pos.le]
    nlinarith only [sq_nonneg b]
  refine ⟨b ^ 2 / 9000, 300 * (b ^ 2 / 9000), hδf_pos, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hδf_pos]
  · linarith only [hsq_le, hb1, hlog_pos]
  · linarith only [hsq_le, hb2]
  · linarith only [hsq_le, hb3]
  · linarith only [hsq_le, hb4]

/-- The `3`-collar of a region lies in the `3`-collar of its `2`-collar. -/
theorem regCollarBlocks_three_subset_three_two {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) :
    regCollarBlocks Nc 3 Λ ⊆ regCollarBlocks Nc 3 (regCollarBlocks Nc 2 Λ) := fun z hz ↦ by
  obtain ⟨_, z₀, hz₀, hd⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, z₀, subset_regCollarBlocks 2 Λ hz₀, hd⟩

/-! ## Section 3. What the absence of bad cells gives on the collar of a region -/

/-- **A FIELD WITH NO BAD CELL IS IN THE CHART OF THE CANONICAL BACKGROUND AND MEETS THE TWO
    COLLAR CONDITIONS** (root 852, `polymerBufferComplement_satisfies_collar_hyp`, in the
    letters of this module): if no cell of a set `Γ` that holds the `3`-collar of the region
    is bad for `(V, U)`, then `(V, U)` is in `regPatchedCollarEvent` of the region. -/
theorem mem_regPatchedCollarEvent_of_no_bad_cell {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {δ_f δ_w r_sf r_plaq r_align : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    {V : Link4D Nc → G} {U : Link4D Nf → G} {Γ : Finset (Site4D Nc)}
    (hΓ : regCollarBlocks Nc 3 Λ ⊆ Γ)
    (hgood : U ∉ cellsBadSet L hNf δ_f δ_w V Γ) :
    (V, U) ∈ regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align :=
  (polymerBufferComplement_satisfies_collar_hyp L hNf).2 Λ hδf hδw hdel hrsf hrplaq hralign
    (fun w hw hbad ↦ hgood ⟨w, hΓ hw, hbad⟩)

/-- **THE COLLAR OF A REGION AT A FIELD WITH NO BAD CELL.** A coarse field `V` within `ρV` of
    the unit on the links based in the `2`-collar of a region `Λ`, and a fine field `U` with no
    bad cell in the `3`-collar of the `2`-collar of `Λ`. With the canonical background of `V`
    inside `Λ` and the tree-gauge values of `U` outside (`regOutProj`): `U` is in the chart
    event of `Λ`; the plaquettes of the patched background on the `1`-collar are within
    `2 r_plaq` of the unit; the patched background is aligned with `V` on the active links at
    the radius `r_align`; and every link of the patched background based in a block of the
    `2`-collar is within `ρV + (3/2) √m r_sf` of the unit. -/
theorem collar_of_no_bad_cell {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {δ_f δ_w r_sf r_plaq r_align ρV : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hrplaq : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq)
    (hralign : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align)
    (hrm : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10) (hρV : 0 ≤ ρV)
    {V : Link4D Nc → G} {U : Link4D Nf → G}
    (hV : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 2 Λ →
      frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ρV)
    (hgood : U ∉ cellsBadSet L hNf δ_f δ_w V
      (regCollarBlocks Nc 3 (regCollarBlocks Nc 2 Λ))) :
    U ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf ∧
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ
            (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U))) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      AlignedOnActive L hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U)
        r_align V ∧
      ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hNf Λ
          (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U)) e).1.1 - 1) ≤
        ρV + 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
  have hsq0 : 0 ≤ Real.sqrt (6112 * δ_f + 8 * δ_w) := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r_sf := by linarith only [hrsf, hsq0]
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (Real.sqrt_nonneg _) hr0
  -- the two regions
  have h1 := mem_regPatchedCollarEvent_of_no_bad_cell L hNf Λ hδf hδw hdel hrsf hrplaq
    hralign (regCollarBlocks_three_subset_three_two Λ) hgood
  have h2 := mem_regPatchedCollarEvent_of_no_bad_cell L hNf (regCollarBlocks Nc 2 Λ) hδf hδw
    hdel hrsf hrplaq hralign (Finset.Subset.refl _) hgood
  have h1' : U ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf ∧
      (fun v : NonTreeOut4D Nc Nf hNf Λ ↦ treeGaugeFixedNonTree hNf U v.1) ∈
        regExteriorCollarSet L hNf Λ r_plaq r_align V := h1
  have hcol : (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ
            (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U))) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      AlignedOnActive L hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U)
        r_align V := h1'.2
  have h2' : U ∈ regNonTreeChartEvent4D L hNf (regCollarBlocks Nc 2 Λ)
        (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf ∧
      (fun v : NonTreeOut4D Nc Nf hNf (regCollarBlocks Nc 2 Λ) ↦
          treeGaugeFixedNonTree hNf U v.1) ∈
        regExteriorCollarSet L hNf (regCollarBlocks Nc 2 Λ) r_plaq r_align V := h2
  have hch2 : ∀ u : NonTreeIn4D Nc Nf hNf (regCollarBlocks Nc 2 Λ),
      carrierOnto L (treeGaugeFixedNonTree hNf U u.1) ∈
        (fun g : carrierRange L ↦ carrierOnto L (canonicalCoarseBg hNf V u.1) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := h2'.1
  refine ⟨h1'.1, hcol.1, hcol.2, fun e he ↦ ?_⟩
  by_cases het : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · -- a tree link: the background is the unit
    have e1 : nonTreeBgToGroupField L (patchNonTree hNf Λ
        (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U)) e = 1 := by
      unfold nonTreeBgToGroupField extendTreeOne
      exact dite_eq_right (not_not.mpr het)
    have e2 : ((1 : carrierRange L).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 1 := rfl
    rw [e1, e2, sub_self, frobNorm_zero]
    linarith only [hρV, hmr0]
  · -- a non-tree link
    have e1 : nonTreeBgToGroupField L (patchNonTree hNf Λ
        (fun u ↦ canonicalCoarseBg hNf V u.1) (regOutProj hNf Λ U)) e =
        carrierOnto L (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1)
          (regOutProj hNf Λ U) ⟨e, het⟩) := by
      unfold nonTreeBgToGroupField extendTreeOne
      exact dite_eq_left het
    -- the canonical background is within ρV of the unit
    have hcan : frobNorm ((carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1 - 1) ≤ ρV := by
      have hcases : canonicalCoarseBg hNf V ⟨e, het⟩ = 1 ∨
          canonicalCoarseBg hNf V ⟨e, het⟩ = V (fineBlock4D hNf e.1, e.2) := by
        have hdef : canonicalCoarseBg hNf V ⟨e, het⟩ =
            bif ((blockSiteEquiv hNf).symm e.1).2 e.2 then
              V (((blockSiteEquiv hNf).symm e.1).1, e.2) else 1 := rfl
        rw [hdef]
        unfold fineBlock4D
        cases ((blockSiteEquiv hNf).symm e.1).2 e.2
        · left
          rfl
        · right
          rfl
      rcases hcases with hc | hc
      · have e2 : ((1 : carrierRange L).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 1 :=
          rfl
        rw [hc, map_one, e2, sub_self, frobNorm_zero]
        exact hρV
      · rw [hc]
        exact hV (fineBlock4D hNf e.1, e.2) he
    rw [e1]
    by_cases hw : fineBlock4D hNf e.1 ∈ Λ
    · -- inside the region: the canonical background
      have e3 : patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1)
          (regOutProj hNf Λ U) ⟨e, het⟩ = canonicalCoarseBg hNf V ⟨e, het⟩ := by
        unfold patchNonTree
        exact dite_eq_left hw
      rw [e3]
      linarith only [hcan, hmr0]
    · -- outside the region, in its 2-collar: the tree-gauge value of the fine field
      have e3 : patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1)
          (regOutProj hNf Λ U) ⟨e, het⟩ = treeGaugeFixedNonTree hNf U ⟨e, het⟩ := by
        unfold patchNonTree
        exact dite_eq_right hw
      obtain ⟨g, hg, hgeq⟩ := hch2 ⟨⟨e, het⟩, he⟩
      have hg' : g ∈ expEucl (carrierRange L) (isClosed_carrierRange L) ''
          {x : EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L)
            (isClosed_carrierRange L))) |
            ∀ i : Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)),
              x.ofLp i ∈ Set.Icc (-r_sf) r_sf} := hg
      obtain ⟨x, hx, hxg⟩ := hg'
      have hgeq' : carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩) * g =
          carrierOnto L (treeGaugeFixedNonTree hNf U ⟨e, het⟩) := hgeq
      have hxn : ‖x‖ ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
        eucl_norm_le_sqrt_mul_of_abs_le hr0 fun i ↦ abs_le.mpr ⟨(hx i).1, (hx i).2⟩
      have hexp := expEucl_sub_one_le (carrierRange L) (isClosed_carrierRange L)
        (hxn.trans hrm)
      rw [hxg] at hexp
      have hdist : frobNorm ((carrierOnto L (treeGaugeFixedNonTree hNf U ⟨e, het⟩)).1.1 -
          (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1) ≤
          3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
        rw [← hgeq']
        have e4 : (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩) * g).1.1 -
            (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1 =
            (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1 * (g.1.1 - 1) := by
          rw [mul_sub, mul_one]
          rfl
        rw [e4, frobNorm_unitary_mul_left (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1]
        exact hexp.trans (mul_le_mul_of_nonneg_left hxn (by norm_num))
      have etri : (carrierOnto L (treeGaugeFixedNonTree hNf U ⟨e, het⟩)).1.1 - 1 =
          ((carrierOnto L (treeGaugeFixedNonTree hNf U ⟨e, het⟩)).1.1 -
            (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1) +
          ((carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1 - 1) :=
        (sub_add_sub_cancel _ _ _).symm
      rw [e3, etri]
      have ht := frobNorm_add_le
        ((carrierOnto L (treeGaugeFixedNonTree hNf U ⟨e, het⟩)).1.1 -
          (carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1)
        ((carrierOnto L (canonicalCoarseBg hNf V ⟨e, het⟩)).1.1 - 1)
      linarith only [ht, hdist, hcan]

/-- **ALIGNMENT AT A COARSE FIELD NEAR AN ALIGNED ONE.** If the background of a region is
    aligned with `V` on the active links at the radius `r`, and `V'` is within `2 δ` of `V` on
    the active links, then the background is aligned with `V'` at every radius `r' ≥ r + δ`. -/
theorem alignedOnActive_of_near {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {r δ r' : ℝ} {V V' : Link4D Nc → G}
    (hal : AlignedOnActive L hNf Λ W_bg_Λ W_out r V)
    (hnear : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      frobNorm ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) ≤ 2 * δ)
    (hr' : r + δ ≤ r') :
    AlignedOnActive L hNf Λ W_bg_Λ W_out r' V' := by
  unfold AlignedOnActive at hal ⊢
  intro ℓ hℓ η hη σ
  have h1 := hal ℓ hℓ η hη σ
  have h2 := hnear ℓ hℓ
  obtain ⟨P, hP⟩ : ∃ P : carrierRange L, P = (stapledPathHolonomy
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ := ⟨_, rfl⟩
  rw [← hP] at h1
  rw [← hP]
  have e : (P * carrierOnto L (V' ℓ)).1.1 - 1 =
      ((P * carrierOnto L (V ℓ)).1.1 - 1) +
        P.1.1 * ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) := by
    have e1 : (P * carrierOnto L (V' ℓ)).1.1 = P.1.1 * (carrierOnto L (V' ℓ)).1.1 := rfl
    have e2 : (P * carrierOnto L (V ℓ)).1.1 = P.1.1 * (carrierOnto L (V ℓ)).1.1 := rfl
    rw [e1, e2, mul_sub]
    abel
  rw [e]
  have ht := frobNorm_add_le ((P * carrierOnto L (V ℓ)).1.1 - 1)
    (P.1.1 * ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1))
  rw [frobNorm_unitary_mul_left P.1] at ht
  linarith only [ht, h1, h2, hr']

/-- **THE THREE FIELDS OF A REGIONAL CHART ARE NEAR EACH OTHER.** For three coarse fields
    whose carrier values are the chart fields of a region at `x`, `y` and at their midpoint,
    on the box of the half side `r_sf` with `2 √m r_sf ≤ 1/4`: at every link the carrier
    matrices at `x` and at `y` are within `2 (2 √m r_sf)` of the carrier matrix at the
    midpoint. -/
theorem frobNorm_regChart_triple_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf : ℝ}
    (hr : 0 ≤ r_sf) (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 4)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (Vp Vm V0 : Link4D Nf → G) (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf)
    (hVp : ∀ ℓ : Link4D Nf,
      carrierOnto L (Vp ℓ) = regChartField L hNf Λ W_bg_Λ W_out x ℓ)
    (hVm : ∀ ℓ : Link4D Nf,
      carrierOnto L (Vm ℓ) = regChartField L hNf Λ W_bg_Λ W_out y ℓ)
    (hV0 : ∀ ℓ : Link4D Nf, carrierOnto L (V0 ℓ) =
      regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x i + y i) / 2) ℓ)
    (ℓ : Link4D Nf) :
    frobNorm ((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V0 ℓ)).1.1) ≤
        2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ∧
      frobNorm ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V0 ℓ)).1.1) ≤
        2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
  obtain ⟨Mf, hM_norm, -, hX_val, hY_val, h0_val, -, -⟩ :=
    regChart_three_fields_chart L hNf Λ hr W_bg_Λ W_out x y hx hy
  have hMn := frobNorm_nonneg (Mf ℓ)
  have hHn := frobNorm_nonneg (regChartHalfDiff L hNf Λ x y ℓ)
  have hsum := hM_norm ℓ
  have ep : (carrierOnto L (Vp ℓ)).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) ℓ).1.1 *
        NormedSpace.exp (Mf ℓ + regChartHalfDiff L hNf Λ x y ℓ) := by
    rw [hVp ℓ]
    exact (hX_val ℓ).1
  have em : (carrierOnto L (Vm ℓ)).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) ℓ).1.1 *
        NormedSpace.exp (Mf ℓ - regChartHalfDiff L hNf Λ x y ℓ) := by
    rw [hVm ℓ]
    exact (hY_val ℓ).1
  have e0 : (carrierOnto L (V0 ℓ)).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) ℓ).1.1 *
        NormedSpace.exp (Mf ℓ) := by
    rw [hV0 ℓ]
    exact (h0_val ℓ).1
  constructor
  · rw [ep, e0, ← mul_sub, frobNorm_unitary_mul_left
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) ℓ).1]
    have hMY : frobNorm (Mf ℓ + regChartHalfDiff L hNf Λ x y ℓ) + frobNorm (Mf ℓ) ≤ 1 / 2 := by
      have h1 := frobNorm_add_le (Mf ℓ) (regChartHalfDiff L hNf Λ x y ℓ)
      linarith only [h1, hsum, hr4, hMn, hHn]
    have h := frobNorm_exp_sub_exp_le hMY
    rw [add_sub_cancel_left] at h
    linarith only [h, hsum, hMn]
  · rw [em, e0, ← mul_sub, frobNorm_unitary_mul_left
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) ℓ).1]
    have hMY : frobNorm (Mf ℓ - regChartHalfDiff L hNf Λ x y ℓ) + frobNorm (Mf ℓ) ≤ 1 / 2 := by
      have h1 := frobNorm_sub_le (Mf ℓ) (regChartHalfDiff L hNf Λ x y ℓ)
      linarith only [h1, hsum, hr4, hMn, hHn]
    have h := frobNorm_exp_sub_exp_le hMY
    rw [sub_sub_cancel_left, frobNorm_neg] at h
    linarith only [h, hsum, hMn]

/-! ## Section 4. The share off the chart of a region, and the cut of the good fields -/

/-- **THE SHARE OFF THE CHART AT THE OUTSIDE OF A FINE FIELD IS A MEAN OVER THE NON-TREE LINKS
    OF THE REGION.** At Wilson's weight the mean over the non-tree links of a region, given
    the coarse field and the other fine links of `U`, of the indicator of the fine fields off
    the chart of the region is `regOffChartRatio` (root 911) at the outside `regOutProj` of
    `U`. -/
theorem stepSetCondExpectW_offChart_eq_regOffChartRatio {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ)
        ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) V U =
      regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V (regOutProj hNf Λ U) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hinv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G,
        (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ))
            (gaugeTransform4D g U') =
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U' :=
    fun g hg U' ↦ by
      have hiff : gaugeTransform4D g U' ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf ↔
          U' ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := by
        have htg : treeGaugeFixedNonTree hNf (gaugeTransform4D g U') =
            treeGaugeFixedNonTree hNf U' := (treeGaugeFixedNonTree_props G hNf).2.1 g hg U'
        unfold regNonTreeChartEvent4D
        change (∀ u : NonTreeIn4D Nc Nf hNf Λ, _) ↔ ∀ u : NonTreeIn4D Nc Nf hNf Λ, _
        simp only [htg]
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hiff.mpr h)),
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
      · rw [Set.indicator_of_mem (Set.mem_compl fun hc ↦ h (hiff.mp hc)),
          Set.indicator_of_mem (Set.mem_compl h)]
  rw [stepSetCondExpectW_wilson G hs a β (regNonTreeLinkSet hNf Λ) _ V U,
    stepSetCondExpect_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β hinv V U]
  rfl

/-- **THE CUT OF THE GOOD FIELDS OF A REGION.** A region `Λ`, a set `Γ` of cells that holds its
    `3`-collar, thresholds with the radius `ε = √(6112 δ_f + 8 δ_w)` below the radius of the
    logarithm and `2 ε ≤ r_sf`, a bound `p0 > 0`, and a bound `P` of the mean under one step at
    `V`, at Wilson's weight, of the indicator of the fields with a bad cell in `Γ`. There is a
    measurable `χ` with the values `0` and `1` whose mean under one step at `V` is at most
    `(1 + 1 / p0) P`, and at every fine field `U` with `χ U = 0`: `U` has no bad cell in `Γ`,
    and the share off the chart of `Λ` (canonical background of `V`, radius `r_sf`) at the
    outside of `U` is at most `p0`. -/
theorem exists_good_field_cut {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ Γ : Finset (Site4D Nc))
    (hΓ : regCollarBlocks Nc 3 Λ ⊆ Γ)
    {δ_f δ_w r_sf a β p0 P : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hp0 : 0 < p0) (V : Link4D Nc → G)
    (hP : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
      (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (cellsBadInd L hNf δ_f δ_w V Γ) V ≤ P) :
    ∃ χ : (Link4D Nf → G) → ℝ, Measurable χ ∧ (∀ U, χ U = 0 ∨ χ U = 1) ∧
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) χ V ≤ (1 + 1 / p0) * P ∧
      ∀ U, χ U = 0 → U ∉ cellsBadSet L hNf δ_f δ_w V Γ ∧
        regOffChartRatio L hNf Λ a β (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf V
          (regOutProj hNf Λ U) ≤ p0 := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hW := continuous_wilsonBoltzmann4D G (N := Nf) hs β
  have hWpos : ∀ U : Link4D Nf → G, 0 < wilsonBoltzmann4D L.carrier.wilsonPlaq β U := fun U ↦
    wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β U
  obtain ⟨-, hbm, hb01⟩ := cellsBadInd_props L hNf δ_f δ_w V Γ
  have hE_m : MeasurableSet (regNonTreeChartEvent4D L hNf Λ
      (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a 0
      (fun u ↦ canonicalCoarseBg hNf V u.1) hr_pos hr_lt).1
  have hh_m : Measurable ((regNonTreeChartEvent4D L hNf Λ
      (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hE_m.compl
  have hh01 : ∀ U : Link4D Nf → G,
      0 ≤ (regNonTreeChartEvent4D L hNf Λ
          (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∧
        (regNonTreeChartEvent4D L hNf Λ
          (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 :=
    fun U ↦ by
      by_cases h : U ∈ (regNonTreeChartEvent4D L hNf Λ
          (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ
      · rw [Set.indicator_of_mem h]
        exact ⟨zero_le_one, le_refl _⟩
      · rw [Set.indicator_of_notMem h]
        exact ⟨le_refl _, zero_le_one⟩
  have hg_m : Measurable (fun U : Link4D Nf → G ↦ 1 - cellsBadInd L hNf δ_f δ_w V Γ U) :=
    measurable_const.sub hbm
  have hg01' : ∀ U : Link4D Nf → G, 1 - cellsBadInd L hNf δ_f δ_w V Γ U = 0 ∨
      1 - cellsBadInd L hNf δ_f δ_w V Γ U = 1 := fun U ↦ by
    rcases hb01 U with h0 | h0
    · right
      rw [h0, sub_zero]
    · left
      rw [h0, sub_self]
  have hg01 : ∀ U : Link4D Nf → G, 0 ≤ 1 - cellsBadInd L hNf δ_f δ_w V Γ U ∧
      1 - cellsBadInd L hNf δ_f δ_w V Γ U ≤ 1 := fun U ↦ by
    rcases hg01' U with h0 | h0
    · rw [h0]
      exact ⟨le_refl _, zero_le_one⟩
    · rw [h0]
      exact ⟨zero_le_one, le_refl _⟩
  -- the mean of one less the indicator of the good fields is the weight of the bad cells
  have hP₁ : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
      (wilsonBoltzmann4D L.carrier.wilsonPlaq β)
      (fun U ↦ 1 - (1 - cellsBadInd L hNf δ_f δ_w V Γ U)) V ≤ P := by
    have e : (fun U : Link4D Nf → G ↦ 1 - (1 - cellsBadInd L hNf δ_f δ_w V Γ U)) =
        cellsBadInd L hNf δ_f δ_w V Γ := funext fun U ↦ sub_sub_cancel 1 _
    rw [e]
    exact hP
  -- a field off the chart has a bad cell
  have hle : ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Λ
        (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤
        cellsBadInd L hNf δ_f δ_w V Γ U := fun U ↦ by
    by_cases hbad : U ∈ cellsBadSet L hNf δ_f δ_w V Γ
    · have e1 : cellsBadInd L hNf δ_f δ_w V Γ U = 1 := by
        unfold cellsBadInd
        exact Set.indicator_of_mem hbad _
      rw [e1]
      exact (hh01 U).2
    · have hmem := mem_regPatchedCollarEvent_of_no_bad_cell L hNf Λ hδf hδw hdel hrsf
        (r_plaq := 7 / 2 * Real.sqrt (6112 * δ_f + 8 * δ_w))
        (r_align := 5 * Real.sqrt (6112 * δ_f + 8 * δ_w)) (by linarith only)
        (le_refl _) hΓ hbad
      have hmem' : U ∈ regNonTreeChartEvent4D L hNf Λ
            (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf ∧
          (fun v : NonTreeOut4D Nc Nf hNf Λ ↦ treeGaugeFixedNonTree hNf U v.1) ∈
            regExteriorCollarSet L hNf Λ (7 / 2 * Real.sqrt (6112 * δ_f + 8 * δ_w))
              (5 * Real.sqrt (6112 * δ_f + 8 * δ_w)) V := hmem
      have hch := hmem'.1
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hch)]
      rcases hb01 U with h0 | h0
      · exact h0.ge
      · rw [h0]
        exact zero_le_one
  have hP₂ : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
      (wilsonBoltzmann4D L.carrier.wilsonPlaq β)
      ((regNonTreeChartEvent4D L hNf Λ
        (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) V ≤ P := by
    have hb_b : ∀ U : Link4D Nf → G, |cellsBadInd L hNf δ_f δ_w V Γ U| ≤ 1 := fun U ↦ by
      rcases hb01 U with h0 | h0
      · rw [h0, abs_zero]
        exact zero_le_one
      · exact ((congrArg abs h0).trans abs_one).le
    have hh_b : ∀ U : Link4D Nf → G, |(regNonTreeChartEvent4D L hNf Λ
        (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U| ≤ 1 :=
      fun U ↦ by
        rw [abs_of_nonneg (hh01 U).1]
        exact (hh01 U).2
    have hmono := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hh_m hbm
      hh_b hb_b hle V (fun _ : Link4D Nf ↦ (1 : G))
    rw [stepSetCondExpectW_true_eq G hs a (wilsonBoltzmann4D L.carrier.wilsonPlaq β) _ V
        (fun _ : Link4D Nf ↦ (1 : G)),
      stepSetCondExpectW_true_eq G hs a (wilsonBoltzmann4D L.carrier.wilsonPlaq β) _ V
        (fun _ : Link4D Nf ↦ (1 : G))] at hmono
    exact hmono.trans hP
  have hmark := weightCondFluctExpect_cutoff_of_small_share_le G hs a hW hWpos
    (regNonTreeLinkSet hNf Λ) hg_m hh_m hg01 hh01 hp0 V hP₁ hP₂
  have hq_m : Measurable (fun U : Link4D Nf → G ↦
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ)
        ((regNonTreeChartEvent4D L hNf Λ
          (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) V U) :=
    measurable_stepSetCondExpectW G hs a hW (regNonTreeLinkSet hNf Λ) hh_m V
  refine ⟨fun U ↦ 1 - (1 - cellsBadInd L hNf δ_f δ_w V Γ U) *
      (if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ)
          ((regNonTreeChartEvent4D L hNf Λ
            (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) V U ≤ p0
        then (1 : ℝ) else 0),
    measurable_const.sub (hg_m.mul (Measurable.ite (measurableSet_le hq_m measurable_const)
      measurable_const measurable_const)),
    fun U ↦ one_sub_mul_ite_eq_zero_or_one _ p0 (hg01' U), ?_, fun U hU ↦ ?_⟩
  · have e : P + P / p0 = (1 + 1 / p0) * P := by ring
    rw [← e]
    exact hmark
  · obtain ⟨hg1, hq⟩ := (one_sub_mul_ite_eq_zero_iff _ _ p0).mp hU
    have hb0 : cellsBadInd L hNf δ_f δ_w V Γ U = 0 := by linarith only [hg1]
    refine ⟨fun hbad ↦ ?_, ?_⟩
    · have e1 : cellsBadInd L hNf δ_f δ_w V Γ U = 1 := by
        unfold cellsBadInd
        exact Set.indicator_of_mem hbad _
      rw [e1] at hb0
      exact one_ne_zero hb0
    · rw [stepSetCondExpectW_offChart_eq_regOffChartRatio L hNf Λ a β
        (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf V U] at hq
      exact hq

/-! ## Section 5. The midpoint inequality at the whole first-level weight, from the collar -/

set_option maxHeartbeats 3200000 in
-- The statements of roots 2429 and 2618 are instantiated with about sixty hypotheses each;
-- the elaboration exceeds the default limit as the welds of those statements do.
/-- **THE MIDPOINT INEQUALITY OF THE CHART POTENTIAL OF THE SECOND STEP AT THE WHOLE WEIGHT OF
    THE FIRST BLOCK LEVEL, FROM THE COLLAR OF THE REGION.** Three lattices `Nf = 2 N1`,
    `N1 = 2 N2`, a region `Λ2` of the second block lattice, a region `Λ1` of the first block
    lattice that holds the sites of the blocks of `Λ2` and the ball of the radius `R` about
    `z`, three first-block fields that are the chart fields of `Λ2` at `y`, `y'` and at their
    midpoint `V10`. IF `V10` has the relative form about `z` (root 1704), is within `ρV` of the
    unit on the links based in the `2`-collar of `Λ1`, and has pair deficits at most
    `T_c ≤ T_c_max` on the `(D₀ + 4)`-collar of the `3`-collar of the `2`-collar of `Λ1`,
    with `β ≥ β_c`, the hypotheses of root 2429 that do not read the outside of `Λ1`, the radii
    `ral + 2 √m r2 ≤ ra1` and `ρV + (3/2) √m r1 ≤ ρ1`, and
    `p = (1 + 1 / p0) card (cells) exp (-(c_gain β / 4)) < 1`, THEN with
    `P = stepChartPot` of `Λ2` at the fine weight of the first block level and
    `w = 4 · 8 (1/2)^J (exp K₁ - exp (-K₁)) exp K₁`:
    `P ((y + y') / 2) ≤ (P y + P y') / 2 - (κ / 8) Σ (y - y')² + w² / 8 +
    p (exp x cosh (x + w / 2 + 2 K₁) - 1)`, `x = max (K + K₁² / 2 + sd) 0`. The constants
    `D₀`, `c_gain`, `T_c_max`, `β_c` are fixed by the group, the sharpness factor `a` and the
    three radii `r1`, `rp1`, `ral`. -/
theorem stepChartPot_firstBlockWeight_midpoint_of_clean_collar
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
        (6 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + (a * β) / 408) *
            (n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2) ^ 2) +
          4 * |(a * β)| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) ≤ 1 / 2 →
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
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hmain⟩ := firstBlockLevel_chart_midpoint L hS hK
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

end Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D
