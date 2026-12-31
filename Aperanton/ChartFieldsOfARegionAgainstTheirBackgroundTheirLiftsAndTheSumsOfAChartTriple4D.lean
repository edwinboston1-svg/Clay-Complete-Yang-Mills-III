/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
import Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
import Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
/-!
# The chart fields of a region against their background, their lifts, and the sums of a chart
triple

Namespace
`Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`pairDeficit` with its rules at the unit, at inverses and at products of four factors (root
923); `two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b` (root 1001); `wilsonPlaq_eq_matrixPlaq`,
`carrierOnto`, `surjective_carrierOnto`, `frobNorm` with its rules; `plaquetteHolonomy4D`
(root 89); `regChartField` (root 2113); `regChartHalfDiff` (root 2358);
`regChart_three_fields_chart`, `regChartHalfDiffEucl`, `regChartHalfDiff_eq_lieMat`, `lieMat`,
`frobNorm_lieMat` (root 2377); `nonTreeBgToGroupField`, `patchNonTree`, `extendTreeZero`,
`sum_norm_sq_extendTreeZero`, `linPlaqCurl` (root 485); `frobNorm_exp_sub_exp_le` (root 480);
`coarseCurlForm` (root 2466), `linkNormSq` (root 2417), `coarseCurlForm_le_linkNormSq` (root
2474).

## What it proves

1. `pairDeficit_one_le_of_frobNorm_sub_one_le`: a group element whose carrier matrix is within
   `ε` of the unit in the Frobenius norm has the pair deficit at most `ε² / 2` against the
   unit.
2. `pairDeficit_one_plaquetteHolonomy4D_le`: if the four links of a plaquette have pair
   deficits at most `ε` against the unit, the plaquette holonomy has the pair deficit at most
   `16 ε` against the unit.
3. `frobNorm_regChartField_sub_bg_le`: at every link the carrier matrix of the chart field of
   a region at a point of the box of the half side `r_sf`, `2 √m r_sf ≤ 1/4`, is within
   `2 (2 √m r_sf)` of the matrix of the background of the chart.
4. `regChartField_eq_midpoint_of_block_notMem`: at a link whose block is outside the region
   the chart fields at two points of the box are equal to the chart field at their midpoint.
5. `exists_lifts_of_three_fields`: three fields with values in the carrier range have lifts
   to the group such that the first and the second lift equal the third wherever their
   carrier values do.
6. `sum_frobNorm_regChartHalfDiff_le`: for two points of the box and a bound `n` of the number
   of the fine links based in the blocks of the region: the sum over the links of the norms
   of the half difference of the chart is at most `n (2 √m r_sf)`, and its square is at most
   `n` times a quarter of the squared distance of the two points.
7. `sum_norm_sq_regChartHalfDiffEucl_eq`: the sum over the non-tree links of the squared norms
   of the vectors of the half difference is a quarter of the squared distance of the points.
8. `sum_norm_sq_linPlaqCurl_extendTreeZero_le`: the sum of the squared plaquette curls of a
   field of the non-tree links, extended by zero, is at most `24` times the sum of its
   squared norms.
9. `exp_le_and_exp_sub_exp_neg_le`: for `0 ≤ K ≤ 1/2`: `exp K ≤ 1 + 2 K` and
   `exp K - exp (-K) ≤ 3 K`.

## The row

On file before this module, each read with its proof on 2026-12-25. Root 2429 holds inside
the proof of its statement the sums of the half difference of a chart triple (its support in
the blocks of the region, the two bounds of the sum of the norms, the curl form against the
squared norm); root 2627 holds the distance of the two outer chart fields to the chart field
at the midpoint (`frobNorm_regChart_triple_sub_le`) and the nearness to the unit of a
canonical background; root 1001 holds the pair deficit of an element of the carrier range as
half the squared Frobenius distance to the unit, and three more modules hold it as private
lemmas; root 923 holds the pair deficit of a product of four factors; root 2474 holds the
curl form of a link field against its squared norm at every field. Here these stand as
statements of their own, in the letters the closing statement of the first block level reads:
the pair deficits of the plaquettes of a chart field from the nearness of the background to
the unit (1, 2, 3), the agreement of the lifts of a chart triple off the region (4, 5), and
the three sums of the triple in the squared distance of its two points (6, 7, 8).

## The constants at the values the hypotheses force

Statements 1 to 3 together: a background within `ρ` of the unit on the four links of a
plaquette and a point of the box give the pair deficit of the plaquette of the chart field
at most `8 (ρ + 2 (2 √m r_sf))²`; at `ρ = 10⁻⁸` and `2 √m r_sf = 10⁻⁸` it is `7.2 · 10⁻¹⁵`.
Statement 6: the square of the sum of the norms is at most `n` times the sum of the squares
(Cauchy's inequality on the links of the blocks of the region; equality when all the norms
are equal). Statement 8: the constant `24` is four links a plaquette, six plaquettes a link.
Statement 9 at `K = 1/2`: `exp K = 1.6487` against `2`, and `exp K - exp (-K) = 1.0422`
against `1.5`.

## The controls

Statement 1 at `ε = 0`: the carrier matrix is the unit and the pair deficit, which is never
negative, is zero. Statement 3 at `r_sf = 0`: the box is one point and the chart field is the
background. Statement 5 with three equal fields: the three lifts are equal. Statements 6 and
7 at `x = y`: the half difference is zero, both sides are zero. Statement 8 at the field
zero: both sides are zero. Statement 9 at `K = 0`: `1 ≤ 1` and `0 ≤ 0`.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): at the level
below the top, `MidConvexOn` (root 868) of the chart potential `stepChartPot` (root 2591) of
the second step at the whole weight of the first block level, on the chart box of a region,
which root 2593 and the member (a1) of the class of a level take as their hypothesis. Root
2627 holds its midpoint inequality at a chart triple from the relative form, the nearness to
the unit and the pair deficits of the midpoint field, and the three numbers `K₁`, `K`, `sd`
of the triple; the statements here turn those into hypotheses on the background of the chart
alone. For the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise
of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`pairDeficit_one_le_of_frobNorm_sub_one_le`; `pairDeficit_one_plaquetteHolonomy4D_le`;
`frobNorm_regChartField_sub_bg_le`; `regChartField_eq_midpoint_of_block_notMem`;
`exists_lifts_of_three_fields`; `sum_frobNorm_regChartHalfDiff_le`;
`sum_norm_sq_regChartHalfDiffEucl_eq`; `sum_norm_sq_linPlaqCurl_extendTreeZero_le`;
`exp_le_and_exp_sub_exp_neg_le`.

## The proofs

(1) the identity of root 1001 at the carrier value of the element, the plaquette function of
the carrier being the matrix one. (2) the rule of four factors of root 923 at the four links
against four units. (3), (4) `regChart_three_fields_chart` of root 2377 at the pair `(x, x)`
and at the pair `(x, y)`: the chart field is the background times an exponential, and the
half difference is zero at the links of the blocks outside the region; the difference of two
exponentials by root 480. (5) a section of the surjection `carrierOnto`, taken at the third
value where the values agree. (6) the support of the half difference, the bound of its norm
at a link and Cauchy's inequality. (7) the sum of root 485 over the non-tree links and the
norm of `lieMat`. (8) root 2474 at the extension by zero. (9) `exp K ≤ 1 / (1 - K)` and
`1 - K ≤ exp (-K)`.

## The domain of the statements

Every compact connected simple Lie group in the frame of the library, lattices with
`Nf = 2 Nc`, every region; statement 2: every lattice; statement 5: every index type;
statement 8: every normed group of values; statement 9: real numbers.
-/

set_option autoImplicit false

namespace Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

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

open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (pairDeficit pairDeficit_one_left
  pairDeficit_inv pairDeficit_mul4_le)
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
  (two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b)
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (regChartHalfDiff)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChart_three_fields_chart regChartHalfDiffEucl regChartHalfDiff_eq_lieMat lieMat
  frobNorm_lieMat)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
  (coarseCurlForm_le_linkNormSq)

/-! ## Section 1. The pair deficit against the unit from the Frobenius distance -/

/-- **THE PAIR DEFICIT AGAINST THE UNIT IS HALF THE SQUARED FROBENIUS DISTANCE.** A group
    element whose carrier matrix is within `ε` of the unit has the pair deficit at most
    `ε² / 2` against the unit. -/
theorem pairDeficit_one_le_of_frobNorm_sub_one_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {g : G} {ε : ℝ}
    (h : frobNorm ((carrierOnto L g).1.1 - 1) ≤ ε) :
    pairDeficit L.carrier.rep 1 g ≤ ε ^ 2 / 2 := by
  have e := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L (carrierOnto L g)
  have e' : charPlaq G L.carrier.rep g = matrixPlaq L (carrierOnto L g) :=
    wilsonPlaq_eq_matrixPlaq L g
  have h2 := pow_le_pow_left₀ (frobNorm_nonneg ((carrierOnto L g).1.1 - 1)) h 2
  rw [pairDeficit_one_left, e']
  linarith only [e, h2]

/-- **THE PAIR DEFICIT OF A PLAQUETTE AGAINST THE UNIT FROM ITS FOUR LINKS.** If the four links
    of a plaquette have pair deficits at most `ε` against the unit, the plaquette holonomy has
    the pair deficit at most `16 ε` against the unit. -/
theorem pairDeficit_one_plaquetteHolonomy4D_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (V : Link4D N → G)
    (p : Plaquette4D N) {ε : ℝ}
    (h1 : pairDeficit L.carrier.rep 1 (V (p.1, p.2.1.1)) ≤ ε)
    (h2 : pairDeficit L.carrier.rep 1 (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ≤ ε)
    (h3 : pairDeficit L.carrier.rep 1 (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ≤ ε)
    (h4 : pairDeficit L.carrier.rep 1 (V (p.1, p.2.1.2)) ≤ ε) :
    pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V p) ≤ 16 * ε := by
  have h3' : pairDeficit L.carrier.rep (1 : G)⁻¹
      (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ ≤ ε := by
    rw [pairDeficit_inv]
    exact h3
  have h4' : pairDeficit L.carrier.rep (1 : G)⁻¹ (V (p.1, p.2.1.2))⁻¹ ≤ ε := by
    rw [pairDeficit_inv]
    exact h4
  have key := pairDeficit_mul4_le L.carrier.rep h1 h2 h3' h4'
  have e : (1 : G) * 1 * (1 : G)⁻¹ * (1 : G)⁻¹ = 1 := by group
  rw [e] at key
  exact key

/-! ## Section 2. A chart field of a region against its background, and off the region -/

/-- **A CHART FIELD IS WITHIN `2 (2 √m r)` OF ITS BACKGROUND.** At every link the carrier matrix
    of the chart field of a region at a point of the box of the half side `r_sf`,
    `2 √m r_sf ≤ 1/4`, is within `2 (2 √m r_sf)` of the matrix of the background. -/
theorem frobNorm_regChartField_sub_bg_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf : ℝ}
    (hr : 0 ≤ r_sf) (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 4)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (e : Link4D Nf) :
    frobNorm ((regChartField L hNf Λ W_bg_Λ W_out x e).1.1 -
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1) ≤
      2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
  obtain ⟨Mf, hM_norm, -, hX_val, -, -, -, -⟩ :=
    regChart_three_fields_chart L hNf Λ hr W_bg_Λ W_out x x hx hx
  have hsum := hM_norm e
  have hA : frobNorm (Mf e + regChartHalfDiff L hNf Λ x x e) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    (frobNorm_add_le _ _).trans hsum
  have hMY : frobNorm (Mf e + regChartHalfDiff L hNf Λ x x e) +
      frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ≤ 1 / 2 := by
    rw [frobNorm_zero]
    linarith only [hA, hr4]
  have h := frobNorm_exp_sub_exp_le hMY
  rw [NormedSpace.exp_zero, sub_zero] at h
  have e1 : (regChartField L hNf Λ W_bg_Λ W_out x e).1.1 -
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 =
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 *
        (NormedSpace.exp (Mf e + regChartHalfDiff L hNf Λ x x e) - 1) := by
    rw [(hX_val e).1, mul_sub, mul_one]
  rw [e1, frobNorm_unitary_mul_left
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1]
  linarith only [h, hA]

/-- **THE CHART FIELDS OF A REGION AGREE AT THE LINKS OF THE BLOCKS OUTSIDE IT.** At a link whose
    block is outside the region the chart fields at two points of the box equal the chart
    field at their midpoint. -/
theorem regChartField_eq_midpoint_of_block_notMem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf : ℝ}
    (hr : 0 ≤ r_sf)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf)
    {e : Link4D Nf} (he : fineBlock4D hNf e.1 ∉ Λ) :
    regChartField L hNf Λ W_bg_Λ W_out x e =
        regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x i + y i) / 2) e ∧
      regChartField L hNf Λ W_bg_Λ W_out y e =
        regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x i + y i) / 2) e := by
  obtain ⟨Mf, -, -, hX_val, hY_val, h0_val, hout, -⟩ :=
    regChart_three_fields_chart L hNf Λ hr W_bg_Λ W_out x y hx hy
  have h0 := hout e he
  constructor
  · apply Subtype.ext
    apply Subtype.ext
    rw [(hX_val e).1, (h0_val e).1, h0, add_zero]
  · apply Subtype.ext
    apply Subtype.ext
    rw [(hY_val e).1, (h0_val e).1, h0, sub_zero]

/-! ## Section 3. Lifts of three fields of carrier values -/

/-- **LIFTS OF THREE FIELDS THAT AGREE WHERE THE FIELDS AGREE.** For three fields with values
    in the carrier range there are three fields of group elements with those carrier values,
    such that the first and the second equal the third wherever their carrier values do. -/
theorem exists_lifts_of_three_fields {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {ι : Type*} (cp cm c0 : ι → carrierRange L) :
    ∃ Vp Vm V0 : ι → G, (∀ i, carrierOnto L (Vp i) = cp i) ∧
      (∀ i, carrierOnto L (Vm i) = cm i) ∧ (∀ i, carrierOnto L (V0 i) = c0 i) ∧
      (∀ i, cp i = c0 i → Vp i = V0 i) ∧ (∀ i, cm i = c0 i → Vm i = V0 i) := by
  classical
  have hsurj : ∀ b : carrierRange L, ∃ g : G, carrierOnto L g = b := surjective_carrierOnto L
  choose f hf using hsurj
  refine ⟨fun i ↦ if cp i = c0 i then f (c0 i) else f (cp i),
    fun i ↦ if cm i = c0 i then f (c0 i) else f (cm i), fun i ↦ f (c0 i),
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ hf (c0 i), fun i h ↦ ?_, fun i h ↦ ?_⟩
  · change carrierOnto L (if cp i = c0 i then f (c0 i) else f (cp i)) = cp i
    by_cases h : cp i = c0 i
    · rw [ite_eq_left h, hf, h]
    · rw [ite_eq_right h, hf]
  · change carrierOnto L (if cm i = c0 i then f (c0 i) else f (cm i)) = cm i
    by_cases h : cm i = c0 i
    · rw [ite_eq_left h, hf, h]
    · rw [ite_eq_right h, hf]
  · change (if cp i = c0 i then f (c0 i) else f (cp i)) = f (c0 i)
    rw [ite_eq_left h]
  · change (if cm i = c0 i then f (c0 i) else f (cm i)) = f (c0 i)
    rw [ite_eq_left h]

/-! ## Section 4. The sums of a chart triple in the squared distance of its two points -/

/-- **THE SUM OF THE NORMS OF THE HALF DIFFERENCE OF A CHART.** For two points of the box of the
    half side `r_sf` and a bound `n` of the number of the fine links based in the blocks of
    the region: the sum over the links of the norms of the half difference is at most
    `n (2 √m r_sf)`, and its square is at most `n` times a quarter of the squared distance of
    the two points. -/
theorem sum_frobNorm_regChartHalfDiff_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf n : ℝ}
    (hr : 0 ≤ r_sf)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf)
    (hn : ((Finset.univ.filter fun ℓ : Link4D Nf ↦ fineBlock4D hNf ℓ.1 ∈ Λ).card : ℝ) ≤ n) :
    (∑ ℓ : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x y ℓ)) ≤
        n * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ∧
      (∑ ℓ : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x y ℓ)) ^ 2 ≤
        n * (1 / 4 * ∑ i, (x i - y i) ^ 2) := by
  obtain ⟨Mf, hM_norm, -, -, -, -, hout, hpars⟩ :=
    regChart_three_fields_chart L hNf Λ hr W_bg_Λ W_out x y hx hy
  have hrad0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr
  have hHr : ∀ ℓ : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x y ℓ) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := fun ℓ ↦ by
    have h := hM_norm ℓ
    linarith only [h, frobNorm_nonneg (Mf ℓ)]
  obtain ⟨s, hs⟩ : ∃ s : Finset (Link4D Nf),
      s = Finset.univ.filter fun ℓ : Link4D Nf ↦ fineBlock4D hNf ℓ.1 ∈ Λ := ⟨_, rfl⟩
  have hcard : ((s.card : ℝ)) ≤ n := by
    rw [hs]
    exact hn
  have hsupp : ∀ ℓ : Link4D Nf, ℓ ∉ s → regChartHalfDiff L hNf Λ x y ℓ = 0 := fun ℓ hℓ ↦
    hout ℓ fun hz ↦ hℓ (by
      rw [hs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have eS1 : (∑ ℓ : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x y ℓ)) =
      ∑ ℓ ∈ s, frobNorm (regChartHalfDiff L hNf Λ x y ℓ) :=
    (Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by
      rw [hsupp ℓ hℓ, frobNorm_zero]).symm
  have eS2 : (∑ ℓ : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x y ℓ) ^ 2) =
      ∑ ℓ ∈ s, frobNorm (regChartHalfDiff L hNf Λ x y ℓ) ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by
      rw [hsupp ℓ hℓ, frobNorm_zero, zero_pow two_ne_zero]).symm
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hcard
  constructor
  · rw [eS1]
    have h := Finset.sum_le_card_nsmul s
      (fun ℓ ↦ frobNorm (regChartHalfDiff L hNf Λ x y ℓ))
      (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) fun ℓ _ ↦ hHr ℓ
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcard hrad0)
  · rw [eS1, ← hpars, eS2]
    have h := sq_sum_le_card_mul_sum_sq (s := s)
      (f := fun ℓ ↦ frobNorm (regChartHalfDiff L hNf Λ x y ℓ))
    have h2 := mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun ℓ (_ : ℓ ∈ s) ↦
        sq_nonneg (frobNorm (regChartHalfDiff L hNf Λ x y ℓ)))
    exact h.trans h2

/-- **THE SQUARED NORM OF THE VECTORS OF THE HALF DIFFERENCE.** The sum over the non-tree links
    of the squared norms of the vectors of the half difference of a chart at two points of
    the box is a quarter of the squared distance of the points. -/
theorem sum_norm_sq_regChartHalfDiffEucl_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf : ℝ}
    (hr : 0 ≤ r_sf)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x y : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf) :
    (∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x y w‖ ^ 2) =
      1 / 4 * ∑ i, (x i - y i) ^ 2 := by
  obtain ⟨Mf, -, -, -, -, -, -, hpars⟩ :=
    regChart_three_fields_chart L hNf Λ hr W_bg_Λ W_out x y hx hy
  rw [← hpars, ← sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hNf Λ x y)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [regChartHalfDiff_eq_lieMat L hNf Λ x y ℓ, frobNorm_lieMat]

/-- **THE CURL FORM OF A FIELD OFF THE TREES AGAINST ITS SQUARED NORM.** The sum of the squared
    plaquette curls of a field of the non-tree links, extended by zero, is at most `24` times
    the sum of its squared norms. -/
theorem sum_norm_sq_linPlaqCurl_extendTreeZero_le {E : Type*} [NormedAddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X : NonTreeLink4D Nc Nf → E) :
    (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2) ≤
      24 * ∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2 := by
  have h := coarseCurlForm_le_linkNormSq (extendTreeZero X)
  unfold coarseCurlForm linkNormSq at h
  rw [sum_norm_sq_extendTreeZero X] at h
  exact h

/-! ## Section 5. Two bounds of the exponential near zero -/

/-- For `0 ≤ K ≤ 1/2`: `exp K ≤ 1 + 2 K` and `exp K - exp (-K) ≤ 3 K`. -/
theorem exp_le_and_exp_sub_exp_neg_le {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 2) :
    Real.exp K ≤ 1 + 2 * K ∧ Real.exp K - Real.exp (-K) ≤ 3 * K := by
  have he : Real.exp K ≤ 1 + 2 * K := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hK0 (by linarith only [hK] : K < 1)
    have h2 : 1 / (1 - K) ≤ 1 + 2 * K := by
      rw [div_le_iff₀ (by linarith only [hK] : (0 : ℝ) < 1 - K)]
      nlinarith only [mul_nonneg hK0 (by linarith only [hK] : (0 : ℝ) ≤ 1 - 2 * K)]
    exact h1.trans h2
  have hn := Real.add_one_le_exp (-K)
  exact ⟨he, by linarith only [he, hn]⟩

end

end Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
