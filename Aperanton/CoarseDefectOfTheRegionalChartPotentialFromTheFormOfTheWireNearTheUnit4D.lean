/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D
import Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
import Aperanton.SecondBlockingAndUniformRemaindersOfTheWilsonCurvature4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
import Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
/-!
# The defect of the regional chart potential in the coarse displacement alone, near the unit

Namespace
`Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regStapledChartNegLogDensity` (root 852), the statement `RegChartJointMidpointWire` (the
root of the set 1222mj), `wire_against_bounds` (root 2320), the statements of the root of the
set 1222mk, `retained_curl` (root 1686), `sharpNonTree_plaq_stapled_sum_le`, and the private
`linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl`, opened by name.

## What it proves

1. `coarse_curl_le_fine_curl_add_wire`, `fine_norm_le_curl_add_wire_add_coarse`: for three
   lattices `Nf = 2 Nc`, `Nc = 2 N0`, every fine field `X` and coarse field `Y` with values
   in a normed space:
   `Σ_P |curl Y P|² ≤ 55308 Σ_p |curl X p|² + 144 Σ_ℓ |Y ℓ - wire X ℓ|²`, and for `X` with no
   tree part `Σ_e |X e|² ≤ 65900 Σ_p |curl X p|² + 256 Σ_ℓ |Y ℓ - wire X ℓ|² + 128 Σ_ℓ |Y ℓ|²`
   (`wire X ℓ` the sum of `X` at the two fine links of the reference wire of `ℓ`).
2. `wireLinkErr_le`: the error of the kernel term of one coarse link at the bounds
   `w1 = 2 B`, `w2 = 3 B²` is at most `a (11665 K² + ϑ H² + ϑ B²)` under the smallness
   written there.
3. `twoCellLinkRms_sq_le`, `twoCellPlaqRms_sq_le`: the squares of the two-cell norms of a
   field with norms at most `s` are at most `128 s²` and `3072 s²`.
4. `lieMat`, `regChartHalfDiffEucl`, `regChartHalfDiff_eq_lieMat`: the half difference of two
   chart points is the field of the matrices of a field of vectors with no tree part.
   `frobNorm_covOrientedCurl_sub_le_of_three`, `frobNorm_wireAgainstLin_sub_le_of_two`,
   `frobNorm_coarse_sub_wire_le_of_two`: three statements of the set 1222mk with their
   hypothesis at the links they read; `half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region`:
   the plaquette sum from below for a field that vanishes outside a region, at a background
   near the unit on the 2-collar of the region.
5. `regChart_three_fields_chart`: the three fields of a regional chart at two points of the
   box and at their midpoint in the form `V_bg exp (Mf ± Hf)`, `V_bg exp Mf`.
6. `sum_wire_links_le`: a sum over coarse links of a function at the two links of the
   reference wire is at most twice its sum over the fine links.
7. `coarse_defect_arith`, `coarse_defect_core`: for fields in a fine and a coarse chart, the
   fine background within `ρ` of the unit at the links of the blocks of the 2-collar of the
   region and the coarse background within `ρc` of the unit at the active coarse links, the
   joint midpoint inequality in the form of the wire gives
   `Fm + (a / 9792) Σ_P |curl Yc P|² - (128 fineMassErr + coarseMassErr) Σ_ℓ |Yc ℓ|²
     ≤ (F1 + F2) / 2`.
8. `RegChartCoarseDefect`, `regChart_coarse_defect_of_wire`,
   `regChart_coarse_defect_of_peakNormaliserLaw`, `su2_regChart_coarse_defect`: the statement
   for the regional chart potential at three coarse fields of a chart, at every pair of
   points of the box, for SU(2).
9. `neg_log_regBox_midpoint_of_pointwise`: if the regional chart density at three coarse
   fields obeys the joint midpoint inequality with a defect `c` at every pair of points of
   the box, then the negative logarithms of the three box integrals of `exp (-density)` obey
   the midpoint inequality with the same `c`.

## The row

The joint midpoint inequality of the regional chart potential holds a defect that reads the
fine half difference: the covariant plaquette curls and the reference wires against the
coarse values. The midpoint law of a box integral (`neg_log_boxIterIntegral_midpoint_le`)
takes a defect that is the same number at every pair of points of the box. Here the infimum
over the fine half difference is taken: the defect is bounded from below by a form of the
coarse displacement alone, the plain coarse curl form with the coefficient `a / 9792`, less
errors of the mass kind in the coarse displacement.

## The constants at the values the hypotheses force

`a / 9792` at `373280 a ≤ β`: with `a = β / 373280` it is `β / 3.66e9`. The errors:
`fineMassErr = 216 β ρ² + (6 a / 17) η² + 96 β (68400 r + 8 r_plaq) + 14 a ϑ`,
`coarseMassErr = (3 a / 17) η² + 3 a ϑ`, `η = 48 (120 r) + 6 ρ + 2 ρc`. The coarse curl form
of a field is at most 24 times the sum of its squared norms, so the statement holds content
for the fields with `(a / 9792) Σ |curl Yc|² > (128 fineMassErr + coarseMassErr) Σ |Yc|²`:
at `a = β / 373280`, `ρ = ρc = r_align = 10⁻¹⁷`, `r_plaq = 2 · 10⁻¹⁷`, `r = 10⁻²¹`,
`ϑ = 10⁻⁹` (values that meet every hypothesis of statement 8):
`128 fineMassErr + coarseMassErr` is below `2.9e-6 a`, against `a / 9792 = 1.02e-4 a`. The
terms of `fineMassErr` that hold `β` ask `r_plaq` and `r` small against `a / β`.

## The hypothesis on the background

The nearness to the unit is asked of the fine links of the blocks within the distance two of
the region and of the coarse background at the active links: no condition is put on the
fine field far from the region.

## The controls

`Yc = 0`: the statement is the midpoint convexity of the chart potential at one coarse
field with no modulus. With `ϑ = 0` the hypotheses force `r_sf = 0` and the two points
coincide.

## The field it works towards

The stiffness from below of the first integrated slice (the lower half of part (d1) of the
rung theorem, the plan of the seven statements, section 3): with the midpoint law of the
box integral the regional integral of the chart density is midpoint coercive in the coarse
displacement. On the way to the fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs
below the top (the moment clause of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise
`h2A` of the end theorem, root 1594).

## The names it supplies

`norm_sub_sq_le_two_mul`; `norm_sq_le_two_mul`; `sum_stapledAvg_sub_le_wire`;
`coarse_curl_le_fine_curl_add_wire`; `fine_norm_le_curl_add_wire_add_coarse`;
`wire_err_arith`; `wireLinkErr_le`; `twoCellLinkRms_sq_le`; `twoCellPlaqRms_sq_le`; `lieMat`;
`frobNorm_lieMat`; `lieMat_add`; `lieMat_sub`; `lieMat_zero`; `lieMat_smul`; `lieMat_skew`;
`regChartHalfDiffEucl`; `regChartHalfDiff_eq_lieMat`;
`fineBlock4D_mem_collar_one_of_shift_mem`; `mem_collar_two_of_mem_collar_one`;
`fineBlock4D_shift_mem_collar_two`; `regActive_fst_mem_collar_one`;
`frobNorm_covOrientedCurl_sub_le_of_three`; `frobNorm_wireAgainstLin_sub_le_of_two`;
`frobNorm_coarse_sub_wire_le_of_two`;
`half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region`; `regChart_three_fields_chart`;
`fineBlock4D_dblSite4D`; `fineBlock4D_shiftSite4D_dblSite4D`; `sum_wire_links_le`;
`fineMassErr`; `coarseMassErr`; `coarse_defect_arith`; `coarse_defect_core`;
`RegChartCoarseDefect`; `regChart_coarse_defect_of_wire`;
`regChart_coarse_defect_of_peakNormaliserLaw`; `su2_regChart_coarse_defect`;
`neg_log_regBox_midpoint_of_pointwise`.

## The domain of the statements

1, 3, 6: every normed space, every size of the matrices and every doubled lattice. 4, 5, 7:
every compact connected simple Lie group in its carrier. 8: the groups of the dimension two
whose normalisers obey the law of the peak; SU(2).
-/

set_option autoImplicit false

namespace Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D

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
open private covOrientedCurl_lbrc frobNorm_unitary_conj_lbrc from
  Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open private linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl from
  Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open private blockSite4D_zero_eq_dbl from Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SecondBlockingAndUniformRemaindersOfTheWilsonCurvature4D (retained_curl total)
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (neg_log_boxIterIntegral_midpoint_le)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The coarse curl and the fine norm from the form of the wire -/

/-- The square of the norm of a difference against a third vector. -/
theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (A Y Lw : E) :
    ‖A - Y‖ ^ 2 ≤ 2 * ‖A - Lw‖ ^ 2 + 2 * ‖Y - Lw‖ ^ 2 := by
  have e : A - Y = (A - Lw) - (Y - Lw) := by abel
  have h := norm_sub_le (A - Lw) (Y - Lw)
  rw [← e] at h
  have hw2 := pow_le_pow_left₀ (norm_nonneg (A - Y)) h 2
  nlinarith only [hw2, sq_nonneg (‖A - Lw‖ - ‖Y - Lw‖)]

/-- The square of a norm against a second vector. -/
theorem norm_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (A Y : E) :
    ‖A‖ ^ 2 ≤ 2 * ‖A - Y‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
  have h := norm_add_le (A - Y) Y
  rw [sub_add_cancel] at h
  have hw2 := pow_le_pow_left₀ (norm_nonneg A) h 2
  nlinarith only [hw2, sq_nonneg (‖A - Y‖ - ‖Y‖)]

/-- The sum over the coarse links of the squared distances of the stapled average of a fine
    field to a coarse field, from the distances of the reference wire and the fine curls. -/
theorem sum_stapledAvg_sub_le_wire {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (X : Link4D Nf → E) (Y : Link4D Nc → E) :
    (∑ ℓ : Link4D Nc, ‖linStapledAvg X ℓ - Y ℓ‖ ^ 2) ≤
      512 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl X p‖ ^ 2) +
        2 * (∑ ℓ : Link4D Nc,
          ‖Y ℓ - linLongTwoStep X (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) := by
  have h1 := linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl hNf X
  have h2 : (∑ ℓ : Link4D Nc, ‖linStapledAvg X ℓ - Y ℓ‖ ^ 2) ≤
      2 * (∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) X ℓ -
        linLongTwoStep X (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) +
      2 * (∑ ℓ : Link4D Nc,
        ‖Y ℓ - linLongTwoStep X (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ℓ _ ↦ norm_sub_sq_le_two_mul _ _ _
  linarith only [h1, h2]

/-- **THE COARSE CURL FROM THE FINE CURLS AND THE WIRE.** For three lattices `Nf = 2 Nc`,
    `Nc = 2 N0`, every fine field `X` and every coarse field `Y`:
    `Σ_P |curl Y P|² ≤ 55308 Σ_p |curl X p|² + 144 Σ_ℓ |Y ℓ - wire X ℓ|²`. -/
theorem coarse_curl_le_fine_curl_add_wire {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (X : Link4D Nf → E) (Y : Link4D Nc → E) :
    (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ≤
      55308 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl X p‖ ^ 2) +
        144 * (∑ ℓ : Link4D Nc,
          ‖Y ℓ - linLongTwoStep X (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) := by
  have h3 : (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ≤
      18444 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl X p‖ ^ 2) +
        72 * (∑ ℓ : Link4D Nc, ‖linStapledAvg X ℓ - Y ℓ‖ ^ 2) := by
    have h := retained_curl hNf hNc X Y
    simpa only [total, Pi.sub_apply] using h
  have h4 := sum_stapledAvg_sub_le_wire hNf X Y
  linarith only [h3, h4]

/-- **THE NORM OF A FINE FIELD WITH NO TREE PART FROM ITS CURLS, THE WIRE AND THE COARSE
    FIELD.** `Σ_e |X e|² ≤ 65900 Σ_p |curl X p|² + 256 Σ_ℓ |Y ℓ - wire X ℓ|² + 128 Σ_ℓ |Y ℓ|²`
    for `X` the extension by zero of a field of the links off the trees. -/
theorem fine_norm_le_curl_add_wire_add_coarse {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) :
    (∑ e : Link4D Nf, ‖extendTreeZero W e‖ ^ 2) ≤
      65900 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2) +
        256 * (∑ ℓ : Link4D Nc,
          ‖Y ℓ - linLongTwoStep (extendTreeZero W) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) +
        128 * (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) := by
  have h2 := sharpNonTree_plaq_stapled_sum_le hNf W
  rw [← sum_norm_sq_extendTreeZero W] at h2
  have h4 := sum_stapledAvg_sub_le_wire hNf (extendTreeZero W) Y
  have h5 : (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) ≤
      2 * (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ - Y ℓ‖ ^ 2) +
        2 * (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ℓ _ ↦ norm_sq_le_two_mul _ _
  linarith only [h2, h4, h5]

/-! ## Section 2. The error of the kernel term at the bounds of the wire -/

/-- The arithmetic of the error of root 2320 with the square of the ribbon part and the
    second-order part as two numbers. -/
theorem wire_err_arith {a ε ϑ K H B P δ : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε)
    (hε : ε ≤ ϑ / 10 ^ 7) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hP2 : P ^ 2 ≤ 93312 * K ^ 2 + 5 * ϑ * H ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 153172 * K ^ 2 + 58056 * H ^ 2 + 4 * B ^ 2) (hδs : δ ≤ ϑ / 10 ^ 7) :
    a * (P ^ 2 / 8 + 2 * ε ^ 2 * P ^ 2 + 3 * ε * δ) + 10 * ε * δ + 15 / 2 * δ ^ 2 ≤
      a * (11665 * K ^ 2 + ϑ * H ^ 2 + ϑ * B ^ 2) := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hK2 := sq_nonneg K
  have hH2 := sq_nonneg H
  have hB2 := sq_nonneg B
  have hε1 : ε ≤ 1 / 10 ^ 7 := by linarith only [hε, hϑ1]
  have hεsq : ε ^ 2 ≤ 1 / 10 ^ 14 := by nlinarith only [hε0, hε1]
  have hε2P : ε ^ 2 * P ^ 2 ≤ 1 / 10 ^ 14 * P ^ 2 :=
    mul_le_mul_of_nonneg_right hεsq (sq_nonneg P)
  have hεδ : ε * δ ≤ ϑ / 10 ^ 7 * δ := mul_le_mul_of_nonneg_right hε hδ0
  have hεδ0 : 0 ≤ ε * δ := mul_nonneg hε0 hδ0
  have hδ2 : δ ^ 2 ≤ ϑ / 10 ^ 7 * δ := by nlinarith only [hδ0, hδs]
  have hϑδ : ϑ * δ ≤ ϑ * (153172 * K ^ 2 + 58056 * H ^ 2 + 4 * B ^ 2) :=
    mul_le_mul_of_nonneg_left hδ hϑ0
  have hϑK : ϑ * K ^ 2 ≤ K ^ 2 := mul_le_of_le_one_left hK2 hϑ1
  have hϑH0 : 0 ≤ ϑ * H ^ 2 := mul_nonneg hϑ0 hH2
  have hϑB0 : 0 ≤ ϑ * B ^ 2 := mul_nonneg hϑ0 hB2
  have hR : P ^ 2 / 8 + 2 * ε ^ 2 * P ^ 2 + 3 * ε * δ + (10 * ε * δ + 15 / 2 * δ ^ 2) / 4 ≤
      11665 * K ^ 2 + ϑ * H ^ 2 + ϑ * B ^ 2 := by
    linarith only [hP2, hε2P, hεδ, hδ2, hϑδ, hϑK, hϑH0, hϑB0, hK2]
  have hX0 : 0 ≤ 10 * ε * δ + 15 / 2 * δ ^ 2 := by
    linarith only [hεδ0, sq_nonneg δ]
  have haX : 4 * (10 * ε * δ + 15 / 2 * δ ^ 2) ≤ a * (10 * ε * δ + 15 / 2 * δ ^ 2) :=
    mul_le_mul_of_nonneg_right ha hX0
  have hR' := mul_le_mul_of_nonneg_left hR ha0
  linarith only [hR', haX]

/-- **THE ERROR OF THE KERNEL TERM OF ONE COARSE LINK AT THE BOUNDS OF THE WIRE.** With
    `w1 = 2 B`, `w2 = 3 B²`, an alignment `ε ≤ ϑ / 10⁷`, `ρ ≤ 10⁻⁸`, `ρ² ≤ ϑ / 10⁷` and the
    squares of `K`, `H`, `B` at most `ϑ / 10¹³`, `ϑ ≤ 1`: the error `wireLinkErr` is at most
    `a (11665 K² + ϑ H² + ϑ B²)`. -/
theorem wireLinkErr_le {a ε ρ ϑ K H B : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε : ε ≤ ϑ / 10 ^ 7)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ8 : ρ ≤ 1 / 10 ^ 8)
    (hρϑ : ρ ^ 2 ≤ ϑ / 10 ^ 7) (hK0 : 0 ≤ K) (hK : K ^ 2 ≤ ϑ / 10 ^ 13)
    (hH0 : 0 ≤ H) (hH : H ^ 2 ≤ ϑ / 10 ^ 13) (hB0 : 0 ≤ B) (hB : B ^ 2 ≤ ϑ / 10 ^ 13) :
    wireLinkErr a ε ρ K H (2 * B) (3 * B ^ 2) ≤
      a * (11665 * K ^ 2 + ϑ * H ^ 2 + ϑ * B ^ 2) := by
  have hρH0 : 0 ≤ ρ * H := mul_nonneg hρ0 hH0
  have hP0 : 0 ≤ 216 * K + 4536 * ρ * H := by linarith only [hK0, hρH0]
  have hρ2H2 : ρ ^ 2 * H ^ 2 ≤ ϑ / 10 ^ 7 * H ^ 2 :=
    mul_le_mul_of_nonneg_right hρϑ (sq_nonneg H)
  have hϑH0 : 0 ≤ ϑ * H ^ 2 := mul_nonneg hϑ0 (sq_nonneg H)
  have hϑH1 : ϑ * H ^ 2 ≤ H ^ 2 := mul_le_of_le_one_left (sq_nonneg H) hϑ1
  have hP2 : (216 * K + 4536 * ρ * H) ^ 2 ≤ 93312 * K ^ 2 + 5 * ϑ * H ^ 2 := by
    nlinarith only [sq_nonneg (216 * K - 4536 * ρ * H), hρ2H2, hϑH0]
  have hKH : K * H ≤ (K ^ 2 + H ^ 2) / 2 := by nlinarith only [sq_nonneg (K - H)]
  have hKH0 : 0 ≤ K * H := mul_nonneg hK0 hH0
  have hρH2 : ρ * H ^ 2 ≤ 1 / 10 ^ 8 * H ^ 2 :=
    mul_le_mul_of_nonneg_right hρ8 (sq_nonneg H)
  have hρH20 : 0 ≤ ρ * H ^ 2 := mul_nonneg hρ0 (sq_nonneg H)
  have hPB : (216 * K + 4536 * ρ * H) * (2 * B) ≤ (216 * K + 4536 * ρ * H) ^ 2 + B ^ 2 := by
    nlinarith only [sq_nonneg (216 * K + 4536 * ρ * H - B)]
  have hPB0 : 0 ≤ (216 * K + 4536 * ρ * H) * (2 * B) :=
    mul_nonneg hP0 (mul_nonneg zero_le_two hB0)
  have hδ0 : 0 ≤ 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) := by
    linarith only [sq_nonneg K, hKH0, hρH20, sq_nonneg B, hPB0]
  have hδ : 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) ≤ 153172 * K ^ 2 + 58056 * H ^ 2 + 4 * B ^ 2 := by
    linarith only [hKH, hρH2, hPB, hP2, hϑH1, sq_nonneg H]
  have hδs : 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) ≤ ϑ / 10 ^ 7 := by
    linarith only [hδ, hK, hH, hB, hϑ0]
  unfold wireLinkErr
  exact wire_err_arith (P := 216 * K + 4536 * ρ * H)
    (δ := 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B)) ha hε0 hε hϑ0 hϑ1 hP2 hδ0 hδ hδs

/-! ## Section 3. The two-cell norms on a chart box -/

/-- The square of the two-cell norm of the links of a field of matrices whose norms are at
    most `s`. -/
theorem twoCellLinkRms_sq_le {d : ℕ} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) {s : ℝ} (hs : ∀ e, frobNorm (Hf e) ≤ s)
    (ℓ : Link4D Nc) : (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 ≤ 128 * s ^ 2 := by
  have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
    let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
      fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
    have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
      have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
      refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
        Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
        rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
      · rfl
    have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
  have hsum_w : ∀ w : Site4D Nc,
      (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * s ^ 2 := fun w ↦ by
    calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
        ≤ ∑ _e ∈ blockLinkFinset hNf w, s ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hs e) 2
      _ = ((blockLinkFinset hNf w).card : ℝ) * s ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * s ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
  unfold twoCellLinkRms_lbrc
  rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  linarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2)]

/-- The square of the two-cell norm of the covariant plaquette curls of a field of matrices
    whose norms are at most `s`. -/
theorem twoCellPlaqRms_sq_le {d : ℕ} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) {s : ℝ} (hs : ∀ e, frobNorm (Hf e) ≤ s)
    (ℓ : Link4D Nc) : (twoCellPlaqRms_lbrc hNf V_u Hf ℓ) ^ 2 ≤ 3072 * s ^ 2 := by
  have hcov_le : ∀ q : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf q) ≤ 4 * s :=
    fun q ↦ by
      unfold covPlaqCurl_lbrc covOrientedCurl_lbrc
      dsimp only
      have t1 := frobNorm_add_le
        ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
            (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1) +
          ((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
        (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1) +
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
            (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
      have t2 := frobNorm_add_le
        ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
          (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1))
        (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
          Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
          ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
            unitaryGroup (Fin d) ℂ).1))
      have t3 := frobNorm_add_le
        (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
          (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
          ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
            unitaryGroup (Fin d) ℂ).1))
        ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
            (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
          (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
            (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
      simp only [frobNorm_unitary_conj_lbrc, frobNorm_neg] at t2 t3
      have b1 := hs (q.1, q.2.1.1)
      have b2 := hs (shiftSite4D q.1 q.2.1.1, q.2.1.2)
      have b3 := hs (shiftSite4D q.1 q.2.1.2, q.2.1.1)
      have b4 := hs (q.1, q.2.1.2)
      linarith only [t1, t2, t3, b1, b2, b3, b4]
  have hcard_pl : ∀ w : Site4D Nc, (blockPlaqFinset hNf w).card ≤ 96 := fun w ↦ by
    let f : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → Plaquette4D Nf :=
      fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
    have hsub : blockPlaqFinset hNf w ⊆ Finset.univ.image f := fun q hq ↦ by
      have hw : ((blockSiteEquiv hNf).symm q.1).1 = w := (Finset.mem_filter.mp hq).2
      refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2),
        Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm q.1).2 = q.1
        rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply q.1
      · rfl
    have hc : Fintype.card ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 96 :=
      by decide
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
  have hsum_w : ∀ w : Site4D Nc,
      (∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) ≤
        96 * (4 * s) ^ 2 := fun w ↦ by
    calc (∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2)
        ≤ ∑ _q ∈ blockPlaqFinset hNf w, (4 * s) ^ 2 :=
          Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hcov_le q) 2
      _ = ((blockPlaqFinset hNf w).card : ℝ) * (4 * s) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 96 * (4 * s) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pl w) (sq_nonneg _)
  unfold twoCellPlaqRms_lbrc
  rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2)]

/-! ## Section 4. The matrix of a vector of the chart and the half difference as a field of
vectors -/

/-- The matrix of a vector of the chart of the Lie algebra of the carrier. -/
def lieMat (L : IsCompactConnectedSimpleLieGroup G)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  (chartToLie (carrierRange L) (isClosed_carrierRange L) v).1

theorem frobNorm_lieMat (L : IsCompactConnectedSimpleLieGroup G)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    frobNorm (lieMat L v) = ‖v‖ := by
  unfold lieMat
  rw [frobNorm_chartToLie]

theorem lieMat_add (L : IsCompactConnectedSimpleLieGroup G)
    (v w : EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    lieMat L (v + w) = lieMat L v + lieMat L w := by
  unfold lieMat
  rw [map_add]
  rfl

theorem lieMat_sub (L : IsCompactConnectedSimpleLieGroup G)
    (v w : EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    lieMat L (v - w) = lieMat L v - lieMat L w := by
  unfold lieMat
  rw [map_sub]
  rfl

theorem lieMat_zero (L : IsCompactConnectedSimpleLieGroup G) :
    lieMat L 0 = 0 := by
  unfold lieMat
  rw [map_zero]
  rfl

theorem lieMat_smul (L : IsCompactConnectedSimpleLieGroup G) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    lieMat L (c • v) = c • lieMat L v := by
  unfold lieMat
  rw [map_smul]
  rfl

theorem lieMat_skew (L : IsCompactConnectedSimpleLieGroup G)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    (lieMat L v)ᴴ = -lieMat L v :=
  lieTangent_skew (chartToLie (carrierRange L) (isClosed_carrierRange L) v).2

/-- The half difference of two chart points as a field of vectors of the links off the
    trees. -/
def regChartHalfDiffEucl (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    NonTreeLink4D Nc Nf → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))) :=
  fun w ↦ (1 / 2 : ℝ) • nonTreeVecToEucl L Nc Nf
    (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) w

/-- The half difference of two chart points is the field of the matrices of its field of
    vectors, extended by zero to the trees. -/
theorem regChartHalfDiff_eq_lieMat (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) (e : Link4D Nf) :
    regChartHalfDiff L hNf Λ x_Λ y_Λ e =
      lieMat L (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) e) := by
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · obtain ⟨-, -, -, hf_tree, -⟩ := blockFibreFields_basic_lbrc L Nc Nf
    have h0 : blockFibreLieField L Nc Nf
        (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) e = 0 :=
      hf_tree _ e he
    change (1 / 2 : ℝ) • blockFibreLieField L Nc Nf
      (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) e = _
    rw [h0, smul_zero, extendTreeZero_mem_tree _ he, lieMat_zero]
  · have e1 : extendTreeZero (nonTreeVecToEucl L Nc Nf
          (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ)) e =
        nonTreeVecToEucl L Nc Nf
          (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) ⟨e, he⟩ :=
      extendTreeZero_nonTree _ ⟨e, he⟩
    have e2 : extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) e =
        (1 / 2 : ℝ) • nonTreeVecToEucl L Nc Nf
          (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) ⟨e, he⟩ :=
      extendTreeZero_nonTree (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) ⟨e, he⟩
    have e3 : regChartHalfDiff L hNf Λ x_Λ y_Λ e =
        (1 / 2 : ℝ) • lieMat L (extendTreeZero (nonTreeVecToEucl L Nc Nf
          (embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ)) e) := rfl
    rw [e3, e1, e2, lieMat_smul]

/-! ## Section 4b. The collar, and the curl and the wire at a background near the unit on a
part of the lattice -/

/-- The block of a fine site whose neighbour lies in a block of the region is in the
    1-collar of the region. -/
theorem fineBlock4D_mem_collar_one_of_shift_mem {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Site4D Nf) (α : Fin 4) (h : fineBlock4D hNf (shiftSite4D x α) ∈ Λ) :
    fineBlock4D hNf x ∈ regCollarBlocks Nc 1 Λ := by
  rcases fineBlock4D_shiftSite4D_eq_or_shift hNf x α with heq | heq
  · rw [heq] at h
    exact subset_regCollarBlocks 1 Λ h
  · rw [heq] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftSite4D (fineBlock4D hNf x) α, h,
      siteInfDist_shiftSite4D_le_one _ α⟩

/-- A block of the 1-collar is in the 2-collar. -/
theorem mem_collar_two_of_mem_collar_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {z : Site4D Nc} (h : z ∈ regCollarBlocks Nc 1 Λ) :
    z ∈ regCollarBlocks Nc 2 Λ := by
  obtain ⟨-, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, hdist.trans (by norm_num)⟩

/-- The block of a neighbour of a fine site whose block is in the 1-collar is in the
    2-collar. -/
theorem fineBlock4D_shift_mem_collar_two {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Site4D Nf) (α : Fin 4) (h : fineBlock4D hNf x ∈ regCollarBlocks Nc 1 Λ) :
    fineBlock4D hNf (shiftSite4D x α) ∈ regCollarBlocks Nc 2 Λ := by
  obtain ⟨-, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp h
  rcases fineBlock4D_shiftSite4D_eq_or_shift hNf x α with heq | heq
  · rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, hdist.trans (by norm_num)⟩
  · rw [heq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, ?_⟩
    have htr := siteInfDist_triangle (shiftSite4D (fineBlock4D hNf x) α) (fineBlock4D hNf x) z₀
    have h1 : siteInfDist (shiftSite4D (fineBlock4D hNf x) α) (fineBlock4D hNf x) ≤ 1 := by
      rw [siteInfDist_symm]
      exact siteInfDist_shiftSite4D_le_one _ α
    omega

/-- The first block of an active coarse link of a region is in the 1-collar. -/
theorem regActive_fst_mem_collar_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ) :
    ℓ.1 ∈ regCollarBlocks Nc 1 Λ := by
  rcases (Finset.mem_filter.mp hℓ).2 with h | h
  · exact subset_regCollarBlocks 1 Λ h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftSite4D ℓ.1 ℓ.2, h,
      siteInfDist_shiftSite4D_le_one _ _⟩

/-- **THE COVARIANT ORIENTED CURL AGAINST THE PLAIN CURL, AT THREE LINKS NEAR THE UNIT.** The
    statement of `frobNorm_covOrientedCurl_sub_le` with its hypothesis at the three links of
    the transports of the plaquette alone. -/
theorem frobNorm_covOrientedCurl_sub_le_of_three {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ) (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {ρ : ℝ} (y : Site4D Nf) (μ ν : Fin 4) (h1 : frobNorm ((V_u (y, μ)).1 - 1) ≤ ρ)
    (h2 : frobNorm ((V_u (shiftSite4D y μ, ν)).1 - 1) ≤ ρ)
    (h3 : frobNorm ((V_u (shiftSite4D y ν, μ)).1 - 1) ≤ ρ) :
    frobNorm (covOrientedCurl_lbrc V_u Hf y μ ν -
        (Hf (y, μ) + Hf (shiftSite4D y μ, ν) - Hf (shiftSite4D y ν, μ) - Hf (y, ν))) ≤
      6 * ρ * (frobNorm (Hf (y, μ)) + frobNorm (Hf (shiftSite4D y μ, ν)) +
        frobNorm (Hf (shiftSite4D y ν, μ)) + frobNorm (Hf (y, ν))) := by
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans h1
  have hP1 : frobNorm ((1 * V_u (y, μ) : unitaryGroup (Fin d) ℂ).1 - 1) ≤ ρ := by
    rw [one_mul]
    exact h1
  have hP2 : frobNorm ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) :
      unitaryGroup (Fin d) ℂ).1 - 1) ≤ 2 * ρ := by
    have h := frobNorm_unitary_mul_sub_one_le (1 * V_u (y, μ)) (V_u (shiftSite4D y μ, ν))
    linarith only [h, hP1, h2]
  have hP3 : frobNorm ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) *
      (V_u (shiftSite4D y ν, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1) ≤ 3 * ρ := by
    have h := frobNorm_unitary_mul_sub_one_le (1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))
      (V_u (shiftSite4D y ν, μ))⁻¹
    have h' := frobNorm_unitary_inv_sub_one (V_u (shiftSite4D y ν, μ))
    linarith only [h, h', hP2, h3]
  have c1 := frobNorm_conj_sub_le (1 * V_u (y, μ)) (Hf (y, μ)) hP1
  have c2 := frobNorm_conj_sub_le (1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))
    (Hf (shiftSite4D y μ, ν)) hP2
  have c3 := frobNorm_conj_sub_le (1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))
    (-Hf (shiftSite4D y ν, μ)) hP2
  have c4 := frobNorm_conj_sub_le (1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) *
    (V_u (shiftSite4D y ν, μ))⁻¹) (-Hf (y, ν)) hP3
  rw [frobNorm_neg] at c3 c4
  have e : covOrientedCurl_lbrc V_u Hf y μ ν -
        (Hf (y, μ) + Hf (shiftSite4D y μ, ν) - Hf (shiftSite4D y ν, μ) - Hf (y, ν)) =
      ((1 * V_u (y, μ) : unitaryGroup (Fin d) ℂ).1 * Hf (y, μ) *
          ((1 * V_u (y, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - Hf (y, μ)) +
        ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            Hf (shiftSite4D y μ, ν) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            Hf (shiftSite4D y μ, ν)) +
        ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            (-Hf (shiftSite4D y ν, μ)) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            (-Hf (shiftSite4D y ν, μ))) +
        ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) * (V_u (shiftSite4D y ν, μ))⁻¹ :
            unitaryGroup (Fin d) ℂ).1 * (-Hf (y, ν)) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) * (V_u (shiftSite4D y ν, μ))⁻¹)⁻¹ :
            unitaryGroup (Fin d) ℂ).1 - (-Hf (y, ν))) := by
    unfold covOrientedCurl_lbrc
    dsimp only
    abel
  rw [e]
  have t1 := frobNorm_add_le
    (((1 * V_u (y, μ) : unitaryGroup (Fin d) ℂ).1 * Hf (y, μ) *
          ((1 * V_u (y, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - Hf (y, μ)) +
        ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            Hf (shiftSite4D y μ, ν) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            Hf (shiftSite4D y μ, ν)) +
        ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            (-Hf (shiftSite4D y ν, μ)) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            (-Hf (shiftSite4D y ν, μ))))
    ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) * (V_u (shiftSite4D y ν, μ))⁻¹ :
            unitaryGroup (Fin d) ℂ).1 * (-Hf (y, ν)) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) * (V_u (shiftSite4D y ν, μ))⁻¹)⁻¹ :
            unitaryGroup (Fin d) ℂ).1 - (-Hf (y, ν)))
  have t2 := frobNorm_add_le
    (((1 * V_u (y, μ) : unitaryGroup (Fin d) ℂ).1 * Hf (y, μ) *
          ((1 * V_u (y, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - Hf (y, μ)) +
        ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            Hf (shiftSite4D y μ, ν) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            Hf (shiftSite4D y μ, ν)))
    ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            (-Hf (shiftSite4D y ν, μ)) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            (-Hf (shiftSite4D y ν, μ)))
  have t3 := frobNorm_add_le
    ((1 * V_u (y, μ) : unitaryGroup (Fin d) ℂ).1 * Hf (y, μ) *
          ((1 * V_u (y, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - Hf (y, μ))
    ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) : unitaryGroup (Fin d) ℂ).1 *
            Hf (shiftSite4D y μ, ν) *
          ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))⁻¹ : unitaryGroup (Fin d) ℂ).1 -
            Hf (shiftSite4D y μ, ν))
  have n1 := mul_nonneg hρ0 (frobNorm_nonneg (Hf (y, μ)))
  have n2 := mul_nonneg hρ0 (frobNorm_nonneg (Hf (shiftSite4D y μ, ν)))
  have n3 := mul_nonneg hρ0 (frobNorm_nonneg (Hf (shiftSite4D y ν, μ)))
  have n4 := mul_nonneg hρ0 (frobNorm_nonneg (Hf (y, ν)))
  linarith only [t1, t2, t3, c1, c2, c3, c4, n1, n2, n3, n4]

/-- **THE LINEAR PART OF THE WIRE AGAINST A COARSE VALUE, AT TWO LINKS NEAR THE UNIT.** The
    statement of `frobNorm_wireAgainstLin_sub_le` with its hypothesis at the two links of the
    wire alone. -/
theorem frobNorm_wireAgainstLin_sub_le_of_two {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ) (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (w : unitaryGroup (Fin d) ℂ) (hc : Matrix (Fin d) (Fin d) ℂ) (z : Site4D Nf) (μ : Fin 4)
    {ρ ρc : ℝ} (hV1 : frobNorm ((V_u (shiftSite4D z μ, μ)).1 - 1) ≤ ρ)
    (hV2 : frobNorm ((V_u (z, μ)).1 - 1) ≤ ρ) (hw : frobNorm (w.1 - 1) ≤ ρc) :
    frobNorm (wireAgainstLin V_u Hf w hc z μ -
        (hc - (Hf (z, μ) + Hf (shiftSite4D z μ, μ)))) ≤
      2 * ρ * frobNorm (Hf (z, μ)) + 2 * (2 * ρ + ρc) * frobNorm hc := by
  have hQ2 : frobNorm (((V_u (shiftSite4D z μ, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1) ≤ ρ := by
    rw [frobNorm_unitary_inv_sub_one]
    exact hV1
  have hQ1 : frobNorm (((V_u (z, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1) ≤ ρ := by
    rw [frobNorm_unitary_inv_sub_one]
    exact hV2
  have hQ3 : frobNorm ((((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w :
      unitaryGroup (Fin d) ℂ).1 - 1) ≤ 2 * ρ + ρc := by
    have h := frobNorm_unitary_mul_sub_one_le
      ((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) w
    have h' := frobNorm_unitary_mul_sub_one_le (V_u (shiftSite4D z μ, μ))⁻¹ (V_u (z, μ))⁻¹
    linarith only [h, h', hQ1, hQ2, hw]
  have c1 := frobNorm_conj_sub_le (V_u (shiftSite4D z μ, μ))⁻¹ (-Hf (z, μ)) hQ2
  have c2 := frobNorm_conj_sub_le (((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w) hc hQ3
  rw [frobNorm_neg] at c1
  have e : wireAgainstLin V_u Hf w hc z μ - (hc - (Hf (z, μ) + Hf (shiftSite4D z μ, μ))) =
      (((V_u (shiftSite4D z μ, μ))⁻¹).1 * (-Hf (z, μ)) *
          (((V_u (shiftSite4D z μ, μ))⁻¹)⁻¹).1 - (-Hf (z, μ))) +
        ((((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w).1 * hc *
          ((((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w)⁻¹).1 - hc) := by
    unfold wireAgainstLin
    abel
  rw [e]
  have t := frobNorm_add_le
    (((V_u (shiftSite4D z μ, μ))⁻¹).1 * (-Hf (z, μ)) *
      (((V_u (shiftSite4D z μ, μ))⁻¹)⁻¹).1 - (-Hf (z, μ)))
    ((((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w).1 * hc *
      ((((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w)⁻¹).1 - hc)
  linarith only [t, c1, c2]

/-- **THE COARSE DISPLACEMENT LESS THE WIRE OF THE FINE DISPLACEMENTS, AT TWO LINKS NEAR THE
    UNIT.** The statement of `frobNorm_coarse_sub_wire_le` with its hypothesis at the two
    links of the wire alone. -/
theorem frobNorm_coarse_sub_wire_le_of_two (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ}
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Vc_bg Vcp Vcm Vc0 : Link4D Nc → carrierRange L)
    (Mc Hc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {r_sf_m ρ ρc : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (hMHc_norm : ∀ e, frobNorm (Mc e) + frobNorm (Hc e) ≤ r_sf_m)
    (hHc_skew : ∀ e, (Hc e)ᴴ = -Hc e)
    (hVcp_val : ∀ e,
      (Vcp e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e + Hc e) ∧
      ((Vcp e)⁻¹).1.1 = NormedSpace.exp (-(Mc e + Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVcm_val : ∀ e,
      (Vcm e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e - Hc e) ∧
      ((Vcm e)⁻¹).1.1 = NormedSpace.exp (-(Mc e - Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVc0_val : ∀ e,
      (Vc0 e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e) ∧
      ((Vc0 e)⁻¹).1.1 = NormedSpace.exp (-Mc e) * ((Vc_bg e)⁻¹).1.1)
    (z : Site4D Nf) (μ : Fin 4) (ℓ : Link4D Nc)
    (hV1 : frobNorm ((V_bg (shiftSite4D z μ, μ)).1.1 - 1) ≤ ρ)
    (hV2 : frobNorm ((V_bg (z, μ)).1.1 - 1) ≤ ρ)
    (hw : frobNorm ((Vc_bg ℓ).1.1 - 1) ≤ ρc) :
    frobNorm (Hc ℓ - (Hf (z, μ) + Hf (shiftSite4D z μ, μ))) ≤
      frobNorm ((1 / 2 : ℝ) • (((longTwoStep Up z μ)⁻¹ * Vcp ℓ).1.1 -
          ((longTwoStep Um z μ)⁻¹ * Vcm ℓ).1.1)) +
        (48 * (120 * r_sf_m) + 6 * ρ + 2 * ρc) *
          (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) := by
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans hV2
  have hρc0 : 0 ≤ ρc := (frobNorm_nonneg _).trans hw
  have h1 := (wire_against_bounds L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc hr_sf_m_nn
    hr_le hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
    hVc0_val z μ ℓ).1
  have h2 := frobNorm_wireAgainstLin_sub_le_of_two (fun e ↦ (V_bg e).1) Hf (Vc_bg ℓ).1 (Hc ℓ)
    z μ hV1 hV2 hw
  have h3 := frobNorm_sub_le
    (wireAgainstLin (fun e ↦ (V_bg e).1) Hf (Vc_bg ℓ).1 (Hc ℓ) z μ)
    (wireAgainstLin (fun e ↦ (V_bg e).1) Hf (Vc_bg ℓ).1 (Hc ℓ) z μ -
      (Hc ℓ - (Hf (z, μ) + Hf (shiftSite4D z μ, μ))))
  rw [sub_sub_cancel] at h3
  have n1 := frobNorm_nonneg (Hf (shiftSite4D z μ, μ))
  have n2 := frobNorm_nonneg (Hf (z, μ))
  have n3 := frobNorm_nonneg (Hc ℓ)
  have m1 := mul_nonneg hρ0 n1
  have m2 := mul_nonneg hρ0 n2
  have m3 := mul_nonneg hρ0 n3
  have m4 := mul_nonneg hρc0 n1
  have m5 := mul_nonneg hρc0 n2
  have m6 := mul_nonneg hρc0 n3
  linarith only [h1, h2, h3, m1, m2, m3, m4, m5, m6]

/-- **THE SUM OF THE SQUARES OF THE COVARIANT PLAQUETTE CURLS FROM BELOW, FOR A FIELD THAT
    VANISHES OUTSIDE A REGION.** At a background whose links of the blocks of the 2-collar of
    the region are within `ρ` of the unit and a field of matrices that vanishes at the links
    of the blocks outside the region:
    `(1/2) Σ_p |curl H p|² - 864 ρ² Σ_e |H e|² ≤ Σ_p |covariant curl H p|²`. -/
theorem half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) {ρ : ℝ}
    (hV : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      frobNorm ((V_u e).1 - 1) ≤ ρ)
    (hHf_out : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Hf e = 0) :
    (1 / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Hf p) ^ 2) -
        864 * ρ ^ 2 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 := by
  have hpt : ∀ p : Plaquette4D Nf,
      (1 / 2 : ℝ) * frobNorm (linPlaqCurl Hf p) ^ 2 -
          144 * ρ ^ 2 * (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) ≤
        frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 := by
    intro p
    by_cases hΛ : fineBlock4D hNf p.1 ∈ Λ ∨
        fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ ∨
        fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ
    · have hc0 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ := by
        rcases hΛ with h | h | h
        · exact subset_regCollarBlocks 1 Λ h
        · exact fineBlock4D_mem_collar_one_of_shift_mem hNf Λ p.1 p.2.1.1 h
        · exact fineBlock4D_mem_collar_one_of_shift_mem hNf Λ p.1 p.2.1.2 h
      have hc1 := fineBlock4D_shift_mem_collar_two hNf Λ p.1 p.2.1.1 hc0
      have hc2 := fineBlock4D_shift_mem_collar_two hNf Λ p.1 p.2.1.2 hc0
      have hc0' := mem_collar_two_of_mem_collar_one Λ hc0
      have h : frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p) ≤
          6 * ρ * (frobNorm (Hf (p.1, p.2.1.1)) +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) + frobNorm (Hf (p.1, p.2.1.2))) :=
        frobNorm_covOrientedCurl_sub_le_of_three V_u Hf p.1 p.2.1.1 p.2.1.2
          (hV (p.1, p.2.1.1) hc0') (hV (shiftSite4D p.1 p.2.1.1, p.2.1.2) hc1)
          (hV (shiftSite4D p.1 p.2.1.2, p.2.1.1) hc2)
      have h1 : frobNorm (linPlaqCurl Hf p) ≤ frobNorm (covPlaqCurl_lbrc V_u Hf p) +
          frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p) := by
        have h2 := frobNorm_sub_le (covPlaqCurl_lbrc V_u Hf p)
          (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p)
        rw [sub_sub_cancel] at h2
        exact h2
      have hl2 := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
      have hδ2 := pow_le_pow_left₀ (frobNorm_nonneg _) h 2
      have hS2 : (frobNorm (Hf (p.1, p.2.1.1)) +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) + frobNorm (Hf (p.1, p.2.1.2))) ^ 2 ≤
          4 * (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := by
        nlinarith only [sq_nonneg (frobNorm (Hf (p.1, p.2.1.1)) -
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2))),
          sq_nonneg (frobNorm (Hf (p.1, p.2.1.1)) -
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1))),
          sq_nonneg (frobNorm (Hf (p.1, p.2.1.1)) - frobNorm (Hf (p.1, p.2.1.2))),
          sq_nonneg (frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) -
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1))),
          sq_nonneg (frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) -
            frobNorm (Hf (p.1, p.2.1.2))),
          sq_nonneg (frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) -
            frobNorm (Hf (p.1, p.2.1.2)))]
      have h36 := mul_le_mul_of_nonneg_left hS2
        (by positivity : (0 : ℝ) ≤ 36 * ρ ^ 2)
      have hsq := sq_nonneg (frobNorm (covPlaqCurl_lbrc V_u Hf p) -
        frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p))
      nlinarith only [hl2, hδ2, h36, hsq]
    · have hn0 : fineBlock4D hNf p.1 ∉ Λ := fun h ↦ hΛ (Or.inl h)
      have hn1 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∉ Λ := fun h ↦
        hΛ (Or.inr (Or.inl h))
      have hn2 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∉ Λ := fun h ↦
        hΛ (Or.inr (Or.inr h))
      have e1 : Hf (p.1, p.2.1.1) = 0 := hHf_out _ hn0
      have e2 : Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2) = 0 := hHf_out _ hn1
      have e3 : Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1) = 0 := hHf_out _ hn2
      have e4 : Hf (p.1, p.2.1.2) = 0 := hHf_out _ hn0
      have hlin : linPlaqCurl Hf p = 0 := by
        unfold linPlaqCurl
        dsimp only
        rw [e1, e2, e3, e4]
        simp
      rw [hlin, e1, e2, e3, e4, frobNorm_zero]
      linarith only [sq_nonneg (frobNorm (covPlaqCurl_lbrc V_u Hf p))]
  have h6 : (∑ p : Plaquette4D Nf, (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
        frobNorm (Hf (p.1, p.2.1.2)) ^ 2)) = 6 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
    sum_plaq_four_links_eq (fun e ↦ frobNorm (Hf e) ^ 2)
  have hs := Finset.sum_le_sum
    fun p (_ : p ∈ (Finset.univ : Finset (Plaquette4D Nf))) ↦ hpt p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h6] at hs
  linarith only [hs]

/-! ## Section 5. The three fields of a regional chart at two points of the box -/

set_option maxHeartbeats 1600000 in
-- The proof holds the chart of the embedded vectors of a region at three points, as the
-- regional proof of root 2132 does.
/-- **THE THREE FIELDS OF A REGIONAL CHART IN THE FORM OF A CHART OF MATRICES.** For two points
    `x`, `y` of the box of the half side `r_sf` there is a field of matrices `Mf` with: the
    norms of `Mf` and of the half difference sum to at most `2 √m r_sf` at every link; the
    half difference is skew-Hermitian; the chart fields at `x`, `y` and at the midpoint are
    the background times the exponentials of `Mf + Hf`, `Mf - Hf`, `Mf` (and their inverses
    in the mirrored form); the half difference vanishes at the links of the blocks outside
    the region; the sum of its squared norms is a quarter of the squared distance of the
    points. -/
theorem regChart_three_fields_chart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r_sf : ℝ}
    (hrsf : 0 ≤ r_sf)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx_Λ : ∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) (hy_Λ : ∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) :
    ∃ Mf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      (∀ e, frobNorm (Mf e) + frobNorm (regChartHalfDiff L hNf Λ x_Λ y_Λ e) ≤
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ∧
      (∀ e, (regChartHalfDiff L hNf Λ x_Λ y_Λ e)ᴴ = -regChartHalfDiff L hNf Λ x_Λ y_Λ e) ∧
      (∀ e, (regChartField L hNf Λ W_bg_Λ W_out x_Λ e).1.1 =
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 *
            NormedSpace.exp (Mf e + regChartHalfDiff L hNf Λ x_Λ y_Λ e) ∧
        ((regChartField L hNf Λ W_bg_Λ W_out x_Λ e)⁻¹).1.1 =
          NormedSpace.exp (-(Mf e + regChartHalfDiff L hNf Λ x_Λ y_Λ e)) *
            ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e)⁻¹).1.1) ∧
      (∀ e, (regChartField L hNf Λ W_bg_Λ W_out y_Λ e).1.1 =
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 *
            NormedSpace.exp (Mf e - regChartHalfDiff L hNf Λ x_Λ y_Λ e) ∧
        ((regChartField L hNf Λ W_bg_Λ W_out y_Λ e)⁻¹).1.1 =
          NormedSpace.exp (-(Mf e - regChartHalfDiff L hNf Λ x_Λ y_Λ e)) *
            ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e)⁻¹).1.1) ∧
      (∀ e, (regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2) e).1.1 =
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 *
            NormedSpace.exp (Mf e) ∧
        ((regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2) e)⁻¹).1.1 =
          NormedSpace.exp (-Mf e) *
            ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e)⁻¹).1.1) ∧
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → regChartHalfDiff L hNf Λ x_Λ y_Λ e = 0) ∧
      ((∑ e : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x_Λ y_Λ e) ^ 2) =
        (1 / 4 : ℝ) * ∑ i, (x_Λ i - y_Λ i) ^ 2) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set W_bg := patchNonTree hNf Λ W_bg_Λ W_out
  set V_bg := nonTreeBgToGroupField L W_bg
  obtain ⟨-, hemb_add, hemb_smul, hemb_box, hemb_norm, hemb_ext⟩ :=
    embedRegChartVec_laws L hNf Λ
  set x : Fin D → ℝ := embedRegChartVec L hNf Λ x_Λ
  set y : Fin D → ℝ := embedRegChartVec L hNf Λ y_Λ
  let mid_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ := fun i ↦ (x_Λ i + y_Λ i) / 2
  let mid : Fin D → ℝ := fun i ↦ (x i + y i) / 2
  have hmid_eq : embedRegChartVec L hNf Λ mid_Λ = mid := by
    have h1 : mid_Λ = (1 / 2 : ℝ) • (x_Λ + y_Λ) := by funext i; dsimp [mid_Λ]; ring
    rw [h1, hemb_smul, hemb_add]
    funext i; dsimp [mid, x, y]; ring
  have hsub_eq_emb : x - y = embedRegChartVec L hNf Λ (x_Λ - y_Λ) := by
    have h1 : x_Λ - y_Λ = x_Λ + (-1 : ℝ) • y_Λ := by funext i; simp [sub_eq_add_neg]
    rw [h1, hemb_add, hemb_smul]
    funext i; dsimp [x, y]; ring
  have hdiff_norm_eq : (∑ i : Fin D, (x i - y i) ^ 2) =
      ∑ i : Fin (regBlockFibreDim L hNf Λ), (x_Λ i - y_Λ i) ^ 2 := by
    change (∑ i : Fin D, ((x - y) i) ^ 2) =
      ∑ i : Fin (regBlockFibreDim L hNf Λ), ((x_Λ - y_Λ) i) ^ 2
    rw [hsub_eq_emb, hemb_norm]
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf x_Λ hx_Λ
  have hy : ∀ i : Fin D, y i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf y_Λ hy_Λ
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, hf_parseval⟩ := blockFibreFields_basic_lbrc L Nc Nf
  set Up := blockFibreGroupField L Nc Nf V_bg x
  set Um := blockFibreGroupField L Nc Nf V_bg y
  set U0 := blockFibreGroupField L Nc Nf V_bg mid
  set Mf := blockFibreLieField L Nc Nf mid
  set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
    fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
  have hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0 := fun e hout ↦ by
    have hpx := (hemb_ext V_bg x_Λ e hout).2
    have hpy := (hemb_ext V_bg y_Λ e hout).2
    have hp0 : U0 e = V_bg e := by
      dsimp only [U0]; rw [← hmid_eq]; exact (hemb_ext V_bg mid_Λ e hout).2
    have hH0 : Hf e = 0 := by
      dsimp only [Hf]; rw [hsub_eq_emb, (hemb_ext V_bg (x_Λ - y_Λ) e hout).1, smul_zero]
    exact ⟨hpx, hpy, hp0, hH0⟩
  have hHf_parseval : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      (1 / 4 : ℝ) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hpt : ∀ e : Link4D Nf, frobNorm (Hf e) ^ 2 =
        (1 / 4 : ℝ) * frobNorm (blockFibreLieField L Nc Nf (x - y) e) ^ 2 := fun e ↦ by
      dsimp only [Hf]
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [hf_parseval (x - y)]
    rfl
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_k]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin D → ℝ) (e : Link4D Nf),
      (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
        (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
      (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
        NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
    fun v e ↦ by
      refine ⟨rfl, ?_⟩
      have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
          (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
        unfold blockFibreGroupField; exact mul_inv_rev _ _
      rw [hinv_g, ← expEucl_neg H hCl]
      change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
        ((V_bg e)⁻¹).1.1 = _
      rw [map_neg]; rfl
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  have hU0_eq : regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2) = U0 :=
    congrArg (blockFibreGroupField L Nc Nf V_bg) hmid_eq
  refine ⟨Mf, hMH_norm, hHf_skew, hUp_val, hUm_val, ?_,
    fun e hout ↦ (hExt_eq e hout).2.2.2, ?_⟩
  · rw [hU0_eq]
    exact hU0_val
  · rw [← hdiff_norm_eq]
    exact hHf_parseval

/-! ## Section 6. The two links of the reference wires -/

/-- The block of the doubled site of a coarse site is that site. -/
theorem fineBlock4D_dblSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) :
    fineBlock4D hNf (dblSite4D (Nf := Nf) x) = x := by
  rw [← blockSite4D_zero_eq_dbl (Nf := Nf) x]
  exact fineBlock4D_blockSite4D hNf x _

/-- The block of the neighbour of the doubled site of a coarse site is that site. -/
theorem fineBlock4D_shiftSite4D_dblSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) x) μ) = x := by
  rw [← blockSite4D_zero_eq_dbl (Nf := Nf) x,
    shiftSite4D_blockSite4D_false_lbrc (Nf := Nf) x (ξ := fun _ ↦ false) (μ := μ) rfl]
  exact fineBlock4D_blockSite4D hNf x _

/-- The sum over a set of coarse links of a function of the fine links, not negative, at the
    two links of the reference wire is at most twice its sum over the fine links. -/
theorem sum_wire_links_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Link4D Nf → ℝ) (hf : ∀ e, 0 ≤ f e)
    (s : Finset (Link4D Nc)) :
    (∑ ℓ ∈ s, (f (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2) +
        f (dblSite4D (Nf := Nf) ℓ.1, ℓ.2))) ≤ 2 * ∑ e : Link4D Nf, f e := by
  have hinj1 : ∀ a ∈ s, ∀ b ∈ s,
      ((dblSite4D (Nf := Nf) a.1, a.2) : Link4D Nf) = (dblSite4D (Nf := Nf) b.1, b.2) →
        a = b := fun a _ b _ h ↦ by
    have h1 := congrArg (fineBlock4D hNf) (Prod.mk.inj h).1
    rw [fineBlock4D_dblSite4D, fineBlock4D_dblSite4D] at h1
    exact Prod.ext h1 (Prod.mk.inj h).2
  have hinj2 : ∀ a ∈ s, ∀ b ∈ s,
      ((shiftSite4D (dblSite4D (Nf := Nf) a.1) a.2, a.2) : Link4D Nf) =
        (shiftSite4D (dblSite4D (Nf := Nf) b.1) b.2, b.2) → a = b := fun a _ b _ h ↦ by
    have h1 := congrArg (fineBlock4D hNf) (Prod.mk.inj h).1
    rw [fineBlock4D_shiftSite4D_dblSite4D, fineBlock4D_shiftSite4D_dblSite4D] at h1
    exact Prod.ext h1 (Prod.mk.inj h).2
  have hA : (∑ ℓ ∈ s, f (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ≤ ∑ e : Link4D Nf, f e :=
    calc (∑ ℓ ∈ s, f (dblSite4D (Nf := Nf) ℓ.1, ℓ.2))
        = ∑ e ∈ s.image
            (fun ℓ : Link4D Nc ↦ ((dblSite4D (Nf := Nf) ℓ.1, ℓ.2) : Link4D Nf)), f e :=
          (Finset.sum_image hinj1).symm
      _ ≤ ∑ e : Link4D Nf, f e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hf e
  have hB : (∑ ℓ ∈ s, f (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ≤
      ∑ e : Link4D Nf, f e :=
    calc (∑ ℓ ∈ s, f (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))
        = ∑ e ∈ s.image (fun ℓ : Link4D Nc ↦
            ((shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2) : Link4D Nf)), f e :=
          (Finset.sum_image hinj2).symm
      _ ≤ ∑ e : Link4D Nf, f e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hf e
  rw [Finset.sum_add_distrib]
  linarith only [hA, hB]

/-! ## Section 7. The defect in the coarse displacement alone -/

/-- The error of the mass kind of the fine displacement. -/
def fineMassErr (a β ρ η r r_plaq ϑ : ℝ) : ℝ :=
  216 * β * ρ ^ 2 + 6 * a / 17 * η ^ 2 +
    4 * (24 * β * (285 * 2 * (120 * r) + 8 * r_plaq)) + 14 * a * ϑ

/-- The error of the mass kind of the coarse displacement. -/
def coarseMassErr (a η ϑ : ℝ) : ℝ := 3 * a / 17 * η ^ 2 + 3 * a * ϑ

/-- The arithmetic of the defect: from the bounds of the five sums the form of the wire is at
    least `a / 9792` times the coarse curl form less the errors of the mass kind. -/
theorem coarse_defect_arith {a β ρ η cβ ϑ SP q SH SK Sw Swg Serr Qc Δ2 : ℝ}
    (ha : 0 ≤ a) (hβa : 373280 * a ≤ β) (hϑ0 : 0 ≤ ϑ)
    (hSP0 : 0 ≤ SP) (hq0 : 0 ≤ q) (hSw0 : 0 ≤ Sw)
    (hΔ : Δ2 = 4 * SH)
    (hS2 : 1 / 2 * q - 864 * ρ ^ 2 * SH ≤ SP)
    (hS3 : 1 / 2 * Sw - η ^ 2 * (6 * SH + 3 * SK) ≤ Swg)
    (hS4 : Serr ≤ 93320 * a * SP + 14 * a * ϑ * SH + 3 * a * ϑ * SK)
    (hG1 : Qc ≤ 55308 * q + 144 * Sw)
    (hG2 : SH ≤ 65900 * q + 256 * Sw + 128 * SK)
    (hcβ : 0 ≤ cβ)
    (hEh : 216 * β * ρ ^ 2 + 6 * a / 17 * η ^ 2 + 4 * cβ + 14 * a * ϑ ≤ a / 17408) :
    a / 9792 * Qc - (128 * (216 * β * ρ ^ 2 + 6 * a / 17 * η ^ 2 + 4 * cβ + 14 * a * ϑ) +
        (3 * a / 17 * η ^ 2 + 3 * a * ϑ)) * SK ≤
      β / 2 * SP + a / 17 * Swg - cβ * Δ2 - Serr := by
  subst hΔ
  have hβ0 : 0 ≤ β := by linarith only [ha, hβa]
  have hEh0 : 0 ≤ 216 * β * ρ ^ 2 + 6 * a / 17 * η ^ 2 + 4 * cβ + 14 * a * ϑ := by
    have h1 : 0 ≤ β * ρ ^ 2 := mul_nonneg hβ0 (sq_nonneg ρ)
    have h2 : 0 ≤ a * η ^ 2 := mul_nonneg ha (sq_nonneg η)
    have h3 : 0 ≤ a * ϑ := mul_nonneg ha hϑ0
    linarith only [h1, h2, h3, hcβ]
  have p1 : 0 ≤ (β / 4 - 93320 * a) * SP := mul_nonneg (by linarith only [hβa]) hSP0
  have p2 := mul_le_mul_of_nonneg_left hS2 (by linarith only [hβ0] : (0 : ℝ) ≤ β / 4)
  have p3 := mul_le_mul_of_nonneg_left hS3 (by linarith only [ha] : (0 : ℝ) ≤ a / 17)
  have p4 := mul_le_mul_of_nonneg_left hG2 hEh0
  have p5 := mul_le_mul_of_nonneg_right hEh hq0
  have p6 := mul_le_mul_of_nonneg_right hEh hSw0
  have p7 := mul_le_mul_of_nonneg_left hG1 (by linarith only [ha] : (0 : ℝ) ≤ a / 9792)
  have p8 : a * q ≤ β / 373280 * q :=
    mul_le_mul_of_nonneg_right (by linarith only [hβa]) hq0
  have p9 : 0 ≤ β * q := mul_nonneg hβ0 hq0
  linarith only [p1, p2, p3, p4, p5, p6, p7, p8, p9, hS4]

/-- **THE DEFECT IN THE COARSE DISPLACEMENT ALONE, FOR FIELDS IN TWO CHARTS.** Three fine fields
    `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` and three coarse fields `Vc_bg exp (Mc ± Hc)`,
    `Vc_bg exp Mc` of the charts of the radius `r`, with `Hf` the field of the matrices of a
    field of vectors with no tree part that vanishes outside a region, `Hc` the field of the
    matrices of a field of vectors `Yc` that vanishes off the active coarse links, the fine
    background within `ρ` of the unit at the links of the blocks of the 2-collar and the
    coarse background within `ρc` of the unit at the active links. If three numbers
    `Fm`, `F1`, `F2` obey the joint midpoint inequality in the form of the wire at every pair
    of bounds `w1`, `w2` of the wire, then
    `Fm + (a / 9792) Σ_P |curl Yc P|² - (128 fineMassErr + coarseMassErr) Σ_ℓ |Yc ℓ|²
      ≤ (F1 + F2) / 2`. -/
theorem coarse_defect_core (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Vc_bg Vcp Vcm Vc0 : Link4D Nc → carrierRange L)
    (Mc Hc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Wd : NonTreeLink4D Nc Nf → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    (Yc : Link4D Nc → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    {a β r r_plaq ε ρ' ρ ρc ϑ cH : ℝ}
    (ha4 : 4 ≤ a) (hβa : 373280 * a ≤ β) (hr_nn : 0 ≤ r) (hrplaq : 0 ≤ r_plaq)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hr120 : 120 * r ≤ 1 / 10 ^ 11)
    (hε0 : 0 ≤ ε) (hεϑ : ε ≤ ϑ / 10 ^ 7)
    (hρ'0 : 0 ≤ ρ') (hρ'8 : ρ' ≤ 1 / 10 ^ 8) (hρ'ϑ : ρ' ^ 2 ≤ ϑ / 10 ^ 7)
    (hsϑ : (56 * r) ^ 2 ≤ ϑ / 10 ^ 13)
    (hHfW : ∀ e, Hf e = lieMat L (extendTreeZero Wd e))
    (hHcY : ∀ ℓ, Hc ℓ = lieMat L (Yc ℓ))
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (hMHc_norm : ∀ e, frobNorm (Mc e) + frobNorm (Hc e) ≤ r)
    (hVcp_val : ∀ e,
      (Vcp e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e + Hc e) ∧
      ((Vcp e)⁻¹).1.1 = NormedSpace.exp (-(Mc e + Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVcm_val : ∀ e,
      (Vcm e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e - Hc e) ∧
      ((Vcm e)⁻¹).1.1 = NormedSpace.exp (-(Mc e - Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVc0_val : ∀ e,
      (Vc0 e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e) ∧
      ((Vc0 e)⁻¹).1.1 = NormedSpace.exp (-Mc e) * ((Vc_bg e)⁻¹).1.1)
    (hHf_out : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Hf e = 0)
    (hYc_off : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Yc ℓ = 0)
    (hbg : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (hcbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((Vc_bg ℓ).1.1 - 1) ≤ ρc)
    (hcH : cH ≤ 24 * β * (285 * 2 * (120 * r) + 8 * r_plaq))
    (hEh : fineMassErr a β ρ (48 * (120 * r) + 6 * ρ + 2 * ρc) r r_plaq ϑ ≤ a / 17408)
    {Fm F1 F2 Δ2 : ℝ}
    (hΔ : Δ2 = 4 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2)
    (key : ∀ w1 w2 : Link4D Nc → ℝ,
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
        (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 -
          ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1)) ≤ w1 ℓ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
        (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 +
          ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1) -
        ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vc0 ℓ).1.1) ≤ w2 ℓ) →
      Fm ≤ (F1 + F2) / 2 -
        β / 2 * (∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) -
        a / 17 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2) +
        cH * Δ2 +
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          wireLinkErr a ε ρ' (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
            (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ)) :
    Fm + (a / 9792 * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Yc P‖ ^ 2) -
        (128 * fineMassErr a β ρ (48 * (120 * r) + 6 * ρ + 2 * ρc) r r_plaq ϑ +
          coarseMassErr a (48 * (120 * r) + 6 * ρ + 2 * ρc) ϑ) *
          (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤ (F1 + F2) / 2 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 48 * (120 * r) + 6 * ρ + 2 * ρc := ⟨_, rfl⟩
  rw [← hη] at hEh ⊢
  have ha0 : 0 ≤ a := by linarith only [ha4]
  have hβ0 : 0 ≤ β := by linarith only [ha4, hβa]
  have hr6 : 120 * r ≤ 1 / 1000000 := by linarith only [hr120]
  have h48 : 48 * (120 * r) ≤ 1 := by linarith only [hr120]
  have h285 : 285 * (120 * r) ≤ 1 / 2 := by linarith only [hr120]
  have hHc_skew : ∀ ℓ, (Hc ℓ)ᴴ = -Hc ℓ := fun ℓ ↦ by
    rw [hHcY]
    exact lieMat_skew L (Yc ℓ)
  have hHf_le : ∀ e, frobNorm (Hf e) ≤ r := fun e ↦ by
    linarith only [hMH_norm e, frobNorm_nonneg (Mf e)]
  have hHc_le : ∀ ℓ, frobNorm (Hc ℓ) ≤ r := fun ℓ ↦ by
    linarith only [hMHc_norm ℓ, frobNorm_nonneg (Mc ℓ)]
  -- the sum of the three norms at a coarse link
  obtain ⟨b, hb⟩ : ∃ b : Link4D Nc → ℝ, ∀ ℓ : Link4D Nc, b ℓ =
      frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) +
        frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) + frobNorm (Hc ℓ) :=
    ⟨fun ℓ ↦ frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) +
      frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) + frobNorm (Hc ℓ), fun _ ↦ rfl⟩
  have hb0 : ∀ ℓ, 0 ≤ b ℓ := fun ℓ ↦ by
    rw [hb ℓ]
    have h1 := frobNorm_nonneg (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))
    have h2 := frobNorm_nonneg (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2))
    have h3 := frobNorm_nonneg (Hc ℓ)
    linarith only [h1, h2, h3]
  have hb3 : ∀ ℓ, b ℓ ≤ 3 * r := fun ℓ ↦ by
    rw [hb ℓ]
    linarith only [hHf_le (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2),
      hHf_le (dblSite4D (Nf := Nf) ℓ.1, ℓ.2), hHc_le ℓ]
  have hbsq : ∀ ℓ, b ℓ ^ 2 ≤
      3 * (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ^ 2 +
        frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ^ 2) +
      3 * frobNorm (Hc ℓ) ^ 2 := fun ℓ ↦ by
    rw [hb ℓ]
    nlinarith only [sq_nonneg (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) -
        frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2))),
      sq_nonneg (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) -
        frobNorm (Hc ℓ)),
      sq_nonneg (frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) - frobNorm (Hc ℓ))]
  -- the bounds of the wire
  have hw1 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 -
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1)) ≤ 2 * b ℓ :=
    fun ℓ _ ↦ by
      have h := (wire_against_bounds L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc hr_nn hr6
        hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
        hVc0_val (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 ℓ).2.1
      rw [← hb ℓ] at h
      have h2 : 48 * (120 * r) * b ℓ ≤ b ℓ := mul_le_of_le_one_left (hb0 ℓ) h48
      linarith only [h, h2]
  have hw2 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 +
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1) -
      ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vc0 ℓ).1.1) ≤ 3 * b ℓ ^ 2 :=
    fun ℓ _ ↦ by
      have h := (wire_against_bounds L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc hr_nn hr6
        hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
        hVc0_val (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 ℓ).2.2
      rw [← hb ℓ] at h
      have h2 : 285 * (120 * r) * b ℓ ^ 2 ≤ 1 / 2 * b ℓ ^ 2 :=
        mul_le_mul_of_nonneg_right h285 (sq_nonneg _)
      linarith only [h, h2]
  have hkey : Fm ≤ (F1 + F2) / 2 -
      β / 2 * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) -
      a / 17 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2) +
      cH * Δ2 +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        wireLinkErr a ε ρ' (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
          (twoCellLinkRms_lbrc hNf Hf ℓ) (2 * b ℓ) (3 * b ℓ ^ 2) :=
    key (fun ℓ ↦ 2 * b ℓ) (fun ℓ ↦ 3 * b ℓ ^ 2) hw1 hw2
  -- the half difference of the wire from below
  have hv : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      1 / 2 * frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
          Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2 -
        η ^ 2 * b ℓ ^ 2 ≤
      frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2 := fun ℓ hℓ ↦ by
    have hcol := mem_collar_two_of_mem_collar_one Λ (regActive_fst_mem_collar_one Λ hℓ)
    have hc1 : fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ∈
        regCollarBlocks Nc 2 Λ := by
      rw [fineBlock4D_shiftSite4D_dblSite4D]
      exact hcol
    have hc2 : fineBlock4D hNf (dblSite4D (Nf := Nf) ℓ.1) ∈ regCollarBlocks Nc 2 Λ := by
      rw [fineBlock4D_dblSite4D]
      exact hcol
    have h := frobNorm_coarse_sub_wire_le_of_two L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc
      hr_nn hr6 hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
      hVc0_val (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 ℓ
      (hbg (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2) hc1)
      (hbg (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) hc2) (hcbg ℓ hℓ)
    rw [← hb ℓ, ← hη] at h
    have h' : frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
          Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ≤
        frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) + η * b ℓ := h
    have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) h' 2
    nlinarith only [h2, sq_nonneg (frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) -
      η * b ℓ)]
  -- the fields of vectors
  have hu : ∀ ℓ : Link4D Nc,
      frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
        Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) =
      ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ :=
    fun ℓ ↦ by
      rw [hHcY, hHfW, hHfW, ← lieMat_add, ← lieMat_sub, frobNorm_lieMat]
      rfl
  have hcurlX : ∀ p : Plaquette4D Nf,
      frobNorm (linPlaqCurl Hf p) = ‖linPlaqCurl (extendTreeZero Wd) p‖ := fun p ↦ by
    have e : linPlaqCurl Hf p = lieMat L (linPlaqCurl (extendTreeZero Wd) p) := by
      unfold linPlaqCurl
      dsimp only
      rw [lieMat_sub, lieMat_sub, lieMat_add, hHfW, hHfW, hHfW, hHfW]
    rw [e, frobNorm_lieMat]
  have hSK : (∑ ℓ : Link4D Nc, frobNorm (Hc ℓ) ^ 2) = ∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [hHcY ℓ, frobNorm_lieMat]
  have hzero : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
      frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
        Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) = 0 := fun ℓ hℓ ↦ by
    have h1 : ℓ.1 ∉ Λ := fun h ↦
      hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have h2 : fineBlock4D hNf (dblSite4D (Nf := Nf) ℓ.1) ∉ Λ := by
      rw [fineBlock4D_dblSite4D]
      exact h1
    have h3 : fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ∉ Λ := by
      rw [fineBlock4D_shiftSite4D_dblSite4D]
      exact h1
    have e1 : Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) = 0 := hHf_out _ h2
    have e2 : Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2) = 0 := hHf_out _ h3
    have e3 : Hc ℓ = 0 := by rw [hHcY, hYc_off ℓ hℓ, lieMat_zero]
    rw [e1, e2, e3, add_zero, sub_zero, frobNorm_zero]
  have hSw : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
        Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2) =
      ∑ ℓ : Link4D Nc, ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd)
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
          Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2) =
        ∑ ℓ : Link4D Nc,
          frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
            Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ by
        rw [hzero ℓ hℓ, zero_pow two_ne_zero]
    rw [h1]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hu ℓ]
  -- the sum of the squares of the three norms
  have hS_b : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, b ℓ ^ 2) ≤
      6 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
        3 * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ^ 2 +
          frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ^ 2)) ≤
        2 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
      sum_wire_links_le hNf (fun e ↦ frobNorm (Hf e) ^ 2) (fun e ↦ sq_nonneg _) _
    have h2 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm (Hc ℓ) ^ 2) ≤
        ∑ ℓ : Link4D Nc, frobNorm (Hc ℓ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ ↦ sq_nonneg _
    have h3 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, b ℓ ^ 2) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (3 * (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ^ 2 +
            frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ^ 2) +
          3 * frobNorm (Hc ℓ) ^ 2) :=
      Finset.sum_le_sum fun ℓ _ ↦ hbsq ℓ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    rw [hSK] at h2
    linarith only [h1, h2, h3]
  have hS3 : 1 / 2 * (∑ ℓ : Link4D Nc, ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd)
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
      η ^ 2 * (6 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
        3 * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2 := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (1 / 2 * frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
            Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2 -
          η ^ 2 * b ℓ ^ 2)) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2 :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hv ℓ hℓ
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hSw] at h1
    have p := mul_le_mul_of_nonneg_left hS_b (sq_nonneg η)
    linarith only [h1, p]
  -- the errors of the kernel terms
  have hS4 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      wireLinkErr a ε ρ' (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
        (twoCellLinkRms_lbrc hNf Hf ℓ) (2 * b ℓ) (3 * b ℓ ^ 2)) ≤
      93320 * a * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) +
      14 * a * ϑ * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
      3 * a * ϑ * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by
    obtain ⟨hKsum, hHsum⟩ := twoCellRms_sum_sq_eq_lbrc hNf (fun e ↦ (V_bg e).1) Hf
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        wireLinkErr a ε ρ' (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
          (twoCellLinkRms_lbrc hNf Hf ℓ) (2 * b ℓ) (3 * b ℓ ^ 2)) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          a * (11665 * (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2 +
            ϑ * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 + ϑ * b ℓ ^ 2) :=
      Finset.sum_le_sum fun ℓ _ ↦ by
        have hK2 := twoCellPlaqRms_sq_le hNf (fun e ↦ (V_bg e).1) Hf hHf_le ℓ
        have hH2 := twoCellLinkRms_sq_le hNf Hf hHf_le ℓ
        have hb2 := pow_le_pow_left₀ (hb0 ℓ) (hb3 ℓ) 2
        exact wireLinkErr_le ha4 hε0 hεϑ hϑ0 hϑ1 hρ'0 hρ'8 hρ'ϑ (Real.sqrt_nonneg _)
          (by nlinarith only [hK2, hsϑ, sq_nonneg r]) (Real.sqrt_nonneg _)
          (by nlinarith only [hH2, hsϑ, sq_nonneg r]) (hb0 ℓ)
          (by nlinarith only [hb2, hsϑ, sq_nonneg r])
    have h1' : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          a * (11665 * (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2 +
            ϑ * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 + ϑ * b ℓ ^ 2)) =
        11665 * a * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2) +
        a * ϑ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) +
        a * ϑ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, b ℓ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have hK8 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2) ≤
        8 * (∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun ℓ _ _ ↦ sq_nonneg _).trans (le_of_eq hKsum)
    have hH8 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) ≤
        8 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun ℓ _ _ ↦ sq_nonneg _).trans (le_of_eq hHsum)
    have haϑ : 0 ≤ a * ϑ := mul_nonneg ha0 hϑ0
    have p1 := mul_le_mul_of_nonneg_left hK8 (by linarith only [ha0] : (0 : ℝ) ≤ 11665 * a)
    have p2 := mul_le_mul_of_nonneg_left hH8 haϑ
    have p3 := mul_le_mul_of_nonneg_left hS_b haϑ
    linarith only [h1, h1', p1, p2, p3]
  -- the covariant curls and the Gaussian step
  have hS2 : 1 / 2 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2) -
      864 * ρ ^ 2 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2 := by
    have h := half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region hNf Λ
      (fun e ↦ (V_bg e).1) Hf hbg hHf_out
    have e : (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Hf p) ^ 2) =
        ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hcurlX p]
    rw [e] at h
    exact h
  have hG1 := coarse_curl_le_fine_curl_add_wire hNc hNf (extendTreeZero Wd) Yc
  have hG2 : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      65900 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2) +
        256 * (∑ ℓ : Link4D Nc, ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd)
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) +
        128 * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by
    have h := fine_norm_le_curl_add_wire_add_coarse hNf Wd Yc
    have e : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
        ∑ e : Link4D Nf, ‖extendTreeZero Wd e‖ ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ by rw [hHfW e, frobNorm_lieMat]
    rw [e]
    exact h
  have hSP0 : 0 ≤ ∑ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq0 : 0 ≤ ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSw0 : 0 ≤ ∑ ℓ : Link4D Nc, ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd)
      (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH0 : 0 ≤ ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcβ0 : 0 ≤ 24 * β * (285 * 2 * (120 * r) + 8 * r_plaq) := by
    have h1 : 0 ≤ β * r := mul_nonneg hβ0 hr_nn
    have h2 : 0 ≤ β * r_plaq := mul_nonneg hβ0 hrplaq
    linarith only [h1, h2]
  have hEh' : 216 * β * ρ ^ 2 + 6 * a / 17 * η ^ 2 +
      4 * (24 * β * (285 * 2 * (120 * r) + 8 * r_plaq)) + 14 * a * ϑ ≤ a / 17408 := hEh
  have harith := coarse_defect_arith (ρ := ρ) (η := η)
    (cβ := 24 * β * (285 * 2 * (120 * r) + 8 * r_plaq)) (ϑ := ϑ) ha0 hβa hϑ0 hSP0 hq0 hSw0
    hΔ hS2 hS3 hS4 hG1 hG2 hcβ0 hEh'
  have hΔ0 : 0 ≤ Δ2 := by
    rw [hΔ]
    linarith only [hSH0]
  have hcΔ := mul_le_mul_of_nonneg_right hcH hΔ0
  unfold fineMassErr coarseMassErr
  linarith only [hkey, harith, hcΔ]

/-- **THE STATEMENT: THE REGIONAL CHART POTENTIAL AT THREE COARSE FIELDS OF A CHART, WITH THE
    DEFECT IN THE COARSE DISPLACEMENT ALONE.** For three lattices `Nf = 2 Nc`, `Nc = 2 N0`, a
    sharpness `a ≥ 4`, a coupling `β ≥ 373280 a`, a region `Λ`, a fine background within `ρ`
    of the unit at the links of the blocks of the 2-collar of the region and small on the
    plaquettes of the collar, three coarse fields `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc` of the
    chart of the radius `2 √m r_sf` with `Vc_bg` within `ρc` of the unit at the active coarse
    links, aligned with the background on the active coarse links, and
    `Yc = 0` off the active links: at two points `x`, `y` of the box of the half side `r_sf`
    the chart potential at the middle field at the midpoint, plus `a / 9792` times the sum
    of the squares of the plain coarse plaquette curls of `Yc`, less
    `128 fineMassErr + coarseMassErr` times the sum of the squares of the norms of `Yc`, is at
    most the mean of the chart potentials at the two outer fields at `x` and `y`. -/
def RegChartCoarseDefect (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (_hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 373280 * a ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      0 ≤ ϑ → ϑ ≤ 1 →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        ϑ / 10 ^ 7 →
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq) ^ 2 ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 ≤ ϑ / 10 ^ 13 →
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
          2 * r_plaq) →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align Vp →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align Vm →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align V0 →
      (∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Vp ℓ = V0 ℓ ∧ Vm ℓ = V0 ℓ) →
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 - 1) ≤ ρ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((Vc_bg ℓ).1.1 - 1) ≤ ρc) →
      (∀ ℓ : Link4D Nc, frobNorm (Mc ℓ) + ‖Yc ℓ‖ ≤
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) →
      (∀ ℓ : Link4D Nc,
        (carrierOnto L (Vp ℓ)).1.1 =
          (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ + lieMat L (Yc ℓ)) ∧
        ((carrierOnto L (Vp ℓ))⁻¹).1.1 =
          NormedSpace.exp (-(Mc ℓ + lieMat L (Yc ℓ))) * ((Vc_bg ℓ)⁻¹).1.1) →
      (∀ ℓ : Link4D Nc,
        (carrierOnto L (Vm ℓ)).1.1 =
          (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ - lieMat L (Yc ℓ)) ∧
        ((carrierOnto L (Vm ℓ))⁻¹).1.1 =
          NormedSpace.exp (-(Mc ℓ - lieMat L (Yc ℓ))) * ((Vc_bg ℓ)⁻¹).1.1) →
      (∀ ℓ : Link4D Nc,
        (carrierOnto L (V0 ℓ)).1.1 = (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ) ∧
        ((carrierOnto L (V0 ℓ))⁻¹).1.1 =
          NormedSpace.exp (-Mc ℓ) * ((Vc_bg ℓ)⁻¹).1.1) →
      (∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Yc ℓ = 0) →
      fineMassErr a β ρ
          (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ + 2 * ρc)
          (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) r_plaq ϑ ≤ a / 17408 →
      ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
            (fun i ↦ (x_Λ i + y_Λ i) / 2) +
          (a / 9792 * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Yc P‖ ^ 2) -
            (128 * fineMassErr a β ρ
                (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                  2 * ρc)
                (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) r_plaq ϑ +
              coarseMassErr a
                (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                  2 * ρc) ϑ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
            regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2

/-- **THE DEFECT IN THE COARSE DISPLACEMENT ALONE FROM THE JOINT MIDPOINT INEQUALITY IN THE
    FORM OF THE WIRE.** -/
theorem regChart_coarse_defect_of_wire (L : IsCompactConnectedSimpleLieGroup G)
    (hW : RegChartJointMidpointWire L) : RegChartCoarseDefect L := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hW
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro N0 Nc Nf _ _ _ hNc hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ W_bg_Λ W_out Vp Vm V0 Vc_bg
    Mc Yc ha4 hβa hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ hsϑ hplaq_col
    halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val hYc_off hEh
    x_Λ y_Λ hx_Λ hy_Λ
  have hβ0 : 0 ≤ β := by linarith only [ha4, hβa]
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  obtain ⟨Mf, hMH_norm, hHf_skew, hUp_val, hUm_val, hU0_val, hHf_out, hHf_pars⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg_Λ W_out x_Λ y_Λ hx_Λ hy_Λ
  exact coarse_defect_core L hNc hNf Λ
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
    (regChartField L hNf Λ W_bg_Λ W_out x_Λ) (regChartField L hNf Λ W_bg_Λ W_out y_Λ)
    (regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2))
    Mf (regChartHalfDiff L hNf Λ x_Λ y_Λ)
    Vc_bg (fun ℓ ↦ carrierOnto L (Vp ℓ)) (fun ℓ ↦ carrierOnto L (Vm ℓ))
    (fun ℓ ↦ carrierOnto L (V0 ℓ)) Mc (fun ℓ ↦ lieMat L (Yc ℓ))
    (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc
    (ε := 2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
    (ρ' := 120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq)
    (cH := 24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) -
      killingRatio L / 384)
    (Δ2 := ∑ i, (x_Λ i - y_Λ i) ^ 2)
    ha4 hβa hr_nn hrplaq hϑ0 hϑ1 (by linarith only [hρ8, hrplaq])
    (by linarith only [hralign, hr_nn]) hεϑ (by linarith only [hrplaq, hr_nn]) hρ8 hρϑ hsϑ
    (regChartHalfDiff_eq_lieMat L hNf Λ x_Λ y_Λ) (fun _ ↦ rfl)
    hMH_norm hHf_skew hUp_val hUm_val hU0_val
    (fun ℓ ↦ by
      have h := hMYc ℓ
      rw [← frobNorm_lieMat L (Yc ℓ)] at h
      exact h)
    hVp_val hVm_val hV0_val hHf_out hYc_off hbg hcbg
    (by linarith only [killingRatio_pos L]) hEh
    (by rw [hHf_pars]; ring)
    (fun w1 w2 hw1 hw2 ↦ hmain hNf Λ W_bg_Λ W_out Vp Vm V0 ha4 hβ0 hrsf hrplaq hralign
      hrm_le hρ8 hεn8 hplaq_col halign_p halign_m halign_0 hin x_Λ y_Λ hx_Λ hy_Λ w1 w2
      hw1 hw2)

/-- The statement holds for every group of the dimension two whose normalisers obey the law
    of the peak. -/
theorem regChart_coarse_defect_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) : RegChartCoarseDefect L :=
  regChart_coarse_defect_of_wire L (regChart_joint_midpoint_wire_of_peakNormaliserLaw L hd2 hlaw)

/-- The statement holds for SU(2). -/
theorem su2_regChart_coarse_defect :
    RegChartCoarseDefect su2IsCompactConnectedSimpleLieGroup :=
  regChart_coarse_defect_of_wire _ su2_regChart_joint_midpoint_wire

/-! ## Section 8. The box integral of the regional chart density -/

/-- **THE MIDPOINT LAW OF THE BOX INTEGRAL OF THE REGIONAL CHART DENSITY.** If the regional
    chart density at three coarse fields obeys the joint midpoint inequality with a defect `c`
    at every pair of points of the box of the half side `r_sf`, then the negative logarithms
    of the three box integrals of `exp (-density)` obey the midpoint inequality with the same
    `c`. -/
theorem neg_log_regBox_midpoint_of_pointwise (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {a β r_sf : ℝ}
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (Vp Vm V0 : Link4D Nc → G) (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (c : ℝ)
    (hpt : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
          (fun i ↦ (x_Λ i + y_Λ i) / 2) + c ≤
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
          regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2) :
    -Real.log (boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0 x))) +
        c ≤
      (-Real.log (boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x))) +
        -Real.log (boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm x)))) / 2 := by
  obtain ⟨-, -, hc, -⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt
  have hcont : ∀ V : Link4D Nc → G,
      Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V) :=
    fun V ↦ (hc W_out V).2
  exact neg_log_boxIterIntegral_midpoint_le (by linarith only [hr_pos]) _ (hcont Vp)
    (hcont Vm) (hcont V0) c hpt

end

end Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
