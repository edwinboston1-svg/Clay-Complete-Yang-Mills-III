/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
/-!
# The second difference of the regional free energy from below by the form of the block step

Namespace
`Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regFreeSecondDiff` (root 2253), the second difference over three coarse fields of minus the
logarithm of the partition integral of a region at ONE exterior; `regOffChartRatio` (root
911); the statement `RegChartStapDefectAt L kap` of root 2437 (the defect of the regional
chart potential in the split form through the stapled average, at a kernel coefficient
`kap`); `linStapledAvg`, the block variable of the step (root 485); the split form
`splitThrough` of root 2284; `fineCurlForm` and `linkNormSq` of root 2417.

## What it proves

1. `stapReading`: the stapled reading of a fine field off the trees, at a coarse link the
   stapled average of its extension by zero.
2. `fine_norm_le_curl_add_stap_add_coarse`: for a field `W` of the links off the trees and a
   coarse field `Y`:
   `Σ |W|² ≤ 364 Σ_p |curl W p|² + 128 Σ_ℓ |Y ℓ - linStapledAvg W ℓ|² + 128 Σ_ℓ |Y ℓ|²`.
3. `fineMassErrS_nonneg`; `splitThrough_stap_sub_le`: with `0 ≤ Ef`, `364 Ef ≤ c₁`,
   `128 Ef ≤ κ`, at every fine field `X` off the trees and every coarse field `Y`:
   `splitThrough stapReading fineCurlForm linkNormSq (c₁ - 364 Ef) (κ - 128 Ef) Y
     - 128 Ef |Y|² ≤ c₁ Σ |curl X|² + κ Σ |Y - linStapledAvg X|² - Ef |X|²`.
4. `regFreeSecondDiff_ge_of_stapThrough_at_chart_triple`: FOR EVERY KERNEL COEFFICIENT `kap`
   with `RegChartStapDefectAt L kap`: for the triples `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc`
   of a chart, with `c₁ = (β / 2) (1 - θ) σ`, `κ = 4 kap a ε · σ`, `Ef = fineMassErrS` and
   `Ec = coarseMassErrS` at the coefficient `kap a ε` and the weight `a ϑ`, `0 ≤ kap a ε`,
   `364 Ef ≤ c₁`, `128 Ef ≤ κ`, and every
   `c ≤ splitThrough stapReading fineCurlForm linkNormSq (c₁ - 364 Ef) (κ - 128 Ef) Yc
     - (128 Ef + Ec) Σ |Yc|²` with `-c ≤ K`:
   `2 c - 2 p (exp (K + c) cosh (K + c + 2 K₁) - 1) ≤ regFreeSecondDiff Vm V0 Vp`, with
   `K = 6 |a| ‖1‖ Σ |Yc ℓ|²`, `K₁ = 2 |a| ‖1‖ Σ |Yc ℓ|` and `p` the share of the chart
   complement at `V0` and the exterior.

## The row

Root 2417 holds statement 4 through the reference wire: the form
`(β / 2) (1 - θ) σ - 65900 Ef` at the fine curl and `(a / 17) σ - 256 Ef` at the remainder
`Y - wire X`, under the condition `93320 a ≤ θ β / 2` of root 2386 between the sharpness and
the coupling. Here the remainder is `Y - linStapledAvg X`, the block variable of the step
itself; the two losses are `364 Ef` and `128 Ef` (the norm of a fine field off the trees is
paid by its curls and its stapled average with the constants 364 and 64 of root 562); and
the condition between the sharpness and the coupling is `8 a ϑ ≤ θ β / 2` of root 2437. The
statement is typed at every kernel coefficient `kap`: at `kap a ε = a / 32` it holds for
SU(2) by `su2_regChart_stap_defect` of root 2437.

## The constants at the values the hypotheses force

Floating-point values of a node script (`proofplan_1219/vf/nc_control2.cjs`, no part of a
proof), at `σ = 99/100`, `ω = 99`, `θ = 1/100`, `a = β`, `kap a ε = a / 32`, `r_plaq = 0`,
`r_align = 0`. The split form through the stapled average at `Yc` is at most
`(κ - 128 Ef) Σ |Yc|²` (the fine field zero), so the bound `c` is above zero only where
`256 Ef + Ec < κ`, at a displacement whose split form exceeds `(128 Ef + Ec) Σ |Yc|²`.

(A) `ϑ = 1/20000`, `ρ = ρ_c = 10⁻⁶`, `2 √m r_sf = 8·10⁻¹⁴` (the hypothesis
`120000 (2 √m r_sf) ≤ 10⁻⁸` binds the radius): `Ef = 8.06e-4 a`, of which
`14 a ϑ = 7.0e-4 a`; `364 Ef = 0.293 β` against `c₁ = 0.49005 β`; `128 Ef = 0.103 a` against
`κ = 0.12375 a`; `256 Ef + Ec = 1.67 κ`: every hypothesis holds and the bound is below zero
at every displacement. The terms `14 a ϑ` of `Ef` and `3 a ϑ` of `Ec` alone ask
`ϑ < 3.45e-5`.

(B) `ϑ = 10⁻⁹`, `ρ = ρ_c = 10⁻⁸`, `2 √m r_sf = 10⁻¹⁷`: `Ef = 2.46e-8 a`, `Ec = 3.0e-9 a`;
the form is `0.490041 β` at the fine curl and `0.123747 a` at the remainder;
`128 Ef + Ec = 3.15e-6 a`; the square root of `(c₁ - 364 Ef) / (128 Ef + Ec)` is 394.

## The controls

`Yc = 0`: the three coarse fields are one field, `K = K₁ = 0`, the split form is zero,
`c = 0` is admitted and the statement reads `0 ≤ 0`. `p = 0`: the bound is `2 c`.

## The field it works towards

The lower half of part (d1) of the rung theorem at the first rung (the plan of the seven
statements, section 3) in the form that the step of roots 2284, 2306, 2331 takes (root 2306:
the step for the stapled reading), on the way to the fields `hrung`, `hpos`, `hneg` of root
2215 at the rungs below the top (the moment clause of `CoverSpanningCutSetLayer2AHyp`, root
626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`stapReading`; `fine_norm_le_curl_add_stap_add_coarse`; `fineMassErrS_nonneg`;
`splitThrough_stap_sub_le`; `regFreeSecondDiff_ge_of_stapThrough_at_chart_triple`.

## The domain of the statements

Statement 2: every seminormed real space of values; statements 1 and 3: every real inner
product space of values; lattices `Nf = 2 Nc`. Statement 4: every compact connected simple
Lie group of the library's structure and every `kap` for which `RegChartStapDefectAt L kap`
holds (SU(2) at `kap a ε = a / 32` by root 2437).
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D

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
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D
open Aperanton.ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
open Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D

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
open scoped RealInnerProductSpace

/-! ## Section 1. The stapled reading and the norm of a fine field off the tree -/

/-- The stapled reading of a fine field off the tree: at a coarse link the stapled average of
    its extension by zero to the tree links. -/
def stapReading {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X : NonTreeLink4D Nc Nf → E) : Link4D Nc → E :=
  fun ℓ ↦ linStapledAvg (extendTreeZero X) ℓ

/-- **THE NORM OF A FINE FIELD WITH NO TREE PART FROM ITS CURLS, ITS STAPLED AVERAGE AGAINST A
    COARSE FIELD AND THE COARSE FIELD.**
    `Σ_w |W w|² ≤ 364 Σ_p |curl W p|² + 128 Σ_ℓ |Y ℓ - linStapledAvg W ℓ|² + 128 Σ_ℓ |Y ℓ|²`
    for `W` a field of the links off the trees, extended by zero. -/
theorem fine_norm_le_curl_add_stap_add_coarse {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) :
    (∑ w : NonTreeLink4D Nc Nf, ‖W w‖ ^ 2) ≤
      364 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2) +
        128 * (∑ ℓ : Link4D Nc, ‖Y ℓ - linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) +
        128 * (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) := by
  have h2 := sharpNonTree_plaq_stapled_sum_le hNf W
  have h5 : (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) ≤
      2 * (∑ ℓ : Link4D Nc, ‖Y ℓ - linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) +
        2 * (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ℓ _ ↦ by
      have h := norm_sq_le_two_mul (linStapledAvg (extendTreeZero W) ℓ) (Y ℓ)
      rw [norm_sub_rev] at h
      exact h
  linarith only [h2, h5]

/-! ## Section 2. The errors and the split form through the stapled average -/

/-- The error of the mass kind of the fine displacement is not negative. -/
theorem fineMassErrS_nonneg {κ τ β ρ η cβ ω θ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    (hθ : θ ≤ 1) (hω : 0 ≤ ω) (hc : 0 ≤ cβ) : 0 ≤ fineMassErrS κ τ β ρ η cβ ω θ := by
  unfold fineMassErrS
  have h1 : 0 ≤ β * (1 - θ) * ω * ρ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ (sub_nonneg.mpr hθ)) hω) (sq_nonneg ρ)
  have h2 : 0 ≤ κ * ω * η ^ 2 := mul_nonneg (mul_nonneg hκ hω) (sq_nonneg η)
  linarith only [h1, h2, hτ, hc]

/-- **THE SPLIT FORM THROUGH THE STAPLED AVERAGE BELOW THE VALUE OF A SPLIT LESS AN ERROR OF THE
    MASS KIND.** With `0 ≤ Ef`, `364 Ef ≤ c₁`, `128 Ef ≤ κ`, at every fine field `X` off the
    tree and every coarse field `Y`:

        splitThrough stapReading fineCurlForm linkNormSq (c₁ - 364 Ef) (κ - 128 Ef) Y
            - 128 Ef |Y|²
          ≤ c₁ Σ_p |curl X p|² + κ Σ_ℓ |Y ℓ - linStapledAvg X ℓ|² - Ef |X|². -/
theorem splitThrough_stap_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {c₁ κ Ef : ℝ} (hEf : 0 ≤ Ef)
    (h1 : 364 * Ef ≤ c₁) (h2 : 128 * Ef ≤ κ)
    (X : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) :
    splitThrough (stapReading (E := E) (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
          (c₁ - 364 * Ef) (κ - 128 * Ef) Y -
        128 * Ef * (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) ≤
      c₁ * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2) +
        κ * (∑ ℓ : Link4D Nc, ‖Y ℓ - linStapledAvg (extendTreeZero X) ℓ‖ ^ 2) -
        Ef * ∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2 := by
  have hsplit : stapReading X + (Y - stapReading X) = Y := add_sub_cancel _ _
  have h0 := splitThrough_le (stapReading (E := E) (Nc := Nc) (Nf := Nf))
    (C := fineCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) hsplit
  have eC : fineCurlForm X =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2 := rfl
  have eN : linkNormSq (Y - stapReading X) = ∑ ℓ : Link4D Nc,
      ‖Y ℓ - linStapledAvg (extendTreeZero X) ℓ‖ ^ 2 := rfl
  rw [eC, eN] at h0
  have hG := fine_norm_le_curl_add_stap_add_coarse hNf X Y
  have hp := mul_le_mul_of_nonneg_left hG hEf
  linarith only [h0, hp]

/-! ## Section 3. The weld with the second difference of the regional free energy -/

set_option maxHeartbeats 1600000 in
-- The statement holds the hypotheses of the defect through the stapled average of a region at
-- three coarse fields.
/-- **THE SECOND DIFFERENCE OF THE REGIONAL FREE ENERGY AT THE TRIPLES OF A CHART, FROM BELOW
    BY THE SPLIT FORM THROUGH THE STAPLED AVERAGE.** Under the hypotheses of
    `RegChartStapDefectAt L kap` for three coarse fields `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc`
    of a chart and one exterior, with `ε = 2 r_align + (15 / 2) · 2 √m r_sf`, `kap a ε ≥ 0`,
    `c₁ = (β / 2) (1 - θ) σ`, `κ = 4 kap a ε · σ`, `Ef = fineMassErrS`, `Ec = coarseMassErrS`
    (both at the kernel coefficient `kap a ε` and the weight `a ϑ`), `364 Ef ≤ c₁`,
    `128 Ef ≤ κ`, for every number

        c ≤ splitThrough stapReading fineCurlForm linkNormSq (c₁ - 364 Ef) (κ - 128 Ef) Yc
              - (128 Ef + Ec) Σ |Yc ℓ|²

    with `-c ≤ K`, `K = 6 |a| ‖1‖ Σ |Yc ℓ|²`, and `K₁ = 2 |a| ‖1‖ Σ |Yc ℓ|`:

        2 c - 2 p (exp (K + c) cosh (K + c + 2 K₁) - 1) ≤ regFreeSecondDiff Vm V0 Vp,

    `p` the share of the chart complement at `V0` and the exterior. -/
theorem regFreeSecondDiff_ge_of_stapThrough_at_chart_triple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (kap : ℝ → ℝ → ℝ)
    (hS : RegChartStapDefectAt L kap) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ c : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 0 ≤ β → θ ≤ 1 → 8 * (a * ϑ) ≤ θ * (β / 2) →
      0 ≤ σ → σ < 1 → 0 ≤ ω → σ * (1 + ω) ≤ ω →
      0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      0 ≤ ϑ → ϑ ≤ 1 →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 ≤ ϑ / 10 ^ 13 →
      132 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ≤ 1 →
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
      0 < r_sf →
      0 ≤ kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) →
      364 * fineMassErrS
            (kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (a * ϑ) β ρ
            (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ω θ ≤
        β / 2 * (1 - θ) * σ →
      128 * fineMassErrS
            (kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (a * ϑ) β ρ
            (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ω θ ≤
        4 * kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) *
          σ →
      c ≤ splitThrough
            (stapReading (E := EuclideanSpace ℝ
          (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
              (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
            (β / 2 * (1 - θ) * σ - 364 * fineMassErrS
            (kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (a * ϑ) β ρ
            (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ω θ)
            (4 * kap a (2 * r_align +
                15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) * σ -
              128 * fineMassErrS
            (kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (a * ϑ) β ρ
            (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ω θ) Yc -
          (128 * fineMassErrS
            (kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (a * ϑ) β ρ
            (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ω θ +
            coarseMassErrS
            (kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
            (a * ϑ)
            (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))) ω) *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      -c ≤ 6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      2 * c - 2 * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V0 W_out *
          (Real.exp (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) + c) *
            Real.cosh (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) + c +
              2 * (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
                ∑ ℓ : Link4D Nc, ‖Yc ℓ‖)) - 1) ≤
        regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq a β Vm V0 Vp W_out := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ c W_bg_Λ W_out Vp Vm V0 Vc_bg Mc
    Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ
    hsϑ hρr hplaq_col halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val
    hYc_off hr_pos hκ0 hE1 hE2 hc hcK
  have ha0 : 0 ≤ a := by linarith only [ha4]
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hcβ0 : 0 ≤ 24 * β * (285 * 2 *
      (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) := by
    have h1 := mul_nonneg hβ0 hr_nn
    have h2 := mul_nonneg hβ0 hrplaq
    linarith only [h1, h2]
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = β / 2 * (1 - θ) * σ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x =
      kap a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) :=
    ⟨_, rfl⟩
  rw [← hκ] at hκ0 hE1 hE2 hc
  obtain ⟨Ef, hEf⟩ : ∃ x : ℝ, x = fineMassErrS κ (a * ϑ) β ρ
      (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
      (24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ω θ :=
    ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = coarseMassErrS κ (a * ϑ)
      (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))) ω := ⟨_, rfl⟩
  have hEf0 : 0 ≤ Ef := by
    rw [hEf]
    exact fineMassErrS_nonneg hκ0 (mul_nonneg ha0 hϑ0) hβ0 hθ1 hω0 hcβ0
  rw [← hc₁, ← hEf] at hE1
  rw [← hEf] at hE2
  rw [← hc₁, ← hEf, ← hEc] at hc
  have hpt : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
          (fun i ↦ (x_Λ i + y_Λ i) / 2) + c ≤
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
          regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2 := by
    intro x_Λ y_Λ hx hy
    have h1 := hmain hNf Λ W_bg_Λ W_out Vp Vm V0 Vc_bg Mc Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω
      hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hsϑ hρr hplaq_col halign_p halign_m
      halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val hYc_off x_Λ y_Λ hx hy
    rw [← hκ, ← hc₁, ← hEf, ← hEc] at h1
    have h2 := splitThrough_stap_sub_le hNf hEf0 hE1 hE2
      (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc
    linarith only [h1, h2, hc]
  have hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hbox := neg_log_regBox_midpoint_of_pointwise L hNf Λ W_bg_Λ W_out Vp Vm V0 hr_pos
    hr_lt c hpt
  have hMH : ∀ ℓ : Link4D Nc, frobNorm (Mc ℓ) + frobNorm (lieMat L (Yc ℓ)) ≤ 1 / 4 :=
    fun ℓ ↦ by
      rw [frobNorm_lieMat]
      have h := hMYc ℓ
      linarith only [h, hrm_le, hr_0_100]
  obtain ⟨hs1, hs2, hs3⟩ := kernel_sums_of_chart_triple L a Vp Vm V0 Vc_bg Mc
    (fun ℓ ↦ lieMat L (Yc ℓ)) hMH (fun ℓ ↦ (hVp_val ℓ).1) (fun ℓ ↦ (hVm_val ℓ).1)
    (fun ℓ ↦ (hV0_val ℓ).1)
  simp only [frobNorm_lieMat] at hs1 hs2 hs3
  have hker : ∀ U : Link4D Nf → G,
      Real.exp (-(2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            ∑ ℓ : Link4D Nc, ‖Yc ℓ‖)) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ≤
          Real.exp (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              ∑ ℓ : Link4D Nc, ‖Yc ℓ‖) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vm ≤
          Real.exp (2 * (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2))) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ^ 2 :=
    fun U ↦ by
      have h := stapledBlockKer_triple_bounds L.carrier.rep a U V0 Vp Vm hs1 hs2 hs3
      have e : 2 * (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) =
          4 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) +
            8 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by ring
      rw [e]
      exact h
  exact regFreeSecondDiff_ge_of_box_law_of_kernel_bounds L hNf Λ a β W_bg_Λ hr_pos hr_lt
    W_out Vp Vm V0 hcK hker hbox

end

end Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
