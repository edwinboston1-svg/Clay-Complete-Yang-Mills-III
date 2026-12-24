/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
/-!
# The defect of the regional chart potential in the split form with the weight of the fine curl

Namespace
`Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regStapledChartNegLogDensity` (root 852), the chart potential of a region at a coarse field;
the half difference `regChartHalfDiffEucl` of the embedded vectors of two points of the chart
box; the plain plaquette curl `linPlaqCurl`, the wire `linLongTwoStep` and the extension by
zero `extendTreeZero` of the library.

## What it proves

1. `weighted_sq_sub_le_sq`: for `0 ≤ y ≤ x + e`, `0 ≤ σ < 1`, `σ (1 + ω) ≤ ω`:
   `σ y² - ω e² ≤ x²`.
2. `weighted_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region`: for a field of matrices
   that vanishes at the links of the blocks outside a region and a background within `ρ` of
   the unit at the links of the blocks of the 2-collar:
   `σ Σ_p |curl H p|² - ω 864 ρ² Σ_e |H e|² ≤ Σ_p |covariant curl H p|²`.
3. `fineMassErrW`, `coarseMassErrW`, `split_defect_arith`: the arithmetic of the split form.
4. `split_defect_core`: for fields in two charts, from the joint midpoint inequality in the
   form of the wire: the defect is at least
   `(β / 2) (1 - θ) σ Σ_p |curl Wd p|² + (a / 17) σ Σ_ℓ |Yc ℓ - wire Wd ℓ|²
     - fineMassErrW Σ |Wd|² - coarseMassErrW Σ |Yc|²`,
   `Wd` the half difference of the fine fields and `Yc` that of the coarse fields. The bound
   `cβ` of the coefficient of the squared distance of the two points (the Wilson part of the
   chart error) is a free number of the core: `cβ = 0` serves a potential with no Wilson
   part.
5. `RegChartSplitDefect L`, the statement at three coarse fields of a chart and two points of
   the chart box of a region; `regChart_split_defect_of_wire`: it follows from
   `RegChartJointMidpointWire L` (root 2368); `regChart_split_defect_of_peakNormaliserLaw`;
   `su2_regChart_split_defect`: it holds for SU(2).

## The row

Root 2377 holds the defect with the halves `σ = 1/2`, `θ = 1/2` and then with the coarse
curl form at the constant `a / 9792` through `retained_curl` (18444). Here the weights are
free: with `σ = 1 - δ`, `ω = 1 / δ - 1`, `θ = δ` the coefficient of the fine curl form is
`(β / 2) (1 - δ)²`, the coefficient of Wilson's weight up to `(1 - δ)²`, at the price
`1 / δ` in the errors of the mass kind and `186640 a ≤ δ β` in the sharpness. No statement on
the coarse curl is taken: the conclusion keeps the two forms of the split.

## The constants at the values the hypotheses force

At `δ = 1/100` (`σ = 99/100`, `ω = 99`, `θ = 1/100`): the coefficient of the fine curl form
is `0.49005 β`, of the wire `0.0582 a`; the sharpness obeys `a ≤ β / 18664000`;
`fineMassErrW = 42340 β ρ² + 34.94 a η² + 4 cβ + 14 a ϑ` with
`cβ = 24 β (68400 r + 8 r_plaq)`, `η = 5760 r + 6 ρ + 2 ρc`. At `a = β / 18664000`,
`ρ = ρc = 10⁻²⁰`, `r = 10⁻²⁴`, `r_plaq = 10⁻²⁰`, `ϑ = 10⁻¹²`: `4 cβ = 1.42e-17 β = 2.66e-10 a`,
`14 a ϑ = 1.4e-11 a`, `42340 β ρ² = 7.9e-29 a`, `34.94 a η² = 2.6e-37 a`: `fineMassErrW` is
`2.8e-10 a`, against the coercivity `min (0.49005 β / 65900) (0.0582 a / 256) = 2.27e-4 a`
of the pair of forms on the fields off the tree.

## The controls

`σ = 0`, `ω = 0`: the statement reads `Fm - (4 cβ + 14 a ϑ) Σ |Wd|² - 3 a ϑ Σ |Yc|² ≤
(F1 + F2) / 2`, the joint midpoint inequality with its errors alone. At `σ = 1/2`, `ω = 1`,
`θ = 1/2`: `fineMassErrW` is the `fineMassErr` of root 2377 and the two coefficients are
`β / 8` and `a / 34`.

## The field it works towards

The value of the stiffness of the first integrated slice on a family of smooth coarse
fields with the coefficient of the fine weight (the lower half of part (d1) of the rung
theorem, the plan of the seven statements, section 3), on the way to the fields `hrung`,
`hpos`, `hneg` of root 2215 at the rungs below the top (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`weighted_sq_sub_le_sq`; `weighted_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region`;
`fineMassErrW`; `coarseMassErrW`; `split_defect_arith`; `split_defect_core`;
`RegChartSplitDefect`; `regChart_split_defect_of_wire`;
`regChart_split_defect_of_peakNormaliserLaw`; `su2_regChart_split_defect`.

## The domain of the statements

Statements 1 to 3: real numbers and fields of matrices on any pair of lattices `Nf = 2 Nc`.
Statements 4 and 5: every compact connected simple Lie group of the library's structure
(statement 5 for SU(2) and for the groups of the dimension two with the law of the peak).
-/

set_option autoImplicit false

namespace Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D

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

/-! ## Section 1. The square of a sum with two weights -/

/-- For `0 ≤ y ≤ x + e`, `0 ≤ σ < 1` and `σ (1 + ω) ≤ ω`: `σ y² - ω e² ≤ x²`. -/
theorem weighted_sq_sub_le_sq {x y e σ ω : ℝ} (hy0 : 0 ≤ y) (h : y ≤ x + e) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hσω : σ * (1 + ω) ≤ ω) : σ * y ^ 2 - ω * e ^ 2 ≤ x ^ 2 := by
  have h1 : y ^ 2 ≤ (x + e) ^ 2 := pow_le_pow_left₀ hy0 h 2
  have h2 := mul_le_mul_of_nonneg_left h1 hσ0
  have hT : 0 ≤ (1 - σ) * (x ^ 2 + ω * e ^ 2 - σ * (x + e) ^ 2) := by
    nlinarith only [sq_nonneg ((1 - σ) * x - σ * e),
      mul_nonneg (sub_nonneg.mpr hσω) (sq_nonneg e)]
  have h3 := nonneg_of_mul_nonneg_right hT (by linarith only [hσ1])
  linarith only [h2, h3]

/-! ## Section 2. The plaquette sum of a region with two weights -/

/-- The sum of the squares of the plain plaquette curls with the weight `σ`, less
    `ω 864 ρ²` times the sum of the squares of the norms, is at most the sum of the squares
    of the covariant plaquette curls, for a field that vanishes at the links of the blocks
    outside a region and a background within `ρ` of the unit at the links of the blocks of
    the 2-collar of the region. -/
theorem weighted_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) {ρ σ ω : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hω0 : 0 ≤ ω) (hσω : σ * (1 + ω) ≤ ω)
    (hV : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      frobNorm ((V_u e).1 - 1) ≤ ρ)
    (hHf_out : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Hf e = 0) :
    σ * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Hf p) ^ 2) -
        ω * (864 * ρ ^ 2) * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 := by
  have hpt : ∀ p : Plaquette4D Nf,
      σ * frobNorm (linPlaqCurl Hf p) ^ 2 -
          ω * (144 * ρ ^ 2) * (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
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
      have he : frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p) ^ 2 ≤
          144 * ρ ^ 2 * (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := by
        linarith only [hδ2, h36]
      have hωe := mul_le_mul_of_nonneg_left he hω0
      have hy := weighted_sq_sub_le_sq (frobNorm_nonneg _) h1 hσ0 hσ1 hσω
      linarith only [hy, hωe]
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

/-! ## Section 3. The arithmetic of the split form -/

/-- The error of the mass kind of the fine displacement, with the weights. -/
def fineMassErrW (a β ρ η cβ ϑ ω θ : ℝ) : ℝ :=
  432 * β * (1 - θ) * ω * ρ ^ 2 + 6 * a / 17 * ω * η ^ 2 + 4 * cβ + 14 * a * ϑ

/-- The error of the mass kind of the coarse displacement, with the weights. -/
def coarseMassErrW (a η ϑ ω : ℝ) : ℝ := 3 * a / 17 * ω * η ^ 2 + 3 * a * ϑ

/-- The arithmetic of the split form: from the bounds of the four sums the form of the wire
    is at least `(β / 2) (1 - θ) σ` times the fine curl form plus `(a / 17) σ` times the
    squared distance of the coarse displacement from the wire of the fine one, less the
    errors of the mass kind. -/
theorem split_defect_arith {a β ρ η cβ ϑ σ ω θ SP q SH SK Sw Swg Serr Δ2 : ℝ}
    (ha : 0 ≤ a) (hβ0 : 0 ≤ β) (hθ1 : θ ≤ 1) (hθ : 93320 * a ≤ θ * (β / 2))
    (hSP0 : 0 ≤ SP)
    (hΔ : Δ2 = 4 * SH)
    (hS2 : σ * q - ω * (864 * ρ ^ 2) * SH ≤ SP)
    (hS3 : σ * Sw - ω * (η ^ 2 * (6 * SH + 3 * SK)) ≤ Swg)
    (hS4 : Serr ≤ 93320 * a * SP + 14 * a * ϑ * SH + 3 * a * ϑ * SK) :
    β / 2 * (1 - θ) * σ * q + a / 17 * σ * Sw - fineMassErrW a β ρ η cβ ϑ ω θ * SH -
        coarseMassErrW a η ϑ ω * SK ≤
      β / 2 * SP + a / 17 * Swg - cβ * Δ2 - Serr := by
  subst hΔ
  unfold fineMassErrW coarseMassErrW
  have p1 := mul_le_mul_of_nonneg_left hS2
    (mul_nonneg (by linarith only [hβ0] : (0 : ℝ) ≤ β / 2) (sub_nonneg.mpr hθ1))
  have p2 := mul_le_mul_of_nonneg_left hS3 (by linarith only [ha] : (0 : ℝ) ≤ a / 17)
  have p3 := mul_nonneg (sub_nonneg.mpr hθ) hSP0
  linarith only [p1, p2, p3, hS4]

/-! ## Section 4. The defect in the split form, for fields in two charts -/
/-- **THE DEFECT IN THE SPLIT FORM, FOR FIELDS IN TWO CHARTS.** Three fine fields
    `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` and three coarse fields `Vc_bg exp (Mc ± Hc)`,
    `Vc_bg exp Mc` of the charts of the radius `r`, with `Hf` the field of the matrices of a
    field of vectors `Wd` with no tree part that vanishes outside a region, `Hc` the field
    of the matrices of a field of vectors `Yc` that vanishes off the active coarse links, the
    fine background within `ρ` of the unit at the links of the blocks of the 2-collar and the
    coarse background within `ρc` of the unit at the active links, and weights `0 ≤ σ < 1`,
    `0 ≤ ω`, `σ (1 + ω) ≤ ω`, `θ ≤ 1` with `93320 a ≤ θ β / 2`. If three numbers `Fm`,
    `F1`, `F2` obey the joint midpoint inequality in the form of the wire at every pair of
    bounds `w1`, `w2` of the wire, with a coefficient `cH ≤ cβ` of the squared distance of
    the two points (`cβ` is the fourth argument of `fineMassErrW`), then
    `Fm + (β / 2) (1 - θ) σ Σ_p |curl Wd p|² + (a / 17) σ Σ_ℓ |Yc ℓ - wire Wd ℓ|²
      - fineMassErrW Σ |Wd|² - coarseMassErrW Σ |Yc|² ≤ (F1 + F2) / 2`. -/
theorem split_defect_core (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Vc_bg Vcp Vcm Vc0 : Link4D Nc → carrierRange L)
    (Mc Hc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Wd : NonTreeLink4D Nc Nf → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    (Yc : Link4D Nc → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    {a β r ε ρ' ρ ρc ϑ cH cβ σ ω θ : ℝ}
    (ha4 : 4 ≤ a) (hβ0 : 0 ≤ β) (hθ1 : θ ≤ 1) (hθ : 93320 * a ≤ θ * (β / 2))
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hω0 : 0 ≤ ω) (hσω : σ * (1 + ω) ≤ ω)
    (hr_nn : 0 ≤ r)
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
    (hcH : cH ≤ cβ)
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
    Fm + (β / 2 * (1 - θ) * σ *
          (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2) +
        a / 17 * σ * (∑ ℓ : Link4D Nc, ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd)
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
        fineMassErrW a β ρ (48 * (120 * r) + 6 * ρ + 2 * ρc)
            cβ ϑ ω θ *
          (∑ w : NonTreeLink4D Nc Nf, ‖Wd w‖ ^ 2) -
        coarseMassErrW a (48 * (120 * r) + 6 * ρ + 2 * ρc) ϑ ω *
          (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤ (F1 + F2) / 2 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 48 * (120 * r) + 6 * ρ + 2 * ρc := ⟨_, rfl⟩
  rw [← hη]
  have ha0 : 0 ≤ a := by linarith only [ha4]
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
      σ * frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
          Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2 -
        ω * (η ^ 2 * b ℓ ^ 2) ≤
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
    have h2 := weighted_sq_sub_le_sq (frobNorm_nonneg _) h' hσ0 hσ1 hσω
    rw [mul_pow] at h2
    exact h2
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
  have hS3 : σ * (∑ ℓ : Link4D Nc, ‖Yc ℓ - linLongTwoStep (extendTreeZero Wd)
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
      ω * (η ^ 2 * (6 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
        3 * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2))) ≤
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2 := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (σ * frobNorm (Hc ℓ - (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) +
            Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))) ^ 2 -
          ω * (η ^ 2 * b ℓ ^ 2))) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          frobNorm (wireHalfDiff L Up Um ℓ (Vcp ℓ) (Vcm ℓ)) ^ 2 :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hv ℓ hℓ
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hSw] at h1
    have p := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_b (sq_nonneg η)) hω0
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
  have hS2 : σ * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2) -
      ω * (864 * ρ ^ 2) * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2 := by
    have h := weighted_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region hNf Λ
      (fun e ↦ (V_bg e).1) Hf hσ0 hσ1 hω0 hσω hbg hHf_out
    have e : (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Hf p) ^ 2) =
        ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hcurlX p]
    rw [e] at h
    exact h
  have hSHW : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      ∑ w : NonTreeLink4D Nc Nf, ‖Wd w‖ ^ 2 := by
    rw [← sum_norm_sq_extendTreeZero Wd]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hHfW e, frobNorm_lieMat]
  have hSP0 : 0 ≤ ∑ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH0 : 0 ≤ ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have harith := split_defect_arith (ρ := ρ) (η := η)
    (cβ := cβ) (ϑ := ϑ) (σ := σ) (ω := ω) ha0 hβ0
    hθ1 hθ hSP0 hΔ hS2 hS3 hS4
  have hΔ0 : 0 ≤ Δ2 := by
    rw [hΔ]
    linarith only [hSH0]
  have hcΔ := mul_le_mul_of_nonneg_right hcH hΔ0
  rw [← hSHW]
  linarith only [hkey, harith, hcΔ]

/-! ## Section 5. The statement in the split form -/

/-- **THE STATEMENT: THE REGIONAL CHART POTENTIAL AT THREE COARSE FIELDS OF A CHART, WITH THE
    DEFECT IN THE SPLIT FORM.** For two lattices `Nf = 2 Nc`, a sharpness `a ≥ 4`, a coupling
    `β ≥ 0`, weights `0 ≤ σ < 1`, `0 ≤ ω`, `σ (1 + ω) ≤ ω`, `θ ≤ 1` with
    `93320 a ≤ θ β / 2`, a region `Λ`, a fine background within `ρ` of the unit at the links
    of the blocks of the 2-collar of the region and small on the plaquettes of the collar,
    three coarse fields `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc` of the chart of the radius
    `2 √m r_sf` with `Vc_bg` within `ρc` of the unit at the active coarse links, aligned with
    the background on the active coarse links, and `Yc = 0` off the active links: at two
    points `x`, `y` of the box of the half side `r_sf`, with `Wd` the half difference of the
    embedded vectors of the two points, the chart potential at the middle field at the
    midpoint, plus `(β / 2) (1 - θ) σ` times the sum of the squares of the plain plaquette
    curls of `Wd`, plus `(a / 17) σ` times the sum of the squared distances of `Yc` from the
    wire of `Wd`, less `fineMassErrW` times the squared norm of `Wd` and `coarseMassErrW`
    times the squared norm of `Yc`, is at most the mean of the chart potentials at the two
    outer fields at `x` and `y`. -/
def RegChartSplitDefect (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 0 ≤ β → θ ≤ 1 → 93320 * a ≤ θ * (β / 2) →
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
      ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
            (fun i ↦ (x_Λ i + y_Λ i) / 2) +
          (β / 2 * (1 - θ) * σ * (∑ p : Plaquette4D Nf,
              ‖linPlaqCurl (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p‖ ^ 2) +
            a / 17 * σ * (∑ ℓ : Link4D Nc,
              ‖Yc ℓ - linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ))
                (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
            fineMassErrW a β ρ
                (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                  2 * ρc)
                (24 * β * (285 * 2 *
                  (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq))
                ϑ ω θ *
              (∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x_Λ y_Λ w‖ ^ 2) -
            coarseMassErrW a
                (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                  2 * ρc) ϑ ω *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
            regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2

/-- **THE DEFECT IN THE SPLIT FORM FROM THE JOINT MIDPOINT INEQUALITY IN THE FORM OF THE
    WIRE.** -/
theorem regChart_split_defect_of_wire (L : IsCompactConnectedSimpleLieGroup G)
    (hW : RegChartJointMidpointWire L) : RegChartSplitDefect L := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hW
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ W_bg_Λ W_out Vp Vm V0 Vc_bg
    Mc Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ
    hρϑ hsϑ hplaq_col halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val
    hYc_off x_Λ y_Λ hx_Λ hy_Λ
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  obtain ⟨Mf, hMH_norm, hHf_skew, hUp_val, hUm_val, hU0_val, hHf_out, hHf_pars⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg_Λ W_out x_Λ y_Λ hx_Λ hy_Λ
  exact split_defect_core L hNf Λ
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
    (cβ := 24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq))
    (Δ2 := ∑ i, (x_Λ i - y_Λ i) ^ 2)
    ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hr_nn hϑ0 hϑ1 (by linarith only [hρ8, hrplaq])
    (by linarith only [hralign, hr_nn]) hεϑ (by linarith only [hrplaq, hr_nn]) hρ8 hρϑ hsϑ
    (regChartHalfDiff_eq_lieMat L hNf Λ x_Λ y_Λ) (fun _ ↦ rfl)
    hMH_norm hHf_skew hUp_val hUm_val hU0_val
    (fun ℓ ↦ by
      have h := hMYc ℓ
      rw [← frobNorm_lieMat L (Yc ℓ)] at h
      exact h)
    hVp_val hVm_val hV0_val hHf_out hYc_off hbg hcbg
    (by linarith only [killingRatio_pos L])
    (by rw [hHf_pars]; ring)
    (fun w1 w2 hw1 hw2 ↦ hmain hNf Λ W_bg_Λ W_out Vp Vm V0 ha4 hβ0 hrsf hrplaq hralign
      hrm_le hρ8 hεn8 hplaq_col halign_p halign_m halign_0 hin x_Λ y_Λ hx_Λ hy_Λ w1 w2
      hw1 hw2)

/-- The statement holds for every group of the dimension two whose normalisers obey the law
    of the peak. -/
theorem regChart_split_defect_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) : RegChartSplitDefect L :=
  regChart_split_defect_of_wire L (regChart_joint_midpoint_wire_of_peakNormaliserLaw L hd2 hlaw)

/-- The statement holds for SU(2). -/
theorem su2_regChart_split_defect :
    RegChartSplitDefect su2IsCompactConnectedSimpleLieGroup :=
  regChart_split_defect_of_wire _ su2_regChart_joint_midpoint_wire

end

end Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
