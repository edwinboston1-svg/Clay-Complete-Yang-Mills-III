/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
/-!
# The joint midpoint inequality of the two-level regional chart potential in both coordinates

Namespace
`Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regStapledChartNegLogDensity` (root 852), the chart potential of a region at a coarse field,
on two pairs of lattices `Nf = 2 N1` and `N1 = 2 N2`; the fields `regChartField` of a regional
chart; `RegChartSplitDefect` and `split_defect_core` (root 2386);
`RegChartJointMidpointWire` (root 2368); the plain plaquette curl `linPlaqCurl`, the wire
`linLongTwoStep` and the extension by zero `extendTreeZero` of the library; the bounds
`coarse_curl_le_fine_curl_add_wire` and `fine_norm_le_curl_add_wire_add_coarse` of root 2377.

## What it proves

1. `sum_covPlaqCurl_sq_le_two_sum_linPlaqCurl_sq_add_of_region`: for a field of matrices
   that vanishes at the links of the blocks outside a region and a background within `ρ` of
   the unit at the links of the blocks of the 2-collar:
   `Σ_p |covariant curl H p|² ≤ 2 Σ_p |curl H p|² + 1728 ρ² Σ_e |H e|²`.
2. `kernelMassErr`, `kernel_defect_arith`, `RegChartKernelDefect L`,
   `regChart_kernel_defect_of_wire`: THE KERNEL PART OF A LEVEL. For the chart potential of a
   region at the coupling zero and ONE coarse field `V` (aligned with the background and
   within `ρc` of the unit on the active links), at two points `x`, `y` of the chart box,
   with `Wd` the half difference:
   `D (V, (x + y) / 2) + (a / 17) σ Σ_ℓ |wire Wd ℓ|² - 186640 a Σ_p |curl Wd p|²
     - kernelMassErr Σ |Wd|² ≤ (D (V, x) + D (V, y)) / 2`,
   `kernelMassErr = (6 a / 17) ω η² + 14 a ϑ + 161256960 a ρ²`. It follows from
   `RegChartJointMidpointWire L`; `regChart_kernel_defect_of_peakNormaliserLaw`;
   `su2_regChart_kernel_defect`: it holds for SU(2).
3. `two_level_arith`: the arithmetic of the two levels.
4. `two_level_regChart_joint_midpoint`: THE JOINT MIDPOINT INEQUALITY OF THE TWO LEVELS. Let
   `D1` be the chart potential of a region `Λ1` of the first block lattice at the sharpness
   `a1` and the coupling `β` (fine coordinates `x`, coarse field a first-block field), and
   `D2` the chart potential of a region `Λ2` of the second block lattice at the sharpness `a2`
   and the coupling zero (first-block coordinates `y`, coarse field `V2`), with `Λ1` holding
   every site whose block is in `Λ2`. For three first-block fields `V1p`, `V1m`, `V10` whose
   carrier values are the chart fields of `Λ2` at `y`, `y'` and at the midpoint:
   `D1 (V10, (x + x') / 2) + D2 (V2, (y + y') / 2) ≤
     (D1 (V1p, x) + D1 (V1m, x') + D2 (V2, y) + D2 (V2, y')) / 2
       - (κ / 8) (Σ_i (x_i - x'_i)² + Σ_j (y_j - y'_j)²)`,
   under the hypotheses of `RegChartSplitDefect` at the first level, those of
   `RegChartKernelDefect` at the second level, `r2 ≤ r1`, and for two numbers `e0`, `e1 ≥ 0`
   with `fineMassErrW + κ / 2 ≤ e0` and `coarseMassErrW + kernelMassErr + κ / 2 + 128 e0 ≤ e1`:
   `65900 e0 + 55308 (186640 a2 + 65900 e1) ≤ (β / 2) (1 - θ1) σ1`,
   `256 e0 + 144 (186640 a2 + 65900 e1) ≤ (a1 / 17) σ1`, `256 e1 ≤ (a2 / 17) σ2`.

## The row

Root 852 holds the midpoint convexity of the chart potential of one level in the fine
coordinates at a fixed coarse field; root 2386 holds its defect at three coarse fields
of a chart in the split form. The chain of layers at the second level
(`ChainConvex`, `LayerChainConditionalMeanVarianceDecay4D`) takes layers that hold the fine
and the first-block coordinates of a shell together: it asks the midpoint convexity of the
sum of the two potentials in both coordinates. Here that sum has the modulus `κ` in both.
The first-block field has no Wilson term of its own: its curl form is the one the first
level retains (`q1 ≤ 55308 q0 + 144 T1`, root 2377), and it pays the ribbons of the second
kernel (`186640 a2 q1`); its squared norm off the tree of the second level is bounded by its
curl form and the squared norm of its wire against `V2`.

## The constants at the values the hypotheses force

At `σ1 = σ2 = 99/100`, `ω1 = ω2 = 99`, `θ1 = 1/100`: `a1 ≤ β / 18664000`; the second
inequality gives `a2 ≤ a1 / 4.62e8` at most; the third `e1 ≤ 2.2748e-4 a2`. At
`a1 = β / 18664000`, `a2 = a1 / 4.7e8`, `κ = a2 / 10⁶`, the radius `2 √m r1 = 2 √m r2 = 10⁻³¹`,
`r_plaq = 10⁻²⁷`, `r_align = 10⁻²⁶`, `ϑ1 = 10⁻¹⁸`, `ρ1 = 10⁻¹⁵`, `ρc1 = 10⁻¹⁰` at the first
level and `r_plaq = 10⁻¹⁰`, `r_align = 10⁻¹⁵`, `ϑ2 = 10⁻⁷`, `ρ2 = 10⁻⁸`, `ρc2 = 10⁻⁵` at the
second: `fineMassErrW = 2.01e-8 a2`, `coarseMassErrW = 1.74e-9 a2`, `kernelMassErr = 1.43e-6 a2`,
`e0 = 5.2e-7 a2`, `e1 = 6.85e-5 a2`; the two sides of the second inequality are `0.057185 a1`
and `0.058235 a1`, of the first `1.18e-6 β` and `0.49005 β`; every hypothesis on the radii
holds (script, floating point). The modulus is `κ = a2 / 10⁶ = β / 8.8e21`; the box of the fine
coordinates has the half side `10⁻³¹ / (2 √m)`.

## The controls

`κ = 0` with `e0`, `e1` the errors of the mass kind: the statement is the sum of the two
defects with their forms dropped. Without the second level (`a2`, the kernel error and
`e1` at zero, `D2` constant) the first inequality reads `65900 e0 ≤ (β / 2) (1 - θ1) σ1` and
the second `256 e0 ≤ (a1 / 17) σ1`: the coercivity of the pair of forms of the first level
against its error of the mass kind. The constant `186640 a2` of the ribbons is what binds
`a2` to `a1 / 4.62e8`: with a second kernel that held no ribbon term the second inequality
would read `256 e0 + 144 · 65900 e1 ≤ (a1 / 17) σ1`, an inequality of the errors alone.

## The field it works towards

The hypothesis `ChainConvex` of the chain of layers for the shells of the second level (the
shield at the second level: the mean of a pickup given the second block field and the fine
outside), on the way to the moment bounds of `CoverAnnulusOrdersLayer2AHyp` (root 2371; the
second premise of the end theorem `complete_of_cold_schedule_and_annulus_orders`, root 2374)
and to the fields `hrung`, `hpos`, `hneg` of root 2215 at the rung below the top.

## The names it supplies

`sum_covPlaqCurl_sq_le_two_sum_linPlaqCurl_sq_add_of_region`; `kernelMassErr`;
`kernel_defect_arith`; `RegChartKernelDefect`; `regChart_kernel_defect_of_wire`;
`regChart_kernel_defect_of_peakNormaliserLaw`; `su2_regChart_kernel_defect`;
`two_level_arith`; `two_level_regChart_joint_midpoint`.

## The proofs

(1) The covariant curl is within `6 ρ` times four norms of the plain curl at the plaquettes
that touch the region (root 2377) and both vanish at the others. (2) The core of root
2386 at the coupling `186640 a` with `θ = 1` and the free number `cβ = 0`, for the middle
value less `(186640 a / 2)` times the covariant plaquette sum: its hypothesis is the joint
midpoint inequality of root 2368 at the coupling zero and three equal coarse fields; then
(1). (3) Products of the hypotheses with the nonnegative numbers. (4) `RegChartSplitDefect`
at the three first-block fields, whose chart values are those of the three fields of the
chart of `Λ2` (`regChart_three_fields_chart`, root 2377), with the displacement the
extension by zero of the half difference of `y`, `y'`; `RegChartKernelDefect` at `V2`; the
two bounds of root 2377; (3).
-/

set_option autoImplicit false

namespace Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D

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
open private covOrientedCurl_lbrc from
  Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The sum of the squares of the covariant plaquette curls from above -/

/-- **THE SUM OF THE SQUARES OF THE COVARIANT PLAQUETTE CURLS FROM ABOVE, FOR A FIELD THAT
    VANISHES OUTSIDE A REGION.** At a background whose links of the blocks of the 2-collar of
    the region are within `ρ` of the unit and a field of matrices that vanishes at the links
    of the blocks outside the region:
    `Σ_p |covariant curl H p|² ≤ 2 Σ_p |curl H p|² + 1728 ρ² Σ_e |H e|²`. -/
theorem sum_covPlaqCurl_sq_le_two_sum_linPlaqCurl_sq_add_of_region {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) {ρ : ℝ}
    (hV : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      frobNorm ((V_u e).1 - 1) ≤ ρ)
    (hHf_out : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Hf e = 0) :
    (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2) ≤
      2 * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Hf p) ^ 2) +
        1728 * ρ ^ 2 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  have hpt : ∀ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 ≤
        2 * frobNorm (linPlaqCurl Hf p) ^ 2 +
          288 * ρ ^ 2 * (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := by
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
      have h1 : frobNorm (covPlaqCurl_lbrc V_u Hf p) ≤
          frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p) +
            frobNorm (linPlaqCurl Hf p) := by
        have h2 := frobNorm_add_le (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p)
          (linPlaqCurl Hf p)
        rw [sub_add_cancel] at h2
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
      have hsq := sq_nonneg (frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p) -
        frobNorm (linPlaqCurl Hf p))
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
      have hcov : covPlaqCurl_lbrc V_u Hf p = 0 := by
        unfold covPlaqCurl_lbrc covOrientedCurl_lbrc
        dsimp only
        rw [e1, e2, e3, e4]
        simp
      rw [hcov, frobNorm_zero, zero_pow two_ne_zero]
      positivity
  have h6 : (∑ p : Plaquette4D Nf, (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
        frobNorm (Hf (p.1, p.2.1.2)) ^ 2)) = 6 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
    sum_plaq_four_links_eq (fun e ↦ frobNorm (Hf e) ^ 2)
  have hs := Finset.sum_le_sum
    fun p (_ : p ∈ (Finset.univ : Finset (Plaquette4D Nf))) ↦ hpt p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h6] at hs
  linarith only [hs]

/-! ## Section 2. The kernel part of the regional chart potential at one coarse field -/

/-- The error of the mass kind of the kernel part of a level: the errors of the wire at a
    sharpness `a` and `161256960 a ρ²` from the covariant plaquette curls at a background
    within `ρ` of the unit. -/
def kernelMassErr (a ρ η ϑ ω : ℝ) : ℝ :=
  6 * a / 17 * ω * η ^ 2 + 14 * a * ϑ + 161256960 * a * ρ ^ 2

/-- The arithmetic of the kernel part: the split form at the coupling `186640 a` with the
    weight `θ = 1` and no Wilson part, with `(186640 a / 2)` times the covariant plaquette
    sum taken off the middle value, is the kernel form less `93320 a` times that sum. -/
theorem kernel_defect_arith {a ρ η ϑ σ ω q Sw SH SK SP A X : ℝ}
    (h : A - 186640 * a / 2 * SP + (186640 * a / 2 * (1 - 1) * σ * q + a / 17 * σ * Sw -
        fineMassErrW a (186640 * a) ρ η 0 ϑ ω 1 * SH - coarseMassErrW a η ϑ ω * SK) ≤ X) :
    A + (a / 17 * σ * Sw - 93320 * a * SP - (6 * a / 17 * ω * η ^ 2 + 14 * a * ϑ) * SH -
        coarseMassErrW a η ϑ ω * SK) ≤ X := by
  have e : A + (a / 17 * σ * Sw - 93320 * a * SP -
        (6 * a / 17 * ω * η ^ 2 + 14 * a * ϑ) * SH - coarseMassErrW a η ϑ ω * SK) =
      A - 186640 * a / 2 * SP + (186640 * a / 2 * (1 - 1) * σ * q + a / 17 * σ * Sw -
        fineMassErrW a (186640 * a) ρ η 0 ϑ ω 1 * SH - coarseMassErrW a η ϑ ω * SK) := by
    unfold fineMassErrW
    ring
  exact (le_of_eq e).trans h

/-- **THE STATEMENT: THE KERNEL PART OF THE REGIONAL CHART POTENTIAL AT ONE COARSE FIELD.**
    For two lattices `Nf = 2 Nc`, a sharpness `a ≥ 4`, the coupling zero, weights
    `0 ≤ σ < 1`, `0 ≤ ω`, `σ (1 + ω) ≤ ω`, a region `Λ`, a fine background within `ρ` of the
    unit at the links of the blocks of the 2-collar of the region and small on the
    plaquettes of the collar, and a coarse field `V` aligned with the background on the
    active coarse links and within `ρc` of the unit there: at two points `x`, `y` of the box
    of the half side `r_sf`, with `Wd` the half difference of the embedded vectors of the
    two points, the chart potential at the midpoint, plus `(a / 17) σ` times the sum of the
    squared norms of the wire of `Wd`, less `186640 a` times the sum of the squares of the
    plain plaquette curls of `Wd`, less `kernelMassErr` times the squared norm of `Wd`, is
    at most the mean of the chart potentials at `x` and `y`. -/
def RegChartKernelDefect (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a r_sf r_plaq r_align ρ ρc ϑ σ ω : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (V : Link4D Nc → G),
      4 ≤ a → 0 ≤ σ → σ < 1 → 0 ≤ ω → σ * (1 + ω) ≤ ω →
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
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align V →
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 - 1) ≤ ρ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ρc) →
      ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V
            (fun i ↦ (x_Λ i + y_Λ i) / 2) +
          (a / 17 * σ * (∑ ℓ : Link4D Nc,
              ‖linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ))
                (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
            186640 * a * (∑ p : Plaquette4D Nf,
              ‖linPlaqCurl (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p‖ ^ 2) -
            kernelMassErr a ρ
                (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                  2 * ρc) ϑ ω *
              (∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x_Λ y_Λ w‖ ^ 2)) ≤
          (regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V x_Λ +
            regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V y_Λ) / 2

set_option maxHeartbeats 1600000 in
-- The proof instantiates the core of the split form at the three fields of a regional
-- chart, as the weld of that module does; its elaboration exceeds the default limit as that
-- weld's does.
/-- **THE KERNEL PART FROM THE JOINT MIDPOINT INEQUALITY IN THE FORM OF THE WIRE.** -/
theorem regChart_kernel_defect_of_wire (L : IsCompactConnectedSimpleLieGroup G)
    (hW : RegChartJointMidpointWire L) : RegChartKernelDefect L := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hW
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a r_sf r_plaq r_align ρ ρc ϑ σ ω W_bg_Λ W_out V
    ha4 hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ hsϑ hplaq_col
    halign hbg hcbg x_Λ y_Λ hx_Λ hy_Λ
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  obtain ⟨Mf, hMH_norm, hHf_skew, hUp_val, hUm_val, hU0_val, hHf_out, hHf_pars⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg_Λ W_out x_Λ y_Λ hx_Λ hy_Λ
  obtain ⟨Z, hZ⟩ : ∃ Z : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      ∀ ℓ, Z ℓ = 0 := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : Link4D Nc → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      ∀ ℓ, Y0 ℓ = 0 := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  have hz : (0 : ℝ) / 2 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc
      (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
      (regChartHalfDiff L hNf Λ x_Λ y_Λ) p) ^ 2) = 0 := by
    rw [zero_div, zero_mul]
  have hcore := split_defect_core L hNf Λ
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
    (regChartField L hNf Λ W_bg_Λ W_out x_Λ) (regChartField L hNf Λ W_bg_Λ W_out y_Λ)
    (regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2))
    Mf (regChartHalfDiff L hNf Λ x_Λ y_Λ)
    (fun ℓ ↦ carrierOnto L (V ℓ)) (fun ℓ ↦ carrierOnto L (V ℓ))
    (fun ℓ ↦ carrierOnto L (V ℓ)) (fun ℓ ↦ carrierOnto L (V ℓ)) Z Z
    (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Y0
    (β := 186640 * a) (θ := 1) (cβ := 0) (ρ := ρ) (ρc := ρc) (ϑ := ϑ) (σ := σ) (ω := ω)
    (ε := 2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
    (ρ' := 120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq)
    (cH := 24 * 0 * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) -
      killingRatio L / 384)
    (Δ2 := ∑ i, (x_Λ i - y_Λ i) ^ 2)
    (Fm := regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V
        (fun i ↦ (x_Λ i + y_Λ i) / 2) -
      186640 * a / 2 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc
        (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
        (regChartHalfDiff L hNf Λ x_Λ y_Λ) p) ^ 2))
    (F1 := regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V x_Λ)
    (F2 := regStapledChartNegLogDensity L hNf Λ a 0 W_bg_Λ W_out V y_Λ)
    ha4 (by linarith only [ha4]) le_rfl (by linarith only [ha4]) hσ0 hσ1 hω0 hσω hr_nn
    hϑ0 hϑ1 (by linarith only [hρ8, hrplaq])
    (by linarith only [hralign, hr_nn]) hεϑ (by linarith only [hrplaq, hr_nn]) hρ8 hρϑ hsϑ
    (regChartHalfDiff_eq_lieMat L hNf Λ x_Λ y_Λ)
    (fun ℓ ↦ by rw [hZ ℓ, hY0 ℓ, lieMat_zero])
    hMH_norm hHf_skew hUp_val hUm_val hU0_val
    (fun ℓ ↦ by
      rw [hZ ℓ, frobNorm_zero]
      linarith only [hr_nn])
    (fun ℓ ↦ ⟨by rw [hZ ℓ, add_zero, NormedSpace.exp_zero, mul_one],
      by rw [hZ ℓ, add_zero, neg_zero, NormedSpace.exp_zero, one_mul]⟩)
    (fun ℓ ↦ ⟨by rw [hZ ℓ, sub_zero, NormedSpace.exp_zero, mul_one],
      by rw [hZ ℓ, sub_zero, neg_zero, NormedSpace.exp_zero, one_mul]⟩)
    (fun ℓ ↦ ⟨by rw [hZ ℓ, NormedSpace.exp_zero, mul_one],
      by rw [hZ ℓ, neg_zero, NormedSpace.exp_zero, one_mul]⟩)
    hHf_out (fun ℓ _ ↦ hY0 ℓ) hbg hcbg
    (by
      rw [mul_zero, zero_mul]
      linarith only [killingRatio_pos L])
    (by rw [hHf_pars]; ring)
    (fun w1 w2 hw1 hw2 ↦ by
      have h := hmain hNf Λ W_bg_Λ W_out V V V (β := 0) ha4 (le_refl 0) hrsf hrplaq hralign
        hrm_le hρ8 hεn8 hplaq_col halign halign halign (fun ℓ _ ↦ ⟨rfl, rfl⟩) x_Λ y_Λ
        hx_Λ hy_Λ w1 w2 hw1 hw2
      linarith only [h, hz])
  have h2 := kernel_defect_arith hcore
  have hHfW := regChartHalfDiff_eq_lieMat L hNf Λ x_Λ y_Λ
  have hcurlX : ∀ p : Plaquette4D Nf,
      frobNorm (linPlaqCurl (regChartHalfDiff L hNf Λ x_Λ y_Λ) p) =
        ‖linPlaqCurl (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p‖ :=
    fun p ↦ by
      have e : linPlaqCurl (regChartHalfDiff L hNf Λ x_Λ y_Λ) p =
          lieMat L (linPlaqCurl
            (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p) := by
        unfold linPlaqCurl
        dsimp only
        rw [lieMat_sub, lieMat_sub, lieMat_add, hHfW, hHfW, hHfW, hHfW]
      rw [e, frobNorm_lieMat]
  have eqc : (∑ p : Plaquette4D Nf,
        frobNorm (linPlaqCurl (regChartHalfDiff L hNf Λ x_Λ y_Λ) p) ^ 2) =
      ∑ p : Plaquette4D Nf,
        ‖linPlaqCurl (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p‖ ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hcurlX p]
  have eSH : (∑ e : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ x_Λ y_Λ e) ^ 2) =
      ∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x_Λ y_Λ w‖ ^ 2 := by
    rw [← sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hHfW e, frobNorm_lieMat]
  have hup := sum_covPlaqCurl_sq_le_two_sum_linPlaqCurl_sq_add_of_region hNf Λ
    (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
    (regChartHalfDiff L hNf Λ x_Λ y_Λ) hbg hHf_out
  rw [eqc, eSH] at hup
  have eW : (∑ ℓ : Link4D Nc,
        ‖Y0 ℓ - linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ))
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) =
      ∑ ℓ : Link4D Nc,
        ‖linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ))
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [hY0 ℓ, zero_sub, norm_neg]
  have eK : (∑ ℓ : Link4D Nc, ‖Y0 ℓ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [hY0 ℓ, norm_zero, zero_pow two_ne_zero]
  rw [eW, eK] at h2
  have hp := mul_le_mul_of_nonneg_left hup (by linarith only [ha4] : (0 : ℝ) ≤ 93320 * a)
  unfold kernelMassErr
  linarith only [h2, hp]

/-- The statement of the kernel part holds for every group of the dimension two whose
    normalisers obey the law of the peak. -/
theorem regChart_kernel_defect_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) : RegChartKernelDefect L :=
  regChart_kernel_defect_of_wire L (regChart_joint_midpoint_wire_of_peakNormaliserLaw L hd2 hlaw)

/-- The statement of the kernel part holds for SU(2). -/
theorem su2_regChart_kernel_defect :
    RegChartKernelDefect su2IsCompactConnectedSimpleLieGroup :=
  regChart_kernel_defect_of_wire _ su2_regChart_joint_midpoint_wire

/-! ## Section 3. The joint midpoint inequality of the two-level chart potential -/

/-- The arithmetic of the two levels. With `q0`, `T1`, `SH0` the fine curl form, the
    distance of the first-block displacement from the fine wire and the fine squared norm,
    `q1`, `W2`, `SH1` the curl form, the squared norm of the wire and the squared norm of the
    first-block displacement: from the split form of the first level, the kernel form of the
    second level, the bound `F1` of the first-block curl form, and the two bounds `F2`, `F3`
    of the squared norms, the sum of the two middle values is at most the sum of the two
    means less `κ / 8` times the squared distances of the points. -/
theorem two_level_arith
    {A B B2 R2 E1 E1c E2 κ e0 e1 q0 T1 W2 q1 SH0 SH1 Sx Sy D1 D2 P1 P2 : ℝ}
    (hq0 : 0 ≤ q0) (hT1 : 0 ≤ T1) (hW2 : 0 ≤ W2) (hR2 : 0 ≤ R2)
    (hSH0 : 0 ≤ SH0) (hSH1 : 0 ≤ SH1)
    (he0 : E1 + κ / 2 ≤ e0) (he1 : E1c + E2 + κ / 2 + 128 * e0 ≤ e1)
    (hc0 : 0 ≤ e0) (hc1 : 0 ≤ e1)
    (hq : 65900 * e0 + 55308 * (R2 + 65900 * e1) ≤ A)
    (hT : 256 * e0 + 144 * (R2 + 65900 * e1) ≤ B) (hW : 256 * e1 ≤ B2)
    (F1 : q1 ≤ 55308 * q0 + 144 * T1)
    (F2 : SH0 ≤ 65900 * q0 + 256 * T1 + 128 * SH1)
    (F3 : SH1 ≤ 65900 * q1 + 256 * W2)
    (hx : Sx = 4 * SH0) (hy : Sy = 4 * SH1)
    (h1 : D1 + (A * q0 + B * T1 - E1 * SH0 - E1c * SH1) ≤ P1)
    (h2 : D2 + (B2 * W2 - R2 * q1 - E2 * SH1) ≤ P2) :
    D1 + D2 ≤ P1 + P2 - κ / 8 * (Sx + Sy) := by
  rw [hx, hy]
  have hc : 0 ≤ R2 + 65900 * e1 := by linarith only [hR2, hc1]
  have p1 := mul_le_mul_of_nonneg_left F2 hc0
  have p2 := mul_le_mul_of_nonneg_left F3 hc1
  have p3 := mul_le_mul_of_nonneg_left F1 hc
  have p4 := mul_le_mul_of_nonneg_right he0 hSH0
  have p5 := mul_le_mul_of_nonneg_right he1 hSH1
  have p6 := mul_le_mul_of_nonneg_right hq hq0
  have p7 := mul_le_mul_of_nonneg_right hT hT1
  have p8 := mul_le_mul_of_nonneg_right hW hW2
  linarith only [p1, p2, p3, p4, p5, p6, p7, p8, h1, h2]

set_option maxHeartbeats 3200000 in
-- Two regional statements are instantiated at the three fields of two regional charts; the
-- elaboration exceeds the default limit as the welds of those statements do.
/-- **THE JOINT MIDPOINT INEQUALITY OF THE TWO-LEVEL REGIONAL CHART POTENTIAL IN BOTH
    COORDINATES.** For three lattices `Nf = 2 N1`, `N1 = 2 N2`, a region `Λ2` of the second
    block lattice and a region `Λ1` of the first block lattice that holds every site whose
    block is in `Λ2`: let `D1` be the chart potential of `Λ1` at the sharpness `a1` and the
    coupling `β`, and `D2` the chart potential of `Λ2` at the sharpness `a2` and the
    coupling zero (the kernel part). For three first-block fields `V1p`, `V1m`, `V10` that
    are the fields of the chart of `Λ2` at `y`, `y'` and at their midpoint, equal off the
    active links of `Λ1` and aligned with the fine background, and a second block field `V2`
    aligned with the first-block background: under the hypotheses of the split form at the
    first level, those of the kernel part at the second level, and the three inequalities of
    the constants,
    `D1 (V10, (x + x') / 2) + D2 (V2, (y + y') / 2) ≤
      (D1 (V1p, x) + D1 (V1m, x') + D2 (V2, y) + D2 (V2, y')) / 2
        - (κ / 8) (Σ (x - x')² + Σ (y - y')²)`. -/
theorem two_level_regChart_joint_midpoint (L : IsCompactConnectedSimpleLieGroup G)
    (hS : RegChartSplitDefect L) (hK : RegChartKernelDefect L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
        [∀ μ, NeZero (Nf μ)]
        (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * N1 μ)
        (Λ1 : Finset (Site4D N1)) (Λ2 : Finset (Site4D N2))
        {a1 a2 β r1 r2 rp1 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ϑ1 ϑ2 σ1 σ2 ω1 ω2 θ1 κ e0 e1 : ℝ}
        (W_bg_Λ : NonTreeIn4D N1 Nf hNf Λ1 → G) (W_out : NonTreeOut4D N1 Nf hNf Λ1 → G)
        (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
        (V1p V1m V10 : Link4D N1 → G) (V2 : Link4D N2 → G)
        (x x' : Fin (regBlockFibreDim L hNf Λ1) → ℝ)
        (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ),
        (∀ z : Site4D N1, fineBlock4D hN1 z ∈ Λ2 → z ∈ Λ1) →
        4 ≤ a1 → 0 ≤ β → θ1 ≤ 1 → 93320 * a1 ≤ θ1 * (β / 2) →
        0 ≤ σ1 → σ1 < 1 → 0 ≤ ω1 → σ1 * (1 + ω1) ≤ ω1 →
        0 ≤ r1 → 0 ≤ rp1 → 0 ≤ ra1 → 0 ≤ ϑ1 → ϑ1 ≤ 1 →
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
        fineMassErrW a1 β ρ1
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 8 * rp1))
            ϑ1 ω1 θ1 + κ / 2 ≤ e0 →
        coarseMassErrW a1
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1)) + 6 * ρ1 + 2 * ρc1)
            ϑ1 ω1 +
          kernelMassErr a2 ρ2
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2)) + 6 * ρ2 + 2 * ρc2)
            ϑ2 ω2 + κ / 2 + 128 * e0 ≤ e1 →
        0 ≤ e0 → 0 ≤ e1 →
        65900 * e0 + 55308 * (186640 * a2 + 65900 * e1) ≤ β / 2 * (1 - θ1) * σ1 →
        256 * e0 + 144 * (186640 * a2 + 65900 * e1) ≤ a1 / 17 * σ1 →
        256 * e1 ≤ a2 / 17 * σ2 →
        (∀ i, x i ∈ Set.Icc (-r1) r1) → (∀ i, x' i ∈ Set.Icc (-r1) r1) →
        (∀ j, y j ∈ Set.Icc (-r2) r2) → (∀ j, y' j ∈ Set.Icc (-r2) r2) →
        regStapledChartNegLogDensity L hNf Λ1 a1 β W_bg_Λ W_out V10
              (fun i ↦ (x i + x' i) / 2) +
            regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2
              (fun j ↦ (y j + y' j) / 2) ≤
          (regStapledChartNegLogDensity L hNf Λ1 a1 β W_bg_Λ W_out V1p x +
              regStapledChartNegLogDensity L hNf Λ1 a1 β W_bg_Λ W_out V1m x' +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y +
              regStapledChartNegLogDensity L hN1 Λ2 a2 0 W1_bg_Λ W1_out V2 y') / 2 -
            κ / 8 * ((∑ i, (x i - x' i) ^ 2) + ∑ j, (y j - y' j) ^ 2) := by
  obtain ⟨rS, hrS_pos, hrS_lt, hrS_100, hSmain⟩ := hS
  obtain ⟨rK, hrK_pos, -, -, hKmain⟩ := hK
  refine ⟨min rS rK, lt_min hrS_pos hrK_pos, lt_of_le_of_lt (min_le_left _ _) hrS_lt,
    (min_le_left _ _).trans hrS_100, ?_⟩
  intro N2 N1 Nf _ _ _ hN1 hNf Λ1 Λ2 a1 a2 β r1 r2 rp1 rp2 ra1 ra2 ρ1 ρ2 ρc1 ρc2 ϑ1 ϑ2
    σ1 σ2 ω1 ω2 θ1 κ e0 e1 W_bg_Λ W_out W1_bg_Λ W1_out V1p V1m V10 V2 x x' y y'
    hΛ ha1 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hr1 hrp1 hra1 hϑ0 hϑ1 hrm1 hρ8 hεn8 hεϑ hρϑ hsϑ
    hplaq1 hal_p hal_m hal_0 heq hbg1 hcbg1 hV1p hV1m hV10
    ha2 hσ0' hσ1' hω0' hσω' hr2 hr21 hrp2 hra2 hϑ0' hϑ1' hρ8' hεn8' hεϑ' hρϑ' hsϑ'
    hplaq2 hal_2 hbg2 hcbg2 he0 he1 hc0 hc1 hq hT hW hx hx' hy hy'
  obtain ⟨M1, hM1_norm, -, hY_val, hY'_val, hY0_val, hH1_out, hH1_pars⟩ :=
    regChart_three_fields_chart L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  obtain ⟨_, -, -, -, -, -, -, hH0_pars⟩ :=
    regChart_three_fields_chart L hNf Λ1 hr1 W_bg_Λ W_out x x' hx hx'
  have hrr : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r1 :=
    mul_le_mul_of_nonneg_left hr21 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  -- the split form of the first level
  have hS1 := hSmain hNf Λ1 W_bg_Λ W_out V1p V1m V10
    (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) M1
    (extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y'))
    ha1 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hr1 hrp1 hra1 hϑ0 hϑ1
    (hrm1.trans (min_le_left _ _)) hρ8 hεn8 hεϑ hρϑ hsϑ hplaq1 hal_p hal_m hal_0 heq
    hbg1 hcbg1
    (fun ℓ ↦ by
      have h := hM1_norm ℓ
      rw [regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' ℓ, frobNorm_lieMat] at h
      linarith only [h, hrr])
    (fun ℓ ↦ by
      rw [hV1p ℓ, ← regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' ℓ]
      exact hY_val ℓ)
    (fun ℓ ↦ by
      rw [hV1m ℓ, ← regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' ℓ]
      exact hY'_val ℓ)
    (fun ℓ ↦ by
      rw [hV10 ℓ]
      exact hY0_val ℓ)
    (fun ℓ hℓ ↦ by
      have hz : fineBlock4D hN1 ℓ.1 ∉ Λ2 := fun h ↦
        hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hΛ ℓ.1 h)⟩)
      have h0 := hH1_out ℓ hz
      rw [regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' ℓ] at h0
      have hn : ‖extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y') ℓ‖ = 0 := by
        rw [← frobNorm_lieMat L (extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y') ℓ),
          h0, frobNorm_zero]
      exact norm_eq_zero.mp hn)
    x x' hx hx'
  -- the kernel form of the second level
  have hK2 := hKmain hN1 Λ2 W1_bg_Λ W1_out V2 ha2 hσ0' hσ1' hω0' hσω' hr2 hrp2 hra2
    hϑ0' hϑ1'
    ((mul_le_mul_of_nonneg_left hr21 (Real.sqrt_nonneg _)).trans
      (hrm1.trans (min_le_right _ _)))
    hρ8' hεn8' hεϑ' hρϑ' hsϑ' hplaq2 hal_2 hbg2 hcbg2 y y' hy hy'
  -- the bounds of the forms
  have hF1 := coarse_curl_le_fine_curl_add_wire hN1 hNf
    (extendTreeZero (regChartHalfDiffEucl L hNf Λ1 x x'))
    (extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y'))
  have hF2 := fine_norm_le_curl_add_wire_add_coarse hNf
    (regChartHalfDiffEucl L hNf Λ1 x x')
    (extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y'))
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : Link4D N2 → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      ∀ ℓ, Y0 ℓ = 0 := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  have hF3 := fine_norm_le_curl_add_wire_add_coarse hN1
    (regChartHalfDiffEucl L hN1 Λ2 y y') Y0
  have eW : (∑ ℓ : Link4D N2,
        ‖Y0 ℓ - linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y'))
          (dblSite4D (Nf := N1) ℓ.1) ℓ.2‖ ^ 2) =
      ∑ ℓ : Link4D N2,
        ‖linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y'))
          (dblSite4D (Nf := N1) ℓ.1) ℓ.2‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [hY0 ℓ, zero_sub, norm_neg]
  have eK : (∑ ℓ : Link4D N2, ‖Y0 ℓ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [hY0 ℓ, norm_zero, zero_pow two_ne_zero]
  rw [eW, eK] at hF3
  have eS1 := sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y')
  have eS0 := sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hNf Λ1 x x')
  rw [eS1] at hS1 hF2 hF3
  rw [eS0] at hF2
  -- the squared distances of the points
  have hx4 : (∑ i, (x i - x' i) ^ 2) =
      4 * ∑ w : NonTreeLink4D N1 Nf, ‖regChartHalfDiffEucl L hNf Λ1 x x' w‖ ^ 2 := by
    rw [← eS0]
    have hE : (∑ e : Link4D Nf,
          ‖extendTreeZero (regChartHalfDiffEucl L hNf Λ1 x x') e‖ ^ 2) =
        ∑ e : Link4D Nf, frobNorm (regChartHalfDiff L hNf Λ1 x x' e) ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [regChartHalfDiff_eq_lieMat L hNf Λ1 x x' e, frobNorm_lieMat]
    rw [hE, hH0_pars]
    ring
  have hy4 : (∑ j, (y j - y' j) ^ 2) =
      4 * ∑ w : NonTreeLink4D N2 N1, ‖regChartHalfDiffEucl L hN1 Λ2 y y' w‖ ^ 2 := by
    rw [← eS1]
    have hE : (∑ e : Link4D N1,
          ‖extendTreeZero (regChartHalfDiffEucl L hN1 Λ2 y y') e‖ ^ 2) =
        ∑ e : Link4D N1, frobNorm (regChartHalfDiff L hN1 Λ2 y y' e) ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [regChartHalfDiff_eq_lieMat L hN1 Λ2 y y' e, frobNorm_lieMat]
    rw [hE, hH1_pars]
    ring
  have hfin := two_level_arith (A := β / 2 * (1 - θ1) * σ1) (B := a1 / 17 * σ1)
    (B2 := a2 / 17 * σ2) (R2 := 186640 * a2) (κ := κ) (e0 := e0) (e1 := e1)
    (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith only [ha2])
    (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    he0 he1 hc0 hc1 hq hT hW hF1 hF2 (by linarith only [hF3]) hx4 hy4 hS1 hK2
  linarith only [hfin]

end

end Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
