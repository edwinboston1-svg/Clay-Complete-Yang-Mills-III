/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
/-!
# The covariant plaquette curl and the reference wire against their linear forms near the unit

Namespace
`Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The covariant plaquette curl of root 852 (private there, opened here by name), the plain
curl `linPlaqCurl`, `wireAgainstLin` and `wire_against_bounds` (root 2320), the Frobenius
norm of the matrices of the carrier.

## What it proves

1. `frobNorm_unitary_mul_sub_one_le`, `frobNorm_unitary_inv_sub_one`, `frobNorm_conj_sub_le`:
   products and inverses of unitary matrices near the unit; conjugation by a unitary `P`
   within `δ` of the unit moves a matrix `H` by at most `2 δ |H|`.
2. `frobNorm_covOrientedCurl_sub_le`, `frobNorm_covPlaqCurl_sub_linPlaqCurl_le`: at a
   background whose links are within `ρ` of the unit the covariant curl of a field of
   matrices around a plaquette is within `6 ρ` times the sum of the norms of the field at
   the four links of the plain curl.
3. `sum_plaq_four_links_eq`: the sum over the plaquettes of the values of a function at the
   four links of the plaquette is six times its sum over the links.
4. `half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq`:
   `(1/2) Σ_p |curl H p|² - 864 ρ² Σ_e |H e|² ≤ Σ_p |covariant curl H p|²`.
5. `frobNorm_wireAgainstLin_sub_le`: `wireAgainstLin` is within
   `2 ρ |Hf (z, μ)| + 2 (2 ρ + ρc) |hc|` of the coarse displacement less the sum of the fine
   displacements of the two links of the wire, at a coarse background value within `ρc` of
   the unit.
6. `frobNorm_coarse_sub_wire_le`: in the charts of `wire_against_bounds`,
   `|Hc ℓ - (Hf (z, μ) + Hf (z + μ, μ))|` is at most the norm of the half difference of the
   wire against the coarse value plus `(48 (120 r_sf_m) + 6 ρ + 2 ρc)` times the sum of the
   three norms.

## The row

The joint midpoint inequality of the regional chart potential (the roots of the tags 1222mh
and 1222mj) holds the covariant plaquette curls of the half difference and the half
differences of the reference wires against the coarse values. The forms on file for the
Gaussian model (`blockSchurStepForm4D`, `linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl`,
`retained_curl`, `sharpNonTree_plaq_stapled_sum_le`) read the plain curl and the plain sums
of the links. Statements 4 and 6 pass from the first to the second at a background near the
unit, with errors that are small multiples of the squared norms of the displacements.

## The constants at the values the hypotheses force

With `ρ = 10⁻⁸`: `864 ρ² < 10⁻¹³`; the wire's error factor `48 (120 r_sf_m) + 6 ρ + 2 ρc`
is below `10⁻⁷` at `r_sf_m ≤ 10⁻¹³`, `ρc ≤ 10⁻⁸`.

## The controls

At `V_u = 1` the covariant curl is the plain curl (`ρ = 0`) and statement 4 reads
`(1/2) Σ |curl|² ≤ Σ |curl|²`. At `w = 1`, `V_u = 1`, `wireAgainstLin` is
`hc - Hf (z, μ) - Hf (z + μ, μ)`.

## The field it works towards

The stiffness from below of the first integrated slice in the forms of the Gaussian model
on file (the lower half of part (d1) of the rung theorem, the plan of the seven statements,
section 3): on the way to the fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs
below the top (the moment clause of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise
`h2A` of the end theorem, root 1594).

## The names it supplies

`frobNorm_unitary_mul_sub_one_le`; `frobNorm_unitary_inv_sub_one`; `frobNorm_conj_sub_le`;
`frobNorm_covOrientedCurl_sub_le`; `frobNorm_covPlaqCurl_sub_linPlaqCurl_le`;
`sum_plaq_four_links_eq`; `half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq`;
`frobNorm_wireAgainstLin_sub_le`; `frobNorm_coarse_sub_wire_le`.

## The domain of the statements

1 to 5: complex square matrices of every size and every four-dimensional periodic lattice.
6: every compact connected simple Lie group in its carrier, the charts of root 2320.
-/

set_option autoImplicit false

namespace Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D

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
open private sum_pq6_sntct sum_shiftSite4D_eq_sntct from
  Aperanton.SharpNonTreeCombesThomas4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. Unitary matrices near the unit -/

/-- A product of two unitary matrices is as near the unit as the sum of the two distances. -/
theorem frobNorm_unitary_mul_sub_one_le {d : ℕ} (A B : unitaryGroup (Fin d) ℂ) :
    frobNorm ((A * B).1 - 1) ≤ frobNorm (A.1 - 1) + frobNorm (B.1 - 1) := by
  have e : (A * B).1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1) := by
    change A.1 * B.1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1)
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [e]
  refine (frobNorm_add_le _ _).trans (le_of_eq ?_)
  rw [frobNorm_unitary_mul_right]

/-- The inverse of a unitary matrix is as near the unit as the matrix. -/
theorem frobNorm_unitary_inv_sub_one {d : ℕ} (A : unitaryGroup (Fin d) ℂ) :
    frobNorm ((A⁻¹).1 - 1) = frobNorm (A.1 - 1) := by
  have hinv : (A⁻¹).1 * A.1 = 1 :=
    congrArg (fun g : unitaryGroup (Fin d) ℂ ↦ g.1) (inv_mul_cancel A)
  have e : (A⁻¹).1 - 1 = (A⁻¹).1 * (1 - A.1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hinv]
  rw [e, frobNorm_unitary_mul_left, frobNorm_sub_rev]

/-- **CONJUGATION BY A UNITARY MATRIX NEAR THE UNIT.** For a unitary `P` within `δ` of the unit
    and any matrix `H`: `P H P⁻¹` is within `2 δ |H|` of `H`. -/
theorem frobNorm_conj_sub_le {d : ℕ} (P : unitaryGroup (Fin d) ℂ)
    (H : Matrix (Fin d) (Fin d) ℂ) {δ : ℝ} (hP : frobNorm (P.1 - 1) ≤ δ) :
    frobNorm (P.1 * H * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 - H) ≤ 2 * δ * frobNorm H := by
  have hinv : P.1 * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 = 1 :=
    congrArg (fun g : unitaryGroup (Fin d) ℂ ↦ g.1) (mul_inv_cancel P)
  have h2 : ((P.1 - 1) * H - H * (P.1 - 1)) * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 =
      P.1 * H * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 -
        H * (P.1 * (P⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
    noncomm_ring
  have e : P.1 * H * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 - H =
      ((P.1 - 1) * H - H * (P.1 - 1)) * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 := by
    rw [h2, hinv, Matrix.mul_one]
  rw [e, frobNorm_unitary_mul_right]
  have h3 := frobNorm_sub_le ((P.1 - 1) * H) (H * (P.1 - 1))
  have h4 := frobNorm_mul_le (P.1 - 1) H
  have h5 := frobNorm_mul_le H (P.1 - 1)
  have hH := frobNorm_nonneg H
  have h6 : frobNorm (P.1 - 1) * frobNorm H ≤ δ * frobNorm H :=
    mul_le_mul_of_nonneg_right hP hH
  have h7 : frobNorm H * frobNorm (P.1 - 1) ≤ frobNorm H * δ :=
    mul_le_mul_of_nonneg_left hP hH
  linarith only [h3, h4, h5, h6, h7]

/-! ## Section 2. The covariant plaquette curl against the plain curl -/

/-- **THE COVARIANT ORIENTED CURL AGAINST THE PLAIN CURL.** At a background whose links are
    within `ρ` of the unit, the covariant curl of a field of matrices around a plaquette is
    within `6 ρ` times the sum of the norms of the field at its four links of the plain
    curl. -/
theorem frobNorm_covOrientedCurl_sub_le {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ) (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {ρ : ℝ} (hV : ∀ e, frobNorm ((V_u e).1 - 1) ≤ ρ) (y : Site4D Nf) (μ ν : Fin 4) :
    frobNorm (covOrientedCurl_lbrc V_u Hf y μ ν -
        (Hf (y, μ) + Hf (shiftSite4D y μ, ν) - Hf (shiftSite4D y ν, μ) - Hf (y, ν))) ≤
      6 * ρ * (frobNorm (Hf (y, μ)) + frobNorm (Hf (shiftSite4D y μ, ν)) +
        frobNorm (Hf (shiftSite4D y ν, μ)) + frobNorm (Hf (y, ν))) := by
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans (hV (y, μ))
  have hP1 : frobNorm ((1 * V_u (y, μ) : unitaryGroup (Fin d) ℂ).1 - 1) ≤ ρ := by
    rw [one_mul]
    exact hV (y, μ)
  have hP2 : frobNorm ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) :
      unitaryGroup (Fin d) ℂ).1 - 1) ≤ 2 * ρ := by
    have h := frobNorm_unitary_mul_sub_one_le (1 * V_u (y, μ)) (V_u (shiftSite4D y μ, ν))
    linarith only [h, hP1, hV (shiftSite4D y μ, ν)]
  have hP3 : frobNorm ((1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν) *
      (V_u (shiftSite4D y ν, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1) ≤ 3 * ρ := by
    have h := frobNorm_unitary_mul_sub_one_le (1 * V_u (y, μ) * V_u (shiftSite4D y μ, ν))
      (V_u (shiftSite4D y ν, μ))⁻¹
    have h' := frobNorm_unitary_inv_sub_one (V_u (shiftSite4D y ν, μ))
    linarith only [h, h', hP2, hV (shiftSite4D y ν, μ)]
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

/-- The covariant plaquette curl against the plain plaquette curl. -/
theorem frobNorm_covPlaqCurl_sub_linPlaqCurl_le {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ) (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {ρ : ℝ} (hV : ∀ e, frobNorm ((V_u e).1 - 1) ≤ ρ) (p : Plaquette4D Nf) :
    frobNorm (covPlaqCurl_lbrc V_u Hf p - linPlaqCurl Hf p) ≤
      6 * ρ * (frobNorm (Hf (p.1, p.2.1.1)) + frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) + frobNorm (Hf (p.1, p.2.1.2))) :=
  frobNorm_covOrientedCurl_sub_le V_u Hf hV p.1 p.2.1.1 p.2.1.2

/-- The sum over the plaquettes of the values of a function of the links at the four links
    of the plaquette is six times its sum over the links. -/
theorem sum_plaq_four_links_eq {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (f : Link4D Nf → ℝ) :
    (∑ p : Plaquette4D Nf, (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) =
      6 * ∑ e : Link4D Nf, f e := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2)))
      = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          2 * ((∑ y : Site4D Nf, f (y, pq.1.1)) + (∑ y : Site4D Nf, f (y, pq.1.2))) := by
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        simp only [Finset.sum_add_distrib,
          sum_shiftSite4D_eq_sntct (fun y ↦ f (y, pq.1.2)) pq.1.1,
          sum_shiftSite4D_eq_sntct (fun y ↦ f (y, pq.1.1)) pq.1.2]
        ring
    _ = 6 * (∑ e : Link4D Nf, f e) := by
        rw [sum_pq6_sntct, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_four]
        ring

/-- **THE SUM OF THE SQUARES OF THE COVARIANT PLAQUETTE CURLS FROM BELOW.** At a background
    whose links are within `ρ` of the unit:
    `(1/2) Σ_p |curl H p|² - 864 ρ² Σ_e |H e|² ≤ Σ_p |covariant curl H p|²`. -/
theorem half_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq {d : ℕ} {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) {ρ : ℝ}
    (hV : ∀ e, frobNorm ((V_u e).1 - 1) ≤ ρ) :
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
    have h := frobNorm_covPlaqCurl_sub_linPlaqCurl_le V_u Hf hV p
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
  have h6 : (∑ p : Plaquette4D Nf, (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
        frobNorm (Hf (p.1, p.2.1.2)) ^ 2)) = 6 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
    sum_plaq_four_links_eq (fun e ↦ frobNorm (Hf e) ^ 2)
  have hs := Finset.sum_le_sum
    fun p (_ : p ∈ (Finset.univ : Finset (Plaquette4D Nf))) ↦ hpt p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h6] at hs
  linarith only [hs]

/-! ## Section 3. The reference wire against the coarse displacement -/

/-- **THE LINEAR PART OF THE WIRE AGAINST A COARSE VALUE, NEAR THE UNIT.** At a background whose
    links are within `ρ` of the unit and a coarse background value within `ρc` of the unit,
    `wireAgainstLin` is within `2 ρ |Hf (z, μ)| + 2 (2 ρ + ρc) |hc|` of the coarse
    displacement less the sum of the fine displacements of the two links. -/
theorem frobNorm_wireAgainstLin_sub_le {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ) (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (w : unitaryGroup (Fin d) ℂ) (hc : Matrix (Fin d) (Fin d) ℂ) (z : Site4D Nf) (μ : Fin 4)
    {ρ ρc : ℝ} (hV : ∀ e, frobNorm ((V_u e).1 - 1) ≤ ρ) (hw : frobNorm (w.1 - 1) ≤ ρc) :
    frobNorm (wireAgainstLin V_u Hf w hc z μ -
        (hc - (Hf (z, μ) + Hf (shiftSite4D z μ, μ)))) ≤
      2 * ρ * frobNorm (Hf (z, μ)) + 2 * (2 * ρ + ρc) * frobNorm hc := by
  have hQ2 : frobNorm (((V_u (shiftSite4D z μ, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1) ≤ ρ := by
    rw [frobNorm_unitary_inv_sub_one]
    exact hV _
  have hQ1 : frobNorm (((V_u (z, μ))⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1) ≤ ρ := by
    rw [frobNorm_unitary_inv_sub_one]
    exact hV _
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

/-- **THE COARSE DISPLACEMENT LESS THE WIRE OF THE FINE DISPLACEMENTS FROM THE HALF DIFFERENCE
    OF THE WIRE AGAINST THE COARSE VALUE.** In the charts of root 2320's `wire_against_bounds`,
    at a fine background whose links are within `ρ` of the unit and a coarse background value
    within `ρc` of the unit: the norm of `Hc ℓ - (Hf (z, μ) + Hf (z + μ, μ))` is at most the
    norm of the half difference of the matrices `(longTwoStep U z μ)⁻¹ v` at the two outer
    pairs plus `(48 (120 r_sf_m) + 6 ρ + 2 ρc)` times the sum of the three norms. -/
theorem frobNorm_coarse_sub_wire_le (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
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
    (hV : ∀ e, frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (z : Site4D Nf) (μ : Fin 4) (ℓ : Link4D Nc)
    (hw : frobNorm ((Vc_bg ℓ).1.1 - 1) ≤ ρc) :
    frobNorm (Hc ℓ - (Hf (z, μ) + Hf (shiftSite4D z μ, μ))) ≤
      frobNorm ((1 / 2 : ℝ) • (((longTwoStep Up z μ)⁻¹ * Vcp ℓ).1.1 -
          ((longTwoStep Um z μ)⁻¹ * Vcm ℓ).1.1)) +
        (48 * (120 * r_sf_m) + 6 * ρ + 2 * ρc) *
          (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) := by
  have hρ0 : 0 ≤ ρ := (frobNorm_nonneg _).trans (hV (z, μ))
  have hρc0 : 0 ≤ ρc := (frobNorm_nonneg _).trans hw
  have h1 := (wire_against_bounds L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc hr_sf_m_nn
    hr_le hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
    hVc0_val z μ ℓ).1
  have h2 := frobNorm_wireAgainstLin_sub_le (fun e ↦ (V_bg e).1) Hf (Vc_bg ℓ).1 (Hc ℓ) z μ
    hV hw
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

end

end Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
