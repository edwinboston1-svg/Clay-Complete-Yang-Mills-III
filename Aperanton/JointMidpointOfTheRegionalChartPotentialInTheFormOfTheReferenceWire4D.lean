/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
/-!
# The regional chart potential at three coarse fields, in the form of the reference wire

Namespace
`Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The second statement of `kernel_joint_link_midpoint` (root 2320); `kernelTerm` and the proof
text of root 2337; `AlignedOnActive`, `regChartHalfDiff` and the proof of the joint midpoint
inequality of the regional chart potential (the root of the tag 1222mh); the chart of root
852 and the proof text of root 2132.

## What it proves

1. `wireHalfDiff`: the half difference of the matrices of the reference wire of a coarse link
   (the two fine links from the corner of its block along its direction), inverted, times
   the coarse value, at two pairs. `wireLinkErr`: the error of the second statement of
   `kernel_joint_link_midpoint` at one link.
2. `kernel_joint_region_midpoint_wire`, `threePart_joint_region_midpoint_wire`: the kernel
   terms and the three-part potential of a region at three pairs with `a / 17` times the sum
   over the active coarse links of the squares of `wireHalfDiff` in the place of `a / 32`
   times the squares of the distances of the means of the 192 paths.
3. `RegChartJointMidpointWire L`, `regChart_joint_midpoint_wire_of_peakNormaliserLaw`,
   `su2_regChart_joint_midpoint_wire`: the joint midpoint inequality of the regional chart
   potential at three coarse fields in that form, for the groups of the dimension two with
   the law of the peak and for SU(2).

## The row

The root of the tag 1222mh holds the joint midpoint inequality with the kernel's term in the
distance of the two means of all the 192 paths of a coarse link. The linear statements on
file read the reference wire: `wireAgainstLin` and `wire_against_bounds` (root 2320) give
its half difference against the coarse displacement less the sum of the fine displacements
of the two links of the wire, and `linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl` gives the
distance of the wire average to the average over the 192 paths in plaquette curls. The form
of the wire holds the plaquette curls of the ribbons in its error, at the constant
`a (216 K)² / 8` at a link: after the sum over the links it is `93312 a` times the sum of the
squares of the plaquette curls, under `β / 4` of Wilson's part when `373248 a ≤ β`.

## The constants at the values the hypotheses force

`wireLinkErr` at `ε = 10⁻⁸`, `ρ = 10⁻⁸`: its part of the second order in the half difference
is `a (216 K + 4536 ρ H)² / 8` up to `a` times `10⁻⁷` of the squares of the two-cell norms; the
part in `δ` is of the fourth order in the half difference and of the second with the factor
`ε`.

## The controls

`Hf = 0`, `vp = vm = v0`: `wireHalfDiff` is zero and `wireLinkErr` at `K = H = 0`,
`w1 = w2 = 0` is zero.

## The field it works towards

The stiffness from below of the first integrated slice (the lower half of part (d1) of the
rung theorem, the plan of the seven statements, section 3), through the midpoint law of a box
integral: on the way to the fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below
the top (the moment clause of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A`
of the end theorem, root 1594).

## The names it supplies

`wireHalfDiff`; `wireLinkErr`; `kernel_joint_region_midpoint_wire`;
`threePart_joint_region_midpoint_wire`; `RegChartJointMidpointWire`;
`regChart_joint_midpoint_wire_of_peakNormaliserLaw`; `su2_regChart_joint_midpoint_wire`.

## The domain of the statements

Those of roots 2320, 2337 and of the root of the tag 1222mh.
-/

set_option autoImplicit false

namespace Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D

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

/-! ## Section 1. The half difference of the reference wire and the error of root 2320 -/

/-- The half difference of the matrices of the reference wire of a coarse link (the two fine
    links from the corner of its block along its direction), inverted, times the coarse
    value, at two pairs (fine field, coarse value). -/
def wireHalfDiff (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (Up Um : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (vp vm : carrierRange L) :
    Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  (1 / 2 : ℝ) • (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp).1.1 -
    ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm).1.1)

/-- The error of the kernel term of one coarse link at three pairs in the form of the wire
    (the second statement of `kernel_joint_link_midpoint`, root 2320):
    `ρ = 120000 r_sf_m + 10 r_plaq`, `K` and `H` the two-cell norms of the plaquette curls and
    of the links, `w1`, `w2` the bounds of the reference wire against the coarse value. -/
def wireLinkErr (a ε ρ K H w1 w2 : ℝ) : ℝ :=
  a * ((216 * K + 4536 * ρ * H) ^ 2 / 8 + 2 * ε ^ 2 * (216 * K + 4536 * ρ * H) ^ 2 +
      3 * ε * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
        (216 * K + 4536 * ρ * H) * w1)) +
    10 * ε * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) +
    15 / 2 * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) ^ 2

/-! ## Section 2. The kernel terms of a region at three pairs, in the form of the wire -/

set_option maxHeartbeats 1600000 in
-- The statement applies the kernel term at three pairs of root 2320 at every active coarse
-- link of a region; the elaboration of that application exceeds the default limit.
/-- **THE KERNEL TERMS OF A REGION AT THREE PAIRS, IN THE FORM OF THE WIRE.** With the
    hypotheses of `kernel_joint_region_midpoint` (root 2337): the sum over all coarse links
    of the kernel term at the middle pair is at most the mean of the sums at the two outer
    pairs, less `a / 17` times the sum over the active links of the squares of the half
    differences of the reference wire against the coarse value, plus the sum over the
    active links of `wireLinkErr`. -/
theorem kernel_joint_region_midpoint_wire (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a r_sf_m r_plaq ε : ℝ} (ha : 4 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hplaq_col : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hExt_p : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Up e = V_bg e)
    (hExt_m : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Um e = V_bg e)
    (hExt_0 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → U0 e = V_bg e)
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
    (vp vm v0 : Link4D Nc → carrierRange L)
    (hin : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → vp ℓ = v0 ℓ ∧ vm ℓ = v0 ℓ)
    (hnp : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp ℓ).1.1) - 1) ≤ ε)
    (hnm : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm ℓ).1.1) - 1) ≤ ε)
    (hn0 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0 ℓ).1.1) - 1) ≤ ε)
    (w1 w2 : Link4D Nc → ℝ)
    (hw1 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp ℓ).1.1 -
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm ℓ).1.1)) ≤ w1 ℓ)
    (hw2 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp ℓ).1.1 +
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm ℓ).1.1) -
      ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * v0 ℓ).1.1) ≤ w2 ℓ) :
    ∑ ℓ : Link4D Nc, kernelTerm L a U0 ℓ (v0 ℓ) ≤
      ((∑ ℓ : Link4D Nc, kernelTerm L a Up ℓ (vp ℓ)) +
          ∑ ℓ : Link4D Nc, kernelTerm L a Um ℓ (vm ℓ)) / 2 -
        (a / 17 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            frobNorm (wireHalfDiff L Up Um ℓ (vp ℓ) (vm ℓ)) ^ 2 -
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            wireLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
              (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
              (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ)) := by
  have hact : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      kernelTerm L a U0 ℓ (v0 ℓ) ≤
        (kernelTerm L a Up ℓ (vp ℓ) + kernelTerm L a Um ℓ (vm ℓ)) / 2 -
          (a / 17 * frobNorm (wireHalfDiff L Up Um ℓ (vp ℓ) (vm ℓ)) ^ 2 -
            wireLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
              (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
              (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ)) := fun ℓ hℓ ↦ by
    have hℓ1_col : ℓ.1 ∈ regCollarBlocks Nc 1 Λ := by
      rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
      · exact subset_regCollarBlocks 1 Λ h1
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ ℓ.1, shiftSite4D ℓ.1 ℓ.2, h2,
            siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩
    have hplaq_cell : ∀ p ∈ blockPlaqFinset hNf ℓ.1,
        frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq := fun p hp ↦ by
      have hfb : fineBlock4D hNf p.1 = ℓ.1 := (Finset.mem_filter.mp hp).2
      exact hplaq_col p (hfb ▸ hℓ1_col)
    have h := (kernel_joint_link_midpoint L hd2 hlaw hNf V_bg Up Um U0 Mf Hf ha hr_sf_m_nn
      hrplaq hε0 hε8 hρ8 hV_tr1 hUp_tr1 hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
      hplaq_cell (vp ℓ) (vm ℓ) (v0 ℓ) (hnp ℓ hℓ) (hnm ℓ hℓ) (hn0 ℓ hℓ) (hw1 ℓ hℓ)
      (hw2 ℓ hℓ)).2
    unfold kernelTerm wireLinkErr wireHalfDiff
    exact h.trans_eq (by ring)
  have hall : ∀ ℓ : Link4D Nc, kernelTerm L a U0 ℓ (v0 ℓ) ≤
      (kernelTerm L a Up ℓ (vp ℓ) + kernelTerm L a Um ℓ (vm ℓ)) / 2 -
        (if ℓ ∈ regActiveCoarseLinks Nc Λ then
          a / 17 * frobNorm (wireHalfDiff L Up Um ℓ (vp ℓ) (vm ℓ)) ^ 2 -
            wireLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
              (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
              (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ)
        else 0) := fun ℓ ↦ by
    by_cases hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ
    · rw [ite_eq_left hℓ]
      exact hact ℓ hℓ
    · rw [ite_eq_right hℓ, sub_zero]
      obtain ⟨hvp, hvm⟩ := hin ℓ hℓ
      have e1 := inactive_link_terms_eq L hNf Λ V_bg Up a hExt_p ℓ hℓ (v0 ℓ)
      have e2 := inactive_link_terms_eq L hNf Λ V_bg Um a hExt_m ℓ hℓ (v0 ℓ)
      have e3 := inactive_link_terms_eq L hNf Λ V_bg U0 a hExt_0 ℓ hℓ (v0 ℓ)
      unfold kernelTerm
      rw [hvp, hvm, e1.1, e2.1, e3.1, e1.2, e2.2, e3.2]
      exact le_of_eq (by ring)
  have hs := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Link4D Nc))) ↦ hall ℓ
  refine hs.trans_eq ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-! ## Section 3. The three-part potential of a region, in the form of the wire -/

set_option maxHeartbeats 1600000 in
-- The statement adds Wilson's part of root 852 on the collar to the kernel terms of the
-- region; the elaboration of the two applications exceeds the default limit.
/-- **THE THREE-PART POTENTIAL OF A REGION AT THREE PAIRS, IN THE FORM OF THE WIRE.** With
    Wilson's action at a coupling `β ≥ 0`: minus Wilson's action plus the kernel terms at
    the middle pair is at most the mean at the outer pairs, less `β / 2` times the sum of
    the squares of the covariant plaquette curls of the half difference, less `a / 17` times
    the sum over the active links of the squares of the half differences of the reference
    wire against the coarse value, plus `96 β (285 d (120 r_sf_m) + 8 r_plaq)` times the sum
    of the squares of the half difference, plus the sum of `wireLinkErr`. -/
theorem threePart_joint_region_midpoint_wire (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a β r_sf_m r_plaq ε : ℝ} (ha : 4 ≤ a) (hβ : 0 ≤ β) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hplaq_col : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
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
    (vp vm v0 : Link4D Nc → carrierRange L)
    (hin : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → vp ℓ = v0 ℓ ∧ vm ℓ = v0 ℓ)
    (hnp : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp ℓ).1.1) - 1) ≤ ε)
    (hnm : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm ℓ).1.1) - 1) ≤ ε)
    (hn0 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2,
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0 ℓ).1.1) - 1) ≤ ε)
    (w1 w2 : Link4D Nc → ℝ)
    (hw1 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp ℓ).1.1 -
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm ℓ).1.1)) ≤ w1 ℓ)
    (hw2 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp ℓ).1.1 +
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm ℓ).1.1) -
      ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * v0 ℓ).1.1) ≤ w2 ℓ) :
    -wilsonAction4D (matrixPlaq L) β U0 + ∑ ℓ : Link4D Nc, kernelTerm L a U0 ℓ (v0 ℓ) ≤
      ((-wilsonAction4D (matrixPlaq L) β Up + ∑ ℓ : Link4D Nc, kernelTerm L a Up ℓ (vp ℓ)) +
        (-wilsonAction4D (matrixPlaq L) β Um +
          ∑ ℓ : Link4D Nc, kernelTerm L a Um ℓ (vm ℓ))) / 2 -
      β / 2 * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) -
      a / 17 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (wireHalfDiff L Up Um ℓ (vp ℓ) (vm ℓ)) ^ 2) +
      96 * β * (285 * (L.repDim : ℝ) * (120 * r_sf_m) + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        wireLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
          (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
          (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ) := by
  have hr_le : 120 * r_sf_m ≤ 1 / 1000000 := by linarith only [hρ8, hrplaq]
  have hwil := wilsonAction4D_collar_midpoint_lbrc (carrierRange L) hNf Λ V_bg Up Um U0 Mf Hf
    hβ hr_sf_m_nn hrplaq hr_le hplaq_col hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hwil' : (-wilsonAction4D (matrixPlaq L) β U0) ≤
      ((-wilsonAction4D (matrixPlaq L) β Up) + (-wilsonAction4D (matrixPlaq L) β Um)) / 2 -
        (β / 2) * (∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) +
        96 * β * (285 * (L.repDim : ℝ) * (120 * r_sf_m) + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := hwil
  have hker := kernel_joint_region_midpoint_wire L hd2 hlaw hNf Λ V_bg Up Um U0 Mf Hf ha
    hr_sf_m_nn hrplaq hε0 hε8 hρ8 hV_tr1 hUp_tr1 hH_tree hplaq_col
    (fun e he ↦ (hExt_eq e he).1) (fun e he ↦ (hExt_eq e he).2.1)
    (fun e he ↦ (hExt_eq e he).2.2.1) hMH_norm hHf_skew hUp_val hUm_val hU0_val vp vm v0 hin
    hnp hnm hn0 w1 w2 hw1 hw2
  linarith only [hwil', hker]

/-! ## Section 4. The regional chart potential at three coarse fields, in the wire form -/

/-- **THE STATEMENT IN THE FORM OF THE WIRE: THE REGIONAL CHART POTENTIAL AT THREE COARSE
    FIELDS, THE JOINT MIDPOINT INEQUALITY.** For
    a group of the dimension two whose normalisers obey the law of the peak, a sharpness
    `a ≥ 4`, a coupling `β ≥ 0`, a region `Λ`, a background small on the plaquettes of the
    collar (`2 r_plaq`) and three coarse fields `Vp`, `Vm`, `V0` aligned with the background
    on the active coarse links (`2 r_align`) and equal at the others: at two points `x`, `y`
    of the box of the half side `r_sf` the chart potential at `V0` at the midpoint is at most
    the mean of the chart potentials at `(Vp, x)` and `(Vm, y)`, less `β / 2` times the sum of
    the squares of the covariant plaquette curls of the half difference, less `a / 17` times
    the sum over the active coarse links of the squares of the half differences of the
    reference wire against the coarse value, plus
    `24 β (570 (120 r) + 8 r_plaq) - killingRatio / 384` times the squared
    norm of `x - y`, plus the errors of root 2320 at the active links, with
    `r = 2 √m r_sf`. -/
def RegChartJointMidpointWire (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G),
      4 ≤ a → 0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        1 / 10 ^ 8 →
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
          2 * r_plaq) →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align Vp →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align Vm →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align V0 →
      (∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Vp ℓ = V0 ℓ ∧ Vm ℓ = V0 ℓ) →
      ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ w1 w2 : Link4D Nc → ℝ,
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
          (((longTwoStep (regChartField L hNf Λ W_bg_Λ W_out x_Λ)
              (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * carrierOnto L (Vp ℓ)).1.1 -
            ((longTwoStep (regChartField L hNf Λ W_bg_Λ W_out y_Λ)
              (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * carrierOnto L (Vm ℓ)).1.1)) ≤ w1 ℓ) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
          (((longTwoStep (regChartField L hNf Λ W_bg_Λ W_out x_Λ)
              (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * carrierOnto L (Vp ℓ)).1.1 +
            ((longTwoStep (regChartField L hNf Λ W_bg_Λ W_out y_Λ)
              (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * carrierOnto L (Vm ℓ)).1.1) -
          ((longTwoStep (regChartField L hNf Λ W_bg_Λ W_out
              (fun i ↦ (x_Λ i + y_Λ i) / 2))
            (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * carrierOnto L (V0 ℓ)).1.1) ≤ w2 ℓ) →
        regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
            (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
            regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2 -
          β / 2 * (∑ p : Plaquette4D Nf,
            frobNorm (covPlaqCurl_lbrc
              (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
              (regChartHalfDiff L hNf Λ x_Λ y_Λ) p) ^ 2) -
          a / 17 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            frobNorm (wireHalfDiff L (regChartField L hNf Λ W_bg_Λ W_out x_Λ)
              (regChartField L hNf Λ W_bg_Λ W_out y_Λ) ℓ
              (carrierOnto L (Vp ℓ)) (carrierOnto L (Vm ℓ))) ^ 2) +
          (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) -
            killingRatio L / 384) * (∑ i, (x_Λ i - y_Λ i) ^ 2) +
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            wireLinkErr a
              (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
              (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq)
              (twoCellPlaqRms_lbrc hNf
                (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
                (regChartHalfDiff L hNf Λ x_Λ y_Λ) ℓ)
              (twoCellLinkRms_lbrc hNf (regChartHalfDiff L hNf Λ x_Λ y_Λ) ℓ)
              (w1 ℓ) (w2 ℓ)

set_option maxHeartbeats 1600000 in
-- The proof follows the regional proof of root 2132 with the three parts of the potential
-- taken at three coarse fields; its elaboration exceeds the default limit as that proof does.
/-- **THE JOINT MIDPOINT INEQUALITY OF THE REGIONAL CHART POTENTIAL IN THE FORM OF THE WIRE.**
    For a group of the dimension two whose normalisers obey the law of the peak the
    statement `RegChartJointMidpointWire` holds. -/
theorem regChart_joint_midpoint_wire_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) : RegChartJointMidpointWire L := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min (r_jac / 2) (1 / 100)
  have hr_0_pos : 0 < r_0 := lt_min (half_pos hr_jac_pos) (by norm_num)
  have hr_0_lt_chart : r_0 < haarChartRadius H hCl :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hr_jac_pos) hr_jac_le)
  have hr_0_100 : r_0 ≤ 1 / 100 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_lt_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align W_bg_Λ W_out Vp Vm V0
    ha4 hβ hrsf hrplaq hralign hrm_le hρ8 hεn8 hplaq_col halign_p halign_m halign_0 hin
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set D_Λ := regBlockFibreDim L hNf Λ
  set W_bg := patchNonTree hNf Λ W_bg_Λ W_out
  set V_bg := nonTreeBgToGroupField L W_bg
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, hemb_ext⟩ :=
    embedRegChartVec_laws L hNf Λ
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  intro x_Λ y_Λ hx_Λ hy_Λ w1 w2 hw1 hw2
  set x : Fin D → ℝ := embedRegChartVec L hNf Λ x_Λ
  set y : Fin D → ℝ := embedRegChartVec L hNf Λ y_Λ
  let mid_Λ : Fin D_Λ → ℝ := fun i ↦ (x_Λ i + y_Λ i) / 2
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
      ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
    change (∑ i : Fin D, ((x - y) i) ^ 2) = ∑ i : Fin D_Λ, ((x_Λ - y_Λ) i) ^ 2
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
  have hW_expand : ∀ (V : Link4D Nc → G) {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      stapledChartNegLogDensity L Nc Nf a β W_bg V v =
        (-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) +
          (∑ ℓ : Link4D Nc,
            kernelTerm L a (blockFibreGroupField L Nc Nf V_bg v) ℓ (carrierOnto L (V ℓ))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
    fun V {v} hv ↦ by
      unfold stapledChartNegLogDensity kernelTerm
      dsimp only
      have hlog_ker : Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg v) (fun ℓ ↦ carrierOnto L (V ℓ))) =
          ∑ ℓ : Link4D Nc,
            (stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ
                (carrierOnto L (V ℓ)) -
              Real.log (stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ)) := by
        unfold stapledBlockKer
        rw [Real.log_prod (fun ℓ _ ↦ (stapledLinkKer_pos H hH_cont a _ ℓ _).ne')]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_cont a _ ℓ).ne',
          Real.log_exp]
      have hjac_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) =
          ∑ k : Fin K, Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
            1 / 10 := by
          rw [frobNorm_chartToLie]
          exact (hslice_norm hv k).trans (hrm_le.trans (by linarith only [hr_0_100]))
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
      rw [hlog_ker, hjac_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
  have hE0 := hW_expand V0 hmid_in
  have hEp := hW_expand Vp hx
  have hEm := hW_expand Vm hy
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, hf_parseval⟩ := blockFibreFields_basic_lbrc L Nc Nf
  have hjac_sum : (∑ k : Fin K,
        (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice mid k)))))) ≤
      ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x k)))))) +
        (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 -
      (killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hm_pos : 0 < m := by
      have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
      change 0 < Module.finrank ℝ (lieTangent H hCl); omega
    let pairEqv : Fin K × Fin m ≃ Fin D :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
          have hk : p.1.1 + 1 ≤ K := p.1.2
          have hj : p.2.1 < m := p.2.2
          have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          change p.1.1 * m + p.2.1 < K * m; nlinarith⟩
        invFun := fun idx ↦
          (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
           ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
        left_inv := fun ⟨k, j⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
              Nat.div_eq_of_lt j.2, Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx ↦ by
          apply Fin.ext; dsimp only
          rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
    have hpar : (∑ i : Fin D, (x i - y i) ^ 2) =
        ∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 := by
      have hpt : ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 =
          ∑ j : Fin m, (coordBlockSlice (x - y) k j) ^ 2 :=
        fun k ↦ EuclideanSpace.real_norm_sq_eq _
      simp_rw [hpt, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp pairEqv (fun i : Fin D ↦ ((x - y) i) ^ 2)).symm
    have hdiff_le : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 ≤
        -(killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
      rw [hpar, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext j; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by ext j; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
        ((hslice_norm hy k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
      linarith
    linarith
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
  have hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1 := fun e he ↦
    extendTreeOne_mem_tree_lbrc _ he
  have hUv_tree : ∀ (v : Fin D → ℝ), ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf),
      blockFibreGroupField L Nc Nf V_bg v e = 1 := fun v e he ↦ by
    unfold blockFibreGroupField blockFibreEuclField
    rw [hV_tr1 e he, extendTreeZero_mem_tree _ he, expEucl_zero, one_mul]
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
  have hsm10 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 10 :=
    hrm_le.trans (by linarith only [hr_0_100])
  have hmidΛ_in : ∀ i, mid_Λ i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid_Λ]; linarith only [(hx_Λ i).1, (hy_Λ i).1],
     by dsimp only [mid_Λ]; linarith only [(hx_Λ i).2, (hy_Λ i).2]⟩
  have hδn0 : 0 ≤ 3 / 2 * (Real.sqrt (m : ℝ) * r_sf) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hrsf)
  have hlinkp : ∀ e : Link4D Nf, frobNorm ((Up e).1.1 - (V_bg e).1.1) ≤
      3 / 2 * (Real.sqrt (m : ℝ) * r_sf) := fun e ↦
    frobNorm_regChartField_sub_le L hNf Λ W_bg_Λ W_out hrsf hsm10 x_Λ hx_Λ e
  have hlinkm : ∀ e : Link4D Nf, frobNorm ((Um e).1.1 - (V_bg e).1.1) ≤
      3 / 2 * (Real.sqrt (m : ℝ) * r_sf) := fun e ↦
    frobNorm_regChartField_sub_le L hNf Λ W_bg_Λ W_out hrsf hsm10 y_Λ hy_Λ e
  have hlink0 : ∀ e : Link4D Nf, frobNorm ((U0 e).1.1 - (V_bg e).1.1) ≤
      3 / 2 * (Real.sqrt (m : ℝ) * r_sf) := fun e ↦ by
    have h : frobNorm
        ((blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ mid_Λ) e).1.1 -
          (V_bg e).1.1) ≤ 3 / 2 * (Real.sqrt (m : ℝ) * r_sf) :=
      frobNorm_regChartField_sub_le L hNf Λ W_bg_Λ W_out hrsf hsm10 mid_Λ hmidΛ_in e
    rw [hmid_eq] at h
    exact h
  have hnear : ∀ (VH : Link4D Nc → H),
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align) →
      ∀ (Uv : Link4D Nf → H),
      (∀ e : Link4D Nf, frobNorm ((Uv e).1.1 - (V_bg e).1.1) ≤
        3 / 2 * (Real.sqrt (m : ℝ) * r_sf)) →
      ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy Uv ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤
          2 * r_align + 15 / 2 * r_sf_m := fun VH halign Uv hUv ℓ hℓ η hη σ ↦ by
    have h1 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy Uv ℓ η σ) (VH ℓ)
    have h2 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy V_bg ℓ η σ) (VH ℓ)
    have h3 : frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤
        2 * r_align := halign ℓ hℓ η hη σ
    have h4 := frobNorm_stapledPathHolonomy_sub_le L V_bg Uv hδn0
      (fun e ↦ by rw [frobNorm_sub_rev]; exact hUv e) ℓ η σ
    have h5 := frobNorm_add_le ((VH ℓ).1.1 - (stapledPathHolonomy V_bg ℓ η σ).1.1)
      ((stapledPathHolonomy V_bg ℓ η σ).1.1 - (stapledPathHolonomy Uv ℓ η σ).1.1)
    rw [sub_add_sub_cancel] at h5
    have h6 : 15 / 2 * r_sf_m = 10 * (3 / 2 * (Real.sqrt (m : ℝ) * r_sf)) := by
      dsimp only [r_sf_m]
      ring
    linarith only [h1, h2, h3, h4, h5, h6]
  have hεn0 : 0 ≤ 2 * r_align + 15 / 2 * r_sf_m := by linarith only [hralign, hr_sf_m_nn]
  have hin' : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
      carrierOnto L (Vp ℓ) = carrierOnto L (V0 ℓ) ∧
        carrierOnto L (Vm ℓ) = carrierOnto L (V0 ℓ) := fun ℓ hℓ ↦
    ⟨congrArg (carrierOnto L) (hin ℓ hℓ).1, congrArg (carrierOnto L) (hin ℓ hℓ).2⟩
  have hU0_eq : regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2) = U0 :=
    congrArg (blockFibreGroupField L Nc Nf V_bg) hmid_eq
  rw [hU0_eq] at hw2
  have h3 := threePart_joint_region_midpoint_wire L hd2 hlaw hNf Λ V_bg Up Um U0 Mf Hf ha4 hβ
    hr_sf_m_nn hrplaq hεn0 hεn8 hρ8 hV_tr1 (hUv_tree x) hH_tree hplaq_col hExt_eq hMH_norm
    hHf_skew hUp_val hUm_val hU0_val (fun ℓ ↦ carrierOnto L (Vp ℓ))
    (fun ℓ ↦ carrierOnto L (Vm ℓ)) (fun ℓ ↦ carrierOnto L (V0 ℓ)) hin'
    (hnear (fun ℓ ↦ carrierOnto L (Vp ℓ)) halign_p Up hlinkp)
    (hnear (fun ℓ ↦ carrierOnto L (Vm ℓ)) halign_m Um hlinkm)
    (hnear (fun ℓ ↦ carrierOnto L (V0 ℓ)) halign_0 U0 hlink0) w1 w2 hw1 hw2
  beta_reduce at h3
  rw [hd2, hHf_parseval, hdiff_norm_eq] at h3
  rw [hdiff_norm_eq] at hjac_sum
  have key : stapledChartNegLogDensity L Nc Nf a β W_bg V0 mid ≤
      (stapledChartNegLogDensity L Nc Nf a β W_bg Vp x +
        stapledChartNegLogDensity L Nc Nf a β W_bg Vm y) / 2 -
      β / 2 * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) -
      a / 17 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (wireHalfDiff L Up Um ℓ (carrierOnto L (Vp ℓ))
          (carrierOnto L (Vm ℓ))) ^ 2) +
      (24 * β * (285 * 2 * (120 * r_sf_m) + 8 * r_plaq) - killingRatio L / 384) *
        (∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        wireLinkErr a (2 * r_align + 15 / 2 * r_sf_m) (120000 * r_sf_m + 10 * r_plaq)
          (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
          (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ) := by
    rw [hE0, hEp, hEm]
    linarith only [h3, hjac_sum]
  rw [← hmid_eq] at key
  exact key

/-- **SU(2).** The normalisers of SU(2) obey the law of the peak and its dimension is two: the
    joint midpoint inequality of the regional chart potential at three coarse fields in the
    form of the wire holds for SU(2). -/
theorem su2_regChart_joint_midpoint_wire :
    RegChartJointMidpointWire su2IsCompactConnectedSimpleLieGroup :=
  regChart_joint_midpoint_wire_of_peakNormaliserLaw su2IsCompactConnectedSimpleLieGroup
    (by
      change ((2 : ℕ) : ℝ) = 2
      norm_num)
    su2_peakNormaliserLaw

end

end Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D
