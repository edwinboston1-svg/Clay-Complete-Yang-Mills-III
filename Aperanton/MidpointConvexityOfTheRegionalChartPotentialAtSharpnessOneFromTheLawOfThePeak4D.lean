/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
import Aperanton.NormaliserOfSU2AtTheChartFieldInClosedFormAndThePairsOfThePathsAsTracesOfWords4D
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
import Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.SU2StapledNormalizer4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D
import Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# Midpoint convexity of the regional chart potential at a sharpness of the order one

Namespace
`Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regStapledChartNegLogDensity`, `regCollarBlocks`, `regActiveCoarseLinks` and the statements
of root 852 on the ribbons, the wires, the link action, the Wilson part and the coercivity of
a region (private there, opened here by name); `stapledLinkAct`, `stapledLinkNorm` and
`stapledPathHolonomy` of the stapled block step; `peak` of root 1520 and `su2CharRatio1` of
the Bessel enclosure; `pathPairMean`, `rangePathRadius` and `su2_log_stapledLinkNorm_range` of
root 2109; `frobNorm_stapledPathHolonomy_sub_le` of root 1052 and
`frobNorm_regChartField_sub_le`, `frobNorm_inv_mul_sub_one` of root 2121.

## What it proves

1. `peak_le_tangent`, `peak_add_le`, `mul_peakSlope_le`, `half_le_charRatio`: `peak` lies under
   its tangents and is midpoint concave; `a` times its slope at `a ρ` is at most `4 / ρ`; the
   character ratio at `2 t` is at least `1 / 2` from `t = 2` on.
2. `kernel_scalar_midpoint`, `kernel_matrix_midpoint`: THE KERNEL TERM OF A LINK AS ONE TERM.
   With `Q` the mean of the 192 path matrices of a coarse link against the link, the link
   action is `a Re tr Q` and, under the law of the peak, the logarithm of the normaliser is
   `2 a ρ - peak (a ρ)` with `ρ = |Q| / sqrt 2` (`halfRad`). For three matrices `A`, `B`, `Q₀`
   within `ε ≤ 1/10` of the unit, of the dimension two, and `a ≥ 4`: the term
   `a (2 ρ - Re tr) - peak (a ρ)` at `Q₀` is at most its mean at `A` and `B`, less
   `(a / 32) |A - B|²`, plus `a ε² b² + 3 a ε δ + 5 (e₃ + ε δ + δ²)`, where `δ` bounds
   `|(A + B) / 2 - Q₀|`, `2 ε b` the difference of the real traces and `e₃` the midpoint
   defect of the real traces. The second order of the sharpness does not occur.
3. `pathMeanMat`, `stapledLinkAct_eq_trace_pathMeanMat`, `pathPairMean_eq_frobNorm_sq`,
   `rangePathRadius_eq_halfRad`, `kernel_term_eq`: the link action, the pair mean and the
   radius of the paths as the trace and the norm of the mean of the path matrices.
   `PeakNormaliserLaw`: the closed form of the normaliser as a statement on a group;
   `su2_peakNormaliserLaw`: it holds for SU(2).
4. `wire_tuple`, `kernel_active_link_midpoint`: THE KERNEL TERM OF AN ACTIVE COARSE LINK ON
   THE LATTICE. On the regional chart, at a sharpness `a ≥ 4`, with the paths of the link
   within `ε ≤ 10⁻⁸` of the link at the three fine fields and `ρ = 120000 r_sf_m + 10 r_plaq`
   at most `10⁻⁸`: minus the link action plus the logarithm of the normaliser at the middle
   field is at most the mean at the outer fields, less `a / 10⁹` times the squares of the eight
   wire curls, plus `a (K² / 40 + (259251 ε + 272001 r + 1500 r_align + ρ / 10⁷) H²)`.
   `inactive_link_terms_eq`, `kernel_inactive_arith`: the same bound at a link that is not
   active.
5. `SharpChartConvexity`, `sharpChartConvexity_of_peakNormaliserLaw`: MIDPOINT CONVEXITY AT A
   SHARPNESS OF THE ORDER ONE. For a group of the dimension two with the law of the peak, the
   chart potential of the stapled block step of a region is midpoint convex with the modulus
   `kappaSharpChart L a_ker β = (a_ker β / 8) / (2·10⁸) + killingRatio L / 48`, at every
   `0 < a_ker ≤ 1` with `a_ker β ≥ 4`, on the box with
   `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10¹⁸`, the background small on the plaquettes
   of the collar and aligned on the active coarse links.
   `su2_sharpChartConvexity`: SU(2).

## The numbers at the values the hypotheses force (SU(2), `m = 3`)

Root 852: `a_ker ≤ 2.5·10⁻¹⁸`, half side `r_sf ≤ 5.6·10⁻³³`, modulus `4.9·10⁻²¹ β`; the box
holds one standard deviation of the convex bound (`κ r_sf² ≥ 1`) from `β = 6.5·10⁸⁴` on.
This module at `a_ker = 1`: half side `r_sf ≤ 2.9·10⁻¹⁹`, modulus `β / (1.6·10⁹)`, and
`κ r_sf² ≥ 1` from `β = 1.9·10⁴⁶` on. The numbers 216 of the ribbons, `100 · 1088 · 2 · 120`
of the link action and the cap `10¹⁸` set these sizes; the window of the sharpness does not.

## The fields it works towards

The hypotheses `a_ker ≤ 1 / (10 ^ 17 * d ^ 2)` and
`2 sqrt m r_sf + r_plaq + r_align ≤ sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * d)` of
`puncturedChart_flatChainConvex` (root 1988), which the statements of roots 2103 to 2127 on
the classical points and the frames of a clean ring group carry, and through them `hchart` of
root 2066 and the step from a rung on of `coldSequence_of_anyPowers_then_threeHalves` (root
2096): `SharpChartConvexity` is the statement that takes their place.

## Domain of the theorems

(1), (2): reals and square complex matrices of the dimension two. (3) to (5): compact
connected simple Lie groups of the dimension two with `PeakNormaliserLaw` (SU(2): root 2109);
regions of coarse blocks of any shape; `0 < a_ker ≤ 1`, `a_ker β ≥ 4`.
-/

set_option autoImplicit false

namespace Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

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

/-! ## Section 1. The function `peak` lies under its tangents -/

/-- The slope of `peak` at `x`: two, less twice the mean of half the character of SU(2) at
    the sharpness `2 x`. -/
def peakSlope (x : ℝ) : ℝ := 2 - 2 * su2CharRatio1 (2 * x)

/-- The slope of `peak` is not negative. -/
theorem peakSlope_nonneg (x : ℝ) : 0 ≤ peakSlope x := by
  have h := (su2WeylI0_pos_and_ratio_lt_one (2 * x)).2.2
  unfold peakSlope
  linarith

/-- The slope of `peak` does not grow. -/
theorem peakSlope_antitone {x y : ℝ} (h : x ≤ y) : peakSlope y ≤ peakSlope x := by
  have hm := su2CharRatio1_mono (show 2 * x ≤ 2 * y by linarith)
  unfold peakSlope
  linarith

/-- The tangent of `peak` at `x`, less `peak`. -/
def peakGap (x z : ℝ) : ℝ :=
  SU2StapledNormalizer4D.peak x + peakSlope x * (z - x) - SU2StapledNormalizer4D.peak z

/-- The derivative of the tangent of `peak` at `x` less `peak`. -/
theorem hasDerivAt_peakGap (x z : ℝ) :
    HasDerivAt (peakGap x) (peakSlope x - peakSlope z) z := by
  have h1 : HasDerivAt
      (fun y : ℝ ↦ SU2StapledNormalizer4D.peak x + peakSlope x * (y - x)) (peakSlope x) z := by
    have h := (((hasDerivAt_id' z).sub_const x).const_mul (peakSlope x)).const_add
      (SU2StapledNormalizer4D.peak x)
    exact h.congr_deriv (by ring)
  exact h1.sub (SU2StapledNormalizer4D.peak_deriv z)

/-- **`peak` LIES UNDER ITS TANGENTS.** For every `x` and `y`:
    `peak y ≤ peak x + peakSlope x * (y - x)`. -/
theorem peak_le_tangent (x y : ℝ) :
    SU2StapledNormalizer4D.peak y ≤
      SU2StapledNormalizer4D.peak x + peakSlope x * (y - x) := by
  have hx0 : peakGap x x = 0 := by
    unfold peakGap
    ring
  have hgoal : 0 ≤ peakGap x y := by
    rcases le_total x y with hxy | hyx
    · have hmono : MonotoneOn (peakGap x) (Set.Ici x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici x)
        · exact fun z _ ↦ (hasDerivAt_peakGap x z).continuousAt.continuousWithinAt
        · exact fun z _ ↦ (hasDerivAt_peakGap x z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Ici, Set.mem_Ioi] at hz
          rw [(hasDerivAt_peakGap x z).deriv]
          linarith [peakSlope_antitone hz.le]
      have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxy) hxy
      rwa [hx0] at h
    · have hanti : AntitoneOn (peakGap x) (Set.Iic x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic x)
        · exact fun z _ ↦ (hasDerivAt_peakGap x z).continuousAt.continuousWithinAt
        · exact fun z _ ↦ (hasDerivAt_peakGap x z).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Iic, Set.mem_Iio] at hz
          rw [(hasDerivAt_peakGap x z).deriv]
          linarith [peakSlope_antitone hz.le]
      have h := hanti (Set.mem_Iic.mpr hyx) (Set.mem_Iic.mpr le_rfl) hyx
      rwa [hx0] at h
  unfold peakGap at hgoal
  linarith

/-- `peak` is midpoint concave: `peak x + peak y ≤ 2 peak ((x + y) / 2)`. -/
theorem peak_add_le (x y : ℝ) :
    SU2StapledNormalizer4D.peak x + SU2StapledNormalizer4D.peak y ≤
      2 * SU2StapledNormalizer4D.peak ((x + y) / 2) := by
  have h1 := peak_le_tangent ((x + y) / 2) x
  have h2 := peak_le_tangent ((x + y) / 2) y
  have e : peakSlope ((x + y) / 2) * (x - (x + y) / 2) +
      peakSlope ((x + y) / 2) * (y - (x + y) / 2) = 0 := by ring
  linarith

/-- The sharpness times the slope of `peak` at the sharpness times a radius is at most four
    over the radius. -/
theorem mul_peakSlope_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    a * peakSlope (a * ρ) ≤ 4 / ρ := by
  have ht : 0 < a * ρ := mul_pos ha hρ
  have hR := (su2CharRatio1_two_sided_bounds (show 0 < 2 * (a * ρ) by linarith)).1
  have hR1 := (su2WeylI0_pos_and_ratio_lt_one (2 * (a * ρ))).2.2
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 4 + 2 * (a * ρ))] at hR
  rw [le_div_iff₀ hρ]
  unfold peakSlope
  have e : a * (2 - 2 * su2CharRatio1 (2 * (a * ρ))) * ρ =
      2 * (a * ρ) - su2CharRatio1 (2 * (a * ρ)) * (2 * (a * ρ)) := by ring
  have e2 : su2CharRatio1 (2 * (a * ρ)) * (4 + 2 * (a * ρ)) =
      4 * su2CharRatio1 (2 * (a * ρ)) +
        su2CharRatio1 (2 * (a * ρ)) * (2 * (a * ρ)) := by ring
  rw [e]
  rw [e2] at hR
  linarith

/-- The mean of half the character of SU(2) at a sharpness `2 t` with `t ≥ 2` is at least
    one half. -/
theorem half_le_charRatio {t : ℝ} (ht : 2 ≤ t) : 1 / 2 ≤ su2CharRatio1 (2 * t) := by
  have hR := (su2CharRatio1_two_sided_bounds (show 0 < 2 * t by linarith)).1
  have hpos : (0 : ℝ) < 4 + 2 * t := by linarith
  rw [div_lt_iff₀ hpos] at hR
  by_contra hcon
  have hlt : su2CharRatio1 (2 * t) < 1 / 2 := not_le.mp hcon
  have h := mul_lt_mul_of_pos_right hlt hpos
  linarith

/-! ## Section 2. The midpoint of the kernel term of a coarse link, in numbers -/

/-- The radius of a half sum from below: from the inner product of the third vector with the
    half sum, `2 (ρC - ρ0) - tD ≥ - 3 ε δ`. -/
theorem radius_ge_of_inner {ρC ρ0 tD ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hδ : 0 ≤ δ)
    (h01 : |ρ0 - 1| ≤ ε) (hcs : 2 * ρ0 ^ 2 + (tD - ε * δ) ≤ 2 * ρC * ρ0)
    (htD : |tD| ≤ 3 / 2 * δ) : -(3 * (ε * δ)) ≤ 2 * (ρC - ρ0) - tD := by
  have hρ0_lo : 9 / 10 ≤ ρ0 := by linarith only [(abs_le.mp h01).1, hε]
  have hεδ : 0 ≤ ε * δ := mul_nonneg hε0 hδ
  have h1 : |tD * (1 - ρ0)| ≤ 3 / 2 * δ * ε := by
    rw [abs_mul]
    have h2 : |1 - ρ0| ≤ ε := by
      rw [abs_sub_comm]
      exact h01
    exact mul_le_mul htD h2 (abs_nonneg _) (by linarith only [hδ])
  have h3 := (abs_le.mp h1).1
  have h4 : 0 ≤ (ε * δ) * (3 * ρ0 - 27 / 10) :=
    mul_nonneg hεδ (by linarith only [hρ0_lo])
  have hX : 0 ≤ ρ0 * (2 * (ρC - ρ0) - tD + 3 * (ε * δ)) := by
    have e : ρ0 * (2 * (ρC - ρ0) - tD + 3 * (ε * δ)) =
        (2 * ρC * ρ0 - 2 * ρ0 ^ 2 - (tD - ε * δ)) + tD * (1 - ρ0) +
          (ε * δ) * (3 * ρ0 - 27 / 10) + 17 / 10 * (ε * δ) := by ring
    rw [e]
    linarith only [hcs, h3, h4, hεδ]
  rcases lt_or_ge (2 * (ρC - ρ0) - tD + 3 * (ε * δ)) 0 with hlt | hge
  · exact absurd hX (not_le.mpr
      (mul_neg_of_pos_of_neg (by linarith only [hρ0_lo]) hlt))
  · linarith only [hge]

/-- The radius of a half sum from above: from its square,
    `ρC - ρ0 ≤ e3 + ε δ + δ²`. -/
theorem radius_le_of_sq {ρC ρ0 tD ε δ e3 : ℝ} (hε0 : 0 ≤ ε) (hδ : 0 ≤ δ) (he3 : 0 ≤ e3)
    (hρ0 : 1 / 2 ≤ ρ0)
    (hup : 2 * ρC ^ 2 ≤ 2 * ρ0 ^ 2 + 2 * (tD + ε * δ) + δ ^ 2) (htDup : tD ≤ e3) :
    ρC - ρ0 ≤ e3 + ε * δ + δ ^ 2 := by
  have hεδ : 0 ≤ ε * δ := mul_nonneg hε0 hδ
  have hE0 : 0 ≤ e3 + ε * δ + δ ^ 2 := add_nonneg (add_nonneg he3 hεδ) (sq_nonneg δ)
  have h1 : 0 ≤ (e3 + ε * δ + δ ^ 2) * (ρ0 - 1 / 2) :=
    mul_nonneg hE0 (by linarith only [hρ0])
  have hsq : ρC ^ 2 ≤ (ρ0 + (e3 + ε * δ + δ ^ 2)) ^ 2 := by
    have e : (ρ0 + (e3 + ε * δ + δ ^ 2)) ^ 2 =
        ρ0 ^ 2 + 2 * ((e3 + ε * δ + δ ^ 2) * (ρ0 - 1 / 2)) + (e3 + ε * δ + δ ^ 2) +
          (e3 + ε * δ + δ ^ 2) ^ 2 := by ring
    rw [e]
    linarith only [hup, htDup, h1, sq_nonneg (e3 + ε * δ + δ ^ 2), sq_nonneg δ]
  have h2 := (abs_le_of_sq_le_sq' hsq (by linarith only [hρ0, hE0])).2
  linarith only [h2]

/-- The midpoint defect of the radius of two vectors of radii between one half and one:
    `nΔ² / 8 - τ² / 4 ≤ ρA + ρB - 2 ρC`, `τ` a bound of the difference of the squares of the
    two radii. -/
theorem radius_midpoint_defect {ρA ρB ρC nΔ τ : ℝ} (hA : 1 / 2 ≤ ρA) (hB : 1 / 2 ≤ ρB)
    (hAle : ρA ≤ 1) (hBle : ρB ≤ 1) (hCle : ρC ≤ 1)
    (hpar : ρA ^ 2 + ρB ^ 2 = 2 * ρC ^ 2 + nΔ ^ 2 / 4) (htri : 2 * ρC ≤ ρA + ρB)
    (hrad : |ρA ^ 2 - ρB ^ 2| ≤ τ) :
    nΔ ^ 2 / 8 - τ ^ 2 / 4 ≤ ρA + ρB - 2 * ρC := by
  have hg0 : 0 ≤ ρA + ρB - 2 * ρC := by linarith only [htri]
  have hdiff : |ρA - ρB| ≤ τ := by
    have h1 : |ρA - ρB| * (ρA + ρB) = |ρA ^ 2 - ρB ^ 2| := by
      rw [show ρA ^ 2 - ρB ^ 2 = (ρA - ρB) * (ρA + ρB) by ring, abs_mul,
        abs_of_nonneg (by linarith only [hA, hB] : 0 ≤ ρA + ρB)]
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [hA, hB] : (1 : ℝ) ≤ ρA + ρB)
      (abs_nonneg (ρA - ρB))
    linarith only [h1, h2, hrad]
  have hdiff2 : (ρA - ρB) ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs (ρA - ρB)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h1 : (ρA + ρB - 2 * ρC) * (ρA + ρB + 2 * ρC) = nΔ ^ 2 / 2 - (ρA - ρB) ^ 2 := by
    linear_combination 2 * hpar
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith only [hAle, hBle, hCle] : ρA + ρB + 2 * ρC ≤ 4) hg0
  linarith only [h1, h2, hdiff2]

/-- The mean of `peak` at two radii against `peak` at a third: if the mean of the two radii
    exceeds the third by at most `g / 2 + E`, the mean of `peak` exceeds `peak` at the third
    by at most `a g / 2 + 5 E`. -/
theorem peak_mean_le {a ρA ρB ρ0 g E : ℝ} (ha : 4 ≤ a) (hρ0 : 9 / 10 ≤ ρ0) (hg : 0 ≤ g)
    (hE : 0 ≤ E) (hs : (ρA + ρB) / 2 - ρ0 ≤ g / 2 + E) :
    (SU2StapledNormalizer4D.peak (a * ρA) + SU2StapledNormalizer4D.peak (a * ρB)) / 2 ≤
      SU2StapledNormalizer4D.peak (a * ρ0) + a / 2 * g + 5 * E := by
  have ha0 : 0 < a := by linarith only [ha]
  have hρ0_pos : 0 < ρ0 := by linarith only [hρ0]
  have hπ0 := peakSlope_nonneg (a * ρ0)
  have hπa : a * peakSlope (a * ρ0) ≤ 5 := by
    have h1 := mul_peakSlope_le ha0 hρ0_pos
    have h2 : 4 / ρ0 ≤ 5 := by
      rw [div_le_iff₀ hρ0_pos]
      linarith only [hρ0]
    linarith only [h1, h2]
  have hπ1 : peakSlope (a * ρ0) ≤ 1 := by
    have h0 := mul_nonneg (by linarith only [ha] : (0 : ℝ) ≤ a - 4)
      (by linarith only [hρ0] : (0 : ℝ) ≤ ρ0 - 9 / 10)
    have h1 : (2 : ℝ) ≤ a * ρ0 := by nlinarith only [h0, ha, hρ0]
    have h2 := half_le_charRatio h1
    unfold peakSlope
    linarith only [h2]
  have hmid := peak_add_le (a * ρA) (a * ρB)
  have htan := peak_le_tangent (a * ρ0) ((a * ρA + a * ρB) / 2)
  have hs' : (a * ρA + a * ρB) / 2 - a * ρ0 ≤ a * (g / 2 + E) := by
    have h := mul_le_mul_of_nonneg_left hs ha0.le
    linarith only [h]
  have h1 := mul_le_mul_of_nonneg_left hs' hπ0
  have h2 : peakSlope (a * ρ0) * (a * (g / 2)) ≤ 1 * (a * (g / 2)) :=
    mul_le_mul_of_nonneg_right hπ1 (mul_nonneg ha0.le (by linarith only [hg]))
  have h3 : a * peakSlope (a * ρ0) * E ≤ 5 * E := mul_le_mul_of_nonneg_right hπa hE
  have e : peakSlope (a * ρ0) * (a * (g / 2 + E)) =
      peakSlope (a * ρ0) * (a * (g / 2)) + a * peakSlope (a * ρ0) * E := by ring
  linarith only [hmid, htan, h1, h2, h3, e]

/-- The square of a bound of the change of the radius. -/
theorem sq_radial_bound_le {τ tΔ nΔ ε b : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ tΔ + nΔ * ε)
    (htΔ : tΔ ≤ 2 * ε * b) :
    τ ^ 2 ≤ 8 * ε ^ 2 * b ^ 2 + 2 * ε ^ 2 * nΔ ^ 2 := by
  have h1 : τ ≤ 2 * ε * b + nΔ * ε := by linarith only [hτ, htΔ]
  have h2 : τ ^ 2 ≤ (2 * ε * b + nΔ * ε) ^ 2 := pow_le_pow_left₀ hτ0 h1 2
  have e : 8 * ε ^ 2 * b ^ 2 + 2 * ε ^ 2 * nΔ ^ 2 - (2 * ε * b + nΔ * ε) ^ 2 =
      (2 * ε * b - nΔ * ε) ^ 2 := by ring
  linarith only [h2, e, sq_nonneg (2 * ε * b - nΔ * ε)]

/-- **THE MIDPOINT OF THE KERNEL TERM, IN NUMBERS.** For radii `ρA`, `ρB`, `ρC`, `ρ0` within
    `ε ≤ 1 / 10` of one that satisfy the relations of the norms of two vectors, their half sum
    and a third vector, and traces `tA`, `tB`, `t0`: the term `a (2 ρ - t) - peak (a ρ)` at
    the third is at most the mean of the terms at the two, less `a / 32` times the square of
    the distance of the two, plus `a ε² b² + 3 a ε δ + 5 (e3 + ε δ + δ²)`. -/
theorem kernel_scalar_midpoint {a ρA ρB ρC ρ0 nΔ δ tA tB t0 ε b e3 : ℝ}
    (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hδ : 0 ≤ δ) (he3 : 0 ≤ e3)
    (hnΔ : 0 ≤ nΔ)
    (hA1 : |ρA - 1| ≤ ε) (hB1 : |ρB - 1| ≤ ε) (h01 : |ρ0 - 1| ≤ ε)
    (hAle : ρA ≤ 1) (hBle : ρB ≤ 1) (hCle : ρC ≤ 1)
    (hpar : ρA ^ 2 + ρB ^ 2 = 2 * ρC ^ 2 + nΔ ^ 2 / 4)
    (htri : 2 * ρC ≤ ρA + ρB)
    (hcs : 2 * ρ0 ^ 2 + (((tA + tB) / 2 - t0) - ε * δ) ≤ 2 * ρC * ρ0)
    (hup : 2 * ρC ^ 2 ≤ 2 * ρ0 ^ 2 + 2 * (((tA + tB) / 2 - t0) + ε * δ) + δ ^ 2)
    (hrad : |ρA ^ 2 - ρB ^ 2| ≤ |tA - tB| + nΔ * ε)
    (htΔ : |tA - tB| ≤ 2 * ε * b)
    (htD : |(tA + tB) / 2 - t0| ≤ 3 / 2 * δ)
    (htDup : (tA + tB) / 2 - t0 ≤ e3) :
    a * (2 * ρ0 - t0) - SU2StapledNormalizer4D.peak (a * ρ0) ≤
      ((a * (2 * ρA - tA) - SU2StapledNormalizer4D.peak (a * ρA)) +
        (a * (2 * ρB - tB) - SU2StapledNormalizer4D.peak (a * ρB))) / 2 -
        a / 32 * nΔ ^ 2 + a * ε ^ 2 * b ^ 2 + 3 * a * ε * δ +
        5 * (e3 + ε * δ + δ ^ 2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hρ0_lo : 9 / 10 ≤ ρ0 := by linarith only [(abs_le.mp h01).1, hε]
  have hρA_lo : 9 / 10 ≤ ρA := by linarith only [(abs_le.mp hA1).1, hε]
  have hρB_lo : 9 / 10 ≤ ρB := by linarith only [(abs_le.mp hB1).1, hε]
  have hεδ : 0 ≤ ε * δ := mul_nonneg hε0 hδ
  have hE0 : 0 ≤ e3 + ε * δ + δ ^ 2 := add_nonneg (add_nonneg he3 hεδ) (sq_nonneg δ)
  have hτ0 : 0 ≤ |tA - tB| + nΔ * ε := add_nonneg (abs_nonneg _) (mul_nonneg hnΔ hε0)
  have hR1 := radius_ge_of_inner hε0 hε hδ h01 hcs htD
  have hR2 := radius_le_of_sq hε0 hδ he3 (by linarith only [hρ0_lo]) hup htDup
  have hR3 := radius_midpoint_defect (by linarith only [hρA_lo]) (by linarith only [hρB_lo])
    hAle hBle hCle hpar htri hrad
  have hg0 : 0 ≤ ρA + ρB - 2 * ρC := by linarith only [htri]
  have hpk := peak_mean_le (ρA := ρA) (ρB := ρB) ha hρ0_lo hg0 hE0
    (by linarith only [hR2])
  have hτ2 := sq_radial_bound_le hτ0 le_rfl htΔ
  have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε0, hε]
  have h7 := mul_le_mul_of_nonneg_left hR1 ha0.le
  have h8 := mul_le_mul_of_nonneg_left hR3 (by linarith only [ha] : (0 : ℝ) ≤ a / 2)
  have h9 := mul_le_mul_of_nonneg_left hτ2 (by linarith only [ha] : (0 : ℝ) ≤ a / 8)
  have h10 : a / 4 * (ε ^ 2 * nΔ ^ 2) ≤ a / 4 * (1 / 100 * nΔ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε2 (sq_nonneg nΔ))
      (by linarith only [ha])
  have h11 : 0 ≤ a * nΔ ^ 2 := mul_nonneg ha0.le (sq_nonneg nΔ)
  linarith only [hpk, h7, h8, h9, h10, h11]
/-! ## Section 3. The Frobenius norm of two matrices, their half sum and a third -/

/-- The Frobenius norm of a matrix over the root of two: the root of half its square. -/
def halfRad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.sqrt (frobNorm M ^ 2 / 2)

theorem halfRad_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ halfRad M :=
  Real.sqrt_nonneg _

theorem halfRad_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    halfRad M ^ 2 = frobNorm M ^ 2 / 2 :=
  Real.sq_sqrt (div_nonneg (sq_nonneg _) (by norm_num))

/-- The Frobenius norm is the root of two times `halfRad`. -/
theorem frobNorm_eq_sqrt_two_mul_halfRad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm M = Real.sqrt 2 * halfRad M := by
  unfold halfRad
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) * (frobNorm M ^ 2 / 2) = frobNorm M ^ 2 by ring,
    Real.sqrt_sq (frobNorm_nonneg M)]

/-- The root of two is between one and three halves, its square is two. -/
theorem sqrt_two_facts :
    (1 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 ∧ Real.sqrt 2 ^ 2 = 2 ∧
      0 < Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, h2, hp⟩
  · by_contra h
    have h' : Real.sqrt 2 < 1 := not_le.mp h
    nlinarith only [mul_pos hp (sub_pos.mpr h'), h2, h']
  · by_contra h
    have h' : 3 / 2 < Real.sqrt 2 := not_le.mp h
    nlinarith only [mul_pos (sub_pos.mpr h') hp, h2, h']

/-- The difference of the Frobenius norms of two matrices is at most the norm of their
    difference. -/
theorem abs_frobNorm_sub_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm M - frobNorm N| ≤ frobNorm (M - N) := by
  rw [abs_le]
  constructor
  · have h := frobNorm_add_le (N - M) M
    rw [sub_add_cancel] at h
    have h2 := frobNorm_sub_rev M N
    linarith only [h, h2]
  · have h := frobNorm_add_le (M - N) N
    rw [sub_add_cancel] at h
    linarith only [h]

/-- In the dimension two `halfRad` of a matrix is within the Frobenius distance of the
    matrix from the unit of one. -/
theorem abs_halfRad_sub_one_le {d : ℕ} (hd : (d : ℝ) = 2) (M : Matrix (Fin d) (Fin d) ℂ) :
    |halfRad M - 1| ≤ frobNorm (M - 1) := by
  obtain ⟨hs1, -, -, hsp⟩ := sqrt_two_facts
  have h1 := abs_frobNorm_sub_le M 1
  rw [frobNorm_one, hd, frobNorm_eq_sqrt_two_mul_halfRad M] at h1
  have e : Real.sqrt 2 * halfRad M - Real.sqrt 2 = Real.sqrt 2 * (halfRad M - 1) := by ring
  rw [e, abs_mul, abs_of_pos hsp] at h1
  have h2 := mul_le_mul_of_nonneg_right hs1 (abs_nonneg (halfRad M - 1))
  linarith only [h1, h2]

theorem halfRad_le_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (h : frobNorm M ^ 2 ≤ 2) :
    halfRad M ≤ 1 := by
  unfold halfRad
  have h1 : Real.sqrt (frobNorm M ^ 2 / 2) ≤ Real.sqrt 1 :=
    Real.sqrt_le_sqrt (by linarith only [h])
  rwa [Real.sqrt_one] at h1

/-- The Frobenius inner product with the unit matrix is the real part of the trace. -/
theorem frobInner_one_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobInner 1 M = (Matrix.trace M).re := by
  unfold frobInner
  rw [Matrix.conjTranspose_one, Matrix.one_mul]

/-- The square of the Frobenius norm of a sum. -/
theorem frobNorm_add_sq_eq_inner {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (X + Y) ^ 2 = frobNorm X ^ 2 + 2 * frobInner X Y + frobNorm Y ^ 2 := by
  have h := frobInner_symm Y X
  simp only [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right]
  linarith only [h]

/-- The relations of the Frobenius norms of two matrices, their half sum and a third matrix:
    the parallelogram law, the square of the half sum from the third, the inner product of
    the third with the half sum, and the difference of the squares of the two. -/
theorem frobNorm_mean_relations {d : ℕ} (A B Q0 : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A ^ 2 + frobNorm B ^ 2 =
        2 * frobNorm ((1 / 2 : ℝ) • (A + B)) ^ 2 + frobNorm (A - B) ^ 2 / 2 ∧
      frobNorm ((1 / 2 : ℝ) • (A + B)) ^ 2 =
        frobNorm Q0 ^ 2 + 2 * frobInner Q0 ((1 / 2 : ℝ) • (A + B) - Q0) +
          frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ^ 2 ∧
      frobInner Q0 ((1 / 2 : ℝ) • (A + B)) =
        frobNorm Q0 ^ 2 + frobInner Q0 ((1 / 2 : ℝ) • (A + B) - Q0) ∧
      frobNorm A ^ 2 - frobNorm B ^ 2 =
        2 * frobInner (A - B) ((1 / 2 : ℝ) • (A + B)) := by
  have hBA := frobInner_symm B A
  have hAQ := frobInner_symm A Q0
  have hBQ := frobInner_symm B Q0
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [← frobInner_self_eq_frobNorm_sq, frobInner_sub_left, frobInner_sub_right,
      frobInner_add_left, frobInner_add_right, frobInner_smul_left, frobInner_smul_right]
     linarith only [hBA, hAQ, hBQ])

/-- The half sum of two matrices near the unit is near the unit. -/
theorem frobNorm_halfSum_sub_one_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) {ε : ℝ}
    (hA : frobNorm (A - 1) ≤ ε) (hB : frobNorm (B - 1) ≤ ε) :
    frobNorm ((1 / 2 : ℝ) • (A + B) - 1) ≤ ε := by
  have e1 : (A - 1) + (B - 1) = (A + B) - ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) := by abel
  have e2 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) = 1 := by
    rw [← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℂ), smul_smul]
    norm_num
  have e : (1 / 2 : ℝ) • (A + B) - 1 = (1 / 2 : ℝ) • ((A - 1) + (B - 1)) := by
    rw [e1, smul_sub, e2]
  rw [e, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [frobNorm_add_le (A - 1) (B - 1), hA, hB]

/-- The inner product of a matrix near the unit with a second matrix, from the real trace of
    the second. -/
theorem abs_frobInner_sub_trace_le {d : ℕ} (Q D : Matrix (Fin d) (Fin d) ℂ) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hQ : frobNorm (Q - 1) ≤ ε) (hD : frobNorm D ≤ δ) :
    |frobInner Q D - (Matrix.trace D).re| ≤ ε * δ := by
  have h1 := PlaquetteBCHSymanzikExpansion4D.abs_frobInner_le_frobNorm_mul (Q - 1) D
  have h2 : frobInner Q D - (Matrix.trace D).re = frobInner (Q - 1) D := by
    rw [frobInner_sub_left, frobInner_one_left]
  have h3 : frobNorm (Q - 1) * frobNorm D ≤ ε * δ :=
    mul_le_mul hQ hD (frobNorm_nonneg _) hε0
  rw [h2]
  linarith only [h1, h3]

/-- The real trace of the half sum of two matrices less a third. -/
theorem trace_re_halfSum_sub {d : ℕ} (A B Q0 : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace ((1 / 2 : ℝ) • (A + B) - Q0)).re =
      ((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re := by
  rw [← frobInner_one_left, frobInner_sub_right, frobInner_smul_right, frobInner_add_right,
    frobInner_one_left, frobInner_one_left, frobInner_one_left]
  ring

/-- **THE MIDPOINT OF THE KERNEL TERM, FOR MATRICES.** In the dimension two, for matrices
    `A`, `B`, `Q0` within `ε ≤ 1 / 10` of the unit, `A` and `B` of the square of the norm at
    most two, with the half sum of `A` and `B` within `δ` of `Q0`: the term
    `a (2 halfRad - Re tr) - peak (a halfRad)` at `Q0` is at most the mean of the terms at `A`
    and `B`, less `a / 32` times the square of the Frobenius distance of `A` and `B`, plus
    `a ε² b² + 3 a ε δ + 5 (e3 + ε δ + δ²)`; `2 ε b` bounds the difference of the real traces
    of `A` and `B`, and `e3` the midpoint defect of the real traces. -/
theorem kernel_matrix_midpoint {d : ℕ} (hd : (d : ℝ) = 2)
    (A B Q0 : Matrix (Fin d) (Fin d) ℂ) {a ε δ b e3 : ℝ}
    (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hδ : 0 ≤ δ) (he3 : 0 ≤ e3)
    (hA : frobNorm (A - 1) ≤ ε) (hB : frobNorm (B - 1) ≤ ε) (h0 : frobNorm (Q0 - 1) ≤ ε)
    (hA2 : frobNorm A ^ 2 ≤ 2) (hB2 : frobNorm B ^ 2 ≤ 2)
    (hD : frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ≤ δ)
    (htΔ : |(Matrix.trace A).re - (Matrix.trace B).re| ≤ 2 * ε * b)
    (htD : ((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re ≤ e3) :
    a * (2 * halfRad Q0 - (Matrix.trace Q0).re) -
        SU2StapledNormalizer4D.peak (a * halfRad Q0) ≤
      ((a * (2 * halfRad A - (Matrix.trace A).re) -
            SU2StapledNormalizer4D.peak (a * halfRad A)) +
          (a * (2 * halfRad B - (Matrix.trace B).re) -
            SU2StapledNormalizer4D.peak (a * halfRad B))) / 2 -
        a / 32 * frobNorm (A - B) ^ 2 + a * ε ^ 2 * b ^ 2 + 3 * a * ε * δ +
        5 * (e3 + ε * δ + δ ^ 2) := by
  obtain ⟨-, hs32, hs2, hsp⟩ := sqrt_two_facts
  obtain ⟨hpar, hexp, hip, hdif⟩ := frobNorm_mean_relations A B Q0
  have htDD := trace_re_halfSum_sub A B Q0
  have hCone := frobNorm_halfSum_sub_one_le A B hA hB
  have hnA := frobNorm_eq_sqrt_two_mul_halfRad A
  have hnB := frobNorm_eq_sqrt_two_mul_halfRad B
  have hnC := frobNorm_eq_sqrt_two_mul_halfRad ((1 / 2 : ℝ) • (A + B))
  have hn0 := frobNorm_eq_sqrt_two_mul_halfRad Q0
  have hqA := halfRad_sq A
  have hqB := halfRad_sq B
  have hqC := halfRad_sq ((1 / 2 : ℝ) • (A + B))
  have hq0 := halfRad_sq Q0
  -- the inner product of the third matrix with the second difference
  have hin := abs_le.mp (abs_frobInner_sub_trace_le Q0 ((1 / 2 : ℝ) • (A + B) - Q0) hε0 h0 hD)
  rw [htDD] at hin
  -- the hypotheses of the statement in numbers
  have hA1 : |halfRad A - 1| ≤ ε := (abs_halfRad_sub_one_le hd A).trans hA
  have hB1 : |halfRad B - 1| ≤ ε := (abs_halfRad_sub_one_le hd B).trans hB
  have h01 : |halfRad Q0 - 1| ≤ ε := (abs_halfRad_sub_one_le hd Q0).trans h0
  have hAle : halfRad A ≤ 1 := halfRad_le_one hA2
  have hBle : halfRad B ≤ 1 := halfRad_le_one hB2
  have hCle : halfRad ((1 / 2 : ℝ) • (A + B)) ≤ 1 := by
    refine halfRad_le_one ?_
    linarith only [hpar, hA2, hB2, sq_nonneg (frobNorm (A - B))]
  have hpar' : halfRad A ^ 2 + halfRad B ^ 2 =
      2 * halfRad ((1 / 2 : ℝ) • (A + B)) ^ 2 + frobNorm (A - B) ^ 2 / 4 := by
    linarith only [hpar, hqA, hqB, hqC]
  have htri : 2 * halfRad ((1 / 2 : ℝ) • (A + B)) ≤ halfRad A + halfRad B := by
    have h1 : frobNorm ((1 / 2 : ℝ) • (A + B)) ≤ (frobNorm A + frobNorm B) / 2 := by
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [frobNorm_add_le A B]
    rw [hnA, hnB, hnC] at h1
    have h2 : Real.sqrt 2 * (2 * halfRad ((1 / 2 : ℝ) • (A + B))) ≤
        Real.sqrt 2 * (halfRad A + halfRad B) := by linarith only [h1]
    exact le_of_mul_le_mul_left h2 hsp
  have hcs : 2 * halfRad Q0 ^ 2 +
      ((((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re) - ε * δ) ≤
      2 * halfRad ((1 / 2 : ℝ) • (A + B)) * halfRad Q0 := by
    have h1 := (abs_le.mp (PlaquetteBCHSymanzikExpansion4D.abs_frobInner_le_frobNorm_mul Q0
      ((1 / 2 : ℝ) • (A + B)))).2
    have h2 : frobNorm Q0 * frobNorm ((1 / 2 : ℝ) • (A + B)) =
        2 * halfRad ((1 / 2 : ℝ) • (A + B)) * halfRad Q0 := by
      rw [hn0, hnC]
      linear_combination (halfRad Q0 * halfRad ((1 / 2 : ℝ) • (A + B))) * hs2
    linarith only [h1, h2, hip, hq0, hin.1]
  have hup : 2 * halfRad ((1 / 2 : ℝ) • (A + B)) ^ 2 ≤ 2 * halfRad Q0 ^ 2 +
      2 * ((((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re) +
        ε * δ) + δ ^ 2 := by
    have h1 : frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hD 2
    linarith only [h1, hexp, hqC, hq0, hin.2]
  have hrad : |halfRad A ^ 2 - halfRad B ^ 2| ≤
      |(Matrix.trace A).re - (Matrix.trace B).re| + frobNorm (A - B) * ε := by
    have h1 : halfRad A ^ 2 - halfRad B ^ 2 = frobInner (A - B) ((1 / 2 : ℝ) • (A + B)) := by
      linarith only [hqA, hqB, hdif]
    have h2 := abs_frobInner_sub_trace_le ((1 / 2 : ℝ) • (A + B)) (A - B) hε0 hCone le_rfl
    have h3 : (Matrix.trace (A - B)).re = (Matrix.trace A).re - (Matrix.trace B).re := by
      rw [← frobInner_one_left, frobInner_sub_right, frobInner_one_left, frobInner_one_left]
    rw [h3, frobInner_symm] at h2
    rw [h1]
    have h4 := abs_sub_abs_le_abs_sub (frobInner (A - B) ((1 / 2 : ℝ) • (A + B)))
      ((Matrix.trace A).re - (Matrix.trace B).re)
    linarith only [h2, h4]
  have htDabs : |((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re| ≤
      3 / 2 * δ := by
    rw [← htDD, ← frobInner_one_left]
    have h1 := PlaquetteBCHSymanzikExpansion4D.abs_frobInner_le_frobNorm_mul 1
      ((1 / 2 : ℝ) • (A + B) - Q0)
    rw [frobNorm_one, hd] at h1
    have h2 : Real.sqrt 2 * frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ≤ 3 / 2 * δ :=
      mul_le_mul hs32 hD (frobNorm_nonneg _) (by norm_num)
    linarith only [h1, h2]
  exact kernel_scalar_midpoint ha hε0 hε hδ he3 (frobNorm_nonneg (A - B)) hA1 hB1 h01 hAle
    hBle hCle hpar' htri hcs hup hrad htΔ htDabs htD
/-! ## Section 4. The mean over the 192 paths of a coarse link -/

/-- The mean over the eight wires of a direction and the twenty-four orders of a family of
    matrices. -/
def pathMean {d : ℕ} (μ : Fin 4)
    (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), g η σ

/-- The sum of a constant over the eight wires and the twenty-four orders. -/
theorem sum_paths_const_real (μ : Fin 4) (c : ℝ) :
    (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c) = 192 * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_faceOffsets4D, show Nat.factorial 4 = 24 by decide, nsmul_eq_mul]
  push_cast
  ring

/-- The mean of a family of matrices of norm at most `c` has norm at most `c`. -/
theorem frobNorm_pathMean_le {d : ℕ} (μ : Fin 4)
    (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) {c : ℝ}
    (h : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4), frobNorm (g η σ) ≤ c) :
    frobNorm (pathMean μ g) ≤ c := by
  unfold pathMean
  rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
  have h1 : frobNorm (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), g η σ) ≤
      ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c :=
    (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦
      (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ h η hη σ))
  rw [sum_paths_const_real] at h1
  linarith only [h1]

theorem pathMean_sub {d : ℕ} (μ : Fin 4)
    (g h : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    pathMean μ (fun η σ ↦ g η σ - h η σ) = pathMean μ g - pathMean μ h := by
  unfold pathMean
  simp only [Finset.sum_sub_distrib, smul_sub]

theorem pathMean_add {d : ℕ} (μ : Fin 4)
    (g h : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    pathMean μ (fun η σ ↦ g η σ + h η σ) = pathMean μ g + pathMean μ h := by
  unfold pathMean
  simp only [Finset.sum_add_distrib, smul_add]

theorem pathMean_smul {d : ℕ} (μ : Fin 4) (c : ℝ)
    (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    pathMean μ (fun η σ ↦ c • g η σ) = c • pathMean μ g := by
  unfold pathMean
  simp only [← Finset.smul_sum]
  rw [smul_comm]

/-- The mean of a constant family is the constant. -/
theorem pathMean_const {d : ℕ} (μ : Fin 4) (M : Matrix (Fin d) (Fin d) ℂ) :
    pathMean μ (fun _ _ ↦ M) = M := by
  unfold pathMean
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_faceOffsets4D, show Nat.factorial 4 = 24 by decide]
  rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem pathMean_mul_right {d : ℕ} (μ : Fin 4)
    (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ)
    (W : Matrix (Fin d) (Fin d) ℂ) :
    pathMean μ (fun η σ ↦ g η σ * W) = pathMean μ g * W := by
  unfold pathMean
  simp only [Matrix.smul_mul, Finset.sum_mul]

/-- The real trace of the mean is the mean of the real traces. -/
theorem trace_re_pathMean {d : ℕ} (μ : Fin 4)
    (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (pathMean μ g)).re =
      1 / 192 * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        (Matrix.trace (g η σ)).re := by
  unfold pathMean
  rw [← frobInner_one_left, frobInner_smul_right, frobInner_sum_right_general]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [frobInner_sum_right_general]
  exact Finset.sum_congr rfl fun σ _ ↦ frobInner_one_left _

/-- The real traces of the means of two families whose real traces are within `c`. -/
theorem abs_trace_re_pathMean_sub_le {d : ℕ} (μ : Fin 4)
    (g h : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) {c : ℝ}
    (hc : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      |(Matrix.trace (g η σ)).re - (Matrix.trace (h η σ)).re| ≤ c) :
    |(Matrix.trace (pathMean μ g)).re - (Matrix.trace (pathMean μ h)).re| ≤ c := by
  have e1 : (Matrix.trace (pathMean μ g)).re - (Matrix.trace (pathMean μ h)).re =
      1 / 192 * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ((Matrix.trace (g η σ)).re - (Matrix.trace (h η σ)).re) := by
    rw [trace_re_pathMean, trace_re_pathMean, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_sub_distrib]
  have h1 : |∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ((Matrix.trace (g η σ)).re - (Matrix.trace (h η σ)).re)| ≤
      ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η hη ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hc η hη σ))
  rw [sum_paths_const_real] at h1
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
  linarith only [h1]

/-! ## Section 5. Unitary factors, midpoint tuples and products -/

/-- The Frobenius inner product does not change under a unitary factor on the right. -/
theorem frobInner_mul_unitary {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    frobInner (A * u.1) (B * u.1) = frobInner A B := by
  have h1 := frobNorm_unitary_mul_right (A + B) u
  have h2 := frobNorm_unitary_mul_right A u
  have h3 := frobNorm_unitary_mul_right B u
  rw [Matrix.add_mul] at h1
  have p1 := frobNorm_add_sq_eq_inner (A * u.1) (B * u.1)
  have p2 := frobNorm_add_sq_eq_inner A B
  rw [h1, h2, h3] at p1
  linarith only [p1, p2]

/-- The Frobenius inner product of the adjoints of two matrices is their inner product. -/
theorem frobInner_conjTranspose {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner Aᴴ Bᴴ = frobInner A B := by
  have h1 := frobNorm_conjTranspose (A + B)
  have h2 := frobNorm_conjTranspose A
  have h3 := frobNorm_conjTranspose B
  rw [Matrix.conjTranspose_add] at h1
  have p1 := frobNorm_add_sq_eq_inner Aᴴ Bᴴ
  have p2 := frobNorm_add_sq_eq_inner A B
  rw [h1, h2, h3] at p1
  linarith only [p1, p2]

/-- The norm of half the difference of two matrices with one unitary factor on the right. -/
theorem frobNorm_half_sub_mul_unitary {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((1 / 2 : ℝ) • (X * u.1 - Y * u.1)) = frobNorm ((1 / 2 : ℝ) • (X - Y)) := by
  rw [← Matrix.sub_mul, ← Matrix.smul_mul, frobNorm_unitary_mul_right]

/-- The bounds of a midpoint tuple with a unitary factor on the right: the linear part
    against half the difference, half the difference, and the second difference. -/
theorem normMidTuple_bounds {d : ℕ} {r c0 c1 c2 cz B : ℝ}
    {Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ}
    (h : NormMidTuple_lbrc r c0 c1 c2 cz B Ep Em E0 K)
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm K ≤ frobNorm ((1 / 2 : ℝ) • (Ep * u.1 - Em * u.1)) + c1 * r * B ∧
      frobNorm ((1 / 2 : ℝ) • (Ep * u.1 - Em * u.1)) ≤ B + c1 * r * B ∧
      frobNorm ((1 / 2 : ℝ) • (Ep * u.1 + Em * u.1) - E0 * u.1) ≤
        (1 / 2 + cz) * B ^ 2 + c2 * r * B ^ 2 := by
  unfold NormMidTuple_lbrc at h
  obtain ⟨-, hK_le, -, hd1, Z, -, hZ_le, hd2⟩ := h
  have e1 := frobNorm_half_sub_mul_unitary Ep Em u
  have e2 : (1 / 2 : ℝ) • (Ep * u.1 + Em * u.1) - E0 * u.1 =
      ((1 / 2 : ℝ) • (Ep + Em) - E0) * u.1 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
  have h1 := abs_le.mp (abs_frobNorm_sub_le ((1 / 2 : ℝ) • (Ep - Em)) K)
  have hK0 := frobNorm_nonneg K
  have hB0 : 0 ≤ B := hK0.trans hK_le
  have h4 : frobNorm ((1 / 2 : ℝ) • (K ^ 2)) ≤ 1 / 2 * B ^ 2 := by
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_two K]
    have h5 := frobNorm_mul_le K K
    have h6 : frobNorm K * frobNorm K ≤ B * B := mul_le_mul hK_le hK_le hK0 hB0
    nlinarith only [h5, h6]
  have h3 := frobNorm_add_le ((1 / 2 : ℝ) • (K ^ 2)) Z
  have h7 := frobNorm_add_le
    ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (K ^ 2) + Z))
    ((1 / 2 : ℝ) • (K ^ 2) + Z)
  rw [sub_add_cancel] at h7
  rw [e1, e2, frobNorm_unitary_mul_right]
  refine ⟨by linarith only [h1.1, hd1], by linarith only [h1.2, hd1, hK_le], ?_⟩
  nlinarith only [h7, hd2, h3, h4, hZ_le]

/-- **THE SECOND DIFFERENCE OF A PRODUCT.** For matrices `Rp`, `Rm`, `R0` and `Wp`, `Wm`, `W0`
    with half differences at most `B1`, `bW` and second differences at most `B2`, `dW`, where
    `Wp`, `Wm` keep the norm as factors on the right and `R0` does not raise it as a factor on
    the left: the second difference of the products is at most `B2 + dW + B1 bW`. -/
theorem frobNorm_prod_second_diff_le {d : ℕ}
    (Rp Rm R0 Wp Wm W0 : Matrix (Fin d) (Fin d) ℂ) {B1 B2 bW dW : ℝ}
    (hR1 : frobNorm ((1 / 2 : ℝ) • (Rp - Rm)) ≤ B1)
    (hR2 : frobNorm ((1 / 2 : ℝ) • (Rp + Rm) - R0) ≤ B2)
    (hW1 : frobNorm ((1 / 2 : ℝ) • (Wp - Wm)) ≤ bW)
    (hW2 : frobNorm ((1 / 2 : ℝ) • (Wp + Wm) - W0) ≤ dW)
    (hWp : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm (M * Wp) = frobNorm M)
    (hWm : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm (M * Wm) = frobNorm M)
    (hR0 : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm (R0 * M) ≤ frobNorm M) :
    frobNorm ((1 / 2 : ℝ) • (Rp * Wp + Rm * Wm) - R0 * W0) ≤ B2 + dW + B1 * bW := by
  have e : (1 / 2 : ℝ) • (Rp * Wp + Rm * Wm) - R0 * W0 =
      (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wp) +
        (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wm) +
        R0 * ((1 / 2 : ℝ) • (Wp + Wm) - W0) +
        ((1 / 2 : ℝ) • (Rp - Rm)) * ((1 / 2 : ℝ) • (Wp - Wm)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
    module
  have hB1 : 0 ≤ B1 := (frobNorm_nonneg _).trans hR1
  have h1 := frobNorm_add_le
    ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wp) +
      (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wm) +
      R0 * ((1 / 2 : ℝ) • (Wp + Wm) - W0))
    (((1 / 2 : ℝ) • (Rp - Rm)) * ((1 / 2 : ℝ) • (Wp - Wm)))
  have h2 := frobNorm_add_le
    ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wp) +
      (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wm))
    (R0 * ((1 / 2 : ℝ) • (Wp + Wm) - W0))
  have h3 := frobNorm_add_le
    ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wp))
    ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wm))
  have h4 : frobNorm ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wp)) ≤ B2 / 2 := by
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hWp]
    linarith only [hR2]
  have h5 : frobNorm ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (Rp + Rm) - R0) * Wm)) ≤ B2 / 2 := by
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hWm]
    linarith only [hR2]
  have h6 := (hR0 ((1 / 2 : ℝ) • (Wp + Wm) - W0)).trans hW2
  have h7 := (frobNorm_mul_le ((1 / 2 : ℝ) • (Rp - Rm)) ((1 / 2 : ℝ) • (Wp - Wm))).trans
    (mul_le_mul hR1 hW1 (frobNorm_nonneg _) hB1)
  rw [e]
  linarith only [h1, h2, h3, h4, h5, h6, h7]

/-- **THE FIRST DIFFERENCE OF A PRODUCT.** Half the difference of two products is at most
    half the difference of the left factors plus half the difference of the right factors,
    where `Wp` keeps the norm as a factor on the right and `Rm` does not raise it as a factor
    on the left. -/
theorem frobNorm_prod_first_diff_le {d : ℕ} (Rp Rm Wp Wm : Matrix (Fin d) (Fin d) ℂ)
    (hWp : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm (M * Wp) = frobNorm M)
    (hRm : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm (Rm * M) ≤ frobNorm M) :
    frobNorm ((1 / 2 : ℝ) • (Rp * Wp - Rm * Wm)) ≤
      frobNorm ((1 / 2 : ℝ) • (Rp - Rm)) + frobNorm ((1 / 2 : ℝ) • (Wp - Wm)) := by
  have e : (1 / 2 : ℝ) • (Rp * Wp - Rm * Wm) =
      ((1 / 2 : ℝ) • (Rp - Rm)) * Wp + Rm * ((1 / 2 : ℝ) • (Wp - Wm)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  rw [e]
  exact (frobNorm_add_le _ _).trans (add_le_add (hWp _).le (hRm _))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The plaquette function at two elements within `ε` of the unit: its difference is at most
    `ε` times the distance of the two. -/
theorem abs_matrixPlaq_sub_le_near (L : IsCompactConnectedSimpleLieGroup G)
    (gp gm : carrierRange L) {ε : ℝ}
    (hp : frobNorm (gp.1.1 - 1) ≤ ε) (hm : frobNorm (gm.1.1 - 1) ≤ ε) :
    |matrixPlaq L gp - matrixPlaq L gm| ≤ ε * frobNorm (gp.1.1 - gm.1.1) := by
  have hg := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L gp
  have hh := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L gm
  have h1 := abs_frobNorm_sub_le (gp.1.1 - 1) (gm.1.1 - 1)
  have e : (gp.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 - (gm.1.1 - 1) =
      gp.1.1 - gm.1.1 := by abel
  rw [e] at h1
  have hu0 := frobNorm_nonneg (gp.1.1 - 1)
  have hw0 := frobNorm_nonneg (gm.1.1 - 1)
  have ht0 := frobNorm_nonneg (gp.1.1 - gm.1.1)
  generalize frobNorm (gp.1.1 - 1) = u at hg hp hu0 h1
  generalize frobNorm (gm.1.1 - 1) = w at hh hm hw0 h1
  generalize frobNorm (gp.1.1 - gm.1.1) = t at ht0 h1 ⊢
  have h2 : matrixPlaq L gp - matrixPlaq L gm = (w - u) * (w + u) / 2 := by
    linear_combination (hh - hg) / 2
  have h3 : |w - u| ≤ t := by
    rw [abs_sub_comm]
    exact h1
  have h4 : |w - u| * (w + u) ≤ t * (2 * ε) :=
    mul_le_mul h3 (by linarith only [hp, hm]) (by linarith only [hu0, hw0]) ht0
  rw [h2, abs_div, abs_mul, abs_of_nonneg (by linarith only [hu0, hw0] : 0 ≤ w + u),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h4]
/-! ## Section 6. The matrices of the paths of a coarse link and the law of the peak -/

/-- The Frobenius norm of the matrix of an element of the matrix range is the root of the
    dimension. -/
theorem frobNorm_range_val (L : IsCompactConnectedSimpleLieGroup G) (g : carrierRange L) :
    frobNorm g.1.1 = Real.sqrt (L.repDim : ℝ) := by
  have h := frobNorm_unitary_mul_left g.1 (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
  rw [Matrix.mul_one] at h
  rw [h, frobNorm_one]

/-- Half the difference of two elements with inverses taken and one factor on the right has
    the norm of half the difference of the two. -/
theorem frobNorm_half_inv_mul_sub (L : IsCompactConnectedSimpleLieGroup G)
    (gp gm v : carrierRange L) :
    frobNorm ((1 / 2 : ℝ) • ((gp⁻¹ * v).1.1 - (gm⁻¹ * v).1.1)) =
      frobNorm ((1 / 2 : ℝ) • (gp.1.1 - gm.1.1)) := by
  have e : (1 / 2 : ℝ) • ((gp⁻¹ * v).1.1 - (gm⁻¹ * v).1.1) =
      ((1 / 2 : ℝ) • (gp.1.1 - gm.1.1))ᴴ * v.1.1 := by
    change (1 / 2 : ℝ) • ((gp.1.1)ᴴ * v.1.1 - (gm.1.1)ᴴ * v.1.1) = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub, Matrix.smul_mul,
      Matrix.sub_mul]
  rw [e, frobNorm_unitary_mul_right _ v.1, frobNorm_conjTranspose]

/-- The second difference of three elements with inverses taken and one factor on the right
    has the norm of the second difference of the three. -/
theorem frobNorm_half_inv_mul_add_sub (L : IsCompactConnectedSimpleLieGroup G)
    (gp gm g0 v : carrierRange L) :
    frobNorm ((1 / 2 : ℝ) • ((gp⁻¹ * v).1.1 + (gm⁻¹ * v).1.1) - (g0⁻¹ * v).1.1) =
      frobNorm ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - g0.1.1) := by
  have e : (1 / 2 : ℝ) • ((gp⁻¹ * v).1.1 + (gm⁻¹ * v).1.1) - (g0⁻¹ * v).1.1 =
      ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - g0.1.1)ᴴ * v.1.1 := by
    change (1 / 2 : ℝ) • ((gp.1.1)ᴴ * v.1.1 + (gm.1.1)ᴴ * v.1.1) - (g0.1.1)ᴴ * v.1.1 = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
  rw [e, frobNorm_unitary_mul_right _ v.1, frobNorm_conjTranspose]

/-- The mean over the paths of matrices of elements of the range, as a factor on the left,
    does not raise the Frobenius norm. -/
theorem frobNorm_pathMean_range_mul_le (L : IsCompactConnectedSimpleLieGroup G) (μ : Fin 4)
    (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → carrierRange L)
    (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    frobNorm (pathMean μ (fun η σ ↦ (g η σ).1.1) * M) ≤ frobNorm M := by
  rw [← pathMean_mul_right]
  exact frobNorm_pathMean_le μ _ fun η _ σ ↦ (frobNorm_unitary_mul_left (g η σ).1 M).le

/-- The mean over the 192 paths of a coarse link of the matrices of the inverse paths times
    an element of the matrix range. -/
def pathMeanMat (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (v : carrierRange L) :
    Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  pathMean ℓ.2 fun η σ ↦ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1

/-- The link action is the sharpness times the real trace of the mean of the paths. -/
theorem stapledLinkAct_eq_trace_pathMeanMat (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) :
    stapledLinkAct (matrixPlaq L) a U ℓ v =
      a * (Matrix.trace (pathMeanMat L U ℓ v)).re := by
  unfold pathMeanMat
  rw [stapledLinkAct_def, trace_re_pathMean]
  have h : ∀ g : carrierRange L, matrixPlaq L g = (Matrix.trace g.1.1).re := fun _ ↦ rfl
  simp only [h]
  ring

/-- The mean over the pairs of the paths is the square of the Frobenius norm of the mean of
    the paths. -/
theorem pathPairMean_eq_frobNorm_sq (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) :
    pathPairMean (matrixPlaq L) U ℓ = frobNorm (pathMeanMat L U ℓ v) ^ 2 := by
  have hQ : ∀ g h : carrierRange L,
      frobInner ((g⁻¹ * v).1.1) ((h⁻¹ * v).1.1) = matrixPlaq L (h⁻¹ * g) := fun g h ↦ by
    have e1 : ((g⁻¹ * v).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        (g.1.1)ᴴ * v.1.1 := rfl
    have e2 : ((h⁻¹ * v).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        (h.1.1)ᴴ * v.1.1 := rfl
    rw [frobInner_symm, e1, e2, frobInner_mul_unitary _ _ v.1, frobInner_conjTranspose]
    rfl
  unfold pathPairMean pathMeanMat pathMean
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_smul_left, frobInner_smul_right]
  simp only [frobInner_sum_left_general, frobInner_sum_right_general, hQ]
  ring

/-- The radius of the paths is `halfRad` of the mean of the paths. -/
theorem rangePathRadius_eq_halfRad (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) :
    rangePathRadius L U ℓ = halfRad (pathMeanMat L U ℓ v) := by
  unfold rangePathRadius halfRad
  rw [pathPairMean_eq_frobNorm_sq L U ℓ v]

/-- If every path of a coarse link is within `ε` of an element, the mean of the paths is
    within `ε` of the unit. -/
theorem frobNorm_pathMeanMat_sub_one_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) {ε : ℝ}
    (h : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - 1) ≤ ε) :
    frobNorm (pathMeanMat L U ℓ v - 1) ≤ ε := by
  have e : pathMeanMat L U ℓ v - 1 =
      pathMean ℓ.2 fun η σ ↦ ((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - 1 := by
    unfold pathMeanMat
    rw [pathMean_sub, pathMean_const]
  rw [e]
  exact frobNorm_pathMean_le ℓ.2 _ h

/-- In the dimension two the square of the norm of the mean of the paths is at most two. -/
theorem frobNorm_pathMeanMat_sq_le (L : IsCompactConnectedSimpleLieGroup G)
    (hd : (L.repDim : ℝ) = 2) {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (v : carrierRange L) :
    frobNorm (pathMeanMat L U ℓ v) ^ 2 ≤ 2 := by
  have h1 : frobNorm (pathMeanMat L U ℓ v) ≤ Real.sqrt (L.repDim : ℝ) :=
    frobNorm_pathMean_le ℓ.2 _ fun η _ σ ↦ (frobNorm_range_val L _).le
  have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _), hd] at h2
  exact h2

/-- **THE LAW OF THE PEAK** of a group in its carrier: at every field of the matrix range
    with a positive radius of the paths and every sharpness `a`, the logarithm of the
    normaliser of the stapled kernel of a coarse link is `2 (a ρ) - peak (a ρ)`, `ρ` the radius
    of the paths of the link. -/
def PeakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∀ (Nf Nc : Fin 4 → ℕ) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc),
    0 < rangePathRadius L U ℓ → ∀ a : ℝ,
      Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ) =
        2 * (a * rangePathRadius L U ℓ) -
          SU2StapledNormalizer4D.peak (a * rangePathRadius L U ℓ)

/-- SU(2) has the law of the peak. -/
theorem su2_peakNormaliserLaw : PeakNormaliserLaw su2IsCompactConnectedSimpleLieGroup :=
  fun _ _ U ℓ hr a ↦ su2_log_stapledLinkNorm_range U ℓ hr a

/-- **THE KERNEL TERM OF A COARSE LINK UNDER THE LAW OF THE PEAK.** Minus the link action
    plus the logarithm of the normaliser is `a (2 ρ - t) - peak (a ρ)`, with `ρ` `halfRad` of
    the mean of the paths against the coarse link and `t` its real trace. -/
theorem kernel_term_eq (L : IsCompactConnectedSimpleLieGroup G) (hlaw : PeakNormaliserLaw L)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v : carrierRange L) (hr : 0 < halfRad (pathMeanMat L U ℓ v)) :
    -stapledLinkAct (matrixPlaq L) a U ℓ v +
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ) =
      a * (2 * halfRad (pathMeanMat L U ℓ v) - (Matrix.trace (pathMeanMat L U ℓ v)).re) -
        SU2StapledNormalizer4D.peak (a * halfRad (pathMeanMat L U ℓ v)) := by
  have hR := rangePathRadius_eq_halfRad L U ℓ v
  rw [stapledLinkAct_eq_trace_pathMeanMat, hlaw Nf Nc U ℓ (by rw [hR]; exact hr) a, hR]
  ring
/-! ## Section 7. The arithmetic of the kernel term of a coarse link -/

/-- The square of the bound of half the difference of two paths: with `ρ ≤ 10⁻⁸` and
    `r ≤ 10⁻¹¹` it is at most `93312 K² + 9 H²`. -/
theorem kernel_b_sq_le {K H r ρ : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hr0 : 0 ≤ r) (hρ0 : 0 ≤ ρ)
    (hr : r ≤ 1 / 10 ^ 11) (hρ : ρ ≤ 1 / 10 ^ 8) :
    (216 * K + 4536 * ρ * H + ((H + H) + 30 * r * (H + H))) ^ 2 ≤
      93312 * K ^ 2 + 9 * H ^ 2 := by
  have h1 : 4536 * ρ * H ≤ 1 / 1000 * H :=
    mul_le_mul_of_nonneg_right (by linarith only [hρ]) hH
  have h2 : 30 * r * (H + H) ≤ 1 / 1000 * H := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hr] : 60 * r ≤ 1 / 1000) hH
    linarith only [h]
  have h3 : 0 ≤ 4536 * ρ * H := mul_nonneg (mul_nonneg (by norm_num) hρ0) hH
  have h4 : 0 ≤ 30 * r * (H + H) :=
    mul_nonneg (mul_nonneg (by norm_num) hr0) (add_nonneg hH hH)
  have hb0 : 0 ≤ 216 * K + 4536 * ρ * H + ((H + H) + 30 * r * (H + H)) := by
    linarith only [hK, hH, h3, h4]
  have hb : 216 * K + 4536 * ρ * H + ((H + H) + 30 * r * (H + H)) ≤
      216 * K + 2002 / 1000 * H := by linarith only [h1, h2]
  have h5 := pow_le_pow_left₀ hb0 hb 2
  nlinarith only [h5, sq_nonneg (216 * K - 2002 / 1000 * H), sq_nonneg H]

/-- The bound of the second difference of the mean of the paths: with `ρ ≤ 10⁻⁸` and
    `r ≤ 10⁻¹¹` it is not negative and at most `61000 (K² + H²)`. -/
theorem kernel_delta_le {K H r ρ : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hr0 : 0 ≤ r)
    (hρ0 : 0 ≤ ρ) (hr : r ≤ 1 / 10 ^ 11) (hρ : ρ ≤ 1 / 10 ^ 8) :
    0 ≤ 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 +
        ((1 / 2 + 1) * (H + H) ^ 2 + 168 * r * (H + H) ^ 2) +
        (216 * K + 4536 * ρ * H) * ((H + H) + 30 * r * (H + H)) ∧
      1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 +
        ((1 / 2 + 1) * (H + H) ^ 2 + 168 * r * (H + H) ^ 2) +
        (216 * K + 4536 * ρ * H) * ((H + H) + 30 * r * (H + H)) ≤
        61000 * (K ^ 2 + H ^ 2) := by
  have hKH : 0 ≤ K * H := mul_nonneg hK hH
  have hρH : 0 ≤ ρ * H ^ 2 := mul_nonneg hρ0 (sq_nonneg H)
  have hrH : 0 ≤ r * H ^ 2 := mul_nonneg hr0 (sq_nonneg H)
  have hrKH : 0 ≤ r * (K * H) := mul_nonneg hr0 hKH
  have hρrH : 0 ≤ ρ * (r * H ^ 2) := mul_nonneg hρ0 hrH
  have h1 : ρ * H ^ 2 ≤ 1 / 10 ^ 8 * H ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg H)
  have h2 : r * H ^ 2 ≤ 1 / 10 ^ 11 * H ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg H)
  have h3 : r * (K * H) ≤ 1 / 10 ^ 11 * (K * H) := mul_le_mul_of_nonneg_right hr hKH
  have h4 : ρ * (r * H ^ 2) ≤ 1 / 10 ^ 8 * (r * H ^ 2) := mul_le_mul_of_nonneg_right hρ hrH
  have h5 : 2 * (K * H) ≤ K ^ 2 + H ^ 2 := by nlinarith only [sq_nonneg (K - H)]
  have e : 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 +
        ((1 / 2 + 1) * (H + H) ^ 2 + 168 * r * (H + H) ^ 2) +
        (216 * K + 4536 * ρ * H) * ((H + H) + 30 * r * (H + H)) =
      1810 * K ^ 2 + 116532 * (K * H) + 309072 * (ρ * H ^ 2) + 6 * H ^ 2 +
        672 * (r * H ^ 2) + 12960 * (r * (K * H)) + 272160 * (ρ * (r * H ^ 2)) := by ring
  rw [e]
  constructor
  · linarith only [hKH, hρH, hrH, hrKH, hρrH, sq_nonneg K, sq_nonneg H]
  · linarith only [h1, h2, h3, h4, h5, hKH, sq_nonneg K, sq_nonneg H]

/-- The square of the bound of the second difference: at most `r / 25` times `K² + H²`. -/
theorem kernel_delta_sq_le {δ K H r : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 61000 * (K ^ 2 + H ^ 2))
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hKr : K ≤ r) (hHr : 10 * H ≤ r) (hr : r ≤ 1 / 10 ^ 11) :
    δ ^ 2 ≤ r / 25 * (K ^ 2 + H ^ 2) := by
  have hr0 : 0 ≤ r := hK.trans hKr
  have hS0 : 0 ≤ K ^ 2 + H ^ 2 := add_nonneg (sq_nonneg K) (sq_nonneg H)
  have hK2 : 0 ≤ (r - K) * (r + K) :=
    mul_nonneg (sub_nonneg.mpr hKr) (add_nonneg hr0 hK)
  have hH2 : 0 ≤ (r - 10 * H) * (r + 10 * H) :=
    mul_nonneg (sub_nonneg.mpr hHr) (by linarith only [hr0, hH])
  have hS : K ^ 2 + H ^ 2 ≤ 101 / 100 * r ^ 2 := by nlinarith only [hK2, hH2]
  have h1 : δ ^ 2 ≤ (61000 * (K ^ 2 + H ^ 2)) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
  have h2 := mul_le_mul_of_nonneg_right hS hS0
  have hr2 : 0 ≤ r * (1 / 10 ^ 11 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr)
  have h3 : 61000 ^ 2 * (101 / 100 * r ^ 2) ≤ r / 25 := by nlinarith only [hr2, hr0]
  have h4 := mul_le_mul_of_nonneg_right h3 hS0
  nlinarith only [h1, h2, h4]

/-- The squares of the eight wires against the square of the difference of the means of the
    paths: from the bound of each wire by the half difference `ω` of the reference wire and
    the bound of `ω` by the difference of the means. -/
theorem kernel_wire_sum_le {SW nΔ ω K H r ρ ε : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hr0 : 0 ≤ r)
    (hρ0 : 0 ≤ ρ) (hε : ε ≤ 1 / 10 ^ 8) (hω0 : 0 ≤ ω)
    (hω : ω ≤ nΔ / 2 + (216 * K + 4536 * ρ * H) + 2 * ε * ω)
    (hSW : SW ≤ 8 * ((216 * K + 4536 * ρ * H) + ω + 30 * r * (H + H)) ^ 2) :
    SW ≤ 7 * nΔ ^ 2 + 4600000 * K ^ 2 + (5 * 10 ^ 9 * ρ ^ 2 + 172800 * r ^ 2) * H ^ 2 := by
  have hρH : 0 ≤ ρ * H := mul_nonneg hρ0 hH
  have hrH : 0 ≤ r * H := mul_nonneg hr0 hH
  have h0 : 2 * ε * ω ≤ 2 / 10 ^ 8 * ω :=
    mul_le_mul_of_nonneg_right (by linarith only [hε]) hω0
  have hω' : ω ≤ 51 / 100 * nΔ + 102 / 100 * (216 * K + 4536 * ρ * H) := by
    linarith only [h0, hω, hω0]
  have hW0 : 0 ≤ (216 * K + 4536 * ρ * H) + ω + 30 * r * (H + H) := by
    have e : (216 * K + 4536 * ρ * H) + ω + 30 * r * (H + H) =
        216 * K + 4536 * (ρ * H) + ω + 60 * (r * H) := by ring
    rw [e]
    linarith only [hK, hρH, hω0, hrH]
  have hW : (216 * K + 4536 * ρ * H) + ω + 30 * r * (H + H) ≤
      51 / 100 * nΔ + 437 * K + (9163 * (ρ * H) + 60 * (r * H)) := by
    linarith only [hω', hK, hρH]
  have h1 := pow_le_pow_left₀ hW0 hW 2
  have h2 : (51 / 100 * nΔ + 437 * K + (9163 * (ρ * H) + 60 * (r * H))) ^ 2 ≤
      3 * (51 / 100 * nΔ) ^ 2 + 3 * (437 * K) ^ 2 +
        3 * (9163 * (ρ * H) + 60 * (r * H)) ^ 2 := by
    nlinarith only [sq_nonneg (51 / 100 * nΔ - 437 * K),
      sq_nonneg (437 * K - (9163 * (ρ * H) + 60 * (r * H))),
      sq_nonneg (51 / 100 * nΔ - (9163 * (ρ * H) + 60 * (r * H)))]
  have h3 : (9163 * (ρ * H) + 60 * (r * H)) ^ 2 ≤
      2 * (9163 * (ρ * H)) ^ 2 + 2 * (60 * (r * H)) ^ 2 := by
    nlinarith only [sq_nonneg (9163 * (ρ * H) - 60 * (r * H))]
  nlinarith only [hSW, h1, h2, h3, sq_nonneg nΔ, sq_nonneg K, sq_nonneg (ρ * H)]

/-- **THE ARITHMETIC OF THE KERNEL TERM OF A COARSE LINK.** From the midpoint inequality of
    the kernel term with the square of the difference of the means of the paths, the bounds of
    its remainders in the two-cell norms `K` (plaquette curls) and `H` (links), and the bound
    of the squares of the eight wires: the kernel term at the middle is at most the mean of
    the kernel terms at the two ends, less `a / 10⁹` times the squares of the wires, plus
    `a (K² / 40 + (259251 ε + 272001 r + 1500 r_align + ρ / 10⁷) H²)`. -/
theorem kernel_link_arith {a ε r ρ ra K H nΔ b δ e3 SW T0 Tp Tm : ℝ}
    (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10 ^ 8) (hr0 : 0 ≤ r) (hρr : 1000 * r ≤ ρ)
    (hρ : ρ ≤ 1 / 10 ^ 8) (hK : 0 ≤ K) (hKr : K ≤ r) (hH : 0 ≤ H)
    (hHr : 10 * H ≤ r)
    (hb2 : b ^ 2 ≤ 93312 * K ^ 2 + 9 * H ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 61000 * (K ^ 2 + H ^ 2))
    (he30 : 0 ≤ e3) (he3 : e3 ≤ (217600 * r + 1200 * ra) * H ^ 2)
    (hSW : SW ≤ 7 * nΔ ^ 2 + 4600000 * K ^ 2 +
      (5 * 10 ^ 9 * ρ ^ 2 + 172800 * r ^ 2) * H ^ 2)
    (hC : T0 ≤ (Tp + Tm) / 2 - a / 32 * nΔ ^ 2 + a * ε ^ 2 * b ^ 2 + 3 * a * ε * δ +
      5 * (e3 + ε * δ + δ ^ 2)) :
    T0 ≤ (Tp + Tm) / 2 - a / 10 ^ 9 * SW +
      a * (1 / 40 * K ^ 2 +
        (259251 * ε + 272001 * r + 1500 * ra + ρ / 10 ^ 7) * H ^ 2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hρ0 : 0 ≤ ρ := by linarith only [hρr, hr0]
  have hr11 : r ≤ 1 / 10 ^ 11 := by linarith only [hρr, hρ]
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
  have hS0 : 0 ≤ K ^ 2 + H ^ 2 := add_nonneg hK2 hH2
  have hδ2 := kernel_delta_sq_le hδ0 hδ hK hH hKr hHr hr11
  -- the three remainders
  have h1 : ε ^ 2 * b ^ 2 ≤ ε * (1 / 1000 * (K ^ 2 + H ^ 2)) := by
    have hb' : b ^ 2 ≤ 10 ^ 5 * (K ^ 2 + H ^ 2) := by linarith only [hb2, hK2, hH2]
    have hε2 : ε ^ 2 ≤ ε * (1 / 10 ^ 8) := by nlinarith only [hε0, hε]
    have h := mul_le_mul hε2 hb' (sq_nonneg b) (mul_nonneg hε0 (by norm_num))
    linarith only [h]
  have h2 : ε * δ ≤ ε * (61000 * (K ^ 2 + H ^ 2)) := mul_le_mul_of_nonneg_left hδ hε0
  have hbr : e3 + ε * δ + δ ^ 2 ≤ (217600 * r + 1200 * ra) * H ^ 2 +
      ε * (61000 * (K ^ 2 + H ^ 2)) + r / 25 * (K ^ 2 + H ^ 2) := by
    linarith only [he3, h2, hδ2]
  have hbr0 : 0 ≤ e3 + ε * δ + δ ^ 2 :=
    add_nonneg (add_nonneg he30 (mul_nonneg hε0 hδ0)) (sq_nonneg δ)
  have h5 : 5 * (e3 + ε * δ + δ ^ 2) ≤ a * (5 / 4 * ((217600 * r + 1200 * ra) * H ^ 2 +
      ε * (61000 * (K ^ 2 + H ^ 2)) + r / 25 * (K ^ 2 + H ^ 2))) := by
    have hx := mul_le_mul_of_nonneg_right ha
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) hbr0)
    have hy := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbr (by norm_num : (0 : ℝ) ≤ 5 / 4)) ha0.le
    linarith only [hx, hy]
  have h6 := mul_le_mul_of_nonneg_left h1 ha0.le
  have h7 := mul_le_mul_of_nonneg_left h2 (by linarith only [ha] : (0 : ℝ) ≤ 3 * a)
  have h8 := mul_le_mul_of_nonneg_left hSW
    (div_nonneg ha0.le (by norm_num) : (0 : ℝ) ≤ a / 10 ^ 9)
  -- the products of the small numbers
  have p1 : a * (ε * K ^ 2) ≤ a * (1 / 10 ^ 8 * K ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε hK2) ha0.le
  have p2 : a * (r * K ^ 2) ≤ a * (1 / 10 ^ 11 * K ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr11 hK2) ha0.le
  have p3 : a * (ρ ^ 2 * H ^ 2) ≤ a * (ρ * (1 / 10 ^ 8) * H ^ 2) := by
    have h : ρ ^ 2 ≤ ρ * (1 / 10 ^ 8) := by nlinarith only [hρ0, hρ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hH2) ha0.le
  have p4 : a * (r ^ 2 * H ^ 2) ≤ a * (r * H ^ 2) := by
    have h : r ^ 2 ≤ r := by nlinarith only [hr0, hr11]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hH2) ha0.le
  have q1 : 0 ≤ a * (ε * H ^ 2) := mul_nonneg ha0.le (mul_nonneg hε0 hH2)
  have q2 : 0 ≤ a * (r * H ^ 2) := mul_nonneg ha0.le (mul_nonneg hr0 hH2)
  have q3 : 0 ≤ a * (ρ * H ^ 2) := mul_nonneg ha0.le (mul_nonneg hρ0 hH2)
  have q4 : 0 ≤ a * K ^ 2 := mul_nonneg ha0.le hK2
  have q5 : 0 ≤ a * nΔ ^ 2 := mul_nonneg ha0.le (sq_nonneg nΔ)
  linarith only [hC, h5, h6, h7, h8, p1, p2, p3, p4, q1, q2, q3, q4, q5]
/-! ## Section 8. The wires of a coarse link and the right factor of a product -/

/-- The right factor of two products from the products: half the difference of the right
    factors is at most half the difference of the products, plus the bound of half the
    difference of the left factors, plus the distance of the first left factor from the unit
    times half the difference of the right factors. -/
theorem frobNorm_right_factor_le {d : ℕ} (Rp Rm Wp Wm : Matrix (Fin d) (Fin d) ℂ)
    {B1 e : ℝ} (hR1 : frobNorm ((1 / 2 : ℝ) • (Rp - Rm)) ≤ B1)
    (hRp : frobNorm (Rp - 1) ≤ e)
    (hWm : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm (M * Wm) = frobNorm M) :
    frobNorm ((1 / 2 : ℝ) • (Wp - Wm)) ≤
      frobNorm ((1 / 2 : ℝ) • (Rp * Wp - Rm * Wm)) + B1 +
        e * frobNorm ((1 / 2 : ℝ) • (Wp - Wm)) := by
  have e1 : (1 / 2 : ℝ) • (Wp - Wm) =
      (1 / 2 : ℝ) • (Rp * Wp - Rm * Wm) - ((1 / 2 : ℝ) • (Rp - Rm)) * Wm -
        (Rp - 1) * ((1 / 2 : ℝ) • (Wp - Wm)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      Matrix.one_mul]
    module
  have h1 := frobNorm_sub_le
    ((1 / 2 : ℝ) • (Rp * Wp - Rm * Wm) - ((1 / 2 : ℝ) • (Rp - Rm)) * Wm)
    ((Rp - 1) * ((1 / 2 : ℝ) • (Wp - Wm)))
  have h2 := frobNorm_sub_le ((1 / 2 : ℝ) • (Rp * Wp - Rm * Wm))
    (((1 / 2 : ℝ) • (Rp - Rm)) * Wm)
  have h3 := (frobNorm_mul_le (Rp - 1) ((1 / 2 : ℝ) • (Wp - Wm))).trans
    (mul_le_mul_of_nonneg_right hRp (frobNorm_nonneg _))
  have h4 := congrArg frobNorm e1
  have h5 := hWm ((1 / 2 : ℝ) • (Rp - Rm))
  linarith only [h1, h2, h3, h4, h5, hR1]

/-- The Frobenius norm of a matrix is twice the norm of its half. -/
theorem frobNorm_eq_two_mul_half {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm X = 2 * frobNorm ((1 / 2 : ℝ) • X) := by
  rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- **THE MIDPOINT TUPLE OF A WIRE.** The two fine links of the wire of a coarse link at an
    offset of its face, at the three fine fields `V_bg exp (Mf ± Hf)`, `V_bg exp Mf`, are
    matrices `E` times the wire of the background, with a midpoint tuple of the constants
    `6, 30, 168, 1` whose linear part is the wire curl of the difference field. -/
theorem wire_tuple (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {r_sf_m Hn : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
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
    (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (hH1 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)) ≤ Hn)
    (hH2 : frobNorm (Hf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)) ≤ Hn)
    (h10 : Hn + Hn ≤ 120 * r_sf_m) :
    ∃ Ep Em E0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      (longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 =
          Ep * (longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 ∧
        (longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 =
          Em * (longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 ∧
        (longTwoStep U0 (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 =
          E0 * (longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 ∧
        NormMidTuple_lbrc (120 * r_sf_m) 6 30 168 1 (Hn + Hn) Ep Em E0
          (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) := by
  have hr_nn : 0 ≤ 120 * r_sf_m := mul_nonneg (by norm_num) hr_sf_m_nn
  have hHn_nn : 0 ≤ Hn := (frobNorm_nonneg _).trans hH1
  obtain ⟨hsingle_fwd, -⟩ :=
    link_normMidTuple_fwd_inv_lbrc (carrierRange L) V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ :=
    hsingle_fwd 1 (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
  obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ :=
    hsingle_fwd ((1 : unitaryGroup (Fin L.repDim) ℂ) *
        (V_bg (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)).1)
      (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
  have h1w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
    le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) hH1 hnt1
  have h2w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
    le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) hH2 hnt2
  have h12 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le]) hHn_nn hHn_nn h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [hr_le, hr_nn]) h1w h2w
  have h12w := normMidTuple_weaken_lbrc hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl h12
  have key : ∀ (Uv : Link4D Nf → carrierRange L)
      (E1 E2 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      (1 : unitaryGroup (Fin L.repDim) ℂ).1 *
          (Uv (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)).1.1 =
        E1 * ((1 : unitaryGroup (Fin L.repDim) ℂ) *
          (V_bg (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)).1).1 →
      ((1 : unitaryGroup (Fin L.repDim) ℂ) *
          (V_bg (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)).1).1 *
          (Uv (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)).1.1 =
        E2 * (((1 : unitaryGroup (Fin L.repDim) ℂ) *
          (V_bg (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)).1) *
          (V_bg (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)).1).1 →
      (longTwoStep Uv (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 =
        (E1 * E2) * (longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 :=
    fun Uv E1 E2 g1 g2 ↦ by
      change (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * _ = _ at g1
      rw [Matrix.one_mul] at g1
      change (Uv (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)).1.1 *
          (Uv (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)).1.1 = _
      rw [g1, Matrix.mul_assoc E1, g2, one_mul, Matrix.mul_assoc]
      rfl
  exact ⟨Ep1 * Ep2, Em1 * Em2, E01 * E02, key Up _ _ hp1 hp2, key Um _ _ hm1 hm2,
    key U0 _ _ h01 h02, h12w⟩

/-- At a field whose tree links are the unit, the stapled path of the order one of a coarse
    link at an offset is the wire at the offset. -/
theorem stapledPathHolonomy_one_of_tree {H : Type*} [Group H] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {Uv : Link4D Nf → H}
    (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Uv e = 1) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) :
    stapledPathHolonomy Uv ℓ η 1 = longTwoStep Uv (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
  unfold stapledPathHolonomy
  rw [fwdTransPath_one_of_tree_one_lbrc htr ℓ.1 η,
    fwdTransPath_one_of_tree_one_lbrc htr (shiftSite4D ℓ.1 ℓ.2) η]
  group

/-- At a coarse link that is not active, a field that agrees with the background outside the
    region has the link action and the normaliser of the background. -/
theorem inactive_link_terms_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Uv : Link4D Nf → carrierRange L) (a : ℝ)
    (hExt : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Uv e = V_bg e)
    (ℓ : Link4D Nc) (hℓ : ℓ ∉ regActiveCoarseLinks Nc Λ) (v : carrierRange L) :
    stapledLinkAct (matrixPlaq L) a Uv ℓ v = stapledLinkAct (matrixPlaq L) a V_bg ℓ v ∧
      stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
        stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ := by
  have hnot : ¬ (ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := fun hor ↦
    hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hor⟩)
  have hz : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      Uv (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) :=
    fun ξ ν ↦ hExt _ (by rw [fineBlock4D_blockSite4D]; exact fun h ↦ hnot (Or.inl h))
  have hz1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      Uv (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
        V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) :=
    fun ξ ν ↦ hExt _ (by rw [fineBlock4D_blockSite4D]; exact fun h ↦ hnot (Or.inr h))
  have hact : ∀ w : carrierRange L,
      stapledLinkAct (matrixPlaq L) a Uv ℓ w = stapledLinkAct (matrixPlaq L) a V_bg ℓ w :=
    fun w ↦ by
      simp only [stapledLinkAct_def]
      refine congrArg (fun x ↦ (a / 192) * x) ?_
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ hz hz1 hη σ]
  refine ⟨hact v, ?_⟩
  unfold stapledLinkNorm
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  exact congrArg Real.exp (hact w)
/-! ## Section 9. The kernel term of an active coarse link on the lattice -/

set_option maxHeartbeats 1600000 in
-- The statement welds five statements on file at one coarse link (the lasso bounds, the 192
-- ribbons, the wire tuples, the link action at the sharpness one, the law of the peak); the
-- elaboration of the weld exceeds the default limit.
/-- **THE KERNEL TERM OF AN ACTIVE COARSE LINK.** For a group of the dimension two with the
    law of the peak, on the regional chart of root 852 at a sharpness `a ≥ 4`: if every path
    of the coarse link at the three fine fields is within `ε ≤ 10⁻⁸` of the coarse link, and
    `ρ = 120000 r_sf_m + 10 r_plaq ≤ 10⁻⁸`, then minus the link action plus the logarithm of
    the normaliser at the middle field is at most the mean of the same at the two outer
    fields, less `a / 10⁹` times the squares of the eight wire curls, plus
    `a (K² / 40 + (259251 ε + 272001 r + 1500 r_align + ρ / 10⁷) H²)`, `K` and `H` the two-cell
    norms of the plaquette curls and of the links, `r = 120 r_sf_m`. -/
theorem kernel_active_link_midpoint (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L) (VH : Link4D Nc → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a r_sf_m r_plaq r_align ε : ℝ} (ha : 4 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hralign : 0 ≤ r_align) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hUm_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Um e = 1)
    (hU0_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U0 e = 1)
    (hplaq_col : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (halign_active : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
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
    (ℓ : Link4D Nc) (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ)
    (hnp : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ ε)
    (hnm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ ε)
    (hn0 : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ ε) :
    (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) +
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U0 ℓ)) ≤
      ((-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Up ℓ)) +
        (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Um ℓ))) / 2 -
      a / 10 ^ 9 * (∑ η ∈ faceOffsets4D ℓ.2,
        frobNorm (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) ^ 2) +
      a * (1 / 40 * (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2 +
        (259251 * ε + 272001 * (120 * r_sf_m) + 1500 * r_align +
          (120000 * r_sf_m + 10 * r_plaq) / 10 ^ 7) *
          (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) := by
  have hρ_le : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 1000 := by linarith only [hρ8]
  have hr_le : 120 * r_sf_m ≤ 1 / 1000000 := by linarith only [hρ8, hrplaq]
  have hr0 : 0 ≤ 120 * r_sf_m := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ0 : 0 ≤ 120000 * r_sf_m + 10 * r_plaq := by linarith only [hr_sf_m_nn, hrplaq]
  have hr11 : 120 * r_sf_m ≤ 1 / 10 ^ 11 := by linarith only [hρ8, hrplaq]
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1 := fun e he ↦ by
    rw [hV_tr1 e he]
    rfl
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
  obtain ⟨h10H, hKr, hH_z, -, -, -, -⟩ :=
    lassoPlaq_midpointBounded_lbrc (carrierRange L) hNf V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      ℓ hplaq_cell hV_tree hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hrib : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      MidpointBounded_lbrc (64 * (120000 * r_sf_m + 10 * r_plaq))
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ)
        (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
          116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
            twoCellLinkRms_lbrc hNf Hf ℓ +
          300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2)
        (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
          longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
          longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) := fun η hη σ ↦
    stapledRibbon_midpointBounded_lbrc (carrierRange L) hNf V_bg Up Um U0 Mf Hf hr_sf_m_nn
      hrplaq hρ_le ℓ hplaq_cell hV_tree hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val
      hη σ
  -- the names of the two-cell norms
  set K : ℝ := twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ with hKdef
  set Hn : ℝ := twoCellLinkRms_lbrc hNf Hf ℓ with hHdef
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hH0 : 0 ≤ Hn := Real.sqrt_nonneg _
  have h10 : Hn + Hn ≤ 120 * r_sf_m := by linarith only [h10H, hH0]
  -- the wires
  have hwire : ∀ η ∈ faceOffsets4D ℓ.2,
      frobNorm (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) ≤
          frobNorm ((1 / 2 : ℝ) •
            ((longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 -
              (longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1)) +
            30 * (120 * r_sf_m) * (Hn + Hn) ∧
        frobNorm ((1 / 2 : ℝ) •
            ((longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 -
              (longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1)) ≤
          (Hn + Hn) + 30 * (120 * r_sf_m) * (Hn + Hn) ∧
        frobNorm ((1 / 2 : ℝ) •
            ((longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 +
              (longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1) -
            (longTwoStep U0 (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1) ≤
          (1 / 2 + 1) * (Hn + Hn) ^ 2 + 168 * (120 * r_sf_m) * (Hn + Hn) ^ 2 := by
    intro η hη
    have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hH2 : frobNorm (Hf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)) ≤ Hn := by
      rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
      exact hH_z _ ℓ.2
    obtain ⟨Ep, Em, E0, ep, em, e0, ht⟩ := wire_tuple L V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ η (hH_z η ℓ.2) hH2 h10
    have hb := normMidTuple_bounds ht
      (longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1
    rw [← ep, ← em, ← e0] at hb
    exact hb
  -- the reference wire and the element of the coarse link
  have hη₀ : (fun _ : Fin 4 ↦ false) ∈ faceOffsets4D ℓ.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hz0 : blockSite4D (Nf := Nf) ℓ.1 (fun _ ↦ false) = dblSite4D (Nf := Nf) ℓ.1 :=
    blockSite4D_zeroParity ℓ.1
  obtain ⟨-, hL1, hL2⟩ := hwire _ hη₀
  rw [hz0] at hL1 hL2
  set v : carrierRange L := VH ℓ with hvdef
  set Lp : carrierRange L := longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 with hLp
  set Lm : carrierRange L := longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 with hLm
  set L0 : carrierRange L := longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 with hL0
  have hW1 : frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * v).1.1 - (Lm⁻¹ * v).1.1)) ≤
      (Hn + Hn) + 30 * (120 * r_sf_m) * (Hn + Hn) := by
    rw [frobNorm_half_inv_mul_sub]
    exact hL1
  have hW2 : frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * v).1.1 + (Lm⁻¹ * v).1.1) - (L0⁻¹ * v).1.1) ≤
      (1 / 2 + 1) * (Hn + Hn) ^ 2 + 168 * (120 * r_sf_m) * (Hn + Hn) ^ 2 := by
    rw [frobNorm_half_inv_mul_add_sub]
    exact hL2
  -- every path matrix is a ribbon times the reference wire against the coarse link
  have hsplit : ∀ P Lw : carrierRange L,
      ((P⁻¹ * v).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        (P⁻¹ * Lw).1.1 * (Lw⁻¹ * v).1.1 := fun P Lw ↦ by
    have e : P⁻¹ * v = (P⁻¹ * Lw) * (Lw⁻¹ * v) := by group
    exact congrArg (fun g : carrierRange L ↦ g.1.1) e
  have hmean : ∀ (Uv : Link4D Nf → carrierRange L) (Lw : carrierRange L),
      pathMeanMat L Uv ℓ v =
        pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Uv ℓ η σ)⁻¹ * Lw).1.1) *
          (Lw⁻¹ * v).1.1 := fun Uv Lw ↦ by
    rw [← pathMean_mul_right]
    exact congrArg (pathMean ℓ.2) (funext fun η ↦ funext fun σ ↦ hsplit _ Lw)
  -- the ribbons: first and second differences of the means
  have hR1 : frobNorm ((1 / 2 : ℝ) •
      (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) -
        pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1))) ≤
      216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn := by
    rw [← pathMean_sub, ← pathMean_smul]
    exact frobNorm_pathMean_le ℓ.2 _ fun η hη σ ↦ (hrib η hη σ).2.1
  have hR2 : frobNorm ((1 / 2 : ℝ) •
      (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) +
        pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1)) -
      pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * L0).1.1)) ≤
      1810 * K ^ 2 + 116100 * K * Hn +
        300000 * (120000 * r_sf_m + 10 * r_plaq) * Hn ^ 2 := by
    rw [← pathMean_add, ← pathMean_smul, ← pathMean_sub]
    exact frobNorm_pathMean_le ℓ.2 _ fun η hη σ ↦ (hrib η hη σ).2.2
  have hWu : ∀ (Lw : carrierRange L) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (M * (Lw⁻¹ * v).1.1) = frobNorm M := fun Lw M ↦
    frobNorm_unitary_mul_right M (Lw⁻¹ * v).1
  -- the three means of the paths
  have hA := frobNorm_pathMeanMat_sub_one_le L Up ℓ v hnp
  have hB := frobNorm_pathMeanMat_sub_one_le L Um ℓ v hnm
  have h0 := frobNorm_pathMeanMat_sub_one_le L U0 ℓ v hn0
  have hA2 := frobNorm_pathMeanMat_sq_le L hd2 Up ℓ v
  have hB2 := frobNorm_pathMeanMat_sq_le L hd2 Um ℓ v
  have hD : frobNorm ((1 / 2 : ℝ) • (pathMeanMat L Up ℓ v + pathMeanMat L Um ℓ v) -
      pathMeanMat L U0 ℓ v) ≤
      1810 * K ^ 2 + 116100 * K * Hn + 300000 * (120000 * r_sf_m + 10 * r_plaq) * Hn ^ 2 +
        ((1 / 2 + 1) * (Hn + Hn) ^ 2 + 168 * (120 * r_sf_m) * (Hn + Hn) ^ 2) +
        (216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn) *
          ((Hn + Hn) + 30 * (120 * r_sf_m) * (Hn + Hn)) := by
    rw [hmean Up Lp, hmean Um Lm, hmean U0 L0]
    exact frobNorm_prod_second_diff_le _ _ _ _ _ _ hR1 hR2 hW1 hW2 (hWu Lp) (hWu Lm)
      (fun M ↦ frobNorm_pathMean_range_mul_le L ℓ.2
        (fun η σ ↦ (stapledPathHolonomy U0 ℓ η σ)⁻¹ * L0) M)
  -- the difference of the real traces of the two outer means
  have hpair : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((1 / 2 : ℝ) • (((stapledPathHolonomy Up ℓ η σ)⁻¹ * v).1.1 -
        ((stapledPathHolonomy Um ℓ η σ)⁻¹ * v).1.1)) ≤
      216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn +
        frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * v).1.1 - (Lm⁻¹ * v).1.1)) := fun η hη σ ↦ by
    rw [hsplit (stapledPathHolonomy Up ℓ η σ) Lp, hsplit (stapledPathHolonomy Um ℓ η σ) Lm]
    have h := frobNorm_prod_first_diff_le
      (((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1)
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1) ((Lp⁻¹ * v).1.1) ((Lm⁻¹ * v).1.1)
      (hWu Lp)
      (fun M ↦ (frobNorm_unitary_mul_left ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1 M).le)
    linarith only [h, (hrib η hη σ).2.1]
  have htΔ : |(Matrix.trace (pathMeanMat L Up ℓ v)).re -
      (Matrix.trace (pathMeanMat L Um ℓ v)).re| ≤
      2 * ε * (216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn +
        ((Hn + Hn) + 30 * (120 * r_sf_m) * (Hn + Hn))) := by
    refine abs_trace_re_pathMean_sub_le ℓ.2 _ _ fun η hη σ ↦ ?_
    have h1 := abs_matrixPlaq_sub_le_near L ((stapledPathHolonomy Up ℓ η σ)⁻¹ * v)
      ((stapledPathHolonomy Um ℓ η σ)⁻¹ * v) (hnp η hη σ) (hnm η hη σ)
    have h2 := frobNorm_eq_two_mul_half (((stapledPathHolonomy Up ℓ η σ)⁻¹ * v).1.1 -
      ((stapledPathHolonomy Um ℓ η σ)⁻¹ * v).1.1)
    have h3 := hpair η hη σ
    have h4 : ε * frobNorm (((stapledPathHolonomy Up ℓ η σ)⁻¹ * v).1.1 -
        ((stapledPathHolonomy Um ℓ η σ)⁻¹ * v).1.1) ≤
        ε * (2 * (216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn +
          ((Hn + Hn) + 30 * (120 * r_sf_m) * (Hn + Hn)))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, h3, hW1]) hε0
    have h5 : |matrixPlaq L ((stapledPathHolonomy Up ℓ η σ)⁻¹ * v) -
        matrixPlaq L ((stapledPathHolonomy Um ℓ η σ)⁻¹ * v)| ≤
        2 * ε * (216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn +
          ((Hn + Hn) + 30 * (120 * r_sf_m) * (Hn + Hn))) := by
      linarith only [h1, h4]
    exact h5
  -- the midpoint of the real traces, from the link action at the sharpness one
  have hsw0 : 0 ≤ ∑ η ∈ faceOffsets4D ℓ.2,
      frobNorm (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hact : -stapledLinkAct (matrixPlaq L) 1 U0 ℓ v ≤
      (-stapledLinkAct (matrixPlaq L) 1 Up ℓ v +
        -stapledLinkAct (matrixPlaq L) 1 Um ℓ v) / 2 -
      1 / 384 * (∑ η ∈ faceOffsets4D ℓ.2,
        frobNorm (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) ^ 2) +
      100 * 1 * (1088 * (L.repDim : ℝ) * (120 * r_sf_m) + 12 * r_align) * Hn ^ 2 :=
    stapledLinkAct_active_midpoint_lbrc (carrierRange L) hNf Λ V_bg Up Um U0 VH Mf Hf
      zero_le_one hr_sf_m_nn hralign hr_le hV_tr1 hUp_tr1 hUm_tr1 hU0_tr1 halign_active
      hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
  rw [hd2, stapledLinkAct_eq_trace_pathMeanMat, stapledLinkAct_eq_trace_pathMeanMat,
    stapledLinkAct_eq_trace_pathMeanMat] at hact
  have htD : ((Matrix.trace (pathMeanMat L Up ℓ v)).re +
      (Matrix.trace (pathMeanMat L Um ℓ v)).re) / 2 -
      (Matrix.trace (pathMeanMat L U0 ℓ v)).re ≤
      100 * (1088 * 2 * (120 * r_sf_m) + 12 * r_align) * Hn ^ 2 := by
    linarith only [hact, hsw0]
  have he30 : 0 ≤ 100 * (1088 * 2 * (120 * r_sf_m) + 12 * r_align) * Hn ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hr0, hralign])) (sq_nonneg Hn)
  obtain ⟨hδ0, hδ⟩ := kernel_delta_le hK0 hH0 hr0 hρ0 hr11 hρ8
  have hb2 := kernel_b_sq_le hK0 hH0 hr0 hρ0 hr11 hρ8
  have hC := kernel_matrix_midpoint hd2 (pathMeanMat L Up ℓ v) (pathMeanMat L Um ℓ v)
    (pathMeanMat L U0 ℓ v) ha hε0 (by linarith only [hε8]) hδ0 he30 hA hB h0 hA2 hB2 hD htΔ
    htD
  -- the half difference of the reference wire against the difference of the means
  have hRp1 : frobNorm
      (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) - 1) ≤
      2 * ε := by
    have e : pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) - 1 =
        pathMean ℓ.2 fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1 - 1 := by
      rw [pathMean_sub, pathMean_const]
    rw [e]
    refine frobNorm_pathMean_le ℓ.2 _ fun η hη σ ↦ ?_
    have h1 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy Up ℓ η σ) Lp
    have h2 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy Up ℓ η σ) v
    have h3 := frobNorm_inv_mul_sub_one L Lp v
    have h4 : frobNorm ((Lp⁻¹ * v).1.1 - 1) ≤ ε := by
      have h5 := hnp _ hη₀ 1
      rw [stapledPathHolonomy_one_of_tree hUp_tr1 ℓ, hz0] at h5
      exact h5
    have h6 := frobNorm_add_le (Lp.1.1 - v.1.1) (v.1.1 - (stapledPathHolonomy Up ℓ η σ).1.1)
    rw [sub_add_sub_cancel] at h6
    have h7 := frobNorm_sub_rev Lp.1.1 v.1.1
    have h8 := hnp η hη σ
    linarith only [h1, h2, h3, h4, h6, h7, h8]
  have hω := frobNorm_right_factor_le
    (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1))
    (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1))
    ((Lp⁻¹ * v).1.1) ((Lm⁻¹ * v).1.1) hR1 hRp1 (hWu Lm)
  rw [← hmean Up Lp, ← hmean Um Lm] at hω
  have hnΔ := frobNorm_eq_two_mul_half (pathMeanMat L Up ℓ v - pathMeanMat L Um ℓ v)
  have hwη : ∀ η ∈ faceOffsets4D ℓ.2,
      frobNorm (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) ≤
        (216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn) +
          frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * v).1.1 - (Lm⁻¹ * v).1.1)) +
          30 * (120 * r_sf_m) * (Hn + Hn) := fun η hη ↦ by
    have h1 := (hwire η hη).1
    have h2 := hpair η hη 1
    rw [stapledPathHolonomy_one_of_tree hUp_tr1 ℓ η,
      stapledPathHolonomy_one_of_tree hUm_tr1 ℓ η,
      frobNorm_half_inv_mul_sub L (longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2)
        (longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) v] at h2
    linarith only [h1, h2]
  have hSW : (∑ η ∈ faceOffsets4D ℓ.2,
      frobNorm (wire1Curl_lbrc (fun e ↦ (V_bg e).1) Hf ℓ η) ^ 2) ≤
      8 * ((216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn) +
        frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * v).1.1 - (Lm⁻¹ * v).1.1)) +
        30 * (120 * r_sf_m) * (Hn + Hn)) ^ 2 := by
    have h := Finset.sum_le_sum fun η (hη : η ∈ faceOffsets4D ℓ.2) ↦
      pow_le_pow_left₀ (frobNorm_nonneg _) (hwη η hη) 2
    rw [Finset.sum_const, card_faceOffsets4D, nsmul_eq_mul] at h
    exact h.trans_eq (by norm_num)
  have hSW' := kernel_wire_sum_le
    (nΔ := frobNorm (pathMeanMat L Up ℓ v - pathMeanMat L Um ℓ v)) hK0 hH0 hr0 hρ0 hε8
    (frobNorm_nonneg _) (by linarith only [hω, hnΔ]) hSW
  -- the kernel terms in the closed form
  have hposA : 0 < halfRad (pathMeanMat L Up ℓ v) := by
    have h := (abs_le.mp ((abs_halfRad_sub_one_le hd2 (pathMeanMat L Up ℓ v)).trans hA)).1
    linarith only [h, hε8]
  have hposB : 0 < halfRad (pathMeanMat L Um ℓ v) := by
    have h := (abs_le.mp ((abs_halfRad_sub_one_le hd2 (pathMeanMat L Um ℓ v)).trans hB)).1
    linarith only [h, hε8]
  have hpos0 : 0 < halfRad (pathMeanMat L U0 ℓ v) := by
    have h := (abs_le.mp ((abs_halfRad_sub_one_le hd2 (pathMeanMat L U0 ℓ v)).trans h0)).1
    linarith only [h, hε8]
  rw [kernel_term_eq L hlaw a U0 ℓ v hpos0, kernel_term_eq L hlaw a Up ℓ v hposA,
    kernel_term_eq L hlaw a Um ℓ v hposB]
  exact kernel_link_arith ha hε0 hε8 hr0 (by linarith only [hrplaq]) hρ8 hK0 hKr hH0 h10H hb2
    hδ0 hδ he30 (le_of_eq (by ring)) hSW' hC
/-! ## Section 10. The sums over the coarse links and the constants of the region -/

/-- The sum over a finite type of a bound of the shape of the kernel term of a link. -/
theorem sum_link_bound {ι : Type*} [Fintype ι] (T0 Tp Tm SW Kq Hq : ι → ℝ) (a c : ℝ)
    (h : ∀ i, T0 i ≤ (Tp i + Tm i) / 2 - a / 10 ^ 9 * SW i +
      a * (1 / 40 * Kq i + c * Hq i)) :
    ∑ i, T0 i ≤ ((∑ i, Tp i) + (∑ i, Tm i)) / 2 - a / 10 ^ 9 * (∑ i, SW i) +
      a * (1 / 40 * (∑ i, Kq i) + c * (∑ i, Hq i)) := by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ h i
  have e1 : ∀ i, (Tp i + Tm i) / 2 - a / 10 ^ 9 * SW i + a * (1 / 40 * Kq i + c * Hq i) =
      1 / 2 * Tp i + 1 / 2 * Tm i - a / 10 ^ 9 * SW i + a / 40 * Kq i + a * c * Hq i :=
    fun i ↦ by ring
  have e : (∑ i, ((Tp i + Tm i) / 2 - a / 10 ^ 9 * SW i + a * (1 / 40 * Kq i + c * Hq i))) =
      ((∑ i, Tp i) + (∑ i, Tm i)) / 2 - a / 10 ^ 9 * (∑ i, SW i) +
        a * (1 / 40 * (∑ i, Kq i) + c * (∑ i, Hq i)) := by
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  exact hs.trans_eq e

/-- The kernel term of a coarse link that is not active: the three fine fields give one link
    action and one normaliser, and the squares of the wires are paid by the remainder of the
    link action. -/
theorem kernel_inactive_arith {a ε r ρ ra K H SW A N : ℝ} (ha : 0 ≤ a) (hε0 : 0 ≤ ε)
    (hr0 : 0 ≤ r) (hρ0 : 0 ≤ ρ) (hra : 0 ≤ ra)
    (hact : -A ≤ (-A + -A) / 2 - a / 384 * SW +
      100 * a * (1088 * 2 * r + 12 * ra) * H ^ 2) :
    -A + N ≤ ((-A + N) + (-A + N)) / 2 - a / 10 ^ 9 * SW +
      a * (1 / 40 * K ^ 2 + (259251 * ε + 272001 * r + 1500 * ra + ρ / 10 ^ 7) * H ^ 2) := by
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
  have q1 : 0 ≤ a * (ε * H ^ 2) := mul_nonneg ha (mul_nonneg hε0 hH2)
  have q2 : 0 ≤ a * (r * H ^ 2) := mul_nonneg ha (mul_nonneg hr0 hH2)
  have q3 : 0 ≤ a * (ρ * H ^ 2) := mul_nonneg ha (mul_nonneg hρ0 hH2)
  have q4 : 0 ≤ a * (ra * H ^ 2) := mul_nonneg ha (mul_nonneg hra hH2)
  have q5 : 0 ≤ a * K ^ 2 := mul_nonneg ha (sq_nonneg K)
  linarith only [hact, q1, q2, q3, q4, q5]

/-- The coefficient of the errors of the region against the cap: with
    `r_sf_m + r_plaq + r_align ≤ a_ker / 10¹⁸` and `a_ker ≤ 1` the errors of the Wilson part
    and of the kernel terms are at most `17 / (48·10⁹)` of the sharpness `a_ker β`. -/
theorem sharp_error_coeff_le {a_ker β r_sf_m r_plaq r_align : ℝ} (ha0 : 0 < a_ker)
    (ha1 : a_ker ≤ 1) (hβ : 0 ≤ β) (h0 : 0 ≤ r_sf_m) (h1 : 0 ≤ r_plaq) (h2 : 0 ≤ r_align)
    (hcap : r_sf_m + r_plaq + r_align ≤ a_ker / 10 ^ 18) :
    96 * β * (285 * 2 * (120 * r_sf_m) + 8 * r_plaq) +
        8 * (a_ker * β) * (259251 * (2 * r_align + 15 / 2 * r_sf_m) +
          272001 * (120 * r_sf_m) + 1500 * r_align +
          (120000 * r_sf_m + 10 * r_plaq) / 10 ^ 7) ≤
      a_ker * β * (17 / (48 * 10 ^ 9)) := by
  have hab : 0 ≤ a_ker * β := mul_nonneg ha0.le hβ
  have p1 : 0 ≤ β * r_sf_m := mul_nonneg hβ h0
  have p2 : 0 ≤ β * r_plaq := mul_nonneg hβ h1
  have p3 : 0 ≤ β * r_align := mul_nonneg hβ h2
  have q1 : 0 ≤ a_ker * β * r_sf_m := mul_nonneg hab h0
  have q2 : 0 ≤ a_ker * β * r_plaq := mul_nonneg hab h1
  have q3 : 0 ≤ a_ker * β * r_align := mul_nonneg hab h2
  have hb := mul_le_mul_of_nonneg_left hcap hβ
  have hc := mul_le_mul_of_nonneg_left hcap hab
  have hd : a_ker * β * a_ker ≤ a_ker * β := mul_le_of_le_one_right hab ha1
  linarith only [hab, p1, p2, p3, q1, q2, q3, hb, hc, hd]

/-- The assembly of the three parts of the chart potential at a sharpness of the order one:
    the Jacobian, the Wilson part and the kernel terms, with the coercivity of the plaquette
    curls and the wires over the links. -/
theorem sharp_assembly_arith {β a SP SW SH kJ cW cH W0 Wp Wm T0 Tp Tm J0 Jp Jm : ℝ}
    (ha0 : 0 ≤ a) (haβ : a ≤ β) (hSP : 0 ≤ SP) (hSH : 0 ≤ SH)
    (hjac : J0 ≤ (Jp + Jm) / 2 - kJ)
    (hwil : W0 ≤ (Wp + Wm) / 2 - β / 2 * SP + cW * SH)
    (hker : T0 ≤ (Tp + Tm) / 2 - a / 10 ^ 9 * SW + a * (1 / 40 * (8 * SP) + cH * (8 * SH)))
    (hco : SH ≤ 896 * SP + 3 / 2 * SW)
    (hE : cW + 8 * a * cH ≤ a * (17 / (48 * 10 ^ 9))) :
    W0 + T0 + J0 ≤ ((Wp + Tp + Jp) + (Wm + Tm + Jm)) / 2 -
      (a / (32 * 10 ^ 8) * SH + kJ) := by
  have h1 := mul_le_mul_of_nonneg_right hE hSH
  have h2 := mul_le_mul_of_nonneg_left hco
    (div_nonneg ha0 (by norm_num) : (0 : ℝ) ≤ a / (15 * 10 ^ 8))
  have h3 := mul_le_mul_of_nonneg_right haβ hSP
  have q := mul_nonneg ha0 hSP
  linarith only [hjac, hwil, hker, h1, h2, h3, q]

/-! ## Section 11. Midpoint convexity of the regional chart potential at a sharpness of the
    order one -/

/-- The modulus of the chart potential of the stapled block step at a sharpness of the order
    one: `(a_ker β / 8) / (2·10⁸) + killingRatio L / 48`. -/
def kappaSharpChart (L : IsCompactConnectedSimpleLieGroup G) (a_ker β : ℝ) : ℝ :=
  a_ker * β / 8 * (1 / (2 * 10 ^ 8)) + killingRatio L / 48

/-- **THE STATEMENT.** Midpoint convexity of the regional chart potential of the stapled block
    step with the modulus `kappaSharpChart`, at every sharpness `a_ker β` with
    `0 < a_ker ≤ 1` and `a_ker β ≥ 4`, on the box of the half side `r_sf` with
    `2 √m r_sf + r_plaq + r_align ≤ a_ker / 10¹⁸`, the background small on the plaquettes of
    the collar (`2 r_plaq`) and aligned on the active coarse links (`2 r_align`). It is the
    statement of root 852 with the window `a_ker ≤ 1 / (10¹⁷ d²)` and the cap
    `sharpNonTreeCoercivityConst a_ker / (10¹² d)` replaced. -/
def SharpChartConvexity (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a_ker β r_sf r_plaq r_align : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (V : Link4D Nc → G),
      0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * β →
      0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
          2 * r_plaq) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
        ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
        ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
            carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
        a_ker / 10 ^ 18 →
      0 < kappaSharpChart L a_ker β ∧
      Continuous (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) ∧
      ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V
            (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
          (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V x_Λ +
            regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V y_Λ) / 2 -
            (kappaSharpChart L a_ker β / 8) *
              ∑ i : Fin (regBlockFibreDim L hNf Λ), (x_Λ i - y_Λ i) ^ 2

set_option maxHeartbeats 1600000 in
-- The proof follows the regional proof of root 852 with the kernel terms of the coarse links
-- taken in the closed form of the law of the peak; its elaboration exceeds the default limit
-- as that proof does.
/-- **MIDPOINT CONVEXITY OF THE REGIONAL CHART POTENTIAL AT A SHARPNESS OF THE ORDER ONE.**
    For a group of the dimension two whose normalisers obey the law of the peak, the chart
    potential of the stapled block step is midpoint convex with the modulus
    `(a_ker β / 8) / (2·10⁸) + killingRatio L / 48` at every `0 < a_ker ≤ 1` with
    `a_ker β ≥ 4`, on the box with `2 √m r_sf + r_plaq + r_align ≤ a_ker / 10¹⁸`. -/
theorem sharpChartConvexity_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) : SharpChartConvexity L := by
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
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align W_bg_Λ W_out V
    ha_pos ha_one ha4 hrsf hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  have hβ_pos : 0 < β := by
    rcases lt_or_ge 0 β with h | h
    · exact h
    · exfalso
      have h1 : a_ker * β ≤ a_ker * 0 := mul_le_mul_of_nonneg_left h ha_pos.le
      rw [mul_zero] at h1
      linarith only [h1, ha4]
  have hβ : 0 ≤ β := hβ_pos.le
  have hκ_pos : 0 < kappaSharpChart L a_ker β := by
    unfold kappaSharpChart
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (mul_nonneg ha_pos.le hβ) (by norm_num)) (by norm_num))
      (div_pos (killingRatio_pos L) (by norm_num))
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set D_Λ := regBlockFibreDim L hNf Λ
  set a := a_ker * β
  set W_bg := patchNonTree hNf Λ W_bg_Λ W_out
  set V_bg := nonTreeBgToGroupField L W_bg
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, hemb_ext⟩ :=
    embedRegChartVec_laws L hNf Λ
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hslice_c : ∀ k : Fin K,
      Continuous (fun v : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice v k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        (hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hW_cont : Continuous (stapledChartNegLogDensity L Nc Nf a β W_bg V) := by
    unfold stapledChartNegLogDensity
    have hw_c : Continuous (fun v : Fin D → ℝ ↦
        -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) := by
      unfold wilsonAction4D
      exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hH_cont.comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))).neg
    have hker_c : Continuous (fun v : Fin D → ℝ ↦
        Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg v) (fun ℓ ↦ carrierOnto L (V ℓ)))) :=
      ((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (V ℓ))).comp hgrp_c).log
        (fun _ ↦ (stapledBlockKer_pos H hH_cont a _ _).ne')
    have hjac_c : Continuous (fun v : Fin D → ℝ ↦
        ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
      continuous_finsetSum _ fun k _ ↦
        (continuous_const.max ((continuous_jacEucl H hCl).comp (hslice_c k))).log
          (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)
            (le_max_left _ _)).ne')
    exact (hw_c.sub hker_c).sub hjac_c
  have hWreg_cont : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V) :=
    hW_cont.comp hemb_c
  refine ⟨hκ_pos, hWreg_cont, fun x_Λ y_Λ hx_Λ hy_Λ ↦ ?_⟩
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
  unfold regStapledChartNegLogDensity
  change stapledChartNegLogDensity L Nc Nf a β W_bg V (embedRegChartVec L hNf Λ mid_Λ) ≤
    (stapledChartNegLogDensity L Nc Nf a β W_bg V x +
      stapledChartNegLogDensity L Nc Nf a β W_bg V y) / 2 -
      (kappaSharpChart L a_ker β / 8) * ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2
  rw [hmid_eq, ← hdiff_norm_eq]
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
  set VH : Link4D Nc → H := fun ℓ ↦ carrierOnto L (V ℓ)
  have hW_expand : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      stapledChartNegLogDensity L Nc Nf a β W_bg V v =
        (-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) +
          (∑ ℓ : Link4D Nc,
            (-stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) +
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
    fun {v} hv ↦ by
      unfold stapledChartNegLogDensity
      dsimp only
      have hlog_ker : Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg v) VH) =
          ∑ ℓ : Link4D Nc,
            (stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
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
  rw [hW_expand hmid_in, hW_expand hx, hW_expand hy]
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
  set V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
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
  have hcap_sum : r_sf_m + r_plaq + r_align ≤ a_ker / 10 ^ 18 := hr_cap
  have hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8 := by
    linarith only [hcap_sum, ha_one, hr_sf_m_nn, hrplaq, hralign]
  have hr_le : 120 * r_sf_m ≤ 1 / 1000000 := by linarith only [hρ8, hrplaq]
  have hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1 := fun e he ↦
    extendTreeOne_mem_tree_lbrc _ he
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1 := fun e he ↦ by
    dsimp only [V_u]; rw [hV_tr1 e he]; rfl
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
  have hwil_mid := wilsonAction4D_collar_midpoint_lbrc H hNf Λ V_bg Up Um U0 Mf Hf hβ
    hr_sf_m_nn hrplaq hr_le hplaq_col hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hact_pt : ∀ ℓ : Link4D Nc,
      (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ)) ≤
        ((-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ)) +
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ))) / 2 -
        (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
        100 * a * (1088 * (d : ℝ) * (120 * r_sf_m) + 12 * r_align) *
          (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 :=
    fun ℓ ↦ stapledLinkAct_active_midpoint_lbrc H hNf Λ V_bg Up Um U0 VH Mf Hf ha_nn
      hr_sf_m_nn hralign hr_le hV_tr1 (hUv_tree x) (hUv_tree y) (hUv_tree mid)
      halign_act hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
  have hcoercive := nonTree_covPlaq_wire1_coercive_lbrc hNf hV_tree hH_tree
  obtain ⟨hK_rms_sum, hH_rms_sum⟩ := twoCellRms_sum_sq_eq_lbrc hNf V_u Hf
  have hd2' : (d : ℝ) = 2 := hd2
  -- the three fine fields are near the background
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
  have hnear : ∀ (Uv : Link4D Nf → H),
      (∀ e : Link4D Nf, frobNorm ((Uv e).1.1 - (V_bg e).1.1) ≤
        3 / 2 * (Real.sqrt (m : ℝ) * r_sf)) →
      ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy Uv ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤
          2 * r_align + 15 / 2 * r_sf_m := fun Uv hUv ℓ hℓ η hη σ ↦ by
    have h1 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy Uv ℓ η σ) (VH ℓ)
    have h2 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy V_bg ℓ η σ) (VH ℓ)
    have h3 : frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤
        2 * r_align := halign_act ℓ hℓ η hη σ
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
  have hεn8 : 2 * r_align + 15 / 2 * r_sf_m ≤ 1 / 10 ^ 8 := by
    linarith only [hcap_sum, ha_one, hr_sf_m_nn, hrplaq, hralign]
  -- the kernel term of every coarse link
  have hker_pt : ∀ ℓ : Link4D Nc,
      (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ)) ≤
        ((-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ)) +
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ))) / 2 -
        a / 10 ^ 9 * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
        a * (1 / 40 * (twoCellPlaqRms_lbrc hNf V_u Hf ℓ) ^ 2 +
          (259251 * (2 * r_align + 15 / 2 * r_sf_m) + 272001 * (120 * r_sf_m) +
            1500 * r_align + (120000 * r_sf_m + 10 * r_plaq) / 10 ^ 7) *
            (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) := fun ℓ ↦ by
    by_cases hℓ_act : ℓ ∈ regActiveCoarseLinks Nc Λ
    · exact kernel_active_link_midpoint L hd2 hlaw hNf Λ V_bg Up Um U0 VH Mf Hf ha4
        hr_sf_m_nn hrplaq hralign hεn0 hεn8 hρ8 hV_tr1 (hUv_tree x) (hUv_tree y)
        (hUv_tree mid) hplaq_col halign_act hExt_eq hH_tree hMH_norm hHf_skew hUp_val
        hUm_val hU0_val ℓ hℓ_act (hnear Up hlinkp ℓ hℓ_act) (hnear Um hlinkm ℓ hℓ_act)
        (hnear U0 hlink0 ℓ hℓ_act)
    · have e1 : stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) =
            stapledLinkAct (matrixPlaq L) a V_bg ℓ (VH ℓ) ∧
          stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ =
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ :=
        inactive_link_terms_eq L hNf Λ V_bg Up a (fun e he ↦ (hExt_eq e he).1) ℓ hℓ_act
          (VH ℓ)
      have e2 : stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) =
            stapledLinkAct (matrixPlaq L) a V_bg ℓ (VH ℓ) ∧
          stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ =
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ :=
        inactive_link_terms_eq L hNf Λ V_bg Um a (fun e he ↦ (hExt_eq e he).2.1) ℓ hℓ_act
          (VH ℓ)
      have e3 : stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) =
            stapledLinkAct (matrixPlaq L) a V_bg ℓ (VH ℓ) ∧
          stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ =
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ :=
        inactive_link_terms_eq L hNf Λ V_bg U0 a (fun e he ↦ (hExt_eq e he).2.2.1) ℓ hℓ_act
          (VH ℓ)
      have h := hact_pt ℓ
      rw [e1.1, e2.1, e3.1, hd2'] at h
      rw [e1.1, e2.1, e3.1, e1.2, e2.2, e3.2]
      exact kernel_inactive_arith ha_nn hεn0 (mul_nonneg (by norm_num) hr_sf_m_nn)
        (by linarith only [hr_sf_m_nn, hrplaq]) hralign h
  -- the sum over the coarse links
  have hker_sum := sum_link_bound
    (fun ℓ : Link4D Nc ↦ -stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) +
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ))
    (fun ℓ : Link4D Nc ↦ -stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) +
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ))
    (fun ℓ : Link4D Nc ↦ -stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) +
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ))
    (fun ℓ : Link4D Nc ↦ ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)
    (fun ℓ : Link4D Nc ↦ (twoCellPlaqRms_lbrc hNf V_u Hf ℓ) ^ 2)
    (fun ℓ : Link4D Nc ↦ (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) a
    (259251 * (2 * r_align + 15 / 2 * r_sf_m) + 272001 * (120 * r_sf_m) + 1500 * r_align +
      (120000 * r_sf_m + 10 * r_plaq) / 10 ^ 7) hker_pt
  beta_reduce at hker_sum
  rw [hK_rms_sum, hH_rms_sum] at hker_sum
  set S_P : ℝ := ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2
  set S_W : ℝ :=
    ∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2
  set S_H : ℝ := ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2
  have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH_nn : 0 ≤ S_H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hwil_mid' :
      (-wilsonAction4D (matrixPlaq L) β U0) ≤
        ((-wilsonAction4D (matrixPlaq L) β Up) +
          (-wilsonAction4D (matrixPlaq L) β Um)) / 2 -
          (β / 2) * S_P +
          96 * β * (285 * (d : ℝ) * (120 * r_sf_m) + 8 * r_plaq) * S_H := hwil_mid
  rw [hd2'] at hwil_mid'
  have haβ : a ≤ β := by
    have h := mul_le_mul_of_nonneg_right ha_one hβ
    rw [one_mul] at h
    exact h
  have hE := sharp_error_coeff_le ha_pos ha_one hβ hr_sf_m_nn hrplaq hralign hcap_sum
  have hκ_expand : (kappaSharpChart L a_ker β / 8) * (∑ i : Fin D, (x i - y i) ^ 2) =
      a / (32 * 10 ^ 8) * S_H + (killingRatio L / 384) * (∑ i : Fin D, (x i - y i) ^ 2) := by
    unfold kappaSharpChart
    rw [hHf_parseval]
    dsimp only [a]
    ring
  rw [hκ_expand]
  exact sharp_assembly_arith ha_nn haβ hSP_nn hSH_nn hjac_sum hwil_mid' hker_sum hcoercive hE

/-- **SU(2).** The normalisers of SU(2) obey the law of the peak (root 2109) and its dimension
    is two: the chart potential of the stapled block step of SU(2) is midpoint convex with the
    modulus `(a_ker β / 8) / (2·10⁸) + killingRatio / 48` at every `0 < a_ker ≤ 1` with
    `a_ker β ≥ 4`, on the box with `2 √3 r_sf + r_plaq + r_align ≤ a_ker / 10¹⁸`. -/
theorem su2_sharpChartConvexity : SharpChartConvexity su2IsCompactConnectedSimpleLieGroup :=
  sharpChartConvexity_of_peakNormaliserLaw su2IsCompactConnectedSimpleLieGroup
    (by
      change ((2 : ℕ) : ℝ) = 2
      norm_num)
    su2_peakNormaliserLaw

end

end Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
