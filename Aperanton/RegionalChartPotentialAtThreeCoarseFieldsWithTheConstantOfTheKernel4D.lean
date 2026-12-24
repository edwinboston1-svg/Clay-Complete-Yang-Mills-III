/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
import Aperanton.SharpMidpointOfTheKernelTermOfACoarseLinkByTheSlopeOfThePeak4D
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
/-!
# The regional chart potential at three coarse fields with the constant of the kernel

Namespace
`Aperanton.RegionalChartPotentialAtThreeCoarseFieldsWithTheConstantOfTheKernel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`kernel_joint_link_midpoint_sharp` (root 2434), the kernel term of one coarse link at three
pairs with the coefficient `(a - 5 / 2) / 8 · (1 - 4 ε²)` of the squared distance of the two
means of the paths; the regional statements `kernel_joint_region_midpoint`,
`threePart_joint_region_midpoint` (root 2337) and `RegChartJointMidpoint` (root 2358), which
hold the coefficient `a / 32`; the core `stap_defect_core` and the statement
`RegChartStapDefectAt L kap` of root 2437; `PeakNormaliserLaw` (root 2132).

## What it proves

1. `kS`, `jointLinkErrS`, `kS_nonneg`: the coefficient `kS a ε = (a - 5 / 2) / 8 · (1 - 4 ε²)`
   and the error of a link (`jointLinkErr` of root 2337 with its first term twice);
   `0 ≤ kS a ε` for `a ≥ 4`, `0 ≤ ε ≤ 10⁻⁸`.
2. `kernel_joint_region_midpoint_sharp`, `threePart_joint_region_midpoint_sharp`: the
   statements of root 2337 for the kernel terms of a region at three pairs and for the
   three-part potential, with `kS a ε` in the place of `a / 32` and `jointLinkErrS` in the
   place of `jointLinkErr`; the hypothesis on the tree links of the first outer field is not
   asked.
3. `RegChartJointMidpointSharp`, `regChart_joint_midpoint_sharp_of_peakNormaliserLaw`,
   `su2_regChart_joint_midpoint_sharp`: THE JOINT MIDPOINT INEQUALITY OF THE REGIONAL CHART
   POTENTIAL AT THREE COARSE FIELDS WITH THE CONSTANT OF THE KERNEL: the statement of root 2358
   with `kS a ε`, `ε = 2 r_align + (15 / 2) · 2 √m r_sf`; it holds for every group of the
   dimension two whose normalisers obey the law of the peak, and for SU(2).
4. `joint_err_arith_two`, `jointLinkErrS_le`: with `w1 = 2 B`, `w2 = 3 B²` and the hypotheses
   of `jointLinkErr_le` of root 2437: `jointLinkErrS a ε ρ K H (2 B) (3 B²) ≤ a ϑ (K² + H² + B²)`.
5. `regChart_stap_defect_sharp_of_joint`, `regChart_stap_defect_sharp_of_peakNormaliserLaw`,
   `su2_regChart_stap_defect_sharp`: THE DEFECT THROUGH THE STAPLED AVERAGE AT THE CONSTANT OF
   THE KERNEL: `RegChartStapDefectAt L kS`, from the statement of 3; for SU(2) with no
   hypothesis. The kernel part of the defect is `4 kS a ε · σ` times the sum over the coarse
   links of the squared distances of `Yc` from the stapled average of `Wd`.

## The row

A kernel `(a / 2) |V - Q U|²` that is a square has the midpoint defect `(a / 8) |A - B|²` in
the two means; root 2320 holds `a / 32` for the kernel of the group, a quarter of it, and root
2434 holds `(a - 5 / 2) / 8 · (1 - 4 ε²)` by the slope of the peak. Here the statements of a
region are taken with that coefficient, and with the core of root 2437 the split form of the
block step reads `(β / 2) (1 - θ) σ Σ_p |curl Wd p|² + 4 kS a ε · σ Σ_ℓ |Yc ℓ - stap Wd ℓ|²`:
its kernel part is `(a / 2) (1 - 5 / (2 a)) (1 - 4 ε²) σ`, the value of the square within the
three factors.

## The constants at the values the hypotheses force

`kS 4 0 = 3 / 16` against `4 / 32 = 1 / 8`; `kS 100 0 = 12.1875` against `3.125`; the quotient
of `kS a ε` by `a / 32` tends to `4`. In `jointLinkErrS_le` the proof holds the quotient of the
two sides below `2 · 186624 / 10¹⁴ + (3 + 10 / 4 + 15 / 8) · 153172 / 10⁷ = 0.112964`.
Floating-point values (`proofplan_1219/vf/nc_control2.cjs`, no part of a proof) at
`σ = 99/100`, `ω = 99`, `θ = 1/100`, `a = β` large, `ϑ = 1/20000`, `ρ = ρ_c = 10⁻⁶`,
`2 √m r_sf = 8·10⁻¹⁴`: `fineMassErrS = 1.12e-3 a` and the kernel part is `0.495 a`; the sum
`256 fineMassErrS + coarseMassErrS` is `0.58` of the kernel part, where at the coefficient
`a / 32` it is `1.67` of it.

## The controls

At `Wd = 0`, `Yc = 0` and equal points the statements read `F ≤ F`. The coefficient `kS a ε`
is below `a / 8`, the value of a square, at every `a` and `ε`.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
second difference of the free energy of a region from below by the form of the block step
takes the statement `RegChartStapDefectAt L kap` at a kernel coefficient `kap`; this module
supplies it at `kS`.

## The names it supplies

`kS`; `jointLinkErrS`; `kS_nonneg`; `kernel_joint_region_midpoint_sharp`;
`threePart_joint_region_midpoint_sharp`; `RegChartJointMidpointSharp`;
`regChart_joint_midpoint_sharp_of_peakNormaliserLaw`; `su2_regChart_joint_midpoint_sharp`;
`joint_err_arith_two`; `jointLinkErrS_le`; `regChart_stap_defect_sharp_of_joint`;
`regChart_stap_defect_sharp_of_peakNormaliserLaw`; `su2_regChart_stap_defect_sharp`.

## The proofs

(2), (3): the texts of the proofs of the regional statements of roots 2337 and 2358, with the
statement of one link of root 2434 in the place of that of root 2320 (generated by
`proofplan_1219/vf/gen_nb.cjs` with counted replacements). (4): the arithmetic of root 2437
with the first term twice. (5): `stap_defect_core` of root 2437 at `κ = kS a ε`, `τ = a ϑ`.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartPotentialAtThreeCoarseFieldsWithTheConstantOfTheKernel4D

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
open Aperanton.SharpMidpointOfTheKernelTermOfACoarseLinkByTheSlopeOfThePeak4D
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The coefficient of the kernel and the error of a link -/

/-- The coefficient of the squared distance of the two means of the paths in the midpoint of
    the kernel term of a coarse link by the slope of the peak:
    `(a - 5 / 2) / 8 · (1 - 4 ε²)`. -/
def kS (a ε : ℝ) : ℝ := (a - 5 / 2) / 8 * (1 - 4 * ε ^ 2)

/-- The error of the kernel term of one coarse link at three pairs in
    `kernel_joint_link_midpoint_sharp`: the error `jointLinkErr` of root 2337 with its first
    term twice. -/
def jointLinkErrS (a ε ρ K H w1 w2 : ℝ) : ℝ :=
  2 * a * ε ^ 2 * (216 * K + 4536 * ρ * H + w1) ^ 2 +
    3 * a * ε * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) +
    10 * ε * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) +
    15 / 2 * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) ^ 2

/-- The coefficient of the kernel is not negative for `a ≥ 4` and `0 ≤ ε ≤ 10⁻⁸`. -/
theorem kS_nonneg {a ε : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ kS a ε := by
  unfold kS
  have h1 : ε * ε ≤ 1 / 10 ^ 8 * (1 / 10 ^ 8) := mul_le_mul hε8 hε8 hε0 (by norm_num)
  exact mul_nonneg (by linarith only [ha]) (by nlinarith only [h1])

/-! ## Section 2. The kernel terms of the coarse links of a region at three pairs -/

set_option maxHeartbeats 1600000 in
-- The statement applies the kernel term at three pairs of root 2320 at every active coarse
-- link of a region; the elaboration of that application exceeds the default limit.
/-- **THE KERNEL TERMS OF A REGION AT THREE PAIRS, WITH THE CONSTANT OF THE KERNEL.** Under the
    hypotheses of `kernel_joint_region_midpoint` of root 2337, the one on the tree links of
    the first outer field not asked: the sum over all coarse links of the kernel term at the
    middle pair is at most the mean of the sums at the two outer pairs, less `kS a ε` times
    the sum over the active links of the squares of the distances of the two means of the
    paths, plus the sum over the active links of `jointLinkErrS`. -/
theorem kernel_joint_region_midpoint_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a r_sf_m r_plaq ε : ℝ} (ha : 4 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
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
        (kS a ε * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2 -
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            jointLinkErrS a ε (120000 * r_sf_m + 10 * r_plaq)
              (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
              (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ)) := by
  have hact : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      kernelTerm L a U0 ℓ (v0 ℓ) ≤
        (kernelTerm L a Up ℓ (vp ℓ) + kernelTerm L a Um ℓ (vm ℓ)) / 2 -
          (kS a ε * frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2 -
            jointLinkErrS a ε (120000 * r_sf_m + 10 * r_plaq)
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
    have h := kernel_joint_link_midpoint_sharp L hd2 hlaw hNf V_bg Up Um U0 Mf Hf ha hr_sf_m_nn
      hrplaq hε0 hε8 hρ8 hV_tr1 hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
      hplaq_cell (vp ℓ) (vm ℓ) (v0 ℓ) (hnp ℓ hℓ) (hnm ℓ hℓ) (hn0 ℓ hℓ) (hw1 ℓ hℓ)
      (hw2 ℓ hℓ)
    unfold kernelTerm jointLinkErrS kS
    exact h.trans_eq (by ring)
  have hall : ∀ ℓ : Link4D Nc, kernelTerm L a U0 ℓ (v0 ℓ) ≤
      (kernelTerm L a Up ℓ (vp ℓ) + kernelTerm L a Um ℓ (vm ℓ)) / 2 -
        (if ℓ ∈ regActiveCoarseLinks Nc Λ then
          kS a ε * frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2 -
            jointLinkErrS a ε (120000 * r_sf_m + 10 * r_plaq)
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

/-! ## Section 3. The three-part potential of a region at three pairs -/

set_option maxHeartbeats 1600000 in
-- The statement adds Wilson's part of root 852 on the collar to the kernel terms of the
-- region; the elaboration of the two applications exceeds the default limit.
/-- **THE THREE-PART POTENTIAL OF A REGION AT THREE PAIRS, WITH THE CONSTANT OF THE KERNEL.**
    Under the hypotheses of `kernel_joint_region_midpoint_sharp` and a coupling `β ≥ 0`: minus
    Wilson's action plus the sum of the kernel terms of all coarse links at the middle pair is
    at most the mean of the same at the two outer pairs, less `β / 2` times the sum of the
    squares of the covariant plaquette curls of the half difference, less `kS a ε` times the
    sum over the active links of the squares of the distances of the two means of the paths,
    plus `96 β (285 d (120 r_sf_m) + 8 r_plaq)` times the sum of the squares of the half
    difference, plus the sum over the active links of `jointLinkErrS`. -/
theorem threePart_joint_region_midpoint_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a β r_sf_m r_plaq ε : ℝ} (ha : 4 ≤ a) (hβ : 0 ≤ β) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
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
      kS a ε * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2) +
      96 * β * (285 * (L.repDim : ℝ) * (120 * r_sf_m) + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        jointLinkErrS a ε (120000 * r_sf_m + 10 * r_plaq)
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
  have hker := kernel_joint_region_midpoint_sharp L hd2 hlaw hNf Λ V_bg Up Um U0 Mf Hf ha
    hr_sf_m_nn hrplaq hε0 hε8 hρ8 hV_tr1 hH_tree hplaq_col
    (fun e he ↦ (hExt_eq e he).1) (fun e he ↦ (hExt_eq e he).2.1)
    (fun e he ↦ (hExt_eq e he).2.2.1) hMH_norm hHf_skew hUp_val hUm_val hU0_val vp vm v0 hin
    hnp hnm hn0 w1 w2 hw1 hw2
  linarith only [hwil', hker]

/-! ## Section 4. The joint midpoint inequality of the regional chart potential -/

/-- **THE STATEMENT: THE REGIONAL CHART POTENTIAL AT THREE COARSE FIELDS, THE JOINT MIDPOINT
    INEQUALITY WITH THE CONSTANT OF THE KERNEL.** The statement `RegChartJointMidpoint` of root
    2358 with `kS a ε`, `ε = 2 r_align + (15 / 2) · 2 √m r_sf`, in the place of `a / 32` as the
    coefficient of the sum over the active coarse links of the squares of the distances of the
    two means of the paths, and with the errors `jointLinkErrS` at the active links. -/
def RegChartJointMidpointSharp (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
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
          kS a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) *
            (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            frobNorm (pathMeanMat L (regChartField L hNf Λ W_bg_Λ W_out x_Λ) ℓ
                (carrierOnto L (Vp ℓ)) -
              pathMeanMat L (regChartField L hNf Λ W_bg_Λ W_out y_Λ) ℓ
                (carrierOnto L (Vm ℓ))) ^ 2) +
          (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) -
            killingRatio L / 384) * (∑ i, (x_Λ i - y_Λ i) ^ 2) +
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            jointLinkErrS a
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
/-- **THE JOINT MIDPOINT INEQUALITY OF THE REGIONAL CHART POTENTIAL AT THREE COARSE FIELDS, WITH
    THE CONSTANT OF THE KERNEL.** For a group of the dimension two whose normalisers obey the
    law of the peak the statement `RegChartJointMidpointSharp` holds. -/
theorem regChart_joint_midpoint_sharp_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) :
    RegChartJointMidpointSharp L := by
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
  have h3 := threePart_joint_region_midpoint_sharp L hd2 hlaw hNf Λ V_bg Up Um U0 Mf Hf ha4 hβ
    hr_sf_m_nn hrplaq hεn0 hεn8 hρ8 hV_tr1 hH_tree hplaq_col hExt_eq hMH_norm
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
      kS a (2 * r_align + 15 / 2 * r_sf_m) * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (pathMeanMat L Up ℓ (carrierOnto L (Vp ℓ)) -
          pathMeanMat L Um ℓ (carrierOnto L (Vm ℓ))) ^ 2) +
      (24 * β * (285 * 2 * (120 * r_sf_m) + 8 * r_plaq) - killingRatio L / 384) *
        (∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        jointLinkErrS a (2 * r_align + 15 / 2 * r_sf_m) (120000 * r_sf_m + 10 * r_plaq)
          (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
          (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ) := by
    rw [hE0, hEp, hEm]
    linarith only [h3, hjac_sum]
  rw [← hmid_eq] at key
  exact key

/-- **SU(2).** The joint midpoint inequality of the regional chart potential at three coarse
    fields with the constant of the kernel holds for SU(2). -/
theorem su2_regChart_joint_midpoint_sharp :
    RegChartJointMidpointSharp su2IsCompactConnectedSimpleLieGroup :=
  regChart_joint_midpoint_sharp_of_peakNormaliserLaw su2IsCompactConnectedSimpleLieGroup
    (by
      change ((2 : ℕ) : ℝ) = 2
      norm_num)
    su2_peakNormaliserLaw

/-! ## Section 5. The defect through the stapled average with the constant of the kernel -/

/-- The arithmetic of the error of a link with its first term twice (`joint_err_arith` of the
    module of the stapled average, with `2 a ε² Q`). -/
theorem joint_err_arith_two {a ε ϑ T Q δ : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε)
    (hε : ε ≤ ϑ / 10 ^ 7) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hT0 : 0 ≤ T) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 186624 * T) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 153172 * T) (hδs : δ ≤ ϑ / 10 ^ 7) :
    2 * a * ε ^ 2 * Q + 3 * a * ε * δ + 10 * ε * δ + 15 / 2 * δ ^ 2 ≤ a * ϑ * T := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hε1 : ε ≤ 1 / 10 ^ 7 := by linarith only [hε, hϑ1]
  have h7 : (0 : ℝ) ≤ ϑ / 10 ^ 7 := div_nonneg hϑ0 (by norm_num)
  have hεsq : ε * ε ≤ 1 / 10 ^ 7 * (ϑ / 10 ^ 7) :=
    mul_le_mul hε1 hε hε0 (by norm_num)
  have h1a : ε * ε * Q ≤ 1 / 10 ^ 7 * (ϑ / 10 ^ 7) * (186624 * T) :=
    mul_le_mul hεsq hQ hQ0 (mul_nonneg (by norm_num) h7)
  have h1 : a * (ε * ε * Q) ≤ a * (1 / 10 ^ 7 * (ϑ / 10 ^ 7) * (186624 * T)) :=
    mul_le_mul_of_nonneg_left h1a ha0
  have h2a : ε * δ ≤ ϑ / 10 ^ 7 * (153172 * T) := mul_le_mul hε hδ hδ0 h7
  have h2a0 : 0 ≤ ε * δ := mul_nonneg hε0 hδ0
  have hY0 : 0 ≤ ϑ / 10 ^ 7 * (153172 * T) := h2a0.trans h2a
  have h2 : a * (ε * δ) ≤ a * (ϑ / 10 ^ 7 * (153172 * T)) :=
    mul_le_mul_of_nonneg_left h2a ha0
  have h3 : 4 * (ϑ / 10 ^ 7 * (153172 * T)) ≤ a * (ϑ / 10 ^ 7 * (153172 * T)) :=
    mul_le_mul_of_nonneg_right ha hY0
  have h4 : δ * δ ≤ ϑ / 10 ^ 7 * (153172 * T) := mul_le_mul hδs hδ hδ0 h7
  have hX0 : 0 ≤ a * (ϑ * T) := mul_nonneg ha0 (mul_nonneg hϑ0 hT0)
  nlinarith only [h1, h2, h3, h4, h2a, hX0]

/-- **THE ERROR OF A LINK AT THE BOUNDS OF THE WIRE, WITH THE CONSTANT OF THE KERNEL.** Under
    the hypotheses of `jointLinkErr_le`: `jointLinkErrS a ε ρ K H (2 B) (3 B²)` is at most
    `a ϑ (K² + H² + B²)`. -/
theorem jointLinkErrS_le {a ε ρ ϑ K H B : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε)
    (hε : ε ≤ ϑ / 10 ^ 7) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ8 : ρ ≤ 1 / 10 ^ 8)
    (hK0 : 0 ≤ K) (hK : K ^ 2 ≤ ϑ / 10 ^ 13)
    (hH0 : 0 ≤ H) (hH : H ^ 2 ≤ ϑ / 10 ^ 13) (hB0 : 0 ≤ B) (hB : B ^ 2 ≤ ϑ / 10 ^ 13) :
    jointLinkErrS a ε ρ K H (2 * B) (3 * B ^ 2) ≤ a * ϑ * (K ^ 2 + H ^ 2 + B ^ 2) := by
  have hρH0 : 0 ≤ ρ * H := mul_nonneg hρ0 hH0
  have hρH : ρ * H ≤ 1 / 10 ^ 8 * H := mul_le_mul_of_nonneg_right hρ8 hH0
  have hP0 : 0 ≤ 216 * K + 4536 * ρ * H := by linarith only [hK0, hρH0]
  have hP1 : 216 * K + 4536 * ρ * H ≤ 216 * K + H := by linarith only [hρH, hH0]
  have hP2 : (216 * K + 4536 * ρ * H) ^ 2 ≤ 93312 * K ^ 2 + 2 * H ^ 2 := by
    have h1 := pow_le_pow_left₀ hP0 hP1 2
    nlinarith only [h1, sq_nonneg (216 * K - H)]
  have hT0 : 0 ≤ K ^ 2 + H ^ 2 + B ^ 2 := by
    linarith only [sq_nonneg K, sq_nonneg H, sq_nonneg B]
  have hQ0 : 0 ≤ (216 * K + 4536 * ρ * H + 2 * B) ^ 2 := sq_nonneg _
  have hQ : (216 * K + 4536 * ρ * H + 2 * B) ^ 2 ≤ 186624 * (K ^ 2 + H ^ 2 + B ^ 2) := by
    nlinarith only [hP2, sq_nonneg (216 * K + 4536 * ρ * H - 2 * B), sq_nonneg H,
      sq_nonneg B]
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
      (216 * K + 4536 * ρ * H) * (2 * B) ≤ 153172 * (K ^ 2 + H ^ 2 + B ^ 2) := by
    linarith only [hKH, hρH2, hPB, hP2, sq_nonneg H, sq_nonneg B]
  have hδs : 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) ≤ ϑ / 10 ^ 7 := by
    linarith only [hδ, hK, hH, hB, hϑ0]
  unfold jointLinkErrS
  exact joint_err_arith_two (T := K ^ 2 + H ^ 2 + B ^ 2)
    (Q := (216 * K + 4536 * ρ * H + 2 * B) ^ 2)
    (δ := 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B)) ha hε0 hε hϑ0 hϑ1 hT0 hQ0 hQ hδ0 hδ hδs

set_option maxHeartbeats 800000 in
-- The statement applies the core of the stapled average to the three fields of a regional
-- chart with the errors of the links; the elaboration exceeds the default limit.
/-- **THE DEFECT THROUGH THE STAPLED AVERAGE AT THE CONSTANT OF THE KERNEL, FROM THE JOINT
    MIDPOINT INEQUALITY WITH THAT CONSTANT.** The statement `RegChartStapDefectAt` of the
    module of the stapled average holds at the kernel coefficient `kS`: the kernel part is
    `4 kS a ε · σ` times the sum of the squared distances of `Yc` from the stapled average of
    `Wd`, `ε = 2 r_align + (15 / 2) · 2 √m r_sf`. -/
theorem regChart_stap_defect_sharp_of_joint (L : IsCompactConnectedSimpleLieGroup G)
    (hJ : RegChartJointMidpointSharp L) : RegChartStapDefectAt L kS := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hJ
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ W_bg_Λ W_out Vp Vm V0 Vc_bg
    Mc Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ
    hsϑ hρr hplaq_col halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val
    hYc_off x_Λ y_Λ hx_Λ hy_Λ
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have ha0 : 0 ≤ a := by linarith only [ha4]
  have hε0 : 0 ≤ 2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
    linarith only [hralign, hr_nn]
  obtain ⟨Mf, hMH_norm, hHf_skew, hUp_val, hUm_val, hU0_val, hHf_out, hHf_pars⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg_Λ W_out x_Λ y_Λ hx_Λ hy_Λ
  have hHf_le : ∀ e, frobNorm (regChartHalfDiff L hNf Λ x_Λ y_Λ e) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := fun e ↦ by
    linarith only [hMH_norm e, frobNorm_nonneg (Mf e)]
  exact stap_defect_core L hNf Λ
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
    (regChartField L hNf Λ W_bg_Λ W_out x_Λ) (regChartField L hNf Λ W_bg_Λ W_out y_Λ)
    (regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2))
    Mf (regChartHalfDiff L hNf Λ x_Λ y_Λ)
    Vc_bg (fun ℓ ↦ carrierOnto L (Vp ℓ)) (fun ℓ ↦ carrierOnto L (Vm ℓ))
    (fun ℓ ↦ carrierOnto L (V0 ℓ)) Mc (fun ℓ ↦ lieMat L (Yc ℓ))
    (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc
    (fun ℓ w1 w2 ↦ jointLinkErrS a
      (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq)
      (twoCellPlaqRms_lbrc hNf
        (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
        (regChartHalfDiff L hNf Λ x_Λ y_Λ) ℓ)
      (twoCellLinkRms_lbrc hNf (regChartHalfDiff L hNf Λ x_Λ y_Λ) ℓ) w1 w2)
    (κ := kS a (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
    (τ := a * ϑ)
    (cH := 24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) -
      killingRatio L / 384)
    (cβ := 24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq))
    (Δ2 := ∑ i, (x_Λ i - y_Λ i) ^ 2)
    (kS_nonneg ha4 hε0 hεn8) (mul_nonneg ha0 hϑ0) hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hr_nn
    (by linarith only [hρ8, hrplaq]) hρr
    (regChartHalfDiff_eq_lieMat L hNf Λ x_Λ y_Λ) (fun _ ↦ rfl)
    hMH_norm hHf_skew hUp_val hUm_val hU0_val
    (fun ℓ ↦ by
      have h := hMYc ℓ
      rw [← frobNorm_lieMat L (Yc ℓ)] at h
      exact h)
    hVp_val hVm_val hV0_val hHf_out hYc_off hbg hcbg
    (by linarith only [killingRatio_pos L])
    (by rw [hHf_pars]; ring)
    (fun ℓ _ B hB0 hB3 ↦ by
      have hK2 := twoCellPlaqRms_sq_le hNf
        (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
        (regChartHalfDiff L hNf Λ x_Λ y_Λ) hHf_le ℓ
      have hH2 := twoCellLinkRms_sq_le hNf (regChartHalfDiff L hNf Λ x_Λ y_Λ) hHf_le ℓ
      have hb2 := pow_le_pow_left₀ hB0 hB3 2
      exact jointLinkErrS_le ha4 hε0 hεϑ hϑ0 hϑ1
        (by linarith only [hrplaq, hr_nn]) hρ8 (Real.sqrt_nonneg _)
        (by nlinarith only [hK2, hsϑ,
          sq_nonneg (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)])
        (Real.sqrt_nonneg _)
        (by nlinarith only [hH2, hsϑ,
          sq_nonneg (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)])
        hB0
        (by nlinarith only [hb2, hsϑ,
          sq_nonneg (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)]))
    (fun w1 w2 hw1 hw2 ↦ hmain hNf Λ W_bg_Λ W_out Vp Vm V0 ha4 hβ0 hrsf hrplaq hralign
      hrm_le hρ8 hεn8 hplaq_col halign_p halign_m halign_0 hin x_Λ y_Λ hx_Λ hy_Λ w1 w2
      hw1 hw2)

/-- The statement holds at the kernel coefficient `kS` for every group of the dimension two
    whose normalisers obey the law of the peak. -/
theorem regChart_stap_defect_sharp_of_peakNormaliserLaw
    (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) : RegChartStapDefectAt L kS :=
  regChart_stap_defect_sharp_of_joint L
    (regChart_joint_midpoint_sharp_of_peakNormaliserLaw L hd2 hlaw)

/-- The statement holds at the kernel coefficient `kS` for SU(2). -/
theorem su2_regChart_stap_defect_sharp :
    RegChartStapDefectAt su2IsCompactConnectedSimpleLieGroup kS :=
  regChart_stap_defect_sharp_of_joint _ su2_regChart_joint_midpoint_sharp

end

end Aperanton.RegionalChartPotentialAtThreeCoarseFieldsWithTheConstantOfTheKernel4D
