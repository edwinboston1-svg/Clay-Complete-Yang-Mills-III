/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
/-!
# The kernel terms and the three-part potential of a region at three pairs

Namespace
`Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`kernel_joint_link_midpoint` (root 2320); `inactive_link_terms_eq`, `pathMeanMat`,
`PeakNormaliserLaw` (root 2132); Wilson's part on the collar of a region and the two-cell
norms of root 852 (private there, opened here by name); `regActiveCoarseLinks`,
`regCollarBlocks`, `stapledLinkAct`, `stapledLinkNorm`, `wilsonAction4D`.

## What it proves

1. `kernelTerm`: minus the link action plus the logarithm of the normaliser of a coarse link
   at a fine field and a coarse value. `jointLinkErr`: the error of root 2320 at one link.
2. `kernel_joint_region_midpoint`: THE KERNEL TERMS OF A REGION AT THREE PAIRS. For a group of
   the dimension two with the law of the peak, `a ≥ 4`, a region `Λ` of coarse blocks, three
   fine fields `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` that are the background outside the
   region, three coarse fields that agree at the coarse links that are not active, every
   path of an active link at each pair within `ε ≤ 10⁻⁸` of the unit:

       Σ_ℓ T (U0, v0 ℓ) ≤ (Σ_ℓ T (Up, vp ℓ) + Σ_ℓ T (Um, vm ℓ)) / 2
           - (a / 32) Σ_active |A_ℓ - B_ℓ|² + Σ_active jointLinkErr,

   the sums over ALL coarse links on the left and in the mean, `A_ℓ`, `B_ℓ` the means of the
   192 path matrices of the link at the two outer pairs.
3. `threePart_joint_region_midpoint`: THE THREE-PART POTENTIAL OF A REGION AT THREE PAIRS.
   With Wilson's action at a coupling `β ≥ 0`: minus Wilson's action plus the kernel terms
   at the middle pair is at most the mean at the outer pairs, less
   `(β / 2) Σ_p |covariant plaquette curl of Hf|²`, less `(a / 32) Σ_active |A_ℓ - B_ℓ|²`,
   plus `96 β (285 d (120 r_sf_m) + 8 r_plaq) Σ_e |Hf e|²`, plus `Σ_active jointLinkErr`.

## The row

Roots 1207 and 1212 write the Hessian form of the integrated slice as the fibre mean of the
second derivative less the fibre variance of the first derivative of the potential along a
joint move; the potential is minus Wilson's action, minus the link actions, plus the
logarithms of the normalisers (`fibrePotentialAt_eq_three`), and the joint move is the fine
field times `exp (ε Y)` with the coarse values times `exp (ε B X)`. Root 2300 bounds the
second difference of an integrated slice from below by the mean of the second difference of
the potential less a multiple of the variances of the first differences. Item 3 is the second
difference of that potential at ONE fine field from below, for a move of any size inside the
chart: the two outer pairs are the field moved forward and backward, the middle pair the
field itself. The kernel pays the square of the distance of the two means of all the 192
paths of every active link; Wilson's action pays the plaquette curls; the links that are not
active give no term.

## The constants at the values the hypotheses force

Wilson's error is `96 β (570 (120 r_sf_m) + 8 r_plaq)` times the squared norm at `d = 2`:
with a move of the size `r_sf_m` at a background of plaquette deficit `r_plaq` it is
`768 β r_plaq` to the first order. `jointLinkErr` at `ε = 10⁻⁸` holds `a ε² (B1 + w1)²`,
`3 a ε δ + 10 ε δ` and `(15/2) δ²` with `δ` of the second order in the move (root 2320).

## The controls

With `vp = vm = v0` and the two outer fields equal to the middle one (`Hf = 0`) every term
of the two statements is zero but `jointLinkErr` at `K = H = 0`, which is
`a ε² w1² + (3 a ε + 10 ε) w2 + (15/2) w2²` with `w1 = w2 = 0` admitted. With `Λ` empty no
link is active and item 2 is an equality of the three sums.

## The field it works towards

The mean of the second difference of the potential along a joint move from below (the term
`E[J₂]` of `hessFormAt_eq_of_treeRightLift`, root 1212, and the mean of the second difference
in root 2300): the lower half of part (d1) of the rung theorem (the plan of the seven
statements, section 3) at the first rung, on the way to the fields `hrung`, `hpos`, `hneg`
of root 2215 at the rungs below the top (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).
The kernel part (item 2) holds no weight of the fine level and serves every rung.

## The names it supplies

`kernelTerm`; `jointLinkErr`; `kernel_joint_region_midpoint`;
`threePart_joint_region_midpoint`.

## The domain of the statements

Groups of the dimension two with `PeakNormaliserLaw` (SU(2): root 2132), `a ≥ 4`, every
region of coarse blocks, the chart of root 852 with `120000 r_sf_m + 10 r_plaq ≤ 10⁻⁸`, the
tree links of the background and of the first fine field at the unit; item 3 at every
`β ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The kernel term of a coarse link and the error of root 2320 -/

/-- The kernel term of a coarse link at a fine field and a coarse value: minus the link
    action plus the logarithm of the normaliser (minus the logarithm of the link kernel). -/
def kernelTerm (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ} (a : ℝ)
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (v : carrierRange L) : ℝ :=
  -stapledLinkAct (matrixPlaq L) a U ℓ v +
    Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ)

/-- The error of the kernel term of one coarse link at three pairs (the first statement of
    `kernel_joint_link_midpoint`, root 2320): `ρ = 120000 r_sf_m + 10 r_plaq`, `K` and `H` the
    two-cell norms of the plaquette curls and of the links, `w1`, `w2` the bounds of the
    reference wire against the coarse value. -/
def jointLinkErr (a ε ρ K H w1 w2 : ℝ) : ℝ :=
  a * ε ^ 2 * (216 * K + 4536 * ρ * H + w1) ^ 2 +
    3 * a * ε * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) +
    10 * ε * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) +
    15 / 2 * (1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + w2 +
      (216 * K + 4536 * ρ * H) * w1) ^ 2

/-! ## Section 2. The kernel terms of the coarse links of a region at three pairs -/

set_option maxHeartbeats 1600000 in
-- The statement applies the kernel term at three pairs of root 2320 at every active coarse
-- link of a region; the elaboration of that application exceeds the default limit.
/-- **THE KERNEL TERMS OF A REGION AT THREE PAIRS.** For a group of the dimension two with the
    law of the peak, a sharpness `a ≥ 4`, a region `Λ` of coarse blocks, three fine fields
    `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` that are the background outside the region, and three
    coarse fields `vp`, `vm`, `v0` that agree at the coarse links that are not active: the
    sum over all coarse links of the kernel term at the middle pair is at most the mean of
    the sums at the two outer pairs, less `a / 32` times the sum over the active links of
    the squares of the distances of the two means of the paths, plus the sum over the active
    links of `jointLinkErr`. -/
theorem kernel_joint_region_midpoint (L : IsCompactConnectedSimpleLieGroup G)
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
        (a / 32 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2 -
          ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
            jointLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
              (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ)
              (twoCellLinkRms_lbrc hNf Hf ℓ) (w1 ℓ) (w2 ℓ)) := by
  have hact : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      kernelTerm L a U0 ℓ (v0 ℓ) ≤
        (kernelTerm L a Up ℓ (vp ℓ) + kernelTerm L a Um ℓ (vm ℓ)) / 2 -
          (a / 32 * frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2 -
            jointLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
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
      (hw2 ℓ hℓ)).1
    unfold kernelTerm jointLinkErr
    exact h.trans_eq (by ring)
  have hall : ∀ ℓ : Link4D Nc, kernelTerm L a U0 ℓ (v0 ℓ) ≤
      (kernelTerm L a Up ℓ (vp ℓ) + kernelTerm L a Um ℓ (vm ℓ)) / 2 -
        (if ℓ ∈ regActiveCoarseLinks Nc Λ then
          a / 32 * frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2 -
            jointLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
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
/-- **THE THREE-PART POTENTIAL OF A REGION AT THREE PAIRS.** With the hypotheses of
    `kernel_joint_region_midpoint` and a coupling `β ≥ 0`: minus Wilson's action plus the sum
    of the kernel terms of all coarse links at the middle pair is at most the mean of the
    same at the two outer pairs, less `β / 2` times the sum of the squares of the covariant
    plaquette curls of the half difference, less `a / 32` times the sum over the active
    links of the squares of the distances of the two means of the paths, plus
    `96 β (285 d (120 r_sf_m) + 8 r_plaq)` times the sum of the squares of the half
    difference, plus the sum over the active links of `jointLinkErr`. -/
theorem threePart_joint_region_midpoint (L : IsCompactConnectedSimpleLieGroup G)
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
      a / 32 * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (pathMeanMat L Up ℓ (vp ℓ) - pathMeanMat L Um ℓ (vm ℓ)) ^ 2) +
      96 * β * (285 * (L.repDim : ℝ) * (120 * r_sf_m) + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        jointLinkErr a ε (120000 * r_sf_m + 10 * r_plaq)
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
  have hker := kernel_joint_region_midpoint L hd2 hlaw hNf Λ V_bg Up Um U0 Mf Hf ha
    hr_sf_m_nn hrplaq hε0 hε8 hρ8 hV_tr1 hUp_tr1 hH_tree hplaq_col
    (fun e he ↦ (hExt_eq e he).1) (fun e he ↦ (hExt_eq e he).2.1)
    (fun e he ↦ (hExt_eq e he).2.2.1) hMH_norm hHf_skew hUp_val hUm_val hU0_val vp vm v0 hin
    hnp hnm hn0 w1 w2 hw1 hw2
  linarith only [hwil', hker]

end

end Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D
