/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
import Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
import Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D

/-!
# Regional Chart Pair-Deficit Thermal Mean at a Free Pocket Hole in 4D

## What this file proves

* Section 1 (RCPF1):
  `haarJacobianChartSum`, `haarJacobianChartSum_even`, `haarJacobianChartSum_reg_bounds`,
  `log_cosh_lip_and_quad_bounds`, `stapledLinkNorm_shift_cosh_eq`,
  `regStapledChartNegLogDensity_smoothCollar_oddSlope_le`, and
  `regStapledChartNegLogDensity_action_lip_and_jac_osc_le`.
  Proves exact evenness and regional volume-boundedness of the Haar exponential Jacobian sum,
  global linear and local quadratic Lipschitz bounds for log-cosh, the inversion-symmetrized
  cosh integral representation of the stapled link normalizer, and both the shrinking-radius
  parity-asymmetry slope bound and the global action-Lipschitz plus Jacobian oscillation bound
  for the regional stapled chart negative log-density around any smooth collar background.
* Section 2 (RCPF2):
  `quadraticBox_coord_sq_mean_le_inv_kappa`, `midConvexBox_minimizer_drift_and_fluct_sq_le`,
  `puncturedBlockAnnulus_lipschitz_pickup_fading_le`, and
  `regStapledChart_subRegion_marginal_expect_le`.
  Proves the inverse-stiffness coordinate second-moment bound on the quadratic chart box, proves
  derivative-free compact-box minimizer recentering and thermal second-moment equipartition on
  any strongly midpoint-convex box via the dyadic shrinking-radius odd-part limit (eliminating
  box-radius contamination), proves coupling-uniform Lipschitz coordinate fading across a
  punctured concentric ring group with frozen holes, and proves the Fubini sub-region marginal
  expectation reduction on the regional stapled chart negative log-density.
* Section 3 (RCPF3):
  `pairDeficit_regChartLink_le_half_coord_sq`, `regChart_pairDeficit_mean_le_at_freeHole`, and
  `regChart_pairDeficit_mean_le_at_freeHole_flatDegenerate`.
  Bounds the non-tree link pair deficit from any smooth background by half the local Lie-chart
  coordinate square sum, bootstraps fixed-buffer punctured-annulus mean fading against global
  chart-box variance to obtain region-size-free and pocket-size-free equipartition constants, and
  combines Root 952's gauge-unfixed curved trilinear smooth field on a punctured coarse ball with
  Sections 1 and 2 (together with the flat zero-curvature degenerate bed).

## Domain of the theorems

All theorems hold for every compact connected simple Lie group across doubled four-dimensional
periodic tori and arbitrary coarse block regions and pocket hole sets.
GRADE AT ENTRY (2026-12-09, the desk; root 976; the text read has the digest
1391346571 483876).

WHAT IT BINDS. The mean on a chart box boxProbExpect under the regional chart density
regStapledChartNegLogDensity of one block step (the kernel stapledBlockKer at the sharpness
a_ker * beta times Wilson's weight at beta, in the tree gauge, on the non-tree links of a
region Lambda of coarse cells), the pair deficit pairDeficit of the carrier, the smooth field
of a coarse field of root 952, the midpoint convexity of the chart density of root 844 in its
regional form, the punctured ring group of root 940.

WHAT IT PROVES.
(1) RCPF1 (haarJacobianChartSum, haarJacobianChartSum_even, haarJacobianChartSum_reg_bounds,
    log_cosh_lip_and_quad_bounds, stapledLinkNorm_shift_cosh_eq,
    regStapledChartNegLogDensity_smoothCollar_oddSlope_le,
    regStapledChartNegLogDensity_action_lip_and_jac_osc_le): THE CHART DENSITY AROUND A SMOOTH
    COLLAR. The sum of the logarithms of the Haar Jacobian of the chart is even and bounded
    on a region; the normalizer of the stapled link kernel is an integral of a hyperbolic
    cosine; the odd part of the chart density has a slope that shrinks with the radius of
    the box; the density is Lipschitz in the action up to the oscillation of the Jacobian.
(2) RCPF2 (quadraticBox_coord_sq_mean_le_inv_kappa,
    midConvexBox_minimizer_drift_and_fluct_sq_le,
    puncturedBlockAnnulus_lipschitz_pickup_fading_le,
    regStapledChart_subRegion_marginal_expect_le): THE SECOND MOMENT ON A BOX. On the quadratic
    box of stiffness kappa the mean square of a coordinate is at most 1 / kappa, at every
    dimension and radius, FROM nothing. On a box with a continuous midpoint convex density of
    modulus kappa, FROM the Lipschitz bound of the density up to C_jac and the bound of its
    odd part at the radii r / 2^k: a minimizer x* with |x*|^2 <= (2 l_0 / kappa)^2 and quadratic
    growth kappa / 4 around it, and the mean square of every coordinate at most
    (8 / kappa) (D log(2 + 2 r L_act (D + 1)) + C_jac + log(1 + kappa r^2) + 2)
    + 2 (2 l_0 / kappa)^2, D the dimension of the box. The fading of a Lipschitz pickup across
    a punctured ring group with frozen holes; the reduction of the mean of a function of a
    sub-region to the marginal on that sub-region.
(3) RCPF3 (pairDeficit_regChartLink_le_half_coord_sq,
    regChart_pairDeficit_mean_le_at_freeHole,
    regChart_pairDeficit_mean_le_at_freeHole_flatDegenerate): THE THERMAL MEAN AT THE RING OF
    A HOLE (PART (c), FIRST HALF; TASK A1 OF THE PLAN OF THE SEVEN STATEMENTS). The pair
    deficit of a non-tree link against its background is half the squared distance of the
    exponential of its chart coordinates from 1, at most half the sum of their squares. THE
    TASK'S STATEMENT: for 0 < a_ker <= 1 / (10^17 d^2) there are r_sf, delta_max, C_eq,
    C_bg > 0 such that on every cube of side M_c, every radius R_loc with
    2 (R_loc + 4) + 1 < M_c, every centre z_0, every set P of coarse cells (the hole), every
    coarse field with plaquette deficits at most T_c on the ball of radius R_loc + 4, every
    beta >= 1, with r_Y = 12 (2 (R_loc + 4) + 1)^2 sqrt(2 (R_loc + 4)) sqrt(T_c) at most the
    local logarithm radius of the carrier and delta_sm = T_c / 4 + 2108000 r_Y^4 <= delta_max:
    there is a field U_sm, 1 on the tree links, such that on Lambda = (the ball of radius
    R_loc) minus P, for every outside W_out inside the caps (fine plaquettes of the collar
    within 2 sqrt(delta_sm) of 1, stapled paths of the active coarse links within
    160 sqrt(delta_sm) of the coarse link) and every non-tree link u of Lambda, the mean on
    the box of radius r_sf of pairDeficit (U_sm u) (the chart field at u) under the density
    at the sharpness a_ker * beta is at most C_eq (1 + log beta) / beta + C_bg delta_sm; and
    the same with no cap at the outside W_out = U_sm. The constants do not read M_c, R_loc,
    z_0, P, the coarse field or beta. THE BED: at the flat coarse field, the flat background
    and the flat outside (T_c = 0), on every region of every doubled torus, the mean is
    positive and at most C_eq0 (1 + log beta) / beta.

HOW IT MEETS THE OTHER ROOTS. It is the theorem named as the EXIT of Task A1; Task A2
(the weight of the rest by the induction on the region) consumes it on the event that no
cell within D_0 of the pocket is bad. The sharpness a_ker * beta with
a_ker <= 1 / (10^17 d^2) is the range of root 844's convexity lemma in its regional form
(the table of the sharpness in section 3 of the plan). The dimension D of the box enters the
second moment of RCPF2; the constants of RCPF3 are free of the region because the mean at
a link is reduced to a sub-region of fixed size around it (the marginal reduction and the
fading of RCPF2). The count read from root 961 stays seven; of the four parts of the rung
tool, part (c) has its first half.

ITS STRENGTH. Every statement of the module has no hypothesis beyond the ones it names: the
range of a_ker, the room of the ball in the cube, the bound T_c of the coarse plaquettes on
the ball, the two smallness conditions on r_Y and delta_sm, and for a general outside the two
caps. READ AT THE DESK AT ENTRY: the hypotheses of the task's statement are met at the flat
coarse field (T_c = 0 gives r_Y = 0 and delta_sm = 0), so the statement has instances; the
statements read in full are the task's statement, the bed, the quadratic box, the midpoint
convex box and the bound of the pair deficit by the coordinates; the others are read at
their names and at the module's own summary.

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group; every doubled
four-dimensional torus (the task's statement on the cubes); every set of coarse cells as
region and as hole; beta >= 1; a_ker in (0, 1 / (10^17 d^2)].

THE CONTROL WORKS: the false claim (the bed's mean at beta = 2 on SU(2) at most 0; by the
module's own bed that mean is positive) is rejected with a type mismatch at the claim, after
the statement with the bound C_eq0 (1 + log 2) / 2 is taken from the module's law. The
probe's first run (the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
export Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
  (blockFibreDim blockFibreGroupField blockFibreLieDim)
export Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
  (concentricBlockBall4D)
export Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
  (nonTreeBgToGroupField)

noncomputable section

private lemma rcse_dite_pos {α : Type*} {P : Prop} [Decidable P] (h : P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = f h := by
  simp only [h, ↓reduceDIte]

private lemma rcse_dite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = g h := by
  simp only [h, ↓reduceDIte]

private lemma rcse_integrable_of_continuous_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma blockFibreLieDim_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < blockFibreLieDim L := by
  have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
    three_le_finrank_lieTangent L
  change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
  omega

private lemma continuous_blockFibreGroupField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) :
    Continuous (blockFibreGroupField L Nc Nf V_bg) := by
  refine continuous_pi fun e ↦ ?_
  unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp_rw [rcse_dite_pos he]
    exact continuous_const.mul ((continuous_expEucl (carrierRange L)
      (isClosed_carrierRange L)).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)))
  · simp_rw [rcse_dite_neg he]; exact continuous_const

private lemma matrix_one_sub_quad_diff_eq_rcpf {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (1 - B)ᴴ * (1 - B) - (1 - A)ᴴ * (1 - A) =
      (B - 1)ᴴ * ((B - 1) - (A - 1)) + ((B - 1) - (A - 1))ᴴ * (A - 1) := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  noncomm_ring

private lemma boxProbExpect_finsetSum_ehrp {D : ℕ} {r : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hr : 0 < r) (hW_c : Continuous W) {ι : Type*} (J : Finset ι)
    {g : ι → (Fin D → ℝ) → ℝ} (hg_c : ∀ i ∈ J, Continuous (g i)) :
    boxProbExpect D (-r) r W (fun x ↦ ∑ i ∈ J, g i x) =
      ∑ i ∈ J, boxProbExpect D (-r) r W (g i) := by
  classical
  have hlt : -r < r := by linarith
  induction J using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact boxProbExpect_const hlt hW_c 0
  | @insert k s hk ih =>
      have hk_c : Continuous (g k) := hg_c k (Finset.mem_insert_self k s)
      have hs_c : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg_c i (Finset.mem_insert_of_mem hi)
      have hsum_c : Continuous (fun x ↦ ∑ i ∈ s, g i x) :=
        continuous_finsetSum s fun i hi ↦ hs_c i hi
      have hfn : (fun x ↦ ∑ i ∈ insert k s, g i x) = fun x ↦ g k x + ∑ i ∈ s, g i x :=
        funext fun _ ↦ Finset.sum_insert hk
      have had := boxProbExpect_add (a := -r) (b := r)
        (φ := g k) (ψ := fun x ↦ ∑ i ∈ s, g i x) hW_c hk_c hsum_c
      rw [hfn, had, ih hs_c, Finset.sum_insert hk]

private lemma continuous_plaquetteHolonomy4D_comp_rcpf
    {X H : Type*} [TopologicalSpace X] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {F : X → Link4D Nf → H} (hF : Continuous F) (p : Plaquette4D Nf) :
    Continuous (fun x ↦ plaquetteHolonomy4D (F x) p) := by
  unfold plaquetteHolonomy4D
  exact ((((continuous_apply _).comp hF).mul ((continuous_apply _).comp hF)).mul
    ((continuous_apply _).comp hF).inv).mul ((continuous_apply _).comp hF).inv

private lemma puncturedInnerPot_congr_inner_and_holes_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in m : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in m H) → G)
    {W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in m H) → G}
    (hagree : ∀ v : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in m H),
      siteInfDist z₀ (fineBlock4D hNf v.1.1.1) ≤ r_in + m → W_out₁ v = W_out₀ v)
    (V : Link4D Nc → G)
    (y_m : Fin (puncturedShellDim4D L hNf z₀ r_in m H m) → ℝ) :
    puncturedInnerPot L hNf z₀ r_in m H a β W_bg W_out₁ V y_m =
      puncturedInnerPot L hNf z₀ r_in m H a β W_bg W_out₀ V y_m := by
  let Λ_p := puncturedAnnulus4D z₀ r_in m H
  have hU_in : ∀ e_f : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ r_in →
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m) e_f =
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m) e_f := fun e_f hle ↦ by
    have hv : nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁) e_f =
        nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀) e_f := by
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [rcse_dite_pos hnt, rcse_dite_pos hnt]; dsimp only
        by_cases hp : fineBlock4D hNf e_f.1 ∈ Λ_p
        · rw [rcse_dite_pos hp, rcse_dite_pos hp]
        · rw [rcse_dite_neg hp, rcse_dite_neg hp,
            hagree ⟨⟨e_f, hnt⟩, hp⟩ (hle.trans (Nat.le_add_right r_in m))]
      · rw [rcse_dite_neg hnt, rcse_dite_neg hnt]
    unfold blockFibreGroupField; rw [hv]
  unfold puncturedInnerPot; dsimp only
  have hp_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hmx : plaquetteMaxShellDist hNf z₀ p = r_in := (Finset.mem_filter.mp hp).2
      have d0 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d1 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d2 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      refine congrArg (matrixPlaq L) ?_
      unfold plaquetteHolonomy4D; dsimp only
      rw [hU_in (p.1, p.2.1.1) d0, hU_in (shiftSite4D p.1 p.2.1.1, p.2.1.2) d1,
        hU_in (shiftSite4D p.1 p.2.1.2, p.2.1.1) d2, hU_in (p.1, p.2.1.2) d0]
  have hl_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hmx : coarseLinkMaxShellDist z₀ ℓ = r_in := (Finset.mem_filter.mp hℓ).2
      refine congrArg Real.log ((stapledLinkKer_congr_pair (carrierRange L) hNf
        (matrixPlaq L) a ℓ (fun e_f he ↦ hU_in e_f (by
          unfold coarseLinkMaxShellDist at hmx
          rcases he with h1 | h2 <;> [rw [h1]; rw [h2]] <;> omega)) _).2.2)
  dsimp only [Λ_p] at hp_eq hl_eq
  rw [hp_eq, hl_eq]

/-!
## Section 1 (`RCPF1`): Haar Jacobian Parity, `cosh`-Symmetrized `stapledLinkNorm`, and
   Odd-Part Lipschitz Slope of `regStapledChartNegLogDensity`
-/

/-- The Haar exponential Jacobian sum appearing in `stapledChartNegLogDensity` and
    `regStapledChartNegLogDensity`. -/
def haarJacobianChartSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
    Real.log (max ((1 / 2 : ℝ) ^ blockFibreLieDim L)
      (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (WithLp.toLp 2 (coordBlockSlice x k)))))

private lemma regStapledChartNegLogDensity_eq_parts_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ =
      (-wilsonAction4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))) -
        Real.log (stapledBlockKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))
          (fun ℓ ↦ carrierOnto L (V ℓ))) -
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x_Λ) := rfl

private lemma coordBlockSlice_neg_rcse {K m : ℕ} (x : Fin (K * m) → ℝ) (k : Fin K) :
    WithLp.toLp 2 (coordBlockSlice (-x) k) = -WithLp.toLp 2 (coordBlockSlice x k) := by
  apply PiLp.ext; intro j; rfl

private lemma embedRegChartVec_neg_rcse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    embedRegChartVec L hNf Λ (-x_Λ) = -embedRegChartVec L hNf Λ x_Λ := by
  funext idx
  change embedRegChartVec L hNf Λ (-x_Λ) idx = -(embedRegChartVec L hNf Λ x_Λ idx)
  unfold embedRegChartVec coordBlockSlice
  dsimp only
  split_ifs
  · rfl
  · simp

/-- **`RCPF1` (`haarJacobianChartSum_even`).**
    Exact parity symmetry of `haarJacobianChartSum` across all global and regional Lie-chart
    vectors: the Haar exponential Jacobian contributes identically zero to the odd part
    `H x - H (-x)` of `regStapledChartNegLogDensity`. -/
theorem haarJacobianChartSum_even
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    haarJacobianChartSum L Nc Nf (-x) = haarJacobianChartSum L Nc Nf x ∧
    haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ (-x_Λ)) =
      haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x_Λ) := by
  have hev : ∀ v : Fin (blockFibreDim L Nc Nf) → ℝ,
      haarJacobianChartSum L Nc Nf (-v) = haarJacobianChartSum L Nc Nf v := fun v ↦ by
    unfold haarJacobianChartSum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordBlockSlice_neg_rcse, map_neg, haarExpJacobian_neg]
  refine ⟨hev x, ?_⟩
  rw [embedRegChartVec_neg_rcse]
  exact hev _

private lemma abs_sinh_le_abs_mul_cosh_rcse (t : ℝ) :
    |Real.sinh t| ≤ |t| * Real.cosh t ∧ |Real.sinh t| ≤ Real.cosh t := by
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hdiff_pos : 0 < Real.cosh t - |Real.sinh t| := by
    rcases le_total 0 t with ht | ht
    · have hs_nn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
      rw [abs_of_nonneg hs_nn, Real.cosh_eq, Real.sinh_eq]
      have he : 0 < Real.exp (-t) := Real.exp_pos (-t)
      linarith
    · have hs_np : Real.sinh t ≤ 0 := Real.sinh_nonpos_iff.mpr ht
      rw [abs_of_nonpos hs_np, Real.cosh_eq, Real.sinh_eq]
      have he : 0 < Real.exp t := Real.exp_pos t
      linarith
  have h1 : |Real.sinh t| ≤ Real.cosh t := by linarith
  have h2_nonneg : ∀ s : ℝ, 0 ≤ s → Real.sinh s ≤ s * Real.cosh s := fun s hs ↦ by
    let f : ℝ → ℝ := fun r ↦ r * Real.cosh r - Real.sinh r
    have hdf : ∀ r : ℝ, HasDerivAt f (r * Real.sinh r) r := fun r ↦ by
      have hd1 := (hasDerivAt_id r).mul (Real.hasDerivAt_cosh r)
      have hd2 := Real.hasDerivAt_sinh r
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp only [id]; ring
    rcases eq_or_lt_of_le hs with rfl | hpos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun r ↦ r * Real.sinh r) hpos
        (fun r _ ↦ (hdf r).continuousAt.continuousWithinAt) (fun r _ ↦ hdf r)
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero, sub_zero] at hslope
      have hc_nn : 0 ≤ c * Real.sinh c :=
        mul_nonneg hc.1.le (Real.sinh_nonneg_iff.mpr hc.1.le)
      have hfs : 0 ≤ f s := by
        have hm := mul_nonneg hc_nn hpos.le
        rw [hslope, div_mul_cancel₀ _ hpos.ne'] at hm
        exact hm
      dsimp only [f] at hfs
      linarith
  refine ⟨?_, h1⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), abs_of_nonneg ht]
    exact h2_nonneg t ht
  · have hnt : 0 ≤ -t := by linarith
    have hs := h2_nonneg (-t) hnt
    rw [Real.sinh_neg, Real.cosh_neg] at hs
    rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr ht), abs_of_nonpos ht]
    exact hs

/-- **`RCPF1` (`log_cosh_lip_and_quad_bounds`).**
    Global `1`-Lipschitz and local quadratic Lipschitz bounds for `Real.log (Real.cosh u)`. -/
theorem log_cosh_lip_and_quad_bounds (u v : ℝ) :
    0 < Real.cosh u ∧
    |Real.log (Real.cosh u) - Real.log (Real.cosh v)| ≤ |u - v| ∧
    |Real.log (Real.cosh u) - Real.log (Real.cosh v)| ≤ max |u| |v| * |u - v| := by
  have hcu : 0 < Real.cosh u := Real.cosh_pos u
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.log (Real.cosh s))
      (Real.sinh t / Real.cosh t) t := fun t ↦
    (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  have hord : ∀ a b : ℝ, a ≤ b →
      |Real.log (Real.cosh b) - Real.log (Real.cosh a)| ≤ b - a ∧
      |Real.log (Real.cosh b) - Real.log (Real.cosh a)| ≤ max |a| |b| * (b - a) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ Real.log (Real.cosh s)) (fun s ↦ Real.sinh s / Real.cosh s) hlt
        (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : Real.log (Real.cosh b) - Real.log (Real.cosh a) =
          (Real.sinh c / Real.cosh c) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ hba.ne']
      obtain ⟨h1, h2⟩ := abs_sinh_le_abs_mul_cosh_rcse c
      have hcc : 0 < Real.cosh c := Real.cosh_pos c
      have habs_c : |c| ≤ max |a| |b| := by
        rw [abs_le]
        have ha_le : -(max |a| |b|) ≤ a := by
          have := neg_abs_le a
          linarith [le_max_left |a| |b|]
        have hb_le : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [heq, abs_mul, abs_of_pos hba, abs_div, abs_of_pos hcc]
      have hd1 : |Real.sinh c| / Real.cosh c ≤ 1 := (div_le_one hcc).mpr h2
      have hd2 : |Real.sinh c| / Real.cosh c ≤ max |a| |b| := by
        have hq : |Real.sinh c| / Real.cosh c ≤ |c| := (div_le_iff₀ hcc).mpr h1
        exact hq.trans habs_c
      exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hba.le,
        mul_le_mul_of_nonneg_right hd2 hba.le⟩
  refine ⟨hcu, ?_⟩
  rcases le_total v u with hvu | huv
  · obtain ⟨h1, h2⟩ := hord v u hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hvu), max_comm |u| |v|]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hord u v huv
    have hneg : |Real.log (Real.cosh u) - Real.log (Real.cosh v)| =
        |Real.log (Real.cosh v) - Real.log (Real.cosh u)| := abs_sub_comm _ _
    have hvu_abs : |u - v| = v - u := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    rw [hneg, hvu_abs]
    exact ⟨h1, h2⟩

/-- **`RCPF1` (`stapledLinkNorm_shift_cosh_eq`).**
    Left Haar shift by `longTwoStep Uv (dblSite4D ℓ.1) ℓ.2` combined with Haar inversion `w ↦ w⁻¹`
    rewrites `stapledLinkNorm` into a positive `exp * cosh` integral whose even exponent has
    quadratic Hermitian deviation `(1 - R)ᴴ * (1 - R)`. -/
theorem stapledLinkNorm_shift_cosh_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a : ℝ) (Uv : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) :
    let H := carrierRange L
    let A : H → ℝ := fun w ↦ (a / 192) *
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
          longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)
    stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
      ∫ w : H, Real.exp ((A w + A w⁻¹) / 2) * Real.cosh ((A w - A w⁻¹) / 2) ∂(probHaar H) ∧
    (∀ R w : H,
      matrixPlaq L (R * w) + matrixPlaq L (R * w⁻¹) =
        2 * matrixPlaq L w - (Matrix.trace (((1 - R.1.1)ᴴ * (1 - R.1.1)) * w.1.1)).re) := by
  intro H A
  have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hA_c : Continuous A :=
    continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
  have hshift : stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
      ∫ w : H, Real.exp (A w) ∂(probHaar H) := by
    unfold stapledLinkNorm
    set g0 : H := longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
    have hmp := probHaar_mul_left H g0
    have hf_c : Continuous (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v)) := by
      simp_rw [stapledLinkAct_def]
      exact Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
          hH_c.comp (continuous_const.mul continuous_id)))
    have hsm : AEStronglyMeasurable
        (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v))
        (Measure.map (fun w : H ↦ g0 * w) (probHaar H)) := by
      rw [hmp]; exact hf_c.measurable.aestronglyMeasurable
    have him := integral_map (measurable_const_mul g0).aemeasurable hsm
    rw [hmp] at him
    rw [him]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [A, g0]; simp only [stapledLinkAct_def, mul_assoc]
  have hinv_int : (∫ w : H, Real.exp (A w⁻¹) ∂(probHaar H)) =
      ∫ w : H, Real.exp (A w) ∂(probHaar H) := by
    have hmp_inv := probHaar_inv H
    have hsm : AEStronglyMeasurable (fun w : H ↦ Real.exp (A w))
        (Measure.map (fun w : H ↦ w⁻¹) (probHaar H)) := by
      rw [hmp_inv]; exact (Real.continuous_exp.comp hA_c).measurable.aestronglyMeasurable
    have him := integral_map measurable_inv.aemeasurable hsm
    rw [hmp_inv] at him
    exact him.symm
  refine ⟨?_, fun R w ↦ ?_⟩
  · rw [hshift]
    have hint1 : Integrable (fun w : H ↦ Real.exp (A w)) (probHaar H) :=
      rcse_integrable_of_continuous_compact (Real.continuous_exp.comp hA_c)
    have hint2 : Integrable (fun w : H ↦ Real.exp (A w⁻¹)) (probHaar H) :=
      rcse_integrable_of_continuous_compact
        (Real.continuous_exp.comp (hA_c.comp continuous_inv))
    have hpt : (fun w : H ↦ Real.exp ((A w + A w⁻¹) / 2) * Real.cosh ((A w - A w⁻¹) / 2)) =
        fun w ↦ (1 / 2 : ℝ) * (Real.exp (A w) + Real.exp (A w⁻¹)) := by
      funext w
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
      have e1 : (A w + A w⁻¹) / 2 + (A w - A w⁻¹) / 2 = A w := by ring
      have e2 : (A w + A w⁻¹) / 2 + -((A w - A w⁻¹) / 2) = A w⁻¹ := by ring
      rw [e1, e2]; ring
    rw [hpt, integral_const_mul, integral_add hint1 hint2, hinv_int]
    ring
  · have hR_unit : (R.1.1)ᴴ * R.1.1 = 1 := (Unitary.mem_iff.mp R.1.2).1
    have hw_inv : (w⁻¹ : H).1.1 = (w.1.1)ᴴ := rfl
    have hquad : (1 - R.1.1)ᴴ * (1 - R.1.1) =
        ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + 1) - (R.1.1 + (R.1.1)ᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hR_unit]
      abel
    have htr_inv : (Matrix.trace (R.1.1 * (w.1.1)ᴴ)).re =
        (Matrix.trace ((R.1.1)ᴴ * w.1.1)).re := by
      have hc : Matrix.trace (w.1.1 * (R.1.1)ᴴ) = star (Matrix.trace (R.1.1 * (w.1.1)ᴴ)) := by
        simpa [Matrix.conjTranspose_mul] using
          (Matrix.trace_conjTranspose (R.1.1 * (w.1.1)ᴴ))
      have hre : (Matrix.trace (R.1.1 * (w.1.1)ᴴ)).re =
          (Matrix.trace (w.1.1 * (R.1.1)ᴴ)).re := by
        have := congrArg Complex.re hc
        simpa using this.symm
      rw [hre, Matrix.trace_mul_comm]
    change (Matrix.trace (R.1.1 * w.1.1)).re + (Matrix.trace (R.1.1 * (w⁻¹ : H).1.1)).re =
      2 * (Matrix.trace w.1.1).re - (Matrix.trace (((1 - R.1.1)ᴴ * (1 - R.1.1)) * w.1.1)).re
    rw [hw_inv, htr_inv, hquad, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re]
    ring

/-! ### Universal unitary-exponential chain telescoping & `log (stapledLinkNorm)` Lipschitz slope -/

private lemma abs_frobInner_le_mul_rcse {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : frobNorm A = 0
  · have hAz : A = 0 := frobNorm_eq_zero.mp hA0
    subst hAz
    have h0 : frobInner (0 : Matrix (Fin d) (Fin d) ℂ) B = 0 := by
      unfold frobInner; simp
    rw [h0, abs_zero, frobNorm_zero, zero_mul]
  · have hAp : 0 < frobNorm A := lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm hA0)
    set c : ℝ := -(frobInner A B / frobNorm A ^ 2)
    have hnn : 0 ≤ frobInner (B + c • A) (B + c • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; exact sq_nonneg _
    have hexp : frobInner (B + c • A) (B + c • A) =
        frobNorm B ^ 2 + 2 * c * frobInner A B + c ^ 2 * frobNorm A ^ 2 := by
      unfold frobInner
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Complex.add_re, Complex.add_re, Complex.add_re]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hsym : (Matrix.trace (Bᴴ * A)).re = (Matrix.trace (Aᴴ * B)).re := by
        have hc : Matrix.trace (Aᴴ * B) = star (Matrix.trace (Bᴴ * A)) := by
          simpa [Matrix.conjTranspose_mul] using (Matrix.trace_conjTranspose (Bᴴ * A))
        have := congrArg Complex.re hc
        simpa using this.symm
      rw [hsym]
      have hA2 : (Matrix.trace (Aᴴ * A)).re = frobNorm A ^ 2 := frobInner_self_eq_frobNorm_sq A
      have hB2 : (Matrix.trace (Bᴴ * B)).re = frobNorm B ^ 2 := frobInner_self_eq_frobNorm_sq B
      have hAB : (Matrix.trace (Aᴴ * B)).re = frobInner A B := rfl
      rw [hA2, hB2, hAB]; ring
    rw [hexp] at hnn
    have hsimp : frobNorm B ^ 2 + 2 * c * frobInner A B + c ^ 2 * frobNorm A ^ 2 =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp only [c]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) * frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith
    nlinarith [abs_nonneg (frobInner A B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma abs_re_trace_mul_le_rcse {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (A * B)).re| ≤ frobNorm A * frobNorm B := by
  have heq : (Matrix.trace (A * B)).re = frobInner Aᴴ B := by
    unfold frobInner; rw [Matrix.conjTranspose_conjTranspose]
  have hnorm_ct : frobNorm Aᴴ = frobNorm A := by
    have hsq : frobNorm Aᴴ ^ 2 = frobNorm A ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    nlinarith [frobNorm_nonneg Aᴴ, frobNorm_nonneg A]
  rw [heq, ← hnorm_ct]
  exact abs_frobInner_le_mul_rcse Aᴴ B

private lemma frobNorm_one_eq_sqrt_rcse (d : ℕ) :
    frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt (d : ℝ) := by
  have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    exact Complex.natCast_re d
  rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]

private lemma abs_re_trace_le_sqrt_mul_frobNorm_rcse {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace A).re| ≤ Real.sqrt (d : ℝ) * frobNorm A := by
  simpa only [Matrix.one_mul, frobNorm_one_eq_sqrt_rcse d] using
    abs_re_trace_mul_le_rcse (1 : Matrix (Fin d) (Fin d) ℂ) A

private lemma re_trace_eq_zero_of_skew_rcse {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) : (Matrix.trace A).re = 0 := by
  have h1 : (Matrix.trace A).re = (Matrix.trace Aᴴ).re := by
    have hc := congrArg Complex.re (Matrix.trace_conjTranspose A)
    exact hc.symm
  rw [hA, Matrix.trace_neg, Complex.neg_re] at h1
  linarith

/-- Perturbed alternating unitary-exponential chain product
    `U_1 * exp(Z_1 v) * ... * U_n * exp(Z_n v) * R_end`. -/
private def unitaryExpChainProd {d D : ℕ}
    (L : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
    (R_end : unitaryGroup (Fin d) ℂ) (v : Fin D → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  match L with
  | [] => R_end.1
  | (U, Z) :: tl => U.1 * NormedSpace.exp (Z v) * unitaryExpChainProd tl R_end v

/-- Unperturbed (`v = 0`) unitary product of `unitaryExpChainProd`. -/
private def unitaryExpChainBase {d D : ℕ}
    (L : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
    (R_end : unitaryGroup (Fin d) ℂ) : unitaryGroup (Fin d) ℂ :=
  match L with
  | [] => R_end
  | (U, _) :: tl => U * unitaryExpChainBase tl R_end

/-- First-order linear differential of `unitaryExpChainProd` around `v = 0`. -/
private def unitaryExpChainLin {d D : ℕ}
    (L : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
    (R_end : unitaryGroup (Fin d) ℂ) (dv : Fin D → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  match L with
  | [] => 0
  | (U, Z) :: tl =>
      U.1 * Z dv * (unitaryExpChainBase tl R_end).1 + U.1 * unitaryExpChainLin tl R_end dv

private lemma unitaryExpChainProd_isUnitary {d D : ℕ}
    (L : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
    (R_end : unitaryGroup (Fin d) ℂ) (v : Fin D → ℝ)
    (hskew : ∀ p ∈ L, (p.2 v)ᴴ = -p.2 v) :
    unitaryExpChainProd L R_end v ∈ unitaryGroup (Fin d) ℂ := by
  induction L with
  | nil => exact R_end.2
  | cons hd tl ih =>
      dsimp only [unitaryExpChainProd]
      have h1 : hd.1.1 ∈ unitaryGroup (Fin d) ℂ := hd.1.2
      have hexp : NormedSpace.exp (hd.2 v) ∈ unitaryGroup (Fin d) ℂ :=
        (expUnitary (hd.2 v) (hskew hd List.mem_cons_self)).2
      have htl : unitaryExpChainProd tl R_end v ∈ unitaryGroup (Fin d) ℂ :=
        ih fun p hp ↦ hskew p (List.mem_cons_of_mem _ hp)
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 hexp) htl

set_option maxHeartbeats 800000 in
-- list induction bounding chain deviation, Lipschitz difference, and linear remainder
private lemma unitaryExpChain_lip_and_lin_le {d D : ℕ}
    (L : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
    (R_end : unitaryGroup (Fin d) ℂ) {r_m : ℝ} (hrm_nn : 0 ≤ r_m) (hrm_le : r_m ≤ 1 / 8)
    (h0 : ∀ p ∈ L, p.2 0 = 0)
    (hsub : ∀ p ∈ L, ∀ x y, p.2 (x - y) = p.2 x - p.2 y)
    (hskew : ∀ p ∈ L, ∀ v, (p.2 v)ᴴ = -p.2 v)
    (x y : Fin D → ℝ)
    (hx_b : ∀ p ∈ L, frobNorm (p.2 x) ≤ r_m)
    (hy_b : ∀ p ∈ L, frobNorm (p.2 y) ≤ r_m) :
    frobNorm (unitaryExpChainProd L R_end x - (unitaryExpChainBase L R_end).1) ≤
      2 * (L.length : ℝ) * r_m ∧
    frobNorm (unitaryExpChainProd L R_end x - unitaryExpChainProd L R_end y) ≤
      2 * (L.map fun p ↦ frobNorm (p.2 (x - y))).sum ∧
    frobNorm ((unitaryExpChainProd L R_end x - unitaryExpChainProd L R_end y) -
        unitaryExpChainLin L R_end (x - y)) ≤
      4 * (L.length : ℝ) * r_m * (L.map fun p ↦ frobNorm (p.2 (x - y))).sum ∧
    |(Matrix.trace (unitaryExpChainLin L R_end (x - y))).re| ≤
      frobNorm ((unitaryExpChainBase L R_end).1 - 1) *
        (L.map fun p ↦ frobNorm (p.2 (x - y))).sum := by
  induction L with
  | nil =>
      simp [unitaryExpChainProd, unitaryExpChainBase, unitaryExpChainLin, frobNorm_zero]
  | cons hd tl ih =>
      obtain ⟨U, Z⟩ := hd
      have hmem_hd : (U, Z) ∈ (U, Z) :: tl := List.mem_cons_self
      have htl_mem : ∀ p ∈ tl, p ∈ (U, Z) :: tl := fun p hp ↦ List.mem_cons_of_mem _ hp
      obtain ⟨hb_tl, hlip_tl, hlin_tl, htr_tl⟩ := ih
        (fun p hp ↦ h0 p (htl_mem p hp))
        (fun p hp ↦ hsub p (htl_mem p hp))
        (fun p hp ↦ hskew p (htl_mem p hp))
        (fun p hp ↦ hx_b p (htl_mem p hp))
        (fun p hp ↦ hy_b p (htl_mem p hp))
      set Qx : unitaryGroup (Fin d) ℂ :=
        ⟨unitaryExpChainProd tl R_end x,
          unitaryExpChainProd_isUnitary tl R_end x fun p hp ↦ hskew p (htl_mem p hp) x⟩
      set Qy : unitaryGroup (Fin d) ℂ :=
        ⟨unitaryExpChainProd tl R_end y,
          unitaryExpChainProd_isUnitary tl R_end y fun p hp ↦ hskew p (htl_mem p hp) y⟩
      set Q0 : unitaryGroup (Fin d) ℂ := unitaryExpChainBase tl R_end
      set Ex : unitaryGroup (Fin d) ℂ :=
        ⟨NormedSpace.exp (Z x), (expUnitary (Z x) (hskew _ hmem_hd x)).2⟩
      set Ey : unitaryGroup (Fin d) ℂ :=
        ⟨NormedSpace.exp (Z y), (expUnitary (Z y) (hskew _ hmem_hd y)).2⟩
      have hZx : frobNorm (Z x) ≤ r_m := hx_b (U, Z) hmem_hd
      have hZy : frobNorm (Z y) ≤ r_m := hy_b (U, Z) hmem_hd
      have hZsub : Z (x - y) = Z x - Z y := hsub (U, Z) hmem_hd x y
      have hEx1 : frobNorm (Ex.1 - 1) ≤ 2 * r_m := by
        change frobNorm (NormedSpace.exp (Z x) - 1) ≤ 2 * r_m
        exact (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
      have hEy1 : frobNorm (Ey.1 - 1) ≤ 2 * r_m := by
        change frobNorm (NormedSpace.exp (Z y) - 1) ≤ 2 * r_m
        exact (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
      have hExy : frobNorm (Ex.1 - Ey.1) ≤ 2 * frobNorm (Z (x - y)) := by
        change frobNorm (NormedSpace.exp (Z x) - NormedSpace.exp (Z y)) ≤ _
        rw [hZsub]
        exact frobNorm_exp_sub_exp_le (by linarith)
      have hExy_lin : frobNorm (Ex.1 - Ey.1 - Z (x - y)) ≤ 4 * r_m * frobNorm (Z (x - y)) := by
        change frobNorm (NormedSpace.exp (Z x) - NormedSpace.exp (Z y) - Z (x - y)) ≤ _
        rw [hZsub]
        have h1 := exp_sub_exp_sub_linear_bound (Z x) (Z y)
        have hexp2 : Real.exp (frobNorm (Z x) + frobNorm (Z y)) ≤ 2 := by
          have hle_log2 : frobNorm (Z x) + frobNorm (Z y) ≤ Real.log 2 := by
            linarith [Real.log_two_gt_d9]
          exact (Real.exp_le_exp.mpr hle_log2).trans_eq (Real.exp_log zero_lt_two)
        have hsum2 : frobNorm (Z x) + frobNorm (Z y) ≤ 2 * r_m := by linarith
        have hmul2 : (frobNorm (Z x) + frobNorm (Z y)) *
            Real.exp (frobNorm (Z x) + frobNorm (Z y)) ≤ 4 * r_m := by
          nlinarith [frobNorm_nonneg (Z x), frobNorm_nonneg (Z y),
            Real.exp_pos (frobNorm (Z x) + frobNorm (Z y))]
        exact h1.trans (mul_le_mul_of_nonneg_right hmul2 (frobNorm_nonneg _))
      set S_tl : ℝ := (tl.map fun p ↦ frobNorm (p.2 (x - y))).sum
      have hS_nn : 0 ≤ S_tl := List.sum_nonneg (by
        intro r hr; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; exact frobNorm_nonneg _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- 1. Base deviation from x = 0
        dsimp only [unitaryExpChainProd, unitaryExpChainBase, List.length_cons]
        have hid : U.1 * Ex.1 * Qx.1 - (U * Q0).1 =
            U.1 * (Ex.1 - 1) * Qx.1 + U.1 * (Qx.1 - Q0.1) := by
          change U.1 * Ex.1 * Qx.1 - U.1 * Q0.1 = _
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub]; abel
        rw [hid]
        have h1 : frobNorm (U.1 * (Ex.1 - 1) * Qx.1) = frobNorm (Ex.1 - 1) := by
          rw [frobNorm_unitary_mul_right _ Qx, frobNorm_unitary_mul_left U]
        have h2 : frobNorm (U.1 * (Qx.1 - Q0.1)) = frobNorm (Qx.1 - Q0.1) :=
          frobNorm_unitary_mul_left U _
        have htri := frobNorm_add_le (U.1 * (Ex.1 - 1) * Qx.1) (U.1 * (Qx.1 - Q0.1))
        rw [h1, h2] at htri
        push_cast; linarith
      · -- 2. Lipschitz difference x vs y
        dsimp only [unitaryExpChainProd, List.map_cons, List.sum_cons]
        have hid : U.1 * Ex.1 * Qx.1 - U.1 * Ey.1 * Qy.1 =
            U.1 * (Ex.1 - Ey.1) * Qx.1 + (U * Ey).1 * (Qx.1 - Qy.1) := by
          change U.1 * Ex.1 * Qx.1 - U.1 * Ey.1 * Qy.1 =
            U.1 * (Ex.1 - Ey.1) * Qx.1 + (U.1 * Ey.1) * (Qx.1 - Qy.1)
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        rw [hid]
        have h1 : frobNorm (U.1 * (Ex.1 - Ey.1) * Qx.1) = frobNorm (Ex.1 - Ey.1) := by
          rw [frobNorm_unitary_mul_right _ Qx, frobNorm_unitary_mul_left U]
        have h2 : frobNorm ((U * Ey).1 * (Qx.1 - Qy.1)) = frobNorm (Qx.1 - Qy.1) :=
          frobNorm_unitary_mul_left (U * Ey) _
        have htri := frobNorm_add_le (U.1 * (Ex.1 - Ey.1) * Qx.1) ((U * Ey).1 * (Qx.1 - Qy.1))
        rw [h1, h2] at htri
        simp only [List.map_cons, List.sum_cons]
        linarith [hExy, hlip_tl]
      · -- 3. Remainder after subtracting unitaryExpChainLin
        dsimp only [unitaryExpChainProd, unitaryExpChainLin, List.length_cons,
          List.map_cons, List.sum_cons]
        have hid : (U.1 * Ex.1 * Qx.1 - U.1 * Ey.1 * Qy.1) -
              (U.1 * Z (x - y) * Q0.1 + U.1 * unitaryExpChainLin tl R_end (x - y)) =
            (U.1 * (Ex.1 - Ey.1 - Z (x - y)) * Qx.1 +
              U.1 * (Z (x - y) * (Qx.1 - Q0.1))) +
            (U.1 * ((Ey.1 - 1) * (Qx.1 - Qy.1)) +
              U.1 * ((Qx.1 - Qy.1) - unitaryExpChainLin tl R_end (x - y))) := by
          noncomm_ring
        rw [hid]
        have ht1 : frobNorm (U.1 * (Ex.1 - Ey.1 - Z (x - y)) * Qx.1) ≤
            4 * r_m * frobNorm (Z (x - y)) := by
          rw [frobNorm_unitary_mul_right _ Qx, frobNorm_unitary_mul_left U]
          exact hExy_lin
        have ht2 : frobNorm (U.1 * (Z (x - y) * (Qx.1 - Q0.1))) ≤
            2 * (tl.length : ℝ) * r_m * frobNorm (Z (x - y)) := by
          rw [frobNorm_unitary_mul_left U]
          have hm := frobNorm_mul_le (Z (x - y)) (Qx.1 - Q0.1)
          nlinarith [frobNorm_nonneg (Z (x - y)), hb_tl]
        have ht3 : frobNorm (U.1 * ((Ey.1 - 1) * (Qx.1 - Qy.1))) ≤ 4 * r_m * S_tl := by
          rw [frobNorm_unitary_mul_left U]
          have hm := frobNorm_mul_le (Ey.1 - 1) (Qx.1 - Qy.1)
          nlinarith [hEy1, hlip_tl, frobNorm_nonneg (Qx.1 - Qy.1)]
        have ht4 : frobNorm (U.1 * ((Qx.1 - Qy.1) - unitaryExpChainLin tl R_end (x - y))) ≤
            4 * (tl.length : ℝ) * r_m * S_tl := by
          rw [frobNorm_unitary_mul_left U]
          exact hlin_tl
        have ha1 := frobNorm_add_le (U.1 * (Ex.1 - Ey.1 - Z (x - y)) * Qx.1)
          (U.1 * (Z (x - y) * (Qx.1 - Q0.1)))
        have ha2 := frobNorm_add_le (U.1 * ((Ey.1 - 1) * (Qx.1 - Qy.1)))
          (U.1 * ((Qx.1 - Qy.1) - unitaryExpChainLin tl R_end (x - y)))
        have ha3 := frobNorm_add_le
          (U.1 * (Ex.1 - Ey.1 - Z (x - y)) * Qx.1 +
            U.1 * (Z (x - y) * (Qx.1 - Q0.1)))
          (U.1 * ((Ey.1 - 1) * (Qx.1 - Qy.1)) +
            U.1 * ((Qx.1 - Qy.1) - unitaryExpChainLin tl R_end (x - y)))
        dsimp only [S_tl] at ht3 ht4
        have htot := (ha3.trans (add_le_add ha1 ha2)).trans
          (add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4))
        refine htot.trans ?_
        simp only [List.map_cons, List.sum_cons]
        have hp_nn : 0 ≤ r_m * (tl.length : ℝ) * frobNorm (Z (x - y)) :=
          mul_nonneg (mul_nonneg hrm_nn (Nat.cast_nonneg _)) (frobNorm_nonneg _)
        push_cast; ring_nf at hp_nn ⊢; linarith
      · -- 4. Cyclic trace cancellation against P_0 - 1
        dsimp only [unitaryExpChainLin, unitaryExpChainBase, List.map_cons, List.sum_cons]
        rw [Matrix.trace_add, Complex.add_re]
        have htr_hd : |(Matrix.trace (U.1 * Z (x - y) * Q0.1)).re| ≤
            frobNorm ((U * Q0).1 - 1) * frobNorm (Z (x - y)) := by
          have hcyc : Matrix.trace (U.1 * Z (x - y) * Q0.1) =
              Matrix.trace ((Q0.1 * U.1 - 1) * Z (x - y)) + Matrix.trace (Z (x - y)) := by
            rw [← Matrix.trace_add]
            have h1 : (Q0.1 * U.1 - 1) * Z (x - y) + Z (x - y) =
                (Q0.1 * U.1) * Z (x - y) := by noncomm_ring
            rw [h1, Matrix.trace_mul_comm (U.1 * Z (x - y)) Q0.1,
              ← Matrix.mul_assoc Q0.1 U.1 (Z (x - y))]
          rw [hcyc, Complex.add_re, re_trace_eq_zero_of_skew_rcse (hskew _ hmem_hd (x - y)),
            add_zero]
          have hconj_eq : frobNorm (Q0.1 * U.1 - 1) = frobNorm ((U * Q0).1 - 1) := by
            have hid_c : U.1 * (Q0.1 * U.1 - 1) * (U⁻¹).1 = (U * Q0).1 - 1 := by
              have hUinv : U.1 * (U⁻¹).1 = 1 := by
                change (U * U⁻¹).1 = (1 : unitaryGroup (Fin d) ℂ).1; rw [mul_inv_cancel]
              change U.1 * (Q0.1 * U.1 - 1) * (U⁻¹).1 = U.1 * Q0.1 - 1
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
                Matrix.mul_assoc, hUinv, Matrix.mul_one]
            rw [← hid_c, frobNorm_unitary_mul_right _ U⁻¹, frobNorm_unitary_mul_left U]
          rw [← hconj_eq]
          exact abs_re_trace_mul_le_rcse (Q0.1 * U.1 - 1) (Z (x - y))
        -- For the tail term: U.1 * unitaryExpChainLin tl R_end (x - y) = unitaryExpChainLin of
        -- the head-absorbed tail (multiplying the first unitary of tl, or R_end if tl = [], by U)!
        have htr_gen : ∀ (L' : List (unitaryGroup (Fin d) ℂ ×
              ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
            (U' : unitaryGroup (Fin d) ℂ),
            (∀ p ∈ L', (p.2 (x - y))ᴴ = -p.2 (x - y)) →
            |(Matrix.trace (U'.1 * unitaryExpChainLin L' R_end (x - y))).re| ≤
              frobNorm ((U' * unitaryExpChainBase L' R_end).1 - 1) *
                (L'.map fun p ↦ frobNorm (p.2 (x - y))).sum := by
          intro L'; induction L' with
          | nil =>
              intro U' _
              simp only [unitaryExpChainLin, List.map_nil, List.sum_nil,
                Matrix.trace_zero, Complex.zero_re, abs_zero, mul_zero, le_refl]
          | cons hd2 tl2 ih2 =>
              intro U' hsk'
              obtain ⟨U2, Z2⟩ := hd2
              dsimp only [unitaryExpChainLin, unitaryExpChainBase]
              simp only [List.map_cons, List.sum_cons]
              rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
              set Q2 := unitaryExpChainBase tl2 R_end
              have h1 : |(Matrix.trace (U'.1 * (U2.1 * Z2 (x - y) * Q2.1))).re| ≤
                  frobNorm ((U' * (U2 * Q2)).1 - 1) * frobNorm (Z2 (x - y)) := by
                have hassoc : U'.1 * (U2.1 * Z2 (x - y) * Q2.1) =
                    (U' * U2).1 * Z2 (x - y) * Q2.1 := by
                  change U'.1 * (U2.1 * Z2 (x - y) * Q2.1) = (U'.1 * U2.1) * Z2 (x - y) * Q2.1
                  simp only [Matrix.mul_assoc]
                rw [hassoc]
                have hcyc : Matrix.trace ((U' * U2).1 * Z2 (x - y) * Q2.1) =
                    Matrix.trace ((Q2.1 * (U' * U2).1 - 1) * Z2 (x - y)) +
                      Matrix.trace (Z2 (x - y)) := by
                  rw [← Matrix.trace_add]
                  have hsub1 : (Q2.1 * (U' * U2).1 - 1) * Z2 (x - y) + Z2 (x - y) =
                      (Q2.1 * (U' * U2).1) * Z2 (x - y) := by noncomm_ring
                  rw [hsub1, Matrix.trace_mul_comm ((U' * U2).1 * Z2 (x - y)) Q2.1,
                    ← Matrix.mul_assoc Q2.1 (U' * U2).1 (Z2 (x - y))]
                rw [hcyc, Complex.add_re,
                  re_trace_eq_zero_of_skew_rcse (hsk' _ List.mem_cons_self), add_zero]
                have hconj_eq : frobNorm (Q2.1 * (U' * U2).1 - 1) =
                    frobNorm ((U' * (U2 * Q2)).1 - 1) := by
                  rw [← mul_assoc U' U2 Q2]
                  have hid_c : (U' * U2).1 * (Q2.1 * (U' * U2).1 - 1) * ((U' * U2)⁻¹).1 =
                      ((U' * U2) * Q2).1 - 1 := by
                    have hinv : (U' * U2).1 * ((U' * U2)⁻¹).1 = 1 := by
                      change ((U' * U2) * (U' * U2)⁻¹).1 = (1 : unitaryGroup (Fin d) ℂ).1
                      rw [mul_inv_cancel]
                    change (U' * U2).1 * (Q2.1 * (U' * U2).1 - 1) * ((U' * U2)⁻¹).1 =
                      (U' * U2).1 * Q2.1 - 1
                    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
                      Matrix.mul_assoc, hinv, Matrix.mul_one]
                  rw [← hid_c, frobNorm_unitary_mul_right _ (U' * U2)⁻¹,
                    frobNorm_unitary_mul_left (U' * U2)]
                rw [← hconj_eq]
                exact abs_re_trace_mul_le_rcse _ _
              have h2 : |(Matrix.trace (U'.1 *
                  (U2.1 * unitaryExpChainLin tl2 R_end (x - y)))).re| ≤
                  frobNorm ((U' * (U2 * Q2)).1 - 1) *
                    (tl2.map fun p ↦ frobNorm (p.2 (x - y))).sum := by
                have hassoc : U'.1 * (U2.1 * unitaryExpChainLin tl2 R_end (x - y)) =
                    (U' * U2).1 * unitaryExpChainLin tl2 R_end (x - y) := by
                  change U'.1 * (U2.1 * _) = (U'.1 * U2.1) * _
                  rw [Matrix.mul_assoc]
                rw [hassoc, ← mul_assoc U' U2 Q2]
                exact ih2 (U' * U2) fun p hp ↦ hsk' p (List.mem_cons_of_mem _ hp)
              have habs := abs_add_le
                (Matrix.trace (U'.1 * (U2.1 * Z2 (x - y) * Q2.1))).re
                (Matrix.trace (U'.1 * (U2.1 * unitaryExpChainLin tl2 R_end (x - y)))).re
              linarith [show frobNorm ((U' * (U2 * Q2)).1 - 1) *
                  (frobNorm (Z2 (x - y)) + (tl2.map fun p ↦ frobNorm (p.2 (x - y))).sum) =
                frobNorm ((U' * (U2 * Q2)).1 - 1) * frobNorm (Z2 (x - y)) +
                  frobNorm ((U' * (U2 * Q2)).1 - 1) *
                    (tl2.map fun p ↦ frobNorm (p.2 (x - y))).sum by ring]
        have htr_tail : |(Matrix.trace (U.1 * unitaryExpChainLin tl R_end (x - y))).re| ≤
            frobNorm ((U * Q0).1 - 1) * S_tl :=
          htr_gen tl U fun p hp ↦ hskew p (htl_mem p hp) (x - y)
        have habs := abs_add_le (Matrix.trace (U.1 * Z (x - y) * Q0.1)).re
          (Matrix.trace (U.1 * unitaryExpChainLin tl R_end (x - y))).re
        simp only [List.map_cons, List.sum_cons]
        dsimp only [Q0, S_tl] at htr_hd htr_tail habs ⊢
        linarith [show frobNorm ((U * unitaryExpChainBase tl R_end).1 - 1) *
            (frobNorm (Z (x - y)) + (tl.map fun p ↦ frobNorm (p.2 (x - y))).sum) =
          frobNorm ((U * unitaryExpChainBase tl R_end).1 - 1) * frobNorm (Z (x - y)) +
            frobNorm ((U * unitaryExpChainBase tl R_end).1 - 1) *
              (tl.map fun p ↦ frobNorm (p.2 (x - y))).sum by ring]

private lemma unitaryExpChain_odd_trace_lip_le {d D : ℕ}
    (L : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)))
    (R_end : unitaryGroup (Fin d) ℂ) {r_m : ℝ} (hrm_nn : 0 ≤ r_m) (hrm_le : r_m ≤ 1 / 8)
    (h0 : ∀ p ∈ L, p.2 0 = 0)
    (hneg : ∀ p ∈ L, ∀ v, p.2 (-v) = -p.2 v)
    (hsub : ∀ p ∈ L, ∀ x y, p.2 (x - y) = p.2 x - p.2 y)
    (hskew : ∀ p ∈ L, ∀ v, (p.2 v)ᴴ = -p.2 v)
    (x y : Fin D → ℝ)
    (hx_b : ∀ p ∈ L, frobNorm (p.2 x) ≤ r_m)
    (hy_b : ∀ p ∈ L, frobNorm (p.2 y) ≤ r_m) :
    |((Matrix.trace (unitaryExpChainProd L R_end x)).re -
        (Matrix.trace (unitaryExpChainProd L R_end (-x))).re) -
      ((Matrix.trace (unitaryExpChainProd L R_end y)).re -
        (Matrix.trace (unitaryExpChainProd L R_end (-y))).re)| ≤
      (2 * frobNorm ((unitaryExpChainBase L R_end).1 - 1) +
        8 * Real.sqrt (d : ℝ) * (L.length : ℝ) * r_m) *
        (L.map fun p ↦ frobNorm (p.2 (x - y))).sum := by
  have hx_nb : ∀ p ∈ L, frobNorm (p.2 (-x)) ≤ r_m := fun p hp ↦ by
    rw [hneg p hp x, frobNorm_neg]; exact hx_b p hp
  have hy_nb : ∀ p ∈ L, frobNorm (p.2 (-y)) ≤ r_m := fun p hp ↦ by
    rw [hneg p hp y, frobNorm_neg]; exact hy_b p hp
  have hlin_odd : unitaryExpChainLin L R_end ((-x) - (-y)) =
      -unitaryExpChainLin L R_end (x - y) := by
    have hdiff_neg : (-x) - (-y) = -(x - y) := by abel
    rw [hdiff_neg]
    have hgen : ∀ (L' : List (unitaryGroup (Fin d) ℂ × ((Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ))),
        (∀ p ∈ L', ∀ v, p.2 (-v) = -p.2 v) →
        unitaryExpChainLin L' R_end (-(x - y)) = -unitaryExpChainLin L' R_end (x - y) := by
      intro L'; induction L' with
      | nil => intro _; simp [unitaryExpChainLin]
      | cons hd tl ih =>
          intro hneg'
          dsimp only [unitaryExpChainLin]
          rw [hneg' hd List.mem_cons_self (x - y),
            ih (fun p hp ↦ hneg' p (List.mem_cons_of_mem _ hp)),
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg]
          abel
    exact hgen L hneg
  obtain ⟨_, _, hlin_pos, htr_pos⟩ := unitaryExpChain_lip_and_lin_le L R_end hrm_nn hrm_le
    h0 hsub hskew x y hx_b hy_b
  obtain ⟨_, _, hlin_neg, _⟩ := unitaryExpChain_lip_and_lin_le L R_end hrm_nn hrm_le
    h0 hsub hskew (-x) (-y) hx_nb hy_nb
  have hmap_neg : (L.map fun p ↦ frobNorm (p.2 ((-x) - (-y)))).sum =
      (L.map fun p ↦ frobNorm (p.2 (x - y))).sum := by
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hdiff_neg : (-x) - (-y) = -(x - y) := by abel
    rw [hdiff_neg, hneg p hp (x - y), frobNorm_neg]
  rw [hmap_neg] at hlin_neg
  set Px := unitaryExpChainProd L R_end x
  set Pnx := unitaryExpChainProd L R_end (-x)
  set Py := unitaryExpChainProd L R_end y
  set Pny := unitaryExpChainProd L R_end (-y)
  set D1 := unitaryExpChainLin L R_end (x - y)
  have hid : ((Matrix.trace Px).re - (Matrix.trace Pnx).re) -
        ((Matrix.trace Py).re - (Matrix.trace Pny).re) =
      2 * (Matrix.trace D1).re +
        (Matrix.trace ((Px - Py) - D1)).re -
        (Matrix.trace ((Pnx - Pny) - (-D1))).re := by
    simp only [Matrix.trace_sub, Matrix.trace_neg, Complex.sub_re, Complex.neg_re]
    ring
  rw [hid, ← hlin_odd]
  have he1 := (abs_re_trace_le_sqrt_mul_frobNorm_rcse ((Px - Py) - D1)).trans
    (mul_le_mul_of_nonneg_left hlin_pos (Real.sqrt_nonneg _))
  have he2 := (abs_re_trace_le_sqrt_mul_frobNorm_rcse
    ((Pnx - Pny) - unitaryExpChainLin L R_end ((-x) - (-y)))).trans
    (mul_le_mul_of_nonneg_left hlin_neg (Real.sqrt_nonneg _))
  have habs1 := abs_sub_le (2 * (Matrix.trace D1).re + (Matrix.trace ((Px - Py) - D1)).re) 0
    (Matrix.trace ((Pnx - Pny) - unitaryExpChainLin L R_end ((-x) - (-y)))).re
  rw [sub_zero, zero_sub, abs_neg] at habs1
  have habs2 := abs_add_le (2 * (Matrix.trace D1).re) (Matrix.trace ((Px - Py) - D1)).re
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs2
  nlinarith [habs1, habs2, htr_pos, he1, he2]

private lemma log_ratio_le_of_pointwise_rcse {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf_c : Continuous f) (hg_c : Continuous g)
    (hf_pos : ∀ w, 0 < f w) (hg_pos : ∀ w, 0 < g w)
    (hpt : ∀ w, |Real.log (f w) - Real.log (g w)| ≤ M) :
    |Real.log (∫ w, f w ∂μ) - Real.log (∫ w, g w ∂μ)| ≤ M := by
  have hne_univ : (Set.univ : Set Ω).Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (by rw [measure_univ]; exact one_ne_zero)
  have hint_f : Integrable f μ := rcse_integrable_of_continuous_compact hf_c
  have hint_g : Integrable g μ := rcse_integrable_of_continuous_compact hg_c
  have hIf_pos : 0 < ∫ w, f w ∂μ := by
    obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMinOn hne_univ hf_c.continuousOn
    have hm : ∀ w, f w₀ ≤ f w := fun w ↦ hw₀ (Set.mem_univ w)
    have hle := integral_mono (integrable_const (f w₀)) hint_f hm
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hf_pos w₀) hle
  have hIg_pos : 0 < ∫ w, g w ∂μ := by
    obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMinOn hne_univ hg_c.continuousOn
    have hm : ∀ w, g w₀ ≤ g w := fun w ↦ hw₀ (Set.mem_univ w)
    have hle := integral_mono (integrable_const (g w₀)) hint_g hm
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hg_pos w₀) hle
  have hfg : ∀ w, f w ≤ Real.exp M * g w := fun w ↦ by
    have h1 : Real.log (f w) ≤ M + Real.log (g w) := by linarith [(abs_le.mp (hpt w)).2]
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_add, Real.exp_log (hf_pos w), Real.exp_log (hg_pos w)] at h2
  have hgf : ∀ w, g w ≤ Real.exp M * f w := fun w ↦ by
    have h1 : Real.log (g w) ≤ M + Real.log (f w) := by linarith [(abs_le.mp (hpt w)).1]
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_add, Real.exp_log (hg_pos w), Real.exp_log (hf_pos w)] at h2
  have hi1 : (∫ w, f w ∂μ) ≤ Real.exp M * ∫ w, g w ∂μ := by
    have hm := integral_mono hint_f (hint_g.const_mul (Real.exp M)) hfg
    rwa [integral_const_mul] at hm
  have hi2 : (∫ w, g w ∂μ) ≤ Real.exp M * ∫ w, f w ∂μ := by
    have hm := integral_mono hint_g (hint_f.const_mul (Real.exp M)) hgf
    rwa [integral_const_mul] at hm
  rw [abs_le]
  have hl1 := Real.log_le_log hIf_pos hi1
  rw [Real.log_mul (Real.exp_pos M).ne' hIg_pos.ne', Real.log_exp] at hl1
  have hl2 := Real.log_le_log hIg_pos hi2
  rw [Real.log_mul (Real.exp_pos M).ne' hIf_pos.ne', Real.log_exp] at hl2
  exact ⟨by linarith, by linarith⟩

private lemma abs_sub_pos_le_abs_log_mul_add_rcse {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |u - v| ≤ |Real.log u - Real.log v| * (u + v) := by
  have hord : ∀ a b : ℝ, 0 < a → a ≤ b →
      b - a ≤ (Real.log b - Real.log a) * b := fun a b ha hab ↦ by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 := Real.add_one_le_exp (-(Real.log b - Real.log a))
    have hexp : Real.exp (-(Real.log b - Real.log a)) = a / b := by
      rw [neg_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    rw [hexp] at h1
    have hm := mul_le_mul_of_nonneg_right h1 hb.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hb.ne'] at hm
    linarith
  rcases le_total v u with hvu | huv
  · have h1 := hord v u hv hvu
    have hlog_nn : 0 ≤ Real.log u - Real.log v := sub_nonneg.mpr (Real.log_le_log hv hvu)
    rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg hlog_nn]
    nlinarith
  · have h1 := hord u v hu huv
    have hlog_nn : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr (Real.log_le_log hu huv)
    rw [abs_sub_comm u v, abs_sub_comm (Real.log u) (Real.log v),
      abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg hlog_nn]
    nlinarith

private lemma abs_log_sub_le_div_min_rcse {I₁ I₂ : ℝ} (h1 : 0 < I₁) (h2 : 0 < I₂) :
    |Real.log I₁ - Real.log I₂| ≤ |I₁ - I₂| / min I₁ I₂ := by
  have hmin : 0 < min I₁ I₂ := lt_min h1 h2
  have hord : ∀ a b : ℝ, 0 < a → a ≤ b → Real.log b - Real.log a ≤ (b - a) / a :=
    fun a b ha hab ↦ by
      have hq : 0 < b / a := div_pos (lt_of_lt_of_le ha hab) ha
      have hl := Real.log_le_sub_one_of_pos hq
      rw [Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne'] at hl
      have hsub : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
      linarith
  rcases le_total I₂ I₁ with h21 | h12
  · rw [min_eq_right h21, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h2 h21)),
      abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hord I₂ I₁ h2 h21
  · rw [min_eq_left h12, abs_sub_comm (Real.log I₁), abs_sub_comm I₁,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h1 h12)),
      abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hord I₁ I₂ h1 h12

private lemma stapledPathHolonomy_false_one_eq_longTwoStep_rcse {H_grp : Type*} [Group H_grp]
    {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → H_grp) (ℓ : Link4D Nc) :
    (fun _ : Fin 4 ↦ false) ∈ faceOffsets4D ℓ.2 ∧
    stapledPathHolonomy U ℓ (fun _ ↦ false) 1 =
      longTwoStep U (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 := by
  have hmem : (fun _ : Fin 4 ↦ false) ∈ faceOffsets4D ℓ.2 := by
    simp [faceOffsets4D]
  have hfwd : ∀ z : Site4D Nf,
      fwdTransPath U z (fun _ ↦ false) (1 : Equiv.Perm (Fin 4)) = 1 := fun z ↦ by
    unfold fwdTransPath condStepHol
    simp
  have hblk : blockSite4D (Nf := Nf) ℓ.1 (fun _ ↦ false) = dblSite4D (Nf := Nf) ℓ.1 := by
    funext μ
    simp [blockSite4D, dblSite4D]
  refine ⟨hmem, ?_⟩
  unfold stapledPathHolonomy
  rw [hfwd, hfwd, hblk]
  group

private lemma two_matrixPlaq_deficit_eq_frobNorm_sq_rcse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (w : carrierRange L) :
    frobNorm (w.1.1 - 1) ^ 2 = 2 * ((L.repDim : ℝ) - matrixPlaq L w) := by
  have hw_u : (w.1.1)ᴴ * w.1.1 = 1 := (Unitary.mem_iff.mp w.1.2).1
  rw [← frobInner_self_eq_frobNorm_sq]
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hw_u]
  simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Complex.sub_re, Complex.natCast_re]
  have htr_ct : (Matrix.trace (w.1.1)ᴴ).re = (Matrix.trace w.1.1).re := by
    simp
  rw [htr_ct]
  change (L.repDim : ℝ) - (Matrix.trace w.1.1).re - ((Matrix.trace w.1.1).re - (L.repDim : ℝ)) =
    2 * ((L.repDim : ℝ) - (Matrix.trace w.1.1).re)
  ring

set_option maxHeartbeats 1600000 in
-- two-regime Lipschitz bound for log(stapledLinkNorm) across 192 stapled paths
private lemma log_stapledLinkNorm_twoBounds_lip_rcse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_norm : ℝ, 1 ≤ C_norm ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        {a ρ₀ Δ_ℓ : ℝ} (_ha : 0 ≤ a) (_hρ₀ : 0 ≤ ρ₀) (_hρ1 : ρ₀ ≤ 1 / 4) (_hΔ : 0 ≤ Δ_ℓ)
        (Ux Uy : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
        (_hRx : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy Ux ℓ η σ)⁻¹ *
            longTwoStep Ux (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) - 1) ≤ ρ₀)
        (_hRy : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy Uy ℓ η σ)⁻¹ *
            longTwoStep Uy (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) - 1) ≤ ρ₀)
        (_hRxy : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy Ux ℓ η σ)⁻¹ *
            longTwoStep Ux (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) -
            (((stapledPathHolonomy Uy ℓ η σ)⁻¹ *
              longTwoStep Uy (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)) ≤ Δ_ℓ),
        |Real.log (stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ux ℓ) -
          Real.log (stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uy ℓ)| ≤
          min ((a * Real.sqrt (L.repDim : ℝ) * ρ₀ + 4 * a ^ 2 * (L.repDim : ℝ) * ρ₀) * Δ_ℓ)
            (if 1 ≤ a then
              C_norm * (a * Real.sqrt (L.repDim : ℝ) * ρ₀ +
                Real.sqrt (a * (1 + Real.log (1 + a)))) * Δ_ℓ
            else
              (a * Real.sqrt (L.repDim : ℝ) * ρ₀ + 4 * a ^ 2 * (L.repDim : ℝ) * ρ₀) * Δ_ℓ) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let d := L.repDim
  let m_H := lieDimSubgroup H hCl
  obtain ⟨C_lo, hClo_pos, hlo⟩ := haarBall_lower_regular H hCl
  set C_norm : ℝ := max 1 (64 * ((d : ℝ) + 1) * ((m_H : ℝ) + 4) * (Real.exp 2 / C_lo + 1))
  refine ⟨C_norm, le_max_left _ _,
    fun {Nc Nf} _ _ {a ρ₀ Δ_ℓ} ha hρ₀ hρ1 hΔ Ux Uy ℓ hRx hRy hRxy ↦ ?_⟩
  have hprob : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
  obtain ⟨hx_int, hquad_id⟩ := stapledLinkNorm_shift_cosh_eq L a Ux ℓ
  obtain ⟨hy_int, _⟩ := stapledLinkNorm_shift_cosh_eq L a Uy ℓ
  let Rx : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → H :=
    fun η σ ↦ (stapledPathHolonomy Ux ℓ η σ)⁻¹ * longTwoStep Ux (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
  let Ry : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → H :=
    fun η σ ↦ (stapledPathHolonomy Uy ℓ η σ)⁻¹ * longTwoStep Uy (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
  let Ax : H → ℝ := fun w ↦ (a / 192) *
    ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), matrixPlaq L (Rx η σ * w)
  let Ay : H → ℝ := fun w ↦ (a / 192) *
    ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), matrixPlaq L (Ry η σ * w)
  let Sx : H → ℝ := fun w ↦ (Ax w + Ax w⁻¹) / 2
  let Sy : H → ℝ := fun w ↦ (Ay w + Ay w⁻¹) / 2
  let Dx : H → ℝ := fun w ↦ (Ax w - Ax w⁻¹) / 2
  let Dy : H → ℝ := fun w ↦ (Ay w - Ay w⁻¹) / 2
  let Fx : H → ℝ := fun w ↦ Real.exp (Sx w) * Real.cosh (Dx w)
  let Fy : H → ℝ := fun w ↦ Real.exp (Sy w) * Real.cosh (Dy w)
  have hcard192 : ((faceOffsets4D ℓ.2).card : ℝ) * (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) =
      192 := by
    have hfo : (faceOffsets4D ℓ.2).card = 8 := by
      exact card_faceOffsets4D ℓ.2
    have hperm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    rw [hfo, hperm]; norm_num
  have hS_diff : ∀ w : H, |Sx w - Sy w| ≤ a * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ := fun w ↦ by
    have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        |(matrixPlaq L (Rx η σ * w) + matrixPlaq L (Rx η σ * w⁻¹)) -
          (matrixPlaq L (Ry η σ * w) + matrixPlaq L (Ry η σ * w⁻¹))| ≤
          2 * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ := fun η hη σ ↦ by
      rw [hquad_id (Rx η σ) w, hquad_id (Ry η σ) w]
      have hsub : (2 * matrixPlaq L w - (Matrix.trace (((1 - (Rx η σ).1.1)ᴴ *
              (1 - (Rx η σ).1.1)) * w.1.1)).re) -
            (2 * matrixPlaq L w - (Matrix.trace (((1 - (Ry η σ).1.1)ᴴ *
              (1 - (Ry η σ).1.1)) * w.1.1)).re) =
          (Matrix.trace ((((1 - (Ry η σ).1.1)ᴴ * (1 - (Ry η σ).1.1)) -
            ((1 - (Rx η σ).1.1)ᴴ * (1 - (Rx η σ).1.1))) * w.1.1)).re := by
        simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]; ring
      rw [hsub]
      set Ex := (Rx η σ).1.1 - 1
      set Ey := (Ry η σ).1.1 - 1
      have halgebraic : (1 - (Ry η σ).1.1)ᴴ * (1 - (Ry η σ).1.1) -
            (1 - (Rx η σ).1.1)ᴴ * (1 - (Rx η σ).1.1) =
          Eyᴴ * (Ey - Ex) + (Ey - Ex)ᴴ * Ex :=
        matrix_one_sub_quad_diff_eq_rcpf (Rx η σ).1.1 (Ry η σ).1.1
      have hExy : frobNorm (Ey - Ex) ≤ Δ_ℓ := by
        have heq : Ey - Ex = -((Rx η σ).1.1 - (Ry η σ).1.1) := by dsimp [Ex, Ey]; abel
        rw [heq, frobNorm_neg]; exact hRxy η hη σ
      have hfn_ct : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm Mᴴ = frobNorm M := fun M ↦ by
        have hsq : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
          rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
          unfold frobInner; rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
        nlinarith [frobNorm_nonneg Mᴴ, frobNorm_nonneg M]
      have hnorm_diff : frobNorm (((1 - (Ry η σ).1.1)ᴴ * (1 - (Ry η σ).1.1)) -
            ((1 - (Rx η σ).1.1)ᴴ * (1 - (Rx η σ).1.1))) ≤ 2 * ρ₀ * Δ_ℓ := by
        rw [halgebraic]
        have h1 : frobNorm (Eyᴴ * (Ey - Ex)) ≤ ρ₀ * Δ_ℓ :=
          (frobNorm_mul_le Eyᴴ (Ey - Ex)).trans (by
            rw [hfn_ct]; exact mul_le_mul (hRy η hη σ) hExy (frobNorm_nonneg _) hρ₀)
        have h2 : frobNorm ((Ey - Ex)ᴴ * Ex) ≤ Δ_ℓ * ρ₀ :=
          (frobNorm_mul_le (Ey - Ex)ᴴ Ex).trans (by
            rw [hfn_ct]; exact mul_le_mul hExy (hRx η hη σ) (frobNorm_nonneg _) hΔ)
        linarith [frobNorm_add_le (Eyᴴ * (Ey - Ex)) ((Ey - Ex)ᴴ * Ex)]
      have htr := abs_re_trace_mul_le_rcse
        (((1 - (Ry η σ).1.1)ᴴ * (1 - (Ry η σ).1.1)) -
          ((1 - (Rx η σ).1.1)ᴴ * (1 - (Rx η σ).1.1))) w.1.1
      have hwu : frobNorm w.1.1 = Real.sqrt (d : ℝ) := by
        simpa only [Matrix.one_mul, frobNorm_one_eq_sqrt_rcse d] using
          frobNorm_unitary_mul_right (1 : Matrix (Fin d) (Fin d) ℂ) w.1
      rw [hwu] at htr
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hsum_eq : Sx w - Sy w = (a / 384) *
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((matrixPlaq L (Rx η σ * w) + matrixPlaq L (Rx η σ * w⁻¹)) -
            (matrixPlaq L (Ry η σ * w) + matrixPlaq L (Ry η σ * w⁻¹))) := by
      dsimp only [Sx, Sy, Ax, Ay]
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      have hpull : ∀ (s1 s2 : ℝ), (a / 192 * s1) / 2 - (a / 192 * s2) / 2 =
          (a / 384) * (s1 - s2) := fun _ _ ↦ by ring
      rw [hpull, ← Finset.sum_sub_distrib]
      refine congrArg ((a / 384) * ·) (Finset.sum_congr rfl fun η _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]
    rw [hsum_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 384)]
    have hle1 : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((matrixPlaq L (Rx η σ * w) + matrixPlaq L (Rx η σ * w⁻¹)) -
            (matrixPlaq L (Ry η σ * w) + matrixPlaq L (Ry η σ * w⁻¹)))| ≤
        192 * (2 * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4), _|
          ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              (2 * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ) :=
            Finset.sum_le_sum fun η hη ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun σ _ ↦ hterm η hη σ)
        _ = ((faceOffsets4D ℓ.2).card : ℝ) *
              ((Fintype.card (Equiv.Perm (Fin 4)) : ℝ) *
                (2 * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = 192 * (2 * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ) := by
            rw [← mul_assoc, hcard192]
    nlinarith
  -- Skew-Hermitian trace identity: matrixPlaq(R*w) - matrixPlaq(R*w⁻¹) = Re Tr((R - Rᴴ)*(w - 1))
  have hD_skew : ∀ (R w : H),
      matrixPlaq L (R * w) - matrixPlaq L (R * w⁻¹) =
        (Matrix.trace ((R.1.1 - (R.1.1)ᴴ) * (w.1.1 - 1))).re := fun R w ↦ by
    have htr_inv : (Matrix.trace (R.1.1 * (w.1.1)ᴴ)).re =
        (Matrix.trace ((R.1.1)ᴴ * w.1.1)).re := by
      have hc : Matrix.trace (w.1.1 * (R.1.1)ᴴ) = star (Matrix.trace (R.1.1 * (w.1.1)ᴴ)) := by
        simpa [Matrix.conjTranspose_mul] using
          (Matrix.trace_conjTranspose (R.1.1 * (w.1.1)ᴴ))
      have hre : (Matrix.trace (R.1.1 * (w.1.1)ᴴ)).re =
          (Matrix.trace (w.1.1 * (R.1.1)ᴴ)).re := by
        have := congrArg Complex.re hc
        simpa using this.symm
      rw [hre, Matrix.trace_mul_comm]
    have hskew : (R.1.1 - (R.1.1)ᴴ)ᴴ = -(R.1.1 - (R.1.1)ᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]; abel
    have htr0 := re_trace_eq_zero_of_skew_rcse hskew
    change (Matrix.trace (R.1.1 * w.1.1)).re - (Matrix.trace (R.1.1 * (w.1.1)ᴴ)).re = _
    rw [htr_inv, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, htr0, sub_zero,
      Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hfn_ct : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm Mᴴ = frobNorm M := fun M ↦ by
    have hsq : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner; rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    nlinarith [frobNorm_nonneg Mᴴ, frobNorm_nonneg M]
  have hD_bds : ∀ w : H,
      |Dx w| ≤ a * ρ₀ * frobNorm (w.1.1 - 1) ∧
      |Dy w| ≤ a * ρ₀ * frobNorm (w.1.1 - 1) ∧
      |Dx w - Dy w| ≤ a * Δ_ℓ * frobNorm (w.1.1 - 1) := fun w ↦ by
    have h1 : ∀ (U_fn : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → H) (B : ℝ),
        0 ≤ B → (∀ η ∈ faceOffsets4D ℓ.2, ∀ σ, frobNorm ((U_fn η σ).1.1 - 1) ≤ B) →
        |(a / 384) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (matrixPlaq L (U_fn η σ * w) - matrixPlaq L (U_fn η σ * w⁻¹))| ≤
          a * B * frobNorm (w.1.1 - 1) := fun U_fn B _ hB ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 384)]
      have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          |matrixPlaq L (U_fn η σ * w) - matrixPlaq L (U_fn η σ * w⁻¹)| ≤
            2 * B * frobNorm (w.1.1 - 1) := fun η hη σ ↦ by
        rw [hD_skew (U_fn η σ) w]
        have heq : (U_fn η σ).1.1 - ((U_fn η σ).1.1)ᴴ =
            ((U_fn η σ).1.1 - 1) - ((U_fn η σ).1.1 - 1)ᴴ := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]; abel
        have hn : frobNorm ((U_fn η σ).1.1 - ((U_fn η σ).1.1)ᴴ) ≤ 2 * B := by
          rw [heq]
          have ht := frobNorm_sub_le ((U_fn η σ).1.1 - 1) ((U_fn η σ).1.1 - 1)ᴴ
          rw [hfn_ct] at ht
          linarith [hB η hη σ]
        exact (abs_re_trace_mul_le_rcse _ _).trans
          (mul_le_mul_of_nonneg_right hn (frobNorm_nonneg _))
      have hsum : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (matrixPlaq L (U_fn η σ * w) - matrixPlaq L (U_fn η σ * w⁻¹))| ≤
          192 * (2 * B * frobNorm (w.1.1 - 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4), _|
            ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                (2 * B * frobNorm (w.1.1 - 1)) :=
              Finset.sum_le_sum fun η hη ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun σ _ ↦ hterm η hη σ)
          _ = 192 * (2 * B * frobNorm (w.1.1 - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard192]
      nlinarith
    have hx_eq : Dx w = (a / 384) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (matrixPlaq L (Rx η σ * w) - matrixPlaq L (Rx η σ * w⁻¹)) := by
      dsimp only [Dx, Ax]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]; ring
    have hy_eq : Dy w = (a / 384) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (matrixPlaq L (Ry η σ * w) - matrixPlaq L (Ry η σ * w⁻¹)) := by
      dsimp only [Dy, Ay]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]; ring
    refine ⟨hx_eq ▸ h1 Rx ρ₀ hρ₀ hRx, hy_eq ▸ h1 Ry ρ₀ hρ₀ hRy, ?_⟩
    have hxy_eq : Dx w - Dy w = (a / 384) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((matrixPlaq L (Rx η σ * w) - matrixPlaq L (Rx η σ * w⁻¹)) -
          (matrixPlaq L (Ry η σ * w) - matrixPlaq L (Ry η σ * w⁻¹))) := by
      rw [hx_eq, hy_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
    rw [hxy_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 384)]
    have hterm_xy : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        |(matrixPlaq L (Rx η σ * w) - matrixPlaq L (Rx η σ * w⁻¹)) -
          (matrixPlaq L (Ry η σ * w) - matrixPlaq L (Ry η σ * w⁻¹))| ≤
          2 * Δ_ℓ * frobNorm (w.1.1 - 1) := fun η hη σ ↦ by
      rw [hD_skew (Rx η σ) w, hD_skew (Ry η σ) w, ← Complex.sub_re, ← Matrix.trace_sub,
        ← Matrix.sub_mul]
      have heq : ((Rx η σ).1.1 - ((Rx η σ).1.1)ᴴ) - ((Ry η σ).1.1 - ((Ry η σ).1.1)ᴴ) =
          ((Rx η σ).1.1 - (Ry η σ).1.1) - ((Rx η σ).1.1 - (Ry η σ).1.1)ᴴ := by
        rw [Matrix.conjTranspose_sub]; abel
      have hn : frobNorm (((Rx η σ).1.1 - ((Rx η σ).1.1)ᴴ) -
          ((Ry η σ).1.1 - ((Ry η σ).1.1)ᴴ)) ≤ 2 * Δ_ℓ := by
        rw [heq]
        have ht := frobNorm_sub_le ((Rx η σ).1.1 - (Ry η σ).1.1) ((Rx η σ).1.1 - (Ry η σ).1.1)ᴴ
        rw [hfn_ct] at ht
        linarith [hRxy η hη σ]
      exact (abs_re_trace_mul_le_rcse _ _).trans
        (mul_le_mul_of_nonneg_right hn (frobNorm_nonneg _))
    have hsum : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((matrixPlaq L (Rx η σ * w) - matrixPlaq L (Rx η σ * w⁻¹)) -
            (matrixPlaq L (Ry η σ * w) - matrixPlaq L (Ry η σ * w⁻¹)))| ≤
        192 * (2 * Δ_ℓ * frobNorm (w.1.1 - 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4), _|
          ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              (2 * Δ_ℓ * frobNorm (w.1.1 - 1)) :=
            Finset.sum_le_sum fun η hη ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun σ _ ↦ hterm_xy η hη σ)
        _ = 192 * (2 * Δ_ℓ * frobNorm (w.1.1 - 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard192]
    nlinarith
  have hFx_pos : ∀ w, 0 < Fx w := fun w ↦ mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hFy_pos : ∀ w, 0 < Fy w := fun w ↦ mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hAx_c : Continuous Ax := continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    continuous_finsetSum _ fun _ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
  have hAy_c : Continuous Ay := continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    continuous_finsetSum _ fun _ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
  have hFx_c : Continuous Fx :=
    (Real.continuous_exp.comp ((hAx_c.add (hAx_c.comp continuous_inv)).div_const 2)).mul
      (Real.continuous_cosh.comp ((hAx_c.sub (hAx_c.comp continuous_inv)).div_const 2))
  have hFy_c : Continuous Fy :=
    (Real.continuous_exp.comp ((hAy_c.add (hAy_c.comp continuous_inv)).div_const 2)).mul
      (Real.continuous_cosh.comp ((hAy_c.sub (hAy_c.comp continuous_inv)).div_const 2))
  have hw1_le : ∀ w : H, frobNorm (w.1.1 - 1) ≤ 2 * Real.sqrt (d : ℝ) := fun w ↦ by
    have ht := frobNorm_sub_le w.1.1 1
    have hwu : frobNorm w.1.1 = Real.sqrt (d : ℝ) := by
      simpa only [Matrix.one_mul, frobNorm_one_eq_sqrt_rcse d] using
        frobNorm_unitary_mul_right (1 : Matrix (Fin d) (Fin d) ℂ) w.1
    rw [hwu, frobNorm_one_eq_sqrt_rcse d] at ht
    linarith
  -- Bound I (all a >= 0)
  have hBoundI :
      |Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ux ℓ) -
        Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uy ℓ)| ≤
      (a * Real.sqrt (d : ℝ) * ρ₀ + 4 * a ^ 2 * (d : ℝ) * ρ₀) * Δ_ℓ := by
    rw [hx_int, hy_int]
    refine log_ratio_le_of_pointwise_rcse (probHaar H) (by positivity) hFx_c hFy_c hFx_pos hFy_pos
      fun w ↦ ?_
    have hlogF : Real.log (Fx w) - Real.log (Fy w) =
        (Sx w - Sy w) + (Real.log (Real.cosh (Dx w)) - Real.log (Real.cosh (Dy w))) := by
      dsimp only [Fx, Fy]
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne',
        Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
      ring
    rw [hlogF]
    obtain ⟨hDx, hDy, hDxy⟩ := hD_bds w
    have hcw := (log_cosh_lip_and_quad_bounds (Dx w) (Dy w)).2.2
    have hw_n := hw1_le w
    have hmaxD : max |Dx w| |Dy w| ≤ a * ρ₀ * (2 * Real.sqrt (d : ℝ)) :=
      max_le (hDx.trans (mul_le_mul_of_nonneg_left hw_n (mul_nonneg ha hρ₀)))
        (hDy.trans (mul_le_mul_of_nonneg_left hw_n (mul_nonneg ha hρ₀)))
    have hDxy_le : |Dx w - Dy w| ≤ a * Δ_ℓ * (2 * Real.sqrt (d : ℝ)) :=
      hDxy.trans (mul_le_mul_of_nonneg_left hw_n (mul_nonneg ha hΔ))
    have hprod : max |Dx w| |Dy w| * |Dx w - Dy w| ≤ 4 * a ^ 2 * (d : ℝ) * ρ₀ * Δ_ℓ := by
      have hm := mul_le_mul hmaxD hDxy_le (abs_nonneg _) (by positivity)
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg d)
      have halg : (a * ρ₀ * (2 * Real.sqrt (d : ℝ))) * (a * Δ_ℓ * (2 * Real.sqrt (d : ℝ))) =
          4 * a ^ 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * ρ₀ * Δ_ℓ := by ring
      rw [halg, hsqd] at hm
      exact hm
    have habs := abs_add_le (Sx w - Sy w)
      (Real.log (Real.cosh (Dx w)) - Real.log (Real.cosh (Dy w)))
    linarith [hS_diff w, hcw.trans hprod]
  by_cases ha1 : 1 ≤ a
  · simp only [ha1, ↓reduceIte]
    refine le_min hBoundI ?_
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hd_pos : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast (le_trans (by decide : 1 ≤ 2) L.hrepDim)
    -- Concentration bound E_{Fz}[frobNorm(w - 1)] for Fz in {Fx, Fy}
    have hconc : ∀ (U_fn : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → H),
        (∀ η ∈ faceOffsets4D ℓ.2, ∀ σ, frobNorm ((U_fn η σ).1.1 - 1) ≤ ρ₀) →
        let A_fn : H → ℝ := fun w ↦ (a / 192) *
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), matrixPlaq L (U_fn η σ * w)
        let F_fn : H → ℝ := fun w ↦
          Real.exp ((A_fn w + A_fn w⁻¹) / 2) * Real.cosh ((A_fn w - A_fn w⁻¹) / 2)
        0 < ∫ w : H, F_fn w ∂(probHaar H) ∧
        a * ((∫ w : H, frobNorm (w.1.1 - 1) * F_fn w ∂(probHaar H)) /
            (∫ w : H, F_fn w ∂(probHaar H))) ≤
          4 * a * ρ₀ +
            (4 * Real.sqrt ((m_H : ℝ) + 4) + 2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo) *
              Real.sqrt (a * (1 + Real.log (1 + a))) := by
      intro U_fn hRU A_fn F_fn
      have hA_c : Continuous A_fn := continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_finsetSum _ fun _ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
      have hw_c : Continuous (fun w : H ↦ frobNorm (w.1.1 - 1)) := by
        have hsub_c : Continuous (fun w : H ↦ w.1.1 - (1 : Matrix (Fin d) (Fin d) ℂ)) :=
          (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
        have hfn_eq : (fun w : H ↦ frobNorm (w.1.1 - 1)) =
            fun w ↦ Real.sqrt (frobInner (w.1.1 - 1) (w.1.1 - 1)) := by
          funext w
          rw [frobInner_self_eq_frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg _)]
        rw [hfn_eq]
        refine Real.continuous_sqrt.comp ?_
        unfold frobInner
        exact Complex.continuous_re.comp
          (Continuous.matrix_trace ((Continuous.matrix_conjTranspose hsub_c).matrix_mul hsub_c))
      have hpt_F : ∀ w : H, F_fn w = (1 / 2 : ℝ) * (Real.exp (A_fn w) + Real.exp (A_fn w⁻¹)) :=
        fun w ↦ by
          dsimp only [F_fn]
          rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
          have e1 : (A_fn w + A_fn w⁻¹) / 2 + (A_fn w - A_fn w⁻¹) / 2 = A_fn w := by ring
          have e2 : (A_fn w + A_fn w⁻¹) / 2 + -((A_fn w - A_fn w⁻¹) / 2) = A_fn w⁻¹ := by ring
          rw [e1, e2]; ring
      have hinv_n : ∀ w : H, frobNorm ((w⁻¹ : H).1.1 - 1) = frobNorm (w.1.1 - 1) := fun w ↦ by
        have h1 : (w⁻¹ : H).1.1 - 1 = (w.1.1 - 1)ᴴ := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]; rfl
        rw [h1, hfn_ct]
      have hmp_inv := probHaar_inv H
      have hF_eq_A : (∫ w : H, F_fn w ∂(probHaar H)) =
          ∫ w : H, Real.exp (A_fn w) ∂(probHaar H) := by
        have hi1 : Integrable (fun w : H ↦ Real.exp (A_fn w)) (probHaar H) :=
          rcse_integrable_of_continuous_compact (Real.continuous_exp.comp hA_c)
        have hi2 : Integrable (fun w : H ↦ Real.exp (A_fn w⁻¹)) (probHaar H) :=
          rcse_integrable_of_continuous_compact
            (Real.continuous_exp.comp (hA_c.comp continuous_inv))
        have him : (∫ w : H, Real.exp (A_fn w⁻¹) ∂(probHaar H)) =
            ∫ w : H, Real.exp (A_fn w) ∂(probHaar H) := by
          have hsm : AEStronglyMeasurable (fun w : H ↦ Real.exp (A_fn w))
              (Measure.map (fun w : H ↦ w⁻¹) (probHaar H)) := by
            rw [hmp_inv]; exact hi1.aestronglyMeasurable
          have h := integral_map measurable_inv.aemeasurable hsm
          rw [hmp_inv] at h; exact h.symm
        simp_rw [hpt_F]
        rw [integral_const_mul, integral_add hi1 hi2, him]; ring
      have hNF_eq_A : (∫ w : H, frobNorm (w.1.1 - 1) * F_fn w ∂(probHaar H)) =
          ∫ w : H, frobNorm (w.1.1 - 1) * Real.exp (A_fn w) ∂(probHaar H) := by
        have hg1_c : Continuous (fun w : H ↦ frobNorm (w.1.1 - 1) * Real.exp (A_fn w)) :=
          hw_c.mul (Real.continuous_exp.comp hA_c)
        have hi1 : Integrable (fun w : H ↦ frobNorm (w.1.1 - 1) * Real.exp (A_fn w))
            (probHaar H) := rcse_integrable_of_continuous_compact hg1_c
        have hi2 : Integrable (fun w : H ↦ frobNorm (w.1.1 - 1) * Real.exp (A_fn w⁻¹))
            (probHaar H) := rcse_integrable_of_continuous_compact
              (hw_c.mul (Real.continuous_exp.comp (hA_c.comp continuous_inv)))
        have him : (∫ w : H, frobNorm (w.1.1 - 1) * Real.exp (A_fn w⁻¹) ∂(probHaar H)) =
            ∫ w : H, frobNorm (w.1.1 - 1) * Real.exp (A_fn w) ∂(probHaar H) := by
          have hsm : AEStronglyMeasurable
              (fun w : H ↦ frobNorm (w.1.1 - 1) * Real.exp (A_fn w))
              (Measure.map (fun w : H ↦ w⁻¹) (probHaar H)) := by
            rw [hmp_inv]; exact hi1.aestronglyMeasurable
          have h := integral_map measurable_inv.aemeasurable hsm
          rw [hmp_inv] at h
          have hcongr : (∫ w : H, frobNorm ((w⁻¹ : H).1.1 - 1) * Real.exp (A_fn w⁻¹)
              ∂(probHaar H)) =
              ∫ w : H, frobNorm (w.1.1 - 1) * Real.exp (A_fn w⁻¹) ∂(probHaar H) :=
            integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only; rw [hinv_n w])
          linarith
        have hrew : (fun w : H ↦ frobNorm (w.1.1 - 1) * F_fn w) =
            fun w ↦ (1 / 2 : ℝ) * (frobNorm (w.1.1 - 1) * Real.exp (A_fn w) +
              frobNorm (w.1.1 - 1) * Real.exp (A_fn w⁻¹)) := by
          funext w; rw [hpt_F w]; ring
        rw [hrew, integral_const_mul, integral_add hi1 hi2, him]; ring
      -- Lower bound on Z = ∫ exp(A_fn w) dw over haarBall H (1 / (1 + a))
      set r_b : ℝ := 1 / (1 + a)
      have hrb_pos : 0 < r_b := by dsimp [r_b]; positivity
      have hrb_le1 : r_b ≤ 1 := by
        dsimp [r_b]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hA_bds : ∀ w : H,
          a * (d : ℝ) - a * ρ₀ ^ 2 - a * frobNorm (w.1.1 - 1) ^ 2 ≤ A_fn w ∧
          A_fn w ≤ a * (d : ℝ) - (a / 4) * frobNorm (w.1.1 - 1) ^ 2 + (a / 2) * ρ₀ ^ 2 :=
        fun w ↦ by
          have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              (d : ℝ) - ρ₀ ^ 2 - frobNorm (w.1.1 - 1) ^ 2 ≤ matrixPlaq L (U_fn η σ * w) ∧
              matrixPlaq L (U_fn η σ * w) ≤
                (d : ℝ) - (1 / 4 : ℝ) * frobNorm (w.1.1 - 1) ^ 2 + (1 / 2 : ℝ) * ρ₀ ^ 2 :=
            fun η hη σ ↦ by
              have hdef := two_matrixPlaq_deficit_eq_frobNorm_sq_rcse L (U_fn η σ * w)
              have hid_prod : (U_fn η σ * w).1.1 - 1 =
                  (U_fn η σ).1.1 * (w.1.1 - 1) + ((U_fn η σ).1.1 - 1) := by
                change (U_fn η σ).1.1 * w.1.1 - 1 = _
                rw [Matrix.mul_sub, Matrix.mul_one]; abel
              have htri1 : frobNorm ((U_fn η σ * w).1.1 - 1) ≤
                  frobNorm (w.1.1 - 1) + ρ₀ := by
                rw [hid_prod]
                have ht := frobNorm_add_le ((U_fn η σ).1.1 * (w.1.1 - 1)) ((U_fn η σ).1.1 - 1)
                rw [frobNorm_unitary_mul_left (U_fn η σ).1] at ht
                linarith [hRU η hη σ]
              have hid_w : (U_fn η σ).1.1 * (w.1.1 - 1) =
                  ((U_fn η σ * w).1.1 - 1) - ((U_fn η σ).1.1 - 1) := by
                rw [hid_prod]; abel
              have htri2 : frobNorm (w.1.1 - 1) ≤
                  frobNorm ((U_fn η σ * w).1.1 - 1) + ρ₀ := by
                have ht := frobNorm_sub_le ((U_fn η σ * w).1.1 - 1) ((U_fn η σ).1.1 - 1)
                rw [← hid_w, frobNorm_unitary_mul_left (U_fn η σ).1] at ht
                linarith [hRU η hη σ]
              have hsq1 : frobNorm ((U_fn η σ * w).1.1 - 1) ^ 2 ≤
                  2 * frobNorm (w.1.1 - 1) ^ 2 + 2 * ρ₀ ^ 2 := by
                nlinarith [frobNorm_nonneg ((U_fn η σ * w).1.1 - 1),
                  sq_nonneg (frobNorm (w.1.1 - 1) - ρ₀)]
              have hsq2 : frobNorm (w.1.1 - 1) ^ 2 ≤
                  2 * frobNorm ((U_fn η σ * w).1.1 - 1) ^ 2 + 2 * ρ₀ ^ 2 := by
                nlinarith [frobNorm_nonneg (w.1.1 - 1),
                  sq_nonneg (frobNorm ((U_fn η σ * w).1.1 - 1) - ρ₀)]
              exact ⟨by linarith, by linarith⟩
          have hlo_sum : 192 * ((d : ℝ) - ρ₀ ^ 2 - frobNorm (w.1.1 - 1) ^ 2) ≤
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L (U_fn η σ * w) := by
            calc 192 * ((d : ℝ) - ρ₀ ^ 2 - frobNorm (w.1.1 - 1) ^ 2)
                = ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                    ((d : ℝ) - ρ₀ ^ 2 - frobNorm (w.1.1 - 1) ^ 2) := by
                    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    rw [← mul_assoc, hcard192]
              _ ≤ _ := Finset.sum_le_sum fun η hη ↦
                    Finset.sum_le_sum fun σ _ ↦ (hterm η hη σ).1
          have hhi_sum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L (U_fn η σ * w)) ≤
              192 * ((d : ℝ) - (1 / 4 : ℝ) * frobNorm (w.1.1 - 1) ^ 2 + (1 / 2 : ℝ) * ρ₀ ^ 2) := by
            calc _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                    ((d : ℝ) - (1 / 4 : ℝ) * frobNorm (w.1.1 - 1) ^ 2 + (1 / 2 : ℝ) * ρ₀ ^ 2) :=
                    Finset.sum_le_sum fun η hη ↦
                      Finset.sum_le_sum fun σ _ ↦ (hterm η hη σ).2
              _ = 192 * ((d : ℝ) - (1 / 4 : ℝ) * frobNorm (w.1.1 - 1) ^ 2 +
                    (1 / 2 : ℝ) * ρ₀ ^ 2) := by
                    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    rw [← mul_assoc, hcard192]
          dsimp only [A_fn]
          have hm1 := mul_le_mul_of_nonneg_left hlo_sum (by positivity : 0 ≤ a / 192)
          have hm2 := mul_le_mul_of_nonneg_left hhi_sum (by positivity : 0 ≤ a / 192)
          exact ⟨by linarith, by linarith⟩
      have hZ_ge : C_lo * r_b ^ m_H * Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1) ≤
          ∫ w : H, Real.exp (A_fn w) ∂(probHaar H) := by
        have hmeas_b : MeasurableSet (haarBall H r_b) := measurableSet_haarBall H r_b
        have hint_e : Integrable (fun w : H ↦ Real.exp (A_fn w)) (probHaar H) :=
          rcse_integrable_of_continuous_compact (Real.continuous_exp.comp hA_c)
        have hpt_b : ∀ w : H,
            (haarBall H r_b).indicator
              (fun _ ↦ Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1)) w ≤ Real.exp (A_fn w) :=
          fun w ↦ by
            by_cases hw : w ∈ haarBall H r_b
            · rw [Set.indicator_of_mem hw]
              refine Real.exp_le_exp.mpr ?_
              have hnw : frobNorm (w.1.1 - 1) ≤ r_b := hw
              have hsq : frobNorm (w.1.1 - 1) ^ 2 ≤ r_b ^ 2 :=
                pow_le_pow_left₀ (frobNorm_nonneg _) hnw 2
              have har2 : a * r_b ^ 2 ≤ 1 := by
                dsimp only [r_b]
                have h1 : a ≤ (1 + a) ^ 2 := by nlinarith
                rw [one_div, inv_pow, ← div_eq_mul_inv]
                exact div_le_one_of_le₀ h1 (by positivity)
              have hlo_w := (hA_bds w).1
              nlinarith
            · rw [Set.indicator_of_notMem hw]; exact (Real.exp_pos _).le
        have hmono := integral_mono ((integrable_const _).indicator hmeas_b) hint_e hpt_b
        rw [MeasureTheory.integral_indicator_const _ hmeas_b, smul_eq_mul] at hmono
        exact (mul_le_mul_of_nonneg_right (hlo r_b hrb_pos hrb_le1)
          (by positivity)).trans hmono
      have hZ_pos : 0 < ∫ w : H, Real.exp (A_fn w) ∂(probHaar H) :=
        lt_of_lt_of_le (by positivity) hZ_ge
      refine ⟨hF_eq_A ▸ hZ_pos, ?_⟩
      rw [hF_eq_A, hNF_eq_A]
      -- Cutoff R_cut := max (4 * rho0) R_gauss
      have hlog1a_nn : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
      set R_gauss : ℝ := Real.sqrt ((16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) / a)
      set R_cut : ℝ := max (4 * ρ₀) R_gauss
      have hRg_nn : 0 ≤ R_gauss := Real.sqrt_nonneg _
      have hpt_num : ∀ w : H,
          frobNorm (w.1.1 - 1) * Real.exp (A_fn w) ≤
            (4 * ρ₀ + R_gauss) * Real.exp (A_fn w) +
            (2 * Real.sqrt (d : ℝ)) *
              Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
                (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) := fun w ↦ by
        by_cases hle : frobNorm (w.1.1 - 1) ≤ R_cut
        · have hrc : R_cut ≤ 4 * ρ₀ + R_gauss :=
            max_le (by linarith) (by linarith)
          have h1 : frobNorm (w.1.1 - 1) * Real.exp (A_fn w) ≤
              (4 * ρ₀ + R_gauss) * Real.exp (A_fn w) :=
            mul_le_mul_of_nonneg_right (hle.trans hrc) (Real.exp_pos _).le
          have h2 : 0 ≤ (2 * Real.sqrt (d : ℝ)) *
              Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
                (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) := by positivity
          linarith
        · push Not at hle
          have hgt4 : 4 * ρ₀ < frobNorm (w.1.1 - 1) := lt_of_le_of_lt (le_max_left _ _) hle
          have hgtG : R_gauss < frobNorm (w.1.1 - 1) := lt_of_le_of_lt (le_max_right _ _) hle
          have hsq4 : 16 * ρ₀ ^ 2 ≤ frobNorm (w.1.1 - 1) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hgt4.le 2; linarith
          have hsqG : (16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) / a ≤
              frobNorm (w.1.1 - 1) ^ 2 := by
            have h := pow_le_pow_left₀ hRg_nn hgtG.le 2
            rwa [Real.sq_sqrt (by positivity)] at h
          have ha_sqG : 16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1) ≤
              a * frobNorm (w.1.1 - 1) ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hsqG ha
            rwa [mul_div_cancel₀ _ ha_pos.ne'] at hm
          have hhi := (hA_bds w).2
          have hexp_le : Real.exp (A_fn w) ≤
              Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
                (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith
          have hw_n := hw1_le w
          have hprod := mul_le_mul hw_n hexp_le (Real.exp_pos _).le (by positivity)
          have hnn1 : 0 ≤ (4 * ρ₀ + R_gauss) * Real.exp (A_fn w) := by positivity
          linarith
      have hint_lhs : Integrable (fun w : H ↦ frobNorm (w.1.1 - 1) * Real.exp (A_fn w))
          (probHaar H) :=
        rcse_integrable_of_continuous_compact (hw_c.mul (Real.continuous_exp.comp hA_c))
      have hint_e : Integrable (fun w : H ↦ Real.exp (A_fn w)) (probHaar H) :=
        rcse_integrable_of_continuous_compact (Real.continuous_exp.comp hA_c)
      have hint_r_num : Integrable (fun w : H ↦
          (4 * ρ₀ + R_gauss) * Real.exp (A_fn w) +
          (2 * Real.sqrt (d : ℝ)) *
            Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
              (((m_H : ℝ) + 1) * Real.log (1 + a) + 1))) (probHaar H) :=
        (hint_e.const_mul (4 * ρ₀ + R_gauss)).add (integrable_const _)
      have hnum_le := integral_mono hint_lhs hint_r_num hpt_num
      rw [integral_add (hint_e.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hnum_le
      have hdiv : (∫ w : H, frobNorm (w.1.1 - 1) * Real.exp (A_fn w) ∂(probHaar H)) /
            (∫ w : H, Real.exp (A_fn w) ∂(probHaar H)) ≤
          (4 * ρ₀ + R_gauss) +
            (2 * Real.sqrt (d : ℝ) *
              Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
                (((m_H : ℝ) + 1) * Real.log (1 + a) + 1))) /
              (C_lo * r_b ^ m_H * Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1)) := by
        have hd1 := div_le_div_of_nonneg_right hnum_le hZ_pos.le
        rw [add_div, mul_div_cancel_right₀ _ hZ_pos.ne'] at hd1
        have hd2 : (2 * Real.sqrt (d : ℝ) *
              Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
                (((m_H : ℝ) + 1) * Real.log (1 + a) + 1))) /
              (∫ w : H, Real.exp (A_fn w) ∂(probHaar H)) ≤
            (2 * Real.sqrt (d : ℝ) *
              Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 -
                (((m_H : ℝ) + 1) * Real.log (1 + a) + 1))) /
              (C_lo * r_b ^ m_H * Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hZ_ge
        linarith
      -- Simplify the tail ratio: exp(-(m_H + 1) log(1 + a)) / r_b^m_H = (1 + a)^{-1}
      have htail_eq :
          Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) /
            (C_lo * r_b ^ m_H * Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1)) =
          1 / (C_lo * (1 + a)) := by
        dsimp only [r_b]
        rw [one_div, inv_pow]
        have h1a_pos : 0 < 1 + a := by linarith
        have hexp_split :
            Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) =
            Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1) *
              Real.exp (-(((m_H : ℝ) + 1) * Real.log (1 + a))) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_pow : Real.exp (-(((m_H : ℝ) + 1) * Real.log (1 + a))) =
            ((1 + a) ^ (m_H + 1))⁻¹ := by
          have h1 : ((m_H : ℝ) + 1) * Real.log (1 + a) =
              Real.log ((1 + a) ^ (m_H + 1)) := by
            rw [Real.log_pow]; push_cast; ring
          rw [h1, Real.exp_neg, Real.exp_log (pow_pos h1a_pos _)]
        rw [hexp_split, hexp_pow, pow_succ]
        have hne1 : Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1) ≠ 0 := (Real.exp_pos _).ne'
        have hne2 : (1 + a) ^ m_H ≠ 0 := (pow_pos h1a_pos m_H).ne'
        field_simp [hClo_pos.ne', h1a_pos.ne', hne1, hne2]
        ring
      have hm_div := mul_le_mul_of_nonneg_left hdiv ha
      rw [mul_add] at hm_div
      have ha_Rg : a * R_gauss ≤
          4 * Real.sqrt ((m_H : ℝ) + 4) * Real.sqrt (a * (1 + Real.log (1 + a))) := by
        dsimp only [R_gauss]
        have h2 : a ^ 2 * ((16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) / a) =
            16 * ((((m_H : ℝ) + 1) * Real.log (1 + a) + 1) * a) := by
          field_simp [ha_pos.ne']
        calc a * Real.sqrt ((16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) / a)
            = Real.sqrt (a ^ 2) *
                Real.sqrt ((16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) / a) := by
                rw [Real.sqrt_sq ha]
          _ = Real.sqrt (a ^ 2 * ((16 * (((m_H : ℝ) + 1) * Real.log (1 + a) + 1)) / a)) :=
                (Real.sqrt_mul (sq_nonneg a) _).symm
          _ = Real.sqrt (16 * ((((m_H : ℝ) + 1) * Real.log (1 + a) + 1) * a)) := by rw [h2]
          _ = 4 * Real.sqrt ((((m_H : ℝ) + 1) * Real.log (1 + a) + 1) * a) := by
                rw [Real.sqrt_mul (by norm_num)]; norm_num
          _ ≤ 4 * (Real.sqrt ((m_H : ℝ) + 4) * Real.sqrt (a * (1 + Real.log (1 + a)))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                rw [← Real.sqrt_mul (by positivity)]
                exact Real.sqrt_le_sqrt
                  (by nlinarith [hlog1a_nn, (Nat.cast_nonneg m_H : (0 : ℝ) ≤ m_H)])
          _ = 4 * Real.sqrt ((m_H : ℝ) + 4) * Real.sqrt (a * (1 + Real.log (1 + a))) := by ring
      have ha_tail : a * ((2 * Real.sqrt (d : ℝ)) * (1 / (C_lo * (1 + a)))) ≤
          (2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo) *
            Real.sqrt (a * (1 + Real.log (1 + a))) := by
        have h1 : a / (1 + a) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        have h1a_ne : (1 + a : ℝ) ≠ 0 := by linarith
        have h2 : a * ((2 * Real.sqrt (d : ℝ)) * (1 / (C_lo * (1 + a)))) =
            (2 * Real.sqrt (d : ℝ) / C_lo) * (a / (1 + a)) := by
          field_simp [hClo_pos.ne', h1a_ne]
        have h3 : (1 : ℝ) ≤ Real.exp 1 * Real.sqrt (a * (1 + Real.log (1 + a))) := by
          have hs1 : (1 : ℝ) ≤ Real.sqrt (a * (1 + Real.log (1 + a))) := by
            rw [Real.one_le_sqrt]; nlinarith
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        rw [h2]
        have hc_nn : 0 ≤ 2 * Real.sqrt (d : ℝ) / C_lo := by positivity
        calc (2 * Real.sqrt (d : ℝ) / C_lo) * (a / (1 + a))
            ≤ (2 * Real.sqrt (d : ℝ) / C_lo) * 1 := mul_le_mul_of_nonneg_left h1 hc_nn
          _ ≤ (2 * Real.sqrt (d : ℝ) / C_lo) *
                (Real.exp 1 * Real.sqrt (a * (1 + Real.log (1 + a)))) :=
              mul_le_mul_of_nonneg_left h3 hc_nn
          _ = (2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo) *
                Real.sqrt (a * (1 + Real.log (1 + a))) := by ring
      have hrew_t : a * (2 * Real.sqrt (d : ℝ) * (1 / (C_lo * (1 + a)))) =
          a * ((2 * Real.sqrt (d : ℝ) *
            Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - (((m_H : ℝ) + 1) * Real.log (1 + a) + 1))) /
            (C_lo * r_b ^ m_H * Real.exp (a * (d : ℝ) - a * ρ₀ ^ 2 - 1))) := by
        rw [mul_div_assoc, htail_eq]
      linarith
    -- Assemble Bound II from abs_log_sub_le_div_min_rcse and abs_sub_pos_le_abs_log_mul_add_rcse
    obtain ⟨hZx_pos, hcx⟩ := hconc Rx hRx
    obtain ⟨hZy_pos, hcy⟩ := hconc Ry hRy
    rw [hx_int, hy_int]
    have hw_c : Continuous (fun w : H ↦ frobNorm (w.1.1 - 1)) := by
      have hsub_c : Continuous (fun w : H ↦ w.1.1 - (1 : Matrix (Fin d) (Fin d) ℂ)) :=
        (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
      have hfn_eq : (fun w : H ↦ frobNorm (w.1.1 - 1)) =
          fun w ↦ Real.sqrt (frobInner (w.1.1 - 1) (w.1.1 - 1)) := by
        funext w; rw [frobInner_self_eq_frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg _)]
      rw [hfn_eq]
      refine Real.continuous_sqrt.comp ?_
      unfold frobInner
      exact Complex.continuous_re.comp
        (Continuous.matrix_trace ((Continuous.matrix_conjTranspose hsub_c).matrix_mul hsub_c))
    have hjensen_one_side : ∀ (F₁ F₂ : H → ℝ)
        (h1c : Continuous F₁) (h2c : Continuous F₂)
        (h1p : ∀ w, 0 < F₁ w) (h2p : ∀ w, 0 < F₂ w)
        (hZ1 : 0 < ∫ w, F₁ w ∂(probHaar H)) (hZ2 : 0 < ∫ w, F₂ w ∂(probHaar H)),
        (∀ w, |Real.log (F₁ w) - Real.log (F₂ w)| ≤
          (a * Real.sqrt (d : ℝ) * ρ₀ + a * frobNorm (w.1.1 - 1)) * Δ_ℓ) →
        Real.log (∫ w, F₁ w ∂(probHaar H)) - Real.log (∫ w, F₂ w ∂(probHaar H)) ≤
          (a * Real.sqrt (d : ℝ) * ρ₀ +
            a * ((∫ w, frobNorm (w.1.1 - 1) * F₁ w ∂(probHaar H)) /
              (∫ w, F₁ w ∂(probHaar H)))) * Δ_ℓ := by
      intro F₁ F₂ h1c h2c h1p h2p hZ1 hZ2 hlog_b
      set Z₁ := ∫ w, F₁ w ∂(probHaar H)
      set Z₂ := ∫ w, F₂ w ∂(probHaar H)
      set μ_L := (∫ w, (Real.log (F₁ w) - Real.log (F₂ w)) * F₁ w ∂(probHaar H)) / Z₁
      -- Pointwise: exp(μ_L) * ((1 - (log F₁ - log F₂ - μ_L)) * (F₁ / Z₁)) <= F₂ / Z₁
      have hpt_j : ∀ w : H,
          Real.exp (-μ_L) * ((1 + ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L)) * F₁ w) ≤
            F₂ w := fun w ↦ by
        have he := Real.add_one_le_exp ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L)
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (Real.exp_pos (-μ_L)).le) (h1p w).le
        have hrhs : Real.exp (-μ_L) *
            Real.exp ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L) * F₁ w = F₂ w := by
          rw [← Real.exp_add]
          have hsum : -μ_L + ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L) =
              Real.log (F₂ w) - Real.log (F₁ w) := by ring
          rw [hsum, Real.exp_sub, Real.exp_log (h2p w), Real.exp_log (h1p w),
            div_mul_cancel₀ _ (h1p w).ne']
        rw [hrhs] at hm; linarith
      have hlog_c : Continuous (fun w : H ↦ Real.log (F₁ w) - Real.log (F₂ w)) :=
        (h1c.log fun w ↦ (h1p w).ne').sub (h2c.log fun w ↦ (h2p w).ne')
      have hlog21_c : Continuous (fun w : H ↦ Real.log (F₂ w) - Real.log (F₁ w)) :=
        (h2c.log fun w ↦ (h2p w).ne').sub (h1c.log fun w ↦ (h1p w).ne')
      have hi1 : Integrable F₁ (probHaar H) := rcse_integrable_of_continuous_compact h1c
      have hi2 : Integrable F₂ (probHaar H) := rcse_integrable_of_continuous_compact h2c
      have hiL : Integrable (fun w : H ↦ (Real.log (F₁ w) - Real.log (F₂ w)) * F₁ w)
          (probHaar H) := rcse_integrable_of_continuous_compact (hlog_c.mul h1c)
      have hi_lhs : Integrable (fun w : H ↦
          Real.exp (-μ_L) * ((1 + ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L)) * F₁ w))
          (probHaar H) :=
        rcse_integrable_of_continuous_compact
          (continuous_const.mul
            ((continuous_const.add (hlog21_c.add continuous_const)).mul h1c))
      have hint_j := integral_mono hi_lhs hi2 hpt_j
      have hlhs_eq : (∫ w : H,
          Real.exp (-μ_L) * ((1 + ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L)) * F₁ w)
            ∂(probHaar H)) = Real.exp (-μ_L) * Z₁ := by
        rw [integral_const_mul]
        have hexp_fn : (fun w : H ↦ (1 + ((Real.log (F₂ w) - Real.log (F₁ w)) + μ_L)) * F₁ w) =
            fun w ↦ (1 + μ_L) * F₁ w - (Real.log (F₁ w) - Real.log (F₂ w)) * F₁ w := by
          funext w; ring
        rw [hexp_fn, integral_sub (hi1.const_mul _) hiL, integral_const_mul]
        have hμZ : ∫ w, (Real.log (F₁ w) - Real.log (F₂ w)) * F₁ w ∂(probHaar H) = μ_L * Z₁ := by
          dsimp only [μ_L]; exact (div_mul_cancel₀ _ hZ1.ne').symm
        dsimp only [Z₁] at hμZ ⊢
        rw [hμZ]; ring
      rw [hlhs_eq] at hint_j
      have hlog_z := Real.log_le_log (mul_pos (Real.exp_pos _) hZ1) hint_j
      rw [Real.log_mul (Real.exp_pos _).ne' hZ1.ne', Real.log_exp] at hlog_z
      have hμ_le : μ_L ≤ (a * Real.sqrt (d : ℝ) * ρ₀ +
          a * ((∫ w, frobNorm (w.1.1 - 1) * F₁ w ∂(probHaar H)) / Z₁)) * Δ_ℓ := by
        dsimp only [μ_L]
        have hi_w1 : Integrable (fun w ↦ frobNorm (w.1.1 - 1) * F₁ w) (probHaar H) :=
          rcse_integrable_of_continuous_compact (hw_c.mul h1c)
        have hpt_u : ∀ w : H, (Real.log (F₁ w) - Real.log (F₂ w)) * F₁ w ≤
            (a * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ) * F₁ w +
              (a * Δ_ℓ) * (frobNorm (w.1.1 - 1) * F₁ w) := fun w ↦ by
          have hb := (le_abs_self _).trans (hlog_b w)
          have hm := mul_le_mul_of_nonneg_right hb (h1p w).le
          linarith
        have hm_int := integral_mono
          (f := fun w : H ↦ (Real.log (F₁ w) - Real.log (F₂ w)) * F₁ w)
          (g := fun w : H ↦ (a * Real.sqrt (d : ℝ) * ρ₀ * Δ_ℓ) * F₁ w +
            (a * Δ_ℓ) * (frobNorm (w.1.1 - 1) * F₁ w))
          hiL ((hi1.const_mul _).add (hi_w1.const_mul _)) hpt_u
        rw [integral_add (hi1.const_mul _) (hi_w1.const_mul _),
          integral_const_mul, integral_const_mul] at hm_int
        have hd_z := div_le_div_of_nonneg_right hm_int hZ1.le
        rw [add_div, mul_div_cancel_right₀ _ hZ1.ne', mul_div_assoc] at hd_z
        dsimp only [Z₁] at hd_z ⊢
        linarith
      dsimp only [Z₁, Z₂] at hlog_z
      linarith
    have hpt_log : ∀ w : H, |Real.log (Fx w) - Real.log (Fy w)| ≤
        (a * Real.sqrt (d : ℝ) * ρ₀ + a * frobNorm (w.1.1 - 1)) * Δ_ℓ := fun w ↦ by
      have hlogF : Real.log (Fx w) - Real.log (Fy w) =
          (Sx w - Sy w) + (Real.log (Real.cosh (Dx w)) - Real.log (Real.cosh (Dy w))) := by
        dsimp only [Fx, Fy]
        rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne',
          Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
        ring
      rw [hlogF]
      have habs := abs_add_le (Sx w - Sy w)
        (Real.log (Real.cosh (Dx w)) - Real.log (Real.cosh (Dy w)))
      have hcw := (log_cosh_lip_and_quad_bounds (Dx w) (Dy w)).2.1
      linarith [hS_diff w, hcw.trans (hD_bds w).2.2]
    have hside1 := hjensen_one_side Fx Fy hFx_c hFy_c hFx_pos hFy_pos hZx_pos hZy_pos hpt_log
    have hside2 := hjensen_one_side Fy Fx hFy_c hFx_c hFy_pos hFx_pos hZy_pos hZx_pos
      (fun w ↦ by rw [abs_sub_comm]; exact hpt_log w)
    have hC_ge : 5 + 4 * Real.sqrt ((m_H : ℝ) + 4) + 2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo ≤
        C_norm := by
      have hle_max : 64 * ((d : ℝ) + 1) * ((m_H : ℝ) + 4) * (Real.exp 2 / C_lo + 1) ≤ C_norm :=
        le_max_right _ _
      have hsq_m : Real.sqrt ((m_H : ℝ) + 4) ≤ (m_H : ℝ) + 4 := by
        have h1 : 1 ≤ (m_H : ℝ) + 4 := by linarith [show (0 : ℝ) ≤ m_H from Nat.cast_nonneg _]
        calc Real.sqrt ((m_H : ℝ) + 4) ≤ Real.sqrt (((m_H : ℝ) + 4) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (m_H : ℝ) + 4 := Real.sqrt_sq (by linarith)
      have hsq_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 := by
        calc Real.sqrt (d : ℝ) ≤ Real.sqrt (((d : ℝ) + 1) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg _])
          _ = (d : ℝ) + 1 := Real.sqrt_sq (by positivity)
      have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      have he_div : Real.exp 1 / C_lo ≤ Real.exp 2 / C_lo + 1 := by
        have := div_le_div_of_nonneg_right he12 hClo_pos.le; linarith
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hm_nn : (0 : ℝ) ≤ m_H := Nat.cast_nonneg _
      have hc_nn : 0 ≤ Real.exp 2 / C_lo := by positivity
      have hp1 : ((m_H : ℝ) + 4) ≤ ((d : ℝ) + 1) * ((m_H : ℝ) + 4) :=
        le_mul_of_one_le_left (by linarith) (by linarith)
      have hp2 : ((d : ℝ) + 1) * ((m_H : ℝ) + 4) ≤
          ((d : ℝ) + 1) * ((m_H : ℝ) + 4) * (Real.exp 2 / C_lo + 1) :=
        le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hp3 : ((d : ℝ) + 1) * (Real.exp 2 / C_lo + 1) ≤
          ((d : ℝ) + 1) * ((m_H : ℝ) + 4) * (Real.exp 2 / C_lo + 1) := by
        have hm1 : (1 : ℝ) ≤ (m_H : ℝ) + 4 := by linarith
        calc ((d : ℝ) + 1) * (Real.exp 2 / C_lo + 1)
            = (((d : ℝ) + 1) * 1) * (Real.exp 2 / C_lo + 1) := by ring
          _ ≤ (((d : ℝ) + 1) * ((m_H : ℝ) + 4)) * (Real.exp 2 / C_lo + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm1 (by linarith)) (by linarith)
      have hp4 : ((d : ℝ) + 1) * (Real.exp 1 / C_lo) ≤
          ((d : ℝ) + 1) * (Real.exp 2 / C_lo + 1) :=
        mul_le_mul_of_nonneg_left he_div (by linarith)
      have hp5 : Real.sqrt (d : ℝ) * (Real.exp 1 / C_lo) ≤
          ((d : ℝ) + 1) * (Real.exp 1 / C_lo) :=
        mul_le_mul_of_nonneg_right hsq_d (by positivity)
      have hdiv_rw : 2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo =
          2 * (Real.sqrt (d : ℝ) * (Real.exp 1 / C_lo)) := by ring
      linarith
    have hfin : ∀ {I : ℝ},
        I ≤ 4 * a * ρ₀ +
          (4 * Real.sqrt ((m_H : ℝ) + 4) + 2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo) *
            Real.sqrt (a * (1 + Real.log (1 + a))) →
        (a * Real.sqrt (d : ℝ) * ρ₀ + I) * Δ_ℓ ≤
          C_norm * (a * Real.sqrt (d : ℝ) * ρ₀ +
            Real.sqrt (a * (1 + Real.log (1 + a)))) * Δ_ℓ := fun {I} hI ↦ by
      have hsq_d1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
      have h4_le : 4 * a * ρ₀ ≤ 4 * (a * Real.sqrt (d : ℝ) * ρ₀) := by
        have har_nn : 0 ≤ a * ρ₀ := mul_nonneg ha hρ₀
        nlinarith [mul_le_mul_of_nonneg_left hsq_d1 har_nn]
      have hsum_le : a * Real.sqrt (d : ℝ) * ρ₀ + I ≤
          C_norm * (a * Real.sqrt (d : ℝ) * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) := by
        have h1 : a * Real.sqrt (d : ℝ) * ρ₀ + I ≤
            (5 + 4 * Real.sqrt ((m_H : ℝ) + 4) + 2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo) *
              (a * Real.sqrt (d : ℝ) * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) := by
          have hs_nn : 0 ≤ Real.sqrt (a * (1 + Real.log (1 + a))) := Real.sqrt_nonneg _
          have hr_nn : 0 ≤ a * Real.sqrt (d : ℝ) * ρ₀ := by positivity
          have hc2_nn : 0 ≤ 4 * Real.sqrt ((m_H : ℝ) + 4) +
              2 * Real.sqrt (d : ℝ) * Real.exp 1 / C_lo := by positivity
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
      have hm := mul_le_mul_of_nonneg_right hsum_le hΔ
      linarith
    rw [abs_le]
    exact ⟨by linarith [hside2.trans (hfin hcy)], hside1.trans (hfin hcx)⟩
  · simp only [ha1, ↓reduceIte, min_self]
    exact hBoundI

private lemma card_ball_siteInfDist_le_rcse {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R : ℕ) :
    (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R).card ≤ (2 * R + 1) ^ 4 := by
  let emb : (Fin 4 → Fin (2 * R + 1)) → Site4D Nc :=
    fun f μ ↦ z₀ μ + ((f μ).1 : ZMod (Nc μ)) - (R : ZMod (Nc μ))
  have hsub : (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R) ⊆
      Finset.univ.image emb := fun w hw ↦ by
    have hdist : siteInfDist z₀ w ≤ R := (Finset.mem_filter.mp hw).2
    have hcoord : ∀ μ : Fin 4, ∃ k : Fin (2 * R + 1),
        w μ = z₀ μ + (k.1 : ZMod (Nc μ)) - (R : ZMod (Nc μ)) := fun μ ↦ by
      have hμ : torusCoordDist (Nc μ) (z₀ μ) (w μ) ≤ R :=
        (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusCoordDist (Nc ρ) (z₀ ρ) (w ρ))
          (Finset.mem_univ μ)).trans hdist
      unfold torusCoordDist at hμ
      rcases min_cases (z₀ μ - w μ).val (w μ - z₀ μ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hμ
        refine ⟨⟨R - (z₀ μ - w μ).val, by omega⟩, ?_⟩
        have hcast : ((R - (z₀ μ - w μ).val : ℕ) : ZMod (Nc μ)) =
            (R : ZMod (Nc μ)) - ((z₀ μ - w μ).val : ZMod (Nc μ)) := by
          rw [Nat.cast_sub hμ]
        rw [hcast, ZMod.natCast_zmod_val]; ring
      · rw [hmin] at hμ
        refine ⟨⟨R + (w μ - z₀ μ).val, by omega⟩, ?_⟩
        push_cast
        have hv : ((w μ - z₀ μ).val : ZMod (Nc μ)) = w μ - z₀ μ := ZMod.natCast_zmod_val _
        rw [hv]; ring
    choose f hf using hcoord
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    funext μ; exact (hf μ).symm
  calc (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ R).card
      ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4 → Fin (2 * R + 1))).card := Finset.card_image_le
    _ = (2 * R + 1) ^ 4 := by simp

set_option maxHeartbeats 2400000 in
-- odd-part Lipschitz decomposition across regional collar plaquettes and 192-wire kernels
/-- **`RCPF1` (`regStapledChartNegLogDensity_smoothCollar_oddSlope_le`).**
    Odd-part Lipschitz slope bound for Root 852's regional curved chart negative log-density
    `regStapledChartNegLogDensity` on any coarse block region `Λ : Finset (Site4D Nc)` whose
    `1`-block collar `regCollarBlocks Nc 1 Λ` has `2 * r_plaq` fine-plaquette smoothness and whose
    active coarse links `regActiveCoarseLinks Nc Λ` have `2 * r_align` wire alignment (`r_align = 0`
    for `canonicalCoarseBg`). -/
theorem regStapledChartNegLogDensity_smoothCollar_oddSlope_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_slope : ℝ, 1 ≤ C_slope ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        0 < a_ker → a_ker ≤ 1 →
        0 < β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 400 →
        r_align ≤ 1 / 32 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let H_reg := regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V
        let r_m := Real.sqrt (blockFibreLieDim L : ℝ) * r_sf
        let ρ₀ := 4 * r_align + 36 * r_m
        let N_vol := (((regCollarBlocks Nc 1 Λ).card * 96 +
          (regActiveCoarseLinks Nc Λ).card : ℕ) : ℝ)
        let ℓ_asym := C_slope * N_vol *
          (β * (r_plaq + r_align + r_m) +
            min ((a_ker * β + (a_ker * β) ^ 2) * ρ₀)
              (if 1 ≤ a_ker * β then
                (a_ker * β) * ρ₀ + Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β)))
              else
                (a_ker * β + (a_ker * β) ^ 2) * ρ₀))
        0 ≤ ℓ_asym ∧
        ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
          (∀ j, x j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          |(H_reg x - H_reg (-x)) - (H_reg y - H_reg (-y))| ≤
            2 * ℓ_asym * Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2) := by
  obtain ⟨C_norm, hCn1, hnorm_lip⟩ := log_stapledLinkNorm_twoBounds_lip_rcse L
  let d := L.repDim
  let m := blockFibreLieDim L
  set C_slope : ℝ := 4096 * ((d : ℝ) + 1) * C_norm
  have hd_ge2 : 2 ≤ d := L.hrepDim
  have hCs1 : 1 ≤ C_slope := by
    dsimp only [C_slope]
    have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
    nlinarith
  refine ⟨C_slope, hCs1,
    fun {Nc Nf} _ _ hNf Λ {a_ker β r_sf r_plaq r_align} W_bg_Λ W_out V
      ha_pos _ hβ hrsf hrplaq hralign hrm_200 hralign_32 hplaq_col halign_act ↦ ?_⟩
  intro H_reg r_m ρ₀ N_vol ℓ_asym
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  set a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ.le
  have hrm_nn : 0 ≤ r_m := mul_nonneg (Real.sqrt_nonneg _) hrsf
  have hρ₀_nn : 0 ≤ ρ₀ := by dsimp only [ρ₀]; positivity
  have hρ₀_le : ρ₀ ≤ 1 / 4 := by dsimp only [ρ₀]; linarith
  have hmin_nn : 0 ≤ min ((a + a ^ 2) * ρ₀)
      (if 1 ≤ a then a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))
       else (a + a ^ 2) * ρ₀) := by
    refine le_min (by positivity) ?_
    split_ifs with h1
    · have hlog : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
      positivity
    · positivity
  have hℓ_nn : 0 ≤ ℓ_asym := by
    dsimp only [ℓ_asym]
    have hCs_nn : 0 ≤ C_slope := by linarith
    have hNv_nn : 0 ≤ N_vol := Nat.cast_nonneg _
    have h1 : 0 ≤ β * (r_plaq + r_align + r_m) := by positivity
    exact mul_nonneg (mul_nonneg hCs_nn hNv_nn) (add_nonneg h1 hmin_nn)
  refine ⟨hℓ_nn, fun x y hx hy ↦ ?_⟩
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
  let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
  let U_of : (Fin (regBlockFibreDim L hNf Λ) → ℝ) → Link4D Nf → H :=
    fun v ↦ blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ v)
  let X_of : Link4D Nf → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun e v ↦ blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ v) e
  have hrm_8 : r_m ≤ 1 / 8 := by linarith
  -- Basic linearity, skew-Hermiticity, locality, and norm bounds of X_of e
  have hX_props : ∀ e : Link4D Nf,
      X_of e 0 = 0 ∧
      (∀ v, X_of e (-v) = -X_of e v) ∧
      (∀ v₁ v₂, X_of e (v₁ - v₂) = X_of e v₁ - X_of e v₂) ∧
      (∀ v, (X_of e v)ᴴ = -X_of e v) ∧
      (fineBlock4D hNf e.1 ∉ Λ → ∀ v, X_of e v = 0 ∧ U_of v e = V_bg e) ∧
      (∀ v, (U_of v e).1.1 = (V_u e).1 * NormedSpace.exp (X_of e v) ∧
        (((U_of v e)⁻¹).1.1) = NormedSpace.exp (-X_of e v) * ((V_u e)⁻¹).1) ∧
      (∀ {v}, (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) → frobNorm (X_of e v) ≤ r_m) ∧
      frobNorm (X_of e (x - y)) ≤
        Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2) := fun e ↦ by
    have heucl_lin : ∀ (c₁ c₂ : ℝ) (v₁ v₂ : Fin (regBlockFibreDim L hNf Λ) → ℝ),
        blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ (c₁ • v₁ + c₂ • v₂)) e =
          c₁ • blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v₁) e +
          c₂ • blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v₂) e :=
      fun c₁ c₂ v₁ v₂ ↦ by
        ext r
        unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [rcse_dite_pos he, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          unfold embedRegChartVec coordBlockSlice
          dsimp only
          split_ifs
          · rfl
          · ring
        · simp [rcse_dite_neg he]
    have h0 : X_of e 0 = 0 := by
      have h := heucl_lin 0 0 0 0
      simp only [ zero_smul, add_zero] at h
      dsimp only [X_of, blockFibreLieField]
      rw [h, map_zero]; rfl
    have hneg : ∀ v, X_of e (-v) = -X_of e v := fun v ↦ by
      have hv : -v = (-1 : ℝ) • v + (0 : ℝ) • v := by
        funext i; change -v i = -1 * v i + 0 * v i; ring
      have h := heucl_lin (-1) 0 v v
      rw [← hv, zero_smul, add_zero, neg_one_smul] at h
      dsimp only [X_of, blockFibreLieField]
      rw [h, map_neg]; rfl
    have hsub : ∀ v₁ v₂, X_of e (v₁ - v₂) = X_of e v₁ - X_of e v₂ := fun v₁ v₂ ↦ by
      have hv : v₁ - v₂ = (1 : ℝ) • v₁ + (-1 : ℝ) • v₂ := by
        funext i; change v₁ i - v₂ i = 1 * v₁ i + -1 * v₂ i; ring
      have h := heucl_lin 1 (-1) v₁ v₂
      rw [← hv, one_smul, neg_one_smul] at h
      dsimp only [X_of, blockFibreLieField]
      rw [h, map_add, map_neg, Submodule.coe_add, Submodule.coe_neg, ← sub_eq_add_neg]
    have hskew : ∀ v, (X_of e v)ᴴ = -X_of e v := fun v ↦
      (chartToLie H hCl (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v) e)).2.1
    have hout : fineBlock4D hNf e.1 ∉ Λ → ∀ v, X_of e v = 0 ∧ U_of v e = V_bg e :=
      fun hnot v ↦ by
        have he0 : blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v) e = 0 := by
          ext r
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · simp only [rcse_dite_pos he]
            rw [coordBlockSlice_embedRegChartVec_out L hNf Λ v ⟨e, he⟩ hnot]
            rfl
          · simp [rcse_dite_neg he]
        refine ⟨?_, ?_⟩
        · dsimp only [X_of, blockFibreLieField]; rw [he0, map_zero]; rfl
        · dsimp only [U_of, blockFibreGroupField]; rw [he0, expEucl_zero, mul_one]
    have hUval : ∀ v, (U_of v e).1.1 = (V_u e).1 * NormedSpace.exp (X_of e v) ∧
        (((U_of v e)⁻¹).1.1) = NormedSpace.exp (-X_of e v) * ((V_u e)⁻¹).1 := fun v ↦ by
      refine ⟨rfl, ?_⟩
      have hinv : (U_of v e)⁻¹ =
          (expEucl H hCl (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v) e))⁻¹ *
            (V_bg e)⁻¹ := by
        dsimp only [U_of, blockFibreGroupField]; exact mul_inv_rev _ _
      rw [hinv, ← expEucl_neg H hCl]
      change NormedSpace.exp (chartToLie H hCl
        (-blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v) e)).1 *
          ((V_u e)⁻¹).1 = _
      rw [map_neg]; rfl
    have hvb : ∀ {v}, (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) → frobNorm (X_of e v) ≤ r_m :=
      fun {v} hv ↦ by
        dsimp only [X_of, blockFibreLieField]
        rw [frobNorm_chartToLie]
        unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [rcse_dite_pos he]
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ v)
              (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))‖ ^ 2 ≤ r_m ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            dsimp only [r_m]
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            calc ∑ r : Fin m, (coordBlockSlice (embedRegChartVec L hNf Λ v)
                  (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r) ^ 2
                ≤ ∑ _r : Fin m, r_sf ^ 2 := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  unfold embedRegChartVec coordBlockSlice
                  dsimp only
                  split_ifs
                  · exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2 |> fun h ↦ by
                      rwa [sq_abs] at h
                  · rw [zero_pow (by decide)]; exact sq_nonneg r_sf
              _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          exact (abs_le_of_sq_le_sq' hsq hrm_nn).2
        · rw [rcse_dite_neg he, norm_zero]; exact hrm_nn
    have hdiff_b : frobNorm (X_of e (x - y)) ≤
        Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2) := by
      dsimp only [X_of, blockFibreLieField]
      rw [frobNorm_chartToLie]
      unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [rcse_dite_pos he]
        by_cases hin : fineBlock4D hNf e.1 ∈ Λ
        · refine Real.le_sqrt_of_sq_le ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          let u : NonTreeIn4D Nc Nf hNf Λ := ⟨⟨e, he⟩, hin⟩
          have hslice : ∀ r : Fin m,
              coordBlockSlice (embedRegChartVec L hNf Λ (x - y))
                (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r =
              (x - y) (annulusCoordPairEquiv4D L hNf Λ (u, r)) := fun r ↦ by
            rw [coordBlockSlice_embedRegChartVec_in L hNf Λ (x - y) ⟨e, he⟩ hin]
            rfl
          simp_rw [hslice]
          let f_inj : Fin m → Fin (regBlockFibreDim L hNf Λ) :=
            fun r ↦ annulusCoordPairEquiv4D L hNf Λ (u, r)
          have hinj : Function.Injective f_inj := fun r₁ r₂ h ↦
            (Prod.mk.inj ((annulusCoordPairEquiv4D L hNf Λ).injective h)).2
          calc ∑ r : Fin m, ((x - y) (f_inj r)) ^ 2
              = ∑ idx ∈ Finset.univ.image f_inj, ((x - y) idx) ^ 2 :=
                (Finset.sum_image (f := fun idx ↦ ((x - y) idx) ^ 2)
                  fun r₁ _ r₂ _ h ↦ hinj h).symm
            _ ≤ ∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
        · have he0 : WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ (x - y))
              (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)) = 0 := by
            rw [coordBlockSlice_embedRegChartVec_out L hNf Λ (x - y) ⟨e, he⟩ hin]
            rfl
          rw [he0, norm_zero]; exact Real.sqrt_nonneg _
      · rw [rcse_dite_neg he, norm_zero]; exact Real.sqrt_nonneg _
    exact ⟨h0, hneg, hsub, hskew, hout, hUval, hvb, hdiff_b⟩
  set Nxy := Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2)
  have hNxy_nn : 0 ≤ Nxy := Real.sqrt_nonneg _
  -- Decompose (H_reg x - H_reg (-x)) - (H_reg y - H_reg (-y)): Jacobian cancels identically!
  have hH_decomp : (H_reg x - H_reg (-x)) - (H_reg y - H_reg (-y)) =
      ((-wilsonAction4D (matrixPlaq L) β (U_of x) -
          -wilsonAction4D (matrixPlaq L) β (U_of (-x))) -
        (-wilsonAction4D (matrixPlaq L) β (U_of y) -
          -wilsonAction4D (matrixPlaq L) β (U_of (-y)))) +
      (∑ ℓ : Link4D Nc,
        ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
          (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ))))) +
      (∑ ℓ : Link4D Nc,
        ((Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of x) ℓ) -
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-x)) ℓ)) -
          (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of y) ℓ) -
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
              (U_of (-y)) ℓ)))) := by
    have hker_log : ∀ v : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of v)
            (fun ℓ ↦ carrierOnto L (V ℓ))) =
          ∑ ℓ : Link4D Nc,
            (stapledLinkAct (matrixPlaq L) a (U_of v) ℓ (carrierOnto L (V ℓ)) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of v) ℓ)) :=
      fun v ↦ by
        unfold stapledBlockKer
        rw [Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos H (continuous_matrixPlaq L) a (U_of v) ℓ
          (carrierOnto L (V ℓ))).ne']
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne'
          (stapledLinkNorm_pos H (continuous_matrixPlaq L) a (U_of v) ℓ).ne', Real.log_exp]
    have hjac_x := (haarJacobianChartSum_even L hNf Λ 0 x).2
    have hjac_y := (haarJacobianChartSum_even L hNf Λ 0 y).2
    dsimp only [H_reg]
    rw [regStapledChartNegLogDensity_eq_parts_rcpf,
      regStapledChartNegLogDensity_eq_parts_rcpf,
      regStapledChartNegLogDensity_eq_parts_rcpf,
      regStapledChartNegLogDensity_eq_parts_rcpf]
    dsimp only [H, U_of] at hker_log ⊢
    rw [hjac_x, hjac_y, hker_log x, hker_log (-x), hker_log y, hker_log (-y)]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hH_decomp]
  -- Composable chain builders via `++`
  let D_reg := regBlockFibreDim L hNf Λ
  let ChainNode := unitaryGroup (Fin d) ℂ × ((Fin D_reg → ℝ) → Matrix (Fin d) (Fin d) ℂ)
  have hchain_app : ∀ (L₁ L₂ : List ChainNode) (R_end : unitaryGroup (Fin d) ℂ) (v : Fin D_reg → ℝ),
      unitaryExpChainProd (L₁ ++ L₂) R_end v =
        unitaryExpChainProd L₁ 1 v * unitaryExpChainProd L₂ R_end v ∧
      unitaryExpChainBase (L₁ ++ L₂) R_end =
        unitaryExpChainBase L₁ 1 * unitaryExpChainBase L₂ R_end := by
    intro L₁
    induction L₁ with
    | nil =>
        intro L₂ R_end v
        dsimp only [List.nil_append, unitaryExpChainProd, unitaryExpChainBase]
        exact ⟨by change _ = (1 : Matrix (Fin d) (Fin d) ℂ) * _; rw [Matrix.one_mul],
          (one_mul _).symm⟩
    | cons hd tl ih =>
        intro L₂ R_end v
        obtain ⟨U_hd, Z_hd⟩ := hd
        obtain ⟨hp, hb⟩ := ih L₂ R_end v
        dsimp only [List.cons_append, unitaryExpChainProd, unitaryExpChainBase]
        rw [hp, hb]
        exact ⟨by simp only [Matrix.mul_assoc], by rw [mul_assoc]⟩
  let ValidChain : List ChainNode → Prop := fun Lc ↦
    (∀ p ∈ Lc, p.2 0 = 0) ∧
    (∀ p ∈ Lc, ∀ v, p.2 (-v) = -p.2 v) ∧
    (∀ p ∈ Lc, ∀ v₁ v₂, p.2 (v₁ - v₂) = p.2 v₁ - p.2 v₂) ∧
    (∀ p ∈ Lc, ∀ v, (p.2 v)ᴴ = -p.2 v) ∧
    (∀ p ∈ Lc, ∀ {v}, (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) → frobNorm (p.2 v) ≤ r_m) ∧
    (∀ p ∈ Lc, frobNorm (p.2 (x - y)) ≤ Nxy)
  have hvalid_nil : ValidChain [] :=
    ⟨by simp, by simp, by simp, by simp, by intro _ hp; simp at hp, by simp⟩
  have hvalid_app : ∀ {L₁ L₂ : List ChainNode}, ValidChain L₁ → ValidChain L₂ →
      ValidChain (L₁ ++ L₂) := fun {L₁ L₂} h1 h2 ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_append.mp hp with h | h <;> [exact h1.1 p h; exact h2.1 p h]
    · intro p hp; rcases List.mem_append.mp hp with h | h <;> [exact h1.2.1 p h; exact h2.2.1 p h]
    · intro p hp; rcases List.mem_append.mp hp with h | h <;>
        [exact h1.2.2.1 p h; exact h2.2.2.1 p h]
    · intro p hp; rcases List.mem_append.mp hp with h | h
      · exact h1.2.2.2.1 p h
      · exact h2.2.2.2.1 p h
    · intro p hp v hv; rcases List.mem_append.mp hp with h | h
      · exact h1.2.2.2.2.1 p h hv
      · exact h2.2.2.2.2.1 p h hv
    · intro p hp; rcases List.mem_append.mp hp with h | h
      · exact h1.2.2.2.2.2 p h
      · exact h2.2.2.2.2.2 p h
  have hmap_sum_le : ∀ {Lc : List ChainNode}, ValidChain Lc →
      (Lc.map fun p ↦ frobNorm (p.2 (x - y))).sum ≤ (Lc.length : ℝ) * Nxy := by
    intro Lc
    induction Lc with
    | nil => intro _; simp
    | cons hd tl ih =>
        intro hv
        dsimp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhd : frobNorm (hd.2 (x - y)) ≤ Nxy := hv.2.2.2.2.2 hd (List.mem_cons_self)
        have htl : ValidChain tl :=
          ⟨fun p hp ↦ hv.1 p (List.mem_cons_of_mem _ hp),
           fun p hp ↦ hv.2.1 p (List.mem_cons_of_mem _ hp),
           fun p hp ↦ hv.2.2.1 p (List.mem_cons_of_mem _ hp),
           fun p hp ↦ hv.2.2.2.1 p (List.mem_cons_of_mem _ hp),
           fun p hp _ hv' ↦ hv.2.2.2.2.1 p (List.mem_cons_of_mem _ hp) hv',
           fun p hp ↦ hv.2.2.2.2.2 p (List.mem_cons_of_mem _ hp)⟩
        have hih := ih htl
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        linarith
  let fwdNode : Link4D Nf → List ChainNode := fun e ↦ [(V_u e, X_of e)]
  let invNode : Link4D Nf → List ChainNode :=
    fun e ↦ [(1, fun v ↦ -X_of e v), ((V_u e)⁻¹, fun _ ↦ 0)]
  let constNode : unitaryGroup (Fin d) ℂ → List ChainNode := fun u₀ ↦ [(u₀, fun _ ↦ 0)]
  have hfwd_ok : ∀ e : Link4D Nf, ValidChain (fwdNode e) ∧ (fwdNode e).length = 1 ∧
      (∀ v, unitaryExpChainProd (fwdNode e) 1 v = (U_of v e).1.1) ∧
      unitaryExpChainBase (fwdNode e) 1 = V_u e := fun e ↦ by
    obtain ⟨h0, hn, hs, hsk, _, hUv, hvb, hdb⟩ := hX_props e
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun v ↦ ?_, ?_⟩
    · intro p hp; simp only [fwdNode, List.mem_singleton] at hp; subst hp; exact h0
    · intro p hp v; simp only [fwdNode, List.mem_singleton] at hp; subst hp; exact hn v
    · intro p hp v₁ v₂; simp only [fwdNode, List.mem_singleton] at hp; subst hp; exact hs v₁ v₂
    · intro p hp v; simp only [fwdNode, List.mem_singleton] at hp; subst hp; exact hsk v
    · intro p hp v hv; simp only [fwdNode, List.mem_singleton] at hp; subst hp; exact hvb hv
    · intro p hp; simp only [fwdNode, List.mem_singleton] at hp; subst hp; exact hdb
    · dsimp only [fwdNode, unitaryExpChainProd]
      change (V_u e).1 * NormedSpace.exp (X_of e v) * 1 = _
      rw [Matrix.mul_one, (hUv v).1]
    · dsimp only [fwdNode, unitaryExpChainBase]; exact mul_one _
  have hinv_ok : ∀ e : Link4D Nf, ValidChain (invNode e) ∧ (invNode e).length = 2 ∧
      (∀ v, unitaryExpChainProd (invNode e) 1 v = ((U_of v e)⁻¹).1.1) ∧
      unitaryExpChainBase (invNode e) 1 = (V_u e)⁻¹ := fun e ↦ by
    obtain ⟨h0, hn, hs, hsk, _, hUv, hvb, hdb⟩ := hX_props e
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun v ↦ ?_, ?_⟩
    · intro p hp; simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [h0]
    · intro p hp v; simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; · dsimp; rw [hn v]
      · simp
    · intro p hp v₁ v₂; simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; · dsimp; rw [hs v₁ v₂]; abel
      · simp
    · intro p hp v; simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; · dsimp; rw [Matrix.conjTranspose_neg, hsk v]
      · simp
    · intro p hp v hv; simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; · dsimp; rw [frobNorm_neg]; exact hvb hv
      · dsimp; rw [frobNorm_zero]; exact hrm_nn
    · intro p hp; simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; · dsimp; rw [frobNorm_neg]; exact hdb
      · dsimp; rw [frobNorm_zero]; exact hNxy_nn
    · dsimp only [invNode, unitaryExpChainProd]
      change 1 * NormedSpace.exp (-X_of e v) * (((V_u e)⁻¹).1 * NormedSpace.exp 0 * 1) = _
      rw [NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, (hUv v).2]
    · dsimp only [invNode, unitaryExpChainBase]; rw [mul_one, one_mul]
  have hconst_ok : ∀ u₀ : unitaryGroup (Fin d) ℂ, ValidChain (constNode u₀) ∧
      (constNode u₀).length = 1 ∧
      (∀ v, unitaryExpChainProd (constNode u₀) 1 v = u₀.1) ∧
      unitaryExpChainBase (constNode u₀) 1 = u₀ := fun u₀ ↦ by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun v ↦ ?_, ?_⟩
    · intro p hp; simp only [constNode, List.mem_singleton] at hp; subst hp; rfl
    · intro p hp v; simp only [constNode, List.mem_singleton] at hp; subst hp; simp
    · intro p hp v₁ v₂; simp only [constNode, List.mem_singleton] at hp; subst hp; simp
    · intro p hp v; simp only [constNode, List.mem_singleton] at hp; subst hp; simp
    · intro p hp v _; simp only [constNode, List.mem_singleton] at hp; subst hp
      dsimp; rw [frobNorm_zero]; exact hrm_nn
    · intro p hp; simp only [constNode, List.mem_singleton] at hp; subst hp
      dsimp; rw [frobNorm_zero]; exact hNxy_nn
    · dsimp only [constNode, unitaryExpChainProd]
      change u₀.1 * NormedSpace.exp 0 * 1 = u₀.1
      rw [NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one]
    · dsimp only [constNode, unitaryExpChainBase]; exact mul_one _
  have hneg_in : ∀ {v : Fin D_reg → ℝ}, (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ j, (-v) j ∈ Set.Icc (-r_sf) r_sf := fun {v} hv j ↦ by
    change -v j ∈ Set.Icc (-r_sf) r_sf
    exact ⟨by linarith [(hv j).2], by linarith [(hv j).1]⟩
  have hfn_ct : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm Mᴴ = frobNorm M := fun M ↦ by
    have hsq : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner; rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    nlinarith [frobNorm_nonneg Mᴴ, frobNorm_nonneg M]
  have hd_sqrt1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (le_trans (by decide : 1 ≤ 2) hd_ge2)
  have hd_sqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 := by
    calc Real.sqrt (d : ℝ) ≤ Real.sqrt (((d : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg _])
      _ = (d : ℝ) + 1 := Real.sqrt_sq (by positivity)
  -- 1. Wilson plaquette sum bound (localized to regCollarBlocks Nc 1 Lambda)
  have hWilson_le :
      |(-wilsonAction4D (matrixPlaq L) β (U_of x) -
          -wilsonAction4D (matrixPlaq L) β (U_of (-x))) -
        (-wilsonAction4D (matrixPlaq L) β (U_of y) -
          -wilsonAction4D (matrixPlaq L) β (U_of (-y)))| ≤
      (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) *
        (β * (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m)) * Nxy := by
    let S_col : Finset (Plaquette4D Nf) :=
      Finset.univ.filter fun p : Plaquette4D Nf ↦
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ
    have hcard_S : S_col.card ≤ (regCollarBlocks Nc 1 Λ).card * 96 := by
      have hfib : S_col ⊆ (regCollarBlocks Nc 1 Λ).biUnion (blockPlaqFinset hNf) := fun p hp ↦ by
        have hcol : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_biUnion.mpr ⟨fineBlock4D hNf p.1, hcol, ?_⟩
        unfold blockPlaqFinset
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
      have hbp96 : ∀ z : Site4D Nc, (blockPlaqFinset hNf z).card ≤ 96 := fun z ↦ by
        let f_p : (Fin 4 → Bool) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2} → Plaquette4D Nf :=
          fun q ↦ (blockSite4D (Nf := Nf) z q.1, q.2)
        have hsub_p : blockPlaqFinset hNf z ⊆ Finset.univ.image f_p := fun p hp ↦ by
          have hz : ((blockSiteEquiv hNf).symm p.1).1 = z := (Finset.mem_filter.mp hp).2
          refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm p.1).2, p.2),
            Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSite4D (Nf := Nf) z ((blockSiteEquiv hNf).symm p.1).2 = p.1
            rw [← hz]; exact (blockSiteEquiv hNf).apply_symm_apply p.1
          · rfl
        have hc96 : Fintype.card ((Fin 4 → Bool) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) = 96 := by
          decide
        exact (Finset.card_le_card hsub_p).trans (Finset.card_image_le.trans (by simp [hc96]))
      exact (Finset.card_le_card hfib).trans (Finset.card_biUnion_le.trans (by
        calc ∑ z ∈ regCollarBlocks Nc 1 Λ, (blockPlaqFinset hNf z).card
            ≤ ∑ _z ∈ regCollarBlocks Nc 1 Λ, 96 := Finset.sum_le_sum fun z _ ↦ hbp96 z
          _ = (regCollarBlocks Nc 1 Λ).card * 96 := by simp))
    have hplaq_out_zero : ∀ p : Plaquette4D Nf, p ∉ S_col →
        (matrixPlaq L (plaquetteHolonomy4D (U_of x) p) -
          matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p)) -
        (matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
          matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p)) = 0 := fun p hp_not ↦ by
      have hnot_col : fineBlock4D hNf p.1 ∉ regCollarBlocks Nc 1 Λ := fun hc ↦
        hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
      have h4out : ∀ y' ∈ ({p.1, shiftSite4D p.1 p.2.1.1, shiftSite4D p.1 p.2.1.2} :
          Finset (Site4D Nf)), fineBlock4D hNf y' ∉ Λ := fun y' hy' hin ↦ by
        apply hnot_col
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf y', hin, ?_⟩
        have hfine : siteInfDist p.1 y' ≤ 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · simp [siteInfDist_self]
          · exact siteInfDist_shiftSite4D_le_one p.1 p.2.1.1
          · exact siteInfDist_shiftSite4D_le_one p.1 p.2.1.2
        have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf p.1 y'
        omega
      have hU_const : ∀ v : Fin D_reg → ℝ, plaquetteHolonomy4D (U_of v) p =
          plaquetteHolonomy4D V_bg p := fun v ↦ by
        unfold plaquetteHolonomy4D; dsimp only
        rw [((hX_props (p.1, p.2.1.1)).2.2.2.2.1 (h4out p.1 (by simp)) v).2,
          ((hX_props (shiftSite4D p.1 p.2.1.1, p.2.1.2)).2.2.2.2.1
            (h4out _ (by simp)) v).2,
          ((hX_props (shiftSite4D p.1 p.2.1.2, p.2.1.1)).2.2.2.2.1
            (h4out _ (by simp)) v).2,
          ((hX_props (p.1, p.2.1.2)).2.2.2.2.1 (h4out p.1 (by simp)) v).2]
      rw [hU_const x, hU_const (-x), hU_const y, hU_const (-y)]
      ring
    have hplaq_in_le : ∀ p ∈ S_col,
        |(matrixPlaq L (plaquetteHolonomy4D (U_of x) p) -
            matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p)) -
          (matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
            matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p))| ≤
          (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m) * Nxy := fun p hp ↦ by
      have hcol : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ := (Finset.mem_filter.mp hp).2
      let e₁ : Link4D Nf := (p.1, p.2.1.1)
      let e₂ : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      let e₃ : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      let e₄ : Link4D Nf := (p.1, p.2.1.2)
      let Lp : List ChainNode :=
        (fwdNode e₁ ++ fwdNode e₂) ++ (invNode e₃ ++ invNode e₄)
      have hLp_val : ValidChain Lp :=
        hvalid_app (hvalid_app (hfwd_ok e₁).1 (hfwd_ok e₂).1)
          (hvalid_app (hinv_ok e₃).1 (hinv_ok e₄).1)
      have hLp_len : Lp.length = 6 := by
        dsimp only [Lp]
        rw [List.length_append, List.length_append, List.length_append,
          (hfwd_ok e₁).2.1, (hfwd_ok e₂).2.1, (hinv_ok e₃).2.1, (hinv_ok e₄).2.1]
      have hLp_prod : ∀ v, unitaryExpChainProd Lp 1 v =
          (plaquetteHolonomy4D (U_of v) p).1.1 := fun v ↦ by
        dsimp only [Lp]
        rw [(hchain_app _ _ 1 v).1, (hchain_app (fwdNode e₁) (fwdNode e₂) 1 v).1,
          (hchain_app (invNode e₃) (invNode e₄) 1 v).1,
          (hfwd_ok e₁).2.2.1 v, (hfwd_ok e₂).2.2.1 v, (hinv_ok e₃).2.2.1 v, (hinv_ok e₄).2.2.1 v]
        unfold plaquetteHolonomy4D
        change _ = (((U_of v e₁ * U_of v e₂) * (U_of v e₃)⁻¹) * (U_of v e₄)⁻¹).1.1
        change _ = ((U_of v e₁).1.1 * (U_of v e₂).1.1) * ((U_of v e₃)⁻¹).1.1 * ((U_of v e₄)⁻¹).1.1
        simp only [Matrix.mul_assoc]
      have hLp_base : unitaryExpChainBase Lp 1 = (plaquetteHolonomy4D V_bg p).1 := by
        dsimp only [Lp]
        rw [(hchain_app _ _ 1 0).2, (hchain_app (fwdNode e₁) (fwdNode e₂) 1 0).2,
          (hchain_app (invNode e₃) (invNode e₄) 1 0).2,
          (hfwd_ok e₁).2.2.2, (hfwd_ok e₂).2.2.2, (hinv_ok e₃).2.2.2, (hinv_ok e₄).2.2.2]
        unfold plaquetteHolonomy4D
        change _ = (V_bg e₁).1 * (V_bg e₂).1 * ((V_bg e₃).1)⁻¹ * ((V_bg e₄).1)⁻¹
        simp only [V_u, mul_assoc]
      have hodd := unitaryExpChain_odd_trace_lip_le Lp 1 hrm_nn hrm_8
        hLp_val.1 hLp_val.2.1 hLp_val.2.2.1 hLp_val.2.2.2.1 x y
        (fun q hq ↦ hLp_val.2.2.2.2.1 q hq hx) (fun q hq ↦ hLp_val.2.2.2.2.1 q hq hy)
      rw [hLp_prod x, hLp_prod (-x), hLp_prod y, hLp_prod (-y), hLp_base, hLp_len] at hodd
      have hsum_m := hmap_sum_le hLp_val
      rw [hLp_len] at hsum_m
      push_cast at hodd hsum_m
      have hp0 := hplaq_col p hcol
      change |((Matrix.trace (plaquetteHolonomy4D (U_of x) p).1.1).re -
            (Matrix.trace (plaquetteHolonomy4D (U_of (-x)) p).1.1).re) -
          ((Matrix.trace (plaquetteHolonomy4D (U_of y) p).1.1).re -
            (Matrix.trace (plaquetteHolonomy4D (U_of (-y)) p).1.1).re)| ≤ _
      have hm1 := mul_le_mul (by linarith [hp0] :
        2 * frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) +
          8 * Real.sqrt (d : ℝ) * 6 * r_m ≤ 4 * r_plaq + 48 * Real.sqrt (d : ℝ) * r_m)
        hsum_m
        (List.sum_nonneg (by
          intro r hr; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; exact frobNorm_nonneg _))
        (by positivity)
      nlinarith [hodd.trans hm1, Real.sqrt_nonneg (d : ℝ)]
    unfold wilsonAction4D
    have hrew : ((- (β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D (U_of x) p)) -
          - (β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p))) -
        (- (β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D (U_of y) p)) -
          - (β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p)))) =
        -β * ∑ p ∈ S_col,
          ((matrixPlaq L (plaquetteHolonomy4D (U_of x) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p)) -
            (matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p))) := by
      have hfull : (∑ p : Plaquette4D Nf,
            ((matrixPlaq L (plaquetteHolonomy4D (U_of x) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p)) -
              (matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p)))) =
          ∑ p ∈ S_col,
            ((matrixPlaq L (plaquetteHolonomy4D (U_of x) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p)) -
              (matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p))) :=
        (Finset.sum_subset (Finset.subset_univ S_col) fun p _ hp ↦ hplaq_out_zero p hp).symm
      rw [← hfull]
      simp only [Finset.sum_sub_distrib]
      ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos hβ]
    have hsum_le : |∑ p ∈ S_col,
          ((matrixPlaq L (plaquetteHolonomy4D (U_of x) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_of (-x)) p)) -
            (matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_of (-y)) p)))| ≤
        (S_col.card : ℝ) * ((24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m) * Nxy) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ S_col, _ ≤ ∑ _p ∈ S_col, ((24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m) * Nxy) :=
            Finset.sum_le_sum fun p hp ↦ hplaq_in_le p hp
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (S_col.card : ℝ) ≤ (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) := by
      exact_mod_cast hcard_S
    have hm := mul_le_mul_of_nonneg_left hsum_le hβ.le
    have hm2 := mul_le_mul_of_nonneg_right hcard_r
      (by positivity : 0 ≤ (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m) * Nxy)
    nlinarith
  -- Helper chain for stapledPathHolonomy U ℓ η σ and locality off regActiveCoarseLinks
  let condFwdNode : Site4D Nf → Fin 4 → Bool → List ChainNode :=
    fun z μ b ↦ if b then fwdNode (z, μ) else []
  let condInvNode : Site4D Nf → Fin 4 → Bool → List ChainNode :=
    fun z μ b ↦ if b then invNode (z, μ) else []
  have hcondFwd_ok : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
      ValidChain (condFwdNode z μ b) ∧ (condFwdNode z μ b).length ≤ 1 ∧
      (∀ v, unitaryExpChainProd (condFwdNode z μ b) 1 v = (condStepHol (U_of v) z μ b).1.1) ∧
      unitaryExpChainBase (condFwdNode z μ b) 1 = (condStepHol V_bg z μ b).1 := fun z μ b ↦ by
    cases b
    · refine ⟨hvalid_nil, Nat.zero_le 1, fun _ ↦ rfl, rfl⟩
    · dsimp only [condFwdNode, condStepHol, ↓reduceIte]
      obtain ⟨hv, hl, hp, hb⟩ := hfwd_ok (z, μ)
      exact ⟨hv, hl.le, hp, hb⟩
  have hcondInv_ok : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
      ValidChain (condInvNode z μ b) ∧ (condInvNode z μ b).length ≤ 2 ∧
      (∀ v, unitaryExpChainProd (condInvNode z μ b) 1 v = ((condStepHol (U_of v) z μ b)⁻¹).1.1) ∧
      unitaryExpChainBase (condInvNode z μ b) 1 = ((condStepHol V_bg z μ b)⁻¹).1 := fun z μ b ↦ by
    cases b
    · refine ⟨hvalid_nil, Nat.zero_le 2,
        fun _ ↦ by simp [condInvNode, condStepHol, unitaryExpChainProd],
        by simp [condInvNode, condStepHol, unitaryExpChainBase]⟩
    · dsimp only [condInvNode, condStepHol, ↓reduceIte]
      obtain ⟨hv, hl, hp, hb⟩ := hinv_ok (z, μ)
      exact ⟨hv, hl.le, hp, hb⟩
  have hstap_out_const : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
      ∀ (v : Fin D_reg → ℝ) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        stapledPathHolonomy (U_of v) ℓ η σ = stapledPathHolonomy V_bg ℓ η σ ∧
        longTwoStep (U_of v) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 =
          longTwoStep V_bg (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 := fun ℓ hnot v η σ ↦ by
    have hnot1 : ℓ.1 ∉ Λ := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
    have hnot2 : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
    have hcell_const : ∀ {z : Site4D Nc}, z ∉ Λ →
        ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
          U_of v (blockSite4D (Nf := Nf) z ξ, ν) = V_bg (blockSite4D (Nf := Nf) z ξ, ν) :=
      fun {z} hz ξ ν ↦ by
        have hz' : fineBlock4D hNf (blockSite4D (Nf := Nf) z ξ, ν).1 ∉ Λ := by
          dsimp only; rw [fineBlock4D_blockSite4D hNf z ξ]; exact hz
        exact ((hX_props _).2.2.2.2.1 hz' v).2
    have hfwd_c : ∀ {z : Site4D Nc}, z ∉ Λ →
        fwdTransPath (U_of v) (dblSite4D (Nf := Nf) z) η σ =
          fwdTransPath V_bg (dblSite4D (Nf := Nf) z) η σ := fun {z} hz ↦ by
      -- Every intermediate condStepSite starting at dblSite4D z stays in block z
      have hstep_blk : ∀ (ξ : Fin 4 → Bool) (μ : Fin 4) (b : Bool),
          ξ μ = false →
          ∃ ξ' : Fin 4 → Bool,
            condStepSite (blockSite4D (Nf := Nf) z ξ) μ b = blockSite4D (Nf := Nf) z ξ' ∧
            ∀ ρ ≠ μ, ξ' ρ = ξ ρ := fun ξ μ b hξ ↦ by
        cases b
        · exact ⟨ξ, rfl, fun _ _ ↦ rfl⟩
        · refine ⟨Function.update ξ μ true, ?_, fun ρ hne ↦ Function.update_of_ne hne true ξ⟩
          dsimp only [condStepSite]
          funext ρ
          by_cases hρ : ρ = μ
          · subst hρ
            simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
          · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
      have h0_eq : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) := by
        funext ρ; simp [dblSite4D, blockSite4D]
      have hne01 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      have hne02 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
      have hne12 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
      have hne03 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
      have hne13 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
      have hne23 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
      obtain ⟨ξ₁, h1, hp1⟩ := hstep_blk (fun _ ↦ false) (σ 0) (η (σ 0)) rfl
      obtain ⟨ξ₂, h2, hp2⟩ := hstep_blk ξ₁ (σ 1) (η (σ 1)) (hp1 (σ 1) hne01)
      obtain ⟨ξ₃, h3, hp3⟩ := hstep_blk ξ₂ (σ 2) (η (σ 2))
        ((hp2 (σ 2) hne12).trans (hp1 (σ 2) hne02))
      unfold fwdTransPath
      dsimp only
      have hc_eq : ∀ (ξ : Fin 4 → Bool) (μ : Fin 4) (b : Bool),
          condStepHol (U_of v) (blockSite4D (Nf := Nf) z ξ) μ b =
            condStepHol V_bg (blockSite4D (Nf := Nf) z ξ) μ b := fun ξ μ b ↦ by
        cases b
        · rfl
        · exact hcell_const hz ξ μ
      rw [h0_eq, hc_eq (fun _ ↦ false) (σ 0) (η (σ 0)), h1,
        hc_eq ξ₁ (σ 1) (η (σ 1)), h2, hc_eq ξ₂ (σ 2) (η (σ 2)), h3,
        hc_eq ξ₃ (σ 3) (η (σ 3))]
    have hlts_c : ∀ ξ : Fin 4 → Bool, ξ ℓ.2 = false →
        longTwoStep (U_of v) (blockSite4D (Nf := Nf) ℓ.1 ξ) ℓ.2 =
          longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ) ℓ.2 := fun ξ hξ ↦ by
      unfold longTwoStep
      have hsh : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 ξ) ℓ.2 =
          blockSite4D (Nf := Nf) ℓ.1 (Function.update ξ ℓ.2 true) := by
        funext ρ
        by_cases hρ : ρ = ℓ.2
        · subst hρ; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
        · simp [shiftSite4D, blockSite4D, fineOffset, hρ]
      rw [hcell_const hnot1 ξ ℓ.2, hsh, hcell_const hnot1 _ ℓ.2]
    have h0_eq : dblSite4D (Nf := Nf) ℓ.1 = blockSite4D (Nf := Nf) ℓ.1 (fun _ ↦ false) := by
      funext ρ; simp [dblSite4D, blockSite4D]
    by_cases hη_mem : η ℓ.2 = false
    · refine ⟨?_, ?_⟩
      · unfold stapledPathHolonomy
        rw [hfwd_c hnot1, hfwd_c hnot2, hlts_c η hη_mem]
      · rw [h0_eq]; exact hlts_c (fun _ ↦ false) rfl
    · -- When η ℓ.2 = true, longTwoStep crosses from block ℓ.1 to shiftSite4D ℓ.1 ℓ.2
      have hηt : η ℓ.2 = true := Bool.eq_true_of_not_eq_false hη_mem
      have hsh_cross : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
          blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) (Function.update η ℓ.2 false) := by
        funext ρ
        by_cases hρ : ρ = ℓ.2
        · subst hρ
          simp only [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hηt,
            Pi.add_apply, Function.update_self, Bool.cond_true, Bool.cond_false]
          have hcast : ∀ u : ZMod (Nc ℓ.2),
              ((2 * (u + 1).val : ℕ) : ZMod (Nf ℓ.2)) = ((2 * u.val : ℕ) : ZMod (Nf ℓ.2)) + 2 := by
            intro u
            by_cases hlast : u.val + 1 < Nc ℓ.2
            · have : Fact (1 < Nc ℓ.2) := ⟨by omega⟩
              have hlt1 : u.val + (1 : ZMod (Nc ℓ.2)).val < Nc ℓ.2 := by
                rwa [ZMod.val_one]
              rw [ZMod.val_add_of_lt hlt1, ZMod.val_one]
              push_cast; ring
            · have hval : u.val + 1 = Nc ℓ.2 := by
                have := u.val_lt; omega
              have hu1 : u + 1 = 0 := by
                have : ((u.val + 1 : ℕ) : ZMod (Nc ℓ.2)) = 0 := by
                  rw [hval, ZMod.natCast_self]
                simpa [ZMod.natCast_zmod_val] using this
              rw [hu1, ZMod.val_zero, Nat.mul_zero, Nat.cast_zero]
              have hsum0 : ((2 * u.val + 2 : ℕ) : ZMod (Nf ℓ.2)) = 0 := by
                have h2Nc : 2 * u.val + 2 = Nf ℓ.2 := by
                  have := hNf ℓ.2; omega
                rw [h2Nc]
                exact ZMod.natCast_self (Nf ℓ.2)
              have hcast_add : ((2 * u.val + 2 : ℕ) : ZMod (Nf ℓ.2)) =
                  ((2 * u.val : ℕ) : ZMod (Nf ℓ.2)) + 2 := by push_cast; ring
              rw [← hcast_add, hsum0]
          rw [hcast (ℓ.1 ℓ.2)]; push_cast; ring
        · simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, hρ]
      refine ⟨?_, by rw [h0_eq]; exact hlts_c (fun _ ↦ false) rfl⟩
      unfold stapledPathHolonomy longTwoStep
      rw [hfwd_c hnot1, hfwd_c hnot2, hcell_const hnot1 η ℓ.2, hsh_cross,
        hcell_const hnot2 _ ℓ.2]
  -- Chain for stapledPathHolonomy U ℓ η σ (length <= 14)
  let stapChain : Link4D Nc → (Fin 4 → Bool) → Equiv.Perm (Fin 4) → List ChainNode :=
    fun ℓ η σ ↦
      let y0 := dblSite4D (Nf := Nf) ℓ.1
      let y1 := condStepSite y0 (σ 0) (η (σ 0))
      let y2 := condStepSite y1 (σ 1) (η (σ 1))
      let y3 := condStepSite y2 (σ 2) (η (σ 2))
      let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
      let z1 := condStepSite z0 (σ 0) (η (σ 0))
      let z2 := condStepSite z1 (σ 1) (η (σ 1))
      let z3 := condStepSite z2 (σ 2) (η (σ 2))
      let eL1 : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
      let eL2 : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
      (((condFwdNode y0 (σ 0) (η (σ 0)) ++ condFwdNode y1 (σ 1) (η (σ 1))) ++
        (condFwdNode y2 (σ 2) (η (σ 2)) ++ condFwdNode y3 (σ 3) (η (σ 3)))) ++
       (fwdNode eL1 ++ fwdNode eL2)) ++
      ((condInvNode z3 (σ 3) (η (σ 3)) ++ condInvNode z2 (σ 2) (η (σ 2))) ++
       (condInvNode z1 (σ 1) (η (σ 1)) ++ condInvNode z0 (σ 0) (η (σ 0))))
  have hstapChain_ok : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      ValidChain (stapChain ℓ η σ) ∧ (stapChain ℓ η σ).length ≤ 14 ∧
      (∀ v, unitaryExpChainProd (stapChain ℓ η σ) 1 v =
        (stapledPathHolonomy (U_of v) ℓ η σ).1.1) ∧
      unitaryExpChainBase (stapChain ℓ η σ) 1 = (stapledPathHolonomy V_bg ℓ η σ).1 :=
    fun ℓ η σ ↦ by
      dsimp only [stapChain]
      set y0 := dblSite4D (Nf := Nf) ℓ.1
      set y1 := condStepSite y0 (σ 0) (η (σ 0))
      set y2 := condStepSite y1 (σ 1) (η (σ 1))
      set y3 := condStepSite y2 (σ 2) (η (σ 2))
      set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
      set z1 := condStepSite z0 (σ 0) (η (σ 0))
      set z2 := condStepSite z1 (σ 1) (η (σ 1))
      set z3 := condStepSite z2 (σ 2) (η (σ 2))
      set eL1 : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
      set eL2 : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
      have hv12 := hvalid_app (hcondFwd_ok y0 (σ 0) (η (σ 0))).1
        (hcondFwd_ok y1 (σ 1) (η (σ 1))).1
      have hv34 := hvalid_app (hcondFwd_ok y2 (σ 2) (η (σ 2))).1
        (hcondFwd_ok y3 (σ 3) (η (σ 3))).1
      have hvL := hvalid_app (hfwd_ok eL1).1 (hfwd_ok eL2).1
      have hvi32 := hvalid_app (hcondInv_ok z3 (σ 3) (η (σ 3))).1
        (hcondInv_ok z2 (σ 2) (η (σ 2))).1
      have hvi10 := hvalid_app (hcondInv_ok z1 (σ 1) (η (σ 1))).1
        (hcondInv_ok z0 (σ 0) (η (σ 0))).1
      have hv := hvalid_app (hvalid_app (hvalid_app hv12 hv34) hvL)
        (hvalid_app hvi32 hvi10)
      have hlen : (((((condFwdNode y0 (σ 0) (η (σ 0)) ++ condFwdNode y1 (σ 1) (η (σ 1))) ++
          (condFwdNode y2 (σ 2) (η (σ 2)) ++ condFwdNode y3 (σ 3) (η (σ 3)))) ++
         (fwdNode eL1 ++ fwdNode eL2)) ++
        ((condInvNode z3 (σ 3) (η (σ 3)) ++ condInvNode z2 (σ 2) (η (σ 2))) ++
         (condInvNode z1 (σ 1) (η (σ 1)) ++ condInvNode z0 (σ 0) (η (σ 0))))).length) ≤ 14 := by
        simp only [List.length_append, (hfwd_ok eL1).2.1, (hfwd_ok eL2).2.1]
        have := (hcondFwd_ok y0 (σ 0) (η (σ 0))).2.1
        have := (hcondFwd_ok y1 (σ 1) (η (σ 1))).2.1
        have := (hcondFwd_ok y2 (σ 2) (η (σ 2))).2.1
        have := (hcondFwd_ok y3 (σ 3) (η (σ 3))).2.1
        have := (hcondInv_ok z3 (σ 3) (η (σ 3))).2.1
        have := (hcondInv_ok z2 (σ 2) (η (σ 2))).2.1
        have := (hcondInv_ok z1 (σ 1) (η (σ 1))).2.1
        have := (hcondInv_ok z0 (σ 0) (η (σ 0))).2.1
        omega
      refine ⟨hv, hlen, fun v ↦ ?_, ?_⟩
      · have hca_p : ∀ (L₁ L₂ : List ChainNode) (R_end : unitaryGroup (Fin d) ℂ),
            unitaryExpChainProd (L₁ ++ L₂) R_end v =
              unitaryExpChainProd L₁ 1 v * unitaryExpChainProd L₂ R_end v :=
          fun L₁ L₂ R_end ↦ (hchain_app L₁ L₂ R_end v).1
        have hcf_p : ∀ (y : Site4D Nf) (μ : Fin 4) (b : Bool),
            unitaryExpChainProd (condFwdNode y μ b) 1 v = (condStepHol (U_of v) y μ b).1.1 :=
          fun y μ b ↦ (hcondFwd_ok y μ b).2.2.1 v
        have hfw_p : ∀ e : Link4D Nf,
            unitaryExpChainProd (fwdNode e) 1 v = (U_of v e).1.1 :=
          fun e ↦ (hfwd_ok e).2.2.1 v
        have hci_p : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
            unitaryExpChainProd (condInvNode z μ b) 1 v =
              ((condStepHol (U_of v) z μ b)⁻¹).1.1 :=
          fun z μ b ↦ (hcondInv_ok z μ b).2.2.1 v
        simp only [hca_p, hcf_p, hfw_p, hci_p]
        unfold stapledPathHolonomy fwdTransPath longTwoStep
        have hinv4 : ((condStepHol (U_of v) z0 (σ 0) (η (σ 0)) *
            condStepHol (U_of v) z1 (σ 1) (η (σ 1)) *
            condStepHol (U_of v) z2 (σ 2) (η (σ 2)) *
            condStepHol (U_of v) z3 (σ 3) (η (σ 3)))⁻¹).1.1 =
          ((condStepHol (U_of v) z3 (σ 3) (η (σ 3)))⁻¹).1.1 *
          ((condStepHol (U_of v) z2 (σ 2) (η (σ 2)))⁻¹).1.1 *
          ((condStepHol (U_of v) z1 (σ 1) (η (σ 1)))⁻¹).1.1 *
          ((condStepHol (U_of v) z0 (σ 0) (η (σ 0)))⁻¹).1.1 := by
          have hg : (condStepHol (U_of v) z0 (σ 0) (η (σ 0)) *
              condStepHol (U_of v) z1 (σ 1) (η (σ 1)) *
              condStepHol (U_of v) z2 (σ 2) (η (σ 2)) *
              condStepHol (U_of v) z3 (σ 3) (η (σ 3)))⁻¹ =
            (condStepHol (U_of v) z3 (σ 3) (η (σ 3)))⁻¹ *
            (condStepHol (U_of v) z2 (σ 2) (η (σ 2)))⁻¹ *
            (condStepHol (U_of v) z1 (σ 1) (η (σ 1)))⁻¹ *
            (condStepHol (U_of v) z0 (σ 0) (η (σ 0)))⁻¹ := by group
          rw [hg]; rfl
        dsimp only [y0, y1, y2, y3, z0, z1, z2, z3, eL1, eL2] at hinv4 ⊢
        change _ = (((condStepHol (U_of v) (dblSite4D ℓ.1) (σ 0) (η (σ 0))).1.1 *
            (condStepHol (U_of v) _ (σ 1) (η (σ 1))).1.1 *
            (condStepHol (U_of v) _ (σ 2) (η (σ 2))).1.1 *
            (condStepHol (U_of v) _ (σ 3) (η (σ 3))).1.1) *
          ((U_of v (blockSite4D ℓ.1 η, ℓ.2)).1.1 *
            (U_of v (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1) *
          ((condStepHol (U_of v) (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)) *
            condStepHol (U_of v) _ (σ 1) (η (σ 1)) *
            condStepHol (U_of v) _ (σ 2) (η (σ 2)) *
            condStepHol (U_of v) _ (σ 3) (η (σ 3)))⁻¹).1.1)
        rw [hinv4]
        simp only [Matrix.mul_assoc]
      · have hbase_app : ∀ (L₁ L₂ : List ChainNode) (R_end : unitaryGroup (Fin d) ℂ),
            unitaryExpChainBase (L₁ ++ L₂) R_end =
              unitaryExpChainBase L₁ 1 * unitaryExpChainBase L₂ R_end :=
          fun L₁ L₂ R_end ↦ (hchain_app L₁ L₂ R_end 0).2
        have hcf_b : ∀ (y : Site4D Nf) (μ : Fin 4) (b : Bool),
            unitaryExpChainBase (condFwdNode y μ b) 1 = (condStepHol V_bg y μ b).1 :=
          fun y μ b ↦ (hcondFwd_ok y μ b).2.2.2
        have hfw_b : ∀ e : Link4D Nf,
            unitaryExpChainBase (fwdNode e) 1 = V_u e :=
          fun e ↦ (hfwd_ok e).2.2.2
        have hci_b : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
            unitaryExpChainBase (condInvNode z μ b) 1 = ((condStepHol V_bg z μ b)⁻¹).1 :=
          fun z μ b ↦ (hcondInv_ok z μ b).2.2.2
        simp only [hbase_app, hcf_b, hfw_b, hci_b]
        unfold stapledPathHolonomy fwdTransPath longTwoStep
        have hinv4 : ((condStepHol V_bg z0 (σ 0) (η (σ 0)) *
            condStepHol V_bg z1 (σ 1) (η (σ 1)) *
            condStepHol V_bg z2 (σ 2) (η (σ 2)) *
            condStepHol V_bg z3 (σ 3) (η (σ 3)))⁻¹).1 =
          ((condStepHol V_bg z3 (σ 3) (η (σ 3)))⁻¹).1 *
          ((condStepHol V_bg z2 (σ 2) (η (σ 2)))⁻¹).1 *
          ((condStepHol V_bg z1 (σ 1) (η (σ 1)))⁻¹).1 *
          ((condStepHol V_bg z0 (σ 0) (η (σ 0)))⁻¹).1 := by
          have hg : (condStepHol V_bg z0 (σ 0) (η (σ 0)) *
              condStepHol V_bg z1 (σ 1) (η (σ 1)) *
              condStepHol V_bg z2 (σ 2) (η (σ 2)) *
              condStepHol V_bg z3 (σ 3) (η (σ 3)))⁻¹ =
            (condStepHol V_bg z3 (σ 3) (η (σ 3)))⁻¹ *
            (condStepHol V_bg z2 (σ 2) (η (σ 2)))⁻¹ *
            (condStepHol V_bg z1 (σ 1) (η (σ 1)))⁻¹ *
            (condStepHol V_bg z0 (σ 0) (η (σ 0)))⁻¹ := by group
          rw [hg]; rfl
        dsimp only [y0, y1, y2, y3, z0, z1, z2, z3, eL1, eL2] at hinv4 ⊢
        change _ = (((condStepHol V_bg (dblSite4D ℓ.1) (σ 0) (η (σ 0))).1 *
            (condStepHol V_bg _ (σ 1) (η (σ 1))).1 *
            (condStepHol V_bg _ (σ 2) (η (σ 2))).1 *
            (condStepHol V_bg _ (σ 3) (η (σ 3))).1) *
          (V_u (blockSite4D ℓ.1 η, ℓ.2) *
            V_u (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)) *
          ((condStepHol V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) (σ 0) (η (σ 0)) *
            condStepHol V_bg _ (σ 1) (η (σ 1)) *
            condStepHol V_bg _ (σ 2) (η (σ 2)) *
            condStepHol V_bg _ (σ 3) (η (σ 3)))⁻¹).1)
        rw [hinv4]
        dsimp only [V_u]
        simp only [_root_.mul_assoc]
  -- 2. stapledLinkAct sum bound (localized to regActiveCoarseLinks Nc Lambda)
  have hAct_le :
      |∑ ℓ : Link4D Nc,
        ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
          (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ))))| ≤
      ((regActiveCoarseLinks Nc Λ).card : ℝ) *
        (a * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)) * Nxy := by
    have hact_out_zero : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
        (-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
          -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
        (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
          -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ))) = 0 :=
      fun ℓ hnot ↦ by
        have hEq : ∀ v, stapledLinkAct (matrixPlaq L) a (U_of v) ℓ (carrierOnto L (V ℓ)) =
            stapledLinkAct (matrixPlaq L) a V_bg ℓ (carrierOnto L (V ℓ)) := fun v ↦ by
          rw [stapledLinkAct_def, stapledLinkAct_def]
          refine congrArg ((a / 192) * ·)
            (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
          rw [(hstap_out_const ℓ hnot v η σ).1]
        rw [hEq x, hEq (-x), hEq y, hEq (-y)]; ring
    have hact_in_le : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
        |(-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
          (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ)))| ≤
        (a * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)) * Nxy := fun ℓ hℓ ↦ by
      have hcard192 : ((faceOffsets4D ℓ.2).card : ℝ) * (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) =
          192 := by
        have hfo : (faceOffsets4D ℓ.2).card = 8 := by exact card_faceOffsets4D ℓ.2
        have hperm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
        rw [hfo, hperm]; norm_num
      have hwire : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          |(matrixPlaq L ((stapledPathHolonomy (U_of x) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)) -
              matrixPlaq L ((stapledPathHolonomy (U_of (-x)) ℓ η σ)⁻¹ * carrierOnto L (V ℓ))) -
            (matrixPlaq L ((stapledPathHolonomy (U_of y) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)) -
              matrixPlaq L ((stapledPathHolonomy (U_of (-y)) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)))| ≤
            (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m) * Nxy := fun η hη σ ↦ by
        -- matrixPlaq (g⁻¹) = matrixPlaq g, so matrixPlaq (Γ⁻¹ * V) = matrixPlaq (Γ * V⁻¹)
        have hmp_inv : ∀ g : H, matrixPlaq L g⁻¹ = matrixPlaq L g := fun g ↦ by
          change (Matrix.trace (g.1.1)ᴴ).re = (Matrix.trace g.1.1).re
          simp
        have hrw_v : ∀ v, matrixPlaq L ((stapledPathHolonomy (U_of v) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)) =
            (Matrix.trace ((stapledPathHolonomy (U_of v) ℓ η σ *
              (carrierOnto L (V ℓ))⁻¹).1.1)).re := fun v ↦ by
          rw [← hmp_inv, _root_.mul_inv_rev, inv_inv]
          change (Matrix.trace (((carrierOnto L (V ℓ))⁻¹).1.1 *
              (stapledPathHolonomy (U_of v) ℓ η σ).1.1)).re =
            (Matrix.trace ((stapledPathHolonomy (U_of v) ℓ η σ).1.1 *
              ((carrierOnto L (V ℓ))⁻¹).1.1)).re
          rw [Matrix.trace_mul_comm]
        rw [hrw_v x, hrw_v (-x), hrw_v y, hrw_v (-y)]
        let Lw := stapChain ℓ η σ ++ constNode ((carrierOnto L (V ℓ)).1)⁻¹
        obtain ⟨hv_s, hl_s, hp_s, hb_s⟩ := hstapChain_ok ℓ η σ
        obtain ⟨hv_c, hl_c, hp_c, hb_c⟩ := hconst_ok ((carrierOnto L (V ℓ)).1)⁻¹
        have hLw_val : ValidChain Lw := hvalid_app hv_s hv_c
        have hLw_len : (Lw.length : ℝ) ≤ 15 := by
          have : Lw.length ≤ 15 := by dsimp [Lw]; rw [List.length_append]; omega
          exact_mod_cast this
        have hLw_prod : ∀ v, unitaryExpChainProd Lw 1 v =
            (stapledPathHolonomy (U_of v) ℓ η σ * (carrierOnto L (V ℓ))⁻¹).1.1 := fun v ↦ by
          dsimp only [Lw]
          rw [(hchain_app _ _ 1 v).1, hp_s v, hp_c v]; rfl
        have hLw_base : frobNorm ((unitaryExpChainBase Lw 1).1 - 1) ≤ 2 * r_align := by
          dsimp only [Lw]
          rw [(hchain_app _ _ 1 0).2, hb_s, hb_c]
          set A_u := (stapledPathHolonomy V_bg ℓ η σ).1
          set B_u := (carrierOnto L (V ℓ)).1
          rw [← frobNorm_unitary_mul_left A_u⁻¹, ← frobNorm_unitary_mul_right _ B_u]
          have hmat : (A_u⁻¹).1 * ((A_u * B_u⁻¹).1 - 1) * B_u.1 =
              -((A_u⁻¹ * B_u).1 - 1) := by
            have h1 : (A_u⁻¹).1 * (A_u * B_u⁻¹).1 * B_u.1 =
                (1 : Matrix (Fin d) (Fin d) ℂ) := by
              change ((A_u⁻¹ * (A_u * B_u⁻¹) * B_u) : unitaryGroup (Fin d) ℂ).1 = 1
              have hg : A_u⁻¹ * (A_u * B_u⁻¹) * B_u = 1 := by group
              rw [hg]; rfl
            have h2 : (A_u⁻¹).1 * B_u.1 = (A_u⁻¹ * B_u).1 := rfl
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, h2]
            abel
          rw [hmat, frobNorm_neg]
          exact halign_act ℓ hℓ η hη σ
        have hodd := unitaryExpChain_odd_trace_lip_le Lw 1 hrm_nn hrm_8
          hLw_val.1 hLw_val.2.1 hLw_val.2.2.1 hLw_val.2.2.2.1 x y
          (fun q hq ↦ hLw_val.2.2.2.2.1 q hq hx) (fun q hq ↦ hLw_val.2.2.2.2.1 q hq hy)
        rw [hLw_prod x, hLw_prod (-x), hLw_prod y, hLw_prod (-y)] at hodd
        have hsum_m := (hmap_sum_le hLw_val).trans
          (mul_le_mul_of_nonneg_right hLw_len hNxy_nn)
        have hcoef : 2 * frobNorm ((unitaryExpChainBase Lw 1).1 - 1) +
            8 * Real.sqrt (d : ℝ) * (Lw.length : ℝ) * r_m ≤
            4 * r_align + 120 * Real.sqrt (d : ℝ) * r_m := by
          have hm1 : 8 * Real.sqrt (d : ℝ) * (Lw.length : ℝ) * r_m ≤
              8 * Real.sqrt (d : ℝ) * 15 * r_m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLw_len (by positivity)) hrm_nn
          linarith [hLw_base]
        have hm := mul_le_mul hcoef hsum_m
          (List.sum_nonneg (by
            intro r hr; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; exact frobNorm_nonneg _))
          (by positivity)
        nlinarith [hodd.trans hm]
      rw [stapledLinkAct_def, stapledLinkAct_def, stapledLinkAct_def, stapledLinkAct_def]
      have hrew : ((-((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              matrixPlaq L ((stapledPathHolonomy (U_of x) ℓ η σ)⁻¹ * carrierOnto L (V ℓ))) -
            -((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              matrixPlaq L ((stapledPathHolonomy (U_of (-x)) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)))) -
          (-((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              matrixPlaq L ((stapledPathHolonomy (U_of y) ℓ η σ)⁻¹ * carrierOnto L (V ℓ))) -
            -((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              matrixPlaq L ((stapledPathHolonomy (U_of (-y)) ℓ η σ)⁻¹ * carrierOnto L (V ℓ))))) =
          -(a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((matrixPlaq L ((stapledPathHolonomy (U_of x) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)) -
                matrixPlaq L ((stapledPathHolonomy (U_of (-x)) ℓ η σ)⁻¹ * carrierOnto L (V ℓ))) -
              (matrixPlaq L ((stapledPathHolonomy (U_of y) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)) -
                matrixPlaq L ((stapledPathHolonomy (U_of (-y)) ℓ η σ)⁻¹ *
                  carrierOnto L (V ℓ)))) := by
        simp only [Finset.sum_sub_distrib]; ring
      rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a / 192)]
      have hsum_le : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((matrixPlaq L ((stapledPathHolonomy (U_of x) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)) -
                matrixPlaq L ((stapledPathHolonomy (U_of (-x)) ℓ η σ)⁻¹ * carrierOnto L (V ℓ))) -
              (matrixPlaq L ((stapledPathHolonomy (U_of y) ℓ η σ)⁻¹ * carrierOnto L (V ℓ)) -
                matrixPlaq L ((stapledPathHolonomy (U_of (-y)) ℓ η σ)⁻¹ *
                  carrierOnto L (V ℓ))))| ≤
          192 * ((60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m) * Nxy) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun η hη ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hwire η hη σ)).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard192]
      nlinarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ a / 192)]
    have hsub_act : (∑ ℓ : Link4D Nc,
          ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
            (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ))))) =
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
            (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ)))) :=
      (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ hact_out_zero ℓ hnot).symm
    rw [hsub_act]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, _
        ≤ ∑ _ℓ ∈ regActiveCoarseLinks Nc Λ,
            ((a * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)) * Nxy) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ hact_in_le ℓ hℓ
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- 3. log(stapledLinkNorm) sum bound (localized to regActiveCoarseLinks Nc Lambda)
  have hNorm_le :
      |∑ ℓ : Link4D Nc,
        ((Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of x) ℓ) -
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-x)) ℓ)) -
          (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of y) ℓ) -
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-y)) ℓ)))| ≤
      ((regActiveCoarseLinks Nc Λ).card : ℝ) *
        (288 * ((d : ℝ) + 1) * C_norm *
          min ((a + a ^ 2) * ρ₀)
            (if 1 ≤ a then a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))
             else (a + a ^ 2) * ρ₀)) * Nxy := by
    have hnorm_out_zero : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
        (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of x) ℓ) -
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-x)) ℓ)) -
        (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of y) ℓ) -
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-y)) ℓ)) = 0 :=
      fun ℓ hnot ↦ by
        have hEq : ∀ v, stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of v) ℓ =
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ := fun v ↦ by
          obtain ⟨h1, _⟩ := stapledLinkNorm_shift_cosh_eq L a (U_of v) ℓ
          obtain ⟨h2, _⟩ := stapledLinkNorm_shift_cosh_eq L a V_bg ℓ
          rw [h1, h2]
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          have hAeq : ∀ u : H,
              (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L (((stapledPathHolonomy (U_of v) ℓ η σ)⁻¹ *
                  longTwoStep (U_of v) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * u) =
              (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ *
                  longTwoStep V_bg (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * u) := fun u ↦ by
            refine congrArg ((a / 192) * ·)
              (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
            rw [(hstap_out_const ℓ hnot v η σ).1, (hstap_out_const ℓ hnot v η σ).2]
          dsimp only
          rw [hAeq w, hAeq w⁻¹]
        rw [hEq x, hEq (-x), hEq y, hEq (-y)]; ring
    have hnorm_pair_le : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
        ∀ {v₁ v₂ : Fin D_reg → ℝ},
          (∀ j, v₁ j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, v₂ j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ e, frobNorm (X_of e (v₁ - v₂)) ≤ Nxy) →
          |Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of v₁) ℓ) -
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of v₂) ℓ)| ≤
          144 * ((d : ℝ) + 1) * C_norm *
            min ((a + a ^ 2) * ρ₀)
              (if 1 ≤ a then a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))
               else (a + a ^ 2) * ρ₀) * Nxy :=
      fun ℓ hℓ {v₁ v₂} hv₁ hv₂ hdiff_v ↦ by
        -- Build 18-node chain for (longTwoStep)⁻¹ * stapledPathHolonomy (inverse of R_v)
        have hR_bds : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (U_of v₁) ℓ η σ)⁻¹ *
              longTwoStep (U_of v₁) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) - 1) ≤ ρ₀ ∧
            frobNorm ((((stapledPathHolonomy (U_of v₂) ℓ η σ)⁻¹ *
              longTwoStep (U_of v₂) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) - 1) ≤ ρ₀ ∧
            frobNorm ((((stapledPathHolonomy (U_of v₁) ℓ η σ)⁻¹ *
              longTwoStep (U_of v₁) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) -
              (((stapledPathHolonomy (U_of v₂) ℓ η σ)⁻¹ *
                longTwoStep (U_of v₂) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)) ≤ 36 * Nxy :=
          fun η hη σ ↦ by
            let e0_1 : Link4D Nf := (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)
            let e0_2 : Link4D Nf := (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)
            let Lrib := (invNode e0_2 ++ invNode e0_1) ++ stapChain ℓ η σ
            -- Note: ValidChain with v₁ - v₂ instead of x - y
            have hrib_0 : ∀ p ∈ Lrib, p.2 0 = 0 :=
              (hvalid_app (hvalid_app (hinv_ok e0_2).1 (hinv_ok e0_1).1)
                (hstapChain_ok ℓ η σ).1).1
            have hrib_sub : ∀ p ∈ Lrib, ∀ u₁ u₂, p.2 (u₁ - u₂) = p.2 u₁ - p.2 u₂ :=
              (hvalid_app (hvalid_app (hinv_ok e0_2).1 (hinv_ok e0_1).1)
                (hstapChain_ok ℓ η σ).1).2.2.1
            have hrib_sk : ∀ p ∈ Lrib, ∀ u, (p.2 u)ᴴ = -p.2 u :=
              (hvalid_app (hvalid_app (hinv_ok e0_2).1 (hinv_ok e0_1).1)
                (hstapChain_ok ℓ η σ).1).2.2.2.1
            have hrib_b : ∀ p ∈ Lrib, ∀ {u}, (∀ j, u j ∈ Set.Icc (-r_sf) r_sf) →
                frobNorm (p.2 u) ≤ r_m :=
              (hvalid_app (hvalid_app (hinv_ok e0_2).1 (hinv_ok e0_1).1)
                (hstapChain_ok ℓ η σ).1).2.2.2.2.1
            have hrib_len : (Lrib.length : ℝ) ≤ 18 := by
              have : Lrib.length ≤ 18 := by
                dsimp only [Lrib]
                rw [List.length_append, List.length_append, (hinv_ok e0_2).2.1,
                  (hinv_ok e0_1).2.1]
                have := (hstapChain_ok ℓ η σ).2.1
                omega
              exact_mod_cast this
            have hrib_prod : ∀ u, unitaryExpChainProd Lrib 1 u =
                (((longTwoStep (U_of u) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
                  stapledPathHolonomy (U_of u) ℓ η σ).1.1) := fun u ↦ by
              dsimp only [Lrib]
              rw [(hchain_app _ _ 1 u).1, (hchain_app (invNode e0_2) (invNode e0_1) 1 u).1,
                (hinv_ok e0_2).2.2.1 u, (hinv_ok e0_1).2.2.1 u, (hstapChain_ok ℓ η σ).2.2.1 u]
              have hinv_lts : ((longTwoStep (U_of u) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹).1.1 =
                  ((U_of u e0_2)⁻¹).1.1 * ((U_of u e0_1)⁻¹).1.1 := by
                unfold longTwoStep
                rw [_root_.mul_inv_rev]; rfl
              change _ = ((longTwoStep (U_of u) (dblSite4D ℓ.1) ℓ.2)⁻¹).1.1 *
                (stapledPathHolonomy (U_of u) ℓ η σ).1.1
              rw [hinv_lts, Matrix.mul_assoc]
            have hrib_base : frobNorm ((unitaryExpChainBase Lrib 1).1 - 1) ≤ 4 * r_align := by
              dsimp only [Lrib]
              rw [(hchain_app _ _ 1 0).2, (hchain_app (invNode e0_2) (invNode e0_1) 1 0).2,
                (hinv_ok e0_2).2.2.2, (hinv_ok e0_1).2.2.2, (hstapChain_ok ℓ η σ).2.2.2]
              obtain ⟨hf0_mem, hf0_eq⟩ := stapledPathHolonomy_false_one_eq_longTwoStep_rcse V_bg ℓ
              have hbase_eq : ((V_u e0_2)⁻¹ * (V_u e0_1)⁻¹) * (stapledPathHolonomy V_bg ℓ η σ).1 =
                  (((stapledPathHolonomy V_bg ℓ (fun _ ↦ false) 1)⁻¹ *
                    stapledPathHolonomy V_bg ℓ η σ).1) := by
                rw [hf0_eq]
                unfold longTwoStep
                change ((V_bg e0_2).1)⁻¹ * ((V_bg e0_1).1)⁻¹ * _ =
                  (((V_bg e0_1 * V_bg e0_2)⁻¹) * stapledPathHolonomy V_bg ℓ η σ).1
                rw [_root_.mul_inv_rev]; rfl
              rw [hbase_eq]
              set A₀ := (stapledPathHolonomy V_bg ℓ (fun _ ↦ false) 1)⁻¹ * carrierOnto L (V ℓ)
              set B₀ := (stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ)
              have hAB : (stapledPathHolonomy V_bg ℓ (fun _ ↦ false) 1)⁻¹ *
                  stapledPathHolonomy V_bg ℓ η σ = A₀ * B₀⁻¹ := by
                dsimp only [A₀, B₀]; group
              rw [hAB]
              have hid_ab : (A₀ * B₀⁻¹).1.1 - 1 =
                  (A₀.1.1 - 1) * (B₀⁻¹).1.1 + ((B₀⁻¹).1.1 - 1) := by
                change A₀.1.1 * (B₀⁻¹).1.1 - 1 = _
                rw [Matrix.sub_mul, Matrix.one_mul]; abel
              rw [hid_ab]
              have ht := frobNorm_add_le ((A₀.1.1 - 1) * (B₀⁻¹).1.1) ((B₀⁻¹).1.1 - 1)
              rw [frobNorm_unitary_mul_right _ (B₀⁻¹).1] at ht
              have hBinv : frobNorm ((B₀⁻¹).1.1 - 1) = frobNorm (B₀.1.1 - 1) := by
                have : (B₀⁻¹).1.1 - 1 = (B₀.1.1 - 1)ᴴ := by
                  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]; rfl
                rw [this, hfn_ct]
              rw [hBinv] at ht
              linarith [halign_act ℓ hℓ (fun _ ↦ false) hf0_mem 1, halign_act ℓ hℓ η hη σ]
            obtain ⟨hb1, hlip12, _, _⟩ := unitaryExpChain_lip_and_lin_le Lrib 1 hrm_nn hrm_8
              hrib_0 hrib_sub hrib_sk v₁ v₂
              (fun p hp ↦ hrib_b p hp hv₁) (fun p hp ↦ hrib_b p hp hv₂)
            obtain ⟨hb2, _, _, _⟩ := unitaryExpChain_lip_and_lin_le Lrib 1 hrm_nn hrm_8
              hrib_0 hrib_sub hrib_sk v₂ v₁
              (fun p hp ↦ hrib_b p hp hv₂) (fun p hp ↦ hrib_b p hp hv₁)
            -- Bound (Lrib.map ... (v₁ - v₂)).sum <= 18 * Nxy
            have hrib_each : ∀ p ∈ Lrib, frobNorm (p.2 (v₁ - v₂)) ≤ Nxy := by
              intro p hp
              dsimp only [Lrib, stapChain] at hp
              have hmem_node : (∀ e, ∀ q ∈ fwdNode e, frobNorm (q.2 (v₁ - v₂)) ≤ Nxy) ∧
                  (∀ e, ∀ q ∈ invNode e, frobNorm (q.2 (v₁ - v₂)) ≤ Nxy) ∧
                  (∀ z μ b, ∀ q ∈ condFwdNode z μ b, frobNorm (q.2 (v₁ - v₂)) ≤ Nxy) ∧
                  (∀ z μ b, ∀ q ∈ condInvNode z μ b, frobNorm (q.2 (v₁ - v₂)) ≤ Nxy) := by
                refine ⟨fun e q hq ↦ ?_, fun e q hq ↦ ?_, fun z μ b q hq ↦ ?_,
                  fun z μ b q hq ↦ ?_⟩
                · simp only [fwdNode, List.mem_singleton] at hq; subst hq; exact hdiff_v e
                · simp only [invNode, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl
                  · dsimp; rw [frobNorm_neg]; exact hdiff_v e
                  · dsimp; rw [frobNorm_zero]; exact hNxy_nn
                · cases b; · simp [condFwdNode] at hq
                  · simp only [condFwdNode, ↓reduceIte, fwdNode, List.mem_singleton] at hq
                    subst hq; exact hdiff_v (z, μ)
                · cases b; · simp [condInvNode] at hq
                  · simp only [condInvNode, ↓reduceIte, invNode, List.mem_cons,
                      List.not_mem_nil, or_false] at hq
                    rcases hq with rfl | rfl
                    · dsimp; rw [frobNorm_neg]; exact hdiff_v (z, μ)
                    · dsimp; rw [frobNorm_zero]; exact hNxy_nn
              simp only [List.mem_append] at hp
              rcases hp with (h1 | h2) | ((((h3 | h4) | (h5 | h6)) | (h7 | h8)) |
                ((h9 | h10) | (h11 | h12)))
              · exact hmem_node.2.1 _ p h1
              · exact hmem_node.2.1 _ p h2
              · exact hmem_node.2.2.1 _ _ _ p h3
              · exact hmem_node.2.2.1 _ _ _ p h4
              · exact hmem_node.2.2.1 _ _ _ p h5
              · exact hmem_node.2.2.1 _ _ _ p h6
              · exact hmem_node.1 _ p h7
              · exact hmem_node.1 _ p h8
              · exact hmem_node.2.2.2 _ _ _ p h9
              · exact hmem_node.2.2.2 _ _ _ p h10
              · exact hmem_node.2.2.2 _ _ _ p h11
              · exact hmem_node.2.2.2 _ _ _ p h12
            have hsum18 : (Lrib.map fun p ↦ frobNorm (p.2 (v₁ - v₂))).sum ≤ 18 * Nxy := by
              have hle_len : (Lrib.map fun p ↦ frobNorm (p.2 (v₁ - v₂))).sum ≤
                  (Lrib.length : ℝ) * Nxy := by
                have hgen : ∀ L' : List ChainNode,
                    (∀ p ∈ L', frobNorm (p.2 (v₁ - v₂)) ≤ Nxy) →
                    (L'.map fun p ↦ frobNorm (p.2 (v₁ - v₂))).sum ≤ (L'.length : ℝ) * Nxy := by
                  intro L'
                  induction L' with
                  | nil => intro _; simp
                  | cons hd tl ih =>
                      intro heach
                      simp only [List.map_cons, List.sum_cons, List.length_cons]
                      have h1 := heach hd List.mem_cons_self
                      have h2 := ih (fun q hq ↦ heach q (List.mem_cons_of_mem _ hq))
                      push_cast; linarith
                exact hgen Lrib hrib_each
              exact hle_len.trans (mul_le_mul_of_nonneg_right hrib_len hNxy_nn)
            have hct_inv : ∀ u,
                (((stapledPathHolonomy (U_of u) ℓ η σ)⁻¹ *
                  longTwoStep (U_of u) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) =
                (((longTwoStep (U_of u) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
                  stapledPathHolonomy (U_of u) ℓ η σ).1.1)ᴴ := fun u ↦ by
              have hg : ((longTwoStep (U_of u) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ *
                  stapledPathHolonomy (U_of u) ℓ η σ)⁻¹ =
                (stapledPathHolonomy (U_of u) ℓ η σ)⁻¹ *
                  longTwoStep (U_of u) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 := by group
              rw [← hg]; rfl
            refine ⟨?_, ?_, ?_⟩
            · rw [hct_inv v₁]
              have h1 : (((longTwoStep (U_of v₁) (dblSite4D ℓ.1) ℓ.2)⁻¹ *
                    stapledPathHolonomy (U_of v₁) ℓ η σ).1.1)ᴴ - 1 =
                  ((((longTwoStep (U_of v₁) (dblSite4D ℓ.1) ℓ.2)⁻¹ *
                    stapledPathHolonomy (U_of v₁) ℓ η σ).1.1) - 1)ᴴ := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
              rw [h1, hfn_ct, ← hrib_prod v₁]
              have htri := (frobNorm_sub_le (unitaryExpChainProd Lrib 1 v₁ -
                  (unitaryExpChainBase Lrib 1).1)
                (-((unitaryExpChainBase Lrib 1).1 - 1)))
              have heq : unitaryExpChainProd Lrib 1 v₁ - (unitaryExpChainBase Lrib 1).1 -
                  (-((unitaryExpChainBase Lrib 1).1 - 1)) =
                  unitaryExpChainProd Lrib 1 v₁ - 1 := by abel
              rw [heq, frobNorm_neg] at htri
              dsimp only [ρ₀]
              nlinarith [htri, hb1, hrib_base, hrib_len]
            · rw [hct_inv v₂]
              have h1 : (((longTwoStep (U_of v₂) (dblSite4D ℓ.1) ℓ.2)⁻¹ *
                    stapledPathHolonomy (U_of v₂) ℓ η σ).1.1)ᴴ - 1 =
                  ((((longTwoStep (U_of v₂) (dblSite4D ℓ.1) ℓ.2)⁻¹ *
                    stapledPathHolonomy (U_of v₂) ℓ η σ).1.1) - 1)ᴴ := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
              rw [h1, hfn_ct, ← hrib_prod v₂]
              have htri := (frobNorm_sub_le (unitaryExpChainProd Lrib 1 v₂ -
                  (unitaryExpChainBase Lrib 1).1)
                (-((unitaryExpChainBase Lrib 1).1 - 1)))
              have heq : unitaryExpChainProd Lrib 1 v₂ - (unitaryExpChainBase Lrib 1).1 -
                  (-((unitaryExpChainBase Lrib 1).1 - 1)) =
                  unitaryExpChainProd Lrib 1 v₂ - 1 := by abel
              rw [heq, frobNorm_neg] at htri
              dsimp only [ρ₀]
              nlinarith [htri, hb2, hrib_base, hrib_len]
            · rw [hct_inv v₁, hct_inv v₂, ← Matrix.conjTranspose_sub, hfn_ct,
                ← hrib_prod v₁, ← hrib_prod v₂]
              linarith [hlip12, hsum18]
        have hnl := hnorm_lip ha_nn hρ₀_nn hρ₀_le (mul_nonneg (by norm_num) hNxy_nn)
          (U_of v₁) (U_of v₂) ℓ
          (fun η hη σ ↦ (hR_bds η hη σ).1)
          (fun η hη σ ↦ (hR_bds η hη σ).2.1)
          (fun η hη σ ↦ (hR_bds η hη σ).2.2)
        refine hnl.trans ?_
        -- Factor out 4 * ((d : ℝ) + 1) * C_norm * 36 = 144 * (d + 1) * C_norm
        have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hdC : Real.sqrt (d : ℝ) ≤ ((d : ℝ) + 1) * C_norm :=
          hd_sqrt_le.trans (le_mul_of_one_le_right (by positivity) hCn1)
        have hd1C : (d : ℝ) ≤ ((d : ℝ) + 1) * C_norm :=
          (by linarith : (d : ℝ) ≤ (d : ℝ) + 1).trans
            (le_mul_of_one_le_right (by positivity) hCn1)
        have h1 : (a * Real.sqrt (d : ℝ) * ρ₀ + 4 * a ^ 2 * (d : ℝ) * ρ₀) * (36 * Nxy) ≤
            144 * ((d : ℝ) + 1) * C_norm * ((a + a ^ 2) * ρ₀) * Nxy := by
          have hcore : (a * Real.sqrt (d : ℝ) * ρ₀ + 4 * a ^ 2 * (d : ℝ) * ρ₀) * 36 ≤
              144 * ((d : ℝ) + 1) * C_norm * ((a + a ^ 2) * ρ₀) := by
            have p1 := mul_le_mul_of_nonneg_left hdC (mul_nonneg ha_nn hρ₀_nn)
            have p2 := mul_le_mul_of_nonneg_left hd1C (mul_nonneg (sq_nonneg a) hρ₀_nn)
            have p3 : 0 ≤ ((d : ℝ) + 1) * C_norm * (a * ρ₀) := by positivity
            ring_nf at p1 p2 p3 ⊢
            linarith
          calc (a * Real.sqrt (d : ℝ) * ρ₀ + 4 * a ^ 2 * (d : ℝ) * ρ₀) * (36 * Nxy)
              = ((a * Real.sqrt (d : ℝ) * ρ₀ + 4 * a ^ 2 * (d : ℝ) * ρ₀) * 36) * Nxy := by ring
            _ ≤ (144 * ((d : ℝ) + 1) * C_norm * ((a + a ^ 2) * ρ₀)) * Nxy :=
                mul_le_mul_of_nonneg_right hcore hNxy_nn
            _ = 144 * ((d : ℝ) + 1) * C_norm * ((a + a ^ 2) * ρ₀) * Nxy := by ring
        dsimp only [d] at h1 ⊢
        by_cases ha1 : 1 ≤ a
        · simp only [ha1, ↓reduceIte]
          have h2 : C_norm * (a * Real.sqrt (L.repDim : ℝ) * ρ₀ +
                Real.sqrt (a * (1 + Real.log (1 + a)))) * (36 * Nxy) ≤
              144 * ((L.repDim : ℝ) + 1) * C_norm *
                (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) * Nxy := by
            have hs_nn : 0 ≤ Real.sqrt (a * (1 + Real.log (1 + a))) := Real.sqrt_nonneg _
            have hcore : C_norm * (a * Real.sqrt (L.repDim : ℝ) * ρ₀ +
                  Real.sqrt (a * (1 + Real.log (1 + a)))) * 36 ≤
                144 * ((L.repDim : ℝ) + 1) * C_norm *
                  (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) := by
              have p1 := mul_le_mul_of_nonneg_left hd_sqrt_le
                (mul_nonneg (by linarith : 0 ≤ C_norm) (mul_nonneg ha_nn hρ₀_nn))
              have p2 : C_norm * Real.sqrt (a * (1 + Real.log (1 + a))) ≤
                  ((L.repDim : ℝ) + 1) * C_norm * Real.sqrt (a * (1 + Real.log (1 + a))) := by
                have hc2 : C_norm ≤ ((L.repDim : ℝ) + 1) * C_norm :=
                  le_mul_of_one_le_left (by linarith) (by linarith [hd_nn])
                exact mul_le_mul_of_nonneg_right hc2 hs_nn
              have p3 : 0 ≤ ((L.repDim : ℝ) + 1) * C_norm * (a * ρ₀) := by positivity
              have p4 : 0 ≤ ((L.repDim : ℝ) + 1) * C_norm *
                  Real.sqrt (a * (1 + Real.log (1 + a))) := by positivity
              dsimp only [d] at p1
              ring_nf at p1 p2 p3 p4 ⊢
              linarith
            calc C_norm * (a * Real.sqrt (L.repDim : ℝ) * ρ₀ +
                    Real.sqrt (a * (1 + Real.log (1 + a)))) * (36 * Nxy)
                = (C_norm * (a * Real.sqrt (L.repDim : ℝ) * ρ₀ +
                    Real.sqrt (a * (1 + Real.log (1 + a)))) * 36) * Nxy := by ring
              _ ≤ (144 * ((L.repDim : ℝ) + 1) * C_norm *
                    (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a))))) * Nxy :=
                  mul_le_mul_of_nonneg_right hcore hNxy_nn
              _ = 144 * ((L.repDim : ℝ) + 1) * C_norm *
                    (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) * Nxy := by ring
          have hmin_mul : 144 * ((L.repDim : ℝ) + 1) * C_norm *
              min ((a + a ^ 2) * ρ₀) (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) * Nxy =
              min (144 * ((L.repDim : ℝ) + 1) * C_norm * ((a + a ^ 2) * ρ₀) * Nxy)
                (144 * ((L.repDim : ℝ) + 1) * C_norm *
                  (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) * Nxy) := by
            rcases min_cases ((a + a ^ 2) * ρ₀)
              (a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))) with ⟨hm, hle⟩ | ⟨hm, hle⟩
            · rw [hm, min_eq_left]
              have hc : 0 ≤ 144 * ((L.repDim : ℝ) + 1) * C_norm := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc) hNxy_nn
            · rw [hm, min_eq_right]
              have hc : 0 ≤ 144 * ((L.repDim : ℝ) + 1) * C_norm := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle.le hc) hNxy_nn
          rw [hmin_mul]
          exact min_le_min h1 h2
        · simp only [ha1, ↓reduceIte, min_self]
          exact h1
    have hsub_norm : (∑ ℓ : Link4D Nc,
          ((Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of x) ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-x)) ℓ)) -
            (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of y) ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-y)) ℓ)))) =
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ((Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of x) ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-x)) ℓ)) -
            (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of y) ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (U_of (-y)) ℓ))) :=
      (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ hnorm_out_zero ℓ hnot).symm
    rw [hsub_norm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, _
        ≤ ∑ _ℓ ∈ regActiveCoarseLinks Nc Λ,
            (288 * ((d : ℝ) + 1) * C_norm *
              min ((a + a ^ 2) * ρ₀)
                (if 1 ≤ a then a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))
                 else (a + a ^ 2) * ρ₀) * Nxy) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hrew_4 : (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of x) ℓ) -
                Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-x)) ℓ)) -
              (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of y) ℓ) -
                Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-y)) ℓ)) =
              (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of x) ℓ) -
                Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of y) ℓ)) -
              (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-x)) ℓ) -
                Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-y)) ℓ)) := by ring
          rw [hrew_4]
          have hp1 := hnorm_pair_le ℓ hℓ hx hy (fun e ↦ (hX_props e).2.2.2.2.2.2.2)
          have hp2 := hnorm_pair_le ℓ hℓ (hneg_in hx) (hneg_in hy) (fun e ↦ by
            have hd_neg : (-x) - (-y) = -(x - y) := by abel
            rw [hd_neg, (hX_props e).2.1, frobNorm_neg]
            exact (hX_props e).2.2.2.2.2.2.2)
          have habs := abs_sub_le
            (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of x) ℓ) -
              Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of y) ℓ)) 0
            (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-x)) ℓ) -
              Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-y)) ℓ))
          rw [sub_zero, zero_sub, abs_neg] at habs
          linarith
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Combine Wilson + stapledLinkAct + log(stapledLinkNorm) <= 2 * ell_asym * Nxy
  have habs_tot :
      |((-wilsonAction4D (matrixPlaq L) β (U_of x) -
            -wilsonAction4D (matrixPlaq L) β (U_of (-x))) -
          (-wilsonAction4D (matrixPlaq L) β (U_of y) -
            -wilsonAction4D (matrixPlaq L) β (U_of (-y)))) +
        (∑ ℓ : Link4D Nc,
          ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
            (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ))))) +
        (∑ ℓ : Link4D Nc,
          ((Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of x) ℓ) -
              Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-x)) ℓ)) -
            (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of y) ℓ) -
              Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-y)) ℓ))))| ≤
      (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) *
          (β * (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m)) * Nxy +
        ((regActiveCoarseLinks Nc Λ).card : ℝ) *
          (a * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)) * Nxy +
        ((regActiveCoarseLinks Nc Λ).card : ℝ) *
          (288 * ((d : ℝ) + 1) * C_norm *
            min ((a + a ^ 2) * ρ₀)
              (if 1 ≤ a then a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))
               else (a + a ^ 2) * ρ₀)) * Nxy := by
    have h1 := abs_add_le
      (((-wilsonAction4D (matrixPlaq L) β (U_of x) -
            -wilsonAction4D (matrixPlaq L) β (U_of (-x))) -
          (-wilsonAction4D (matrixPlaq L) β (U_of y) -
            -wilsonAction4D (matrixPlaq L) β (U_of (-y)))) +
        ∑ ℓ : Link4D Nc,
          ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
            (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
              -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ)))))
      (∑ ℓ : Link4D Nc,
        ((Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of x) ℓ) -
            Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-x)) ℓ)) -
          (Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of y) ℓ) -
            Real.log (stapledLinkNorm H (matrixPlaq L) a (U_of (-y)) ℓ))))
    have h2 := abs_add_le
      ((-wilsonAction4D (matrixPlaq L) β (U_of x) -
          -wilsonAction4D (matrixPlaq L) β (U_of (-x))) -
        (-wilsonAction4D (matrixPlaq L) β (U_of y) -
          -wilsonAction4D (matrixPlaq L) β (U_of (-y))))
      (∑ ℓ : Link4D Nc,
        ((-stapledLinkAct (matrixPlaq L) a (U_of x) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-x)) ℓ (carrierOnto L (V ℓ))) -
          (-stapledLinkAct (matrixPlaq L) a (U_of y) ℓ (carrierOnto L (V ℓ)) -
            -stapledLinkAct (matrixPlaq L) a (U_of (-y)) ℓ (carrierOnto L (V ℓ)))))
    linarith
  refine habs_tot.trans ?_
  have ha_le_β : a ≤ β := by
    dsimp only [a]
    have : a_ker ≤ 1 := by assumption
    nlinarith [hβ]
  have hNv1 : (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) ≤ N_vol := by
    dsimp only [N_vol]; push_cast; linarith [show (0 : ℝ) ≤ (regActiveCoarseLinks Nc Λ).card from
      Nat.cast_nonneg _]
  have hNv2 : ((regActiveCoarseLinks Nc Λ).card : ℝ) ≤ N_vol := by
    dsimp only [N_vol]; push_cast
    have hc96 : (0 : ℝ) ≤ ((regCollarBlocks Nc 1 Λ).card : ℝ) * 96 :=
      mul_nonneg (Nat.cast_nonneg _) (by norm_num)
    linarith
  have hcoef_le :
      (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) *
          (β * (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m)) +
        ((regActiveCoarseLinks Nc Λ).card : ℝ) *
          (a * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)) +
        ((regActiveCoarseLinks Nc Λ).card : ℝ) *
          (288 * ((d : ℝ) + 1) * C_norm *
            min ((a + a ^ 2) * ρ₀)
              (if 1 ≤ a then a * ρ₀ + Real.sqrt (a * (1 + Real.log (1 + a)))
               else (a + a ^ 2) * ρ₀)) ≤
      2 * ℓ_asym := by
    dsimp only [ℓ_asym, C_slope, a]
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hNv_nn : 0 ≤ N_vol := Nat.cast_nonneg _
    have h1 : (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) *
          (β * (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m)) ≤
        N_vol * (288 * ((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m))) := by
      have hdC : Real.sqrt (d : ℝ) ≤ ((d : ℝ) + 1) * C_norm :=
        hd_sqrt_le.trans (le_mul_of_one_le_right (by positivity) hCn1)
      have h1C : (1 : ℝ) ≤ ((d : ℝ) + 1) * C_norm :=
        (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1).trans
          (le_mul_of_one_le_right (by positivity) hCn1)
      have hc : β * (24 * r_plaq + 288 * Real.sqrt (d : ℝ) * r_m) ≤
          288 * ((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m)) := by
        have p1 := mul_le_mul_of_nonneg_left h1C (mul_nonneg hβ.le hrplaq)
        have p2 := mul_le_mul_of_nonneg_left hdC (mul_nonneg hβ.le hrm_nn)
        have p3 : 0 ≤ ((d : ℝ) + 1) * C_norm * (β * r_align) := by positivity
        have p4 : 0 ≤ ((d : ℝ) + 1) * C_norm * (β * r_plaq) := by positivity
        ring_nf at p1 p2 p3 p4 ⊢
        linarith
      exact (mul_le_mul hNv1 hc (by positivity) hNv_nn)
    have h2 : ((regActiveCoarseLinks Nc Λ).card : ℝ) *
          ((a_ker * β) * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)) ≤
        N_vol * (1800 * ((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m))) := by
      have hdC : Real.sqrt (d : ℝ) ≤ ((d : ℝ) + 1) * C_norm :=
        hd_sqrt_le.trans (le_mul_of_one_le_right (by positivity) hCn1)
      have h1C : (1 : ℝ) ≤ ((d : ℝ) + 1) * C_norm :=
        (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1).trans
          (le_mul_of_one_le_right (by positivity) hCn1)
      have hc : (a_ker * β) * (60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m) ≤
          1800 * ((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m)) := by
        have ha_b : a_ker * β ≤ β := ha_le_β
        have q0 := mul_le_mul_of_nonneg_right ha_b
          (by positivity : 0 ≤ 60 * r_align + 1800 * Real.sqrt (d : ℝ) * r_m)
        have p1 := mul_le_mul_of_nonneg_left h1C (mul_nonneg hβ.le hralign)
        have p2 := mul_le_mul_of_nonneg_left hdC (mul_nonneg hβ.le hrm_nn)
        have p3 : 0 ≤ ((d : ℝ) + 1) * C_norm * (β * r_plaq) := by positivity
        have p4 : 0 ≤ ((d : ℝ) + 1) * C_norm * (β * r_align) := by positivity
        ring_nf at p1 p2 p3 p4 ⊢
        linarith
      exact (mul_le_mul hNv2 hc (by positivity) hNv_nn)
    have h3 : ((regActiveCoarseLinks Nc Λ).card : ℝ) *
          (288 * ((d : ℝ) + 1) * C_norm *
            min ((a_ker * β + (a_ker * β) ^ 2) * ρ₀)
              (if 1 ≤ a_ker * β then
                (a_ker * β) * ρ₀ + Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β)))
               else (a_ker * β + (a_ker * β) ^ 2) * ρ₀)) ≤
        N_vol * (288 * ((d : ℝ) + 1) * C_norm *
          min ((a_ker * β + (a_ker * β) ^ 2) * ρ₀)
            (if 1 ≤ a_ker * β then
              (a_ker * β) * ρ₀ + Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β)))
             else (a_ker * β + (a_ker * β) ^ 2) * ρ₀)) :=
      mul_le_mul_of_nonneg_right hNv2 (by positivity)
    have hCn_nn : 0 ≤ ((d : ℝ) + 1) * C_norm := by positivity
    have hβ_term_nn : 0 ≤ β * (r_plaq + r_align + r_m) := by positivity
    dsimp only [a] at hmin_nn
    set M_min := min ((a_ker * β + (a_ker * β) ^ 2) * ρ₀)
      (if 1 ≤ a_ker * β then
        (a_ker * β) * ρ₀ + Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β)))
       else (a_ker * β + (a_ker * β) ^ 2) * ρ₀)
    have q1 : 0 ≤ N_vol * (((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m))) :=
      mul_nonneg hNv_nn (mul_nonneg hCn_nn hβ_term_nn)
    have q2 : 0 ≤ N_vol * (((d : ℝ) + 1) * C_norm * M_min) :=
      mul_nonneg hNv_nn (mul_nonneg hCn_nn hmin_nn)
    have hrw_goal : 2 * (4096 * ((d : ℝ) + 1) * C_norm * N_vol *
          (β * (r_plaq + r_align + r_m) + M_min)) =
        8192 * (N_vol * (((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m)))) +
          8192 * (N_vol * (((d : ℝ) + 1) * C_norm * M_min)) := by ring
    have hrw1 : N_vol * (288 * ((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m))) =
        288 * (N_vol * (((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m)))) := by ring
    have hrw2 : N_vol * (1800 * ((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m))) =
        1800 * (N_vol * (((d : ℝ) + 1) * C_norm * (β * (r_plaq + r_align + r_m)))) := by ring
    have hrw3 : N_vol * (288 * ((d : ℝ) + 1) * C_norm * M_min) =
        288 * (N_vol * (((d : ℝ) + 1) * C_norm * M_min)) := by ring
    rw [hrw_goal]; rw [hrw1] at h1; rw [hrw2] at h2; rw [hrw3] at h3
    linarith
  have hm := mul_le_mul_of_nonneg_right hcoef_le hNxy_nn
  linarith

/-- **`RCPF1` (`haarJacobianChartSum_reg_bounds`).**
    Regional volume-localized bounds of `haarJacobianChartSum`: links outside `Λ` contribute `0`,
    and `haarJacobianChartSum` on `Λ` lies in `[-(49 * |Λ| * m * log 2), 0]`. -/
theorem haarJacobianChartSum_reg_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    -((49 * Λ.card * blockFibreLieDim L : ℕ) : ℝ) * Real.log 2 ≤
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x_Λ) ∧
      haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x_Λ) ≤ 0 := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  have hhalf_le1 : ((1 / 2 : ℝ) ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf_pos : 0 < ((1 / 2 : ℝ) ^ m) := pow_pos (by norm_num) m
  have hjac_le1 : ∀ X : lieTangent H hCl, haarExpJacobian X ≤ 1 := fun X ↦ by
    nlinarith [haarExpJacobian_sq_le_one X]
  have hterm_nonpos : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k))))) ≤ 0 := fun k ↦
    Real.log_nonpos (le_max_of_le_left hhalf_pos.le) (max_le hhalf_le1 (hjac_le1 _))
  have hterm_out_zero : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      fineBlock4D hNf ((nonTreeIndexEquiv Nc Nf).symm k).1.1 ∉ Λ →
      Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k))))) = 0 :=
    fun k hnot ↦ by
      have h0 : WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k) = 0 := by
        have hk_sym : k = nonTreeIndexEquiv Nc Nf ((nonTreeIndexEquiv Nc Nf).symm k) :=
          (Equiv.apply_symm_apply _ k).symm
        rw [hk_sym, coordBlockSlice_embedRegChartVec_out L hNf Λ x_Λ _ hnot]
        rfl
      rw [h0, map_zero, haarExpJacobian_zero, max_eq_right hhalf_le1, Real.log_one]
  have hterm_ge : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      -(m : ℝ) * Real.log 2 ≤
        Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k))))) := fun k ↦ by
    have h1 : Real.log ((1 / 2 : ℝ) ^ m) ≤ Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k))))) :=
      Real.log_le_log hhalf_pos (le_max_left _ _)
    have h2 : Real.log ((1 / 2 : ℝ) ^ m) = -(m : ℝ) * Real.log 2 := by
      rw [Real.log_pow, one_div, Real.log_inv]; ring
    linarith
  let S_in : Finset (Fin (Fintype.card (NonTreeLink4D Nc Nf))) :=
    Finset.univ.filter fun k ↦ fineBlock4D hNf ((nonTreeIndexEquiv Nc Nf).symm k).1.1 ∈ Λ
  have hcard_Sin : S_in.card = 49 * Λ.card := by
    rw [← card_nonTreeIn4D_eq_fortyNine_mul hNf Λ]
    let f_eq : NonTreeIn4D Nc Nf hNf Λ ≃ {k // k ∈ S_in} :=
      { toFun := fun u ↦ ⟨nonTreeIndexEquiv Nc Nf u.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact u.2⟩⟩
        invFun := fun k ↦ ⟨(nonTreeIndexEquiv Nc Nf).symm k.1, (Finset.mem_filter.mp k.2).2⟩
        left_inv := fun u ↦ Subtype.ext (Equiv.symm_apply_apply _ u.1)
        right_inv := fun k ↦ Subtype.ext (Equiv.apply_symm_apply _ k.1) }
    simpa only [Fintype.card_coe] using (Fintype.card_congr f_eq).symm
  have hsum_eq : haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x_Λ) =
      ∑ k ∈ S_in, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k))))) := by
    unfold haarJacobianChartSum
    refine (Finset.sum_subset (Finset.subset_univ S_in) fun k _ hk ↦ ?_).symm
    exact hterm_out_zero k fun hmem ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩)
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]
    calc -((49 * Λ.card * m : ℕ) : ℝ) * Real.log 2
        = ∑ _k ∈ S_in, (-(m : ℝ) * Real.log 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Sin]; push_cast; ring
      _ ≤ ∑ k ∈ S_in, Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl
              (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) k))))) :=
          Finset.sum_le_sum fun k _ ↦ hterm_ge k
  · unfold haarJacobianChartSum
    exact Finset.sum_nonpos fun k _ ↦ hterm_nonpos k

private lemma unitary_mul_diff_frobNorm_le_rcpf {d : ℕ}
    (A₁ A₂ B₁ B₂ : unitaryGroup (Fin d) ℂ) :
    frobNorm ((A₁ * B₁).1 - (A₂ * B₂).1) ≤ frobNorm (A₁.1 - A₂.1) + frobNorm (B₁.1 - B₂.1) := by
  have hid : (A₁ * B₁).1 - (A₂ * B₂).1 = (A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1) := by
    change A₁.1 * B₁.1 - A₂.1 * B₂.1 = _; noncomm_ring
  have htr : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, frobNorm (X + Y) ≤ frobNorm X + frobNorm Y :=
    fun X Y ↦ by
      have hcs := abs_frobInner_le_mul_rcse X Y
      have hsq : frobNorm (X + Y) ^ 2 ≤ (frobNorm X + frobNorm Y) ^ 2 := by
        rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
          frobInner_add_right, frobInner_symm Y X, frobInner_self_eq_frobNorm_sq,
          frobInner_self_eq_frobNorm_sq]
        linarith [(abs_le.mp hcs).2]
      exact (abs_le_of_sq_le_sq' hsq (add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y))).2
  have hmul_r : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (U : unitaryGroup (Fin d) ℂ),
      frobNorm (X * U.1) = frobNorm X := frobNorm_unitary_mul_right
  have hmul_l : ∀ (U : unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (U.1 * X) = frobNorm X := frobNorm_unitary_mul_left
  rw [hid]
  exact (htr _ _).trans (by rw [hmul_r, hmul_l])

private lemma regChart_plaq_and_stapled_perturb_le_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {r_sf : ℝ} (hrsf_nn : 0 ≤ r_sf)
    (hrm_16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (V_bg : Link4D Nf → carrierRange L)
    {x y : Fin (regBlockFibreDim L hNf Λ) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (-r_sf) r_sf)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) :
    let U_x := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)
    let U_y := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)
    let Nxy := Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2)
    (∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 ∉ Λ → U_x e = U_y e) ∧
      frobNorm ((U_x e).1.1 - (U_y e).1.1) ≤ 2 * Nxy ∧
      frobNorm (((U_x e)⁻¹).1.1 - ((U_y e)⁻¹).1.1) ≤ 2 * Nxy) ∧
    (∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D U_x p).1.1 - (plaquetteHolonomy4D U_y p).1.1) ≤ 8 * Nxy) ∧
    (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      frobNorm ((stapledPathHolonomy U_x ℓ η σ).1.1 -
        (stapledPathHolonomy U_y ℓ η σ).1.1) ≤ 20 * Nxy ∧
      frobNorm (((stapledPathHolonomy U_x ℓ η σ)⁻¹).1.1 -
        ((stapledPathHolonomy U_y ℓ η σ)⁻¹).1.1) ≤ 20 * Nxy) := by
  intro U_x U_y Nxy
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let d := L.repDim
  let m := blockFibreLieDim L
  have hNxy_nn : 0 ≤ Nxy := Real.sqrt_nonneg _
  set r_m := Real.sqrt (m : ℝ) * r_sf
  have hrm_nn : 0 ≤ r_m := mul_nonneg (Real.sqrt_nonneg _) hrsf_nn
  have hrm_8 : r_m ≤ 1 / 8 := hrm_16.trans (by norm_num)
  let X_of : Link4D Nf → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun e v ↦ blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ v) e
  have hfn_ct : ∀ M : Matrix (Fin d) (Fin d) ℂ, frobNorm Mᴴ = frobNorm M := fun M ↦ by
    have hsq : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner; rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    nlinarith [frobNorm_nonneg Mᴴ, frobNorm_nonneg M]
  have hinv_diff_eq : ∀ (A B : H), frobNorm ((A⁻¹).1.1 - (B⁻¹).1.1) = frobNorm (A.1.1 - B.1.1) :=
    fun A B ↦ by
      have hA : (A⁻¹ : H).1.1 = A.1.1ᴴ := rfl
      have hB : (B⁻¹ : H).1.1 = B.1.1ᴴ := rfl
      rw [hA, hB, ← Matrix.conjTranspose_sub, hfn_ct]
  have hlink : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 ∉ Λ → U_x e = U_y e) ∧
      frobNorm ((U_x e).1.1 - (U_y e).1.1) ≤ 2 * Nxy ∧
      frobNorm (((U_x e)⁻¹).1.1 - ((U_y e)⁻¹).1.1) ≤ 2 * Nxy := fun e ↦ by
    have hout : fineBlock4D hNf e.1 ∉ Λ → U_x e = U_y e := fun hnot ↦ by
      dsimp only [U_x, U_y]
      rw [((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg x e hnot).2,
        ((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y e hnot).2]
    have hX_lin : ∀ u₁ u₂ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        X_of e (u₁ - u₂) = X_of e u₁ - X_of e u₂ := fun u₁ u₂ ↦ by
      have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by
        funext i; change u₁ i - u₂ i = u₁ i + -1 * u₂ i; ring
      dsimp only [X_of, blockFibreLieField]
      have hemb : embedRegChartVec L hNf Λ (u₁ - u₂) =
          embedRegChartVec L hNf Λ u₁ + (-1 : ℝ) • embedRegChartVec L hNf Λ u₂ := by
        rw [hsub, (embedRegChartVec_laws L hNf Λ).2.1, (embedRegChartVec_laws L hNf Λ).2.2.1]
      have hsl : blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ (u₁ - u₂)) e =
          blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ u₁) e -
            blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ u₂) e := by
        rw [hemb]; ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · simp only [rcse_dite_pos he, PiLp.sub_apply]
          unfold coordBlockSlice
          change (embedRegChartVec L hNf Λ u₁ _ + (-1 : ℝ) * embedRegChartVec L hNf Λ u₂ _) =
            embedRegChartVec L hNf Λ u₁ _ - embedRegChartVec L hNf Λ u₂ _
          ring
        · simp [rcse_dite_neg he]
      rw [hsl, map_sub]; rfl
    have hX_0 : X_of e 0 = 0 := by
      have h := hX_lin 0 0; rw [sub_self, sub_self] at h; exact h
    have hX_b : ∀ {v}, (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) → frobNorm (X_of e v) ≤ r_m :=
      fun {v} hv ↦ by
        dsimp only [X_of, blockFibreLieField]
        rw [frobNorm_chartToLie]
        unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [rcse_dite_pos he]
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ v)
              (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))‖ ^ 2 ≤ r_m ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            have heb := (embedRegChartVec_laws L hNf Λ).2.2.2.1 hrsf_nn v hv
            calc ∑ r : Fin m, (coordBlockSlice (embedRegChartVec L hNf Λ v)
                  (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r) ^ 2
                ≤ ∑ _r : Fin m, r_sf ^ 2 := Finset.sum_le_sum fun r _ ↦ by
                  unfold coordBlockSlice
                  exact (sq_abs _).symm.trans_le
                    (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (heb _)) 2)
              _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          exact (abs_le_of_sq_le_sq' hsq hrm_nn).2
        · rw [rcse_dite_neg he, norm_zero]; exact hrm_nn
    have hX_diff : frobNorm (X_of e (x - y)) ≤ Nxy := by
      dsimp only [X_of, blockFibreLieField]
      rw [frobNorm_chartToLie]
      unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [rcse_dite_pos he]
        refine Real.le_sqrt_of_sq_le ?_
        have hsum_xy : (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2) =
            ∑ idx : Fin (blockFibreDim L Nc Nf), (embedRegChartVec L hNf Λ (x - y) idx) ^ 2 := by
          rw [(embedRegChartVec_laws L hNf Λ).2.2.2.2.1 (x - y)]
          rfl
        rw [EuclideanSpace.real_norm_sq_eq, hsum_xy]
        let k0 := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
        let f_in : Fin m → Fin (blockFibreDim L Nc Nf) :=
          fun r ↦ ⟨k0.1 * m + r.1, by nlinarith [k0.2, r.2]⟩
        have hinj : Function.Injective f_in := fun r₁ r₂ h ↦
          Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp h))
        calc ∑ r : Fin m, (embedRegChartVec L hNf Λ (x - y) (f_in r)) ^ 2
            = ∑ idx ∈ Finset.univ.image f_in, (embedRegChartVec L hNf Λ (x - y) idx) ^ 2 :=
              (Finset.sum_image (f := fun idx ↦ (embedRegChartVec L hNf Λ (x - y) idx) ^ 2)
                  fun r₁ _ r₂ _ h ↦ hinj h).symm
          _ ≤ ∑ idx : Fin (blockFibreDim L Nc Nf), (embedRegChartVec L hNf Λ (x - y) idx) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      · rw [rcse_dite_neg he, norm_zero]; exact hNxy_nn
    have hch := unitaryExpChain_lip_and_lin_le [((V_bg e).1, X_of e)] 1 hrm_nn hrm_8
      (by intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hX_0)
      (by intro p hp u₁ u₂; rw [List.mem_singleton] at hp; subst hp; exact hX_lin u₁ u₂)
      (by intro p hp v; rw [List.mem_singleton] at hp; subst hp
          exact (chartToLie H hCl
            (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v) e)).2.1)
      x y (by intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hX_b hx)
      (by intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hX_b hy)
    have h1 := hch.2.1
    have hp_x : unitaryExpChainProd [((V_bg e).1, X_of e)] 1 x = (U_x e).1.1 := by
      dsimp [unitaryExpChainProd, U_x, blockFibreGroupField, X_of, blockFibreLieField]
      exact Matrix.mul_one _
    have hp_y : unitaryExpChainProd [((V_bg e).1, X_of e)] 1 y = (U_y e).1.1 := by
      dsimp [unitaryExpChainProd, U_y, blockFibreGroupField, X_of, blockFibreLieField]
      exact Matrix.mul_one _
    rw [hp_x, hp_y] at h1
    dsimp [List.map, List.sum] at h1
    have hl1 : frobNorm ((U_x e).1.1 - (U_y e).1.1) ≤ 2 * Nxy := by linarith
    exact ⟨hout, hl1, by rw [hinv_diff_eq]; exact hl1⟩
  have hplaq : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D U_x p).1.1 - (plaquetteHolonomy4D U_y p).1.1) ≤ 8 * Nxy :=
    fun p ↦ by
      let e1 := (p.1, p.2.1.1)
      let e2 := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      let e3 := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      let e4 := (p.1, p.2.1.2)
      unfold plaquetteHolonomy4D; dsimp only
      have m1 : frobNorm ((U_x e1 * U_x e2).1.1 - (U_y e1 * U_y e2).1.1) ≤
          frobNorm ((U_x e1).1.1 - (U_y e1).1.1) + frobNorm ((U_x e2).1.1 - (U_y e2).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf (U_x e1).1 (U_y e1).1 (U_x e2).1 (U_y e2).1
      have m2 : frobNorm (((U_x e1 * U_x e2) * (U_x e3)⁻¹).1.1 -
            ((U_y e1 * U_y e2) * (U_y e3)⁻¹).1.1) ≤
          frobNorm ((U_x e1 * U_x e2).1.1 - (U_y e1 * U_y e2).1.1) +
            frobNorm (((U_x e3)⁻¹).1.1 - ((U_y e3)⁻¹).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf ((U_x e1 * U_x e2).1) ((U_y e1 * U_y e2).1)
          ((U_x e3)⁻¹).1 ((U_y e3)⁻¹).1
      have m3 : frobNorm ((((U_x e1 * U_x e2) * (U_x e3)⁻¹) * (U_x e4)⁻¹).1.1 -
            (((U_y e1 * U_y e2) * (U_y e3)⁻¹) * (U_y e4)⁻¹).1.1) ≤
          frobNorm (((U_x e1 * U_x e2) * (U_x e3)⁻¹).1.1 -
            ((U_y e1 * U_y e2) * (U_y e3)⁻¹).1.1) +
            frobNorm (((U_x e4)⁻¹).1.1 - ((U_y e4)⁻¹).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf
          (((U_x e1 * U_x e2) * (U_x e3)⁻¹).1) (((U_y e1 * U_y e2) * (U_y e3)⁻¹).1)
          ((U_x e4)⁻¹).1 ((U_y e4)⁻¹).1
      linarith [(hlink e1).2.1, (hlink e2).2.1, (hlink e3).2.2, (hlink e4).2.2]
  have hcond : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
      frobNorm ((condStepHol U_x z μ b).1.1 - (condStepHol U_y z μ b).1.1) ≤ 2 * Nxy :=
    fun z μ b ↦ by
      cases b
      · simp [condStepHol, hNxy_nn]
      · exact (hlink (z, μ)).2.1
  have hstap : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      frobNorm ((stapledPathHolonomy U_x ℓ η σ).1.1 -
        (stapledPathHolonomy U_y ℓ η σ).1.1) ≤ 20 * Nxy ∧
      frobNorm (((stapledPathHolonomy U_x ℓ η σ)⁻¹).1.1 -
        ((stapledPathHolonomy U_y ℓ η σ)⁻¹).1.1) ≤ 20 * Nxy := fun ℓ η σ ↦ by
    have hfwd : ∀ s0 : Site4D Nf,
        frobNorm ((fwdTransPath U_x s0 η σ).1.1 - (fwdTransPath U_y s0 η σ).1.1) ≤ 8 * Nxy :=
      fun s0 ↦ by
        set s1 := condStepSite s0 (σ 0) (η (σ 0))
        set s2 := condStepSite s1 (σ 1) (η (σ 1))
        set s3 := condStepSite s2 (σ 2) (η (σ 2))
        unfold fwdTransPath; dsimp only
        set c0x := condStepHol U_x s0 (σ 0) (η (σ 0))
        set c0y := condStepHol U_y s0 (σ 0) (η (σ 0))
        set c1x := condStepHol U_x s1 (σ 1) (η (σ 1))
        set c1y := condStepHol U_y s1 (σ 1) (η (σ 1))
        set c2x := condStepHol U_x s2 (σ 2) (η (σ 2))
        set c2y := condStepHol U_y s2 (σ 2) (η (σ 2))
        set c3x := condStepHol U_x s3 (σ 3) (η (σ 3))
        set c3y := condStepHol U_y s3 (σ 3) (η (σ 3))
        have m1 : frobNorm ((c0x * c1x).1.1 - (c0y * c1y).1.1) ≤
            frobNorm (c0x.1.1 - c0y.1.1) + frobNorm (c1x.1.1 - c1y.1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf c0x.1 c0y.1 c1x.1 c1y.1
        have m2 : frobNorm (((c0x * c1x) * c2x).1.1 - ((c0y * c1y) * c2y).1.1) ≤
            frobNorm ((c0x * c1x).1.1 - (c0y * c1y).1.1) + frobNorm (c2x.1.1 - c2y.1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf (c0x * c1x).1 (c0y * c1y).1 c2x.1 c2y.1
        have m3 : frobNorm ((((c0x * c1x) * c2x) * c3x).1.1 -
              (((c0y * c1y) * c2y) * c3y).1.1) ≤
            frobNorm (((c0x * c1x) * c2x).1.1 - ((c0y * c1y) * c2y).1.1) +
              frobNorm (c3x.1.1 - c3y.1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf ((c0x * c1x) * c2x).1 ((c0y * c1y) * c2y).1
            c3x.1 c3y.1
        linarith [hcond s0 (σ 0) (η (σ 0)), hcond s1 (σ 1) (η (σ 1)),
          hcond s2 (σ 2) (η (σ 2)), hcond s3 (σ 3) (η (σ 3))]
    have hlts : ∀ s : Site4D Nf,
        frobNorm ((longTwoStep U_x s ℓ.2).1.1 - (longTwoStep U_y s ℓ.2).1.1) ≤ 4 * Nxy :=
      fun s ↦ by
        unfold longTwoStep
        have m1 : frobNorm ((U_x (s, ℓ.2) * U_x (shiftSite4D s ℓ.2, ℓ.2)).1.1 -
              (U_y (s, ℓ.2) * U_y (shiftSite4D s ℓ.2, ℓ.2)).1.1) ≤
            frobNorm ((U_x (s, ℓ.2)).1.1 - (U_y (s, ℓ.2)).1.1) +
              frobNorm ((U_x (shiftSite4D s ℓ.2, ℓ.2)).1.1 -
                (U_y (shiftSite4D s ℓ.2, ℓ.2)).1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf (U_x (s, ℓ.2)).1 (U_y (s, ℓ.2)).1
            (U_x (shiftSite4D s ℓ.2, ℓ.2)).1 (U_y (shiftSite4D s ℓ.2, ℓ.2)).1
        linarith [(hlink (s, ℓ.2)).2.1, (hlink (shiftSite4D s ℓ.2, ℓ.2)).2.1]
    have hsp : frobNorm ((stapledPathHolonomy U_x ℓ η σ).1.1 -
        (stapledPathHolonomy U_y ℓ η σ).1.1) ≤ 20 * Nxy := by
      unfold stapledPathHolonomy
      set f1x := fwdTransPath U_x (dblSite4D (Nf := Nf) ℓ.1) η σ
      set f1y := fwdTransPath U_y (dblSite4D (Nf := Nf) ℓ.1) η σ
      set lx := longTwoStep U_x (blockSite4D ℓ.1 η) ℓ.2
      set ly := longTwoStep U_y (blockSite4D ℓ.1 η) ℓ.2
      set f2x := fwdTransPath U_x (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ
      set f2y := fwdTransPath U_y (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ
      have m1 : frobNorm ((f1x * lx).1.1 - (f1y * ly).1.1) ≤
          frobNorm (f1x.1.1 - f1y.1.1) + frobNorm (lx.1.1 - ly.1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf f1x.1 f1y.1 lx.1 ly.1
      have m2 : frobNorm (((f1x * lx) * f2x⁻¹).1.1 - ((f1y * ly) * f2y⁻¹).1.1) ≤
          frobNorm ((f1x * lx).1.1 - (f1y * ly).1.1) + frobNorm ((f2x⁻¹).1.1 - (f2y⁻¹).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf ((f1x * lx).1) ((f1y * ly).1)
          (f2x⁻¹).1 (f2y⁻¹).1
      have hf2_inv : frobNorm ((f2x⁻¹).1.1 - (f2y⁻¹).1.1) = frobNorm (f2x.1.1 - f2y.1.1) :=
        hinv_diff_eq f2x f2y
      linarith [hfwd (dblSite4D (Nf := Nf) ℓ.1),
        hlts (blockSite4D ℓ.1 η),
        hfwd (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)), hf2_inv]
    exact ⟨hsp, by rw [hinv_diff_eq]; exact hsp⟩
  exact ⟨hlink, hplaq, hstap⟩

/-- **`RCPF1` (`regStapledChartNegLogDensity_action_lip_and_jac_osc_le`).**
    Global action-Lipschitz plus Haar-Jacobian oscillation bound for
    `regStapledChartNegLogDensity` on `[-r_sf, r_sf]^{D_Λ}` (`0 ≤ r_sf`,
    `√m * r_sf ≤ 1 / 16`). -/
theorem regStapledChartNegLogDensity_action_lip_and_jac_osc_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {a_ker β r_sf : ℝ}
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (ha_nn : 0 ≤ a_ker) (ha_le1 : a_ker ≤ 1)
    (hβ_nn : 0 ≤ β) (hrsf_nn : 0 ≤ r_sf)
    (hrm_16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16) :
    let H_reg := regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V
    let N_vol := (((regCollarBlocks Nc 1 Λ).card * 96 +
      (regActiveCoarseLinks Nc Λ).card : ℕ) : ℝ)
    let L_act := 64 * Real.sqrt (L.repDim : ℝ) * N_vol * β
    let C_jac := ((49 * Λ.card * blockFibreLieDim L : ℕ) : ℝ) * Real.log 2
    0 ≤ L_act ∧ 0 ≤ C_jac ∧
    ∀ x y : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ j, x j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
      |H_reg x - H_reg y| ≤
        L_act * Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2) + C_jac := by
  intro H_reg N_vol L_act C_jac
  let H := carrierRange L
  let d := L.repDim
  set a := a_ker * β
  have ha_nonneg : 0 ≤ a := mul_nonneg ha_nn hβ_nn
  have ha_le_β : a ≤ β := by dsimp [a]; nlinarith
  have hL_nn : 0 ≤ L_act := by dsimp [L_act]; positivity
  have hCj_nn : 0 ≤ C_jac :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  refine ⟨hL_nn, hCj_nn, fun x y hx hy ↦ ?_⟩
  set Nxy := Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (x j - y j) ^ 2)
  have hNxy_nn : 0 ≤ Nxy := Real.sqrt_nonneg _
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
  let U_x := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x)
  let U_y := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)
  obtain ⟨hlink, hplaq, hstap⟩ :=
    regChart_plaq_and_stapled_perturb_le_rcpf L hNf Λ hrsf_nn hrm_16 V_bg hx hy
  let S_col : Finset (Plaquette4D Nf) :=
    Finset.univ.filter fun p : Plaquette4D Nf ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ
  have hcard_S : (S_col.card : ℝ) ≤ (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) := by
    have hfib : S_col ⊆ (regCollarBlocks Nc 1 Λ).biUnion (blockPlaqFinset hNf) := fun p hp ↦
      Finset.mem_biUnion.mpr ⟨fineBlock4D hNf p.1, (Finset.mem_filter.mp hp).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
    have hbp96 : ∀ z : Site4D Nc, (blockPlaqFinset hNf z).card ≤ 96 := fun z ↦ by
      let f_p : (Fin 4 → Bool) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2} → Plaquette4D Nf :=
        fun q ↦ (blockSite4D (Nf := Nf) z q.1, q.2)
      have hsub_p : blockPlaqFinset hNf z ⊆ Finset.univ.image f_p := fun p hp ↦ by
        have hz : ((blockSiteEquiv hNf).symm p.1).1 = z := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm p.1).2, p.2), Finset.mem_univ _,
          Prod.ext ?_ rfl⟩
        change blockSite4D (Nf := Nf) z ((blockSiteEquiv hNf).symm p.1).2 = p.1
        rw [← hz]; exact (blockSiteEquiv hNf).apply_symm_apply p.1
      have hc96 : Fintype.card ((Fin 4 → Bool) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) = 96 := by
        decide
      exact (Finset.card_le_card hsub_p).trans (Finset.card_image_le.trans (by simp [hc96]))
    exact_mod_cast (Finset.card_le_card hfib).trans (Finset.card_biUnion_le.trans (by
      calc ∑ z ∈ regCollarBlocks Nc 1 Λ, (blockPlaqFinset hNf z).card
          ≤ ∑ _z ∈ regCollarBlocks Nc 1 Λ, 96 := Finset.sum_le_sum fun z _ ↦ hbp96 z
        _ = (regCollarBlocks Nc 1 Λ).card * 96 := by simp))
  have hwilson : |(-wilsonAction4D (matrixPlaq L) β U_x) -
        (-wilsonAction4D (matrixPlaq L) β U_y)| ≤
      8 * Real.sqrt (d : ℝ) * (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) * β * Nxy := by
    have hout_p : ∀ p : Plaquette4D Nf, p ∉ S_col →
        matrixPlaq L (plaquetteHolonomy4D U_x p) -
          matrixPlaq L (plaquetteHolonomy4D U_y p) = 0 := fun p hp ↦ by
      have hnot_col : fineBlock4D hNf p.1 ∉ regCollarBlocks Nc 1 Λ := fun hc ↦
        hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
      have h4 : ∀ y' ∈ ({p.1, shiftSite4D p.1 p.2.1.1, shiftSite4D p.1 p.2.1.2} :
          Finset (Site4D Nf)), fineBlock4D hNf y' ∉ Λ := fun y' hy' hin ↦ by
        apply hnot_col
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf y', hin, ?_⟩
        have hfine : siteInfDist p.1 y' ≤ 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · simp [siteInfDist_self]
          · exact siteInfDist_shiftSite4D_le_one p.1 p.2.1.1
          · exact siteInfDist_shiftSite4D_le_one p.1 p.2.1.2
        have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf p.1 y'
        omega
      unfold plaquetteHolonomy4D; dsimp only [U_x, U_y]
      rw [(hlink (p.1, p.2.1.1)).1 (h4 p.1 (by simp)),
        (hlink (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 (h4 _ (by simp)),
        (hlink (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 (h4 _ (by simp)),
        (hlink (p.1, p.2.1.2)).1 (h4 p.1 (by simp)), sub_self]
    have hin_p : ∀ p : Plaquette4D Nf,
        |matrixPlaq L (plaquetteHolonomy4D U_x p) -
          matrixPlaq L (plaquetteHolonomy4D U_y p)| ≤ 8 * Real.sqrt (d : ℝ) * Nxy := fun p ↦ by
      have htr : matrixPlaq L (plaquetteHolonomy4D U_x p) -
          matrixPlaq L (plaquetteHolonomy4D U_y p) =
          (Matrix.trace ((plaquetteHolonomy4D U_x p).1.1 -
            (plaquetteHolonomy4D U_y p).1.1)).re := by
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        rw [← Complex.sub_re, ← Matrix.trace_sub]
      rw [htr]
      exact (abs_re_trace_le_sqrt_mul_frobNorm_rcse _).trans
        (mul_le_mul_of_nonneg_left (hplaq p) (Real.sqrt_nonneg _)) |> fun h ↦ by linarith
    unfold wilsonAction4D
    have hrew : - (β * ∑ p, matrixPlaq L (plaquetteHolonomy4D U_x p)) -
        - (β * ∑ p, matrixPlaq L (plaquetteHolonomy4D U_y p)) =
        -β * ∑ p ∈ S_col, (matrixPlaq L (plaquetteHolonomy4D U_x p) -
          matrixPlaq L (plaquetteHolonomy4D U_y p)) := by
      have hsub := (Finset.sum_subset (Finset.subset_univ S_col) fun p _ hp ↦ hout_p p hp).symm
      rw [← hsub, Finset.sum_sub_distrib]; ring
    rw [hrew, abs_mul, abs_neg, abs_of_nonneg hβ_nn]
    have hs := (Finset.abs_sum_le_sum_abs _ S_col).trans (Finset.sum_le_sum fun p _ ↦ hin_p p)
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hm1 := mul_le_mul_of_nonneg_left hs hβ_nn
    have hm2 := mul_le_mul_of_nonneg_right hcard_S
      (by positivity : 0 ≤ 8 * Real.sqrt (d : ℝ) * Nxy)
    nlinarith
  have hact_diff_w : ∀ (ℓ : Link4D Nc) (w : H),
      |stapledLinkAct (matrixPlaq L) a U_x ℓ w - stapledLinkAct (matrixPlaq L) a U_y ℓ w| ≤
        20 * Real.sqrt (d : ℝ) * a * Nxy := fun ℓ w ↦ by
    have hcard192 : ((faceOffsets4D ℓ.2).card : ℝ) * (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) =
        192 := by
      have h8 : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
      have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      rw [h8, h24]; norm_num
    rw [stapledLinkAct_def, stapledLinkAct_def]
    have hrew : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w)) -
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w)) =
        (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (matrixPlaq L ((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w) -
            matrixPlaq L ((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w)) := by
      simp only [Finset.sum_sub_distrib]; ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 192)]
    have hterm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        |matrixPlaq L ((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w) -
          matrixPlaq L ((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w)| ≤
          20 * Real.sqrt (d : ℝ) * Nxy := fun η _ σ ↦ by
      have htr : matrixPlaq L ((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w) -
          matrixPlaq L ((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w) =
          (Matrix.trace ((((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w).1.1) -
            (((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w).1.1))).re := by
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        rw [← Complex.sub_re, ← Matrix.trace_sub]
      rw [htr]
      have hfn : frobNorm ((((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w).1.1) -
            (((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w).1.1)) ≤
          frobNorm (((stapledPathHolonomy U_x ℓ η σ)⁻¹).1.1 -
            ((stapledPathHolonomy U_y ℓ η σ)⁻¹).1.1) + frobNorm (w.1.1 - w.1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf ((stapledPathHolonomy U_x ℓ η σ)⁻¹).1
          ((stapledPathHolonomy U_y ℓ η σ)⁻¹).1 w.1 w.1
      rw [sub_self, frobNorm_zero, add_zero] at hfn
      have h1 := (abs_re_trace_le_sqrt_mul_frobNorm_rcse
        ((((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w).1.1) -
          (((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w).1.1))).trans
        (mul_le_mul_of_nonneg_left (hfn.trans (hstap ℓ η σ).2) (Real.sqrt_nonneg _))
      dsimp only [d, Nxy] at h1 ⊢
      linarith
    have hs : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (matrixPlaq L ((stapledPathHolonomy U_x ℓ η σ)⁻¹ * w) -
            matrixPlaq L ((stapledPathHolonomy U_y ℓ η σ)⁻¹ * w))| ≤
        192 * (20 * Real.sqrt (d : ℝ) * Nxy) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun η hη ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ ↦ hterm η hη σ)).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard192]
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ a / 192)]
  have hker_diff : |(-Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_x
          (fun ℓ ↦ carrierOnto L (V ℓ)))) -
        (-Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_y
          (fun ℓ ↦ carrierOnto L (V ℓ))))| ≤
      40 * Real.sqrt (d : ℝ) * ((regActiveCoarseLinks Nc Λ).card : ℝ) * β * Nxy := by
    have hlog_ker : ∀ U_v : Link4D Nf → H,
        -Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_v
            (fun ℓ ↦ carrierOnto L (V ℓ))) =
          ∑ ℓ : Link4D Nc, (-stapledLinkAct (matrixPlaq L) a U_v ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_v ℓ)) :=
      fun U_v ↦ by
        unfold stapledBlockKer
        rw [Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos H (continuous_matrixPlaq L) a U_v ℓ
          (carrierOnto L (V ℓ))).ne', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne'
          (stapledLinkNorm_pos H (continuous_matrixPlaq L) a U_v ℓ).ne', Real.log_exp]; ring
    rw [hlog_ker U_x, hlog_ker U_y, ← Finset.sum_sub_distrib]
    have hout_l : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
        (-stapledLinkAct (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_x ℓ)) -
          (-stapledLinkAct (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_y ℓ)) = 0 :=
      fun ℓ hnot ↦ by
        have hnot1 : ℓ.1 ∉ Λ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
        have hnot2 : shiftSite4D ℓ.1 ℓ.2 ∉ Λ :=
          fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
        have hc := stapledLinkKer_congr_pair H hNf (matrixPlaq L) a ℓ (fun e he ↦
          (hlink e).1 (by rcases he with h1 | h2 <;> [rw [h1]; rw [h2]] <;> assumption))
          (carrierOnto L (V ℓ))
        rw [hc.1, hc.2.1, sub_self]
    have hsub := (Finset.sum_subset (Finset.subset_univ (regActiveCoarseLinks Nc Λ))
      fun ℓ _ hnot ↦ hout_l ℓ hnot).symm
    rw [hsub]
    have hin_l : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
        |(-stapledLinkAct (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_x ℓ)) -
          (-stapledLinkAct (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_y ℓ))| ≤
          40 * Real.sqrt (d : ℝ) * β * Nxy := fun ℓ _ ↦ by
      have hn : |Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_x ℓ) -
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_y ℓ)| ≤
          20 * Real.sqrt (d : ℝ) * a * Nxy := by
        unfold stapledLinkNorm
        have hcont_w : ∀ U_v : Link4D Nf → H,
            Continuous (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a U_v ℓ w)) :=
          fun U_v ↦ by
            have hact : Continuous (fun w : H ↦ stapledLinkAct (matrixPlaq L) a U_v ℓ w) := by
              have hfn : (fun w : H ↦ stapledLinkAct (matrixPlaq L) a U_v ℓ w) =
                  fun w : H ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                    matrixPlaq L ((stapledPathHolonomy U_v ℓ η σ)⁻¹ * w) :=
                funext fun _ ↦ stapledLinkAct_def _ _ _ _ _
              rw [hfn]
              exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
                continuous_finsetSum _ fun σ _ ↦
                  (continuous_matrixPlaq L).comp (continuous_const.mul continuous_id))
            exact Real.continuous_exp.comp hact
        refine log_ratio_le_of_pointwise_rcse (probHaar H) (by positivity)
          (hcont_w U_x) (hcont_w U_y) (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
          (fun w ↦ ?_)
        rw [Real.log_exp, Real.log_exp]
        exact hact_diff_w ℓ w
      have ha1 := hact_diff_w ℓ (carrierOnto L (V ℓ))
      have hrew : (-stapledLinkAct (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (matrixPlaq L) a U_x ℓ)) -
          (-stapledLinkAct (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ)) +
            Real.log (stapledLinkNorm H (matrixPlaq L) a U_y ℓ)) =
          -(stapledLinkAct (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)) -
              stapledLinkAct (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ))) +
            (Real.log (stapledLinkNorm H (matrixPlaq L) a U_x ℓ) -
              Real.log (stapledLinkNorm H (matrixPlaq L) a U_y ℓ)) := by ring
      rw [hrew]
      have habs := abs_add_le
        (-(stapledLinkAct (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)) -
            stapledLinkAct (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ))))
        (Real.log (stapledLinkNorm H (matrixPlaq L) a U_x ℓ) -
          Real.log (stapledLinkNorm H (matrixPlaq L) a U_y ℓ))
      rw [abs_neg] at habs
      have haN : 20 * Real.sqrt (d : ℝ) * a * Nxy ≤ 20 * Real.sqrt (d : ℝ) * β * Nxy :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_le_β (by positivity)) hNxy_nn
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, _
        ≤ ∑ _ℓ ∈ regActiveCoarseLinks Nc Λ, (40 * Real.sqrt (d : ℝ) * β * Nxy) :=
          Finset.sum_le_sum hin_l
      _ = 40 * Real.sqrt (d : ℝ) * ((regActiveCoarseLinks Nc Λ).card : ℝ) * β * Nxy := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hjac_x := haarJacobianChartSum_reg_bounds L hNf Λ x
  have hjac_y := haarJacobianChartSum_reg_bounds L hNf Λ y
  have hjac_diff : |haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x) -
      haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ y)| ≤ C_jac := by
    rw [abs_le]; dsimp [C_jac]; constructor <;> linarith [hjac_x.1, hjac_x.2, hjac_y.1, hjac_y.2]
  have hH_eq : H_reg x - H_reg y =
      ((-wilsonAction4D (matrixPlaq L) β U_x) - (-wilsonAction4D (matrixPlaq L) β U_y)) +
      ((-Real.log (stapledBlockKer H (matrixPlaq L) a U_x (fun ℓ ↦ carrierOnto L (V ℓ)))) -
        (-Real.log (stapledBlockKer H (matrixPlaq L) a U_y (fun ℓ ↦ carrierOnto L (V ℓ))))) -
      (haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x) -
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ y)) := by
    dsimp [H_reg, regStapledChartNegLogDensity, stapledChartNegLogDensity, U_x, U_y]
    change (-wilsonAction4D (matrixPlaq L) β U_x -
          Real.log (stapledBlockKer H (matrixPlaq L) a U_x (fun ℓ ↦ carrierOnto L (V ℓ))) -
          haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x)) -
        (-wilsonAction4D (matrixPlaq L) β U_y -
          Real.log (stapledBlockKer H (matrixPlaq L) a U_y (fun ℓ ↦ carrierOnto L (V ℓ))) -
          haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ y)) = _
    ring
  rw [hH_eq]
  have h1 := abs_sub_le
    (((-wilsonAction4D (matrixPlaq L) β U_x) - (-wilsonAction4D (matrixPlaq L) β U_y)) +
      ((-Real.log (stapledBlockKer H (matrixPlaq L) a U_x (fun ℓ ↦ carrierOnto L (V ℓ)))) -
        (-Real.log (stapledBlockKer H (matrixPlaq L) a U_y (fun ℓ ↦ carrierOnto L (V ℓ))))))
    0
    (haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x) -
      haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ y))
  rw [sub_zero, zero_sub, abs_neg] at h1
  have h2 := abs_add_le
    ((-wilsonAction4D (matrixPlaq L) β U_x) - (-wilsonAction4D (matrixPlaq L) β U_y))
    ((-Real.log (stapledBlockKer H (matrixPlaq L) a U_x (fun ℓ ↦ carrierOnto L (V ℓ)))) -
      (-Real.log (stapledBlockKer H (matrixPlaq L) a U_y (fun ℓ ↦ carrierOnto L (V ℓ)))))
  have hNv1 : (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) ≤ N_vol := by
    dsimp [N_vol]; push_cast
    linarith [show (0 : ℝ) ≤ (regActiveCoarseLinks Nc Λ).card from Nat.cast_nonneg _]
  have hNv2 : ((regActiveCoarseLinks Nc Λ).card : ℝ) ≤ N_vol := by
    dsimp [N_vol]; push_cast
    linarith [show (0 : ℝ) ≤ (regCollarBlocks Nc 1 Λ).card * 96 from by positivity]
  have hact_sum :
      8 * Real.sqrt (d : ℝ) * (((regCollarBlocks Nc 1 Λ).card * 96 : ℕ) : ℝ) * β * Nxy +
        40 * Real.sqrt (d : ℝ) * ((regActiveCoarseLinks Nc Λ).card : ℝ) * β * Nxy ≤
      L_act * Nxy := by
    dsimp [L_act]
    have hc1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNv1 (by positivity : 0 ≤ 8 * Real.sqrt (d : ℝ))) hβ_nn)
      hNxy_nn
    have hc2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNv2 (by positivity : 0 ≤ 40 * Real.sqrt (d : ℝ))) hβ_nn)
      hNxy_nn
    have hc3 : (0 : ℝ) ≤ Real.sqrt (d : ℝ) * N_vol * β * Nxy := by positivity
    dsimp only [d] at hc1 hc2 hc3; linarith
  linarith

/-!
## Section 2 (`RCPF2`): Quadratic Box Bed, Derivative-Free Minimizer Recentering on Any
   `κ`-Strongly Midpoint-Convex Box, Punctured-Annulus `1`-Lipschitz Coordinate Fading, and
   Sub-Region Fubini Marginalization
-/

/-- **`RCPF2` (`quadraticBox_coord_sq_mean_le_inv_kappa`).**
    Task A1 Step 1 quadratic box bed: under `W(x) = (κ / 2) * ∑ j, (x j)^2` on `[-r, r]^D`
    (`0 < r`, `0 < κ`), the second moment of every coordinate is at most `1 / κ`. -/
theorem quadraticBox_coord_sq_mean_le_inv_kappa (D : ℕ) {r κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (i : Fin D) :
    boxProbExpect D (-r) r (fun x : Fin D → ℝ ↦ (κ / 2) * ∑ j : Fin D, (x j) ^ 2)
      (fun x ↦ (x i) ^ 2) ≤ 1 / κ := by
  let W : (Fin D → ℝ) → ℝ := fun x ↦ (κ / 2) * ∑ j : Fin D, (x j) ^ 2
  have hW_c : Continuous W :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).pow 2)
  have hW_mc : MidConvexOn D (-r) r W (κ * 1) := by
    intro x y _ _
    dsimp only [W]
    have hid : ∑ j : Fin D, ((x j + y j) / 2) ^ 2 =
        (∑ j : Fin D, (x j) ^ 2 + ∑ j : Fin D, (y j) ^ 2) / 2 -
          (1 / 4 : ℝ) * ∑ j : Fin D, (x j - y j) ^ 2 := by
      have hpt : ∀ j : Fin D, ((x j + y j) / 2) ^ 2 =
          ((x j) ^ 2 + (y j) ^ 2) / 2 - (1 / 4 : ℝ) * (x j - y j) ^ 2 := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hid]; linarith
  have hW_asym : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * (0 : ℝ) * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2) := fun x y _ _ ↦ by
    have hev : ∀ v : Fin D → ℝ, W (-v) = W v := fun v ↦ by
      dsimp only [W]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by change (-v j) ^ 2 = _; ring
    rw [hev x, hev y]; simp
  have h := (chartBox_coord_mean_displacement_and_sq_le hr hκ zero_lt_one le_rfl hW_c hW_mc
    hW_asym i).2
  simpa using h

private lemma boxIterIntegral_nonneg_on_box_rcpf :
    ∀ (D : ℕ) {r : ℝ} (_hr : 0 ≤ r) {f : (Fin D → ℝ) → ℝ},
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → 0 ≤ f x) →
      0 ≤ boxIterIntegral D (-r) r f
  | 0, _, _, _, hf => hf _ (fun j ↦ Fin.elim0 j)
  | D + 1, r, hr, f, hf => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_nonneg (by linarith) fun x₀ hx₀ ↦
        boxIterIntegral_nonneg_on_box_rcpf D hr (fun xs hxs ↦ hf (Fin.cons x₀ xs) fun j ↦ ?_)
      refine Fin.cases hx₀ (fun k ↦ hxs k) j

private lemma boxIterIntegral_const_rcpf :
    ∀ (D : ℕ) (r c : ℝ),
      boxIterIntegral D (-r) r (fun _ ↦ c) = (2 * r) ^ D * c
  | 0, _, c => by simp [boxIterIntegral]
  | D + 1, r, c => by
      dsimp only [boxIterIntegral]
      simp_rw [boxIterIntegral_const_rcpf D r c]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

private lemma boxIterIntegral_mono_on_box_rcpf :
    ∀ (D : ℕ) {r : ℝ} (_hr : 0 ≤ r) {f g : (Fin D → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → f x ≤ g x) →
      boxIterIntegral D (-r) r f ≤ boxIterIntegral D (-r) r g := by
  intro D r hr f g hf hg hle
  have hsub := boxIterIntegral_nonneg_on_box_rcpf D hr (f := fun x ↦ g x - f x)
    (fun x hx ↦ sub_nonneg.mpr (hle x hx))
  have hlin : ∀ (n : ℕ) (u v : (Fin n → ℝ) → ℝ),
      Continuous u → Continuous v →
      boxIterIntegral n (-r) r (fun x ↦ v x - u x) =
        boxIterIntegral n (-r) r v - boxIterIntegral n (-r) r u := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ m ih =>
        intro u v hu hv
        dsimp only [boxIterIntegral]
        have hu_p : ∀ x₀, Continuous (fun xs : Fin m → ℝ ↦ u (Fin.cons x₀ xs)) := fun x₀ ↦
          hu.comp (continuous_pi fun j ↦ Fin.cases continuous_const (fun k ↦ continuous_apply k) j)
        have hv_p : ∀ x₀, Continuous (fun xs : Fin m → ℝ ↦ v (Fin.cons x₀ xs)) := fun x₀ ↦
          hv.comp (continuous_pi fun j ↦ Fin.cases continuous_const (fun k ↦ continuous_apply k) j)
        simp_rw [ih _ _ (hu_p _) (hv_p _)]
        have hcu : Continuous (fun x₀ : ℝ ↦ boxIterIntegral m (-r) r
            (fun xs ↦ u (Fin.cons x₀ xs))) :=
          continuous_boxIterIntegral_parameter m (-r) r
            (hu.comp (continuous_pi fun j ↦
              Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd) j))
        have hcv : Continuous (fun x₀ : ℝ ↦ boxIterIntegral m (-r) r
            (fun xs ↦ v (Fin.cons x₀ xs))) :=
          continuous_boxIterIntegral_parameter m (-r) r
            (hv.comp (continuous_pi fun j ↦
              Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd) j))
        exact intervalIntegral.integral_sub (hcv.intervalIntegrable _ _)
          (hcu.intervalIntegrable _ _)
  rw [hlin D f g hf hg] at hsub; linarith

private lemma boxIterIntegral_ge_subbox_rcpf :
    ∀ (D : ℕ) {r c : ℝ} (a_s b_s : Fin D → ℝ) {f : (Fin D → ℝ) → ℝ},
      Continuous f →
      0 ≤ c →
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → 0 ≤ f x) →
      (∀ j : Fin D, -r ≤ a_s j ∧ a_s j ≤ b_s j ∧ b_s j ≤ r) →
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (a_s j) (b_s j)) → c ≤ f x) →
      (∏ j : Fin D, (b_s j - a_s j)) * c ≤ boxIterIntegral D (-r) r f
  | 0, _, _, _, _, _, _, _, _, _, hsub => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, boxIterIntegral]
      exact hsub _ (fun j ↦ Fin.elim0 j)
  | D + 1, r, c, a_s, b_s, f, hf_c, hc_nn, hf_nn, hab, hsub => by
      dsimp only [boxIterIntegral]
      have hr_nn : 0 ≤ r := by have h0 := hab 0; linarith
      let g : ℝ → ℝ := fun x₀ ↦ boxIterIntegral D (-r) r (fun xs ↦ f (Fin.cons x₀ xs))
      have hg_c : Continuous g :=
        continuous_boxIterIntegral_parameter D (-r) r
          (hf_c.comp (continuous_pi fun j ↦
            Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd) j))
      have hg_nn : ∀ x₀ ∈ Set.Icc (-r) r, 0 ≤ g x₀ := fun x₀ hx₀ ↦
        boxIterIntegral_nonneg_on_box_rcpf D hr_nn fun xs hxs ↦
          hf_nn (Fin.cons x₀ xs) fun j ↦ Fin.cases hx₀ (fun k ↦ hxs k) j
      set P_tail : ℝ := ∏ j : Fin D, (b_s j.succ - a_s j.succ)
      have hg_sub : ∀ x₀ ∈ Set.Icc (a_s 0) (b_s 0), P_tail * c ≤ g x₀ := fun x₀ hx₀ ↦ by
        have hx₀_r : x₀ ∈ Set.Icc (-r) r :=
          ⟨(hab 0).1.trans hx₀.1, hx₀.2.trans (hab 0).2.2⟩
        exact boxIterIntegral_ge_subbox_rcpf D (fun j ↦ a_s j.succ) (fun j ↦ b_s j.succ)
          (hf_c.comp (continuous_pi fun j ↦
            Fin.cases continuous_const (fun k ↦ continuous_apply k) j))
          hc_nn
          (fun xs hxs ↦ hf_nn (Fin.cons x₀ xs) fun j ↦ Fin.cases hx₀_r (fun k ↦ hxs k) j)
          (fun j ↦ hab j.succ)
          (fun xs hxs ↦ hsub (Fin.cons x₀ xs) fun j ↦ Fin.cases hx₀ (fun k ↦ hxs k) j)
      have h0 := hab 0
      have hi12 := intervalIntegral.integral_add_adjacent_intervals
        (a := -r) (b := a_s 0) (c := b_s 0)
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hg_c.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      have hi23 := intervalIntegral.integral_add_adjacent_intervals
        (a := -r) (b := b_s 0) (c := r)
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hg_c.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      have hleft_nn : 0 ≤ ∫ t in (-r)..(a_s 0), g t :=
        intervalIntegral.integral_nonneg h0.1 fun t ht ↦
          hg_nn t ⟨ht.1, ht.2.trans (h0.2.1.trans h0.2.2)⟩
      have hright_nn : 0 ≤ ∫ t in (b_s 0)..r, g t :=
        intervalIntegral.integral_nonneg h0.2.2 fun t ht ↦
          hg_nn t ⟨(h0.1.trans h0.2.1).trans ht.1, ht.2⟩
      have hmid_ge : (b_s 0 - a_s 0) * (P_tail * c) ≤ ∫ t in (a_s 0)..(b_s 0), g t := by
        have hm := intervalIntegral.integral_mono_on h0.2.1
          (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hg_c.intervalIntegrable (μ := MeasureTheory.volume) _ _) hg_sub
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm; exact hm
      rw [Fin.prod_univ_succ]
      change ((b_s 0 - a_s 0) * P_tail) * c ≤ ∫ t in (-r)..r, g t
      linarith

/-- **`RCPF2` (`midConvexBox_minimizer_drift_and_fluct_sq_le`).**
    Derivative-free Task A1 SWITCH theorem on `[-r, r]^D` (`0 < r`, `0 < κ`): recenters around
    the compact-box minimizer `x_star` of `H`, bounds `‖x_star‖ ≤ 2 * ℓ₀ / κ` via the shrinking
    dyadic odd-part slope limit `k → ∞` (eliminating `r`), and bounds every coordinate second
    moment `E_H[(x_i)^2]` without derivatives or Hessians. -/
theorem midConvexBox_minimizer_drift_and_fluct_sq_le {D : ℕ} {r κ L_act C_jac ℓ₀ C_sh : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hL : 0 ≤ L_act) (hCj : 0 ≤ C_jac)
    (_hℓ₀ : 0 ≤ ℓ₀) (_hCsh : 0 ≤ C_sh)
    {H : (Fin D → ℝ) → ℝ} (hH_c : Continuous H)
    (hH_mc : MidConvexOn D (-r) r H κ)
    (hH_osc : ∀ x y : Fin D → ℝ,
      (∀ j, x j ∈ Set.Icc (-r) r) → (∀ j, y j ∈ Set.Icc (-r) r) →
      |H x - H y| ≤ L_act * Real.sqrt (∑ j : Fin D, (x j - y j) ^ 2) + C_jac)
    (hH_odd : ∀ (k : ℕ) (u : Fin D → ℝ),
      (∀ j, u j ∈ Set.Icc (-((2⁻¹ : ℝ) ^ k * r)) ((2⁻¹ : ℝ) ^ k * r)) →
      |H u - H (-u)| ≤
        2 * (ℓ₀ + C_sh * ((2⁻¹ : ℝ) ^ k * r)) * Real.sqrt (∑ j : Fin D, (u j) ^ 2)) :
    (∃ x_star : Fin D → ℝ,
      (∀ j, x_star j ∈ Set.Icc (-r) r) ∧
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
        H x_star + (κ / 4) * ∑ j : Fin D, (x j - x_star j) ^ 2 ≤ H x) ∧
      ∑ j : Fin D, (x_star j) ^ 2 ≤ (2 * ℓ₀ / κ) ^ 2) ∧
    ∀ i : Fin D,
      boxProbExpect D (-r) r H (fun x ↦ (x i) ^ 2) ≤
        (8 / κ) * ((D : ℝ) * Real.log (2 + 2 * r * L_act * ((D : ℝ) + 1)) +
          C_jac + Real.log (1 + κ * r ^ 2) + 2) +
        2 * (2 * ℓ₀ / κ) ^ 2 := by
  let S_box : Set (Fin D → ℝ) := Set.pi Set.univ (fun _ : Fin D ↦ Set.Icc (-r) r)
  have hS_comp : IsCompact S_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_box : ∀ j : Fin D, (0 : Fin D → ℝ) j ∈ Set.Icc (-r) r := fun _ ↦
    ⟨by change -r ≤ 0; linarith, hr.le⟩
  have hS_ne : S_box.Nonempty := ⟨0, fun j _ ↦ h0_box j⟩
  obtain ⟨x_star, hx_mem, hx_min⟩ := hS_comp.exists_isMinOn hS_ne hH_c.continuousOn
  have hx_box : ∀ j : Fin D, x_star j ∈ Set.Icc (-r) r := fun j ↦ hx_mem j (Set.mem_univ j)
  have hmin_pt : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → H x_star ≤ H x :=
    fun x hx ↦ hx_min (fun j _ ↦ hx j)
  have hquad : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
      H x_star + (κ / 4) * ∑ j : Fin D, (x j - x_star j) ^ 2 ≤ H x := fun x hx ↦ by
    have hm_in : ∀ j : Fin D, (x_star j + x j) / 2 ∈ Set.Icc (-r) r := fun j ↦
      ⟨by linarith [(hx_box j).1, (hx j).1], by linarith [(hx_box j).2, (hx j).2]⟩
    have hm1 := hmin_pt _ hm_in
    have hm2 := hH_mc x_star x hx_box hx
    have hsq_sym : (∑ j : Fin D, (x_star j - x j) ^ 2) = ∑ j : Fin D, (x j - x_star j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq_sym] at hm2; linarith
  have hdrift : ∑ j : Fin D, (x_star j) ^ 2 ≤ (2 * ℓ₀ / κ) ^ 2 := by
    set S_sq := ∑ j : Fin D, (x_star j) ^ 2
    have hS_nn : 0 ≤ S_sq := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    set N_star := Real.sqrt S_sq
    have hN_sq : N_star ^ 2 = S_sq := Real.sq_sqrt hS_nn
    rcases eq_or_lt_of_le (by dsimp [N_star]; positivity : 0 ≤ N_star) with hN0 | hN_pos
    · rw [← hN_sq, ← hN0, zero_pow (by decide)]; positivity
    · change 0 < N_star at hN_pos
      let φ : ℝ → ℝ := fun t ↦ H (t • x_star) - (κ / 2) * t ^ 2 * S_sq
      have hscale_in : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ j : Fin D,
          (t • x_star) j ∈ Set.Icc (-(t * r)) (t * r) := fun {t} ht0 _ j ↦ by
        change t * x_star j ∈ Set.Icc (-(t * r)) (t * r)
        exact ⟨by nlinarith [(hx_box j).1], by nlinarith [(hx_box j).2]⟩
      have hscale_box : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ j : Fin D,
          (t • x_star) j ∈ Set.Icc (-r) r := fun {t} ht0 ht1 j ↦ by
        have h := hscale_in ht0 ht1 j
        exact ⟨by nlinarith [hr, ht1, h.1], by nlinarith [hr, ht1, h.2]⟩
      have hφ_mid : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
          φ ((s + t) / 2) ≤ (φ s + φ t) / 2 := fun {s t} hs ht ↦ by
        have hmc := hH_mc (s • x_star) (t • x_star) (hscale_box hs.1 hs.2)
          (hscale_box ht.1 ht.2)
        have hmid_eq : (fun j : Fin D ↦ ((s • x_star) j + (t • x_star) j) / 2) =
            ((s + t) / 2) • x_star := by
          funext j; change (s * x_star j + t * x_star j) / 2 = ((s + t) / 2) * x_star j; ring
        have hdiff_sq : (∑ j : Fin D, ((s • x_star) j - (t • x_star) j) ^ 2) =
            (s - t) ^ 2 * S_sq := by
          dsimp only [S_sq]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (s * x_star j - t * x_star j) ^ 2 = (s - t) ^ 2 * (x_star j) ^ 2; ring
        rw [hmid_eq, hdiff_sq] at hmc
        dsimp only [φ]
        linarith [show (κ / 8) * ((s - t) ^ 2 * S_sq) +
          (κ / 2) * ((s + t) / 2) ^ 2 * S_sq =
          ((κ / 2) * s ^ 2 * S_sq + (κ / 2) * t ^ 2 * S_sq) / 2 by ring]
      have hdyad_01 : ∀ k : ℕ, (2⁻¹ : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
        ⟨pow_nonneg (by norm_num) k, pow_le_one₀ (by norm_num) (by norm_num)⟩
      have hφ_dyad : ∀ k : ℕ,
          φ ((2⁻¹ : ℝ) ^ k) ≤ (1 - (2⁻¹ : ℝ) ^ k) * φ 0 + (2⁻¹ : ℝ) ^ k * φ 1 := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
            have hstep : ((2⁻¹ : ℝ) ^ (m + 1)) = (0 + (2⁻¹ : ℝ) ^ m) / 2 := by
              rw [pow_succ]; ring
            rw [hstep]
            have hm := hφ_mid ⟨le_rfl, zero_le_one⟩ (hdyad_01 m)
            linarith [show (φ 0 + ((1 - (2⁻¹ : ℝ) ^ m) * φ 0 + (2⁻¹ : ℝ) ^ m * φ 1)) / 2 =
              (1 - (0 + (2⁻¹ : ℝ) ^ m) / 2) * φ 0 +
                ((0 + (2⁻¹ : ℝ) ^ m) / 2) * φ 1 by ring]
      have hφ0 : φ 0 = H 0 := by dsimp [φ]; simp
      have hφ1_le : φ 1 ≤ H 0 - (κ / 2) * S_sq := by
        dsimp [φ]; rw [one_smul, one_pow, mul_one]; linarith [hmin_pt 0 h0_box]
      have hk_bound : ∀ k : ℕ,
          (κ / 2) * (1 - (2⁻¹ : ℝ) ^ k) * N_star ≤ ℓ₀ + C_sh * ((2⁻¹ : ℝ) ^ k * r) := fun k ↦ by
        set τ : ℝ := (2⁻¹ : ℝ) ^ k
        have hτ_pos : 0 < τ := pow_pos (by norm_num) k
        have hτ_le1 : τ ≤ 1 := (hdyad_01 k).2
        have h1 := hφ_dyad k
        change φ τ ≤ (1 - τ) * φ 0 + τ * φ 1 at h1
        rw [hφ0] at h1
        have h2 : φ τ ≤ (1 - τ) * H 0 + τ * (H 0 - (κ / 2) * S_sq) :=
          h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hφ1_le hτ_pos.le])
        dsimp only [φ] at h2
        have h3 : τ * ((κ / 2) * (1 - τ) * S_sq) ≤ H 0 - H (τ • x_star) := by linarith
        set u := τ • x_star
        have hu_in_k : ∀ j : Fin D, u j ∈ Set.Icc (-(τ * r)) (τ * r) :=
          hscale_in hτ_pos.le hτ_le1
        have hu_box : ∀ j : Fin D, u j ∈ Set.Icc (-r) r := hscale_box hτ_pos.le hτ_le1
        have hnu_box : ∀ j : Fin D, (-u) j ∈ Set.Icc (-r) r := fun j ↦ by
          change -u j ∈ Set.Icc (-r) r
          exact ⟨by linarith [(hu_box j).2], by linarith [(hu_box j).1]⟩
        have hmc0 := hH_mc u (-u) hu_box hnu_box
        have hmid0 : (fun j : Fin D ↦ (u j + (-u) j) / 2) = 0 := by
          funext j; change (u j + -u j) / 2 = 0; ring
        rw [hmid0] at hmc0
        have heven_nn : 2 * H 0 ≤ H u + H (-u) := by
          have hsq_nn : 0 ≤ (κ / 8) * ∑ j : Fin D, (u j - (-u) j) ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          linarith
        have h0_sub : H 0 - H u ≤ |H u - H (-u)| / 2 := by
          have hle : H (-u) - H u ≤ |H u - H (-u)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hodd_k := hH_odd k u hu_in_k
        have hu_norm : Real.sqrt (∑ j : Fin D, (u j) ^ 2) = τ * N_star := by
          have hsum : (∑ j : Fin D, (u j) ^ 2) = (τ * N_star) ^ 2 := by
            rw [mul_pow, hN_sq]; dsimp only [u, S_sq]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change (τ * x_star j) ^ 2 = τ ^ 2 * (x_star j) ^ 2; ring
          rw [hsum, Real.sqrt_sq (mul_nonneg hτ_pos.le hN_pos.le)]
        rw [hu_norm] at hodd_k
        change |H u - H (-u)| ≤ 2 * (ℓ₀ + C_sh * (τ * r)) * (τ * N_star) at hodd_k
        have h4 : τ * ((κ / 2) * (1 - τ) * N_star ^ 2) ≤
            (ℓ₀ + C_sh * (τ * r)) * (τ * N_star) := by
          rw [← hN_sq] at h3
          linarith [h3.trans h0_sub, hodd_k]
        have hpos_f : 0 < τ * N_star := mul_pos hτ_pos hN_pos
        nlinarith
      have hpow0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlhs_t : Tendsto (fun k : ℕ ↦ (κ / 2) * (1 - (2⁻¹ : ℝ) ^ k) * N_star)
          atTop (𝓝 ((κ / 2) * (1 - 0) * N_star)) :=
        ((tendsto_const_nhds.sub hpow0).const_mul (κ / 2)).mul_const N_star
      have hrhs_t : Tendsto (fun k : ℕ ↦ ℓ₀ + C_sh * ((2⁻¹ : ℝ) ^ k * r))
          atTop (𝓝 (ℓ₀ + C_sh * (0 * r))) :=
        tendsto_const_nhds.add ((hpow0.mul_const r).const_mul C_sh)
      have hlim := le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall hk_bound)
      simp only [sub_zero, mul_one, zero_mul, mul_zero, add_zero] at hlim
      have hN_le : N_star ≤ 2 * ℓ₀ / κ := by rw [le_div_iff₀ hκ]; linarith
      rw [← hN_sq]
      exact pow_le_pow_left₀ hN_pos.le hN_le 2
  refine ⟨⟨x_star, hx_box, hquad, hdrift⟩, fun i ↦ ?_⟩
  have hlt : -r < r := by linarith
  have hden_pos : 0 < 1 + r * L_act * ((D : ℝ) + 1) := by positivity
  set ε : ℝ := r / (1 + r * L_act * ((D : ℝ) + 1))
  have hε_pos : 0 < ε := div_pos hr hden_pos
  have hε_le_r : ε ≤ r :=
    div_le_self hr.le (by linarith [show 0 ≤ r * L_act * ((D : ℝ) + 1) by positivity])
  let a_s : Fin D → ℝ := fun j ↦ if x_star j ≤ 0 then x_star j else x_star j - ε
  let b_s : Fin D → ℝ := fun j ↦ if x_star j ≤ 0 then x_star j + ε else x_star j
  have hab_s : ∀ j : Fin D, -r ≤ a_s j ∧ a_s j ≤ b_s j ∧ b_s j ≤ r ∧ b_s j - a_s j = ε :=
    fun j ↦ by
      dsimp only [a_s, b_s]
      split_ifs with hle
      · refine ⟨(hx_box j).1, by linarith, by linarith, by ring⟩
      · refine ⟨by linarith [(hx_box j).2], by linarith, (hx_box j).2, by ring⟩
  have hH_subbox : ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc (a_s j) (b_s j)) →
      Real.exp (-(H x_star + 1 + C_jac)) ≤ Real.exp (-H y) := fun y hy ↦ by
    have hy_box : ∀ j : Fin D, y j ∈ Set.Icc (-r) r := fun j ↦
      ⟨(hab_s j).1.trans (hy j).1, (hy j).2.trans (hab_s j).2.2.1⟩
    have hydiff : ∀ j : Fin D, |y j - x_star j| ≤ ε := fun j ↦ by
      have hj := hy j; dsimp only [a_s, b_s] at hj
      split_ifs at hj with hle <;> rw [abs_le] <;> constructor <;> linarith [hj.1, hj.2]
    have hnorm_le : Real.sqrt (∑ j : Fin D, (y j - x_star j) ^ 2) ≤ (D : ℝ) * ε := by
      calc Real.sqrt (∑ j : Fin D, (y j - x_star j) ^ 2)
          ≤ Real.sqrt (∑ _j : Fin D, ε ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs (y j - x_star j)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hydiff j) 2)
        _ = Real.sqrt (D : ℝ) * ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq hε_pos.le]
        _ ≤ (D : ℝ) * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
            by_cases hD0 : D = 0
            · subst hD0; simp
            · have h1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero hD0
              calc Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                _ = (D : ℝ) := Real.sqrt_sq (Nat.cast_nonneg D)
    have hL_prod : L_act * Real.sqrt (∑ j : Fin D, (y j - x_star j) ^ 2) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hnorm_le hL
      have h2 : L_act * ((D : ℝ) * ε) ≤ 1 := by
        dsimp only [ε]
        have hrw : L_act * ((D : ℝ) * (r / (1 + r * L_act * ((D : ℝ) + 1)))) =
            (r * L_act * (D : ℝ)) / (1 + r * L_act * ((D : ℝ) + 1)) := by ring
        rw [hrw, div_le_one hden_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) D]
      exact h1.trans h2
    have hosc := (abs_le.mp (hH_osc y x_star hy_box hx_box)).2
    exact Real.exp_le_exp.mpr (by linarith)
  have hZ_ge : ε ^ D * Real.exp (-(H x_star + 1 + C_jac)) ≤
      boxIterIntegral D (-r) r (fun y ↦ Real.exp (-H y)) := by
    have hsub := boxIterIntegral_ge_subbox_rcpf D a_s b_s (Real.continuous_exp.comp hH_c.neg)
      (Real.exp_pos _).le (fun _ _ ↦ (Real.exp_pos _).le)
      (fun j ↦ ⟨(hab_s j).1, (hab_s j).2.1, (hab_s j).2.2.1⟩) hH_subbox
    have hprod_ε : (∏ j : Fin D, (b_s j - a_s j)) = ε ^ D := by
      simp_rw [(hab_s _).2.2.2]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [hprod_ε] at hsub
  have hZ_pos : 0 < boxIterIntegral D (-r) r (fun y ↦ Real.exp (-H y)) :=
    lt_of_lt_of_le (mul_pos (pow_pos hε_pos D) (Real.exp_pos _)) hZ_ge
  have hratio_ge2 : 2 ≤ 2 * r / ε := by
    rw [le_div_iff₀ hε_pos]; linarith
  have hratio_le : 2 * r / ε ≤ 2 + 2 * r * L_act * ((D : ℝ) + 1) := by
    dsimp only [ε]
    refine le_of_eq ?_
    field_simp [hr.ne', hden_pos.ne']
  set M_exp : ℝ := (D : ℝ) * Real.log (2 * r / ε) + 1 + C_jac + Real.log (1 + κ * r ^ 2)
  have hM_nn : 0 ≤ M_exp := by
    dsimp only [M_exp]
    have hl1 : 0 ≤ Real.log (2 * r / ε) := Real.log_nonneg (by linarith)
    have hl2 : 0 ≤ Real.log (1 + κ * r ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg r])
    positivity
  set R_sq : ℝ := (4 / κ) * M_exp
  have hR_nn : 0 ≤ R_sq := mul_nonneg (by positivity) hM_nn
  have hpt_fluc : ∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) →
      (x i - x_star i) ^ 2 * Real.exp (-H x) ≤
        R_sq * Real.exp (-H x) + 4 * r ^ 2 * Real.exp (-H x_star - M_exp) := fun x hx ↦ by
    by_cases hle : (x i - x_star i) ^ 2 ≤ R_sq
    · have h1 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-H x)).le
      have h2 : 0 ≤ 4 * r ^ 2 * Real.exp (-H x_star - M_exp) := by positivity
      linarith
    · push Not at hle
      have hsum_ge : R_sq ≤ ∑ j : Fin D, (x j - x_star j) ^ 2 :=
        hle.le.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x_star j))
          (Finset.mem_univ i))
      have hHx_ge : H x_star + M_exp ≤ H x := by
        have hq := hquad x hx
        have hm := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ κ / 4)
        have hcancel : (κ / 4) * R_sq = M_exp := by dsimp only [R_sq]; field_simp [hκ.ne']
        linarith
      have hexp_le : Real.exp (-H x) ≤ Real.exp (-H x_star - M_exp) :=
        Real.exp_le_exp.mpr (by linarith)
      have hdx_le : (x i - x_star i) ^ 2 ≤ 4 * r ^ 2 := by
        have habs : |x i - x_star i| ≤ 2 * r := by
          rw [abs_le]; constructor <;> linarith [(hx i).1, (hx i).2, (hx_box i).1, (hx_box i).2]
        rw [← sq_abs (x i - x_star i)]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
      have hm := mul_le_mul hdx_le hexp_le (Real.exp_pos _).le (by positivity)
      have h1_nn : 0 ≤ R_sq * Real.exp (-H x) := mul_nonneg hR_nn (Real.exp_pos _).le
      linarith
  have hint_fluc : boxProbExpect D (-r) r H (fun x ↦ (x i - x_star i) ^ 2) ≤
      R_sq + 4 / κ := by
    unfold boxProbExpect
    rw [div_le_iff₀ hZ_pos]
    have hf_c : Continuous (fun x : Fin D → ℝ ↦ (x i - x_star i) ^ 2 * Real.exp (-H x)) :=
      (((continuous_apply i).sub continuous_const).pow 2).mul (Real.continuous_exp.comp hH_c.neg)
    have hg_c : Continuous (fun x : Fin D → ℝ ↦
        R_sq * Real.exp (-H x) + 4 * r ^ 2 * Real.exp (-H x_star - M_exp)) :=
      (continuous_const.mul (Real.continuous_exp.comp hH_c.neg)).add continuous_const
    have hmono := boxIterIntegral_mono_on_box_rcpf D hr.le hf_c hg_c hpt_fluc
    have hlin_add : boxIterIntegral D (-r) r (fun x : Fin D → ℝ ↦
          R_sq * Real.exp (-H x) + 4 * r ^ 2 * Real.exp (-H x_star - M_exp)) =
        R_sq * boxIterIntegral D (-r) r (fun x ↦ Real.exp (-H x)) +
          (2 * r) ^ D * (4 * r ^ 2 * Real.exp (-H x_star - M_exp)) := by
      have hadd : ∀ (n : ℕ) (u : (Fin n → ℝ) → ℝ) (c₀ : ℝ), Continuous u →
          boxIterIntegral n (-r) r (fun x ↦ u x + c₀) =
            boxIterIntegral n (-r) r u + boxIterIntegral n (-r) r (fun _ ↦ c₀) := by
        intro n; induction n with
        | zero => intros; rfl
        | succ m ih =>
            intro u c₀ hu; dsimp only [boxIterIntegral]
            have hu_p : ∀ x₀, Continuous (fun xs : Fin m → ℝ ↦ u (Fin.cons x₀ xs)) := fun x₀ ↦
              hu.comp (continuous_pi fun j ↦
                Fin.cases continuous_const (fun k ↦ continuous_apply k) j)
            simp_rw [ih _ c₀ (hu_p _)]
            have hcu : Continuous (fun x₀ : ℝ ↦ boxIterIntegral m (-r) r
                (fun xs ↦ u (Fin.cons x₀ xs))) :=
              continuous_boxIterIntegral_parameter m (-r) r
                (hu.comp (continuous_pi fun j ↦
                  Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd) j))
            exact intervalIntegral.integral_add (hcu.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _)
      rw [hadd D (fun x ↦ R_sq * Real.exp (-H x)) _
        (continuous_const.mul (Real.continuous_exp.comp hH_c.neg)),
        boxIterIntegral_const_mul' (f := fun x ↦ Real.exp (-H x)) hlt.le D R_sq
          (Real.continuous_exp.comp hH_c.neg),
        boxIterIntegral_const_rcpf D r (4 * r ^ 2 * Real.exp (-H x_star - M_exp))]
    rw [hlin_add] at hmono
    have htail_le : (2 * r) ^ D * (4 * r ^ 2 * Real.exp (-H x_star - M_exp)) ≤
        (4 / κ) * boxIterIntegral D (-r) r (fun x ↦ Real.exp (-H x)) := by
      have hratio_pos : 0 < 2 * r / ε := by linarith
      have hpow_exp : (2 * r / ε) ^ D = Real.exp ((D : ℝ) * Real.log (2 * r / ε)) := by
        rw [← Real.exp_log hratio_pos, ← Real.exp_nat_mul, Real.log_exp]
      have hexp_id : (2 * r) ^ D * Real.exp (-H x_star - M_exp) =
          ε ^ D * Real.exp (-(H x_star + 1 + C_jac)) / (1 + κ * r ^ 2) := by
        have h2r_eq : (2 * r) ^ D = ε ^ D * (2 * r / ε) ^ D := by
          rw [← mul_pow, mul_div_cancel₀ _ hε_pos.ne']
        have h1kr_pos : 0 < 1 + κ * r ^ 2 := by positivity
        rw [h2r_eq, hpow_exp]; dsimp only [M_exp]
        have hexp_split : Real.exp (-H x_star -
              ((D : ℝ) * Real.log (2 * r / ε) + 1 + C_jac + Real.log (1 + κ * r ^ 2))) =
            Real.exp (-((D : ℝ) * Real.log (2 * r / ε))) *
              Real.exp (-(H x_star + 1 + C_jac)) *
              (Real.exp (Real.log (1 + κ * r ^ 2)))⁻¹ := by
          rw [← Real.exp_neg (Real.log (1 + κ * r ^ 2)), ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hexp_split, Real.exp_log h1kr_pos]
        have hcancel_e : Real.exp ((D : ℝ) * Real.log (2 * r / ε)) *
            Real.exp (-((D : ℝ) * Real.log (2 * r / ε))) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc ε ^ D * Real.exp ((D : ℝ) * Real.log (2 * r / ε)) *
              (Real.exp (-((D : ℝ) * Real.log (2 * r / ε))) *
                Real.exp (-(H x_star + 1 + C_jac)) * (1 + κ * r ^ 2)⁻¹)
            = ε ^ D * (Real.exp ((D : ℝ) * Real.log (2 * r / ε)) *
                Real.exp (-((D : ℝ) * Real.log (2 * r / ε)))) *
                Real.exp (-(H x_star + 1 + C_jac)) / (1 + κ * r ^ 2) := by ring
          _ = ε ^ D * Real.exp (-(H x_star + 1 + C_jac)) / (1 + κ * r ^ 2) := by
              rw [hcancel_e, mul_one]
      have h4r_le : 4 * r ^ 2 / (1 + κ * r ^ 2) ≤ 4 / κ := by
        have h1kr_pos : 0 < 1 + κ * r ^ 2 := by positivity
        rw [div_le_div_iff₀ h1kr_pos hκ]; linarith
      calc (2 * r) ^ D * (4 * r ^ 2 * Real.exp (-H x_star - M_exp))
          = 4 * r ^ 2 * ((2 * r) ^ D * Real.exp (-H x_star - M_exp)) := by ring
        _ = (4 * r ^ 2 / (1 + κ * r ^ 2)) * (ε ^ D * Real.exp (-(H x_star + 1 + C_jac))) := by
            rw [hexp_id]; ring
        _ ≤ (4 / κ) * boxIterIntegral D (-r) r (fun x ↦ Real.exp (-H x)) :=
            mul_le_mul h4r_le hZ_ge (by positivity) (by positivity)
    linarith
  have hsq_le : boxProbExpect D (-r) r H (fun x ↦ (x i) ^ 2) ≤
      2 * boxProbExpect D (-r) r H (fun x ↦ (x i - x_star i) ^ 2) + 2 * (x_star i) ^ 2 := by
    have hc1 : Continuous (fun x : Fin D → ℝ ↦ (x i - x_star i) ^ 2) :=
      ((continuous_apply i).sub continuous_const).pow 2
    have h2_c : Continuous (fun x : Fin D → ℝ ↦ 2 * (x i - x_star i) ^ 2 + 2 * (x_star i) ^ 2) :=
      (continuous_const.mul hc1).add continuous_const
    have hm := boxProbExpect_mono hlt hH_c ((continuous_apply i).pow 2) h2_c fun x _ ↦ by
      have h0 : 0 ≤ (x i - 2 * x_star i) ^ 2 := sq_nonneg _
      change (x i) ^ 2 ≤ 2 * (x i - x_star i) ^ 2 + 2 * (x_star i) ^ 2
      linarith
    rwa [boxProbExpect_add (a := -r) (b := r) (φ := fun x ↦ 2 * (x i - x_star i) ^ 2)
        (ψ := fun _ ↦ 2 * (x_star i) ^ 2) hH_c (continuous_const.mul hc1) continuous_const,
      boxProbExpect_const_mul (a := -r) (b := r) hH_c hc1 2,
      boxProbExpect_const hlt hH_c] at hm
  have hxi_star_le : (x_star i) ^ 2 ≤ (2 * ℓ₀ / κ) ^ 2 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x_star j)) (Finset.mem_univ i)).trans hdrift
  have hlog_mono : Real.log (2 * r / ε) ≤ Real.log (2 + 2 * r * L_act * ((D : ℝ) + 1)) :=
    Real.log_le_log (by linarith) hratio_le
  have hR_le : 2 * (R_sq + 4 / κ) ≤
      (8 / κ) * ((D : ℝ) * Real.log (2 + 2 * r * L_act * ((D : ℝ) + 1)) +
        C_jac + Real.log (1 + κ * r ^ 2) + 2) := by
    dsimp only [R_sq, M_exp]
    have hD_mul : (D : ℝ) * Real.log (2 * r / ε) ≤
        (D : ℝ) * Real.log (2 + 2 * r * L_act * ((D : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hlog_mono (Nat.cast_nonneg D)
    have h8_pos : 0 ≤ 8 / κ := by positivity
    have halg : 2 * ((4 / κ) * ((D : ℝ) * Real.log (2 * r / ε) + 1 + C_jac +
          Real.log (1 + κ * r ^ 2)) + 4 / κ) =
        (8 / κ) * ((D : ℝ) * Real.log (2 * r / ε) + C_jac + Real.log (1 + κ * r ^ 2) + 2) := by
      field_simp [hκ.ne']; ring
    rw [halg]
    exact mul_le_mul_of_nonneg_left (by linarith) h8_pos
  linarith

set_option maxHeartbeats 800000 in
-- punctured annulus multi-shell continuity and Lipschitz pickup fading
/-- **`RCPF2` (`puncturedBlockAnnulus_lipschitz_pickup_fading_le`).**
    Coupling-uniform Lipschitz pickup fading across `puncturedAnnulus4D z₀ r_in (n + 1) H`:
    for any `L_G`-Lipschitz innermost-shell observable `G_in` and any outer straddle difference
    Lipschitz bound `lam` (holding in particular for the default bound `lam_def`), shifting the
    exterior configuration changes `boxProbExpect` by at most
    `L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem puncturedBlockAnnulus_lipschitz_pickup_fading_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ v : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H),
          siteInfDist z₀ (fineBlock4D hNf v.1.1.1) ≤ r_in + (n + 1) → W_out₁ v = W_out₀ v) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_p := puncturedAnnulus4D z₀ r_in (n + 1) H
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        let e := puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let B₁ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₁ V
        let B₀ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₀ V
        ∀ {lam : ℝ}, 0 ≤ lam →
          (∀ x y : Fin (D 0) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
              lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) →
          ∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ} {L_G : ℝ},
            0 ≤ L_G → Continuous G_in →
            (∀ x y : Fin (D (n + 1)) → ℝ,
              (∀ j, x j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
              |G_in x - G_in y| ≤ L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (x j - y j) ^ 2)) →
            |boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out₁ V)
                (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) -
              boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out₀ V)
                (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j))))| ≤
              L_G * chainSlopeConst κ ℓ_c lam n / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out₁ W_out₀ V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hagree hplaq_col halign_act
    Λ_p D e κ ℓ_c B₁ B₀ lam hlam_nn hB_diff G_in L_G hLG hG_c hG_lip
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_p W_bg W_out₁ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₁ (Set.mem_insert _ _))
    (halign_act W_out₁ (Set.mem_insert _ _)) hr_cap
  obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_p W_bg W_out₀ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hr_cap
  set J := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₀ V
  set A := puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₀ V
  have hagree_holes : ∀ v : NonTreeOut4D Nc Nf hNf Λ_p,
      fineBlock4D hNf v.1.1.1 ∈ concentricBlockAnnulus4D z₀ r_in (n + 1) →
        W_out₁ v = W_out₀ v := fun v hv ↦
    hagree v (Finset.mem_filter.mp hv).2.2
  have hbg_full_eq : embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₁ =
      embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₀ := by
    funext u; unfold embedPuncturedToFullBg
    split_ifs with hp
    · rfl
    · exact hagree_holes ⟨u.1, hp⟩ u.2
  have hA1_eq : puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₁ V = A := by
    funext k y x; unfold A puncturedLayerCoupling; rw [hbg_full_eq]
  have hJ1_eq : puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₁ V = J :=
    funext fun y ↦ puncturedInnerPot_congr_inner_and_holes_rcpf L hNf z₀ r_in (n + 1) H
      (a_ker * β) β W_bg hagree V y
  have hB0_c : Continuous B₀ := by
    dsimp only [B₀]; unfold puncturedOuterPot annulusOuterPot
    have hemb_s : Continuous (embedPuncturedShellVec L hNf z₀ r_in (n + 1) H 0) := by
      unfold embedPuncturedShellVec embedSubRegionChartVec
      refine continuous_pi fun idx ↦ ?_
      dsimp only
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have hse : Continuous (embedSingleShellVec L hNf z₀ r_in (n + 1) 0) :=
      (embedRegChartVec_laws L hNf (annulusBlockShell4D z₀ r_in (n + 1) 0)).1
    have hU_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
            (embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₀)
            (embedPuncturedToFullOut hNf z₀ r_in (n + 1) H W_out₀)))
          (embedSingleShellVec L hNf z₀ r_in (n + 1) 0
            (embedPuncturedShellVec L hNf z₀ r_in (n + 1) H 0 x₀))) :=
      (continuous_blockFibreGroupField L Nc Nf _).comp (hse.comp hemb_s)
    refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D_comp_rcpf hU_c p))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ Continuous.log
        ((continuous_stapledLinkKer_left (carrierRange L) (continuous_matrixPlaq L) (a_ker * β)
          ℓ (carrierOnto L (V ℓ))).comp hU_c)
        (fun _ ↦ (stapledLinkKer_pos (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) _ ℓ
          (carrierOnto L (V ℓ))).ne'))
  have hB1_c : Continuous B₁ := by
    dsimp only [B₁]; unfold puncturedOuterPot annulusOuterPot
    have hemb_s : Continuous (embedPuncturedShellVec L hNf z₀ r_in (n + 1) H 0) := by
      unfold embedPuncturedShellVec embedSubRegionChartVec
      refine continuous_pi fun idx ↦ ?_
      dsimp only
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have hse : Continuous (embedSingleShellVec L hNf z₀ r_in (n + 1) 0) :=
      (embedRegChartVec_laws L hNf (annulusBlockShell4D z₀ r_in (n + 1) 0)).1
    have hU_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
            (embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₁)
            (embedPuncturedToFullOut hNf z₀ r_in (n + 1) H W_out₁)))
          (embedSingleShellVec L hNf z₀ r_in (n + 1) 0
            (embedPuncturedShellVec L hNf z₀ r_in (n + 1) H 0 x₀))) :=
      (continuous_blockFibreGroupField L Nc Nf _).comp (hse.comp hemb_s)
    refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D_comp_rcpf hU_c p))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ Continuous.log
        ((continuous_stapledLinkKer_left (carrierRange L) (continuous_matrixPlaq L) (a_ker * β)
          ℓ (carrierOnto L (V ℓ))).comp hU_c)
        (fun _ ↦ (stapledLinkKer_pos (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) _ ℓ
          (carrierOnto L (V ℓ))).ne'))
  have hJ0_c : Continuous J := by
    unfold J puncturedInnerPot
    have hU_c : Continuous (fun y_n : Fin (D (n + 1)) → ℝ ↦
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in (n + 1) H (n + 1)) y_n)) :=
      (continuous_blockFibreGroupField L Nc Nf _).comp
        (embedRegChartVec_laws L hNf (puncturedShell4D z₀ r_in (n + 1) H (n + 1))).1
    have hjac_c : Continuous (fun y_n : Fin (D (n + 1)) → ℝ ↦
        ∑ idx : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf
            (puncturedShell4D z₀ r_in (n + 1) H (n + 1)))),
          Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
            (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice y_n idx)))))) :=
      continuous_finsetSum _ fun idx _ ↦ Continuous.log
        (continuous_const.max ((continuous_jacEucl (carrierRange L)
          (isClosed_carrierRange L)).comp
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))))
        (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num) _) (le_max_left _ _)).ne')
    exact ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D_comp_rcpf hU_c p))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ Continuous.log
        ((continuous_stapledLinkKer_left (carrierRange L) (continuous_matrixPlaq L) (a_ker * β)
          ℓ (carrierOnto L (V ℓ))).comp hU_c)
        (fun _ ↦ (stapledLinkKer_pos (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) _ ℓ
          (carrierOnto L (V ℓ))).ne'))).sub hjac_c
  have hA0_c : ∀ k < n + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2 := fun k _ ↦ by
    unfold A puncturedLayerCoupling
    have hU_c : Continuous (fun q : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
            (embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₀) (fun _ ↦ 1)))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in (n + 1) H (k + 1)) q.1 +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in (n + 1) H k) q.2)) :=
      (continuous_blockFibreGroupField L Nc Nf _).comp
        (((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
          ((embedRegChartVec_laws L hNf _).1.comp continuous_snd))
    have hjac_c : Continuous (fun q : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        ∑ idx : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf
            (puncturedShell4D z₀ r_in (n + 1) H k))),
          Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
            (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice q.2 idx)))))) :=
      continuous_finsetSum _ fun idx _ ↦ Continuous.log
        (continuous_const.max ((continuous_jacEucl (carrierRange L)
          (isClosed_carrierRange L)).comp
          ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_snd))))
        (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num) _) (le_max_left _ _)).ne')
    exact ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D_comp_rcpf hU_c p))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ Continuous.log
        ((continuous_stapledLinkKer_left (carrierRange L) (continuous_matrixPlaq L) (a_ker * β)
          ℓ (carrierOnto L (V ℓ))).comp hU_c)
        (fun _ ↦ (stapledLinkKer_pos (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) _ ℓ
          (carrierOnto L (V ℓ))).ne'))).sub hjac_c
  have hflat1 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₁) 0 (n + 1) J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW1_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₁ V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₁ V z₁,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₁ V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_p), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hJ1_eq, hA1_eq, hnorm_e] at h1; dsimp only [B₁] at h1 ⊢; linarith
  have hflat0 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₀) 0 (n + 1) J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW0_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₀ V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₀ V z₁,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₀ V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_p), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1; dsimp only [J, A, B₀] at h1 ⊢; linarith
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
    fun k hk y y' hy hy' x x' hx hx' ↦
      puncturedLayerCoupling_cleanActive_crossLip_le L hNf z₀ r_in (n + 1) H
        ha_nn hβ hralign W_bg W_out₀ V hk
        (fun ℓ _ h1p _ η hη σ ↦
          halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ℓ
            (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h1p⟩) η hη σ)
        hcollar_cap y y' hy hy' x x' hx hx'
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hresp := boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat
    hlt hκ_pos hℓ_nn hlam_nn hLG n hA0_c hX hB0_c hB1_c hB_diff hflat0 hflat1 hJ0_c hG_c hG_lip
  have hφ_c : Continuous (fun x_p : Fin (regBlockFibreDim L hNf Λ_p) → ℝ ↦
      G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) :=
    hG_c.comp ((continuous_flatHead D (n + 1)).comp
      (continuous_pi fun j ↦ continuous_apply (e.symm j)))
  have hrw1 := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
    (a_ker * β) β W_bg W_out₁ V hW1_c hφ_c
  have hrw0 := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
    (a_ker * β) β W_bg W_out₀ V hW0_c hφ_c
  dsimp only at hrw1 hrw0
  have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
      G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
      fun z ↦ G_in (flatHead D (n + 1) z) := by
    funext z; congr 2; funext j; rw [e.apply_symm_apply]
  rw [hJ1_eq, hA1_eq, hcomp_e] at hrw1
  rw [hcomp_e] at hrw0
  rw [hrw1, hrw0]
  exact hresp

set_option maxHeartbeats 800000 in
-- product-box Fubini factorization over sub-region and complement chart coordinates
/-- **`RCPF2` (`regStapledChart_subRegion_marginal_expect_le`).**
    Fubini sub-region marginal reduction on `regStapledChartNegLogDensity`: whenever `Λ_sub ⊆ Λ`
    and a continuous observable `φ` depending only on `Λ_sub`-coordinates has conditional
    `boxProbExpect` on `Λ_sub` bounded by a continuous outer function `B_fn y_r` for every
    `y_r ∈ [-r_sf, r_sf]^{D_{Λ \ Λ_sub}}`, its `boxProbExpect` on `Λ` is bounded by
    `boxProbExpect` of `B_fn ∘ proj_rest` on `Λ`. -/
theorem regStapledChart_subRegion_marginal_expect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ_sub Λ : Finset (Site4D Nc)} (hsub : Λ_sub ⊆ Λ)
    {a β r_sf : ℝ} (hr_pos : 0 < r_sf)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (hH_Λ_c : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V))
    {φ : (Fin (regBlockFibreDim L hNf Λ_sub) → ℝ) → ℝ} (hφ_c : Continuous φ)
    {B_fn : (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) → ℝ} (hB_c : Continuous B_fn)
    (hcond_le : ∀ y_r : Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ,
      (∀ j, y_r j ∈ Set.Icc (-r_sf) r_sf) →
      let W_bg_sub : NonTreeIn4D Nc Nf hNf Λ_sub → G := fun u ↦ W_bg_Λ ⟨u.1, hsub u.2⟩
      let W_out_sub : NonTreeOut4D Nc Nf hNf Λ_sub → G := fun v ↦
        if hr : fineBlock4D hNf v.1.1.1 ∈ Λ \ Λ_sub then
          liftFromCarrier L (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf (Λ \ Λ_sub) y_r) v.1.1)
        else
          W_out ⟨v.1, fun hΛ ↦ hr (Finset.mem_sdiff.mpr ⟨hΛ, v.2⟩)⟩
      Continuous (regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub W_out_sub V) ∧
      boxProbExpect (regBlockFibreDim L hNf Λ_sub) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub W_out_sub V) φ ≤ B_fn y_r) :
    let proj_sub : (Fin (regBlockFibreDim L hNf Λ) → ℝ) →
        (Fin (regBlockFibreDim L hNf Λ_sub) → ℝ) :=
      fun x_Λ idx ↦
        let p := (annulusCoordPairEquiv4D L hNf Λ_sub).symm idx
        x_Λ (annulusCoordPairEquiv4D L hNf Λ (⟨p.1.1, hsub p.1.2⟩, p.2))
    let proj_rest : (Fin (regBlockFibreDim L hNf Λ) → ℝ) →
        (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) :=
      fun x_Λ idx ↦
        let p := (annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub)).symm idx
        x_Λ (annulusCoordPairEquiv4D L hNf Λ (⟨p.1.1, (Finset.mem_sdiff.mp p.1.2).1⟩, p.2))
    boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V)
      (fun x_Λ ↦ φ (proj_sub x_Λ)) ≤
    boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V)
      (fun x_Λ ↦ B_fn (proj_rest x_Λ)) := by
  intro proj_sub proj_rest
  let Λ_rest := Λ \ Λ_sub
  let D_Λ := regBlockFibreDim L hNf Λ
  let D_sub := regBlockFibreDim L hNf Λ_sub
  let D_rest := regBlockFibreDim L hNf Λ_rest
  let m := blockFibreLieDim L
  have hlt : -r_sf < r_sf := by linarith
  let e_nt : NonTreeIn4D Nc Nf hNf Λ ≃
      NonTreeIn4D Nc Nf hNf Λ_sub ⊕ NonTreeIn4D Nc Nf hNf Λ_rest :=
    { toFun := fun u ↦
        if hs : fineBlock4D hNf u.1.1.1 ∈ Λ_sub then Sum.inl ⟨u.1, hs⟩
        else Sum.inr ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hs⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl u => ⟨u.1, hsub u.2⟩
        | Sum.inr u => ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
      left_inv := fun u ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl u => dsimp only; rw [rcse_dite_pos u.2]
        | inr u => dsimp only; rw [rcse_dite_neg (Finset.mem_sdiff.mp u.2).2] }
  let e_split : Fin D_Λ ≃ Fin (D_rest + D_sub) :=
    (annulusCoordPairEquiv4D L hNf Λ).symm.trans
      ((((e_nt.prodCongr (Equiv.refl (Fin m))).trans
        (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumComm _ _)).trans
        (((annulusCoordPairEquiv4D L hNf Λ_rest).sumCongr
          (annulusCoordPairEquiv4D L hNf Λ_sub)).trans finSumFinEquiv))
  have hemb_split : ∀ (y_r : Fin D_rest → ℝ) (x_s : Fin D_sub → ℝ),
      embedRegChartVec L hNf Λ (fun i ↦ Fin.append y_r x_s (e_split i)) =
        embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r ∧
      proj_sub (fun i ↦ Fin.append y_r x_s (e_split i)) = x_s ∧
      proj_rest (fun i ↦ Fin.append y_r x_s (e_split i)) = y_r := fun y_r x_s ↦ by
    refine ⟨?_, ?_, ?_⟩
    · funext idx
      change embedRegChartVec L hNf Λ (fun i ↦ Fin.append y_r x_s (e_split i)) idx =
        embedRegChartVec L hNf Λ_sub x_s idx + embedRegChartVec L hNf Λ_rest y_r idx
      unfold embedRegChartVec coordBlockSlice; dsimp only
      generalize hw : (nonTreeIndexEquiv Nc Nf).symm _ = w
      set r_rem : Fin m := ⟨idx.1 % m, Nat.mod_lt _ (blockFibreLieDim_pos L)⟩
      by_cases hΛ : fineBlock4D hNf w.1.1 ∈ Λ
      · rw [rcse_dite_pos hΛ]
        by_cases hS : fineBlock4D hNf w.1.1 ∈ Λ_sub
        · have hnotR : fineBlock4D hNf w.1.1 ∉ Λ_rest :=
            fun hr ↦ (Finset.mem_sdiff.mp hr).2 hS
          rw [rcse_dite_pos hS, rcse_dite_neg hnotR, add_zero]
          have he_ap : e_split (annulusCoordPairEquiv4D L hNf Λ (⟨w, hΛ⟩, r_rem)) =
              finSumFinEquiv (Sum.inr (annulusCoordPairEquiv4D L hNf Λ_sub (⟨w, hS⟩, r_rem))) := by
            dsimp only [e_split, Equiv.trans_apply]
            rw [Equiv.symm_apply_apply]
            simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
            dsimp only [e_nt, Equiv.coe_fn_mk]
            rw [rcse_dite_pos hS]; rfl
          change Fin.append y_r x_s (e_split (annulusCoordPairEquiv4D L hNf Λ (⟨w, hΛ⟩, r_rem))) =
            x_s (annulusCoordPairEquiv4D L hNf Λ_sub (⟨w, hS⟩, r_rem))
          rw [he_ap, finSumFinEquiv_apply_right, Fin.append_right]
        · have hR : fineBlock4D hNf w.1.1 ∈ Λ_rest := Finset.mem_sdiff.mpr ⟨hΛ, hS⟩
          rw [rcse_dite_neg hS, rcse_dite_pos hR, zero_add]
          have he_ap : e_split (annulusCoordPairEquiv4D L hNf Λ (⟨w, hΛ⟩, r_rem)) =
              finSumFinEquiv (Sum.inl (annulusCoordPairEquiv4D L hNf Λ_rest (⟨w, hR⟩, r_rem))) := by
            dsimp only [e_split, Equiv.trans_apply]
            rw [Equiv.symm_apply_apply]
            simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
            dsimp only [e_nt, Equiv.coe_fn_mk]
            rw [rcse_dite_neg hS]; rfl
          change Fin.append y_r x_s (e_split (annulusCoordPairEquiv4D L hNf Λ (⟨w, hΛ⟩, r_rem))) =
            y_r (annulusCoordPairEquiv4D L hNf Λ_rest (⟨w, hR⟩, r_rem))
          rw [he_ap, finSumFinEquiv_apply_left, Fin.append_left]
      · have hnotS : fineBlock4D hNf w.1.1 ∉ Λ_sub := fun hs ↦ hΛ (hsub hs)
        have hnotR : fineBlock4D hNf w.1.1 ∉ Λ_rest :=
          fun hr ↦ hΛ (Finset.mem_sdiff.mp hr).1
        rw [rcse_dite_neg hΛ, rcse_dite_neg hnotS, rcse_dite_neg hnotR, add_zero]
    · funext idx; dsimp only [proj_sub]
      set p := (annulusCoordPairEquiv4D L hNf Λ_sub).symm idx
      have he_ap : e_split (annulusCoordPairEquiv4D L hNf Λ (⟨p.1.1, hsub p.1.2⟩, p.2)) =
          finSumFinEquiv (Sum.inr (annulusCoordPairEquiv4D L hNf Λ_sub (p.1, p.2))) := by
        dsimp only [e_split, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply]
        simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        dsimp only [e_nt, Equiv.coe_fn_mk]
        rw [rcse_dite_pos p.1.2]; rfl
      rw [he_ap, finSumFinEquiv_apply_right, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
    · funext idx; dsimp only [proj_rest]
      set p := (annulusCoordPairEquiv4D L hNf Λ_rest).symm idx
      have he_ap : e_split (annulusCoordPairEquiv4D L hNf Λ
          (⟨p.1.1, (Finset.mem_sdiff.mp p.1.2).1⟩, p.2)) =
          finSumFinEquiv (Sum.inl (annulusCoordPairEquiv4D L hNf Λ_rest (p.1, p.2))) := by
        dsimp only [e_split, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply]
        simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        dsimp only [e_nt, Equiv.coe_fn_mk]
        rw [rcse_dite_neg (Finset.mem_sdiff.mp p.1.2).2]; rfl
      rw [he_ap, finSumFinEquiv_apply_left, Fin.append_left, Prod.mk.eta, Equiv.apply_symm_apply]
  let W_bg_sub : NonTreeIn4D Nc Nf hNf Λ_sub → G := fun u ↦ W_bg_Λ ⟨u.1, hsub u.2⟩
  let W_out_of : (Fin D_rest → ℝ) → NonTreeOut4D Nc Nf hNf Λ_sub → G := fun y_r v ↦
    if hr : fineBlock4D hNf v.1.1.1 ∈ Λ_rest then
      liftFromCarrier L (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ_rest y_r) v.1.1)
    else
      W_out ⟨v.1, fun hΛ ↦ hr (Finset.mem_sdiff.mpr ⟨hΛ, v.2⟩)⟩
  have hH_fact : ∀ (y_r : Fin D_rest → ℝ) (x_s : Fin D_sub → ℝ),
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V
        (fun i ↦ Fin.append y_r x_s (e_split i)) =
      regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub (W_out_of y_r) V x_s -
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ_rest y_r) := fun y_r x_s ↦ by
    let H := carrierRange L
    set V_bg_Λ := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    set V_bg_s := nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of y_r))
    have hU_eq : blockFibreGroupField L Nc Nf V_bg_Λ
        (embedRegChartVec L hNf Λ (fun i ↦ Fin.append y_r x_s (e_split i))) =
      blockFibreGroupField L Nc Nf V_bg_s (embedRegChartVec L hNf Λ_sub x_s) := by
      rw [(hemb_split y_r x_s).1]; funext e
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases hS : fineBlock4D hNf e.1 ∈ Λ_sub
        · have hnotR : fineBlock4D hNf e.1 ∉ Λ_rest :=
            fun hr ↦ (Finset.mem_sdiff.mp hr).2 hS
          have hslice_R :
              blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_rest y_r) e = 0 := by
            ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
            rw [rcse_dite_pos he,
              coordBlockSlice_embedRegChartVec_out L hNf Λ_rest y_r ⟨e, he⟩ hnotR]
            rfl
          have hslice_add : blockFibreEuclField L Nc Nf
              (embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r) e =
              blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_sub x_s) e := by
            have hlin : blockFibreEuclField L Nc Nf
                (embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r) e =
                blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_sub x_s) e +
                  blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_rest y_r) e := by
              ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
              simp only [rcse_dite_pos he, PiLp.add_apply]; rfl
            rw [hlin, hslice_R, add_zero]
          have hbg_e : V_bg_Λ e = V_bg_s e := by
            dsimp [V_bg_Λ, V_bg_s, nonTreeBgToGroupField, extendTreeOne]
            rw [rcse_dite_pos he, rcse_dite_pos he]; unfold patchNonTree
            rw [rcse_dite_pos (hsub hS), rcse_dite_pos hS]
          unfold blockFibreGroupField; rw [hbg_e, hslice_add]
        · have hslice_S : blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_sub x_s) e = 0 := by
            ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
            rw [rcse_dite_pos he,
              coordBlockSlice_embedRegChartVec_out L hNf Λ_sub x_s ⟨e, he⟩ hS]
            rfl
          have hslice_add : blockFibreEuclField L Nc Nf
              (embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r) e =
              blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_rest y_r) e := by
            have hlin : blockFibreEuclField L Nc Nf
                (embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r) e =
                blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_sub x_s) e +
                  blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ_rest y_r) e := by
              ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
              simp only [rcse_dite_pos he, PiLp.add_apply]; rfl
            rw [hlin, hslice_S, zero_add]
          rw [((embedRegChartVec_laws L hNf Λ_sub).2.2.2.2.2 V_bg_s x_s e hS).2]
          dsimp [V_bg_s, nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos he]
          unfold patchNonTree; rw [rcse_dite_neg hS]; dsimp [W_out_of]
          by_cases hR : fineBlock4D hNf e.1 ∈ Λ_rest
          · rw [rcse_dite_pos hR, (liftFromCarrier_laws L).2]
            unfold blockFibreGroupField; rw [hslice_add]
          · rw [rcse_dite_neg hR]
            have hnotΛ : fineBlock4D hNf e.1 ∉ Λ :=
              fun hΛ ↦ hR (Finset.mem_sdiff.mpr ⟨hΛ, hS⟩)
            rw [show blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r) e =
              blockFibreGroupField L Nc Nf V_bg_Λ (embedRegChartVec L hNf Λ_rest y_r) e from by
                unfold blockFibreGroupField; rw [hslice_add]]
            rw [((embedRegChartVec_laws L hNf Λ_rest).2.2.2.2.2 V_bg_Λ y_r e hR).2]
            dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos he]
            unfold patchNonTree; rw [rcse_dite_neg hnotΛ]
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        simp only [rcse_dite_neg he, expEucl_zero, mul_one]
        dsimp [V_bg_Λ, V_bg_s, nonTreeBgToGroupField, extendTreeOne]; simp [rcse_dite_neg he]
    have hjac_add : haarJacobianChartSum L Nc Nf
        (embedRegChartVec L hNf Λ (fun i ↦ Fin.append y_r x_s (e_split i))) =
      haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ_sub x_s) +
        haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ_rest y_r) := by
      rw [(hemb_split y_r x_s).1]; unfold haarJacobianChartSum
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hhalf_le1 : ((1 / 2 : ℝ) ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h0_slice : ∀ {Λ' : Finset (Site4D Nc)} (v : Fin (regBlockFibreDim L hNf Λ') → ℝ),
          fineBlock4D hNf ((nonTreeIndexEquiv Nc Nf).symm k).1.1 ∉ Λ' →
          WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ' v) k) = 0 :=
        fun {Λ'} v hnot ↦ by
          have hk_sym : k = nonTreeIndexEquiv Nc Nf ((nonTreeIndexEquiv Nc Nf).symm k) :=
            (Equiv.apply_symm_apply _ k).symm
          rw [hk_sym, coordBlockSlice_embedRegChartVec_out L hNf Λ' v _ hnot]
          rfl
      have hadd_slice : WithLp.toLp 2 (coordBlockSlice
            (embedRegChartVec L hNf Λ_sub x_s + embedRegChartVec L hNf Λ_rest y_r) k) =
          WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ_sub x_s) k) +
            WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ_rest y_r) k) := by
        apply PiLp.ext; intro r; rfl
      rw [hadd_slice]
      by_cases hS : fineBlock4D hNf ((nonTreeIndexEquiv Nc Nf).symm k).1.1 ∈ Λ_sub
      · have hnotR : fineBlock4D hNf ((nonTreeIndexEquiv Nc Nf).symm k).1.1 ∉ Λ_rest :=
          fun hr ↦ (Finset.mem_sdiff.mp hr).2 hS
        rw [h0_slice y_r hnotR, add_zero, map_zero, haarExpJacobian_zero,
          max_eq_right hhalf_le1, Real.log_one, add_zero]
      · rw [h0_slice x_s hS, zero_add, map_zero, haarExpJacobian_zero,
          max_eq_right hhalf_le1, Real.log_one, zero_add]
    rw [regStapledChartNegLogDensity_eq_parts_rcpf,
      regStapledChartNegLogDensity_eq_parts_rcpf, hU_eq, hjac_add]
    ring
  have hproj_s_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦ φ (proj_sub x_Λ)) :=
    hφ_c.comp (continuous_pi fun _ ↦ continuous_apply _)
  have hproj_r_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦ B_fn (proj_rest x_Λ)) :=
    hB_c.comp (continuous_pi fun _ ↦ continuous_apply _)
  let H_flat : (Fin (D_rest + D_sub) → ℝ) → ℝ :=
    fun z ↦ regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V (fun i ↦ z (e_split i))
  let φ_flat : (Fin (D_rest + D_sub) → ℝ) → ℝ :=
    fun z ↦ φ (proj_sub (fun i ↦ z (e_split i)))
  let B_flat : (Fin (D_rest + D_sub) → ℝ) → ℝ :=
    fun z ↦ B_fn (proj_rest (fun i ↦ z (e_split i)))
  have hsub_c : Continuous (fun (z : Fin (D_rest + D_sub) → ℝ) (i : Fin D_Λ) ↦ z (e_split i)) :=
    continuous_pi fun i ↦ continuous_apply (e_split i)
  have hHf_c : Continuous H_flat := hH_Λ_c.comp hsub_c
  have hφf_c : Continuous φ_flat := hproj_s_c.comp hsub_c
  have hBf_c : Continuous B_flat := hproj_r_c.comp hsub_c
  have hre_φ := boxProbExpect_reindex hlt.le e_split (W := H_flat) (φ := φ_flat) hHf_c hφf_c
  have hre_B := boxProbExpect_reindex hlt.le e_split (W := H_flat) (φ := B_flat) hHf_c hBf_c
  have hH_sym : (fun x : Fin D_Λ → ℝ ↦ H_flat (fun j ↦ x (e_split.symm j))) =
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V := by
    funext x; dsimp [H_flat]; congr 1; funext i; simp
  have hφ_sym : (fun x : Fin D_Λ → ℝ ↦ φ_flat (fun j ↦ x (e_split.symm j))) =
      fun x_Λ ↦ φ (proj_sub x_Λ) := by
    funext x; dsimp [φ_flat]; congr 1; funext idx; dsimp [proj_sub]; simp
  have hB_sym : (fun x : Fin D_Λ → ℝ ↦ B_flat (fun j ↦ x (e_split.symm j))) =
      fun x_Λ ↦ B_fn (proj_rest x_Λ) := by
    funext x; dsimp [B_flat]; congr 1; funext idx; dsimp [proj_rest]; simp
  rw [hH_sym, hφ_sym] at hre_φ
  rw [hH_sym, hB_sym] at hre_B
  rw [hre_φ, hre_B]
  unfold boxProbExpect
  have hZ_pos : 0 < boxIterIntegral (D_rest + D_sub) (-r_sf) r_sf
      (fun z ↦ Real.exp (-H_flat z)) :=
    boxIterIntegral_pos_of_continuous_pos hlt (D_rest + D_sub)
      (Real.continuous_exp.comp hHf_c.neg) fun _ _ ↦ Real.exp_pos _
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  rw [boxIterIntegral_append_split
      (f := fun x ↦ φ_flat x * Real.exp (-H_flat x)) hlt.le D_rest D_sub
      (hφf_c.mul (Real.continuous_exp.comp hHf_c.neg)),
    boxIterIntegral_append_split
      (f := fun x ↦ B_flat x * Real.exp (-H_flat x)) hlt.le D_rest D_sub
      (hBf_c.mul (Real.continuous_exp.comp hHf_c.neg))]
  have hout_φ_c : Continuous (fun y_r : Fin D_rest → ℝ ↦
      boxIterIntegral D_sub (-r_sf) r_sf
        (fun x_s ↦ φ_flat (Fin.append y_r x_s) * Real.exp (-H_flat (Fin.append y_r x_s)))) :=
    continuous_boxIterIntegral_parameter D_sub (-r_sf) r_sf
      ((hφf_c.mul (Real.continuous_exp.comp hHf_c.neg)).comp
        (continuous_append_pair D_rest D_sub))
  have hout_B_c : Continuous (fun y_r : Fin D_rest → ℝ ↦
      boxIterIntegral D_sub (-r_sf) r_sf
        (fun x_s ↦ B_flat (Fin.append y_r x_s) * Real.exp (-H_flat (Fin.append y_r x_s)))) :=
    continuous_boxIterIntegral_parameter D_sub (-r_sf) r_sf
      ((hBf_c.mul (Real.continuous_exp.comp hHf_c.neg)).comp
        (continuous_append_pair D_rest D_sub))
  refine boxIterIntegral_mono_on_box_rcpf D_rest hr_pos.le hout_φ_c hout_B_c fun y_r hy_r ↦ ?_
  obtain ⟨hHs_c, hB_yr⟩ := hcond_le y_r hy_r
  set J_yr := Real.exp (haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ_rest y_r))
  have hJ_pos : 0 < J_yr := Real.exp_pos _
  have hfn_φ : (fun x_s : Fin D_sub → ℝ ↦
      φ_flat (Fin.append y_r x_s) * Real.exp (-H_flat (Fin.append y_r x_s))) =
      fun x_s ↦ J_yr * (φ x_s *
        Real.exp (-regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub (W_out_of y_r) V x_s)) :=
    funext fun x_s ↦ by
      dsimp only [φ_flat, H_flat, J_yr]
      rw [(hemb_split y_r x_s).2.1, hH_fact y_r x_s, neg_sub, Real.exp_sub, div_eq_mul_inv,
        ← Real.exp_neg]; ring
  have hfn_B : (fun x_s : Fin D_sub → ℝ ↦
      B_flat (Fin.append y_r x_s) * Real.exp (-H_flat (Fin.append y_r x_s))) =
      fun x_s ↦ (J_yr * B_fn y_r) *
        Real.exp (-regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub (W_out_of y_r) V x_s) :=
    funext fun x_s ↦ by
      dsimp only [B_flat, H_flat, J_yr]
      rw [(hemb_split y_r x_s).2.2, hH_fact y_r x_s, neg_sub, Real.exp_sub, div_eq_mul_inv,
        ← Real.exp_neg]; ring
  have hf1_c : Continuous (fun x_s ↦ φ x_s *
      Real.exp (-regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub (W_out_of y_r) V x_s)) :=
    hφ_c.mul (Real.continuous_exp.comp hHs_c.neg)
  have hf2_c : Continuous (fun x_s ↦
      Real.exp (-regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub (W_out_of y_r) V x_s)) :=
    Real.continuous_exp.comp hHs_c.neg
  rw [hfn_φ, hfn_B, boxIterIntegral_const_mul' hlt.le D_sub J_yr hf1_c,
    boxIterIntegral_const_mul' hlt.le D_sub (J_yr * B_fn y_r) hf2_c]
  change boxProbExpect D_sub (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub (W_out_of y_r) V) φ ≤
    B_fn y_r at hB_yr
  unfold boxProbExpect at hB_yr
  have hZs_pos : 0 < boxIterIntegral D_sub (-r_sf) r_sf
      (fun x_s ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ_sub a β W_bg_sub
        (W_out_of y_r) V x_s)) :=
    boxIterIntegral_pos_of_continuous_pos hlt D_sub hf2_c fun _ _ ↦ Real.exp_pos _
  have hle_s := mul_le_mul_of_nonneg_left ((div_le_iff₀ hZs_pos).mp hB_yr) hJ_pos.le
  linarith

/-!
## Section 3 (`RCPF3`): Non-Tree Link `pairDeficit` Quadratic Bound, Task A1 Free-Hole
   Equipartition around Root 952's `U_sm`, and Flat Degenerate Instance
-/

/-- **`RCPF3` (`pairDeficit_regChartLink_le_half_coord_sq`).**
    At any interior non-tree link `u : NonTreeIn4D Nc Nf hNf Λ`, `pairDeficit` between `W_bg_Λ u`
    and `liftFromCarrier L` of the regional chart group field is continuous in `x_Λ` and bounded
    everywhere by `(1 / 2)` times the sum of squares of `u`'s `m` Lie-chart coordinates. -/
theorem pairDeficit_regChartLink_le_half_coord_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (u : NonTreeIn4D Nc Nf hNf Λ) :
    let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    let g_def : (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ :=
      fun x_Λ ↦ pairDeficit L.carrier.rep (W_bg_Λ u)
        (liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf Λ x_Λ) u.1.1))
    Continuous g_def ∧
    (∀ x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      g_def x_Λ = (1 / 2 : ℝ) *
        frobNorm ((expEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (fun r : Fin (blockFibreLieDim L) ↦
            x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))))).1.1 - 1) ^ 2) ∧
    (∀ x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      g_def x_Λ ≤ (1 / 2 : ℝ) *
        ∑ r : Fin (blockFibreLieDim L), (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2) := by
  intro V_bg g_def
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  have hslice_eq : ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x_Λ) u.1.1 =
        WithLp.toLp 2 (fun r : Fin m ↦ x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) :=
    fun x_Λ ↦ by
      ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [rcse_dite_pos u.1.2, coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ u.1 u.2]
      rfl
  have hV_u : V_bg u.1.1 = carrierOnto L (W_bg_Λ u) := by
    dsimp only [V_bg, nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos u.1.2]
    unfold patchNonTree; rw [rcse_dite_pos u.2]
  have hid_pt : ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      g_def x_Λ = (1 / 2 : ℝ) *
        frobNorm ((expEucl H hCl (WithLp.toLp 2 (fun r : Fin m ↦
          x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))))).1.1 - 1) ^ 2 := fun x_Λ ↦ by
    dsimp only [g_def, pairDeficit]
    have hch : charPlaq G L.carrier.rep ((W_bg_Λ u)⁻¹ *
        liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf Λ x_Λ) u.1.1)) =
      L.carrier.wilsonPlaq ((W_bg_Λ u)⁻¹ *
        liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf Λ x_Λ) u.1.1)) := rfl
    rw [hch, wilsonPlaq_eq_matrixPlaq L, map_mul, map_inv, (liftFromCarrier_laws L).2]
    unfold blockFibreGroupField; rw [hV_u, hslice_eq x_Λ, inv_mul_cancel_left]
    have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_rcse L
      (expEucl H hCl (WithLp.toLp 2 (fun r : Fin m ↦
        x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r)))))
    linarith
  have hg_c : Continuous g_def := by
    have hfn : g_def = fun x_Λ ↦ (L.repDim : ℝ) -
        matrixPlaq L (expEucl H hCl (WithLp.toLp 2 (fun r : Fin m ↦
          x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))))) := by
      funext x_Λ; rw [hid_pt x_Λ]
      have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_rcse L
        (expEucl H hCl (WithLp.toLp 2 (fun r : Fin m ↦
          x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r)))))
      linarith
    rw [hfn]
    exact continuous_const.sub ((continuous_matrixPlaq L).comp
      ((continuous_expEucl H hCl).comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))))
  refine ⟨hg_c, hid_pt, fun x_Λ ↦ ?_⟩
  rw [hid_pt x_Λ]
  set v_u : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun r : Fin m ↦ x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r)))
  set X_u : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (chartToLie H hCl v_u).1
  have hX_sk : X_uᴴ = -X_u := (chartToLie H hCl v_u).2.1
  have hX_fn : frobNorm X_u = ‖v_u‖ := frobNorm_chartToLie H hCl v_u
  have hfrob_tr : ∀ A B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      frobNorm (A + B) ≤ frobNorm A + frobNorm B := fun A B ↦ by
    have hcs := abs_frobInner_le_mul_rcse A B
    have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
        frobInner_add_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq]
      linarith [(abs_le.mp hcs).2]
    exact (abs_le_of_sq_le_sq' hsq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))).2
  have hunit_smul : ∀ (s : ℝ) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (NormedSpace.exp (s • X_u) * M) = frobNorm M := fun s M ↦ by
    have hsk : (s • X_u)ᴴ = -(s • X_u) := by
      rw [Matrix.conjTranspose_smul, star_trivial, hX_sk, smul_neg]
    have hct : (NormedSpace.exp (s • X_u))ᴴ = NormedSpace.exp (-(s • X_u)) := by
      have := Matrix.exp_conjTranspose (s • X_u); simpa [hsk] using this.symm
    have hU : (NormedSpace.exp (s • X_u))ᴴ * NormedSpace.exp (s • X_u) = 1 := by
      rw [hct, ← Matrix.exp_add_of_commute (-(s • X_u)) (s • X_u) (Commute.neg_left rfl),
        neg_add_cancel, NormedSpace.exp_zero]
    have hsq : frobNorm (NormedSpace.exp (s • X_u) * M) ^ 2 = frobNorm M ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      have hm_assoc : (NormedSpace.exp (s • X_u) * M)ᴴ * (NormedSpace.exp (s • X_u) * M) =
          Mᴴ * ((NormedSpace.exp (s • X_u))ᴴ * NormedSpace.exp (s • X_u)) * M := by
        rw [Matrix.conjTranspose_mul]
        noncomm_ring
      rw [hm_assoc, hU, Matrix.mul_one]
    nlinarith [frobNorm_nonneg (NormedSpace.exp (s • X_u) * M), frobNorm_nonneg M]
  -- N-step unitary telescoping exp(X_u) - 1 = sum_{k < N+1} exp(k/(N+1) X_u) (exp(1/(N+1) X_u) - 1)
  have hexp_N : ∀ N : ℕ, frobNorm (NormedSpace.exp X_u - 1) ≤
      ‖v_u‖ + ‖v_u‖ ^ 2 * Real.exp (‖v_u‖ / ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    set n_r : ℝ := ((N + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n_r := by dsimp [n_r]; positivity
    set A_N : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (1 / n_r) • X_u
    have hAN_fn : frobNorm A_N = ‖v_u‖ / n_r := by
      have hsq : frobNorm A_N ^ 2 = ((1 / n_r) * frobNorm X_u) ^ 2 := by
        rw [← frobInner_self_eq_frobNorm_sq A_N, mul_pow, ← frobInner_self_eq_frobNorm_sq X_u]
        dsimp [A_N]; unfold frobInner
        rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      have hrw : (1 / n_r) * frobNorm X_u = ‖v_u‖ / n_r := by rw [hX_fn]; ring
      rw [hrw] at hsq
      exact (sq_eq_sq₀ (frobNorm_nonneg _) (by positivity)).mp hsq
    have hstep_le : frobNorm (NormedSpace.exp A_N - 1) ≤
        ‖v_u‖ / n_r + (‖v_u‖ / n_r) ^ 2 * Real.exp (‖v_u‖ / n_r) := by
      have h1 := exp_sub_exp_sub_linear_bound A_N 0
      simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at h1
      have hsp : NormedSpace.exp A_N - 1 = A_N + (NormedSpace.exp A_N - 1 - A_N) := by abel
      rw [hsp]
      refine (hfrob_tr _ _).trans ?_
      rw [hAN_fn] at h1 ⊢
      linarith [show ‖v_u‖ / n_r * Real.exp (‖v_u‖ / n_r) * (‖v_u‖ / n_r) =
        (‖v_u‖ / n_r) ^ 2 * Real.exp (‖v_u‖ / n_r) by ring]
    have htel : ∀ k : ℕ,
        frobNorm (NormedSpace.exp (((k : ℝ) / n_r) • X_u) - 1) ≤
          (k : ℝ) * frobNorm (NormedSpace.exp A_N - 1) := by
      intro k; induction k with
      | zero => simp [NormedSpace.exp_zero, frobNorm_zero]
      | succ k ih =>
          have hadd_sm : (((k + 1 : ℕ) : ℝ) / n_r) • X_u =
              ((k : ℝ) / n_r) • X_u + A_N := by
            dsimp [A_N]; rw [← add_smul]; congr 1; push_cast; ring
          have hexp_a : NormedSpace.exp (((k : ℝ) / n_r) • X_u + A_N) =
              NormedSpace.exp (((k : ℝ) / n_r) • X_u) * NormedSpace.exp A_N :=
            Matrix.exp_add_of_commute _ _ (((Commute.refl X_u).smul_left _).smul_right _)
          have hid : NormedSpace.exp (((k : ℝ) / n_r) • X_u) * NormedSpace.exp A_N - 1 =
              (NormedSpace.exp (((k : ℝ) / n_r) • X_u) - 1) +
                NormedSpace.exp (((k : ℝ) / n_r) • X_u) * (NormedSpace.exp A_N - 1) := by
            noncomm_ring
          rw [hadd_sm, hexp_a, hid]
          refine (hfrob_tr _ _).trans ?_
          rw [hunit_smul ((k : ℝ) / n_r) (NormedSpace.exp A_N - 1)]
          push_cast; linarith
    have htop := htel (N + 1)
    have hdiv1 : (((N + 1 : ℕ) : ℝ) / n_r) = 1 := div_self hn_pos.ne'
    rw [hdiv1, one_smul] at htop
    have hm := (htop.trans (mul_le_mul_of_nonneg_left hstep_le hn_pos.le))
    have halg : n_r * (‖v_u‖ / n_r + (‖v_u‖ / n_r) ^ 2 * Real.exp (‖v_u‖ / n_r)) =
        ‖v_u‖ + ‖v_u‖ ^ 2 * Real.exp (‖v_u‖ / n_r) / n_r := by
      field_simp [hn_pos.ne']
    rwa [show ((N + 1 : ℕ) : ℝ) = n_r from rfl, halg] at hm
  have hexp_le_norm : frobNorm ((expEucl H hCl v_u).1.1 - 1) ≤ ‖v_u‖ := by
    change frobNorm (NormedSpace.exp X_u - 1) ≤ ‖v_u‖
    have hinv_t : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hdiv_t : Tendsto (fun N : ℕ ↦ ‖v_u‖ / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_t.const_mul ‖v_u‖
    have hrhs_t : Tendsto
        (fun N : ℕ ↦ ‖v_u‖ + ‖v_u‖ ^ 2 *
          Real.exp (‖v_u‖ / ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (‖v_u‖ + ‖v_u‖ ^ 2 * Real.exp 0 * 0)) := by
      have h1 : Tendsto (fun N : ℕ ↦ ‖v_u‖ ^ 2 *
          Real.exp (‖v_u‖ / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 (‖v_u‖ ^ 2 * Real.exp 0)) :=
        ((Real.continuous_exp.tendsto 0).comp hdiv_t).const_mul (‖v_u‖ ^ 2)
      have h2 : Tendsto (fun N : ℕ ↦ (‖v_u‖ ^ 2 *
          Real.exp (‖v_u‖ / ((N + 1 : ℕ) : ℝ))) * (((N + 1 : ℕ) : ℝ))⁻¹)
          atTop (𝓝 ((‖v_u‖ ^ 2 * Real.exp 0) * 0)) := h1.mul hinv_t
      simpa only [div_eq_mul_inv, mul_assoc] using tendsto_const_nhds.add h2
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_t (Eventually.of_forall hexp_N)
    simpa using hlim
  have hsq_le : frobNorm ((expEucl H hCl v_u).1.1 - 1) ^ 2 ≤ ‖v_u‖ ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) hexp_le_norm 2
  rw [EuclideanSpace.real_norm_sq_eq] at hsq_le
  dsimp [v_u] at hsq_le
  linarith

private lemma card_regCollar_and_active_le_rcpf {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) :
    (regCollarBlocks Nc 1 Λ).card ≤ 81 * Λ.card ∧
    (regActiveCoarseLinks Nc Λ).card ≤ 8 * Λ.card := by
  have hcol : regCollarBlocks Nc 1 Λ ⊆
      Λ.biUnion (fun z ↦ Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z w ≤ 1) :=
    fun w hw ↦ by
      obtain ⟨_, z, hz, hzw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_biUnion.mpr
        ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ w, siteInfDist_symm w z ▸ hzw⟩⟩
  have h1 : (regCollarBlocks Nc 1 Λ).card ≤ 81 * Λ.card :=
    (Finset.card_le_card hcol).trans (Finset.card_biUnion_le.trans (by
      calc ∑ z ∈ Λ, (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z w ≤ 1).card
          ≤ ∑ _z ∈ Λ, (2 * 1 + 1) ^ 4 :=
            Finset.sum_le_sum fun z _ ↦ card_ball_siteInfDist_le_rcse z 1
        _ = 81 * Λ.card := by simp; ring))
  exact ⟨h1, card_regActiveCoarseLinks_le Λ⟩

/-- Pointwise per-link, per-plaquette, and per-stapled-wire Frobenius shift bounds under a
    box-bounded chart vector `y ∈ [-r_sf, r_sf]^{D_Λ}` (`√m * r_sf ≤ 1 / 10`), completely
    independent of region cardinality `|Λ|`. -/
private lemma regChart_pointwise_box_shift_le_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {r_sf : ℝ} (hrsf_nn : 0 ≤ r_sf)
    (hrm_10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10)
    (V_bg : Link4D Nf → carrierRange L)
    {y : Fin (regBlockFibreDim L hNf Λ) → ℝ}
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) :
    let U_y := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)
    let r_m := Real.sqrt (blockFibreLieDim L : ℝ) * r_sf
    (∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D U_y p).1.1 - (plaquetteHolonomy4D V_bg p).1.1) ≤ 8 * r_m) ∧
    (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      frobNorm (((stapledPathHolonomy U_y ℓ η σ)⁻¹).1.1 -
        ((stapledPathHolonomy V_bg ℓ η σ)⁻¹).1.1) ≤ 20 * r_m) := by
  intro U_y r_m
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  have hrm_nn : 0 ≤ r_m := mul_nonneg (Real.sqrt_nonneg _) hrsf_nn
  have hfn_ct : ∀ M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ, frobNorm Mᴴ = frobNorm M :=
    fun M ↦ by
      have hsq : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
        rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
        unfold frobInner; rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
      nlinarith [frobNorm_nonneg Mᴴ, frobNorm_nonneg M]
  have hinv_diff_eq : ∀ (A B : H), frobNorm ((A⁻¹).1.1 - (B⁻¹).1.1) = frobNorm (A.1.1 - B.1.1) :=
    fun A B ↦ by
      have hA : (A⁻¹ : H).1.1 = A.1.1ᴴ := rfl
      have hB : (B⁻¹ : H).1.1 = B.1.1ᴴ := rfl
      rw [hA, hB, ← Matrix.conjTranspose_sub, hfn_ct]
  have hlink : ∀ e : Link4D Nf,
      frobNorm ((U_y e).1.1 - (V_bg e).1.1) ≤ 2 * r_m ∧
      frobNorm (((U_y e)⁻¹).1.1 - ((V_bg e)⁻¹).1.1) ≤ 2 * r_m := fun e ↦ by
    have hl : frobNorm ((U_y e).1.1 - (V_bg e).1.1) ≤ 2 * r_m := by
      dsimp only [U_y, blockFibreGroupField]
      set v_e := blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ y) e
      have hv_le : ‖v_e‖ ≤ r_m := by
        dsimp only [v_e, blockFibreEuclField, extendTreeZero, nonTreeVecToEucl]
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [rcse_dite_pos he]
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ y)
              (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))‖ ^ 2 ≤ r_m ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            dsimp only [r_m]
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            have heb := (embedRegChartVec_laws L hNf Λ).2.2.2.1 hrsf_nn y hy
            calc ∑ r : Fin m, (coordBlockSlice (embedRegChartVec L hNf Λ y)
                  (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r) ^ 2
                ≤ ∑ _r : Fin m, r_sf ^ 2 := Finset.sum_le_sum fun r _ ↦ by
                  unfold coordBlockSlice
                  exact (sq_abs _).symm.trans_le
                    (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (heb _)) 2)
              _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          exact (abs_le_of_sq_le_sq' hsq hrm_nn).2
        · rw [rcse_dite_neg he, norm_zero]; exact hrm_nn
      have hm : frobNorm ((V_bg e * expEucl H hCl v_e).1.1 - (V_bg e).1.1) =
          frobNorm ((expEucl H hCl v_e).1.1 - 1) := by
        have h1 : (V_bg e * expEucl H hCl v_e).1.1 - (V_bg e).1.1 =
            (V_bg e).1.1 * ((expEucl H hCl v_e).1.1 - 1) := by
          change (V_bg e).1.1 * (expEucl H hCl v_e).1.1 - (V_bg e).1.1 = _
          rw [Matrix.mul_sub, Matrix.mul_one]
        rw [h1, frobNorm_unitary_mul_left (V_bg e).1]
      have hexp := expEucl_sub_one_le H hCl (hv_le.trans hrm_10)
      rw [hm]; linarith
    exact ⟨hl, by rw [hinv_diff_eq]; exact hl⟩
  have hplaq : ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D U_y p).1.1 - (plaquetteHolonomy4D V_bg p).1.1) ≤ 8 * r_m :=
    fun p ↦ by
      let e1 := (p.1, p.2.1.1)
      let e2 := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      let e3 := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      let e4 := (p.1, p.2.1.2)
      unfold plaquetteHolonomy4D; dsimp only
      have m1 : frobNorm ((U_y e1 * U_y e2).1.1 - (V_bg e1 * V_bg e2).1.1) ≤
          frobNorm ((U_y e1).1.1 - (V_bg e1).1.1) + frobNorm ((U_y e2).1.1 - (V_bg e2).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf (U_y e1).1 (V_bg e1).1 (U_y e2).1 (V_bg e2).1
      have m2 : frobNorm (((U_y e1 * U_y e2) * (U_y e3)⁻¹).1.1 -
            ((V_bg e1 * V_bg e2) * (V_bg e3)⁻¹).1.1) ≤
          frobNorm ((U_y e1 * U_y e2).1.1 - (V_bg e1 * V_bg e2).1.1) +
            frobNorm (((U_y e3)⁻¹).1.1 - ((V_bg e3)⁻¹).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf ((U_y e1 * U_y e2).1) ((V_bg e1 * V_bg e2).1)
          ((U_y e3)⁻¹).1 ((V_bg e3)⁻¹).1
      have m3 : frobNorm ((((U_y e1 * U_y e2) * (U_y e3)⁻¹) * (U_y e4)⁻¹).1.1 -
            (((V_bg e1 * V_bg e2) * (V_bg e3)⁻¹) * (V_bg e4)⁻¹).1.1) ≤
          frobNorm (((U_y e1 * U_y e2) * (U_y e3)⁻¹).1.1 -
            ((V_bg e1 * V_bg e2) * (V_bg e3)⁻¹).1.1) +
            frobNorm (((U_y e4)⁻¹).1.1 - ((V_bg e4)⁻¹).1.1) :=
        unitary_mul_diff_frobNorm_le_rcpf
          (((U_y e1 * U_y e2) * (U_y e3)⁻¹).1) (((V_bg e1 * V_bg e2) * (V_bg e3)⁻¹).1)
          ((U_y e4)⁻¹).1 ((V_bg e4)⁻¹).1
      linarith [(hlink e1).1, (hlink e2).1, (hlink e3).2, (hlink e4).2]
  have hcond : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
      frobNorm ((condStepHol U_y z μ b).1.1 - (condStepHol V_bg z μ b).1.1) ≤ 2 * r_m :=
    fun z μ b ↦ by
      cases b
      · simp [condStepHol, hrm_nn]
      · exact (hlink (z, μ)).1
  have hstap : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      frobNorm (((stapledPathHolonomy U_y ℓ η σ)⁻¹).1.1 -
        ((stapledPathHolonomy V_bg ℓ η σ)⁻¹).1.1) ≤ 20 * r_m := fun ℓ η σ ↦ by
    rw [hinv_diff_eq]
    have hfwd : ∀ s0 : Site4D Nf,
        frobNorm ((fwdTransPath U_y s0 η σ).1.1 - (fwdTransPath V_bg s0 η σ).1.1) ≤ 8 * r_m :=
      fun s0 ↦ by
        set s1 := condStepSite s0 (σ 0) (η (σ 0))
        set s2 := condStepSite s1 (σ 1) (η (σ 1))
        set s3 := condStepSite s2 (σ 2) (η (σ 2))
        unfold fwdTransPath; dsimp only
        set c0y := condStepHol U_y s0 (σ 0) (η (σ 0))
        set c0b := condStepHol V_bg s0 (σ 0) (η (σ 0))
        set c1y := condStepHol U_y s1 (σ 1) (η (σ 1))
        set c1b := condStepHol V_bg s1 (σ 1) (η (σ 1))
        set c2y := condStepHol U_y s2 (σ 2) (η (σ 2))
        set c2b := condStepHol V_bg s2 (σ 2) (η (σ 2))
        set c3y := condStepHol U_y s3 (σ 3) (η (σ 3))
        set c3b := condStepHol V_bg s3 (σ 3) (η (σ 3))
        have m1 : frobNorm ((c0y * c1y).1.1 - (c0b * c1b).1.1) ≤
            frobNorm (c0y.1.1 - c0b.1.1) + frobNorm (c1y.1.1 - c1b.1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf c0y.1 c0b.1 c1y.1 c1b.1
        have m2 : frobNorm (((c0y * c1y) * c2y).1.1 - ((c0b * c1b) * c2b).1.1) ≤
            frobNorm ((c0y * c1y).1.1 - (c0b * c1b).1.1) + frobNorm (c2y.1.1 - c2b.1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf (c0y * c1y).1 (c0b * c1b).1 c2y.1 c2b.1
        have m3 : frobNorm ((((c0y * c1y) * c2y) * c3y).1.1 -
              (((c0b * c1b) * c2b) * c3b).1.1) ≤
            frobNorm (((c0y * c1y) * c2y).1.1 - ((c0b * c1b) * c2b).1.1) +
              frobNorm (c3y.1.1 - c3b.1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf ((c0y * c1y) * c2y).1 ((c0b * c1b) * c2b).1
            c3y.1 c3b.1
        linarith [hcond s0 (σ 0) (η (σ 0)), hcond s1 (σ 1) (η (σ 1)),
          hcond s2 (σ 2) (η (σ 2)), hcond s3 (σ 3) (η (σ 3))]
    have hlts : ∀ s : Site4D Nf,
        frobNorm ((longTwoStep U_y s ℓ.2).1.1 - (longTwoStep V_bg s ℓ.2).1.1) ≤ 4 * r_m :=
      fun s ↦ by
        unfold longTwoStep
        have m1 : frobNorm ((U_y (s, ℓ.2) * U_y (shiftSite4D s ℓ.2, ℓ.2)).1.1 -
              (V_bg (s, ℓ.2) * V_bg (shiftSite4D s ℓ.2, ℓ.2)).1.1) ≤
            frobNorm ((U_y (s, ℓ.2)).1.1 - (V_bg (s, ℓ.2)).1.1) +
              frobNorm ((U_y (shiftSite4D s ℓ.2, ℓ.2)).1.1 -
                (V_bg (shiftSite4D s ℓ.2, ℓ.2)).1.1) :=
          unitary_mul_diff_frobNorm_le_rcpf (U_y (s, ℓ.2)).1 (V_bg (s, ℓ.2)).1
            (U_y (shiftSite4D s ℓ.2, ℓ.2)).1 (V_bg (shiftSite4D s ℓ.2, ℓ.2)).1
        linarith [(hlink (s, ℓ.2)).1, (hlink (shiftSite4D s ℓ.2, ℓ.2)).1]
    unfold stapledPathHolonomy
    set f1y := fwdTransPath U_y (dblSite4D (Nf := Nf) ℓ.1) η σ
    set f1b := fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ
    set ly := longTwoStep U_y (blockSite4D ℓ.1 η) ℓ.2
    set lb := longTwoStep V_bg (blockSite4D ℓ.1 η) ℓ.2
    set f2y := fwdTransPath U_y (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ
    set f2b := fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ
    have m1 : frobNorm ((f1y * ly).1.1 - (f1b * lb).1.1) ≤
        frobNorm (f1y.1.1 - f1b.1.1) + frobNorm (ly.1.1 - lb.1.1) :=
      unitary_mul_diff_frobNorm_le_rcpf f1y.1 f1b.1 ly.1 lb.1
    have m2 : frobNorm (((f1y * ly) * f2y⁻¹).1.1 - ((f1b * lb) * f2b⁻¹).1.1) ≤
        frobNorm ((f1y * ly).1.1 - (f1b * lb).1.1) + frobNorm ((f2y⁻¹).1.1 - (f2b⁻¹).1.1) :=
      unitary_mul_diff_frobNorm_le_rcpf ((f1y * ly).1) ((f1b * lb).1)
        (f2y⁻¹).1 (f2b⁻¹).1
    have hf2_inv : frobNorm ((f2y⁻¹).1.1 - (f2b⁻¹).1.1) = frobNorm (f2y.1.1 - f2b.1.1) :=
      hinv_diff_eq f2y f2b
    linarith [hfwd (dblSite4D (Nf := Nf) ℓ.1),
      hlts (blockSite4D ℓ.1 η),
      hfwd (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)), hf2_inv]
  exact ⟨hplaq, hstap⟩

set_option maxHeartbeats 1600000 in
-- fixed-volume regional chart recentered thermal second-moment bound
/-- Core single-region thermal coordinate second-moment bound around a smooth collar background
    with fixed-volume bound `N_b` blocks. -/
private lemma regChart_fixedVol_coord_sq_le_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_0_c : ℝ) (C_eq_vol C_bg_vol : ℕ → ℝ),
      0 < r_0_c ∧ r_0_c < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0_c ≤ 1 / 100 ∧
      (∀ N_b : ℕ, 0 < C_eq_vol N_b ∧ 0 < C_bg_vol N_b) ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc)) {N_b : ℕ} (_hcard : Λ.card ≤ N_b)
        {β r_sf δ_sm : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        1 ≤ β → 0 < r_sf → r_sf ≤ 1 → 0 ≤ δ_sm →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ min r_0_c (1 / 400) →
        80 * Real.sqrt δ_sm ≤ 1 / 32 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 81 * Real.sqrt δ_sm ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * Real.sqrt δ_sm) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * (80 * Real.sqrt δ_sm)) →
        ∀ i : Fin (regBlockFibreDim L hNf Λ),
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
              (fun x ↦ (x i) ^ 2) ≤
            C_eq_vol N_b * (1 + Real.log β) / β + C_bg_vol N_b * δ_sm := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  obtain ⟨C_slope, hCs1, hodd_thm⟩ := regStapledChartNegLogDensity_smoothCollar_oddSlope_le L
  let d := L.repDim
  let m := blockFibreLieDim L
  have hd_ge2 : 2 ≤ d := L.hrepDim
  have ha_le1 : a_ker ≤ 1 := by
    have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      nlinarith
    exact ha_max.trans (by rw [div_le_one (by positivity)]; nlinarith)
  set c_κ : ℝ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
  have hcκ_pos : 0 < c_κ := by
    dsimp [c_κ]; unfold sharpNonTreeCoercivityConst
    exact mul_pos (by norm_num) (lt_min (by norm_num) (div_pos ha_pos (by norm_num)))
  let N_v_max : ℕ → ℝ := fun N_b ↦ ((81 * 96 + 8 : ℕ) : ℝ) * ((N_b + 1 : ℕ) : ℝ)
  let D_max : ℕ → ℝ := fun N_b ↦ ((49 * m : ℕ) : ℝ) * ((N_b + 1 : ℕ) : ℝ)
  let A₁ : ℕ → ℝ := fun N_b ↦
    2 + 128 * Real.sqrt (d : ℝ) * N_v_max N_b * (D_max N_b + 1)
  let C_eq_vol : ℕ → ℝ := fun N_b ↦
    (8 / c_κ) * (D_max N_b * (1 + Real.log (A₁ N_b)) +
      D_max N_b * Real.log 2 + (3 + Real.log (2 + killingRatio L))) +
    (32 / c_κ ^ 2) * (C_slope * N_v_max N_b) ^ 2
  let C_bg_vol : ℕ → ℝ := fun N_b ↦
    (16 / c_κ ^ 2) * (C_slope * N_v_max N_b * 721) ^ 2 + 1
  have hC_pos : ∀ N_b : ℕ, 0 < C_eq_vol N_b ∧ 0 < C_bg_vol N_b := fun N_b ↦ by
    have hNv_pos : 0 < N_v_max N_b := by dsimp [N_v_max]; positivity
    have hDm_pos : 0 < D_max N_b := by
      dsimp [D_max]; exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (by decide)
        (blockFibreLieDim_pos L))) (by positivity)
    have hl1 : 0 ≤ Real.log (A₁ N_b) :=
      Real.log_nonneg (by
        dsimp [A₁]; linarith [
          show (0 : ℝ) ≤ 128 * Real.sqrt (d : ℝ) * N_v_max N_b * (D_max N_b + 1) by positivity])
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hl3 : 0 ≤ Real.log (2 + killingRatio L) :=
      Real.log_nonneg (by linarith [killingRatio_pos L])
    refine ⟨?_, by dsimp [C_bg_vol]; positivity⟩
    dsimp [C_eq_vol]; positivity
  refine ⟨r_0, C_eq_vol, C_bg_vol, hr0_pos, hr0_lt, hr0_100, hC_pos, ?_⟩
  intro Nc Nf _ _ hNf Λ N_b hcard β r_sf δ_sm W_bg_Λ W_out V
    hβ1 hrsf_pos hrsf_le1 hδ_nn hrm_min h80_32 hcap hplaq halign i
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  set r_plaq := Real.sqrt δ_sm
  set r_align := 80 * Real.sqrt δ_sm
  have hrp_nn : 0 ≤ r_plaq := Real.sqrt_nonneg _
  have hra_nn : 0 ≤ r_align := by dsimp [r_align]; positivity
  have hrm_r0 : Real.sqrt (m : ℝ) * r_sf ≤ r_0 := hrm_min.trans (min_le_left _ _)
  have hrm_400 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 400 := hrm_min.trans (min_le_right _ _)
  have hcap' : 2 * Real.sqrt (m : ℝ) * r_sf + r_plaq + r_align ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) := by
    dsimp [r_plaq, r_align]; linarith
  obtain ⟨hκ_pos, hH_c, hH_mc⟩ := hconv_thm hNf Λ W_bg_Λ W_out V
    ha_pos ha_max hβ_pos.le hrsf_pos.le hrp_nn hra_nn hrm_r0 hplaq halign hcap'
  obtain ⟨hL_nn, hCj_nn, hH_osc⟩ := regStapledChartNegLogDensity_action_lip_and_jac_osc_le L hNf Λ
    W_bg_Λ W_out V ha_pos.le ha_le1 hβ_pos.le hrsf_pos.le (hrm_400.trans (by norm_num))
  set κ := kappaStapledChart L a_ker β
  have hκ_ge : c_κ * β ≤ κ := by
    dsimp [κ, c_κ]; unfold kappaStapledChart
    have hkr : 0 ≤ killingRatio L / 48 := div_nonneg (killingRatio_pos L).le (by norm_num)
    linarith
  set N_vol := (((regCollarBlocks Nc 1 Λ).card * 96 + (regActiveCoarseLinks Nc Λ).card : ℕ) : ℝ)
  have hNv_le : N_vol ≤ N_v_max N_b := by
    obtain ⟨hc1, hc2⟩ := card_regCollar_and_active_le_rcpf Λ
    have hnat : (regCollarBlocks Nc 1 Λ).card * 96 + (regActiveCoarseLinks Nc Λ).card ≤
        (81 * 96 + 8) * (N_b + 1) := by nlinarith [hcard]
    dsimp [N_vol, N_v_max]; exact_mod_cast hnat
  let D_reg := regBlockFibreDim L hNf Λ
  have hD_le : (D_reg : ℝ) ≤ D_max N_b := by
    have hnat : D_reg ≤ (49 * m) * (N_b + 1) := by
      unfold D_reg regBlockFibreDim
      rw [card_nonTreeIn4D_eq_fortyNine_mul]
      nlinarith [hcard]
    dsimp [D_max]; exact_mod_cast hnat
  set ℓ₀ : ℝ := C_slope * N_vol *
    (β * (r_plaq + 9 * r_align) + Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β))))
  set C_sh : ℝ := 73 * C_slope * N_vol * β * Real.sqrt (m : ℝ)
  have hℓ₀_nn : 0 ≤ ℓ₀ := by
    dsimp [ℓ₀]
    have hl : 0 ≤ Real.log (1 + a_ker * β) := Real.log_nonneg (by nlinarith [ha_pos.le, hβ_pos.le])
    positivity
  have hCsh_nn : 0 ≤ C_sh := by dsimp [C_sh]; positivity
  have hH_odd : ∀ (k : ℕ) (u : Fin D_reg → ℝ),
      (∀ j, u j ∈ Set.Icc (-((2⁻¹ : ℝ) ^ k * r_sf)) ((2⁻¹ : ℝ) ^ k * r_sf)) →
      |regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V u -
        regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V (-u)| ≤
        2 * (ℓ₀ + C_sh * ((2⁻¹ : ℝ) ^ k * r_sf)) *
          Real.sqrt (∑ j : Fin D_reg, (u j) ^ 2) := fun k u hu ↦ by
    set r_k := (2⁻¹ : ℝ) ^ k * r_sf
    have hrk_nn : 0 ≤ r_k := mul_nonneg (pow_nonneg (by norm_num) k) hrsf_pos.le
    have hrk_le : r_k ≤ r_sf :=
      mul_le_of_le_one_left hrsf_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hrm_k : Real.sqrt (m : ℝ) * r_k ≤ 1 / 400 :=
      (mul_le_mul_of_nonneg_left hrk_le (Real.sqrt_nonneg _)).trans hrm_400
    have h0_k : ∀ j : Fin D_reg, (0 : Fin D_reg → ℝ) j ∈ Set.Icc (-r_k) r_k :=
      fun _ ↦ ⟨by change -r_k ≤ 0; linarith, hrk_nn⟩
    obtain ⟨_, hodd_k⟩ := hodd_thm hNf Λ W_bg_Λ W_out V ha_pos ha_le1 hβ_pos hrk_nn
      hrp_nn hra_nn hrm_k h80_32 hplaq halign
    have h1 := hodd_k u 0 hu h0_k
    have h0_sub : regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V 0 -
        regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V (-0) = 0 := by
      rw [neg_zero, sub_self]
    have hnorm0 : (∑ j : Fin D_reg, (u j - (0 : Fin D_reg → ℝ) j) ^ 2) =
        ∑ j : Fin D_reg, (u j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by change (u j - 0) ^ 2 = (u j) ^ 2; ring
    rw [h0_sub, sub_zero, hnorm0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    set a := a_ker * β
    have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ_pos.le
    have ha_le_β : a ≤ β := by dsimp only [a]; exact mul_le_of_le_one_left hβ_pos.le ha_le1
    set r_mk := Real.sqrt (m : ℝ) * r_k
    set ρ_k := 4 * r_align + 36 * r_mk
    have hmin_k : min ((a + a ^ 2) * ρ_k)
        (if 1 ≤ a then a * ρ_k + Real.sqrt (a * (1 + Real.log (1 + a)))
         else (a + a ^ 2) * ρ_k) ≤
        8 * β * r_align + Real.sqrt (a * (1 + Real.log (1 + a))) + 72 * β * r_mk := by
      have hs_nn : 0 ≤ Real.sqrt (a * (1 + Real.log (1 + a))) := Real.sqrt_nonneg _
      have ha_le_β' : a ≤ β := by
        dsimp only [a]; exact mul_le_of_le_one_left hβ_pos.le ha_le1
      by_cases ha1 : 1 ≤ a
      · simp only [ha1, ↓reduceIte]
        refine (min_le_right _ _).trans ?_
        dsimp only [ρ_k]
        have hρ_nn : 0 ≤ 4 * r_align + 36 * r_mk := by dsimp [r_mk]; positivity
        have hm := mul_le_mul_of_nonneg_right ha_le_β' hρ_nn
        have hrk_m_nn : 0 ≤ Real.sqrt (m : ℝ) * r_k := by positivity
        dsimp only [r_mk] at hm ⊢
        linarith [mul_nonneg hβ_pos.le hra_nn, mul_nonneg hβ_pos.le hrk_m_nn, hs_nn]
      · simp only [ha1, ↓reduceIte, min_self]
        have ha2 : a + a ^ 2 ≤ 2 * β := by nlinarith
        have hρ_nn : 0 ≤ ρ_k := by dsimp [ρ_k, r_mk]; positivity
        have hm := mul_le_mul_of_nonneg_right ha2 hρ_nn
        dsimp [ρ_k] at hm
        nlinarith [mul_nonneg hβ_pos.le hra_nn, mul_nonneg hβ_pos.le (Real.sqrt_nonneg (m : ℝ)),
          hrk_nn]
    dsimp only [ℓ₀, C_sh, a, r_mk] at hmin_k ⊢
    have hCsN_nn : 0 ≤ C_slope * N_vol := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmin_k hCsN_nn]
  have hmin_thm := (midConvexBox_minimizer_drift_and_fluct_sq_le hrsf_pos hκ_pos hL_nn hCj_nn
    hℓ₀_nn hCsh_nn hH_c hH_mc hH_osc hH_odd).2 i
  refine hmin_thm.trans ?_
  have hlog_β_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlog_1β : Real.log (1 + β) ≤ 1 + Real.log β := by
    have h2 : 1 + β ≤ Real.exp 1 * β := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); norm_num at this; exact this
      nlinarith
    calc Real.log (1 + β) ≤ Real.log (Real.exp 1 * β) := Real.log_le_log (by positivity) h2
      _ = 1 + Real.log β := by rw [Real.log_mul (Real.exp_pos 1).ne' hβ_pos.ne', Real.log_exp]
  have hlog_prod : ∀ A : ℝ, 2 ≤ A → Real.log (A * β) ≤ Real.log A + Real.log β := fun A hA ↦ by
    rw [Real.log_mul (by positivity) hβ_pos.ne']
  set L_act := 64 * Real.sqrt (d : ℝ) * N_vol * β
  set C_jac := ((49 * Λ.card * m : ℕ) : ℝ) * Real.log 2
  have h1_log : Real.log (2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1)) ≤
      Real.log (A₁ N_b) + Real.log β := by
    have hA₁_ge2 : 2 ≤ A₁ N_b := by
      dsimp [A₁]; linarith [
        show (0 : ℝ) ≤ 128 * Real.sqrt (d : ℝ) * N_v_max N_b * (D_max N_b + 1) by positivity]
    have harg_le : 2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1) ≤ A₁ N_b * β := by
      dsimp [L_act, A₁]
      have h1 : N_vol * ((D_reg : ℝ) + 1) ≤ N_v_max N_b * (D_max N_b + 1) :=
        mul_le_mul hNv_le (by linarith [hD_le]) (by positivity) (by dsimp [N_v_max]; positivity)
      have h2 : r_sf * (N_vol * ((D_reg : ℝ) + 1)) ≤ 1 * (N_v_max N_b * (D_max N_b + 1)) :=
        mul_le_mul hrsf_le1 h1 (by positivity) zero_le_one
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ 128 * Real.sqrt (d : ℝ) * β)
      nlinarith [hβ1]
    exact (Real.log_le_log (by positivity) harg_le).trans (hlog_prod (A₁ N_b) hA₁_ge2)
  have h2_log : Real.log (1 + κ * r_sf ^ 2) ≤
      Real.log (2 + killingRatio L) + Real.log β := by
    have hsc_le1 : sharpNonTreeCoercivityConst a_ker ≤ 1 :=
      (min_le_left _ _).trans (by norm_num)
    have hκ_ub : κ ≤ (1 + killingRatio L) * β := by
      dsimp [κ]; unfold kappaStapledChart
      have hkr_pos := (killingRatio_pos L).le
      have h1 := mul_le_mul_of_nonneg_right hsc_le1 hβ_pos.le
      have h2 : killingRatio L ≤ killingRatio L * β :=
        le_mul_of_one_le_right hkr_pos hβ1
      ring_nf at h1 h2 ⊢
      linarith [hkr_pos, hβ_pos]
    have hrsq_le1 : r_sf ^ 2 ≤ 1 := by
      calc r_sf ^ 2 = r_sf * r_sf := sq r_sf
        _ ≤ 1 * 1 := mul_le_mul hrsf_le1 hrsf_le1 hrsf_pos.le zero_le_one
        _ = 1 := one_mul 1
    have harg : 1 + κ * r_sf ^ 2 ≤ (2 + killingRatio L) * β := by
      have hm := mul_le_mul hκ_ub hrsq_le1 (sq_nonneg _)
        (mul_nonneg (by linarith [killingRatio_pos L]) hβ_pos.le)
      have hkr_b : 0 ≤ killingRatio L * β := mul_nonneg (killingRatio_pos L).le hβ_pos.le
      ring_nf at hm hkr_b ⊢
      linarith [hβ1]
    exact (Real.log_le_log (by positivity) harg).trans
      (hlog_prod (2 + killingRatio L) (by linarith [killingRatio_pos L]))
  have hCj_le : C_jac ≤ D_max N_b * Real.log 2 := by
    dsimp [C_jac]
    have h49 : ((49 * Λ.card * m : ℕ) : ℝ) ≤ D_max N_b := by
      rw [← card_nonTreeIn4D_eq_fortyNine_mul hNf Λ]
      exact hD_le
    exact mul_le_mul_of_nonneg_right h49 (Real.log_nonneg (by norm_num))
  have hbrack_le : (D_reg : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1)) +
        C_jac + Real.log (1 + κ * r_sf ^ 2) + 2 ≤
      (D_max N_b * (1 + Real.log (A₁ N_b)) + D_max N_b * Real.log 2 +
        (3 + Real.log (2 + killingRatio L))) * (1 + Real.log β) := by
    have hlA_nn : 0 ≤ Real.log (A₁ N_b) :=
      Real.log_nonneg (by
        dsimp [A₁]; linarith [
          show (0 : ℝ) ≤ 128 * Real.sqrt (d : ℝ) * N_v_max N_b * (D_max N_b + 1) by positivity])
    have h1 : (D_reg : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1)) ≤
        D_max N_b * (Real.log (A₁ N_b) + Real.log β) :=
      mul_le_mul hD_le h1_log
        (Real.log_nonneg (by linarith [
          show (0 : ℝ) ≤ 2 * r_sf * L_act * ((D_reg : ℝ) + 1) by positivity]))
        (by dsimp [D_max]; positivity)
    have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlkr_nn : 0 ≤ Real.log (2 + killingRatio L) :=
      Real.log_nonneg (by linarith [killingRatio_pos L])
    have hDm_nn : 0 ≤ D_max N_b := by dsimp [D_max]; positivity
    nlinarith [mul_nonneg hDm_nn hlog_β_nn, mul_nonneg (mul_nonneg hDm_nn hlA_nn) hlog_β_nn,
      mul_nonneg (mul_nonneg hDm_nn hl2_nn) hlog_β_nn, mul_nonneg hlkr_nn hlog_β_nn]
  have hterm1 : (8 / κ) * ((D_reg : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1)) +
        C_jac + Real.log (1 + κ * r_sf ^ 2) + 2) ≤
      (8 / c_κ) * (D_max N_b * (1 + Real.log (A₁ N_b)) + D_max N_b * Real.log 2 +
        (3 + Real.log (2 + killingRatio L))) * (1 + Real.log β) / β := by
    have h8k : 8 / κ ≤ 8 / (c_κ * β) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hcκ_pos hβ_pos) hκ_ge
    calc (8 / κ) * ((D_reg : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1)) +
            C_jac + Real.log (1 + κ * r_sf ^ 2) + 2)
        ≤ (8 / (c_κ * β)) * ((D_max N_b * (1 + Real.log (A₁ N_b)) + D_max N_b * Real.log 2 +
            (3 + Real.log (2 + killingRatio L))) * (1 + Real.log β)) :=
          mul_le_mul h8k hbrack_le (by
            have h1 : 0 ≤ Real.log (2 + 2 * r_sf * L_act * ((D_reg : ℝ) + 1)) :=
              Real.log_nonneg (by linarith [
                show (0 : ℝ) ≤ 2 * r_sf * L_act * ((D_reg : ℝ) + 1) by positivity])
            have h2 : 0 ≤ Real.log (1 + κ * r_sf ^ 2) :=
              Real.log_nonneg (by linarith [show 0 ≤ κ * r_sf ^ 2 by positivity])
            positivity) (by positivity)
      _ = (8 / c_κ) * (D_max N_b * (1 + Real.log (A₁ N_b)) + D_max N_b * Real.log 2 +
            (3 + Real.log (2 + killingRatio L))) * (1 + Real.log β) / β := by
          field_simp [hcκ_pos.ne', hβ_pos.ne']
  have hℓ₀_sq : ℓ₀ ^ 2 ≤
      2 * (C_slope * N_v_max N_b * 721) ^ 2 * β ^ 2 * δ_sm +
      4 * (C_slope * N_v_max N_b) ^ 2 * β * (1 + Real.log β) := by
    have hCN : C_slope * N_vol ≤ C_slope * N_v_max N_b :=
      mul_le_mul_of_nonneg_left hNv_le (by linarith)
    have hpa : r_plaq + 9 * r_align = 721 * Real.sqrt δ_sm := by
      dsimp [r_plaq, r_align]; ring
    have hab_le : (a_ker * β) * (1 + Real.log (1 + a_ker * β)) ≤ 2 * β * (1 + Real.log β) := by
      have haβ : a_ker * β ≤ β := by nlinarith
      have hlog_aβ : Real.log (1 + a_ker * β) ≤ 1 + Real.log β :=
        (Real.log_le_log (by positivity) (by linarith)).trans hlog_1β
      have h1 : 0 ≤ 1 + Real.log (1 + a_ker * β) :=
        add_nonneg zero_le_one (Real.log_nonneg (by linarith [mul_nonneg ha_pos.le hβ_pos.le]))
      have hm := mul_le_mul haβ (by linarith : 1 + Real.log (1 + a_ker * β) ≤ 2 * (1 + Real.log β))
        h1 hβ_pos.le
      linarith
    have hsq_sum : (β * (r_plaq + 9 * r_align) +
          Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β)))) ^ 2 ≤
        2 * (β * (721 * Real.sqrt δ_sm)) ^ 2 + 2 * (2 * β * (1 + Real.log β)) := by
      rw [hpa]
      set u1 := β * (721 * Real.sqrt δ_sm)
      set u2 := Real.sqrt ((a_ker * β) * (1 + Real.log (1 + a_ker * β)))
      have h2u : (u1 + u2) ^ 2 ≤ 2 * u1 ^ 2 + 2 * u2 ^ 2 := by
        nlinarith [sq_nonneg (u1 - u2)]
      have hu2_sq : u2 ^ 2 ≤ 2 * β * (1 + Real.log β) := by
        dsimp [u2]
        rw [Real.sq_sqrt (mul_nonneg (mul_nonneg ha_pos.le hβ_pos.le)
          (add_nonneg zero_le_one
            (Real.log_nonneg (by linarith [mul_nonneg ha_pos.le hβ_pos.le]))))]
        exact hab_le
      linarith
    have hCN_sq : (C_slope * N_vol) ^ 2 ≤ (C_slope * N_v_max N_b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hCN 2
    have hδ_sq : (β * (721 * Real.sqrt δ_sm)) ^ 2 = 721 ^ 2 * β ^ 2 * δ_sm := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hδ_nn]; ring
    dsimp only [ℓ₀]
    rw [mul_pow]
    have hm := mul_le_mul hCN_sq hsq_sum (sq_nonneg _) (by positivity)
    rw [hδ_sq] at hm
    linarith [show (C_slope * N_v_max N_b) ^ 2 *
        (2 * (721 ^ 2 * β ^ 2 * δ_sm) + 2 * (2 * β * (1 + Real.log β))) =
      2 * (C_slope * N_v_max N_b * 721) ^ 2 * β ^ 2 * δ_sm +
        4 * (C_slope * N_v_max N_b) ^ 2 * β * (1 + Real.log β) by ring]
  have hterm2 : 2 * (2 * ℓ₀ / κ) ^ 2 ≤
      (32 / c_κ ^ 2) * (C_slope * N_v_max N_b) ^ 2 * (1 + Real.log β) / β +
      (16 / c_κ ^ 2) * (C_slope * N_v_max N_b * 721) ^ 2 * δ_sm := by
    have hκ2_ge : (c_κ * β) ^ 2 ≤ κ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hκ_ge 2
    have hrw : 2 * (2 * ℓ₀ / κ) ^ 2 = 8 * ℓ₀ ^ 2 / κ ^ 2 := by ring
    rw [hrw]
    calc 8 * ℓ₀ ^ 2 / κ ^ 2
        ≤ 8 * ℓ₀ ^ 2 / (c_κ * β) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hcκ_pos hβ_pos) 2) hκ2_ge
      _ ≤ 8 * (2 * (C_slope * N_v_max N_b * 721) ^ 2 * β ^ 2 * δ_sm +
            4 * (C_slope * N_v_max N_b) ^ 2 * β * (1 + Real.log β)) / (c_κ * β) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ₀_sq (by norm_num))
            (sq_nonneg _)
      _ = (32 / c_κ ^ 2) * (C_slope * N_v_max N_b) ^ 2 * (1 + Real.log β) / β +
            (16 / c_κ ^ 2) * (C_slope * N_v_max N_b * 721) ^ 2 * δ_sm := by
          field_simp [hcκ_pos.ne', hβ_pos.ne']; ring
  have hbg_extra : (16 / c_κ ^ 2) * (C_slope * N_v_max N_b * 721) ^ 2 * δ_sm ≤
      C_bg_vol N_b * δ_sm := by
    dsimp [C_bg_vol]; nlinarith
  have heq_join : (8 / c_κ) * (D_max N_b * (1 + Real.log (A₁ N_b)) + D_max N_b * Real.log 2 +
        (3 + Real.log (2 + killingRatio L))) * (1 + Real.log β) / β +
      (32 / c_κ ^ 2) * (C_slope * N_v_max N_b) ^ 2 * (1 + Real.log β) / β =
      C_eq_vol N_b * (1 + Real.log β) / β := by
    dsimp [C_eq_vol]; ring
  linarith

private lemma exists_nat_quartic_geom_small_rcpf {q K : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hK : 0 < K) :
    ∃ n : ℕ, K * q ^ n * ((2 * n + 5 : ℕ) : ℝ) ^ 4 ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨1, ?_⟩
    rw [zero_pow (by decide), mul_zero, zero_mul]; norm_num
  · set η : ℝ := (1 - q) / 5
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hq_exp : ∀ n : ℕ, q ^ n * (1 + η * (n : ℝ)) ^ 5 ≤ 1 := fun n ↦ by
      have h1 : q ≤ Real.exp (q - 1) := by
        have h := Real.add_one_le_exp (q - 1); linarith
      have hqn : q ^ n ≤ Real.exp ((n : ℝ) * (q - 1)) :=
        (pow_le_pow_left₀ hq_pos.le h1 n).trans_eq (Real.exp_nat_mul (q - 1) n).symm
      have h2 : (1 + η * (n : ℝ)) ^ 5 ≤ Real.exp (5 * (η * (n : ℝ))) := by
        have h1e : 1 + η * (n : ℝ) ≤ Real.exp (η * (n : ℝ)) := by
          linarith [Real.add_one_le_exp (η * (n : ℝ))]
        exact (pow_le_pow_left₀ (by positivity) h1e 5).trans_eq
          (by rw [← Real.exp_nat_mul]; push_cast; ring)
      calc q ^ n * (1 + η * (n : ℝ)) ^ 5
          ≤ Real.exp ((n : ℝ) * (q - 1)) * Real.exp (5 * (η * (n : ℝ))) :=
            mul_le_mul hqn h2 (by positivity) (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add]
            have h0 : (n : ℝ) * (q - 1) + 5 * (η * (n : ℝ)) = 0 := by dsimp [η]; ring
            rw [h0, Real.exp_zero]
    set C_pol : ℝ := (2 / η + 5) ^ 4
    have hCpol_pos : 0 < C_pol := by dsimp [C_pol]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * K * C_pol) / η)
    refine ⟨n, ?_⟩
    have hn_pos : (0 : ℝ) < n :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (2 * K * C_pol) / η) hn
    have hpol_le : ((2 * n + 5 : ℕ) : ℝ) ^ 4 ≤ C_pol * (1 + η * (n : ℝ)) ^ 4 := by
      dsimp [C_pol]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4
      push_cast
      have hdiv : (2 : ℝ) / η * (η * (n : ℝ)) = 2 * (n : ℝ) := by field_simp [hη_pos.ne']
      have h2η_pos : 0 < (2 : ℝ) / η := div_pos zero_lt_two hη_pos
      have h5n_nn : 0 ≤ 5 * (η * (n : ℝ)) := by positivity
      linarith
    have hpow5 : (1 + η * (n : ℝ)) ^ 4 * (1 + η * (n : ℝ)) = (1 + η * (n : ℝ)) ^ 5 := by ring
    have h1n_pos : 0 < 1 + η * (n : ℝ) := by positivity
    have hqn_le : q ^ n * (1 + η * (n : ℝ)) ^ 4 ≤ 1 / (1 + η * (n : ℝ)) := by
      rw [le_div_iff₀ h1n_pos, mul_assoc, hpow5]
      exact hq_exp n
    calc K * q ^ n * ((2 * n + 5 : ℕ) : ℝ) ^ 4
        ≤ K * q ^ n * (C_pol * (1 + η * (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hpol_le (by positivity)
      _ = K * C_pol * (q ^ n * (1 + η * (n : ℝ)) ^ 4) := by ring
      _ ≤ K * C_pol * (1 / (1 + η * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hqn_le (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ h1n_pos (by norm_num)]
          have hgt : 2 * K * C_pol < (n : ℝ) * η := (div_lt_iff₀ hη_pos).mp hn
          linarith

private lemma embedRegChartVec_congr_finset_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {S₁ S₂ : Finset (Site4D Nc)} (hS : S₁ = S₂)
    (x : Fin (regBlockFibreDim L hNf S₁) → ℝ) :
    embedRegChartVec L hNf S₂
        (fun j ↦ x (Fin.cast (congrArg (regBlockFibreDim L hNf) hS.symm) j)) =
      embedRegChartVec L hNf S₁ x := by
  subst hS; rfl

set_option maxHeartbeats 800000 in
-- outer-straddle mixed-difference reduction to clean two-shell cross-Lipschitz coupling
/-- Exact outer-straddle mixed-difference identity and `ℓ_c * ‖y_shell‖` cross-Lipschitz bound
    when comparing `W_out_of y_r` against `W_out_of 0` on `Λ_sub = puncturedAnnulus4D z₀ 0 (n+1) H`
    with `H = Finset.univ \ Λ`. -/
private lemma puncturedOuterPot_subRegion_crossLip_le_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (z₀ : Site4D Nc) (n : ℕ)
    {a β r_sf r_align : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hrsf_nn : 0 ≤ r_sf) (hralign : 0 ≤ r_align)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (halign_Λ : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (hcollar_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L)
    (y_r : Fin (regBlockFibreDim L hNf
      (Λ \ puncturedAnnulus4D z₀ 0 (n + 1) (Finset.univ \ Λ))) → ℝ)
    (hy_r : ∀ j, y_r j ∈ Set.Icc (-r_sf) r_sf) :
    let H := Finset.univ \ Λ
    let Λ_sub := puncturedAnnulus4D z₀ 0 (n + 1) H
    let hsub : Λ_sub ⊆ Λ := fun w hw ↦
      Classical.not_not.mp fun hnot ↦ (Finset.mem_sdiff.mp hw).2
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
    let W_bg_sub : NonTreeIn4D Nc Nf hNf Λ_sub → G := fun u ↦ W_bg_Λ ⟨u.1, hsub u.2⟩
    let W_out_of : (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) →
        NonTreeOut4D Nc Nf hNf Λ_sub → G := fun yr v ↦
      if hr : fineBlock4D hNf v.1.1.1 ∈ Λ \ Λ_sub then
        liftFromCarrier L (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf (Λ \ Λ_sub) yr) v.1.1)
      else
        W_out ⟨v.1, fun hΛ ↦ hr (Finset.mem_sdiff.mpr ⟨hΛ, v.2⟩)⟩
    let S_ext := puncturedShell4D z₀ 0 (n + 2) H 0
    let hS_ext : S_ext ⊆ Λ \ Λ_sub := fun w hw ↦ by
      have hw1 := Finset.mem_sdiff.mp hw
      have hwΛ : w ∈ Λ := Classical.not_not.mp fun hnot ↦
        hw1.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
      have hdist : siteInfDist z₀ w = n + 2 := by
        simpa [annulusBlockShell4D] using hw1.1
      refine Finset.mem_sdiff.mpr ⟨hwΛ, fun hsub_w ↦ ?_⟩
      have hle : siteInfDist z₀ w ≤ n + 1 := by
        simpa [puncturedAnnulus4D, concentricBlockAnnulus4D] using (Finset.mem_sdiff.mp hsub_w).1
      omega
    let y_shell : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 2) H 0) → ℝ := fun idx ↦
      let p := (annulusCoordPairEquiv4D L hNf S_ext).symm idx
      y_r (annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub) (⟨p.1.1, hS_ext p.1.2⟩, p.2))
    let B₁ := puncturedOuterPot L hNf z₀ 0 (n + 1) H a β W_bg_sub (W_out_of y_r) V
    let B₀ := puncturedOuterPot L hNf z₀ 0 (n + 1) H a β W_bg_sub (W_out_of 0) V
    ∀ x y : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        (annulusCleanCrossConst L a β * Real.sqrt (∑ j, (y_shell j) ^ 2)) *
          Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  intro H Λ_sub hsub W_bg_sub W_out_of S_ext hS_ext y_shell B₁ B₀ x y hx hy
  let m := blockFibreLieDim L
  let Λ_ext := puncturedAnnulus4D z₀ 0 (n + 2) H
  have h_ext_sub : Λ_ext ⊆ Λ := fun w hw ↦
    Classical.not_not.mp fun hnot ↦ (Finset.mem_sdiff.mp hw).2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
  let W_bg_ext : NonTreeIn4D Nc Nf hNf Λ_ext → G := fun u ↦ W_bg_Λ ⟨u.1, h_ext_sub u.2⟩
  let W_out_ext : NonTreeOut4D Nc Nf hNf Λ_ext → G := fun v ↦
    if hΛ : fineBlock4D hNf v.1.1.1 ∈ Λ then W_bg_Λ ⟨v.1, hΛ⟩ else W_out ⟨v.1, hΛ⟩
  set V_bg_Λ := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
  have hV_ext_eq : nonTreeBgToGroupField L (patchNonTree hNf Λ_ext W_bg_ext W_out_ext) =
      V_bg_Λ := by
    funext e; dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [rcse_dite_pos he, rcse_dite_pos he]; unfold patchNonTree
      by_cases hE : fineBlock4D hNf e.1 ∈ Λ_ext
      · rw [rcse_dite_pos hE, rcse_dite_pos (h_ext_sub hE)]
      · rw [rcse_dite_neg hE]
    · simp [rcse_dite_neg he]
  have hsh_eq : puncturedShell4D z₀ 0 (n + 1) H 0 = puncturedShell4D z₀ 0 (n + 2) H 1 := by
    ext w
    unfold puncturedShell4D annulusBlockShell4D
    have h0 : 0 ≤ n + 1 := Nat.zero_le _
    have h1 : 1 ≤ n + 2 := by omega
    simp only [h0, h1, ↓reduceIte, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_left' (by omega)
  let cast_sh : (Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) → ℝ) →
      (Fin (puncturedShellDim4D L hNf z₀ 0 (n + 2) H 1) → ℝ) :=
    fun v j ↦ v (Fin.cast (congrArg (regBlockFibreDim L hNf) hsh_eq.symm) j)
  let A_ext := puncturedLayerCoupling L hNf z₀ 0 (n + 2) H a β W_bg_ext W_out_ext V 0
  have hsingle_eq : ∀ v : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) → ℝ,
      embedSingleShellVec L hNf z₀ 0 (n + 1) 0
          (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v) =
        embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 1) H 0) v := fun v ↦ by
    have hcp : ∀ (Λ_r : Finset (Site4D Nc)) (x_r : Fin (regBlockFibreDim L hNf Λ_r) → ℝ)
        (u_r : NonTreeIn4D Nc Nf hNf Λ_r) (r_c : Fin (blockFibreLieDim L)),
        coordBlockSlice x_r (regNonTreeIndexEquiv hNf Λ_r u_r) r_c =
          x_r (annulusCoordPairEquiv4D L hNf Λ_r (u_r, r_c)) := fun _ _ _ _ ↦ rfl
    have hemb_ap : ∀ (u_a : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 (n + 1) 0))
        (r_c : Fin (blockFibreLieDim L)),
        embedSubRegionChartVec L hNf
          (Finset.sdiff_subset :
            puncturedShell4D z₀ 0 (n + 1) H 0 ⊆ annulusBlockShell4D z₀ 0 (n + 1) 0) v
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) 0) (u_a, r_c)) =
        if h1 : fineBlock4D hNf u_a.1.1.1 ∈ puncturedShell4D z₀ 0 (n + 1) H 0 then
          v (annulusCoordPairEquiv4D L hNf (puncturedShell4D z₀ 0 (n + 1) H 0) (⟨u_a.1, h1⟩, r_c))
        else 0 := fun u_a r_c ↦ by
      unfold embedSubRegionChartVec; dsimp only
      rw [(annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) 0)).symm_apply_apply]
      rfl
    unfold embedSingleShellVec embedPuncturedShellVec
    funext idx; unfold embedRegChartVec; dsimp only
    generalize hw : (nonTreeIndexEquiv Nc Nf).symm _ = w
    by_cases hP : fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ 0 (n + 1) H 0
    · have hA : fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) 0 :=
        Finset.sdiff_subset hP
      rw [rcse_dite_pos hA, rcse_dite_pos hP, hcp, hcp, hemb_ap, rcse_dite_pos hP]
    · rw [rcse_dite_neg hP]
      by_cases hA : fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) 0
      · rw [rcse_dite_pos hA, hcp, hemb_ap, rcse_dite_neg hP]
      · rw [rcse_dite_neg hA]
  set V_bg_A := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 2))
      (embedPuncturedToFullBg hNf z₀ 0 (n + 2) H W_bg_ext W_out_ext) (fun _ ↦ 1))
  have hVA_on : ∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 2 →
      V_bg_A e = V_bg_Λ e := fun e hle ↦ by
    have hin_ann : fineBlock4D hNf e.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩
    rw [← hV_ext_eq]
    dsimp [V_bg_A, nonTreeBgToGroupField, extendTreeOne]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [rcse_dite_pos he, rcse_dite_pos he]; unfold patchNonTree
      rw [rcse_dite_pos hin_ann]; unfold embedPuncturedToFullBg
      split_ifs with hp <;> rfl
    · simp [rcse_dite_neg he]
  have hU_match : ∀ (v : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) → ℝ)
      (e : Link4D Nf), siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 2 →
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L
            (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
              (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
              (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
          (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
            (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v)) e =
        blockFibreGroupField L Nc Nf V_bg_A
          (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh v) +
            embedRegChartVec L hNf S_ext y_shell) e ∧
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L
            (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
              (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
              (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
          (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
            (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v)) e =
        blockFibreGroupField L Nc Nf V_bg_A
          (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh v) +
            embedRegChartVec L hNf S_ext 0) e := fun v e hdist_le ↦ by
    dsimp only [cast_sh]
    rw [hsingle_eq v, embedRegChartVec_congr_finset_rcpf L hNf hsh_eq v]
    have hV_patch : ∀ yr : Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ,
        nonTreeBgToGroupField L
          (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
            (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of yr))
            (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of yr))) =
        nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of yr)) :=
      fun yr ↦ funext fun e ↦ by
      dsimp [nonTreeBgToGroupField, extendTreeOne]
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [rcse_dite_pos he, rcse_dite_pos he]
        unfold patchNonTree embedPuncturedToFullBg embedPuncturedToFullOut
        by_cases hp : fineBlock4D hNf e.1 ∈ Λ_sub
        · have hg : fineBlock4D hNf e.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 1) :=
            Finset.sdiff_subset hp
          rw [rcse_dite_pos hg, rcse_dite_pos hp]
        · rw [rcse_dite_neg hp]
          by_cases hg : fineBlock4D hNf e.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 1)
          · rw [rcse_dite_pos hg, rcse_dite_neg hp]
          · rw [rcse_dite_neg hg]
      · simp [rcse_dite_neg he]
    rw [hV_patch y_r, hV_patch 0]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hslice_zero : ∀ {Λ' : Finset (Site4D Nc)} (u : Fin (regBlockFibreDim L hNf Λ') → ℝ),
          fineBlock4D hNf e.1 ∉ Λ' →
          blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ' u) e = 0 := fun {Λ'} u hnot ↦ by
        ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        rw [rcse_dite_pos he, coordBlockSlice_embedRegChartVec_out L hNf Λ' u ⟨e, he⟩ hnot]
        rfl
      have hslice_add : ∀ (u1 u2 : Fin (blockFibreDim L Nc Nf) → ℝ),
          blockFibreEuclField L Nc Nf (u1 + u2) e =
            blockFibreEuclField L Nc Nf u1 e + blockFibreEuclField L Nc Nf u2 e := fun u1 u2 ↦ by
        ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        simp only [rcse_dite_pos he, PiLp.add_apply]; rfl
      have h0_vec : embedRegChartVec L hNf S_ext 0 = 0 := by
        have := (embedRegChartVec_laws L hNf S_ext).2.2.1 0 (0 : Fin _ → ℝ)
        simpa using this
      have h0_yr : embedRegChartVec L hNf (Λ \ Λ_sub) 0 = 0 := by
        have := (embedRegChartVec_laws L hNf (Λ \ Λ_sub)).2.2.1 0 (0 : Fin _ → ℝ)
        simpa using this
      by_cases hsub_e : fineBlock4D hNf e.1 ∈ Λ_sub
      · have hnot_ext : fineBlock4D hNf e.1 ∉ S_ext :=
          fun hs ↦ (Finset.mem_sdiff.mp (hS_ext hs)).2 hsub_e
        have hV_sub : nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of y_r)) e =
            V_bg_Λ e := by
          dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]
          rw [rcse_dite_pos he, rcse_dite_pos he]
          unfold patchNonTree; rw [rcse_dite_pos hsub_e, rcse_dite_pos (hsub hsub_e)]
        have hV_sub0 : nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of 0)) e =
            V_bg_Λ e := by
          dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]
          rw [rcse_dite_pos he, rcse_dite_pos he]
          unfold patchNonTree; rw [rcse_dite_pos hsub_e, rcse_dite_pos (hsub hsub_e)]
        unfold blockFibreGroupField
        rw [hV_sub, hV_sub0, hVA_on e hdist_le, hslice_add, hslice_add,
          hslice_zero y_shell hnot_ext, hslice_zero 0 hnot_ext, add_zero]
        exact ⟨rfl, rfl⟩
      · have hnot_sh0 : fineBlock4D hNf e.1 ∉ puncturedShell4D z₀ 0 (n + 1) H 0 := fun hs ↦
          hsub_e (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _,
            by
              have h1 := (Finset.mem_sdiff.mp hs).1
              have h0_le : 0 ≤ n + 1 := Nat.zero_le _
              unfold annulusBlockShell4D at h1
              simp only [h0_le, ↓reduceIte, Finset.mem_filter,
                Finset.mem_univ, true_and] at h1
              omega⟩, (Finset.mem_sdiff.mp hs).2⟩)
        rw [((embedRegChartVec_laws L hNf (puncturedShell4D z₀ 0 (n + 1) H 0)).2.2.2.2.2
            _ v e hnot_sh0).2,
          ((embedRegChartVec_laws L hNf (puncturedShell4D z₀ 0 (n + 1) H 0)).2.2.2.2.2
            _ v e hnot_sh0).2]
        dsimp [nonTreeBgToGroupField, extendTreeOne]
        rw [rcse_dite_pos he, rcse_dite_pos he]; unfold patchNonTree
        rw [rcse_dite_neg hsub_e, rcse_dite_neg hsub_e]; dsimp [W_out_of]
        by_cases hR : fineBlock4D hNf e.1 ∈ Λ \ Λ_sub
        · rw [rcse_dite_pos hR, rcse_dite_pos hR, (liftFromCarrier_laws L).2,
            (liftFromCarrier_laws L).2]
          have hS_in : fineBlock4D hNf e.1 ∈ S_ext := by
            have hΛ_e : fineBlock4D hNf e.1 ∈ Λ := (Finset.mem_sdiff.mp hR).1
            have hnot_ann : fineBlock4D hNf e.1 ∉ concentricBlockAnnulus4D z₀ 0 (n + 1) :=
              fun ha_e ↦ (Finset.mem_sdiff.mp hR).2
                (Finset.mem_sdiff.mpr ⟨ha_e, fun hH ↦ (Finset.mem_sdiff.mp hH).2 hΛ_e⟩)
            have hgt : n + 1 < siteInfDist z₀ (fineBlock4D hNf e.1) := by
              by_contra hle_n1
              exact hnot_ann (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩)
            refine Finset.mem_sdiff.mpr ⟨?_, fun hH ↦ (Finset.mem_sdiff.mp hH).2 hΛ_e⟩
            have h0_le2 : 0 ≤ n + 2 := Nat.zero_le _
            unfold annulusBlockShell4D
            simp only [h0_le2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hslice_eq_y : blockFibreEuclField L Nc Nf
              (embedRegChartVec L hNf (Λ \ Λ_sub) y_r) e =
              blockFibreEuclField L Nc Nf (embedRegChartVec L hNf S_ext y_shell) e := by
            ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
            rw [rcse_dite_pos he, rcse_dite_pos he,
              coordBlockSlice_embedRegChartVec_in L hNf (Λ \ Λ_sub) y_r ⟨e, he⟩ hR,
              coordBlockSlice_embedRegChartVec_in L hNf S_ext y_shell ⟨e, he⟩ hS_in]
            change y_r (annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub) (⟨⟨e, he⟩, hR⟩, r)) =
              y_shell (annulusCoordPairEquiv4D L hNf S_ext (⟨⟨e, he⟩, hS_in⟩, r))
            dsimp only [y_shell]
            rw [Equiv.symm_apply_apply]
          unfold blockFibreGroupField
          rw [hVA_on e hdist_le, hslice_add, hslice_add, hslice_zero v hnot_sh0, zero_add, zero_add,
            hslice_eq_y, h0_yr, h0_vec]
          exact ⟨rfl, rfl⟩
        · rw [rcse_dite_neg hR, rcse_dite_neg hR]
          have hnot_Λ : fineBlock4D hNf e.1 ∉ Λ :=
            fun hΛ_e ↦ hR (Finset.mem_sdiff.mpr ⟨hΛ_e, hsub_e⟩)
          have hnot_ext : fineBlock4D hNf e.1 ∉ S_ext :=
            fun hs ↦ hR (hS_ext hs)
          have hV_out : carrierOnto L (W_out ⟨⟨e, he⟩, hnot_Λ⟩) = V_bg_Λ e := by
            dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos he]
            unfold patchNonTree; rw [rcse_dite_neg hnot_Λ]
          unfold blockFibreGroupField
          rw [hV_out, hVA_on e hdist_le, hslice_add, hslice_add, hslice_zero v hnot_sh0,
            hslice_zero y_shell hnot_ext, hslice_zero 0 hnot_ext, add_zero]
          simp [expEucl_zero]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      simp only [rcse_dite_neg he, expEucl_zero, mul_one]
      have h1 : nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of y_r)) e = 1 := by
        dsimp [nonTreeBgToGroupField, extendTreeOne]; simp [rcse_dite_neg he]
      have h2 : nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of 0)) e = 1 := by
        dsimp [nonTreeBgToGroupField, extendTreeOne]; simp [rcse_dite_neg he]
      have h3 : V_bg_A e = 1 := by
        dsimp [V_bg_A, nonTreeBgToGroupField, extendTreeOne]; simp [rcse_dite_neg he]
      rw [h1, h2, h3]; exact ⟨rfl, rfl⟩
  have hB_diff_eq : (B₁ x - B₀ x) - (B₁ y - B₀ y) =
      (A_ext (cast_sh x) y_shell - A_ext (cast_sh y) y_shell) -
        (A_ext (cast_sh x) 0 - A_ext (cast_sh y) 0) := by
    dsimp only [B₁, B₀, A_ext]
    unfold puncturedOuterPot annulusOuterPot puncturedLayerCoupling
    let P_B := Finset.univ.filter fun p : Plaquette4D Nf ↦
      plaquetteMinShellDist hNf z₀ p ≤ 0 + (n + 1) ∧ 0 + (n + 1) < plaquetteMaxShellDist hNf z₀ p
    let P_A := Finset.univ.filter fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = 0 + (n + 2 - 0)
    have hPB_sub : P_B ⊆ P_A := fun p hp ↦ by
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩
    have hp_verts : ∀ p ∈ P_A, ∀ y' ∈ ({p.1, shiftSite4D p.1 p.2.1.1,
        shiftSite4D p.1 p.2.1.2} : Finset (Site4D Nf)),
        siteInfDist z₀ (fineBlock4D hNf y') ≤ n + 2 := fun p hp y' hy' ↦ by
      have hmx : plaquetteMaxShellDist hNf z₀ p = n + 2 := by
        simpa using (Finset.mem_filter.mp hp).2
      unfold plaquetteMaxShellDist at hmx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl | rfl
      · exact (le_max_left _ _).trans hmx.le
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hmx.le
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hmx.le
    have hplaq_on_PB : ∀ (v : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) → ℝ)
        (p : Plaquette4D Nf), p ∈ P_B →
        plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
                  (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
              (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v))) p =
          plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh v) +
                embedRegChartVec L hNf S_ext y_shell)) p ∧
        plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
                  (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
              (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v))) p =
          plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh v) +
                embedRegChartVec L hNf S_ext 0)) p := fun v p hp ↦ by
      have hpA := hPB_sub hp
      have h1 := hU_match v (p.1, p.2.1.1) (hp_verts p hpA p.1 (by simp))
      have h2 := hU_match v (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hp_verts p hpA _ (by simp))
      have h3 := hU_match v (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hp_verts p hpA _ (by simp))
      have h4 := hU_match v (p.1, p.2.1.2) (hp_verts p hpA p.1 (by simp))
      unfold plaquetteHolonomy4D; dsimp only
      exact ⟨by rw [h1.1, h2.1, h3.1, h4.1], by rw [h1.2, h2.2, h3.2, h4.2]⟩
    have hplaq_off_PB : ∀ (ys : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 2) H 0) → ℝ)
        (p : Plaquette4D Nf), p ∈ P_A → p ∉ P_B →
        plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                embedRegChartVec L hNf S_ext ys)) p =
          plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                embedRegChartVec L hNf S_ext ys)) p := fun ys p hpA hpnot ↦ by
      have hmx : plaquetteMaxShellDist hNf z₀ p = n + 2 := by
        simpa using (Finset.mem_filter.mp hpA).2
      have hmn_gt : n + 1 < plaquetteMinShellDist hNf z₀ p := by
        by_contra hle
        exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, by omega⟩)
      have hnot1 : ∀ y' ∈ ({p.1, shiftSite4D p.1 p.2.1.1,
          shiftSite4D p.1 p.2.1.2} : Finset (Site4D Nf)),
          fineBlock4D hNf y' ∉ puncturedShell4D z₀ 0 (n + 2) H 1 := fun y' hy' hmem ↦ by
        have h1 := (Finset.mem_sdiff.mp hmem).1
        have h1_le : 1 ≤ n + 2 := by omega
        unfold annulusBlockShell4D at h1
        simp only [h1_le, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        unfold plaquetteMinShellDist at hmn_gt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with rfl | rfl | rfl
        · have := hmn_gt.trans_le (min_le_left _ _); omega
        · have := hmn_gt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); omega
        · have := hmn_gt.trans_le ((min_le_right _ _).trans (min_le_right _ _)); omega
      have hlink_eq : ∀ (y' : Site4D Nf) (μ : Fin 4),
          fineBlock4D hNf y' ∉ puncturedShell4D z₀ 0 (n + 2) H 1 →
          blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                embedRegChartVec L hNf S_ext ys) (y', μ) =
            blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                embedRegChartVec L hNf S_ext ys) (y', μ) := fun y' μ hnot ↦ by
        by_cases he : (y', μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · unfold blockFibreGroupField
          refine congrArg (V_bg_A (y', μ) * expEucl (carrierRange L) (isClosed_carrierRange L) ·) ?_
          ext r
          unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
          have hadd_cs : ∀ (u1 u2 : Fin (blockFibreDim L Nc Nf) → ℝ) (i : _),
              coordBlockSlice (u1 + u2) i r =
                coordBlockSlice u1 i r + coordBlockSlice u2 i r := fun _ _ _ ↦ rfl
          simp only [rcse_dite_pos he]
          rw [hadd_cs, hadd_cs,
            coordBlockSlice_embedRegChartVec_out L hNf _ (cast_sh x) ⟨(y', μ), he⟩ hnot,
            coordBlockSlice_embedRegChartVec_out L hNf _ (cast_sh y) ⟨(y', μ), he⟩ hnot]
        · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
          simp [rcse_dite_neg he]
      unfold plaquetteHolonomy4D; dsimp only
      rw [hlink_eq p.1 p.2.1.1 (hnot1 p.1 (by simp)),
        hlink_eq _ p.2.1.2 (hnot1 _ (by simp)),
        hlink_eq _ p.2.1.1 (hnot1 _ (by simp)),
        hlink_eq p.1 p.2.1.2 (hnot1 p.1 (by simp))]
    let L_B := Finset.univ.filter fun ℓ : Link4D Nc ↦
      coarseLinkMinShellDist z₀ ℓ ≤ 0 + (n + 1) ∧ 0 + (n + 1) < coarseLinkMaxShellDist z₀ ℓ
    let L_A := Finset.univ.filter fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = 0 + (n + 2 - 0)
    have hLB_sub : L_B ⊆ L_A := fun ℓ hℓ ↦ by
      have h1 := (Finset.mem_filter.mp hℓ).2
      have h2 := (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, by omega⟩
    have hℓ_ends : ∀ ℓ ∈ L_A,
        siteInfDist z₀ ℓ.1 ≤ n + 2 ∧ siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) ≤ n + 2 :=
      fun ℓ hℓ ↦ by
        have hmx : coarseLinkMaxShellDist z₀ ℓ = n + 2 := by
          simpa using (Finset.mem_filter.mp hℓ).2
        unfold coarseLinkMaxShellDist at hmx
        exact ⟨(le_max_left _ _).trans hmx.le, (le_max_right _ _).trans hmx.le⟩
    have hker_on_LB : ∀ (v : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) → ℝ)
        (ℓ : Link4D Nc), ℓ ∈ L_B →
        stapledLinkKer (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
                  (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
              (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v)))
            ℓ (carrierOnto L (V ℓ)) =
          stapledLinkKer (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh v) +
                embedRegChartVec L hNf S_ext y_shell))
            ℓ (carrierOnto L (V ℓ)) ∧
        stapledLinkKer (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
                  (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
              (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 v)))
            ℓ (carrierOnto L (V ℓ)) =
          stapledLinkKer (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh v) +
                embedRegChartVec L hNf S_ext 0))
            ℓ (carrierOnto L (V ℓ)) := fun v ℓ hℓ ↦ by
      have hends := hℓ_ends ℓ (hLB_sub hℓ)
      refine ⟨(stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun e he ↦ (hU_match v e (by rcases he with h1 | h2 <;> [rw [h1]; rw [h2]] <;>
            [exact hends.1; exact hends.2])).1) _).2.2,
        (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun e he ↦ (hU_match v e (by rcases he with h1 | h2 <;> [rw [h1]; rw [h2]] <;>
            [exact hends.1; exact hends.2])).2) _).2.2⟩
    have hker_off_LB : ∀ (ys : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 2) H 0) → ℝ)
        (ℓ : Link4D Nc), ℓ ∈ L_A → ℓ ∉ L_B →
        stapledLinkKer (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                embedRegChartVec L hNf S_ext ys))
            ℓ (carrierOnto L (V ℓ)) =
          stapledLinkKer (carrierRange L) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg_A
              (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                embedRegChartVec L hNf S_ext ys))
            ℓ (carrierOnto L (V ℓ)) := fun ys ℓ hℓA hℓnot ↦ by
      have hmx : coarseLinkMaxShellDist z₀ ℓ = n + 2 := by
        simpa using (Finset.mem_filter.mp hℓA).2
      have hmn_gt : n + 1 < coarseLinkMinShellDist z₀ ℓ := by
        by_contra hle
        exact hℓnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, by omega, by omega⟩)
      refine (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ (fun e he ↦ ?_)
        _).2.2
      have hnot1 : fineBlock4D hNf e.1 ∉ puncturedShell4D z₀ 0 (n + 2) H 1 := fun hmem ↦ by
        have h1 := (Finset.mem_sdiff.mp hmem).1
        have h1_le : 1 ≤ n + 2 := by omega
        unfold annulusBlockShell4D at h1
        simp only [h1_le, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        unfold coarseLinkMinShellDist at hmn_gt
        rcases he with he1 | he2
        · rw [he1] at h1; have := hmn_gt.trans_le (min_le_left _ _); omega
        · rw [he2] at h1; have := hmn_gt.trans_le (min_le_right _ _); omega
      by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · unfold blockFibreGroupField
        refine congrArg (V_bg_A e * expEucl (carrierRange L) (isClosed_carrierRange L) ·) ?_
        ext r
        unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        have hadd_cs : ∀ (u1 u2 : Fin (blockFibreDim L Nc Nf) → ℝ) (i : _),
            coordBlockSlice (u1 + u2) i r =
              coordBlockSlice u1 i r + coordBlockSlice u2 i r := fun _ _ _ ↦ rfl
        simp only [rcse_dite_pos hnt]
        rw [hadd_cs, hadd_cs,
          coordBlockSlice_embedRegChartVec_out L hNf _ (cast_sh x) ⟨e, hnt⟩ hnot1,
          coordBlockSlice_embedRegChartVec_out L hNf _ (cast_sh y) ⟨e, hnt⟩ hnot1]
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        simp [rcse_dite_neg hnt]
    have hP_sum :
        (∑ p ∈ P_B, (matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 x))) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 x))) p) -
            (matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 y))) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 y))) p)))) =
        ∑ p ∈ P_A, ((matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                  embedRegChartVec L hNf S_ext y_shell)) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                  embedRegChartVec L hNf S_ext y_shell)) p)) -
          (matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                  embedRegChartVec L hNf S_ext 0)) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                  embedRegChartVec L hNf S_ext 0)) p))) := by
      refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
        (Finset.sum_subset hPB_sub fun p hpA hpnot ↦ ?_)
      · rw [(hplaq_on_PB x p hp).1, (hplaq_on_PB x p hp).2,
          (hplaq_on_PB y p hp).1, (hplaq_on_PB y p hp).2]
        ring
      rw [hplaq_off_PB y_shell p hpA hpnot, hplaq_off_PB 0 p hpA hpnot]; ring
    have hL_sum :
        (∑ ℓ ∈ L_B, (Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 x)))
              ℓ (carrierOnto L (V ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 x)))
              ℓ (carrierOnto L (V ℓ))) -
            (Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of y_r))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of y_r))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 y)))
              ℓ (carrierOnto L (V ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))
                    (embedPuncturedToFullBg hNf z₀ 0 (n + 1) H W_bg_sub (W_out_of 0))
                    (embedPuncturedToFullOut hNf z₀ 0 (n + 1) H (W_out_of 0))))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) 0
                  (embedPuncturedShellVec L hNf z₀ 0 (n + 1) H 0 y)))
              ℓ (carrierOnto L (V ℓ)))))) =
        ∑ ℓ ∈ L_A, ((Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                  embedRegChartVec L hNf S_ext y_shell))
              ℓ (carrierOnto L (V ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                  embedRegChartVec L hNf S_ext y_shell))
              ℓ (carrierOnto L (V ℓ)))) -
          (Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh x) +
                  embedRegChartVec L hNf S_ext 0))
              ℓ (carrierOnto L (V ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg_A
                (embedRegChartVec L hNf (puncturedShell4D z₀ 0 (n + 2) H 1) (cast_sh y) +
                  embedRegChartVec L hNf S_ext 0))
              ℓ (carrierOnto L (V ℓ))))) := by
      refine (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_).trans
        (Finset.sum_subset hLB_sub fun ℓ hℓA hℓnot ↦ ?_)
      · rw [(hker_on_LB x ℓ hℓ).1, (hker_on_LB x ℓ hℓ).2,
          (hker_on_LB y ℓ hℓ).1, (hker_on_LB y ℓ hℓ).2]
        ring
      rw [hker_off_LB y_shell ℓ hℓA hℓnot, hker_off_LB 0 ℓ hℓA hℓnot]; ring
    change ((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _) - ((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _) -
        (((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _) - ((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _)) =
      (((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _) - ((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _)) -
        (((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _) - ((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _))
    have halg1 : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ),
        ((-β * a1 - b1) - (-β * a2 - b2)) - ((-β * a3 - b3) - (-β * a4 - b4)) =
          -β * ((a1 - a2) - (a3 - a4)) - ((b1 - b2) - (b3 - b4)) := by intros; ring
    have halg2 : ∀ (c1 c2 c3 c4 d1 d2 d3 d4 j1 j0 : ℝ),
        ((-β * c1 - d1 - j1) - (-β * c2 - d2 - j1)) -
          ((-β * c3 - d3 - j0) - (-β * c4 - d4 - j0)) =
          -β * ((c1 - c2) - (c3 - c4)) - ((d1 - d2) - (d3 - d4)) := by intros; ring
    rw [halg1, halg2]
    simp only [← Finset.sum_sub_distrib]
    rw [hP_sum, hL_sum]
  rw [hB_diff_eq]
  have hcx_box : ∀ j, cast_sh x j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ hx _
  have hcy_box : ∀ j, cast_sh y j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ hy _
  have hys_box : ∀ i, y_shell i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ hy_r _
  have h0_box : ∀ i : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 2) H 0),
      (0 : Fin _ → ℝ) i ∈ Set.Icc (-r_sf) r_sf := fun _ ↦
    ⟨by change -r_sf ≤ 0; linarith, hrsf_nn⟩
  have hcross := puncturedLayerCoupling_cleanActive_crossLip_le L hNf z₀ 0 (n + 2) H
    ha hβ hralign W_bg_ext W_out_ext V (Nat.zero_lt_succ (n + 1))
    (fun ℓ _ h1p _ η hη σ ↦ by
      rw [hV_ext_eq]
      exact halign_Λ ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl (h_ext_sub h1p)⟩)
        η hη σ)
    hcollar_cap (cast_sh y) (cast_sh x) hcy_box hcx_box y_shell 0 hys_box h0_box
  dsimp only [A_ext] at hcross ⊢
  have hnorm_cast : (∑ j, (cast_sh x j - cast_sh y j) ^ 2) = ∑ i, (x i - y i) ^ 2 := by
    let ec : Fin (puncturedShellDim4D L hNf z₀ 0 (n + 2) H 1) ≃
        Fin (puncturedShellDim4D L hNf z₀ 0 (n + 1) H 0) :=
      finCongr (congrArg (regBlockFibreDim L hNf) hsh_eq.symm)
    exact ec.sum_comp (fun i ↦ (x i - y i) ^ 2)
  have hnorm_ys : (∑ i, (y_shell i - (0 : Fin _ → ℝ) i) ^ 2) = ∑ i, (y_shell i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by change (y_shell i - 0) ^ 2 = _; ring
  rw [hnorm_cast, hnorm_ys] at hcross
  linarith [hcross]

set_option maxHeartbeats 2400000 in
-- region-size-free bootstrap of fixed-volume equipartition against punctured-annulus fading
/-- Region-size-free (`|Λ|`-free and hole-size-free) coordinate second-moment bound on any
    regional stapled chart box around a smooth collar background, obtained by bootstrapping
    `regChart_fixedVol_coord_sq_le_rcpf` on a fixed-radius punctured ball against
    `puncturedBlockAnnulus_lipschitz_pickup_fading_le` and
    `boxProbExpect_variance_le_of_midpoint_convex`. -/
private lemma regChart_uniform_coord_sq_le_rcpf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (δ_sm_max C_eq C_bg : ℝ),
      0 < r_sf ∧ r_sf ≤ 1 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 400 ∧
      0 < δ_sm_max ∧ 0 < C_eq ∧ 0 < C_bg ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {β δ_sm : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        1 ≤ β → 0 ≤ δ_sm → δ_sm ≤ δ_sm_max →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * Real.sqrt δ_sm) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * (80 * Real.sqrt δ_sm)) →
        Continuous (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) ∧
        ∀ i : Fin (regBlockFibreDim L hNf Λ),
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
              (fun x ↦ (x i) ^ 2) ≤
            C_eq * (1 + Real.log β) / β + C_bg * δ_sm := by
  obtain ⟨r_0_c, C_eq_vol, C_bg_vol, hr0c_pos, _, _, hCvol_pos, hfixed_thm⟩ :=
    regChart_fixedVol_coord_sq_le_rcpf L ha_pos ha_max
  obtain ⟨r_0_f, hr0f_pos, _, _, hfade_thm⟩ :=
    puncturedBlockAnnulus_lipschitz_pickup_fading_le L
  obtain ⟨r_0_m, hr0m_pos, _, _, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  let d := L.repDim
  let m := blockFibreLieDim L
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos L)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hcc_pos : 0 < cleanCollarPathRadius L := by
    let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
      (Classical.choose (exists_ball_subset_exp_lieTangent
        (carrierRange L) (isClosed_carrierRange L)) / 2)
    have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
    have hr_b := cleanCollarChartRadius_pos L
    have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent
      (carrierRange L) (isClosed_carrierRange L))).1
    have hgp : 0 < g_rad := lt_min (by positivity) (by positivity)
    rw [hdef]; positivity
  set cap_sc : ℝ := sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ))
  have hcap_pos : 0 < cap_sc := div_pos hc_a_pos (by positivity)
  set r_m_0 : ℝ := min (min (min r_0_c r_0_f) (min r_0_m (1 / 400)))
    (min (cap_sc / 32) (cleanCollarPathRadius L / 70))
  have hrm0_pos : 0 < r_m_0 :=
    lt_min (lt_min (lt_min hr0c_pos hr0f_pos) (lt_min hr0m_pos (by norm_num)))
      (lt_min (div_pos hcap_pos (by norm_num)) (div_pos hcc_pos (by norm_num)))
  set r_sf : ℝ := r_m_0 / Real.sqrt (m : ℝ)
  have hrsf_pos : 0 < r_sf := div_pos hrm0_pos hsm_pos
  have hrm_eq : Real.sqrt (m : ℝ) * r_sf = r_m_0 := mul_div_cancel₀ r_m_0 hsm_pos.ne'
  have hrsf_le1 : r_sf ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (blockFibreLieDim_pos L)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm1
    have h400 : r_m_0 ≤ 1 / 400 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [div_le_one hsm_pos]; linarith
  have hrm_400 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 400 := by
    rw [hrm_eq]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set r_sm_lim : ℝ := min (1 / (80 * 32))
    (min (cap_sc / (2 * 81)) (cleanCollarPathRadius L / (4 * 80)))
  have hrsm_pos : 0 < r_sm_lim :=
    lt_min (by norm_num)
      (lt_min (div_pos hcap_pos (by norm_num)) (div_pos hcc_pos (by norm_num)))
  set δ_sm_max : ℝ := r_sm_lim ^ 2
  have hδmax_pos : 0 < δ_sm_max := pow_pos hrsm_pos 2
  set C_ℓ : ℝ := 54 * Real.sqrt (d : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
  set c_κ : ℝ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
  have hcκ_pos : 0 < c_κ := by dsimp [c_κ]; positivity
  have hCℓ_pos : 0 < C_ℓ := by
    dsimp [C_ℓ]; have := cleanStapledKerCrossConst_pos L; positivity
  obtain ⟨hq_nn, hq_lt1, hq_bound⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  set q := annulusCleanContractionRatio L a_ker
  set K_fade : ℝ := 2 * ((C_ℓ / c_κ) ^ 2) ^ 2 * ((49 * m : ℕ) : ℝ)
  have hKf_pos : 0 < K_fade := by
    dsimp [K_fade]
    have hm49 : (0 : ℝ) < ((49 * m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by decide) (blockFibreLieDim_pos L))
    positivity
  obtain ⟨n_star, hn_star⟩ := exists_nat_quartic_geom_small_rcpf hq_nn hq_lt1 hKf_pos
  let N_b_star : ℕ := (2 * (n_star + 1) + 1) ^ 4
  set C_eq : ℝ := 2 / c_κ + 4 * (C_eq_vol N_b_star)
  set C_bg : ℝ := 4 * (C_bg_vol N_b_star)
  have hCeq_pos : 0 < C_eq := by
    dsimp [C_eq]; have := (hCvol_pos N_b_star).1; positivity
  have hCbg_pos : 0 < C_bg := by
    dsimp [C_bg]; have := (hCvol_pos N_b_star).2; positivity
  refine ⟨r_sf, δ_sm_max, C_eq, C_bg, hrsf_pos, hrsf_le1, hrm_400, hδmax_pos,
    hCeq_pos, hCbg_pos, ?_⟩
  intro Nc Nf _ _ hNf Λ β δ_sm W_bg_Λ W_out V hβ1 hδ_nn hδ_le hplaq_Λ halign_Λ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hlt : -r_sf < r_sf := by linarith
  have hrs_le : Real.sqrt δ_sm ≤ r_sm_lim := by
    have h1 := Real.sqrt_le_sqrt hδ_le
    rwa [Real.sqrt_sq hrsm_pos.le] at h1
  set D_Λ := regBlockFibreDim L hNf Λ
  let H_Λ := regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V
  have hrm_le_m : Real.sqrt (m : ℝ) * r_sf ≤ r_0_m := by
    rw [hrm_eq]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcap_Λ : 2 * Real.sqrt (m : ℝ) * r_sf + Real.sqrt δ_sm + 80 * Real.sqrt δ_sm ≤ cap_sc := by
    rw [mul_assoc 2, hrm_eq]
    have h1 : r_m_0 ≤ cap_sc / 32 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Real.sqrt δ_sm ≤ cap_sc / (2 * 81) :=
      hrs_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  obtain ⟨hκ_pos, hHΛ_c, hHΛ_mc⟩ := hconv_thm hNf Λ W_bg_Λ W_out V ha_pos ha_max hβ_pos.le
    hrsf_pos.le (Real.sqrt_nonneg _) (by positivity) hrm_le_m hplaq_Λ halign_Λ hcap_Λ
  refine ⟨hHΛ_c, fun i_goal ↦ ?_⟩
  have : Nonempty (Fin D_Λ) := ⟨i_goal⟩
  set κ := kappaStapledChart L a_ker β
  have hκ_ge : c_κ * β ≤ κ := by
    dsimp [κ, c_κ]; unfold kappaStapledChart
    have := (killingRatio_pos L).le; linarith
  let E_sq : Fin D_Λ → ℝ := fun j ↦ boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x ↦ (x j) ^ 2)
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ E_sq Finset.univ_nonempty
  set M_sup : ℝ := E_sq i_max
  have hE_le_M : ∀ j : Fin D_Λ, E_sq j ≤ M_sup := fun j ↦ hi_max j (Finset.mem_univ j)
  have hM_nn : 0 ≤ M_sup := by
    dsimp [M_sup, E_sq]; unfold boxProbExpect
    exact div_nonneg (boxIterIntegral_nonneg_on_box_rcpf D_Λ hrsf_pos.le fun x _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (boxIterIntegral_pos_of_continuous_pos hlt D_Λ (Real.continuous_exp.comp hHΛ_c.neg)
        fun _ _ ↦ Real.exp_pos _).le
  have hfrob_tr : ∀ A B : Matrix (Fin d) (Fin d) ℂ, frobNorm (A + B) ≤ frobNorm A + frobNorm B :=
    fun A B ↦ by
      have hcs := abs_frobInner_le_mul_rcse A B
      have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
        rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
          frobInner_add_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
          frobInner_self_eq_frobNorm_sq]
        linarith [(abs_le.mp hcs).2]
      exact (abs_le_of_sq_le_sq' hsq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))).2
  have hper_idx : ∀ j : Fin D_Λ,
      E_sq j ≤ 1 / κ + 2 * (C_eq_vol N_b_star * (1 + Real.log β) / β + C_bg_vol N_b_star * δ_sm) +
        (1 / 2) * M_sup := fun j ↦ by
    have hxj_c : Continuous (fun x : Fin D_Λ → ℝ ↦ x j) := continuous_apply j
    have hxj_lip : ∀ x y : Fin D_Λ → ℝ,
        (∀ k, x k ∈ Set.Icc (-r_sf) r_sf) → (∀ k, y k ∈ Set.Icc (-r_sf) r_sf) →
        |x j - y j| ≤ (1 : ℝ) * Real.sqrt (∑ k : Fin D_Λ, (x k - y k) ^ 2) := fun x y _ _ ↦ by
      rw [one_mul, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k : Fin D_Λ ↦ (x k - y k) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j))
    have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ_pos zero_le_one
      hHΛ_c hxj_c hHΛ_mc hxj_lip
    rw [one_pow] at hvar
    let p_j := (annulusCoordPairEquiv4D L hNf Λ).symm j
    let u_j := p_j.1
    let r_j := p_j.2
    let z_j := fineBlock4D hNf u_j.1.1.1
    let H := Finset.univ \ Λ
    let Λ_sub := puncturedAnnulus4D z_j 0 (n_star + 1) H
    have hsub : Λ_sub ⊆ Λ := fun w hw ↦
      Classical.not_not.mp fun hnot ↦ (Finset.mem_sdiff.mp hw).2
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
    have hzj_sub : z_j ∈ Λ_sub :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z_j, Nat.zero_le _,
        by simp [siteInfDist_self]⟩,
        fun hH ↦ (Finset.mem_sdiff.mp hH).2 u_j.2⟩
    have hzj_sh_top : z_j ∈ puncturedShell4D z_j 0 (n_star + 1) H (n_star + 1) :=
      Finset.mem_sdiff.mpr ⟨by
        simp [annulusBlockShell4D, siteInfDist_self],
        fun hH ↦ (Finset.mem_sdiff.mp hH).2 u_j.2⟩
    let j_sub : Fin (regBlockFibreDim L hNf Λ_sub) :=
      annulusCoordPairEquiv4D L hNf Λ_sub (⟨u_j.1, hzj_sub⟩, r_j)
    let D_sh := puncturedShellDim4D L hNf z_j 0 (n_star + 1) H
    let e_p := puncturedChartEquivFlatDim L hNf z_j 0 (n_star + 1) H
    let j_in : Fin (D_sh (n_star + 1)) :=
      annulusCoordPairEquiv4D L hNf (puncturedShell4D z_j 0 (n_star + 1) H (n_star + 1))
        (⟨u_j.1, hzj_sh_top⟩, r_j)
    have he_p_eq : e_p j_sub = Fin.castAdd (flatDim D_sh n_star) j_in := by
      dsimp only [e_p, puncturedChartEquivFlatDim, j_sub, j_in]
      rw [Equiv.trans_apply, (annulusCoordPairEquiv4D L hNf Λ_sub).symm_apply_apply]
      dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
      change finSumFinEquiv
        (((annulusCoordPairEquiv4D L hNf
            (puncturedShell4D z_j 0 (n_star + 1) H (n_star + 1))).sumCongr _)
          (Equiv.sumProdDistrib _ _ _
            ((if h1 : fineBlock4D hNf u_j.1.1.1 ∈
                puncturedShell4D z_j 0 (n_star + 1) H (n_star + 1) then
                Sum.inl ⟨u_j.1, h1⟩
              else Sum.inr _), r_j))) = _
      rw [rcse_dite_pos hzj_sh_top]
      rfl
    have hhead_j : ∀ x_s : Fin (regBlockFibreDim L hNf Λ_sub) → ℝ,
        flatHead D_sh (n_star + 1) (fun k ↦ x_s (e_p.symm k)) j_in = x_s j_sub := fun x_s ↦ by
      change x_s (e_p.symm (Fin.castAdd (flatDim D_sh n_star) j_in)) = x_s j_sub
      rw [← he_p_eq, e_p.symm_apply_apply]
    let W_bg_sub : NonTreeIn4D Nc Nf hNf Λ_sub → G := fun u ↦ W_bg_Λ ⟨u.1, hsub u.2⟩
    let W_out_of : (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) →
        NonTreeOut4D Nc Nf hNf Λ_sub → G := fun yr v ↦
      if hr : fineBlock4D hNf v.1.1.1 ∈ Λ \ Λ_sub then
        liftFromCarrier L (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf (Λ \ Λ_sub) yr) v.1.1)
      else
        W_out ⟨v.1, fun hΛ ↦ hr (Finset.mem_sdiff.mpr ⟨hΛ, v.2⟩)⟩
    set V_bg_Λ := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    have hV_yr_eq : ∀ yr : Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ,
        nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of yr)) =
          blockFibreGroupField L Nc Nf V_bg_Λ (embedRegChartVec L hNf (Λ \ Λ_sub) yr) :=
      fun yr ↦ by
        funext e
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · dsimp [nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos he]; unfold patchNonTree
          by_cases hS : fineBlock4D hNf e.1 ∈ Λ_sub
          · have hnotR : fineBlock4D hNf e.1 ∉ Λ \ Λ_sub :=
              fun hr ↦ (Finset.mem_sdiff.mp hr).2 hS
            rw [rcse_dite_pos hS,
              ((embedRegChartVec_laws L hNf (Λ \ Λ_sub)).2.2.2.2.2 V_bg_Λ yr e hnotR).2]
            dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos he]
            unfold patchNonTree; rw [rcse_dite_pos (hsub hS)]
          · rw [rcse_dite_neg hS]; dsimp [W_out_of]
            by_cases hR : fineBlock4D hNf e.1 ∈ Λ \ Λ_sub
            · rw [rcse_dite_pos hR, (liftFromCarrier_laws L).2]
            · rw [rcse_dite_neg hR,
                ((embedRegChartVec_laws L hNf (Λ \ Λ_sub)).2.2.2.2.2 V_bg_Λ yr e hR).2]
              have hnotΛ : fineBlock4D hNf e.1 ∉ Λ :=
                fun hΛ ↦ hR (Finset.mem_sdiff.mpr ⟨hΛ, hS⟩)
              dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_pos he]
              unfold patchNonTree; rw [rcse_dite_neg hnotΛ]
        · dsimp [nonTreeBgToGroupField, extendTreeOne]; rw [rcse_dite_neg he]
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero
          simp only [rcse_dite_neg he, expEucl_zero, mul_one]
          dsimp [V_bg_Λ, nonTreeBgToGroupField, extendTreeOne]; simp [rcse_dite_neg he]
    have hV_zero_eq : nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub (W_out_of 0)) =
        V_bg_Λ := by
      rw [hV_yr_eq 0]
      have h0 : embedRegChartVec L hNf (Λ \ Λ_sub) 0 = 0 := by
        have := (embedRegChartVec_laws L hNf (Λ \ Λ_sub)).2.2.1 0 (0 : Fin _ → ℝ)
        simpa using this
      rw [h0]; funext e; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [rcse_dite_pos he]
        have hz : nonTreeVecToEucl L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℝ) ⟨e, he⟩ = 0 := by
          ext r; rfl
        rw [hz, expEucl_zero, mul_one]
      · simp [rcse_dite_neg he]
    have hcard_sub : Λ_sub.card ≤ N_b_star :=
      (Finset.card_le_card Finset.sdiff_subset).trans (by
        rw [concentricBlockAnnulus_zero_eq_ball]
        exact card_ball_siteInfDist_le_rcse z_j (n_star + 1))
    have hcol_sub : regCollarBlocks Nc 1 Λ_sub ⊆ regCollarBlocks Nc 1 Λ := fun w hw ↦ by
      obtain ⟨_, z, hz, hzw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, z, hsub hz, hzw⟩
    have hact_sub : regActiveCoarseLinks Nc Λ_sub ⊆ regActiveCoarseLinks Nc Λ := fun ℓ hℓ ↦ by
      rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl (hsub h1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr (hsub h2)⟩
    have hrm_min_c : Real.sqrt (m : ℝ) * r_sf ≤ min r_0_c (1 / 400) := by
      refine le_min ?_ hrm_400
      rw [hrm_eq]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h80_32 : 80 * Real.sqrt δ_sm ≤ 1 / 32 := by
      have h1 : Real.sqrt δ_sm ≤ 1 / (80 * 32) := hrs_le.trans (min_le_left _ _)
      linarith
    have hfixed_0 := hfixed_thm hNf Λ_sub hcard_sub W_bg_sub (W_out_of 0) V hβ1 hrsf_pos hrsf_le1
      hδ_nn hrm_min_c h80_32 (by linarith [hcap_Λ])
      (fun p hp ↦ by rw [hV_zero_eq]; exact hplaq_Λ p (hcol_sub hp))
      (fun ℓ hℓ η hη σ ↦ by rw [hV_zero_eq]; exact halign_Λ ℓ (hact_sub hℓ) η hη σ) j_sub
    obtain ⟨_, hH0_sub_c, _⟩ := hconv_thm hNf Λ_sub W_bg_sub (W_out_of 0) V ha_pos ha_max hβ_pos.le
      hrsf_pos.le (Real.sqrt_nonneg _) (by positivity) hrm_le_m
      (fun p hp ↦ by rw [hV_zero_eq]; exact hplaq_Λ p (hcol_sub hp))
      (fun ℓ hℓ η hη σ ↦ by rw [hV_zero_eq]; exact halign_Λ ℓ (hact_sub hℓ) η hη σ) hcap_Λ
    set μ₀ : ℝ := boxProbExpect (regBlockFibreDim L hNf Λ_sub) (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ_sub (a_ker * β) β W_bg_sub (W_out_of 0) V)
      (fun x_s ↦ x_s j_sub)
    have hμ₀_sq : μ₀ ^ 2 ≤ C_eq_vol N_b_star * (1 + Real.log β) / β + C_bg_vol N_b_star * δ_sm := by
      have hjen : μ₀ ^ 2 ≤ boxProbExpect (regBlockFibreDim L hNf Λ_sub) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_sub (a_ker * β) β W_bg_sub (W_out_of 0) V)
          (fun x_s ↦ (x_s j_sub) ^ 2) := by
        have hm := boxProbExpect_mono
          (φ := fun x_s ↦ (2 * μ₀) * x_s j_sub + (-μ₀ ^ 2))
          (ψ := fun x_s ↦ (x_s j_sub) ^ 2) hlt hH0_sub_c
          ((continuous_const.mul (continuous_apply j_sub)).add continuous_const)
          ((continuous_apply j_sub).pow 2)
          (fun x_s _ ↦ by
            nlinarith [sq_nonneg (x_s j_sub - μ₀)])
        rw [boxProbExpect_add
            (φ := fun x_s ↦ (2 * μ₀) * x_s j_sub) (ψ := fun _ ↦ -μ₀ ^ 2)
            hH0_sub_c (continuous_const.mul (continuous_apply j_sub)) continuous_const,
          boxProbExpect_const_mul
            (φ := fun x_s ↦ x_s j_sub) hH0_sub_c (continuous_apply j_sub) (2 * μ₀),
          boxProbExpect_const hlt hH0_sub_c] at hm
        dsimp only [μ₀] at hm; nlinarith
      exact hjen.trans hfixed_0
    let S_ext := puncturedShell4D z_j 0 (n_star + 2) H 0
    have hS_ext : S_ext ⊆ Λ \ Λ_sub := fun w hw ↦ by
      have hw1 := Finset.mem_sdiff.mp hw
      have hwΛ : w ∈ Λ := Classical.not_not.mp fun hnot ↦
        hw1.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
      have hdist : siteInfDist z_j w = n_star + 2 := by
        simpa [annulusBlockShell4D] using hw1.1
      refine Finset.mem_sdiff.mpr ⟨hwΛ, fun hsub_w ↦ ?_⟩
      have hle : siteInfDist z_j w ≤ n_star + 1 := by
        simpa [puncturedAnnulus4D, concentricBlockAnnulus4D] using (Finset.mem_sdiff.mp hsub_w).1
      omega
    let y_shell_of : (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) →
        (Fin (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0) → ℝ) := fun yr idx ↦
      let p := (annulusCoordPairEquiv4D L hNf S_ext).symm idx
      yr (annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub) (⟨p.1.1, hS_ext p.1.2⟩, p.2))
    let B_fn : (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) → ℝ := fun yr ↦
      |μ₀| + (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star) *
        Real.sqrt (∑ idx, (y_shell_of yr idx) ^ 2)
    have hB_c : Continuous B_fn :=
      continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_finsetSum _ fun idx _ ↦ ((continuous_apply _).pow 2))))
    have hcond_pm : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        ∀ yr : Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ,
          (∀ k, yr k ∈ Set.Icc (-r_sf) r_sf) →
          Continuous (regStapledChartNegLogDensity L hNf Λ_sub (a_ker * β) β W_bg_sub
            (W_out_of yr) V) ∧
          boxProbExpect (regBlockFibreDim L hNf Λ_sub) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_sub (a_ker * β) β W_bg_sub (W_out_of yr) V)
            (fun x_s ↦ sgn * x_s j_sub) ≤ B_fn yr := fun sgn hsgn yr hyr ↦ by
      set r_p1 := Real.sqrt δ_sm + 4 * r_m_0
      set r_a1 := 80 * Real.sqrt δ_sm + 10 * r_m_0
      obtain ⟨hp_sh, hs_sh⟩ := regChart_pointwise_box_shift_le_rcpf L hNf (Λ \ Λ_sub) hrsf_pos.le
        (hrm_400.trans (by norm_num)) V_bg_Λ hyr
      rw [hrm_eq] at hp_sh hs_sh
      have hplaq_both : ∀ W_o ∈ ({W_out_of yr, W_out_of 0} : Set _),
          ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ_sub →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub W_o)) p).1.1 - 1) ≤
              2 * r_p1 := fun W_o hWo p hp ↦ by
        have h0p := hplaq_Λ p (hcol_sub hp)
        rcases hWo with rfl | h0
        · rw [hV_yr_eq yr]
          have hsp : (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) p).1.1 - 1 =
              ((plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg_Λ
                  (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) p).1.1 -
                (plaquetteHolonomy4D V_bg_Λ p).1.1) +
              ((plaquetteHolonomy4D V_bg_Λ p).1.1 - 1) := by abel
          rw [hsp]; dsimp [r_p1]
          linarith [(hfrob_tr _ _).trans (add_le_add (hp_sh p) h0p)]
        · rw [Set.mem_singleton_iff.mp h0, hV_zero_eq]; dsimp [r_p1]; linarith [hrm0_pos]
      have halign_both : ∀ W_o ∈ ({W_out_of yr, W_out_of 0} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc Λ_sub,
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_sub W_bg_sub W_o)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_a1 := fun W_o hWo ℓ hℓ η hη σ ↦ by
        have h0s := halign_Λ ℓ (hact_sub hℓ) η hη σ
        rcases hWo with rfl | h0
        · rw [hV_yr_eq yr]
          have hm : frobNorm ((((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) -
              (((stapledPathHolonomy V_bg_Λ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1)) ≤
              frobNorm (((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) ℓ η σ)⁻¹).1.1 -
                ((stapledPathHolonomy V_bg_Λ ℓ η σ)⁻¹).1.1) +
                frobNorm ((carrierOnto L (V ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) :=
            unitary_mul_diff_frobNorm_le_rcpf
              ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) ℓ η σ)⁻¹).1
              ((stapledPathHolonomy V_bg_Λ ℓ η σ)⁻¹).1
              (carrierOnto L (V ℓ)).1 (carrierOnto L (V ℓ)).1
          rw [sub_self, frobNorm_zero, add_zero] at hm
          have hsp : (((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1 =
            ((((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) -
              (((stapledPathHolonomy V_bg_Λ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1)) +
            ((((stapledPathHolonomy V_bg_Λ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1) := by abel
          rw [hsp]; dsimp only [r_a1]
          have hs_le : frobNorm (((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg_Λ
                (embedRegChartVec L hNf (Λ \ Λ_sub) yr)) ℓ η σ)⁻¹).1.1 -
              ((stapledPathHolonomy V_bg_Λ ℓ η σ)⁻¹).1.1) ≤ 20 * r_m_0 := by
            exact hs_sh ℓ η σ
          linarith [(hfrob_tr _ _).trans (add_le_add (hm.trans hs_le) h0s)]
        · rw [Set.mem_singleton_iff.mp h0, hV_zero_eq]; dsimp only [r_a1]; linarith [hrm0_pos, h0s]
      have hrm_le_f : Real.sqrt (m : ℝ) * r_sf ≤ r_0_f := by
        rw [hrm_eq]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      have hcap_1 : 2 * Real.sqrt (m : ℝ) * r_sf + r_p1 + r_a1 ≤ cap_sc := by
        rw [mul_assoc 2, hrm_eq]; dsimp only [r_p1, r_a1]
        have h1 : r_m_0 ≤ cap_sc / 32 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : Real.sqrt δ_sm ≤ cap_sc / (2 * 81) :=
          hrs_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hcc_1 : 2 * r_a1 + 15 * Real.sqrt (m : ℝ) * r_sf ≤ cleanCollarPathRadius L := by
        rw [mul_assoc 15, hrm_eq]; dsimp only [r_a1]
        have h1 : r_m_0 ≤ cleanCollarPathRadius L / 70 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h2 : Real.sqrt δ_sm ≤ cleanCollarPathRadius L / (4 * 80) :=
          hrs_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have hcc_0 : 2 * (80 * Real.sqrt δ_sm) + 15 * Real.sqrt (m : ℝ) * r_sf ≤
          cleanCollarPathRadius L := by
        dsimp [r_a1] at hcc_1; linarith [hrm0_pos]
      obtain ⟨_, hHyr_c, _⟩ := hconv_thm hNf Λ_sub W_bg_sub (W_out_of yr) V ha_pos ha_max hβ_pos.le
        hrsf_pos.le (by dsimp [r_p1]; positivity) (by dsimp [r_a1]; positivity) hrm_le_m
        (hplaq_both (W_out_of yr) (Set.mem_insert _ _))
        (halign_both (W_out_of yr) (Set.mem_insert _ _)) hcap_1
      refine ⟨hHyr_c, ?_⟩
      have hagree : ∀ v : NonTreeOut4D Nc Nf hNf Λ_sub,
          siteInfDist z_j (fineBlock4D hNf v.1.1.1) ≤ 0 + (n_star + 1) →
          W_out_of yr v = W_out_of 0 v := fun v hle ↦ by
        have hnotR : fineBlock4D hNf v.1.1.1 ∉ Λ \ Λ_sub := fun hr ↦
          v.2 (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩,
            fun hH ↦ (Finset.mem_sdiff.mp hH).2 (Finset.mem_sdiff.mp hr).1⟩)
        dsimp [W_out_of]; rw [rcse_dite_neg hnotR, rcse_dite_neg hnotR]
      set ℓ_c := annulusCleanCrossConst L (a_ker * β) β
      have hℓ_eq : ℓ_c = C_ℓ * β := by
        dsimp [ℓ_c, C_ℓ]; unfold annulusCleanCrossConst; ring
      have hℓ_nn : 0 ≤ ℓ_c := by rw [hℓ_eq]; positivity
      set N_ys := Real.sqrt (∑ idx, (y_shell_of yr idx) ^ 2)
      set lam_yr := ℓ_c * N_ys
      have hlam_nn : 0 ≤ lam_yr := mul_nonneg hℓ_nn (Real.sqrt_nonneg _)
      have hB_lip := puncturedOuterPot_subRegion_crossLip_le_rcpf L hNf Λ z_j n_star
        (mul_nonneg ha_pos.le hβ_pos.le) hβ_pos.le hrsf_pos.le (by positivity)
        W_bg_Λ W_out V halign_Λ hcc_0 yr hyr
      let G_in : (Fin (D_sh (n_star + 1)) → ℝ) → ℝ := fun x_in ↦ sgn * x_in j_in
      have hG_c : Continuous G_in := continuous_const.mul (continuous_apply j_in)
      have hG_lip : ∀ x y : Fin (D_sh (n_star + 1)) → ℝ,
          (∀ k, x k ∈ Set.Icc (-r_sf) r_sf) → (∀ k, y k ∈ Set.Icc (-r_sf) r_sf) →
          |G_in x - G_in y| ≤ (1 : ℝ) * Real.sqrt (∑ k, (x k - y k) ^ 2) := fun x y _ _ ↦ by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hrw : G_in x - G_in y = sgn * (x j_in - y j_in) := by dsimp [G_in]; ring
        rw [hrw, abs_mul, hs1, one_mul, one_mul, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ (x k - y k) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j_in))
      have hfade := hfade_thm hNf z_j 0 n_star H W_bg_sub (W_out_of yr) (W_out_of 0) V
        ha_pos ha_max hβ_pos.le hrsf_pos (by dsimp [r_p1]; positivity)
        (by dsimp [r_a1]; positivity) hrm_le_f hcap_1 hcc_1 hagree hplaq_both halign_both
        hlam_nn hB_lip zero_le_one hG_c hG_lip
      have hG_comp : (fun x_s : Fin (regBlockFibreDim L hNf Λ_sub) → ℝ ↦
            G_in (flatHead D_sh (n_star + 1) (fun k ↦ x_s (e_p.symm k)))) =
          fun x_s ↦ sgn * x_s j_sub := by
        funext x_s; dsimp [G_in]; rw [hhead_j x_s]
      rw [hG_comp, one_mul] at hfade
      have h0_sgn : boxProbExpect (regBlockFibreDim L hNf Λ_sub) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_sub (a_ker * β) β W_bg_sub (W_out_of 0) V)
          (fun x_s ↦ sgn * x_s j_sub) ≤ |μ₀| := by
        rw [boxProbExpect_const_mul hH0_sub_c (continuous_apply j_sub) sgn]
        change sgn * μ₀ ≤ |μ₀|
        rcases hsgn with rfl | rfl
        · rw [one_mul]; exact le_abs_self μ₀
        · rw [neg_one_mul]; exact neg_le_abs μ₀
      have hslope_le : chainSlopeConst κ ℓ_c lam_yr n_star / κ ≤
          (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star) * N_ys := by
        unfold chainSlopeConst
        have h2 : ℓ_c / κ ≤ C_ℓ / c_κ := by
          rw [hℓ_eq, div_le_div_iff₀ hκ_pos hcκ_pos]
          nlinarith [hCℓ_pos, hκ_ge]
        have h3 : (ℓ_c / κ) ^ 2 ≤ (C_ℓ / c_κ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hℓ_nn hκ_pos.le) h2 2
        have h4 : Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n_star) ≤
            Real.sqrt (q ^ n_star) :=
          Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (hq_bound hβ_pos.le) n_star)
        calc ℓ_c * lam_yr / κ * Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n_star) / κ
            = (ℓ_c / κ) ^ 2 * Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n_star) * N_ys := by
                dsimp [lam_yr]; field_simp [hκ_pos.ne']
          _ ≤ (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star) * N_ys :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (sq_nonneg _))
                (Real.sqrt_nonneg _)
      have habs := (abs_le.mp hfade).2
      dsimp [B_fn]
      linarith
    have hmarg_pos := regStapledChart_subRegion_marginal_expect_le
      (φ := fun x_s ↦ (1 : ℝ) * x_s j_sub) L hNf hsub hrsf_pos
      W_bg_Λ W_out V hHΛ_c (continuous_const.mul (continuous_apply j_sub)) hB_c
      (hcond_pm 1 (Or.inl rfl))
    have hmarg_neg := regStapledChart_subRegion_marginal_expect_le
      (φ := fun x_s ↦ (-1 : ℝ) * x_s j_sub) L hNf hsub hrsf_pos
      W_bg_Λ W_out V hHΛ_c (continuous_const.mul (continuous_apply j_sub)) hB_c
      (hcond_pm (-1) (Or.inr rfl))
    dsimp only at hmarg_pos hmarg_neg
    have hproj_j : ∀ x_Λ : Fin D_Λ → ℝ,
        x_Λ (annulusCoordPairEquiv4D L hNf Λ
          (⟨((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).1.1,
            hsub ((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).1.2⟩,
            ((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).2)) = x_Λ j := fun x_Λ ↦ by
      dsimp only [j_sub]; rw [Equiv.symm_apply_apply]
      dsimp only [u_j, r_j, p_j]
      have hp_eta : (⟨p_j.1.1, hsub hzj_sub⟩, p_j.2) = p_j := by
        ext <;> rfl
      rw [hp_eta, Equiv.apply_symm_apply]
    have hfn_pos : (fun x_Λ : Fin D_Λ → ℝ ↦ (1 : ℝ) * x_Λ
          (annulusCoordPairEquiv4D L hNf Λ
            (⟨((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).1.1,
              hsub ((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).1.2⟩,
              ((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).2))) =
        fun x_Λ ↦ x_Λ j := by
      funext x_Λ; rw [hproj_j x_Λ, one_mul]
    have hfn_neg : (fun x_Λ : Fin D_Λ → ℝ ↦ (-1 : ℝ) * x_Λ
          (annulusCoordPairEquiv4D L hNf Λ
            (⟨((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).1.1,
              hsub ((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).1.2⟩,
              ((annulusCoordPairEquiv4D L hNf Λ_sub).symm j_sub).2))) =
        fun x_Λ ↦ (-1 : ℝ) * x_Λ j := by
      funext x_Λ; rw [hproj_j x_Λ]
    rw [hfn_pos] at hmarg_pos
    rw [hfn_neg, boxProbExpect_const_mul hHΛ_c hxj_c (-1), neg_one_mul] at hmarg_neg
    let proj_rest : (Fin D_Λ → ℝ) → (Fin (regBlockFibreDim L hNf (Λ \ Λ_sub)) → ℝ) :=
      fun x_Λ idx ↦
        let p := (annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub)).symm idx
        x_Λ (annulusCoordPairEquiv4D L hNf Λ (⟨p.1.1, (Finset.mem_sdiff.mp p.1.2).1⟩, p.2))
    have hmean_abs : |boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_Λ ↦ x_Λ j)| ≤
        boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_Λ ↦ B_fn (proj_rest x_Λ)) :=
      abs_le.mpr ⟨by linarith [hmarg_neg], hmarg_pos⟩
    let f_norm : (Fin D_Λ → ℝ) → ℝ := fun x_Λ ↦
      Real.sqrt (∑ idx, (y_shell_of (proj_rest x_Λ) idx) ^ 2)
    have hfn_c : Continuous f_norm :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun idx _ ↦
        ((continuous_apply _).pow 2))
    have hB_exp : boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_Λ ↦ B_fn (proj_rest x_Λ)) =
        |μ₀| + (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star) *
          boxProbExpect D_Λ (-r_sf) r_sf H_Λ f_norm := by
      change boxProbExpect D_Λ (-r_sf) r_sf H_Λ
        (fun x_Λ ↦ |μ₀| + ((C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star)) * f_norm x_Λ) = _
      rw [boxProbExpect_add
          (φ := fun _ ↦ |μ₀|)
          (ψ := fun x_Λ ↦ ((C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star)) * f_norm x_Λ)
          hHΛ_c continuous_const (continuous_const.mul hfn_c),
        boxProbExpect_const hlt hHΛ_c,
        boxProbExpect_const_mul (φ := f_norm) hHΛ_c hfn_c
          ((C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star))]
    set μ_f : ℝ := boxProbExpect D_Λ (-r_sf) r_sf H_Λ f_norm
    have hμf_sq : μ_f ^ 2 ≤ ((49 * m : ℕ) : ℝ) * ((2 * n_star + 5 : ℕ) : ℝ) ^ 4 * M_sup := by
      have hjen_f : μ_f ^ 2 ≤ boxProbExpect D_Λ (-r_sf) r_sf H_Λ
          (fun x_Λ ↦ ∑ idx, (y_shell_of (proj_rest x_Λ) idx) ^ 2) := by
        have hsum_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
            ∑ idx, (y_shell_of (proj_rest x_Λ) idx) ^ 2) :=
          continuous_finsetSum _ fun idx _ ↦ (continuous_apply _).pow 2
        have hm := boxProbExpect_mono
          (φ := fun x_Λ ↦ (2 * μ_f) * f_norm x_Λ + (-μ_f ^ 2))
          (ψ := fun x_Λ ↦ ∑ idx, (y_shell_of (proj_rest x_Λ) idx) ^ 2)
          hlt hHΛ_c ((continuous_const.mul hfn_c).add continuous_const) hsum_c
          (fun x_Λ _ ↦ by
            have hfsq : (f_norm x_Λ) ^ 2 = ∑ idx, (y_shell_of (proj_rest x_Λ) idx) ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            change 2 * μ_f * f_norm x_Λ + (-μ_f ^ 2) ≤ _
            rw [← hfsq]; nlinarith [sq_nonneg (f_norm x_Λ - μ_f)])
        rw [boxProbExpect_add
            (φ := fun x_Λ ↦ (2 * μ_f) * f_norm x_Λ) (ψ := fun _ ↦ -μ_f ^ 2)
            hHΛ_c (continuous_const.mul hfn_c) continuous_const,
          boxProbExpect_const_mul (φ := f_norm) hHΛ_c hfn_c (2 * μ_f),
          boxProbExpect_const hlt hHΛ_c] at hm
        dsimp only [μ_f] at hm; nlinarith
      let idx_in_Λ : Fin (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0) → Fin D_Λ :=
        fun idx ↦
          let p := (annulusCoordPairEquiv4D L hNf S_ext).symm idx
          let idx_r := annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub) (⟨p.1.1, hS_ext p.1.2⟩, p.2)
          let pr := (annulusCoordPairEquiv4D L hNf (Λ \ Λ_sub)).symm idx_r
          annulusCoordPairEquiv4D L hNf Λ (⟨pr.1.1, (Finset.mem_sdiff.mp pr.1.2).1⟩, pr.2)
      have hsum_le_const : ∀ x_Λ : Fin D_Λ → ℝ,
          (∑ idx, (y_shell_of (proj_rest x_Λ) idx) ^ 2) =
            ∑ idx, (x_Λ (idx_in_Λ idx)) ^ 2 := fun _ ↦ rfl
      simp_rw [hsum_le_const] at hjen_f
      rw [boxProbExpect_finsetSum_ehrp hrsf_pos hHΛ_c Finset.univ
        (g := fun idx (x_Λ : Fin D_Λ → ℝ) ↦ (x_Λ (idx_in_Λ idx)) ^ 2)
        (fun idx _ ↦ (continuous_apply (idx_in_Λ idx)).pow 2)] at hjen_f
      have hsum_M : (∑ idx : Fin (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0),
            E_sq (idx_in_Λ idx)) ≤
          (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0 : ℝ) * M_sup := by
        calc (∑ idx : Fin (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0),
              E_sq (idx_in_Λ idx))
            ≤ ∑ _idx : Fin (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0), M_sup :=
              Finset.sum_le_sum fun idx _ ↦ hE_le_M (idx_in_Λ idx)
          _ = (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0 : ℝ) * M_sup := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hdim_ext : (puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0 : ℝ) ≤
          ((49 * m : ℕ) : ℝ) * ((2 * n_star + 5 : ℕ) : ℝ) ^ 4 := by
        have hS_card : S_ext.card ≤ (2 * (n_star + 2) + 1) ^ 4 :=
          (Finset.card_le_card (Finset.sdiff_subset.trans (fun w hw ↦ by
            have h1 : siteInfDist z_j w = n_star + 2 := by
              simpa [annulusBlockShell4D] using hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩))).trans
            (card_ball_siteInfDist_le_rcse z_j (n_star + 2))
        have hnat : puncturedShellDim4D L hNf z_j 0 (n_star + 2) H 0 ≤
            (49 * m) * (2 * n_star + 5) ^ 4 := by
          unfold puncturedShellDim4D regBlockFibreDim
          rw [card_nonTreeIn4D_eq_fortyNine_mul]
          have h25 : 2 * (n_star + 2) + 1 = 2 * n_star + 5 := by omega
          rw [h25] at hS_card
          calc 49 * S_ext.card * blockFibreLieDim L
              = (49 * blockFibreLieDim L) * S_ext.card := by ring
            _ ≤ (49 * m) * (2 * n_star + 5) ^ 4 :=
                Nat.mul_le_mul_left (49 * m) hS_card
        exact_mod_cast hnat
      exact hjen_f.trans (hsum_M.trans (mul_le_mul_of_nonneg_right hdim_ext hM_nn))
    have hmean_sq : (boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_Λ ↦ x_Λ j)) ^ 2 ≤
        2 * μ₀ ^ 2 + (1 / 2) * M_sup := by
      rw [← sq_abs (boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_Λ ↦ x_Λ j))]
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) (hmean_abs.trans_eq hB_exp) 2
      set c_f := (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_star)
      have h2ab : (|μ₀| + c_f * μ_f) ^ 2 ≤ 2 * μ₀ ^ 2 + 2 * c_f ^ 2 * μ_f ^ 2 := by
        have h1 : |μ₀| ^ 2 = μ₀ ^ 2 := sq_abs μ₀
        have hdiff : 0 ≤ (|μ₀| - c_f * μ_f) ^ 2 := sq_nonneg _
        have halg : 2 * |μ₀| ^ 2 + 2 * (c_f * μ_f) ^ 2 - (|μ₀| + c_f * μ_f) ^ 2 =
            (|μ₀| - c_f * μ_f) ^ 2 := by ring
        rw [h1, mul_pow] at halg
        linarith
      have hcf_sq : c_f ^ 2 = ((C_ℓ / c_κ) ^ 2) ^ 2 * q ^ n_star := by
        dsimp [c_f]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hq_nn n_star)]
      have hfade_M : 2 * c_f ^ 2 * μ_f ^ 2 ≤ (1 / 2) * M_sup := by
        calc 2 * c_f ^ 2 * μ_f ^ 2
            ≤ 2 * c_f ^ 2 * (((49 * m : ℕ) : ℝ) * ((2 * n_star + 5 : ℕ) : ℝ) ^ 4 * M_sup) :=
              mul_le_mul_of_nonneg_left hμf_sq (by positivity)
          _ = (K_fade * q ^ n_star * ((2 * n_star + 5 : ℕ) : ℝ) ^ 4) * M_sup := by
              rw [hcf_sq]; dsimp [K_fade]; ring
          _ ≤ (1 / 2) * M_sup := mul_le_mul_of_nonneg_right hn_star hM_nn
      linarith
    dsimp only [E_sq]
    linarith [hvar, hmean_sq, hμ₀_sq]
  have hM_self := hper_idx i_max
  change M_sup ≤ _ at hM_self
  have h1k_le : 2 / κ ≤ (2 / c_κ) * (1 + Real.log β) / β := by
    have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
    have h1 : 2 / κ ≤ 2 / (c_κ * β) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hcκ_pos hβ_pos) hκ_ge
    have h2 : 2 / (c_κ * β) ≤ (2 / c_κ) * (1 + Real.log β) / β := by
      have hrw : 2 / (c_κ * β) = (2 / c_κ) * 1 / β := by field_simp [hcκ_pos.ne', hβ_pos.ne']
      rw [hrw]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hβ_pos.le
    exact h1.trans h2
  have h2k : 2 * (1 / κ) = 2 / κ := by ring
  have hM_bound : M_sup ≤ C_eq * (1 + Real.log β) / β + C_bg * δ_sm := by
    have hC_alg : (2 / c_κ) * (1 + Real.log β) / β +
        4 * (C_eq_vol N_b_star * (1 + Real.log β) / β + C_bg_vol N_b_star * δ_sm) =
        C_eq * (1 + Real.log β) / β + C_bg * δ_sm := by
      dsimp [C_eq, C_bg]; ring
    linarith [hM_self, h2k, h1k_le, hC_alg]
  exact (hE_le_M i_goal).trans hM_bound

set_option maxHeartbeats 800000 in
-- free-hole regional chart pair-deficit thermal mean bound around smooth field U_sm
/-- **`RCPF3` (`regChart_pairDeficit_mean_le_at_freeHole`).**
    Task A1 main theorem: on a punctured coarse ball `Λ = concentricBlockBall4D z₀ R_loc \ P` around
    an arbitrary pocket hole `P` (`2 * (R_loc + 4) + 1 < M_c`), under a coarse field `Vc` with
    plaquette deficits at most `T_c` on `concentricBlockBall4D z₀ (R_loc + 4)`, Root 952's
    gauge-unfixed curved trilinear smooth field `U_sm` supplies the unit-tree background on `Λ`
    such that for every exterior configuration `W_out` within the smooth-collar caps (and in
    particular unconditionally at `W_out = fun v ↦ U_sm v.1.1`) and every interior non-tree link
    `u : NonTreeIn4D (cube4 M_c) Nf hNf Λ` (including every non-tree link of the `2`-ring of `P`),
    `boxProbExpect` of `pairDeficit (U_sm u.1.1)` is bounded by
    `C_eq * (1 + Real.log β) / β + C_bg * δ_sm` with region-size-free and pocket-size-free
    constants `C_eq, C_bg > 0`. -/
theorem regChart_pairDeficit_mean_le_at_freeHole
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf δ_sm_max C_eq C_bg : ℝ),
      0 < r_sf ∧ 0 < δ_sm_max ∧ 0 < C_eq ∧ 0 < C_bg ∧
      ∀ {M_c R_loc : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
        (_hM_c : 2 * (R_loc + 4) + 1 < M_c)
        (z₀ : Site4D (cube4 M_c)) (P : Finset (Site4D (cube4 M_c)))
        (Vc : Link4D (cube4 M_c) → G) {T_c β : ℝ},
        0 ≤ T_c → 1 ≤ β →
        (∀ P_c : Plaquette4D (cube4 M_c),
          P_c.1 ∈ concentricBlockBall4D z₀ (R_loc + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) →
        let r_Y := 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c
        let δ_sm := (1 / 4 : ℝ) * T_c + 2108000 * r_Y ^ 4
        let Λ := concentricBlockBall4D z₀ R_loc \ P
        r_Y ≤ localCarrierLogRadius L →
        δ_sm ≤ δ_sm_max →
        ∃ U_sm : Link4D Nf → G,
          (∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) → U_sm e = 1) ∧
          (∀ (W_out : NonTreeOut4D (cube4 M_c) Nf hNf Λ → G),
            (∀ p : Plaquette4D Nf,
              fineBlock4D hNf p.1 ∈ regCollarBlocks (cube4 M_c) 1 Λ →
              frobNorm ((plaquetteHolonomy4D
                (nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out)) p).1.1 -
                  1) ≤ 2 * Real.sqrt δ_sm) →
            (∀ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
              ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
                frobNorm ((((stapledPathHolonomy
                  (nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out))
                    ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * (80 * Real.sqrt δ_sm)) →
            ∀ u : NonTreeIn4D (cube4 M_c) Nf hNf Λ,
              let V_bg := nonTreeBgToGroupField L
                (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out)
              boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
                  (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β (fun w ↦ U_sm w.1.1) W_out Vc)
                  (fun x_Λ ↦ pairDeficit L.carrier.rep (U_sm u.1.1)
                    (liftFromCarrier L (blockFibreGroupField L (cube4 M_c) Nf V_bg
                      (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ≤
                C_eq * (1 + Real.log β) / β + C_bg * δ_sm) ∧
          (∀ u : NonTreeIn4D (cube4 M_c) Nf hNf Λ,
            let W_out_sm : NonTreeOut4D (cube4 M_c) Nf hNf Λ → G := fun v ↦ U_sm v.1.1
            let V_bg := nonTreeBgToGroupField L
              (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out_sm)
            boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β
                  (fun w ↦ U_sm w.1.1) W_out_sm Vc)
                (fun x_Λ ↦ pairDeficit L.carrier.rep (U_sm u.1.1)
                  (liftFromCarrier L (blockFibreGroupField L (cube4 M_c) Nf V_bg
                    (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ≤
              C_eq * (1 + Real.log β) / β + C_bg * δ_sm) := by
  obtain ⟨r_sf, δ_sm_max, C_eq_c, C_bg_c, hrsf_pos, _, _, hδmax_pos, hCeq_pos, hCbg_pos, hunif⟩ :=
    regChart_uniform_coord_sq_le_rcpf L ha_pos ha_max
  let m := blockFibreLieDim L
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos L)
  set C_eq : ℝ := ((m : ℝ) / 2) * C_eq_c
  set C_bg : ℝ := ((m : ℝ) / 2) * C_bg_c
  refine ⟨r_sf, δ_sm_max, C_eq, C_bg, hrsf_pos, hδmax_pos, by positivity, by positivity, ?_⟩
  intro M_c R_loc _ Nf _ hNf hM_c z₀ P Vc T_c β hTc_nn hβ1 hVc_plaq r_Y δ_sm Λ hrY_cap hδ_le
  have hlt : -r_sf < r_sf := by linarith
  have hδ_nn : 0 ≤ δ_sm := by dsimp [δ_sm]; positivity
  obtain ⟨U_sm, hU_tree, hU_plaq, hU_stap⟩ :=
    gaugeUnfixed_curvedTrilinearSmoothField4D_ball_deficits_le L hNf hM_c z₀ Vc hTc_nn hVc_plaq
      hrY_cap zero_lt_one (mul_one (1 : ℝ))
  have hδ_eq : (((1 : ℝ) + 1) ^ 2 / 16) * T_c + 527000 * ((1 : ℝ) + 1) * ((1 : ℝ) + 1) * r_Y ^ 4 =
      δ_sm := by dsimp [δ_sm]; ring
  rw [hδ_eq] at hU_plaq hU_stap
  have hgen : ∀ (W_out : NonTreeOut4D (cube4 M_c) Nf hNf Λ → G),
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks (cube4 M_c) 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out)) p).1.1 -
            1) ≤ 2 * Real.sqrt δ_sm) →
      (∀ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out))
              ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * (80 * Real.sqrt δ_sm)) →
      ∀ u : NonTreeIn4D (cube4 M_c) Nf hNf Λ,
        let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out)
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β (fun w ↦ U_sm w.1.1) W_out Vc)
            (fun x_Λ ↦ pairDeficit L.carrier.rep (U_sm u.1.1)
              (liftFromCarrier L (blockFibreGroupField L (cube4 M_c) Nf V_bg
                (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ≤
          C_eq * (1 + Real.log β) / β + C_bg * δ_sm := fun W_out hp_out ha_out u ↦ by
    obtain ⟨hH_c, hcoord⟩ := hunif hNf Λ (fun w ↦ U_sm w.1.1) W_out Vc hβ1 hδ_nn hδ_le
      hp_out ha_out
    obtain ⟨hg_c, _, hg_le⟩ := pairDeficit_regChartLink_le_half_coord_sq L hNf Λ
      (fun w ↦ U_sm w.1.1) W_out u
    have hsum_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        ∑ r : Fin m, (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2) :=
      continuous_finsetSum _ fun r _ ↦ (continuous_apply _).pow 2
    have hc_mul : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        (1 / 2 : ℝ) * ∑ r : Fin m, (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2) :=
      continuous_const.mul hsum_c
    have hmono := boxProbExpect_mono hlt hH_c hg_c hc_mul (fun x_Λ _ ↦ hg_le x_Λ)
    rw [boxProbExpect_const_mul hH_c hsum_c (1 / 2 : ℝ),
      boxProbExpect_finsetSum_ehrp hrsf_pos hH_c Finset.univ
        (g := fun (r : Fin m) (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
          (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2)
        (fun r _ ↦ (continuous_apply _).pow 2)] at hmono
    have hsum_bd : (∑ r : Fin m, boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β (fun w ↦ U_sm w.1.1) W_out Vc)
          (fun x_Λ ↦ (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2)) ≤
        (m : ℝ) * (C_eq_c * (1 + Real.log β) / β + C_bg_c * δ_sm) := by
      calc (∑ r : Fin m, _)
          ≤ ∑ _r : Fin m, (C_eq_c * (1 + Real.log β) / β + C_bg_c * δ_sm) :=
            Finset.sum_le_sum fun r _ ↦ hcoord (annulusCoordPairEquiv4D L hNf Λ (u, r))
        _ = (m : ℝ) * (C_eq_c * (1 + Real.log β) / β + C_bg_c * δ_sm) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    refine hmono.trans ((mul_le_mul_of_nonneg_left hsum_bd (by norm_num)).trans_eq ?_)
    dsimp [C_eq, C_bg]; ring
  refine ⟨U_sm, hU_tree, hgen, fun u ↦ ?_⟩
  let W_out_sm : NonTreeOut4D (cube4 M_c) Nf hNf Λ → G := fun v ↦ U_sm v.1.1
  have hV_sm_eq : nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out_sm) =
      fun e ↦ carrierOnto L (U_sm e) := by
    funext e; dsimp [nonTreeBgToGroupField, extendTreeOne]
    by_cases he : e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf)
    · rw [rcse_dite_pos he]; unfold patchNonTree
      split_ifs <;> rfl
    · rw [rcse_dite_neg he]
      have het : e ∈ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) := Classical.not_not.mp he
      rw [hU_tree e het, map_one]
  have hp_sm : ∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks (cube4 M_c) 1 Λ →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out_sm)) p).1.1 -
          1) ≤ 2 * Real.sqrt δ_sm := fun p hp ↦ by
    rw [hV_sm_eq]
    have hcol_sub : regCollarBlocks (cube4 M_c) 1 Λ ⊆
        regCollarBlocks (cube4 M_c) 1 (concentricBlockBall4D z₀ R_loc) := fun w hw ↦ by
      obtain ⟨_, z, hz, hzw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, z, Finset.sdiff_subset hz, hzw⟩
    have hp_mem : p ∈ regCollarPlaquettes hNf (concentricBlockBall4D z₀ R_loc) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcol_sub hp⟩
    have hpd := hU_plaq p hp_mem
    have hhol_map : plaquetteHolonomy4D (fun e ↦ carrierOnto L (U_sm e)) p =
        carrierOnto L (plaquetteHolonomy4D U_sm p) := by
      unfold plaquetteHolonomy4D; simp [map_mul, map_inv]
    rw [hhol_map]
    have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_rcse L
      (carrierOnto L (plaquetteHolonomy4D U_sm p))
    have hpd_eq : pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_sm p) =
        (L.repDim : ℝ) - matrixPlaq L (carrierOnto L (plaquetteHolonomy4D U_sm p)) := by
      unfold pairDeficit
      have hc : charPlaq G L.carrier.rep ((1 : G)⁻¹ * plaquetteHolonomy4D U_sm p) =
          L.carrier.wilsonPlaq ((1 : G)⁻¹ * plaquetteHolonomy4D U_sm p) := rfl
      rw [hc, inv_one, one_mul, wilsonPlaq_eq_matrixPlaq L]
    have hsq : frobNorm ((carrierOnto L (plaquetteHolonomy4D U_sm p)).1.1 - 1) ^ 2 ≤
        (2 * Real.sqrt δ_sm) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_nn]; linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have ha_sm : ∀ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ (fun w ↦ U_sm w.1.1) W_out_sm))
            ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * (80 * Real.sqrt δ_sm) :=
    fun ℓ hℓ η hη σ ↦ by
      rw [hV_sm_eq]
      have hact_sub : ℓ ∈ regActiveCoarseLinks (cube4 M_c) (concentricBlockBall4D z₀ R_loc) := by
        rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl (Finset.sdiff_subset h1)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr (Finset.sdiff_subset h2)⟩
      have hsd := hU_stap ℓ hact_sub
      have hnn : ∀ η' ∈ faceOffsets4D ℓ.2, ∀ σ' : Equiv.Perm (Fin 4),
          0 ≤ pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η' σ') (Vc ℓ) :=
        fun η' _ σ' ↦ by
          have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_rcse L
            (carrierOnto L ((stapledPathHolonomy U_sm ℓ η' σ')⁻¹ * Vc ℓ))
          have hpd_eq : pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η' σ') (Vc ℓ) =
              (L.repDim : ℝ) -
                matrixPlaq L (carrierOnto L ((stapledPathHolonomy U_sm ℓ η' σ')⁻¹ * Vc ℓ)) := by
            unfold pairDeficit
            have hc : charPlaq G L.carrier.rep ((stapledPathHolonomy U_sm ℓ η' σ')⁻¹ * Vc ℓ) =
                L.carrier.wilsonPlaq ((stapledPathHolonomy U_sm ℓ η' σ')⁻¹ * Vc ℓ) := rfl
            rw [hc, wilsonPlaq_eq_matrixPlaq L]
          rw [hpd_eq]; nlinarith [sq_nonneg
            (frobNorm ((carrierOnto L ((stapledPathHolonomy U_sm ℓ η' σ')⁻¹ * Vc ℓ)).1.1 - 1))]
      have hsingle : pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η σ) (Vc ℓ) ≤
          192 * (64 * δ_sm) := by
        have hs1 := Finset.single_le_sum (f := fun σ' ↦
          pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η σ') (Vc ℓ))
          (fun σ' _ ↦ hnn η hη σ') (Finset.mem_univ σ)
        have hs2 := Finset.single_le_sum (f := fun η' ↦ ∑ σ' : Equiv.Perm (Fin 4),
          pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η' σ') (Vc ℓ))
          (fun η' hη' ↦ Finset.sum_nonneg fun σ' _ ↦ hnn η' hη' σ') hη
        have hsum_pd : (∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
              pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η' σ') (Vc ℓ)) =
            192 * stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) := by
          have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
          unfold pairDeficit stapledPathDeficit
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, h24,
            card_faceOffsets4D ℓ.2, nsmul_eq_mul]
          push_cast; ring
        linarith [hs1, hs2, hsum_pd, hsd]
      have hstap_map : stapledPathHolonomy (fun e ↦ carrierOnto L (U_sm e)) ℓ η σ =
          carrierOnto L (stapledPathHolonomy U_sm ℓ η σ) := by
        have hcond_m : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
            condStepHol (fun e ↦ carrierOnto L (U_sm e)) z μ b =
              carrierOnto L (condStepHol U_sm z μ b) := fun z μ b ↦ by
          cases b <;> simp [condStepHol]
        have hfwd_m : ∀ s0 : Site4D Nf,
            fwdTransPath (fun e ↦ carrierOnto L (U_sm e)) s0 η σ =
              carrierOnto L (fwdTransPath U_sm s0 η σ) := fun s0 ↦ by
          unfold fwdTransPath; simp [hcond_m, map_mul]
        have hlts_m : ∀ s : Site4D Nf,
            longTwoStep (fun e ↦ carrierOnto L (U_sm e)) s ℓ.2 =
              carrierOnto L (longTwoStep U_sm s ℓ.2) := fun s ↦ by
          unfold longTwoStep; simp [map_mul]
        unfold stapledPathHolonomy; simp [hfwd_m, hlts_m, map_mul, map_inv]
      rw [hstap_map, ← map_inv, ← map_mul]
      have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_rcse L
        (carrierOnto L ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ * Vc ℓ))
      have hpd_eq : pairDeficit L.carrier.rep (stapledPathHolonomy U_sm ℓ η σ) (Vc ℓ) =
          (L.repDim : ℝ) -
            matrixPlaq L (carrierOnto L ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ * Vc ℓ)) := by
        unfold pairDeficit
        have hc : charPlaq G L.carrier.rep ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ * Vc ℓ) =
            L.carrier.wilsonPlaq ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ * Vc ℓ) := rfl
        rw [hc, wilsonPlaq_eq_matrixPlaq L]
      have hsq : frobNorm ((carrierOnto L ((stapledPathHolonomy U_sm ℓ η σ)⁻¹ * Vc ℓ)).1.1 -
          1) ^ 2 ≤ (2 * (80 * Real.sqrt δ_sm)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ_nn]; linarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  exact hgen W_out_sm hp_sm ha_sm u

set_option maxHeartbeats 800000 in
-- flat-outside degenerate bed with strict positivity and zero background error
/-- **`RCPF3` (`regChart_pairDeficit_mean_le_at_freeHole_flatDegenerate`).**
    Task A1 Step 1 flat-outside degenerate bed (`T_c = 0`, `W_bg = 1`, `W_out = 1`, `Vc = 1`)
    across arbitrary coarse block regions `Λ : Finset (Site4D Nc)`: `boxProbExpect` of
    `pairDeficit` at every interior non-tree link `u` is strictly positive and bounded above by
    `C_eq0 * (1 + Real.log β) / β` with zero background error and region-size-free `C_eq0 > 0`. -/
theorem regChart_pairDeficit_mean_le_at_freeHole_flatDegenerate
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (C_eq0 : ℝ), 0 < r_sf ∧ 0 < C_eq0 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc)) {β : ℝ}, 1 ≤ β →
        ∀ (u : NonTreeIn4D Nc Nf hNf Λ),
          let W_bg : NonTreeIn4D Nc Nf hNf Λ → G := fun _ ↦ 1
          let W_out : NonTreeOut4D Nc Nf hNf Λ → G := fun _ ↦ 1
          let Vc : Link4D Nc → G := fun _ ↦ 1
          let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)
          0 < boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out Vc)
              (fun x_Λ ↦ pairDeficit L.carrier.rep 1
                (liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
                  (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ∧
          boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out Vc)
              (fun x_Λ ↦ pairDeficit L.carrier.rep 1
                (liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
                  (embedRegChartVec L hNf Λ x_Λ) u.1.1))) ≤
            C_eq0 * (1 + Real.log β) / β := by
  obtain ⟨r_sf, δ_sm_max, C_eq_c, _, hrsf_pos, _, hrm_400, hδmax_pos, hCeq_pos, _, hunif⟩ :=
    regChart_uniform_coord_sq_le_rcpf L ha_pos ha_max
  let H_grp := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos L)
  set C_eq0 : ℝ := ((m : ℝ) / 2) * C_eq_c
  refine ⟨r_sf, C_eq0, hrsf_pos, by positivity, ?_⟩
  intro Nc Nf _ _ hNf Λ β hβ1 u
  let W_bg : NonTreeIn4D Nc Nf hNf Λ → G := fun _ ↦ 1
  let W_out : NonTreeOut4D Nc Nf hNf Λ → G := fun _ ↦ 1
  let Vc : Link4D Nc → G := fun _ ↦ 1
  let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)
  have hlt : -r_sf < r_sf := by linarith
  have hV_one : V_bg = fun _ ↦ (1 : H_grp) := by
    funext e; dsimp [V_bg, nonTreeBgToGroupField, extendTreeOne, W_bg, W_out]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [rcse_dite_pos he]; unfold patchNonTree; split_ifs <;> exact map_one _
    · simp [rcse_dite_neg he]
  have hp0 : ∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * Real.sqrt (0 : ℝ) := fun p _ ↦ by
    rw [hV_one, Real.sqrt_zero, mul_zero]
    unfold plaquetteHolonomy4D; simp [frobNorm_zero]
  have ha0 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * (80 * Real.sqrt (0 : ℝ)) := fun ℓ _ η _ σ ↦ by
    rw [hV_one, Real.sqrt_zero, mul_zero, mul_zero]
    have hc1 : ∀ (z : Site4D Nf) (μ : Fin 4) (b : Bool),
        condStepHol (fun _ : Link4D Nf ↦ (1 : H_grp)) z μ b = 1 := fun z μ b ↦ by
      cases b <;> rfl
    have hf1 : ∀ s0 : Site4D Nf,
        fwdTransPath (fun _ : Link4D Nf ↦ (1 : H_grp)) s0 η σ = 1 := fun s0 ↦ by
      unfold fwdTransPath; simp [hc1]
    have hl1 : ∀ s : Site4D Nf,
        longTwoStep (fun _ : Link4D Nf ↦ (1 : H_grp)) s ℓ.2 = 1 := fun s ↦ by
      unfold longTwoStep; simp
    have hs1 : stapledPathHolonomy (fun _ : Link4D Nf ↦ (1 : H_grp)) ℓ η σ = 1 := by
      unfold stapledPathHolonomy; simp [hf1, hl1]
    simp only [hs1, Vc, map_one, inv_one, one_mul]
    exact le_of_eq (by
      have h1 : ((1 : H_grp).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 = 0 := sub_self 1
      rw [h1, frobNorm_zero])
  obtain ⟨hH_c, hcoord⟩ := hunif hNf Λ W_bg W_out Vc hβ1 le_rfl hδmax_pos.le hp0 ha0
  obtain ⟨hg_c, hg_id, hg_le⟩ := pairDeficit_regChartLink_le_half_coord_sq L hNf Λ W_bg W_out u
  set D_Λ := regBlockFibreDim L hNf Λ
  let H_0 := regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out Vc
  refine ⟨?_, ?_⟩
  · -- Strict positivity via sub-box [r_sf / 2, r_sf]^{D_Λ}
    unfold boxProbExpect
    have hZ_pos : 0 < boxIterIntegral D_Λ (-r_sf) r_sf (fun x ↦ Real.exp (-H_0 x)) :=
      boxIterIntegral_pos_of_continuous_pos hlt D_Λ
        (Real.continuous_exp.comp hH_c.neg) fun _ _ ↦ Real.exp_pos _
    refine div_pos ?_ hZ_pos
    obtain ⟨M_H, hMH_raw⟩ := (isCompact_univ_pi fun _ : Fin D_Λ ↦
      (isCompact_Icc : IsCompact (Set.Icc (-r_sf) r_sf))).exists_bound_of_continuousOn
        hH_c.continuousOn
    have hH_le : ∀ x : Fin D_Λ → ℝ, (∀ j, x j ∈ Set.Icc (-r_sf) r_sf) → H_0 x ≤ |M_H| :=
      fun x hx ↦ by
        have hraw : |H_0 x| ≤ M_H := by
          simpa only [Real.norm_eq_abs] using hMH_raw x (Set.mem_univ_pi.mpr hx)
        exact (le_abs_self _).trans (hraw.trans (le_abs_self M_H))
    let a_s : Fin D_Λ → ℝ := fun _ ↦ r_sf / 2
    let b_s : Fin D_Λ → ℝ := fun _ ↦ r_sf
    set c_pos : ℝ := (r_sf ^ 2 / 32) * Real.exp (-|M_H|)
    have hc_pos : 0 < c_pos := by dsimp [c_pos]; positivity
    have hsub_ge : ∀ x : Fin D_Λ → ℝ, (∀ j, x j ∈ Set.Icc (a_s j) (b_s j)) →
        c_pos ≤ pairDeficit L.carrier.rep 1
          (liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
            (embedRegChartVec L hNf Λ x) u.1.1)) * Real.exp (-H_0 x) := fun x hx ↦ by
      have hx_box : ∀ j, x j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ by
        have hxj := hx j
        dsimp [a_s, b_s] at hxj
        exact ⟨by linarith [hxj.1, hrsf_pos], hxj.2⟩
      dsimp only [V_bg]
      change c_pos ≤ pairDeficit L.carrier.rep (W_bg u)
        (liftFromCarrier L (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
          (embedRegChartVec L hNf Λ x) u.1.1)) * Real.exp (-H_0 x)
      have hgx : pairDeficit L.carrier.rep (W_bg u)
          (liftFromCarrier L (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
            (embedRegChartVec L hNf Λ x) u.1.1)) = _ := hg_id x
      rw [hgx]
      set v_u : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun r : Fin m ↦ x (annulusCoordPairEquiv4D L hNf Λ (u, r)))
      have hv_ub : ‖v_u‖ ≤ 1 / 10 := by
        have hsq : ‖v_u‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          calc ∑ r : Fin m, (x (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2
              ≤ ∑ _r : Fin m, r_sf ^ 2 := Finset.sum_le_sum fun r _ ↦ by
                have hxb := hx_box (annulusCoordPairEquiv4D L hNf Λ (u, r))
                exact sq_le_sq' hxb.1 hxb.2
            _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans (hrm_400.trans (by norm_num))
      have h0_ub : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ 1 / 10 := by rw [norm_zero]; norm_num
      have hbi := (expEucl_biLipschitz_tenth H_grp hCl (x₁ := v_u) (x₂ := 0) hv_ub h0_ub).1
      rw [sub_zero, expEucl_zero_mat] at hbi
      let r0 : Fin m := ⟨0, blockFibreLieDim_pos L⟩
      have hv_lb : r_sf / 2 ≤ ‖v_u‖ := by
        have hsq : (r_sf / 2) ^ 2 ≤ ‖v_u‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun r : Fin m ↦ (x (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2)
            (fun r _ ↦ sq_nonneg _) (Finset.mem_univ r0))
          have hr0 := (hx (annulusCoordPairEquiv4D L hNf Λ (u, r0))).1
          dsimp [a_s] at hr0
          nlinarith
        exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
      have hfn_lb : r_sf / 4 ≤ frobNorm ((expEucl H_grp hCl v_u).1.1 - 1) := by
        linarith
      have hpd_lb : r_sf ^ 2 / 32 ≤ (1 / 2 : ℝ) *
          frobNorm ((expEucl H_grp hCl v_u).1.1 - 1) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hfn_lb 2
        nlinarith
      have hexp_lb : Real.exp (-|M_H|) ≤ Real.exp (-H_0 x) :=
        Real.exp_le_exp.mpr (by linarith [hH_le x hx_box])
      exact mul_le_mul hpd_lb hexp_lb (Real.exp_pos _).le (by positivity)
    have hint_ge := boxIterIntegral_ge_subbox_rcpf D_Λ a_s b_s
      (hg_c.mul (Real.continuous_exp.comp hH_c.neg)) hc_pos.le
      (fun x _ ↦ mul_nonneg (by
        have hgx : pairDeficit L.carrier.rep (W_bg u)
            (liftFromCarrier L (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out))
              (embedRegChartVec L hNf Λ x) u.1.1)) = _ := hg_id x
        dsimp only [V_bg]
        change 0 ≤ pairDeficit L.carrier.rep (W_bg u) _
        rw [hgx]; positivity) (Real.exp_pos _).le)
      (fun _ ↦ ⟨by dsimp [a_s]; linarith, by dsimp [a_s, b_s]; linarith, le_rfl⟩)
      hsub_ge
    have hprod_pos : 0 < (∏ j : Fin D_Λ, (b_s j - a_s j)) * c_pos := by
      refine mul_pos (Finset.prod_pos fun _ _ ↦ ?_) hc_pos
      dsimp [a_s, b_s]; linarith
    exact lt_of_lt_of_le hprod_pos hint_ge
  · -- Upper bound C_eq0 * (1 + log β) / β with zero background error
    have hsum_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
        ∑ r : Fin m, (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2) :=
      continuous_finsetSum _ fun r _ ↦ (continuous_apply _).pow 2
    have hc_mul : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
        (1 / 2 : ℝ) * ∑ r : Fin m, (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2) :=
      continuous_const.mul hsum_c
    have hmono := boxProbExpect_mono hlt hH_c hg_c hc_mul (fun x_Λ _ ↦ hg_le x_Λ)
    rw [boxProbExpect_const_mul hH_c hsum_c (1 / 2 : ℝ),
      boxProbExpect_finsetSum_ehrp hrsf_pos hH_c Finset.univ
        (g := fun (r : Fin m) (x_Λ : Fin D_Λ → ℝ) ↦
          (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2)
        (fun r _ ↦ (continuous_apply _).pow 2)] at hmono
    have hsum_bd : (∑ r : Fin m, boxProbExpect D_Λ (-r_sf) r_sf H_0
          (fun x_Λ ↦ (x_Λ (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2)) ≤
        (m : ℝ) * (C_eq_c * (1 + Real.log β) / β) := by
      calc (∑ r : Fin m, _)
          ≤ ∑ _r : Fin m, (C_eq_c * (1 + Real.log β) / β) :=
            Finset.sum_le_sum fun r _ ↦ by
              have h := hcoord (annulusCoordPairEquiv4D L hNf Λ (u, r))
              rwa [mul_zero, add_zero] at h
        _ = (m : ℝ) * (C_eq_c * (1 + Real.log β) / β) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    refine hmono.trans ((mul_le_mul_of_nonneg_left hsum_bd (by norm_num)).trans_eq ?_)
    dsimp [C_eq0]; ring

end

end Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
