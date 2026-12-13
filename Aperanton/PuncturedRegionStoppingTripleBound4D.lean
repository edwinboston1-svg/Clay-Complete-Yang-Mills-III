/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionalChartIntegralAtFixedExterior4D
import Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
import Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

/-!
# Punctured-Region Stopping-Triple Removal Bound at a Fixed Coarse Field in 4D

## What this file proves

* `triple_gluingCost_integral_le_orp2b` and `stoppingTriple_rate_rem_le_orp2b`:
  Proves the per-stopping-triple punctured gluing-cost integral bound and pre-exponential
  net-ball rate suppression across the punctured remainder factor class around arbitrary deleted
  block sets, with constants free of the slice size and deleted region size.

## Domain of the theorems

Holds for every compact connected simple Lie group across doubled four-dimensional periodic tori,
arbitrary coarse block regions, arbitrary deleted block sets, and arbitrary wide non-tree slices.
GRADE AT ENTRY (2026-12-09, the desk; root 1005; the text read has the digest
16343531 145330).

WHAT IT BINDS. The objects of root 1001 (the removal of a pocket from a region that has holes
already: restFactor, relTouchFactor, survivingCellBadEvent, the chart of a free hole
freeHoleStapledChartNegLogDensity with its fibre FreeHoleNonTreeIn4D and its mean
boxProbExpect), the touch cost touchCost and the patch touchPatch of the touch split, the
restriction holeRestriction of the canonical reference field canonicalCoarseRefField, the
canonical background canonicalCoarseBg, the collar regCollarBlocks and the ball
concentricBlockBall4D of coarse cells, the product Haar measure of the slice coordinates that
do not touch the hole.

WHAT IT PROVES.
(1) The chart-and-collar event (freeHoleChartAndCollarSet_orp2b,
    measurableSet_freeHoleChartAndCollarSet_orp2b,
    pairDeficit_small_mem_expCubeSet_and_frobNorm_orp2b,
    goodCollar2_mem_freeHoleChartAndCollarSet_orp2b): the set of the slice coordinates at
    which every non-tree link of the region is in the chart cube of radius r_sf around the
    canonical background and every link of the collar of width 2 is within 2 r_ext_max of it.
    It is measurable. A pair deficit at most r_good^2 / 2 puts a link in the cube and within
    2 r_ext_max, r_good the least of r_sf / 4, r_ext_max and half the logarithm radius. FROM
    no surviving bad cell on the collar of width 2 outside the hole, with
    5588 delta_f + 4 delta_w at most r_good^2 / 2: the coordinates are in the event.
(2) The mean of the pair deficit on the event
    (integral_chartAndCollar_pairDeficit_le_orp2b): FROM the mean on the chart of a free
    hole in the form of root 1001's statement, taken as the hypothesis hchart with its
    constants free: the integral over the event of the rest factor times the pair deficit
    at a link of the region is bounded by the chart bound times the integral of the rest
    factor over the event.
(3) The stopping layer and its triples (exists_stopping_layer_badShell_le_orp2b,
    quartic_lt_one_add_inv_pow_orp2b, stoppingTriplesFinset_orp2b,
    stoppingTriplesFinset_card_le_orp2b, mem_stoppingTriplesFinset_iff_orp2b,
    stoppingTripleEvent_orp2b, measurableSet_stoppingTripleEvent_orp2b,
    survivingCellBadEvent_congr_off_touch_orp2b, card_relTouchHole_le_orp2b,
    exp_neg_touchCost_le_relTouchFactor_orp2b, continuous_relTouchFactor_orp2b): for a
    growing chain of finite sets B_0, ..., B_M with B_0 not empty and the top of size at
    most N_cap < (1 + 1 / K)^M there is a layer m < M whose shell B_(m+1) minus B_m has at
    most 1 / K of the size of B_m; for every r_0, Delta and K >= 1 there is M >= 1 with
    (2 (r_0 + M Delta) + 1)^4 < (1 + 1 / K)^M. The stopping triples (layer, pocket Q, shell
    B_sh) of a centre, a deleted set and those numbers are at most
    M 2^(2 (2 (r_0 + M Delta) + 1)^4); the event of a triple (every cell of Q bad, no bad cell
    in the next ball outside the hole, Q and the shell) is measurable. The bad event of a
    cell outside a hole does not read the links that touch the hole; at most 128 #Q slice
    coordinates touch Q; exp(-touchCost) is at most relTouchFactor.
(4) THE GLUING COST OF A TRIPLE (triple_gluingCost_integral_le_orp2b, under 800,000
    heartbeats): FROM hchart (the same hypothesis, with the constant eta_loc / 3 in the
    place of eps_fade), eta_loc at most c_gain / 6000000, a pocket Q in the ball of radius
    rad_m with rad_m + n_buf + 6 at most R_ind - 1, a shell B_sh with K_ratio #B_sh at most
    #Q and 1200000 d (2 (n_buf + 5) + 1)^4 at most (c_gain / 10) K_ratio, a slice that holds
    every non-tree link of the ball of radius R_ind, a tree-gauge field, coarse plaquette
    deficits at most T_c on the ball of radius R_ind + 1 with T_c at most c_gain / 15360, and
    the local rate C_eq (1 + log beta) / beta + C_bg T_c + eta_loc / 3 at most eta_loc: the
    integral over the chart-and-collar event of the union H_del and Q of the rest factor
    times twice the touch cost of Q is at most (4/10) c_gain beta #Q times the integral of
    the rest factor over that event.
(5) THE RATE OF A TRIPLE (stoppingTriple_rate_rem_le_orp2b,
    poly_mul_exp_neg_le_exp_half_orp2b, log_one_add_div_le_of_sq_orp2b): an inequality of
    numbers. With P_card at most 384 Q_card, A_card at most 8 Q_card, the gain
    Q_card c_gain beta minus 8 Q_card log C_K, the filling bound b_Q and the cost
    (4/10) c_gain beta Q_card, FROM a bound of the polynomial prefactor against
    exp(-(c_gain / 2) beta): exp(-gain + b_Q + cost) over the net volume to the power
    128 Q_card is at most exp(-c_gain beta / 4). Such a bound of the prefactor holds from
    some beta_0 on.

HOW IT MEETS THE OTHER ROOTS. It is the second of the three modules into which the other
session split Task A2 of the plan of the seven statements. Root 1001 holds the removal bed,
the factorization, the gain per bad cell and the mean on the chart; this module holds what
one stopping triple costs and gains: the cost of gluing the pocket back (4), the rate (5),
and the choice of the layer (3). The third module
(OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D) sums the triples by the induction
on the region; Task A2's EXIT is its statement. The count read from root 961 stays seven; of
the four parts of the rung tool, part (c) has its first half (root 976) and these pieces of
its second.

ITS STRENGTH. (2) and (4) take the chart mean of root 1001 as the hypothesis hchart, so
that the constants C_eq, C_bg, n_buf are those of whoever supplies it; (4) takes the caps on
the coarse plaquettes, the local rate and the budget of K_ratio as hypotheses; (5) takes the
bound of the prefactor. No statement sums over the triples. READ AT THE DESK AT ENTRY: the
statements of (3), (4), (5) and the definitions are read in full; (1) and (2) at their
hypotheses and conclusions; the 13 private lemmas at their names.

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group, every doubled
four-dimensional torus, every centre, deleted set, pocket and shell of coarse cells, every
slice of non-tree links that holds the ball of radius R_ind, beta >= 1, a_ker in (0, 1].

THE CONTROL ON FILE compares the module's statement on the quartic (strict, for some
M_layers) with a claim in the other direction: the claim as typed (there is M_layers >= 1
with (11/10)^M_layers at most (2 (8 + 9 M_layers) + 1)^4) is met at M_layers = 1, and the
record shows the type mismatch between the two statements. The desk's control with a false
claim (the strict inequality for EVERY M_layers >= 1; at M_layers = 1 the quartic is 35^4)
is run against the library after this entry and is recorded in the proof line. The probe's
first run (the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.PuncturedRegionStoppingTripleBound4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Matrix
open scoped Matrix Matrix.Norms.Frobenius
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

noncomputable section

private lemma boxIterIntegral_congr_on_orp2b :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f g : (Fin n → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin n → ℝ, (∀ i : Fin n, x i ∈ Set.Icc a b) → f x = g x) →
      boxIterIntegral n a b f = boxIterIntegral n a b g
  | 0, _, _, _, _, _, _, _, hfg => hfg Fin.elim0 fun i ↦ i.elim0
  | d + 1, a, b, hab, f, g, hf, hg, hfg => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le hab] at hx₀
      have hc_cons :
          Continuous (fun xs : Fin d → ℝ ↦ @Fin.cons d (fun _ ↦ ℝ) x₀ xs) := by
        refine continuous_pi fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_const
        · exact continuous_apply j
      refine boxIterIntegral_congr_on_orp2b d hab (hf.comp hc_cons) (hg.comp hc_cons)
        fun xs hxs ↦ hfg (Fin.cons x₀ xs) fun i ↦ ?_
      refine Fin.cases hx₀ (fun j ↦ hxs j) i

private def patchFreeHoleField_orp2b {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (U_base : Link4D Nf → G)
    (y_in : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G) : Link4D Nf → G :=
  fun e ↦
    if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
      if hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e then
        y_in ⟨⟨e, he⟩, hw⟩
      else U_base e
    else 1

private def freeHoleChartSetIn_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (W_0 : NonTreeLink4D Nc Nf → G) (r_sf : ℝ) :
    Set (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G) :=
  { y_in | ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
    carrierOnto L (y_in u) ∈
      (fun g : carrierRange L ↦ carrierOnto L (W_0 u.1) * g) ''
        expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf }

set_option maxHeartbeats 2400000 in
-- Product-Haar to boxIterIntegral pullback on FreeHoleNonTreeIn4D at fixed exterior
private lemma integral_freeHoleChartSetIn_eq_boxIterIntegral_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_0 : NonTreeLink4D Nc Nf → G) (U_base : Link4D Nf → G)
    (Vc : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hH_dens_c : Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_del a β
      (fun w : NonTreeLink4D Nc Nf ↦
        if fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1 then W_0 w
        else U_base w.1) Vc))
    {Ψ : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ) :
    let W_bg : NonTreeLink4D Nc Nf → G := fun w ↦
      if fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1 then W_0 w
      else U_base w.1
    MeasurableSet (freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf) ∧
    (∫ y_in : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G,
        (freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf).indicator
          (fun y' ↦
            restFactor G L.carrier.rep hNf a β H_del Vc
                (patchFreeHoleField_orp2b hNf Λ H_del U_base y') *
              Ψ (fun e ↦ carrierOnto L (patchFreeHoleField_orp2b hNf Λ H_del U_base y' e)))
          y_in ∂(Measure.pi fun _ ↦ probHaar G)) =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del) *
        boxIterIntegral (freeHoleBlockFibreDim L hNf Λ H_del) (-r_sf) r_sf
          (fun x_f ↦
            Ψ (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
              (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)) *
            Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc x_f)) := by
  intro W_bg
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let K_f := Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)
  let D_f := freeHoleBlockFibreDim L hNf Λ H_del
  let m := blockFibreLieDim L
  have hlt : -r_sf < r_sf := by linarith
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hexpW_c : Continuous (fun x_f : Fin D_f → ℝ ↦
      Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc x_f)) :=
    (Real.continuous_exp.comp continuous_neg).comp hH_dens_c
  obtain ⟨hemb_c, _, _, _, _, hemb_ext⟩ := embedFreeHoleToGlobalVec_laws_orp L hNf Λ H_del
  let eqvF := freeHoleIndexEquiv hNf Λ H_del
  let ψ_in : (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G) → (Fin K_f → H) :=
    fun y_in k ↦ carrierOnto L (y_in (eqvF.symm k))
  have hψ_in_c : Continuous ψ_in :=
    continuous_pi fun k ↦ (continuous_carrierOnto L).comp (continuous_apply (eqvF.symm k))
  have hψ_in_mp : MeasurePreserving ψ_in
      (Measure.pi fun _ : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ↦ probHaar G)
      (Measure.pi fun _ : Fin K_f ↦ probHaar H) := by
    let ψ_1 : (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G) →
        (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → H) :=
      fun y_in u ↦ carrierOnto L (y_in u)
    have hmp1 : MeasurePreserving ψ_1
        (Measure.pi fun _ : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ↦ probHaar G)
        (Measure.pi fun _ : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ↦ probHaar H) :=
      MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
    let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K_f ↦ H) eqvF
    have hmp2 : MeasurePreserving me_k
        (Measure.pi fun _ : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ↦ probHaar H)
        (Measure.pi fun _ : Fin K_f ↦ probHaar H) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin K_f ↦ probHaar H) eqvF
    have hcomp : me_k ∘ ψ_1 = ψ_in := by
      funext y_in k
      change (me_k (ψ_1 y_in)) k = carrierOnto L (y_in (eqvF.symm k))
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K_f ↦ H) eqvF (ψ_1 y_in) (eqvF.symm k)
      rwa [eqvF.apply_symm_apply] at h
    simpa [hcomp] using hmp2.comp hmp1
  let U_bgK : Fin K_f → H := fun k ↦ carrierOnto L (W_0 (eqvF.symm k).1)
  let S_K : Set (Fin K_f → H) :=
    { u : Fin K_f → H |
      ∀ k : Fin K_f, u k ∈ (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf }
  have hSK_m : MeasurableSet S_K :=
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_f U_bgK
      (F := fun _ ↦ 0) continuous_const hr_pos hr_lt).1
  have hSin_eq : freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf = ψ_in ⁻¹' S_K := by
    ext y_in
    constructor
    · intro h k
      exact h (eqvF.symm k)
    · intro h u
      have hk := h (eqvF u)
      dsimp only [ψ_in, U_bgK] at hk
      rwa [eqvF.symm_apply_apply] at hk
  have hSin_m : MeasurableSet (freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf) := by
    rw [hSin_eq]; exact hSK_m.preimage hψ_in_c.measurable
  refine ⟨hSin_m, ?_⟩
  set V_bg := nonTreeBgToGroupField L W_bg
  let liftIn : (Fin K_f → H) → (Link4D Nf → H) := fun u e ↦
    if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
      if hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e then
        u (eqvF ⟨⟨e, he⟩, hw⟩)
      else carrierOnto L (U_base e)
    else 1
  have hliftIn_c : Continuous liftIn := by
    refine continuous_pi fun e ↦ ?_
    dsimp only [liftIn]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e
      · simp_rw [dite_eq_left hw]; exact continuous_apply _
      · simp_rw [dite_eq_right hw]; exact continuous_const
    · simp_rw [dite_eq_right he]; exact continuous_const
  let restH : (Link4D Nf → H) → ℝ := fun U_h ↦
    (∏ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        stapledLinkKer H (matrixPlaq L) a U_h ℓ (carrierOnto L (Vc ℓ))) *
      Real.exp (β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
        matrixPlaq L (plaquetteHolonomy4D U_h p))
  have hrestH_c : Continuous restH :=
    Continuous.mul
      (f := fun U_h : Link4D Nf → H ↦ ∏ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        stapledLinkKer H (matrixPlaq L) a U_h ℓ (carrierOnto L (Vc ℓ)))
      (g := fun U_h : Link4D Nf → H ↦ Real.exp (β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
        matrixPlaq L (plaquetteHolonomy4D U_h p)))
      (continuous_finsetProd _ fun ℓ _ ↦
        continuous_stapledLinkKer_left H hH_cont a ℓ (carrierOnto L (Vc ℓ)))
      (Real.continuous_exp.comp (Continuous.mul (f := fun _ : Link4D Nf → H ↦ β)
        (g := fun U_h : Link4D Nf → H ↦ ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D U_h p))
        continuous_const
        (continuous_finsetSum _ fun p _ ↦
          Continuous.comp (g := matrixPlaq L) (f := fun U_h ↦ plaquetteHolonomy4D U_h p)
            hH_cont (continuous_plaquetteHolonomy4D H p))))
  have hrest_onto : ∀ U' : Link4D Nf → G,
      restFactor G L.carrier.rep hNf a β H_del Vc U' = restH (fun e ↦ carrierOnto L (U' e)) :=
    fun U' ↦ by
      unfold restFactor restH
      congr 1
      · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        exact stapledLinkKer_carrierOnto_eq_orp L a U' ℓ (Vc ℓ)
      · congr 1; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change L.carrier.wilsonPlaq (plaquetteHolonomy4D U' p) = _
        rw [wilsonPlaq_eq_matrixPlaq L]; unfold plaquetteHolonomy4D
        simp only [map_mul, map_inv]
  let F_K : (Fin K_f → H) → ℝ := fun u ↦ restH (liftIn u) * Ψ (liftIn u)
  have hFK_c : Continuous F_K :=
    Continuous.mul
      (f := fun u : Fin K_f → H ↦ restH (liftIn u))
      (g := fun u : Fin K_f → H ↦ Ψ (liftIn u))
      (Continuous.comp (g := restH) (f := liftIn) hrestH_c hliftIn_c)
      (Continuous.comp (g := Ψ) (f := liftIn) hΨ hliftIn_c)
  have hlift_onto : ∀ y_in : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G,
      (fun e : Link4D Nf ↦ carrierOnto L (patchFreeHoleField_orp2b hNf Λ H_del U_base y_in e)) =
        liftIn (ψ_in y_in) := fun y_in ↦ by
    funext e; dsimp only [liftIn, ψ_in]; unfold patchFreeHoleField_orp2b
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e
      · rw [dite_eq_left hw, dite_eq_left hw, eqvF.symm_apply_apply]
      · rw [dite_eq_right hw, dite_eq_right hw]
    · rw [dite_eq_right he, dite_eq_right he, map_one]
  have hΦ_eq_FK : ∀ y_in : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → G,
      (freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf).indicator
          (fun y' ↦
            restFactor G L.carrier.rep hNf a β H_del Vc
                (patchFreeHoleField_orp2b hNf Λ H_del U_base y') *
              Ψ (fun e ↦ carrierOnto L (patchFreeHoleField_orp2b hNf Λ H_del U_base y' e)))
          y_in =
        S_K.indicator F_K (ψ_in y_in) := fun y_in ↦ by
    have hval : restFactor G L.carrier.rep hNf a β H_del Vc
          (patchFreeHoleField_orp2b hNf Λ H_del U_base y_in) *
        Ψ (fun e ↦ carrierOnto L (patchFreeHoleField_orp2b hNf Λ H_del U_base y_in e)) =
        F_K (ψ_in y_in) := by
      dsimp only [F_K]; rw [hrest_onto, hlift_onto y_in]
    by_cases hm : ψ_in y_in ∈ S_K
    · have hm' : y_in ∈ freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf := by
        rw [hSin_eq]; exact hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hval]
    · have hm' : y_in ∉ freeHoleChartSetIn_orp2b L hNf Λ H_del W_0 r_sf := by
        rw [hSin_eq]; exact hm
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
  simp_rw [hΦ_eq_FK]
  have hsm_K : AEStronglyMeasurable (S_K.indicator F_K)
      (Measure.map ψ_in (Measure.pi fun _ : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ↦ probHaar G)) :=
    by rw [hψ_in_mp.map_eq]; exact (hFK_c.measurable.indicator hSK_m).aestronglyMeasurable
  have hmap_K := integral_map hψ_in_mp.measurable.aemeasurable hsm_K
  rw [hψ_in_mp.map_eq] at hmap_K
  rw [← hmap_K, integral_indicator hSK_m]
  have hbigs2 := (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_f U_bgK
    hFK_c hr_pos hr_lt).2
  rw [hbigs2, cubeIterIntegral_eq_boxIterIntegral_orp2b]
  have hlift_x : ∀ x_f : Fin D_f → ℝ,
      liftIn (fun k : Fin K_f ↦ U_bgK k *
        expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k))) =
        blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) :=
    fun x_f ↦ by
      funext e
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e
        · dsimp only [liftIn, U_bgK, V_bg, W_bg]
          unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
            extendTreeOne extendTreeZero nonTreeVecToEucl
          rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
          dsimp only
          rw [orp_ite_pos hw, dite_eq_left hw, eqvF.symm_apply_apply,
            coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del x_f ⟨e, he⟩ hw]
        · rw [(hemb_ext V_bg x_f e hw).2]
          dsimp only [liftIn, V_bg, W_bg]
          unfold nonTreeBgToGroupField extendTreeOne
          rw [dite_eq_left he, dite_eq_left he, dite_eq_right hw]
          dsimp only; rw [orp_ite_neg hw]
      · dsimp only [liftIn, V_bg]
        unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
          extendTreeOne extendTreeZero
        rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one]
  have hslice_c : ∀ k : Fin K_f,
      Continuous (fun x_f : Fin (K_f * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x_f k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (fun x_f : Fin D_f → ℝ ↦
      blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)) := by
    refine Continuous.comp (g := blockFibreGroupField L Nc Nf V_bg)
      (f := embedFreeHoleToGlobalVec L hNf Λ H_del) (continuous_pi fun e ↦ ?_) hemb_c
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hint1_c : Continuous (fun x_f : Fin D_f → ℝ ↦
      F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k))) *
        ∏ k : Fin K_f,
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_f k)))) :=
    Continuous.mul
      (f := fun x_f : Fin D_f → ℝ ↦
        F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k))))
      (g := fun x_f : Fin D_f → ℝ ↦
        ∏ k : Fin K_f, haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_f k))))
      (Continuous.comp (g := F_K)
        (f := fun x_f : Fin D_f → ℝ ↦
          fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k)))
        hFK_c (continuous_pi fun k ↦
          Continuous.mul (f := fun _ : Fin D_f → ℝ ↦ U_bgK k)
            (g := fun x_f : Fin D_f → ℝ ↦ expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k)))
            continuous_const ((continuous_expEucl H hCl).comp (hslice_c k))))
      (continuous_finsetProd Finset.univ fun k _ ↦
        (continuous_jacEucl H hCl).comp (hslice_c k))
  have hint2_c : Continuous (fun x_f : Fin D_f → ℝ ↦
      Ψ (blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)) *
        Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc x_f)) :=
    Continuous.mul
      (f := fun x_f : Fin D_f → ℝ ↦
        Ψ (blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)))
      (g := fun x_f : Fin D_f → ℝ ↦
        Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc x_f))
      (hΨ.comp hgrp_c) hexpW_c
  refine congrArg (_ * ·) (boxIterIntegral_congr_on_orp2b D_f hlt.le hint1_c hint2_c
    fun x_f hx_f ↦ ?_)
  rw [exp_neg_freeHoleStapledChartNegLogDensity_on_box_orp L hNf Λ H_del a β W_bg Vc
    hr_pos hr_lt x_f hx_f]
  dsimp only [F_K]
  rw [hlift_x x_f, hrest_onto]
  have honto_lift : (fun e ↦ carrierOnto L (liftFromCarrier L
        (blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) e))) =
      blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) :=
    funext fun e ↦ (liftFromCarrier_laws L).2 _
  rw [honto_lift]
  ring

private lemma boxProbExpect_exp_neg_ge_orp2b {D : ℕ} {r_sf : ℝ} (hr : 0 < r_sf)
    {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g) :
    Real.exp (-boxProbExpect D (-r_sf) r_sf W g) ≤
      boxProbExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (-g x)) := by
  have hlt : -r_sf < r_sf := by linarith
  set μ := boxProbExpect D (-r_sf) r_sf W g
  have h1_c : Continuous (fun _ : Fin D → ℝ ↦ 1 + μ) := continuous_const
  have hg_c : Continuous (fun x : Fin D → ℝ ↦ (-1 : ℝ) * g x) := continuous_const.mul hg
  have hexp_c : Continuous (fun x : Fin D → ℝ ↦ Real.exp (-g x)) :=
    (Real.continuous_exp.comp continuous_neg).comp hg
  have hm := boxProbExpect_mono (φ := fun x ↦ (1 + μ) + (-1 : ℝ) * g x)
    (ψ := fun x ↦ Real.exp μ * Real.exp (-g x)) hlt hW
    (Continuous.add (f := fun _ ↦ 1 + μ) (g := fun x ↦ (-1 : ℝ) * g x) h1_c hg_c)
    (continuous_const.mul hexp_c)
    (fun x _ ↦ by
      have h := Real.add_one_le_exp (μ - g x)
      rw [sub_eq_add_neg, Real.exp_add] at h
      change (1 + μ) + (-1 : ℝ) * g x ≤ Real.exp μ * Real.exp (-g x)
      linarith)
  rw [boxProbExpect_add hW h1_c hg_c, boxProbExpect_const hlt hW,
    boxProbExpect_const_mul hW hg (-1), boxProbExpect_const_mul hW hexp_c (Real.exp μ)] at hm
  have h1 : (1 : ℝ) ≤ Real.exp μ * boxProbExpect D (-r_sf) r_sf W (fun x ↦ Real.exp (-g x)) := by
    dsimp only [μ] at hm; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-μ)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
  exact h2

lemma pairDeficit_small_mem_expCubeSet_and_frobNorm_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {r_sf r_ext_max : ℝ} (hrsf : 0 < r_sf) (hrext : 0 < r_ext_max) :
    let Hc := carrierRange L
    let hCl := isClosed_carrierRange L
    let r_good := min (r_sf / 4) (min r_ext_max (frobLogRadius Hc hCl / 2))
    0 < r_good ∧
    ∀ {g₀ g₁ : G}, pairDeficit L.carrier.rep g₀ g₁ ≤ r_good ^ 2 / 2 →
      frobNorm ((carrierOnto L g₁).1.1 - (carrierOnto L g₀).1.1) ≤ 2 * r_ext_max ∧
      carrierOnto L g₁ ∈
        (fun h : Hc ↦ carrierOnto L g₀ * h) '' expCubeSet Hc hCl r_sf := by
  intro Hc hCl r_good
  have hlog_pos : 0 < frobLogRadius Hc hCl := frobLogRadius_pos Hc hCl
  have hrg_pos : 0 < r_good :=
    lt_min (div_pos hrsf (by norm_num)) (lt_min hrext (div_pos hlog_pos (by norm_num)))
  refine ⟨hrg_pos, fun {g₀ g₁} hpd ↦ ?_⟩
  let g_rel : Hc := carrierOnto L (g₀⁻¹ * g₁)
  have hfrob_sq : frobNorm (g_rel.1.1 - 1) ^ 2 ≤ r_good ^ 2 := by
    have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L g_rel
    have hch : matrixPlaq L g_rel = charPlaq G L.carrier.rep (g₀⁻¹ * g₁) :=
      (wilsonPlaq_eq_matrixPlaq L (g₀⁻¹ * g₁)).symm
    rw [hch] at h2
    unfold pairDeficit at hpd
    linarith
  have hfrob_le : frobNorm (g_rel.1.1 - 1) ≤ r_good :=
    (abs_le_of_sq_le_sq' hfrob_sq hrg_pos.le).2
  have hdiff_eq : frobNorm ((carrierOnto L g₁).1.1 - (carrierOnto L g₀).1.1) =
      frobNorm (g_rel.1.1 - 1) := by
    have h0_im : ((carrierOnto L g₀)⁻¹).1.1 * (carrierOnto L g₀).1.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (carrierOnto L g₀).1)
    have h0_mi : (carrierOnto L g₀).1.1 * ((carrierOnto L g₀)⁻¹).1.1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (carrierOnto L g₀).1)
    have hm : (carrierOnto L g₁).1.1 - (carrierOnto L g₀).1.1 =
        (carrierOnto L g₀).1.1 * (g_rel.1.1 - 1) := by
      dsimp only [g_rel]; rw [map_mul, map_inv]
      change _ = (carrierOnto L g₀).1.1 *
        (((carrierOnto L g₀)⁻¹).1.1 * (carrierOnto L g₁).1.1 - 1)
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h0_mi, Matrix.one_mul]
    rw [hm, frobNorm_unitary_mul_left]
  have hrext_bd : frobNorm ((carrierOnto L g₁).1.1 - (carrierOnto L g₀).1.1) ≤ 2 * r_ext_max := by
    rw [hdiff_eq]
    have h1 : r_good ≤ r_ext_max := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hlt_log : frobNorm (g_rel.1.1 - 1) < frobLogRadius Hc hCl := by
    have h2 : r_good ≤ frobLogRadius Hc hCl / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨hlog_le, _, hexp_eq⟩ := expEucl_logVec_of_lt_frobLogRadius Hc hCl hlt_log
  let x_w := logVec Hc hCl g_rel
  have hx_norm : ‖x_w‖ ≤ r_sf := by
    have h3 : r_good ≤ r_sf / 4 := min_le_left _ _
    linarith
  have hx_cube : ∀ i : Fin (lieDimSubgroup Hc hCl), x_w.ofLp i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ by
    have habs : |x_w.ofLp i| ≤ ‖x_w‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x_w i)
    exact abs_le.mp (habs.trans hx_norm)
  refine ⟨hrext_bd, expEucl Hc hCl x_w, ⟨x_w, hx_cube, rfl⟩, ?_⟩
  change carrierOnto L g₀ * expEucl Hc hCl x_w = carrierOnto L g₁
  rw [hexp_eq]; dsimp only [g_rel]; rw [map_mul, map_inv, mul_inv_cancel_left]

lemma exists_stopping_layer_badShell_le_orp2b {α : Type*} [DecidableEq α]
    {K_ratio : ℕ} (hK : 1 ≤ K_ratio) {M_layers N_cap : ℕ}
    (hM_cap : (N_cap : ℝ) < (1 + 1 / (K_ratio : ℝ)) ^ M_layers)
    (B : ℕ → Finset α) (hB0 : 1 ≤ (B 0).card)
    (hmono : ∀ m < M_layers, B m ⊆ B (m + 1))
    (htop : (B M_layers).card ≤ N_cap) :
    ∃ m < M_layers, K_ratio * (B (m + 1) \ B m).card ≤ (B m).card := by
  by_contra hnone
  push Not at hnone
  have hK_pos : (0 : ℝ) < (K_ratio : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hstep : ∀ m < M_layers,
      (1 + 1 / (K_ratio : ℝ)) * ((B m).card : ℝ) ≤ ((B (m + 1)).card : ℝ) := fun m hm ↦ by
    have hlt : ((B m).card : ℝ) < (K_ratio : ℝ) * ((B (m + 1) \ B m).card : ℝ) := by
      exact_mod_cast hnone m hm
    have hun : B (m + 1) = B m ∪ (B (m + 1) \ B m) :=
      (Finset.union_sdiff_of_subset (hmono m hm)).symm
    have hdisj : Disjoint (B m) (B (m + 1) \ B m) := Finset.disjoint_sdiff
    have hcard : ((B (m + 1)).card : ℝ) = ((B m).card : ℝ) + ((B (m + 1) \ B m).card : ℝ) := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [← hun] at hc
      exact_mod_cast hc
    have hdiv : ((B m).card : ℝ) / (K_ratio : ℝ) ≤ ((B (m + 1) \ B m).card : ℝ) := by
      rw [div_le_iff₀ hK_pos]; linarith
    have hmul : (1 + 1 / (K_ratio : ℝ)) * ((B m).card : ℝ) =
        ((B m).card : ℝ) + ((B m).card : ℝ) / (K_ratio : ℝ) := by ring
    linarith only [hcard, hdiv, hmul]
  have hind : ∀ m ≤ M_layers, (1 + 1 / (K_ratio : ℝ)) ^ m ≤ ((B m).card : ℝ) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [pow_zero]
        exact_mod_cast hB0
    | succ m ih =>
        intro hm1
        have hm : m < M_layers := Nat.lt_of_succ_le hm1
        have hih := ih hm.le
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans (hstep m hm)
  have hfin := hind M_layers le_rfl
  have hcap_r : ((B M_layers).card : ℝ) ≤ (N_cap : ℝ) := by exact_mod_cast htop
  linarith

lemma exp_neg_touchCost_le_relTouchFactor_orp2b
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (H_del Q : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    Real.exp (-touchCost R hNf a β Q Vc U) ≤ relTouchFactor G R hNf a β H_del Q Vc U := by
  set A_rel := regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del
  set P_rel := plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del
  have hprod := Finset.prod_le_prod₀
    (s := A_rel)
    (f := fun ℓ ↦ Real.exp (-a * stapledPathDeficit R U ℓ (Vc ℓ)))
    (g := fun ℓ ↦ stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ))
    (fun ℓ _ ↦ (Real.exp_pos _).le)
    (fun ℓ _ ↦ exp_neg_mul_deficit_le_stapledLinkKer G R ha U ℓ (Vc ℓ))
  have hexpo : ∑ ℓ ∈ A_rel, -a * stapledPathDeficit R U ℓ (Vc ℓ) =
      -(a * ∑ ℓ ∈ A_rel, stapledPathDeficit R U ℓ (Vc ℓ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← Real.exp_sum, hexpo] at hprod
  have hP_le : ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) ≤
      ∑ p ∈ plaqTouchesRegion hNf Q, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ by
      simpa only [pairDeficit_one_left] using pairDeficit_nonneg R 1 (plaquetteHolonomy4D U p)
  have hA_le : ∑ ℓ ∈ A_rel, stapledPathDeficit R U ℓ (Vc ℓ) ≤
      ∑ ℓ ∈ regActiveCoarseLinks Nc Q, stapledPathDeficit R U ℓ (Vc ℓ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun ℓ _ _ ↦
      stapledPathDeficit_nonneg G R U ℓ (Vc ℓ)
  unfold touchCost relTouchFactor
  calc Real.exp (-(β * ∑ p ∈ plaqTouchesRegion hNf Q,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
          a * ∑ ℓ ∈ regActiveCoarseLinks Nc Q, stapledPathDeficit R U ℓ (Vc ℓ)))
      ≤ Real.exp (-(β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
          a * ∑ ℓ ∈ A_rel, stapledPathDeficit R U ℓ (Vc ℓ))) :=
        Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_left hP_le hβ, mul_le_mul_of_nonneg_left hA_le ha])
    _ = Real.exp (-(a * ∑ ℓ ∈ A_rel, stapledPathDeficit R U ℓ (Vc ℓ))) *
          Real.exp (-(β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (∏ ℓ ∈ A_rel, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
          Real.exp (-(β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

lemma readByRegion_ends_mem_regCollarBlocks_one_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {e : Link4D Nf}
    (hr : readByRegion hNf Λ e) :
    fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 1 Λ ∧
    fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ regCollarBlocks Nc 1 Λ := by
  have hstep1 : ∀ (y : Site4D Nf) (μ : Fin 4),
      siteInfDist (fineBlock4D hNf y) (fineBlock4D hNf (shiftSite4D y μ)) ≤ 1 := fun y μ ↦ by
    let q := (blockSiteEquiv hNf).symm y
    have hy : y = blockSite4D (Nf := Nf) q.1 q.2 := ((blockSiteEquiv hNf).apply_symm_apply y).symm
    rw [hy, fineBlock4D_blockSite4D]
    cases hq : q.2 μ
    · rw [shiftSite4D_blockSite4D_false_orp q.1 hq, fineBlock4D_blockSite4D, siteInfDist_self]
      omega
    · rw [shiftSite4D_blockSite4D_true_orp hNf q.1 hq, fineBlock4D_blockSite4D]
      exact siteInfDist_shiftSite4D_le_one q.1 μ
  rcases hr with ⟨p, hp, he_or⟩ | ⟨ℓ, hℓ, he1, he2⟩
  · let c1 := shiftSite4D p.1 p.2.1.1
    let c2 := shiftSite4D p.1 p.2.1.2
    let c3 := shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2
    have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
    have hd03 : siteInfDist (fineBlock4D hNf p.1) (fineBlock4D hNf c3) ≤ 1 := by
      have hd1 : siteInfDist p.1 c3 ≤ 1 := by
        unfold siteInfDist
        refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρ2 : ρ = p.2.1.2
        · rw [hρ2]
          have hc3_eq : c3 p.2.1.2 = shiftSite4D p.1 p.2.1.2 p.2.1.2 := by
            dsimp only [c3]; simp [shiftSite4D, hne.symm]
          rw [hc3_eq]
          exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nf α) (p.1 α)
            (shiftSite4D p.1 p.2.1.2 α)) (Finset.mem_univ p.2.1.2)).trans
            (siteInfDist_shiftSite4D_le_one p.1 p.2.1.2)
        · have hc3_1 : c3 ρ = shiftSite4D p.1 p.2.1.1 ρ := by
            dsimp only [c3]; simp [shiftSite4D, hρ2]
          rw [hc3_1]
          by_cases hρ1 : ρ = p.2.1.1
          · rw [hρ1]
            exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nf α) (p.1 α)
              (shiftSite4D p.1 p.2.1.1 α)) (Finset.mem_univ p.2.1.1)).trans
              (siteInfDist_shiftSite4D_le_one p.1 p.2.1.1)
          · simp [shiftSite4D, hρ1, torusCoordDist]
      have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf p.1 c3
      omega
    have hd12 : siteInfDist (fineBlock4D hNf c1) (fineBlock4D hNf c2) ≤ 1 := by
      have hd1 : siteInfDist c1 c2 ≤ 1 := by
        unfold siteInfDist
        refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρ2 : ρ = p.2.1.2
        · rw [hρ2]
          have h1e : c1 p.2.1.2 = p.1 p.2.1.2 := by dsimp [c1]; simp [shiftSite4D, hne.symm]
          rw [h1e]
          exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nf α) (p.1 α)
            (shiftSite4D p.1 p.2.1.2 α)) (Finset.mem_univ p.2.1.2)).trans
            (siteInfDist_shiftSite4D_le_one p.1 p.2.1.2)
        · have h2e : c2 ρ = p.1 ρ := by dsimp [c2]; simp [shiftSite4D, hρ2]
          rw [h2e]
          refine (Finset.le_sup (f := fun α ↦ torusCoordDist (Nf α) (c1 α) (p.1 α))
            (Finset.mem_univ ρ)).trans ?_
          change siteInfDist c1 p.1 ≤ 1
          rw [siteInfDist_symm]
          exact siteInfDist_shiftSite4D_le_one p.1 p.2.1.1
      have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf c1 c2
      omega
    have h4 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ ∧
        fineBlock4D hNf c1 ∈ regCollarBlocks Nc 1 Λ ∧
        fineBlock4D hNf c2 ∈ regCollarBlocks Nc 1 Λ ∧
        fineBlock4D hNf c3 ∈ regCollarBlocks Nc 1 Λ := by
      have d01 := hstep1 p.1 p.2.1.1
      have d02 := hstep1 p.1 p.2.1.2
      have d13 := hstep1 c1 p.2.1.2
      have d23 : siteInfDist (fineBlock4D hNf c2) (fineBlock4D hNf c3) ≤ 1 := by
        have hc : shiftSite4D c2 p.2.1.1 = c3 := by
          dsimp [c2, c3]; exact shiftSite4D_comm p.1 hne.symm
        rw [← hc]; exact hstep1 c2 p.2.1.1
      rcases (Finset.mem_filter.mp hp).2 with h0 | h1 | h2 | h3
      · exact ⟨subset_regCollarBlocks 1 Λ h0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h0, by rwa [siteInfDist_symm]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h0, by rwa [siteInfDist_symm]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h0, by rwa [siteInfDist_symm]⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h1, d01⟩,
          subset_regCollarBlocks 1 Λ h1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h1, by rwa [siteInfDist_symm]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h1, by rwa [siteInfDist_symm]⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h2, d02⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h2, hd12⟩,
          subset_regCollarBlocks 1 Λ h2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h2, by rwa [siteInfDist_symm]⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h3, hd03⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h3, d13⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h3, d23⟩,
          subset_regCollarBlocks 1 Λ h3⟩
    rcases he_or with rfl | rfl | rfl | rfl
    · exact ⟨h4.1, h4.2.1⟩
    · exact ⟨h4.2.1, h4.2.2.2⟩
    · have hc : shiftSite4D c2 p.2.1.1 = c3 := by
        dsimp [c2, c3]; exact shiftSite4D_comm p.1 hne.symm
      dsimp only; rw [hc]; exact ⟨h4.2.2.1, h4.2.2.2⟩
    · exact ⟨h4.1, h4.2.2.1⟩
  · have hboth : ℓ.1 ∈ regCollarBlocks Nc 1 Λ ∧ shiftSite4D ℓ.1 ℓ.2 ∈ regCollarBlocks Nc 1 Λ := by
      rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
      · exact ⟨subset_regCollarBlocks 1 Λ h1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h1, by
            rw [siteInfDist_symm]; exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h2,
            siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩,
          subset_regCollarBlocks 1 Λ h2⟩
    exact ⟨by rcases he1 with h | h <;> [rw [h]; rw [h]] <;> [exact hboth.1; exact hboth.2],
           by rcases he2 with h | h <;> [rw [h]; rw [h]] <;> [exact hboth.1; exact hboth.2]⟩

private lemma card_regCollarBlocks_le_mul_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (B : Finset (Site4D Nc)) :
    (regCollarBlocks Nc r B).card ≤ B.card * (2 * r + 1) ^ 4 := by
  classical
  have hsub : regCollarBlocks Nc r B ⊆ B.biUnion (fun b ↦ concentricBlockBall4D b r) := by
    intro w hw
    obtain ⟨_, b, hb, hbw⟩ := Finset.mem_filter.mp hw
    rw [siteInfDist_symm] at hbw
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hbw⟩⟩
  calc (regCollarBlocks Nc r B).card
      ≤ (B.biUnion fun b ↦ concentricBlockBall4D b r).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (concentricBlockBall4D b r).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, (2 * r + 1) ^ 4 :=
        Finset.sum_le_sum fun b _ ↦ card_concentricBlockBall4D_le_orp2b b r
    _ = B.card * (2 * r + 1) ^ 4 := by simp [Finset.sum_const]

lemma log_one_add_div_le_of_sq_orp2b {ε β : ℝ} (hε : 0 < ε) (hβ1 : 1 ≤ β)
    (hβ_big : (3 / ε) ^ 2 ≤ β) :
    (1 + Real.log β) / β ≤ ε := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsq_ge1 : 1 ≤ Real.sqrt β := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt hβ1
  have hlog_sq : Real.log (Real.sqrt β) ≤ Real.sqrt β - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  have hlog_β : Real.log β = 2 * Real.log (Real.sqrt β) := by
    rw [Real.log_sqrt hβ_pos.le]; ring
  have hnum : 1 + Real.log β ≤ 3 * Real.sqrt β := by linarith
  have hsq_big : 3 / ε ≤ Real.sqrt β := by
    calc 3 / ε = Real.sqrt ((3 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt hβ_big
  have h3_le : 3 * Real.sqrt β ≤ ε * β := by
    have h1 : 3 ≤ Real.sqrt β * ε := (div_le_iff₀ hε).mp hsq_big
    have h1' : 3 ≤ ε * Real.sqrt β := by rwa [mul_comm] at h1
    have h2 := mul_le_mul_of_nonneg_right h1' hsq_pos.le
    rwa [mul_assoc, Real.mul_self_sqrt hβ_pos.le] at h2
  rw [div_le_iff₀ hβ_pos]
  linarith

lemma poly_mul_exp_neg_le_exp_half_orp2b (N : ℕ) {K_pre c_a c_e : ℝ}
    (_hK : 0 < K_pre) (hca : 0 ≤ c_a) (hce : 0 < c_e) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
      K_pre * (1 + c_a * β) ^ N * Real.exp (-(c_e * β)) ≤ Real.exp (-(c_e * β / 2)) := by
  let δ : ℝ := c_e / (4 * ((N : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hce (by positivity)
  let β₁ : ℝ := max 1 (max (8 * (1 + c_a) / δ ^ 2) (Real.log (max 1 K_pre) / (c_e / 4)))
  refine ⟨β₁, le_max_left _ _, fun {β} hβ ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_ca : 8 * (1 + c_a) / δ ^ 2 ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_K : Real.log (max 1 K_pre) / (c_e / 4) ≤ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have ht_sq : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := fun t ht ↦ by
    have hs := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one, zero_add, pow_zero, pow_one, Nat.cast_one, div_one] at hs
    have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at hs
    linarith
  have h1ca_le : 1 + c_a * β ≤ Real.exp (δ * β) := by
    have hquad : 1 + c_a * β ≤ (δ * β) ^ 2 / 2 := by
      have h1 : 8 * (1 + c_a) ≤ β * δ ^ 2 := (div_le_iff₀ (pow_pos hδ_pos 2)).mp hβ_ca
      have h2 : 1 + c_a * β ≤ (1 + c_a) * β := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right h1 hβ_pos.le
      nlinarith
    exact hquad.trans (ht_sq (δ * β) (by positivity))
  have hpow_le : (1 + c_a * β) ^ N ≤ Real.exp ((c_e / 4) * β) := by
    calc (1 + c_a * β) ^ N
        ≤ (Real.exp (δ * β)) ^ N := pow_le_pow_left₀ (by positivity) h1ca_le N
      _ = Real.exp ((N : ℝ) * (δ * β)) := (Real.exp_nat_mul (δ * β) N).symm
      _ ≤ Real.exp ((c_e / 4) * β) := Real.exp_le_exp.mpr (by
          have hN_le : (N : ℝ) * δ ≤ c_e / 4 := by
            dsimp only [δ]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          nlinarith)
  have hK_le : K_pre ≤ Real.exp ((c_e / 4) * β) := by
    have hl : Real.log (max 1 K_pre) ≤ (c_e / 4) * β := by
      have h := (div_le_iff₀ (by positivity : 0 < c_e / 4)).mp hβ_K
      linarith
    calc K_pre ≤ max 1 K_pre := le_max_right 1 K_pre
      _ = Real.exp (Real.log (max 1 K_pre)) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 K_pre))).symm
      _ ≤ Real.exp ((c_e / 4) * β) := Real.exp_le_exp.mpr hl
  calc K_pre * (1 + c_a * β) ^ N * Real.exp (-(c_e * β))
      ≤ (Real.exp ((c_e / 4) * β) * Real.exp ((c_e / 4) * β)) * Real.exp (-(c_e * β)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hK_le hpow_le (pow_nonneg (by positivity) N) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (-(c_e * β / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma carrierOnto_canonicalCoarseRefField_coe_eq_bg_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G)
    (w : NonTreeLink4D Nc Nf) :
    carrierOnto L (canonicalCoarseRefField hNf Vc w.1) =
      carrierOnto L (canonicalCoarseBg hNf Vc w) := by
  rw [carrierOnto_canonicalCoarseRefField_eq_orp L hNf Vc w.1]
  unfold nonTreeBgToGroupField extendTreeOne
  rw [dite_eq_left w.2]

private lemma pairDeficit_canonicalCoarseRefField_eq_bg_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G)
    (w : NonTreeLink4D Nc Nf) (g : G) :
    pairDeficit L.carrier.rep (canonicalCoarseRefField hNf Vc w.1) g =
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w) g := by
  unfold pairDeficit
  change (L.repDim : ℝ) - L.carrier.wilsonPlaq ((canonicalCoarseRefField hNf Vc w.1)⁻¹ * g) =
    (L.repDim : ℝ) - L.carrier.wilsonPlaq ((canonicalCoarseBg hNf Vc w)⁻¹ * g)
  rw [wilsonPlaq_eq_matrixPlaq L, wilsonPlaq_eq_matrixPlaq L, map_mul, map_mul, map_inv, map_inv,
    carrierOnto_canonicalCoarseRefField_coe_eq_bg_orp2b L hNf Vc w]

/-- Free remainder index predicate selecting links inside `Λ` (which do not touch `H`). -/
private def inFreeHoleRegionPred_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop)
    (i : {e : Subtype S_nt // ¬ touchHole hNf H S_nt e}) : Prop :=
  fineBlock4D hNf i.1.1.1 ∈ Λ

private instance instDecidablePredInFreeHoleRegion_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) :
    DecidablePred (inFreeHoleRegionPred_orp2b hNf Λ H S_nt) :=
  fun i ↦ inferInstanceAs (Decidable (fineBlock4D hNf i.1.1.1 ∈ Λ))

/-- Bijection between `{i : RestIdx(H) // fineBlock4D ∈ Λ}` and `FreeHoleNonTreeIn4D Λ H`
    whenever `S_nt` holds on `FreeHoleNonTreeIn4D Λ H` and contains no tree links. -/
private def restInEquivFreeHole_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop)
    (hS_nt : ∀ e, S_nt e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hS_Λ : ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H, S_nt u.1.1) :
    {i : {e : Subtype S_nt // ¬ touchHole hNf H S_nt e} //
        inFreeHoleRegionPred_orp2b hNf Λ H S_nt i} ≃
      FreeHoleNonTreeIn4D Nc Nf hNf Λ H where
  toFun j := ⟨⟨j.1.1.1, hS_nt j.1.1.1 j.1.1.2⟩, j.2, j.1.2⟩
  invFun u := ⟨⟨⟨u.1.1, hS_Λ u⟩, u.2.2⟩, u.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The chart-and-2-collar small-field event on the remainder coordinates of `H` around `Λ`. -/
def freeHoleChartAndCollarSet_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G) (r_sf r_ext_max : ℝ) :
    Set ({e : Subtype S_nt // ¬ touchHole hNf H S_nt e} → G) :=
  let U_ref := canonicalCoarseRefField hNf Vc
  let c_H := holeRestriction hNf H S_nt U_ref
  let W_0 := canonicalCoarseBg hNf Vc
  { y |
    (∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H,
      carrierOnto L (touchPatch hNf H S_nt U_tg (c_H, y) u.1.1) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_0 u.1) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf) ∧
    (∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      ¬ linkTouchesRegion hNf H w.1 →
      frobNorm ((carrierOnto L (touchPatch hNf H S_nt U_tg (c_H, y) w.1)).1.1 -
        (carrierOnto L (W_0 w)).1.1) ≤ 2 * r_ext_max) }

private lemma continuous_frobNorm_matrix_orp2b {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    {M : Y → Matrix (Fin d) (Fin d) ℂ} (hM : Continuous M) :
    Continuous (fun y : Y ↦ frobNorm (M y)) := by
  have hfn : (fun y : Y ↦ frobNorm (M y)) =
      fun y ↦ Real.sqrt (∑ i : Fin d, (∑ j : Fin d,
        (star (M y j i)) * (M y j i)).re) := by
    funext y; unfold frobNorm frobInner
    congr 1; rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hfn]
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
    Complex.continuous_re.comp (continuous_finsetSum _ fun j _ ↦ ?_))
  have hji : Continuous (fun y : Y ↦ M y j i) :=
    (continuous_apply i).comp ((continuous_apply j).comp hM)
  exact Continuous.mul (f := fun y ↦ star (M y j i)) (g := fun y ↦ M y j i)
    (continuous_star.comp hji) hji

lemma measurableSet_freeHoleChartAndCollarSet_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    {r_sf : ℝ} (r_ext_max : ℝ) (hrsf_pos : 0 < r_sf)
    (hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    MeasurableSet (freeHoleChartAndCollarSet_orp2b L hNf Λ H S_nt Vc U_tg r_sf r_ext_max) := by
  let Idx_H := {e : Subtype S_nt // ¬ touchHole hNf H S_nt e}
  let U_ref := canonicalCoarseRefField hNf Vc
  let c_H := holeRestriction hNf H S_nt U_ref
  let W_0 := canonicalCoarseBg hNf Vc
  have hpatch_c : Continuous (fun y : Idx_H → G ↦ touchPatch hNf H S_nt U_tg (c_H, y)) :=
    (continuous_touchPatch hNf H S_nt U_tg).comp (continuous_const.prodMk continuous_id)
  have hSin_m : MeasurableSet (freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf) := by
    have hK_m := (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral
      (carrierRange L) (isClosed_carrierRange L)
      (Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H))
      (fun k ↦ carrierOnto L (W_0 ((freeHoleIndexEquiv hNf Λ H).symm k).1))
      (F := fun _ ↦ 0) continuous_const hrsf_pos hrm_lt).1
    let ψ0 : (FreeHoleNonTreeIn4D Nc Nf hNf Λ H → G) →
        (Fin (Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H)) → carrierRange L) :=
      fun y_in k ↦ carrierOnto L (y_in ((freeHoleIndexEquiv hNf Λ H).symm k))
    have hψ0_c : Continuous ψ0 :=
      continuous_pi fun k ↦ (continuous_carrierOnto L).comp (continuous_apply _)
    have heq : freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf =
        ψ0 ⁻¹' { u_k | ∀ k, u_k k ∈
          (fun g ↦ carrierOnto L (W_0 ((freeHoleIndexEquiv hNf Λ H).symm k).1) * g) ''
            expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf } := by
      ext y_in; constructor
      · intro h k; exact h _
      · intro h v
        have hk := h (freeHoleIndexEquiv hNf Λ H v)
        dsimp only [ψ0] at hk
        rwa [(freeHoleIndexEquiv hNf Λ H).symm_apply_apply] at hk
    rw [heq]; exact hK_m.preimage hψ0_c.measurable
  let proj_in : (Idx_H → G) → (FreeHoleNonTreeIn4D Nc Nf hNf Λ H → G) :=
    fun y v ↦ touchPatch hNf H S_nt U_tg (c_H, y) v.1.1
  have hproj_in_c : Continuous proj_in :=
    continuous_pi fun v ↦ (continuous_apply v.1.1).comp hpatch_c
  let S_col_fin : Finset (NonTreeLink4D Nc Nf) := Finset.univ.filter fun w ↦
    fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ ∧
    fineBlock4D hNf w.1.1 ∉ Λ ∧ ¬ linkTouchesRegion hNf H w.1
  have hEcc_eq : freeHoleChartAndCollarSet_orp2b L hNf Λ H S_nt Vc U_tg r_sf r_ext_max =
      (proj_in ⁻¹' freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf) ∩
      (⋂ w ∈ S_col_fin,
        { y : Idx_H → G |
          frobNorm ((carrierOnto L (touchPatch hNf H S_nt U_tg (c_H, y) w.1)).1.1 -
            (carrierOnto L (W_0 w)).1.1) ≤ 2 * r_ext_max }) := by
    ext y; simp only [freeHoleChartAndCollarSet_orp2b, Set.mem_inter_iff, Set.mem_preimage,
      freeHoleChartSetIn_orp2b, Set.mem_ofPred_eq, Set.mem_iInter, S_col_fin, Finset.mem_filter,
      Finset.mem_univ, true_and, proj_in, c_H, U_ref, W_0]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun w hw ↦ h2 w hw.1 hw.2.1 hw.2.2⟩,
           fun ⟨h1, h2⟩ ↦ ⟨h1, fun w hc hn hnh ↦ h2 w ⟨hc, hn, hnh⟩⟩⟩
  rw [hEcc_eq]
  refine (hSin_m.preimage hproj_in_c.measurable).inter
    (MeasurableSet.biInter S_col_fin.countable_toSet fun w _ ↦ ?_)
  have hmat_c : Continuous (fun y : Idx_H → G ↦
      (carrierOnto L (touchPatch hNf H S_nt U_tg (c_H, y) w.1)).1.1 -
        (carrierOnto L (W_0 w)).1.1) :=
    Continuous.sub
      (f := fun y : Idx_H → G ↦ (carrierOnto L (touchPatch hNf H S_nt U_tg (c_H, y) w.1)).1.1)
      (g := fun _ ↦ (carrierOnto L (W_0 w)).1.1)
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((continuous_carrierOnto L).comp ((continuous_apply w.1).comp hpatch_c))))
      continuous_const
  exact measurableSet_le (continuous_frobNorm_matrix_orp2b hmat_c).measurable measurable_const

lemma goodCollar2_mem_freeHoleChartAndCollarSet_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (hS_nt : ∀ e, S_nt e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    (htree_tg : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_tg t = 1)
    {r_sf r_ext_max δ_f δ_w : ℝ} (hrsf : 0 < r_sf) (hrext : 0 < r_ext_max)
    (hδf : 0 ≤ δ_f) (hδw : 0 ≤ δ_w)
    (hsmall : 5588 * δ_f + 4 * δ_w ≤
      (min (r_sf / 4) (min r_ext_max
        (frobLogRadius (carrierRange L) (isClosed_carrierRange L) / 2))) ^ 2 / 2)
    {y : {e : Subtype S_nt // ¬ touchHole hNf H S_nt e} → G}
    (hgood : ∀ z ∈ regCollarBlocks Nc 2 Λ, z ∉ H →
      ¬ survivingCellBadEvent L.carrier.rep hNf δ_f δ_w H Vc
          (touchPatch hNf H S_nt U_tg
            (holeRestriction hNf H S_nt (canonicalCoarseRefField hNf Vc), y)) z) :
    y ∈ freeHoleChartAndCollarSet_orp2b L hNf Λ H S_nt Vc U_tg r_sf r_ext_max := by
  let U_ref := canonicalCoarseRefField hNf Vc
  let U_y := touchPatch hNf H S_nt U_tg (holeRestriction hNf H S_nt U_ref, y)
  have htree_y : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_y t = 1 := fun t ht ↦ by
    have hnotS : ¬ S_nt t := fun hs ↦ hS_nt t hs ht
    dsimp only [U_y]; unfold touchPatch
    rw [patchLinks_of_neg S_nt _ U_tg hnotS, htree_tg t ht]
  obtain ⟨_, hsmall_lem⟩ := pairDeficit_small_mem_expCubeSet_and_frobNorm_orp2b L hrsf hrext
  have hw_prop : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      ¬ linkTouchesRegion hNf H w.1 →
      frobNorm ((carrierOnto L (U_y w.1)).1.1 -
          (carrierOnto L (canonicalCoarseBg hNf Vc w)).1.1) ≤ 2 * r_ext_max ∧
        carrierOnto L (U_y w.1) ∈
          (fun g : carrierRange L ↦ carrierOnto L (canonicalCoarseBg hNf Vc w) * g) ''
            expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf :=
    fun w hw_col hw_notH ↦ by
      have hz_notH : fineBlock4D hNf w.1.1 ∉ H := fun hH ↦ hw_notH (Or.inl hH)
      have hpd := survivingCell_unitTree_pairDeficit_le_orp L.carrier.rep hNf hδf hδw htree_y
        hz_notH (hgood _ hw_col hz_notH) w.1 rfl hw_notH
      rw [pairDeficit_canonicalCoarseRefField_eq_bg_orp2b L hNf Vc w] at hpd
      exact hsmall_lem (hpd.trans hsmall)
  exact ⟨fun u ↦ (hw_prop u.1 (subset_regCollarBlocks 2 Λ u.2.1) u.2.2).2,
         fun w hc _ hnh ↦ (hw_prop w hc hnh).1⟩

set_option maxHeartbeats 1600000 in
-- Fubini-chart pairDeficit expectation bound on freeHoleChartAndCollarSet_orp2b
lemma integral_chartAndCollar_pairDeficit_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker r_sf r_ext_max T_c_max : ℝ}
    (hrsf_pos : 0 < r_sf)
    (hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    {n_buf : ℕ} {C_eq C_bg ε_fade : ℝ}
    (hchart : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ H_del : Finset (Site4D Nc))
      (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
      {r_ext T_c β : ℝ},
      0 ≤ r_ext → r_ext ≤ r_ext_max →
      0 ≤ T_c → T_c ≤ T_c_max → 1 ≤ β →
      (∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) →
      (∀ w : NonTreeLink4D Nc Nf,
        fineBlock4D hNf w.1.1 ∈ Λ → ¬ linkTouchesRegion hNf H_del w.1 →
          W_bg w = canonicalCoarseBg hNf Vc w) →
      (∀ w : NonTreeLink4D Nc Nf,
        fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ → ¬ linkTouchesRegion hNf H_del w.1 →
          frobNorm ((carrierOnto L (W_bg w)).1.1 -
            (carrierOnto L (canonicalCoarseBg hNf Vc w)).1.1) ≤ 2 * r_ext) →
      Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β W_bg Vc) ∧
      ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
        concentricBlockBall4D (fineBlock4D hNf u.1.1.1) (n_buf + 3) \ H_del ⊆ Λ →
        boxProbExpect (freeHoleBlockFibreDim L hNf Λ H_del) (-r_sf) r_sf
            (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β W_bg Vc)
            (fun x_f ↦ pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc u.1)
              (liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
                (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1))) ≤
          C_eq * (1 + Real.log β) / β + C_bg * T_c + ε_fade)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ H : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (hS_nt : ∀ e, S_nt e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hS_Λ : ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H, S_nt u.1.1)
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    (htree_tg : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_tg t = 1)
    {T_c β : ℝ} (hrext_pos : 0 < r_ext_max)
    (hTc_nn : 0 ≤ T_c) (hTc_le : T_c ≤ T_c_max) (hβ1 : 1 ≤ β)
    (hVc : ∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
    (u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H)
    (hu_ball : concentricBlockBall4D (fineBlock4D hNf u.1.1.1) (n_buf + 3) \ H ⊆ Λ) :
    let U_ref := canonicalCoarseRefField hNf Vc
    let c_H := holeRestriction hNf H S_nt U_ref
    let E_cc := freeHoleChartAndCollarSet_orp2b L hNf Λ H S_nt Vc U_tg r_sf r_ext_max
    let μ_H := Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf H S_nt e} ↦ probHaar G
    MeasurableSet E_cc ∧
    (∫ y, E_cc.indicator
        (fun y' ↦
          restFactor G L.carrier.rep hNf (a_ker * β) β H Vc (touchPatch hNf H S_nt U_tg (c_H, y')) *
            pairDeficit L.carrier.rep (U_ref u.1.1)
              (touchPatch hNf H S_nt U_tg (c_H, y') u.1.1)) y ∂μ_H ≤
      (C_eq * (1 + Real.log β) / β + C_bg * T_c + ε_fade) *
        ∫ y, E_cc.indicator
          (fun y' ↦
            restFactor G L.carrier.rep hNf (a_ker * β) β H Vc
              (touchPatch hNf H S_nt U_tg (c_H, y'))) y ∂μ_H) := by
  intro U_ref c_H E_cc μ_H
  let Idx_H := {e : Subtype S_nt // ¬ touchHole hNf H S_nt e}
  let P_Λ := inFreeHoleRegionPred_orp2b hNf Λ H S_nt
  let W_0 := canonicalCoarseBg hNf Vc
  let a := a_ker * β
  have hlt : -r_sf < r_sf := by linarith
  -- Measurability of E_cc directly on Idx_H → G
  have hpatch_c : Continuous (fun y : Idx_H → G ↦ touchPatch hNf H S_nt U_tg (c_H, y)) :=
    (continuous_touchPatch hNf H S_nt U_tg).comp (continuous_const.prodMk continuous_id)
  let S_col_fin : Finset (NonTreeLink4D Nc Nf) := Finset.univ.filter fun w ↦
    fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ ∧
    fineBlock4D hNf w.1.1 ∉ Λ ∧ ¬ linkTouchesRegion hNf H w.1
  have hEcc_m : MeasurableSet E_cc :=
    measurableSet_freeHoleChartAndCollarSet_orp2b L hNf Λ H S_nt Vc U_tg
      r_ext_max hrsf_pos hrm_lt
  refine ⟨hEcc_m, ?_⟩
  -- Product-Haar Fubini split of Idx_H into FreeHoleNonTreeIn4D Λ H and its complement Idx_out
  let Idx_in := FreeHoleNonTreeIn4D Nc Nf hNf Λ H
  let Idx_out := {i : Idx_H // ¬ P_Λ i}
  let e_in := restInEquivFreeHole_orp2b hNf Λ H S_nt hS_nt hS_Λ
  let me_split : (Idx_H → G) ≃ᵐ (Idx_in → G) × (Idx_out → G) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Idx_in ↦ G) e_in).prodCongr (MeasurableEquiv.refl _))
  have hmp_split : MeasurePreserving me_split μ_H
      ((Measure.pi fun _ : Idx_in ↦ probHaar G).prod
        (Measure.pi fun _ : Idx_out ↦ probHaar G)) := by
    have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Idx_H ↦ probHaar G) P_Λ
    have h2 : MeasurePreserving
        ((MeasurableEquiv.piCongrLeft (fun _ : Idx_in ↦ G) e_in).prodCongr
          (MeasurableEquiv.refl (Idx_out → G)))
        ((Measure.pi fun _ : {i : Idx_H // P_Λ i} ↦ probHaar G).prod
          (Measure.pi fun _ : Idx_out ↦ probHaar G))
        ((Measure.pi fun _ : Idx_in ↦ probHaar G).prod
          (Measure.pi fun _ : Idx_out ↦ probHaar G)) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Idx_in ↦ probHaar G) e_in).prod
        (MeasurePreserving.id _)
    exact h2.comp h1
  let U_out : (Idx_out → G) → (Link4D Nf → G) := fun y_out e ↦
    if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
      if hS : S_nt e then
        if ht : touchHole hNf H S_nt ⟨e, hS⟩ then U_ref e
        else if hΛ : P_Λ ⟨⟨e, hS⟩, ht⟩ then U_ref e
        else y_out ⟨⟨⟨e, hS⟩, ht⟩, hΛ⟩
      else U_tg e
    else 1
  have hUout_c : Continuous U_out := by
    refine continuous_pi fun e ↦ ?_
    dsimp only [U_out]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hS : S_nt e
      · simp_rw [dite_eq_left hS]
        by_cases ht : touchHole hNf H S_nt ⟨e, hS⟩
        · simp_rw [dite_eq_left ht]; exact continuous_const
        · simp_rw [dite_eq_right ht]
          by_cases hΛ : P_Λ ⟨⟨e, hS⟩, ht⟩
          · simp_rw [dite_eq_left hΛ]; exact continuous_const
          · simp_rw [dite_eq_right hΛ]; exact continuous_apply _
      · simp_rw [dite_eq_right hS]; exact continuous_const
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hglue_symm : ∀ z,
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ).symm z =
        glueSplit P_Λ z := fun z ↦ by
    have h1 := (glueSplit_piEquivPiSubtypeProd P_Λ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ).symm z)).symm
    change _ = glueSplit P_Λ ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ)
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ).symm z)) at h1
    rwa [MeasurableEquiv.apply_symm_apply] at h1
  have hpatch_eq_free : ∀ (y_in : Idx_in → G) (y_out : Idx_out → G),
      touchPatch hNf H S_nt U_tg (c_H, me_split.symm (y_in, y_out)) =
        patchFreeHoleField_orp2b hNf Λ H (U_out y_out) y_in := fun y_in y_out ↦ by
    funext e
    unfold patchFreeHoleField_orp2b
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H e
      · rw [dite_eq_left hw]
        have hS : S_nt e := hS_Λ ⟨⟨e, he⟩, hw⟩
        have ht : ¬ touchHole hNf H S_nt ⟨e, hS⟩ := hw.2
        have hΛ : P_Λ ⟨⟨e, hS⟩, ht⟩ := hw.1
        unfold touchPatch
        rw [patchLinks_of_pos S_nt _ U_tg hS, glueSplit_of_neg _ _ ht]
        dsimp only
        have hme : me_split.symm (y_in, y_out) ⟨⟨e, hS⟩, ht⟩ =
            y_in (e_in ⟨⟨⟨e, hS⟩, ht⟩, hΛ⟩) := by
          change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ).symm
              ((Equiv.piCongrLeft (fun _ : Idx_in ↦ G) e_in).symm y_in, y_out) ⟨⟨e, hS⟩, ht⟩ = _
          rw [hglue_symm, glueSplit_of_pos P_Λ _ hΛ]
          exact Equiv.piCongrLeft_symm_apply (fun _ : Idx_in ↦ G) e_in y_in ⟨⟨⟨e, hS⟩, ht⟩, hΛ⟩
        rw [hme]; rfl
      · rw [dite_eq_right hw]
        dsimp only [U_out]; rw [dite_eq_left he]
        by_cases hS : S_nt e
        · rw [dite_eq_left hS]
          unfold touchPatch; rw [patchLinks_of_pos S_nt _ U_tg hS]
          by_cases ht : touchHole hNf H S_nt ⟨e, hS⟩
          · rw [dite_eq_left ht, glueSplit_of_pos _ _ ht]; rfl
          · rw [dite_eq_right ht, glueSplit_of_neg _ _ ht]
            dsimp only
            have hnotΛ : ¬ P_Λ ⟨⟨e, hS⟩, ht⟩ := fun h1 ↦ hw ⟨h1, ht⟩
            rw [dite_eq_right hnotΛ]
            change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Λ).symm
                ((Equiv.piCongrLeft (fun _ : Idx_in ↦ G) e_in).symm y_in, y_out) ⟨⟨e, hS⟩, ht⟩ = _
            rw [hglue_symm, glueSplit_of_neg P_Λ _ hnotΛ]
        · rw [dite_eq_right hS]; unfold touchPatch; exact patchLinks_of_neg S_nt _ U_tg hS
    · rw [dite_eq_right he]
      have he_mem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := Classical.not_not.mp he
      have hnotS : ¬ S_nt e := fun hS ↦ hS_nt e hS he_mem
      unfold touchPatch; rw [patchLinks_of_neg S_nt _ U_tg hnotS, htree_tg e he_mem]
  let E_out : Set (Idx_out → G) :=
    { y_out | ∀ w ∈ S_col_fin,
      frobNorm ((carrierOnto L (U_out y_out w.1)).1.1 -
        (carrierOnto L (W_0 w)).1.1) ≤ 2 * r_ext_max }
  have hEout_m : MeasurableSet E_out := by
    have heq : E_out = ⋂ w ∈ S_col_fin,
        { y_out : Idx_out → G |
          frobNorm ((carrierOnto L (U_out y_out w.1)).1.1 -
            (carrierOnto L (W_0 w)).1.1) ≤ 2 * r_ext_max } := by
      ext y_out; simp [E_out]
    rw [heq]
    refine MeasurableSet.biInter S_col_fin.countable_toSet fun w _ ↦ ?_
    have hm_c : Continuous (fun y_out : Idx_out → G ↦
        (carrierOnto L (U_out y_out w.1)).1.1 - (carrierOnto L (W_0 w)).1.1) :=
      Continuous.sub
        (f := fun y_out : Idx_out → G ↦ (carrierOnto L (U_out y_out w.1)).1.1)
        (g := fun _ ↦ (carrierOnto L (W_0 w)).1.1)
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((continuous_carrierOnto L).comp ((continuous_apply w.1).comp hUout_c))))
        continuous_const
    exact measurableSet_le (continuous_frobNorm_matrix_orp2b hm_c).measurable measurable_const
  have hEcc_prod : ∀ (y_in : Idx_in → G) (y_out : Idx_out → G),
      (me_split.symm (y_in, y_out) ∈ E_cc) ↔
        (y_in ∈ freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf ∧ y_out ∈ E_out) :=
    fun y_in y_out ↦ by
      dsimp only [E_cc, freeHoleChartAndCollarSet_orp2b, freeHoleChartSetIn_orp2b, E_out]
      simp only [Set.mem_ofPred_eq]
      have hin_eq : ∀ v : Idx_in,
          touchPatch hNf H S_nt U_tg (c_H, me_split.symm (y_in, y_out)) v.1.1 = y_in v :=
        fun v ↦ by
          rw [hpatch_eq_free y_in y_out]
          unfold patchFreeHoleField_orp2b
          rw [dite_eq_left v.1.2, dite_eq_left v.2]
      have hout_eq : ∀ w ∈ S_col_fin,
          touchPatch hNf H S_nt U_tg (c_H, me_split.symm (y_in, y_out)) w.1 = U_out y_out w.1 :=
        fun w hw ↦ by
          rw [hpatch_eq_free y_in y_out]
          obtain ⟨_, _, hnΛ, _⟩ := Finset.mem_filter.mp hw
          have hnw : ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H w.1) :=
            fun h ↦ hnΛ h.1
          unfold patchFreeHoleField_orp2b
          rw [dite_eq_left w.2, dite_eq_right hnw]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun v ↦ ?_, fun w hw ↦ ?_⟩
        · have hv := h1 v; rwa [hin_eq v] at hv
        · obtain ⟨_, hc, hnΛ, hnh⟩ := Finset.mem_filter.mp hw
          have hw' := h2 w hc hnΛ hnh; rwa [hout_eq w hw] at hw'
      · rintro ⟨h1, h2⟩
        refine ⟨fun v ↦ ?_, fun w hc hnΛ hnh ↦ ?_⟩
        · have hv := h1 v; rwa [← hin_eq v] at hv
        · have hw : w ∈ S_col_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hc, hnΛ, hnh⟩
          have hw' := h2 w hw; rwa [← hout_eq w hw] at hw'
  -- Convert both integrals via hmp_split.symm and Fubini Measure.integral_prod
  let c_bd := C_eq * (1 + Real.log β) / β + C_bg * T_c + ε_fade
  let F_num : (Idx_H → G) → ℝ := E_cc.indicator fun y' ↦
    restFactor G L.carrier.rep hNf a β H Vc (touchPatch hNf H S_nt U_tg (c_H, y')) *
      pairDeficit L.carrier.rep (U_ref u.1.1) (touchPatch hNf H S_nt U_tg (c_H, y') u.1.1)
  let F_den : (Idx_H → G) → ℝ := E_cc.indicator fun y' ↦
    restFactor G L.carrier.rep hNf a β H Vc (touchPatch hNf H S_nt U_tg (c_H, y'))
  have hrest_c : Continuous (fun y' : Idx_H → G ↦
      restFactor G L.carrier.rep hNf a β H Vc (touchPatch hNf H S_nt U_tg (c_H, y'))) :=
    (continuous_restFactor G L.carrier.rep hNf a β H Vc).comp hpatch_c
  have hpd_c : Continuous (fun y' : Idx_H → G ↦
      pairDeficit L.carrier.rep (U_ref u.1.1) (touchPatch hNf H S_nt U_tg (c_H, y') u.1.1)) := by
    unfold pairDeficit
    exact continuous_const.sub ((continuous_charPlaq G L.carrier.rep).comp
      (continuous_const.mul ((continuous_apply u.1.1).comp hpatch_c)))
  have hFnum_int_prod : Integrable (F_num ∘ me_split.symm)
      ((Measure.pi fun _ : Idx_in ↦ probHaar G).prod
        (Measure.pi fun _ : Idx_out ↦ probHaar G)) := by
    have hmul_c : Continuous (fun y' : Idx_H → G ↦
        restFactor G L.carrier.rep hNf a β H Vc (touchPatch hNf H S_nt U_tg (c_H, y')) *
          pairDeficit L.carrier.rep (U_ref u.1.1) (touchPatch hNf H S_nt U_tg (c_H, y') u.1.1)) :=
      Continuous.mul
        (f := fun y' : Idx_H → G ↦
          restFactor G L.carrier.rep hNf a β H Vc (touchPatch hNf H S_nt U_tg (c_H, y')))
        (g := fun y' : Idx_H → G ↦
          pairDeficit L.carrier.rep (U_ref u.1.1) (touchPatch hNf H S_nt U_tg (c_H, y') u.1.1))
        hrest_c hpd_c
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hmul_c.continuousOn
    refine Integrable.of_bound
      ((hmul_c.measurable.indicator hEcc_m).comp
        me_split.symm.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, F_num]
    by_cases hp : me_split.symm p ∈ E_cc
    · rw [Set.indicator_of_mem hp]; exact hB _ (Set.mem_univ _)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact (norm_nonneg _).trans (hB (me_split.symm p) (Set.mem_univ _))
  have hFden_int_prod : Integrable (F_den ∘ me_split.symm)
      ((Measure.pi fun _ : Idx_in ↦ probHaar G).prod
        (Measure.pi fun _ : Idx_out ↦ probHaar G)) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hrest_c.continuousOn
    refine Integrable.of_bound
      ((hrest_c.measurable.indicator hEcc_m).comp me_split.symm.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, F_den]
    by_cases hp : me_split.symm p ∈ E_cc
    · rw [Set.indicator_of_mem hp]; exact hB _ (Set.mem_univ _)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact (norm_nonneg _).trans (hB (me_split.symm p) (Set.mem_univ _))
  rw [← hmp_split.symm.integral_comp' F_num, ← hmp_split.symm.integral_comp' F_den]
  change (∫ z, (F_num ∘ me_split.symm) z
        ∂((Measure.pi fun _ : Idx_in ↦ probHaar G).prod
          (Measure.pi fun _ : Idx_out ↦ probHaar G))) ≤
      c_bd * ∫ z, (F_den ∘ me_split.symm) z
        ∂((Measure.pi fun _ : Idx_in ↦ probHaar G).prod
          (Measure.pi fun _ : Idx_out ↦ probHaar G))
  rw [MeasureTheory.integral_prod_symm _ hFnum_int_prod,
    MeasureTheory.integral_prod_symm _ hFden_int_prod,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_ae hFnum_int_prod.integral_prod_right
    (hFden_int_prod.integral_prod_right.const_mul c_bd)
    (Filter.Eventually.of_forall fun y_out ↦ ?_)
  dsimp only [Function.comp_apply]
  by_cases hyout : y_out ∈ E_out
  · -- At y_out ∈ E_out, inner integral over y_in pulls back to boxIterIntegral on Λ \ H
    let W_bg : NonTreeLink4D Nc Nf → G := fun w ↦
      if fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H w.1 then W_0 w
      else U_out y_out w.1
    have hW_in : ∀ w : NonTreeLink4D Nc Nf,
        fineBlock4D hNf w.1.1 ∈ Λ → ¬ linkTouchesRegion hNf H w.1 → W_bg w = W_0 w :=
      fun w h1 h2 ↦ orp_ite_pos ⟨h1, h2⟩ _ _
    have hW_col : ∀ w : NonTreeLink4D Nc Nf,
        fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ → ¬ linkTouchesRegion hNf H w.1 →
        frobNorm ((carrierOnto L (W_bg w)).1.1 - (carrierOnto L (W_0 w)).1.1) ≤ 2 * r_ext_max :=
      fun w hc hnh ↦ by
        by_cases hΛ : fineBlock4D hNf w.1.1 ∈ Λ
        · rw [hW_in w hΛ hnh, sub_self, frobNorm_zero]; positivity
        · have hn : ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H w.1) :=
            fun h ↦ hΛ h.1
          dsimp only [W_bg]; rw [orp_ite_neg hn]
          exact hyout w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hc, hΛ, hnh⟩)
    obtain ⟨hH_c, hbox_le⟩ := hchart hNf Λ H W_bg Vc hrext_pos.le le_rfl hTc_nn hTc_le hβ1
      hVc hW_in hW_col
    have hbox_u := hbox_le u hu_ball
    let Ψ_u : (Link4D Nf → carrierRange L) → ℝ :=
      fun U_h ↦ (L.repDim : ℝ) - matrixPlaq L ((carrierOnto L (W_0 u.1))⁻¹ * U_h u.1.1)
    have hΨu_c : Continuous Ψ_u :=
      continuous_const.sub ((continuous_matrixPlaq L).comp
        (continuous_const.mul (continuous_apply u.1.1)))
    have hpull_num := (integral_freeHoleChartSetIn_eq_boxIterIntegral_orp2b L hNf Λ H a β W_0
      (U_out y_out) Vc hrsf_pos hrm_lt hH_c hΨu_c).2
    have hpull_den := (integral_freeHoleChartSetIn_eq_boxIterIntegral_orp2b L hNf Λ H a β W_0
      (U_out y_out) Vc hrsf_pos hrm_lt hH_c (Ψ := fun _ ↦ (1 : ℝ)) continuous_const).2
    have hfn_num : (fun y_in : Idx_in → G ↦ F_num (me_split.symm (y_in, y_out))) =
        (freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf).indicator (fun y' ↦
          restFactor G L.carrier.rep hNf a β H Vc
              (patchFreeHoleField_orp2b hNf Λ H (U_out y_out) y') *
            Ψ_u (fun e ↦ carrierOnto L
              (patchFreeHoleField_orp2b hNf Λ H (U_out y_out) y' e))) := by
      funext y_in; dsimp only [F_num]
      by_cases hy : y_in ∈ freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf
      · have hm : me_split.symm (y_in, y_out) ∈ E_cc := (hEcc_prod y_in y_out).mpr ⟨hy, hyout⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy, hpatch_eq_free,
          pairDeficit_canonicalCoarseRefField_eq_bg_orp2b L hNf Vc u.1]
        congr 1; unfold pairDeficit; dsimp only [Ψ_u]
        change (L.repDim : ℝ) - L.carrier.wilsonPlaq _ = _
        rw [wilsonPlaq_eq_matrixPlaq L, map_mul, map_inv]
      · have hm : me_split.symm (y_in, y_out) ∉ E_cc :=
          fun h ↦ hy ((hEcc_prod y_in y_out).mp h).1
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy]
    have hfn_den : (fun y_in : Idx_in → G ↦ F_den (me_split.symm (y_in, y_out))) =
        (freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf).indicator (fun y' ↦
          restFactor G L.carrier.rep hNf a β H Vc
              (patchFreeHoleField_orp2b hNf Λ H (U_out y_out) y') *
            (1 : ℝ)) := by
      funext y_in; dsimp only [F_den]
      by_cases hy : y_in ∈ freeHoleChartSetIn_orp2b L hNf Λ H W_0 r_sf
      · have hm : me_split.symm (y_in, y_out) ∈ E_cc := (hEcc_prod y_in y_out).mpr ⟨hy, hyout⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy, hpatch_eq_free, mul_one]
      · have hm : me_split.symm (y_in, y_out) ∉ E_cc :=
          fun h ↦ hy ((hEcc_prod y_in y_out).mp h).1
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy]
    rw [hfn_num, hfn_den, hpull_num, hpull_den]
    simp only [one_mul]
    have hΨ_match : ∀ x_f : Fin (freeHoleBlockFibreDim L hNf Λ H) → ℝ,
        Ψ_u (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
          (embedFreeHoleToGlobalVec L hNf Λ H x_f)) =
        pairDeficit L.carrier.rep (W_0 u.1)
          (liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
            (embedFreeHoleToGlobalVec L hNf Λ H x_f) u.1.1)) := fun x_f ↦ by
      unfold pairDeficit; dsimp only [Ψ_u]
      change _ = (L.repDim : ℝ) - L.carrier.wilsonPlaq _
      rw [wilsonPlaq_eq_matrixPlaq L, map_mul, map_inv, (liftFromCarrier_laws L).2]
    have hnum_match : (fun x_f ↦
          Ψ_u (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L
              (fun w : NonTreeLink4D Nc Nf ↦
                if fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H w.1 then W_0 w
                else U_out y_out w.1))
            (embedFreeHoleToGlobalVec L hNf Λ H x_f)) *
          Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H a β
            (fun w : NonTreeLink4D Nc Nf ↦
              if fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H w.1 then W_0 w
              else U_out y_out w.1) Vc x_f)) =
        fun x_f ↦ pairDeficit L.carrier.rep (W_0 u.1)
            (liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
              (embedFreeHoleToGlobalVec L hNf Λ H x_f) u.1.1)) *
          Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H a β W_bg Vc x_f) :=
      funext fun x_f ↦ congrArg (· * _) (hΨ_match x_f)
    rw [hnum_match]
    unfold boxProbExpect at hbox_u
    have hZ_pos := boxPartition_pos hlt hH_c
    have hbox_mul : boxIterIntegral (freeHoleBlockFibreDim L hNf Λ H) (-r_sf) r_sf
          (fun x_f ↦ pairDeficit L.carrier.rep (W_0 u.1)
            (liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
              (embedFreeHoleToGlobalVec L hNf Λ H x_f) u.1.1)) *
            Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H a β W_bg Vc x_f)) ≤
        c_bd * boxIterIntegral (freeHoleBlockFibreDim L hNf Λ H) (-r_sf) r_sf
          (fun x_f ↦ Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H a β W_bg Vc x_f)) :=
      (div_le_iff₀ hZ_pos).mp hbox_u
    have hCJ_nn : 0 ≤ (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
        Fintype.card Idx_in :=
      pow_nonneg (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)).le _
    have hm := mul_le_mul_of_nonneg_left hbox_mul hCJ_nn
    exact hm.trans_eq (mul_left_comm _ _ _)
  · -- At y_out ∉ E_out, both indicators vanish identically
    have h0_num : (fun y_in : Idx_in → G ↦ F_num (me_split.symm (y_in, y_out))) = fun _ ↦ 0 := by
      funext y_in; dsimp only [F_num]
      have hm : me_split.symm (y_in, y_out) ∉ E_cc :=
        fun h ↦ hyout ((hEcc_prod y_in y_out).mp h).2
      exact Set.indicator_of_notMem hm _
    have h0_den : (fun y_in : Idx_in → G ↦ F_den (me_split.symm (y_in, y_out))) = fun _ ↦ 0 := by
      funext y_in; dsimp only [F_den]
      have hm : me_split.symm (y_in, y_out) ∉ E_cc :=
        fun h ↦ hyout ((hEcc_prod y_in y_out).mp h).2
      exact Set.indicator_of_notMem hm _
    rw [h0_num, h0_den]
    simp only [MeasureTheory.integral_zero, mul_zero, le_refl]

lemma pairDeficit_le_two_dim_orp2b {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (g₁ g₂ : G) :
    pairDeficit R g₁ g₂ ≤ 2 * (d : ℝ) := by
  have h := (abs_le.mp (LatticeGaugeModel4D.abs_charPlaq_le_dim G R (g₁⁻¹ * g₂))).1
  unfold pairDeficit
  linarith only [h]

lemma quartic_lt_one_add_inv_pow_orp2b (r₀ Δ K_ratio : ℕ) (hK : 1 ≤ K_ratio) :
    ∃ M_layers : ℕ, 1 ≤ M_layers ∧
      (((2 * (r₀ + M_layers * Δ) + 1) ^ 4 : ℕ) : ℝ) <
        (1 + 1 / (K_ratio : ℝ)) ^ M_layers := by
  let δ : ℝ := 1 / (K_ratio : ℝ)
  have hK_pos : (0 : ℝ) < (K_ratio : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hδ_pos : 0 < δ := div_pos zero_lt_one hK_pos
  have hδ_gt : (-2 : ℝ) ≤ δ := by linarith only [hδ_pos]
  let C_lin : ℕ := 2 * r₀ + 1 + 10 * Δ
  have hC_pos : 0 < (C_lin : ℝ) := by dsimp [C_lin]; positivity
  let m_sub : ℕ := Nat.ceil ((C_lin : ℝ) ^ 4 / δ ^ 5) + 1
  have hm_ge1 : 1 ≤ m_sub := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m_sub : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm_ge1)
  refine ⟨5 * m_sub, by omega, ?_⟩
  have hceil : (C_lin : ℝ) ^ 4 / δ ^ 5 < (m_sub : ℝ) := by
    have h1 : (C_lin : ℝ) ^ 4 / δ ^ 5 ≤ (Nat.ceil ((C_lin : ℝ) ^ 4 / δ ^ 5) : ℝ) :=
      Nat.le_ceil _
    have h2 : (m_sub : ℝ) = (Nat.ceil ((C_lin : ℝ) ^ 4 / δ ^ 5) : ℝ) + 1 := by
      dsimp [m_sub]; push_cast; ring
    linarith only [h1, h2]
  have hC4_lt : (C_lin : ℝ) ^ 4 < δ ^ 5 * (m_sub : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ_pos 5)).mp hceil
    linarith only [h]
  have hlin_le : ((2 * (r₀ + (5 * m_sub) * Δ) + 1 : ℕ) : ℝ) ≤ (C_lin : ℝ) * (m_sub : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m_sub : ℝ) := by exact_mod_cast hm_ge1
    have hlhs : ((2 * (r₀ + (5 * m_sub) * Δ) + 1 : ℕ) : ℝ) =
        ((2 * r₀ + 1 : ℕ) : ℝ) + (10 * (Δ : ℝ)) * (m_sub : ℝ) := by push_cast; ring
    have hrhs : (C_lin : ℝ) * (m_sub : ℝ) =
        ((2 * r₀ + 1 : ℕ) : ℝ) * (m_sub : ℝ) + (10 * (Δ : ℝ)) * (m_sub : ℝ) := by
      dsimp [C_lin]; push_cast; ring
    have hmul1 : ((2 * r₀ + 1 : ℕ) : ℝ) ≤ ((2 * r₀ + 1 : ℕ) : ℝ) * (m_sub : ℝ) := by
      nlinarith only [hm1]
    linarith only [hlhs, hrhs, hmul1]
  have hbern : 1 + (m_sub : ℝ) * δ ≤ (1 + δ) ^ m_sub := by
    have hb := one_add_mul_le_pow hδ_gt m_sub
    linarith only [hb]
  calc (((2 * (r₀ + (5 * m_sub) * Δ) + 1) ^ 4 : ℕ) : ℝ)
      = ((2 * (r₀ + (5 * m_sub) * Δ) + 1 : ℕ) : ℝ) ^ 4 := by push_cast; rfl
    _ ≤ ((C_lin : ℝ) * (m_sub : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hlin_le 4
    _ = (C_lin : ℝ) ^ 4 * (m_sub : ℝ) ^ 4 := mul_pow _ _ 4
    _ < (δ ^ 5 * (m_sub : ℝ)) * (m_sub : ℝ) ^ 4 :=
        mul_lt_mul_of_pos_right hC4_lt (pow_pos hm_pos 4)
    _ = ((m_sub : ℝ) * δ) ^ 5 := by ring
    _ < (1 + (m_sub : ℝ) * δ) ^ 5 :=
        pow_lt_pow_left₀ (by linarith) (mul_pos hm_pos hδ_pos).le (by decide)
    _ ≤ ((1 + δ) ^ m_sub) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hbern 5
    _ = (1 + 1 / (K_ratio : ℝ)) ^ (5 * m_sub) := by
        dsimp [δ]; rw [← pow_mul, mul_comm]

lemma measurableSet_survivingCellBad_orp2b
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ)
    (H_del : Finset (Site4D Nc)) (Vc : Link4D Nc → G)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Φ : Y → (Link4D Nf → G)} (hΦ : Continuous Φ) (z : Site4D Nc) :
    MeasurableSet { y : Y | survivingCellBadEvent R hNf δ_f δ_w H_del Vc (Φ y) z } := by
  have hs_c : Continuous (charPlaq G R) := continuous_charPlaq G R
  let S_p : Set Y := ⋃ q ∈ survCellPlaqs hNf H_del z,
    { y : Y | δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (Φ y) q) }
  let S_w : Set Y := ⋃ μ ∈ (Finset.univ.filter fun μ : Fin 4 ↦ shiftSite4D z μ ∉ H_del),
    { y : Y | δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep (Φ y) (dblSite4D z) μ)⁻¹ * Vc (z, μ)) }
  have heq : { y : Y | survivingCellBadEvent R hNf δ_f δ_w H_del Vc (Φ y) z } = S_p ∪ S_w := by
    ext y
    simp only [survivingCellBadEvent, Set.mem_ofPred_eq, S_p, S_w, Set.mem_union, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  rw [heq]
  have hSp_m : MeasurableSet S_p :=
    MeasurableSet.biUnion (survCellPlaqs hNf H_del z).countable_toSet fun q _ ↦ by
      have hc : Continuous (fun y : Y ↦ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (Φ y) q)) :=
        continuous_const.sub (hs_c.comp ((continuous_plaquetteHolonomy4D G q).comp hΦ))
      exact measurableSet_le measurable_const hc.measurable
  have hSw_m : MeasurableSet S_w :=
    MeasurableSet.biUnion
      ((Finset.univ.filter fun μ : Fin 4 ↦ shiftSite4D z μ ∉ H_del).countable_toSet)
      fun μ _ ↦ by
        have hlts_c : Continuous (fun y : Y ↦ longTwoStep (Φ y) (dblSite4D z) μ) := by
          unfold longTwoStep
          exact Continuous.mul
            (f := fun y : Y ↦ Φ y (dblSite4D z, μ))
            (g := fun y : Y ↦ Φ y (shiftSite4D (dblSite4D z) μ, μ))
            ((continuous_apply (dblSite4D z, μ)).comp hΦ)
            ((continuous_apply (shiftSite4D (dblSite4D z) μ, μ)).comp hΦ)
        have hc : Continuous (fun y : Y ↦
            (d : ℝ) - charPlaq G R ((longTwoStep (Φ y) (dblSite4D z) μ)⁻¹ * Vc (z, μ))) :=
          continuous_const.sub (hs_c.comp
            (Continuous.mul (f := fun y : Y ↦ (longTwoStep (Φ y) (dblSite4D z) μ)⁻¹)
              (g := fun _ ↦ Vc (z, μ)) (continuous_inv.comp hlts_c) continuous_const))
        exact measurableSet_le measurable_const hc.measurable
  exact hSp_m.union hSw_m

lemma survivingCellBadEvent_congr_off_touch_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ)
    (H_tot : Finset (Site4D Nc)) (Vc : Link4D Nc → G)
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf H_tot e → U₁ e = U₂ e)
    {z : Site4D Nc} (hz : z ∉ H_tot) :
    survivingCellBadEvent R hNf δ_f δ_w H_tot Vc U₁ z ↔
      survivingCellBadEvent R hNf δ_f δ_w H_tot Vc U₂ z := by
  have hplaq : ∀ q ∈ survCellPlaqs hNf H_tot z,
      plaquetteHolonomy4D U₁ q = plaquetteHolonomy4D U₂ q := fun q hq ↦
    plaquetteHolonomy4D_congr_off_touch hNf H_tot hU (Finset.mem_filter.mp hq).2
  have hlts : ∀ μ : Fin 4, shiftSite4D z μ ∉ H_tot →
      longTwoStep U₁ (dblSite4D z) μ = longTwoStep U₂ (dblSite4D z) μ := fun μ hsh ↦ by
    have h0_blk : fineBlock4D hNf (dblSite4D (Nf := Nf) z) = z := by
      rw [← blockSite4D_zeroParity z, fineBlock4D_blockSite4D]
    have h1_blk : fineBlock4D hNf (shiftSite4D (dblSite4D (Nf := Nf) z) μ) = z := by
      rw [← blockSite4D_zeroParity z,
        shiftSite4D_blockSite4D_false_orp z (rfl : (fun _ : Fin 4 ↦ false) μ = false),
        fineBlock4D_blockSite4D]
    have h2_blk : fineBlock4D hNf
        (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ) = shiftSite4D z μ := by
      rw [shift2_dblSite4D_orp hNf z μ, ← blockSite4D_zeroParity (shiftSite4D z μ),
        fineBlock4D_blockSite4D]
    have he1 : U₁ (dblSite4D z, μ) = U₂ (dblSite4D z, μ) :=
      hU _ (fun h ↦ h.elim (fun h1 ↦ hz (h0_blk ▸ h1)) (fun h2 ↦ hz (h1_blk ▸ h2)))
    have he2 : U₁ (shiftSite4D (dblSite4D z) μ, μ) = U₂ (shiftSite4D (dblSite4D z) μ, μ) :=
      hU _ (fun h ↦ h.elim (fun h1 ↦ hz (h1_blk ▸ h1)) (fun h2 ↦ hsh (h2_blk ▸ h2)))
    unfold longTwoStep
    rw [he1, he2]
  unfold survivingCellBadEvent
  constructor
  · rintro (⟨q, hq, hdef⟩ | ⟨μ, hsh, hw⟩)
    · exact Or.inl ⟨q, hq, by rwa [← hplaq q hq]⟩
    · exact Or.inr ⟨μ, hsh, by rwa [← hlts μ hsh]⟩
  · rintro (⟨q, hq, hdef⟩ | ⟨μ, hsh, hw⟩)
    · exact Or.inl ⟨q, hq, by rwa [hplaq q hq]⟩
    · exact Or.inr ⟨μ, hsh, by rwa [hlts μ hsh]⟩

/-- Helper definition for punctured stopping-layer pocket induction. -/
def remToUnionHoleEquiv_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (H_del Q : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) :
    {i : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} //
        ¬ linkTouchesRegion hNf Q i.1.1} ≃
      {e : Subtype S_nt // ¬ touchHole hNf (H_del ∪ Q) S_nt e} where
  toFun j := ⟨j.1.1, fun h ↦ by
    rcases h with h1 | h2
    · exact (Finset.mem_union.mp h1).elim (fun hH ↦ j.1.2 (Or.inl hH)) (fun hQ ↦ j.2 (Or.inl hQ))
    · exact (Finset.mem_union.mp h2).elim (fun hH ↦ j.1.2 (Or.inr hH)) (fun hQ ↦ j.2 (Or.inr hQ))⟩
  invFun k := ⟨⟨k.1, fun h ↦ k.2 (h.elim
      (fun h1 ↦ Or.inl (Finset.mem_union_left _ h1))
      (fun h2 ↦ Or.inr (Finset.mem_union_left _ h2)))⟩,
    fun h ↦ k.2 (h.elim
      (fun h1 ↦ Or.inl (Finset.mem_union_right _ h1))
      (fun h2 ↦ Or.inr (Finset.mem_union_right _ h2)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_relTouchHole_le_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (H_del Q : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt] :
    Fintype.card {i : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} //
      linkTouchesRegion hNf Q i.1.1} ≤ 128 * Q.card := by
  let s_univ : Finset {i : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} //
      linkTouchesRegion hNf Q i.1.1} := Finset.univ
  have hmaps : ∀ j ∈ s_univ,
      j.1.1.1 ∈ Finset.univ.filter (fun e : Link4D Nf ↦ linkTouchesRegion hNf Q e) :=
    fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  have hinj : Set.InjOn
      (fun j : {i : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} //
        linkTouchesRegion hNf Q i.1.1} ↦ j.1.1.1) (↑s_univ) :=
    fun j₁ _ j₂ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
  calc Fintype.card {i : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} //
          linkTouchesRegion hNf Q i.1.1}
      = s_univ.card := (Finset.card_univ).symm
    _ ≤ (Finset.univ.filter fun e : Link4D Nf ↦ linkTouchesRegion hNf Q e).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ 128 * Q.card := card_linksTouchingRegion_le hNf Q

private lemma mem_plaqTouchesRegion_of_mem_plaqFourLinksFinset_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {p : Plaquette4D Nf} {e : Link4D Nf}
    (he : e ∈ plaqFourLinksFinset p) (hblk : fineBlock4D hNf e.1 ∈ Λ) :
    p ∈ plaqTouchesRegion hNf Λ := by
  unfold plaqFourLinksFinset at he
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl hblk
  · exact Or.inr (Or.inl hblk)
  · exact Or.inr (Or.inr (Or.inl hblk))
  · exact Or.inl hblk

private lemma mem_regActiveCoarseLinks_of_mem_coarseLinkReadsFinset_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {ℓ : Link4D Nc} {e : Link4D Nf}
    (he : e ∈ coarseLinkReadsFinset hNf ℓ) (hblk : fineBlock4D hNf e.1 ∈ Λ) :
    ℓ ∈ regActiveCoarseLinks Nc Λ := by
  obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, ?_⟩
  rcases h1 with h | h
  · exact Or.inl (h ▸ hblk)
  · exact Or.inr (h ▸ hblk)

/-- Helper definition for punctured stopping-layer pocket induction. -/
noncomputable def stoppingTriplesFinset_orp2b
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z_e : Site4D Nc) (H_del : Finset (Site4D Nc))
    (r₀ Δ_step M_layers K_ratio : ℕ) :
    Finset (ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc))) := by
  classical
  let B_top := concentricBlockBall4D z_e (r₀ + M_layers * Δ_step)
  exact ((Finset.range M_layers) ×ˢ (B_top.powerset ×ˢ B_top.powerset)).filter fun t ↦
    1 ≤ t.2.1.card ∧ Disjoint H_del t.2.1 ∧
    t.2.1 ⊆ concentricBlockBall4D z_e (r₀ + t.1 * Δ_step) ∧
    t.2.2 ⊆ concentricBlockBall4D z_e (r₀ + (t.1 + 1) * Δ_step) \ H_del ∧
    Disjoint t.2.1 t.2.2 ∧ K_ratio * t.2.2.card ≤ t.2.1.card

lemma stoppingTriplesFinset_card_le_orp2b
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z_e : Site4D Nc) (H_del : Finset (Site4D Nc))
    (r₀ Δ_step M_layers K_ratio : ℕ) :
    (stoppingTriplesFinset_orp2b z_e H_del r₀ Δ_step M_layers K_ratio).card ≤
      M_layers * 2 ^ (2 * (2 * (r₀ + M_layers * Δ_step) + 1) ^ 4) := by
  classical
  unfold stoppingTriplesFinset_orp2b
  let B_top := concentricBlockBall4D z_e (r₀ + M_layers * Δ_step)
  have hBtop : B_top.card ≤ (2 * (r₀ + M_layers * Δ_step) + 1) ^ 4 :=
    card_concentricBlockBall4D_le_orp2b z_e (r₀ + M_layers * Δ_step)
  have hpow : 2 ^ B_top.card * 2 ^ B_top.card ≤
      2 ^ (2 * (2 * (r₀ + M_layers * Δ_step) + 1) ^ 4) := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hBtop)
  calc (((Finset.range M_layers) ×ˢ (B_top.powerset ×ˢ B_top.powerset)).filter _).card
      ≤ ((Finset.range M_layers) ×ˢ (B_top.powerset ×ˢ B_top.powerset)).card :=
        Finset.card_filter_le _ _
    _ = M_layers * (2 ^ B_top.card * 2 ^ B_top.card) := by
        simp [Finset.card_product, Finset.card_powerset]
    _ ≤ M_layers * 2 ^ (2 * (2 * (r₀ + M_layers * Δ_step) + 1) ^ 4) :=
        Nat.mul_le_mul_left _ hpow

lemma mem_stoppingTriplesFinset_iff_orp2b
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z_e : Site4D Nc) (H_del : Finset (Site4D Nc))
    (r₀ Δ_step M_layers K_ratio : ℕ)
    (t : ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc))) :
    t ∈ stoppingTriplesFinset_orp2b z_e H_del r₀ Δ_step M_layers K_ratio ↔
      t.1 < M_layers ∧
      t.2.1 ⊆ concentricBlockBall4D z_e (r₀ + M_layers * Δ_step) ∧
      t.2.2 ⊆ concentricBlockBall4D z_e (r₀ + M_layers * Δ_step) ∧
      1 ≤ t.2.1.card ∧ Disjoint H_del t.2.1 ∧
      t.2.1 ⊆ concentricBlockBall4D z_e (r₀ + t.1 * Δ_step) ∧
      t.2.2 ⊆ concentricBlockBall4D z_e (r₀ + (t.1 + 1) * Δ_step) \ H_del ∧
      Disjoint t.2.1 t.2.2 ∧ K_ratio * t.2.2.card ≤ t.2.1.card := by
  classical
  unfold stoppingTriplesFinset_orp2b
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_powerset,
    and_assoc]

lemma continuous_relTouchFactor_orp2b
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (H_del Q : Finset (Site4D Nc)) (Vc : Link4D Nc → G) :
    Continuous (relTouchFactor G R hNf a β H_del Q Vc) := by
  unfold relTouchFactor
  exact Continuous.mul
    (f := fun U : Link4D Nf → G ↦ ∏ ℓ ∈ regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del,
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ))
    (g := fun U : Link4D Nf → G ↦
      Real.exp (-(β * ∑ p ∈ plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))))
    (continuous_finsetProd _ fun ℓ _ ↦
      continuous_stapledLinkKer_field G (continuous_charPlaq G R) a ℓ (Vc ℓ))
    ((Real.continuous_exp.comp continuous_neg).comp
      (Continuous.mul (f := fun _ ↦ β) (g := _)
        continuous_const (continuous_finsetSum _ fun p _ ↦
          continuous_const.sub ((continuous_charPlaq G R).comp
            (continuous_plaquetteHolonomy4D G p)))))

set_option maxHeartbeats 800000 in
-- Gluing cost expectation bound on the punctured remainder after removing H_tot = H_del ∪ Q
lemma triple_gluingCost_integral_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker r_sf r_ext_max T_c_max_0 c_gain η_loc C_eq C_bg : ℝ}
    (ha_pos : 0 < a_ker) (ha_le1 : a_ker ≤ 1)
    (hrsf_pos : 0 < r_sf)
    (hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hrext_pos : 0 < r_ext_max) (hcg_pos : 0 < c_gain) (hηloc_pos : 0 < η_loc)
    (hη_cg : η_loc ≤ c_gain / 6000000)
    {n_buf : ℕ}
    (hchart : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ H_d : Finset (Site4D Nc))
      (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
      {r_ext T_c β : ℝ},
      0 ≤ r_ext → r_ext ≤ r_ext_max →
      0 ≤ T_c → T_c ≤ T_c_max_0 → 1 ≤ β →
      (∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) →
      (∀ w : NonTreeLink4D Nc Nf,
        fineBlock4D hNf w.1.1 ∈ Λ → ¬ linkTouchesRegion hNf H_d w.1 →
          W_bg w = canonicalCoarseBg hNf Vc w) →
      (∀ w : NonTreeLink4D Nc Nf,
        fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ → ¬ linkTouchesRegion hNf H_d w.1 →
          frobNorm ((carrierOnto L (W_bg w)).1.1 -
            (carrierOnto L (canonicalCoarseBg hNf Vc w)).1.1) ≤ 2 * r_ext) →
      Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_d (a_ker * β) β W_bg Vc) ∧
      ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_d,
        concentricBlockBall4D (fineBlock4D hNf u.1.1.1) (n_buf + 3) \ H_d ⊆ Λ →
        boxProbExpect (freeHoleBlockFibreDim L hNf Λ H_d) (-r_sf) r_sf
            (freeHoleStapledChartNegLogDensity L hNf Λ H_d (a_ker * β) β W_bg Vc)
            (fun x_f ↦ pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc u.1)
              (liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
                (embedFreeHoleToGlobalVec L hNf Λ H_d x_f) u.1.1))) ≤
          C_eq * (1 + Real.log β) / β + C_bg * T_c + η_loc / 3)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z_e : Site4D Nc) (H_del Q B_sh : Finset (Site4D Nc))
    {rad_m R_ind K_ratio : ℕ}
    (hQ_rad : Q ⊆ concentricBlockBall4D z_e rad_m)
    (hrad_ind : rad_m + (n_buf + 6) ≤ R_ind - 1)
    (hRind_pos : 0 < R_ind)
    (hK_stop : K_ratio * B_sh.card ≤ Q.card)
    (hK_budget : 1200000 * (L.repDim : ℝ) * (((2 * (n_buf + 5) + 1) ^ 4 : ℕ) : ℝ) ≤
      (c_gain / 10) * (K_ratio : ℝ))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (hS_nt : ∀ e, S_nt e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hS_ball : ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈ concentricBlockBall4D z_e R_ind → S_nt e)
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    (htree_tg : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_tg t = 1)
    {T_c β : ℝ} (hTc_nn : 0 ≤ T_c) (hTc_le0 : T_c ≤ T_c_max_0)
    (hTc_cg : T_c ≤ c_gain / 15360) (hβ1 : 1 ≤ β)
    (hrate_loc : C_eq * (1 + Real.log β) / β + C_bg * T_c + η_loc / 3 ≤ η_loc)
    (hVc : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ concentricBlockBall4D z_e (R_ind + 1) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) :
    let H_tot := H_del ∪ Q
    let U_ref := canonicalCoarseRefField hNf Vc
    let c_tot := holeRestriction hNf H_tot S_nt U_ref
    let Λ_chart := (concentricBlockBall4D z_e (rad_m + n_buf + 4) \ H_tot) \
      regCollarBlocks Nc 2 B_sh
    let E_cc_tot := freeHoleChartAndCollarSet_orp2b L hNf Λ_chart H_tot S_nt Vc U_tg r_sf r_ext_max
    let μ_tot := Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} ↦ probHaar G
    let ψ_tot : ({e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} → G) → ℝ :=
      E_cc_tot.indicator fun y_tot ↦
        restFactor G L.carrier.rep hNf (a_ker * β) β H_tot Vc
          (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot))
    ∫ y_tot, ψ_tot y_tot *
        (2 * touchCost L.carrier.rep hNf (a_ker * β) β Q Vc
          (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot))) ∂μ_tot ≤
      ((4 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)) *
        ∫ y_tot, ψ_tot y_tot ∂μ_tot := by
  intro H_tot U_ref c_tot Λ_chart E_cc_tot μ_tot ψ_tot
  let d := L.repDim
  have hd_pos : 0 < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ_pos.le
  let W_sh_vol : ℕ := (2 * (n_buf + 5) + 1) ^ 4
  have hS_Λc : ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ_chart H_tot, S_nt u.1.1 := fun u ↦ by
    have hd : siteInfDist z_e (fineBlock4D hNf u.1.1.1) ≤ rad_m + n_buf + 4 :=
      (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset u.2.1))).2
    have hd_ind : siteInfDist z_e (fineBlock4D hNf u.1.1.1) ≤ R_ind := by omega
    exact hS_ball u.1.1 u.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_ind⟩)
  have hVc_Λc : ∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ_chart →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc ↦ by
    obtain ⟨_, w, hw, hdw⟩ := Finset.mem_filter.mp hPc
    rw [siteInfDist_symm] at hdw
    have h1 : siteInfDist z_e w ≤ rad_m + n_buf + 4 :=
      (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hw))).2
    have h2 : siteInfDist z_e P_c.1 ≤ R_ind + 1 :=
      (siteInfDist_triangle z_e w P_c.1).trans (by omega)
    exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hEcc_tot_m : MeasurableSet E_cc_tot :=
    measurableSet_freeHoleChartAndCollarSet_orp2b L hNf Λ_chart H_tot S_nt Vc U_tg
      r_ext_max hrsf_pos hrm_lt
  have hptot_c : Continuous (fun y_tot ↦ touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)) :=
    (continuous_touchPatch hNf H_tot S_nt U_tg).comp (continuous_const.prodMk continuous_id)
  have hψtot_int : Integrable ψ_tot μ_tot :=
    (integrable_of_continuous_pi G
      ((continuous_restFactor G L.carrier.rep hNf a β H_tot Vc).comp hptot_c)).indicator
      hEcc_tot_m
  have hItot_nn : 0 ≤ ∫ y_tot, ψ_tot y_tot ∂μ_tot :=
    integral_nonneg fun y_tot ↦ Set.indicator_nonneg
      (fun _ _ ↦ (restFactor_pos G L.carrier.rep hNf a β H_tot Vc _).le) y_tot
  have hVc_Q1 : ∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Q →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc ↦ by
    obtain ⟨_, w, hw, hdw⟩ := Finset.mem_filter.mp hPc
    rw [siteInfDist_symm] at hdw
    have h1 : siteInfDist z_e w ≤ rad_m := (Finset.mem_filter.mp (hQ_rad hw)).2
    have h2 : siteInfDist z_e P_c.1 ≤ R_ind + 1 :=
      (siteInfDist_triangle z_e w P_c.1).trans (by omega)
    exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have htc_ref : 4 * touchCost L.carrier.rep hNf a β Q Vc U_ref ≤
      (1 / 10 : ℝ) * c_gain * β * (Q.card : ℝ) := by
    have h1 := (canonicalCoarseRefField_stapledPath_and_plaq_orp L hNf Vc).2.2
      a β T_c Q hβ_pos.le hTc_nn hVc_Q1
    have h2 : 4 * ((384 * β * T_c) * (Q.card : ℝ)) ≤
        4 * ((384 * β * (c_gain / 15360)) * (Q.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hTc_cg (by positivity)) (Nat.cast_nonneg _))
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (h2.trans_eq (by ring))
  let Λ_sh := regCollarBlocks Nc (n_buf + 5) B_sh
  let Δ_tot : Link4D Nf → ({e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} → G) → ℝ :=
    fun e y_tot ↦ pairDeficit L.carrier.rep (U_ref e)
      (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot) e)
  have hΔ_int : ∀ e : Link4D Nf, Integrable (fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot) μ_tot :=
    fun e ↦ by
      have hΔ_c : Continuous (Δ_tot e) := by
        unfold Δ_tot pairDeficit
        exact continuous_const.sub ((continuous_charPlaq G L.carrier.rep).comp
          (Continuous.mul (f := fun _ ↦ (U_ref e)⁻¹) (g := _) continuous_const
            ((continuous_apply e).comp hptot_c)))
      have hmul_c := Continuous.mul
        (f := fun y_tot ↦ restFactor G L.carrier.rep hNf a β H_tot Vc
          (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))
        (g := Δ_tot e)
        ((continuous_restFactor G L.carrier.rep hNf a β H_tot Vc).comp hptot_c) hΔ_c
      have heq : (fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot) =
          E_cc_tot.indicator (fun y_tot ↦ restFactor G L.carrier.rep hNf a β H_tot Vc
            (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)) * Δ_tot e y_tot) := by
        funext y_tot; dsimp only [ψ_tot]
        by_cases hm : y_tot ∈ E_cc_tot
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
      rw [heq]; exact (integrable_of_continuous_pi G hmul_c).indicator hEcc_tot_m
  have hΔ_zero_or_split : ∀ {e : Link4D Nf}, readByRegion hNf Q e →
      (∀ y_tot, Δ_tot e y_tot ≤
        (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0) +
        (if fineBlock4D hNf e.1 ∉ Λ_sh then Δ_tot e y_tot else 0)) ∧
      (fineBlock4D hNf e.1 ∉ Λ_sh →
        ∫ y_tot, ψ_tot y_tot * Δ_tot e y_tot ∂μ_tot ≤
          η_loc * ∫ y_tot, ψ_tot y_tot ∂μ_tot) := by
    intro e hread
    refine ⟨fun y_tot ↦ ?_, fun hnot_sh ↦ ?_⟩
    · by_cases hsh : fineBlock4D hNf e.1 ∈ Λ_sh
      · rw [orp_ite_pos hsh, orp_ite_neg (not_not.mpr hsh), add_zero]
        exact pairDeficit_le_two_dim_orp2b L.carrier.rep _ _
      · rw [orp_ite_neg hsh, orp_ite_pos hsh, zero_add]
    · by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases htot : linkTouchesRegion hNf H_tot e
        · have he1_Q : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 1 Q :=
            (readByRegion_ends_mem_regCollarBlocks_one_orp2b hNf Q hread).1
          obtain ⟨_, wq, hwq, hdwq⟩ := Finset.mem_filter.mp he1_Q
          rw [siteInfDist_symm] at hdwq
          have hd_wq : siteInfDist z_e wq ≤ rad_m :=
            (Finset.mem_filter.mp (hQ_rad hwq)).2
          have hd_ind : siteInfDist z_e (fineBlock4D hNf e.1) ≤ R_ind :=
            (siteInfDist_triangle z_e wq _).trans (by omega)
          have hSe : S_nt e :=
            hS_ball e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_ind⟩)
          have h0 : ∀ y_tot, Δ_tot e y_tot = 0 := fun y_tot ↦ by
            have hth : touchHole hNf H_tot S_nt ⟨e, hSe⟩ := htot
            dsimp only [Δ_tot]; unfold touchPatch
            rw [patchLinks_of_pos S_nt _ U_tg hSe,
              glueSplit_of_pos (touchHole hNf H_tot S_nt) _ hth]
            exact pairDeficit_self L.carrier.rep _
          have heq0 : (fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot) = fun _ ↦ 0 :=
            funext fun y_tot ↦ by rw [h0 y_tot, mul_zero]
          rw [heq0, MeasureTheory.integral_zero]
          exact mul_nonneg hηloc_pos.le hItot_nn
        · have he1_Q : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 1 Q :=
            (readByRegion_ends_mem_regCollarBlocks_one_orp2b hNf Q hread).1
          obtain ⟨_, wq, hwq, hdwq⟩ := Finset.mem_filter.mp he1_Q
          rw [siteInfDist_symm] at hdwq
          have hd_wq : siteInfDist z_e wq ≤ rad_m :=
            (Finset.mem_filter.mp (hQ_rad hwq)).2
          have hd_e1 : siteInfDist z_e (fineBlock4D hNf e.1) ≤ rad_m + 1 :=
            (siteInfDist_triangle z_e wq _).trans (by omega)
          have hball_sub : concentricBlockBall4D (fineBlock4D hNf e.1) (n_buf + 3) \ H_tot ⊆
              Λ_chart := fun wb hwb ↦ by
            obtain ⟨hwb_b, hwb_notT⟩ := Finset.mem_sdiff.mp hwb
            have hd_wb : siteInfDist (fineBlock4D hNf e.1) wb ≤ n_buf + 3 :=
              (Finset.mem_filter.mp hwb_b).2
            have hd_ze_wb : siteInfDist z_e wb ≤ rad_m + n_buf + 4 :=
              (siteInfDist_triangle z_e (fineBlock4D hNf e.1) wb).trans (by omega)
            have hnot_col2 : wb ∉ regCollarBlocks Nc 2 B_sh := fun hc2 ↦ by
              obtain ⟨_, bs, hbs, hd_bs⟩ := Finset.mem_filter.mp hc2
              have hd_e_bs : siteInfDist (fineBlock4D hNf e.1) bs ≤ n_buf + 5 :=
                (siteInfDist_triangle (fineBlock4D hNf e.1) wb bs).trans (by omega)
              exact hnot_sh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bs, hbs, hd_e_bs⟩)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ wb, hd_ze_wb⟩, hwb_notT⟩, hnot_col2⟩
          have he_in_Λc : fineBlock4D hNf e.1 ∈ Λ_chart := hball_sub
            (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [siteInfDist_self]; omega⟩, fun hT ↦ htot (Or.inl hT)⟩)
          let u_e : FreeHoleNonTreeIn4D Nc Nf hNf Λ_chart H_tot := ⟨⟨e, hnt⟩, he_in_Λc, htot⟩
          obtain ⟨_, hint_e⟩ := integral_chartAndCollar_pairDeficit_le_orp2b L hrsf_pos hrm_lt
            hchart hNf Λ_chart H_tot S_nt hS_nt hS_Λc Vc U_tg htree_tg hrext_pos
            hTc_nn hTc_le0 hβ1 hVc_Λc u_e hball_sub
          have heq_l : (fun y_tot ↦ E_cc_tot.indicator
                (fun y' ↦ restFactor G L.carrier.rep hNf a β H_tot Vc
                  (touchPatch hNf H_tot S_nt U_tg (c_tot, y')) *
                  pairDeficit L.carrier.rep (U_ref u_e.1.1)
                    (touchPatch hNf H_tot S_nt U_tg (c_tot, y') u_e.1.1)) y_tot) =
              fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot := by
            funext y_tot; dsimp only [ψ_tot, Δ_tot, u_e]
            by_cases hm : y_tot ∈ E_cc_tot
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
          rw [← heq_l]
          exact hint_e.trans (mul_le_mul_of_nonneg_right hrate_loc hItot_nn)
      · have htr : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := Classical.not_not.mp hnt
        have hnotS : ¬ S_nt e := fun hs ↦ hS_nt e hs htr
        have h0 : ∀ y_tot, Δ_tot e y_tot = 0 := fun y_tot ↦ by
          dsimp only [Δ_tot, U_ref]; unfold touchPatch
          rw [patchLinks_of_neg S_nt _ U_tg hnotS, htree_tg e htr,
            canonicalCoarseRefField_tree_eq_one_orp hNf Vc htr, pairDeficit_self]
        have heq0 : (fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot) = fun _ ↦ 0 :=
          funext fun y_tot ↦ by rw [h0 y_tot, mul_zero]
        rw [heq0, MeasureTheory.integral_zero]
        exact mul_nonneg hηloc_pos.le hItot_nn
  have hsh_plaq : (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p,
        (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0)) ≤
      3072 * (d : ℝ) * (Λ_sh.card : ℝ) := by
    have hsub_p : ∀ p ∈ plaqTouchesRegion hNf Q,
        (∑ e ∈ plaqFourLinksFinset p,
          (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0)) ≤
        if p ∈ plaqTouchesRegion hNf Λ_sh then 8 * (d : ℝ) else 0 := fun p _ ↦ by
      by_cases hps : p ∈ plaqTouchesRegion hNf Λ_sh
      · rw [orp_ite_pos hps]
        calc (∑ e ∈ plaqFourLinksFinset p,
              (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0))
            ≤ ∑ _e ∈ plaqFourLinksFinset p, (2 * (d : ℝ)) :=
              Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; positivity]
          _ = ((plaqFourLinksFinset p).card : ℝ) * (2 * (d : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_plaqFourLinksFinset_le p) (by positivity)
          _ = 8 * (d : ℝ) := by ring
      · rw [orp_ite_neg hps, Finset.sum_eq_zero]
        intro e he
        have hnot : fineBlock4D hNf e.1 ∉ Λ_sh := fun h ↦
          hps (mem_plaqTouchesRegion_of_mem_plaqFourLinksFinset_orp2b hNf Λ_sh he h)
        exact orp_ite_neg hnot _ _
    calc (∑ p ∈ plaqTouchesRegion hNf Q, _)
        ≤ ∑ p ∈ plaqTouchesRegion hNf Q,
            (if p ∈ plaqTouchesRegion hNf Λ_sh then 8 * (d : ℝ) else 0) :=
          Finset.sum_le_sum hsub_p
      _ = ∑ p ∈ (plaqTouchesRegion hNf Q).filter (· ∈ plaqTouchesRegion hNf Λ_sh),
            (8 * (d : ℝ)) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _p ∈ plaqTouchesRegion hNf Λ_sh, (8 * (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ (Finset.mem_filter.mp hp).2) (fun _ _ _ ↦ by positivity)
      _ = ((plaqTouchesRegion hNf Λ_sh).card : ℝ) * (8 * (d : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (384 * (Λ_sh.card : ℝ)) * (8 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_plaqTouchesRegion_le hNf Λ_sh) (by positivity)
      _ = 3072 * (d : ℝ) * (Λ_sh.card : ℝ) := by ring
  have hsh_act : (∑ ℓ ∈ regActiveCoarseLinks Nc Q, ∑ e ∈ coarseLinkReadsFinset hNf ℓ,
        (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0)) ≤
      2048 * (d : ℝ) * (Λ_sh.card : ℝ) := by
    have hsub_a : ∀ ℓ ∈ regActiveCoarseLinks Nc Q,
        (∑ e ∈ coarseLinkReadsFinset hNf ℓ,
          (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0)) ≤
        if ℓ ∈ regActiveCoarseLinks Nc Λ_sh then 256 * (d : ℝ) else 0 := fun ℓ _ ↦ by
      by_cases hℓs : ℓ ∈ regActiveCoarseLinks Nc Λ_sh
      · rw [orp_ite_pos hℓs]
        calc (∑ e ∈ coarseLinkReadsFinset hNf ℓ,
              (if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0))
            ≤ ∑ _e ∈ coarseLinkReadsFinset hNf ℓ, (2 * (d : ℝ)) :=
              Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; positivity]
          _ = ((coarseLinkReadsFinset hNf ℓ).card : ℝ) * (2 * (d : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 128 * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_coarseLinkReadsFinset_le hNf ℓ) (by positivity)
          _ = 256 * (d : ℝ) := by ring
      · rw [orp_ite_neg hℓs, Finset.sum_eq_zero]
        intro e he
        have hnot : fineBlock4D hNf e.1 ∉ Λ_sh := fun h ↦
          hℓs (mem_regActiveCoarseLinks_of_mem_coarseLinkReadsFinset_orp2b hNf Λ_sh he h)
        exact orp_ite_neg hnot _ _
    calc (∑ ℓ ∈ regActiveCoarseLinks Nc Q, _)
        ≤ ∑ ℓ ∈ regActiveCoarseLinks Nc Q,
            (if ℓ ∈ regActiveCoarseLinks Nc Λ_sh then 256 * (d : ℝ) else 0) :=
          Finset.sum_le_sum hsub_a
      _ = ∑ ℓ ∈ (regActiveCoarseLinks Nc Q).filter (· ∈ regActiveCoarseLinks Nc Λ_sh),
            (256 * (d : ℝ)) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _ℓ ∈ regActiveCoarseLinks Nc Λ_sh, (256 * (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2) (fun _ _ _ ↦ by positivity)
      _ = ((regActiveCoarseLinks Nc Λ_sh).card : ℝ) * (256 * (d : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (Λ_sh.card : ℝ)) * (256 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_regActiveCoarseLinks_le Nc Λ_sh) (by positivity)
      _ = 2048 * (d : ℝ) * (Λ_sh.card : ℝ) := by ring
  have hsh_total : 4 * (16 * β * (3072 * (d : ℝ) * (Λ_sh.card : ℝ)) +
        112 * a * (2048 * (d : ℝ) * (Λ_sh.card : ℝ))) ≤
      (1 / 10 : ℝ) * c_gain * β * (Q.card : ℝ) := by
    have hΛsh_card : (Λ_sh.card : ℝ) ≤ (B_sh.card : ℝ) * (W_sh_vol : ℝ) := by
      exact_mod_cast card_regCollarBlocks_le_mul_orp2b (n_buf + 5) B_sh
    have hK_r : (K_ratio : ℝ) * (B_sh.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hK_stop
    have ha_β : a ≤ β := by
      dsimp [a]; exact (mul_le_mul_of_nonneg_right ha_le1 hβ_pos.le).trans_eq (one_mul β)
    have h1 : 4 * (16 * β * (3072 * (d : ℝ) * (Λ_sh.card : ℝ)) +
          112 * a * (2048 * (d : ℝ) * (Λ_sh.card : ℝ))) ≤
        1200000 * (d : ℝ) * β * (Λ_sh.card : ℝ) := by
      have hdL : 0 ≤ (d : ℝ) * (Λ_sh.card : ℝ) := mul_nonneg hd_pos.le (Nat.cast_nonneg _)
      have hbL : 0 ≤ β * ((d : ℝ) * (Λ_sh.card : ℝ)) := mul_nonneg hβ_pos.le hdL
      have hm : a * ((d : ℝ) * (Λ_sh.card : ℝ)) ≤ β * ((d : ℝ) * (Λ_sh.card : ℝ)) :=
        mul_le_mul_of_nonneg_right ha_β hdL
      have hlhs : 4 * (16 * β * (3072 * (d : ℝ) * (Λ_sh.card : ℝ)) +
            112 * a * (2048 * (d : ℝ) * (Λ_sh.card : ℝ))) =
          196608 * (β * ((d : ℝ) * (Λ_sh.card : ℝ))) +
            917504 * (a * ((d : ℝ) * (Λ_sh.card : ℝ))) := by ring
      have hrhs : 1200000 * (d : ℝ) * β * (Λ_sh.card : ℝ) =
          1200000 * (β * ((d : ℝ) * (Λ_sh.card : ℝ))) := by ring
      rw [hlhs, hrhs]; linarith only [hm, hbL]
    have h2 : 1200000 * (d : ℝ) * β * (Λ_sh.card : ℝ) ≤
        (1200000 * (d : ℝ) * (W_sh_vol : ℝ)) * (B_sh.card : ℝ) * β := by
      have hm := mul_le_mul_of_nonneg_left hΛsh_card
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1200000) hd_pos.le) hβ_pos.le)
      exact hm.trans_eq (by ring)
    have h3 : (1200000 * (d : ℝ) * (W_sh_vol : ℝ)) * (B_sh.card : ℝ) * β ≤
        ((c_gain / 10) * (K_ratio : ℝ)) * (B_sh.card : ℝ) * β :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_budget (Nat.cast_nonneg _)) hβ_pos.le
    have h4 : ((c_gain / 10) * (K_ratio : ℝ)) * (B_sh.card : ℝ) * β ≤
        (1 / 10 : ℝ) * c_gain * β * (Q.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hK_r
        (mul_nonneg (div_nonneg hcg_pos.le (by norm_num : (0 : ℝ) ≤ 10)) hβ_pos.le)
      calc ((c_gain / 10) * (K_ratio : ℝ)) * (B_sh.card : ℝ) * β
          = (c_gain / 10 * β) * ((K_ratio : ℝ) * (B_sh.card : ℝ)) := by ring
        _ ≤ (c_gain / 10 * β) * (Q.card : ℝ) := hm
        _ = (1 / 10 : ℝ) * c_gain * β * (Q.card : ℝ) := by ring
    exact h1.trans (h2.trans (h3.trans h4))
  let g_c2 : Link4D Nf → ({e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} → G) → ℝ :=
    fun e y_tot ↦ if fineBlock4D hNf e.1 ∉ Λ_sh then Δ_tot e y_tot else 0
  have hg_c2_int : ∀ e : Link4D Nf,
      Integrable (fun y_tot ↦ ψ_tot y_tot * g_c2 e y_tot) μ_tot := fun e ↦ by
    by_cases hns : fineBlock4D hNf e.1 ∉ Λ_sh
    · have heq : (fun y_tot ↦ ψ_tot y_tot * g_c2 e y_tot) =
          fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot := by
        funext y_tot; dsimp [g_c2]; rw [orp_ite_pos hns]
      rw [heq]; exact hΔ_int e
    · have heq : (fun y_tot ↦ ψ_tot y_tot * g_c2 e y_tot) = fun _ ↦ 0 := by
        funext y_tot; dsimp [g_c2]; rw [orp_ite_neg hns, mul_zero]
      rw [heq]; exact integrable_zero _ _ _
  have hg_c2_le : ∀ {e : Link4D Nf}, readByRegion hNf Q e →
      ∫ y_tot, ψ_tot y_tot * g_c2 e y_tot ∂μ_tot ≤
        η_loc * ∫ y_tot, ψ_tot y_tot ∂μ_tot := fun {e} hr ↦ by
    by_cases hns : fineBlock4D hNf e.1 ∉ Λ_sh
    · have heq : (fun y_tot ↦ ψ_tot y_tot * g_c2 e y_tot) =
          fun y_tot ↦ ψ_tot y_tot * Δ_tot e y_tot := by
        funext y_tot; dsimp [g_c2]; rw [orp_ite_pos hns]
      rw [heq]; exact (hΔ_zero_or_split hr).2 hns
    · have heq : (fun y_tot ↦ ψ_tot y_tot * g_c2 e y_tot) = fun _ ↦ 0 := by
        funext y_tot; dsimp [g_c2]; rw [orp_ite_neg hns, mul_zero]
      rw [heq, integral_zero]; exact mul_nonneg hηloc_pos.le hItot_nn
  have hP_c2 : ∫ y_tot, ψ_tot y_tot *
        (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot) ∂μ_tot ≤
      ((plaqTouchesRegion hNf Q).card : ℝ) *
        (4 * (η_loc * ∫ y_tot, ψ_tot y_tot ∂μ_tot)) :=
    integral_mul_doubleSum_le (plaqTouchesRegion hNf Q) plaqFourLinksFinset
      (mul_nonneg hηloc_pos.le hItot_nn) hg_c2_int
      (fun p _ ↦ by exact_mod_cast card_plaqFourLinksFinset_le p)
      (fun p hp e he ↦ hg_c2_le (readByRegion_of_mem_plaqFourLinks hNf Q hp he))
  have hA_c2 : ∫ y_tot, ψ_tot y_tot *
        (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
          ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot) ∂μ_tot ≤
      ((regActiveCoarseLinks Nc Q).card : ℝ) *
        (128 * (η_loc * ∫ y_tot, ψ_tot y_tot ∂μ_tot)) :=
    integral_mul_doubleSum_le (regActiveCoarseLinks Nc Q) (coarseLinkReadsFinset hNf)
      (mul_nonneg hηloc_pos.le hItot_nn) hg_c2_int
      (fun ℓ _ ↦ by exact_mod_cast card_coarseLinkReadsFinset_le hNf ℓ)
      (fun ℓ hℓ e he ↦ hg_c2_le (readByRegion_of_mem_coarseLinkReads hNf Q hℓ he))
  let C_det : ℝ := (2 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)
  let F_c2 : ({e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} → G) → ℝ := fun y_tot ↦
    4 * (16 * β * (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot) +
      112 * a * (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
        ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot))
  have hpt_cost : ∀ y_tot,
      ψ_tot y_tot * (2 * touchCost L.carrier.rep hNf a β Q Vc
        (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot))) ≤
      ψ_tot y_tot * C_det + ψ_tot y_tot * F_c2 y_tot := fun y_tot ↦ by
    have hψ_y : 0 ≤ ψ_tot y_tot := Set.indicator_nonneg
      (fun _ _ ↦ (restFactor_pos G L.carrier.rep hNf a β H_tot Vc _).le) y_tot
    have htw :=
      NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D.touchCost_le_of_termwise
        L.carrier.rep hNf ha_nn hβ_pos.le zero_lt_one (mul_one (1 : ℝ)) Q Vc
        (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)) U_ref
    set S_ΔP := ∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, Δ_tot e y_tot
    set S_ΔA := ∑ ℓ ∈ regActiveCoarseLinks Nc Q,
      ∑ e ∈ coarseLinkReadsFinset hNf ℓ, Δ_tot e y_tot
    set S_gP := ∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot
    set S_gA := ∑ ℓ ∈ regActiveCoarseLinks Nc Q,
      ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot
    change touchCost L.carrier.rep hNf a β Q Vc
        (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)) ≤
      (1 + 1) * touchCost L.carrier.rep hNf a β Q Vc U_ref +
        (1 + 1) * (16 * β * S_ΔP + 112 * a * S_ΔA) at htw
    have hP_sp : S_ΔP ≤ 3072 * (d : ℝ) * (Λ_sh.card : ℝ) + S_gP := by
      have h1 : S_ΔP ≤
          ∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p,
            ((if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0) + g_c2 e y_tot) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun e he ↦
          (hΔ_zero_or_split (readByRegion_of_mem_plaqFourLinks hNf Q hp he)).1 y_tot
      simp only [Finset.sum_add_distrib] at h1
      exact h1.trans (add_le_add hsh_plaq le_rfl)
    have hA_sp : S_ΔA ≤ 2048 * (d : ℝ) * (Λ_sh.card : ℝ) + S_gA := by
      have h1 : S_ΔA ≤
          ∑ ℓ ∈ regActiveCoarseLinks Nc Q, ∑ e ∈ coarseLinkReadsFinset hNf ℓ,
            ((if fineBlock4D hNf e.1 ∈ Λ_sh then 2 * (d : ℝ) else 0) + g_c2 e y_tot) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ Finset.sum_le_sum fun e he ↦
          (hΔ_zero_or_split (readByRegion_of_mem_coarseLinkReads hNf Q hℓ he)).1 y_tot
      simp only [Finset.sum_add_distrib] at h1
      exact h1.trans (add_le_add hsh_act le_rfl)
    have hmP := mul_le_mul_of_nonneg_left hP_sp
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hβ_pos.le)
    have hmA := mul_le_mul_of_nonneg_left hA_sp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 112) ha_nn)
    have h2tc : 2 * touchCost L.carrier.rep hNf a β Q Vc
          (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)) ≤
        C_det + F_c2 y_tot := by
      have hFc2_rw : F_c2 y_tot = 4 * (16 * β * S_gP + 112 * a * S_gA) := rfl
      rw [hFc2_rw]; dsimp only [C_det]
      have h11 : (1 + (1 : ℝ)) = 2 := by norm_num
      rw [h11] at htw
      linarith only [htw, hmP, hmA, htc_ref, hsh_total]
    exact (mul_le_mul_of_nonneg_left h2tc hψ_y).trans_eq (mul_add _ _ _)
  have hψP_int : Integrable (fun y_tot ↦ ψ_tot y_tot *
      (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot)) μ_tot := by
    have heq : (fun y_tot ↦ ψ_tot y_tot *
          (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot)) =
        fun y_tot ↦ ∑ p ∈ plaqTouchesRegion hNf Q,
          ∑ e ∈ plaqFourLinksFinset p, ψ_tot y_tot * g_c2 e y_tot := by
      funext y_tot; simp only [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun e _ ↦ hg_c2_int e
  have hψA_int : Integrable (fun y_tot ↦ ψ_tot y_tot *
      (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
        ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot)) μ_tot := by
    have heq : (fun y_tot ↦ ψ_tot y_tot *
          (∑ ℓ ∈ regActiveCoarseLinks Nc Q, ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot)) =
        fun y_tot ↦ ∑ ℓ ∈ regActiveCoarseLinks Nc Q,
          ∑ e ∈ coarseLinkReadsFinset hNf ℓ, ψ_tot y_tot * g_c2 e y_tot := by
      funext y_tot; simp only [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun e _ ↦ hg_c2_int e
  have hψFc2_eq : (fun y_tot ↦ ψ_tot y_tot * F_c2 y_tot) =
      fun y_tot ↦ (64 * β) * (ψ_tot y_tot *
          (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot)) +
        (448 * a) * (ψ_tot y_tot *
          (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
            ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot)) := by
    funext y_tot; dsimp only [F_c2]; ring
  have hψFc2_int : Integrable (fun y_tot ↦ ψ_tot y_tot * F_c2 y_tot) μ_tot := by
    rw [hψFc2_eq]
    exact (hψP_int.const_mul _).add (hψA_int.const_mul _)
  have hψw_int : Integrable (fun y_tot ↦ ψ_tot y_tot *
      (2 * touchCost L.carrier.rep hNf a β Q Vc
        (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))) μ_tot := by
    have hmul_c := Continuous.mul
      (f := fun y_tot ↦ restFactor G L.carrier.rep hNf a β H_tot Vc
        (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))
      (g := fun y_tot ↦ 2 * touchCost L.carrier.rep hNf a β Q Vc
        (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))
      ((continuous_restFactor G L.carrier.rep hNf a β H_tot Vc).comp hptot_c)
      (continuous_const.mul ((continuous_touchCost G L.carrier.rep hNf a β Q Vc).comp hptot_c))
    have heq : (fun y_tot ↦ ψ_tot y_tot *
          (2 * touchCost L.carrier.rep hNf a β Q Vc
            (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))) =
        E_cc_tot.indicator (fun y_tot ↦ restFactor G L.carrier.rep hNf a β H_tot Vc
            (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)) *
          (2 * touchCost L.carrier.rep hNf a β Q Vc
            (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))) := by
      funext y_tot; dsimp only [ψ_tot]
      by_cases hm : y_tot ∈ E_cc_tot
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
    rw [heq]; exact (integrable_of_continuous_pi G hmul_c).indicator hEcc_tot_m
  have hmono_c := integral_mono hψw_int
    (Integrable.add (hψtot_int.mul_const C_det) hψFc2_int) hpt_cost
  have hrw_add1 : ∫ y_tot, ((fun x ↦ ψ_tot x * C_det) + (fun x ↦ ψ_tot x * F_c2 x)) y_tot ∂μ_tot =
      C_det * ∫ y_tot, ψ_tot y_tot ∂μ_tot +
        ((64 * β) * ∫ y_tot, ψ_tot y_tot *
            (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot) ∂μ_tot +
          (448 * a) * ∫ y_tot, ψ_tot y_tot *
            (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
              ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot) ∂μ_tot) := by
    change ∫ y_tot, (ψ_tot y_tot * C_det + ψ_tot y_tot * F_c2 y_tot) ∂μ_tot = _
    rw [integral_add (hψtot_int.mul_const C_det) hψFc2_int, integral_mul_const, mul_comm _ C_det,
      hψFc2_eq, integral_add (hψP_int.const_mul _) (hψA_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hrw_add1] at hmono_c
  have hcardP : ((plaqTouchesRegion hNf Q).card : ℝ) ≤ 384 * (Q.card : ℝ) := by
    exact_mod_cast card_plaqTouchesRegion_le hNf Q
  have hcardA : ((regActiveCoarseLinks Nc Q).card : ℝ) ≤ 8 * (Q.card : ℝ) := by
    exact_mod_cast card_regActiveCoarseLinks_le Nc Q
  have ha_β : a ≤ β := by
    dsimp [a]; exact (mul_le_mul_of_nonneg_right ha_le1 hβ_pos.le).trans_eq (one_mul β)
  have hFc2_bd : (64 * β) * ∫ y_tot, ψ_tot y_tot *
          (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot) ∂μ_tot +
        (448 * a) * ∫ y_tot, ψ_tot y_tot *
          (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
            ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot) ∂μ_tot ≤
      ((2 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)) * ∫ y_tot, ψ_tot y_tot ∂μ_tot := by
    set I_tot := ∫ y_tot, ψ_tot y_tot ∂μ_tot
    have hp1 : (64 * β) * ∫ y_tot, ψ_tot y_tot *
          (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot) ∂μ_tot ≤
        98304 * β * (Q.card : ℝ) * η_loc * I_tot := by
      calc (64 * β) * ∫ y_tot, ψ_tot y_tot *
            (∑ p ∈ plaqTouchesRegion hNf Q, ∑ e ∈ plaqFourLinksFinset p, g_c2 e y_tot) ∂μ_tot
          ≤ (64 * β) * (((plaqTouchesRegion hNf Q).card : ℝ) * (4 * (η_loc * I_tot))) :=
            mul_le_mul_of_nonneg_left hP_c2 (by positivity)
        _ = ((plaqTouchesRegion hNf Q).card : ℝ) * (256 * β * η_loc * I_tot) := by ring
        _ ≤ (384 * (Q.card : ℝ)) * (256 * β * η_loc * I_tot) :=
            mul_le_mul_of_nonneg_right hcardP (by positivity)
        _ = 98304 * β * (Q.card : ℝ) * η_loc * I_tot := by ring
    have ha1 : (448 * a) * ∫ y_tot, ψ_tot y_tot *
          (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
            ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot) ∂μ_tot ≤
        458752 * β * (Q.card : ℝ) * η_loc * I_tot := by
      calc (448 * a) * ∫ y_tot, ψ_tot y_tot *
            (∑ ℓ ∈ regActiveCoarseLinks Nc Q,
              ∑ e ∈ coarseLinkReadsFinset hNf ℓ, g_c2 e y_tot) ∂μ_tot
          ≤ (448 * a) * (((regActiveCoarseLinks Nc Q).card : ℝ) * (128 * (η_loc * I_tot))) :=
            mul_le_mul_of_nonneg_left hA_c2 (by positivity)
        _ = ((regActiveCoarseLinks Nc Q).card : ℝ) * (57344 * a * η_loc * I_tot) := by ring
        _ ≤ (8 * (Q.card : ℝ)) * (57344 * a * η_loc * I_tot) :=
            mul_le_mul_of_nonneg_right hcardA (by positivity)
        _ = a * (458752 * (Q.card : ℝ) * η_loc * I_tot) := by ring
        _ ≤ β * (458752 * (Q.card : ℝ) * η_loc * I_tot) :=
            mul_le_mul_of_nonneg_right ha_β (by positivity)
        _ = 458752 * β * (Q.card : ℝ) * η_loc * I_tot := by ring
    have hsum_le : 98304 * β * (Q.card : ℝ) * η_loc * I_tot +
          458752 * β * (Q.card : ℝ) * η_loc * I_tot ≤
        ((2 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)) * I_tot := by
      calc 98304 * β * (Q.card : ℝ) * η_loc * I_tot +
            458752 * β * (Q.card : ℝ) * η_loc * I_tot
          = η_loc * (557056 * β * (Q.card : ℝ) * I_tot) := by ring
        _ ≤ (c_gain / 6000000) * (557056 * β * (Q.card : ℝ) * I_tot) :=
            mul_le_mul_of_nonneg_right hη_cg (by positivity)
        _ = (557056 / 6000000 : ℝ) * (c_gain * β * (Q.card : ℝ) * I_tot) := by ring
        _ ≤ (2 / 10 : ℝ) * (c_gain * β * (Q.card : ℝ) * I_tot) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((2 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)) * I_tot := by ring
    exact (add_le_add hp1 ha1).trans hsum_le
  have hcost_eq : C_det * ∫ y_tot, ψ_tot y_tot ∂μ_tot +
        ((2 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)) * ∫ y_tot, ψ_tot y_tot ∂μ_tot =
      ((4 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)) * ∫ y_tot, ψ_tot y_tot ∂μ_tot := by
    dsimp only [C_det]; ring
  exact hmono_c.trans ((add_le_add le_rfl hFc2_bd).trans_eq hcost_eq)

lemma stoppingTriple_rate_rem_le_orp2b
    {d M_net P_card A_card Q_card : ℕ}
    (hd_pos : 0 < d) (hMnet_pos : 0 < M_net) (hQ_ge1 : 1 ≤ Q_card)
    (hP : (P_card : ℝ) ≤ 384 * (Q_card : ℝ))
    (hA : (A_card : ℝ) ≤ 8 * (Q_card : ℝ))
    {a_ker β c_gain : ℝ}
    (ha_nn : 0 ≤ a_ker) (ha_le1 : a_ker ≤ 1)
    (hβ_pos : 0 < β) (hcg_pos : 0 < c_gain)
    (hpoly : ((Real.exp 1 * (4 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ 8 *
        ((M_net : ℝ) ^ (d * (d * 2))) ^ 128) *
        (1 + a_ker * β) ^ (8 * (d * (d * 2))) *
        Real.exp (-(c_gain / 2 * β)) ≤
      Real.exp (-((c_gain / 2) * β / 2))) :
    let a := a_ker * β
    let CK := Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))
    let m_gain := (Q_card : ℝ) * (c_gain * β) - ((8 * Q_card : ℕ) : ℝ) * Real.log CK
    let b_Q := 2 * ((16 * β * (P_card : ℝ) + 112 * a * (A_card : ℝ)) * (c_gain / 160000))
    let c_cost_Q := (4 / 10 : ℝ) * c_gain * β * (Q_card : ℝ)
    Real.exp (-m_gain + b_Q + c_cost_Q) /
        ((((M_net : ℝ) ^ (d * (d * 2)))⁻¹) ^ (128 * Q_card)) ≤
      Real.exp (-(c_gain * β / 4)) := by
  intro a CK m_gain b_Q c_cost_Q
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hM_pos_r : (0 : ℝ) < (M_net : ℝ) := Nat.cast_pos.mpr hMnet_pos
  have ha_pos_nn : 0 ≤ a := mul_nonneg ha_nn hβ_pos.le
  have hCK_pos : 0 < CK := by dsimp only [CK]; positivity
  have hbQ_le : b_Q ≤ (1 / 10 : ℝ) * (c_gain * β * (Q_card : ℝ)) := by
    have ha_β : a ≤ β :=
      (mul_le_mul_of_nonneg_right ha_le1 hβ_pos.le).trans_eq (one_mul β)
    have hp1 : 16 * β * (P_card : ℝ) ≤ 6144 * β * (Q_card : ℝ) :=
      (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (by ring)
    have ha1 : 112 * a * (A_card : ℝ) ≤ 896 * β * (Q_card : ℝ) := by
      calc 112 * a * (A_card : ℝ)
          ≤ 112 * a * (8 * (Q_card : ℝ)) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ = a * (896 * (Q_card : ℝ)) := by ring
        _ ≤ β * (896 * (Q_card : ℝ)) := mul_le_mul_of_nonneg_right ha_β (by positivity)
        _ = 896 * β * (Q_card : ℝ) := by ring
    calc b_Q
        = 2 * ((16 * β * (P_card : ℝ) + 112 * a * (A_card : ℝ)) * (c_gain / 160000)) := rfl
      _ ≤ 2 * ((6144 * β * (Q_card : ℝ) + 896 * β * (Q_card : ℝ)) * (c_gain / 160000)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (add_le_add hp1 ha1) (by positivity)) (by norm_num)
      _ = (14080 / 160000 : ℝ) * (c_gain * β * (Q_card : ℝ)) := by ring
      _ ≤ (1 / 10 : ℝ) * (c_gain * β * (Q_card : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hQ_pos : (0 : ℝ) < (Q_card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hQ_ge1)
  have hdiv_eq : Real.exp (-m_gain + b_Q + c_cost_Q) /
        ((((M_net : ℝ) ^ (d * (d * 2)))⁻¹) ^ (128 * Q_card)) =
      (CK ^ 8 * ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 *
        Real.exp ((-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) /
          (Q_card : ℝ))) ^ Q_card := by
    have hinv_inv : ((((M_net : ℝ) ^ (d * (d * 2)))⁻¹) ^ (128 * Q_card))⁻¹ =
        (((M_net : ℝ) ^ (d * (d * 2))) ^ 128) ^ Q_card := by
      rw [inv_pow, inv_inv, pow_mul]
    have hck_pow : (CK ^ 8) ^ Q_card =
        Real.exp (((8 * Q_card : ℕ) : ℝ) * Real.log CK) := by
      calc (CK ^ 8) ^ Q_card
          = (Real.exp (Real.log CK)) ^ (8 * Q_card) := by
            rw [← pow_mul, Real.exp_log hCK_pos]
        _ = Real.exp (((8 * Q_card : ℕ) : ℝ) * Real.log CK) := (Real.exp_nat_mul _ _).symm
    rw [div_eq_mul_inv, hinv_inv, mul_pow, mul_pow, hck_pow, ← Real.exp_nat_mul]
    have hmulQ : (Q_card : ℝ) *
        ((-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) / (Q_card : ℝ)) =
        -m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q :=
      mul_div_cancel₀ _ hQ_pos.ne'
    rw [hmulQ]
    have hexp_split : Real.exp (-m_gain + b_Q + c_cost_Q) =
        Real.exp (((8 * Q_card : ℕ) : ℝ) * Real.log CK) *
          Real.exp (-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]; ring
  have hexp_arg : (-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) /
        (Q_card : ℝ) ≤ -(c_gain / 2 * β) := by
    rw [div_le_iff₀ hQ_pos]
    have hlhs : -m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q =
        b_Q - (6 / 10 : ℝ) * (c_gain * β * (Q_card : ℝ)) := by
      dsimp only [m_gain, c_cost_Q]; ring
    have hrhs : -(c_gain / 2 * β) * (Q_card : ℝ) =
        -(1 / 2 : ℝ) * (c_gain * β * (Q_card : ℝ)) := by ring
    have hcbQ : 0 ≤ c_gain * β * (Q_card : ℝ) := by positivity
    rw [hlhs, hrhs]
    linarith only [hbQ_le, hcbQ]
  have hbase_le : CK ^ 8 * ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 *
        Real.exp ((-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) /
          (Q_card : ℝ)) ≤
      Real.exp (-(c_gain * β / 4)) := by
    let K_pre_rem : ℝ := (Real.exp 1 * (4 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ 8 *
      ((M_net : ℝ) ^ (d * (d * 2))) ^ 128
    have hCK8 : CK ^ 8 * ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 =
        K_pre_rem * (1 + a_ker * β) ^ (8 * (d * (d * 2))) := by
      dsimp only [CK, K_pre_rem, a]
      rw [mul_pow (4 * (d : ℝ) ^ 3) (1 + a_ker * β) (d * (d * 2)),
        mul_pow (Real.exp 1) _ 8, mul_pow ((4 * (d : ℝ) ^ 3) ^ _) _ 8, ← pow_mul]
      ring
    calc CK ^ 8 * ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 *
          Real.exp ((-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) /
            (Q_card : ℝ))
        ≤ K_pre_rem * (1 + a_ker * β) ^ (8 * (d * (d * 2))) *
            Real.exp (-(c_gain / 2 * β)) := by
          rw [hCK8]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
      _ ≤ Real.exp (-((c_gain / 2) * β / 2)) := hpoly
      _ = Real.exp (-(c_gain * β / 4)) := by congr 1; ring
  have hexp_le1 : Real.exp (-(c_gain * β / 4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_pos hcg_pos hβ_pos; linarith only [this])
  rw [hdiv_eq]
  calc (CK ^ 8 * ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 *
        Real.exp ((-m_gain - ((8 * Q_card : ℕ) : ℝ) * Real.log CK + b_Q + c_cost_Q) /
          (Q_card : ℝ))) ^ Q_card
      ≤ (Real.exp (-(c_gain * β / 4))) ^ Q_card :=
        pow_le_pow_left₀ (by positivity) hbase_le Q_card
    _ ≤ (Real.exp (-(c_gain * β / 4))) ^ 1 :=
        pow_le_pow_of_le_one (Real.exp_pos _).le hexp_le1 hQ_ge1
    _ = Real.exp (-(c_gain * β / 4)) := pow_one _

/-- Helper definition for punctured stopping-layer pocket induction. -/
def stoppingTripleEvent_orp2b
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (rep : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z_e : Site4D Nc) (H_del : Finset (Site4D Nc))
    (r₀ Δ_step : ℕ)
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    (t : ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc))) :
    Set ({e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} → G) :=
  let c_H := holeRestriction hNf H_del S_nt (canonicalCoarseRefField hNf Vc)
  { y |
    (∀ z ∈ t.2.1,
      survivingCellBadEvent rep hNf δ_f δ_w H_del Vc
        (touchPatch hNf H_del S_nt U_tg (c_H, y)) z) ∧
    (∀ z ∈ (concentricBlockBall4D z_e (r₀ + (t.1 + 1) * Δ_step) \ (H_del ∪ t.2.1)) \ t.2.2,
      ¬ survivingCellBadEvent rep hNf δ_f δ_w H_del Vc
        (touchPatch hNf H_del S_nt U_tg (c_H, y)) z) }

lemma measurableSet_stoppingTripleEvent_orp2b
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (rep : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z_e : Site4D Nc) (H_del : Finset (Site4D Nc))
    (r₀ Δ_step : ℕ)
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    (t : ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc))) :
    MeasurableSet
      (stoppingTripleEvent_orp2b rep hNf δ_f δ_w z_e H_del r₀ Δ_step S_nt Vc U_tg t) := by
  let c_H := holeRestriction hNf H_del S_nt (canonicalCoarseRefField hNf Vc)
  have hUy_c : Continuous
      (fun y : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} → G ↦
        touchPatch hNf H_del S_nt U_tg (c_H, y)) :=
    (continuous_touchPatch hNf H_del S_nt U_tg).comp (continuous_const.prodMk continuous_id)
  have heq : stoppingTripleEvent_orp2b rep hNf δ_f δ_w z_e H_del r₀ Δ_step S_nt Vc U_tg t =
      (⋂ z ∈ t.2.1,
        { y | survivingCellBadEvent rep hNf δ_f δ_w H_del Vc
          (touchPatch hNf H_del S_nt U_tg (c_H, y)) z }) ∩
      (⋂ z ∈ (concentricBlockBall4D z_e (r₀ + (t.1 + 1) * Δ_step) \ (H_del ∪ t.2.1)) \ t.2.2,
        ({ y | survivingCellBadEvent rep hNf δ_f δ_w H_del Vc
          (touchPatch hNf H_del S_nt U_tg (c_H, y)) z })ᶜ) := by
    ext y
    simp only [stoppingTripleEvent_orp2b, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    rfl
  rw [heq]
  exact (MeasurableSet.biInter t.2.1.countable_toSet fun z _ ↦
      measurableSet_survivingCellBad_orp2b G rep hNf δ_f δ_w H_del Vc hUy_c z).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun z _ ↦
      (measurableSet_survivingCellBad_orp2b G rep hNf δ_f δ_w H_del Vc hUy_c z).compl)

end

end Aperanton.PuncturedRegionStoppingTripleBound4D
