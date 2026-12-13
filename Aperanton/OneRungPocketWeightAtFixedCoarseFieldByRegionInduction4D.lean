/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionalChartIntegralAtFixedExterior4D
import Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
import Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
import Aperanton.PuncturedRegionStoppingTripleBound4D

/-!
# One-Rung Pocket Weight at a Fixed Coarse Field by Punctured-Region Induction in 4D

## What this file proves

* Section 1 (ORP2b):
  `deletedRegion_connectedBadPocket_induction_le`.
  Proves a bounded-radius stopping-layer relative pocket-removal induction across the punctured
  remainder class, bounding the remainder-weighted per-link pair-deficit mean across arbitrary
  deleted block sets with zero hypotheses on the weight.
* Section 2 (ORP3):
  `pocketPerLinkMeanDistanceAtSizeHyp_holds` and `oneRung_connectedBadPocket_le`.
  Proves Part (c) of the rung theorem with zero hypotheses on Wilson's weight: discharges the
  one-size per-link mean-distance predicate on the non-tree sub-slice around the covariant
  canonical reference field and lifts the exponential connected-bad-pocket bound to every wide
  decidable fine-link slice and every exterior configuration.

## Domain of the theorems

All exported theorems hold for every compact connected simple Lie group across doubled
four-dimensional periodic tori, arbitrary coarse block regions, arbitrary deleted block sets, and
arbitrary wide decidable fine-link slices.
GRADE AT ENTRY (2026-12-09, the desk; root 1006; the text read has the digest
692704382 99889). THE MODULE CARRIES THE EXIT OF TASK A2 OF THE PLAN OF THE SEVEN STATEMENTS:
PART (c) OF THE RUNG TOOL WITH NO HYPOTHESIS ON THE WEIGHT, ON THE CUBIC DOUBLED TORI.

WHAT IT BINDS. The one-rung conditional mean stepSetCondExpect of a slice of fine links, the
section existsConnectedBadPocketSection of the bad cells cellBadStepEvent, the named
statement PocketPerLinkMeanDistanceAtSizeHyp of root 957 with its consumer (part (c) from the
pockets of one size), the rest factor restFactor and the rest density restDensity of a set of
deleted cells, the touch patch touchPatch, the canonical reference field
canonicalCoarseRefField and the covariant tree reference field covTreeRefField, and the two
modules before it (roots 1001 and 1005: the removal bed, the factorization, the gain per bad
cell, the mean on the chart of a free hole, the cost and the rate of a stopping triple).

WHAT IT PROVES.
(1) ORP2 (deletedRegion_connectedBadPocket_induction_le, under 1,200,000 heartbeats): THE
    MEAN OF THE PAIR DEFICIT UNDER THE REST FACTOR OF ANY DELETED SET. For
    0 < a_ker <= 1 / (10^17 d^2) there are thresholds delta_f,
    delta_w and a gain c_gain with 0 < delta_f, 256 delta_f < delta_w, 0 < c_gain and
    min(beta delta_f, a_ker beta (delta_w / 2 - 128 delta_f)) = c_gain beta, such that for
    every eta_target > 0 there are a radius R_ind, a cap T_c_max and beta_0 >= 1 with: on
    every doubled torus, for every deleted set H_del of coarse cells, every slice of non-tree
    links that holds the ball of radius R_ind around a non-tree link e_0 that does not touch
    H_del, every coarse field with plaquette deficits at most T_c <= T_c_max on the ball of
    radius R_ind + 1, every tree-gauge outside and every beta >= beta_0: the integral of the
    rest factor of H_del times the pair deficit at e_0 from the canonical reference field is
    at most eta_target times the integral of the rest factor. The thresholds are read in the
    proof: delta_f = r_good^2 / 20000 with r_good the radius of root 1005's chart-and-collar
    event, delta_w = 300 delta_f, c_gain = min(delta_f, a_ker (delta_w / 2 - 128 delta_f)).
(2) ORP3 (pocketPerLinkMeanDistanceAtSizeHyp_holds): ROOT 957'S NAMED STATEMENT HOLDS AT
    EVERY SIZE. With the same thresholds, for every eta_target > 0 there are D_0, T_c_max
    and beta_0 with: on every doubled torus, every K, every seed set, every k >= 1, every
    slice S that holds the non-tree links of the collar of radius 2 (k - 1) K + K + D_0 of
    the seed, every coarse field with plaquette deficits at most T_c <= T_c_max on the
    collar of radius 2 (k - 1) K + K + D_0 + 4, every beta >= beta_0 and every outside U:
    PocketPerLinkMeanDistanceAtSizeHyp holds on the non-tree part of S with
    t_0 = 384 beta T_c and eta_target.
(3) PART (c) (oneRung_connectedBadPocket_le): for 0 < a_ker <= 1 / (10^17 d^2) and every K
    there are D_0 > 0, delta_f > 0, delta_w > 256 delta_f, c_gain > 0, T_c_max > 0 and
    beta_c >= 1 with: on every cubic doubled torus, every seed set, every k >= 1, every
    decidable slice S that holds the non-tree links of the collar of radius
    2 (k - 1) K + K + D_0 of the seed, every coarse field with plaquette deficits at most
    T_c <= T_c_max on the collar of radius 2 (k - 1) K + K + D_0 + 4, every beta >= beta_c
    and every outside U, there is q_0 > 0 with 2 q_0 <= exp(-c_gain beta / 4) and
    (2 K + 1)^8 (2 q_0) < 1 such that the one-rung conditional weight of a K-connected
    pocket of at least k bad cells that meets the seed is at most
    #seed ((2 K + 1)^8 (2 q_0))^k. The weight is Wilson's with the stapled kernel of
    sharpness a_ker beta; no statement about it is assumed.

HOW IT MEETS THE OTHER ROOTS. It is the third of the three modules into which the other
session split Task A2. Root 957 holds part (c) FROM its named statement at one size; (2)
proves that statement, so (3) is the plan's part (c) as typed in its section 3: the
conclusion of root 957's theorem, at every coarse field with small plaquettes near the
seed, every decidable slice, every outside, beta >= beta_c, no hypothesis on the weight.
The form on file: the statement (3) is typed on the cubic doubled tori cube4 M_c, the coarse
plaquettes are asked small on a collar four cells wider than the slice's, and the slice
holds the non-tree links of its collar; (2) is typed on every doubled torus and (3) follows
from it and root 957 by lines that do not read the torus. Of the four parts of the rung
tool, part (c) is in final form with this entry: R2 reads 1 of 4. The count read from root
961 stays seven (S3 waits on parts (a), (b), (c)).

ITS STRENGTH. No statement takes a named hypothesis. (3) carries two hypotheses that its
proof does not read (the size of the torus against the collar, and a cap of T_c against the
logarithm radius of the carrier): the statement holds without them. The thresholds, D_0,
T_c_max and beta_c are outputs of the theorem; they do not read the torus, the slice, the
seed or k (beta_c reads K). READ AT THE DESK AT ENTRY: the three statements are read in full
and the proofs of (2) and (3) to their ends; the proof of (1) at its witnesses and at its
skeleton: a good event near the link (no bad cell there, where the chart mean of root 1001
applies), the cover of its complement by the stopping triples of root 1005 (each at most
exp(-c_gain beta / 4) by the cost and the rate of a triple and the removal inequality), and
the number of the triples, which does not read the torus; the 5 private declarations at
their names. AT THE WITNESSES: the thresholds are
small (a fixed fraction of the square of the chart radius), so the bad event is the event
of a deficit above a small threshold and the statement is not empty.

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group; a_ker in
(0, 1 / (10^17 d^2)]; (1) and (2) on every doubled four-dimensional torus, (3) on the cubic
ones; every seed set, every K, every k >= 1.

THE CONTROL ON FILE compares the module's bound with the same bound at q_0 = 0, the
thresholds left to the claim: the claim as typed is met when the thresholds are taken above
every deficit (the bad event is then empty), and the record shows the type mismatch between
the two statements. The desk's control with a false claim is run against the library after
this entry and is recorded in the proof line. The probe (the gauge move at one fine site on
SU(2); part (c) on SU(2) at the flat coarse field, k = 1) takes instances of the module's
statements. The probe's first run (the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D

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
open Aperanton.PuncturedRegionStoppingTripleBound4D

noncomputable section

set_option maxHeartbeats 800000 in
-- Per-triple removal inequality bound hoisted out of deletedRegion_connectedBadPocket_induction_le
private lemma piSubtype_scaled_removal_integral_le_orp2b
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Idx : Type*} [Fintype Idx] (P_Q : Idx → Prop) [DecidablePred P_Q]
    {ρ : (Idx → G) → ℝ} (hρ_int : Integrable ρ (Measure.pi fun _ : Idx ↦ probHaar G))
    (hρ_nn : ∀ y, 0 ≤ ρ y)
    {E_tr : Set (Idx → G)} (hEtr_m : MeasurableSet E_tr)
    {φ : (({i : Idx // P_Q i} → G) × ({i : Idx // ¬ P_Q i} → G)) → ℝ}
    {ψ : ({i : Idx // ¬ P_Q i} → G) → ℝ}
    {w_fn : (({i : Idx // P_Q i} → G) × ({i : Idx // ¬ P_Q i} → G)) → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w_fn)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y_rem, 0 ≤ ψ y_rem)
    {Bφ Bψ Bw : ℝ}
    (hBφ : ∀ z, ‖φ z‖ ≤ Bφ) (hBψ : ∀ y_rem, ψ y_rem ≤ Bψ) (hBw : ∀ z, ‖w_fn z‖ ≤ Bw)
    (hBψ_nn : 0 ≤ Bψ)
    {m_gain b_Q c_cost_Q m_mass C_expQ rate_rem : ℝ}
    (hmass_pos : 0 < m_mass) (hCexp_pos : 0 < C_expQ)
    {N_ball : Set ({i : Idx // P_Q i} → G)} (hNball_m : MeasurableSet N_ball)
    (hmass_ge : m_mass ≤ (Measure.pi fun _ : {i : Idx // P_Q i} ↦ probHaar G).real N_ball)
    (hgain : ∀ z ∈ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx ↦ G) P_Q).symm ⁻¹' E_tr,
      φ z ≤ Real.exp (-m_gain))
    (hfill : ∀ x ∈ N_ball, ∀ y_rem, Real.exp (-(b_Q + w_fn (x, y_rem))) ≤ φ (x, y_rem))
    (hcost : ∀ x_nb ∈ N_ball,
      ∫ y_rem, ψ y_rem * w_fn (x_nb, y_rem)
          ∂(Measure.pi fun _ : {i : Idx // ¬ P_Q i} ↦ probHaar G) ≤
        c_cost_Q *
          ∫ y_rem, ψ y_rem ∂(Measure.pi fun _ : {i : Idx // ¬ P_Q i} ↦ probHaar G))
    (hlhs_eq : ∀ y : Idx → G,
      E_tr.indicator ρ y =
        C_expQ *
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx ↦ G) P_Q).symm ⁻¹' E_tr).indicator
            (fun z ↦ φ z * ψ z.2)
            (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx ↦ G) P_Q y))
    (hrhs_le : ∀ y : Idx → G,
      C_expQ *
        (φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx ↦ G) P_Q y) *
          ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx ↦ G) P_Q y).2) ≤ ρ y)
    (hrate_rem : Real.exp (-m_gain + b_Q + c_cost_Q) / m_mass ≤ rate_rem) :
    ∫ y, E_tr.indicator ρ y ∂(Measure.pi fun _ : Idx ↦ probHaar G) ≤
      rate_rem * ∫ y, ρ y ∂(Measure.pi fun _ : Idx ↦ probHaar G) := by
  let μ_H := Measure.pi fun _ : Idx ↦ probHaar G
  let me_PQ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx ↦ G) P_Q
  let E_split := me_PQ.symm ⁻¹' E_tr
  have hEsplit_m : MeasurableSet E_split := hEtr_m.preimage me_PQ.symm.measurable
  have hrem := removal_inequality_pi (probHaar G) P_Q
    hφ_m hψ_m hw_m hφ_nn hψ_nn
    (fun z ↦ (Real.le_norm_self _).trans (hBφ z))
    hBψ hBw hEsplit_m hgain hNball_m hfill hcost
  have hrem_scaled :
      m_mass * ∫ y, E_tr.indicator ρ y ∂μ_H ≤
        Real.exp (-m_gain + b_Q + c_cost_Q) * ∫ y, ρ y ∂μ_H := by
    have hint_lhs : ∫ y, E_tr.indicator ρ y ∂μ_H =
        C_expQ * ∫ y, E_split.indicator (fun z ↦ φ z * ψ z.2) (me_PQ y) ∂μ_H :=
      (integral_congr_ae (Filter.Eventually.of_forall hlhs_eq)).trans
        (integral_const_mul C_expQ _)
    have hφψ_int : Integrable (fun y ↦ C_expQ * (φ (me_PQ y) * ψ (me_PQ y).2)) μ_H := by
      have h1 : Integrable (fun z ↦ φ z * ψ z.2)
          ((Measure.pi fun _ : {i : Idx // P_Q i} ↦ probHaar G).prod
            (Measure.pi fun _ : {i : Idx // ¬ P_Q i} ↦ probHaar G)) := by
        have hm : Measurable (fun z : ({i : Idx // P_Q i} → G) ×
            ({i : Idx // ¬ P_Q i} → G) ↦ φ z * ψ z.2) :=
          hφ_m.mul (hψ_m.comp measurable_snd)
        refine Integrable.of_bound hm.aestronglyMeasurable (|Bφ| * Bψ)
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn z), abs_of_nonneg (hψ_nn z.2)]
        have hb1 : φ z ≤ |Bφ| := (Real.le_norm_self _).trans
          ((hBφ z).trans (le_abs_self _))
        exact mul_le_mul hb1 (hBψ z.2) (hψ_nn z.2) (abs_nonneg _)
      have hmp_PQ := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Idx ↦ probHaar G) P_Q
      exact (hmp_PQ.integrable_comp_of_integrable h1).const_mul C_expQ
    have hint_rhs : C_expQ * ∫ y, φ (me_PQ y) * ψ (me_PQ y).2 ∂μ_H ≤ ∫ y, ρ y ∂μ_H := by
      rw [← integral_const_mul]
      exact integral_mono hφψ_int hρ_int hrhs_le
    have hnn_int : 0 ≤ ∫ y, E_split.indicator (fun z ↦ φ z * ψ z.2) (me_PQ y) ∂μ_H :=
      integral_nonneg fun y ↦ Set.indicator_nonneg
        (fun z _ ↦ mul_nonneg (hφ_nn z) (hψ_nn z.2)) (me_PQ y)
    have hBψ_keep := hBψ_nn
    rw [hint_lhs]
    calc m_mass * (C_expQ * ∫ y, E_split.indicator (fun z ↦ φ z * ψ z.2) (me_PQ y) ∂μ_H)
        = C_expQ * (m_mass * ∫ y, E_split.indicator (fun z ↦ φ z * ψ z.2) (me_PQ y) ∂μ_H) :=
          mul_left_comm _ _ _
      _ ≤ C_expQ * ((Measure.pi fun _ : {i : Idx // P_Q i} ↦ probHaar G).real N_ball *
            ∫ y, E_split.indicator (fun z ↦ φ z * ψ z.2) (me_PQ y) ∂μ_H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass_ge hnn_int) hCexp_pos.le
      _ ≤ C_expQ * (Real.exp (-m_gain + b_Q + c_cost_Q) *
            ∫ y, φ (me_PQ y) * ψ (me_PQ y).2 ∂μ_H) :=
          mul_le_mul_of_nonneg_left hrem hCexp_pos.le
      _ = Real.exp (-m_gain + b_Q + c_cost_Q) *
            (C_expQ * ∫ y, φ (me_PQ y) * ψ (me_PQ y).2 ∂μ_H) :=
          mul_left_comm _ _ _
      _ ≤ Real.exp (-m_gain + b_Q + c_cost_Q) * ∫ y, ρ y ∂μ_H :=
          mul_le_mul_of_nonneg_left hint_rhs (Real.exp_pos _).le
  have hdiv := (le_div_iff₀' hmass_pos).mpr hrem_scaled
  rw [mul_div_right_comm] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_right hrate_rem (integral_nonneg hρ_nn))

private lemma indicator_good_and_finsetCover_integral_le_orp2b
    {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ρ pd : Ω → ℝ}
    (hρ_int : Integrable ρ μ) (hρpd_int : Integrable (fun y ↦ ρ y * pd y) μ)
    (hρ_nn : ∀ y, 0 ≤ ρ y)
    {M_pd η_target rate_tr : ℝ} (hMpd_nn : 0 ≤ M_pd)
    (hpd_le : ∀ y, pd y ≤ M_pd)
    {E_good : Set Ω} (hEg_m : MeasurableSet E_good)
    (hEg_bound : ∫ y, E_good.indicator (fun y' ↦ ρ y' * pd y') y ∂μ ≤
      (η_target / 2) * ∫ y, ρ y ∂μ)
    (Triples : Finset α) {N_max : ℕ} (hcard : Triples.card ≤ N_max)
    (E_tr : α → Set Ω) (hEtr_m : ∀ t, MeasurableSet (E_tr t))
    (hcover : ∀ y ∈ (E_good)ᶜ, ∃ t ∈ Triples, y ∈ E_tr t)
    (htriple : ∀ t ∈ Triples,
      ∫ y, (E_tr t).indicator ρ y ∂μ ≤ rate_tr * ∫ y, ρ y ∂μ)
    (hrate_nn : 0 ≤ rate_tr)
    (htail_le : M_pd * (N_max : ℝ) * rate_tr ≤ η_target / 2) :
    ∫ y, ρ y * pd y ∂μ ≤ η_target * ∫ y, ρ y ∂μ := by
  have hEc_bound :
      ∫ y, ((E_good)ᶜ).indicator (fun y' ↦ ρ y' * pd y') y ∂μ ≤
        (η_target / 2) * ∫ y, ρ y ∂μ := by
    have hpt_sum : ∀ y : Ω,
        ((E_good)ᶜ).indicator (fun y' ↦ ρ y' * pd y') y ≤
          ∑ t ∈ Triples, M_pd * (E_tr t).indicator ρ y := fun y ↦ by
      by_cases hy : y ∈ (E_good)ᶜ
      · rw [Set.indicator_of_mem hy]
        obtain ⟨t₀, ht₀_mem, hy_t₀⟩ := hcover y hy
        calc ρ y * pd y ≤ M_pd * ρ y := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hpd_le y) (hρ_nn y)
          _ = M_pd * (E_tr t₀).indicator ρ y := by rw [Set.indicator_of_mem hy_t₀]
          _ ≤ ∑ t ∈ Triples, M_pd * (E_tr t).indicator ρ y :=
              Finset.single_le_sum
                (fun t _ ↦ mul_nonneg hMpd_nn (Set.indicator_nonneg (fun x _ ↦ hρ_nn x) y))
                ht₀_mem
      · rw [Set.indicator_of_notMem hy]
        exact Finset.sum_nonneg fun t _ ↦
          mul_nonneg hMpd_nn (Set.indicator_nonneg (fun x _ ↦ hρ_nn x) y)
    have hsum_int : Integrable (fun y : Ω ↦
        ∑ t ∈ Triples, M_pd * (E_tr t).indicator ρ y) μ :=
      integrable_finsetSum Triples fun t _ ↦ (hρ_int.indicator (hEtr_m t)).const_mul _
    have hmono_u := integral_mono (hρpd_int.indicator hEg_m.compl) hsum_int hpt_sum
    rw [integral_finsetSum Triples fun t _ ↦ (hρ_int.indicator (hEtr_m t)).const_mul _] at hmono_u
    have hI_nn : 0 ≤ ∫ y, ρ y ∂μ := integral_nonneg hρ_nn
    have hsum_le : (∑ t ∈ Triples, ∫ y, M_pd * (E_tr t).indicator ρ y ∂μ) ≤
        (M_pd * (N_max : ℝ) * rate_tr) * ∫ y, ρ y ∂μ := by
      calc (∑ t ∈ Triples, ∫ y, M_pd * (E_tr t).indicator ρ y ∂μ)
          ≤ ∑ _t ∈ Triples, (M_pd * (rate_tr * ∫ y, ρ y ∂μ)) :=
            Finset.sum_le_sum fun t ht ↦ by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left (htriple t ht) hMpd_nn
        _ = (Triples.card : ℝ) * (M_pd * (rate_tr * ∫ y, ρ y ∂μ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N_max : ℝ) * (M_pd * (rate_tr * ∫ y, ρ y ∂μ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (mul_nonneg hMpd_nn (mul_nonneg hrate_nn hI_nn))
        _ = (M_pd * (N_max : ℝ) * rate_tr) * ∫ y, ρ y ∂μ := by ring
    exact hmono_u.trans (hsum_le.trans (mul_le_mul_of_nonneg_right htail_le hI_nn))
  have hsplit_fn : (fun y : Ω ↦ ρ y * pd y) =
      fun y ↦ E_good.indicator (fun y' ↦ ρ y' * pd y') y +
        ((E_good)ᶜ).indicator (fun y' ↦ ρ y' * pd y') y := by
    funext y
    by_cases hy : y ∈ E_good
    · have hnotc : y ∉ (E_good)ᶜ := fun hc ↦ hc hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hnotc, add_zero]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, zero_add]
  rw [hsplit_fn, integral_add (hρpd_int.indicator hEg_m) (hρpd_int.indicator hEg_m.compl)]
  linarith only [hEg_bound, hEc_bound]

set_option maxHeartbeats 800000 in
-- Per-triple removal inequality bound using abstract piSubtype removal helper
private lemma singleStoppingTriple_restFactor_integral_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker r_sf r_ext_max T_c_max_0 δ_f δ_w c_gain η_loc C_eq C_bg : ℝ}
    (ha_pos : 0 < a_ker) (ha_le1 : a_ker ≤ 1)
    (hrsf_pos : 0 < r_sf)
    (hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hrext_pos : 0 < r_ext_max)
    (hδf_pos : 0 < δ_f) (hδw_pos : 0 < δ_w) (hgap_lt : 256 * δ_f < δ_w)
    (hsmall_good : 5588 * δ_f + 4 * δ_w ≤
      (min (r_sf / 4)
        (min r_ext_max (frobLogRadius (carrierRange L) (isClosed_carrierRange L) / 2))) ^ 2 / 2)
    (hcg_pos : 0 < c_gain)
    (hcg_scale : ∀ {β : ℝ}, 0 ≤ β →
      min (β * δ_f) ((a_ker * β) * (δ_w / 2 - 128 * δ_f)) = c_gain * β)
    (hηloc_pos : 0 < η_loc) (hη_cg : η_loc ≤ c_gain / 6000000)
    {n_buf M_layers K_ratio M_net : ℕ}
    (hMnet_pos : 0 < M_net)
    (hMε_net : 4 * (L.repDim : ℝ) ^ 2 < (c_gain / 160000) * (M_net : ℝ) ^ 2)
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
    (hK_budget : 1200000 * (L.repDim : ℝ) * (((2 * (n_buf + 5) + 1) ^ 4 : ℕ) : ℝ) ≤
      (c_gain / 10) * (K_ratio : ℝ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z_e : Site4D Nc) (H_del : Finset (Site4D Nc))
    (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
    (hS_nt : ∀ e, S_nt e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hS_ball : ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈
        concentricBlockBall4D z_e ((n_buf + 5) + M_layers * (n_buf + 6) + 1) → S_nt e)
    (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
    (htree_tg : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_tg t = 1)
    {T_c β : ℝ} (hTc_nn : 0 ≤ T_c) (hTc_le0 : T_c ≤ T_c_max_0)
    (hTc_cg : T_c ≤ c_gain / 15360) (hβ1 : 1 ≤ β)
    (hrate_loc : C_eq * (1 + Real.log β) / β + C_bg * T_c + η_loc / 3 ≤ η_loc)
    (hpoly : ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        ((M_net : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128) *
        (1 + a_ker * β) ^ (8 * (L.repDim * (L.repDim * 2))) *
        Real.exp (-(c_gain / 2 * β)) ≤
      Real.exp (-((c_gain / 2) * β / 2)))
    (hVc : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ concentricBlockBall4D z_e (((n_buf + 5) + M_layers * (n_buf + 6) + 1) + 1) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
    {t : ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc))}
    (ht : t ∈ stoppingTriplesFinset_orp2b z_e H_del (n_buf + 5) (n_buf + 6) M_layers K_ratio) :
    let c_H := holeRestriction hNf H_del S_nt (canonicalCoarseRefField hNf Vc)
    let μ_H := Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} ↦ probHaar G
    ∫ y, (stoppingTripleEvent_orp2b L.carrier.rep hNf δ_f δ_w z_e H_del
            (n_buf + 5) (n_buf + 6) S_nt Vc U_tg t).indicator
          (fun y' ↦ restFactor G L.carrier.rep hNf (a_ker * β) β H_del Vc
            (touchPatch hNf H_del S_nt U_tg (c_H, y'))) y ∂μ_H ≤
      Real.exp (-(c_gain * β / 4)) *
        ∫ y, restFactor G L.carrier.rep hNf (a_ker * β) β H_del Vc
          (touchPatch hNf H_del S_nt U_tg (c_H, y)) ∂μ_H := by
  intro c_H μ_H
  let d := L.repDim
  have hd_ge1 : 1 ≤ d := le_trans (by decide) L.hrepDim
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd_ge1
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ_pos.le
  let r₀ : ℕ := n_buf + 5
  let Δ_step : ℕ := n_buf + 6
  let rad : ℕ → ℕ := fun k ↦ r₀ + k * Δ_step
  have hrad_succ : ∀ k : ℕ, rad (k + 1) = rad k + Δ_step := fun k ↦ by dsimp only [rad]; ring
  let R_ind : ℕ := rad M_layers + 1
  have hRind_pos : 0 < R_ind := Nat.succ_pos _
  let ε_net : ℝ := c_gain / 160000
  have hεnet_pos : 0 < ε_net := div_pos hcg_pos (by norm_num)
  have hMnet_ge1 : (1 : ℝ) ≤ (M_net : ℝ) := by exact_mod_cast hMnet_pos
  let U_ref := canonicalCoarseRefField hNf Vc
  let Idx_H := {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e}
  let U_y : (Idx_H → G) → (Link4D Nf → G) := fun y ↦ touchPatch hNf H_del S_nt U_tg (c_H, y)
  have hUy_c : Continuous U_y :=
    (continuous_touchPatch hNf H_del S_nt U_tg).comp (continuous_const.prodMk continuous_id)
  have hρ_int : Integrable (fun y : Idx_H → G ↦
      restFactor G L.carrier.rep hNf a β H_del Vc (U_y y)) μ_H :=
    integrable_of_continuous_pi G
      ((continuous_restFactor G L.carrier.rep hNf a β H_del Vc).comp hUy_c)
  let E_tr := stoppingTripleEvent_orp2b L.carrier.rep hNf δ_f δ_w z_e H_del r₀ Δ_step S_nt Vc
    U_tg t
  have hEtr_m_t : MeasurableSet E_tr :=
    measurableSet_stoppingTripleEvent_orp2b G L.carrier.rep hNf δ_f δ_w z_e H_del r₀ Δ_step
      S_nt Vc U_tg t
  obtain ⟨hm_lt, _, _, hQ_ge1, hQ_disj_H, hQ_rad, _, _, hK_stop⟩ :=
    (mem_stoppingTriplesFinset_iff_orp2b z_e H_del r₀ Δ_step M_layers K_ratio t).mp ht
  set m := t.1
  set Q := t.2.1
  set B_sh := t.2.2
  let H_tot := H_del ∪ Q
  let c_tot := holeRestriction hNf H_tot S_nt U_ref
  let P_Q : Idx_H → Prop := fun i ↦ linkTouchesRegion hNf Q i.1.1
  let c_Q : {i : Idx_H // P_Q i} → G := fun j ↦ U_ref j.1.1.1
  let remEqv := remToUnionHoleEquiv_orp2b hNf H_del Q S_nt
  let me_rem : ({i : Idx_H // ¬ P_Q i} → G) ≃ᵐ
      ({e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) remEqv
  have hmp_rem : MeasurePreserving me_rem
      (Measure.pi fun _ : {i : Idx_H // ¬ P_Q i} ↦ probHaar G)
      (Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} ↦ probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) remEqv
  let U_pair : (({i : Idx_H // P_Q i} → G) × ({i : Idx_H // ¬ P_Q i} → G)) → (Link4D Nf → G) :=
    fun z ↦ U_y (glueSplit P_Q z)
  have hUpair_c : Continuous U_pair := hUy_c.comp (continuous_glueSplit P_Q)
  have hUpair_cQ : ∀ y_rem : {i : Idx_H // ¬ P_Q i} → G,
      U_pair (c_Q, y_rem) = touchPatch hNf H_tot S_nt U_tg (c_tot, me_rem y_rem) :=
    fun y_rem ↦ by
      funext e
      by_cases hS : S_nt e
      · dsimp only [U_pair, U_y]; unfold touchPatch
        rw [patchLinks_of_pos S_nt _ U_tg hS, patchLinks_of_pos S_nt _ U_tg hS]
        by_cases htH : touchHole hNf H_del S_nt ⟨e, hS⟩
        · have htTot : touchHole hNf H_tot S_nt ⟨e, hS⟩ :=
            htH.elim (fun h1 ↦ Or.inl (Finset.mem_union_left _ h1))
              (fun h2 ↦ Or.inr (Finset.mem_union_left _ h2))
          rw [glueSplit_of_pos _ _ htH, glueSplit_of_pos _ _ htTot]; rfl
        · rw [glueSplit_of_neg _ _ htH]
          dsimp only
          by_cases htQ : P_Q ⟨⟨e, hS⟩, htH⟩
          · have htTot : touchHole hNf H_tot S_nt ⟨e, hS⟩ :=
              htQ.elim (fun h1 ↦ Or.inl (Finset.mem_union_right _ h1))
                (fun h2 ↦ Or.inr (Finset.mem_union_right _ h2))
            rw [glueSplit_of_pos P_Q _ htQ, glueSplit_of_pos _ _ htTot]; rfl
          · have hnotTot : ¬ touchHole hNf H_tot S_nt ⟨e, hS⟩ := fun h ↦ by
              rcases h with h1 | h2
              · exact (Finset.mem_union.mp h1).elim (fun hH ↦ htH (Or.inl hH))
                  (fun hQ ↦ htQ (Or.inl hQ))
              · exact (Finset.mem_union.mp h2).elim (fun hH ↦ htH (Or.inr hH))
                  (fun hQ ↦ htQ (Or.inr hQ))
            rw [glueSplit_of_neg P_Q _ htQ, glueSplit_of_neg _ _ hnotTot]
            have hk_eq :
                (⟨⟨e, hS⟩, hnotTot⟩ : {e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e}) =
                  remEqv ⟨⟨⟨e, hS⟩, htH⟩, htQ⟩ := rfl
            change y_rem ⟨⟨⟨e, hS⟩, htH⟩, htQ⟩ =
              Equiv.piCongrLeft (fun _ ↦ G) remEqv y_rem ⟨⟨e, hS⟩, hnotTot⟩
            rw [hk_eq, Equiv.piCongrLeft_apply_apply]
      · dsimp only [U_pair, U_y]; unfold touchPatch
        rw [patchLinks_of_neg S_nt _ U_tg hS, patchLinks_of_neg S_nt _ U_tg hS]
  have hrest_indep : ∀ (x_Q : {i : Idx_H // P_Q i} → G) (y_rem : {i : Idx_H // ¬ P_Q i} → G),
      restFactor G L.carrier.rep hNf a β H_tot Vc (U_pair (x_Q, y_rem)) =
        restFactor G L.carrier.rep hNf a β H_tot Vc (U_pair (c_Q, y_rem)) :=
    fun x_Q y_rem ↦ restFactor_congr_off_touch G L.carrier.rep hNf a β H_tot Vc fun e he_not ↦ by
      by_cases hS : S_nt e
      · have htH : ¬ touchHole hNf H_del S_nt ⟨e, hS⟩ := fun h ↦ he_not
          (h.elim (fun h1 ↦ Or.inl (Finset.mem_union_left _ h1))
            (fun h2 ↦ Or.inr (Finset.mem_union_left _ h2)))
        have htQ : ¬ P_Q ⟨⟨e, hS⟩, htH⟩ := fun h ↦ he_not
          (h.elim (fun h1 ↦ Or.inl (Finset.mem_union_right _ h1))
            (fun h2 ↦ Or.inr (Finset.mem_union_right _ h2)))
        dsimp only [U_pair, U_y]; unfold touchPatch
        rw [patchLinks_of_pos S_nt _ U_tg hS, patchLinks_of_pos S_nt _ U_tg hS,
          glueSplit_of_neg _ _ htH, glueSplit_of_neg _ _ htH]
        dsimp only
        rw [glueSplit_of_neg P_Q _ htQ, glueSplit_of_neg P_Q _ htQ]
      · dsimp only [U_pair, U_y]; unfold touchPatch
        rw [patchLinks_of_neg S_nt _ U_tg hS, patchLinks_of_neg S_nt _ U_tg hS]
  let Λ_chart := (concentricBlockBall4D z_e (rad m + n_buf + 4) \ H_tot) \
    regCollarBlocks Nc 2 B_sh
  let E_cc_tot := freeHoleChartAndCollarSet_orp2b L hNf Λ_chart H_tot S_nt Vc U_tg r_sf r_ext_max
  have hEcc_tot_m : MeasurableSet E_cc_tot :=
    measurableSet_freeHoleChartAndCollarSet_orp2b L hNf Λ_chart H_tot S_nt Vc U_tg
      r_ext_max hrsf_pos hrm_lt
  let E_cc_rem : Set ({i : Idx_H // ¬ P_Q i} → G) := me_rem ⁻¹' E_cc_tot
  have hEcc_rem_m : MeasurableSet E_cc_rem := hEcc_tot_m.preimage me_rem.measurable
  have hEtr_to_Ecc : ∀ y ∈ E_tr,
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Q y).2 ∈ E_cc_rem := by
    intro y hy
    set z_sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Q y
    have hglue : glueSplit P_Q z_sp = y := glueSplit_piEquivPiSubtypeProd P_Q y
    change me_rem z_sp.2 ∈ E_cc_tot
    refine goodCollar2_mem_freeHoleChartAndCollarSet_orp2b L hNf Λ_chart H_tot S_nt hS_nt
      Vc U_tg htree_tg hrsf_pos hrext_pos hδf_pos.le hδw_pos.le hsmall_good
      (fun z hz_col hz_notTot ↦ ?_)
    rw [← hUpair_cQ z_sp.2]
    have hoff : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf H_tot e →
        U_pair (c_Q, z_sp.2) e = U_y y e := fun e he_not ↦ by
      rw [← hglue]
      by_cases hS : S_nt e
      · have htH : ¬ touchHole hNf H_del S_nt ⟨e, hS⟩ := fun h ↦ he_not
          (h.elim (fun h1 ↦ Or.inl (Finset.mem_union_left _ h1))
            (fun h2 ↦ Or.inr (Finset.mem_union_left _ h2)))
        have htQ : ¬ P_Q ⟨⟨e, hS⟩, htH⟩ := fun h ↦ he_not
          (h.elim (fun h1 ↦ Or.inl (Finset.mem_union_right _ h1))
            (fun h2 ↦ Or.inr (Finset.mem_union_right _ h2)))
        dsimp only [U_pair, U_y]; unfold touchPatch
        rw [patchLinks_of_pos S_nt _ U_tg hS, patchLinks_of_pos S_nt _ U_tg hS,
          glueSplit_of_neg _ _ htH, glueSplit_of_neg _ _ htH]
        dsimp only
        rw [glueSplit_of_neg P_Q _ htQ, glueSplit_of_neg P_Q _ htQ]
      · dsimp only [U_pair, U_y]; unfold touchPatch
        rw [patchLinks_of_neg S_nt _ U_tg hS, patchLinks_of_neg S_nt _ U_tg hS]
    intro hbad_tot
    have hbad_y := (survivingCellBadEvent_congr_off_touch_orp2b L.carrier.rep hNf δ_f δ_w
      H_tot Vc hoff hz_notTot).mp hbad_tot
    have hbad_H := survivingCellBadEvent_mono_del_orp L.carrier.rep hNf δ_f δ_w
      Finset.subset_union_left Vc (U_y y) z hbad_y
    obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hz_col
    obtain ⟨hw_s1, hw_not_sh2⟩ := Finset.mem_sdiff.mp hw
    have hw_d : siteInfDist z_e w ≤ rad m + n_buf + 4 :=
      (Finset.mem_filter.mp (Finset.sdiff_subset hw_s1)).2
    rw [siteInfDist_symm] at hzw
    have hz_d : siteInfDist z_e z ≤ rad (m + 1) :=
      (siteInfDist_triangle z_e w z).trans (by rw [hrad_succ]; dsimp only [Δ_step]; omega)
    have hz_not_Bsh : z ∉ B_sh := fun hB ↦ hw_not_sh2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, z, hB, hzw⟩)
    exact hy.2 z (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_d⟩, hz_notTot⟩,
       hz_not_Bsh⟩) hbad_H
  let φ : (({i : Idx_H // P_Q i} → G) × ({i : Idx_H // ¬ P_Q i} → G)) → ℝ :=
    fun z ↦ relTouchFactor G L.carrier.rep hNf a β H_del Q Vc (U_pair z)
  let ψ : ({i : Idx_H // ¬ P_Q i} → G) → ℝ :=
    E_cc_rem.indicator fun y_rem ↦
      restFactor G L.carrier.rep hNf a β H_tot Vc (U_pair (c_Q, y_rem))
  let w_fn : (({i : Idx_H // P_Q i} → G) × ({i : Idx_H // ¬ P_Q i} → G)) → ℝ :=
    fun z ↦ 2 * touchCost L.carrier.rep hNf a β Q Vc (U_pair (c_Q, z.2))
  have hφ_c : Continuous φ :=
    (continuous_relTouchFactor_orp2b G L.carrier.rep hNf a β H_del Q Vc).comp hUpair_c
  have hψ_base_c : Continuous (fun y_rem : {i : Idx_H // ¬ P_Q i} → G ↦
      restFactor G L.carrier.rep hNf a β H_tot Vc (U_pair (c_Q, y_rem))) :=
    (continuous_restFactor G L.carrier.rep hNf a β H_tot Vc).comp
      (hUpair_c.comp (continuous_const.prodMk continuous_id))
  have hw_c : Continuous w_fn :=
    continuous_const.mul ((continuous_touchCost G L.carrier.rep hNf a β Q Vc).comp
      (hUpair_c.comp (continuous_const.prodMk continuous_snd)))
  obtain ⟨Bφ, hBφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_c.continuousOn
  obtain ⟨Bψ, hBψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_base_c.continuousOn
  obtain ⟨Bw, hBw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_c.continuousOn
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦
    mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦
        (stapledLinkKer_pos G (continuous_charPlaq G L.carrier.rep) a _ ℓ (Vc ℓ)).le)
      (Real.exp_pos _).le
  have hψ_nn : ∀ y_rem, 0 ≤ ψ y_rem := fun y_rem ↦
    Set.indicator_nonneg
      (fun _ _ ↦ (restFactor_pos G L.carrier.rep hNf a β H_tot Vc _).le) y_rem
  let me_PQ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx_H ↦ G) P_Q
  let E_split : Set (({i : Idx_H // P_Q i} → G) × ({i : Idx_H // ¬ P_Q i} → G)) :=
    me_PQ.symm ⁻¹' E_tr
  have hEsplit_m : MeasurableSet E_split := hEtr_m_t.preimage me_PQ.symm.measurable
  obtain ⟨CK, hCK_def⟩ : ∃ x : ℝ,
      x = Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCK_pos : 0 < CK := by rw [hCK_def]; positivity
  have hCK_ge1 : 1 ≤ CK := by
    rw [hCK_def]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 3 * (1 + a) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
      have ha1 : (1 : ℝ) ≤ 1 + a := by linarith only [ha_nn]
      calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
        _ ≤ (4 * (d : ℝ) ^ 3) * (1 + a) :=
            mul_le_mul (by linarith only [hd3]) ha1 zero_le_one (by positivity)
    calc (1 : ℝ) = 1 * 1 ^ (d * (d * 2)) := by simp
      _ ≤ Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) :=
          mul_le_mul h1 (pow_le_pow_left₀ zero_le_one h2 _) (by positivity) (Real.exp_pos 1).le
  obtain ⟨m_gain, hmg_def⟩ : ∃ x : ℝ,
      x = (Q.card : ℝ) * (c_gain * β) - ((8 * Q.card : ℕ) : ℝ) * Real.log CK := ⟨_, rfl⟩
  have hgain : ∀ z ∈ E_split, φ z ≤ Real.exp (-m_gain) := fun z hz ↦ by
    have hglue : glueSplit P_Q z = me_PQ.symm z := by
      have h1 := glueSplit_piEquivPiSubtypeProd P_Q (me_PQ.symm z)
      change glueSplit P_Q (me_PQ (me_PQ.symm z)) = me_PQ.symm z at h1
      rwa [me_PQ.apply_symm_apply] at h1
    have hbadQ : ∀ zq ∈ Q,
        (∃ q ∈ survCellPlaqs hNf H_del zq,
          δ_f ≤ (d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D (U_pair z) q)) ∨
        (∃ μ : Fin 4, shiftSite4D zq μ ∉ H_del ∧
          δ_w ≤ (d : ℝ) - charPlaq G L.carrier.rep
            ((longTwoStep (U_pair z) (dblSite4D zq) μ)⁻¹ * Vc (zq, μ))) := by
      intro zq hzq
      have h := hz.1 zq hzq
      dsimp only [U_pair]; rwa [hglue]
    have hrel := relTouchFactor_le_of_badCells G L.carrier.rep hd_ge1 hNf ha_nn hβ_pos.le
      H_del Q Q hQ_disj_H (Finset.Subset.refl Q) hδf_pos.le hgap_lt.le Vc (U_pair z) hbadQ
    rw [hcg_scale hβ_pos.le, ← hCK_def] at hrel
    have hcard_act : (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del).card ≤
        8 * Q.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans (card_regActiveCoarseLinks_le Nc Q)
    have hCK_pow : CK ^ (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del).card ≤
        Real.exp (((8 * Q.card : ℕ) : ℝ) * Real.log CK) := by
      calc CK ^ (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del).card
          ≤ CK ^ (8 * Q.card) := pow_le_pow_right₀ hCK_ge1 hcard_act
        _ = (Real.exp (Real.log CK)) ^ (8 * Q.card) := by rw [Real.exp_log hCK_pos]
        _ = Real.exp (((8 * Q.card : ℕ) : ℝ) * Real.log CK) := (Real.exp_nat_mul _ _).symm
    calc φ z
        ≤ CK ^ (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del).card *
            Real.exp (-((Q.card : ℝ) * (c_gain * β))) := hrel
      _ ≤ Real.exp (((8 * Q.card : ℕ) : ℝ) * Real.log CK) *
            Real.exp (-((Q.card : ℝ) * (c_gain * β))) :=
          mul_le_mul_of_nonneg_right hCK_pow (Real.exp_pos _).le
      _ = Real.exp (-m_gain) := by
          rw [← Real.exp_add, hmg_def]; congr 1; ring
  let N_ball : Set ({i : Idx_H // P_Q i} → G) :=
    { x | ∀ j, (d : ℝ) - charPlaq G L.carrier.rep ((c_Q j)⁻¹ * x j) < ε_net }
  have hNball_m : MeasurableSet N_ball := by
    have heq : N_ball = ⋂ j : {i : Idx_H // P_Q i},
        { x : {i : Idx_H // P_Q i} → G |
          (d : ℝ) - charPlaq G L.carrier.rep ((c_Q j)⁻¹ * x j) < ε_net } := by
      ext x; simp only [N_ball, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (measurable_const.sub ((continuous_charPlaq G L.carrier.rep).comp
        (continuous_const.mul (continuous_apply j))).measurable) measurable_const
  let b_Q : ℝ := 2 * ((16 * β * ((plaqTouchesRegion hNf Q).card : ℝ) +
    112 * a * ((regActiveCoarseLinks Nc Q).card : ℝ)) * ε_net)
  have hfill : ∀ x ∈ N_ball, ∀ y_rem, Real.exp (-(b_Q + w_fn (x, y_rem))) ≤ φ (x, y_rem) :=
    fun x hx y_rem ↦ by
      have hlink : ∀ e : Link4D Nf,
          pairDeficit L.carrier.rep (U_pair (c_Q, y_rem) e) (U_pair (x, y_rem) e) ≤ ε_net :=
        fun e ↦ by
          by_cases hS : S_nt e
          · dsimp only [U_pair, U_y]; unfold touchPatch
            rw [patchLinks_of_pos S_nt _ U_tg hS, patchLinks_of_pos S_nt _ U_tg hS]
            by_cases htH : touchHole hNf H_del S_nt ⟨e, hS⟩
            · rw [glueSplit_of_pos _ _ htH, glueSplit_of_pos _ _ htH, pairDeficit_self]
              exact hεnet_pos.le
            · rw [glueSplit_of_neg _ _ htH, glueSplit_of_neg _ _ htH]
              dsimp only
              by_cases htQ : P_Q ⟨⟨e, hS⟩, htH⟩
              · rw [glueSplit_of_pos P_Q _ htQ, glueSplit_of_pos P_Q _ htQ]
                exact (hx ⟨⟨⟨e, hS⟩, htH⟩, htQ⟩).le
              · rw [glueSplit_of_neg P_Q _ htQ, glueSplit_of_neg P_Q _ htQ, pairDeficit_self]
                exact hεnet_pos.le
          · dsimp only [U_pair, U_y]; unfold touchPatch
            rw [patchLinks_of_neg S_nt _ U_tg hS, patchLinks_of_neg S_nt _ U_tg hS,
              pairDeficit_self]
            exact hεnet_pos.le
      have htc_le := touchCost_le_of_linkwise L.carrier.rep hNf ha_nn hβ_pos.le
        zero_lt_one (mul_one (1 : ℝ)) hεnet_pos.le Q Vc hlink
      have hexp1 : Real.exp (-(b_Q + w_fn (x, y_rem))) ≤
          Real.exp (-touchCost L.carrier.rep hNf a β Q Vc (U_pair (x, y_rem))) :=
        Real.exp_le_exp.mpr (by dsimp [b_Q, w_fn]; linarith only [htc_le])
      exact hexp1.trans (exp_neg_touchCost_le_relTouchFactor_orp2b G L.carrier.rep hNf
        ha_nn hβ_pos.le H_del Q Vc (U_pair (x, y_rem)))
  let c_cost_Q : ℝ := (4 / 10 : ℝ) * c_gain * β * (Q.card : ℝ)
  have hcost : ∀ x_nb ∈ N_ball,
      ∫ y_rem, ψ y_rem * w_fn (x_nb, y_rem)
          ∂(Measure.pi fun _ : {i : Idx_H // ¬ P_Q i} ↦ probHaar G) ≤
        c_cost_Q *
          ∫ y_rem, ψ y_rem ∂(Measure.pi fun _ : {i : Idx_H // ¬ P_Q i} ↦ probHaar G) := by
    intro x_nb _
    let μ_tot := Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} ↦
      probHaar G
    let ψ_tot : ({e : Subtype S_nt // ¬ touchHole hNf H_tot S_nt e} → G) → ℝ :=
      E_cc_tot.indicator fun y_tot ↦
        restFactor G L.carrier.rep hNf a β H_tot Vc
          (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot))
    have hψ_comp : ∀ y_rem, ψ y_rem = ψ_tot (me_rem y_rem) := fun y_rem ↦ by
      dsimp only [ψ, ψ_tot, E_cc_rem]
      by_cases hm : me_rem y_rem ∈ E_cc_tot
      · have hm' : y_rem ∈ me_rem ⁻¹' E_cc_tot := hm
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hUpair_cQ]
      · have hm' : y_rem ∉ me_rem ⁻¹' E_cc_tot := hm
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
    have hw_comp : ∀ y_rem, ψ y_rem * w_fn (x_nb, y_rem) =
        (fun y_tot ↦ ψ_tot y_tot *
          (2 * touchCost L.carrier.rep hNf a β Q Vc
            (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))) (me_rem y_rem) :=
      fun y_rem ↦ by rw [hψ_comp y_rem]; dsimp only [w_fn]; rw [hUpair_cQ]
    have hlhs_i := (integral_congr_ae (Filter.Eventually.of_forall hw_comp)).trans
      (hmp_rem.integral_comp' (fun y_tot ↦ ψ_tot y_tot *
        (2 * touchCost L.carrier.rep hNf a β Q Vc
          (touchPatch hNf H_tot S_nt U_tg (c_tot, y_tot)))))
    have hrhs_i := (integral_congr_ae (Filter.Eventually.of_forall hψ_comp)).trans
      (hmp_rem.integral_comp' ψ_tot)
    rw [hlhs_i, hrhs_i]
    have hrad_ind : rad m + (n_buf + 6) ≤ R_ind - 1 := by
      have hm1 : m + 1 ≤ M_layers := hm_lt
      have hr1 : rad m + Δ_step ≤ rad M_layers := by
        dsimp [rad]; have := Nat.mul_le_mul_right Δ_step hm1; linarith only [this]
      dsimp [R_ind, Δ_step] at hr1 ⊢; omega
    exact triple_gluingCost_integral_le_orp2b L ha_pos ha_le1 hrsf_pos hrm_lt hrext_pos
      hcg_pos hηloc_pos hη_cg hchart hNf z_e H_del Q B_sh hQ_rad hrad_ind
      hRind_pos hK_stop hK_budget S_nt hS_nt hS_ball Vc U_tg htree_tg hTc_nn hTc_le0
      hTc_cg hβ1 hrate_loc hVc
  obtain ⟨m_mass, hmass_def⟩ : ∃ x : ℝ,
      x = (((M_net : ℝ) ^ (d * (d * 2)))⁻¹) ^ (128 * Q.card) := ⟨_, rfl⟩
  have hmass_ge : m_mass ≤
      (Measure.pi fun _ : {i : Idx_H // P_Q i} ↦ probHaar G).real N_ball := by
    rw [hmass_def]
    have hm1 := pi_ball_mass_ge G L.carrier.rep hMnet_pos hMε_net c_Q
    rw [← MeasureTheory.measureReal_def] at hm1
    have hinv_le1 : ((M_net : ℝ) ^ (d * (d * 2)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hMnet_ge1)
    have hinv_pos : 0 < ((M_net : ℝ) ^ (d * (d * 2)))⁻¹ := by positivity
    exact (pow_le_pow_of_le_one hinv_pos.le hinv_le1
      (card_relTouchHole_le_orp2b hNf H_del Q S_nt)).trans hm1
  have hmass_pos : 0 < m_mass := by rw [hmass_def]; positivity
  obtain ⟨C_expQ, hCexp_def⟩ : ∃ x : ℝ,
      x = Real.exp (β * (d : ℝ) *
        ((plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del).card : ℝ)) := ⟨_, rfl⟩
  have hCexp_pos : 0 < C_expQ := by rw [hCexp_def]; exact Real.exp_pos _
  have hlhs_eq : ∀ y : Idx_H → G,
      E_tr.indicator
          (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y')) y =
        C_expQ * E_split.indicator (fun z ↦ φ z * ψ z.2) (me_PQ y) := fun y ↦ by
    have hglue : glueSplit P_Q (me_PQ y) = y := glueSplit_piEquivPiSubtypeProd P_Q y
    by_cases hy : y ∈ E_tr
    · have hzs : me_PQ y ∈ E_split := by
        change me_PQ.symm (me_PQ y) ∈ E_tr; rwa [me_PQ.symm_apply_apply]
      have hcc : (me_PQ y).2 ∈ E_cc_rem := hEtr_to_Ecc y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hzs]
      dsimp only [φ, ψ, U_pair]
      rw [Set.indicator_of_mem hcc, ← hrest_indep (me_PQ y).1 (me_PQ y).2]
      have hpair_eq : U_pair ((me_PQ y).1, (me_PQ y).2) = U_y y := by
        change U_y (glueSplit P_Q (me_PQ y)) = U_y y; rw [hglue]
      rw [hpair_eq, hglue, hCexp_def,
        restFactor_relPocketRemoval_eq G L.carrier.rep hNf a β H_del Q Vc (U_y y)]
      dsimp only [H_tot, d]
      ring
    · have hzs : me_PQ y ∉ E_split := by
        change me_PQ.symm (me_PQ y) ∉ E_tr; rwa [me_PQ.symm_apply_apply]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hzs, mul_zero]
  have hrhs_le : ∀ y : Idx_H → G,
      C_expQ * (φ (me_PQ y) * ψ (me_PQ y).2) ≤
        restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) := fun y ↦ by
    have hglue : glueSplit P_Q (me_PQ y) = y := glueSplit_piEquivPiSubtypeProd P_Q y
    have hψ_le : ψ (me_PQ y).2 ≤
        restFactor G L.carrier.rep hNf a β H_tot Vc (U_y y) := by
      dsimp only [ψ]
      by_cases hcc : (me_PQ y).2 ∈ E_cc_rem
      · rw [Set.indicator_of_mem hcc, ← hrest_indep (me_PQ y).1 (me_PQ y).2]
        dsimp only [U_pair]; rw [hglue]
      · rw [Set.indicator_of_notMem hcc]
        exact (restFactor_pos G L.carrier.rep hNf a β H_tot Vc _).le
    calc C_expQ * (φ (me_PQ y) * ψ (me_PQ y).2)
        ≤ C_expQ * (φ (me_PQ y) * restFactor G L.carrier.rep hNf a β H_tot Vc (U_y y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hψ_le (hφ_nn _)) hCexp_pos.le
      _ = restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) := by
          dsimp only [φ, U_pair, H_tot, d]; rw [hglue, hCexp_def]
          rw [restFactor_relPocketRemoval_eq G L.carrier.rep hNf a β H_del Q Vc (U_y y)]
          ring
  have hrate_rem : Real.exp (-m_gain + b_Q + c_cost_Q) / m_mass ≤
      Real.exp (-(c_gain * β / 4)) := by
    rw [hmg_def, hCK_def, hmass_def]
    exact stoppingTriple_rate_rem_le_orp2b hd_pos hMnet_pos hQ_ge1
      (by exact_mod_cast card_plaqTouchesRegion_le hNf Q)
      (by exact_mod_cast card_regActiveCoarseLinks_le Nc Q)
      ha_pos.le ha_le1 hβ_pos hcg_pos hpoly
  have hBψ_le : ∀ y_rem, ψ y_rem ≤ |Bψ| := fun y_rem ↦ by
    by_cases hm : y_rem ∈ E_cc_rem
    · change E_cc_rem.indicator _ y_rem ≤ |Bψ|
      rw [Set.indicator_of_mem hm]
      exact (Real.le_norm_self _).trans ((hBψ y_rem (Set.mem_univ y_rem)).trans (le_abs_self _))
    · change E_cc_rem.indicator _ y_rem ≤ |Bψ|
      rw [Set.indicator_of_notMem hm]
      exact abs_nonneg _
  exact piSubtype_scaled_removal_integral_le_orp2b G P_Q hρ_int
    (fun y ↦ (restFactor_pos G L.carrier.rep hNf a β H_del Vc _).le) hEtr_m_t
    hφ_c.measurable (hψ_base_c.measurable.indicator hEcc_rem_m) hw_c.measurable
    hφ_nn hψ_nn
    (fun z ↦ hBφ z (Set.mem_univ z)) hBψ_le (fun z ↦ hBw z (Set.mem_univ z))
    (abs_nonneg Bψ) hmass_pos hCexp_pos hNball_m hmass_ge hgain hfill hcost
    hlhs_eq hrhs_le hrate_rem

set_option maxHeartbeats 1200000 in
-- Public theorem ORP2: punctured-region stopping-layer induction across arbitrary H_del
/-- **`ORP2` (`deletedRegion_connectedBadPocket_induction_le`).**
    Fixed-threshold per-link pair-deficit bound across the entire punctured remainder class
    `{restFactor H_del}`: for every compact connected simple Lie group `L`, kernel ratio
    `0 < a_ker ≤ 1 / (10^17 * d^2)`, and target per-link allowance `0 < η_target`, there exist
    `(|H_del|, |S|, Nc, β)`-free bad-cell thresholds `(δ_f, δ_w, c_gain)` (`0 < δ_f`,
    `256 * δ_f < δ_w`, `0 < c_gain`, `min (β * δ_f) ((a_ker * β) * (δ_w / 2 - 128 * δ_f)) =
    c_gain * β` for `β ≥ 0`), local induction radius `R_ind : ℕ`, coarse curvature threshold
    `T_c_max > 0`, and coupling threshold `β₀ ≥ 1` such that for every deleted block set `H_del`,
    every unit-tree exterior `U_tg`, every non-tree link `e₀` not touching `H_del`, and every
    non-tree slice `S_nt` holding the non-tree links of `concentricBlockBall4D (fineBlock4D e₀.1)
    R_ind`, the `restFactor H_del`-weighted integral of `pairDeficit (U_ref e₀) (touchPatch e₀)`
    is at most `η_target` times the `restFactor H_del` integral. -/
theorem deletedRegion_connectedBadPocket_induction_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (δ_f δ_w c_gain : ℝ),
      0 < δ_f ∧ 256 * δ_f < δ_w ∧ 0 < c_gain ∧
      (∀ {β : ℝ}, 0 ≤ β →
        min (β * δ_f) ((a_ker * β) * (δ_w / 2 - 128 * δ_f)) = c_gain * β) ∧
      ∀ {η_target : ℝ}, 0 < η_target →
        ∃ (R_ind : ℕ) (T_c_max β₀ : ℝ),
          0 < R_ind ∧ 0 < T_c_max ∧ 1 ≤ β₀ ∧
          ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
            (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
            (H_del : Finset (Site4D Nc))
            (S_nt : Link4D Nf → Prop) [DecidablePred S_nt]
            (_hS_nt : ∀ e, S_nt e → e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
            (Vc : Link4D Nc → G) (U_tg : Link4D Nf → G)
            (_htree_tg : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_tg t = 1)
            {e₀ : Link4D Nf}
            (_he₀_nt : e₀ ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
            (_he₀_notH : ¬ linkTouchesRegion hNf H_del e₀)
            (_hS_ball : ∀ e : Link4D Nf,
              e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
              fineBlock4D hNf e.1 ∈ concentricBlockBall4D (fineBlock4D hNf e₀.1) R_ind →
              S_nt e)
            {T_c β : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max) (_hβ : β₀ ≤ β)
            (_hVc : ∀ P_c : Plaquette4D Nc,
              P_c.1 ∈ concentricBlockBall4D (fineBlock4D hNf e₀.1) (R_ind + 1) →
              pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c),
            let U_ref := canonicalCoarseRefField hNf Vc
            let c_H := holeRestriction hNf H_del S_nt U_ref
            let μ_H := Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e} ↦
              probHaar G
            ∫ y, restFactor G L.carrier.rep hNf (a_ker * β) β H_del Vc
                  (touchPatch hNf H_del S_nt U_tg (c_H, y)) *
                pairDeficit L.carrier.rep (U_ref e₀)
                  (touchPatch hNf H_del S_nt U_tg (c_H, y) e₀) ∂μ_H ≤
              η_target *
                ∫ y, restFactor G L.carrier.rep hNf (a_ker * β) β H_del Vc
                  (touchPatch hNf H_del S_nt U_tg (c_H, y)) ∂μ_H := by
  obtain ⟨r_sf, r_ext_max, T_c_max_0, hrsf_pos, hrm_lt, _, _, hrext_pos, hTc0_pos, hchart_gen⟩ :=
    puncturedFreeHole_chart_pairDeficit_mean_le L ha_pos ha_max
  let d := L.repDim
  have hd_ge2 : 2 ≤ d := L.hrepDim
  have ha_le1 : a_ker ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      have hsq : (2 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd2 2
      linarith only [hsq]
    exact ha_max.trans (div_le_one_of_le₀ h1 (by positivity))
  let Hc := carrierRange L
  let hCl := isClosed_carrierRange L
  obtain ⟨r_good, hrg_def⟩ : ∃ x : ℝ,
      x = min (r_sf / 4) (min r_ext_max (frobLogRadius Hc hCl / 2)) := ⟨_, rfl⟩
  have hrg_pos : 0 < r_good := by
    rw [hrg_def]
    exact (pairDeficit_small_mem_expCubeSet_and_frobNorm_orp2b L hrsf_pos hrext_pos).1
  obtain ⟨δ_f, hδf_def⟩ : ∃ x : ℝ, x = r_good ^ 2 / 20000 := ⟨_, rfl⟩
  obtain ⟨δ_w, hδw_def⟩ : ∃ x : ℝ, x = 300 * δ_f := ⟨_, rfl⟩
  have hδf_pos : 0 < δ_f := by rw [hδf_def]; exact div_pos (pow_pos hrg_pos 2) (by norm_num)
  have hδw_pos : 0 < δ_w := by rw [hδw_def]; positivity
  have hgap_lt : 256 * δ_f < δ_w := by rw [hδw_def]; linarith only [hδf_pos]
  have hsmall_good : 5588 * δ_f + 4 * δ_w ≤
      (min (r_sf / 4) (min r_ext_max (frobLogRadius Hc hCl / 2))) ^ 2 / 2 := by
    rw [← hrg_def, hδw_def, hδf_def]; have h := sq_nonneg r_good; linarith only [h]
  obtain ⟨c_gain, hcg_def⟩ : ∃ x : ℝ,
      x = min δ_f (a_ker * (δ_w / 2 - 128 * δ_f)) := ⟨_, rfl⟩
  have hcg_pos : 0 < c_gain := by
    rw [hcg_def]
    refine lt_min hδf_pos (mul_pos ha_pos ?_)
    linarith only [hgap_lt]
  have hcg_scale : ∀ {β : ℝ}, 0 ≤ β →
      min (β * δ_f) ((a_ker * β) * (δ_w / 2 - 128 * δ_f)) = c_gain * β := fun {β} hβ ↦ by
    rw [hcg_def]
    have hrw1 : β * δ_f = δ_f * β := mul_comm _ _
    have hrw2 : (a_ker * β) * (δ_w / 2 - 128 * δ_f) =
        (a_ker * (δ_w / 2 - 128 * δ_f)) * β := by ring
    rw [hrw1, hrw2, ← min_mul_of_nonneg _ _ hβ]
  refine ⟨δ_f, δ_w, c_gain, hδf_pos, hgap_lt, hcg_pos, hcg_scale, fun {η_target} hη_pos ↦ ?_⟩
  -- Non-circular constant schedule with opaque-sealed witnesses
  obtain ⟨η_loc, hηloc_def⟩ : ∃ x : ℝ,
      x = min (η_target / 2) (c_gain / 6000000) := ⟨_, rfl⟩
  have hηloc_pos : 0 < η_loc := by
    rw [hηloc_def]
    exact lt_min (div_pos hη_pos (by norm_num)) (div_pos hcg_pos (by norm_num))
  have hηloc_le_half : η_loc ≤ η_target / 2 := by rw [hηloc_def]; exact min_le_left _ _
  have hηloc_le_cg : η_loc ≤ c_gain / 6000000 := by rw [hηloc_def]; exact min_le_right _ _
  obtain ⟨n_buf, C_eq, C_bg, hCeq_pos, hCbg_pos, hchart⟩ :=
    hchart_gen (div_pos hηloc_pos (by norm_num : (0 : ℝ) < 3))
  obtain ⟨K_ratio, hK_def⟩ : ∃ n : ℕ,
      n = Nat.ceil (12000000 * (d : ℝ) * (((2 * (n_buf + 5) + 1) ^ 4 : ℕ) : ℝ) / c_gain) + 1 :=
    ⟨_, rfl⟩
  have hK_ge1 : 1 ≤ K_ratio := by rw [hK_def]; exact Nat.le_add_left 1 _
  have hK_budget : 1200000 * (d : ℝ) * (((2 * (n_buf + 5) + 1) ^ 4 : ℕ) : ℝ) ≤
      (c_gain / 10) * (K_ratio : ℝ) := by
    have h1 : 12000000 * (d : ℝ) * (((2 * (n_buf + 5) + 1) ^ 4 : ℕ) : ℝ) / c_gain ≤
        (K_ratio : ℝ) := by
      rw [hK_def]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    have h2 := (div_le_iff₀ hcg_pos).mp h1
    linarith only [h2]
  let r₀ : ℕ := n_buf + 5
  let Δ_step : ℕ := n_buf + 6
  obtain ⟨M_layers, hM_ge1, hM_cap⟩ := quartic_lt_one_add_inv_pow_orp2b r₀ Δ_step K_ratio hK_ge1
  let rad : ℕ → ℕ := fun m ↦ r₀ + m * Δ_step
  have hrad_succ : ∀ k : ℕ, rad (k + 1) = rad k + Δ_step := fun k ↦ by dsimp only [rad]; ring
  let R_ind : ℕ := rad M_layers + 1
  have hRind_pos : 0 < R_ind := Nat.succ_pos _
  obtain ⟨T_c_max, hTc_def⟩ : ∃ x : ℝ,
      x = min T_c_max_0 (min ((η_loc / 3) / C_bg) (c_gain / 15360)) := ⟨_, rfl⟩
  have hTc_max_pos : 0 < T_c_max := by
    rw [hTc_def]
    exact lt_min hTc0_pos
      (lt_min (div_pos (div_pos hηloc_pos (by norm_num)) hCbg_pos)
        (div_pos hcg_pos (by norm_num)))
  obtain ⟨ε_net, hε_def⟩ : ∃ x : ℝ, x = c_gain / 160000 := ⟨_, rfl⟩
  have hεnet_pos : 0 < ε_net := by rw [hε_def]; exact div_pos hcg_pos (by norm_num)
  obtain ⟨M_net, hMnet_def⟩ : ∃ n : ℕ,
      n = Nat.ceil (2 * (d : ℝ) / Real.sqrt ε_net) + 1 := ⟨_, rfl⟩
  have hMnet_pos : 0 < M_net := by rw [hMnet_def]; exact Nat.succ_pos _
  have hMε_net : 4 * (d : ℝ) ^ 2 < (c_gain / 160000) * (M_net : ℝ) ^ 2 := by
    rw [← hε_def]
    have hsq_pos : 0 < Real.sqrt ε_net := Real.sqrt_pos.mpr hεnet_pos
    have hlt : 2 * (d : ℝ) / Real.sqrt ε_net < (M_net : ℝ) := by
      rw [hMnet_def]; push_cast
      have hc := Nat.le_ceil (2 * (d : ℝ) / Real.sqrt ε_net)
      linarith only [hc]
    have hmul : 2 * (d : ℝ) < (M_net : ℝ) * Real.sqrt ε_net := (div_lt_iff₀ hsq_pos).mp hlt
    have hsq := pow_lt_pow_left₀ hmul (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hεnet_pos.le] at hsq
    linarith only [hsq]
  obtain ⟨K_pre_rem, hKpre_def⟩ : ∃ x : ℝ,
      x = (Real.exp 1 * (4 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ 8 *
        ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 := ⟨_, rfl⟩
  have hKpre_pos : 0 < K_pre_rem := by rw [hKpre_def]; positivity
  obtain ⟨β_poly, hβpoly_1, hβpoly_le⟩ := poly_mul_exp_neg_le_exp_half_orp2b
    (8 * (d * (d * 2))) hKpre_pos ha_pos.le (div_pos hcg_pos (by norm_num : (0 : ℝ) < 2))
  obtain ⟨N_triples_max, hNtr_def⟩ : ∃ n : ℕ,
      n = M_layers * 2 ^ (2 * (2 * rad M_layers + 1) ^ 4) := ⟨_, rfl⟩
  obtain ⟨β_eq, hβeq_def⟩ : ∃ x : ℝ, x = (3 / ((η_loc / 3) / C_eq)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨β_tail, hβtail_def⟩ : ∃ x : ℝ,
      x = 4 * Real.log (max 1 (2 * (d : ℝ) * (N_triples_max : ℝ) / (η_target / 2))) /
        c_gain := ⟨_, rfl⟩
  obtain ⟨β₀, hβ0_def⟩ : ∃ x : ℝ, x = max β_poly (max β_eq β_tail) := ⟨_, rfl⟩
  have hβ0_ge1 : 1 ≤ β₀ := by rw [hβ0_def]; exact hβpoly_1.trans (le_max_left _ _)
  refine ⟨R_ind, T_c_max, β₀, hRind_pos, hTc_max_pos, hβ0_ge1, ?_⟩
  intro Nc Nf _ _ hNf H_del S_nt _ hS_nt Vc U_tg htree_tg e₀ he₀_nt he₀_notH hS_ball
    T_c β hTc_nn hTc_le hβ hVc U_ref c_H μ_H
  have hβ1 : 1 ≤ β := hβ0_ge1.trans hβ
  let a := a_ker * β
  let z_e := fineBlock4D hNf e₀.1
  let Idx_H := {e : Subtype S_nt // ¬ touchHole hNf H_del S_nt e}
  let U_y : (Idx_H → G) → (Link4D Nf → G) := fun y ↦ touchPatch hNf H_del S_nt U_tg (c_H, y)
  have hUy_c : Continuous U_y :=
    (continuous_touchPatch hNf H_del S_nt U_tg).comp (continuous_const.prodMk continuous_id)
  have hρ_c : Continuous (fun y : Idx_H → G ↦
      restFactor G L.carrier.rep hNf a β H_del Vc (U_y y)) :=
    (continuous_restFactor G L.carrier.rep hNf a β H_del Vc).comp hUy_c
  have hpd0_c : Continuous (fun y : Idx_H → G ↦
      pairDeficit L.carrier.rep (U_ref e₀) (U_y y e₀)) := by
    unfold pairDeficit
    exact continuous_const.sub ((continuous_charPlaq G L.carrier.rep).comp
      (Continuous.mul (f := fun _ : Idx_H → G ↦ (U_ref e₀)⁻¹) (g := fun y ↦ U_y y e₀)
        continuous_const ((continuous_apply e₀).comp hUy_c)))
  have hρ_int : Integrable (fun y : Idx_H → G ↦
      restFactor G L.carrier.rep hNf a β H_del Vc (U_y y)) μ_H :=
    integrable_of_continuous_pi G hρ_c
  have hρpd_int : Integrable (fun y : Idx_H → G ↦
      restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) *
        pairDeficit L.carrier.rep (U_ref e₀) (U_y y e₀)) μ_H :=
    integrable_of_continuous_pi G
      (Continuous.mul
        (f := fun y : Idx_H → G ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y))
        (g := fun y : Idx_H → G ↦ pairDeficit L.carrier.rep (U_ref e₀) (U_y y e₀))
        hρ_c hpd0_c)
  -- Local chart rate bound: C_eq * (1 + log β) / β + C_bg * T_c + η_loc / 3 ≤ η_loc
  have hβ0_val : max β_poly (max β_eq β_tail) ≤ β := hβ0_def ▸ hβ
  have hTc_val : T_c ≤ min T_c_max_0 (min ((η_loc / 3) / C_bg) (c_gain / 15360)) :=
    hTc_def ▸ hTc_le
  have hrate_loc : C_eq * (1 + Real.log β) / β + C_bg * T_c + η_loc / 3 ≤ η_loc := by
    have hβ_eq : (3 / ((η_loc / 3) / C_eq)) ^ 2 ≤ β :=
      hβeq_def ▸ (((le_max_left _ _).trans (le_max_right _ _)).trans hβ0_val)
    have h1 := log_one_add_div_le_of_sq_orp2b (div_pos (div_pos hηloc_pos (by norm_num)) hCeq_pos)
      hβ1 hβ_eq
    have h1m := mul_le_mul_of_nonneg_left h1 hCeq_pos.le
    have hrw1 : C_eq * ((η_loc / 3) / C_eq) = η_loc / 3 := mul_div_cancel₀ _ hCeq_pos.ne'
    have hrw1' : C_eq * ((1 + Real.log β) / β) = C_eq * (1 + Real.log β) / β :=
      (mul_div_assoc _ _ _).symm
    rw [hrw1, hrw1'] at h1m
    have hTc_bg : T_c ≤ (η_loc / 3) / C_bg :=
      hTc_val.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2m := mul_le_mul_of_nonneg_left hTc_bg hCbg_pos.le
    rw [mul_div_cancel₀ _ hCbg_pos.ne'] at h2m
    linarith only [h1m, h2m]
  have hTc_le0 : T_c ≤ T_c_max_0 := hTc_val.trans (min_le_left _ _)
  -- Part 1: Good event E_good0 on concentricBlockBall4D z_e (n_buf + 5) \ H_del
  let E_good0 : Set (Idx_H → G) :=
    { y | ∀ z ∈ concentricBlockBall4D z_e (n_buf + 5) \ H_del,
      ¬ survivingCellBadEvent L.carrier.rep hNf δ_f δ_w H_del Vc (U_y y) z }
  have hEg0_m : MeasurableSet E_good0 := by
    have heq : E_good0 = ⋂ z ∈ concentricBlockBall4D z_e (n_buf + 5) \ H_del,
        ({ y : Idx_H → G |
          survivingCellBadEvent L.carrier.rep hNf δ_f δ_w H_del Vc (U_y y) z })ᶜ := by
      ext y; simp only [E_good0, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [heq]
    exact MeasurableSet.biInter (concentricBlockBall4D z_e (n_buf + 5) \ H_del).countable_toSet
      fun z _ ↦ (measurableSet_survivingCellBad_orp2b G L.carrier.rep hNf δ_f δ_w H_del Vc
        hUy_c z).compl
  have hEg0_bound :
      ∫ y, E_good0.indicator (fun y' ↦
          restFactor G L.carrier.rep hNf a β H_del Vc (U_y y') *
            pairDeficit L.carrier.rep (U_ref e₀) (U_y y' e₀)) y ∂μ_H ≤
        (η_target / 2) *
          ∫ y, restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) ∂μ_H := by
    let Λ₀ := concentricBlockBall4D z_e (n_buf + 3) \ H_del
    have hcol2_Λ₀ : ∀ z ∈ regCollarBlocks Nc 2 Λ₀, z ∉ H_del →
        z ∈ concentricBlockBall4D z_e (n_buf + 5) \ H_del := fun z hz hnotH ↦ by
      obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hz
      rw [siteInfDist_symm] at hzw
      have hdw : siteInfDist z_e w ≤ n_buf + 3 := (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        (siteInfDist_triangle z_e w z).trans (by omega)⟩, hnotH⟩
    have hEg0_sub : E_good0 ⊆
        freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg r_sf r_ext_max :=
      fun y hy ↦ goodCollar2_mem_freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt hS_nt
        Vc U_tg htree_tg hrsf_pos hrext_pos hδf_pos.le hδw_pos.le hsmall_good
        (fun z hz hnotH ↦ hy z (hcol2_Λ₀ z hz hnotH))
    have hS_Λ₀ : ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ₀ H_del, S_nt u.1.1 := fun u ↦ by
      have hd : siteInfDist z_e (fineBlock4D hNf u.1.1.1) ≤ n_buf + 3 :=
        (Finset.mem_filter.mp (Finset.sdiff_subset u.2.1)).2
      have hd_ind : siteInfDist z_e (fineBlock4D hNf u.1.1.1) ≤ R_ind := by
        dsimp [R_ind, rad, r₀]; omega
      exact hS_ball u.1.1 u.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_ind⟩)
    have hVc_Λ₀ : ∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ₀ →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc ↦ by
      obtain ⟨_, w, hw, hdw⟩ := Finset.mem_filter.mp hPc
      rw [siteInfDist_symm] at hdw
      have h1 : siteInfDist z_e w ≤ n_buf + 3 := (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2
      have h2 : siteInfDist z_e P_c.1 ≤ R_ind + 1 :=
        (siteInfDist_triangle z_e w P_c.1).trans (by dsimp [R_ind, rad, r₀]; omega)
      exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    let u₀ : FreeHoleNonTreeIn4D Nc Nf hNf Λ₀ H_del :=
      ⟨⟨e₀, he₀_nt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp [z_e]; rw [siteInfDist_self]; omega⟩, fun hH ↦ he₀_notH (Or.inl hH)⟩, he₀_notH⟩
    obtain ⟨hEcc0_m, hint0⟩ := integral_chartAndCollar_pairDeficit_le_orp2b L hrsf_pos hrm_lt
      hchart hNf Λ₀ H_del S_nt hS_nt hS_Λ₀ Vc U_tg htree_tg hrext_pos hTc_nn hTc_le0 hβ1
      hVc_Λ₀ u₀ (Finset.Subset.refl Λ₀)
    have hnum_le : ∫ y, E_good0.indicator (fun y' ↦
          restFactor G L.carrier.rep hNf a β H_del Vc (U_y y') *
            pairDeficit L.carrier.rep (U_ref e₀) (U_y y' e₀)) y ∂μ_H ≤
        ∫ y, (freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg r_sf r_ext_max).indicator
          (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y') *
            pairDeficit L.carrier.rep (U_ref e₀) (U_y y' e₀)) y ∂μ_H :=
      integral_mono (hρpd_int.indicator hEg0_m) (hρpd_int.indicator hEcc0_m) fun y ↦
        Set.indicator_le_indicator_of_subset hEg0_sub
          (fun y' ↦ mul_nonneg (restFactor_pos G L.carrier.rep hNf a β H_del Vc _).le
            (pairDeficit_nonneg L.carrier.rep _ _)) y
    have hden_le :
        ∫ y, (freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg r_sf r_ext_max).indicator
          (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y')) y ∂μ_H ≤
        ∫ y, restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) ∂μ_H :=
      integral_mono (hρ_int.indicator hEcc0_m) hρ_int fun y ↦ by
        by_cases hy : y ∈ freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg r_sf r_ext_max
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          exact (restFactor_pos G L.carrier.rep hNf a β H_del Vc _).le
    have hI_nn : 0 ≤ ∫ y, (freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg
        r_sf r_ext_max).indicator
          (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y')) y ∂μ_H :=
      integral_nonneg fun y ↦ Set.indicator_nonneg
        (fun _ _ ↦ (restFactor_pos G L.carrier.rep hNf a β H_del Vc _).le) y
    have hη_le : C_eq * (1 + Real.log β) / β + C_bg * T_c + η_loc / 3 ≤ η_target / 2 :=
      hrate_loc.trans hηloc_le_half
    calc ∫ y, E_good0.indicator (fun y' ↦
            restFactor G L.carrier.rep hNf a β H_del Vc (U_y y') *
              pairDeficit L.carrier.rep (U_ref e₀) (U_y y' e₀)) y ∂μ_H
        ≤ (C_eq * (1 + Real.log β) / β + C_bg * T_c + η_loc / 3) *
            ∫ y, (freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg
              r_sf r_ext_max).indicator
                (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y')) y ∂μ_H :=
          hnum_le.trans hint0
      _ ≤ (η_target / 2) *
            ∫ y, (freeHoleChartAndCollarSet_orp2b L hNf Λ₀ H_del S_nt Vc U_tg
              r_sf r_ext_max).indicator
                (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y')) y ∂μ_H :=
          mul_le_mul_of_nonneg_right hη_le hI_nn
      _ ≤ (η_target / 2) *
            ∫ y, restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) ∂μ_H :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
  -- Part 2: Stopping-layer decomposition on (E_good0)ᶜ
  let Triples : Finset (ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc))) :=
    stoppingTriplesFinset_orp2b z_e H_del r₀ Δ_step M_layers K_ratio
  have hTriples_card : Triples.card ≤ N_triples_max := by
    rw [hNtr_def]
    exact stoppingTriplesFinset_card_le_orp2b z_e H_del r₀ Δ_step M_layers K_ratio
  let E_triple : ℕ × (Finset (Site4D Nc) × Finset (Site4D Nc)) → Set (Idx_H → G) :=
    stoppingTripleEvent_orp2b L.carrier.rep hNf δ_f δ_w z_e H_del r₀ Δ_step S_nt Vc U_tg
  have hEtr_m : ∀ t, MeasurableSet (E_triple t) :=
    measurableSet_stoppingTripleEvent_orp2b G L.carrier.rep hNf δ_f δ_w z_e H_del r₀ Δ_step
      S_nt Vc U_tg
  have hcover_compl : ∀ y ∈ (E_good0)ᶜ, ∃ t ∈ Triples, y ∈ E_triple t := fun y hy_c ↦ by
    classical
    have hex0 : ∃ z₀ ∈ concentricBlockBall4D z_e (n_buf + 5) \ H_del,
        survivingCellBadEvent L.carrier.rep hNf δ_f δ_w H_del Vc (U_y y) z₀ := by
      by_contra hnone
      exact hy_c fun z hz hbad ↦ hnone ⟨z, hz, hbad⟩
    let B_y : ℕ → Finset (Site4D Nc) := fun m ↦
      (concentricBlockBall4D z_e (rad m) \ H_del).filter fun z ↦
        survivingCellBadEvent L.carrier.rep hNf δ_f δ_w H_del Vc (U_y y) z
    have hB0 : 1 ≤ (B_y 0).card := by
      obtain ⟨z₀, hz₀_in, hz₀_bad⟩ := hex0
      have hrad0 : rad 0 = n_buf + 5 := by dsimp [rad, r₀]; omega
      exact Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hrad0.symm ▸ hz₀_in, hz₀_bad⟩⟩
    have hmono : ∀ m < M_layers, B_y m ⊆ B_y (m + 1) := fun m _ z hz ↦ by
      obtain ⟨hz_s, hz_b⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_ball, hz_notH⟩ := Finset.mem_sdiff.mp hz_s
      have hd : siteInfDist z_e z ≤ rad m := (Finset.mem_filter.mp hz_ball).2
      have hd1 : siteInfDist z_e z ≤ rad (m + 1) := by rw [hrad_succ]; omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd1⟩, hz_notH⟩, hz_b⟩
    have htop : (B_y M_layers).card ≤ (2 * (r₀ + M_layers * Δ_step) + 1) ^ 4 :=
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)).trans
        (card_concentricBlockBall4D_le_orp2b z_e (rad M_layers))
    obtain ⟨m, hm_lt, hstop⟩ := exists_stopping_layer_badShell_le_orp2b hK_ge1 hM_cap B_y
      hB0 hmono htop
    let Q := B_y m
    let B_sh := B_y (m + 1) \ B_y m
    have h0_sub_m : B_y 0 ⊆ Q := by
      clear hstop
      induction m with
      | zero => exact Finset.Subset.refl _
      | succ m' ih =>
          exact (ih (Nat.lt_of_succ_lt hm_lt)).trans (hmono m' (Nat.lt_of_succ_lt hm_lt))
    have hQ_ge1 : 1 ≤ Q.card := hB0.trans (Finset.card_le_card h0_sub_m)
    have hQ_sub_rad : Q ⊆ concentricBlockBall4D z_e (rad m) :=
      (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hQ_disj_H : Disjoint H_del Q := Finset.disjoint_left.mpr fun z hzH hzQ ↦
      (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hzQ)).2 hzH
    have hBsh_sub : B_sh ⊆ concentricBlockBall4D z_e (rad (m + 1)) \ H_del :=
      Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hQ_Btop : Q ⊆ concentricBlockBall4D z_e (r₀ + M_layers * Δ_step) := fun z hz ↦ by
      have hd := (Finset.mem_filter.mp (hQ_sub_rad hz)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd.trans (by
        dsimp [rad]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_lt.le) _)⟩
    have hBsh_Btop : B_sh ⊆ concentricBlockBall4D z_e (r₀ + M_layers * Δ_step) := fun z hz ↦ by
      have hd := (Finset.mem_filter.mp (Finset.sdiff_subset (hBsh_sub hz))).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd.trans (by
        dsimp [rad]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_lt) _)⟩
    refine ⟨(m, (Q, B_sh)),
      (mem_stoppingTriplesFinset_iff_orp2b z_e H_del r₀ Δ_step M_layers K_ratio
        (m, (Q, B_sh))).mpr
        ⟨hm_lt, hQ_Btop, hBsh_Btop, hQ_ge1, hQ_disj_H, hQ_sub_rad, hBsh_sub,
         Finset.disjoint_sdiff, hstop⟩, ?_⟩
    refine ⟨fun z hz ↦ (Finset.mem_filter.mp hz).2, fun z hz ↦ ?_⟩
    obtain ⟨hz_s1, hz_not_sh⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz_ball1, hz_not_HQ⟩ := Finset.mem_sdiff.mp hz_s1
    have hz_notH : z ∉ H_del := fun hH ↦ hz_not_HQ (Finset.mem_union_left _ hH)
    have hz_notQ : z ∉ Q := fun hQ ↦ hz_not_HQ (Finset.mem_union_right _ hQ)
    intro hbad
    have hz_Bm1 : z ∈ B_y (m + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_ball1, hz_notH⟩, hbad⟩
    exact hz_not_sh (Finset.mem_sdiff.mpr ⟨hz_Bm1, hz_notQ⟩)
  -- Per-triple removal inequality bound: ∫ (E_triple t).indicator ρ ≤ exp(-c_gain * β / 4) * ∫ ρ
  have hpoly_val : ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        ((M_net : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128) *
        (1 + a_ker * β) ^ (8 * (L.repDim * (L.repDim * 2))) *
        Real.exp (-(c_gain / 2 * β)) ≤
      Real.exp (-((c_gain / 2) * β / 2)) := by
    have hp := hβpoly_le ((le_max_left _ _).trans hβ0_val)
    rwa [hKpre_def] at hp
  have htriple_bound : ∀ t ∈ Triples,
      ∫ y, (E_triple t).indicator
          (fun y' ↦ restFactor G L.carrier.rep hNf a β H_del Vc (U_y y')) y ∂μ_H ≤
        Real.exp (-(c_gain * β / 4)) *
          ∫ y, restFactor G L.carrier.rep hNf a β H_del Vc (U_y y) ∂μ_H := fun t ht ↦
    singleStoppingTriple_restFactor_integral_le_orp2b L ha_pos ha_le1 hrsf_pos hrm_lt hrext_pos
      hδf_pos hδw_pos hgap_lt hsmall_good hcg_pos hcg_scale hηloc_pos hηloc_le_cg
      hMnet_pos hMε_net hchart hK_budget hNf z_e H_del S_nt hS_nt hS_ball Vc U_tg htree_tg
      hTc_nn hTc_le0 (hTc_val.trans ((min_le_right _ _).trans (min_le_right _ _))) hβ1 hrate_loc
      hpoly_val hVc ht
  -- Sum over Triples on (E_good0)ᶜ and combine with E_good0 via abstract measure helper
  have htail_le : (2 * (d : ℝ)) * (N_triples_max : ℝ) * Real.exp (-(c_gain * β / 4)) ≤
      η_target / 2 := by
    have hβ_t : β_tail ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ0_val
    rw [hβtail_def] at hβ_t
    have hlog_le : Real.log (max 1 (2 * (d : ℝ) * (N_triples_max : ℝ) / (η_target / 2))) ≤
        c_gain * β / 4 := by
      have h1 := (div_le_iff₀ hcg_pos).mp hβ_t
      linarith only [h1]
    have hexp_le : 2 * (d : ℝ) * (N_triples_max : ℝ) / (η_target / 2) ≤
        Real.exp (c_gain * β / 4) := by
      calc 2 * (d : ℝ) * (N_triples_max : ℝ) / (η_target / 2)
          ≤ max 1 (2 * (d : ℝ) * (N_triples_max : ℝ) / (η_target / 2)) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (2 * (d : ℝ) * (N_triples_max : ℝ) / (η_target / 2)))) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp (c_gain * β / 4) := Real.exp_le_exp.mpr hlog_le
    have hm1 := (div_le_iff₀ (div_pos hη_pos (by norm_num))).mp hexp_le
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (-(c_gain * β / 4))).le
    have hcancel : Real.exp (c_gain * β / 4) * Real.exp (-(c_gain * β / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (2 * (d : ℝ)) * (N_triples_max : ℝ) * Real.exp (-(c_gain * β / 4))
        ≤ Real.exp (c_gain * β / 4) * (η_target / 2) * Real.exp (-(c_gain * β / 4)) := hm2
      _ = (η_target / 2) * (Real.exp (c_gain * β / 4) * Real.exp (-(c_gain * β / 4))) := by ring
      _ = η_target / 2 := by rw [hcancel, mul_one]
  have hd_pos_r : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
  exact indicator_good_and_finsetCover_integral_le_orp2b μ_H hρ_int hρpd_int
    (fun y ↦ (restFactor_pos G L.carrier.rep hNf a β H_del Vc _).le) hd_pos_r
    (fun y ↦ pairDeficit_le_two_dim_orp2b L.carrier.rep _ _)
    hEg0_m hEg0_bound Triples hTriples_card E_triple hEtr_m hcover_compl htriple_bound
    (Real.exp_pos _).le htail_le

/-! ## Section 3 (`ORP3`): Unconditional One-Rung Connected Bad-Pocket Bound at Every Slice -/

private lemma stepWalk_dist_le_orp3 {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {K : ℕ} :
    ∀ (γ : List (Site4D Nc)) (hne : γ ≠ []),
      IsStepWalk4D K γ → ∀ w ∈ γ, siteInfDist (γ.head hne) w ≤ (γ.length - 1) * K
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, w, hw => by
      dsimp only [List.head_cons]
      rw [List.mem_singleton.mp hw, siteInfDist_self]
      exact Nat.zero_le _
  | a :: b :: xs, _, hwalk, w, hw => by
      obtain ⟨hab, htail⟩ := hwalk
      rcases List.mem_cons.mp hw with rfl | hwb
      · dsimp only [List.head_cons]
        rw [siteInfDist_self]
        exact Nat.zero_le _
      · have hne' : b :: xs ≠ [] := List.cons_ne_nil b xs
        have hbw := stepWalk_dist_le_orp3 (b :: xs) hne' htail w hwb
        dsimp only [List.head_cons, List.length_cons] at hbw ⊢
        calc siteInfDist a w
            ≤ siteInfDist a b + siteInfDist b w := siteInfDist_triangle a b w
          _ ≤ K + xs.length * K := Nat.add_le_add hab (by simpa using hbw)
          _ = (xs.length + 1) * K := by ring

private lemma stepConnected_subset_regCollarBlocks_orp3
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {K k : ℕ} {P Ω_seed : Finset (Site4D Nc)}
    (hPc : IsStepConnected4D K P) (hcard : P.card = k) (hinter : (P ∩ Ω_seed).Nonempty) :
    P ⊆ regCollarBlocks Nc (2 * (k - 1) * K) Ω_seed := by
  obtain ⟨z₀, hz₀⟩ := hinter
  obtain ⟨hz₀P, hz₀Ω⟩ := Finset.mem_inter.mp hz₀
  obtain ⟨γ, hne, hlen, hwalk, hhead, hset⟩ := exists_stepWalk_of_isStepConnected4D hPc hz₀P
  intro w hwP
  have hw_γ : w ∈ γ := List.mem_toFinset.mp (hset.symm ▸ hwP)
  have hd := stepWalk_dist_le_orp3 γ hne hwalk w hw_γ
  rw [hhead, hlen, hcard] at hd
  have hsub1 : 2 * (k - 1) + 1 - 1 = 2 * (k - 1) := Nat.add_sub_cancel _ 1
  rw [hsub1, siteInfDist_symm] at hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, z₀, hz₀Ω, hd⟩

/-- **`ORP3` (`pocketPerLinkMeanDistanceAtSizeHyp_holds`).**
    Task A2 per-link hypothesis discharge: for every compact connected simple Lie group `L`,
    kernel ratio `0 < a_ker ≤ 1 / (10^17 * d^2)`, and target per-link allowance `0 < η_target`,
    Root 957's `PocketPerLinkMeanDistanceAtSizeHyp` holds on `nonTreeSubSlice hNf S` with
    `t₀ = 384 * β * T_c` across every doubled 4D torus `Nf = 2 * Nc`, every step bound `K : ℕ`,
    every pocket size `1 ≤ k`, every seed set `Ω_seed`, every slice `S` holding the non-tree links
    of `regCollarBlocks Nc (2 * (k - 1) * K + K + D₀) Ω_seed`, every smooth coarse field `Vc` on
    `regCollarBlocks Nc (2 * (k - 1) * K + K + D₀ + 4) Ω_seed`, and every exterior configuration
    `U : Link4D Nf → G`. -/
theorem pocketPerLinkMeanDistanceAtSizeHyp_holds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (δ_f δ_w c_gain : ℝ),
      0 < δ_f ∧ 256 * δ_f < δ_w ∧ 0 < c_gain ∧
      (∀ {β : ℝ}, 0 ≤ β →
        min (β * δ_f) ((a_ker * β) * (δ_w / 2 - 128 * δ_f)) = c_gain * β) ∧
      ∀ {η_target : ℝ}, 0 < η_target →
        ∃ (D₀ : ℕ) (T_c_max β₀ : ℝ),
          0 < D₀ ∧ 0 < T_c_max ∧ 1 ≤ β₀ ∧
          ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
            (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
            (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {k : ℕ} (_hk : 1 ≤ k)
            (S : Link4D Nf → Prop) [DecidablePred S]
            (_hS : ∀ e : Link4D Nf,
              e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
              fineBlock4D hNf e.1 ∈ regCollarBlocks Nc (2 * (k - 1) * K + K + D₀) Ω_seed → S e)
            (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
            (_hVc : ∀ P_c : Plaquette4D Nc,
              P_c.1 ∈ regCollarBlocks Nc (2 * (k - 1) * K + K + D₀ + 4) Ω_seed →
              pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
            {β : ℝ} (_hβ : β₀ ≤ β) (U : Link4D Nf → G),
            PocketPerLinkMeanDistanceAtSizeHyp L hNf (a_ker * β) β (nonTreeSubSlice hNf S) Vc U
              K Ω_seed k (384 * β * T_c) η_target := by
  obtain ⟨δ_f, δ_w, c_gain, hδf_pos, hgap_lt, hcg_pos, hcg_scale, hind_gen⟩ :=
    deletedRegion_connectedBadPocket_induction_le L ha_pos ha_max
  refine ⟨δ_f, δ_w, c_gain, hδf_pos, hgap_lt, hcg_pos, hcg_scale, fun {η_target} hη_pos ↦ ?_⟩
  obtain ⟨R_ind, T_c_max, β₀, hRind_pos, hTc_pos, hβ0_ge1, hind⟩ := hind_gen hη_pos
  let D₀ : ℕ := R_ind + 2
  have hD0_pos : 0 < D₀ := Nat.succ_pos _
  refine ⟨D₀, T_c_max, β₀, hD0_pos, hTc_pos, hβ0_ge1, ?_⟩
  intro Nc Nf _ _ hNf K Ω_seed k _hk S _ hS Vc T_c hTc_nn hTc_le hVc β hβ U
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβ0_ge1.trans hβ)
  let a := a_ker * β
  let U_ref := canonicalCoarseRefField hNf Vc
  let W := covTreeRefField hNf U U_ref
  let S_nt := nonTreeSubSlice hNf S
  intro P hPc hPcard hinter
  have hP_col : P ⊆ regCollarBlocks Nc (2 * (k - 1) * K) Ω_seed :=
    stepConnected_subset_regCollarBlocks_orp3 hPc hPcard hinter
  have hVc_P1 : ∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 P →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc1 ↦ by
    obtain ⟨_, zp, hzp, hdzp⟩ := Finset.mem_filter.mp hPc1
    obtain ⟨_, z₀, hz₀, hdz0⟩ := Finset.mem_filter.mp (hP_col hzp)
    have hd : siteInfDist P_c.1 z₀ ≤ 2 * (k - 1) * K + K + D₀ + 4 :=
      (siteInfDist_triangle P_c.1 zp z₀).trans (by dsimp [D₀]; omega)
    exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, hd⟩)
  have htc_W : touchCost L.carrier.rep hNf a β P Vc W ≤ (384 * β * T_c) * (P.card : ℝ) := by
    rw [touchCost_covTreeRefField_eq L.carrier.rep hNf a β P Vc U U_ref]
    exact (canonicalCoarseRefField_stapledPath_and_plaq_orp L hNf Vc).2.2 a β T_c P
      hβ_pos.le hTc_nn hVc_P1
  refine ⟨W, htc_W, fun e₀ hread ↦ ?_⟩
  let μ_rest := Measure.pi fun _ : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} ↦ probHaar G
  have hI_nn : 0 ≤ ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y ∂μ_rest :=
    integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf a β P S_nt Vc U y).le
  have he1_P1 : fineBlock4D hNf e₀.1 ∈ regCollarBlocks Nc 1 P :=
    (readByRegion_ends_mem_regCollarBlocks_one_orp2b hNf P hread).1
  obtain ⟨_, zp0, hzp0, hdzp0⟩ := Finset.mem_filter.mp he1_P1
  obtain ⟨_, z_seed, hz_seed, hdz_seed⟩ := Finset.mem_filter.mp (hP_col hzp0)
  have hde0_seed : siteInfDist (fineBlock4D hNf e₀.1) z_seed ≤ 2 * (k - 1) * K + 1 :=
    (siteInfDist_triangle _ zp0 z_seed).trans (by omega)
  by_cases htr : e₀ ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h0 : ∀ y : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} → G,
        restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
          pairDeficit L.carrier.rep (W e₀)
            (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e₀) = 0 := fun y ↦ by
      rw [pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole L.carrier.rep hNf P S U
        (fun t ht ↦ canonicalCoarseRefField_tree_eq_one_orp hNf Vc ht) y e₀ (Or.inl htr),
        mul_zero]
    change ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
          pairDeficit L.carrier.rep (W e₀)
            (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e₀) ∂μ_rest ≤
        η_target * ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y ∂μ_rest
    rw [funext h0, MeasureTheory.integral_zero]
    exact mul_nonneg hη_pos.le hI_nn
  · by_cases htouch : linkTouchesRegion hNf P e₀
    · have hSe0 : S e₀ := hS e₀ htr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_seed, hz_seed,
        hde0_seed.trans (by dsimp [D₀]; omega)⟩)
      have h0 : ∀ y : {e : Subtype S_nt // ¬ touchHole hNf P S_nt e} → G,
          restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
            pairDeficit L.carrier.rep (W e₀)
              (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e₀) = 0 := fun y ↦ by
        rw [pairDeficit_covTreeRefField_touchPatch_zero_on_tree_or_hole L.carrier.rep hNf P S U
          (fun t ht ↦ canonicalCoarseRefField_tree_eq_one_orp hNf Vc ht) y e₀
          (Or.inr ⟨hSe0, htouch⟩), mul_zero]
      change ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
            pairDeficit L.carrier.rep (W e₀)
              (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e₀) ∂μ_rest ≤
          η_target * ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y ∂μ_rest
      rw [funext h0, MeasureTheory.integral_zero]
      exact mul_nonneg hη_pos.le hI_nn
    · -- Free non-tree link: gauge-rotate restDensity to U_tg and apply stopping-layer induction
      let U_tg := gaugeTransform4D (intraBlockTreeGauge hNf U) U
      have htree_tg : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_tg t = 1 := fun t ht ↦ by
        obtain ⟨t_idx, _, rfl⟩ := Finset.mem_image.mp ht
        exact intraBlockTreeGauge_fixes_tree hNf U t_idx
      obtain ⟨hden_eq, hnum_eq⟩ := restDensity_perLink_nonTree_eq_treeGauge G L.carrier.rep
        hNf a β P S Vc U U_ref e₀
      change ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y *
            pairDeficit L.carrier.rep (W e₀)
              (touchPatch hNf P S_nt U (holeRestriction hNf P S_nt W, y) e₀) ∂μ_rest ≤
          η_target * ∫ y, restDensity G L.carrier.rep hNf a β P S_nt Vc U y ∂μ_rest
      rw [hnum_eq, hden_eq]
      have hρ_num : (fun y ↦ restDensity G L.carrier.rep hNf a β P S_nt Vc
            (gaugeTransform4D (intraBlockTreeGauge hNf U) U) y *
          pairDeficit L.carrier.rep (U_ref e₀)
            (touchPatch hNf P S_nt (gaugeTransform4D (intraBlockTreeGauge hNf U) U)
              (holeRestriction hNf P S_nt U_ref, y) e₀)) =
          fun y ↦ restFactor G L.carrier.rep hNf a β P Vc
              (touchPatch hNf P S_nt U_tg (holeRestriction hNf P S_nt U_ref, y)) *
            pairDeficit L.carrier.rep (U_ref e₀)
              (touchPatch hNf P S_nt U_tg (holeRestriction hNf P S_nt U_ref, y) e₀) :=
        funext fun y ↦ congrArg (· * _)
          (restFactor_touchPatch_eq_restDensity G L.carrier.rep hNf a β P S_nt Vc U_tg
            (holeRestriction hNf P S_nt U_ref) y).symm
      have hρ_den : (fun y ↦ restDensity G L.carrier.rep hNf a β P S_nt Vc
            (gaugeTransform4D (intraBlockTreeGauge hNf U) U) y) =
          fun y ↦ restFactor G L.carrier.rep hNf a β P Vc
            (touchPatch hNf P S_nt U_tg (holeRestriction hNf P S_nt U_ref, y)) :=
        funext fun y ↦ (restFactor_touchPatch_eq_restDensity G L.carrier.rep hNf a β P S_nt Vc U_tg
          (holeRestriction hNf P S_nt U_ref) y).symm
      rw [hρ_num, hρ_den]
      have hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D (fineBlock4D hNf e₀.1) R_ind →
          S_nt e := fun e hnt_e hball_e ↦ by
        have hd1 : siteInfDist (fineBlock4D hNf e₀.1) (fineBlock4D hNf e.1) ≤ R_ind :=
          (Finset.mem_filter.mp hball_e).2
        rw [siteInfDist_symm] at hd1
        have hd2 : siteInfDist (fineBlock4D hNf e.1) z_seed ≤ 2 * (k - 1) * K + K + D₀ :=
          (siteInfDist_triangle _ (fineBlock4D hNf e₀.1) z_seed).trans (by dsimp [D₀]; omega)
        exact ⟨hS e hnt_e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_seed, hz_seed, hd2⟩),
          hnt_e⟩
      have hVc_ball : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D (fineBlock4D hNf e₀.1) (R_ind + 1) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc_b ↦ by
        have hd1 : siteInfDist (fineBlock4D hNf e₀.1) P_c.1 ≤ R_ind + 1 :=
          (Finset.mem_filter.mp hPc_b).2
        rw [siteInfDist_symm] at hd1
        have hd2 : siteInfDist P_c.1 z_seed ≤ 2 * (k - 1) * K + K + D₀ + 4 :=
          (siteInfDist_triangle _ (fineBlock4D hNf e₀.1) z_seed).trans (by dsimp [D₀]; omega)
        exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_seed, hz_seed, hd2⟩)
      exact hind hNf P S_nt (fun _ h ↦ h.2) Vc U_tg htree_tg htr htouch hS_ball
        hTc_nn hTc_le hβ hVc_ball

/-- **`ORP3` (`oneRung_connectedBadPocket_le`).**
    Task A2 EXIT — Part (c) of Plan §3 with zero hypothesis on Wilson's weight: at a fixed smooth
    coarse field `Vc` on `regCollarBlocks (cube4 M_c) (2 * (k - 1) * K + K + D₀ + 4) Ω_seed`, for
    every decidable slice `S` holding the non-tree links of
    `regCollarBlocks (cube4 M_c) (2 * (k - 1) * K + K + D₀) Ω_seed`, every exterior configuration
    `U`, and every `β ≥ β_c`, the one-rung conditional expectation `stepSetCondExpect` of
    `existsConnectedBadPocketSection` is at most `|Ω_seed| * ((2 K + 1)^8 * (2 * q₀))^k` with
    `0 < q₀`, `2 * q₀ ≤ exp(-(c_gain * β / 4))`, and `(2 K + 1)^8 * (2 * q₀) < 1`. -/
theorem oneRung_connectedBadPocket_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    (K : ℕ) :
    ∃ (D₀ : ℕ) (δ_f δ_w c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < δ_f ∧ 256 * δ_f < δ_w ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {M_c : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
        (Ω_seed : Finset (Site4D (cube4 M_c))) {k : ℕ} (_hk : 1 ≤ k)
        (_hM_c : 2 * (2 * (k - 1) * K + K + D₀ + 4) + 1 < M_c)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks (cube4 M_c) (2 * (k - 1) * K + K + D₀) Ω_seed → S e)
        (Vc : Link4D (cube4 M_c) → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hcap : 12 * (2 * ((2 * (k - 1) * K + K + D₀ + 4 : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((2 * (k - 1) * K + K + D₀ + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (_hVc : ∀ P_c : Plaquette4D (cube4 M_c),
          P_c.1 ∈ regCollarBlocks (cube4 M_c) (2 * (k - 1) * K + K + D₀ + 4) Ω_seed →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (U : Link4D Nf → G),
        ∃ q₀ : ℝ, 0 < q₀ ∧ 2 * q₀ ≤ Real.exp (-(c_gain * β / 4)) ∧
          (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀) < 1 ∧
          stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq (a_ker * β) β S
              ((existsConnectedBadPocketSection
                (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
                K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
            (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀)) ^ k := by
  let d := L.repDim
  have hd_ge2 : 2 ≤ d := L.hrepDim
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hd_ge2)
  have ha_le1 : a_ker ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      have hsq : (2 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd2 2
      linarith only [hsq]
    exact ha_max.trans (div_le_one_of_le₀ h1 (by positivity))
  obtain ⟨δ_f, δ_w, c_gain, hδf_pos, hgap_lt, hcg_pos, hcg_scale, hPL_gen⟩ :=
    pocketPerLinkMeanDistanceAtSizeHyp_holds L ha_pos ha_max
  obtain ⟨η_target, hη_def⟩ : ∃ x : ℝ, x = c_gain / 12000000 := ⟨_, rfl⟩
  have hη_pos : 0 < η_target := by rw [hη_def]; exact div_pos hcg_pos (by norm_num)
  obtain ⟨D₀, T_c_max_1, β₀, hD0_pos, hTc1_pos, hβ0_ge1, hPL⟩ := hPL_gen hη_pos
  obtain ⟨T_c_max, hTc_def⟩ : ∃ x : ℝ, x = min T_c_max_1 (c_gain / 30720) := ⟨_, rfl⟩
  have hTc_max_pos : 0 < T_c_max := by
    rw [hTc_def]; exact lt_min hTc1_pos (div_pos hcg_pos (by norm_num))
  obtain ⟨ε_net, hε_def⟩ : ∃ x : ℝ, x = c_gain / 160000 := ⟨_, rfl⟩
  have hεnet_pos : 0 < ε_net := by rw [hε_def]; exact div_pos hcg_pos (by norm_num)
  obtain ⟨M_net, hMnet_def⟩ : ∃ n : ℕ,
      n = Nat.ceil (2 * (d : ℝ) / Real.sqrt ε_net) + 1 := ⟨_, rfl⟩
  have hMnet_pos : 0 < M_net := by rw [hMnet_def]; exact Nat.succ_pos _
  have hMε_net : 4 * (d : ℝ) ^ 2 < ε_net * (M_net : ℝ) ^ 2 := by
    have hsq_pos : 0 < Real.sqrt ε_net := Real.sqrt_pos.mpr hεnet_pos
    have hlt : 2 * (d : ℝ) / Real.sqrt ε_net < (M_net : ℝ) := by
      rw [hMnet_def]; push_cast
      have hc := Nat.le_ceil (2 * (d : ℝ) / Real.sqrt ε_net)
      linarith only [hc]
    have hmul : 2 * (d : ℝ) < (M_net : ℝ) * Real.sqrt ε_net := (div_lt_iff₀ hsq_pos).mp hlt
    have hsq := pow_lt_pow_left₀ hmul (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hεnet_pos.le] at hsq
    linarith only [hsq]
  obtain ⟨K_pre, hKpre_def⟩ : ∃ x : ℝ,
      x = 2 * (Real.exp 1 * (4 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ 8 *
        ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 := ⟨_, rfl⟩
  have hKpre_pos : 0 < K_pre := by rw [hKpre_def]; positivity
  obtain ⟨β_poly, hβpoly_1, hβpoly_le⟩ := poly_mul_exp_neg_le_exp_half_orp2b
    (8 * (d * (d * 2))) hKpre_pos ha_pos.le (div_pos hcg_pos (by norm_num : (0 : ℝ) < 2))
  obtain ⟨β_K, hβK_def⟩ : ∃ x : ℝ,
      x = (4 * Real.log (((2 * K + 1) ^ 8 : ℕ) : ℝ) + 4) / c_gain := ⟨_, rfl⟩
  obtain ⟨β_c, hβc_def⟩ : ∃ x : ℝ, x = max β₀ (max β_poly β_K) := ⟨_, rfl⟩
  have hβc_ge1 : 1 ≤ β_c := by rw [hβc_def]; exact hβ0_ge1.trans (le_max_left _ _)
  refine ⟨D₀, δ_f, δ_w, c_gain, T_c_max, β_c, hD0_pos, hδf_pos, hgap_lt, hcg_pos,
    hTc_max_pos, hβc_ge1, ?_⟩
  intro M_c _ Nf _ hNf Ω_seed k hk _hMc S _ hS Vc T_c hTc_nn hTc_le _hcap hVc β hβ U
  have hβ_val : max β₀ (max β_poly β_K) ≤ β := hβc_def ▸ hβ
  have hTc_val : T_c ≤ min T_c_max_1 (c_gain / 30720) := hTc_def ▸ hTc_le
  have hβ0 : β₀ ≤ β := (le_max_left _ _).trans hβ_val
  have hβ_p : β_poly ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_val
  have hβ_K : β_K ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ_val
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_ge1.trans hβ)
  let a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ_pos.le
  have ha_β : a ≤ β := by
    dsimp [a]; exact (mul_le_mul_of_nonneg_right ha_le1 hβ_pos.le).trans_eq (one_mul β)
  let t₀ : ℝ := 384 * β * T_c
  let γ_m : ℝ := (c_gain / 40) * β
  have hγ_pos : 0 < γ_m := by dsimp [γ_m]; positivity
  let C₁ : ℝ := 2 * ((1 + (1 : ℝ)) * t₀ +
    (1 + (1 : ℝ)) * ((24576 * β + 114688 * a) * η_target) + γ_m)
  obtain ⟨q₀, hq0_def⟩ : ∃ x : ℝ,
      x = (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
        Real.exp ((1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
          (1 + (1 : ℝ)) * C₁ - min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M_net : ℝ) ^ (d * (d * 2))) ^ 128 := ⟨_, rfl⟩
  have hq0_pos : 0 < q₀ := by rw [hq0_def]; positivity
  have h2q0_le : 2 * q₀ ≤ Real.exp (-(c_gain * β / 4)) := by
    have hexp_arg : (1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
          (1 + (1 : ℝ)) * C₁ - min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
        -(c_gain / 2 * β) := by
      rw [hcg_scale hβ_pos.le]
      have hTc_cg : T_c ≤ c_gain / 30720 := hTc_val.trans (min_le_right _ _)
      have m_t0 : 8 * t₀ ≤ (1 / 10 : ℝ) * (c_gain * β) := by
        dsimp only [t₀]
        have hm := mul_le_mul_of_nonneg_left hTc_cg
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3072) hβ_pos.le)
        have hrw : 3072 * β * (c_gain / 30720) = (1 / 10 : ℝ) * (c_gain * β) := by ring
        have hlhs : 8 * (384 * β * T_c) = 3072 * β * T_c := by ring
        linarith only [hm, hrw, hlhs]
      have m_eta : 8 * ((24576 * β + 114688 * a) * η_target) ≤ (1 / 10 : ℝ) * (c_gain * β) := by
        have hm1 : 24576 * β + 114688 * a ≤ 139264 * β := by linarith only [ha_β]
        have hm2 := mul_le_mul_of_nonneg_right hm1 hη_pos.le
        rw [hη_def] at hm2 ⊢
        have hrhs : 8 * (139264 * β * (c_gain / 12000000)) ≤ (1 / 10 : ℝ) * (c_gain * β) := by
          have hpos : 0 ≤ c_gain * β := mul_nonneg hcg_pos.le hβ_pos.le
          have heq : 8 * (139264 * β * (c_gain / 12000000)) =
              (1114112 / 12000000 : ℝ) * (c_gain * β) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by norm_num) hpos
        exact (mul_le_mul_of_nonneg_left hm2 (by norm_num)).trans hrhs
      have m_eps : 2 * ((16 * β * 384 + 112 * a * 8) * ε_net) ≤ (1 / 10 : ℝ) * (c_gain * β) := by
        have hm1 : 16 * β * 384 + 112 * a * 8 ≤ 7040 * β := by linarith only [ha_β]
        have hm2 := mul_le_mul_of_nonneg_right hm1 hεnet_pos.le
        rw [hε_def] at hm2 ⊢
        have hrhs : 2 * (7040 * β * (c_gain / 160000)) ≤ (1 / 10 : ℝ) * (c_gain * β) := by
          have hpos : 0 ≤ c_gain * β := mul_nonneg hcg_pos.le hβ_pos.le
          have heq : 2 * (7040 * β * (c_gain / 160000)) =
              (14080 / 160000 : ℝ) * (c_gain * β) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by norm_num) hpos
        exact (mul_le_mul_of_nonneg_left hm2 (by norm_num)).trans hrhs
      have hlhs_eq : (1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
            (1 + (1 : ℝ)) * C₁ - c_gain * β =
          2 * ((16 * β * 384 + 112 * a * 8) * ε_net) + 8 * t₀ +
            8 * ((24576 * β + 114688 * a) * η_target) - (9 / 10 : ℝ) * (c_gain * β) := by
        dsimp only [C₁, γ_m]; ring
      have hrhs_eq : -(c_gain / 2 * β) = -(1 / 2 : ℝ) * (c_gain * β) := by ring
      have hcb_nn : 0 ≤ c_gain * β := mul_nonneg hcg_pos.le hβ_pos.le
      rw [hlhs_eq, hrhs_eq]
      linarith only [m_t0, m_eta, m_eps, hcb_nn]
    have hq_rw : 2 * q₀ ≤ K_pre * (1 + a_ker * β) ^ (8 * (d * (d * 2))) *
        Real.exp (-(c_gain / 2 * β)) := by
      have hpre_eq : 2 * ((Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
            ((M_net : ℝ) ^ (d * (d * 2))) ^ 128) =
          K_pre * (1 + a_ker * β) ^ (8 * (d * (d * 2))) := by
        rw [hKpre_def]; dsimp only [a]
        rw [mul_pow (4 * (d : ℝ) ^ 3) (1 + a_ker * β) (d * (d * 2)),
          mul_pow (Real.exp 1) _ 8, mul_pow ((4 * (d : ℝ) ^ 3) ^ _) _ 8, ← pow_mul]
        ring
      have h1 : 2 * q₀ =
          (2 * ((Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
            ((M_net : ℝ) ^ (d * (d * 2))) ^ 128)) *
          Real.exp ((1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
            (1 + (1 : ℝ)) * C₁ - min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) := by
        rw [hq0_def]; ring
      rw [h1, hpre_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    exact hq_rw.trans ((hβpoly_le hβ_p).trans_eq (by congr 1; ring))
  have hprod_lt1 : (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀) < 1 := by
    have hK8_pos : (0 : ℝ) < (((2 * K + 1) ^ 8 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos (2 * K)))
    have hlog_le : Real.log (((2 * K + 1) ^ 8 : ℕ) : ℝ) + 1 ≤ c_gain * β / 4 := by
      rw [hβK_def] at hβ_K
      have h1 := (div_le_iff₀ hcg_pos).mp hβ_K
      linarith only [h1]
    calc (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀)
        ≤ (((2 * K + 1) ^ 8 : ℕ) : ℝ) * Real.exp (-(c_gain * β / 4)) :=
          mul_le_mul_of_nonneg_left h2q0_le hK8_pos.le
      _ = Real.exp (Real.log (((2 * K + 1) ^ 8 : ℕ) : ℝ) - c_gain * β / 4) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hK8_pos]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hlog_le])
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  -- Uniform bound on nonTreeSubSlice hNf S at every U', lifted to S via tower law
  let f_ind : (Link4D Nf → G) → ℝ :=
    (existsConnectedBadPocketSection
      (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
      K Ω_seed k).indicator fun _ ↦ (1 : ℝ)
  have hf_m : Measurable f_ind :=
    measurable_const.indicator (measurableSet_existsConnectedBadPocketSection
      (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
      (fun z ↦ (measurableSet_cellBadStepEvent L hNf δ_f δ_w z).preimage
        (measurable_const.prodMk measurable_id)) K Ω_seed k)
  have hf_b : ∀ U' : Link4D Nf → G, |f_ind U'| ≤ 1 := fun U' ↦ by
    dsimp only [f_ind]
    by_cases h : U' ∈ existsConnectedBadPocketSection
        (fun z ↦ {U'' : Link4D Nf → G | (Vc, U'') ∈ cellBadStepEvent L hNf δ_f δ_w z})
        K Ω_seed k
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  have hunif : ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq a β
          (nonTreeSubSlice hNf S) f_ind Vc U' ≤
        (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 * q₀)) ^ k := fun U' ↦ by
    have hPL_U' := hPL hNf K Ω_seed hk S hS Vc hTc_nn
      (hTc_val.trans (min_le_left _ _)) hVc hβ0 U'
    rw [hq0_def]
    exact stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize
      L hNf ha_nn hβ_pos.le hδf_pos.le hgap_lt.le hMnet_pos hMε_net
      zero_lt_one (mul_one (1 : ℝ)) (nonTreeSubSlice hNf S) Vc U' K Ω_seed
      hη_pos.le hγ_pos le_rfl hk hPL_U'
  have hbd_S := stepSetCondExpect_le_of_nonTreeSubSlice_uniform G hNf
    (continuous_charPlaq G L.carrier.rep) a β S hf_m hf_b Vc hunif U
  exact ⟨q₀, hq0_pos, h2q0_le, hprod_lt1, hbd_S⟩

end

end Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
