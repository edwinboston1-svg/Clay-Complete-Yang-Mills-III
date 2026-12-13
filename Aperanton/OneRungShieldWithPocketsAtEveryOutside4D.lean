/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
import Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
import Aperanton.OneRungFourPointRatioEnlargement4D
import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
import Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
import Aperanton.KoteckyPreissSymanzikDress4D
import Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
import Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
import Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D

/-!
# The Shield of One Rung on the Lattice with Pockets at Every Outside

## What it binds

The one-rung conditional mean and wide-slice reference pickup of the stapled block-step density
at a fixed coarse field, the punctured ring-group chart density of Root 940, the nested clean-ball
and stride-annulus class tower of Roots 914, 921, 922, 928, 930, 932, and the unconditional
single-rung connected bad-pocket bound of Task A2.

## What the module proves

* **Section 1 (OSWP1, Task A3 Step 1 beds in the kernel)**:
  * `flatLayered_zeroShell_fading_zero_bed`: when an intermediate shell of a flat layered chart
    density has zero dimension, the innermost-shell box expectation is identically equal across
    any two outer boundary potentials (zero transmission).
  * `puncturedAlternatingShells_zero_fading_bed`: on a punctured annulus when shell 1 lies in the
    frozen hole set (in particular when every odd shell is a frozen hole), shell 1 has dimension 0
    and any two outer configurations agreeing up to the outer radius produce identical
    innermost-shell box expectations.
  * `rho_one_chart_response_pos_bed`: on the 1D harmonic chart box, tilting the outer boundary
    shifts the centre coordinate mean strictly positively, refuting zero fading at radius 1.
* **Section 2 (OSWP2, Task A3 SWITCH — kernel ratio on the chart/good event only)**:
  * `collar2ProjField`: projection of a fine field onto the 2-collar of a region with the
    canonical fine field outside.
  * `oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent`: Root 953's core-perturbation theorem
    with the kernel ratio asked exclusively on a measurable good event, adding twice the pickup
    bound times the 2-collar-projected complement weights under the two coarse fields.
  * `wideSliceRefPickup_interiorCoarse_diff_le_of_chartEvent_with_pockets`: welds
    `oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent` directly with Task A2's connected
    bad-pocket bound on regional non-tree slices.
* **Section 3 (OSWP3, Task A3 EXIT — Part (a) of Plan Section 3)**:
  * `strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`: slice-size-free and all-outside
    joint rough weight across well-spaced stride groups via backward non-tree regional
    factorization and Task A2.
  * `oneRung_strideGroups_shield_all_outsides`: multi-group stride all-outside wide-slice shield
    via the class tower over wide slices and Root 922's closed-form contraction.
  * `oneRung_fatBall_shield_all_outsides`: single-ball all-outside wide-slice shield around the
    wide-slice reference pickup with zero slice-size factor and zero flat-ring premise.
  * `oneRung_mean_near_refPickup_all_outsides`: Part (a) of the rung tool — for every decidable
    slice holding the ball slice of radius plus buffer, every coarse field smooth on the ball's
    collar, every outside configuration, and every bounded core pickup Lipschitz in the innermost
    chart coordinates, the one-rung conditional mean is within an exponential-in-radius multiple
    of the wide-slice reference pickup, with constants free of the coupling and free of the slice.

## Domain of the theorems

`flatLayered_zeroShell_fading_zero_bed` and `rho_one_chart_response_pos_bed` hold on arbitrary
real boxes (`a < b`). `oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent` holds for all
compact second-countable groups and continuous class functions on doubled 4D tori. All remaining
theorems hold for all compact connected simple Lie groups on doubled 4D tori with tied kernel
ratio `0 < a_ker <= 1 / (10 ^ 17 * d ^ 2)`.
GRADE AT ENTRY (2026-12-09, the desk; root 1008; the text read has the digest
547447523 194837). THE MODULE IS THE OTHER SESSION'S TASK A3 OF THE PLAN OF THE SEVEN
STATEMENTS. IT ENDS THROUGH THE TASK'S SWITCH. ITS LAST STATEMENT CARRIES THE NAME OF PART (a)
OF THE RUNG TOOL AND TWO CONDITIONS THE PLAN'S TYPED PART (a) DOES NOT HAVE: THE RADIUS AT
MOST c_sw beta, AND A PICKUP THAT IS LIPSCHITZ IN THE CHART.

WHAT IT BINDS. The one-rung conditional mean stepSetCondExpect of a slice of fine links, the
reference pickups oneRungRefPickup and wideSliceRefPickup, the canonical fine field of a
coarse field, the chart density of a punctured ring group with its constants
kappaStapledChart, annulusCleanCrossConst and chainSlopeConst (root 940), the class tower of
the clean ball and the stride groups with their cutoffs cleanBallGroupCutoff4D,
strideAnnulusGroupCutoff4D and roughRangeProd (roots 914, 921, 922, 928, 930, 932), the bad
cells cellBadStepEvent and part (c) of the rung tool (root 1006).

WHAT IT PROVES.
(1) OSWP1, the beds (flatLayered_zeroShell_fading_zero_bed,
    puncturedAlternatingShells_zero_fading_bed, rho_one_chart_response_pos_bed): when one
    shell of a flat layered chart density has dimension 0, the innermost mean is the same
    for any two outer potentials; on a punctured annulus whose shell 1 lies in the hole that
    shell has dimension 0 and two outsides that agree up to the outer radius give the same
    innermost mean; on the one-dimensional harmonic box a tilt of the boundary moves the
    mean of the centre coordinate by a positive amount (no zero fading at radius 1).
(2) OSWP2, the SWITCH (collar2ProjField,
    oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent,
    wideSliceRefPickup_interiorCoarse_diff_le_of_chartEvent_with_pockets): for two coarse
    fields that agree on the ring of a region, FROM the ratio of the kernels of the active
    links within exp(+-delta) ON A MEASURABLE GOOD EVENT: the reference pickups of a pickup
    bounded by B that reads the collar of width 2 differ by at most B (exp(2 delta) - 1)
    plus 2 B times the weights of the complement of the collar-projected event at the two
    fields. On the cubic doubled tori, FROM that ratio on the event of no bad cell on the
    collar of width 1, coarse fields within delta_w / 4 on the active links and with small
    plaquettes: the wide-slice reference pickups differ by at most B (exp(2 delta) - 1) plus
    4 B times the number of cells of the collar times exp(-c_gain beta / 4).
(3) OSWP3 (strideGroups_jointRough_allOutsides_freeOfSlice_le_pow,
    oneRung_strideGroups_shield_all_outsides, oneRung_fatBall_shield_all_outsides,
    oneRung_mean_near_refPickup_all_outsides). THE JOINT ROUGH WEIGHT: on every doubled
    torus, at every outside and free of the slice, the conditional mean of the product of
    the rough cutoffs of the stride groups a..b is at most (g 2 q_0)^(b - a), and with the
    complement of the clean ball (g 2 q_0)^(k + 1), g a bound of the sizes of the groups'
    collars and 2 q_0 at most exp(-c_gain beta / 4). THE SHIELD OF K STRIDE GROUPS: FROM a
    bound delta_max of the chart slope of every group and
    (1 + 2 exp(delta_max)) g exp(-c_gain beta / 4) at most 1/2, the conditional mean of a
    core pickup is within 2 eps_1 + 4 B (4 exp(delta_max) (exp(delta_max) - 1) +
    ((1 + 2 exp(delta_max)) p_rough)^(K + 1)) of the wide-slice reference pickup, eps_1 the
    fading of the chart of the ball and p_rough = g exp(-c_gain beta / 4). THE SHIELD OF
    ONE BALL: on every doubled torus, for a slice that holds the ball of radius n + D_0 + 4
    and a coarse field with small plaquettes four cells further, the difference is at most
    2 eps_1 + 4 B (2 n + 9)^4 exp(-c_gain beta / 4). THE STATEMENT WITH THE NAME OF PART
    (a): there are D_sh, r_sf, c_sw, T_c_max, beta_sh, C_sh and theta_sh < 1 with: on the
    cubic doubled tori, for rho >= 1 with rho at most c_sw beta, beta >= beta_sh, a slice
    that holds the ball of radius rho + D_sh, a coarse field with plaquettes at most
    T_c <= T_c_max on the ball of radius rho + D_sh + 4, EVERY outside, and a pickup of the
    core cell that is continuous, bounded by B, unchanged by the gauge moves that are
    trivial on the coarse sites and Lipschitz with the constant C_lip B in the innermost
    chart coordinates: the conditional mean is within B C_sh theta_sh^rho of the wide-slice
    reference pickup. theta_sh and C_sh do not read beta or the slice; C_sh reads C_lip.

HOW IT MEETS THE OTHER ROOTS. Task A3's mechanism (a clean group contracts, a rough group
passes, the weight of a rough group from Task A2) is (3)'s second statement, with its terms
written out. The task's SWITCH was taken: root 953's kernel ratio is asked on the chart
event only (2), and the complement enters with the pocket weight of root 1006. The last
statement is the plan's part (a) with two more conditions. THE RADIUS: the pocket term
4 B (2 rho + 9)^4 exp(-c_gain beta / 4) of the one-ball shield does not fall with the radius,
so it is below theta^rho only for rho at most c_sw beta (c_sw = c_gain / 8); the form whose
pocket term falls with the number of groups is the stride-group shield. THE PICKUP: local to
the core cell, gauge invariant, Lipschitz in the chart. The consumer (Task A5, the telescope
of root 953 in root 966's form) reads part (a) at its pad radii and on its rung pickups:
whether those radii are below c_sw beta_j and those pickups Lipschitz in the chart is read
there. The count read from root 961 stays seven; R2 stays at 1 of 4 until that reading.

ITS STRENGTH. The joint rough weight, the one-ball shield and the last statement take no
named hypothesis and no hypothesis on the weight. The stride-group shield takes delta_max
and the half bound as hypotheses; (2) takes the kernel ratio on the event. The last
statement carries three hypotheses its proof does not read (rho >= 1, the size of the
torus, a cap of T_c against the logarithm radius). READ AT THE DESK AT ENTRY: the ten public
statements are read in full and the proof of the last one to its end; the 16 private lemmas
at their names.

THE DOMAIN OF THE THEOREMS. The first and third beds on real boxes; (2)'s first statement
for every compact second countable group and continuous plaquette function on doubled tori;
the rest for every compact connected simple Lie group with a_ker in (0, 1 / (10^17 d^2)],
the joint rough weight and the two shields on every doubled torus, the pocket-welded switch
and the last statement on the cubic ones.

THE CONTROL WORKS: the false claim (the shift of the centre mean of the harmonic box at
radius 1 under a tilt at most 0; the module's law gives a positive shift) is rejected with a
type mismatch at the claim, after the statement with the positive shift is taken from the
module's law. The probe (four known answers on SU(2) and the harmonic box) takes instances
of the module's statements. The probe's first run (the module absent) is on record in the
staging folder.
-/

set_option autoImplicit false

namespace Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D

noncomputable section

/-! ## Section 1 (`OSWP1`): Step 1 Beds in the Kernel -/

private lemma boxProbExpect_split_add_indep_oswp1 {D_in D_out : ℕ} {a b : ℝ} (hlt : a < b)
    {W₁ W₀ : (Fin (D_in + D_out) → ℝ) → ℝ}
    (hW₁ : Continuous W₁) (hW₀ : Continuous W₀)
    {f_in : (Fin D_in → ℝ) → ℝ} {g₁ g₀ : (Fin D_out → ℝ) → ℝ}
    (hsplit₁ : ∀ (u : Fin D_in → ℝ) (v : Fin D_out → ℝ), W₁ (Fin.append u v) = f_in u + g₁ v)
    (hsplit₀ : ∀ (u : Fin D_in → ℝ) (v : Fin D_out → ℝ), W₀ (Fin.append u v) = f_in u + g₀ v)
    {φ : (Fin (D_in + D_out) → ℝ) → ℝ} {φ_in : (Fin D_in → ℝ) → ℝ}
    (hφ : Continuous φ) (hφ_in : Continuous φ_in)
    (hφ_app : ∀ (u : Fin D_in → ℝ) (v : Fin D_out → ℝ), φ (Fin.append u v) = φ_in u) :
    boxProbExpect (D_in + D_out) a b W₁ φ = boxProbExpect (D_in + D_out) a b W₀ φ := by
  let u₀ : Fin D_in → ℝ := fun _ ↦ 0
  let v₀ : Fin D_out → ℝ := fun _ ↦ 0
  have hg₁_c : Continuous g₁ := by
    have heq : g₁ = fun v ↦ W₁ (Fin.append u₀ v) - f_in u₀ := by
      funext v; linarith [hsplit₁ u₀ v]
    rw [heq]
    exact (hW₁.comp ((continuous_append_pair D_in D_out).comp
      (continuous_const.prodMk continuous_id))).sub continuous_const
  have hg₀_c : Continuous g₀ := by
    have heq : g₀ = fun v ↦ W₀ (Fin.append u₀ v) - f_in u₀ := by
      funext v; linarith [hsplit₀ u₀ v]
    rw [heq]
    exact (hW₀.comp ((continuous_append_pair D_in D_out).comp
      (continuous_const.prodMk continuous_id))).sub continuous_const
  have hf_c : Continuous f_in := by
    have heq : f_in = fun u ↦ W₁ (Fin.append u v₀) - g₁ v₀ := by
      funext u; linarith [hsplit₁ u v₀]
    rw [heq]
    exact (hW₁.comp ((continuous_append_pair D_in D_out).comp
      (continuous_id.prodMk continuous_const))).sub continuous_const
  have hfactor : ∀ (W : (Fin (D_in + D_out) → ℝ) → ℝ) (g : (Fin D_out → ℝ) → ℝ),
      Continuous W → Continuous g →
      (∀ u v, W (Fin.append u v) = f_in u + g v) →
      boxProbExpect (D_in + D_out) a b W φ = boxProbExpect D_in a b f_in φ_in :=
    fun W g hWc hgc hsp ↦ by
      unfold boxProbExpect
      have hEf : Continuous fun u : Fin D_in → ℝ ↦ Real.exp (-f_in u) :=
        Real.continuous_exp.comp hf_c.neg
      have hEg : Continuous fun v : Fin D_out → ℝ ↦ Real.exp (-g v) :=
        Real.continuous_exp.comp hgc.neg
      have hEW : Continuous fun z : Fin (D_in + D_out) → ℝ ↦ Real.exp (-W z) :=
        Real.continuous_exp.comp hWc.neg
      have hZg_pos : 0 < boxIterIntegral D_out a b (fun v ↦ Real.exp (-g v)) :=
        boxPartition_pos hlt hgc
      have hnum_split := boxIterIntegral_append_split hlt.le D_in D_out
        (f := fun z ↦ φ z * Real.exp (-W z)) (hφ.mul hEW)
      have hden_split := boxIterIntegral_append_split hlt.le D_in D_out
        (f := fun z ↦ Real.exp (-W z)) hEW
      have hnum_in : (fun u : Fin D_in → ℝ ↦
            boxIterIntegral D_out a b (fun v ↦
              φ (Fin.append u v) * Real.exp (-W (Fin.append u v)))) =
          fun u ↦ boxIterIntegral D_out a b (fun v ↦ Real.exp (-g v)) *
            (φ_in u * Real.exp (-f_in u)) := by
        funext u
        have heq : (fun v : Fin D_out → ℝ ↦
              φ (Fin.append u v) * Real.exp (-W (Fin.append u v))) =
            fun v ↦ (φ_in u * Real.exp (-f_in u)) * Real.exp (-g v) := by
          funext v; rw [hφ_app u v, hsp u v, neg_add, Real.exp_add, mul_assoc]
        rw [heq, boxIterIntegral_const_mul' hlt.le D_out _ hEg, mul_comm]
      have hden_in : (fun u : Fin D_in → ℝ ↦
            boxIterIntegral D_out a b (fun v ↦ Real.exp (-W (Fin.append u v)))) =
          fun u ↦ boxIterIntegral D_out a b (fun v ↦ Real.exp (-g v)) *
            Real.exp (-f_in u) := by
        funext u
        have heq : (fun v : Fin D_out → ℝ ↦ Real.exp (-W (Fin.append u v))) =
            fun v ↦ Real.exp (-f_in u) * Real.exp (-g v) := by
          funext v; rw [hsp u v, neg_add, Real.exp_add]
        rw [heq, boxIterIntegral_const_mul' hlt.le D_out _ hEg, mul_comm]
      rw [hnum_split, hden_split, hnum_in, hden_in,
        boxIterIntegral_const_mul' hlt.le D_in _
          (f := fun u ↦ φ_in u * Real.exp (-f_in u)) (hφ_in.mul hEf),
        boxIterIntegral_const_mul' hlt.le D_in _ hEf,
        mul_div_mul_left _ _ hZg_pos.ne']
  rw [hfactor W₁ g₁ hW₁ hg₁_c hsplit₁, hfactor W₀ g₀ hW₀ hg₀_c hsplit₀]

private lemma flatSplitAtZeroShell_exists_oswp1 (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B₁ B₀ : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (k₀ : ℕ) (hD0 : D k₀ = 0) :
    ∀ (d : ℕ) (J : (Fin (D (k₀ + d + 1)) → ℝ) → ℝ),
      ∃ (D_in : ℕ) (e_sp : Fin (flatDim D (k₀ + d + 1)) ≃ Fin (D_in + flatDim D k₀))
        (f_in : (Fin D_in → ℝ) → ℝ) (head_in : (Fin D_in → ℝ) → Fin (D (k₀ + d + 1)) → ℝ),
        Continuous head_in ∧
        (∀ (u : Fin D_in → ℝ) (v : Fin (flatDim D k₀) → ℝ),
          flatHead D (k₀ + d + 1) (fun j ↦ Fin.append u v (e_sp j)) = head_in u) ∧
        (∀ (u : Fin D_in → ℝ) (v : Fin (flatDim D k₀) → ℝ),
          J (flatHead D (k₀ + d + 1) (fun j ↦ Fin.append u v (e_sp j))) +
              flatLayeredDensity D A B₁ (k₀ + d + 1) t (fun j ↦ Fin.append u v (e_sp j)) =
            f_in u + flatLayeredDensity D A B₁ k₀ t v) ∧
        (∀ (u : Fin D_in → ℝ) (v : Fin (flatDim D k₀) → ℝ),
          J (flatHead D (k₀ + d + 1) (fun j ↦ Fin.append u v (e_sp j))) +
              flatLayeredDensity D A B₀ (k₀ + d + 1) t (fun j ↦ Fin.append u v (e_sp j)) =
            f_in u + flatLayeredDensity D A B₀ k₀ t v)
  | 0, J => by
      let x₀ : Fin (D k₀) → ℝ := fun i ↦ Fin.elim0 (Fin.cast hD0 i)
      have hx₀ : ∀ x : Fin (D k₀) → ℝ, x = x₀ :=
        fun x ↦ funext fun i ↦ Fin.elim0 (Fin.cast hD0 i)
      refine ⟨D (k₀ + 1), Equiv.refl _, fun u ↦ J u + A k₀ u x₀, id, continuous_id,
        fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · exact flatHead_succ_append D k₀ u v
      · change J (flatHead D (k₀ + 1) (Fin.append u v)) +
            flatLayeredDensity D A B₁ (k₀ + 1) t (Fin.append u v) = _
        rw [flatHead_succ_append, flatLayeredDensity_succ_append, hx₀ (flatHead D k₀ v), add_assoc]
      · change J (flatHead D (k₀ + 1) (Fin.append u v)) +
            flatLayeredDensity D A B₀ (k₀ + 1) t (Fin.append u v) = _
        rw [flatHead_succ_append, flatLayeredDensity_succ_append, hx₀ (flatHead D k₀ v), add_assoc]
  | d + 1, J => by
      let m := k₀ + d + 1
      obtain ⟨D_in, e_sp, f_in, head_in, hhead_c, hhead_eq, hsp₁, hsp₀⟩ :=
        flatSplitAtZeroShell_exists_oswp1 D A B₁ B₀ t k₀ hD0 d (fun _ ↦ 0)
      let D_out := flatDim D k₀
      let e_raw : Fin (D (m + 1) + flatDim D m) ≃ Fin ((D (m + 1) + D_in) + D_out) :=
        finSumFinEquiv.symm.trans
          (((Equiv.refl (Fin (D (m + 1)))).sumCongr
            (e_sp.trans finSumFinEquiv.symm)).trans
            ((Equiv.sumAssoc (Fin (D (m + 1))) (Fin D_in) (Fin D_out)).symm.trans
              ((finSumFinEquiv.sumCongr (Equiv.refl (Fin D_out))).trans finSumFinEquiv)))
      let e_next : Fin (flatDim D (m + 1)) ≃ Fin ((D (m + 1) + D_in) + D_out) := e_raw
      let top_u : (Fin (D (m + 1) + D_in) → ℝ) → Fin (D (m + 1)) → ℝ :=
        fun u i ↦ u (Fin.castAdd D_in i)
      let bot_u : (Fin (D (m + 1) + D_in) → ℝ) → Fin D_in → ℝ :=
        fun u i ↦ u (Fin.natAdd (D (m + 1)) i)
      have htop_c : Continuous top_u :=
        continuous_pi fun i ↦ continuous_apply (Fin.castAdd D_in i)
      have hdecomp_z : ∀ (u : Fin (D (m + 1) + D_in) → ℝ) (v : Fin D_out → ℝ),
          (fun j : Fin (flatDim D (m + 1)) ↦ Fin.append u v (e_next j)) =
            Fin.append (top_u u) (fun k : Fin (flatDim D m) ↦ Fin.append (bot_u u) v (e_sp k)) := by
        intro u v; funext j
        change Fin.append u v (e_raw j) =
          Fin.append (top_u u) (fun k : Fin (flatDim D m) ↦ Fin.append (bot_u u) v (e_sp k)) j
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
        cases s with
        | inl i =>
            have hl : e_raw (finSumFinEquiv (Sum.inl i)) =
                finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i))) := by
              dsimp only [e_raw, Equiv.trans_apply]
              rw [finSumFinEquiv.symm_apply_apply]
              rfl
            rw [hl]
            simp only [finSumFinEquiv_apply_left, Fin.append_left]
            rfl
        | inr k =>
            have hr_rhs :
                Fin.append (top_u u)
                  (fun k' : Fin (flatDim D m) ↦ Fin.append (bot_u u) v (e_sp k'))
                  (finSumFinEquiv (Sum.inr k)) =
                Fin.append (bot_u u) v (e_sp k) := by
              rw [finSumFinEquiv_apply_right, Fin.append_right]
            rw [hr_rhs]
            obtain ⟨s2, hs2⟩ := finSumFinEquiv.surjective (e_sp k)
            cases s2 with
            | inl i2 =>
                have hr_lhs : e_raw (finSumFinEquiv (Sum.inr k)) =
                    finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i2))) := by
                  dsimp only [e_raw, Equiv.trans_apply]
                  rw [finSumFinEquiv.symm_apply_apply]
                  change finSumFinEquiv
                      ((finSumFinEquiv.sumCongr (Equiv.refl (Fin D_out)))
                        ((Equiv.sumAssoc (Fin (D (m + 1))) (Fin D_in) (Fin D_out)).symm
                          (Sum.inr (finSumFinEquiv.symm (e_sp k))))) =
                    finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i2)))
                  rw [← hs2, finSumFinEquiv.symm_apply_apply]
                  rfl
                rw [hr_lhs, ← hs2]
                simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left]
                exact (Fin.append_left (bot_u u) v i2).symm
            | inr i3 =>
                have hr_lhs : e_raw (finSumFinEquiv (Sum.inr k)) =
                    finSumFinEquiv (Sum.inr i3) := by
                  dsimp only [e_raw, Equiv.trans_apply]
                  rw [finSumFinEquiv.symm_apply_apply]
                  change finSumFinEquiv
                      ((finSumFinEquiv.sumCongr (Equiv.refl (Fin D_out)))
                        ((Equiv.sumAssoc (Fin (D (m + 1))) (Fin D_in) (Fin D_out)).symm
                          (Sum.inr (finSumFinEquiv.symm (e_sp k))))) =
                    finSumFinEquiv (Sum.inr i3)
                  rw [← hs2, finSumFinEquiv.symm_apply_apply]
                  rfl
                rw [hr_lhs, ← hs2]
                simp only [finSumFinEquiv_apply_right, Fin.append_right]
      refine ⟨D (m + 1) + D_in, e_next,
        fun u ↦ J (top_u u) + A m (top_u u) (head_in (bot_u u)) + f_in (bot_u u),
        top_u, htop_c, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · change flatHead D (m + 1) (fun j ↦ Fin.append u v (e_next j)) = top_u u
        rw [hdecomp_z u v, flatHead_succ_append]
      · change J (flatHead D (m + 1) (fun j ↦ Fin.append u v (e_next j))) +
            flatLayeredDensity D A B₁ (m + 1) t (fun j ↦ Fin.append u v (e_next j)) = _
        rw [hdecomp_z u v, flatHead_succ_append, flatLayeredDensity_succ_append,
          hhead_eq (bot_u u) v]
        have h1 := hsp₁ (bot_u u) v
        rw [zero_add] at h1
        dsimp only [m] at h1 ⊢
        linarith only [h1]
      · change J (flatHead D (m + 1) (fun j ↦ Fin.append u v (e_next j))) +
            flatLayeredDensity D A B₀ (m + 1) t (fun j ↦ Fin.append u v (e_next j)) = _
        rw [hdecomp_z u v, flatHead_succ_append, flatLayeredDensity_succ_append,
          hhead_eq (bot_u u) v]
        have h0 := hsp₀ (bot_u u) v
        rw [zero_add] at h0
        dsimp only [m] at h0 ⊢
        linarith only [h0]

/-- **`OSWP1` (`flatLayered_zeroShell_fading_zero_bed`).**
    Task A3 Step 1 bed (general flat-layered form): when an intermediate shell `k₀ ≤ n` has zero
    dimension `D k₀ = 0`, the innermost-shell `boxProbExpect` is identically equal across any two
    outer boundary potentials `B₁, B₀`. -/
theorem flatLayered_zeroShell_fading_zero_bed
    {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₁ B₀ : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ}
    (hB₁ : Continuous (B₁ t)) (hB₀ : Continuous (B₀ t))
    (n k₀ : ℕ) (hk₀ : k₀ ≤ n) (hD0 : D k₀ = 0)
    (hAc : ∀ k < n + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    {J G_in : (Fin (D (n + 1)) → ℝ) → ℝ}
    (hJ : Continuous J) (hG : Continuous G_in) :
    boxProbExpect (flatDim D (n + 1)) a b
        (fun z ↦ J (flatHead D (n + 1) z) + flatLayeredDensity D A B₁ (n + 1) t z)
        (fun z ↦ G_in (flatHead D (n + 1) z)) =
      boxProbExpect (flatDim D (n + 1)) a b
        (fun z ↦ J (flatHead D (n + 1) z) + flatLayeredDensity D A B₀ (n + 1) t z)
        (fun z ↦ G_in (flatHead D (n + 1) z)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = k₀ + d := Nat.exists_eq_add_of_le hk₀
  have hW₁_c : Continuous (fun z : Fin (flatDim D (k₀ + d + 1)) → ℝ ↦
      J (flatHead D (k₀ + d + 1) z) + flatLayeredDensity D A B₁ (k₀ + d + 1) t z) :=
    (hJ.comp (continuous_flatHead D (k₀ + d + 1))).add
      (continuous_flatLayeredDensity hB₁ (k₀ + d + 1) hAc)
  have hW₀_c : Continuous (fun z : Fin (flatDim D (k₀ + d + 1)) → ℝ ↦
      J (flatHead D (k₀ + d + 1) z) + flatLayeredDensity D A B₀ (k₀ + d + 1) t z) :=
    (hJ.comp (continuous_flatHead D (k₀ + d + 1))).add
      (continuous_flatLayeredDensity hB₀ (k₀ + d + 1) hAc)
  obtain ⟨D_in, e_sp, f_in, head_in, hhead_c, hhead_eq, hsp₁, hsp₀⟩ :=
    flatSplitAtZeroShell_exists_oswp1 D A B₁ B₀ t k₀ hD0 d J
  let W₁_sp : (Fin (D_in + flatDim D k₀) → ℝ) → ℝ :=
    fun w ↦ J (flatHead D (k₀ + d + 1) (fun j ↦ w (e_sp j))) +
      flatLayeredDensity D A B₁ (k₀ + d + 1) t (fun j ↦ w (e_sp j))
  let W₀_sp : (Fin (D_in + flatDim D k₀) → ℝ) → ℝ :=
    fun w ↦ J (flatHead D (k₀ + d + 1) (fun j ↦ w (e_sp j))) +
      flatLayeredDensity D A B₀ (k₀ + d + 1) t (fun j ↦ w (e_sp j))
  let φ_sp : (Fin (D_in + flatDim D k₀) → ℝ) → ℝ :=
    fun w ↦ G_in (flatHead D (k₀ + d + 1) (fun j ↦ w (e_sp j)))
  let φ_in : (Fin D_in → ℝ) → ℝ := fun u ↦ G_in (head_in u)
  have hre_c : Continuous
      (fun (w : Fin (D_in + flatDim D k₀) → ℝ) (j : Fin (flatDim D (k₀ + d + 1))) ↦
        w (e_sp j)) := continuous_pi fun j ↦ continuous_apply (e_sp j)
  have hre₁ := boxProbExpect_reindex hlt.le e_sp (W := W₁_sp) (φ := φ_sp)
    (hW₁_c.comp hre_c) ((hG.comp (continuous_flatHead D (k₀ + d + 1))).comp hre_c)
  have hre₀ := boxProbExpect_reindex hlt.le e_sp (W := W₀_sp) (φ := φ_sp)
    (hW₀_c.comp hre_c) ((hG.comp (continuous_flatHead D (k₀ + d + 1))).comp hre_c)
  have hcomp₁ : (fun x ↦ W₁_sp (fun j ↦ x (e_sp.symm j))) =
      fun z ↦ J (flatHead D (k₀ + d + 1) z) +
        flatLayeredDensity D A B₁ (k₀ + d + 1) t z := by
    funext z; dsimp only [W₁_sp]
    have hz : (fun j ↦ z (e_sp.symm (e_sp j))) = z := funext fun j ↦ by simp
    rw [hz]
  have hcomp₀ : (fun x ↦ W₀_sp (fun j ↦ x (e_sp.symm j))) =
      fun z ↦ J (flatHead D (k₀ + d + 1) z) +
        flatLayeredDensity D A B₀ (k₀ + d + 1) t z := by
    funext z; dsimp only [W₀_sp]
    have hz : (fun j ↦ z (e_sp.symm (e_sp j))) = z := funext fun j ↦ by simp
    rw [hz]
  have hcompφ : (fun x ↦ φ_sp (fun j ↦ x (e_sp.symm j))) =
      fun z ↦ G_in (flatHead D (k₀ + d + 1) z) := by
    funext z; dsimp only [φ_sp]
    have hz : (fun j ↦ z (e_sp.symm (e_sp j))) = z := funext fun j ↦ by simp
    rw [hz]
  rw [hcomp₁, hcompφ] at hre₁
  rw [hcomp₀, hcompφ] at hre₀
  rw [hre₁, hre₀]
  exact boxProbExpect_split_add_indep_oswp1 hlt (hW₁_c.comp hre_c) (hW₀_c.comp hre_c)
    (f_in := f_in) (g₁ := flatLayeredDensity D A B₁ k₀ t) (g₀ := flatLayeredDensity D A B₀ k₀ t)
    (fun u v ↦ hsp₁ u v) (fun u v ↦ hsp₀ u v)
    (φ := φ_sp) (φ_in := φ_in)
    ((hG.comp (continuous_flatHead D (k₀ + d + 1))).comp hre_c)
    (hG.comp hhead_c)
    (fun u v ↦ congrArg G_in (hhead_eq u v))

private lemma puncturedInnerPot_congr_inner_oswp1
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
    (V : Link4D Nc → G) :
    puncturedInnerPot L hNf z₀ r_in m H a β W_bg W_out₁ V =
      puncturedInnerPot L hNf z₀ r_in m H a β W_bg W_out₀ V := by
  funext y_m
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
      · simp only [hnt]
        by_cases hp : fineBlock4D hNf e_f.1 ∈ Λ_p
        · simp only [hp, ↓reduceDIte]
        · simp only [hp, ↓reduceDIte]
          exact congrArg (carrierOnto L)
            (hagree ⟨⟨e_f, hnt⟩, hp⟩ (hle.trans (Nat.le_add_right r_in m)))
      · simp only [hnt, ↓reduceDIte]
    unfold blockFibreGroupField; rw [hv]
  unfold puncturedInnerPot
  dsimp only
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

/-- **`OSWP1` (`puncturedAlternatingShells_zero_fading_bed`).**
    Task A3 Step 1 lattice bed: on `puncturedAnnulus4D z₀ r_in (n + 1) H` (`1 ≤ n`), whenever
    shell `1` is frozen inside `H` (in particular when every other shell `k % 2 = 1` is a frozen
    hole), `puncturedShellDim4D L hNf z₀ r_in (n + 1) H 1 = 0` and any two outer configurations
    `W_out₁, W_out₀` agreeing up to `r_in + (n + 1)` give identical innermost-shell `boxProbExpect`
    (`0` fading shift). -/
theorem puncturedAlternatingShells_zero_fading_bed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (hn : 1 ≤ n) (H : Finset (Site4D Nc))
    (hH_sh1 : ∀ w ∈ annulusBlockShell4D z₀ r_in (n + 1) 1, w ∈ H)
    {r_sf : ℝ} (hr : 0 < r_sf) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (V : Link4D Nc → G)
    (hagree : ∀ v : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H),
      siteInfDist z₀ (fineBlock4D hNf v.1.1.1) ≤ r_in + (n + 1) → W_out₁ v = W_out₀ v)
    (hW1 : Continuous (regStapledChartNegLogDensity L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) a β W_bg W_out₁ V))
    (hW0 : Continuous (regStapledChartNegLogDensity L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) a β W_bg W_out₀ V))
    {G_in : (Fin (puncturedShellDim4D L hNf z₀ r_in (n + 1) H (n + 1)) → ℝ) → ℝ}
    (hG : Continuous G_in) :
    let Λ_p := puncturedAnnulus4D z₀ r_in (n + 1) H
    let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
    let e := puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H
    D 1 = 0 ∧
    boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out₁ V)
        (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) =
      boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out₀ V)
        (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = 1 + d := Nat.exists_eq_add_of_le hn
  intro Λ_p D e
  have hsh_emp : puncturedShell4D z₀ r_in (1 + d + 1) H 1 = ∅ := by
    ext w
    simp only [puncturedShell4D, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
    exact fun hw ↦ not_not.mpr (hH_sh1 w hw)
  have hD1 : D 1 = 0 := by
    change regBlockFibreDim L hNf (puncturedShell4D z₀ r_in (1 + d + 1) H 1) = 0
    rw [hsh_emp]
    unfold regBlockFibreDim
    have hc : Fintype.card (NonTreeIn4D Nc Nf hNf (∅ : Finset (Site4D Nc))) = 0 := by
      rw [card_nonTreeIn4D_eq_fortyNine_mul hNf ∅, Finset.card_empty, mul_zero]
    rw [hc, zero_mul]
  refine ⟨hD1, ?_⟩
  have hlt : -r_sf < r_sf := by linarith
  let φ : (Fin (regBlockFibreDim L hNf Λ_p) → ℝ) → ℝ :=
    fun x_p ↦ G_in (flatHead D (1 + d + 1) (fun j ↦ x_p (e.symm j)))
  have hφ_c : Continuous φ :=
    hG.comp ((continuous_flatHead D (1 + d + 1)).comp
      (continuous_pi fun j ↦ continuous_apply (e.symm j)))
  rw [boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (1 + d + 1) H hr a β
      W_bg W_out₁ V hW1 hφ_c,
    boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (1 + d + 1) H hr a β
      W_bg W_out₀ V hW0 hφ_c]
  have hφ_re : (fun z : Fin (flatDim D (1 + d + 1)) → ℝ ↦ φ (fun i ↦ z (e i))) =
      fun z ↦ G_in (flatHead D (1 + d + 1) z) := by
    funext z; dsimp only [φ]
    have hz : (fun j ↦ z (e (e.symm j))) = z := funext fun j ↦ by simp
    rw [hz]
  rw [hφ_re]
  have hbg_eq : embedPuncturedToFullBg hNf z₀ r_in (1 + d + 1) H W_bg W_out₁ =
      embedPuncturedToFullBg hNf z₀ r_in (1 + d + 1) H W_bg W_out₀ := by
    funext u; unfold embedPuncturedToFullBg
    split_ifs with hp
    · rfl
    · exact hagree ⟨u.1, hp⟩ (Finset.mem_filter.mp u.2).2.2
  have hA_eq : puncturedLayerCoupling L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₁ V =
      puncturedLayerCoupling L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₀ V := by
    funext k y x; unfold puncturedLayerCoupling; rw [hbg_eq]
  have hJ_eq := puncturedInnerPot_congr_inner_oswp1 L hNf z₀ r_in (1 + d + 1) H a β W_bg hagree V
  set J₀ := puncturedInnerPot L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₀ V
  set A₀ := puncturedLayerCoupling L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₀ V
  set B₁ : ℝ → (Fin (D 0) → ℝ) → ℝ :=
    fun _ ↦ puncturedOuterPot L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₁ V
  set B₀ : ℝ → (Fin (D 0) → ℝ) → ℝ :=
    fun _ ↦ puncturedOuterPot L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₀ V
  rw [hA_eq, hJ_eq]
  have hlay1_c : Continuous (fun z : Fin (flatDim D (1 + d + 1)) → ℝ ↦
      J₀ (flatHead D (1 + d + 1) z) + flatLayeredDensity D A₀ B₁ (1 + d + 1) 0 z) := by
    have heq : (fun z : Fin (flatDim D (1 + d + 1)) → ℝ ↦
          J₀ (flatHead D (1 + d + 1) z) + flatLayeredDensity D A₀ B₁ (1 + d + 1) 0 z) =
        fun z ↦ regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out₁ V (fun i ↦ z (e i)) -
          puncturedExtConst L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₁ V := by
      funext z
      have hl := regStapledChartNegLogDensity_punctured_eq_flatLayered
        L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₁ V z
      dsimp only [Λ_p, D, e] at hl
      rw [hA_eq, hJ_eq] at hl
      dsimp only [J₀, A₀, B₁] at hl ⊢
      linarith
    rw [heq]
    exact (hW1.comp (continuous_pi fun i ↦ continuous_apply (e i))).sub continuous_const
  have hlay0_c : Continuous (fun z : Fin (flatDim D (1 + d + 1)) → ℝ ↦
      J₀ (flatHead D (1 + d + 1) z) + flatLayeredDensity D A₀ B₀ (1 + d + 1) 0 z) := by
    have heq : (fun z : Fin (flatDim D (1 + d + 1)) → ℝ ↦
          J₀ (flatHead D (1 + d + 1) z) + flatLayeredDensity D A₀ B₀ (1 + d + 1) 0 z) =
        fun z ↦ regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out₀ V (fun i ↦ z (e i)) -
          puncturedExtConst L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₀ V := by
      funext z
      have hl := regStapledChartNegLogDensity_punctured_eq_flatLayered
        L hNf z₀ r_in (1 + d + 1) H a β W_bg W_out₀ V z
      dsimp only [Λ_p, D, e, J₀, A₀, B₀] at hl ⊢
      linarith
    rw [heq]
    exact (hW0.comp (continuous_pi fun i ↦ continuous_apply (e i))).sub continuous_const
  obtain ⟨D_in, e_sp, f_in, head_in, hhead_c, hhead_eq, hsp₁, hsp₀⟩ :=
    flatSplitAtZeroShell_exists_oswp1 D A₀ B₁ B₀ 0 1 hD1 d J₀
  let W₁_sp : (Fin (D_in + flatDim D 1) → ℝ) → ℝ :=
    fun w ↦ J₀ (flatHead D (1 + d + 1) (fun j ↦ w (e_sp j))) +
      flatLayeredDensity D A₀ B₁ (1 + d + 1) 0 (fun j ↦ w (e_sp j))
  let W₀_sp : (Fin (D_in + flatDim D 1) → ℝ) → ℝ :=
    fun w ↦ J₀ (flatHead D (1 + d + 1) (fun j ↦ w (e_sp j))) +
      flatLayeredDensity D A₀ B₀ (1 + d + 1) 0 (fun j ↦ w (e_sp j))
  let ψ_sp : (Fin (D_in + flatDim D 1) → ℝ) → ℝ :=
    fun w ↦ G_in (flatHead D (1 + d + 1) (fun j ↦ w (e_sp j)))
  let ψ_in : (Fin D_in → ℝ) → ℝ := fun u ↦ G_in (head_in u)
  have hre_c : Continuous
      (fun (w : Fin (D_in + flatDim D 1) → ℝ) (j : Fin (flatDim D (1 + d + 1))) ↦
        w (e_sp j)) := continuous_pi fun j ↦ continuous_apply (e_sp j)
  have hre₁ := boxProbExpect_reindex hlt.le e_sp (W := W₁_sp) (φ := ψ_sp)
    (hlay1_c.comp hre_c) ((hG.comp (continuous_flatHead D (1 + d + 1))).comp hre_c)
  have hre₀ := boxProbExpect_reindex hlt.le e_sp (W := W₀_sp) (φ := ψ_sp)
    (hlay0_c.comp hre_c) ((hG.comp (continuous_flatHead D (1 + d + 1))).comp hre_c)
  have hcomp₁ : (fun x ↦ W₁_sp (fun j ↦ x (e_sp.symm j))) =
      fun z ↦ J₀ (flatHead D (1 + d + 1) z) +
        flatLayeredDensity D A₀ B₁ (1 + d + 1) 0 z := by
    funext z; dsimp only [W₁_sp]
    have hz : (fun j ↦ z (e_sp.symm (e_sp j))) = z := funext fun j ↦ by simp
    rw [hz]
  have hcomp₀ : (fun x ↦ W₀_sp (fun j ↦ x (e_sp.symm j))) =
      fun z ↦ J₀ (flatHead D (1 + d + 1) z) +
        flatLayeredDensity D A₀ B₀ (1 + d + 1) 0 z := by
    funext z; dsimp only [W₀_sp]
    have hz : (fun j ↦ z (e_sp.symm (e_sp j))) = z := funext fun j ↦ by simp
    rw [hz]
  have hcompψ : (fun x ↦ ψ_sp (fun j ↦ x (e_sp.symm j))) =
      fun z ↦ G_in (flatHead D (1 + d + 1) z) := by
    funext z; dsimp only [ψ_sp]
    have hz : (fun j ↦ z (e_sp.symm (e_sp j))) = z := funext fun j ↦ by simp
    rw [hz]
  rw [hcomp₁, hcompψ] at hre₁
  rw [hcomp₀, hcompψ] at hre₀
  rw [hre₁, hre₀]
  exact boxProbExpect_split_add_indep_oswp1 hlt (hlay1_c.comp hre_c) (hlay0_c.comp hre_c)
    (f_in := f_in) (g₁ := flatLayeredDensity D A₀ B₁ 1 0) (g₀ := flatLayeredDensity D A₀ B₀ 1 0)
    (fun u v ↦ hsp₁ u v) (fun u v ↦ hsp₀ u v)
    (φ := ψ_sp) (φ_in := ψ_in)
    ((hG.comp (continuous_flatHead D (1 + d + 1))).comp hre_c)
    (hG.comp hhead_c)
    (fun u v ↦ congrArg G_in (hhead_eq u v))

/-- **`OSWP1` (`rho_one_chart_response_pos_bed`).**
    Task A3 Step 1 `ρ = 1` bed: on the 1D harmonic chart box `[-r, r]^1` (`0 < r`, `0 < κ`,
    `0 < u₁`), tilting the outer boundary from `0` to `u₁` shifts the centre coordinate mean
    strictly positively (`> 0`), refuting the forged `θ_sh = 0` claim at `ρ = 1`. -/
theorem rho_one_chart_response_pos_bed {r κ u₁ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hu₁ : 0 < u₁) :
    0 < boxProbExpect 1 (-r) r
          (fun x ↦ (κ / 2) * (x 0) ^ 2 - κ * u₁ * (x 0)) (fun x ↦ x 0) -
        boxProbExpect 1 (-r) r
          (fun x ↦ (κ / 2) * (x 0) ^ 2 - κ * 0 * (x 0)) (fun x ↦ x 0) := by
  have hlt : -r < r := by linarith
  let W₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ (κ / 2) * (x 0) ^ 2 - κ * u₁ * (x 0)
  let W₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ (κ / 2) * (x 0) ^ 2 - κ * 0 * (x 0)
  have hW₁_c : Continuous W₁ :=
    (continuous_const.mul ((continuous_apply 0).pow 2)).sub
      (continuous_const.mul (continuous_apply 0))
  have hZ₁_pos : 0 < boxIterIntegral 1 (-r) r (fun x ↦ Real.exp (-W₁ x)) :=
    boxPartition_pos hlt hW₁_c
  -- At `u = 0`, oddness cancels the numerator identically
  have hN₀ : boxIterIntegral 1 (-r) r (fun x ↦ x 0 * Real.exp (-W₀ x)) = 0 := by
    let f₀ : ℝ → ℝ := fun t ↦ t * Real.exp (-((κ / 2) * t ^ 2 - κ * 0 * t))
    have hf₀_eq : boxIterIntegral 1 (-r) r (fun x ↦ x 0 * Real.exp (-W₀ x)) =
        ∫ t in (-r)..r, f₀ t := rfl
    rw [hf₀_eq]
    have hneg := intervalIntegral.integral_comp_neg f₀ (a := -r) (b := r)
    rw [neg_neg] at hneg
    have hodd : (fun t : ℝ ↦ f₀ (-t)) = fun t ↦ -f₀ t := by
      funext t; dsimp only [f₀]; ring_nf
    rw [hodd, intervalIntegral.integral_neg] at hneg
    linarith
  have hE₀ : boxProbExpect 1 (-r) r W₀ (fun x ↦ x 0) = 0 := by
    unfold boxProbExpect; rw [hN₀, zero_div]
  change 0 < boxProbExpect 1 (-r) r W₁ (fun x ↦ x 0) - boxProbExpect 1 (-r) r W₀ (fun x ↦ x 0)
  rw [hE₀, sub_zero]
  unfold boxProbExpect
  refine div_pos ?_ hZ₁_pos
  let f₁ : ℝ → ℝ := fun t ↦ t * Real.exp (-((κ / 2) * t ^ 2 - κ * u₁ * t))
  have hf₁_c : Continuous f₁ :=
    continuous_id.mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_id.pow 2)).sub
        (continuous_const.mul continuous_id)).neg))
  have hf₁_eq : boxIterIntegral 1 (-r) r (fun x ↦ x 0 * Real.exp (-W₁ x)) =
      ∫ t in (-r)..r, f₁ t := rfl
  rw [hf₁_eq]
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (f := f₁) (a := -r) (b := 0) (c := r)
    (hf₁_c.intervalIntegrable (-r) 0) (hf₁_c.intervalIntegrable 0 r)).symm
  rw [hadj]
  have hleft := intervalIntegral.integral_comp_neg f₁ (a := 0) (b := r)
  rw [neg_zero] at hleft
  rw [← hleft]
  let g₁ : ℝ → ℝ := fun t ↦
    t * (Real.exp (-((κ / 2) * t ^ 2 - κ * u₁ * t)) -
      Real.exp (-((κ / 2) * t ^ 2 + κ * u₁ * t)))
  have hg₁_c : Continuous g₁ :=
    continuous_id.mul
      ((Real.continuous_exp.comp
          (((continuous_const.mul (continuous_id.pow 2)).sub
            (continuous_const.mul continuous_id)).neg)).sub
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_id.pow 2)).add
            (continuous_const.mul continuous_id)).neg)))
  have hsum_int : (∫ t in (0 : ℝ)..r, f₁ (-t)) + (∫ t in (0 : ℝ)..r, f₁ t) =
      ∫ t in (0 : ℝ)..r, g₁ t := by
    rw [← intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (f := fun t ↦ f₁ (-t)) (g := f₁)
      ((hf₁_c.comp continuous_neg).intervalIntegrable 0 r)
      (hf₁_c.intervalIntegrable 0 r)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f₁, g₁]
    have hm : -(κ / 2 * (-t) ^ 2 - κ * u₁ * (-t)) = -(κ / 2 * t ^ 2 + κ * u₁ * t) := by ring
    rw [hm]; ring
  rw [hsum_int]
  refine intervalIntegral.integral_pos hr hg₁_c.continuousOn (fun t ht ↦ ?_) ⟨r / 2, ?_, ?_⟩
  · dsimp only [g₁]
    refine mul_nonneg ht.1.le (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    have hku : 0 ≤ κ * u₁ * t := mul_nonneg (mul_pos hκ hu₁).le ht.1.le
    linarith
  · exact ⟨by linarith, by linarith⟩
  · dsimp only [g₁]
    have hr2 : 0 < r / 2 := by linarith
    refine mul_pos hr2 (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
    have hku : 0 < κ * u₁ * (r / 2) := mul_pos (mul_pos hκ hu₁) hr2
    linarith

/-! ## Section 2 (`OSWP2`): Task A3 SWITCH — Kernel Ratio on the Chart / Good Event Only -/

/-- Projection of a fine field onto `regCollarBlocks Nc 2 Λ` with `canonicalFineField hNf Vc₀`
    outside `regCollarBlocks Nc 2 Λ`. -/
def collar2ProjField {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (Vc₀ : Link4D Nc → G) (W : Link4D Nf → G) : Link4D Nf → G :=
  fun e ↦ if fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ then W e
    else canonicalFineField hNf Vc₀ e

/-- **`OSWP2` (`oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent`).**
    Task A3 SWITCH: generalizes Root 953's `oneRungRefPickup_interiorCoarse_diff_le` by asking
    `hker_ratio` exclusively at slice configurations `u` whose patched field belongs to a
    measurable good/chart event `E_good`, adding `2 * B` times the `2`-collar-projected complement
    weights under `Vc₁` and `Vc₀` (with zero positivity premise on the good-event integral). -/
theorem oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc))
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) {B δ : ℝ}
    (hδ : 0 ≤ δ) (hB : ∀ U, |F U| ≤ B)
    (hF_loc : ∀ W₁ W₂ : Link4D Nf → G,
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → W₁ e = W₂ e) →
      F W₁ = F W₂)
    {Vc₁ Vc₀ : Link4D Nc → G}
    (hV_ring : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 2 Λ → ℓ.1 ∉ Λ → Vc₁ ℓ = Vc₀ ℓ)
    {E_good : Set (Link4D Nf → G)} (hE_m : MeasurableSet E_good)
    (hker_ratio : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      let W₀ := patchLinks (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc₀)
      W₀ ∈ E_good →
        Real.exp (-δ) * (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₀ ℓ)) ≤
          (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₁ ℓ)) ∧
        (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₁ ℓ)) ≤
          Real.exp δ * (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W₀ ℓ (Vc₀ ℓ))) :
    let E_col : Set (Link4D Nf → G) := { W | collar2ProjField hNf Λ Vc₀ W ∈ E_good }
    |oneRungRefPickup G hNf s a β Λ F Vc₁ - oneRungRefPickup G hNf s a β Λ F Vc₀| ≤
      B * (Real.exp (2 * δ) - 1) +
        2 * B * (oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₁ +
          oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₀) := by
  intro E_col
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ ↦ 1))
  let S := regNonTreeLinkSet hNf Λ
  let μ_S := Measure.pi (fun _ : Subtype S ↦ probHaar G)
  have hproj_c : Continuous (collar2ProjField hNf Λ Vc₀) := by
    refine continuous_pi fun e ↦ ?_
    unfold collar2ProjField
    by_cases he : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ
    · simp only [he, ↓reduceIte]; exact continuous_apply e
    · simp only [he, ↓reduceIte]; exact continuous_const
  have hEcol_m : MeasurableSet E_col := hE_m.preimage hproj_c.measurable
  have hP_eq : ∀ (u : Subtype S → G) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      patchLinks S u (canonicalFineField hNf Vc₁) e =
        patchLinks S u (canonicalFineField hNf Vc₀) e := fun u e he ↦ by
    by_cases hS : S e
    · rw [patchLinks_of_pos S u _ hS, patchLinks_of_pos S u _ hS]
    · rw [patchLinks_of_neg S u _ hS, patchLinks_of_neg S u _ hS]
      unfold canonicalFineField
      by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have hnot_Λ : fineBlock4D hNf e.1 ∉ Λ := fun hΛ ↦ hS ⟨hnt, hΛ⟩
        rw [extendTreeOne_nonTree (canonicalCoarseBg hNf Vc₁) ⟨e, hnt⟩,
          extendTreeOne_nonTree (canonicalCoarseBg hNf Vc₀) ⟨e, hnt⟩]
        change (bif ((blockSiteEquiv hNf).symm e.1).2 e.2
            then Vc₁ (fineBlock4D hNf e.1, e.2) else 1) =
          bif ((blockSiteEquiv hNf).symm e.1).2 e.2
            then Vc₀ (fineBlock4D hNf e.1, e.2) else 1
        rw [hV_ring (fineBlock4D hNf e.1, e.2) he hnot_Λ]
      · rw [extendTreeOne_tree (canonicalCoarseBg hNf Vc₁) hnt,
          extendTreeOne_tree (canonicalCoarseBg hNf Vc₀) hnt]
  have hproj_W₀ : ∀ u : Subtype S → G,
      collar2ProjField hNf Λ Vc₀ (patchLinks S u (canonicalFineField hNf Vc₀)) =
        patchLinks S u (canonicalFineField hNf Vc₀) := fun u ↦ by
    funext e; unfold collar2ProjField
    by_cases he : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      have hnotS : ¬ S e := fun hS ↦ he (regCollarBlocks_mono Λ (Nat.zero_le 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf e.1, hS.2,
          by rw [siteInfDist_self]⟩))
      exact (patchLinks_of_neg S u _ hnotS).symm
  have hproj_W₁ : ∀ u : Subtype S → G,
      collar2ProjField hNf Λ Vc₀ (patchLinks S u (canonicalFineField hNf Vc₁)) =
        patchLinks S u (canonicalFineField hNf Vc₀) := fun u ↦ by
    funext e; unfold collar2ProjField
    by_cases he : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ
    · simp only [he, ↓reduceIte]; exact hP_eq u e he
    · simp only [he, ↓reduceIte]
      have hnotS : ¬ S e := fun hS ↦ he (regCollarBlocks_mono Λ (Nat.zero_le 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf e.1, hS.2,
          by rw [siteInfDist_self]⟩))
      exact (patchLinks_of_neg S u _ hnotS).symm
  let G_set : Set (Subtype S → G) :=
    { u | patchLinks S u (canonicalFineField hNf Vc₀) ∈ E_good }
  have hG_m : MeasurableSet G_set :=
    hE_m.preimage (((continuous_patchLinks_pair G S).comp
      (continuous_const.prodMk continuous_id)).measurable)
  let w₁ : (Subtype S → G) → ℝ := fun u ↦
    regionalStepDensity G hNf s a β Λ Vc₁ (patchLinks S u (canonicalFineField hNf Vc₁))
  let w₀ : (Subtype S → G) → ℝ := fun u ↦
    regionalStepDensity G hNf s a β Λ Vc₀ (patchLinks S u (canonicalFineField hNf Vc₀))
  let f₀ : (Subtype S → G) → ℝ := fun u ↦
    F (patchLinks S u (canonicalFineField hNf Vc₀))
  have hw₁_eq_W₀ : ∀ u : Subtype S → G,
      w₁ u = regionalStepDensity G hNf s a β Λ Vc₁
        (patchLinks S u (canonicalFineField hNf Vc₀)) :=
    fun u ↦ regionalStepDensity_congr_collar G hNf s a β Λ Vc₁ (hP_eq u)
  have hf_eq : ∀ u : Subtype S → G,
      F (patchLinks S u (canonicalFineField hNf Vc₁)) = f₀ u :=
    fun u ↦ hF_loc _ _ (hP_eq u)
  have hrw1 : oneRungRefPickup G hNf s a β Λ F Vc₁ =
      (∫ u, w₁ u * f₀ u ∂μ_S) / (∫ u, w₁ u ∂μ_S) := by
    unfold oneRungRefPickup
    rw [stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc₁
      (canonicalFineField hNf Vc₁)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp [w₁]; rw [hf_eq u])
  have hrw0 : oneRungRefPickup G hNf s a β Λ F Vc₀ =
      (∫ u, w₀ u * f₀ u ∂μ_S) / (∫ u, w₀ u ∂μ_S) := by
    unfold oneRungRefPickup
    exact stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc₀
      (canonicalFineField hNf Vc₀)
  have hrw1_bad : oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₁ =
      (∫ u, G_setᶜ.indicator w₁ u ∂μ_S) / (∫ u, w₁ u ∂μ_S) := by
    unfold oneRungRefPickup
    rw [stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ _ Vc₁
      (canonicalFineField hNf Vc₁)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [w₁, E_col, G_set]
    by_cases hu : patchLinks S u (canonicalFineField hNf Vc₀) ∈ E_good
    · have h1 : patchLinks S u (canonicalFineField hNf Vc₁) ∉
          ({ W | collar2ProjField hNf Λ Vc₀ W ∈ E_good })ᶜ := by
        simp [hproj_W₁ u, hu]
      have h2 : u ∉ ({ u' | patchLinks S u' (canonicalFineField hNf Vc₀) ∈ E_good })ᶜ :=
        not_not.mpr hu
      rw [Set.indicator_of_notMem h1, mul_zero, Set.indicator_of_notMem h2]
    · have h1 : patchLinks S u (canonicalFineField hNf Vc₁) ∈
          ({ W | collar2ProjField hNf Λ Vc₀ W ∈ E_good })ᶜ := by
        simp [hproj_W₁ u, hu]
      have h2 : u ∈ ({ u' | patchLinks S u' (canonicalFineField hNf Vc₀) ∈ E_good })ᶜ := hu
      rw [Set.indicator_of_mem h1, mul_one, Set.indicator_of_mem h2]
  have hrw0_bad : oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₀ =
      (∫ u, G_setᶜ.indicator w₀ u ∂μ_S) / (∫ u, w₀ u ∂μ_S) := by
    unfold oneRungRefPickup
    rw [stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ _ Vc₀
      (canonicalFineField hNf Vc₀)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [w₀, E_col, G_set]
    by_cases hu : patchLinks S u (canonicalFineField hNf Vc₀) ∈ E_good
    · have h1 : patchLinks S u (canonicalFineField hNf Vc₀) ∉
          ({ W | collar2ProjField hNf Λ Vc₀ W ∈ E_good })ᶜ := by
        simp [hproj_W₀ u, hu]
      have h2 : u ∉ ({ u' | patchLinks S u' (canonicalFineField hNf Vc₀) ∈ E_good })ᶜ :=
        not_not.mpr hu
      rw [Set.indicator_of_notMem h1, mul_zero, Set.indicator_of_notMem h2]
    · have h1 : patchLinks S u (canonicalFineField hNf Vc₀) ∈
          ({ W | collar2ProjField hNf Λ Vc₀ W ∈ E_good })ᶜ := by
        simp [hproj_W₀ u, hu]
      have h2 : u ∈ ({ u' | patchLinks S u' (canonicalFineField hNf Vc₀) ∈ E_good })ᶜ := hu
      rw [Set.indicator_of_mem h1, mul_one, Set.indicator_of_mem h2]
  have hcond_c : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := fun y ν b ↦ by
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hfwd_c : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := fun z η σ ↦ by
    unfold fwdTransPath
    exact (((hcond_c _ _ _).mul (hcond_c _ _ _)).mul (hcond_c _ _ _)).mul (hcond_c _ _ _)
  have hstap_c : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ := fun ℓ η σ ↦ by
    unfold stapledPathHolonomy longTwoStep
    exact ((hfwd_c _ η σ).mul ((continuous_apply _).mul (continuous_apply _))).mul
      (hfwd_c _ η σ).inv
  have hreg_c : ∀ Vc : Link4D Nc → G,
      Continuous (fun u : Subtype S → G ↦
        regionalStepDensity G hNf s a β Λ Vc (patchLinks S u (canonicalFineField hNf Vc))) :=
    fun Vc ↦ by
      have hp_c : Continuous (fun u : Subtype S → G ↦
          patchLinks S u (canonicalFineField hNf Vc)) :=
        (continuous_patchLinks_pair G S).comp (continuous_const.prodMk continuous_id)
      unfold regionalStepDensity
      refine (continuous_finsetProd _ fun ℓ _ ↦ ?_).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)))
      · unfold stapledLinkKer
        have hact : Continuous (fun W : Link4D Nf → G ↦ stapledLinkAct s a W ℓ (Vc ℓ)) := by
          simp_rw [stapledLinkAct_def]
          exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
            continuous_finsetSum _ fun σ _ ↦
              hs.comp ((hstap_c ℓ η σ).inv.mul continuous_const))
        exact ((Real.continuous_exp.comp hact).div
          (continuous_stapledLinkNorm G Nf Nc hs a ℓ)
          fun W ↦ (stapledLinkNorm_pos G hs a W ℓ).ne').comp hp_c
      · refine hs.comp ?_
        unfold plaquetteHolonomy4D
        exact ((((continuous_apply _).comp hp_c).mul ((continuous_apply _).comp hp_c)).mul
          ((continuous_apply _).comp hp_c).inv).mul ((continuous_apply _).comp hp_c).inv
  have hf₀_c : Continuous f₀ :=
    hF.comp ((continuous_patchLinks_pair G S).comp (continuous_const.prodMk continuous_id))
  have hw₁_c : Continuous w₁ := hreg_c Vc₁
  have hw₀_c : Continuous w₀ := hreg_c Vc₀
  have hw₁_int : Integrable w₁ μ_S :=
    hw₁_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw₀_int : Integrable w₀ μ_S :=
    hw₀_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw₁f_int : Integrable (fun u ↦ w₁ u * f₀ u) μ_S :=
    (hw₁_c.mul hf₀_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw₀f_int : Integrable (fun u ↦ w₀ u * f₀ u) μ_S :=
    (hw₀_c.mul hf₀_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hreg_pos : ∀ (Vc : Link4D Nc → G) (W : Link4D Nf → G),
      0 < regionalStepDensity G hNf s a β Λ Vc W := fun Vc W ↦
    mul_pos (Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a W ℓ (Vc ℓ)) (Real.exp_pos _)
  have hZ_pos_of : ∀ (Vc : Link4D Nc → G),
      0 < ∫ u : Subtype S → G,
        regionalStepDensity G hNf s a β Λ Vc (patchLinks S u (canonicalFineField hNf Vc)) ∂μ_S :=
    fun Vc ↦ by
      have hpos := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc
        (canonicalFineField hNf Vc)
      unfold stepSetPartition at hpos
      have hoff : ∀ (u : Subtype S → G) (e : Link4D Nf),
          fineBlock4D hNf e.1 ∉ Λ → patchLinks S u (canonicalFineField hNf Vc) e =
            canonicalFineField hNf Vc e :=
        fun u e he ↦ patchLinks_of_neg S u _ fun hS ↦ he hS.2
      have hC_pos : 0 < (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
            stapledLinkKer G s a (canonicalFineField hNf Vc) ℓ (Vc ℓ)) *
          Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
            s (plaquetteHolonomy4D (canonicalFineField hNf Vc) p)) :=
        mul_pos (Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a _ ℓ _) (Real.exp_pos _)
      have hfac : (∫ u : Subtype S → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
                (patchLinks S u (canonicalFineField hNf Vc)) Vc *
              wilsonBoltzmann4D s β (patchLinks S u (canonicalFineField hNf Vc)) ∂μ_S) =
          (∫ u, regionalStepDensity G hNf s a β Λ Vc
              (patchLinks S u (canonicalFineField hNf Vc)) ∂μ_S) *
            ((∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
                stapledLinkKer G s a (canonicalFineField hNf Vc) ℓ (Vc ℓ)) *
              Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
                s (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) := by
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun u ↦
          blockStepDensity_eq_regional_mul_exterior G hNf s a β Λ Vc (hoff u))
      rw [hfac] at hpos
      exact pos_of_mul_pos_left hpos hC_pos.le
  have hZ₁_pos : 0 < ∫ u, w₁ u ∂μ_S := hZ_pos_of Vc₁
  have hZ₀_pos : 0 < ∫ u, w₀ u ∂μ_S := hZ_pos_of Vc₀
  let w₁' := G_set.indicator w₁
  let w₀' := G_set.indicator w₀
  have hw₁'_int : Integrable w₁' μ_S := hw₁_int.indicator hG_m
  have hw₀'_int : Integrable w₀' μ_S := hw₀_int.indicator hG_m
  have hw₁'f_int : Integrable (fun u ↦ w₁' u * f₀ u) μ_S := by
    have heq : (fun u ↦ w₁' u * f₀ u) = G_set.indicator (fun u ↦ w₁ u * f₀ u) := by
      funext u; dsimp only [w₁']; by_cases h : u ∈ G_set <;> simp [h]
    rw [heq]; exact hw₁f_int.indicator hG_m
  have hw₀'f_int : Integrable (fun u ↦ w₀' u * f₀ u) μ_S := by
    have heq : (fun u ↦ w₀' u * f₀ u) = G_set.indicator (fun u ↦ w₀ u * f₀ u) := by
      funext u; dsimp only [w₀']; by_cases h : u ∈ G_set <;> simp [h]
    rw [heq]; exact hw₀f_int.indicator hG_m
  have hratio' : ∀ u, Real.exp (-δ) * w₀' u ≤ w₁' u ∧ w₁' u ≤ Real.exp δ * w₀' u := fun u ↦ by
    by_cases hu : u ∈ G_set
    · dsimp only [w₁', w₀']
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, hw₁_eq_W₀ u]
      dsimp only [w₀, regionalStepDensity]
      obtain ⟨hlo, hhi⟩ := hker_ratio u hu
      have hexp_nn : 0 ≤ Real.exp (β * ∑ p ∈ regCollarPlaquettes hNf Λ,
          s (plaquetteHolonomy4D (patchLinks S u (canonicalFineField hNf Vc₀)) p)) :=
        (Real.exp_pos _).le
      exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlo hexp_nn,
        by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hhi hexp_nn⟩
    · dsimp only [w₁', w₀']
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hexp_term_nn : 0 ≤ B * (Real.exp (2 * δ) - 1) :=
    mul_nonneg hB_nn (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
  have hp₁_nn : 0 ≤ oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₁ := by
    rw [hrw1_bad]
    exact div_nonneg (integral_nonneg fun u ↦
      Set.indicator_nonneg (fun _ _ ↦ (hreg_pos Vc₁ _).le) u) hZ₁_pos.le
  by_cases hZ₀'_pos : 0 < ∫ u, w₀' u ∂μ_S
  · have hZ₁'_pos : 0 < ∫ u, w₁' u ∂μ_S := by
      have hge : Real.exp (-δ) * ∫ u, w₀' u ∂μ_S ≤ ∫ u, w₁' u ∂μ_S := by
        rw [← integral_const_mul]
        exact integral_mono (hw₀'_int.const_mul _) hw₁'_int fun u ↦ (hratio' u).1
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ₀'_pos) hge
    have hmid := twoDensity_condExpect_diff_le_of_logRatio μ_S hδ
      (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ (hreg_pos Vc₀ _).le) u)
      hw₁'_int hw₀'_int hw₁'f_int hw₀'f_int hZ₁'_pos hZ₀'_pos hratio' (fun u ↦ hB _)
    have htail : ∀ (w w' : (Subtype S → G) → ℝ),
        (∀ u, 0 ≤ w u) → Integrable w μ_S → Integrable (fun u ↦ w u * f₀ u) μ_S →
        0 < ∫ u, w u ∂μ_S → w' = G_set.indicator w → 0 < ∫ u, w' u ∂μ_S →
        |(∫ u, w u * f₀ u ∂μ_S) / (∫ u, w u ∂μ_S) -
            (∫ u, w' u * f₀ u ∂μ_S) / (∫ u, w' u ∂μ_S)| ≤
          2 * B * ((∫ u, G_setᶜ.indicator w u ∂μ_S) / (∫ u, w u ∂μ_S)) :=
      fun w w' hw_nn hw_i hwf_i hZw hw'_def hZw' ↦ by
        let M' := (∫ u, w' u * f₀ u ∂μ_S) / (∫ u, w' u ∂μ_S)
        have hM'_bd : |M'| ≤ B := by
          dsimp only [M']
          rw [abs_div, abs_of_pos hZw', div_le_iff₀ hZw']
          have hw'f_i : Integrable (fun u ↦ w' u * f₀ u) μ_S := by
            have heq : (fun u ↦ w' u * f₀ u) = G_set.indicator (fun u ↦ w u * f₀ u) := by
              funext u; rw [hw'_def]; by_cases h : u ∈ G_set <;> simp [h]
            rw [heq]; exact hwf_i.indicator hG_m
          have hw'_i : Integrable w' μ_S := by rw [hw'_def]; exact hw_i.indicator hG_m
          calc |∫ u, w' u * f₀ u ∂μ_S|
              ≤ ∫ u, |w' u * f₀ u| ∂μ_S := abs_integral_le_integral_abs
            _ ≤ ∫ u, B * w' u ∂μ_S := integral_mono hw'f_i.norm (hw'_i.const_mul B) fun u ↦ by
                dsimp only
                have hw'_nn : 0 ≤ w' u := by
                  rw [hw'_def]; exact Set.indicator_nonneg (fun _ _ ↦ hw_nn _) u
                rw [abs_mul, abs_of_nonneg hw'_nn, mul_comm]
                exact mul_le_mul_of_nonneg_right (hB _) hw'_nn
            _ = B * ∫ u, w' u ∂μ_S := integral_const_mul B w'
        have hdiff : (∫ u, w u * f₀ u ∂μ_S) / (∫ u, w u ∂μ_S) - M' =
            (∫ u, G_setᶜ.indicator w u * (f₀ u - M') ∂μ_S) / (∫ u, w u ∂μ_S) := by
          have h1 : (∫ u, w u * f₀ u ∂μ_S) / (∫ u, w u ∂μ_S) - M' =
              (∫ u, w u * (f₀ u - M') ∂μ_S) / (∫ u, w u ∂μ_S) := by
            have heq : (fun u ↦ w u * (f₀ u - M')) = fun u ↦ w u * f₀ u - M' * w u := by
              funext u; ring
            rw [heq, integral_sub hwf_i (hw_i.const_mul M'), integral_const_mul,
              sub_div, mul_div_cancel_right₀ M' hZw.ne']
          rw [h1]; congr 1
          have hsplit : (fun u ↦ w u * (f₀ u - M')) =
              fun u ↦ w' u * (f₀ u - M') + G_setᶜ.indicator w u * (f₀ u - M') := by
            funext u; rw [hw'_def]
            by_cases hu : u ∈ G_set <;> simp [hu]
          have hw'f_i : Integrable (fun u ↦ w' u * f₀ u) μ_S := by
            have heq : (fun u ↦ w' u * f₀ u) = G_set.indicator (fun u ↦ w u * f₀ u) := by
              funext u; rw [hw'_def]; by_cases h : u ∈ G_set <;> simp [h]
            rw [heq]; exact hwf_i.indicator hG_m
          have hw'_i : Integrable w' μ_S := by rw [hw'_def]; exact hw_i.indicator hG_m
          have hi_g : Integrable (fun u ↦ w' u * (f₀ u - M')) μ_S := by
            have heq : (fun u ↦ w' u * (f₀ u - M')) = fun u ↦ w' u * f₀ u - M' * w' u := by
              funext u; ring
            rw [heq]; exact hw'f_i.sub (hw'_i.const_mul M')
          have hi_c : Integrable (fun u ↦ G_setᶜ.indicator w u * (f₀ u - M')) μ_S := by
            have heq : (fun u ↦ G_setᶜ.indicator w u * (f₀ u - M')) =
                G_setᶜ.indicator (fun u ↦ w u * f₀ u - M' * w u) := by
              funext u; by_cases hu : u ∈ G_set <;> simp [hu, mul_sub, mul_comm M']
            rw [heq]; exact (hwf_i.sub (hw_i.const_mul M')).indicator hG_m.compl
          have hz_g : (∫ u, w' u * (f₀ u - M') ∂μ_S) = 0 := by
            have heq : (fun u ↦ w' u * (f₀ u - M')) = fun u ↦ w' u * f₀ u - M' * w' u := by
              funext u; ring
            rw [heq, integral_sub hw'f_i (hw'_i.const_mul M'), integral_const_mul]
            dsimp only [M']
            rw [div_mul_cancel₀ _ hZw'.ne', sub_self]
          rw [hsplit, integral_add hi_g hi_c, hz_g, zero_add]
        rw [hdiff, abs_div, abs_of_pos hZw, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hZw.le
        have hbad_i : Integrable (G_setᶜ.indicator w) μ_S := hw_i.indicator hG_m.compl
        have hbad_f_i : Integrable (fun u ↦ G_setᶜ.indicator w u * (f₀ u - M')) μ_S := by
          have heq : (fun u ↦ G_setᶜ.indicator w u * (f₀ u - M')) =
              G_setᶜ.indicator (fun u ↦ w u * f₀ u - M' * w u) := by
            funext u; by_cases hu : u ∈ G_set <;> simp [hu, mul_sub, mul_comm M']
          rw [heq]; exact (hwf_i.sub (hw_i.const_mul M')).indicator hG_m.compl
        calc |∫ u, G_setᶜ.indicator w u * (f₀ u - M') ∂μ_S|
            ≤ ∫ u, |G_setᶜ.indicator w u * (f₀ u - M')| ∂μ_S := abs_integral_le_integral_abs
          _ ≤ ∫ u, (2 * B) * G_setᶜ.indicator w u ∂μ_S :=
              integral_mono hbad_f_i.norm (hbad_i.const_mul (2 * B)) fun u ↦ by
                dsimp only
                have hnn : 0 ≤ G_setᶜ.indicator w u :=
                  Set.indicator_nonneg (fun _ _ ↦ hw_nn _) u
                rw [abs_mul, abs_of_nonneg hnn, mul_comm]
                have hf₀_u : |f₀ u| ≤ B := hB (patchLinks S u (canonicalFineField hNf Vc₀))
                refine mul_le_mul_of_nonneg_right ?_ hnn
                exact (abs_sub _ _).trans (by linarith [hf₀_u, hM'_bd])
          _ = 2 * B * ∫ u, G_setᶜ.indicator w u ∂μ_S := integral_const_mul (2 * B) _
    have ht1 := htail w₁ w₁' (fun u ↦ (hreg_pos Vc₁ _).le) hw₁_int hw₁f_int hZ₁_pos rfl hZ₁'_pos
    have ht0 := htail w₀ w₀' (fun u ↦ (hreg_pos Vc₀ _).le) hw₀_int hw₀f_int hZ₀_pos rfl hZ₀'_pos
    rw [hrw1, hrw0, hrw1_bad, hrw0_bad]
    set E₁ := (∫ u, w₁ u * f₀ u ∂μ_S) / (∫ u, w₁ u ∂μ_S)
    set E₀ := (∫ u, w₀ u * f₀ u ∂μ_S) / (∫ u, w₀ u ∂μ_S)
    set E₁' := (∫ u, w₁' u * f₀ u ∂μ_S) / (∫ u, w₁' u ∂μ_S)
    set E₀' := (∫ u, w₀' u * f₀ u ∂μ_S) / (∫ u, w₀' u ∂μ_S)
    have htri : |E₁ - E₀| ≤ |E₁ - E₁'| + |E₁' - E₀'| + |E₀' - E₀| := by
      have hid : E₁ - E₀ = (E₁ - E₁') + (E₁' - E₀') + (E₀' - E₀) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_sub_comm E₀' E₀] at htri
    linarith
  · -- When `∫ w₀' ≤ 0`, `∫ w₀' = 0`, so `p₀ = 1` and `|E₁ - E₀| ≤ 2 * B` holds immediately
    have hZ₀'_nn : 0 ≤ ∫ u, w₀' u ∂μ_S :=
      integral_nonneg fun u ↦ Set.indicator_nonneg (fun _ _ ↦ (hreg_pos Vc₀ _).le) u
    have hZ₀'_eq0 : (∫ u, w₀' u ∂μ_S) = 0 := le_antisymm (not_lt.mp hZ₀'_pos) hZ₀'_nn
    have hsum_w₀ : (∫ u, w₀' u ∂μ_S) + (∫ u, G_setᶜ.indicator w₀ u ∂μ_S) = ∫ u, w₀ u ∂μ_S := by
      rw [← integral_add hw₀'_int (hw₀_int.indicator hG_m.compl)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [w₀']
      by_cases hu : u ∈ G_set <;> simp [hu]
    have hp₀_eq1 : oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₀ = 1 := by
      rw [hrw0_bad]
      have hbad_eq : (∫ u, G_setᶜ.indicator w₀ u ∂μ_S) = ∫ u, w₀ u ∂μ_S := by linarith
      rw [hbad_eq, div_self hZ₀_pos.ne']
    have hE₁_bd : |oneRungRefPickup G hNf s a β Λ F Vc₁| ≤ B :=
      abs_oneRungRefPickup_le G hNf hs a β Λ hF.measurable hB Vc₁
    have hE₀_bd : |oneRungRefPickup G hNf s a β Λ F Vc₀| ≤ B :=
      abs_oneRungRefPickup_le G hNf hs a β Λ hF.measurable hB Vc₀
    have hdiff_2B : |oneRungRefPickup G hNf s a β Λ F Vc₁ -
        oneRungRefPickup G hNf s a β Λ F Vc₀| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith)
    have h2Bp₁ : 0 ≤ 2 * B *
        oneRungRefPickup G hNf s a β Λ (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₁ :=
      mul_nonneg (by linarith) hp₁_nn
    rw [hp₀_eq1]
    linarith [hdiff_2B, hexp_term_nn, h2Bp₁]

/-! ## Section 3 (`OSWP3`): Task A3 EXIT — Part (a) on the Lattice with Pockets -/

private def badRegionSet_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) : Set (Link4D Nf → G) :=
  { U' | ∃ w ∈ Γ, (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w w }

private def badRegionInd_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) : (Link4D Nf → G) → ℝ :=
  (badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ).indicator fun _ ↦ (1 : ℝ)

private lemma badRegionInd_props_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) :
    MeasurableSet (badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ) ∧
    Measurable (badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ) ∧
    (∀ U', 0 ≤ badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U' ∧
      badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U' ≤ 1) ∧
    (badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ ⊆
      existsConnectedBadPocketSection
        (fun z ↦ { U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z })
        0 Γ 1) ∧
    (∀ {U₁ U₂ : Link4D Nf → G},
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 1 Γ → U₁ e = U₂ e) →
      badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U₁ = badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U₂) := by
  have hm_set : MeasurableSet (badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ) := by
    have heq : badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ =
        ⋃ w ∈ Γ, { U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w w } := by
      ext U'; simp [badRegionSet_oswp3]
    rw [heq]
    exact Finset.measurableSet_biUnion Γ fun w _ ↦ measurableSet_badCellSection L hNf δ_f δ_w Vc w
  refine ⟨hm_set, measurable_const.indicator hm_set,
    fun U' ↦ indicator_one_mem_Icc _ U', fun U' hU' ↦ ?_, fun {U₁ U₂} hagree ↦ ?_⟩
  · obtain ⟨w, hwΓ, hbad⟩ := hU'
    refine ⟨{w}, ?_, by simp, ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self w, hwΓ⟩⟩,
      fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hbad⟩
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact ⟨[w], List.cons_ne_nil w [], trivial,
      fun u hu ↦ Finset.mem_singleton.mpr (List.mem_singleton.mp hu), rfl, rfl⟩
  · have hmem_iff : U₁ ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ ↔
        U₂ ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ := by
      refine exists_congr fun w ↦ and_congr_right fun hwΓ ↦ ?_
      have hw0 : w ∈ regCollarBlocks Nc 0 Γ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, w, hwΓ, by rw [siteInfDist_self]⟩
      have hw1 : w ∈ regCollarBlocks Nc 1 Γ := regCollarBlocks_mono Γ (Nat.zero_le 1) hw0
      have hshift1 : ∀ (x : Site4D Nf) (α : Fin 4), fineBlock4D hNf x = w →
          fineBlock4D hNf (shiftSite4D x α) ∈ regCollarBlocks Nc 1 Γ := fun x α hx ↦ by
        have hx0 : fineBlock4D hNf x ∈ regCollarBlocks Nc 0 Γ := by rwa [hx]
        exact fineBlock4D_shift_mem_regCollarBlocks hNf Γ (le_refl 1) hx0 α
      have hpl_eq : ∀ q ∈ cellPlaqFinset (Nf := Nf) w,
          plaquetteHolonomy4D U₁ q = plaquetteHolonomy4D U₂ q := fun q hq ↦ by
        obtain ⟨⟨ξ, pq⟩, _, rfl⟩ := Finset.mem_image.mp hq
        have hfb : fineBlock4D hNf (blockSite4D (Nf := Nf) w ξ) = w :=
          fineBlock4D_blockSite4D hNf w ξ
        have hb0 : fineBlock4D hNf (blockSite4D (Nf := Nf) w ξ) ∈ regCollarBlocks Nc 1 Γ := by
          rwa [hfb]
        exact plaquetteHolonomy4D_congr_links _
          (hagree _ hb0)
          (hagree _ (hshift1 _ pq.1.1 hfb))
          (hagree _ (hshift1 _ pq.1.2 hfb))
          (hagree _ hb0)
      have hlt_eq : ∀ μ : Fin 4,
          longTwoStep U₁ (dblSite4D w) μ = longTwoStep U₂ (dblSite4D w) μ := fun μ ↦ by
        have hdbl : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w (fun _ ↦ false) := by
          funext ρ; simp [dblSite4D, blockSite4D]
        have hfb : fineBlock4D hNf (dblSite4D (Nf := Nf) w) = w := by
          rw [hdbl]; exact fineBlock4D_blockSite4D hNf w _
        unfold longTwoStep
        rw [hagree _ (by rwa [hfb]), hagree _ (hshift1 _ μ hfb)]
      unfold cellBadStepEvent
      simp only [Set.mem_ofPred_eq]
      refine or_congr (exists_congr fun q ↦ and_congr_right fun hq ↦ by rw [hpl_eq q hq])
        (exists_congr fun μ ↦ by rw [hlt_eq μ])
    unfold badRegionInd_oswp3
    by_cases h1 : U₁ ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem_iff.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem_iff.mpr h2))]

private lemma poly_mul_exp_neg_le_exp_half_oswp3 (N : ℕ) {K_pre c_a c_e : ℝ}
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

/-- Arbitrary-threshold single-cell bad-region bound derived directly from Task A2's
    `pocketPerLinkMeanDistanceAtSizeHyp_holds` and Root 957's size-`1` pocket bound. -/
private lemma badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {δ_f_u δ_w_u : ℝ} (hδf_pos : 0 < δ_f_u) (hgap_lt : 256 * δ_f_u < δ_w_u) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Γ : Finset (Site4D Nc))
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ Γ → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) Γ →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (U : Link4D Nf → G),
        ∃ q₀ : ℝ, 0 < q₀ ∧ 2 * q₀ ≤ Real.exp (-(c_gain * β / 4)) ∧
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              (badRegionInd_oswp3 L hNf δ_f_u δ_w_u Vc Γ) Vc U ≤
            (Γ.card : ℝ) * (2 * q₀) := by
  let d := L.repDim
  have hd_ge2 : 2 ≤ d := L.hrepDim
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hd_ge2)
  have ha_le1 : a_ker ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      nlinarith only [hd2]
    exact ha_max.trans (div_le_one_of_le₀ h1 (by positivity))
  let c_gain : ℝ := min δ_f_u (a_ker * (δ_w_u / 2 - 128 * δ_f_u))
  have hcg_pos : 0 < c_gain := lt_min hδf_pos (mul_pos ha_pos (by linarith only [hgap_lt]))
  have hcg_scale : ∀ {β : ℝ}, 0 ≤ β →
      min (β * δ_f_u) ((a_ker * β) * (δ_w_u / 2 - 128 * δ_f_u)) = c_gain * β :=
    fun {β} hβ_nn ↦ by
      have h1 : β * δ_f_u = δ_f_u * β := mul_comm _ _
      have h2 : (a_ker * β) * (δ_w_u / 2 - 128 * δ_f_u) =
          (a_ker * (δ_w_u / 2 - 128 * δ_f_u)) * β := by ring
      rw [h1, h2, ← min_mul_of_nonneg _ _ hβ_nn]
  obtain ⟨_, _, _, _, _, _, _, hPL_gen⟩ :=
    pocketPerLinkMeanDistanceAtSizeHyp_holds L ha_pos ha_max
  let η_target : ℝ := c_gain / 12000000
  have hη_pos : 0 < η_target := div_pos hcg_pos (by norm_num)
  obtain ⟨D₀, T_c_max_1, β₀, hD0_pos, hTc1_pos, hβ0_ge1, hPL⟩ := hPL_gen hη_pos
  let T_c_max : ℝ := min T_c_max_1 (c_gain / 30720)
  have hTc_max_pos : 0 < T_c_max := lt_min hTc1_pos (div_pos hcg_pos (by norm_num))
  let ε_net : ℝ := c_gain / 160000
  have hεnet_pos : 0 < ε_net := div_pos hcg_pos (by norm_num)
  let M_net : ℕ := Nat.ceil (2 * (d : ℝ) / Real.sqrt ε_net) + 1
  have hMnet_pos : 0 < M_net := Nat.succ_pos _
  have hMε_net : 4 * (d : ℝ) ^ 2 < ε_net * (M_net : ℝ) ^ 2 := by
    have hsq_pos : 0 < Real.sqrt ε_net := Real.sqrt_pos.mpr hεnet_pos
    have hlt : 2 * (d : ℝ) / Real.sqrt ε_net < (M_net : ℝ) := by
      dsimp [M_net]; push_cast
      have hc := Nat.le_ceil (2 * (d : ℝ) / Real.sqrt ε_net)
      linarith only [hc]
    have hmul : 2 * (d : ℝ) < (M_net : ℝ) * Real.sqrt ε_net := (div_lt_iff₀ hsq_pos).mp hlt
    have hsq := pow_lt_pow_left₀ hmul (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hεnet_pos.le] at hsq
    linarith only [hsq]
  let K_pre : ℝ := 2 * (Real.exp 1 * (4 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ 8 *
    ((M_net : ℝ) ^ (d * (d * 2))) ^ 128
  have hKpre_pos : 0 < K_pre := by dsimp [K_pre]; positivity
  obtain ⟨β_poly, _, hβpoly_le⟩ := poly_mul_exp_neg_le_exp_half_oswp3
    (8 * (d * (d * 2))) hKpre_pos ha_pos.le (div_pos hcg_pos (by norm_num : (0 : ℝ) < 2))
  let β_c : ℝ := max β₀ β_poly
  have hβc_ge1 : 1 ≤ β_c := hβ0_ge1.trans (le_max_left _ _)
  refine ⟨D₀, c_gain, T_c_max, β_c, hD0_pos, hcg_pos, hTc_max_pos, hβc_ge1, ?_⟩
  intro Nc Nf _ _ hNf Γ S _ hS Vc T_c hTc_nn hTc_le hVc β hβ U
  have hβ0 : β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβ_p : β_poly ≤ β := (le_max_right _ _).trans hβ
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
  let q₀ : ℝ :=
    (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
      Real.exp ((1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
        (1 + (1 : ℝ)) * C₁ - min (β * δ_f_u) (a * (δ_w_u / 2 - 128 * δ_f_u))) *
      ((M_net : ℝ) ^ (d * (d * 2))) ^ 128
  have hq0_pos : 0 < q₀ := by dsimp [q₀]; positivity
  have h2q0_le : 2 * q₀ ≤ Real.exp (-(c_gain * β / 4)) := by
    have hexp_arg : (1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
          (1 + (1 : ℝ)) * C₁ - min (β * δ_f_u) (a * (δ_w_u / 2 - 128 * δ_f_u)) ≤
        -(c_gain / 2 * β) := by
      rw [hcg_scale hβ_pos.le]
      have hTc_cg : T_c ≤ c_gain / 30720 := hTc_le.trans (min_le_right _ _)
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
        dsimp only [η_target] at hm2 ⊢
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
        dsimp only [ε_net] at hm2 ⊢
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
        dsimp only [K_pre, a]
        rw [mul_pow (4 * (d : ℝ) ^ 3) (1 + a_ker * β) (d * (d * 2)),
          mul_pow (Real.exp 1) _ 8, mul_pow ((4 * (d : ℝ) ^ 3) ^ _) _ 8, ← pow_mul]
        ring
      have h1 : 2 * q₀ =
          (2 * ((Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
            ((M_net : ℝ) ^ (d * (d * 2))) ^ 128)) *
          Real.exp ((1 + (1 : ℝ)) * ((16 * β * 384 + 112 * a * 8) * ε_net) +
            (1 + (1 : ℝ)) * C₁ - min (β * δ_f_u) (a * (δ_w_u / 2 - 128 * δ_f_u))) := by
        dsimp only [q₀]; ring
      rw [h1, hpre_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    exact hq_rw.trans ((hβpoly_le hβ_p).trans_eq (by congr 1; ring))
  let f_pkt : (Link4D Nf → G) → ℝ :=
    (existsConnectedBadPocketSection
      (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f_u δ_w_u z})
      0 Γ 1).indicator fun _ ↦ (1 : ℝ)
  have hf_m : Measurable f_pkt :=
    measurable_const.indicator (measurableSet_existsConnectedBadPocketSection
      (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f_u δ_w_u z})
      (fun z ↦ measurableSet_badCellSection L hNf δ_f_u δ_w_u Vc z) 0 Γ 1)
  have hf_b : ∀ U' : Link4D Nf → G, |f_pkt U'| ≤ 1 := fun U' ↦ by
    have hr := indicator_one_mem_Icc
      (existsConnectedBadPocketSection
        (fun z ↦ {U'' : Link4D Nf → G | (Vc, U'') ∈ cellBadStepEvent L hNf δ_f_u δ_w_u z})
        0 Γ 1) U'
    rw [abs_of_nonneg hr.1]; exact hr.2
  have hunif : ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (nonTreeSubSlice hNf S) f_pkt Vc U' ≤
        (Γ.card : ℝ) * (2 * q₀) := fun U' ↦ by
    have hS0 : ∀ e : Link4D Nf,
        e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈ regCollarBlocks Nc (2 * (1 - 1) * 0 + 0 + D₀) Γ → S e := by
      simpa using hS
    have hVc0 : ∀ P_c : Plaquette4D Nc,
        P_c.1 ∈ regCollarBlocks Nc (2 * (1 - 1) * 0 + 0 + D₀ + 4) Γ →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := by
      simpa using hVc
    have hPL_U' := hPL hNf 0 Γ (le_refl 1) S hS0 Vc hTc_nn
      (hTc_le.trans (min_le_left _ _)) hVc0 hβ0 U'
    have hraw := stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize
      L hNf ha_nn hβ_pos.le hδf_pos.le hgap_lt.le hMnet_pos hMε_net
      zero_lt_one (mul_one (1 : ℝ)) (nonTreeSubSlice hNf S) Vc U' 0 Γ
      hη_pos.le hγ_pos le_rfl (le_refl 1) hPL_U'
    simpa [q₀] using hraw
  have hbd_S := stepSetCondExpect_le_of_nonTreeSubSlice_uniform G hNf
    L.carrier.continuous_wilsonPlaq a β S hf_m hf_b Vc hunif U
  obtain ⟨_, hbad_m, hbad_r, hbad_sub, _⟩ := badRegionInd_props_oswp3 L hNf δ_f_u δ_w_u Vc Γ
  have hmono := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq a β S hbad_m hf_m
    (B₁ := 1) (fun U' ↦ by rw [abs_of_nonneg (hbad_r U').1]; exact (hbad_r U').2) hf_b
    (fun U' ↦ by
      by_cases hU' : U' ∈ badRegionSet_oswp3 L hNf δ_f_u δ_w_u Vc Γ
      · dsimp only [badRegionInd_oswp3, f_pkt]
        rw [Set.indicator_of_mem hU', Set.indicator_of_mem (hbad_sub hU')]
      · dsimp only [badRegionInd_oswp3]
        rw [Set.indicator_of_notMem hU']
        exact (indicator_one_mem_Icc _ U').1) Vc U
  exact ⟨q₀, hq0_pos, h2q0_le, hmono.trans hbd_S⟩

/-- **`OSWP2` (`wideSliceRefPickup_interiorCoarse_diff_le_of_chartEvent_with_pockets`).**
    Welds `oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent` directly with Task A2's
    bad-pocket bound: on any region `Λ` holding the `D₀`-collar of `regCollarBlocks 1 Λ`, when
    `Vc₁` and `Vc₀` agree on `regCollarBlocks 2 Λ \ Λ`, stay within `δ_w / 4` on the active coarse
    links of `Λ`, are smooth on the `(D₀ + 4)`-collar, and satisfy `hker_ratio` outside
    `badRegionSet` of `regCollarBlocks 1 Λ`, both `2`-collar complement terms are bounded
    unconditionally by `|regCollarBlocks 1 Λ| * exp(-(c_gain * β / 4))`. -/
theorem wideSliceRefPickup_interiorCoarse_diff_le_of_chartEvent_with_pockets
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (δ_f δ_w c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < δ_f ∧ 256 * δ_f < δ_w ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {M_c : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
        (Λ : Finset (Site4D (cube4 M_c)))
        (_hΛ_col : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks (cube4 M_c) D₀ (regCollarBlocks (cube4 M_c) 1 Λ) →
          fineBlock4D hNf e.1 ∈ Λ)
        {F : (Link4D Nf → G) → ℝ} (_hF : Continuous F) {B δ : ℝ}
        (_hδ : 0 ≤ δ) (_hB : ∀ U, |F U| ≤ B)
        (_hF_loc : ∀ W₁ W₂ : Link4D Nf → G,
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks (cube4 M_c) 2 Λ →
            W₁ e = W₂ e) → F W₁ = F W₂)
        {Vc₁ Vc₀ : Link4D (cube4 M_c) → G}
        (_hV_ring : ∀ ℓ : Link4D (cube4 M_c),
          ℓ.1 ∈ regCollarBlocks (cube4 M_c) 2 Λ → ℓ.1 ∉ Λ → Vc₁ ℓ = Vc₀ ℓ)
        (_hV_close : ∀ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
          pairDeficit L.carrier.rep (Vc₁ ℓ) (Vc₀ ℓ) ≤ δ_w / 4)
        {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₁ : ∀ P_c : Plaquette4D (cube4 M_c),
          P_c.1 ∈ regCollarBlocks (cube4 M_c) (D₀ + 4) (regCollarBlocks (cube4 M_c) 1 Λ) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc₁ P_c) ≤ T_c)
        (_hVc₀ : ∀ P_c : Plaquette4D (cube4 M_c),
          P_c.1 ∈ regCollarBlocks (cube4 M_c) (D₀ + 4) (regCollarBlocks (cube4 M_c) 1 Λ) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc₀ P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (_hker_ratio : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
          let W₀ := patchLinks (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc₀)
          (∀ z ∈ regCollarBlocks (cube4 M_c) 1 Λ,
            (Vc₀, W₀) ∉ cellBadStepEvent L hNf δ_f δ_w z) →
          Real.exp (-δ) *
              (∏ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
                stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β) W₀ ℓ (Vc₀ ℓ)) ≤
            (∏ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
              stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β) W₀ ℓ (Vc₁ ℓ)) ∧
          (∏ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
              stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β) W₀ ℓ (Vc₁ ℓ)) ≤
            Real.exp δ *
              (∏ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
                stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β) W₀ ℓ (Vc₀ ℓ))),
        |wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf Λ) F Vc₁ -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf Λ) F Vc₀| ≤
          B * (Real.exp (2 * δ) - 1) +
            4 * B * ((regCollarBlocks (cube4 M_c) 1 Λ).card : ℝ) *
              Real.exp (-(c_gain * β / 4)) := by
  let δ_f : ℝ := 1 / 1000
  let δ_w : ℝ := 1
  have hδf : 0 < δ_f := by dsimp [δ_f]; norm_num
  have hgap : 256 * δ_f < δ_w := by dsimp [δ_f, δ_w]; norm_num
  have hδf4 : 0 < δ_f / 4 := by dsimp [δ_f]; norm_num
  have hgap4 : 256 * (δ_f / 4) < δ_w / 4 := by dsimp [δ_f, δ_w]; norm_num
  obtain ⟨D₀_0, c_gain_0, T_c_max_0, β_c_0, hD0_0, hcg_0, hTc_0, hβc_0, hbd_0⟩ :=
    badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 L ha_pos ha_max hδf hgap
  obtain ⟨D₀_1, c_gain_1, T_c_max_1, β_c_1, _, hcg_1, hTc_1, _, hbd_1⟩ :=
    badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 L ha_pos ha_max hδf4 hgap4
  let D₀ : ℕ := max D₀_0 D₀_1
  let c_gain : ℝ := min c_gain_0 c_gain_1
  let T_c_max : ℝ := min T_c_max_0 T_c_max_1
  let β_c : ℝ := max β_c_0 β_c_1
  refine ⟨D₀, δ_f, δ_w, c_gain, T_c_max, β_c,
    lt_of_lt_of_le hD0_0 (le_max_left _ _), hδf, hgap,
    lt_min hcg_0 hcg_1, lt_min hTc_0 hTc_1,
    hβc_0.trans (le_max_left _ _), ?_⟩
  intro M_c _ Nf _ hNf Λ hΛ_col F hF B δ hδ hB hF_loc Vc₁ Vc₀ hV_ring hV_close
    T_c hTc_nn hTc_le hVc₁ hVc₀ β hβ hker_ratio
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ ↦ 1))
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((hβc_0.trans (le_max_left _ _)).trans hβ)
  let Γ := regCollarBlocks (cube4 M_c) 1 Λ
  let E_good : Set (Link4D Nf → G) := (badRegionSet_oswp3 L hNf δ_f δ_w Vc₀ Γ)ᶜ
  obtain ⟨hbad0_m, hbad0_fm, hbad0_r, _, hbad0_loc⟩ :=
    badRegionInd_props_oswp3 L hNf δ_f δ_w Vc₀ Γ
  obtain ⟨_, hbad1_fm, hbad1_r, _, _⟩ :=
    badRegionInd_props_oswp3 L hNf (δ_f / 4) (δ_w / 4) Vc₁ Γ
  have hmain := oneRungRefPickup_interiorCoarse_diff_le_of_chartEvent G hNf
    L.carrier.continuous_wilsonPlaq (a_ker * β) β Λ hF hδ hB hF_loc hV_ring
    hbad0_m.compl (fun u hu ↦ hker_ratio u fun z hz hbz ↦ hu ⟨z, hz, hbz⟩)
  dsimp only at hmain
  have hcol11_sub2 : regCollarBlocks (cube4 M_c) 1 Γ ⊆ regCollarBlocks (cube4 M_c) 2 Λ :=
    fun w hw ↦ by
      obtain ⟨_, z, hz, hwz⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, x, hx, hzx⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, x, hx,
        (siteInfDist_triangle w z x).trans (by omega)⟩
  let E_col : Set (Link4D Nf → G) := { W | collar2ProjField hNf Λ Vc₀ W ∈ E_good }
  have hEcol_compl_eq : E_colᶜ.indicator (fun _ ↦ (1 : ℝ)) =
      badRegionInd_oswp3 L hNf δ_f δ_w Vc₀ Γ := by
    funext W
    have hloc_eq := hbad0_loc (U₁ := collar2ProjField hNf Λ Vc₀ W) (U₂ := W) fun e he ↦ by
      unfold collar2ProjField
      simp only [hcol11_sub2 he, ↓reduceIte]
    dsimp only [E_col, E_good, badRegionInd_oswp3] at hloc_eq ⊢
    by_cases hW : collar2ProjField hNf Λ Vc₀ W ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc₀ Γ
    · have h1 : W ∈ ({ W' | collar2ProjField hNf Λ Vc₀ W' ∈
          (badRegionSet_oswp3 L hNf δ_f δ_w Vc₀ Γ)ᶜ })ᶜ := not_not.mpr hW
      rw [Set.indicator_of_mem h1, ← hloc_eq, Set.indicator_of_mem hW]
    · have h1 : W ∉ ({ W' | collar2ProjField hNf Λ Vc₀ W' ∈
          (badRegionSet_oswp3 L hNf δ_f δ_w Vc₀ Γ)ᶜ })ᶜ := fun hc ↦ hc hW
      rw [Set.indicator_of_notMem h1, ← hloc_eq, Set.indicator_of_notMem hW]
  have hbad0_le_bad1 : ∀ W : Link4D Nf → G,
      badRegionInd_oswp3 L hNf δ_f δ_w Vc₀ Γ W ≤
        badRegionInd_oswp3 L hNf (δ_f / 4) (δ_w / 4) Vc₁ Γ W := fun W ↦ by
    by_cases hW : W ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc₀ Γ
    · have hW1 : W ∈ badRegionSet_oswp3 L hNf (δ_f / 4) (δ_w / 4) Vc₁ Γ := by
        obtain ⟨z, hzΓ, hbz⟩ := hW
        refine ⟨z, hzΓ, ?_⟩
        rcases hbz with ⟨q, hq, hpl⟩ | ⟨μ, hwire⟩
        · exact Or.inl ⟨q, hq, (by linarith only [hδf] : δ_f / 4 ≤ δ_f).trans hpl⟩
        · refine Or.inr ⟨μ, ?_⟩
          have hclose_z : pairDeficit L.carrier.rep (Vc₁ (z, μ)) (Vc₀ (z, μ)) ≤ δ_w / 4 := by
            by_cases hzΛ : z ∈ Λ
            · exact hV_close (z, μ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hzΛ⟩)
            · have hz2 : z ∈ regCollarBlocks (cube4 M_c) 2 Λ :=
                regCollarBlocks_mono Λ (by decide : 1 ≤ 2) hzΓ
              rw [hV_ring (z, μ) hz2 hzΛ, pairDeficit_self]
              dsimp [δ_w]; norm_num
          have htri := pairDeficit_triangle L.carrier.rep
            (longTwoStep W (dblSite4D z) μ) (Vc₁ (z, μ)) (Vc₀ (z, μ))
          change δ_w ≤ pairDeficit L.carrier.rep (longTwoStep W (dblSite4D z) μ) (Vc₀ (z, μ))
            at hwire
          change δ_w / 4 ≤ pairDeficit L.carrier.rep (longTwoStep W (dblSite4D z) μ) (Vc₁ (z, μ))
          linarith only [hwire, htri, hclose_z]
      dsimp only [badRegionInd_oswp3]
      rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW1]
    · dsimp only [badRegionInd_oswp3]
      rw [Set.indicator_of_notMem hW]
      exact (hbad1_r W).1
  obtain ⟨q₀_0, _, h2q0_0, hpkt_0⟩ := hbd_0 hNf Γ (regNonTreeLinkSet hNf Λ)
    (fun e hnt he ↦ ⟨hnt, hΛ_col e hnt (regCollarBlocks_mono Γ (le_max_left D₀_0 D₀_1) he)⟩)
    Vc₀ hTc_nn (hTc_le.trans (min_le_left _ _))
    (fun P_c hPc ↦ hVc₀ P_c (regCollarBlocks_mono Γ (Nat.add_le_add_right (le_max_left _ _) 4) hPc))
    ((le_max_left _ _).trans hβ) (canonicalFineField hNf Vc₀)
  obtain ⟨q₀_1, _, h2q0_1, hpkt_1⟩ := hbd_1 hNf Γ (regNonTreeLinkSet hNf Λ)
    (fun e hnt he ↦ ⟨hnt, hΛ_col e hnt (regCollarBlocks_mono Γ (le_max_right D₀_0 D₀_1) he)⟩)
    Vc₁ hTc_nn (hTc_le.trans (min_le_right _ _))
    (fun P_c hPc ↦ hVc₁ P_c
      (regCollarBlocks_mono Γ (Nat.add_le_add_right (le_max_right _ _) 4) hPc))
    ((le_max_right _ _).trans hβ) (canonicalFineField hNf Vc₁)
  have hmono_1 := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    (regNonTreeLinkSet hNf Λ) hbad0_fm hbad1_fm
    (B₁ := 1) (fun W ↦ by rw [abs_of_nonneg (hbad0_r W).1]; exact (hbad0_r W).2)
    (B₂ := 1) (fun W ↦ by rw [abs_of_nonneg (hbad1_r W).1]; exact (hbad1_r W).2)
    hbad0_le_bad1 Vc₁ (canonicalFineField hNf Vc₁)
  have hrate_0 : Real.exp (-(c_gain_0 * β / 4)) ≤ Real.exp (-(c_gain * β / 4)) :=
    Real.exp_le_exp.mpr (by
      have hm := mul_le_mul_of_nonneg_right (min_le_left c_gain_0 c_gain_1) hβ_pos.le
      linarith only [hm])
  have hrate_1 : Real.exp (-(c_gain_1 * β / 4)) ≤ Real.exp (-(c_gain * β / 4)) :=
    Real.exp_le_exp.mpr (by
      have hm := mul_le_mul_of_nonneg_right (min_le_right c_gain_0 c_gain_1) hβ_pos.le
      linarith only [hm])
  have hp₀_le : oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Λ
      (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₀ ≤
      (Γ.card : ℝ) * Real.exp (-(c_gain * β / 4)) := by
    rw [hEcol_compl_eq]
    exact hpkt_0.trans (mul_le_mul_of_nonneg_left (h2q0_0.trans hrate_0) (Nat.cast_nonneg _))
  have hp₁_le : oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Λ
      (E_colᶜ.indicator fun _ ↦ (1 : ℝ)) Vc₁ ≤
      (Γ.card : ℝ) * Real.exp (-(c_gain * β / 4)) := by
    rw [hEcol_compl_eq]
    exact (hmono_1.trans hpkt_1).trans
      (mul_le_mul_of_nonneg_left (h2q0_1.trans hrate_1) (Nat.cast_nonneg _))
  change |oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Λ F Vc₁ -
      oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Λ F Vc₀| ≤ _
  have hsum_bad := mul_le_mul_of_nonneg_left (add_le_add hp₁_le hp₀_le)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB_nn)
  dsimp only [E_col] at hsum_bad
  linarith only [hmain, hsum_bad]

/-! ## Section 3 (`OSWP3`): All-Outside Joint Rough Weights and Wide-Slice Shield -/

private lemma badRegionInd_readsTreeGaugeOn_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (Γ : Finset (Site4D Nc)) :
    ReadsTreeGaugeOn hNf (regCollarBlocks Nc 1 Γ) (badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ) := by
  have hinv : ∀ U : Link4D Nf → G,
      badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ (gaugeTransform4D (intraBlockTreeGauge hNf U) U) =
        badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U := fun U ↦ by
    let g := intraBlockTreeGauge hNf U
    have hcg : ∀ y : Site4D Nc, g (dblSite4D y) = 1 := fun y ↦
      congrFun (coarseGaugeOf_intraBlockTreeGauge hNf U) y
    have hiff : gaugeTransform4D g U ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ ↔
        U ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ := by
      refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
      unfold cellBadStepEvent
      simp only [Set.mem_ofPred_eq]
      refine or_congr (exists_congr fun q ↦ and_congr_right fun _ ↦ ?_)
        (exists_congr fun μ ↦ ?_)
      · change δ_f ≤ (L.repDim : ℝ) -
            charPlaq G L.carrier.rep (plaquetteHolonomy4D (gaugeTransform4D g U) q) ↔ _
        rw [charPlaq_plaquetteHolonomy4D_gaugeTransform L.carrier.rep]
        rfl
      · have hlt_g : longTwoStep (gaugeTransform4D g U) (dblSite4D z) μ =
            longTwoStep U (dblSite4D z) μ := by
          unfold longTwoStep gaugeTransform4D
          dsimp only
          have h2 : shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
              dblSite4D (Nf := Nf) (shiftSite4D z μ) :=
            shift2_dblSite4D_orp hNf z μ
          rw [hcg z, one_mul, h2, hcg (shiftSite4D z μ), inv_one, mul_one,
            mul_assoc, inv_mul_cancel_left]
        rw [hlt_g]
    unfold badRegionInd_oswp3
    by_cases hU : U ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ
    · rw [Set.indicator_of_mem (hiff.mpr hU), Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem (fun hc ↦ hU (hiff.mp hc)), Set.indicator_of_notMem hU]
  intro U₁ U₂ hagree
  rw [← hinv U₁, ← hinv U₂, (treeGaugeFixedNonTree_props G hNf).2.2.2 U₁,
    (treeGaugeFixedNonTree_props G hNf).2.2.2 U₂]
  refine (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc Γ).2.2.2.2 fun e he ↦ ?_
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [extendTreeOne_nonTree _ ⟨e, hnt⟩, extendTreeOne_nonTree _ ⟨e, hnt⟩]
    exact hagree ⟨e, hnt⟩ he
  · rw [extendTreeOne_tree _ hnt, extendTreeOne_tree _ hnt]

private lemma disjointRegNonTreeSlices_stepSetCondExpect_prod_le_oswp3
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) {p_rough : ℝ} (hp : 0 ≤ p_rough) :
    ∀ (m : ℕ) (Λ : Fin m → Finset (Site4D Nc))
      (ρ : Fin m → (Link4D Nf → G) → ℝ),
      (∀ i e, regNonTreeLinkSet hNf (Λ i) e → S e) →
      (∀ i j, i ≠ j → Disjoint (Λ i) (Λ j)) →
      (∀ i, Measurable (ρ i)) →
      (∀ i U', 0 ≤ ρ i U' ∧ ρ i U' ≤ 1) →
      (∀ i, ReadsTreeGaugeOn hNf (Λ i) (ρ i)) →
      (∀ i U', stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β
        (regNonTreeLinkSet hNf (Λ i)) (ρ i) Vc U' ≤ p_rough) →
      ∀ U : Link4D Nf → G,
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ ∏ i : Fin m, ρ i U') Vc U ≤ p_rough ^ m := by
  intro m
  induction m with
  | zero =>
      intro _ _ _ _ _ _ _ _ U
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
      rw [stepSetCondExpect_const G hs a β S 1 Vc U]
  | succ m ih =>
      intro Λ ρ hsub hdisj hρ_m hρ_bd hρ_reads hρ_pt U
      let Δ_last := regNonTreeLinkSet hNf (Λ (Fin.last m))
      let f : (Link4D Nf → G) → ℝ := ρ (Fin.last m)
      let g : (Link4D Nf → G) → ℝ := fun U' ↦ ∏ i : Fin m, ρ i.castSucc U'
      have hf_m : Measurable f := hρ_m (Fin.last m)
      have hg_m : Measurable g :=
        Finset.measurable_prod Finset.univ fun i _ ↦ hρ_m i.castSucc
      have hg_nn : ∀ U', 0 ≤ g U' := fun U' ↦
        Finset.prod_nonneg fun i _ ↦ (hρ_bd i.castSucc U').1
      have hg_le1 : ∀ U', g U' ≤ 1 := fun U' ↦ by
        dsimp only [g]
        have hunit : ∀ s_f : Finset (Fin m), (∏ i ∈ s_f, ρ i.castSucc U') ≤ 1 := fun s_f ↦ by
          induction s_f using Finset.cons_induction with
          | empty => simp
          | cons i₀ t _ ihs =>
              rw [Finset.prod_cons]
              have h0 := (hρ_bd i₀.castSucc U').1
              have h1 := (hρ_bd i₀.castSucc U').2
              have ht0 : 0 ≤ ∏ i ∈ t, ρ i.castSucc U' :=
                Finset.prod_nonneg fun i _ ↦ (hρ_bd i.castSucc U').1
              nlinarith
        exact hunit Finset.univ
      have hg_b : ∀ U', |g U'| ≤ 1 := fun U' ↦ by
        rw [abs_of_nonneg (hg_nn U')]; exact hg_le1 U'
      have hfg_b : ∀ U', |f U' * g U'| ≤ 1 := fun U' ↦ by
        have hf0 := (hρ_bd (Fin.last m) U').1
        have hf1 := (hρ_bd (Fin.last m) U').2
        rw [abs_of_nonneg (mul_nonneg hf0 (hg_nn U'))]
        nlinarith [hg_nn U', hg_le1 U']
      have hprod_eq : (fun U' : Link4D Nf → G ↦ ∏ i : Fin (m + 1), ρ i U') =
          fun U' ↦ f U' * g U' := by
        funext U'; rw [Fin.prod_univ_castSucc]; dsimp only [f, g]; ring
      rw [hprod_eq,
        ← stepSetCondExpect_tower G hs a β Δ_last S (hsub (Fin.last m))
          (f := fun U' ↦ f U' * g U') (hf_m.mul hg_m) hfg_b Vc U]
      have hg_off : ∀ (U' : Link4D Nf → G) (u : Subtype Δ_last → G),
          g (patchLinks Δ_last u U') = g U' := fun U' u ↦ by
        dsimp only [g]
        refine Finset.prod_congr rfl fun i _ ↦ hρ_reads i.castSucc _ _ fun w hw ↦ ?_
        have hnot : fineBlock4D hNf w.1.1 ∉ Λ (Fin.last m) :=
          Finset.disjoint_left.mp (hdisj i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne) hw
        rw [(treeGaugeFixedNonTree_patchLinks_regNonTree G hNf (Λ (Fin.last m)) u U').2]
        unfold patchNonTree regOutProj
        simp only [hnot, ↓reduceDIte]
      have hinner_le : ∀ U' : Link4D Nf → G,
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β Δ_last
            (fun U'' ↦ f U'' * g U'') Vc U' ≤ p_rough * g U' := fun U' ↦ by
        rw [stepSetCondExpect_pull_out_off_set G s a β Δ_last f g Vc U' (hg_off U'),
          mul_comm (g U')]
        exact mul_le_mul_of_nonneg_right (hρ_pt (Fin.last m) U') (hg_nn U')
      have hstep_mono := stepSetCondExpect_mono G hs a β S
        (measurable_stepSetCondExpect G hs a β Δ_last (hf_m.mul hg_m) Vc)
        (hg_m.const_mul p_rough)
        (B₁ := 1) (fun U' ↦ abs_stepSetCondExpect_le G hs a β Δ_last (hf_m.mul hg_m) hfg_b Vc U')
        (B₂ := p_rough) (fun U' ↦ by
          rw [abs_mul, abs_of_nonneg hp]
          exact (mul_le_mul_of_nonneg_left (hg_b U') hp).trans_eq (mul_one p_rough))
        hinner_le Vc U
      rw [stepSetCondExpect_const_mul G s a β S p_rough g Vc U] at hstep_mono
      have hih := ih (fun i ↦ Λ i.castSucc) (fun i ↦ ρ i.castSucc)
        (fun i ↦ hsub i.castSucc)
        (fun i j hij ↦ hdisj i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij))
        (fun i ↦ hρ_m i.castSucc) (fun i ↦ hρ_bd i.castSucc)
        (fun i ↦ hρ_reads i.castSucc) (fun i ↦ hρ_pt i.castSucc) U
      calc stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
              (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β Δ_last
                (fun U'' ↦ f U'' * g U'') Vc U') Vc U
          ≤ p_rough * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S g Vc U := hstep_mono
        _ ≤ p_rough * p_rough ^ m := mul_le_mul_of_nonneg_left hih hp
        _ = p_rough ^ (m + 1) := by rw [pow_succ']

private lemma pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ : ℕ) {q₁ q₂ : ℕ} (hstep : q₁ + (D₀ + 2) ≤ q₂) :
    Disjoint
      (regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q₁)))
      (regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q₂))) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨_, y₁, hy₁, hwy1⟩ := Finset.mem_filter.mp hw1
  obtain ⟨_, x₁, hx₁, hyx1⟩ := Finset.mem_filter.mp hy₁
  obtain ⟨_, y₂, hy₂, hwy2⟩ := Finset.mem_filter.mp hw2
  obtain ⟨_, x₂, hx₂, hyx2⟩ := Finset.mem_filter.mp hy₂
  have hd1_hi : siteInfDist z₀ x₁ ≤ q₁ * (n + 9) + (n + 1) := (Finset.mem_filter.mp hx₁).2.2
  have hd2_lo : q₂ * (n + 9) ≤ siteInfDist z₀ x₂ := (Finset.mem_filter.mp hx₂).2.1
  have hzw_hi : siteInfDist z₀ w ≤ q₁ * (n + 9) + n + 4 + D₀ := by
    have h1 := siteInfDist_triangle z₀ x₁ y₁
    have h2 := siteInfDist_triangle z₀ y₁ w
    rw [siteInfDist_symm y₁ x₁] at hyx1
    rw [siteInfDist_symm w y₁] at hwy1
    omega
  have hzw_lo : q₂ * (n + 9) ≤ siteInfDist z₀ w + 3 + D₀ := by
    have h1 := siteInfDist_triangle z₀ w y₂
    have h2 := siteInfDist_triangle z₀ y₂ x₂
    omega
  have hgap : (q₁ + (D₀ + 2)) * (n + 9) ≤ q₂ * (n + 9) := Nat.mul_le_mul_right (n + 9) hstep
  nlinarith only [hzw_hi, hzw_lo, hgap]

/-- **`OSWP3` (`strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`).**
    Slice-size-free and all-outside joint rough weights across `(D₀ + 2)`-spaced stride groups:
    replaces Root 928's `|Θ|`-dependent `roughGroupWeight` and flat-`2`-ring hypothesis by
    `p = g * (2 * q₀)` (`2 * q₀ ≤ exp(-(c_gain * β / 4))`) across every decidable wide slice `S`
    and every outside configuration `U`. -/
theorem strideGroups_jointRough_allOutsides_freeOfSlice_le_pow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {r_sf r_plaq r_align : ℝ}
    (hrsf_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hrplaq_pos : 0 < r_plaq) (hralign_pos : 0 < r_align) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS₀ : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (concentricBlockAnnulus4D z₀ 0 (n + 1))) → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ n (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (U : Link4D Nf → G),
        ∃ q₀ : ℝ, 0 < q₀ ∧ 2 * q₀ ≤ Real.exp (-(c_gain * β / 4)) ∧
          (∀ a b, a ≤ b → b ≤ K →
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (roughRangeProd
                  (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
                  a b) Vc U ≤
              (g * (2 * q₀)) ^ (b - a)) ∧
          (∀ k ≤ K,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ (1 - cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align U') *
                  roughRangeProd
                    (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
                    0 k U') Vc U ≤
              (g * (2 * q₀)) ^ (k + 1)) := by
  have hlog_pos : 0 < frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    frobLogRadius_pos (carrierRange L) (isClosed_carrierRange L)
  let b_rad : ℝ := min (frobLogRadius (carrierRange L) (isClosed_carrierRange L) / 2)
    (min (r_sf / 2) (min (2 * r_plaq / 7) (r_align / 5)))
  have hb_pos : 0 < b_rad := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  let δ_f : ℝ := b_rad ^ 2 / 9000
  let δ_w : ℝ := 300 * δ_f
  have hδf_pos : 0 < δ_f := by dsimp [δ_f]; positivity
  have hδw_pos : 0 < δ_w := by dsimp [δ_w]; positivity
  have hgap_lt : 256 * δ_f < δ_w := by dsimp [δ_w]; linarith only [hδf_pos]
  have hsq_le : Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ b_rad := by
    rw [Real.sqrt_le_left hb_pos.le]
    have heq : 6112 * δ_f + 8 * δ_w = (8512 / 9000 : ℝ) * b_rad ^ 2 := by
      dsimp only [δ_w, δ_f]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg b_rad)).trans_eq (one_mul _)
  have hdel_lt : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    hsq_le.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hlog_pos]))
  have hrsf_b : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf := by
    have h1 : b_rad ≤ r_sf / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hsq_le, h1]
  have hrplaq_b : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq := by
    have h1 : b_rad ≤ 2 * r_plaq / 7 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [hsq_le, h1]
  have hralign_b : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align := by
    have h1 : b_rad ≤ r_align / 5 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [hsq_le, h1]
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hpkt⟩ :=
    badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 L ha_pos ha_max hδf_pos hgap_lt
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep K g hg₀ hg S _ hS₀ hS Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ U
  have hg_nn : 0 ≤ g := (Nat.cast_nonneg _).trans hg₀
  let Γ₀ := regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))
  let Γ_s : ℕ → Finset (Site4D Nc) :=
    fun i ↦ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))
  -- Note `q₀` in `hpkt` does not depend on `Γ`, `S`, or `U`; extract it at `Γ₀`
  obtain ⟨q₀, hq0_pos, h2q0_le, _⟩ := hpkt hNf Γ₀ S hS₀ Vc hTc_nn hTc_le hVc₀ hβ U
  -- Better: bound directly via `Real.exp (-(c_gain * β / 4)) / 2` so `q₀_eff` is manifestly global!
  let q_eff : ℝ := Real.exp (-(c_gain * β / 4)) / 2
  have hqeff_pos : 0 < q_eff := by dsimp [q_eff]; positivity
  have h2qeff_le : 2 * q_eff ≤ Real.exp (-(c_gain * β / 4)) := by dsimp [q_eff]; linarith
  have hp_nn : 0 ≤ g * (2 * q_eff) := by positivity
  have hidx_mono : ∀ {i j : ℕ}, i < j → idx i + (D₀ + 2) ≤ idx j := by
    intro i j hij
    induction hij with
    | refl => exact hstep i
    | @step m _ ih => exact ih.trans ((Nat.le_add_right (idx m) (D₀ + 2)).trans (hstep m))
  have hpt₀ : ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (regNonTreeLinkSet hNf (regCollarBlocks Nc D₀ Γ₀))
        (badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ₀) Vc U' ≤ g * (2 * q_eff) := fun U' ↦ by
    obtain ⟨q', _, h2q', hbd'⟩ := hpkt hNf Γ₀
      (regNonTreeLinkSet hNf (regCollarBlocks Nc D₀ Γ₀))
      (fun _ hnt he ↦ ⟨hnt, he⟩) Vc hTc_nn hTc_le hVc₀ hβ U'
    have h2 : 2 * q' ≤ 2 * q_eff := by dsimp [q_eff]; linarith only [h2q']
    exact hbd'.trans (mul_le_mul hg₀ h2 (by positivity) hg_nn)
  have hpt_i : ∀ i < K, ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (regNonTreeLinkSet hNf (regCollarBlocks Nc D₀ (Γ_s i)))
        (badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s i)) Vc U' ≤ g * (2 * q_eff) :=
    fun i hi U' ↦ by
      obtain ⟨q', _, h2q', hbd'⟩ := hpkt hNf (Γ_s i)
        (regNonTreeLinkSet hNf (regCollarBlocks Nc D₀ (Γ_s i)))
        (fun _ hnt he ↦ ⟨hnt, he⟩) Vc hTc_nn hTc_le (hVc i hi) hβ U'
      have h2 : 2 * q' ≤ 2 * q_eff := by dsimp [q_eff]; linarith only [h2q']
      exact hbd'.trans (mul_le_mul (hg i hi) h2 (by positivity) hg_nn)
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
  let χ : ℕ → (Link4D Nf → G) → ℝ :=
    fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ n Vc
    hrsf_pos hr_lt r_plaq r_align
  have hχ_mr := fun i : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n (idx i) Vc
    hrsf_pos hr_lt r_plaq r_align
  have h1_sub_χ₀_le : ∀ U', 1 - χ₀ U' ≤ badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ₀ U' := fun U' ↦ by
    by_cases hU' : U' ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ₀
    · dsimp only [badRegionInd_oswp3]
      rw [Set.indicator_of_mem hU']
      linarith [(hχ₀_r U').1]
    · have h1 := cleanBallGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n
        hδf_pos hδw_pos hdel_lt hrsf_b hrplaq_b hralign_b Vc U'
        (fun w hw hbw ↦ hU' ⟨w, hw, hbw⟩)
      dsimp only [χ₀]; rw [h1, sub_self]
      exact (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc Γ₀).2.2.1 U' |>.1
  have h1_sub_χ_le : ∀ (i : ℕ) (U' : Link4D Nf → G),
      1 - χ i U' ≤ badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s i) U' := fun i U' ↦ by
    by_cases hU' : U' ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc (Γ_s i)
    · dsimp only [badRegionInd_oswp3]
      rw [Set.indicator_of_mem hU']
      linarith [((hχ_mr i).2 U').1]
    · have h1 := strideAnnulusGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n (idx i)
        hδf_pos hδw_pos hdel_lt hrsf_b hrplaq_b hralign_b Vc U'
        (fun w hw hbw ↦ hU' ⟨w, hw, hbw⟩)
      dsimp only [χ]; rw [h1, sub_self]
      exact (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s i)).2.2.1 U' |>.1
  refine ⟨q_eff, hqeff_pos, h2qeff_le, fun a b hab hbK ↦ ?_, fun k hkK ↦ ?_⟩
  · let m := b - a
    let Λ_f : Fin m → Finset (Site4D Nc) :=
      fun j ↦ regCollarBlocks Nc D₀ (Γ_s (a + j.1))
    let ρ_f : Fin m → (Link4D Nf → G) → ℝ :=
      fun j ↦ badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))
    have hprod_le : ∀ U' : Link4D Nf → G,
        roughRangeProd χ a b U' ≤ ∏ j : Fin m, ρ_f j U' := fun U' ↦ by
      have hrw : roughRangeProd χ a b U' = ∏ j : Fin m, (1 - χ (a + j.1) U') := by
        unfold roughRangeProd
        let emb : Fin m ↪ ℕ := ⟨fun j : Fin m ↦ a + j.1,
          fun j₁ j₂ (h : a + j₁.1 = a + j₂.1) ↦ Fin.ext (Nat.add_left_cancel h)⟩
        have hbij : Finset.Ico a b = Finset.univ.map emb := by
          ext t
          simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_univ, true_and]
          refine ⟨fun ht ↦ ⟨⟨t - a, by have := ht.1; have := ht.2; dsimp only [m]; omega⟩, ?_⟩,
            fun ⟨j, hj⟩ ↦ ?_⟩
          · change a + (t - a) = t
            have := ht.1; omega
          · change a + j.1 = t at hj
            subst hj
            exact ⟨Nat.le_add_right a j.1, by have h := j.2; dsimp only [m] at h; omega⟩
        rw [hbij, Finset.prod_map]; rfl
      rw [hrw]
      exact Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr ((hχ_mr (a + j.1)).2 U').2)
        (fun j _ ↦ h1_sub_χ_le (a + j.1) U')
    have hrr := roughRangeProd_measurable_and_range χ a b (fun i _ _ ↦ (hχ_mr i).1)
      (fun i _ _ ↦ (hχ_mr i).2)
    have hρprod_m : Measurable (fun U' ↦ ∏ j : Fin m, ρ_f j U') :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.1
    have hρprod_b : ∀ U', |∏ j : Fin m, ρ_f j U'| ≤ 1 := fun U' ↦ by
      have h0 : 0 ≤ ∏ j : Fin m, ρ_f j U' := Finset.prod_nonneg fun j _ ↦
        (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U' |>.1
      have h1 : (∏ j : Fin m, ρ_f j U') ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦
          (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U' |>.1)
          (fun j _ ↦ (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U' |>.2)
      rw [abs_of_nonneg h0]; exact h1
    have hmono := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      hrr.1 hρprod_m (B₁ := 1) (fun U' ↦ by rw [abs_of_nonneg (hrr.2 U').1]; exact (hrr.2 U').2)
      hρprod_b hprod_le Vc U
    refine hmono.trans (disjointRegNonTreeSlices_stepSetCondExpect_prod_le_oswp3 G hNf
      L.carrier.continuous_wilsonPlaq (a_ker * β) β S Vc hp_nn m Λ_f ρ_f
      (fun j e he ↦ hS (a + j.1) (by have := j.2; omega) e he.1 he.2)
      (fun j₁ j₂ hne ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀
            (hidx_mono (Nat.add_lt_add_left hlt a))
        · exact (pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀
            (hidx_mono (Nat.add_lt_add_left hgt a))).symm)
      (fun j ↦ (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.1)
      (fun j U' ↦ (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U')
      (fun j ↦ (badRegionInd_readsTreeGaugeOn_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).mono
        fun w hw ↦ regCollarBlocks_mono (Γ_s (a + j.1)) hD₀_pos hw)
      (fun j U' ↦ hpt_i (a + j.1) (by have := j.2; omega) U') U)
  · let Λ_f : Fin (k + 1) → Finset (Site4D Nc) :=
      Fin.cases (regCollarBlocks Nc D₀ Γ₀)
        (fun j : Fin k ↦ regCollarBlocks Nc D₀ (Γ_s j.1))
    let ρ_f : Fin (k + 1) → (Link4D Nf → G) → ℝ :=
      Fin.cases (badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ₀)
        (fun j : Fin k ↦ badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s j.1))
    have hprod_le : ∀ U' : Link4D Nf → G,
        (1 - χ₀ U') * roughRangeProd χ 0 k U' ≤ ∏ j : Fin (k + 1), ρ_f j U' := fun U' ↦ by
      rw [Fin.prod_univ_succ]
      dsimp only [ρ_f, Fin.cases_zero, Fin.cases_succ]
      have hrw : roughRangeProd χ 0 k U' = ∏ j : Fin k, (1 - χ j.1 U') := by
        unfold roughRangeProd
        let emb0 : Fin k ↪ ℕ := ⟨fun j : Fin k ↦ j.1, fun _ _ h ↦ Fin.ext h⟩
        have hbij : Finset.Ico 0 k = Finset.univ.map emb0 := by
          ext t
          simp only [Finset.mem_Ico, Nat.zero_le, true_and, Finset.mem_map, Finset.mem_univ]
          refine ⟨fun ht ↦ ⟨⟨t, ht⟩, rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
          change j.1 = t at hj
          subst hj
          exact j.2
        rw [hbij, Finset.prod_map]; rfl
      rw [hrw]
      exact mul_le_mul (h1_sub_χ₀_le U')
        (Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr ((hχ_mr j.1).2 U').2)
          (fun j _ ↦ h1_sub_χ_le j.1 U'))
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ((hχ_mr j.1).2 U').2)
        ((badRegionInd_props_oswp3 L hNf δ_f δ_w Vc Γ₀).2.2.1 U' |>.1)
    have hrr := roughRangeProd_measurable_and_range χ 0 k (fun i _ _ ↦ (hχ_mr i).1)
      (fun i _ _ ↦ (hχ_mr i).2)
    have hlhs_m : Measurable (fun U' ↦ (1 - χ₀ U') * roughRangeProd χ 0 k U') :=
      (measurable_const.sub hχ₀_m).mul hrr.1
    have hlhs_b : ∀ U', |(1 - χ₀ U') * roughRangeProd χ 0 k U'| ≤ 1 := fun U' ↦ by
      have h00 : 0 ≤ 1 - χ₀ U' := sub_nonneg.mpr (hχ₀_r U').2
      have h01 : 1 - χ₀ U' ≤ 1 := sub_le_self 1 (hχ₀_r U').1
      rw [abs_of_nonneg (mul_nonneg h00 (hrr.2 U').1)]
      nlinarith [(hrr.2 U').1, (hrr.2 U').2]
    have hρ_mr : ∀ j : Fin (k + 1),
        Measurable (ρ_f j) ∧ ∀ U', 0 ≤ ρ_f j U' ∧ ρ_f j U' ≤ 1 :=
      Fin.cases
        ⟨(badRegionInd_props_oswp3 L hNf δ_f δ_w Vc Γ₀).2.1,
          (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc Γ₀).2.2.1⟩
        (fun j ↦ ⟨(badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s j.1)).2.1,
          (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s j.1)).2.2.1⟩)
    have hρprod_m : Measurable (fun U' ↦ ∏ j : Fin (k + 1), ρ_f j U') :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hρ_mr j).1
    have hρprod_b : ∀ U', |∏ j : Fin (k + 1), ρ_f j U'| ≤ 1 := fun U' ↦ by
      have h0 : 0 ≤ ∏ j : Fin (k + 1), ρ_f j U' :=
        Finset.prod_nonneg fun j _ ↦ ((hρ_mr j).2 U').1
      have h1 : (∏ j : Fin (k + 1), ρ_f j U') ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ ((hρ_mr j).2 U').1) (fun j _ ↦ ((hρ_mr j).2 U').2)
      rw [abs_of_nonneg h0]; exact h1
    have hmono := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      hlhs_m hρprod_m hlhs_b hρprod_b hprod_le Vc U
    refine hmono.trans (disjointRegNonTreeSlices_stepSetCondExpect_prod_le_oswp3 G hNf
      L.carrier.continuous_wilsonPlaq (a_ker * β) β S Vc hp_nn (k + 1) Λ_f ρ_f
      (Fin.cases (fun e he ↦ hS₀ e he.1 he.2)
        (fun j e he ↦ hS j.1 (lt_of_lt_of_le j.2 hkK) e he.1 he.2))
      (fun i₁ i₂ hne ↦ by
        refine Fin.cases (motive := fun i₁ ↦ ∀ i₂, i₁ ≠ i₂ → Disjoint (Λ_f i₁) (Λ_f i₂))
          (fun i₂ hne₀ ↦ Fin.cases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) i₂ hne₀)
          (fun j₁ i₂ hnej ↦ Fin.cases (fun _ ↦ ?_) (fun j₂ hne12 ↦ ?_) i₂ hnej) i₁ i₂ hne
        · dsimp only [Λ_f, Fin.cases_zero, Fin.cases_succ, Γ₀, Γ_s]
          rw [← strideShellGroup4D_zero z₀ n]
          exact pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀ (by
            have hle0 : idx 0 ≤ idx j.1 := by
              rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
              · rw [hj0]
              · exact (Nat.le_add_right _ _).trans (hidx_mono hjpos)
            omega)
        · dsimp only [Λ_f, Fin.cases_zero, Fin.cases_succ, Γ₀, Γ_s]
          rw [← strideShellGroup4D_zero z₀ n]
          exact (pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀ (by
            have hle0 : idx 0 ≤ idx j₁.1 := by
              rcases Nat.eq_zero_or_pos j₁.1 with hj0 | hjpos
              · rw [hj0]
              · exact (Nat.le_add_right _ _).trans (hidx_mono hjpos)
            omega)).symm
        · dsimp only [Λ_f, Fin.cases_succ, Γ_s]
          have hj_ne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne fun h ↦ hne12 (congrArg Fin.succ h)
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · exact pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀ (hidx_mono hlt)
          · exact (pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀
              (hidx_mono hgt)).symm)
      (fun j ↦ (hρ_mr j).1) (fun j U' ↦ (hρ_mr j).2 U')
      (Fin.cases
        ((badRegionInd_readsTreeGaugeOn_oswp3 L hNf δ_f δ_w Vc Γ₀).mono
          fun _ hw ↦ regCollarBlocks_mono Γ₀ hD₀_pos hw)
        (fun j ↦ (badRegionInd_readsTreeGaugeOn_oswp3 L hNf δ_f δ_w Vc (Γ_s j.1)).mono
          fun _ hw ↦ regCollarBlocks_mono (Γ_s j.1) hD₀_pos hw))
      (Fin.cases hpt₀ (fun j U' ↦ hpt_i j.1 (lt_of_lt_of_le j.2 hkK) U')) U)

private lemma blockFibreLieDim_pos_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : 0 < blockFibreLieDim L := by
  unfold blockFibreLieDim
  exact lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)

private lemma card_regCollar3_ball_le_oswp3 {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) :
    ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤
      ((2 * n + 9 : ℕ) : ℝ) ^ 4 := by
  have hsub : regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1)) ⊆
      concentricBlockBall4D z₀ (n + 4) := fun w hw ↦ by
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
    have hzy : siteInfDist z₀ y ≤ 0 + (n + 1) := (Finset.mem_filter.mp hy).2.2
    rw [siteInfDist_symm w y] at hwy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (siteInfDist_triangle z₀ y w).trans (by omega)⟩
  have hcard : (regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card ≤
      (2 * (n + 4) + 1) ^ 4 :=
    (Finset.card_le_card hsub).trans (card_concentricBlockBall4D_le_orp2b z₀ (n + 4))
  have heq : 2 * (n + 4) + 1 = 2 * n + 9 := by omega
  rw [heq] at hcard
  exact_mod_cast hcard

private lemma annulusShellDim4D_zero_le_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) :
    (annulusShellDim4D L hNf z₀ 0 (n + 1) 0 : ℝ) ≤
      ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * n + 9 : ℕ) : ℝ) ^ 4 := by
  have hsub : annulusBlockShell4D z₀ 0 (n + 1) 0 ⊆ concentricBlockBall4D z₀ (n + 1) :=
    fun w hw ↦ by
      unfold annulusBlockShell4D at hw
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
  have hc1 : (annulusBlockShell4D z₀ 0 (n + 1) 0).card ≤ (2 * (n + 1) + 1) ^ 4 :=
    (Finset.card_le_card hsub).trans (card_concentricBlockBall4D_le_orp2b z₀ (n + 1))
  have hc2 : (2 * (n + 1) + 1) ^ 4 ≤ (2 * n + 9) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  have hdim : annulusShellDim4D L hNf z₀ 0 (n + 1) 0 =
      (49 * blockFibreLieDim L) * (annulusBlockShell4D z₀ 0 (n + 1) 0).card := by
    change Fintype.card (NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 (n + 1) 0)) *
        blockFibreLieDim L = _
    rw [card_nonTreeIn4D_eq_fortyNine_mul hNf]; ring
  have hnat : annulusShellDim4D L hNf z₀ 0 (n + 1) 0 ≤
      (49 * blockFibreLieDim L) * (2 * n + 9) ^ 4 := by
    rw [hdim]; exact Nat.mul_le_mul_left _ (hc1.trans hc2)
  exact_mod_cast hnat

private lemma poly_pow_le_const_mul_mid_pow_oswp3 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      ∀ k : ℕ, ((2 * k + 9 : ℕ) : ℝ) ^ 4 * r ^ k ≤ C_poly * ((1 + r) / 2) ^ k := by
  let s : ℝ := (1 + r) / 2
  have hrs : r < s := by dsimp [s]; linarith only [hr1]
  let q : ℝ := s / r
  have hq_gt1 : 1 < q := (one_lt_div hr0).mpr hrs
  have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt1
  let α : ℝ := Real.log q
  have hα_pos : 0 < α := Real.log_pos hq_gt1
  let M : ℝ := max 9 (8 / α)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9) (le_max_left _ _)
  refine ⟨M ^ 4, pow_pos hM_pos 4, fun k ↦ ?_⟩
  have hlin : ((2 * k + 9 : ℕ) : ℝ) ≤ M * (1 + (α / 4) * (k : ℝ)) := by
    have h9 : (9 : ℝ) ≤ M := le_max_left _ _
    have h8 : 8 / α ≤ M := le_max_right _ _
    have hk_eq : 2 * (k : ℝ) = (8 / α) * ((α / 4) * (k : ℝ)) := by
      field_simp [hα_pos.ne']; ring
    have hk_le : 2 * (k : ℝ) ≤ M * ((α / 4) * (k : ℝ)) := by
      rw [hk_eq]
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    push_cast
    linarith only [h9, hk_le]
  have hpow4 : ((2 * k + 9 : ℕ) : ℝ) ^ 4 ≤ M ^ 4 * (1 + (α / 4) * (k : ℝ)) ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 4).trans_eq (mul_pow _ _ 4)
  have hexp1 : 1 + (α / 4) * (k : ℝ) ≤ Real.exp ((α / 4) * (k : ℝ)) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have hexp4 : (1 + (α / 4) * (k : ℝ)) ^ 4 ≤ q ^ k := by
    calc (1 + (α / 4) * (k : ℝ)) ^ 4
        ≤ (Real.exp ((α / 4) * (k : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hexp1 4
      _ = Real.exp ((4 : ℕ) * ((α / 4) * (k : ℝ))) :=
          (Real.exp_nat_mul ((α / 4) * (k : ℝ)) 4).symm
      _ = Real.exp ((k : ℝ) * α) := by push_cast; congr 1; ring
      _ = (Real.exp α) ^ k := Real.exp_nat_mul α k
      _ = q ^ k := by dsimp only [α]; rw [Real.exp_log hq_pos]
  have hqr : q ^ k * r ^ k = s ^ k := by
    rw [← mul_pow]
    dsimp only [q]
    rw [div_mul_cancel₀ s hr0.ne']
  calc ((2 * k + 9 : ℕ) : ℝ) ^ 4 * r ^ k
      ≤ (M ^ 4 * (1 + (α / 4) * (k : ℝ)) ^ 4) * r ^ k :=
        mul_le_mul_of_nonneg_right hpow4 (pow_nonneg hr0.le k)
    _ ≤ (M ^ 4 * q ^ k) * r ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp4 (pow_nonneg hM_pos.le 4))
          (pow_nonneg hr0.le k)
    _ = M ^ 4 * (q ^ k * r ^ k) := mul_assoc _ _ _
    _ = M ^ 4 * s ^ k := by rw [hqr]

private lemma choose_shield_radii_oswp3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker) :
    ∃ (r_1 r_2 r_sf r_plaq r_align : ℝ),
      0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      0 < r_plaq ∧ 0 < r_align ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_2 ∧
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
        sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) ∧
      2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
        cleanCollarPathRadius L ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {β BΨ L_G : ℝ}
        (Vc : Link4D Nc → G) (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → Continuous Ψ_in → 0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) → Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 (n + 1))) e → S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam n / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
        let c₀ := cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc
        (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
        |c₀| ≤ BΨ ∧
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
            (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c₀) * χ₀ U') Vc U| ≤ ε₁) ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1)) (k : ℕ)
        {β BF : ℝ} (Vc : Link4D Nc → G) (F : (Link4D Nf → G) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → Measurable F → (∀ U', |F U'| ≤ BF) → (∀ U', 0 ≤ F U') →
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          F U₁ = F U₂) →
        (∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (k + 2) e → S e) →
        let r_in := idx k * (n + 9)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let δ := 2 * (chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf)))
        let χ := strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
        Measurable χ ∧ (∀ U', 0 ≤ χ U' ∧ χ U' ≤ 1) ∧
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          χ U₁ = χ U₂) ∧
        0 ≤ δ ∧
        ∃ μ : ℝ, 0 ≤ μ ∧ ∀ U : Link4D Nf → G,
          Real.exp (-δ) * μ *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S χ Vc U ≤
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S (fun U' ↦ F U' * χ U') Vc U ∧
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S (fun U' ↦ F U' * χ U') Vc U ≤
            Real.exp δ * μ *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S χ Vc U) := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricBlockBall_buffered_stepSetCondExpect_centred_allVc L
  obtain ⟨r_2, hr2_pos, _, _, hann_thm⟩ := strideAnnulusGroup_stepSetCondExpect_two_sided L
  have hm_pos : 0 < (blockFibreLieDim L : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos_oswp3 L)
  have hsm_pos : 0 < Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hcc_pos : 0 < cleanCollarPathRadius L := by
    let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
      (Classical.choose (exists_ball_subset_exp_lieTangent (carrierRange L)
        (isClosed_carrierRange L)) / 2)
    have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
    have hr_b := cleanCollarChartRadius_pos L
    have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent (carrierRange L)
      (isClosed_carrierRange L))).1
    have hgp : 0 < g_rad := lt_min (by positivity) (by positivity)
    rw [hdef]; positivity
  let cap_sc : ℝ := sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ))
  have hcap_pos : 0 < cap_sc := div_pos hc_a_pos (by positivity)
  let r_m_0 : ℝ := min (min r_1 r_2)
    (min (1 / 100) (min (cap_sc / 8) (cleanCollarPathRadius L / 30)))
  have hrm0_pos : 0 < r_m_0 := lt_min (lt_min hr1_pos hr2_pos)
    (lt_min (by norm_num) (lt_min (div_pos hcap_pos (by norm_num))
      (div_pos hcc_pos (by norm_num))))
  let r_sf : ℝ := r_m_0 / Real.sqrt (blockFibreLieDim L : ℝ)
  have hrsf_pos : 0 < r_sf := div_pos hrm0_pos hsm_pos
  have hrm_eq : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf = r_m_0 :=
    mul_div_cancel₀ r_m_0 hsm_pos.ne'
  let r_plaq : ℝ := cap_sc / 4
  have hrplaq_pos : 0 < r_plaq := div_pos hcap_pos (by norm_num)
  let r_align : ℝ := min (cap_sc / 4) (cleanCollarPathRadius L / 4)
  have hralign_pos : 0 < r_align := lt_min (div_pos hcap_pos (by norm_num))
    (div_pos hcc_pos (by norm_num))
  have hrm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 := by
    rw [hrm_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrm2 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_2 := by
    rw [hrm_eq]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrm100 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 := by
    rw [hrm_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm1 hr1_lt
  have hr_cap : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤ cap_sc := by
    have h1 : r_m_0 ≤ cap_sc / 8 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 : r_align ≤ cap_sc / 4 := min_le_left _ _
    rw [mul_assoc, hrm_eq]; dsimp only [r_plaq]; linarith only [h1, h2, hcap_pos]
  have hcol_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L := by
    have h1 : r_m_0 ≤ cleanCollarPathRadius L / 30 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : r_align ≤ cleanCollarPathRadius L / 4 := min_le_right _ _
    rw [mul_assoc, hrm_eq]; linarith only [h1, h2]
  refine ⟨r_1, r_2, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
    hrm1, hrm2, hr_cap, hcol_cap, ?_, ?_⟩
  · intro Nc Nf _ _ hNf z₀ n β BΨ L_G Vc Ψ_in S _ ha_max hβ hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
      _ _ _ _ _ _ _ _ _ hΨ_lip
    exact hball_thm hNf z₀ n Vc Ψ_in S ha_pos ha_max hβ hrsf_pos hrplaq_pos.le hralign_pos.le
      hrm1 hr_cap hcol_cap hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub hΨ_lip
  · intro Nc Nf _ _ hNf z₀ n idx h0 hinc k β BF Vc F S _ ha_max hβ hF_m hF_b hF_nn hF_loc hS_sub
    exact hann_thm hNf z₀ n h0 hinc k Vc F S ha_pos ha_max hβ hrsf_pos hrplaq_pos.le
      hralign_pos.le hrm2 hr_cap hcol_cap hF_m hF_b hF_nn hF_loc hS_sub

/-- **`OSWP3` (`oneRung_strideGroups_shield_all_outsides`).**
    Multi-group stride all-outside wide-slice shield: welds `stepSetClassTower` on
    `S' m := if m ≤ K + 1 then S_seq m else S` (referencing `canonicalFineField hNf Vc`),
    `strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`, and
    `closedForm_signed_centred_contraction_on_class` across every decidable wide slice `S` and
    every outside configuration `U`, with zero `|S|` factor and zero flat-ring premise. -/
theorem oneRung_strideGroups_shield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (K + 1) e → S e)
        (_hS₀ : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (concentricBlockAnnulus4D z₀ 0 (n + 1))) → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ n (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G δ_max : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hLG : 0 ≤ L_G)
        (_hΨ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) → Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' : Fin (annulusShellDim4D L hNf z₀ 0 (n + 1) (n + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < K,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2)
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ n / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        let p_rough := g * Real.exp (-(c_gain * β / 4))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc| ≤
          2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1)) := by
  obtain ⟨_, _, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
      _, _, _, _, hball_w, hann_w⟩ :=
    choose_shield_radii_oswp3 L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c,
    hrsf_pos, hrm100, hrplaq_pos, hralign_pos, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep K g hg₀ hg S _ hS_nest hS₀ hS
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ
    Ψ_in BΨ L_G δ_max hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip hδ_max hδ_le hθ_half U
    D_0 κ ℓ_c lam₀ ε₁ Φ p_rough
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hg_nn : 0 ≤ g := (Nat.cast_nonneg _).trans hg₀
  have hp_nn : 0 ≤ p_rough := mul_nonneg hg_nn (Real.exp_pos _).le
  have h0_1 : 1 ≤ idx 0 := by omega
  have hinc : ∀ j : ℕ, idx j < idx (j + 1) := fun j ↦ by have := hstep j; omega
  let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
  have hmono_seq := nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0_1 hinc
  have hreg : ∀ {m m' : ℕ}, m ≤ m' → ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m →
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m' :=
    fun {m m'} hm w hw ↦ (nested_of_step S_seq hmono_seq hm w.1 ⟨w.2, hw⟩).2
  let S' : ℕ → Link4D Nf → Prop := fun m e ↦ if m ≤ K + 1 then S_seq m e else S e
  let hdecS' : ∀ m, DecidablePred (S' m) :=
    fun m e ↦ by dsimp only [S']; exact inferInstance
  have hS'_mono : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S' (m + 1) e := fun m e hm ↦ by
    dsimp only [S'] at hm ⊢
    by_cases h1 : m + 1 ≤ K + 1
    · have h0m : m ≤ K + 1 := Nat.le_of_succ_le h1
      simp only [h0m, h1, ↓reduceIte] at hm ⊢
      exact hmono_seq m e hm
    · simp only [h1, ↓reduceIte]
      by_cases h0m : m ≤ K + 1
      · simp only [h0m, ↓reduceIte] at hm
        have heq : m = K + 1 := by omega
        rw [heq] at hm
        exact hS_nest e hm
      · simp only [h0m, ↓reduceIte] at hm
        exact hm
  have hS'_top : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S e := fun m e hm ↦ by
    dsimp only [S'] at hm
    by_cases h0m : m ≤ K + 1
    · simp only [h0m, ↓reduceIte] at hm
      exact hS_nest e (nested_of_step S_seq hmono_seq h0m e hm)
    · simp only [h0m, ↓reduceIte] at hm
      exact hm
  let T := stepSetClassTower G L.carrier.continuous_wilsonPlaq (a_ker * β) β Vc
    S' hS'_mono S hS'_top (canonicalFineField hNf Vc)
  have hTE : ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E (K + 2) f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f Vc U' :=
    fun f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S' (K + 2)) S
      (fun e ↦ by
        have hnot : ¬ (K + 2 ≤ K + 1) := by omega
        dsimp only [S']; simp only [hnot, ↓reduceIte]) f Vc U'
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_adm : T.Adm Φ := ⟨hΦ_c.measurable, BΨ, fun U' ↦ hΨ_bd _⟩
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
  let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
    strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ n Vc
    hrsf_pos hrm_lt r_plaq r_align
  have hχ_mr := fun k : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n
    (idx k) Vc hrsf_pos hrm_lt r_plaq r_align
  have hχ₀_adm : T.Adm χ₀ :=
    ⟨hχ₀_m, 1, fun U' ↦ by rw [abs_of_nonneg (hχ₀_r U').1]; exact (hχ₀_r U').2⟩
  have hχ_adm : ∀ k : ℕ, T.Adm (χ k) := fun k ↦
    ⟨(hχ_mr k).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr k).2 U').1]; exact ((hχ_mr k).2 U').2⟩
  have hz₀_mem : z₀ ∈ nestedBallAnnulusBlockRegion4D z₀ n idx 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, by rw [siteInfDist_self]; omega⟩
  have hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Φ :=
    readsTreeGaugeOn_centrePickup L hNf z₀ _ hz₀_mem Ψ_in hΨ_loc hΨ_inv
  have hχ₀_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) χ₀ :=
    readsTreeGaugeOn_cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align _
      (ball_subset_nestedRegion_one z₀ n idx) (ballBuffer_subset_nestedRegion_one z₀ n idx)
  have hχ_reads : ∀ k : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2)) (χ k) :=
    fun k _ _ h ↦ (hann_w hNf z₀ n h0_1 hinc k Vc (fun _ ↦ (0 : ℝ)) (S_seq (k + 2))
      ha_max hβ_nn measurable_const (BF := 0) (fun _ ↦ le_of_eq abs_zero) (fun _ ↦ le_rfl)
      (fun _ ↦ rfl) (fun _ he ↦ he)).2.2.1 h
  have hB₀_buf_sub : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S' 1 e := fun e he ↦ by
    have h1 : 1 ≤ K + 1 := Nat.succ_le_succ (Nat.zero_le K)
    dsimp only [S']; simp only [h1, ↓reduceIte]
    refine ⟨he.1, ?_⟩
    rcases Finset.mem_union.mp he.2 with hB | hbuf
    · exact ball_subset_nestedRegion_one z₀ n idx hB
    · exact ballBuffer_subset_nestedRegion_one z₀ n idx hbuf
  obtain ⟨hc₀_bd, hclean_1⟩ := hball_w hNf z₀ n Vc Ψ_in (S' 1) ha_max hβ_nn
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hB₀_buf_sub hΨ_lip
  let c₀ := cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc
  have hdiff_bd : ∀ U' : Link4D Nf → G, |Φ U' - c₀| ≤ 2 * BΨ := fun U' ↦
    (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
  let Ψ_pos : (Link4D Nf → G) → ℝ := fun U' ↦ max (Φ U' - c₀) 0 * (1 - χ₀ U')
  let Ψ_neg : (Link4D Nf → G) → ℝ := fun U' ↦ max (-(Φ U' - c₀)) 0 * (1 - χ₀ U')
  have hpos_m : Measurable Ψ_pos :=
    ((hΦ_c.sub continuous_const).measurable.max measurable_const).mul
      (measurable_const.sub hχ₀_m)
  have hneg_m : Measurable Ψ_neg :=
    ((hΦ_c.sub continuous_const).neg.measurable.max measurable_const).mul
      (measurable_const.sub hχ₀_m)
  have hpos_bd : ∀ U' : Link4D Nf → G,
      0 ≤ Ψ_pos U' ∧ Ψ_pos U' ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
    have h1 : 0 ≤ 1 - χ₀ U' := by linarith [(hχ₀_r U').2]
    have h3 : max (Φ U' - c₀) 0 ≤ 2 * BΨ :=
      max_le ((le_abs_self _).trans (hdiff_bd U')) (by linarith)
    exact ⟨mul_nonneg (le_max_right _ _) h1, mul_le_mul_of_nonneg_right h3 h1⟩
  have hneg_bd : ∀ U' : Link4D Nf → G,
      0 ≤ Ψ_neg U' ∧ Ψ_neg U' ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
    have h1 : 0 ≤ 1 - χ₀ U' := by linarith [(hχ₀_r U').2]
    have h3 : max (-(Φ U' - c₀)) 0 ≤ 2 * BΨ :=
      max_le ((neg_le_abs _).trans (hdiff_bd U')) (by linarith)
    exact ⟨mul_nonneg (le_max_right _ _) h1, mul_le_mul_of_nonneg_right h3 h1⟩
  have hpos_le : ∀ U' : Link4D Nf → G, Ψ_pos U' ≤ 2 * BΨ := fun U' ↦
    (hpos_bd U').2.trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
  have hneg_le : ∀ U' : Link4D Nf → G, Ψ_neg U' ≤ 2 * BΨ := fun U' ↦
    (hneg_bd U').2.trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
  have hpos_a : T.Adm Ψ_pos :=
    ⟨hpos_m, 2 * BΨ, fun U' ↦ by rw [abs_of_nonneg (hpos_bd U').1]; exact hpos_le U'⟩
  have hneg_a : T.Adm Ψ_neg :=
    ⟨hneg_m, 2 * BΨ, fun U' ↦ by rw [abs_of_nonneg (hneg_bd U').1]; exact hneg_le U'⟩
  have hΨ_decomp : ∀ U' : Link4D Nf → G,
      (Φ U' - c₀) * (1 - χ₀ U') = Ψ_pos U' - Ψ_neg U' := fun U' ↦ by
    dsimp only [Ψ_pos, Ψ_neg]
    rcases le_total 0 (Φ U' - c₀) with hnn | hnp
    · rw [max_eq_left hnn, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hnp, max_eq_left (by linarith)]; ring
  have hpos_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Ψ_pos :=
    fun V₁ V₂ h ↦ by
      dsimp only [Ψ_pos]; rw [hΦ_reads V₁ V₂ h, hχ₀_reads V₁ V₂ h]
  have hneg_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Ψ_neg :=
    fun V₁ V₂ h ↦ by
      dsimp only [Ψ_neg]; rw [hΦ_reads V₁ V₂ h, hχ₀_reads V₁ V₂ h]
  have hratio : ∀ (j : ℕ), j < K → ∀ (F : (Link4D Nf → G) → ℝ) (BF : ℝ), Measurable F →
      (∀ U', |F U'| ≤ BF) → (∀ U', 0 ≤ F U') →
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (j + 1)) F →
      ∃ μ ≥ 0, ∀ ω₀ : Link4D Nf → G,
        Real.exp (-δ_max) * μ * T.E (2 + j) (χ j) ω₀ ≤
            T.E (2 + j) (fun ω ↦ F ω * χ j ω) ω₀ ∧
          T.E (2 + j) (fun ω ↦ F ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + j) (χ j) ω₀ := by
    intro j hjK F BF hF_m hF_b hF_nn hF_reads
    have hsub : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ n idx (j + 2) e → S' (2 + j) e := fun e he ↦ by
      have hle : 2 + j ≤ K + 1 := by omega
      dsimp only [S']; simp only [hle, ↓reduceIte]
      rw [Nat.add_comm]; exact he
    obtain ⟨_, _, _, _, μ, hμ_nn, hμ_bd⟩ := hann_w hNf z₀ n h0_1 hinc j Vc F (S' (2 + j))
      ha_max hβ_nn hF_m hF_b hF_nn (fun h ↦ hF_reads _ _ h) hsub
    refine ⟨μ, hμ_nn, fun ω₀ ↦ ?_⟩
    have hE_nn : 0 ≤ T.E (2 + j) (χ j) ω₀ :=
      T.E_nonneg (2 + j) (hχ_adm j) (fun x ↦ ((hχ_mr j).2 x).1) ω₀
    exact twoSided_weaken (hδ_le j hjK) hμ_nn hE_nn (hμ_bd ω₀)
  have hrange_props : ∀ a j : ℕ,
      Measurable (roughRangeProd χ a j) ∧
        ∀ ω, 0 ≤ roughRangeProd χ a j ω ∧ roughRangeProd χ a j ω ≤ 1 := fun a j ↦
    roughRangeProd_measurable_and_range χ a j (fun i _ _ ↦ (hχ_mr i).1)
      (fun i _ _ ↦ (hχ_mr i).2)
  have hrange_reads : ∀ a j : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (j + 1))
        (roughRangeProd χ a j) := fun a j ↦
    readsTreeGaugeOn_roughRangeProd hNf χ a j fun i _ _ ↦
      (hχ_reads i).mono (fun w hw ↦ hreg (by omega) w hw)
  have hrat_prod : ∀ a j, a ≤ j → j < K →
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + j) (χ j) ω₀ ≤
            T.E (2 + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ∧
          T.E (2 + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + j) (χ j) ω₀ := fun a j _ hjK ↦
    hratio j hjK (roughRangeProd χ a j) 1 (hrange_props a j).1
      (fun U' ↦ by
        rw [abs_of_nonneg ((hrange_props a j).2 U').1]; exact ((hrange_props a j).2 U').2)
      (fun U' ↦ ((hrange_props a j).2 U').1) (hrange_reads a j)
  have hrat_pos : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + k) (χ k) ω₀ ≤
            T.E (2 + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
          T.E (2 + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + k) (χ k) ω₀ := fun k hkK ↦
    hratio k hkK (fun ω ↦ Ψ_pos ω * roughRangeProd χ 0 k ω) (2 * BΨ)
      (hpos_m.mul (hrange_props 0 k).1)
      (fun U' ↦ by
        rw [abs_of_nonneg (mul_nonneg (hpos_bd U').1 ((hrange_props 0 k).2 U').1)]
        exact (mul_le_of_le_one_right (hpos_bd U').1 ((hrange_props 0 k).2 U').2).trans
          (hpos_le U'))
      (fun U' ↦ mul_nonneg (hpos_bd U').1 ((hrange_props 0 k).2 U').1)
      ((hpos_reads.mono (fun w hw ↦ hreg (by omega) w hw)).mul (hrange_reads 0 k))
  have hrat_neg : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + k) (χ k) ω₀ ≤
            T.E (2 + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
          T.E (2 + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + k) (χ k) ω₀ := fun k hkK ↦
    hratio k hkK (fun ω ↦ Ψ_neg ω * roughRangeProd χ 0 k ω) (2 * BΨ)
      (hneg_m.mul (hrange_props 0 k).1)
      (fun U' ↦ by
        rw [abs_of_nonneg (mul_nonneg (hneg_bd U').1 ((hrange_props 0 k).2 U').1)]
        exact (mul_le_of_le_one_right (hneg_bd U').1 ((hrange_props 0 k).2 U').2).trans
          (hneg_le U'))
      (fun U' ↦ mul_nonneg (hneg_bd U').1 ((hrange_props 0 k).2 U').1)
      ((hneg_reads.mono (fun w hw ↦ hreg (by omega) w hw)).mul (hrange_reads 0 k))
  obtain ⟨q_U, hqU_pos, h2qU_le, hU_range, hU_joint⟩ :=
    hjrw hNf z₀ n h0 hstep K hg₀ hg S hS₀ hS Vc hTc_nn hTc_le hVc₀ hVc hβ U
  obtain ⟨q_C, hqC_pos, h2qC_le, hC_range, hC_joint⟩ :=
    hjrw hNf z₀ n h0 hstep K hg₀ hg S hS₀ hS Vc hTc_nn hTc_le hVc₀ hVc hβ
      (canonicalFineField hNf Vc)
  have hqU_p : g * (2 * q_U) ≤ p_rough := mul_le_mul_of_nonneg_left h2qU_le hg_nn
  have hqC_p : g * (2 * q_C) ≤ p_rough := mul_le_mul_of_nonneg_left h2qC_le hg_nn
  have hprod_bd : ∀ a b, a ≤ b → b ≤ K →
      T.globalE (roughRangeProd χ a b) ≤ p_rough ^ (b - a) ∧
        T.E (K + 2) (roughRangeProd χ a b) U ≤ p_rough ^ (b - a) := fun a b hab hbK ↦ by
    refine ⟨(hC_range a b hab hbK).trans
      (pow_le_pow_left₀ (by positivity) hqC_p (b - a)), ?_⟩
    rw [hTE (roughRangeProd χ a b) U]
    exact (hU_range a b hab hbK).trans (pow_le_pow_left₀ (by positivity) hqU_p (b - a))
  have hjoint0_bd : ∀ k ≤ K,
      T.globalE (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ≤ p_rough ^ (k + 1) ∧
        T.E (K + 2) (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) U ≤ p_rough ^ (k + 1) :=
    fun k hkK ↦ by
      refine ⟨(hC_joint k hkK).trans (pow_le_pow_left₀ (by positivity) hqC_p (k + 1)), ?_⟩
      rw [hTE _ U]
      exact (hU_joint k hkK).trans (pow_le_pow_left₀ (by positivity) hqU_p (k + 1))
  have hcf := closedForm_signed_centred_contraction_on_class T 2 K (K + 2) (by omega)
    (by omega) hB0 hδ_max hp_nn hθ_half hΦ_adm hχ₀_adm hpos_a hneg_a (fun k _ ↦ hχ_adm k)
    (fun _ ↦ hΨ_bd _) hc₀_bd hχ₀_r (fun k _ ↦ (hχ_mr k).2)
    hclean_1 hΨ_decomp hpos_bd hneg_bd hrat_prod hrat_pos hrat_neg U hprod_bd hjoint0_bd
  have hfin : |T.E (K + 2) Φ U - T.globalE Φ| ≤
      2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
        ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1)) := hcf
  rw [hTE Φ U] at hfin
  exact hfin

/-- **`OSWP3` (`oneRung_fatBall_shield_all_outsides`).**
    Single-ball (`K = 0`) all-outside wide-slice shield around `wideSliceRefPickup`: combines
    `concentricBlockBall_buffered_stepSetCondExpect_centred_allVc` directly on `S` at both `U` and
    `canonicalFineField hNf Vc` with Task A2 on `regCollarBlocks 3 B₀`. -/
theorem oneRung_fatBall_shield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (n + (D₀ + 4)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ (n + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hLG : 0 ≤ L_G)
        (_hΨ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) → Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' : Fin (annulusShellDim4D L hNf z₀ 0 (n + 1) (n + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ n / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc| ≤
          2 * ε₁ + 4 * BΨ * ((2 * n + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := by
  obtain ⟨_, _, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
      _, _, _, _, hball_w, _⟩ :=
    choose_shield_radii_oswp3 L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ
    Ψ_in BΨ L_G hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip U D_0 κ ℓ_c lam₀ ε₁ Φ
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
  have hS_buf : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S e := fun e he ↦ by
    refine hS_ball e he.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rcases Finset.mem_union.mp he.2 with hB | hbuf
    · have hd := (Finset.mem_filter.mp hB).2.2; omega
    · obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hbuf
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hcol2
      have hzy := (Finset.mem_filter.mp hy).2.2
      rw [siteInfDist_symm _ y] at hwy
      exact (siteInfDist_triangle z₀ y _).trans (by omega)
  have hS₀ : ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 B₀) → S e :=
    fun e hnt he ↦ by
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp he
      obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
      have hzx := (Finset.mem_filter.mp hx).2.2
      rw [siteInfDist_symm _ y] at hwy
      rw [siteInfDist_symm y x] at hyx
      have h1 := siteInfDist_triangle z₀ x (fineBlock4D hNf e.1)
      have h2 := siteInfDist_triangle x y (fineBlock4D hNf e.1)
      have hd : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + (D₀ + 4) := by omega
      exact hS_ball e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  have hVc₀ : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3 B₀) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc ↦ by
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hPc
    obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
    have hzx := (Finset.mem_filter.mp hx).2.2
    rw [siteInfDist_symm _ y] at hwy
    rw [siteInfDist_symm y x] at hyx
    have h1 := siteInfDist_triangle z₀ x P_c.1
    have h2 := siteInfDist_triangle x y P_c.1
    have hd : siteInfDist z₀ P_c.1 ≤ n + (D₀ + 4) + 4 := by omega
    exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  obtain ⟨hc₀_bd, hclean_S⟩ := hball_w hNf z₀ n Vc Ψ_in S ha_max hβ_nn
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_buf hΨ_lip
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ n Vc r_sf r_plaq r_align
  let c₀ := cleanBallRefCenter4D L hNf z₀ n a_ker β r_sf r_plaq r_align Ψ_in Vc
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ n Vc
    hrsf_pos hrm_lt r_plaq r_align
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  let idx₀ : ℕ → ℕ := fun j ↦ (j + 1) * (D₀ + 2)
  have hg₀ := card_regCollar3_ball_le_oswp3 z₀ n
  have hrough_at : ∀ U₀ : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
        (fun U' ↦ 1 - χ₀ U') Vc U₀ ≤
        ((2 * n + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := fun U₀ ↦ by
    obtain ⟨q₀, _, h2q₀, _, hj0⟩ := hjrw hNf z₀ n (idx := idx₀) (by dsimp [idx₀]; omega)
      (fun j ↦ by dsimp [idx₀]; nlinarith) 0 hg₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      S hS₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      Vc hTc_nn hTc_le hVc₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hβ U₀
    have h0 := hj0 0 (le_refl 0)
    have hrw : (fun U' ↦ (1 - χ₀ U') * roughRangeProd
        (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx₀ i) Vc r_sf r_plaq r_align) 0 0 U') =
        fun U' ↦ 1 - χ₀ U' := by
      funext U'; unfold roughRangeProd; rw [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [hrw, pow_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left h2q₀ (by positivity))
  have hcent_at : ∀ U₀ : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U₀ -
          c₀| ≤
        ε₁ + 2 * BΨ * (((2 * n + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) := fun U₀ ↦ by
    let f_cl : (Link4D Nf → G) → ℝ := fun U' ↦ (Φ U' - c₀) * χ₀ U'
    let f_ro : (Link4D Nf → G) → ℝ := fun U' ↦ (Φ U' - c₀) * (1 - χ₀ U')
    have hfcl_m : Measurable f_cl := (hΦ_c.measurable.sub measurable_const).mul hχ₀_m
    have hfro_m : Measurable f_ro :=
      (hΦ_c.measurable.sub measurable_const).mul (measurable_const.sub hχ₀_m)
    have hfcl_b : ∀ U', |f_cl U'| ≤ 2 * BΨ := fun U' ↦ by
      have h1 : |Φ U' - c₀| ≤ 2 * BΨ :=
        (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
      rw [abs_mul, abs_of_nonneg (hχ₀_r U').1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_r U').2).trans h1
    have hfro_pt : ∀ U', |f_ro U'| ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
      have h1 : |Φ U' - c₀| ≤ 2 * BΨ :=
        (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
      have h2 : 0 ≤ 1 - χ₀ U' := sub_nonneg.mpr (hχ₀_r U').2
      rw [abs_mul, abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_right h1 h2
    have hfro_b : ∀ U', |f_ro U'| ≤ 2 * BΨ := fun U' ↦
      (hfro_pt U').trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
    have h1m_m : Measurable (fun U' ↦ 1 - χ₀ U') := measurable_const.sub hχ₀_m
    have h1m_b : ∀ U', |1 - χ₀ U'| ≤ 1 := fun U' ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ₀_r U').2)]
      exact sub_le_self 1 (hχ₀_r U').1
    have hdecomp_Φ : Φ = fun U' ↦ c₀ + (f_cl U' + f_ro U') := by
      funext U'; dsimp only [f_cl, f_ro]; ring
    have hrw1 := stepSetCondExpect_add G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      (h₁ := fun _ ↦ c₀) (h₂ := fun U' ↦ f_cl U' + f_ro U')
      measurable_const (hfcl_m.add hfro_m) (B₁ := |c₀|) (fun _ ↦ le_rfl)
      (B₂ := 4 * BΨ) (fun U' ↦ (abs_add_le _ _).trans (by linarith [hfcl_b U', hfro_b U']))
      Vc U₀
    rw [stepSetCondExpect_const G L.carrier.continuous_wilsonPlaq (a_ker * β) β S c₀ Vc U₀]
      at hrw1
    have hrw2 := stepSetCondExpect_add G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      hfcl_m hfro_m hfcl_b hfro_b Vc U₀
    have hro_up := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      hfro_m (h1m_m.const_mul (2 * BΨ)) hfro_b
      (B₂ := 2 * BΨ) (fun U' ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * BΨ)]
        exact (mul_le_of_le_one_right (by positivity) (h1m_b U')))
      (fun U' ↦ (le_abs_self _).trans (hfro_pt U')) Vc U₀
    rw [stepSetCondExpect_const_mul G L.carrier.wilsonPlaq (a_ker * β) β S (2 * BΨ) _ Vc U₀]
      at hro_up
    have hro_lo := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      (h1m_m.const_mul (-(2 * BΨ))) hfro_m
      (B₁ := 2 * BΨ) (fun U' ↦ by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * BΨ)]
        exact (mul_le_of_le_one_right (by positivity) (h1m_b U')))
      hfro_b (fun U' ↦ by
        have h := (neg_abs_le (f_ro U')).trans' (neg_le_neg (hfro_pt U'))
        linarith only [h]) Vc U₀
    rw [stepSetCondExpect_const_mul G L.carrier.wilsonPlaq (a_ker * β) β S (-(2 * BΨ)) _ Vc U₀]
      at hro_lo
    have hro_abs : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_ro Vc U₀| ≤
        2 * BΨ * (((2 * n + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) := by
      have hr := hrough_at U₀
      have hm := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * BΨ)
      rw [abs_le]
      exact ⟨by linarith only [hro_lo, hm], by linarith only [hro_up, hm]⟩
    have hcl_abs : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_cl Vc U₀| ≤ ε₁ := hclean_S U₀
    have heq_sub : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc U₀ - c₀ =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_cl Vc U₀ +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_ro Vc U₀ := by
      conv_lhs => rw [hdecomp_Φ]
      linarith only [hrw1, hrw2]
    rw [heq_sub]
    exact (abs_add_le _ _).trans (add_le_add hcl_abs hro_abs)
  have h1 := hcent_at U
  have h2 := hcent_at (canonicalFineField hNf Vc)
  unfold wideSliceRefPickup
  have htri : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc U -
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc)| ≤
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc U - c₀| +
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc) - c₀| := by
    have hid : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc) =
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc U - c₀) -
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc) - c₀) := by ring
    rw [hid]; exact abs_sub _ _
  linarith only [htri, h1, h2]

/-- **`OSWP3` (`oneRung_mean_near_refPickup_all_outsides`).**
    Task A3 EXIT — Part (a) of the rung tool (Plan §3): for every decidable slice `S` holding the
    ball slice of radius `ρ + D_sh`, every coarse field smooth on the ball's collar, every outside
    `U`, and every core pickup bounded by `B` with chart Lipschitz constant `≤ C_lip * B`,
    `|stepSetCondExpect S Φ Vc U - wideSliceRefPickup S Φ Vc| ≤ B * C_sh * θ_sh ^ ρ` with
    `0 < θ_sh < 1` and `C_sh > 0` free of `β` and free of `|S|`. -/
theorem oneRung_mean_near_refPickup_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {C_lip : ℝ} (hClip_nn : 0 ≤ C_lip) :
    ∃ (D_sh : ℕ) (r_sf c_sw T_c_max β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {M_c : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
        (z₀ : Site4D (cube4 M_c)) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        (_hMc : 2 * (ρ + D_sh + 4) + 1 < M_c)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh) → S e)
        (Vc : Link4D (cube4 M_c) → G) {T_c : ℝ}
        (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hcap : 12 * (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (_hVc : ∀ P_c : Plaquette4D (cube4 M_c),
          P_c.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {B : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hΨ_bd : ∀ U_H, |Ψ_in U_H| ≤ B)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := cube4 M_c) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' : Fin (annulusShellDim4D L hNf z₀ 0 (ρ + 1) (ρ + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L (cube4 M_c) Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (ρ + 1) (ρ + 1) y)) -
              Ψ_in (blockFibreGroupField L (cube4 M_c) Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (ρ + 1) (ρ + 1) y'))| ≤
            (C_lip * B) * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq
              (a_ker * β) β S (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
              (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc| ≤
          B * C_sh * θ_sh ^ ρ := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1,
      hfat⟩ :=
    oneRung_fatBall_shield_all_outsides L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, _⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_clean : ℝ := annulusCleanContractionRatio L a_ker
  have hsq_lt1 : Real.sqrt q_clean < 1 := (Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one
  let r_clean : ℝ := max (Real.sqrt q_clean) (Real.exp (-2))
  have hr_pos : 0 < r_clean := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hr_lt1 : r_clean < 1 :=
    max_lt hsq_lt1 (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
  obtain ⟨C_poly, hCpoly_pos, hCpoly_le⟩ := poly_pow_le_const_mul_mid_pow_oswp3 hr_pos hr_lt1
  let θ_sh : ℝ := (1 + r_clean) / 2
  have hθ_pos : 0 < θ_sh := by dsimp [θ_sh]; linarith only [hr_pos]
  have hθ_lt1 : θ_sh < 1 := by dsimp [θ_sh]; linarith only [hr_lt1]
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  let C_slope : ℝ :=
    (54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) *
      (72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker) /
      ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker) ^ 2
  have hCslope_pos : 0 < C_slope := by
    have hck := cleanStapledKerCrossConst_pos L
    dsimp [C_slope]; positivity
  let C_pre : ℝ :=
    2 * C_lip * C_slope * Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) + 4
  have hCpre_pos : 0 < C_pre := by
    have h1 : 0 ≤ 2 * C_lip * C_slope * Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) :=
      by positivity
    dsimp [C_pre]; linarith only [h1]
  let C_sh : ℝ := C_pre * C_poly
  have hCsh_pos : 0 < C_sh := mul_pos hCpre_pos hCpoly_pos
  let D_sh : ℕ := D₀ + 4
  let c_sw : ℝ := c_gain / 8
  refine ⟨D_sh, r_sf, c_sw, T_c_max, β_c, C_sh, θ_sh,
    Nat.succ_pos _, hrsf_pos, hrm100, div_pos hcg_pos (by norm_num),
    hTc_pos, hβc_1, hCsh_pos, hθ_pos, hθ_lt1, ?_⟩
  intro M_c _ Nf _ hNf z₀ ρ _hρ _hMc S _ hS Vc T_c hTc_nn hTc_le _hcap hVc
    β hβ hρ_sw Ψ_in B hΨ_c hΨ_bd hΨ_loc hΨ_inv hΨ_lip U
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  have hLG_nn : 0 ≤ C_lip * B := mul_nonneg hClip_nn hB_nn
  have hraw := hfat hNf z₀ ρ S hS Vc hTc_nn hTc_le hVc hβ Ψ_in hΨ_c hLG_nn
    hΨ_bd hΨ_loc hΨ_inv hΨ_lip U
  dsimp only at hraw
  set D_0 := annulusShellDim4D L hNf z₀ 0 (ρ + 1)
  have hslope := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
    (D₀ := (D_0 0 : ℝ)) ρ
  have hD0_sqrt : Real.sqrt (D_0 0 : ℝ) ≤
      Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * ρ + 9 : ℕ) : ℝ) ^ 4 := by
    have hD := annulusShellDim4D_zero_le_oswp3 L hNf z₀ ρ
    have hsq := Real.sqrt_le_sqrt hD
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
    have hpow2 : Real.sqrt (((2 * ρ + 9 : ℕ) : ℝ) ^ 4) = ((2 * ρ + 9 : ℕ) : ℝ) ^ 2 := by
      have h4 : (((2 * ρ + 9 : ℕ) : ℝ) ^ 4) = (((2 * ρ + 9 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      rw [h4, Real.sqrt_sq (sq_nonneg _)]
    rw [hpow2] at hsq
    have h1 : (1 : ℝ) ≤ ((2 * ρ + 9 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * ρ + 9 by omega)
    have h2_le_4 : ((2 * ρ + 9 : ℕ) : ℝ) ^ 2 ≤ ((2 * ρ + 9 : ℕ) : ℝ) ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ ((2 * ρ + 9 : ℕ) : ℝ) ^ 2 := by nlinarith only [h1]
      nlinarith only [hsq1]
    exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_4 (Real.sqrt_nonneg _))
  have hq_pow : Real.sqrt (q_clean ^ ρ) ≤ r_clean ^ ρ := by
    have hsp : ∀ k : ℕ, Real.sqrt (q_clean ^ k) = (Real.sqrt q_clean) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq_nn k), ih, pow_succ]
    rw [hsp ρ]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) ρ
  have hexp_pow : Real.exp (-(c_gain * β / 4)) ≤ r_clean ^ ρ := by
    have h1 : -(c_gain * β / 4) ≤ (ρ : ℝ) * (-2) := by
      dsimp only [c_sw] at hρ_sw
      linarith only [hρ_sw]
    calc Real.exp (-(c_gain * β / 4))
        ≤ Real.exp ((ρ : ℝ) * (-2)) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (-2)) ^ ρ := Real.exp_nat_mul (-2) ρ
      _ ≤ r_clean ^ ρ := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) ρ
  have hε1_le : (C_lip * B) *
        chainSlopeConst (kappaStapledChart L a_ker β)
          (annulusCleanCrossConst L (a_ker * β) β)
          ((72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)) ρ /
        kappaStapledChart L a_ker β ≤
      B * (C_lip * C_slope * Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)) *
        (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) := by
    rw [mul_div_assoc]
    calc (C_lip * B) * _
        ≤ (C_lip * B) * (C_slope * Real.sqrt (D_0 0 : ℝ) * Real.sqrt (q_clean ^ ρ)) :=
          mul_le_mul_of_nonneg_left hslope hLG_nn
      _ ≤ (C_lip * B) * (C_slope *
            (Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * ρ + 9 : ℕ) : ℝ) ^ 4) *
            r_clean ^ ρ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hD0_sqrt hCslope_pos.le)
              hq_pow (Real.sqrt_nonneg _) (by positivity))
            hLG_nn
      _ = B * (C_lip * C_slope * Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)) *
            (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) := by ring
  have hro_le : 4 * B * ((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤
      4 * B * (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) := by
    rw [mul_assoc (4 * B)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_pow (by positivity))
      (by positivity)
  have hcomb : |stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq
          (a_ker * β) β S (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U -
        wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc| ≤
      B * C_pre * (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) := by
    have hsum : B * C_pre * (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) =
        2 * (B * (C_lip * C_slope * Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)) *
          (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ)) +
        4 * B * (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) := by
      dsimp only [C_pre]; ring
    linarith only [hraw, hε1_le, hro_le, hsum]
  calc |stepSetCondExpect G (Nf := Nf) (Nc := cube4 M_c) L.carrier.wilsonPlaq
          (a_ker * β) β S (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U -
        wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc|
      ≤ (B * C_pre) * (((2 * ρ + 9 : ℕ) : ℝ) ^ 4 * r_clean ^ ρ) := hcomb
    _ ≤ (B * C_pre) * (C_poly * θ_sh ^ ρ) :=
        mul_le_mul_of_nonneg_left (hCpoly_le ρ) (mul_nonneg hB_nn hCpre_pos.le)
    _ = B * C_sh * θ_sh ^ ρ := by dsimp only [C_sh]; ring

end

end Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
