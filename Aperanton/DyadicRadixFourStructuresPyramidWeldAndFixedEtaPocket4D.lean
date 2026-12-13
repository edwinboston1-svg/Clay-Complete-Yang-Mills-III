/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
import Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
import Aperanton.IdentityCoverLayer3BBridgeDischarge4D
import Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D

/-!
# All-Integer Dyadic Radix Pyramid Geometry, Four-Structures Scoreboard Weld via Sub-Exponential
# Good-Event Layer 2A, Linear-Budget Fixed-Threshold Pocket Decay, and Unit-Tree Cell-Local
# Domino Link Reconstruction

## What this file proves

* DRPW1 (`dyadicFloorLog2`, `dyadicFloorLog2_pow_bounds`, `dyadicRadixPyrHeight`,
  `dyadicRadixCoarseRadius`, `dyadicRadix_pyramid_bounds_and_scaleBox`,
  `geom_sixteenth_rung_sum_mul_quartic_le_allIntegers`,
  `allRadius_multiRung_pyramid_annulusCondCentred_mgf`):
  proves the universal dyadic radix pyramid decomposition across all integer radii R > 2 * (M + 1)
  without divisibility constraints on R or R + 1, keeping the coarse radius inside [M, 2 * M + 1]
  with 2^(r + 1) * (R' + 1) <= R + 1 < 2^(r + 1) * (R' + 2), bounding the pyramid height by
  m - s_UV with exact dyadic torus divisibility, and upgrading the multi-rung pyramid exponential
  moment telescope uniformly across every integer radius above 2 * (M + 1).
* DRPW2 (`coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements`,
  `clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules`):
  routes Root 892's two pyramid bounds on the outer-annulus soft good-exterior event together with
  the three short-distance statements directly into the general measurable-good-event Layer-2A
  bundle (bypassing any moment-generating bound across the inner [R, 2 * R] cut), and upgrades
  Root 961's read-schedule weld to deliver all four finish-line structures simultaneously.
* DRPW3 (`lps4_fixedEta_linearBudget_and_exp_decay`,
  `intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent`,
  `pocketPerLinkMeanDistanceAtSize_of_singleCellBad_restDensity`):
  proves that scaling Root 957's cell-by-cell budget linearly with the coupling allows both the
  smooth-reference cost per coupling and the per-link mean deficit threshold to remain fixed
  coupling-independent constants with exponential pocket decay, reconstructs all 32 intra-block
  and 32 outgoing interface links of any unit-tree-gauge block deterministically from the single
  block's good-cell condition alone, and reduces Root 957's fixed-size per-link statement to a
  single-cell bad probability under the punctured remainder density.

## Domain of the theorems

Section 1 holds for all positive base radii, all integer radii R > 2 * (M_base + 1), and all
compact second-countable topological groups. Section 2 holds for all compact connected simple Lie
groups (simply connected with faithful carrier for the four-structure weld along read schedules).
Section 3 holds for every compact connected simple Lie group on doubled four-dimensional tori.
GRADE AT ENTRY (2026-12-09, the desk; root 966; the text read has the digest
1344924275 90928).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the cubes of the two-loop torus tower along
the read schedules of root 961 (ColdReadSchedule), the ladder's expectation iterTowerExpect4D
with the conditional mean over the pyramid pyrCondExpect and the conditional mean over a set
of the ladder's links trajCondExpect, root 965's cutoff bottleneckSpanBump4D and its theorem
from the two ladder bounds, root 883's short-distance bundle with a family of good events
and the master weld's bundle CoverSubExpMGFLayer2AHyp, the four finish-line structures; the
one-rung conditional mean stepSetCondExpect, the bad cells of a block step, root 957's named
statement PocketPerLinkMeanDistanceAtSizeHyp and root 944's weight of the rest restDensity.

WHAT IT PROVES.
(1) dyadicFloorLog2, dyadicFloorLog2_pow_bounds, dyadicRadixPyrHeight,
    dyadicRadixCoarseRadius, dyadicRadix_pyramid_bounds_and_scaleBox,
    geom_sixteenth_rung_sum_mul_quartic_le_allIntegers,
    allRadius_multiRung_pyramid_annulusCondCentred_mgf: A LADDER AT EVERY RADIUS. For
    M_base >= 1 and every R > 2 (M_base + 1) the rung count r and the base radius R' of the
    two definitions satisfy M_base <= R' <= 2 M_base + 1 and
    2^(r+1) (R' + 1) <= R + 1 < 2^(r+1) (R' + 2); for R in the short-distance window
    (delta_uv <= 16 l_conf / 2^s_UV, s_UV <= m, 0 < M_1 <= M_base) r + 1 <= m - s_UV and the
    torus side divided by 2^(r+1) is a coarse side whose (r+1)-fold doubling is the torus.
    With R <= 2^(r+1) (R' + 2) and R' <= 2 M_base + 1 the weighted sum of root 953's rung
    budgets is at most C_step (2 M_base + 3)^4. FROM root 953's telescope and its rung-term
    bounds, with these two relations in the place of R <= 2^(r+1) (R' + 1): the two ladder
    bounds of root 892 at exp(C_step (2 M_base + 3)^4 / (c_R C_ann0)) and the bound of the
    exponential moment of the annulus mean on the soft good exterior event.
(2) coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements,
    clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules: THE FINISH LINE
    WITH S3 IN THE FORM OF THE TWO LADDER BOUNDS. Along a schedule that tends to infinity:
    FROM root 965's hpyr_large (the two ladder bounds at the radii above R_small of the
    window, for the cutoff bottleneckSpanBump4D) and S4, S5, S6: root 883's bundle with a
    family of good events AND the master weld's bundle. For a simply connected compact
    connected simple Lie group with a faithful carrier: FROM S1, the inequality of S2,
    hpyr_large along every read schedule, S4, S5, S6 along every read schedule and S7 as
    root 961 asks it: the four finish-line structures. The first three go through the
    master weld subExpMGF_fourLayer_clayComplete4D at the identity cover, the fourth through
    root 883's correlator weld; root 626's bundle on the fixed spanning-cut-set event is not
    used.
(3) lps4_fixedEta_linearBudget_and_exp_decay,
    intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent,
    pocketPerLinkMeanDistanceAtSize_of_singleCellBad_restDensity: PART (c), THREE STEPS.
    With the kernel's sharpness a_0 beta, 256 delta_f < delta_w and root 957's budget taken
    linear in the dial, C_1 = c_gain beta / 4, c_gain = min(delta_f, a_0 (delta_w / 2 -
    128 delta_f)): for t_0 <= c_gain beta / 32 and eta <= c_gain / (64 (24576 + 114688 a_0)),
    above an explicit beta_pkt, FROM PocketPerLinkMeanDistanceAtSizeHyp at (t_0, eta): the
    one-rung weight that a connected pocket of k bad cells meets the seed is at most
    |seed| ((2K+1)^8 exp(-c_gain beta / 8))^k. In the unit tree gauge of the blocks a block
    that is not bad fixes its 64 links: an inner link is within 2666 delta_f of 1 and an
    outgoing link within 5588 delta_f + 4 delta_w of the coarse link, in pair deficit, with
    nothing asked of a neighbour block. FROM a reference in the tree gauge with touchCost
    <= t_0 |P| that is good at (delta_sm, delta_w_sm) on the cells read by P outside P,
    2 (5588 delta_sm + 4 delta_w_sm) + 2 (5588 delta_f0 + 4 delta_w0) <= eta / 2, and the
    weight under restDensity that such a cell is bad at (delta_f0, delta_w0) at most
    eta / (4 d): PocketPerLinkMeanDistanceAtSizeHyp at (t_0, eta).

HOW IT MEETS THE OTHER ROOTS. (2) is the weld of Task A0 of the plan of the seven statements
in the form of the two ladder bounds: root 961's theorem with hmgf replaced by hpyr_large.
The count read from root 961 stays seven; its third hypothesis is now asked in the form
that root 965 reaches (a family of good events), the form the rung theorem delivers through
root 953's telescope. THE BED OF THE WELD AT ENTRY: every hypothesis of the weld is asked
along the read schedules only; root 960's fast-cool schedule is not a read schedule, and no
statement of this module refutes the list; the ladder that hpyr_large asks has a shape at
every radius of the window by (1). (1) repairs the radius relations of root 953's theorem:
its pair 2^(r+1) (R' + 1) <= R + 1 and R <= 2^(r+1) (R' + 1) leaves at R = 13 the one
ladder r = 0, R' = 6, so one constant for every radius had no ladder at such radii; with
(1) the base radius stays in [M_base, 2 M_base + 1] at every R > 2 (M_base + 1) (kernel bed
at R = 13: unify/agy/land/ctl_r966/RadiusRelationsBedAtThirteen). The rung-term form of S3
is typed on (1)'s relations. (3) feeds Task A2: its last statement reduces root 957's
named statement to the weight of one bad cell under the weight of the rest, and its first
makes the thresholds t_0 / beta and eta free of the dial.

ITS STRENGTH. (1) has no hypothesis beyond the relations it names; its last statement takes
the telescope and the rung-term bounds as hypotheses. (2) takes hpyr_large, S4, S5, S6 (and
S1, S2, S7 in the weld) as hypotheses; no statement of the module derives one of them. The
first statement of (3) takes PocketPerLinkMeanDistanceAtSizeHyp, the third takes the
reference and the one-cell weights (href_and_bad); the second has no hypothesis beyond the
tree gauge and the good block.

THE DOMAIN OF ITS THEOREMS. (1): every M_base >= 1, every R > 2 (M_base + 1); every compact
second countable Hausdorff group for the telescope. (2): compact connected simple Lie
groups with the faithful carrier of the group (dimension repDim, plaquette function and
Killing ratio the group's), schedules that tend to infinity; the weld for simply connected
groups whose carrier is faithful, l_conf > 0, base side M_0 > 0. (3): every compact
connected simple Lie group, every doubled 4D torus, every decidable set of fine links.

THE CONTROL WORKS: the false claim (at M_base = 1, R = 13 the product 2^(r+1) (R' + 1) of
the module's ladder is at least 13; the module's law gives a product below 13) is rejected
with a type mismatch at the claim, LEAN_RC=1, in the control run here with the known answer
PROVED from dyadicRadix_pyramid_bounds_and_scaleBox before the claim is compared (records
in unify/agy/land/ctl_r966). The control as staged (a copy and its record are kept in the
same folder) claims the narrow relation at every radius and is rejected the same way.
Every one of the twelve names of the module's header is a declaration of the module; its
probe has fifteen axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D

noncomputable section

local instance drpwTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

private lemma drpw_integrable_of_continuous_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-!
## Section 1 (DRPW1): Universal All-Integer Dyadic Radix Pyramid Decomposition and
   Uniform Multi-Rung Annulus Exponential Moment Bound
-/

/-- Recursive floor base-2 logarithm on natural numbers (`0` for `n < 2`). -/
def dyadicFloorLog2 (n : ℕ) : ℕ :=
  if n < 2 then 0 else dyadicFloorLog2 (n / 2) + 1

/-- **`DRPW1` (`dyadicFloorLog2_pow_bounds`).**
    For every `n ≥ 1`, `2 ^ dyadicFloorLog2 n ≤ n < 2 ^ (dyadicFloorLog2 n + 1)`, and
    `1 ≤ dyadicFloorLog2 n` whenever `2 ≤ n`. -/
theorem dyadicFloorLog2_pow_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ dyadicFloorLog2 n ≤ n ∧ n < 2 ^ (dyadicFloorLog2 n + 1) ∧
    (2 ≤ n → 1 ≤ dyadicFloorLog2 n) := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
      unfold dyadicFloorLog2
      by_cases hlt : m < 2
      · simp only [hlt, ↓reduceIte, pow_zero]
        omega
      · simp only [hlt, ↓reduceIte]
        have hm2 : 2 ≤ m := not_lt.mp hlt
        have hdiv1 : 1 ≤ m / 2 := by omega
        have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨hlo, hhi, _⟩ := ih (m / 2) hdiv_lt hdiv1
        refine ⟨?_, ?_, fun _ ↦ by omega⟩
        · rw [pow_succ]
          have h1 : 2 ^ dyadicFloorLog2 (m / 2) * 2 ≤ (m / 2) * 2 :=
            Nat.mul_le_mul_right 2 hlo
          omega
        · rw [pow_succ (2 : ℕ) (dyadicFloorLog2 (m / 2) + 1)]
          have h2 : (m / 2 + 1) * 2 ≤ 2 ^ (dyadicFloorLog2 (m / 2) + 1) * 2 :=
            Nat.mul_le_mul_right 2 hhi
          omega

/-- Dyadic radix pyramid height `r` (so pyramid depth `r + 1 ≥ 1`) for `R > 2 * (M_base + 1)`. -/
def dyadicRadixPyrHeight (M_base R : ℕ) : ℕ :=
  dyadicFloorLog2 ((R + 1) / (M_base + 1)) - 1

/-- Dyadic radix coarsest ball radius `R'` for `R > 2 * (M_base + 1)`. -/
def dyadicRadixCoarseRadius (M_base R : ℕ) : ℕ :=
  (R + 1) / 2 ^ (dyadicRadixPyrHeight M_base R + 1) - 1

private lemma scaleBox4D_cube4_eq_drpw (M_c : ℕ) :
    ∀ s : ℕ, scaleBox4D s (cube4 M_c) = cube4 (2 ^ s * M_c)
  | 0 => by ext μ; simp [cube4]
  | s + 1 => by
      ext μ
      rw [scaleBox4D, scaleBox4D_cube4_eq_drpw M_c s]
      dsimp only [cube4]
      rw [pow_succ]
      ring

/-- **`DRPW1` (`dyadicRadix_pyramid_bounds_and_scaleBox`).**
    For every `M_base ≥ 1` and every integer `R > 2 * (M_base + 1)` (no divisibility hypothesis
    on `R` or `R + 1`),
    `(r, R') := (dyadicRadixPyrHeight M_base R, dyadicRadixCoarseRadius M_base R)` satisfies
    `M_base ≤ R' ≤ 2 * M_base + 1` and `2 ^ (r + 1) * (R' + 1) ≤ R + 1 < 2 ^ (r + 1) * (R' + 2)`,
    and whenever `R` lies in the UV window `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16`
    (`δ_uv ≤ 16 * ℓ_conf / 2 ^ s_UV`, `s_UV ≤ m`, `0 < M₁ ≤ M_base`), `r + 1 ≤ m - s_UV`,
    `M₁ * 2 ^ s_UV ≤ twoLoopTorusSide M₁ K m / 2 ^ (r + 1)`, and
    `scaleBox4D (r + 1) (cube4 (twoLoopTorusSide M₁ K m / 2 ^ (r + 1))) =
      cube4 (twoLoopTorusSide M₁ K m)`. -/
theorem dyadicRadix_pyramid_bounds_and_scaleBox
    {M_base R : ℕ} (hMb : 1 ≤ M_base) (hR_gt : 2 * (M_base + 1) < R) :
    let r := dyadicRadixPyrHeight M_base R
    let R' := dyadicRadixCoarseRadius M_base R
    M_base ≤ R' ∧ R' ≤ 2 * M_base + 1 ∧
    2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
    R + 1 < 2 ^ (r + 1) * (R' + 2) ∧
    (∀ {M₁ s_UV m : ℕ} {K : ℕ → ℕ} {ℓ_conf δ_uv : ℝ},
      0 < ℓ_conf → 0 < M₁ → M₁ ≤ M_base → s_UV ≤ m →
      δ_uv ≤ 16 * ℓ_conf / (2 : ℝ) ^ s_UV →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let N_m := twoLoopTorusSide M₁ K m
      let M_c := N_m / 2 ^ (r + 1)
      r + 1 ≤ m - s_UV ∧
      M₁ * 2 ^ s_UV ≤ M_c ∧
      0 < M_c ∧
      scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m) := by
  intro r R'
  set q := (R + 1) / (M_base + 1)
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < M_base + 1)).mpr (by omega)
  obtain ⟨hq_lo, hq_hi, hlog1⟩ := dyadicFloorLog2_pow_bounds (by omega : 1 ≤ q)
  have hr1_eq : r + 1 = dyadicFloorLog2 q := by
    have h1 := hlog1 hq2
    dsimp only [r, dyadicRadixPyrHeight]
    change dyadicFloorLog2 q - 1 + 1 = dyadicFloorLog2 q
    omega
  set P2 := 2 ^ (r + 1)
  have hP2_pos : 0 < P2 := Nat.two_pow_pos (r + 1)
  have hP2_lo : P2 ≤ q := by dsimp only [P2]; rwa [hr1_eq]
  have hP2_hi : q < 2 * P2 := by
    dsimp only [P2]
    rw [hr1_eq]
    have hpow : 2 ^ (dyadicFloorLog2 q + 1) = 2 * 2 ^ dyadicFloorLog2 q := by
      rw [pow_succ]; ring
    omega
  have hRp_div : P2 * (M_base + 1) ≤ R + 1 := by
    calc P2 * (M_base + 1) ≤ q * (M_base + 1) := Nat.mul_le_mul_right _ hP2_lo
      _ ≤ R + 1 := Nat.div_mul_le_self (R + 1) (M_base + 1)
  have hdiv_ge : M_base + 1 ≤ (R + 1) / P2 :=
    (Nat.le_div_iff_mul_le hP2_pos).mpr (by rw [mul_comm]; exact hRp_div)
  have hRp1_eq : R' + 1 = (R + 1) / P2 := by
    change (R + 1) / P2 - 1 + 1 = (R + 1) / P2
    omega
  have hMb_le : M_base ≤ R' := by omega
  have hR1_lt_q1 : R + 1 < (q + 1) * (M_base + 1) := by
    dsimp only [q]
    have hmod := Nat.div_add_mod (R + 1) (M_base + 1)
    have hlt := Nat.mod_lt (R + 1) (by omega : 0 < M_base + 1)
    nlinarith
  have hq1_le : q + 1 ≤ 2 * P2 := by omega
  have hR1_lt_2Mb : R + 1 < P2 * (2 * M_base + 2) := by
    calc R + 1 < (q + 1) * (M_base + 1) := hR1_lt_q1
      _ ≤ (2 * P2) * (M_base + 1) := Nat.mul_le_mul_right _ hq1_le
      _ = P2 * (2 * M_base + 2) := by ring
  have hdiv_lt : (R + 1) / P2 < 2 * M_base + 2 :=
    (Nat.div_lt_iff_lt_mul hP2_pos).mpr (by rw [mul_comm]; exact hR1_lt_2Mb)
  have hRp_hi : R' ≤ 2 * M_base + 1 := by omega
  have hlo_R1 : P2 * (R' + 1) ≤ R + 1 := by
    rw [hRp1_eq, mul_comm]
    exact Nat.div_mul_le_self (R + 1) P2
  have hhi_R1 : R + 1 < P2 * (R' + 2) := by
    have h1 : R' + 2 = (R + 1) / P2 + 1 := by omega
    rw [h1]
    have hmod := Nat.div_add_mod (R + 1) P2
    have hlt := Nat.mod_lt (R + 1) hP2_pos
    nlinarith
  refine ⟨hMb_le, hRp_hi, hlo_R1, hhi_R1, ?_⟩
  intro M₁ s_UV m K ℓ_conf δ_uv hℓ hM₁ hM₁_le hsm hδ_cap hwin N_m M_c
  have hMR' : M₁ ≤ R' := le_trans hM₁_le hMb_le
  have hr_le_sub : r + 1 ≤ m - s_UV := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s_UV := by positivity
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    have hwin' : (R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m)) ≤ δ_uv / 16 := by
      convert hwin using 2
      unfold twoLoopSpacing dyadicConfBase
      push_cast; ring
    have hd16 : δ_uv / 16 ≤ ℓ_conf / (2 : ℝ) ^ s_UV := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
      calc δ_uv ≤ 16 * ℓ_conf / (2 : ℝ) ^ s_UV := hδ_cap
        _ = (ℓ_conf / (2 : ℝ) ^ s_UV) * 16 := by ring
    have h1 : (R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m)) ≤ ℓ_conf / (2 : ℝ) ^ s_UV :=
      hwin'.trans hd16
    have h2 : (R : ℝ) ≤ ((M₁ : ℝ) * (2 : ℝ) ^ m) / (2 : ℝ) ^ s_UV := by
      have hm := mul_le_mul_of_nonneg_right h1 (div_nonneg (mul_pos hM₁_pos h2m_pos).le hℓ.le)
      have hl : ((R : ℝ) * (ℓ_conf / ((M₁ : ℝ) * (2 : ℝ) ^ m))) *
          (((M₁ : ℝ) * (2 : ℝ) ^ m) / ℓ_conf) = (R : ℝ) := by
        field_simp [hℓ.ne', hM₁_pos.ne', h2m_pos.ne']
      have hr_eq : (ℓ_conf / (2 : ℝ) ^ s_UV) * (((M₁ : ℝ) * (2 : ℝ) ^ m) / ℓ_conf) =
          ((M₁ : ℝ) * (2 : ℝ) ^ m) / (2 : ℝ) ^ s_UV := by
        field_simp [hℓ.ne', h2s_pos.ne']
      rwa [hl, hr_eq] at hm
    have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - s_UV) * (2 : ℝ) ^ s_UV := by
      rw [← pow_add, Nat.sub_add_cancel hsm]
    rw [hpow_split] at h2
    have hcancel : ((M₁ : ℝ) * ((2 : ℝ) ^ (m - s_UV) * (2 : ℝ) ^ s_UV)) / (2 : ℝ) ^ s_UV =
        (M₁ : ℝ) * (2 : ℝ) ^ (m - s_UV) := by
      field_simp [h2s_pos.ne']
    rw [hcancel] at h2
    have hR_nat : R ≤ M₁ * 2 ^ (m - s_UV) := by exact_mod_cast h2
    by_contra hgt
    have hge : m - s_UV + 1 ≤ r + 1 := by omega
    have hpow_ge : 2 ^ (m - s_UV + 1) ≤ 2 ^ (r + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hge
    have hprod : 2 ^ (m - s_UV + 1) * (M₁ + 1) ≤ P2 * (R' + 1) :=
      Nat.mul_le_mul hpow_ge (Nat.add_le_add_right hMR' 1)
    have hexp : 2 ^ (m - s_UV + 1) * (M₁ + 1) =
        2 * (M₁ * 2 ^ (m - s_UV)) + 2 * 2 ^ (m - s_UV) := by
      rw [pow_succ]; ring
    have h2pos : 1 ≤ 2 ^ (m - s_UV) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hr_add : (r + 1) + s_UV ≤ m := by omega
  set d_rem := m - ((r + 1) + s_UV)
  have hm_decomp : m = (r + 1) + (s_UV + d_rem) := by omega
  have hNm_fac : N_m = P2 * (2 * 2 ^ K m * 2 ^ d_rem * (M₁ * 2 ^ s_UV)) := by
    dsimp only [N_m, P2]
    unfold twoLoopTorusSide dyadicConfBase
    have hm_eq' : m = r + 1 + (s_UV + d_rem) := hm_decomp
    have hpow_m : 2 ^ m = 2 ^ (r + 1) * (2 ^ s_UV * 2 ^ d_rem) := by
      rw [hm_eq', pow_add (2 : ℕ) (r + 1) (s_UV + d_rem), pow_add (2 : ℕ) s_UV d_rem]
    rw [hpow_m]; ring
  have hMc_eq : M_c = 2 * 2 ^ K m * 2 ^ d_rem * (M₁ * 2 ^ s_UV) := by
    dsimp only [M_c]
    rw [hNm_fac, Nat.mul_div_right _ hP2_pos]
  have hfac_ge1 : 1 ≤ 2 * 2 ^ K m * 2 ^ d_rem :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (Nat.two_pow_pos (K m)))
      (Nat.two_pow_pos d_rem)
  have hMc_ge : M₁ * 2 ^ s_UV ≤ M_c := by
    rw [hMc_eq]
    calc M₁ * 2 ^ s_UV = 1 * (M₁ * 2 ^ s_UV) := (one_mul _).symm
      _ ≤ (2 * 2 ^ K m * 2 ^ d_rem) * (M₁ * 2 ^ s_UV) := Nat.mul_le_mul_right _ hfac_ge1
  have hMc_pos : 0 < M_c :=
    lt_of_lt_of_le (Nat.mul_pos hM₁ (Nat.two_pow_pos s_UV)) hMc_ge
  have hscale : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m := by
    rw [scaleBox4D_cube4_eq_drpw M_c (r + 1)]
    congr 1
    dsimp only [P2] at hNm_fac
    rw [hMc_eq, hNm_fac]
  exact ⟨hr_le_sub, hMc_ge, hMc_pos, hscale⟩

/-- **`DRPW1` (`geom_sixteenth_rung_sum_mul_quartic_le_allIntegers`).**
    All-integer upgrade of `ORPL4`: whenever `R ≤ 2 ^ (r + 1) * (R' + 2)`, `R' ≤ 2 * M_base + 1`,
    `0 ≤ C_step`, and `0 ≤ ρ_pad ≤ 1 / 32`,
    `(R : ℝ)^4 * ∑_{j < r + 1} C_step * (1 / 16)^(r + 1 - j) * ρ_pad^(j + 1) ≤
      C_step * ((2 * M_base + 3 : ℕ) : ℝ)^4` uniformly across all `R` and `r`. -/
theorem geom_sixteenth_rung_sum_mul_quartic_le_allIntegers
    {M_base r R R' : ℕ} {C_step ρ_pad : ℝ}
    (hR_hi : R ≤ 2 ^ (r + 1) * (R' + 2)) (hRp_hi : R' ≤ 2 * M_base + 1)
    (hC : 0 ≤ C_step) (hρ0 : 0 ≤ ρ_pad) (hρ32 : ρ_pad ≤ 1 / 32) :
    (R : ℝ) ^ 4 *
        (∑ j ∈ Finset.range (r + 1),
          C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) ≤
      C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 := by
  have h1 := geom_sixteenth_rung_sum_mul_quartic_le (R' := R' + 1) hR_hi hC hρ0 hρ32
  have hRp2 : ((R' + 1 : ℕ) : ℝ) + 1 ≤ ((2 * M_base + 3 : ℕ) : ℝ) := by
    push_cast
    have hnat : (R' : ℝ) ≤ (2 : ℝ) * (M_base : ℝ) + 1 := by exact_mod_cast hRp_hi
    linarith
  have hpow4 : (((R' + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hRp2 4
  exact h1.trans (mul_le_mul_of_nonneg_left hpow4 hC)

/-- **`DRPW1` (`allRadius_multiRung_pyramid_annulusCondCentred_mgf`).**
    All-integer upgrade of `ORPL4` (`multiRung_refPickup_pyramid_annulusCondCentred_mgf`): removes
    the divisibility requirement `R ≤ 2 ^ (r + 1) * (R' + 1)` and proves both Root 892's two
    `iterTowerExpect4D` pyramid bounds (`≤ Real.exp S_unif`) and the `softGoodExteriorEvent`
    annulus exponential-moment ceiling across `100%` of integer radii `R > 2 * (M_base + 1)`. -/
theorem allRadius_multiRung_pyramid_annulusCondCentred_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M_base M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ_lo : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    (hρ_hi2 : R ≤ 2 ^ (r + 1) * (R' + 2))
    (hRp_hi : R' ≤ 2 * M_base + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {c_R C_ann₀ B C_step ρ_pad : ℝ}
    (hcR : 0 < c_R) (hCann : 0 < C_ann₀)
    (hC : 0 ≤ C_step) (hρ0 : 0 ≤ ρ_pad) (hρ32 : ρ_pad ≤ 1 / 32)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (d : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hd_cont : ∀ j < r + 1, Continuous (d j))
    (hd_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
      d j (V, ω₁) = d j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁)))) =
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂)))))
    (htel_eq : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      pyrCondExpect G s aSeq β₀ M (r + 1) R' 0 (fun U ↦ ψ 0 (castCfg h U)) p.1 p.2 -
        fieldMean s β₀ (cube4 M') ψ =
      ∑ j ∈ Finset.range (r + 1), d j p)
    (hstep_pos : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
      Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))
    (hstep_neg : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (-(((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) * d j (V, ω'))) V ω ≤
      Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)))) :
    let a := (c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    let S_unif := C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (c_R * C_ann₀)
    iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ Real.exp S_unif ∧
    iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ Real.exp S_unif ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * Real.exp S_unif + 1) := by
  intro a S_unif
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  let s_step : ℕ → ℝ := fun j ↦
    a * (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
  have hS_sum : (∑ j ∈ Finset.range (r + 1), s_step j) ≤ S_unif := by
    dsimp only [s_step, a, S_unif]
    rw [← Finset.mul_sum]
    have hgeom := geom_sixteenth_rung_sum_mul_quartic_le_allIntegers hρ_hi2 hRp_hi hC hρ0 hρ32
    have hinv_nn : 0 ≤ (c_R * C_ann₀)⁻¹ := inv_nonneg.mpr (mul_pos hcR hCann).le
    calc ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
        = (c_R * C_ann₀)⁻¹ *
            ((R : ℝ) ^ 4 * ∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) := by ring
      _ ≤ (c_R * C_ann₀)⁻¹ * (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hgeom hinv_nn
      _ = C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (c_R * C_ann₀) := by rw [inv_mul_eq_div]
  let G_ext : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ :=
    fun p ↦ χ (castCfg h (towerTopConfig (r + 1)
      ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm p)))
  have hcast_c : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have htop_c : Continuous (towerTopConfig (G := G) (Nc := cube4 M) (r + 1)) := continuous_snd
  have hG_cont : Continuous G_ext :=
    hχ.comp (hcast_c.comp (htop_c.comp
      (towerToTrajHomeomorph G (cube4 M) (r + 1)).symm.continuous))
  have hG_nn : ∀ p, 0 ≤ G_ext p := fun _ ↦ hχ0 _
  have hG_le1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) ≤ 1 := by
    have hrew_G : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
      fun tr ↦ Set.univ.indicator (χ ∘ castCfg h) (towerTopConfig (r + 1) tr) := by
      funext tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr, Set.indicator_univ]
      rfl
    rw [hrew_G, iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M)
      (r + 1) MeasurableSet.univ (hχ.comp hcast_c)]
    unfold ymExpect4D wilsonPartition4D
    have hW_c : Continuous (wilsonBoltzmann4D s β₀ (N := scaleBox4D (r + 1) (cube4 M))) :=
      continuous_wilsonBoltzmann4D G hs β₀
    have hW_nn : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        0 ≤ wilsonBoltzmann4D s β₀ U := fun _ ↦ (Real.exp_pos _).le
    have hF_c : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        Set.univ.indicator (χ ∘ castCfg h) U) := by
      simpa only [Set.indicator_univ] using hχ.comp hcast_c
    refine div_le_one_of_le₀
      (integral_mono (drpw_integrable_of_continuous_compact (hW_c.mul hF_c))
        (drpw_integrable_of_continuous_compact hW_c)
        (fun U ↦ by
          rw [Set.indicator_univ, Function.comp_apply]
          exact (mul_le_mul_of_nonneg_left (hχ1 _) (hW_nn U)).trans_eq (mul_one _)))
      (integral_nonneg hW_nn)
  have hbot_eq : ∀ (k : ℕ) (tr : ScaleTower4D G (cube4 M) k),
      (towerToTrajHomeomorph G (cube4 M) k tr).1 = towerBotConfig k tr := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih => intro p; exact ih p.1
  have hpyr_sign : ∀ sgn : ℝ,
      (∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) (r + 1) → G),
        trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
          (fun ω' ↦ Real.exp (sgn * d j (V, ω'))) V ω ≤ Real.exp (s_step j)) →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ Real.exp S_unif := by
    intro sgn hstep_sgn
    have htel := iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le
      G hs aSeq β₀ (cube4 M) (r + 1) Q hQ (r + 1) sgn d s_step
      hd_cont hd_off hstep_sgn hG_cont hG_nn hχ_off_top
    have hfn_eq : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
              (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
                fieldMean s β₀ (cube4 M') ψ))) =
        fun tr ↦
          let p := towerToTrajHomeomorph G (cube4 M) (r + 1) tr
          G_ext p * Real.exp (sgn * ∑ j ∈ Finset.range (r + 1), d j p) := by
      funext tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr,
        ← hbot_eq (r + 1) tr, htel_eq (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)]
    rw [hfn_eq]
    calc iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1) _
        ≤ Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) *
            iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
              (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) := htel
      _ ≤ Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) * 1 :=
          mul_le_mul_of_nonneg_left hG_le1 (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) := mul_one _
      _ ≤ Real.exp S_unif := Real.exp_le_exp.mpr hS_sum
  have hp_pos := hpyr_sign a hstep_pos
  have hp_neg := hpyr_sign (-a) hstep_neg
  exact ⟨hp_pos, hp_neg,
    (ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid G hs aSeq β₀ h hR hρ_lo hψ ha_nn hB
      hχ hχ0 hχ1 hχ_ext hp_pos hp_neg).2.1⟩

/-!
## Section 2 (DRPW2): Outer-Annulus Pyramid Weld into General Measurable-Good-Event Layer 2A
   and All Four Finish-Line Structures along Read Schedules
-/

/-- **`DRPW2` (`coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements`).**
    Constructs both `CoverUVWindowGoodEventTwoLoopLayer2AHyp` and `CoverSubExpMGFLayer2AHyp`
    (`MGFW3a`) directly from Root 965's `hpyr_large` on `bottleneckSpanBump4D` together with
    `(S4, S5, S6)` along any divergent schedule, bypassing any MGF bound across the unbuffered
    `[R, 2 * R]` `spanningCutSetGoodEvent4D` cut. -/
theorem coverSubExpMGFLayer2A_of_root965_hpyr_large_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {C_ann₀ M₁_pyr δ_uv ε₀ : ℝ} (R_small : ℕ)
    (hC₀ : 1 ≤ C_ann₀) (hC_small : 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀)
    (hM_nn : 0 ≤ M₁_pyr) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hpyr_large : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let N_m := twoLoopTorusSide M₁ K m
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      let χ := bottleneckSpanBump4D F_sc ε₀ N_m R
      haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
        iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (-a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
              (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr)
    (hUrsHyp : SpanningCutSetCondPlanarSquareBoxHyp L F_sc hℓ M₁ K β_sc)
    (hmidHyp : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmatchHyp : SpanningCutSetLogSubgridTwoLoopCoarseHyp L F_sc ℓ_conf M₁ K β_sc) :
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
    CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_lf_b, G_good, hClf_pos, h1_le_M, hG_meas, hmgf_good, hlf_good⟩ :=
    bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid F_sc
      (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) hε₀ hC₀ hM_nn R_small hC_small K hβ_top hpyr_large
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top hUrsHyp
  have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top hmidHyp
  obtain ⟨Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid L F_sc hplaq hℓ M₁ K hβ_top hmatchHyp
  set c_AF := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
  have hc_AF : 0 < c_AF := by
    dsimp only [c_AF]; unfold cAFCube
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
    have hcR_k : 0 < killingRatio L := killingRatio_pos L
    have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
    positivity
  obtain ⟨aSeq_af, s₁, hcoarse_af⟩ :=
    hcoarse_af_of_hmatch_uvWindow L F_sc hplaq hcR ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch
  have hlf_win : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_good m R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        C_lf_b * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1
  exact ⟨⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, c_AF, Λ_YM, G_good, mdl₂, T₀,
      δ4, hC₀, h1_le_M, huv_pos, huv_le1, hc_AF, hΛ, hδ4, hG_meas, hmgf_good, hlf_win,
      hmid, hcont, hmdl_eq, hmatch, hUrs⟩,
    ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, aSeq_af, s₁, G_good, T₀, δ4,
      hC₀, h1_le_M, hClf_pos.le, huv_pos, huv_le1, hδ4, hG_meas,
      Or.inl hmgf_good, hlf_win, hmid, hcoarse_af, hUrs⟩⟩

/-- **`DRPW2` (`clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules`).**
    Direct weld binding Root 965's exact `bottleneckSpanBump4D` and `hpyr_large` theorem
    (`bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid`) to Root 961's
    `ColdReadSchedule` and Root 883's `subExpMGF_fourLayer_clayComplete4D`: delivers ALL FOUR
    finish-line structures from `(S1, S2, Root 965's hpyr_large on bottleneckSpanBump4D, S4, S5,
    S6, S7)` along read schedules only. -/
theorem clayCompleteFourStructures_of_root965_hpyr_large_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hpyr_large : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
      ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
        1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
        0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          let N_m := twoLoopTorusSide M₁ K m
          let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
          let χ := bottleneckSpanBump4D F_sc ε₀ N_m R
          haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
            (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m),
            2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
            iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
              (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
                Real.exp (a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
            iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
              (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
                Real.exp (-a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hbundle : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      ColdReadSchedule L F_sc M₀ M₁ β_sc →
      CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
      CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
    intro M₁ _ K β_sc hK_top hβ_top hread
    obtain ⟨C_ann₀, M₁_pyr, δ_uv, ε₀, R_small, hC₀, hC_sm, hM_nn, huv, huv1, hε₀, hpyr'⟩ :=
      hpyr_large (M₁ := M₁) K β_sc hK_top hread
    obtain ⟨C_lf_b, G_good, hClf_pos, h1_le_M, hG_meas, hmgf_good, hlf_good⟩ :=
      bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid F_sc
        (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) hε₀ hC₀ hM_nn R_small hC_sm K hβ_top hpyr'
    obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
      hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top
        (hUrsHyp (M₁ := M₁) K β_sc hK_top hread)
    have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top
      (hmidHyp (M₁ := M₁) K β_sc hK_top hread)
    obtain ⟨Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
      hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid L F_sc rfl hℓ M₁ K hβ_top
        (hmatchHyp (M₁ := M₁) K β_sc hK_top hread)
    set c_AF := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
    have hc_AF : 0 < c_AF := by
      dsimp only [c_AF]; unfold cAFCube
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
      have hcR_k : 0 < killingRatio L := killingRatio_pos L
      have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
      positivity
    obtain ⟨aSeq_af, s₁, hcoarse_af⟩ :=
      hcoarse_af_of_hmatch_uvWindow L F_sc rfl rfl ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch
    exact ⟨⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, c_AF, Λ_YM, G_good, mdl₂, T₀,
        δ4, hC₀, h1_le_M, huv, huv1, hc_AF, hΛ, hδ4, hG_meas, hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcont, hmdl_eq, hmatch, hUrs⟩,
      ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, aSeq_af, s₁, G_good, T₀, δ4,
        hC₀, h1_le_M, hClf_pos.le, huv, huv1, hδ4, hG_meas,
        Or.inl hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcoarse_af, hUrs⟩⟩
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨hstep_invSq, _, htend_lc, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  have hanc_c1' : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    hanchor_c1.trans hanchor_uv_enter
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hβ_uv_pos : 0 < β_uv := lt_of_lt_of_le hc₁_pos hanchor_c1
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) :=
    hanchor_rem.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hβ_uv_pos.le hanchor_uv_enter 2)
      (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity))
  obtain ⟨_, Λ, ⟨hΛ_pos, hhasymp⟩, _⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀
      hanc_c1' hanc_uv' hstep_invSq
  have hcold_all : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    Eventually.of_forall fun m ↦ dyadicLastColdSchedule_cold G L hM₀ m
  obtain ⟨m₀, β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero, _, _, hcold_sc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F_sc hℓ hM₀ hΛ_pos
      (dyadicLastColdSchedule G L M₀) hhasymp hcold_all
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  have hlayer2A_sub : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    exact (hbundle (M₁ := M₁) K _ hK_top
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
      (coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold)).2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0 hcold
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    subExpMGF_fourLayer_clayComplete4D L F_sc L (MonoidHom.id G)
      (monoidHom_id_ker_finite G) hℓ (M₀ := dyadicConfBase M₀ m₀) hβ_sc₀ hδ_lo hδ_zero hcold_sc
      hlayer2A_sub 0 (layer3A_transfer_of_same_plaq_and_killing L F_sc rfl rfl ℓ_conf)
      (layer3B_atLatticeLimit_of_identityCover_reduced L F_sc rfl rfl hℓ
        (reducedAtLatticeLimit_of_clusterFree L F_sc rfl hℓ hlayer3B_cf))
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget L
      hfaith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
      (dyadicLastColdSchedule_cold G L hM₀)
      (fun K hK_top _ ↦
        (hbundle (M₁ := M₀) K _ hK_top htend_lc (coldReadSchedule_lastCold L F_sc M₀)).1)
      (fun K hK_top hKm ↦ latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L
        F_sc rfl rfl F_sc hℓ (dyadicLastColdSchedule_pos G L hM₀) htend_lc hK_top hKm
        (dyadicLastColdSchedule_cold G L hM₀)
        (Or.inl (primitiveAtLatticeLimit_of_freeBaseTowerClass L F_sc rfl F_sc hℓ M₀ hK_top
          (dyadicLastColdSchedule G L M₀) (hfb3B_lc K hK_top hKm))))
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

/-!
## Section 3 (DRPW3): Linear-Budget Fixed-Threshold Pocket Decay and Unit-Tree Cell-Local
   Domino Link Reconstruction
-/

set_option maxHeartbeats 600000 in
-- Root 957 linear-in-beta C1 pocket exponent algebraic reduction
/-- **`DRPW3` (`lps4_fixedEta_linearBudget_and_exp_decay`).**
    Scaling Root 957's `θ = τ = 1` cell-by-cell budget linearly as `C₁(β) = (1 / 4) * c_gain * β`
    removes any `O(1 / β)` decay requirement on `t₀ / β` or `η`: for ANY fixed `β`-independent
    `t₀ ≤ (c_gain / 32) * β` and `η ≤ c_gain / (64 * (24576 + 114688 * a₀))`, above an explicit
    `β_pkt > 0` the fixed-size `k` connected-pocket conditional weight of `LPS5` decays
    exponentially as `|Ω_seed| * ((2 K + 1)^8 * exp(-(c_gain * β / 8))) ^ k`. -/
theorem lps4_fixedEta_linearBudget_and_exp_decay
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a₀ δ_f δ_w : ℝ}
    (ha₀ : 0 < a₀) (hδf : 0 < δ_f) (hgap_strict : 256 * δ_f < δ_w) :
    let c_gain := min δ_f (a₀ * (δ_w / 2 - 128 * δ_f))
    let η_star := c_gain / (64 * (24576 + 114688 * a₀))
    0 < c_gain ∧ 0 < η_star ∧
    ∃ β_pkt : ℝ, 0 < β_pkt ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {β t₀ η : ℝ} (_hβ : β_pkt ≤ β)
        (_ht₀ : t₀ ≤ (c_gain / 32) * β) (_hη0 : 0 ≤ η) (_hη : η ≤ η_star)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (Vc : Link4D Nc → G) (U : Link4D Nf → G)
        (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {k : ℕ} (_hk : 1 ≤ k),
        PocketPerLinkMeanDistanceAtSizeHyp L hNf (a₀ * β) β S Vc U K Ω_seed k t₀ η →
        2 * ((1 + 1) * t₀ + (1 + 1) * ((24576 * β + 114688 * (a₀ * β)) * η) + 1) ≤
          (1 / 4 : ℝ) * c_gain * β ∧
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a₀ * β) β S
            ((existsConnectedBadPocketSection
              (fun z ↦ {U' : Link4D Nf → G |
                (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
              K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
          (Ω_seed.card : ℝ) *
            ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * Real.exp (-(c_gain * β / 8))) ^ k := by
  intro c_gain η_star
  have hcg_pos : 0 < c_gain := lt_min hδf (mul_pos ha₀ (by linarith))
  have hηs_pos : 0 < η_star := by dsimp only [η_star]; positivity
  set ε : ℝ := c_gain / (8 * (6144 + 896 * a₀))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  set M : ℕ := Nat.ceil (2 * (L.repDim : ℝ) / Real.sqrt ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hM_gt : 2 * (L.repDim : ℝ) / Real.sqrt ε < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil (2 * (L.repDim : ℝ) / Real.sqrt ε)]
    have hmul : 2 * (L.repDim : ℝ) < Real.sqrt ε * (M : ℝ) := by
      have h1 := (div_lt_iff₀ hsqrt_pos).mp hM_gt; linarith
    calc 4 * (L.repDim : ℝ) ^ 2 = (2 * (L.repDim : ℝ)) ^ 2 := by ring
      _ < (Real.sqrt ε * (M : ℝ)) ^ 2 := pow_lt_pow_left₀ hmul (by positivity) (by decide)
      _ = (Real.sqrt ε) ^ 2 * (M : ℝ) ^ 2 := by ring
      _ = ε * (M : ℝ) ^ 2 := by rw [Real.sq_sqrt hε_pos.le]
  set E_deg : ℕ := 8 * (L.repDim * (L.repDim * 2))
  set C_const : ℝ :=
    Real.log 2 + 8 +
      (E_deg : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) +
      (128 * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2))) * Real.log (M : ℝ)
  set β_pkt : ℝ :=
    max (max 1 (32 / c_gain))
      (max ((16 / c_gain) * (|C_const| + 1)) (((32 * (E_deg : ℝ) / c_gain) ^ 2) + 1))
  have hβpkt_pos : 0 < β_pkt :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
  refine ⟨hcg_pos, hηs_pos, β_pkt, hβpkt_pos, ?_⟩
  intro Nc Nf _ _ hNf β t₀ η hβ ht₀ hη0 hη S _ Vc U K Ω_seed k hk hPL
  have hβ_ge1 : 1 ≤ β := ((le_max_left 1 _).trans (le_max_left _ _)).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
  have hβ_ge32 : 32 / c_gain ≤ β := ((le_max_right 1 _).trans (le_max_left _ _)).trans hβ
  have h2_le : (2 : ℝ) ≤ (1 / 16 : ℝ) * c_gain * β := by
    have hm := mul_le_mul_of_nonneg_left hβ_ge32 hcg_pos.le
    have hc : c_gain * (32 / c_gain) = 32 := by field_simp [hcg_pos.ne']
    rw [hc] at hm; linarith
  have hη_term : 4 * ((24576 * β + 114688 * (a₀ * β)) * η) ≤ (1 / 16 : ℝ) * c_gain * β := by
    have hfac : 24576 * β + 114688 * (a₀ * β) = (24576 + 114688 * a₀) * β := by ring
    rw [hfac]
    calc 4 * (((24576 + 114688 * a₀) * β) * η)
        ≤ 4 * (((24576 + 114688 * a₀) * β) * η_star) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη (by positivity)) (by norm_num)
      _ = (1 / 16 : ℝ) * c_gain * β := by
          dsimp only [η_star]
          have hne : (24576 + 114688 * a₀ : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
  have hC1_le : 2 * ((1 + 1) * t₀ + (1 + 1) * ((24576 * β + 114688 * (a₀ * β)) * η) + 1) ≤
      (1 / 4 : ℝ) * c_gain * β := by
    linarith
  refine ⟨hC1_le, ?_⟩
  have hlps := stepSetCondExpect_exists_connectedBadPocket_le_of_perLinkMeanDistance_atSize
    L hNf (mul_nonneg ha₀.le hβ_pos.le) hβ_pos.le hδf.le hgap_strict.le hM_pos hMε
    (θ := 1) (τ := 1) zero_lt_one (mul_one 1) S Vc U K Ω_seed hη0 zero_lt_one hC1_le hk hPL
  refine hlps.trans ?_
  set C₁_β := (1 / 4 : ℝ) * c_gain * β
  set q_full : ℝ := 2 *
    ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
      Real.exp ((1 + 1) * ((16 * β * 384 + 112 * (a₀ * β) * 8) * ε) + (1 + 1) * C₁_β -
        min (β * δ_f) ((a₀ * β) * (δ_w / 2 - 128 * δ_f))) *
      ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have h1ab_pos : 0 < 1 + a₀ * β := by nlinarith [ha₀, hβ_pos]
  have h1a0_pos : 0 < 1 + a₀ := by linarith [ha₀]
  have hbase_pos : 0 < 4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β) := by positivity
  have hbase0_pos : 0 < 4 * (L.repDim : ℝ) ^ 3 * (1 + a₀) := by positivity
  have hq_pos : 0 < q_full := by dsimp only [q_full]; positivity
  have hq_le : q_full ≤ Real.exp (-(c_gain * β / 8)) := by
    rw [← Real.log_le_iff_le_exp hq_pos]
    have h1a : 1 + a₀ * β ≤ (1 + a₀) * β := by nlinarith [hβ_ge1, ha₀]
    have hbase_le : 4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β) ≤
        (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) * β := by
      have hm := mul_le_mul_of_nonneg_left h1a (by positivity : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 3)
      linarith
    have hmin_eq : min (β * δ_f) ((a₀ * β) * (δ_w / 2 - 128 * δ_f)) = β * c_gain := by
      dsimp only [c_gain]
      have hrw : (a₀ * β) * (δ_w / 2 - 128 * δ_f) = β * (a₀ * (δ_w / 2 - 128 * δ_f)) := by ring
      rw [hrw, ← mul_min_of_nonneg _ _ hβ_pos.le]
    have heps_eq : (1 + 1) * ((16 * β * 384 + 112 * (a₀ * β) * 8) * ε) =
        (c_gain * β) / 4 := by
      dsimp only [ε]
      have hne : (6144 + 896 * a₀ : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hlog_q : Real.log q_full ≤
        C_const + (E_deg : ℝ) * Real.log β - (c_gain * β) / 4 := by
      dsimp only [q_full, C₁_β]
      rw [Real.log_mul two_ne_zero (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp, Real.log_pow, Real.log_pow,
        hmin_eq, heps_eq]
      have hlog_b : Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) ≤
          Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀)) + Real.log β :=
        (Real.log_le_log hbase_pos hbase_le).trans_eq (Real.log_mul hbase0_pos.ne' hβ_pos.ne')
      have hEd : (8 : ℝ) * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2)) = (E_deg : ℝ) := by
        dsimp only [E_deg]; push_cast; ring
      have hE_mul := mul_le_mul_of_nonneg_left hlog_b (Nat.cast_nonneg E_deg)
      dsimp only [C_const]
      push_cast
      have hdist1 : (8 : ℝ) * (1 + (L.repDim : ℝ) * ((L.repDim : ℝ) * 2) *
            Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β))) =
          8 + (E_deg : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) := by
        calc (8 : ℝ) * (1 + (L.repDim : ℝ) * ((L.repDim : ℝ) * 2) *
              Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)))
            = 8 + ((8 : ℝ) * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2))) *
                Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) := by ring
          _ = 8 + (E_deg : ℝ) * Real.log (4 * (L.repDim : ℝ) ^ 3 * (1 + a₀ * β)) := by rw [hEd]
      have hdist2 : (128 : ℝ) * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2) * Real.log (M : ℝ)) =
          128 * ((L.repDim : ℝ) * ((L.repDim : ℝ) * 2)) * Real.log (M : ℝ) := by ring
      rw [hdist1, hdist2]
      linarith
    have hlog_sqrt : Real.log β ≤ 2 * Real.sqrt β := by
      have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
      have hle := Real.log_le_sub_one_of_pos hs_pos
      have hlog_sq : Real.log (Real.sqrt β) = Real.log β / 2 := by
        have h2 := Real.log_pow (Real.sqrt β) 2
        rw [Real.sq_sqrt hβ_pos.le] at h2
        push_cast at h2
        linarith
      linarith
    have hβ_ge3 : (32 * (E_deg : ℝ) / c_gain) ^ 2 ≤ β := by
      have hm := (le_max_right _ _).trans ((le_max_right _ _).trans hβ); linarith
    have hsqrt_ge : 32 * (E_deg : ℝ) / c_gain ≤ Real.sqrt β := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * (E_deg : ℝ) / c_gain)]
      exact Real.sqrt_le_sqrt hβ_ge3
    have hElog_le : (E_deg : ℝ) * Real.log β ≤ (c_gain * β) / 16 := by
      have h1 : 32 * (E_deg : ℝ) * Real.sqrt β ≤ c_gain * β := by
        have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hcg_pos).mp hsqrt_ge)
          (Real.sqrt_nonneg β)
        calc 32 * (E_deg : ℝ) * Real.sqrt β
            ≤ (Real.sqrt β * c_gain) * Real.sqrt β := by linarith
          _ = c_gain * (Real.sqrt β) ^ 2 := by ring
          _ = c_gain * β := by rw [Real.sq_sqrt hβ_pos.le]
      have h2 := mul_le_mul_of_nonneg_left hlog_sqrt (Nat.cast_nonneg E_deg)
      linarith
    have hC_le : C_const ≤ (c_gain * β) / 16 := by
      have hβ_ge2 : (16 / c_gain) * (|C_const| + 1) ≤ β :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
      have hm := mul_le_mul_of_nonneg_left hβ_ge2 hcg_pos.le
      have hc : c_gain * ((16 / c_gain) * (|C_const| + 1)) = 16 * (|C_const| + 1) := by
        field_simp [hcg_pos.ne']
      rw [hc] at hm
      linarith [le_abs_self C_const]
    linarith
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg _)

private lemma mem_treeLinkFinset_prefix_drpw {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) :
    (dblSite4D (Nf := Nf) z, (0 : Fin 4)) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧
    (∀ b₀ : Bool,
      (blockSite4D (Nf := Nf) z ![b₀, false, false, false], (1 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ : Bool,
      (blockSite4D (Nf := Nf) z ![b₀, b₁, false, false], (2 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ b₂ : Bool,
      (blockSite4D (Nf := Nf) z ![b₀, b₁, b₂, false], (3 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) := by
  refine ⟨?_, fun b₀ ↦ ?_, fun b₀ b₁ ↦ ?_, fun b₀ b₁ b₂ ↦ ?_⟩
  · refine Finset.mem_image.mpr
      ⟨⟨z, ⟨![true, false, false, false], by decide⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![true, false, false, false] = 0 := by decide
    have hpar : treeParentParity ![true, false, false, false] = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨z, ⟨![b₀, true, false, false], by
      intro h; have := congrFun h 1; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, true, false, false] = 1 := by cases b₀ <;> decide
    have hpar : treeParentParity ![b₀, true, false, false] = ![b₀, false, false, false] := by
      funext i; fin_cases i <;> cases b₀ <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨z, ⟨![b₀, b₁, true, false], by
      intro h; have := congrFun h 2; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, b₁, true, false] = 2 := by cases b₀ <;> cases b₁ <;> decide
    have hpar : treeParentParity ![b₀, b₁, true, false] = ![b₀, b₁, false, false] := by
      funext i; fin_cases i <;> cases b₀ <;> cases b₁ <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨z, ⟨![b₀, b₁, b₂, true], by
      intro h; have := congrFun h 3; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, b₁, b₂, true] = 3 := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    have hpar : treeParentParity ![b₀, b₁, b₂, true] = ![b₀, b₁, b₂, false] := by
      funext i; fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    simp [intraBlockTreeLink, hax, hpar]

private lemma fwdTransPath_id_eq_one_of_unitTree_drpw {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {U : Link4D Nf → G}
    (htree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U e = 1)
    (z : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath U (dblSite4D z) η 1 = 1 := by
  obtain ⟨ht0, ht1, ht2, ht3⟩ := mem_treeLinkFinset_prefix_drpw (Nf := Nf) z
  have hw0 : condStepSite (dblSite4D (Nf := Nf) z) 0 (η 0) =
      blockSite4D z ![η 0, false, false, false] := by
    cases η 0 <;> (funext μ; fin_cases μ <;>
      simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
  have hw1 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, false, false, false]) 1 (η 1) =
      blockSite4D z ![η 0, η 1, false, false] := by
    cases η 1 <;> (funext μ; fin_cases μ <;>
      simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
  have hw2 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, η 1, false, false]) 2 (η 2) =
      blockSite4D z ![η 0, η 1, η 2, false] := by
    cases η 2 <;> (funext μ; fin_cases μ <;>
      simp [condStepSite, shiftSite4D, blockSite4D, fineOffset, boolStep])
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  have hc0 : condStepHol U (dblSite4D z) 0 (η 0) = 1 := by
    cases η 0
    · rfl
    · exact htree _ ht0
  rw [hc0, hw0]
  have hc1 : condStepHol U (blockSite4D z ![η 0, false, false, false]) 1 (η 1) = 1 := by
    cases η 1
    · rfl
    · exact htree _ (ht1 (η 0))
  rw [hc1, hw1]
  have hc2 : condStepHol U (blockSite4D z ![η 0, η 1, false, false]) 2 (η 2) = 1 := by
    cases η 2
    · rfl
    · exact htree _ (ht2 (η 0) (η 1))
  rw [hc2, hw2]
  have hc3 : condStepHol U (blockSite4D z ![η 0, η 1, η 2, false]) 3 (η 3) = 1 := by
    cases η 3
    · rfl
    · exact htree _ (ht3 (η 0) (η 1) (η 2))
  rw [hc3]
  group

private lemma shiftSite4D_blockSite4D_false_drpw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {η : Fin 4 → Bool} {ν : Fin 4} (hν : η ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z η) ν =
      blockSite4D (Nf := Nf) z (Function.update η ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, hν, boolStep]
  · simp [shiftSite4D, h, blockSite4D, fineOffset]

private lemma plaq_topLink_pairDeficit_le_drpw {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {U : Link4D Nf → G} {z : Site4D Nc} {δ_f : ℝ}
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f)
    {η : Fin 4 → Bool} {μ ν : Fin 4} (hlt : μ < ν)
    (hημ : η μ = false) (hην : η ν = false)
    {B_bot B_l B_r : ℝ}
    (hbot : pairDeficit R 1 (U (blockSite4D z η, μ)) ≤ B_bot)
    (hl : pairDeficit R 1 (U (blockSite4D z η, ν)) ≤ B_l)
    (hr : pairDeficit R 1 (U (blockSite4D z (Function.update η μ true), ν)) ≤ B_r) :
    pairDeficit R 1 (U (blockSite4D z (Function.update η ν true), μ)) ≤
      4 * B_l + 4 * δ_f + 4 * B_bot + 4 * B_r := by
  let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩)
  have hq_mem : q ∈ cellPlaqFinset (Nf := Nf) z :=
    Finset.mem_image.mpr ⟨(η, ⟨(μ, ν), hlt⟩), Finset.mem_univ _, rfl⟩
  have hq_def : pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f := hU_cell q hq_mem
  have hsh_μ := shiftSite4D_blockSite4D_false_drpw (Nf := Nf) z hημ
  have hsh_ν := shiftSite4D_blockSite4D_false_drpw (Nf := Nf) z hην
  have hid : U (blockSite4D z (Function.update η ν true), μ) =
      ((U (blockSite4D z η, ν))⁻¹ * (plaquetteHolonomy4D U q)⁻¹) *
        (U (blockSite4D z η, μ) * U (blockSite4D z (Function.update η μ true), ν)) := by
    dsimp only [q]; unfold plaquetteHolonomy4D; dsimp only
    rw [hsh_μ, hsh_ν]; group
  rw [hid]
  have h1 : (1 : G) = ((1 : G) * (1 : G)) * ((1 : G) * (1 : G)) := by group
  conv_lhs => rw [h1]
  have hm0 := pairDeficit_mul_mul_le R ((1 : G) * 1) (1 * 1)
    ((U (blockSite4D z η, ν))⁻¹ * (plaquetteHolonomy4D U q)⁻¹)
    (U (blockSite4D z η, μ) * U (blockSite4D z (Function.update η μ true), ν))
  have hm1 := pairDeficit_mul_mul_le R 1 1
    (U (blockSite4D z η, ν))⁻¹ (plaquetteHolonomy4D U q)⁻¹
  have hm2 := pairDeficit_mul_mul_le R 1 1
    (U (blockSite4D z η, μ)) (U (blockSite4D z (Function.update η μ true), ν))
  have hinv_l : pairDeficit R 1 (U (blockSite4D z η, ν))⁻¹ =
      pairDeficit R 1 (U (blockSite4D z η, ν)) := by
    have he : (1 : G) = (1 : G)⁻¹ := by group
    conv_lhs => rw [he]
    exact pairDeficit_inv R 1 _
  have hinv_q : pairDeficit R 1 (plaquetteHolonomy4D U q)⁻¹ =
      pairDeficit R 1 (plaquetteHolonomy4D U q) := by
    have he : (1 : G) = (1 : G)⁻¹ := by group
    conv_lhs => rw [he]
    exact pairDeficit_inv R 1 _
  rw [hinv_l, hinv_q] at hm1
  linarith

set_option maxHeartbeats 600000 in
-- Single-block 4-axis comb-tree domino plaquette and wire deficit induction
/-- **`DRPW3` (`intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent`).**
    Single-block deterministic domino reconstruction: for EVERY configuration `U` in unit
    intra-block comb-tree gauge (`U e = 1` on `treeLinkFinset`) and EVERY link `e : Link4D Nf`
    based in block `z = fineBlock4D hNf e.1`, if `(Vc, U) ∉ cellBadStepEvent L hNf δ_f δ_w z`
    (requiring zero condition on any neighboring block!), then `U e` is within `2666 * δ_f` of `1`
    when `e` is intra-block and within `5588 * δ_f + 4 * δ_w` of `Vc (z, e.2)` when `e` crosses
    to `shiftSite4D z e.2`. -/
theorem intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f)
    {Vc : Link4D Nc → G} {U : Link4D Nf → G}
    (htree : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1)
    {z : Site4D Nc} (hgood : (Vc, U) ∉ cellBadStepEvent L hNf δ_f δ_w z) :
    (∀ (η : Fin 4 → Bool) (μ : Fin 4), η μ = false →
      pairDeficit L.carrier.rep 1 (U (blockSite4D z η, μ)) ≤ 2666 * δ_f) ∧
    (∀ (η : Fin 4 → Bool) (μ : Fin 4), η μ = true →
      pairDeficit L.carrier.rep (Vc (z, μ)) (U (blockSite4D z η, μ)) ≤
        5588 * δ_f + 4 * δ_w) := by
  let R := L.carrier.rep
  have hcell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f := fun q hq ↦ by
    have hlt : ¬ (δ_f ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U q)) :=
      fun hbad ↦ hgood (Or.inl ⟨q, hq, hbad⟩)
    unfold pairDeficit; simp only [inv_one, one_mul]
    exact (not_le.mp hlt).le
  have hlts : ∀ μ : Fin 4,
      pairDeficit R (Vc (z, μ)) (longTwoStep U (dblSite4D z) μ) ≤ δ_w := fun μ ↦ by
    have hlt : ¬ (δ_w ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq
        ((longTwoStep U (dblSite4D z) μ)⁻¹ * Vc (z, μ))) :=
      fun hbad ↦ hgood (Or.inr ⟨μ, hbad⟩)
    rw [pairDeficit_comm]
    exact (not_le.mp hlt).le
  obtain ⟨ht0, ht1, ht2, ht3⟩ := mem_treeLinkFinset_prefix_drpw (Nf := Nf) z
  have hself0 : pairDeficit R 1 (1 : G) = 0 := by
    unfold pairDeficit; simp [charPlaq_one_dim]
  -- Axis 3: every `η 3 = false` link is in `treeLinkFinset` (`pairDeficit = 0`)
  have hμ3 : ∀ η : Fin 4 → Bool, η 3 = false →
      pairDeficit R 1 (U (blockSite4D z η, 3)) ≤ 0 := fun η h3 ↦ by
    have hη : η = ![η 0, η 1, η 2, false] := by
      funext i; fin_cases i <;> simp [h3]
    rw [hη, htree _ (ht3 (η 0) (η 1) (η 2)), hself0]
  -- Axis 2: `0` when `η 3 = false`, `≤ 4 * δ_f` when `η 3 = true`
  have hμ2 : ∀ η : Fin 4 → Bool, η 2 = false →
      pairDeficit R 1 (U (blockSite4D z η, 2)) ≤ 4 * δ_f := fun η h2 ↦ by
    by_cases h3 : η 3 = false
    · have hη : η = ![η 0, η 1, false, false] := by
        funext i; fin_cases i <;> simp [h2, h3]
      rw [hη, htree _ (ht2 (η 0) (η 1)), hself0]; positivity
    · have h3t : η 3 = true := Bool.eq_true_of_not_eq_false h3
      let η_b : Fin 4 → Bool := ![η 0, η 1, false, false]
      have hupd : Function.update η_b 3 true = η := by
        funext i; fin_cases i <;> simp [η_b, h2, h3t]
      rw [← hupd]
      have hb0 : pairDeficit R 1 (U (blockSite4D z η_b, 2)) ≤ 0 := by
        dsimp only [η_b]; rw [htree _ (ht2 (η 0) (η 1)), hself0]
      have hp := plaq_topLink_pairDeficit_le_drpw R hcell (by decide : (2 : Fin 4) < 3)
        (rfl : η_b 2 = false) (rfl : η_b 3 = false)
        hb0 (hμ3 η_b rfl) (hμ3 (Function.update η_b 2 true) rfl)
      linarith
  -- Axis 1: shift along `ν = 2` (`≤ 40 * δ_f`), then along `ν = 3` (`≤ 164 * δ_f`)
  have hμ1_f3 : ∀ b₀ b₂ : Bool,
      pairDeficit R 1 (U (blockSite4D z ![b₀, false, b₂, false], 1)) ≤ 40 * δ_f := by
    intro b₀ b₂
    cases b₂
    · rw [htree _ (ht1 b₀), hself0]; positivity
    · let η_b : Fin 4 → Bool := ![b₀, false, false, false]
      have hupd : Function.update η_b 2 true = ![b₀, false, true, false] := by
        funext i; fin_cases i <;> rfl
      rw [← hupd]
      have hb0 : pairDeficit R 1 (U (blockSite4D z η_b, 1)) ≤ 0 := by
        dsimp only [η_b]; rw [htree _ (ht1 b₀), hself0]
      have hp := plaq_topLink_pairDeficit_le_drpw R hcell (by decide : (1 : Fin 4) < 2)
        (rfl : η_b 1 = false) (rfl : η_b 2 = false)
        hb0 (hμ2 η_b rfl) (hμ2 (Function.update η_b 1 true) rfl)
      linarith
  have hμ1 : ∀ η : Fin 4 → Bool, η 1 = false →
      pairDeficit R 1 (U (blockSite4D z η, 1)) ≤ 164 * δ_f := fun η h1 ↦ by
    by_cases h3 : η 3 = false
    · have hη : η = ![η 0, false, η 2, false] := by
        funext i; fin_cases i <;> simp [h1, h3]
      rw [hη]; exact (hμ1_f3 (η 0) (η 2)).trans (by linarith)
    · have h3t : η 3 = true := Bool.eq_true_of_not_eq_false h3
      let η_b : Fin 4 → Bool := ![η 0, false, η 2, false]
      have hupd : Function.update η_b 3 true = η := by
        funext i; fin_cases i <;> simp [η_b, h1, h3t]
      rw [← hupd]
      have hp := plaq_topLink_pairDeficit_le_drpw R hcell (by decide : (1 : Fin 4) < 3)
        (rfl : η_b 1 = false) (rfl : η_b 3 = false)
        (hμ1_f3 (η 0) (η 2)) (hμ3 η_b rfl) (hμ3 (Function.update η_b 1 true) rfl)
      linarith
  -- Axis 0: shift along `ν = 1` (`≤ 324 * δ_f`), `ν = 2` (`≤ 1332 * δ_f`), `ν = 3` (`≤ 2666 * δ_f`)
  have hμ0_f23 : ∀ b₁ : Bool,
      pairDeficit R 1 (U (blockSite4D z ![false, b₁, false, false], 0)) ≤ 324 * δ_f := by
    have hzf : (![false, false, false, false] : Fin 4 → Bool) = fun _ ↦ false := by
      funext i; fin_cases i <;> rfl
    intro b₁
    cases b₁
    · rw [hzf, blockSite4D_zeroParity, htree _ ht0, hself0]; positivity
    · let η_b : Fin 4 → Bool := ![false, false, false, false]
      have hupd : Function.update η_b 1 true = ![false, true, false, false] := by
        funext i; fin_cases i <;> rfl
      have hup0 : Function.update η_b 0 true = ![true, false, false, false] := by
        funext i; fin_cases i <;> rfl
      rw [← hupd]
      have hb0 : pairDeficit R 1 (U (blockSite4D z η_b, 0)) ≤ 0 := by
        have hz0 : blockSite4D (Nf := Nf) z η_b = dblSite4D z := by
          dsimp only [η_b]; rw [hzf]; exact blockSite4D_zeroParity z
        rw [hz0, htree _ ht0, hself0]
      have hr1 :
          pairDeficit R 1 (U (blockSite4D z (Function.update η_b 0 true), 1)) ≤ 40 * δ_f := by
        rw [hup0]; exact hμ1_f3 true false
      have hp := plaq_topLink_pairDeficit_le_drpw R hcell (by decide : (0 : Fin 4) < 1)
        (rfl : η_b 0 = false) (rfl : η_b 1 = false)
        hb0 (hμ1_f3 false false) hr1
      linarith
  have hμ0_f3 : ∀ b₁ b₂ : Bool,
      pairDeficit R 1 (U (blockSite4D z ![false, b₁, b₂, false], 0)) ≤ 1332 * δ_f := by
    intro b₁ b₂
    cases b₂
    · exact (hμ0_f23 b₁).trans (by linarith)
    · let η_b : Fin 4 → Bool := ![false, b₁, false, false]
      have hupd : Function.update η_b 2 true = ![false, b₁, true, false] := by
        funext i; fin_cases i <;> rfl
      rw [← hupd]
      have hp := plaq_topLink_pairDeficit_le_drpw R hcell (by decide : (0 : Fin 4) < 2)
        (rfl : η_b 0 = false) (rfl : η_b 2 = false)
        (hμ0_f23 b₁) (hμ2 η_b rfl) (hμ2 (Function.update η_b 0 true) rfl)
      linarith
  have hμ0 : ∀ η : Fin 4 → Bool, η 0 = false →
      pairDeficit R 1 (U (blockSite4D z η, 0)) ≤ 2666 * δ_f := fun η h0 ↦ by
    by_cases h3 : η 3 = false
    · have hη : η = ![false, η 1, η 2, false] := by
        funext i; fin_cases i <;> simp [h0, h3]
      rw [hη]; exact (hμ0_f3 (η 1) (η 2)).trans (by linarith)
    · have h3t : η 3 = true := Bool.eq_true_of_not_eq_false h3
      let η_b : Fin 4 → Bool := ![false, η 1, η 2, false]
      have hupd : Function.update η_b 3 true = η := by
        funext i; fin_cases i <;> simp [η_b, h0, h3t]
      rw [← hupd]
      let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η_b, ⟨(0, 3), by decide⟩)
      have hq_mem : q ∈ cellPlaqFinset (Nf := Nf) z :=
        Finset.mem_image.mpr ⟨(η_b, ⟨(0, 3), by decide⟩), Finset.mem_univ _, rfl⟩
      have hq_def : pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f := hcell q hq_mem
      have hsh0 := shiftSite4D_blockSite4D_false_drpw (Nf := Nf) z (rfl : η_b 0 = false)
      have hsh3 := shiftSite4D_blockSite4D_false_drpw (Nf := Nf) z (rfl : η_b 3 = false)
      have hside_l : U (blockSite4D z η_b, 3) = 1 := htree _ (ht3 false (η 1) (η 2))
      have hside_r : U (blockSite4D z (Function.update η_b 0 true), 3) = 1 := by
        have heq : Function.update η_b 0 true = ![true, η 1, η 2, false] := by
          funext i; fin_cases i <;> rfl
        rw [heq]; exact htree _ (ht3 true (η 1) (η 2))
      have hid : U (blockSite4D z (Function.update η_b 3 true), 0) =
          (plaquetteHolonomy4D U q)⁻¹ * U (blockSite4D z η_b, 0) := by
        dsimp only [q]; unfold plaquetteHolonomy4D; dsimp only
        rw [hsh0, hsh3, hside_l, hside_r]; group
      rw [hid]
      have h1 : (1 : G) = (1 : G) * 1 := by group
      conv_lhs => rw [h1]
      have hm := pairDeficit_mul_mul_le R 1 1 (plaquetteHolonomy4D U q)⁻¹
        (U (blockSite4D z η_b, 0))
      have hinv_q : pairDeficit R 1 (plaquetteHolonomy4D U q)⁻¹ =
          pairDeficit R 1 (plaquetteHolonomy4D U q) := by
        have he : (1 : G) = (1 : G)⁻¹ := by group
        conv_lhs => rw [he]
        exact pairDeficit_inv R 1 _
      rw [hinv_q] at hm
      have hb := hμ0_f3 (η 1) (η 2)
      linarith
  have hintra : ∀ (η : Fin 4 → Bool) (μ : Fin 4), η μ = false →
      pairDeficit R 1 (U (blockSite4D z η, μ)) ≤ 2666 * δ_f := by
    intro η μ hμ
    fin_cases μ
    · exact hμ0 η hμ
    · exact (hμ1 η hμ).trans (by linarith)
    · exact (hμ2 η hμ).trans (by linarith)
    · exact (hμ3 η hμ).trans (by linarith)
  refine ⟨hintra, fun η μ hμt ↦ ?_⟩
  let η₀ := Function.update η μ false
  have hη₀_mem : η₀ ∈ faceOffsets4D μ := by
    simp [faceOffsets4D, η₀]
  have hη_eq : Function.update η₀ μ true = η := by
    funext ρ; by_cases h : ρ = μ
    · subst h; simp [η₀, hμt]
    · simp [η₀, h]
  have hstap_eq : stapledPathHolonomy U (z, μ) η₀ 1 =
      U (blockSite4D z η₀, μ) * U (blockSite4D z η, μ) := by
    unfold stapledPathHolonomy
    rw [fwdTransPath_id_eq_one_of_unitTree_drpw htree z η₀,
      fwdTransPath_id_eq_one_of_unitTree_drpw htree (shiftSite4D z μ) η₀]
    unfold longTwoStep
    rw [shiftSite4D_blockSite4D_false_drpw z (by simp [η₀] : η₀ μ = false), hη_eq]
    group
  have hcorner : pairDeficit R (stapledPathHolonomy U (z, μ) η₀ 1)
      (longTwoStep U (dblSite4D z) μ) ≤ 64 * δ_f :=
    stapledPathHolonomy_cellLocal_corner_deficit_le R hNf hδf (z, μ)
      (fun q hq ↦ by simpa only [pairDeficit, inv_one, one_mul] using hcell q hq) hη₀_mem 1
  have hstap_vc : pairDeficit R (Vc (z, μ)) (stapledPathHolonomy U (z, μ) η₀ 1) ≤
      2 * δ_w + 128 * δ_f := by
    have htri := pairDeficit_triangle R (Vc (z, μ)) (longTwoStep U (dblSite4D z) μ)
      (stapledPathHolonomy U (z, μ) η₀ 1)
    rw [pairDeficit_comm R (longTwoStep U (dblSite4D z) μ)] at htri
    linarith [hlts μ]
  have hid_e : U (blockSite4D z η, μ) =
      (U (blockSite4D z η₀, μ))⁻¹ * stapledPathHolonomy U (z, μ) η₀ 1 := by
    rw [hstap_eq]; group
  have hvc_1 : Vc (z, μ) = (1 : G) * Vc (z, μ) := (one_mul _).symm
  rw [hid_e]
  conv_lhs => rw [hvc_1]
  have hm := pairDeficit_mul_mul_le R 1 (Vc (z, μ))
    (U (blockSite4D z η₀, μ))⁻¹ (stapledPathHolonomy U (z, μ) η₀ 1)
  have hinv0 : pairDeficit R 1 (U (blockSite4D z η₀, μ))⁻¹ =
      pairDeficit R 1 (U (blockSite4D z η₀, μ)) := by
    have he : (1 : G) = (1 : G)⁻¹ := by group
    conv_lhs => rw [he]
    exact pairDeficit_inv R 1 _
  rw [hinv0] at hm
  have hint0 := hintra η₀ μ (by simp [η₀])
  linarith

/-- **`DRPW3` (`pocketPerLinkMeanDistanceAtSize_of_singleCellBad_restDensity`).**
    Deterministic-to-probabilistic reduction of Root 957's `PocketPerLinkMeanDistanceAtSizeHyp`:
    for any unit-tree-gauge configuration `U` (`U t = 1` on `treeLinkFinset`) and non-tree slice
    `S` (`∀ t ∈ treeLinkFinset, ¬ S t`) containing all non-tree links read by size-`k` pockets
    meeting `Ω_seed`, if for every size-`k` pocket `P` meeting `Ω_seed` there is a unit-tree-gauge
    reference `U_sm` with `touchCost ≤ t₀ * |P|`, `(Vc, U_sm) ∉ cellBadStepEvent L hNf δ_sm δ_w_sm
    (fineBlock4D hNf e.1)` on collar links `e` read by `P`, `2 * (5588 * δ_sm + 4 * δ_w_sm) +
    2 * (5588 * δ_f0 + 4 * δ_w0) ≤ η / 2`, and the single-cell `(δ_f0, δ_w0)`-bad probability
    under `restDensity` at each undeleted source block `z₁ ∉ P` read by `P` is at most
    `η / (4 * d)`, then `PocketPerLinkMeanDistanceAtSizeHyp` holds at `η`. -/
theorem pocketPerLinkMeanDistanceAtSize_of_singleCellBad_restDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS_nt : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), ¬ S t)
    (Vc : Link4D Nc → G) {U : Link4D Nf → G}
    (hU_tree : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (k : ℕ)
    (hS_read : ∀ P : Finset (Site4D Nc),
      IsStepConnected4D K P → P.card = k → (P ∩ Ω_seed).Nonempty →
      ∀ e : Link4D Nf, readByRegion hNf P e →
        e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) → S e)
    {t₀ η δ_sm δ_w_sm δ_f0 δ_w0 : ℝ}
    (hη : 0 ≤ η) (hδsm : 0 ≤ δ_sm) (hδw_sm : 0 ≤ δ_w_sm)
    (hδf0 : 0 ≤ δ_f0) (hδw0 : 0 ≤ δ_w0)
    (hsum_eta : 2 * (5588 * δ_sm + 4 * δ_w_sm) + 2 * (5588 * δ_f0 + 4 * δ_w0) ≤ η / 2)
    (href_and_bad : ∀ P : Finset (Site4D Nc),
      IsStepConnected4D K P → P.card = k → (P ∩ Ω_seed).Nonempty →
      ∃ U_sm : Link4D Nf → G,
        (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U_sm t = 1) ∧
        touchCost L.carrier.rep hNf a β P Vc U_sm ≤ t₀ * (P.card : ℝ) ∧
        (∀ e : Link4D Nf, readByRegion hNf P e → fineBlock4D hNf e.1 ∉ P →
          (Vc, U_sm) ∉ cellBadStepEvent L hNf δ_sm δ_w_sm (fineBlock4D hNf e.1) ∧
          ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y *
              ({y' : {e' : Subtype S // ¬ touchHole hNf P S e'} → G |
                (Vc, touchPatch hNf P S U (holeRestriction hNf P S U_sm, y')) ∈
                  cellBadStepEvent L hNf δ_f0 δ_w0 (fineBlock4D hNf e.1)}).indicator
                (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ : {e' : Subtype S // ¬ touchHole hNf P S e'} ↦ probHaar G) ≤
          (η / (4 * (L.repDim : ℝ))) *
            ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
              ∂(Measure.pi fun _ : {e' : Subtype S // ¬ touchHole hNf P S e'} ↦ probHaar G))) :
    PocketPerLinkMeanDistanceAtSizeHyp L hNf a β S Vc U K Ω_seed k t₀ η := by
  intro P hPc hPcard hPm
  obtain ⟨U_sm, hsm_tree, htc, hcell_P⟩ := href_and_bad P hPc hPcard hPm
  refine ⟨U_sm, htc, fun e he_read ↦ ?_⟩
  set μ_rest := Measure.pi fun _ : {e' : Subtype S // ¬ touchHole hNf P S e'} ↦ probHaar G
  set ρ := restDensity G L.carrier.rep hNf a β P S Vc U
  have hρ_c : Continuous ρ := continuous_restDensity G L.carrier.rep hNf a β P S Vc U
  have hρ_nn : ∀ y, 0 ≤ ρ y :=
    fun y ↦ (restDensity_pos G L.carrier.rep hNf a β P S Vc U y).le
  have hpatch_tree : ∀ (y : {e' : Subtype S // ¬ touchHole hNf P S e'} → G)
      (t : Link4D Nf), t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) t = 1 := by
    intro y t ht
    unfold touchPatch
    have hnotS : ¬ S t := hS_nt t ht
    simp [patchLinks, hnotS, hU_tree t ht]
  by_cases hz1_in : fineBlock4D hNf e.1 ∈ P
  · by_cases hSe : S e
    · have htouch : touchHole hNf P S ⟨e, hSe⟩ := Or.inl hz1_in
      have hzero : ∀ y, pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e) = 0 := fun y ↦ by
        have hp : touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e = U_sm e := by
          unfold touchPatch
          rw [patchLinks_of_pos S _ U hSe, glueSplit_of_pos (touchHole hNf P S) _ htouch]
          rfl
        rw [hp, pairDeficit_self]
      have h0 : (fun y ↦ ρ y * pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e)) = fun _ ↦ 0 :=
        funext fun y ↦ by rw [hzero y, mul_zero]
      rw [h0, integral_zero]
      exact mul_nonneg hη (integral_nonneg hρ_nn)
    · have htr : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
        Classical.byContradiction fun hnt ↦ hSe (hS_read P hPc hPcard hPm e he_read hnt)
      have hzero : ∀ y, pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e) = 0 := fun y ↦ by
        rw [hpatch_tree y e htr, hsm_tree e htr, pairDeficit_self]
      have h0 : (fun y ↦ ρ y * pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e)) = fun _ ↦ 0 :=
        funext fun y ↦ by rw [hzero y, mul_zero]
      rw [h0, integral_zero]
      exact mul_nonneg hη (integral_nonneg hρ_nn)
  · obtain ⟨hsm_good, hbad_int⟩ := hcell_P e he_read hz1_in
    set z₁ := fineBlock4D hNf e.1
    let η_off : Fin 4 → Bool := ((blockSiteEquiv hNf).symm e.1).2
    have he_eq : e = (blockSite4D z₁ η_off, e.2) := by
      have h1 : blockSite4D ((blockSiteEquiv hNf).symm e.1).1 η_off = e.1 :=
        (blockSiteEquiv hNf).apply_symm_apply e.1
      have h2 : z₁ = ((blockSiteEquiv hNf).symm e.1).1 := by
        dsimp only [z₁]
        conv_lhs => rw [← h1]
        exact fineBlock4D_blockSite4D hNf _ η_off
      ext <;> simp [h2, h1]
    set B_bad : Set ({e' : Subtype S // ¬ touchHole hNf P S e'} → G) :=
      {y' | (Vc, touchPatch hNf P S U (holeRestriction hNf P S U_sm, y')) ∈
        cellBadStepEvent L hNf δ_f0 δ_w0 z₁}
    have hB_meas : MeasurableSet B_bad :=
      ((continuous_touchPatch hNf P S U).comp
        (continuous_const.prodMk continuous_id)).measurable
          (measurableSet_badCellSection L hNf δ_f0 δ_w0 Vc z₁)
    have hpt : ∀ y,
        pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e) ≤
        (η / 2 : ℝ) + (2 * (L.repDim : ℝ)) * B_bad.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ B_bad
      · rw [Set.indicator_of_mem hy, mul_one]
        have hbd : pairDeficit L.carrier.rep (U_sm e)
            (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e) ≤
            2 * (L.repDim : ℝ) := by
          unfold pairDeficit
          have habs := (abs_le.mp (abs_charPlaq_le_dim G L.carrier.rep
            ((U_sm e)⁻¹ * touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e))).1
          linarith
        linarith
      · rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
        have hsm_rec := intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent
          L hNf hδsm hsm_tree hsm_good
        have hy_rec := intraBlock_and_interface_pairDeficit_le_of_not_cellBadStepEvent
          L hNf hδf0 (hpatch_tree y) hy
        rw [he_eq]
        cases hpar : η_off e.2
        · have h1 := hsm_rec.1 η_off e.2 hpar
          have h2 := hy_rec.1 η_off e.2 hpar
          have htri := pairDeficit_triangle L.carrier.rep (U_sm (blockSite4D z₁ η_off, e.2))
            1 (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) (blockSite4D z₁ η_off, e.2))
          rw [pairDeficit_comm L.carrier.rep _ 1] at htri
          linarith [hδsm, hδw_sm, hδf0, hδw0, hsum_eta]
        · have h1 := hsm_rec.2 η_off e.2 hpar
          have h2 := hy_rec.2 η_off e.2 hpar
          have htri := pairDeficit_triangle L.carrier.rep (U_sm (blockSite4D z₁ η_off, e.2))
            (Vc (z₁, e.2))
            (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) (blockSite4D z₁ η_off, e.2))
          rw [pairDeficit_comm L.carrier.rep _ (Vc (z₁, e.2))] at htri
          linarith [hsum_eta]
    have href_c : Continuous fun y : {e' : Subtype S // ¬ touchHole hNf P S e'} → G ↦
        pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e) :=
      continuous_refLinkDeficit G L.carrier.rep hNf P S U U_sm e
    have hint_lhs : Integrable (fun y ↦ ρ y * pairDeficit L.carrier.rep (U_sm e)
        (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e)) μ_rest :=
      drpw_integrable_of_continuous_compact (hρ_c.mul href_c)
    have hint_ρ : Integrable ρ μ_rest := drpw_integrable_of_continuous_compact hρ_c
    have hB_eq : (fun y ↦ ρ y * B_bad.indicator (fun _ ↦ (1 : ℝ)) y) =
        B_bad.indicator (fun y ↦ ρ y * (1 : ℝ)) := by
      funext y
      by_cases hy : y ∈ B_bad
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    have hint_ind : Integrable (fun y ↦ ρ y * B_bad.indicator (fun _ ↦ (1 : ℝ)) y) μ_rest :=
      hB_eq ▸ (drpw_integrable_of_continuous_compact (hρ_c.mul continuous_const)).indicator hB_meas
    have hmono : ∫ y, ρ y * pairDeficit L.carrier.rep (U_sm e)
          (touchPatch hNf P S U (holeRestriction hNf P S U_sm, y) e) ∂μ_rest ≤
        ∫ y, ((η / 2 : ℝ) * ρ y +
          (2 * (L.repDim : ℝ)) * (ρ y * B_bad.indicator (fun _ ↦ (1 : ℝ)) y)) ∂μ_rest := by
      refine integral_mono hint_lhs ((hint_ρ.const_mul (η / 2)).add
        (hint_ind.const_mul (2 * (L.repDim : ℝ)))) fun y ↦ ?_
      have hm := mul_le_mul_of_nonneg_left (hpt y) (hρ_nn y)
      linarith
    rw [integral_add (hint_ρ.const_mul (η / 2)) (hint_ind.const_mul (2 * (L.repDim : ℝ))),
      integral_const_mul, integral_const_mul] at hmono
    have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
    have hmul_bad :=
      mul_le_mul_of_nonneg_left hbad_int (by positivity : (0 : ℝ) ≤ 2 * (L.repDim : ℝ))
    have hsimp : (2 * (L.repDim : ℝ)) * ((η / (4 * (L.repDim : ℝ))) * ∫ y, ρ y ∂μ_rest) =
        (η / 2 : ℝ) * ∫ y, ρ y ∂μ_rest := by
      field_simp [hd_pos.ne']; ring
    rw [hsimp] at hmul_bad
    linarith

end

end Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
