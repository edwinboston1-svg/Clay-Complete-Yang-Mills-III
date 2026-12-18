/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
import Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

/-!
# Local-Cell Connected-Covariance Cancellation of Tilt Curvature, L-Uniform Exponential
# Covariance-Decay Transfer, and Zero-Tilt Wilson Slope Decomposition

Backed by deterministic C micro-PoC poc9_tilt_curvature_cov_decay_and_slope0.c and staked prior to
authoring in STAKES.md Section 8, introducing zero new hypothesis wrappers:

1. **Canonical coarse-cell remainder decomposition and bilinear connected-covariance cancellation**:
   `cellPrefixConfig`, `canonicalCellObs`, `canonicalCellObs_sum_eq_and_continuous`,
   `expVar_const_add_finsetSum_eq_double_sum_expCov`,
   `remHalf_and_remFull_canonicalCell_expVar_decomp`, and
   `bilinear_shiftInvariant_bulk_cov_cancellation`.
2. **Global L-uniform exponential-times-polynomial envelope and covariance-decay transfer**:
   `torusAxisDist`, `torusSiteDist4D`, `oddSeamBlocks4D`, `card_oddSeamBlocks4D_le`,
   `one_sub_pow_mul_nat_pow_mul_geom_le`, `abs_tiltCurvature_le_inv_sq_of_cov_decay`, and
   `scoreboard_hstep_and_window_of_cov_decay_and_slope0`.
3. **Exact t = 0 wilsonBoltzmann4D decomposition of tiltSlope binding Root 936 and Root 942**:
   `hasDerivAt_polymerRem_fineCoupling`,
   `polymerRem_shift_eq_sameCoupling_add_plaqSum_add_condFluctIntegral`,
   `tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress`, and
   `defectSlope_eq_neg_twPlaqDeficit_and_canonicalFineField_four_mul`.
GRADE AT ENTRY (2026-12-08, the desk; root 962; the text read has the digest
244363806 73611).

WHAT IT BINDS. The tilted weights of one stapled step on the half box and the full box (the
Wilson action at b plus t times the remainders remHalf and remFull), their tilted variances
expVar and covariances expCov, the tilt slope tiltSlope and its derivative (root 955's
curvature, twice the variance of remHalf minus the variance of remFull), the remainder
polymerRem of the block step and the conditional fluctuation mean condFluctExpect, Wilson's
expectation ymExpect4D on the two boxes, the slope of the swap defect defectSlope, the
twisted plaquette deficit of root 942 and the canonical fine field of root 936, the step
statement StapledStepBoundAtCold, root 945's CompactWindowColdGainHyp, UnboundedCold and the
step row of the scoreboard.

WHAT IT PROVES.
(1) cellPrefixConfig, canonicalCellObs, canonicalCellObs_sum_eq_and_continuous,
    expVar_const_add_finsetSum_eq_double_sum_expCov,
    remHalf_and_remFull_canonicalCell_expVar_decomp,
    bilinear_shiftInvariant_bulk_cov_cancellation: THE CURVATURE AS A DIFFERENCE OF SUMS OF
    COVARIANCES OF CELL TERMS. Every continuous function of the coarse field is its value at
    the identity field plus a sum over the sites of continuous cell terms (a telescope along
    an enumeration of the sites). The variance of a constant plus a finite sum is the double
    sum of the covariances. So the curvature is twice the double sum of the covariances of
    the cell terms of remHalf minus the double sum for remFull. FROM a splitting of each pair
    covariance into a function of the displacement plus a residue: the curvature is
    16 L^4 times (the sum over a common window of the differences of the two displacement
    profiles, plus the two sums outside the window) plus the two sums of the residues; a
    profile common to the two boxes on the window cancels.
(2) torusAxisDist, torusSiteDist4D, oddSeamBlocks4D, card_oddSeamBlocks4D_le,
    one_sub_pow_mul_nat_pow_mul_geom_le, abs_tiltCurvature_le_inv_sq_of_cov_decay,
    scoreboard_hstep_and_window_of_cov_decay_and_slope0: THE CURVATURE FROM A DECAY OF THE
    COVARIANCES, AND THE STEP ROW FROM IT. The blocks that meet the twist seam number at most
    N2 N3 + N1 N3 + N1 N2. For p > 0 and rho in [0, 1]: (1 - rho)^p L^p rho^L <= p^p at every
    L. FROM hdecomp (cell decompositions of the two remainders whose pair covariances split
    as above, with the two profiles within (C_cov / b^2) rho^L of each other on a window, at
    most (C_cov / b^2) rho^L outside it, and residues supported on pairs of seam blocks and
    at most (C_seam / b^2) rho^L, 0 <= rho < 1): the absolute value of the curvature is at
    most C_curv / b^2 with C_curv = (512 * 8^8 / (1 - rho)^8) C_cov +
    (432 * 4^4 / (1 - rho)^4) C_seam, free of L and of the tilt. FROM a cold dial value
    b0 > 0 with C_curv / b0^2 <= 1/2400 and hwin (for every B a step delta > 0 such that at
    every b of [b0, B] and every box whose swap defect at b is at most 17/1600 there are
    b' >= b + delta and a with the tilt slope at tilt 0 at most 1/2400 and the curvature at
    most C_curv / b^2 on [0, 1]): UnboundedCold, CompactWindowColdGainHyp from b0 to every
    beta_uv, and the step row of the scoreboard.
(3) hasDerivAt_polymerRem_fineCoupling,
    polymerRem_shift_eq_sameCoupling_add_plaqSum_add_condFluctIntegral,
    tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress,
    defectSlope_eq_neg_twPlaqDeficit_and_canonicalFineField_four_mul: THE TILT SLOPE AT TILT
    0 AS THREE TERMS UNDER WILSON'S WEIGHT. The derivative of the remainder of the block step
    in the fine coupling is the conditional fluctuation mean of the plaquette sum. So the
    remainder at the fine coupling b + delta is the remainder at b, plus delta times the
    plaquette sum of the coarse field, plus the integral over [b, b + delta] of the
    conditional fluctuation mean of the plaquette sum minus the plaquette sum; and the tilt
    slope at tilt 0 from b to b + delta is the tilt slope at tilt 0 from b to b, plus delta
    times the slope of the swap defect at b, plus twice the mean on the half box minus the
    mean on the full box, under Wilson's weight at b, of that integral. The slope of the swap
    defect is minus (twice the mean of the twisted plaquette deficit at the trivial twist on
    the half box minus its mean on the full box), and the same combination for the odd-seam
    twist on the canonical fine field is -4 times the slope of the swap defect.

HOW IT MEETS THE OTHER ROOTS. It works on S1 and S2 (the step row). Root 955 gave the step
with positive slack FROM one mean at tilt 0 and a bound of the curvature; (1) and (2) say
what the bound of the curvature asks: the terms of the order of the volume cancel between the
two boxes, and what stays is the mismatch of the covariances of far cells (the wrap of the
torus) and the pairs of cells on the seam, each asked to fall like rho^L. (3) writes the
other input, the slope at tilt 0, as the same-coupling slope, delta times the slope of the
swap defect, and a mean of the fine fluctuation: every term is a mean under Wilson's weight
at b. Against the count (root 961): hstep is reached FROM hwin and a cold dial value b0 with
C_curv / b0^2 <= 1/2400; S1 and S2 are traded for these and none of the hypotheses of root
961 is removed. The cold dial value b0 above sqrt(2400 C_curv) is the inequality of S2 at
another threshold.

ITS STRENGTH. (1), the first five statements of (2) and (3) have no hypothesis beyond the
ones they name; (3) and the decomposition of the curvature bind Wilson's weight and the
tilted weights. The bound of the curvature takes hdecomp, and the last statement of (2)
takes hwin and the cold dial value b0; no statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1), (2) up to the bound of the curvature, and (3): every compact
second countable Hausdorff group with a continuous plaquette function, every a, beta, b,
every box side and every tilt. The last statement of (2): every compact connected simple Lie
group, every base side M > 0.

THE CONTROL WORKS: the false claim (4^4 < (1 - 1/2)^4 4^4 (1/2)^4, against the bound
(1 - rho)^p L^p rho^L <= p^p at p = 4, rho = 1/2, L = 4) is rejected with a type mismatch at
the claim, LEAN_RC=1. Every one of the seventeen names of the module's header is a
declaration of the module; its probe has fourteen axiom statements, every one inside the
standard three.
-/

set_option autoImplicit false

namespace Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D

noncomputable section

local instance instNeZeroTwoMulTCCC (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1. Canonical coarse-cell decomposition and bilinear covariance cancellation -/

/-- Prefix configuration keeping link values at sites of index `< k` under `Fintype.equivFin` and
    setting links at sites of index `>= k` to `1`. -/
def cellPrefixConfig {G : Type*} [One G] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (k : ℕ) (V : Link4D N → G) : Link4D N → G :=
  fun e ↦ if (Fintype.equivFin (Site4D N) e.1).1 < k then V e else 1

/-- Canonical single-cell telescoping increment of a coarse functional `R` at `x : Site4D N`. -/
def canonicalCellObs {G : Type*} [One G] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (R : (Link4D N → G) → ℝ) (x : Site4D N) (V : Link4D N → G) : ℝ :=
  let idx := (Fintype.equivFin (Site4D N) x).1
  R (cellPrefixConfig N (idx + 1) V) - R (cellPrefixConfig N idx V)

/-- Every continuous coarse functional `R : (Link4D N -> G) -> R` decomposes identically as
    `R V = R 1 + sum_{x : Site4D N} canonicalCellObs N R x V` with continuous cell summands. -/
theorem canonicalCellObs_sum_eq_and_continuous
    {G : Type*} [One G] [TopologicalSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {R : (Link4D N → G) → ℝ} (hR : Continuous R) :
    (∀ V : Link4D N → G, R V = R 1 + ∑ x : Site4D N, canonicalCellObs N R x V) ∧
    (∀ x : Site4D N, Continuous (canonicalCellObs N R x)) := by
  have hpref_cont : ∀ k : ℕ, Continuous (cellPrefixConfig (G := G) N k) := by
    intro k
    refine continuous_pi fun e ↦ ?_
    unfold cellPrefixConfig
    by_cases hk : (Fintype.equivFin (Site4D N) e.1).1 < k
    · simp only [hk, ↓reduceIte]; exact continuous_apply e
    · simp only [hk, ↓reduceIte]; exact continuous_const
  refine ⟨fun V ↦ ?_, fun x ↦ ?_⟩
  · let eQv := (Fintype.equivFin (Site4D N)).symm
    have hreindex : (∑ x : Site4D N, canonicalCellObs N R x V) =
        ∑ i : Fin (Fintype.card (Site4D N)),
          (R (cellPrefixConfig N (i.1 + 1) V) - R (cellPrefixConfig N i.1 V)) := by
      rw [← Equiv.sum_comp eQv (fun x ↦ canonicalCellObs N R x V)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold canonicalCellObs
      dsimp only [eQv]
      rw [Equiv.apply_symm_apply]
    rw [hreindex, Fin.sum_univ_eq_sum_range
      (fun k ↦ R (cellPrefixConfig N (k + 1) V) - R (cellPrefixConfig N k V)),
      Finset.sum_range_sub (fun k ↦ R (cellPrefixConfig N k V))]
    have htop : cellPrefixConfig N (Fintype.card (Site4D N)) V = V := by
      funext e
      unfold cellPrefixConfig
      have hlt : (Fintype.equivFin (Site4D N) e.1).1 < Fintype.card (Site4D N) :=
        (Fintype.equivFin (Site4D N) e.1).2
      simp only [hlt, ↓reduceIte]
    have hbot : cellPrefixConfig N 0 V = 1 := by
      funext e
      unfold cellPrefixConfig
      have hnot : ¬ (Fintype.equivFin (Site4D N) e.1).1 < 0 := Nat.not_lt_zero _
      simp only [hnot, ↓reduceIte]
      rfl
    rw [htop, hbot]
    ring
  · unfold canonicalCellObs
    exact (hR.comp (hpref_cont _)).sub (hR.comp (hpref_cont _))

private lemma expMean_add_fl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S : (Link4D N → G) → ℝ} (A B : (Link4D N → G) → ℝ)
    (hS : Continuous S) (hA : Continuous A) (hB : Continuous B) :
    expMean G S (fun V ↦ A V + B V) = expMean G S A + expMean G S B := by
  unfold expMean
  have hExp : Continuous fun V : Link4D N → G ↦ Real.exp (S V) := Real.continuous_exp.comp hS
  have hiA : Integrable (fun V : Link4D N → G ↦ Real.exp (S V) * A V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (F := fun V ↦ Real.exp (S V) * A V) (hExp.mul hA)
  have hiB : Integrable (fun V : Link4D N → G ↦ Real.exp (S V) * B V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (F := fun V ↦ Real.exp (S V) * B V) (hExp.mul hB)
  have heq : (fun V : Link4D N → G ↦ Real.exp (S V) * (A V + B V)) =
      fun V ↦ Real.exp (S V) * A V + Real.exp (S V) * B V :=
    funext fun V ↦ mul_add _ _ _
  rw [heq, integral_add hiA hiB, add_div]

private lemma expMean_finsetSum_fl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {ι : Type*} (I : Finset ι) {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    (f : ι → (Link4D N → G) → ℝ) (hf : ∀ i ∈ I, Continuous (f i)) :
    expMean G S (fun V ↦ ∑ i ∈ I, f i V) = ∑ i ∈ I, expMean G S (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact expMean_const G hS 0
  | @insert a J ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a J)
    have hfJ : ∀ i ∈ J, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsumJ : Continuous (fun V : Link4D N → G ↦ ∑ i ∈ J, f i V) :=
      continuous_finsetSum J hfJ
    have heq : (fun V : Link4D N → G ↦ ∑ i ∈ insert a J, f i V) =
        fun V ↦ f a V + ∑ i ∈ J, f i V :=
      funext fun V ↦ Finset.sum_insert ha
    rw [heq, expMean_add_fl (f a) (fun V ↦ ∑ i ∈ J, f i V) hS hfa hsumJ, ih hfJ,
      Finset.sum_insert ha]

/-- Exact bilinear connected-covariance expansion (`poc9` Bed 9A KAT): for any constant `c0` and
    finite family of continuous cell observables `r_i`, `expVar G S (c0 + sum_i r_i)` equals the
    double sum `sum_{i, j} expCov G S (r_i) (r_j)` (`c0` drops out identically). -/
theorem expVar_const_add_finsetSum_eq_double_sum_expCov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {ι : Type*} (I : Finset ι) {S : (Link4D N → G) → ℝ} (hS : Continuous S)
    (c₀ : ℝ) {r : ι → (Link4D N → G) → ℝ} (hr : ∀ i ∈ I, Continuous (r i)) :
    expVar G S (fun V ↦ c₀ + ∑ i ∈ I, r i V) =
      ∑ i ∈ I, ∑ j ∈ I, expCov G S (r i) (r j) := by
  have hsum_cont : Continuous (fun V : Link4D N → G ↦ ∑ i ∈ I, r i V) :=
    continuous_finsetSum I hr
  unfold expVar expCov
  have hm_tot : expMean G S (fun V ↦ c₀ + ∑ i ∈ I, r i V) =
      c₀ + ∑ i ∈ I, expMean G S (r i) := by
    rw [expMean_add_fl (fun _ ↦ c₀) (fun V ↦ ∑ i ∈ I, r i V) hS continuous_const hsum_cont,
      expMean_const G hS c₀, expMean_finsetSum_fl I hS r hr]
  have hprod_eq : (fun V : Link4D N → G ↦ (c₀ + ∑ i ∈ I, r i V) * (c₀ + ∑ j ∈ I, r j V)) =
      fun V ↦ (c₀ * c₀ + (c₀ * ∑ i ∈ I, r i V + c₀ * ∑ j ∈ I, r j V)) +
        ∑ i ∈ I, ∑ j ∈ I, r i V * r j V := by
    funext V
    calc (c₀ + ∑ i ∈ I, r i V) * (c₀ + ∑ j ∈ I, r j V)
        = (c₀ * c₀ + (c₀ * ∑ i ∈ I, r i V + c₀ * ∑ j ∈ I, r j V)) +
            (∑ i ∈ I, r i V) * (∑ j ∈ I, r j V) := by ring
      _ = (c₀ * c₀ + (c₀ * ∑ i ∈ I, r i V + c₀ * ∑ j ∈ I, r j V)) +
            ∑ i ∈ I, ∑ j ∈ I, r i V * r j V := by rw [Finset.sum_mul_sum]
  have hcmul : Continuous (fun V : Link4D N → G ↦ c₀ * ∑ i ∈ I, r i V) :=
    continuous_const.mul hsum_cont
  have hdbl_cont : Continuous (fun V : Link4D N → G ↦ ∑ i ∈ I, ∑ j ∈ I, r i V * r j V) :=
    continuous_finsetSum I fun i hi ↦
      continuous_finsetSum I fun j hj ↦ (hr i hi).mul (hr j hj)
  have hm_cmul : expMean G S (fun V ↦ c₀ * ∑ i ∈ I, r i V) =
      c₀ * ∑ i ∈ I, expMean G S (r i) := by
    have heq : (fun V : Link4D N → G ↦ c₀ * ∑ i ∈ I, r i V) =
        fun V ↦ ∑ i ∈ I, (c₀ * r i V) := funext fun V ↦ Finset.mul_sum _ _ _
    rw [heq, expMean_finsetSum_fl I hS (fun i V ↦ c₀ * r i V)
      (fun i hi ↦ continuous_const.mul (hr i hi)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold expMean
    have hmul : (fun V : Link4D N → G ↦ Real.exp (S V) * (c₀ * r i V)) =
        fun V ↦ c₀ * (Real.exp (S V) * r i V) := funext fun V ↦ by ring
    rw [hmul, integral_const_mul, mul_div_assoc]
  rw [hprod_eq,
    expMean_add_fl (fun V ↦ c₀ * c₀ + (c₀ * ∑ i ∈ I, r i V + c₀ * ∑ j ∈ I, r j V))
      (fun V ↦ ∑ i ∈ I, ∑ j ∈ I, r i V * r j V)
      hS (continuous_const.add (hcmul.add hcmul)) hdbl_cont,
    expMean_add_fl (fun _ ↦ c₀ * c₀)
      (fun V ↦ c₀ * ∑ i ∈ I, r i V + c₀ * ∑ j ∈ I, r j V)
      hS continuous_const (hcmul.add hcmul),
    expMean_add_fl (fun V ↦ c₀ * ∑ i ∈ I, r i V) (fun V ↦ c₀ * ∑ j ∈ I, r j V)
      hS hcmul hcmul,
    expMean_const G hS (c₀ * c₀), hm_cmul, hm_tot,
    expMean_finsetSum_fl I hS (fun i V ↦ ∑ j ∈ I, r i V * r j V) (fun i hi ↦
      continuous_finsetSum I fun j hj ↦ (hr i hi).mul (hr j hj))]
  have hdbl_mean : (∑ i ∈ I, expMean G S (fun V ↦ ∑ j ∈ I, r i V * r j V)) =
      ∑ i ∈ I, ∑ j ∈ I, expMean G S (fun V ↦ r i V * r j V) :=
    Finset.sum_congr rfl fun i hi ↦
      expMean_finsetSum_fl I hS (fun j V ↦ r i V * r j V) fun j hj ↦ (hr i hi).mul (hr j hj)
  rw [hdbl_mean]
  have hsub_sum : (∑ i ∈ I, ∑ j ∈ I,
        (expMean G S (fun V ↦ r i V * r j V) - expMean G S (r i) * expMean G S (r j))) =
      (∑ i ∈ I, ∑ j ∈ I, expMean G S (fun V ↦ r i V * r j V)) -
        (∑ i ∈ I, expMean G S (r i)) * (∑ j ∈ I, expMean G S (r j)) := by
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_mul_sum]
  linarith

/-- Decomposes `2 * expVar_t(remHalf) - expVar_t(remFull)` (`tiltCurvature`) into the exact
    difference of coarse cell-pair connected-covariance sums over `Site4D (boxHalf4D L)` and
    `Site4D (boxFull4D L)`. -/
theorem remHalf_and_remFull_canonicalCell_expVar_decomp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ) [NeZero L] (t : ℝ) :
    let Sh := fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V + t * remHalf G s a β b L V
    let Sf := fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W + t * remFull G s a β b L W
    let rh := canonicalCellObs (boxHalf4D L) (remHalf G s a β b L)
    let rf := canonicalCellObs (boxFull4D L) (remFull G s a β b L)
    2 * expVar G Sh (remHalf G s a β b L) - expVar G Sf (remFull G s a β b L) =
      2 * (∑ x₁ : Site4D (boxHalf4D L), ∑ x₂ : Site4D (boxHalf4D L),
            expCov G Sh (rh x₁) (rh x₂)) -
        (∑ y₁ : Site4D (boxFull4D L), ∑ y₂ : Site4D (boxFull4D L),
          expCov G Sf (rf y₁) (rf y₂)) := by
  intro Sh Sf rh rf
  have hRh : Continuous (remHalf G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
  have hRf : Continuous (remFull G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
  have hSh : Continuous Sh := (continuous_wilsonAction4D_tilt G hs b).add (continuous_const.mul hRh)
  have hSf : Continuous Sf := (continuous_wilsonAction4D_tilt G hs b).add (continuous_const.mul hRf)
  obtain ⟨heq_h, hcont_h⟩ := canonicalCellObs_sum_eq_and_continuous (boxHalf4D L) hRh
  obtain ⟨heq_f, hcont_f⟩ := canonicalCellObs_sum_eq_and_continuous (boxFull4D L) hRf
  have hfun_h : remHalf G s a β b L = fun V ↦ remHalf G s a β b L 1 + ∑ x, rh x V :=
    funext heq_h
  have hfun_f : remFull G s a β b L = fun W ↦ remFull G s a β b L 1 + ∑ y, rf y W :=
    funext heq_f
  have hv_h : expVar G Sh (remHalf G s a β b L) =
      ∑ x₁ : Site4D (boxHalf4D L), ∑ x₂ : Site4D (boxHalf4D L), expCov G Sh (rh x₁) (rh x₂) := by
    conv_lhs => rw [hfun_h]
    exact expVar_const_add_finsetSum_eq_double_sum_expCov Finset.univ hSh _ fun x _ ↦ hcont_h x
  have hv_f : expVar G Sf (remFull G s a β b L) =
      ∑ y₁ : Site4D (boxFull4D L), ∑ y₂ : Site4D (boxFull4D L), expCov G Sf (rf y₁) (rf y₂) := by
    conv_lhs => rw [hfun_f]
    exact expVar_const_add_finsetSum_eq_double_sum_expCov Finset.univ hSf _ fun y _ ↦ hcont_f y
  rw [hv_h, hv_f]

/-- Exact shift-invariant bulk cell-pair covariance cancellation (`poc9` Bed 9A `Short-window bulk
    diff = 0.000e+00`): for any cell decompositions `c_h + sum_x r_h x` and `c_f + sum_y r_f y`
    whose pair covariances decompose into a shift-invariant profile `C_h(x2 - x1)` / `C_f(y2 - y1)`
    plus a seam/interface residual `D_h(x1, x2)` / `D_f(y1, y2)`, any common infinite-volume bulk
    profile `C_bulk : kappa -> R` on a shared short-displacement window `W : Finset kappa` cancels
    identically (`2 * 8 L^4 - 16 L^4 = 0`), leaving only finite-size wrap mismatches and seam
    residuals. -/
theorem bilinear_shiftInvariant_bulk_cov_cancellation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) [NeZero L]
    {Sh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hSf : Continuous Sf)
    (c_h c_f : ℝ)
    {rh : Site4D (boxHalf4D L) → (Link4D (boxHalf4D L) → G) → ℝ}
    {rf : Site4D (boxFull4D L) → (Link4D (boxFull4D L) → G) → ℝ}
    (hrh : ∀ x, Continuous (rh x)) (hrf : ∀ y, Continuous (rf y))
    (C_h : Site4D (boxHalf4D L) → ℝ) (C_f : Site4D (boxFull4D L) → ℝ)
    (D_h : Site4D (boxHalf4D L) → Site4D (boxHalf4D L) → ℝ)
    (D_f : Site4D (boxFull4D L) → Site4D (boxFull4D L) → ℝ)
    (hcov_h : ∀ x₁ x₂ : Site4D (boxHalf4D L),
      expCov G Sh (rh x₁) (rh x₂) = C_h (x₂ - x₁) + D_h x₁ x₂)
    (hcov_f : ∀ y₁ y₂ : Site4D (boxFull4D L),
      expCov G Sf (rf y₁) (rf y₂) = C_f (y₂ - y₁) + D_f y₁ y₂)
    {κ : Type*} (W : Finset κ)
    (ι_h : κ ↪ Site4D (boxHalf4D L)) (ι_f : κ ↪ Site4D (boxFull4D L))
    (C_bulk : κ → ℝ) :
    2 * expVar G Sh (fun V ↦ c_h + ∑ x : Site4D (boxHalf4D L), rh x V) -
        expVar G Sf (fun W ↦ c_f + ∑ y : Site4D (boxFull4D L), rf y W) =
      (16 * (L : ℝ) ^ (4 : ℕ)) *
        ((∑ w ∈ W, ((C_h (ι_h w) - C_bulk w) - (C_f (ι_f w) - C_bulk w))) +
          (∑ Δ_h ∈ Finset.univ \ W.map ι_h, C_h Δ_h) -
          (∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f)) +
      (2 * (∑ x₁ : Site4D (boxHalf4D L), ∑ x₂ : Site4D (boxHalf4D L), D_h x₁ x₂) -
        (∑ y₁ : Site4D (boxFull4D L), ∑ y₂ : Site4D (boxFull4D L), D_f y₁ y₂)) := by
  classical
  rw [expVar_const_add_finsetSum_eq_double_sum_expCov Finset.univ hSh c_h (fun x _ ↦ hrh x),
    expVar_const_add_finsetSum_eq_double_sum_expCov Finset.univ hSf c_f (fun y _ ↦ hrf y)]
  simp_rw [hcov_h, hcov_f, Finset.sum_add_distrib]
  have hshift_h : (∑ x₁ : Site4D (boxHalf4D L), ∑ x₂ : Site4D (boxHalf4D L), C_h (x₂ - x₁)) =
      (8 * (L : ℝ) ^ (4 : ℕ)) * ∑ Δ_h : Site4D (boxHalf4D L), C_h Δ_h := by
    have hinner : ∀ x₁ : Site4D (boxHalf4D L),
        (∑ x₂ : Site4D (boxHalf4D L), C_h (x₂ - x₁)) = ∑ Δ_h : Site4D (boxHalf4D L), C_h Δ_h :=
      fun x₁ ↦ Equiv.sum_comp (Equiv.subRight x₁) C_h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, card_site4D_half L, nsmul_eq_mul]
    push_cast; ring
  have hshift_f : (∑ y₁ : Site4D (boxFull4D L), ∑ y₂ : Site4D (boxFull4D L), C_f (y₂ - y₁)) =
      (16 * (L : ℝ) ^ (4 : ℕ)) * ∑ Δ_f : Site4D (boxFull4D L), C_f Δ_f := by
    have hinner : ∀ y₁ : Site4D (boxFull4D L),
        (∑ y₂ : Site4D (boxFull4D L), C_f (y₂ - y₁)) = ∑ Δ_f : Site4D (boxFull4D L), C_f Δ_f :=
      fun y₁ ↦ Equiv.sum_comp (Equiv.subRight y₁) C_f
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, card_site4D_full L, nsmul_eq_mul]
    push_cast; ring
  rw [hshift_h, hshift_f]
  have hsplit_h : (∑ Δ_h : Site4D (boxHalf4D L), C_h Δ_h) =
      (∑ w ∈ W, C_h (ι_h w)) + ∑ Δ_h ∈ Finset.univ \ W.map ι_h, C_h Δ_h := by
    rw [← Finset.sum_map W ι_h C_h,
      Finset.sum_sdiff_eq_sub (Finset.subset_univ (W.map ι_h))]
    ring
  have hsplit_f : (∑ Δ_f : Site4D (boxFull4D L), C_f Δ_f) =
      (∑ w ∈ W, C_f (ι_f w)) + ∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f := by
    rw [← Finset.sum_map W ι_f C_f,
      Finset.sum_sdiff_eq_sub (Finset.subset_univ (W.map ι_f))]
    ring
  have hcancel_w : (∑ w ∈ W, ((C_h (ι_h w) - C_bulk w) - (C_f (ι_f w) - C_bulk w))) =
      (∑ w ∈ W, C_h (ι_h w)) - ∑ w ∈ W, C_f (ι_f w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsplit_h, hsplit_f, hcancel_w]
  ring

/-! ## Section 2. Global L-uniform covariance-decay transfer into hstep -/

/-- Cyclic 1D torus distance on `ZMod P`. -/
def torusAxisDist (P : ℕ) (a b : ZMod P) : ℕ :=
  min (a - b).val (b - a).val

/-- 4D `L^1` torus site distance `sum_{mu : Fin 4} torusAxisDist (N mu) (x mu) (y mu)`. -/
def torusSiteDist4D {N : Fin 4 → ℕ} (x y : Site4D N) : ℕ :=
  ∑ μ : Fin 4, torusAxisDist (N μ) (x μ) (y μ)

/-- Coarse block sites meeting the 2D `(0, nu)` twist seam `x 0 = 0 and (x 1 = 0 or x 2 = 0 or
    x 3 = 0)`. -/
def oddSeamBlocks4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Finset (Site4D N) :=
  Finset.univ.filter fun x : Site4D N ↦ x 0 = 0 ∧ (x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0)

/-- The odd-seam coarse block set has cardinality at most `N 2 * N 3 + N 1 * N 3 + N 1 * N 2`
    (`<= 12 * L^2` on both `boxHalf4D L` and `boxFull4D L`, `poc8` Bed 8B). -/
theorem card_oddSeamBlocks4D_le (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (oddSeamBlocks4D N).card ≤ N 2 * N 3 + N 1 * N 3 + N 1 * N 2 := by
  let S₁ : Finset (Site4D N) := Finset.univ.filter fun x : Site4D N ↦ x 0 = 0 ∧ x 1 = 0
  let S₂ : Finset (Site4D N) := Finset.univ.filter fun x : Site4D N ↦ x 0 = 0 ∧ x 2 = 0
  let S₃ : Finset (Site4D N) := Finset.univ.filter fun x : Site4D N ↦ x 0 = 0 ∧ x 3 = 0
  have hsub : oddSeamBlocks4D N ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    intro x hx
    simp only [oddSeamBlocks4D, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hx ⊢
    rcases hx.2 with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hx.1, h1⟩)
    · exact Or.inl (Or.inr ⟨hx.1, h2⟩)
    · exact Or.inr ⟨hx.1, h3⟩
  have hc1 : S₁.card ≤ N 2 * N 3 := by
    have hinj : Set.InjOn (fun x : Site4D N ↦ (x 2, x 3)) S₁ := by
      intro x hx y hy hxy
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext μ
      fin_cases μ
      · exact hx.1.trans hy.1.symm
      · exact hx.2.trans hy.2.symm
      · exact (Prod.ext_iff.mp hxy).1
      · exact (Prod.ext_iff.mp hxy).2
    have hle := Finset.card_le_card_of_injOn (fun x : Site4D N ↦ (x 2, x 3))
      (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hle
  have hc2 : S₂.card ≤ N 1 * N 3 := by
    have hinj : Set.InjOn (fun x : Site4D N ↦ (x 1, x 3)) S₂ := by
      intro x hx y hy hxy
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext μ
      fin_cases μ
      · exact hx.1.trans hy.1.symm
      · exact (Prod.ext_iff.mp hxy).1
      · exact hx.2.trans hy.2.symm
      · exact (Prod.ext_iff.mp hxy).2
    have hle := Finset.card_le_card_of_injOn (fun x : Site4D N ↦ (x 1, x 3))
      (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hle
  have hc3 : S₃.card ≤ N 1 * N 2 := by
    have hinj : Set.InjOn (fun x : Site4D N ↦ (x 1, x 2)) S₃ := by
      intro x hx y hy hxy
      simp only [S₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext μ
      fin_cases μ
      · exact hx.1.trans hy.1.symm
      · exact (Prod.ext_iff.mp hxy).1
      · exact (Prod.ext_iff.mp hxy).2
      · exact hx.2.trans hy.2.symm
    have hle := Finset.card_le_card_of_injOn (fun x : Site4D N ↦ (x 1, x 2))
      (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hle
  have hu1 : ((S₁ ∪ S₂) ∪ S₃).card ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
  have hu2 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
  have h0 := Finset.card_le_card hsub
  omega

/-- Universal `L`-independent polynomial-times-exponential envelope (`poc9` Bed 9C): for every
    degree `p > 0`, every `rho in [0, 1]`, and every `L : Nat`,
    `(1 - rho)^p * L^p * rho^L <= p^p` (in particular `<= 256` at `p = 4` and `<= 16777216` at
    `p = 8`). -/
theorem one_sub_pow_mul_nat_pow_mul_geom_le
    {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) :
    (1 - ρ) ^ p * (L : ℝ) ^ p * ρ ^ L ≤ (p : ℝ) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set u : ℝ := (1 - ρ) * (L : ℝ)
  have hu_nn : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hρ1) (Nat.cast_nonneg L)
  have h1 : u / (p : ℝ) ≤ Real.exp (u / (p : ℝ)) := by
    have h := Real.add_one_le_exp (u / (p : ℝ))
    linarith
  have hpow_u : (u / (p : ℝ)) ^ p ≤ Real.exp u := by
    have hle := pow_le_pow_left₀ (div_nonneg hu_nn hp_pos.le) h1 p
    rw [← Real.exp_nat_mul] at hle
    have hmul : (p : ℝ) * (u / (p : ℝ)) = u := mul_div_cancel₀ u hp_pos.ne'
    rwa [hmul] at hle
  have hrho_exp : ρ ≤ Real.exp (-(1 - ρ)) := by
    have h := Real.add_one_le_exp (-(1 - ρ))
    linarith
  have hpow_rho : ρ ^ L ≤ Real.exp (-u) := by
    have hle := pow_le_pow_left₀ hρ0 hrho_exp L
    rw [← Real.exp_nat_mul] at hle
    have hmul : (L : ℝ) * -(1 - ρ) = -u := by dsimp [u]; ring
    rwa [hmul] at hle
  have hprod := mul_le_mul hpow_u hpow_rho (pow_nonneg hρ0 L) (Real.exp_pos u).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_pow] at hprod
  have hpp_pos : 0 < (p : ℝ) ^ p := pow_pos hp_pos p
  have hdiv : (u ^ p * ρ ^ L) / (p : ℝ) ^ p ≤ 1 := by
    rwa [div_mul_eq_mul_div] at hprod
  have hmul_p : u ^ p * ρ ^ L ≤ (p : ℝ) ^ p := by
    have h := (div_le_iff₀ hpp_pos).mp hdiv
    linarith
  have hu_pow : (1 - ρ) ^ p * (L : ℝ) ^ p = u ^ p := by dsimp [u]; rw [mul_pow]
  rwa [hu_pow]

/-- Unconditional `L`-uniform covariance-decay transfer (`poc9` Beds 9A & 9C): whenever the
    half-box and full-box remainders at tilt `t` admit cell decompositions whose common short-window
    bulk covariances cancel up to torus-wrap error `(C_cov / b^2) * rho_ct^L`, whose far-wrap
    covariances satisfy `|C(Delta)| <= (C_cov / b^2) * rho_ct^L`, and whose seam-interface residual
    pairs on `oddSeamBlocks4D` satisfy `|D(z1, z2)| <= (C_seam / b^2) * rho_ct^L` (with `0 <= rho_ct
    < 1`), `|2 * expVar_t(remHalf) - expVar_t(remFull)|` is bounded by `C_curv / b^2` with `C_curv`
    completely independent of `L` and `t`. -/
theorem abs_tiltCurvature_le_inv_sq_of_cov_decay
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ) [NeZero L] (t : ℝ)
    {ρ_ct C_cov C_seam : ℝ} (hρ0 : 0 ≤ ρ_ct) (hρ1 : ρ_ct < 1)
    (hC_cov : 0 ≤ C_cov) (hC_seam : 0 ≤ C_seam)
    (hdecomp :
      let Sh := fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V + t * remHalf G s a β b L V
      let Sf := fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W + t * remFull G s a β b L W
      ∃ (c_h c_f : ℝ)
        (rh : Site4D (boxHalf4D L) → (Link4D (boxHalf4D L) → G) → ℝ)
        (rf : Site4D (boxFull4D L) → (Link4D (boxFull4D L) → G) → ℝ)
        (C_h : Site4D (boxHalf4D L) → ℝ) (C_f : Site4D (boxFull4D L) → ℝ)
        (D_h : Site4D (boxHalf4D L) → Site4D (boxHalf4D L) → ℝ)
        (D_f : Site4D (boxFull4D L) → Site4D (boxFull4D L) → ℝ)
        (W : Finset (Site4D (boxHalf4D L)))
        (ι_f : Site4D (boxHalf4D L) ↪ Site4D (boxFull4D L)),
        (remHalf G s a β b L = fun V ↦ c_h + ∑ x, rh x V) ∧
        (remFull G s a β b L = fun W ↦ c_f + ∑ y, rf y W) ∧
        (∀ x, Continuous (rh x)) ∧ (∀ y, Continuous (rf y)) ∧
        (∀ x₁ x₂, expCov G Sh (rh x₁) (rh x₂) = C_h (x₂ - x₁) + D_h x₁ x₂) ∧
        (∀ y₁ y₂, expCov G Sf (rf y₁) (rf y₂) = C_f (y₂ - y₁) + D_f y₁ y₂) ∧
        (∀ w ∈ W, |C_h w - C_f (ι_f w)| ≤ (C_cov / b ^ (2 : ℕ)) * ρ_ct ^ L) ∧
        (∀ Δ_h ∈ Finset.univ \ W, |C_h Δ_h| ≤ (C_cov / b ^ (2 : ℕ)) * ρ_ct ^ L) ∧
        (∀ Δ_f ∈ Finset.univ \ W.map ι_f, |C_f Δ_f| ≤ (C_cov / b ^ (2 : ℕ)) * ρ_ct ^ L) ∧
        (∀ x₁ x₂, (x₁ ∉ oddSeamBlocks4D (boxHalf4D L) ∨ x₂ ∉ oddSeamBlocks4D (boxHalf4D L)) →
          D_h x₁ x₂ = 0) ∧
        (∀ y₁ y₂, (y₁ ∉ oddSeamBlocks4D (boxFull4D L) ∨ y₂ ∉ oddSeamBlocks4D (boxFull4D L)) →
          D_f y₁ y₂ = 0) ∧
        (∀ x₁ x₂, |D_h x₁ x₂| ≤ (C_seam / b ^ (2 : ℕ)) * ρ_ct ^ L) ∧
        (∀ y₁ y₂, |D_f y₁ y₂| ≤ (C_seam / b ^ (2 : ℕ)) * ρ_ct ^ L)) :
    let Sh := fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V + t * remHalf G s a β b L V
    let Sf := fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W + t * remFull G s a β b L W
    let C_curv :=
      (512 * ((8 : ℝ) ^ (8 : ℕ)) / (1 - ρ_ct) ^ (8 : ℕ)) * C_cov +
        (432 * ((4 : ℝ) ^ (4 : ℕ)) / (1 - ρ_ct) ^ (4 : ℕ)) * C_seam
    0 ≤ C_curv ∧
    |2 * expVar G Sh (remHalf G s a β b L) - expVar G Sf (remFull G s a β b L)| ≤
      C_curv / b ^ (2 : ℕ) := by
  classical
  intro Sh Sf C_curv
  have h1ρ_pos : 0 < 1 - ρ_ct := sub_pos.mpr hρ1
  have hcurv_nn : 0 ≤ C_curv := by
    dsimp [C_curv]
    positivity
  refine ⟨hcurv_nn, ?_⟩
  have hRh : Continuous (remHalf G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
  have hRf : Continuous (remFull G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
  have hSh : Continuous Sh := (continuous_wilsonAction4D_tilt G hs b).add (continuous_const.mul hRh)
  have hSf : Continuous Sf := (continuous_wilsonAction4D_tilt G hs b).add (continuous_const.mul hRf)
  obtain ⟨c_h, c_f, rh, rf, C_h, C_f, D_h, D_f, W, ι_f,
    heq_h, heq_f, hrh, hrf, hcov_h, hcov_f, hw_bd, hfar_h, hfar_f,
    hsupp_h, hsupp_f, hdh_bd, hdf_bd⟩ := hdecomp
  have hbilin := bilinear_shiftInvariant_bulk_cov_cancellation L hSh hSf c_h c_f hrh hrf
    C_h C_f D_h D_f hcov_h hcov_f W (Function.Embedding.refl _) ι_f (fun _ ↦ 0)
  rw [← heq_h, ← heq_f] at hbilin
  simp only [Function.Embedding.refl_apply, sub_zero] at hbilin
  rw [hbilin]
  have hW_card : (W.card : ℝ) ≤ 8 * (L : ℝ) ^ (4 : ℕ) := by
    have h1 : W.card ≤ Fintype.card (Site4D (boxHalf4D L)) := Finset.card_le_univ W
    rw [card_site4D_half L] at h1
    exact_mod_cast h1
  have hsdiff_h_card : ((Finset.univ \ W.map (Function.Embedding.refl _)).card : ℝ) ≤
      8 * (L : ℝ) ^ (4 : ℕ) := by
    have h1 : (Finset.univ \ W.map (Function.Embedding.refl _)).card ≤
        Fintype.card (Site4D (boxHalf4D L)) := Finset.card_le_univ _
    rw [card_site4D_half L] at h1
    exact_mod_cast h1
  have hsdiff_f_card : ((Finset.univ \ W.map ι_f).card : ℝ) ≤ 16 * (L : ℝ) ^ (4 : ℕ) := by
    have h1 : (Finset.univ \ W.map ι_f).card ≤ Fintype.card (Site4D (boxFull4D L)) :=
      Finset.card_le_univ _
    rw [card_site4D_full L] at h1
    exact_mod_cast h1
  set E_cov := (C_cov / b ^ (2 : ℕ)) * ρ_ct ^ L
  have hE_cov_nn : 0 ≤ E_cov := by dsimp [E_cov]; positivity
  have hsum_w : |∑ w ∈ W, (C_h w - C_f (ι_f w))| ≤ (8 * (L : ℝ) ^ (4 : ℕ)) * E_cov := by
    calc |∑ w ∈ W, (C_h w - C_f (ι_f w))|
        ≤ ∑ w ∈ W, |C_h w - C_f (ι_f w)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ W, E_cov := Finset.sum_le_sum hw_bd
      _ = (W.card : ℝ) * E_cov := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (L : ℝ) ^ (4 : ℕ)) * E_cov := mul_le_mul_of_nonneg_right hW_card hE_cov_nn
  have hmap_refl : W.map (Function.Embedding.refl _) = W := Finset.map_refl
  have hsum_fh : |∑ Δ_h ∈ Finset.univ \ W.map (Function.Embedding.refl _), C_h Δ_h| ≤
      (8 * (L : ℝ) ^ (4 : ℕ)) * E_cov := by
    rw [hmap_refl]
    calc |∑ Δ_h ∈ Finset.univ \ W, C_h Δ_h|
        ≤ ∑ Δ_h ∈ Finset.univ \ W, |C_h Δ_h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Δ ∈ Finset.univ \ W, E_cov := Finset.sum_le_sum hfar_h
      _ = ((Finset.univ \ W).card : ℝ) * E_cov := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (L : ℝ) ^ (4 : ℕ)) * E_cov := by
          rw [← hmap_refl]; exact mul_le_mul_of_nonneg_right hsdiff_h_card hE_cov_nn
  have hsum_ff : |∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f| ≤
      (16 * (L : ℝ) ^ (4 : ℕ)) * E_cov := by
    calc |∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f|
        ≤ ∑ Δ_f ∈ Finset.univ \ W.map ι_f, |C_f Δ_f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Δ ∈ Finset.univ \ W.map ι_f, E_cov := Finset.sum_le_sum hfar_f
      _ = ((Finset.univ \ W.map ι_f).card : ℝ) * E_cov := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * (L : ℝ) ^ (4 : ℕ)) * E_cov := mul_le_mul_of_nonneg_right hsdiff_f_card hE_cov_nn
  set E_seam := (C_seam / b ^ (2 : ℕ)) * ρ_ct ^ L
  have hE_seam_nn : 0 ≤ E_seam := by dsimp [E_seam]; positivity
  have hseam_card_h : ((oddSeamBlocks4D (boxHalf4D L)).card : ℝ) ≤ 12 * (L : ℝ) ^ (2 : ℕ) := by
    have h1 : (oddSeamBlocks4D (boxHalf4D L)).card ≤
        (2 * L) * (2 * L) + (2 * L) * (2 * L) + (2 * L) * (2 * L) :=
      card_oddSeamBlocks4D_le (boxHalf4D L)
    have h2 : (2 * L) * (2 * L) + (2 * L) * (2 * L) + (2 * L) * (2 * L) = 12 * L ^ (2 : ℕ) := by
      ring
    rw [h2] at h1
    exact_mod_cast h1
  have hseam_card_f : ((oddSeamBlocks4D (boxFull4D L)).card : ℝ) ≤ 12 * (L : ℝ) ^ (2 : ℕ) := by
    have h1 : (oddSeamBlocks4D (boxFull4D L)).card ≤
        (2 * L) * (2 * L) + (2 * L) * (2 * L) + (2 * L) * (2 * L) :=
      card_oddSeamBlocks4D_le (boxFull4D L)
    have h2 : (2 * L) * (2 * L) + (2 * L) * (2 * L) + (2 * L) * (2 * L) = 12 * L ^ (2 : ℕ) := by
      ring
    rw [h2] at h1
    exact_mod_cast h1
  have hsum_dh : |∑ x₁ : Site4D (boxHalf4D L), ∑ x₂ : Site4D (boxHalf4D L), D_h x₁ x₂| ≤
      (144 * (L : ℝ) ^ (4 : ℕ)) * E_seam := by
    have hrestr : (∑ x₁ : Site4D (boxHalf4D L), ∑ x₂ : Site4D (boxHalf4D L), D_h x₁ x₂) =
        ∑ x₁ ∈ oddSeamBlocks4D (boxHalf4D L),
          ∑ x₂ ∈ oddSeamBlocks4D (boxHalf4D L), D_h x₁ x₂ := by
      rw [← Finset.sum_subset (Finset.subset_univ (oddSeamBlocks4D (boxHalf4D L)))
        (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun x₂ _ ↦ hsupp_h x₁ x₂ (Or.inl hx₁))]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ (oddSeamBlocks4D (boxHalf4D L)))
        (fun x₂ _ hx₂ ↦ hsupp_h x₁ x₂ (Or.inr hx₂))).symm
    rw [hrestr]
    calc |∑ x₁ ∈ oddSeamBlocks4D (boxHalf4D L),
            ∑ x₂ ∈ oddSeamBlocks4D (boxHalf4D L), D_h x₁ x₂|
        ≤ ∑ x₁ ∈ oddSeamBlocks4D (boxHalf4D L),
            ∑ x₂ ∈ oddSeamBlocks4D (boxHalf4D L), |D_h x₁ x₂| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _x₁ ∈ oddSeamBlocks4D (boxHalf4D L),
            ∑ _x₂ ∈ oddSeamBlocks4D (boxHalf4D L), E_seam :=
          Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ hdh_bd x₁ x₂
      _ = ((oddSeamBlocks4D (boxHalf4D L)).card : ℝ) *
            ((oddSeamBlocks4D (boxHalf4D L)).card : ℝ) * E_seam := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (12 * (L : ℝ) ^ (2 : ℕ)) * (12 * (L : ℝ) ^ (2 : ℕ)) * E_seam := by
          have hsq : ((oddSeamBlocks4D (boxHalf4D L)).card : ℝ) *
              ((oddSeamBlocks4D (boxHalf4D L)).card : ℝ) ≤
              (12 * (L : ℝ) ^ (2 : ℕ)) * (12 * (L : ℝ) ^ (2 : ℕ)) :=
            mul_le_mul hseam_card_h hseam_card_h (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hsq hE_seam_nn
      _ = (144 * (L : ℝ) ^ (4 : ℕ)) * E_seam := by ring
  have hsum_df : |∑ y₁ : Site4D (boxFull4D L), ∑ y₂ : Site4D (boxFull4D L), D_f y₁ y₂| ≤
      (144 * (L : ℝ) ^ (4 : ℕ)) * E_seam := by
    have hrestr : (∑ y₁ : Site4D (boxFull4D L), ∑ y₂ : Site4D (boxFull4D L), D_f y₁ y₂) =
        ∑ y₁ ∈ oddSeamBlocks4D (boxFull4D L),
          ∑ y₂ ∈ oddSeamBlocks4D (boxFull4D L), D_f y₁ y₂ := by
      rw [← Finset.sum_subset (Finset.subset_univ (oddSeamBlocks4D (boxFull4D L)))
        (fun y₁ _ hy₁ ↦ Finset.sum_eq_zero fun y₂ _ ↦ hsupp_f y₁ y₂ (Or.inl hy₁))]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ (oddSeamBlocks4D (boxFull4D L)))
        (fun y₂ _ hy₂ ↦ hsupp_f y₁ y₂ (Or.inr hy₂))).symm
    rw [hrestr]
    calc |∑ y₁ ∈ oddSeamBlocks4D (boxFull4D L),
            ∑ y₂ ∈ oddSeamBlocks4D (boxFull4D L), D_f y₁ y₂|
        ≤ ∑ y₁ ∈ oddSeamBlocks4D (boxFull4D L),
            ∑ y₂ ∈ oddSeamBlocks4D (boxFull4D L), |D_f y₁ y₂| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _y₁ ∈ oddSeamBlocks4D (boxFull4D L),
            ∑ _y₂ ∈ oddSeamBlocks4D (boxFull4D L), E_seam :=
          Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum fun y₂ _ ↦ hdf_bd y₁ y₂
      _ = ((oddSeamBlocks4D (boxFull4D L)).card : ℝ) *
            ((oddSeamBlocks4D (boxFull4D L)).card : ℝ) * E_seam := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (12 * (L : ℝ) ^ (2 : ℕ)) * (12 * (L : ℝ) ^ (2 : ℕ)) * E_seam := by
          have hsq : ((oddSeamBlocks4D (boxFull4D L)).card : ℝ) *
              ((oddSeamBlocks4D (boxFull4D L)).card : ℝ) ≤
              (12 * (L : ℝ) ^ (2 : ℕ)) * (12 * (L : ℝ) ^ (2 : ℕ)) :=
            mul_le_mul hseam_card_f hseam_card_f (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hsq hE_seam_nn
      _ = (144 * (L : ℝ) ^ (4 : ℕ)) * E_seam := by ring
  have h16_nn : 0 ≤ (16 * (L : ℝ) ^ (4 : ℕ)) := by positivity
  have htri_all :
      |(16 * (L : ℝ) ^ (4 : ℕ)) *
          ((∑ w ∈ W, (C_h w - C_f (ι_f w))) +
            (∑ Δ_h ∈ Finset.univ \ W.map (Function.Embedding.refl _), C_h Δ_h) -
            (∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f)) +
        (2 * (∑ x₁, ∑ x₂, D_h x₁ x₂) - (∑ y₁, ∑ y₂, D_f y₁ y₂))| ≤
      (512 * (L : ℝ) ^ (8 : ℕ)) * E_cov + (432 * (L : ℝ) ^ (4 : ℕ)) * E_seam := by
    have ht1 := abs_add_le
      ((16 * (L : ℝ) ^ (4 : ℕ)) *
        ((∑ w ∈ W, (C_h w - C_f (ι_f w))) +
          (∑ Δ_h ∈ Finset.univ \ W.map (Function.Embedding.refl _), C_h Δ_h) -
          (∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f)))
      (2 * (∑ x₁, ∑ x₂, D_h x₁ x₂) - (∑ y₁, ∑ y₂, D_f y₁ y₂))
    rw [abs_mul, abs_of_nonneg h16_nn] at ht1
    have ht2 := abs_sub
      ((∑ w ∈ W, (C_h w - C_f (ι_f w))) +
        (∑ Δ_h ∈ Finset.univ \ W.map (Function.Embedding.refl _), C_h Δ_h))
      (∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f)
    have ht3 := abs_add_le
      (∑ w ∈ W, (C_h w - C_f (ι_f w)))
      (∑ Δ_h ∈ Finset.univ \ W.map (Function.Embedding.refl _), C_h Δ_h)
    have ht4 := abs_sub (2 * (∑ x₁, ∑ x₂, D_h x₁ x₂)) (∑ y₁, ∑ y₂, D_f y₁ y₂)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht4
    have hbulk_in :
        |(∑ w ∈ W, (C_h w - C_f (ι_f w))) +
          (∑ Δ_h ∈ Finset.univ \ W.map (Function.Embedding.refl _), C_h Δ_h) -
          (∑ Δ_f ∈ Finset.univ \ W.map ι_f, C_f Δ_f)| ≤
        (32 * (L : ℝ) ^ (4 : ℕ)) * E_cov := by linarith
    have hmul16 := mul_le_mul_of_nonneg_left hbulk_in h16_nn
    have hrew16 : (16 * (L : ℝ) ^ (4 : ℕ)) * ((32 * (L : ℝ) ^ (4 : ℕ)) * E_cov) =
        (512 * (L : ℝ) ^ (8 : ℕ)) * E_cov := by ring
    rw [hrew16] at hmul16
    linarith
  have henv8 : (L : ℝ) ^ (8 : ℕ) * ρ_ct ^ L ≤ ((8 : ℝ) ^ (8 : ℕ)) / (1 - ρ_ct) ^ (8 : ℕ) := by
    rw [le_div_iff₀ (pow_pos h1ρ_pos 8)]
    have h := one_sub_pow_mul_nat_pow_mul_geom_le (by norm_num : 0 < 8) hρ0 hρ1.le L
    have heq : (L : ℝ) ^ (8 : ℕ) * ρ_ct ^ L * (1 - ρ_ct) ^ (8 : ℕ) =
        (1 - ρ_ct) ^ (8 : ℕ) * (L : ℝ) ^ (8 : ℕ) * ρ_ct ^ L := by ring
    rw [heq]
    exact_mod_cast h
  have henv4 : (L : ℝ) ^ (4 : ℕ) * ρ_ct ^ L ≤ ((4 : ℝ) ^ (4 : ℕ)) / (1 - ρ_ct) ^ (4 : ℕ) := by
    rw [le_div_iff₀ (pow_pos h1ρ_pos 4)]
    have h := one_sub_pow_mul_nat_pow_mul_geom_le (by norm_num : 0 < 4) hρ0 hρ1.le L
    have heq : (L : ℝ) ^ (4 : ℕ) * ρ_ct ^ L * (1 - ρ_ct) ^ (4 : ℕ) =
        (1 - ρ_ct) ^ (4 : ℕ) * (L : ℝ) ^ (4 : ℕ) * ρ_ct ^ L := by ring
    rw [heq]
    exact_mod_cast h
  have hb8 : (512 * (L : ℝ) ^ (8 : ℕ)) * E_cov ≤
      ((512 * ((8 : ℝ) ^ (8 : ℕ)) / (1 - ρ_ct) ^ (8 : ℕ)) * C_cov) / b ^ (2 : ℕ) := by
    dsimp [E_cov]
    have h1 := mul_le_mul_of_nonneg_left henv8 (by positivity : 0 ≤ 512 * (C_cov / b ^ (2 : ℕ)))
    have hl : 512 * (C_cov / b ^ (2 : ℕ)) * ((L : ℝ) ^ (8 : ℕ) * ρ_ct ^ L) =
        (512 * (L : ℝ) ^ (8 : ℕ)) * (C_cov / b ^ (2 : ℕ) * ρ_ct ^ L) := by ring
    have hr : 512 * (C_cov / b ^ (2 : ℕ)) * (((8 : ℝ) ^ (8 : ℕ)) / (1 - ρ_ct) ^ (8 : ℕ)) =
        ((512 * ((8 : ℝ) ^ (8 : ℕ)) / (1 - ρ_ct) ^ (8 : ℕ)) * C_cov) / b ^ (2 : ℕ) := by ring
    rw [hl, hr] at h1
    exact h1
  have hb4 : (432 * (L : ℝ) ^ (4 : ℕ)) * E_seam ≤
      ((432 * ((4 : ℝ) ^ (4 : ℕ)) / (1 - ρ_ct) ^ (4 : ℕ)) * C_seam) / b ^ (2 : ℕ) := by
    dsimp [E_seam]
    have h1 := mul_le_mul_of_nonneg_left henv4 (by positivity : 0 ≤ 432 * (C_seam / b ^ (2 : ℕ)))
    have hl : 432 * (C_seam / b ^ (2 : ℕ)) * ((L : ℝ) ^ (4 : ℕ) * ρ_ct ^ L) =
        (432 * (L : ℝ) ^ (4 : ℕ)) * (C_seam / b ^ (2 : ℕ) * ρ_ct ^ L) := by ring
    have hr : 432 * (C_seam / b ^ (2 : ℕ)) * (((4 : ℝ) ^ (4 : ℕ)) / (1 - ρ_ct) ^ (4 : ℕ)) =
        ((432 * ((4 : ℝ) ^ (4 : ℕ)) / (1 - ρ_ct) ^ (4 : ℕ)) * C_seam) / b ^ (2 : ℕ) := by ring
    rw [hl, hr] at h1
    exact h1
  have hsum_c :
      ((512 * ((8 : ℝ) ^ (8 : ℕ)) / (1 - ρ_ct) ^ (8 : ℕ)) * C_cov) / b ^ (2 : ℕ) +
      ((432 * ((4 : ℝ) ^ (4 : ℕ)) / (1 - ρ_ct) ^ (4 : ℕ)) * C_seam) / b ^ (2 : ℕ) =
      C_curv / b ^ (2 : ℕ) := by
    dsimp [C_curv]
    rw [add_div]
  linarith

/-- Wires the `C_curv / b^2` tilt-curvature bound + `t = 0` Wilson slope bound directly into
    `StapledStepBoundAtCold ... (1 / 1200) (1 / 75) N`, `CompactWindowColdGainHyp`, and Root 941's
    Scoreboard `hstep` above any threshold `b_0 > 0` with `C_curv / b_0^2 <= 1 / 2400`. -/
theorem scoreboard_hstep_and_window_of_cov_decay_and_slope0
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {b₀ C_curv : ℝ} (hb₀ : 0 < b₀) (hC_curv : 0 ≤ C_curv)
    (hcurv_small : C_curv / b₀ ^ (2 : ℕ) ≤ 1 / 2400)
    (hanchor : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b₀)
    (hwin : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ B →
        ∀ (N : ℕ) [NeZero N],
          swapDefect4D G L.carrier.wilsonPlaq b N ≤ 17 / 1600 →
          ∃ (b' a : ℝ), b + δ ≤ b' ∧
            tiltSlope G L.carrier.wilsonPlaq a b' b N 0 ≤ 1 / 2400 ∧
            ∀ τ ∈ Set.Icc (0 : ℝ) 1,
              2 * expVar G
                    (fun V ↦ wilsonAction4D L.carrier.wilsonPlaq b V +
                      τ * remHalf G L.carrier.wilsonPlaq a b' b N V)
                    (remHalf G L.carrier.wilsonPlaq a b' b N) -
                expVar G
                  (fun W ↦ wilsonAction4D L.carrier.wilsonPlaq b W +
                    τ * remFull G L.carrier.wilsonPlaq a b' b N W)
                  (remFull G L.carrier.wilsonPlaq a b' b N) ≤
                C_curv / b ^ (2 : ℕ)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∀ β_uv : ℝ, CompactWindowColdGainHyp L b₀ β_uv) ∧
    (∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hgain : ColdGainOn (swapDefect4D G L.carrier.wilsonPlaq) b₀ := by
    intro B
    obtain ⟨δ, hδ_pos, hst⟩ := hwin B
    refine ⟨δ, hδ_pos, fun b hbb₀ hbB hc ↦ ?_⟩
    obtain ⟨N₀, hN₀, hA₀⟩ := hc
    have h2N₀ : 0 < 2 * N₀ := Nat.mul_pos two_pos hN₀
    let _ : NeZero (2 * N₀) := ⟨h2N₀.ne'⟩
    have h17 : swapDefect4D G L.carrier.wilsonPlaq b (2 * N₀) ≤ 17 / 1600 :=
      doubled_margin L.carrier.interfaceICrit_swapDefect4D hA₀
    obtain ⟨b', a, hb', hsl0, hcurv⟩ := hst b hbb₀ hbB (2 * N₀) h17
    have hcb_le : C_curv / b ^ (2 : ℕ) ≤ 1 / 2400 := by
      have hsq : b₀ ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := pow_le_pow_left₀ hb₀.le hbb₀ 2
      have hdiv : C_curv / b ^ (2 : ℕ) ≤ C_curv / b₀ ^ (2 : ℕ) :=
        div_le_div_of_nonneg_left hC_curv (pow_pos hb₀ 2) hsq
      exact hdiv.trans hcurv_small
    have hder_sl : ∀ x : ℝ,
        HasDerivAt (tiltSlope G L.carrier.wilsonPlaq a b' b (2 * N₀))
          (2 * expVar G
                (fun V ↦ wilsonAction4D L.carrier.wilsonPlaq b V +
                  x * remHalf G L.carrier.wilsonPlaq a b' b (2 * N₀) V)
                (remHalf G L.carrier.wilsonPlaq a b' b (2 * N₀)) -
            expVar G
              (fun W ↦ wilsonAction4D L.carrier.wilsonPlaq b W +
                x * remFull G L.carrier.wilsonPlaq a b' b (2 * N₀) W)
              (remFull G L.carrier.wilsonPlaq a b' b (2 * N₀))) x := by
      intro x
      have hSh := continuous_wilsonAction4D_tilt G (N := boxHalf4D (2 * N₀)) hs b
      have hSf := continuous_wilsonAction4D_tilt G (N := boxFull4D (2 * N₀)) hs b
      have hRh := (exp_polymerRem_stapled G
        (Nf := boxHalf4D (2 * (2 * N₀))) (Nc := boxHalf4D (2 * N₀)) hs a b' b).1
      have hRf := (exp_polymerRem_stapled G
        (Nf := boxFull4D (2 * (2 * N₀))) (Nc := boxFull4D (2 * N₀)) hs a b' b).1
      exact ((hasDerivAt_expMean_tilt G hSh hRh hRh x).const_mul 2).sub
        (hasDerivAt_expMean_tilt G hSf hRf hRf x)
    have hsb_cold : StapledStepBoundAtCold G L.carrier.wilsonPlaq a b b'
        (1 / 1200) (1 / 75) (2 * N₀) := by
      intro t ht _
      have hsub := sub_le_mul_of_deriv_le (v := C_curv / b ^ (2 : ℕ)) hder_sl hcurv ⟨ht.1, ht.2.le⟩
      have hmul_t : (C_curv / b ^ (2 : ℕ)) * t ≤ C_curv / b ^ (2 : ℕ) := by
        have hnn : 0 ≤ C_curv / b ^ (2 : ℕ) := div_nonneg hC_curv (sq_nonneg b)
        nlinarith [mul_nonneg hnn (sub_nonneg.mpr ht.2.le)]
      linarith
    have hgap : swapDefect4D G L.carrier.wilsonPlaq b (2 * N₀) + 1 / 1200 < 1 / 75 := by linarith
    have h4N₀ := swapDefect4D_le_of_stapledStepBoundAtCold G hs a
      (by linarith : (0 : ℝ) ≤ b') (hb₀.le.trans hbb₀) (by norm_num : (0 : ℝ) ≤ 1 / 1200)
      (2 * N₀) hgap hsb_cold
    exact ⟨b', hb', 2 * (2 * N₀), Nat.mul_pos two_pos h2N₀, by linarith⟩
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    unboundedCold_of_coldGainOn hgain le_rfl hanchor
  exact ⟨hunb,
    fun β_uv ↦ compactWindowColdGain_of_coldGainOn L β_uv hgain,
    (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mp hunb⟩

/-! ## Section 3. Exact t = 0 wilsonBoltzmann4D decomposition of tiltSlope -/

private lemma coarseBoltzmann4D_stapled_pos_tccc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) :
    0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  let f : (Link4D Nf → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U
  have hf_c : Continuous f :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)).mul
      (continuous_wilsonBoltzmann4D G hs β)
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
  have hle := integral_mono (μ := linkHaar4D G Nf)
    (integrable_const (μ := linkHaar4D G Nf) _)
    (integrable_continuous_linkHaar4D G hf_c)
    (fun U ↦ hmin (Set.mem_univ U))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le (mul_pos (stapledBlockKer_pos G hs a U₀ V) (Real.exp_pos _)) hle

/-- Exact Leibniz derivative of `polymerRem` with respect to the fine coupling `beta` (`poc9`
    Bed 9B): `(d / d beta) polymerRem(a, beta, b, V) = condFluctExpect(a, beta, plaqSum s, V)`. -/
theorem hasDerivAt_polymerRem_fineCoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (V : Link4D Nc → G) :
    HasDerivAt
      (fun β' : ℝ ↦
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V)
      (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (plaqSum s) V) β := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  have hKc : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)
  have hSc : Continuous (plaqSum s : (Link4D Nf → G) → ℝ) :=
    continuous_finsetSum Finset.univ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  obtain ⟨K₀, hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hSc.continuousOn
  set Km : ℝ := max K₀ 0
  set Bm : ℝ := max B₀ 0
  have hK_bd : ∀ U : Link4D Nf → G, |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V| ≤ Km :=
    fun U ↦ by
      have h1 := hK₀ U (Set.mem_univ U)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left K₀ 0)
  have hB_bd : ∀ U : Link4D Nf → G, |plaqSum s U| ≤ Bm := fun U ↦ by
    have h1 := hB₀ U (Set.mem_univ U)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left B₀ 0)
  have h_bound : ∀ᵐ U ∂(linkHaar4D G Nf), ∀ β' ∈ Metric.ball β 1,
      ‖stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β' U *
          plaqSum s U‖ ≤ Km * Real.exp ((|β| + 1) * Bm) * Bm := by
    refine Eventually.of_forall fun U β' hβ' ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hβ'
    have hβ1 : |β'| ≤ |β| + 1 := by linarith [abs_sub_abs_le_abs_sub β' β]
    have hSU := hB_bd U
    have hKU := hK_bd U
    have hexp : wilsonBoltzmann4D s β' U ≤ Real.exp ((|β| + 1) * Bm) := by
      unfold wilsonBoltzmann4D wilsonAction4D
      apply Real.exp_le_exp.mpr
      change β' * plaqSum s U ≤ (|β| + 1) * Bm
      calc β' * plaqSum s U ≤ |β' * plaqSum s U| := le_abs_self _
        _ = |β'| * |plaqSum s U| := abs_mul _ _
        _ ≤ (|β| + 1) * Bm := mul_le_mul hβ1 hSU (abs_nonneg _) (by positivity)
    have hwpos : 0 < wilsonBoltzmann4D s β' U := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hwpos]
    have h1 : |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V| * wilsonBoltzmann4D s β' U ≤
        Km * Real.exp ((|β| + 1) * Bm) :=
      mul_le_mul hKU hexp hwpos.le (le_max_right K₀ 0)
    exact mul_le_mul h1 hSU (abs_nonneg _) (mul_nonneg (le_max_right K₀ 0) (Real.exp_pos _).le)
  have h_diff : ∀ᵐ U ∂(linkHaar4D G Nf), ∀ β' ∈ Metric.ball β 1,
      HasDerivAt (fun x : ℝ ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s x U)
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β' U *
          plaqSum s U) β' := by
    refine Eventually.of_forall fun U β' _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ x * plaqSum s U) (plaqSum s U) β' := by
      simpa using (hasDerivAt_id β').mul_const (plaqSum s U)
    have h2 : HasDerivAt (fun x : ℝ ↦ wilsonBoltzmann4D s x U)
        (wilsonBoltzmann4D s β' U * plaqSum s U) β' := by
      unfold wilsonBoltzmann4D wilsonAction4D
      exact h1.exp
    simpa [mul_assoc] using h2.const_mul (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
  have hcb_deriv : HasDerivAt
      (fun β' : ℝ ↦ coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' V)
      (∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U *
          plaqSum s U ∂(linkHaar4D G Nf)) β :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G Nf)
      (F := fun (β' : ℝ) (U : Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β' U)
      (F' := fun (β' : ℝ) (U : Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β' U *
          plaqSum s U)
      (x₀ := β) (bound := fun _ ↦ Km * Real.exp ((|β| + 1) * Bm) * Bm)
      (Metric.ball_mem_nhds β one_pos)
      (Eventually.of_forall fun β' ↦
        (hKc.mul (continuous_wilsonBoltzmann4D G hs β')).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G (hKc.mul (continuous_wilsonBoltzmann4D G hs β)))
      ((hKc.mul (continuous_wilsonBoltzmann4D G hs β)).mul hSc).aestronglyMeasurable
      h_bound (integrable_const (μ := linkHaar4D G Nf) _) h_diff).2
  have hcb_pos := coarseBoltzmann4D_stapled_pos_tccc (Nf := Nf) (Nc := Nc) hs a β V
  have hlog := (hcb_deriv.log hcb_pos.ne').sub_const (Real.log (wilsonBoltzmann4D s b V))
  have heq_fn : (fun β' : ℝ ↦
      Real.log (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' V) -
        Real.log (wilsonBoltzmann4D s b V)) =
      fun β' ↦ polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V := by
    funext β'
    unfold polymerRem decoration
    rw [Real.log_div (coarseBoltzmann4D_stapled_pos_tccc (Nf := Nf) (Nc := Nc) hs a β' V).ne'
      (wilsonBoltzmann4D_pos s b V).ne']
  rw [heq_fn] at hlog
  exact hlog

/-- Pointwise `[b, b + delta]` fine-coupling split of `polymerRem` (`poc9` Bed 9B) into its
    same-coupling RG remainder `polymerRem(a, b, b, V)` plus `delta * plaqSum s V` plus the
    `[b, b + delta]` integral of `condFluctExpect(a, beta', plaqSum s, V) - plaqSum s V`. -/
theorem polymerRem_shift_eq_sameCoupling_add_plaqSum_add_condFluctIntegral
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a b δ : ℝ) (V : Link4D Nc → G) :
    polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s (b + δ) b V =
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s b b V +
      δ * plaqSum s V +
      ∫ β' in b..(b + δ),
        (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β' (plaqSum s) V - plaqSum s V) := by
  have hKc : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)
  have hSc : Continuous (plaqSum s : (Link4D Nf → G) → ℝ) :=
    continuous_finsetSum Finset.univ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hj_num : Continuous fun p : ℝ × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 V *
        wilsonBoltzmann4D s p.1 p.2 * plaqSum s p.2 :=
    ((hKc.comp continuous_snd).mul
      (Real.continuous_exp.comp (continuous_fst.mul (hSc.comp continuous_snd)))).mul
      (hSc.comp continuous_snd)
  have hnum_cont : Continuous fun β' : ℝ ↦
      ∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β' U *
          plaqSum s U ∂(linkHaar4D G Nf) :=
    continuous_iff_continuousAt.mpr fun β₀ ↦ by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := β₀ - 1) (b := β₀ + 1)).prod isCompact_univ
        |>.exists_bound_of_continuousOn hj_num.continuousOn
      exact continuousAt_of_dominated
        (F := fun (β' : ℝ) (U : Link4D Nf → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β' U *
            plaqSum s U)
        (bound := fun _ ↦ B)
        (Eventually.of_forall fun β' ↦
          (hj_num.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun β' hβ' ↦
          Eventually.of_forall fun U ↦ hB (β', U) ⟨hβ', Set.mem_univ U⟩)
        (integrable_const (μ := linkHaar4D G Nf) B)
        (Eventually.of_forall fun U ↦
          (hj_num.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hden_cont : Continuous fun β' : ℝ ↦
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' V := by
    have hdiff : Differentiable ℝ fun β' : ℝ ↦
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V :=
      fun β' ↦
        (hasDerivAt_polymerRem_fineCoupling (Nf := Nf) (Nc := Nc) hs a β' b V).differentiableAt
    have hexp_eq : (fun β' : ℝ ↦
        Real.exp (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V) *
          wilsonBoltzmann4D s b V) =
        fun β' ↦ coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' V := by
      funext β'
      unfold polymerRem decoration
      rw [Real.exp_log (div_pos
        (coarseBoltzmann4D_stapled_pos_tccc (Nf := Nf) (Nc := Nc) hs a β' V)
        (wilsonBoltzmann4D_pos s b V)),
        div_mul_cancel₀ _ (wilsonBoltzmann4D_pos s b V).ne']
    rw [← hexp_eq]
    exact (Real.continuous_exp.comp hdiff.continuous).mul continuous_const
  have hcf_cont : Continuous fun β' : ℝ ↦
      condFluctExpect G (Nf := Nf) (Nc := Nc) s a β' (plaqSum s) V - plaqSum s V :=
    (hnum_cont.div hden_cont fun β' ↦
      (coarseBoltzmann4D_stapled_pos_tccc (Nf := Nf) (Nc := Nc) hs a β' V).ne').sub
      continuous_const
  have hderiv : ∀ x : ℝ,
      HasDerivAt
        (fun β' : ℝ ↦
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V -
            β' * plaqSum s V)
        (condFluctExpect G (Nf := Nf) (Nc := Nc) s a x (plaqSum s) V - plaqSum s V) x :=
    fun x ↦
      (hasDerivAt_polymerRem_fineCoupling (Nf := Nf) (Nc := Nc) hs a x b V).sub
        (by simpa using (hasDerivAt_id x).mul_const (plaqSum s V))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun β' : ℝ ↦
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β' b V - β' * plaqSum s V)
    (f' := fun β' : ℝ ↦
      condFluctExpect G (Nf := Nf) (Nc := Nc) s a β' (plaqSum s) V - plaqSum s V)
    (fun x _ ↦ hderiv x)
    (hcf_cont.intervalIntegrable b (b + δ))
  linarith

private lemma ymExpect4D_add_tccc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (b : ℝ)
    (A B : (Link4D N → G) → ℝ) (hA : Continuous A) (hB : Continuous B) :
    ymExpect4D G s b N (fun V ↦ A V + B V) = ymExpect4D G s b N A + ymExpect4D G s b N B := by
  unfold ymExpect4D
  have hW := continuous_wilsonBoltzmann4D G (N := N) hs b
  have hiA := integrable_continuous_linkHaar4D G
    (F := fun V ↦ wilsonBoltzmann4D s b V * A V) (hW.mul hA)
  have hiB := integrable_continuous_linkHaar4D G
    (F := fun V ↦ wilsonBoltzmann4D s b V * B V) (hW.mul hB)
  have heq : (fun V : Link4D N → G ↦ wilsonBoltzmann4D s b V * (A V + B V)) =
      fun V ↦ wilsonBoltzmann4D s b V * A V + wilsonBoltzmann4D s b V * B V :=
    funext fun V ↦ mul_add _ _ _
  rw [heq, integral_add hiA hiB, add_div]

private lemma ymExpect4D_const_mul_tccc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (b c : ℝ) (A : (Link4D N → G) → ℝ) :
    ymExpect4D G s b N (fun V ↦ c * A V) = c * ymExpect4D G s b N A := by
  unfold ymExpect4D
  have heq : (fun V : Link4D N → G ↦ wilsonBoltzmann4D s b V * (c * A V)) =
      fun V ↦ c * (wilsonBoltzmann4D s b V * A V) := funext fun V ↦ by ring
  rw [heq, integral_const_mul, mul_div_assoc]

/-- Exact `t = 0` `wilsonBoltzmann4D` (`ymExpect4D`) identity for
    `tiltSlope G s a (b + delta) b L 0`
    (`poc9` Bed 9B, verified to `1.464e-09`), decomposing the `t = 0` tilted slope into:
    1. the same-coupling `(b, 2L) -> (b, L)` tilted slope `tiltSlope G s a b b L 0`,
    2. `delta * defectSlope s b L` (`delta` times the `t = 0` Wilson seam-action difference), and
    3. the `t = 0` `ymExpect4D` difference of the `[b, b + delta]` conditional fluctuation dress,
    specialized also at `delta = caswellJonesDyadicIncrement F b`. -/
theorem tiltSlope_zero_shift_eq_sameCoupling_add_defectSlope_add_condFluctDress
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a b δ : ℝ) (L : ℕ) [NeZero L] :
    tiltSlope G s a (b + δ) b L 0 =
      tiltSlope G s a b b L 0 +
      δ * defectSlope s b L +
      (2 * ymExpect4D G s b (boxHalf4D L)
            (fun V ↦ ∫ β' in b..(b + δ),
              (condFluctExpect G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                s a β' (plaqSum s) V - plaqSum s V)) -
        ymExpect4D G s b (boxFull4D L)
          (fun W ↦ ∫ β' in b..(b + δ),
            (condFluctExpect G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              s a β' (plaqSum s) W - plaqSum s W))) := by
  have hL : 0 < L := NeZero.pos L
  have hRh1 : Continuous (remHalf G s a (b + δ) b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a (b + δ) b).1
  have hRh0 : Continuous (remHalf G s a b b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a b b).1
  have hRf1 : Continuous (remFull G s a (b + δ) b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a (b + δ) b).1
  have hRf0 : Continuous (remFull G s a b b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a b b).1
  have hPh : Continuous (plaqSum s : (Link4D (boxHalf4D L) → G) → ℝ) :=
    continuous_finsetSum Finset.univ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hPf : Continuous (plaqSum s : (Link4D (boxFull4D L) → G) → ℝ) :=
    continuous_finsetSum Finset.univ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  let Ih : (Link4D (boxHalf4D L) → G) → ℝ := fun V ↦
    ∫ β' in b..(b + δ),
      (condFluctExpect G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
        s a β' (plaqSum s) V - plaqSum s V)
  let If : (Link4D (boxFull4D L) → G) → ℝ := fun W ↦
    ∫ β' in b..(b + δ),
      (condFluctExpect G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
        s a β' (plaqSum s) W - plaqSum s W)
  have hpt_h : ∀ V, remHalf G s a (b + δ) b L V =
      (remHalf G s a b b L V + δ * plaqSum s V) + Ih V := by
    intro V
    have h := polymerRem_shift_eq_sameCoupling_add_plaqSum_add_condFluctIntegral
      (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a b δ V
    dsimp [Ih, remHalf] at h ⊢
    linarith
  have hpt_f : ∀ W, remFull G s a (b + δ) b L W =
      (remFull G s a b b L W + δ * plaqSum s W) + If W := by
    intro W
    have h := polymerRem_shift_eq_sameCoupling_add_plaqSum_add_condFluctIntegral
      (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a b δ W
    dsimp [If, remFull] at h ⊢
    linarith
  have hIh_eq : Ih = fun V ↦ remHalf G s a (b + δ) b L V - remHalf G s a b b L V -
      δ * plaqSum s V := funext fun V ↦ by linarith [hpt_h V]
  have hIf_eq : If = fun W ↦ remFull G s a (b + δ) b L W - remFull G s a b b L W -
      δ * plaqSum s W := funext fun W ↦ by linarith [hpt_f W]
  have hIh_cont : Continuous Ih := by
    rw [hIh_eq]; exact (hRh1.sub hRh0).sub (continuous_const.mul hPh)
  have hIf_cont : Continuous If := by
    rw [hIf_eq]; exact (hRf1.sub hRf0).sub (continuous_const.mul hPf)
  have hsl_bdel : tiltSlope G s a (b + δ) b L 0 =
      2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a (b + δ) b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a (b + δ) b L) := by
    unfold tiltSlope
    rw [(tilted_at_zero_eq_wilson G s b
          (remHalf G s a (b + δ) b L) (remHalf G s a (b + δ) b L)).2,
      (tilted_at_zero_eq_wilson G s b
          (remFull G s a (b + δ) b L) (remFull G s a (b + δ) b L)).2]
  have hsl_bb : tiltSlope G s a b b L 0 =
      2 * ymExpect4D G s b (boxHalf4D L) (remHalf G s a b b L) -
        ymExpect4D G s b (boxFull4D L) (remFull G s a b b L) := by
    unfold tiltSlope
    rw [(tilted_at_zero_eq_wilson G s b (remHalf G s a b b L) (remHalf G s a b b L)).2,
      (tilted_at_zero_eq_wilson G s b (remFull G s a b b L) (remFull G s a b b L)).2]
  have hdef_sl : defectSlope s b L =
      2 * ymExpect4D G s b (boxHalf4D L) (plaqSum s) -
        ymExpect4D G s b (boxFull4D L) (plaqSum s) := by
    unfold defectSlope
    rw [meanActionHalf_of_pos s b hL, meanActionFull_of_pos s b hL]
  rw [hsl_bdel, hsl_bb, hdef_sl, funext hpt_h, funext hpt_f,
    ymExpect4D_add_tccc hs b (fun V ↦ remHalf G s a b b L V + δ * plaqSum s V) Ih
      (hRh0.add (continuous_const.mul hPh)) hIh_cont,
    ymExpect4D_add_tccc hs b (remHalf G s a b b L) (fun V ↦ δ * plaqSum s V)
      hRh0 (continuous_const.mul hPh),
    ymExpect4D_const_mul_tccc s b δ (plaqSum s),
    ymExpect4D_add_tccc hs b (fun W ↦ remFull G s a b b L W + δ * plaqSum s W) If
      (hRf0.add (continuous_const.mul hPf)) hIf_cont,
    ymExpect4D_add_tccc hs b (remFull G s a b b L) (fun W ↦ δ * plaqSum s W)
      hRf0 (continuous_const.mul hPf),
    ymExpect4D_const_mul_tccc s b δ (plaqSum s)]
  dsimp only [Ih, If]
  ring

/-- Binds `defectSlope` directly to Root 942's `twPlaqDeficit4D` and Root 936's `canonicalFineField`
    on `ymExpect4D`: bulk `d * |Plaq|` constants cancel identically via `2 * 8 L^4 - 16 L^4 = 0`,
    and pulling `twPlaqDeficit4D` back along `canonicalFineField` multiplies the `t = 0` Wilson
    seam-action difference by `-4`. -/
theorem defectSlope_eq_neg_twPlaqDeficit_and_canonicalFineField_four_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℝ} {s : G → ℝ} (hs : Continuous s) (hs1 : s 1 = d) (b : ℝ) (L : ℕ) [NeZero L] :
    let hNh : ∀ μ : Fin 4, boxHalf4D (2 * L) μ = 2 * boxHalf4D L μ :=
      fun μ ↦ by fin_cases μ <;> dsimp [boxHalf4D]
    let hNf : ∀ μ : Fin 4, boxFull4D (2 * L) μ = 2 * boxFull4D L μ :=
      fun μ ↦ by fin_cases μ <;> dsimp [boxFull4D]
    defectSlope s b L =
      -(2 * ymExpect4D G s b (boxHalf4D L) (twPlaqDeficit4D d s 1) -
          ymExpect4D G s b (boxFull4D L) (twPlaqDeficit4D d s 1)) ∧
    (2 * ymExpect4D G s b (boxHalf4D L)
          (fun V ↦ twPlaqDeficit4D d s (oddSeamTwist 1) (canonicalFineField hNh V)) -
        ymExpect4D G s b (boxFull4D L)
          (fun W ↦ twPlaqDeficit4D d s (oddSeamTwist 1) (canonicalFineField hNf W))) =
      -4 * defectSlope s b L := by
  intro hNh hNf
  have hL : 0 < L := NeZero.pos L
  have hprob_h : IsProbabilityMeasure (linkHaar4D G (boxHalf4D L)) := by
    unfold linkHaar4D; infer_instance
  have hprob_f : IsProbabilityMeasure (linkHaar4D G (boxFull4D L)) := by
    unfold linkHaar4D; infer_instance
  let _ := hprob_h
  let _ := hprob_f
  have hconst : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      IsProbabilityMeasure (linkHaar4D G N) → ∀ c : ℝ,
      ymExpect4D G s b N (fun _ ↦ c) = c := by
    intro N _ _ c
    have hZ : 0 < wilsonPartition4D G s b N := wilsonPartition4D_pos G hs b N
    unfold ymExpect4D
    have heq : (fun V : Link4D N → G ↦ wilsonBoltzmann4D s b V * c) =
        fun V ↦ c * wilsonBoltzmann4D s b V := funext fun V ↦ mul_comm _ _
    rw [heq, integral_const_mul]
    change (c * wilsonPartition4D G s b N) / wilsonPartition4D G s b N = c
    exact mul_div_cancel_right₀ c hZ.ne'
  have hdef_pt : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (V : Link4D N → G),
      twPlaqDeficit4D d s 1 V =
        ((Fintype.card (Plaquette4D N) : ℝ) * d) + (-1 : ℝ) * plaqSum s V := by
    intro N _ V
    unfold twPlaqDeficit4D plaqSum
    simp only [Pi.one_apply, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have hPh : Continuous (plaqSum s : (Link4D (boxHalf4D L) → G) → ℝ) :=
    continuous_finsetSum Finset.univ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hPf : Continuous (plaqSum s : (Link4D (boxFull4D L) → G) → ℝ) :=
    continuous_finsetSum Finset.univ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hdef_eq : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      (twPlaqDeficit4D d s 1 : (Link4D N → G) → ℝ) =
        fun V ↦ ((Fintype.card (Plaquette4D N) : ℝ) * d) + (-1 : ℝ) * plaqSum s V :=
    fun {N} _ ↦ funext fun V ↦ hdef_pt V
  have hexp_h : ymExpect4D G s b (boxHalf4D L) (twPlaqDeficit4D d s 1) =
      (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) * d -
        ymExpect4D G s b (boxHalf4D L) (plaqSum s) := by
    rw [hdef_eq,
      ymExpect4D_add_tccc hs b (fun _ ↦ (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) * d)
        (fun V ↦ (-1 : ℝ) * plaqSum s V) continuous_const (continuous_const.mul hPh),
      hconst hprob_h _, ymExpect4D_const_mul_tccc s b (-1) (plaqSum s)]
    ring
  have hexp_f : ymExpect4D G s b (boxFull4D L) (twPlaqDeficit4D d s 1) =
      (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) * d -
        ymExpect4D G s b (boxFull4D L) (plaqSum s) := by
    rw [hdef_eq,
      ymExpect4D_add_tccc hs b (fun _ ↦ (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) * d)
        (fun W ↦ (-1 : ℝ) * plaqSum s W) continuous_const (continuous_const.mul hPf),
      hconst hprob_f _, ymExpect4D_const_mul_tccc s b (-1) (plaqSum s)]
    ring
  have hcard_h : Fintype.card (Plaquette4D (boxHalf4D L)) =
      (8 * L ^ 4) * Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} := by
    rw [Fintype.card_prod, card_site4D_half L]
  have hcard_f : Fintype.card (Plaquette4D (boxFull4D L)) =
      (16 * L ^ 4) * Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} := by
    rw [Fintype.card_prod, card_site4D_full L]
  have hsl_eq : defectSlope s b L =
      -(2 * ymExpect4D G s b (boxHalf4D L) (twPlaqDeficit4D d s 1) -
          ymExpect4D G s b (boxFull4D L) (twPlaqDeficit4D d s 1)) := by
    unfold defectSlope
    rw [meanActionHalf_of_pos s b hL, meanActionFull_of_pos s b hL, hexp_h, hexp_f,
      hcard_h, hcard_f]
    push_cast
    ring
  have htw1 : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      (timeTwist (0 : ZMod (N 0)) (1 : Fin 4 → G) : Plaquette4D N → G) = 1 :=
    fun {N} _ ↦ funext fun p ↦ timeTwist_one (0 : ZMod (N 0)) p
  have hcan_h : (fun V : Link4D (boxHalf4D L) → G ↦
        twPlaqDeficit4D d s (oddSeamTwist 1) (canonicalFineField hNh V)) =
      fun V ↦ 4 * twPlaqDeficit4D d s 1 V := by
    funext V
    rw [canonicalFineField_oddSeam_twPlaqDeficit_eq_four_mul hNh hs1 1 V, htw1]
  have hcan_f : (fun W : Link4D (boxFull4D L) → G ↦
        twPlaqDeficit4D d s (oddSeamTwist 1) (canonicalFineField hNf W)) =
      fun W ↦ 4 * twPlaqDeficit4D d s 1 W := by
    funext W
    rw [canonicalFineField_oddSeam_twPlaqDeficit_eq_four_mul hNf hs1 1 W, htw1]
  refine ⟨hsl_eq, ?_⟩
  rw [hcan_h, hcan_f,
    ymExpect4D_const_mul_tccc s b 4 (twPlaqDeficit4D d s 1),
    ymExpect4D_const_mul_tccc s b 4 (twPlaqDeficit4D d s 1),
    hsl_eq]
  ring

end

end Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
