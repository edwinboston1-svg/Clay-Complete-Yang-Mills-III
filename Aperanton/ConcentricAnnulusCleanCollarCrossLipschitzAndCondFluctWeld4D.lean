/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
import Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
import Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
import Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

/-!
# Clean-Collar Linear-in-Sharpness Stapled-Kernel Cross-Lipschitz Bound, Beta-Uniform Annulus
# Contraction Ratio, and Top-Rung Conditional-Fluctuation Exterior-Fading Weld

## What this file proves

* CCCL1 (`cleanCollarChartRadius`, `cleanCollarChartRadius_pos`, `cleanCollarPathRadius`,
  `cleanStapledKerCrossConst`, `cleanStapledKerCrossConst_pos`,
  `stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a`,
  `frustratedTwoPoint_logMean_mixedDiff_quadratic_bed`).
  Proves via Root 866 (boxFreeEnergy_abs_mixed_difference_le) on the centered exponential chart
  cube [-r_b, r_b]^m around a clean-collar reference unitary P_0, combined with exponentially
  damped complement control outside P_0 * expCubeSet r_b, that along any smooth two-block
  variation on a clean cell the mixed difference of -log(stapledLinkKer) is bounded by
  cleanStapledKerCrossConst L * a * delta_1 * delta_2, strictly linear in a >= 0 with zero
  exp(40 * sqrt(d) * a) growth, paired with the concrete frustrated M = 0 two-point bed whose
  log-partition mixed difference grows as at least (1 / 6) * a^2 * delta_1 * delta_2.
* CCCL2 (`annulusCleanCrossConst`, `annulusCleanContractionRatio`,
  `annulusCleanContractionRatio_beta_independent`, `annulusLayerCoupling_cleanCollar_crossLip_le`,
  `annulusOuterPot_twoExteriors_lip_le`).
  Combines annulusLayerWilsonPart_crossLip_le (54 * sqrt(d) * beta, Root 886), exact
  y-independence of shellJacSum, and 8-incident-link Cauchy-Schwarz summation of
  `stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a` across consecutive concentric shells
  (k + 1, k) to prove the full (Wilson + StapledKernel + HaarJacobian) cross-Lipschitz constant
  annulusCleanCrossConst L a beta = 54 * sqrt(d) * beta + 18 * cleanStapledKerCrossConst L * a,
  so at a = a_ker * beta the shell contraction ratio l^2 / (l^2 + kappa^2) is bounded across
  all beta >= 0 by annulusCleanContractionRatio L a_ker < 1 independent of beta, together
  with the zero-exponential outer-potential difference Lipschitz bound.
* CCCL3 (`annulusInnerPot_indep_of_W_out_at_zero`,
  `concentricBlockAnnulus_boxProbExpect_fading_and_ratio`,
  `concentricBlockAnnulus_condFluctExpect_cleanCollar_weld`).
  Proves W_out-independence of annulusInnerPot at r_in = 0 (n >= 1) and welds Root 852
  (regStapledChartNegLogDensity_collar_midpoint_strong_convex and
  condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect), Root 886 (CAMS2), Root 882
  (FJC4), and Root 884 (NPR3) directly onto condFluctExpect on
  concentricBlockAnnulus4D z_0 0 (n + 1) with beta-uniform fading across n + 1 shells.

## Domain of the theorems

CCCL1, CCCL2, and CCCL3 hold for all compact connected simple Lie groups (G, L) on arbitrary
doubled 4D tori Nf = 2 * Nc, 0 <= a, 0 <= beta, and arbitrary shell count n : Nat.
GRADE AT ENTRY (2026-12-08, the desk; root 897).

WHAT IT PROVES. CCCL1 binds the library's stapledLinkKer on the matrix carrier (its second
theorem is a model). CCCL2 binds the regional chart objects of roots 852 and 886. CCCL3 binds
boxProbExpect of regStapledChartNegLogDensity and condFluctExpect themselves.
(1) CCCL1 (cleanCollarChartRadius, cleanCollarChartRadius_pos, cleanCollarPathRadius,
    cleanStapledKerCrossConst, cleanStapledKerCrossConst_pos,
    stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a,
    frustratedTwoPoint_logMean_mixedDiff_quadratic_bed). For a family U(s, t) of
    configurations on the square [0, 1]^2 in which s moves the links of the block of one end
    of a coarse link at the rate delta1 <= 2 and t moves the links of the block of the other
    end at the rate delta2 <= 2, and in which every one of the 192 stapled path holonomies
    stays within cleanCollarPathRadius L of ONE reference element P_0: the mixed difference of
    -log stapledLinkKer is at most cleanStapledKerCrossConst L * a * delta1 * delta2, for
    every a >= 0. The constant depends on the group only; no factor exp(40 sqrt(d) a). (For
    a <= 1 it is root 888's bound; for a >= 1 the kernel's integral over the coarse link is
    split into a chart cube around P_0, where root 866's bound m + l1 l2 / kappa applies, and
    its complement, whose share is at most a constant over a^2 times the cube's.) The second
    theorem is a bed on a model: for Z(s, t) = cosh(a (s + t)) the mixed difference of log Z
    over [0, delta1] x [0, delta2] is at least (1/6) a^2 delta1 delta2 when a delta1 <= 1/2
    and a delta2 <= 1/2; two paths that oppose give a cross term of the order a^2.
(2) CCCL2 (annulusCleanCrossConst, annulusCleanContractionRatio,
    annulusCleanContractionRatio_beta_independent,
    annulusLayerCoupling_cleanCollar_crossLip_le, annulusOuterPot_twoExteriors_lip_le).
    The cross constant of two neighbouring shells of a concentric annulus of blocks, Wilson
    part, kernel part and Jacobian part together, is
    annulusCleanCrossConst L a beta = 54 sqrt(d) beta + 18 cleanStapledKerCrossConst L * a
    on the chart box, when the active coarse links between the two shells are aligned with
    the coarse field within 2 r_align and 2 r_align + 15 sqrt(m) r_sf <= cleanCollarPathRadius.
    At a = a_ker beta the ratio l^2 / (l^2 + kappa^2), kappa = kappaStapledChart L a_ker beta,
    is at most annulusCleanContractionRatio L a_ker, a number in [0, 1) that does not depend
    on beta, for every beta >= 0. The difference of the outer potentials of two exteriors is
    Lipschitz on the outermost shell with the constant
    (72 sqrt(d) beta + 480 sqrt(d) |a|) sqrt(D 0), D 0 the dimension of that shell.
(3) CCCL3 (annulusInnerPot_indep_of_W_out_at_zero,
    concentricBlockAnnulus_boxProbExpect_fading_and_ratio,
    concentricBlockAnnulus_condFluctExpect_cleanCollar_weld). On the ball of n + 2 shells of
    blocks around a block z0 (concentricBlockAnnulus4D z0 0 (n + 1)), for a_ker in
    (0, 1 / (10^17 d^2)], beta >= 0, a small chart box, small collar plaquettes and aligned
    active coarse links: for two exteriors W_out1, W_out0 and a continuous pickup G_in of the
    coordinates of the block z0 bounded by BG, the two box means differ by at most
    2 BG (exp(2 Omega_n) - 1); for G_in >= 0 the mean at W_out1 is at most exp(2 Omega_n)
    times the mean at W_out0. And on condFluctExpect: for a measurable set S_out of
    exteriors with those collar properties, a reference exterior W_out0 in S_out, and a
    continuous pickup Psi_in that is invariant under the gauge turns inside the blocks,
    bounded by BG and reads the block z0 only:
    |condFluctExpect (1_{G_reg inter outProj^-1 S_out} (Psi_in - E_ref)) V| <=
      2 BG (exp(2 Omega_n) - 1) condFluctExpect (1_{G_reg inter outProj^-1 S_out}) V,
    E_ref the box mean at the reference exterior. Here
    Omega_n = chainSlopeConst kappa l_c lam n * sqrt(D (n + 1)) * 2 r_sf,
    l_c = annulusCleanCrossConst L (a_ker beta) beta,
    lam = (72 sqrt(d) beta + 480 sqrt(d) a_ker beta) sqrt(D 0).

THE STRENGTH OF Omega_n. chainSlopeConst kappa l lam n = (l lam / kappa) sqrt(q^n),
q = l^2 / (l^2 + kappa^2). The rate q is free of beta (CCCL2). The factor in front is not:
l_c and kappa are proportional to beta and lam is proportional to beta sqrt(D 0), so
Omega_n is of the order beta r_sf sqrt(D 0 * D (n + 1)) sqrt(q^n). It is small once the number
of shells n is of the order log(beta r_sf) / |log q| plus the logarithm of the shell sizes.
1 - q is of the order (a_ker / (512 * 54 sqrt(d)))^2.

HOW IT MEETS THE OTHER ROOTS. CCCL1 is the input named in the proof line's 16.5 (the kernel's
cross constant at the order a), on cells whose stapled paths are aligned. CCCL3's box
theorem is the shell rule of roots 877 to 884 on the lattice's regional chart density, at a
FIXED pair of exteriors: that is the form the pyramid's finest slice asks (roots 894, 896:
stepSetCondExpect holds the fine links off the slice fixed), after the integral over the
slice's links is reduced to the non-tree bonds. Its second theorem is the same statement
with the exterior integrated, on condFluctExpect.

THE DOMAIN OF ITS THEOREMS. Every compact connected simple Lie group, every doubled 4D torus
Nf = 2 Nc. CCCL1: every a >= 0, rates delta1, delta2 in [0, 2], the stapled paths within
cleanCollarPathRadius L of one element. CCCL2: a >= 0, beta >= 0, the chart box with
2 r_align + 15 sqrt(m) r_sf <= cleanCollarPathRadius L; the ratio for a_ker > 0 and every
beta >= 0. CCCL3: a_ker in (0, 1 / (10^17 d^2)], beta >= 0, every number n of shells, the
smallness conditions on r_sf, r_plaq, r_align of its statement.

THE CONTROL WORKS: the forged file claims that annulusCleanContractionRatio of SU(2) at
a_ker = 1 / 10^19 is at least 1; the module proves it is below 1 and the claim is rejected,
LEAN_RC=1.

Every one of the fifteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D

noncomputable section

/-!
## Section 1 (`CCCL1`): Clean-Collar Linear-in-`a` Stapled-Kernel Mixed-Difference Bound via
   Root 866 (`MFS3`) and Frustrated Two-Point `Θ(a^2)` Bed
-/

/-- Group-intrinsic centered exponential-cube half-width `r_b(L) > 0` for clean-collar
    stapled-kernel saddle integration. -/
def cleanCollarChartRadius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  min (Classical.choose (negLog_haarExpJacobian_midpoint_convex L)) (1 / 512) /
    (2 * ((blockFibreLieDim L : ℝ) + 1))

/-- Positivity of `cleanCollarChartRadius L`. -/
theorem cleanCollarChartRadius_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < cleanCollarChartRadius L := by
  unfold cleanCollarChartRadius
  have hrj := (Classical.choose_spec (negLog_haarExpJacobian_midpoint_convex L)).1
  exact div_pos (lt_min hrj (by norm_num)) (by positivity)

private lemma cleanCollarChartRadius_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let m := blockFibreLieDim L
    let r_b := cleanCollarChartRadius L
    Real.sqrt (m : ℝ) * r_b ≤ Classical.choose (negLog_haarExpJacobian_midpoint_convex L) / 2 ∧
    Real.sqrt (m : ℝ) * r_b < haarChartRadius H hCl ∧
    Real.sqrt (m : ℝ) * r_b ≤ 1 / 1024 ∧
    r_b ≤ 1 / 1024 := by
  intro H hCl m r_b
  obtain ⟨hrj_pos, hrj_le, _⟩ := Classical.choose_spec (negLog_haarExpJacobian_midpoint_convex L)
  have hmin_pos : 0 < min (Classical.choose (negLog_haarExpJacobian_midpoint_convex L))
      (1 / 512) := lt_min hrj_pos (by norm_num)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) + 1 := by
    have hsq : (Real.sqrt (m : ℝ)) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [sq_nonneg ((m : ℝ) - 1 / 2)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)] at habs
  have hprod_le : Real.sqrt (m : ℝ) * r_b ≤
      min (Classical.choose (negLog_haarExpJacobian_midpoint_convex L)) (1 / 512) / 2 := by
    dsimp only [r_b, cleanCollarChartRadius]
    have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith [hmin_pos.le, hsqrt_le]
  have h1 : Real.sqrt (m : ℝ) * r_b ≤
      Classical.choose (negLog_haarExpJacobian_midpoint_convex L) / 2 :=
    hprod_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : Real.sqrt (m : ℝ) * r_b < haarChartRadius H hCl := by
    have hlt_rj : Classical.choose (negLog_haarExpJacobian_midpoint_convex L) / 2 <
        Classical.choose (negLog_haarExpJacobian_midpoint_convex L) := by linarith
    exact (h1.trans_lt hlt_rj).trans_le hrj_le
  have h3 : Real.sqrt (m : ℝ) * r_b ≤ 1 / 1024 :=
    hprod_le.trans ((div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans
      (by norm_num))
  have h4 : r_b ≤ 1 / 1024 := by
    dsimp only [r_b, cleanCollarChartRadius]
    have hden_ge : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle1 : min (Classical.choose (negLog_haarExpJacobian_midpoint_convex L)) (1 / 512) /
        (2 * ((m : ℝ) + 1)) ≤ (1 / 512 : ℝ) / 2 := by
      refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) zero_lt_two hden_ge
    linarith
  exact ⟨h1, h2, h3, h4⟩

private lemma cubeIterIntegral_eq_boxIterIntegral_cccl :
    ∀ (D : ℕ) (a b : ℝ) (f : (Fin D → ℝ) → ℝ),
      cubeIterIntegral D a b f = boxIterIntegral D a b f
  | 0, _, _, _ => rfl
  | n + 1, a, b, f => by
      dsimp only [cubeIterIntegral, boxIterIntegral]
      congr 1
      funext x₀
      exact cubeIterIntegral_eq_boxIterIntegral_cccl n a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma boxIterIntegral_congr_on_box_cccl :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f g : (Fin n → ℝ) → ℝ},
      (∀ x : Fin n → ℝ, (∀ i : Fin n, x i ∈ Set.Icc a b) → f x = g x) →
      boxIterIntegral n a b f = boxIterIntegral n a b g
  | 0, _, _, _, _, _, hfg => hfg Fin.elim0 fun i ↦ i.elim0
  | d + 1, a, b, hab, f, g, hfg => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le hab] at hx₀
      exact boxIterIntegral_congr_on_box_cccl d hab fun xs hxs ↦
        hfg (Fin.cons x₀ xs) fun i ↦ Fin.cases hx₀ (fun j ↦ hxs j) i

private lemma abs_re_trace_mul_le_frob_mul_cccl {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (A * B)).re| ≤ frobNorm A * frobNorm B := by
  have heq : (Matrix.trace (A * B)).re = frobInner Aᴴ B := by
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose]
  rw [heq, ← frobNorm_conjTranspose A]
  by_cases hA0 : Aᴴ = 0
  · rw [hA0, frobNorm_zero, zero_mul]; unfold frobInner; simp
  · have hAp : 0 < frobNorm (Aᴴ) := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner (Aᴴ) B / frobNorm (Aᴴ) ^ 2
    have hnn : 0 ≤ frobInner (B - t • Aᴴ) (B - t • Aᴴ) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B (Aᴴ), frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner (Aᴴ) B -
          (t * frobInner (Aᴴ) B - t * (t * frobNorm (Aᴴ) ^ 2)) =
        frobNorm B ^ 2 - (frobInner (Aᴴ) B) ^ 2 / frobNorm (Aᴴ) ^ 2 := by
      dsimp [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm (Aᴴ)))
    have hdiv : (frobNorm B ^ 2 - (frobInner (Aᴴ) B) ^ 2 / frobNorm (Aᴴ) ^ 2) *
          frobNorm (Aᴴ) ^ 2 =
        (frobNorm (Aᴴ) * frobNorm B) ^ 2 - (frobInner (Aᴴ) B) ^ 2 := by
      field_simp [hAp.ne']
    have hsq : |frobInner (Aᴴ) B| ^ 2 ≤ (frobNorm (Aᴴ) * frobNorm B) ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (frobInner (Aᴴ) B),
      mul_nonneg (frobNorm_nonneg (Aᴴ)) (frobNorm_nonneg B)]

private lemma unitary_re_trace_sub_one_eq_neg_half_frob_sq {d : ℕ}
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (Matrix.trace (u.1 - 1)).re = -(1 / 2 : ℝ) * frobNorm (u.1 - 1) ^ 2 := by
  have h1 : frobNorm (u.1 - 1) ^ 2 = (Matrix.trace ((u.1 - 1)ᴴ * (u.1 - 1))).re := by
    rw [← frobInner_self_eq_frobNorm_sq]
    rfl
  have huu : u.1ᴴ * u.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2
  have hexp : (u.1 - 1)ᴴ * (u.1 - 1) = (1 : Matrix (Fin d) (Fin d) ℂ) + 1 - u.1ᴴ - u.1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, huu, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp; ring
  have htr_conj : (Matrix.trace u.1ᴴ).re = (Matrix.trace u.1).re := by
    unfold Matrix.trace Matrix.diag; simp
  have hlhs : (Matrix.trace (u.1 - 1)).re =
      (Matrix.trace u.1).re - (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re := by
    rw [Matrix.trace_sub, Complex.sub_re]
  have hrhs : (Matrix.trace ((u.1 - 1)ᴴ * (u.1 - 1))).re =
      2 * (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re - 2 * (Matrix.trace u.1).re := by
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.sub_re, Complex.add_re, htr_conj]
    ring
  linarith

private lemma frobNorm_unitary_mul_left_cccl {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (U.1 * M) = frobNorm M := by
  have hsq : frobNorm (U.1 * M) ^ 2 = frobNorm M ^ 2 := by
    have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U.1ᴴ) U.1 M, huu, Matrix.one_mul]
  nlinarith [frobNorm_nonneg (U.1 * M), frobNorm_nonneg M]

private lemma frobNorm_unitary_mul_right_cccl {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm (M * U.1) = frobNorm M := by
  rw [← frobNorm_conjTranspose (M * U.1), Matrix.conjTranspose_mul,
    frobNorm_unitary_mul_left_cccl ⟨U.1ᴴ, (U⁻¹).2⟩ Mᴴ, frobNorm_conjTranspose]

private lemma neg_matrixPlaq_clean_midpoint_strong_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Q : carrierRange L} (hQ : frobNorm (Q.1.1 - 1) ≤ 1 / 128)
    {r_b : ℝ} (hrb_norm : Real.sqrt (blockFibreLieDim L : ℝ) * r_b ≤ 1 / 1024)
    {x y : Fin (blockFibreLieDim L) → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-r_b) r_b) (hy : ∀ i, y i ∈ Set.Icc (-r_b) r_b) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let f := fun z : Fin (blockFibreLieDim L) → ℝ ↦
      -matrixPlaq L (Q * expEucl H hCl (WithLp.toLp 2 z))
    f (fun i ↦ (x i + y i) / 2) ≤
      (f x + f y) / 2 - (1 / 64 : ℝ) * ∑ i, (x i - y i) ^ 2 := by
  intro H hCl f
  let m := blockFibreLieDim L
  have hnorm_box : ∀ {z : Fin m → ℝ}, (∀ i, z i ∈ Set.Icc (-r_b) r_b) →
      ‖WithLp.toLp 2 z‖ ≤ Real.sqrt (m : ℝ) * r_b := by
    intro z hz
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hz0 : WithLp.toLp 2 z = 0 := by ext i; exact Fin.elim0 (hm0 ▸ i)
      rw [hz0, norm_zero, hm0, Nat.cast_zero, Real.sqrt_zero, zero_mul]
    · have hrb_nn : 0 ≤ r_b := by
        have h0 := hz ⟨0, hm_pos⟩; linarith [h0.1, h0.2]
      have hsq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_b) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        refine (Finset.sum_le_sum (g := fun _ ↦ r_b ^ 2) fun i _ ↦ ?_).trans ?_
        · have hi := hz i
          nlinarith [hi.1, hi.2, hrb_nn]
        · simp [Finset.sum_const, nsmul_eq_mul]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
  let mid : Fin m → ℝ := fun i ↦ (x i + y i) / 2
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_b) r_b := fun i ↦
    ⟨by dsimp [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp [mid]; linarith [(hx i).2, (hy i).2]⟩
  set xE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  set yE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
  set mE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 mid
  set dE : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • (xE - yE)
  have hxE_eq : xE = mE + dE := by ext i; dsimp [xE, yE, mE, dE, mid]; ring
  have hyE_eq : yE = mE - dE := by ext i; dsimp [xE, yE, mE, dE, mid]; ring
  have hxE_n : ‖xE‖ ≤ 1 / 1024 := (hnorm_box hx).trans hrb_norm
  have hyE_n : ‖yE‖ ≤ 1 / 1024 := (hnorm_box hy).trans hrb_norm
  have hmE_n : ‖mE‖ ≤ 1 / 1024 := (hnorm_box hmid_in).trans hrb_norm
  have hdE_n : ‖dE‖ ≤ 1 / 1024 := by
    dsimp only [dE]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_sub_le xE yE]
  have hdE_sq : ‖dE‖ ^ 2 = (1 / 4 : ℝ) * ∑ i : Fin m, (x i - y i) ^ 2 := by
    dsimp only [dE]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_pow, EuclideanSpace.real_norm_sq_eq]
    norm_num
    rfl
  set EM : H := expEucl H hCl mE
  set gp : H := EM⁻¹ * expEucl H hCl xE
  set gm : H := EM⁻¹ * expEucl H hCl yE
  have hgp_mul : EM * gp = expEucl H hCl xE := mul_inv_cancel_left EM _
  have hgm_mul : EM * gm = expEucl H hCl yE := mul_inv_cancel_left EM _
  have hcoe_mul : ∀ a b : H, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ ↦ rfl
  have hdiff_tr : f mid - (f x + f y) / 2 =
      (Matrix.trace ((Q * EM).1.1 * ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1))).re := by
    change (-matrixPlaq L (Q * EM)) -
        ((-matrixPlaq L (Q * expEucl H hCl xE)) + (-matrixPlaq L (Q * expEucl H hCl yE))) / 2 = _
    rw [← hgp_mul, ← hgm_mul, ← mul_assoc Q EM gp, ← mul_assoc Q EM gm]
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    dsimp only
    rw [hcoe_mul (Q * EM) gp, hcoe_mul (Q * EM) gm]
    have hm_alg : (Q * EM).1.1 * ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1) =
        (1 / 2 : ℝ) • ((Q * EM).1.1 * gp.1.1 + (Q * EM).1.1 * gm.1.1) - (Q * EM).1.1 := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
    rw [hm_alg, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    ring
  have hgp_lb : (1 / 2 : ℝ) * ‖dE‖ ≤ frobNorm (gp.1.1 - 1) := by
    have heq_f : frobNorm (gp.1.1 - 1) = frobNorm ((expEucl H hCl xE).1.1 - EM.1.1) := by
      have hm1 : EM.1.1 * (gp.1.1 - 1) = (expEucl H hCl xE).1.1 - EM.1.1 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← hcoe_mul EM gp, hgp_mul]
      rw [← hm1, frobNorm_unitary_mul_left_cccl EM.1]
    rw [heq_f]
    have hbi := (expEucl_biLipschitz_tenth H hCl (x₁ := xE) (x₂ := mE)
      (hxE_n.trans (by norm_num)) (hmE_n.trans (by norm_num))).1
    have hsub : xE - mE = dE := by rw [hxE_eq, add_sub_cancel_left]
    rwa [hsub] at hbi
  have hgm_lb : (1 / 2 : ℝ) * ‖dE‖ ≤ frobNorm (gm.1.1 - 1) := by
    have heq_f : frobNorm (gm.1.1 - 1) = frobNorm ((expEucl H hCl yE).1.1 - EM.1.1) := by
      have hm1 : EM.1.1 * (gm.1.1 - 1) = (expEucl H hCl yE).1.1 - EM.1.1 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← hcoe_mul EM gm, hgm_mul]
      rw [← hm1, frobNorm_unitary_mul_left_cccl EM.1]
    rw [heq_f]
    have hbi := (expEucl_biLipschitz_tenth H hCl (x₁ := yE) (x₂ := mE)
      (hyE_n.trans (by norm_num)) (hmE_n.trans (by norm_num))).1
    have hsub : ‖yE - mE‖ = ‖dE‖ := by
      have hs : yE - mE = -dE := by rw [hyE_eq]; abel
      rw [hs, norm_neg]
    rwa [hsub] at hbi
  have hlead_le : (Matrix.trace ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1)).re ≤
      -(1 / 8 : ℝ) * ‖dE‖ ^ 2 := by
    have halg : (1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1 =
        (1 / 2 : ℝ) • ((gp.1.1 - 1) + (gm.1.1 - 1)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul]
      split_ifs <;> push_cast <;> ring
    rw [halg, Matrix.trace_smul, Matrix.trace_add, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, unitary_re_trace_sub_one_eq_neg_half_frob_sq gp.1,
      unitary_re_trace_sub_one_eq_neg_half_frob_sq gm.1]
    have hsq_p : ((1 / 2 : ℝ) * ‖dE‖) ^ 2 ≤ frobNorm (gp.1.1 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgp_lb 2
    have hsq_m : ((1 / 2 : ℝ) * ‖dE‖) ^ 2 ≤ frobNorm (gm.1.1 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgm_lb 2
    nlinarith
  set M_mat : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (chartToLie H hCl mE).1
  set Hd_mat : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (chartToLie H hCl dE).1
  have hM_f : frobNorm M_mat = ‖mE‖ := frobNorm_chartToLie H hCl mE
  have hHd_f : frobNorm Hd_mat = ‖dE‖ := frobNorm_chartToLie H hCl dE
  have hgp_mat : gp.1.1 = NormedSpace.exp (-M_mat) * NormedSpace.exp (M_mat + Hd_mat) := by
    have hinv : (EM⁻¹).1.1 = NormedSpace.exp (-M_mat) := by
      rw [← expEucl_neg H hCl mE]
      unfold expEucl expLie
      rw [map_neg]
      rfl
    have hx_mat : (expEucl H hCl xE).1.1 = NormedSpace.exp (M_mat + Hd_mat) := by
      rw [hxE_eq]
      unfold expEucl expLie
      rw [map_add]
      rfl
    change (EM⁻¹).1.1 * (expEucl H hCl xE).1.1 = _
    rw [hinv, hx_mat]
  have hgm_mat : gm.1.1 = NormedSpace.exp (-M_mat) * NormedSpace.exp (M_mat + (-Hd_mat)) := by
    have hinv : (EM⁻¹).1.1 = NormedSpace.exp (-M_mat) := by
      rw [← expEucl_neg H hCl mE]
      unfold expEucl expLie
      rw [map_neg]
      rfl
    have hy_mat : (expEucl H hCl yE).1.1 = NormedSpace.exp (M_mat + (-Hd_mat)) := by
      rw [hyE_eq, sub_eq_add_neg]
      unfold expEucl expLie
      rw [map_add, map_neg]
      rfl
    change (EM⁻¹).1.1 * (expEucl H hCl yE).1.1 = _
    rw [hinv, hy_mat]
  have havg_frob : frobNorm ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1) ≤ 4 * ‖dE‖ ^ 2 := by
    have hM10 : frobNorm M_mat ≤ 1 / 10 := by rw [hM_f]; linarith
    have hH10 : frobNorm Hd_mat ≤ 1 / 10 := by rw [hHd_f]; linarith
    have hnH10 : frobNorm (-Hd_mat) ≤ 1 / 10 := by rw [frobNorm_neg]; exact hH10
    have hp1 := exp_add_sub_first_order_le hM10 hH10
    have hm1 := exp_add_sub_first_order_le hM10 hnH10
    rw [frobNorm_neg] at hm1
    have had_neg : adIntegral M_mat (-Hd_mat) = -adIntegral M_mat Hd_mat := by
      have hsm := adIntegral_smul M_mat (-1 : ℝ) Hd_mat
      simpa using hsm
    set Rp := NormedSpace.exp (-M_mat) * NormedSpace.exp (M_mat + Hd_mat) - 1 -
      adIntegral M_mat Hd_mat
    set Rm := NormedSpace.exp (-M_mat) * NormedSpace.exp (M_mat + (-Hd_mat)) - 1 -
      adIntegral M_mat (-Hd_mat)
    have hid : (1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1 = (1 / 2 : ℝ) • (Rp + Rm) := by
      rw [hgp_mat, hgm_mat]
      dsimp only [Rp, Rm]
      rw [had_neg]
      ext i j; simp; ring
    rw [hid]
    have hsm_norm : frobNorm ((1 / 2 : ℝ) • (Rp + Rm)) ≤
        (1 / 2 : ℝ) * (frobNorm Rp + frobNorm Rm) := by
      have h1 : frobNorm ((1 / 2 : ℝ) • (Rp + Rm)) = (1 / 2 : ℝ) * frobNorm (Rp + Rm) := by
        rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (frobNorm_add_le Rp Rm) (by norm_num)
    rw [hHd_f] at hp1 hm1
    linarith
  have hQEM_le : frobNorm ((Q * EM).1.1 - 1) ≤ 1 / 64 := by
    have hsplit : (Q * EM).1.1 - 1 = (Q.1.1 - 1) * EM.1.1 + (EM.1.1 - 1) := by
      change Q.1.1 * EM.1.1 - 1 = _
      rw [Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [hsplit]
    refine (frobNorm_add_le ((Q.1.1 - 1) * EM.1.1) (EM.1.1 - 1)).trans ?_
    rw [frobNorm_unitary_mul_right_cccl (Q.1.1 - 1) EM.1]
    have hEM1 : frobNorm (EM.1.1 - 1) ≤ (3 / 2 : ℝ) * ‖mE‖ :=
      expEucl_sub_one_le H hCl (hmE_n.trans (by norm_num))
    linarith
  have herr_le : |(Matrix.trace (((Q * EM).1.1 - 1) *
      ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1))).re| ≤ (1 / 16 : ℝ) * ‖dE‖ ^ 2 := by
    refine (abs_re_trace_mul_le_frob_mul_cccl _ _).trans ?_
    have hm := mul_le_mul hQEM_le havg_frob (frobNorm_nonneg _) (by norm_num)
    linarith
  have htot_split : (Matrix.trace ((Q * EM).1.1 *
        ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1))).re =
      (Matrix.trace ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1)).re +
      (Matrix.trace (((Q * EM).1.1 - 1) *
        ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - 1))).re := by
    rw [← Complex.add_re, ← Matrix.trace_add]
    congr 2
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have hfinal : f mid - (f x + f y) / 2 ≤ -(1 / 64 : ℝ) * ∑ i : Fin m, (x i - y i) ^ 2 := by
    rw [hdiff_tr, htot_split]
    have hhi := (abs_le.mp herr_le).2
    linarith [hlead_le, hhi, hdE_sq]
  linarith

private lemma shiftSite4D_blockSite4D_false_cccl {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_cccl {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    rw [Function.update_eq_self]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_cccl z (hb rfl)

private lemma frobNorm_sub_mul_carrier_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (A B C D : carrierRange L) :
    frobNorm ((A * C).1.1 - (B * D).1.1) ≤
      frobNorm (A.1.1 - B.1.1) + frobNorm (C.1.1 - D.1.1) := by
  have hid : A.1.1 * C.1.1 - B.1.1 * D.1.1 =
      A.1.1 * (C.1.1 - D.1.1) + (A.1.1 - B.1.1) * D.1.1 := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  change frobNorm (A.1.1 * C.1.1 - B.1.1 * D.1.1) ≤ _
  rw [hid]
  have h1 := frobNorm_add_le (A.1.1 * (C.1.1 - D.1.1)) ((A.1.1 - B.1.1) * D.1.1)
  rw [frobNorm_unitary_mul_left_cccl A.1 (C.1.1 - D.1.1),
    frobNorm_unitary_mul_right_cccl (A.1.1 - B.1.1) D.1] at h1
  linarith

private lemma fwdTransPath_frob_diff_le_four_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → carrierRange L} (w : Site4D Nc) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = w →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ).1.1 -
      (fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ).1.1) ≤ 4 * δ := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 := condStepSite_blockSite4D_false_cccl (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
    (η (σ 0)) (fun _ ↦ rfl)
  have hs1 := condStepSite_blockSite4D_false_cccl (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
    (η (σ 1)) h1_ζ
  have hs2 := condStepSite_blockSite4D_false_cccl (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
    (η (σ 2)) h2_ζ
  have hstep : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      frobNorm ((condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b).1.1 -
        (condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b).1.1) ≤ δ := fun ζ ν b ↦ by
    cases b
    · dsimp only [condStepHol, Bool.cond_false]
      rw [sub_self, frobNorm_zero]; exact hδ
    · dsimp only [condStepHol, Bool.cond_true]
      exact hU _ (fineBlock4D_blockSite4D hNf w ζ)
  unfold fwdTransPath
  dsimp only
  rw [hy0, hs0, hs1, hs2]
  have m1 := frobNorm_sub_mul_carrier_cccl L
    (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)))
    (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)))
    (condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    (condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
  have m2 := frobNorm_sub_mul_carrier_cccl L
    (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    (condStepHol U₁ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    (condStepHol U₂ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
  have m3 := frobNorm_sub_mul_carrier_cccl L
    (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)) *
      condStepHol U₁ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)) *
      condStepHol U₂ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    (condStepHol U₁ (blockSite4D w ζ3) (σ 3) (η (σ 3)))
    (condStepHol U₂ (blockSite4D w ζ3) (σ 3) (η (σ 3)))
  linarith [hstep ζ0 (σ 0) (η (σ 0)), hstep ζ1 (σ 1) (η (σ 1)),
    hstep ζ2 (σ 2) (η (σ 2)), hstep ζ3 (σ 3) (η (σ 3))]

private lemma stapledPathHolonomy_frob_diff_le_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → carrierRange L} (ℓ : Link4D Nc)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ₁)
    (h2 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ₂)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 -
      (stapledPathHolonomy U₂ ℓ η σ).1.1) ≤ 6 * δ₁ + 4 * δ₂ := by
  have hη0 : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hf1 := fwdTransPath_frob_diff_le_four_cccl L hNf ℓ.1 hδ₁ h1 η σ
  have hf2 := fwdTransPath_frob_diff_le_four_cccl L hNf (shiftSite4D ℓ.1 ℓ.2) hδ₂ h2 η σ
  have hl1 : frobNorm ((U₁ (blockSite4D ℓ.1 η, ℓ.2)).1.1 -
      (U₂ (blockSite4D ℓ.1 η, ℓ.2)).1.1) ≤ δ₁ :=
    h1 _ (fineBlock4D_blockSite4D hNf ℓ.1 η)
  have hl2 : frobNorm ((U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1 -
      (U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1) ≤ δ₁ := by
    rw [shiftSite4D_blockSite4D_false_cccl ℓ.1 hη0]
    exact h1 _ (fineBlock4D_blockSite4D hNf ℓ.1 _)
  have hlong := frobNorm_sub_mul_carrier_cccl L
    (U₁ (blockSite4D ℓ.1 η, ℓ.2)) (U₂ (blockSite4D ℓ.1 η, ℓ.2))
    (U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
    (U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
  have hstart : frobNorm ((stapledStartFactor U₁ ℓ η σ).1.1 -
      (stapledStartFactor U₂ ℓ η σ).1.1) ≤ 6 * δ₁ := by
    have htot := frobNorm_sub_mul_carrier_cccl L
      (fwdTransPath U₁ (dblSite4D ℓ.1) η σ) (fwdTransPath U₂ (dblSite4D ℓ.1) η σ)
      (longTwoStep U₁ (blockSite4D ℓ.1 η) ℓ.2) (longTwoStep U₂ (blockSite4D ℓ.1 η) ℓ.2)
    unfold stapledStartFactor longTwoStep
    unfold longTwoStep at htot
    linarith
  have hend : frobNorm (((stapledEndFactor U₁ ℓ η σ)⁻¹).1.1 -
      ((stapledEndFactor U₂ ℓ η σ)⁻¹).1.1) ≤ 4 * δ₂ := by
    have hinv : frobNorm (((stapledEndFactor U₁ ℓ η σ)⁻¹).1.1 -
        ((stapledEndFactor U₂ ℓ η σ)⁻¹).1.1) =
        frobNorm ((stapledEndFactor U₁ ℓ η σ).1.1 - (stapledEndFactor U₂ ℓ η σ).1.1) := by
      change frobNorm ((stapledEndFactor U₁ ℓ η σ).1.1ᴴ -
        (stapledEndFactor U₂ ℓ η σ).1.1ᴴ) = _
      rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    rw [hinv]
    exact hf2
  rw [stapledPathHolonomy_eq_start_mul_end_inv U₁, stapledPathHolonomy_eq_start_mul_end_inv U₂]
  have hmul := frobNorm_sub_mul_carrier_cccl L
    (stapledStartFactor U₁ ℓ η σ) (stapledStartFactor U₂ ℓ η σ)
    (stapledEndFactor U₁ ℓ η σ)⁻¹ (stapledEndFactor U₂ ℓ η σ)⁻¹
  linarith

private lemma abs_exp_sub_one_le_two_cccl {u : ℝ} (hu : |u| ≤ 1 / 4) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hlo : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos_den : 0 < 1 - u := by linarith [(abs_le.mp hu).2]
  have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hhi : Real.exp u ≤ 1 + 2 * |u| := by
    have hm := mul_le_mul_of_nonneg_left hneg (Real.exp_pos u).le
    rw [hexp_inv] at hm
    have h1 : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos_den).mpr (by linarith)
    refine h1.trans ?_
    rw [div_le_iff₀ hpos_den]
    have habs := abs_le.mp hu
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]; nlinarith
    · rw [abs_of_nonpos hu0]; nlinarith
  rw [abs_le]
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hhi ⊢; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hu0] at hhi ⊢; exact ⟨by linarith, by linarith⟩

private lemma abs_exp_mixed_pt_le_cccl {u w z ε₁ ε₂ ε₁₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (_hε₂ : 0 ≤ ε₂) (_hε₁₂ : 0 ≤ ε₁₂)
    (h1 : ε₁ ≤ 1 / 8) (h2 : ε₂ ≤ 1 / 8) (h12 : ε₁₂ ≤ 1 / 16)
    (hu : |u| ≤ ε₁) (hw : |w| ≤ ε₂) (hz : |z - u - w| ≤ ε₁₂) :
    |Real.exp z - Real.exp u - Real.exp w + 1| ≤ 4 * ε₁₂ + 4 * ε₁ * ε₂ := by
  have hid : Real.exp z - Real.exp u - Real.exp w + 1 =
      Real.exp (u + w) * (Real.exp (z - u - w) - 1) +
        (Real.exp u - 1) * (Real.exp w - 1) := by
    have hz_eq : Real.exp z = Real.exp ((u + w) + (z - u - w)) := by congr 1; ring
    have huw_eq : Real.exp (u + w) = Real.exp u * Real.exp w := Real.exp_add u w
    rw [hz_eq, Real.exp_add, huw_eq]
    ring
  rw [hid]
  have hu_e : |Real.exp u - 1| ≤ 2 * ε₁ :=
    (abs_exp_sub_one_le_two_cccl (hu.trans (by linarith))).trans (by linarith)
  have hw_e : |Real.exp w - 1| ≤ 2 * ε₂ :=
    (abs_exp_sub_one_le_two_cccl (hw.trans (by linarith))).trans (by linarith)
  have hzw_e : |Real.exp (z - u - w) - 1| ≤ 2 * ε₁₂ :=
    (abs_exp_sub_one_le_two_cccl (hz.trans (by linarith))).trans (by linarith)
  have hexp_uw : Real.exp (u + w) ≤ 2 := by
    have huw : |u + w| ≤ 1 / 4 := (abs_add_le u w).trans (by linarith)
    have he := abs_exp_sub_one_le_two_cccl huw
    linarith [(abs_le.mp he).2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm1 : Real.exp (u + w) * |Real.exp (z - u - w) - 1| ≤ 2 * (2 * ε₁₂) :=
    mul_le_mul hexp_uw hzw_e (abs_nonneg _) zero_le_two
  have hm2 : |Real.exp u - 1| * |Real.exp w - 1| ≤ (2 * ε₁) * (2 * ε₂) :=
    mul_le_mul hu_e hw_e (abs_nonneg _) (by positivity)
  linarith

private lemma abs_log_one_add_le_two_cccl {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hhi : Real.log (1 + u) ≤ 2 * |u| := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 := (Real.log_le_iff_le_exp hu_pos).mpr h1
    linarith [le_abs_self u, abs_nonneg u]
  have hlo : -(2 * |u|) ≤ Real.log (1 + u) := by
    have hinv_le : 1 / (1 + u) ≤ 1 + 2 * |u| := by
      rw [div_le_iff₀ hu_pos]
      have habs := abs_le.mp hu
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]; nlinarith
      · rw [abs_of_nonpos hu0]; nlinarith
    have hexp_le : 1 / (1 + u) ≤ Real.exp (2 * |u|) :=
      hinv_le.trans (by linarith [Real.add_one_le_exp (2 * |u|)])
    have hlog_inv := (Real.log_le_iff_le_exp (one_div_pos.mpr hu_pos)).mpr hexp_le
    rw [one_div, Real.log_inv] at hlog_inv
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma abs_log_one_add_ratio_mixedDiff_le_cccl
    {R ε₁ ε₂ ε₁₂ a₁ a₂ a₁₂ b₁ b₂ b₁₂ : ℝ}
    (hR : 0 ≤ R) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₁₂ : 0 ≤ ε₁₂)
    (h1 : ε₁ ≤ 1 / 8) (h2 : ε₂ ≤ 1 / 8) (h12 : ε₁₂ ≤ 1 / 16)
    (hsmall : R * (1 + R) * (320 * ε₁₂ + 636 * ε₁ * ε₂) ≤ 1 / 2)
    (ha₁ : |a₁ - 1| ≤ 2 * ε₁) (hb₁ : |b₁ - 1| ≤ 2 * ε₁)
    (ha₂ : |a₂ - 1| ≤ 2 * ε₂) (hb₂ : |b₂ - 1| ≤ 2 * ε₂)
    (ha₁₂ : |a₁₂ - a₁ - a₂ + 1| ≤ 4 * ε₁₂ + 4 * ε₁ * ε₂)
    (hb₁₂ : |b₁₂ - b₁ - b₂ + 1| ≤ 4 * ε₁₂ + 4 * ε₁ * ε₂) :
    |((Real.log (1 + R * (a₁₂ / b₁₂)) - Real.log (1 + R * (a₂ / b₂))) -
      (Real.log (1 + R * (a₁ / b₁)) - Real.log (1 + R)))| ≤
      2 * R * (1 + R) * (320 * ε₁₂ + 636 * ε₁ * ε₂) := by
  have hb₁_b : 3 / 4 ≤ b₁ ∧ b₁ ≤ 5 / 4 :=
    ⟨by linarith [(abs_le.mp hb₁).1], by linarith [(abs_le.mp hb₁).2]⟩
  have hb₂_b : 3 / 4 ≤ b₂ ∧ b₂ ≤ 5 / 4 :=
    ⟨by linarith [(abs_le.mp hb₂).1], by linarith [(abs_le.mp hb₂).2]⟩
  have ha₁_b : 3 / 4 ≤ a₁ ∧ a₁ ≤ 5 / 4 :=
    ⟨by linarith [(abs_le.mp ha₁).1], by linarith [(abs_le.mp ha₁).2]⟩
  have ha₂_b : 3 / 4 ≤ a₂ ∧ a₂ ≤ 5 / 4 :=
    ⟨by linarith [(abs_le.mp ha₂).1], by linarith [(abs_le.mp ha₂).2]⟩
  have h12_cap : 4 * ε₁₂ + 4 * ε₁ * ε₂ ≤ 5 / 16 := by
    have he12 : ε₁ * ε₂ ≤ (1 / 8 : ℝ) * (1 / 8) := mul_le_mul h1 h2 hε₂ (by norm_num)
    linarith
  have hb₁₂_lo : 3 / 16 ≤ b₁₂ := by linarith [(abs_le.mp hb₁₂).1, hb₁_b.1, hb₂_b.1]
  have ha₁₂_lo : 3 / 16 ≤ a₁₂ := by linarith [(abs_le.mp ha₁₂).1, ha₁_b.1, ha₂_b.1]
  let q₁₀ := a₁ / b₁
  let q₀₁ := a₂ / b₂
  let q₁₁ := a₁₂ / b₁₂
  have hq₁₀_pos : 0 < q₁₀ := div_pos (by linarith) (by linarith)
  have hq₀₁_pos : 0 < q₀₁ := div_pos (by linarith) (by linarith)
  have hq₁₁_pos : 0 < q₁₁ := div_pos (by linarith) (by linarith)
  have hq₁₀_diff : |q₁₀ - 1| ≤ 6 * ε₁ := by
    dsimp only [q₁₀]
    rw [div_sub_one (by linarith : b₁ ≠ 0), abs_div, abs_of_pos (by linarith : 0 < b₁),
      div_le_iff₀ (by linarith : 0 < b₁)]
    have hnum : |a₁ - b₁| ≤ 4 * ε₁ := by
      have hid : a₁ - b₁ = (a₁ - 1) - (b₁ - 1) := by ring
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hb₁_b.1 (by positivity : 0 ≤ 6 * ε₁)
    linarith
  have hq₀₁_diff : |q₀₁ - 1| ≤ 6 * ε₂ := by
    dsimp only [q₀₁]
    rw [div_sub_one (by linarith : b₂ ≠ 0), abs_div, abs_of_pos (by linarith : 0 < b₂),
      div_le_iff₀ (by linarith : 0 < b₂)]
    have hnum : |a₂ - b₂| ≤ 4 * ε₂ := by
      have hid : a₂ - b₂ = (a₂ - 1) - (b₂ - 1) := by ring
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hb₂_b.1 (by positivity : 0 ≤ 6 * ε₂)
    linarith
  have hq_mix : |q₁₁ - q₁₀ - q₀₁ + 1| ≤ 320 * ε₁₂ + 600 * ε₁ * ε₂ := by
    dsimp only [q₁₁, q₁₀, q₀₁]
    have hb₁_pos : 0 < b₁ := by linarith [hb₁_b.1]
    have hb₂_pos : 0 < b₂ := by linarith [hb₂_b.1]
    have hb₁₂_pos : 0 < b₁₂ := by linarith [hb₁₂_lo]
    have ha₁_pos : 0 < a₁ := by linarith [ha₁_b.1]
    have ha₂_pos : 0 < a₂ := by linarith [ha₂_b.1]
    have hden_pos : 0 < b₁₂ * b₁ * b₂ := mul_pos (mul_pos hb₁₂_pos hb₁_pos) hb₂_pos
    have hden_ge : (1 / 10 : ℝ) ≤ b₁₂ * b₁ * b₂ := by
      have hm1 : (3 / 4 : ℝ) * (3 / 4) ≤ b₁ * b₂ :=
        mul_le_mul hb₁_b.1 hb₂_b.1 (by norm_num) hb₁_pos.le
      have hm2 : (3 / 16 : ℝ) * ((3 / 4) * (3 / 4)) ≤ b₁₂ * (b₁ * b₂) :=
        mul_le_mul hb₁₂_lo hm1 (by norm_num) hb₁₂_pos.le
      linarith
    have hfrac : a₁₂ / b₁₂ - a₁ / b₁ - a₂ / b₂ + 1 =
        (a₁₂ * b₁ * b₂ - a₁ * b₁₂ * b₂ - a₂ * b₁₂ * b₁ + b₁₂ * b₁ * b₂) /
          (b₁₂ * b₁ * b₂) := by
      field_simp [hb₁₂_pos.ne', hb₁_pos.ne', hb₂_pos.ne']
    rw [hfrac, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    set da₁ := a₁ - 1
    set da₂ := a₂ - 1
    set da₁₂ := a₁₂ - a₁ - a₂ + 1
    set db₁ := b₁ - 1
    set db₂ := b₂ - 1
    set db₁₂ := b₁₂ - b₁ - b₂ + 1
    have hpoly : a₁₂ * b₁ * b₂ - a₁ * b₁₂ * b₂ - a₂ * b₁₂ * b₁ + b₁₂ * b₁ * b₂ =
        da₁₂ * (b₁ * b₂) + db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁) +
          db₁ * db₂ * (2 + db₁ + db₂) - da₁ * db₂ * (1 + db₂) -
          da₂ * db₁ * (1 + db₁) := by
      dsimp only [da₁, da₂, da₁₂, db₁, db₂, db₁₂]; ring
    rw [hpoly]
    have p1 : b₁ * b₂ ≤ 2 :=
      (mul_le_mul hb₁_b.2 hb₂_b.2 hb₂_pos.le (by norm_num)).trans (by norm_num)
    have p2 : a₁ * b₂ ≤ 2 :=
      (mul_le_mul ha₁_b.2 hb₂_b.2 hb₂_pos.le (by norm_num)).trans (by norm_num)
    have p3 : a₂ * b₁ ≤ 2 :=
      (mul_le_mul ha₂_b.2 hb₁_b.2 hb₁_pos.le (by norm_num)).trans (by norm_num)
    have hc1 : |b₁ * b₂| ≤ 2 := by
      rw [abs_of_pos (mul_pos hb₁_pos hb₂_pos)]; exact p1
    have hc2 : |b₁ * b₂ - a₁ * b₂ - a₂ * b₁| ≤ 6 := by
      have q1 : 0 ≤ b₁ * b₂ := (mul_pos hb₁_pos hb₂_pos).le
      have q2 : 0 ≤ a₁ * b₂ := (mul_pos ha₁_pos hb₂_pos).le
      have q3 : 0 ≤ a₂ * b₁ := (mul_pos ha₂_pos hb₁_pos).le
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hc3 : |2 + db₁ + db₂| ≤ 3 := by
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp hb₁).1, (abs_le.mp hb₂).1],
             by linarith [(abs_le.mp hb₁).2, (abs_le.mp hb₂).2]⟩
    have hc4 : |1 + db₂| ≤ 2 := by
      rw [show 1 + db₂ = b₂ by dsimp [db₂]; ring, abs_of_pos hb₂_pos]; linarith [hb₂_b.2]
    have hc5 : |1 + db₁| ≤ 2 := by
      rw [show 1 + db₁ = b₁ by dsimp [db₁]; ring, abs_of_pos hb₁_pos]; linarith [hb₁_b.2]
    have t1 : |da₁₂ * (b₁ * b₂)| ≤ 2 * (4 * ε₁₂ + 4 * ε₁ * ε₂) := by
      rw [abs_mul]
      exact (mul_le_mul ha₁₂ hc1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t2 : |db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁)| ≤ 6 * (4 * ε₁₂ + 4 * ε₁ * ε₂) := by
      rw [abs_mul]
      exact (mul_le_mul hb₁₂ hc2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t3 : |db₁ * db₂ * (2 + db₁ + db₂)| ≤ 12 * (ε₁ * ε₂) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hb₁ hb₂ (abs_nonneg _) (by positivity))
        hc3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t4 : |da₁ * db₂ * (1 + db₂)| ≤ 8 * (ε₁ * ε₂) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul ha₁ hb₂ (abs_nonneg _) (by positivity))
        hc4 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t5 : |da₂ * db₁ * (1 + db₁)| ≤ 8 * (ε₁ * ε₂) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul ha₂ hb₁ (abs_nonneg _) (by positivity))
        hc5 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have w1 := abs_sub_le
      (da₁₂ * (b₁ * b₂) + db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁) +
        db₁ * db₂ * (2 + db₁ + db₂) - da₁ * db₂ * (1 + db₂)) 0
      (da₂ * db₁ * (1 + db₁))
    simp only [sub_zero, zero_sub, abs_neg] at w1
    have w2 := abs_sub_le
      (da₁₂ * (b₁ * b₂) + db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁) +
        db₁ * db₂ * (2 + db₁ + db₂)) 0 (da₁ * db₂ * (1 + db₂))
    simp only [sub_zero, zero_sub, abs_neg] at w2
    have w3 := abs_add_le
      (da₁₂ * (b₁ * b₂) + db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁))
      (db₁ * db₂ * (2 + db₁ + db₂))
    have w4 := abs_add_le (da₁₂ * (b₁ * b₂)) (db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁))
    have hnum_tot : |da₁₂ * (b₁ * b₂) + db₁₂ * (b₁ * b₂ - a₁ * b₂ - a₂ * b₁) +
        db₁ * db₂ * (2 + db₁ + db₂) - da₁ * db₂ * (1 + db₂) -
        da₂ * db₁ * (1 + db₁)| ≤ 32 * ε₁₂ + 60 * ε₁ * ε₂ := by
      linarith
    have hmul_den := mul_le_mul_of_nonneg_left hden_ge
      (by positivity : 0 ≤ 320 * ε₁₂ + 600 * ε₁ * ε₂)
    linarith
  have hq_prod : |q₁₁ - q₁₀ * q₀₁| ≤ 320 * ε₁₂ + 636 * ε₁ * ε₂ := by
    have hid : q₁₁ - q₁₀ * q₀₁ = (q₁₁ - q₁₀ - q₀₁ + 1) - (q₁₀ - 1) * (q₀₁ - 1) := by ring
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hm := mul_le_mul hq₁₀_diff hq₀₁_diff (abs_nonneg _) (by positivity)
    linarith
  let D_den := (1 + R * q₁₀) * (1 + R * q₀₁)
  have hD_ge1 : 1 ≤ D_den := by
    have h1 : 0 ≤ R * q₁₀ := mul_nonneg hR hq₁₀_pos.le
    have h2 : 0 ≤ R * q₀₁ := mul_nonneg hR hq₀₁_pos.le
    have h3 : 0 ≤ (R * q₁₀) * (R * q₀₁) := mul_nonneg h1 h2
    have hexp : D_den = 1 + R * q₁₀ + R * q₀₁ + (R * q₁₀) * (R * q₀₁) := by
      dsimp only [D_den]; ring
    linarith
  let u := ((1 + R * q₁₁) * (1 + R)) / D_den - 1
  have hu_eq : u = R * ((q₁₁ - q₁₀ - q₀₁ + 1) + R * (q₁₁ - q₁₀ * q₀₁)) / D_den := by
    dsimp only [u, D_den]
    field_simp [(by linarith : (1 + R * q₁₀) * (1 + R * q₀₁) ≠ 0)]
    ring
  have hu_abs : |u| ≤ R * (1 + R) * (320 * ε₁₂ + 636 * ε₁ * ε₂) := by
    rw [hu_eq, abs_div, abs_of_pos (by linarith : 0 < D_den),
      div_le_iff₀ (by linarith : 0 < D_den), abs_mul, abs_of_nonneg hR]
    have hnum_u : |(q₁₁ - q₁₀ - q₀₁ + 1) + R * (q₁₁ - q₁₀ * q₀₁)| ≤
        (1 + R) * (320 * ε₁₂ + 636 * ε₁ * ε₂) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hR]
      have hm := mul_le_mul_of_nonneg_left hq_prod hR
      have hm0 : 320 * ε₁₂ + 600 * ε₁ * ε₂ ≤ 320 * ε₁₂ + 636 * ε₁ * ε₂ := by
        linarith [mul_nonneg hε₁ hε₂]
      linarith [hq_mix]
    have hm1 := mul_le_mul_of_nonneg_left hnum_u hR
    have hm2 := mul_le_mul_of_nonneg_left hD_ge1
      (by positivity : 0 ≤ R * (1 + R) * (320 * ε₁₂ + 636 * ε₁ * ε₂))
    linarith
  have hlog_eq : (Real.log (1 + R * q₁₁) - Real.log (1 + R * q₀₁)) -
      (Real.log (1 + R * q₁₀) - Real.log (1 + R)) = Real.log (1 + u) := by
    have h1u : 1 + u = ((1 + R * q₁₁) * (1 + R)) / D_den := by dsimp [u]; ring
    rw [h1u]
    have p11 : 0 < 1 + R * q₁₁ := by linarith [mul_nonneg hR hq₁₁_pos.le]
    have p01 : 0 < 1 + R * q₀₁ := by linarith [mul_nonneg hR hq₀₁_pos.le]
    have p10 : 0 < 1 + R * q₁₀ := by linarith [mul_nonneg hR hq₁₀_pos.le]
    have p00 : 0 < 1 + R := by linarith
    dsimp only [D_den]
    rw [Real.log_div (mul_pos p11 p00).ne' (mul_pos p10 p01).ne',
      Real.log_mul p11.ne' p00.ne', Real.log_mul p10.ne' p01.ne']
    ring
  rw [hlog_eq]
  exact (abs_log_one_add_le_two_cccl (hu_abs.trans hsmall)).trans (by linarith)

private def cleanCollarGapRadius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  min (cleanCollarChartRadius L / 2)
    (Classical.choose (exists_ball_subset_exp_lieTangent
      (carrierRange L) (isClosed_carrierRange L)) / 2)

private lemma cleanCollarGapRadius_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < cleanCollarGapRadius L ∧
    cleanCollarGapRadius L ≤ cleanCollarChartRadius L / 2 ∧
    cleanCollarGapRadius L ≤ 1 / 2048 := by
  have hr_b := cleanCollarChartRadius_pos L
  have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent
    (carrierRange L) (isClosed_carrierRange L))).1
  have hrb_1024 := (cleanCollarChartRadius_bounds L).2.2.2
  refine ⟨lt_min (by positivity) (by positivity), min_le_left _ _, ?_⟩
  exact (min_le_left _ _).trans (by linarith)

/-- Group-intrinsic clean-collar path alignment radius `ε_collar(L) > 0` around a reference
    carrier element `P_0 ∈ carrierRange L`. -/
def cleanCollarPathRadius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  (cleanCollarGapRadius L) ^ 2 / (32 * Real.sqrt (L.repDim : ℝ))

private lemma cleanCollarPathRadius_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < cleanCollarPathRadius L ∧ cleanCollarPathRadius L ≤ 1 / 128 := by
  obtain ⟨hgp, _, hgp_le⟩ := cleanCollarGapRadius_props L
  have hd_pos : 0 < L.repDim := lt_of_lt_of_le zero_lt_two L.hrepDim
  have hd1 : (1 : ℝ) ≤ Real.sqrt (L.repDim : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hd_pos
  refine ⟨div_pos (pow_pos hgp 2) (by positivity), ?_⟩
  unfold cleanCollarPathRadius
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * Real.sqrt (L.repDim : ℝ))]
  have hsq : (cleanCollarGapRadius L) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hgp.le hgp_le 2
  nlinarith

private def tail_ratio_ceiling_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let r_g := cleanCollarGapRadius L
  let c_g := (7 / 16 : ℝ) * r_g ^ 2
  (Real.exp ((9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) / (haarChartConst H hCl * r_g ^ m)) *
    ((((m + 2).factorial : ℕ) : ℝ) / (c_g ^ (m + 2)))

/-- Group-intrinsic linear-in-`a` clean-collar cross-Lipschitz constant `C_ker_clean(L) > 0`
    for `-Real.log (stapledLinkKer ...)` across a single coarse link `ℓ`. -/
def cleanStapledKerCrossConst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  let sd := Real.sqrt (L.repDim : ℝ)
  let R_max := tail_ratio_ceiling_const L
  max (48 * sd * (1 + 2 * sd * Real.exp (40 * sd)))
    (48 * sd + 432 + 2 * R_max * (1 + R_max) * (7680 * sd + 30528 * (L.repDim : ℝ)))

/-- Positivity of `cleanStapledKerCrossConst L`. -/
theorem cleanStapledKerCrossConst_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < cleanStapledKerCrossConst L := by
  unfold cleanStapledKerCrossConst
  have hsd : 0 < Real.sqrt (L.repDim : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim))
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma boxIterIntegral_const_cccl :
    ∀ (D : ℕ) {a b : ℝ}, a ≤ b → ∀ c : ℝ,
      boxIterIntegral D a b (fun _ ↦ c) = c * (b - a) ^ D
  | 0, _, _, _, c => by simp [boxIterIntegral]
  | n + 1, a, b, hab, c => by
      dsimp only [boxIterIntegral]
      have hih : (fun _x₀ : ℝ ↦ boxIterIntegral n a b (fun _xs ↦ c)) =
          fun _ ↦ c * (b - a) ^ n :=
        funext fun _ ↦ boxIterIntegral_const_cccl n hab c
      rw [hih, intervalIntegral.integral_const, smul_eq_mul, pow_succ]
      ring

private lemma boxIterIntegral_subbox_ge_const_cccl :
    ∀ (D : ℕ) {a b a' b' c : ℝ},
      a ≤ a' → a' ≤ b' → b' ≤ b → 0 ≤ c →
      ∀ {f : (Fin D → ℝ) → ℝ}, Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ f x) →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a' b') → c ≤ f x) →
      c * (b' - a') ^ D ≤ boxIterIntegral D a b f
  | 0, _, _, _, _, c, _, _, _, _, f, _, _, hsub => by
      dsimp only [boxIterIntegral]
      rw [pow_zero, mul_one]
      exact hsub Fin.elim0 fun i ↦ Fin.elim0 i
  | n + 1, a, b, a', b', c, haa', ha'b', hb'b, hc0, f, hf, hnn, hsub => by
      dsimp only [boxIterIntegral]
      have hab : a ≤ b := haa'.trans (ha'b'.trans hb'b)
      let g : ℝ → ℝ := fun x₀ ↦ boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs))
      have hg_c : Continuous g := by
        dsimp only [g]
        have hf_p : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) :=
          hf.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i)
        exact continuous_boxIterIntegral_parameter n a b
          (F := fun x₀ xs ↦ f (Fin.cons x₀ xs)) hf_p
      have hg_nn : ∀ x₀ ∈ Set.Icc a b, 0 ≤ g x₀ := fun x₀ hx₀ ↦ by
        have h0 := boxIterIntegral_subbox_ge_const_cccl n le_rfl hab le_rfl le_rfl
          (f := fun xs ↦ f (Fin.cons x₀ xs))
          (hf.comp (continuous_pi fun i ↦ Fin.cases continuous_const continuous_apply i))
          (fun xs hxs ↦ hnn _ (Fin.cases hx₀ hxs))
          (fun xs hxs ↦ hnn _ (Fin.cases hx₀ hxs))
        simpa using h0
      have hg_sub : ∀ x₀ ∈ Set.Icc a' b', c * (b' - a') ^ n ≤ g x₀ := fun x₀ hx₀ ↦
        boxIterIntegral_subbox_ge_const_cccl n haa' ha'b' hb'b hc0
          (hf.comp (continuous_pi fun i ↦ Fin.cases continuous_const continuous_apply i))
          (fun xs hxs ↦ hnn _ (Fin.cases ⟨haa'.trans hx₀.1, hx₀.2.trans hb'b⟩ hxs))
          (fun xs hxs ↦ hsub _ (Fin.cases hx₀ hxs))
      have hi1 : IntervalIntegrable g volume a a' := hg_c.intervalIntegrable a a'
      have hi2 : IntervalIntegrable g volume a' b' := hg_c.intervalIntegrable a' b'
      have hi3 : IntervalIntegrable g volume b' b := hg_c.intervalIntegrable b' b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have h1_nn : 0 ≤ ∫ x₀ in a..a', g x₀ :=
        intervalIntegral.integral_nonneg haa' fun x₀ hx₀ ↦
          hg_nn x₀ ⟨hx₀.1, hx₀.2.trans (ha'b'.trans hb'b)⟩
      have h3_nn : 0 ≤ ∫ x₀ in b'..b, g x₀ :=
        intervalIntegral.integral_nonneg hb'b fun x₀ hx₀ ↦
          hg_nn x₀ ⟨(haa'.trans ha'b').trans hx₀.1, hx₀.2⟩
      have h2_ge : (c * (b' - a') ^ n) * (b' - a') ≤ ∫ x₀ in a'..b', g x₀ := by
        have hm := intervalIntegral.integral_mono_on ha'b'
          (intervalIntegrable_const) hi2 hg_sub
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b' - a')] at hm
        exact hm
      rw [pow_succ]
      linarith

private lemma tail_div_box_le_ceiling_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {a : ℝ} (ha1 : 1 ≤ a) (ℓ : Link4D Nc)
    (U : Link4D Nf → carrierRange L) (P_0 : carrierRange L)
    (hcollar : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((stapledPathHolonomy U ℓ η σ).1.1 - P_0.1.1) ≤ cleanCollarPathRadius L) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let r_b := cleanCollarChartRadius L
    let S_cube : Set H := (fun g : H ↦ P_0 * g) '' expCubeSet H hCl r_b
    let W_fn : H → ℝ := fun v ↦ stapledLinkAct (matrixPlaq L) a U ℓ v
    0 < ∫ v in S_cube, Real.exp (W_fn v) ∂(probHaar H) ∧
    ((∫ v in S_cubeᶜ, Real.exp (W_fn v) ∂(probHaar H)) /
        (∫ v in S_cube, Real.exp (W_fn v) ∂(probHaar H))) ≤
      tail_ratio_ceiling_const L / (a ^ 2) := by
  intro H hCl r_b S_cube W_fn
  let m := blockFibreLieDim L
  let d := L.repDim
  let r_g := cleanCollarGapRadius L
  obtain ⟨hrg_pos, hrg_rb2, _⟩ := cleanCollarGapRadius_props L
  have hrb_pos := cleanCollarChartRadius_pos L
  have hrb_bds := cleanCollarChartRadius_bounds L
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_two L.hrepDim
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hW_c : Continuous (fun v : H ↦ Real.exp (W_fn v)) := by
    refine Real.continuous_exp.comp ?_
    dsimp only [W_fn]
    unfold stapledLinkAct
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun _ _ ↦
        (continuous_matrixPlaq L).comp (continuous_const.mul continuous_id))
  have hpull := probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl P_0 hW_c hrb_pos hrb_bds.2.1
  have hplaq_P0 : ∀ v : H,
      matrixPlaq L (P_0⁻¹ * v) = (d : ℝ) - (1 / 2 : ℝ) * frobNorm (v.1.1 - P_0.1.1) ^ 2 :=
    fun v ↦ by
      have hfrob_eq : frobNorm ((P_0⁻¹ * v).1.1 - 1) = frobNorm (v.1.1 - P_0.1.1) := by
        have hm : P_0.1.1 * ((P_0⁻¹ * v).1.1 - 1) = v.1.1 - P_0.1.1 := by
          rw [Matrix.mul_sub, Matrix.mul_one]
          have h1 : P_0.1.1 * (P_0⁻¹ * v).1.1 = (P_0 * (P_0⁻¹ * v)).1.1 := rfl
          rw [h1, mul_inv_cancel_left]
        rw [← hm, frobNorm_unitary_mul_left_cccl P_0.1]
      have htr := unitary_re_trace_sub_one_eq_neg_half_frob_sq (P_0⁻¹ * v).1
      rw [hfrob_eq] at htr
      unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
      dsimp only
      rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one, Fintype.card_fin,
        Complex.natCast_re] at htr
      linarith
  have hact_P0_diff : ∀ v : H,
      |W_fn v - a * ((d : ℝ) - (1 / 2 : ℝ) * frobNorm (v.1.1 - P_0.1.1) ^ 2)| ≤
        (1 / 32 : ℝ) * r_g ^ 2 * a := fun v ↦ by
    dsimp only [W_fn]
    rw [stapledLinkAct_def, ← hplaq_P0 v]
    have h192 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) = 192 := by
      have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
        intro μ_ℓ; fin_cases μ_ℓ <;> decide
      have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      simp [Finset.sum_const, h8 ℓ.2, h24]; norm_num
    have hrw : a * matrixPlaq L (P_0⁻¹ * v) =
        (a / 192) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
          matrixPlaq L (P_0⁻¹ * v) := by
      have h1 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
          matrixPlaq L (P_0⁻¹ * v)) =
          (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) *
            matrixPlaq L (P_0⁻¹ * v) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul]; simp
      rw [h1, h192]; ring
    rw [hrw, ← mul_sub]
    simp_rw [← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_pos (by positivity : 0 < a / 192)]
    have hpt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        |matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) - matrixPlaq L (P_0⁻¹ * v)| ≤
          (1 / 32 : ℝ) * r_g ^ 2 := fun η hη σ ↦ by
      unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
      dsimp only
      rw [← Complex.sub_re, ← Matrix.trace_sub]
      have hsub : (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 - (P_0⁻¹ * v).1.1) =
          (((stapledPathHolonomy U ℓ η σ)⁻¹).1.1 - (P_0⁻¹).1.1) * v.1.1 := by
        change ((stapledPathHolonomy U ℓ η σ)⁻¹).1.1 * v.1.1 - (P_0⁻¹).1.1 * v.1.1 = _
        rw [Matrix.sub_mul]
      rw [hsub]
      have htr_le : |(Matrix.trace ((((stapledPathHolonomy U ℓ η σ)⁻¹).1.1 - (P_0⁻¹).1.1) *
            v.1.1)).re| ≤
          frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹).1.1 - (P_0⁻¹).1.1) *
            frobNorm v.1.1 :=
        abs_re_trace_mul_le_frob_mul_cccl _ _
      have hv_frob : frobNorm v.1.1 = Real.sqrt (d : ℝ) := by
        have hsq : frobNorm v.1.1 ^ 2 = (d : ℝ) := by
          have hvv : v.1.1ᴴ * v.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp v.1.2
          rw [← frobInner_self_eq_frobNorm_sq]
          unfold frobInner
          rw [hvv, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
        rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
      have hinv_f : frobNorm (((stapledPathHolonomy U ℓ η σ)⁻¹).1.1 - (P_0⁻¹).1.1) =
          frobNorm ((stapledPathHolonomy U ℓ η σ).1.1 - P_0.1.1) := by
        change frobNorm ((stapledPathHolonomy U ℓ η σ).1.1ᴴ - P_0.1.1ᴴ) = _
        rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
      rw [hv_frob, hinv_f] at htr_le
      refine htr_le.trans ?_
      have hc := mul_le_mul_of_nonneg_right (hcollar η hη σ) hsd_pos.le
      unfold cleanCollarPathRadius at hc
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hsd_pos.ne'] at hc
      dsimp only [r_g]
      linarith
    have hsum_le : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) - matrixPlaq L (P_0⁻¹ * v))| ≤
        192 * ((1 / 32 : ℝ) * r_g ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun η hη ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hpt η hη σ)).trans_eq ?_
      have h1 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
          (1 / 32 : ℝ) * r_g ^ 2) =
          (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) *
            ((1 / 32 : ℝ) * r_g ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul]; simp
      rw [h1, h192]
    have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 < a / 192).le
    linarith
  -- Complement bound `r_g ≤ frobNorm (v - P_0)` for `v ∉ S_cube`:
  have hout_frob : ∀ v : H, v ∉ S_cube → r_g ≤ frobNorm (v.1.1 - P_0.1.1) := fun v hv ↦ by
    by_contra hlt
    replace hlt : frobNorm (v.1.1 - P_0.1.1) < r_g := not_le.mp hlt
    set g : H := P_0⁻¹ * v
    have hg_frob : frobNorm (g.1.1 - 1) < r_g := by
      have hm : P_0.1.1 * (g.1.1 - 1) = v.1.1 - P_0.1.1 := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        have h1 : P_0.1.1 * g.1.1 = (P_0 * g).1.1 := rfl
        rw [h1, mul_inv_cancel_left]
      rwa [← frobNorm_unitary_mul_left_cccl P_0.1 (g.1.1 - 1), hm]
    have hδ_lt : frobNorm (g.1.1 - 1) <
        Classical.choose (exists_ball_subset_exp_lieTangent H hCl) := by
      have h1 : r_g ≤ Classical.choose (exists_ball_subset_exp_lieTangent H hCl) / 2 :=
        min_le_right _ _
      have h2 := (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hCl)).1
      linarith
    obtain ⟨P, hP, hP_le, hP_eq⟩ :=
      (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hCl)).2 g.1 g.2 hδ_lt
    let xP := (chartToLie H hCl).symm ⟨P, hP⟩
    have hxP_norm : ‖xP‖ ≤ r_b := by
      have h1 := frobNorm_chartToLie H hCl xP
      rw [(chartToLie H hCl).apply_symm_apply] at h1
      change ‖xP‖ ≤ r_b
      rw [← h1]
      linarith
    have hxP_mem : ∀ i : Fin m, xP.ofLp i ∈ Set.Icc (-r_b) r_b := fun i ↦ by
      have hi : |xP.ofLp i| ≤ ‖xP‖ := by
        have hsq : (xP.ofLp i) ^ 2 ≤ ‖xP‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (xP.ofLp j)) (Finset.mem_univ i)
        have habs := sq_le_sq.mp hsq
        rwa [abs_of_nonneg (norm_nonneg xP)] at habs
      exact abs_le.mp (hi.trans hxP_norm)
    have hexp_g : expEucl H hCl xP = g := by
      apply Subtype.ext; apply Subtype.ext
      unfold expEucl expLie
      rw [(chartToLie H hCl).apply_symm_apply]
      exact (congrArg Subtype.val hP_eq).symm
    have hg_in : g ∈ expCubeSet H hCl r_b := ⟨xP, hxP_mem, hexp_g⟩
    have hv_in : v ∈ S_cube := ⟨g, hg_in, mul_inv_cancel_left P_0 v⟩
    exact hv hv_in
  -- Upper bound on `Z_tail`:
  have hZtail_le : (∫ v in S_cubeᶜ, Real.exp (W_fn v) ∂(probHaar H)) ≤
      Real.exp (a * (d : ℝ) - (15 / 32 : ℝ) * r_g ^ 2 * a) := by
    have : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
    rw [← integral_indicator hpull.1.compl]
    have hint_l : Integrable
        ((S_cubeᶜ).indicator fun v : H ↦ Real.exp (W_fn v)) (probHaar H) :=
      (hW_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hpull.1.compl
    have hm := integral_mono hint_l
      (integrable_const (Real.exp (a * (d : ℝ) - (15 / 32 : ℝ) * r_g ^ 2 * a))) fun v ↦ by
      by_cases hv : v ∈ S_cubeᶜ
      · rw [Set.indicator_of_mem hv]
        refine Real.exp_le_exp.mpr ?_
        have hfg : r_g ^ 2 ≤ frobNorm (v.1.1 - P_0.1.1) ^ 2 :=
          pow_le_pow_left₀ hrg_pos.le (hout_frob v hv) 2
        have hd_act := (abs_le.mp (hact_P0_diff v)).2
        nlinarith
      · rw [Set.indicator_of_notMem hv]; exact (Real.exp_pos _).le
    rwa [integral_const, MeasureTheory.probReal_univ, one_smul] at hm
  -- Lower bound on `Z_box` over subbox `[-r_g / a, r_g / a]^m ⊆ [-r_b, r_b]^m`:
  set r_a : ℝ := r_g / a
  have hra_pos : 0 < r_a := div_pos hrg_pos ha_pos
  have hra_le_rb : r_a ≤ r_b := by
    dsimp only [r_a]
    have h1 : r_g / a ≤ r_g := div_le_self hrg_pos.le ha1
    linarith
  let f_box : (Fin m → ℝ) → ℝ := fun x ↦
    Real.exp (W_fn (P_0 * expEucl H hCl (WithLp.toLp 2 x))) *
      haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x))
  have hslice_c : Continuous (fun x : Fin m → ℝ ↦ WithLp.toLp 2 x) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous
  have hf_box_c : Continuous f_box :=
    (hW_c.comp (continuous_const.mul ((continuous_expEucl H hCl).comp hslice_c))).mul
      ((continuous_jacEucl H hCl).comp hslice_c)
  have hf_box_nn : ∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc (-r_b) r_b) → 0 ≤ f_box x := by
    intro x hx
    dsimp only [f_box]
    have hnorm10 : frobNorm (chartToLie H hCl (WithLp.toLp 2 x)).1 ≤ 1 / 10 := by
      rw [frobNorm_chartToLie]
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_b) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        refine (Finset.sum_le_sum (g := fun _ ↦ r_b ^ 2) fun i _ ↦ ?_).trans ?_
        · nlinarith [(hx i).1, (hx i).2, hrb_pos.le]
        · simp [Finset.sum_const, nsmul_eq_mul]
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
      exact habs.trans (hrb_bds.2.2.1.trans (by norm_num))
    exact mul_nonneg (Real.exp_pos _).le (haarExpJacobian_pos hnorm10).le
  let c_floor : ℝ :=
    Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
      (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) * ((1 / 2 : ℝ) ^ m)
  have hc_floor_pos : 0 < c_floor := by dsimp only [c_floor]; positivity
  have hf_box_sub : ∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc (-r_a) r_a) → c_floor ≤ f_box x := by
    intro x hx
    dsimp only [f_box, c_floor]
    have hx_norm_sq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (m : ℝ) * r_a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ r_a ^ 2) fun i _ ↦ ?_).trans ?_
      · nlinarith [(hx i).1, (hx i).2, hra_pos.le]
      · simp [Finset.sum_const, nsmul_eq_mul]
    have hx_tenth : ‖WithLp.toLp 2 x‖ ≤ 1 / 10 := by
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_b) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        exact hx_norm_sq.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hra_pos.le hra_le_rb 2) (Nat.cast_nonneg m))
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
      exact habs.trans (hrb_bds.2.2.1.trans (by norm_num))
    have hjac_ge : ((1 / 2 : ℝ) ^ m) ≤
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x)) := by
      have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 x)).1 ≤ 1 / 10 := by
        rwa [frobNorm_chartToLie]
      exact inv_two_pow_le_haarExpJacobian hn
    have hexp_ge : Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
          (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) ≤
        Real.exp (W_fn (P_0 * expEucl H hCl (WithLp.toLp 2 x))) := by
      refine Real.exp_le_exp.mpr ?_
      set v := P_0 * expEucl H hCl (WithLp.toLp 2 x)
      have hv_f : frobNorm (v.1.1 - P_0.1.1) ≤ (3 / 2 : ℝ) * ‖WithLp.toLp 2 x‖ := by
        have hm1 : P_0.1.1 * ((expEucl H hCl (WithLp.toLp 2 x)).1.1 - 1) =
            v.1.1 - P_0.1.1 := by
          dsimp only [v]; rw [Matrix.mul_sub, Matrix.mul_one]; rfl
        rw [← hm1, frobNorm_unitary_mul_left_cccl P_0.1]
        exact expEucl_sub_one_le H hCl hx_tenth
      have hv_sq : frobNorm (v.1.1 - P_0.1.1) ^ 2 ≤ (9 / 4 : ℝ) * (m : ℝ) * r_a ^ 2 := by
        have h1 := pow_le_pow_left₀ (frobNorm_nonneg _) hv_f 2
        nlinarith
      have hara : a * r_a ^ 2 ≤ r_g ^ 2 := by
        dsimp only [r_a]
        rw [div_pow, mul_div_assoc']
        have hle : a * r_g ^ 2 ≤ a ^ 2 * r_g ^ 2 := by
          have ha2 : a ≤ a ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg r_g)
        exact (div_le_iff₀ (pow_pos ha_pos 2)).mpr (by linarith)
      have hd_lo := (abs_le.mp (hact_P0_diff v)).1
      have hmul_a : a * ((1 / 2 : ℝ) * frobNorm (v.1.1 - P_0.1.1) ^ 2) ≤
          (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hv_sq ha_pos.le
        have h2 := mul_le_mul_of_nonneg_left hara (by positivity : (0 : ℝ) ≤ (9 / 8 : ℝ) * m)
        linarith
      linarith
    exact mul_le_mul hexp_ge hjac_ge (by positivity) (Real.exp_pos _).le
  have hbox_lb := boxIterIntegral_subbox_ge_const_cccl m
    (by linarith : -r_b ≤ -r_a) (by linarith : -r_a ≤ r_a) hra_le_rb hc_floor_pos.le
    hf_box_c hf_box_nn hf_box_sub
  have h2ra : (r_a - (-r_a)) ^ m = ((2 : ℝ) ^ m) * (r_g ^ m) / (a ^ m) := by
    have h1 : r_a - (-r_a) = (2 * r_g) / a := by dsimp [r_a]; ring
    rw [h1, div_pow, mul_pow]
  have hZbox_ge : haarChartConst H hCl * (r_g ^ m / a ^ m) *
        Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
          (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) ≤
      ∫ v in S_cube, Real.exp (W_fn v) ∂(probHaar H) := by
    rw [hpull.2, cubeIterIntegral_eq_boxIterIntegral_cccl]
    have hhc_pos := haarChartConst_pos H hCl
    have hm := mul_le_mul_of_nonneg_left hbox_lb hhc_pos.le
    have hhalf_cancel : ((1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ m) = 1 := by
      rw [← mul_pow]; norm_num
    have heq_lb : haarChartConst H hCl * (r_g ^ m / a ^ m) *
          Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
            (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) =
        haarChartConst H hCl * (c_floor * (r_a - (-r_a)) ^ m) := by
      rw [h2ra]; dsimp only [c_floor]
      calc haarChartConst H hCl * (r_g ^ m / a ^ m) *
            Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
              (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2)
          = haarChartConst H hCl *
              ((Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
                  (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) *
                (((1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ m))) * (r_g ^ m / a ^ m)) := by
              rw [hhalf_cancel, mul_one]; ring
        _ = _ := by ring
    exact (le_of_eq heq_lb).trans hm
  have hZbox_lb_pos : 0 < haarChartConst H hCl * (r_g ^ m / a ^ m) *
      Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
        (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) :=
    mul_pos (mul_pos (haarChartConst_pos H hCl) (div_pos (pow_pos hrg_pos m) (pow_pos ha_pos m)))
      (Real.exp_pos _)
  have hZbox_pos : 0 < ∫ v in S_cube, Real.exp (W_fn v) ∂(probHaar H) :=
    lt_of_lt_of_le hZbox_lb_pos hZbox_ge
  refine ⟨hZbox_pos, ?_⟩
  have hdiv1 : (∫ v in S_cubeᶜ, Real.exp (W_fn v) ∂(probHaar H)) /
        (∫ v in S_cube, Real.exp (W_fn v) ∂(probHaar H)) ≤
      Real.exp (a * (d : ℝ) - (15 / 32 : ℝ) * r_g ^ 2 * a) /
        (haarChartConst H hCl * (r_g ^ m / a ^ m) *
          Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
            (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2)) :=
    (div_le_div_of_nonneg_right hZtail_le hZbox_pos.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hZbox_lb_pos hZbox_ge)
  let c_g : ℝ := (7 / 16 : ℝ) * r_g ^ 2
  have hcg_pos : 0 < c_g := by dsimp [c_g]; positivity
  have hdiv_simp : Real.exp (a * (d : ℝ) - (15 / 32 : ℝ) * r_g ^ 2 * a) /
        (haarChartConst H hCl * (r_g ^ m / a ^ m) *
          Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
            (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2)) =
      (Real.exp ((9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) / (haarChartConst H hCl * r_g ^ m)) *
        (a ^ m * Real.exp (-(c_g * a))) := by
    have hexp_num : Real.exp (a * (d : ℝ) - (15 / 32 : ℝ) * r_g ^ 2 * a) =
        Real.exp (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
            (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) *
          Real.exp ((9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) *
          Real.exp (-(c_g * a)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c_g]; ring
    rw [hexp_num]
    have hhc_ne := (haarChartConst_pos H hCl).ne'
    have hrg_ne := (pow_pos hrg_pos m).ne'
    have ham_ne := (pow_pos ha_pos m).ne'
    have he_ne := (Real.exp_pos (a * (d : ℝ) - (1 / 32 : ℝ) * r_g ^ 2 * a -
      (9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2)).ne'
    field_simp [hhc_ne, hrg_ne, ham_ne, he_ne]
  rw [hdiv_simp] at hdiv1
  have hpoly_exp : a ^ m * Real.exp (-(c_g * a)) ≤
      ((((m + 2).factorial : ℕ) : ℝ) / (c_g ^ (m + 2))) / (a ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c_g * a) (m + 3)
    have hmem : m + 2 ∈ Finset.range (m + 3) := Finset.mem_range.mpr (Nat.lt_succ_self (m + 2))
    have hsingle := Finset.single_le_sum
      (fun i _ ↦ by positivity : ∀ i ∈ Finset.range (m + 3),
        0 ≤ (c_g * a) ^ i / ((i.factorial : ℕ) : ℝ)) hmem
    have hterm : (c_g * a) ^ (m + 2) / (((m + 2).factorial : ℕ) : ℝ) ≤ Real.exp (c_g * a) :=
      hsingle.trans hsum
    have hfac_pos : (0 : ℝ) < (((m + 2).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))
    have h1 : (c_g * a) ^ (m + 2) ≤ Real.exp (c_g * a) * (((m + 2).factorial : ℕ) : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hterm
    have hexp_inv : Real.exp (-(c_g * a)) * Real.exp (c_g * a) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hm1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(c_g * a))).le
    rw [← mul_assoc (Real.exp (-(c_g * a))), hexp_inv, one_mul, mul_pow, pow_add a m 2] at hm1
    rw [le_div_iff₀ (pow_pos ha_pos 2), le_div_iff₀ (pow_pos hcg_pos (m + 2))]
    have hord_m : Real.exp (-(c_g * a)) * (c_g ^ (m + 2) * (a ^ m * a ^ 2)) =
        a ^ m * Real.exp (-(c_g * a)) * a ^ 2 * c_g ^ (m + 2) := by ring
    linarith
  refine hdiv1.trans ?_
  have hm2 := mul_le_mul_of_nonneg_left hpoly_exp
    (div_nonneg (Real.exp_pos ((9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2)).le
      (mul_nonneg (haarChartConst_pos H hCl).le (pow_nonneg hrg_pos.le m)))
  unfold tail_ratio_ceiling_const
  dsimp only
  linarith [show (Real.exp ((9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) / (haarChartConst H hCl * r_g ^ m)) *
      (((((m + 2).factorial : ℕ) : ℝ) / (c_g ^ (m + 2))) / (a ^ 2)) =
    ((Real.exp ((9 / 8 : ℝ) * (m : ℝ) * r_g ^ 2) / (haarChartConst H hCl * r_g ^ m)) *
      ((((m + 2).factorial : ℕ) : ℝ) / (c_g ^ (m + 2)))) / (a ^ 2) by ring]

private lemma setIntegral_exp_ratios_mixed_le_cccl
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {S : Set H} (hSm : MeasurableSet S)
    {W₀₀ W₁₀ W₀₁ W₁₁ : H → ℝ} {ε₁ ε₂ ε₁₂ : ℝ}
    (hc00 : Continuous W₀₀) (hc10 : Continuous W₁₀)
    (hc01 : Continuous W₀₁) (hc11 : Continuous W₁₁)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₁₂ : 0 ≤ ε₁₂)
    (h1_8 : ε₁ ≤ 1 / 8) (h2_8 : ε₂ ≤ 1 / 8) (h12_16 : ε₁₂ ≤ 1 / 16)
    (hI00 : 0 < (∫ v in S, Real.exp (W₀₀ v) ∂(probHaar H)))
    (hW10 : ∀ v, |W₁₀ v - W₀₀ v| ≤ ε₁)
    (hW01 : ∀ v, |W₀₁ v - W₀₀ v| ≤ ε₂)
    (hW11 : ∀ v, |(W₁₁ v - W₁₀ v) - (W₀₁ v - W₀₀ v)| ≤ ε₁₂) :
    let I00 := ∫ v in S, Real.exp (W₀₀ v) ∂(probHaar H)
    let I10 := ∫ v in S, Real.exp (W₁₀ v) ∂(probHaar H)
    let I01 := ∫ v in S, Real.exp (W₀₁ v) ∂(probHaar H)
    let I11 := ∫ v in S, Real.exp (W₁₁ v) ∂(probHaar H)
    |(I10 / I00) - 1| ≤ 2 * ε₁ ∧
    |(I01 / I00) - 1| ≤ 2 * ε₂ ∧
    |(I11 / I00) - (I10 / I00) - (I01 / I00) + 1| ≤ 4 * ε₁₂ + 4 * ε₁ * ε₂ := by
  let _ := hSm
  have : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
  let μS := (probHaar H).restrict S
  have hint : ∀ {W : H → ℝ}, Continuous W →
      Integrable (fun v ↦ Real.exp (W v)) μS := fun {W} hW ↦
    ((Real.continuous_exp.comp hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  let I00 := ∫ v, Real.exp (W₀₀ v) ∂μS
  have hI00' : 0 < I00 := hI00
  have hsingle : ∀ {W : H → ℝ} {ε : ℝ}, Continuous W → 0 ≤ ε → ε ≤ 1 / 8 →
      (∀ v, |W v - W₀₀ v| ≤ ε) →
      |((∫ v, Real.exp (W v) ∂μS) / I00) - 1| ≤ 2 * ε := by
    intro W ε hWc _ hε_le hWd
    rw [div_sub_one hI00'.ne', abs_div, abs_of_pos hI00', div_le_iff₀ hI00']
    have hsub : (∫ v, Real.exp (W v) ∂μS) - I00 =
        ∫ v, (Real.exp (W v) - Real.exp (W₀₀ v)) ∂μS :=
      (MeasureTheory.integral_sub (hint hWc) (hint hc00)).symm
    rw [hsub, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ v, ‖Real.exp (W v) - Real.exp (W₀₀ v)‖ ∂μS) ≤
        ∫ v, (2 * ε) * Real.exp (W₀₀ v) ∂μS := by
      refine MeasureTheory.integral_mono
        ((hint hWc).sub (hint hc00)).norm ((hint hc00).const_mul (2 * ε)) fun v ↦ ?_
      rw [Real.norm_eq_abs]
      have hfac : Real.exp (W v) - Real.exp (W₀₀ v) =
          (Real.exp (W v - W₀₀ v) - 1) * Real.exp (W₀₀ v) := by
        rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        ((abs_exp_sub_one_le_two_cccl ((hWd v).trans (by linarith))).trans
          (mul_le_mul_of_nonneg_left (hWd v) zero_le_two))
        (Real.exp_pos _).le
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
  refine ⟨hsingle hc10 hε₁ h1_8 hW10, hsingle hc01 hε₂ h2_8 hW01, ?_⟩
  have hfrac : ((∫ v, Real.exp (W₁₁ v) ∂μS) / I00) -
        ((∫ v, Real.exp (W₁₀ v) ∂μS) / I00) -
        ((∫ v, Real.exp (W₀₁ v) ∂μS) / I00) + 1 =
      ((∫ v, Real.exp (W₁₁ v) ∂μS) - (∫ v, Real.exp (W₁₀ v) ∂μS) -
        (∫ v, Real.exp (W₀₁ v) ∂μS) + I00) / I00 := by
    field_simp [hI00'.ne']
  rw [hfrac, abs_div, abs_of_pos hI00', div_le_iff₀ hI00']
  have hint_comb : ((∫ v, Real.exp (W₁₁ v) ∂μS) - (∫ v, Real.exp (W₁₀ v) ∂μS) -
        (∫ v, Real.exp (W₀₁ v) ∂μS) + I00) =
      ∫ v, (Real.exp (W₁₁ v) - Real.exp (W₁₀ v) - Real.exp (W₀₁ v) +
        Real.exp (W₀₀ v)) ∂μS := by
    dsimp only [I00]
    have s1 : (∫ v, (Real.exp (W₁₁ v) - Real.exp (W₁₀ v)) ∂μS) =
        (∫ v, Real.exp (W₁₁ v) ∂μS) - (∫ v, Real.exp (W₁₀ v) ∂μS) :=
      MeasureTheory.integral_sub (hint hc11) (hint hc10)
    have s2 : (∫ v, (Real.exp (W₁₁ v) - Real.exp (W₁₀ v) - Real.exp (W₀₁ v)) ∂μS) =
        (∫ v, (Real.exp (W₁₁ v) - Real.exp (W₁₀ v)) ∂μS) - (∫ v, Real.exp (W₀₁ v) ∂μS) :=
      MeasureTheory.integral_sub ((hint hc11).sub (hint hc10)) (hint hc01)
    have s3 : (∫ v, (Real.exp (W₁₁ v) - Real.exp (W₁₀ v) - Real.exp (W₀₁ v) +
          Real.exp (W₀₀ v)) ∂μS) =
        (∫ v, (Real.exp (W₁₁ v) - Real.exp (W₁₀ v) - Real.exp (W₀₁ v)) ∂μS) +
          (∫ v, Real.exp (W₀₀ v) ∂μS) :=
      MeasureTheory.integral_add (((hint hc11).sub (hint hc10)).sub (hint hc01)) (hint hc00)
    linarith
  rw [hint_comb, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hmono : (∫ v, ‖Real.exp (W₁₁ v) - Real.exp (W₁₀ v) -
        Real.exp (W₀₁ v) + Real.exp (W₀₀ v)‖ ∂μS) ≤
      ∫ v, (4 * ε₁₂ + 4 * ε₁ * ε₂) * Real.exp (W₀₀ v) ∂μS := by
    refine MeasureTheory.integral_mono
      ((((hint hc11).sub (hint hc10)).sub (hint hc01)).add (hint hc00)).norm
      ((hint hc00).const_mul (4 * ε₁₂ + 4 * ε₁ * ε₂)) fun v ↦ ?_
    rw [Real.norm_eq_abs]
    have hfac : Real.exp (W₁₁ v) - Real.exp (W₁₀ v) -
          Real.exp (W₀₁ v) + Real.exp (W₀₀ v) =
        (Real.exp (W₁₁ v - W₀₀ v) - Real.exp (W₁₀ v - W₀₀ v) -
          Real.exp (W₀₁ v - W₀₀ v) + 1) * Real.exp (W₀₀ v) := by
      simp only [sub_mul, add_mul, one_mul, ← Real.exp_add, sub_add_cancel]
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_pt := abs_exp_mixed_pt_le_cccl hε₁ hε₂ hε₁₂ h1_8 h2_8 h12_16
      (hW10 v) (hW01 v) (by
        have he : (W₁₁ v - W₀₀ v) - (W₁₀ v - W₀₀ v) - (W₀₁ v - W₀₀ v) =
            (W₁₁ v - W₁₀ v) - (W₀₁ v - W₀₀ v) := by ring
        rw [he]; exact hW11 v)
    exact mul_le_mul_of_nonneg_right hexp_pt (Real.exp_pos _).le
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_const_mul]

private lemma log_one_add_tailRatio_cleanCollar_mixedDiff_le_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a : ℝ} (ha1 : 1 ≤ a) (ℓ : Link4D Nc)
    (U : ℝ → ℝ → Link4D Nf → carrierRange L) (P_0 : carrierRange L)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hcollar : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((stapledPathHolonomy (U s t) ℓ η σ).1.1 - P_0.1.1) ≤
          cleanCollarPathRadius L)
    (h1_move : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
        frobNorm ((U s' t e).1.1 - (U s t e).1.1) ≤ δ₁ * |s' - s|)
    (h1_fix : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 → U s' t e = U s t e)
    (h2_move : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
          frobNorm ((U s t' e).1.1 - (U s t e).1.1) ≤ δ₂ * |t' - t|)
    (h2_fix : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 = ℓ.1 → U s t' e = U s t e) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let r_b := cleanCollarChartRadius L
    let S_cube : Set H := (fun g : H ↦ P_0 * g) '' expCubeSet H hCl r_b
    let Z_box : ℝ → ℝ → ℝ := fun s t ↦
      ∫ v in S_cube, Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) ∂(probHaar H)
    let Z_tail : ℝ → ℝ → ℝ := fun s t ↦
      ∫ v in S_cubeᶜ, Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) ∂(probHaar H)
    let f_t : ℝ → ℝ → ℝ := fun s t ↦ Real.log (1 + Z_tail s t / Z_box s t)
    let R_max := tail_ratio_ceiling_const L
    let sd := Real.sqrt (L.repDim : ℝ)
    |((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0))| ≤
      (2 * R_max * (1 + R_max) * (7680 * sd + 15264 * (L.repDim : ℝ))) * a * δ₁ * δ₂ := by
  intro H hCl r_b S_cube Z_box Z_tail f_t R_max_let sd
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have ha : 0 ≤ a := ha_pos.le
  have hsd_nn : 0 ≤ sd := Real.sqrt_nonneg _
  have hrb_pos := cleanCollarChartRadius_pos L
  have hrb_bds := cleanCollarChartRadius_bounds L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hact_c_lin : ∀ s t : ℝ,
      Continuous (fun v : H ↦ stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) :=
    fun s t ↦ by
      unfold stapledLinkAct
      exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        continuous_finsetSum _ fun _ _ ↦ hs_c.comp (continuous_const.mul continuous_id))
  have hact_cont : ∀ s t : ℝ,
      Continuous (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v)) :=
    fun s t ↦ Real.continuous_exp.comp (hact_c_lin s t)
  have hS_meas : MeasurableSet S_cube :=
    (probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl P_0
      (hact_cont 0 0) hrb_pos hrb_bds.2.1).1
  have hZb_pos_all : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z_box s t :=
    fun s hs t ht ↦ (tail_div_box_le_ceiling_cccl L ha1 ℓ (U s t) P_0 (hcollar s hs t ht)).1
  obtain ⟨R_max, hRmax_def⟩ : ∃ R_max : ℝ, R_max = tail_ratio_ceiling_const L := ⟨_, rfl⟩
  change |((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0))| ≤
    (2 * R_max_let * (1 + R_max_let) * (7680 * sd + 15264 * (L.repDim : ℝ))) * a * δ₁ * δ₂
  have hRlet_eq : R_max_let = R_max := hRmax_def.symm
  rw [hRlet_eq]
  have hRmax_nn : 0 ≤ R_max := by
    rw [hRmax_def]
    unfold tail_ratio_ceiling_const
    dsimp only
    have hrg := (cleanCollarGapRadius_props L).1
    have hhc := haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)
    positivity
  have hcoef_nn : 0 ≤ 7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg a))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (max (384 * sd * a * (δ₁ + 1) * (δ₂ + 1))
      (4 * R_max * (1 + R_max) *
        (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * (δ₁ * δ₂ + 1)))
  have hN_r_pos : (0 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt
      (le_trans (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha)
        (by linarith)) (by linarith)) (le_max_left _ _)) hN_gt
  have hN_pos : 0 < N := by exact_mod_cast hN_r_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hs_mem : ∀ i ≤ N, ((i : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨div_nonneg (Nat.cast_nonneg i) hN_r_pos.le,
     (div_le_one hN_r_pos).mpr (by exact_mod_cast hi)⟩
  have hcell_tail : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      let s₀ := (i : ℝ) / (N : ℝ)
      let s₁ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
      let t₀ := (j : ℝ) / (N : ℝ)
      let t₁ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
      |((f_t s₁ t₁ - f_t s₀ t₁) - (f_t s₁ t₀ - f_t s₀ t₀))| ≤
        (2 * R_max * (1 + R_max) * (7680 * sd + 15264 * (L.repDim : ℝ))) * a *
          (δ₁ / (N : ℝ)) * (δ₂ / (N : ℝ)) := by
    intro i hi j hj s₀ s₁ t₀ t₁
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N := Finset.mem_range.mp hj
    have hs₀ := hs_mem i hiN.le
    have hs₁ := hs_mem (i + 1) hiN
    have ht₀ := hs_mem j hjN.le
    have ht₁ := hs_mem (j + 1) hjN
    have hds : |s₁ - s₀| = 1 / (N : ℝ) := by
      dsimp only [s₁, s₀]
      have e : ((i + 1 : ℕ) : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; ring
      rw [e, abs_of_pos (one_div_pos.mpr hN_r_pos)]
    have hdt : |t₁ - t₀| = 1 / (N : ℝ) := by
      dsimp only [t₁, t₀]
      have e : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; ring
      rw [e, abs_of_pos (one_div_pos.mpr hN_r_pos)]
    have hZt_nn : 0 ≤ Z_tail s₀ t₀ :=
      MeasureTheory.setIntegral_nonneg hS_meas.compl fun _ _ ↦ (Real.exp_pos _).le
    rcases eq_or_lt_of_le hZt_nn with hZt0 | hZt_pos
    · have hzero_all : ∀ s t : ℝ, Z_tail s t = 0 := fun s t ↦ by
        have : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
        have hnn : 0 ≤ Z_tail s t :=
          MeasureTheory.setIntegral_nonneg hS_meas.compl fun _ _ ↦ (Real.exp_pos _).le
        have hpt_bd : ∀ v : H,
            Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) ≤
              Real.exp (2 * a * (L.repDim : ℝ)) *
                Real.exp (stapledLinkAct (matrixPlaq L) a (U s₀ t₀) ℓ v) := fun v ↦ by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hpl_bd : ∀ u : H, |matrixPlaq L u| ≤ (L.repDim : ℝ) := fun u ↦ by
            unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
            dsimp only
            have h1 : |(Matrix.trace (1 * u.1.1)).re| ≤
                frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * frobNorm u.1.1 :=
              abs_re_trace_mul_le_frob_mul_cccl 1 u.1.1
            rw [Matrix.one_mul] at h1
            have hf_u : ∀ w : H, frobNorm w.1.1 = sd := fun w ↦ by
              have hsq : frobNorm w.1.1 ^ 2 = (L.repDim : ℝ) := by
                have hww : w.1.1ᴴ * w.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp w.1.2
                rw [← frobInner_self_eq_frobNorm_sq]
                unfold frobInner
                rw [hww, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
              dsimp only [sd]
              rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
            have hf1 : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = sd := hf_u 1
            rw [hf1, hf_u u] at h1
            exact h1.trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
          have hact_bd : ∀ U' : Link4D Nf → H,
              |stapledLinkAct (matrixPlaq L) a U' ℓ v| ≤ a * (L.repDim : ℝ) := fun U' ↦ by
            rw [stapledLinkAct_def, abs_mul,
              abs_of_pos (div_pos ha_pos (by norm_num : (0 : ℝ) < 192))]
            have hs : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v)| ≤
                192 * (L.repDim : ℝ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine (Finset.sum_le_sum fun η _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun σ _ ↦ hpl_bd _)).trans_eq ?_
              have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
                intro μ_ℓ; fin_cases μ_ℓ <;> decide
              have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
              simp only [Finset.sum_const, Finset.card_univ, h8 ℓ.2, h24, nsmul_eq_mul]
              push_cast; ring
            have hm := mul_le_mul_of_nonneg_left hs (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 192))
            linarith
          linarith [(abs_le.mp (hact_bd (U s t))).2, (abs_le.mp (hact_bd (U s₀ t₀))).1]
        have hle : Z_tail s t ≤
            ∫ v in S_cubeᶜ, Real.exp (2 * a * (L.repDim : ℝ)) *
              Real.exp (stapledLinkAct (matrixPlaq L) a (U s₀ t₀) ℓ v) ∂(probHaar H) :=
          MeasureTheory.setIntegral_mono_on
            ((hact_cont s t).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            (((hact_cont s₀ t₀).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn.const_mul _)
            hS_meas.compl fun v _ ↦ hpt_bd v
        rw [MeasureTheory.integral_const_mul] at hle
        change Z_tail s t ≤ Real.exp (2 * a * (L.repDim : ℝ)) * Z_tail s₀ t₀ at hle
        rw [← hZt0, mul_zero] at hle
        linarith
      have hft0 : ∀ s t : ℝ, f_t s t = 0 := fun s t ↦ by
        dsimp only [f_t]; rw [hzero_all s t, zero_div, add_zero, Real.log_one]
      rw [hft0, hft0, hft0, hft0]
      simp only [sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hRmax_nn) (by linarith))
          (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7680) hsd_nn)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15264) (Nat.cast_nonneg _)))) ha)
        (div_nonneg hδ₁ hN_r_pos.le)) (div_nonneg hδ₂ hN_r_pos.le)
    · let δ₁_N := δ₁ / (N : ℝ)
      let δ₂_N := δ₂ / (N : ℝ)
      have hδ₁N_nn : 0 ≤ δ₁_N := div_nonneg hδ₁ hN_r_pos.le
      have hδ₂N_nn : 0 ≤ δ₂_N := div_nonneg hδ₂ hN_r_pos.le
      let ε₁ := 6 * sd * a * δ₁_N
      let ε₂ := 4 * sd * a * δ₂_N
      let ε₁₂ := 24 * sd * a * δ₁_N * δ₂_N
      have hε₁_nn : 0 ≤ ε₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha) hδ₁N_nn
      have hε₂_nn : 0 ≤ ε₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha) hδ₂N_nn
      have hε₁₂_nn : 0 ≤ ε₁₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha) hδ₁N_nn)
          hδ₂N_nn
      have hmax1 : 384 * sd * a * (δ₁ + 1) * (δ₂ + 1) < (N : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hN_gt
      have hmax2 : 4 * R_max * (1 + R_max) *
          (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * (δ₁ * δ₂ + 1) < (N : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hN_gt
      have hε₁_8 : ε₁ ≤ 1 / 8 := by
        dsimp only [ε₁, δ₁_N]
        rw [← mul_div_assoc, div_le_iff₀ hN_r_pos]
        have h6a : 0 ≤ 6 * sd * a := mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha
        have h1 : 6 * sd * a * δ₁ ≤ 48 * sd * a * (δ₁ + 1) := by
          have hm := mul_le_mul_of_nonneg_left (by linarith : δ₁ ≤ 8 * (δ₁ + 1)) h6a
          linarith
        have h2 : 48 * sd * a * (δ₁ + 1) ≤ 48 * sd * a * (δ₁ + 1) * (δ₂ + 1) :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      have hε₂_8 : ε₂ ≤ 1 / 8 := by
        dsimp only [ε₂, δ₂_N]
        rw [← mul_div_assoc, div_le_iff₀ hN_r_pos]
        have h4a : 0 ≤ 4 * sd * a := mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha
        have h1 : 4 * sd * a * δ₂ ≤ 48 * sd * a * (δ₂ + 1) := by
          have hm := mul_le_mul_of_nonneg_left (by linarith : δ₂ ≤ 12 * (δ₂ + 1)) h4a
          linarith
        have h2 : 48 * sd * a * (δ₂ + 1) ≤ (48 * sd * a * (δ₂ + 1)) * (δ₁ + 1) :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have h3 : (48 * sd * a * (δ₂ + 1)) * (δ₁ + 1) =
            48 * sd * a * (δ₁ + 1) * (δ₂ + 1) := by ring
        linarith
      have hε₁₂_16 : ε₁₂ ≤ 1 / 16 := by
        dsimp only [ε₁₂, δ₁_N, δ₂_N]
        have h1 : 24 * sd * a * (δ₁ / (N : ℝ)) * (δ₂ / (N : ℝ)) =
            (24 * sd * a * δ₁ * δ₂) / ((N : ℝ) ^ 2) := by ring
        rw [h1, div_le_iff₀ (pow_pos hN_r_pos 2)]
        have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right hN_r_pos.le hN_ge1
        have h2 : 16 * (24 * sd * a * δ₁ * δ₂) ≤
            384 * sd * a * (δ₁ + 1) * (δ₂ + 1) := by
          have hd12 : δ₁ * δ₂ ≤ (δ₁ + 1) * (δ₂ + 1) :=
            mul_le_mul (by linarith) (by linarith) hδ₂ (by linarith)
          have h384 : 0 ≤ 384 * sd * a := mul_nonneg (mul_nonneg (by norm_num) hsd_nn) ha
          have hm := mul_le_mul_of_nonneg_left hd12 h384
          linarith
        linarith
      let R := Z_tail s₀ t₀ / Z_box s₀ t₀
      have hZb00 := hZb_pos_all s₀ hs₀ t₀ ht₀
      have hZb10 := hZb_pos_all s₁ hs₁ t₀ ht₀
      have hZb01 := hZb_pos_all s₀ hs₀ t₁ ht₁
      have hZb11 := hZb_pos_all s₁ hs₁ t₁ ht₁
      have hR_nn : 0 ≤ R := div_nonneg hZt_pos.le hZb00.le
      have hR_a2 : R ≤ R_max / (a ^ 2) := by
        rw [hRmax_def]
        exact (tail_div_box_le_ceiling_cccl L ha1 ℓ (U s₀ t₀) P_0 (hcollar s₀ hs₀ t₀ ht₀)).2
      have ha2_ge1 : 1 ≤ a ^ 2 := by
        rw [sq]; exact one_le_mul_of_one_le_of_one_le ha1 ha1
      have hR_le : R ≤ R_max := hR_a2.trans (div_le_self hRmax_nn ha2_ge1)
      have hsd_sq : sd * sd = (L.repDim : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hcomb_eq : 320 * ε₁₂ + 636 * ε₁ * ε₂ =
          (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * δ₁_N * δ₂_N := by
        dsimp only [ε₁, ε₂, ε₁₂]
        calc 320 * (24 * sd * a * δ₁_N * δ₂_N) +
              636 * (6 * sd * a * δ₁_N) * (4 * sd * a * δ₂_N)
            = 7680 * sd * a * δ₁_N * δ₂_N +
                15264 * (sd * sd) * a ^ 2 * δ₁_N * δ₂_N := by ring
          _ = (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * δ₁_N * δ₂_N := by
              rw [hsd_sq]; ring
      have hsmall : R * (1 + R) * (320 * ε₁₂ + 636 * ε₁ * ε₂) ≤ 1 / 2 := by
        rw [hcomb_eq]
        have hRR : R * (1 + R) ≤ R_max * (1 + R_max) :=
          mul_le_mul hR_le (by linarith) (by linarith) hRmax_nn
        have hdd : δ₁_N * δ₂_N ≤ (δ₁ * δ₂ + 1) / (N : ℝ) := by
          dsimp only [δ₁_N, δ₂_N]
          have h1 : (δ₁ / (N : ℝ)) * (δ₂ / (N : ℝ)) = (δ₁ * δ₂) / ((N : ℝ) ^ 2) := by ring
          rw [h1]
          have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right hN_r_pos.le hN_ge1
          exact (div_le_div_of_nonneg_left (mul_nonneg hδ₁ hδ₂) hN_r_pos hN2).trans
            (div_le_div_of_nonneg_right (by linarith) hN_r_pos.le)
        have hm1 := mul_le_mul hRR
          (mul_le_mul_of_nonneg_left hdd hcoef_nn)
          (mul_nonneg hcoef_nn (mul_nonneg hδ₁N_nn hδ₂N_nn))
          (mul_nonneg hRmax_nn (by linarith))
        have hrew : R_max * (1 + R_max) *
            ((7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) *
              ((δ₁ * δ₂ + 1) / (N : ℝ))) =
            (R_max * (1 + R_max) *
              (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) *
              (δ₁ * δ₂ + 1)) / (N : ℝ) := by ring
        have hhalf : (R_max * (1 + R_max) *
              (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) *
              (δ₁ * δ₂ + 1)) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hN_r_pos]
          linarith
        calc R * (1 + R) *
              ((7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * δ₁_N * δ₂_N)
            = R * (1 + R) *
                ((7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * (δ₁_N * δ₂_N)) := by
                ring
          _ ≤ _ := hm1
          _ ≤ 1 / 2 := by rw [hrew]; exact hhalf
      have hbd_act := fun v : H ↦ stapledLinkAct_mixedDiff_le L hNf a ℓ
        (U₀₀ := U s₀ t₀) (U₁₀ := U s₁ t₀) (U₀₁ := U s₀ t₁) (U₁₁ := U s₁ t₁)
        hδ₁N_nn hδ₂N_nn
        (fun e he ↦ ⟨by
            have h := h1_move s₀ hs₀ s₁ hs₁ t₀ ht₀ e he
            rw [hds] at h; exact h.trans_eq (by dsimp [δ₁_N]; ring),
          by
            have h := h1_move s₀ hs₀ s₁ hs₁ t₁ ht₁ e he
            rw [hds] at h; exact h.trans_eq (by dsimp [δ₁_N]; ring)⟩)
        (fun e he ↦ ⟨h1_fix s₀ hs₀ s₁ hs₁ t₀ ht₀ e he,
          h1_fix s₀ hs₀ s₁ hs₁ t₁ ht₁ e he⟩)
        (fun e he ↦ ⟨by
            have h := h2_move s₀ hs₀ t₀ ht₀ t₁ ht₁ e he
            rw [hdt] at h; exact h.trans_eq (by dsimp [δ₂_N]; ring),
          by
            have h := h2_move s₁ hs₁ t₀ ht₀ t₁ ht₁ e he
            rw [hdt] at h; exact h.trans_eq (by dsimp [δ₂_N]; ring)⟩)
        (fun e he ↦ ⟨h2_fix s₀ hs₀ t₀ ht₀ t₁ ht₁ e he,
          h2_fix s₁ hs₁ t₀ ht₀ t₁ ht₁ e he⟩) v
      have hbd10 : ∀ v : H,
          |stapledLinkAct (matrixPlaq L) a (U s₁ t₀) ℓ v -
            stapledLinkAct (matrixPlaq L) a (U s₀ t₀) ℓ v| ≤ ε₁ := fun v ↦ by
        have h := (hbd_act v).1.1
        rw [abs_of_nonneg ha] at h
        exact h
      have hbd01 : ∀ v : H,
          |stapledLinkAct (matrixPlaq L) a (U s₀ t₁) ℓ v -
            stapledLinkAct (matrixPlaq L) a (U s₀ t₀) ℓ v| ≤ ε₂ := fun v ↦ by
        have h := (hbd_act v).2.1.1
        rw [abs_of_nonneg ha] at h
        exact h
      have hbd11 : ∀ v : H,
          |(stapledLinkAct (matrixPlaq L) a (U s₁ t₁) ℓ v -
              stapledLinkAct (matrixPlaq L) a (U s₁ t₀) ℓ v) -
            (stapledLinkAct (matrixPlaq L) a (U s₀ t₁) ℓ v -
              stapledLinkAct (matrixPlaq L) a (U s₀ t₀) ℓ v)| ≤ ε₁₂ := fun v ↦ by
        have h := (hbd_act v).2.2
        rw [abs_of_nonneg ha] at h
        exact h
      obtain ⟨ha₁_b, ha₂_b, ha₁₂_b⟩ := setIntegral_exp_ratios_mixed_le_cccl hS_meas.compl
        (hact_c_lin s₀ t₀) (hact_c_lin s₁ t₀) (hact_c_lin s₀ t₁) (hact_c_lin s₁ t₁)
        hε₁_nn hε₂_nn hε₁₂_nn hε₁_8 hε₂_8 hε₁₂_16 hZt_pos hbd10 hbd01 hbd11
      obtain ⟨hb₁_b, hb₂_b, hb₁₂_b⟩ := setIntegral_exp_ratios_mixed_le_cccl hS_meas
        (hact_c_lin s₀ t₀) (hact_c_lin s₁ t₀) (hact_c_lin s₀ t₁) (hact_c_lin s₁ t₁)
        hε₁_nn hε₂_nn hε₁₂_nn hε₁_8 hε₂_8 hε₁₂_16 hZb00 hbd10 hbd01 hbd11
      have hrat_mix := abs_log_one_add_ratio_mixedDiff_le_cccl
        hR_nn hε₁_nn hε₂_nn hε₁₂_nn hε₁_8 hε₂_8 hε₁₂_16 hsmall
        ha₁_b hb₁_b ha₂_b hb₂_b ha₁₂_b hb₁₂_b
      have hft_id : ∀ (s' t' : ℝ), 0 < Z_box s' t' →
          Real.log (1 + R * ((Z_tail s' t' / Z_tail s₀ t₀) /
            (Z_box s' t' / Z_box s₀ t₀))) = f_t s' t' := fun s' t' hZb' ↦ by
        dsimp only [f_t, R]
        congr 1; congr 1
        field_simp [hZt_pos.ne', hZb00.ne', hZb'.ne']
      rw [hft_id s₁ t₁ hZb11, hft_id s₀ t₁ hZb01, hft_id s₁ t₀ hZb10] at hrat_mix
      change |((f_t s₁ t₁ - f_t s₀ t₁) - (f_t s₁ t₀ - f_t s₀ t₀))| ≤ _ at hrat_mix
      refine hrat_mix.trans ?_
      rw [hcomb_eq]
      have hRa1 : R * a ≤ R_max * a := mul_le_mul_of_nonneg_right hR_le ha
      have hRa2 : R * (a ^ 2) ≤ R_max * a := by
        have h1 : R * (a ^ 2) ≤ R_max :=
          (mul_le_mul_of_nonneg_right hR_a2 (sq_nonneg a)).trans_eq
            (div_mul_cancel₀ R_max (pow_pos ha_pos 2).ne')
        exact h1.trans (le_mul_of_one_le_right hRmax_nn ha1)
      have hcore : R * (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) ≤
          R_max * (7680 * sd + 15264 * (L.repDim : ℝ)) * a := by
        have m1 := mul_le_mul_of_nonneg_left hRa1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7680) hsd_nn)
        have m2 := mul_le_mul_of_nonneg_left hRa2
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15264) (Nat.cast_nonneg (α := ℝ) L.repDim))
        linarith
      have h1R : 1 + R ≤ 1 + R_max := by linarith
      have hrew1 : 2 * R * (1 + R) *
          ((7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2) * δ₁_N * δ₂_N) =
          2 * ((1 + R) * (R * (7680 * sd * a + 15264 * (L.repDim : ℝ) * a ^ 2))) *
            (δ₁_N * δ₂_N) := by ring
      rw [hrew1]
      have hm := mul_le_mul h1R hcore
        (mul_nonneg hR_nn hcoef_nn) (by linarith)
      have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hδ₁N_nn hδ₂N_nn)
      linarith
  have htel_ft : ((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)) -
            f_t ((i : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))) -
          (f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) -
            f_t ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)))) := by
    have hinner : ∀ i : ℕ,
        (∑ j ∈ Finset.range N,
          ((f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)) -
              f_t ((i : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ))) -
            (f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) -
              f_t ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))))) =
        (f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) 1 - f_t ((i : ℝ) / (N : ℝ)) 1) -
          (f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) 0 - f_t ((i : ℝ) / (N : ℝ)) 0) :=
      fun i ↦ by
        have hs := Finset.sum_range_sub
          (fun j : ℕ ↦ f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) -
            f_t ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))) N
        rw [Nat.cast_zero, zero_div, div_self hN_r_pos.ne'] at hs
        exact hs
    simp_rw [hinner]
    have houter := Finset.sum_range_sub
      (fun i : ℕ ↦ f_t ((i : ℝ) / (N : ℝ)) 1 - f_t ((i : ℝ) / (N : ℝ)) 0) N
    rw [Nat.cast_zero, zero_div, div_self hN_r_pos.ne'] at houter
    have hsum_ord :
        (∑ i ∈ Finset.range N,
          ((f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) 1 - f_t ((i : ℝ) / (N : ℝ)) 1) -
            (f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) 0 - f_t ((i : ℝ) / (N : ℝ)) 0))) =
        ∑ i ∈ Finset.range N,
          ((f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) 1 -
              f_t (((i + 1 : ℕ) : ℝ) / (N : ℝ)) 0) -
            (f_t ((i : ℝ) / (N : ℝ)) 1 - f_t ((i : ℝ) / (N : ℝ)) 0)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_ord]
    linarith [houter]
  rw [htel_ft]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj ↦ hcell_tail i hi j hj)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set C_tail :=
    (2 * R_max * (1 + R_max) * (7680 * sd + 15264 * (L.repDim : ℝ))) * a
  calc (N : ℝ) * ((N : ℝ) * (C_tail * (δ₁ / (N : ℝ)) * (δ₂ / (N : ℝ))))
      = C_tail * ((N : ℝ) * (δ₁ / (N : ℝ))) * ((N : ℝ) * (δ₂ / (N : ℝ))) := by ring
    _ = C_tail * δ₁ * δ₂ := by
      rw [mul_div_cancel₀ δ₁ hN_r_pos.ne', mul_div_cancel₀ δ₂ hN_r_pos.ne']

/-- **`CCCL1` (`stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a`).**
    Along any two-parameter family `U : ℝ → ℝ → Link4D Nf → carrierRange L` on `[0, 1]^2` where
    `s` varies block `ℓ.1` with rate `δ₁ ≤ 2` (fixing `shiftSite4D ℓ.1 ℓ.2`), `t` varies block
    `shiftSite4D ℓ.1 ℓ.2` with rate `δ₂ ≤ 2` (fixing `ℓ.1`), and all `192` stapled paths remain
    within `cleanCollarPathRadius L` of a reference carrier element `P_0`, the mixed difference of
    `-Real.log (stapledLinkKer ...)` is bounded by `cleanStapledKerCrossConst L * a * δ₁ * δ₂`,
    strictly linear in `a ≥ 0` with zero exponential growth in `a`. -/
theorem stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a : ℝ} (ha : 0 ≤ a) (ℓ : Link4D Nc)
    (U : ℝ → ℝ → Link4D Nf → carrierRange L) (P_0 : carrierRange L)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ₁_le : δ₁ ≤ 2) (hδ₂_le : δ₂ ≤ 2)
    (hcollar : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((stapledPathHolonomy (U s t) ℓ η σ).1.1 - P_0.1.1) ≤
          cleanCollarPathRadius L)
    (h1_move : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
        frobNorm ((U s' t e).1.1 - (U s t e).1.1) ≤ δ₁ * |s' - s|)
    (h1_fix : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 → U s' t e = U s t e)
    (h2_move : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
          frobNorm ((U s t' e).1.1 - (U s t e).1.1) ≤ δ₂ * |t' - t|)
    (h2_fix : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 = ℓ.1 → U s t' e = U s t e)
    (v₀ : carrierRange L) :
    let K := fun s t ↦ -Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U s t) ℓ v₀)
    |(K 1 1 - K 0 1) - (K 1 0 - K 0 0)| ≤ cleanStapledKerCrossConst L * a * δ₁ * δ₂ := by
  intro K
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let sd := Real.sqrt (L.repDim : ℝ)
  have hsd_nn : 0 ≤ sd := Real.sqrt_nonneg _
  by_cases ha_one : a ≤ 1
  · -- Small-sharpness regime `0 ≤ a ≤ 1`: direct from Root 888 (`SKCF1`)
    have hlow := stapledLinkKer_negLog_mixedDiff_le L hNf a ℓ
      (U₀₀ := U 0 0) (U₁₀ := U 1 0) (U₀₁ := U 0 1) (U₁₁ := U 1 1)
      hδ₁ hδ₂ hδ₁_le hδ₂_le
      (fun e he ↦ ⟨by simpa using h1_move 0 h01 1 h11 0 h01 e he,
                    by simpa using h1_move 0 h01 1 h11 1 h11 e he⟩)
      (fun e he ↦ ⟨h1_fix 0 h01 1 h11 0 h01 e he, h1_fix 0 h01 1 h11 1 h11 e he⟩)
      (fun e he ↦ ⟨by simpa using h2_move 0 h01 0 h01 1 h11 e he,
                    by simpa using h2_move 1 h11 0 h01 1 h11 e he⟩)
      (fun e he ↦ ⟨h2_fix 0 h01 0 h01 1 h11 e he, h2_fix 1 h11 0 h01 1 h11 e he⟩) v₀
    dsimp only at hlow
    have hord : (K 1 1 - K 0 1) - (K 1 0 - K 0 0) =
        (K 1 1 - K 1 0) - (K 0 1 - K 0 0) := by ring
    rw [hord]
    rw [abs_of_nonneg ha] at hlow
    refine hlow.trans ?_
    have hexp_le : Real.exp (40 * sd * a) ≤ Real.exp (40 * sd) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfac_le : 1 + 2 * sd * a * Real.exp (40 * sd * a) ≤
        1 + 2 * sd * Real.exp (40 * sd) := by
      have hm1 : a * Real.exp (40 * sd * a) ≤ 1 * Real.exp (40 * sd) :=
        mul_le_mul ha_one hexp_le (Real.exp_pos _).le zero_le_one
      nlinarith
    have hc_le : 48 * sd * (1 + 2 * sd * Real.exp (40 * sd)) ≤ cleanStapledKerCrossConst L :=
      le_max_left _ _
    have hm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac_le (by positivity : 0 ≤ 48 * sd * a))
      (mul_nonneg hδ₁ hδ₂)
    have hm3 := mul_le_mul_of_nonneg_right hc_le (by positivity : 0 ≤ a * δ₁ * δ₂)
    nlinarith
  · -- Large-sharpness regime `1 ≤ a`: Root 866 (`MFS3`) on `S_cube` + damped tail
    have ha1 : 1 ≤ a := (not_le.mp ha_one).le
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let m := blockFibreLieDim L
    let r_b := cleanCollarChartRadius L
    have hrb_pos := cleanCollarChartRadius_pos L
    have hrb_bds := cleanCollarChartRadius_bounds L
    have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
    have hK_eq : ∀ s t : ℝ,
        K s t = -stapledLinkAct (matrixPlaq L) a (U s t) ℓ v₀ +
          Real.log (stapledLinkNorm H (matrixPlaq L) a (U s t) ℓ) := fun s t ↦ by
      dsimp only [K]
      unfold stapledLinkKer
      rw [Real.log_div (Real.exp_pos _).ne'
        (stapledLinkNorm_pos H hs_c a (U s t) ℓ).ne', Real.log_exp]
      ring
    -- 1. Numerator `-stapledLinkAct` mixed difference (`≤ 24 * sd * a * δ₁ * δ₂`)
    have hact_mix : |-((stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
          stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀) -
        (stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀ -
          stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀))| ≤
        24 * sd * a * δ₁ * δ₂ := by
      have hm := (stapledLinkAct_mixedDiff_le L hNf a ℓ
        (U₀₀ := U 0 0) (U₁₀ := U 1 0) (U₀₁ := U 0 1) (U₁₁ := U 1 1)
        hδ₁ hδ₂
        (fun e he ↦ ⟨by simpa using h1_move 0 h01 1 h11 0 h01 e he,
                      by simpa using h1_move 0 h01 1 h11 1 h11 e he⟩)
        (fun e he ↦ ⟨h1_fix 0 h01 1 h11 0 h01 e he, h1_fix 0 h01 1 h11 1 h11 e he⟩)
        (fun e he ↦ ⟨by simpa using h2_move 0 h01 0 h01 1 h11 e he,
                      by simpa using h2_move 1 h11 0 h01 1 h11 e he⟩)
        (fun e he ↦ ⟨h2_fix 0 h01 0 h01 1 h11 e he, h2_fix 1 h11 0 h01 1 h11 e he⟩) v₀).2.2
      rw [abs_neg, show (stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀) -
          (stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀) =
          (stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀) -
          (stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀) by ring]
      rwa [abs_of_nonneg ha] at hm
    -- 2. Split `stapledLinkNorm = Z_box + Z_tail` on `S_cube`
    let S_cube : Set H := (fun g : H ↦ P_0 * g) '' expCubeSet H hCl r_b
    let Z_box : ℝ → ℝ → ℝ := fun s t ↦
      ∫ v in S_cube, Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) ∂(probHaar H)
    let Z_tail : ℝ → ℝ → ℝ := fun s t ↦
      ∫ v in S_cubeᶜ, Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) ∂(probHaar H)
    have hact_c_lin : ∀ s t : ℝ,
        Continuous (fun v : H ↦ stapledLinkAct (matrixPlaq L) a (U s t) ℓ v) :=
      fun s t ↦ by
        unfold stapledLinkAct
        exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦ hs_c.comp (continuous_const.mul continuous_id))
    have hact_cont : ∀ s t : ℝ,
        Continuous (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v)) :=
      fun s t ↦ Real.continuous_exp.comp (hact_c_lin s t)
    have hS_meas : MeasurableSet S_cube :=
      (probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl P_0
        (hact_cont 0 0) hrb_pos hrb_bds.2.1).1
    have hZ_split : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < Z_box s t ∧
        Real.log (stapledLinkNorm H (matrixPlaq L) a (U s t) ℓ) =
          Real.log (Z_box s t) + Real.log (1 + Z_tail s t / Z_box s t) :=
      fun s hs t ht ↦ by
        have htb := tail_div_box_le_ceiling_cccl L ha1 ℓ (U s t) P_0 (hcollar s hs t ht)
        have : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
        have hint : Integrable
            (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ v)) (probHaar H) :=
          (hact_cont s t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hsum_eq : Z_box s t + Z_tail s t =
            stapledLinkNorm H (matrixPlaq L) a (U s t) ℓ :=
          MeasureTheory.integral_add_compl hS_meas hint
        have hZb_pos : 0 < Z_box s t := htb.1
        have hZt_nn : 0 ≤ Z_tail s t :=
          MeasureTheory.setIntegral_nonneg hS_meas.compl fun _ _ ↦ (Real.exp_pos _).le
        refine ⟨hZb_pos, ?_⟩
        rw [← hsum_eq, ← Real.log_mul hZb_pos.ne' (by positivity)]
        congr 1
        rw [mul_add, mul_one, mul_div_cancel₀ _ hZb_pos.ne']
    -- 3. Express `Real.log (Z_box s t)` via `boxFreeEnergy` and apply Root 866 (`MFS3`)
    let Φ : ℝ → ℝ → (Fin m → ℝ) → ℝ := fun s t x ↦
      -stapledLinkAct (matrixPlaq L) a (U s t) ℓ
          (P_0 * expEucl H hCl (WithLp.toLp 2 x)) -
        Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x))))
    have hslice_c : Continuous (fun x : Fin m → ℝ ↦ WithLp.toLp 2 x) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous
    have hΦ_c : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t) :=
      fun s _ t _ ↦ by
        dsimp only [Φ]
        have h1 : Continuous (fun x : Fin m → ℝ ↦
            stapledLinkAct (matrixPlaq L) a (U s t) ℓ
              (P_0 * expEucl H hCl (WithLp.toLp 2 x))) := by
          simp_rw [stapledLinkAct_def]
          exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
            continuous_finsetSum _ fun _ _ ↦ hs_c.comp (continuous_const.mul
              (continuous_const.mul ((continuous_expEucl H hCl).comp hslice_c))))
        have h2 : Continuous (fun x : Fin m → ℝ ↦
            max ((1 / 2 : ℝ) ^ m) (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x)))) :=
          continuous_const.max ((continuous_jacEucl H hCl).comp hslice_c)
        exact h1.neg.sub (h2.log fun _ ↦
          (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m) (le_max_left _ _)).ne')
    have hZbox_free : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.log (Z_box s t) = Real.log (haarChartConst H hCl) -
          boxFreeEnergy m (-r_b) r_b (Φ s t) := fun s hs t ht ↦ by
      have hp := (probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl P_0
        (hact_cont s t) hrb_pos hrb_bds.2.1).2
      dsimp only [Z_box, S_cube]
      rw [hp, cubeIterIntegral_eq_boxIterIntegral_cccl]
      have hbox_eq : boxIterIntegral m (-r_b) r_b
            (fun x : Fin m → ℝ ↦
              Real.exp (stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 x))) *
                haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x))) =
          boxIterIntegral m (-r_b) r_b (fun x ↦ Real.exp (-Φ s t x)) := by
        refine boxIterIntegral_congr_on_box_cccl m (by linarith) fun x hx ↦ ?_
        have hnorm10 : frobNorm (chartToLie H hCl (WithLp.toLp 2 x)).1 ≤ 1 / 10 := by
          rw [frobNorm_chartToLie]
          have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_b) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_b ^ 2) fun i _ ↦ ?_).trans ?_
            · nlinarith [(hx i).1, (hx i).2, hrb_pos.le]
            · simp [Finset.sum_const, nsmul_eq_mul]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          exact habs.trans (hrb_bds.2.2.1.trans (by norm_num))
        dsimp only [Φ]
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian hnorm10)]
        have hneg : -(-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
              (P_0 * expEucl H hCl (WithLp.toLp 2 x)) -
            Real.log (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x)))) =
          stapledLinkAct (matrixPlaq L) a (U s t) ℓ
              (P_0 * expEucl H hCl (WithLp.toLp 2 x)) +
            Real.log (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x))) := by ring
        rw [hneg, Real.exp_add, Real.exp_log (haarExpJacobian_pos hnorm10)]
      rw [hbox_eq]
      have hbp := boxPartition_pos (D := m) (a := -r_b) (b := r_b)
        (by linarith) (hΦ_c s hs t ht)
      rw [Real.log_mul (haarChartConst_pos H hCl).ne' hbp.ne']
      unfold boxFreeEnergy
      ring
    have hΦ_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x y : Fin m → ℝ, (∀ i, x i ∈ Set.Icc (-r_b) r_b) →
          (∀ i, y i ∈ Set.Icc (-r_b) r_b) →
          Φ s t (fun i ↦ (x i + y i) / 2) ≤
            (Φ s t x + Φ s t y) / 2 - ((a / 8) / 8) * ∑ i : Fin m, (x i - y i) ^ 2 :=
      fun s hs t ht x y hx hy ↦ by
        have hnorm_rj : ∀ {z : Fin m → ℝ}, (∀ i, z i ∈ Set.Icc (-r_b) r_b) →
            ‖WithLp.toLp 2 z‖ ≤
              Classical.choose (negLog_haarExpJacobian_midpoint_convex L) ∧
            frobNorm (chartToLie H hCl (WithLp.toLp 2 z)).1 ≤ 1 / 10 := by
          intro z hz
          have hsq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_b) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_b ^ 2) fun i _ ↦ ?_).trans ?_
            · nlinarith [(hz i).1, (hz i).2, hrb_pos.le]
            · simp [Finset.sum_const, nsmul_eq_mul]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          obtain ⟨hrj_pos, _, _⟩ :=
            Classical.choose_spec (negLog_haarExpJacobian_midpoint_convex L)
          refine ⟨habs.trans (hrb_bds.1.trans (by linarith)), ?_⟩
          rw [frobNorm_chartToLie]
          exact habs.trans (hrb_bds.2.2.1.trans (by norm_num))
        let mid : Fin m → ℝ := fun i ↦ (x i + y i) / 2
        have hmid : ∀ i, mid i ∈ Set.Icc (-r_b) r_b := fun i ↦
          ⟨by dsimp [mid]; linarith [(hx i).1, (hy i).1],
           by dsimp [mid]; linarith [(hx i).2, (hy i).2]⟩
        have hjac_mid : (-Real.log (max ((1 / 2 : ℝ) ^ m)
              (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 mid))))) ≤
            ((-Real.log (max ((1 / 2 : ℝ) ^ m)
                (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 x))))) +
              (-Real.log (max ((1 / 2 : ℝ) ^ m)
                (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 y)))))) / 2 := by
          rw [max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_rj hmid).2),
            max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_rj hx).2),
            max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_rj hy).2)]
          have hmid_lp : WithLp.toLp 2 mid =
              (1 / 2 : ℝ) • (WithLp.toLp 2 x + WithLp.toLp 2 y) := by
            ext i; dsimp [mid]; ring
          rw [hmid_lp]
          have hj := (Classical.choose_spec
            (negLog_haarExpJacobian_midpoint_convex L)).2.2
            (WithLp.toLp 2 x) (WithLp.toLp 2 y) (hnorm_rj hx).1 (hnorm_rj hy).1
          have hkr_nn : 0 ≤ (killingRatio L / 384) *
              ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 :=
            mul_nonneg (div_nonneg (killingRatio_pos L).le (by norm_num)) (sq_nonneg _)
          linarith
        have hact_mid : (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
              (P_0 * expEucl H hCl (WithLp.toLp 2 mid))) ≤
            ((-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 x))) +
              (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 y)))) / 2 -
            (a / 64) * ∑ i : Fin m, (x i - y i) ^ 2 := by
          have hpt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              (-matrixPlaq L ((stapledPathHolonomy (U s t) ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 mid)))) ≤
                ((-matrixPlaq L ((stapledPathHolonomy (U s t) ℓ η σ)⁻¹ *
                    (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) +
                  (-matrixPlaq L ((stapledPathHolonomy (U s t) ℓ η σ)⁻¹ *
                    (P_0 * expEucl H hCl (WithLp.toLp 2 y))))) / 2 -
                (1 / 64 : ℝ) * ∑ i : Fin m, (x i - y i) ^ 2 := fun η hη σ ↦ by
            set Q : H := (stapledPathHolonomy (U s t) ℓ η σ)⁻¹ * P_0
            have hQ128 : frobNorm (Q.1.1 - 1) ≤ 1 / 128 := by
              have hm : (stapledPathHolonomy (U s t) ℓ η σ).1.1 * (Q.1.1 - 1) =
                  P_0.1.1 - (stapledPathHolonomy (U s t) ℓ η σ).1.1 := by
                rw [Matrix.mul_sub, Matrix.mul_one]
                have h1 : (stapledPathHolonomy (U s t) ℓ η σ).1.1 * Q.1.1 =
                    (stapledPathHolonomy (U s t) ℓ η σ * Q).1.1 := rfl
                rw [h1]; dsimp only [Q]; rw [mul_inv_cancel_left]
              rw [← frobNorm_unitary_mul_left_cccl
                (stapledPathHolonomy (U s t) ℓ η σ).1 (Q.1.1 - 1), hm]
              have hneg : P_0.1.1 - (stapledPathHolonomy (U s t) ℓ η σ).1.1 =
                  -((stapledPathHolonomy (U s t) ℓ η σ).1.1 - P_0.1.1) := by abel
              rw [hneg, frobNorm_neg]
              exact (hcollar s hs t ht η hη σ).trans (cleanCollarPathRadius_props L).2
            simp_rw [← mul_assoc]
            exact neg_matrixPlaq_clean_midpoint_strong_convex L hQ128 hrb_bds.2.2.1 hx hy
          have h192 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) = 192 := by
            have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
              intro μ_ℓ; fin_cases μ_ℓ <;> decide
            have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
            simp [Finset.sum_const, h8 ℓ.2, h24]; norm_num
          simp_rw [stapledLinkAct_def]
          have hsum := Finset.sum_le_sum fun η hη ↦
            Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hpt η hη σ
          simp only [Finset.sum_sub_distrib, ← Finset.sum_div,
            Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
          have hc_sum : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              (1 / 64 : ℝ) * ∑ i : Fin m, (x i - y i) ^ 2) =
              3 * ∑ i : Fin m, (x i - y i) ^ 2 := by
            have h1 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                (1 / 64 : ℝ) * ∑ i : Fin m, (x i - y i) ^ 2) =
                (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) *
                  ((1 / 64 : ℝ) * ∑ i : Fin m, (x i - y i) ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_mul]; simp
            rw [h1, h192]; ring
          rw [hc_sum] at hsum
          have hm_a := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ a / 192)
          have hneg_act : ∀ z_pt : H,
              -(a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                  matrixPlaq L ((stapledPathHolonomy (U s t) ℓ η σ)⁻¹ * z_pt)) =
                a / 192 * (-∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                  matrixPlaq L ((stapledPathHolonomy (U s t) ℓ η σ)⁻¹ * z_pt)) :=
            fun _ ↦ by ring
          rw [hneg_act, hneg_act, hneg_act]
          linarith
        dsimp only [Φ]
        change (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
              (P_0 * expEucl H hCl (WithLp.toLp 2 mid))) +
            (-Real.log (max ((1 / 2 : ℝ) ^ m)
              (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 mid))))) ≤ _
        linarith
    have hΦ_lip_x : ∀ {U₁ U₂ : Link4D Nf → H} {δ_u : ℝ}, 0 ≤ δ_u →
        (∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 -
            (stapledPathHolonomy U₂ ℓ η σ).1.1) ≤ δ_u) →
        ∀ x y : Fin m → ℝ, (∀ i, x i ∈ Set.Icc (-r_b) r_b) →
          (∀ i, y i ∈ Set.Icc (-r_b) r_b) →
          |((-stapledLinkAct (matrixPlaq L) a U₁ ℓ (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
              (-stapledLinkAct (matrixPlaq L) a U₂ ℓ (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) -
            ((-stapledLinkAct (matrixPlaq L) a U₁ ℓ (P_0 * expEucl H hCl (WithLp.toLp 2 y))) -
              (-stapledLinkAct (matrixPlaq L) a U₂ ℓ (P_0 * expEucl H hCl (WithLp.toLp 2 y))))| ≤
            ((3 / 2 : ℝ) * a * δ_u) * Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2) := by
      intro U₁ U₂ δ_u _ hP_diff x y hx hy
      have hnorm10 : ∀ {z : Fin m → ℝ}, (∀ i, z i ∈ Set.Icc (-r_b) r_b) →
          ‖WithLp.toLp 2 z‖ ≤ 1 / 10 := by
        intro z hz
        have hsq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_b) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          refine (Finset.sum_le_sum (g := fun _ ↦ r_b ^ 2) fun i _ ↦ ?_).trans ?_
          · nlinarith [(hz i).1, (hz i).2, hrb_pos.le]
          · simp [Finset.sum_const, nsmul_eq_mul]
        have habs := sq_le_sq.mp hsq
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
        exact habs.trans (hrb_bds.2.2.1.trans (by norm_num))
      have hexp_diff : frobNorm (((expEucl H hCl (WithLp.toLp 2 x)).1.1 -
          (expEucl H hCl (WithLp.toLp 2 y)).1.1)) ≤
          (3 / 2 : ℝ) * Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2) := by
        have hb := (expEucl_biLipschitz_tenth H hCl (hnorm10 hx) (hnorm10 hy)).2
        have hnorm_eq : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ =
            Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
          rfl
        rwa [hnorm_eq] at hb
      have hpt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          |(matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
              matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) -
            (matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 y))) -
              matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 y))))| ≤
            (3 / 2 : ℝ) * δ_u * Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2) :=
        fun η hη σ ↦ by
          unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
          dsimp only
          rw [← Complex.sub_re, ← Complex.sub_re, ← Complex.sub_re,
            ← Matrix.trace_sub, ← Matrix.trace_sub, ← Matrix.trace_sub]
          have halg :
              ((((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                    (P_0 * expEucl H hCl (WithLp.toLp 2 x))).1.1 -
                  ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                    (P_0 * expEucl H hCl (WithLp.toLp 2 x))).1.1) -
                (((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                    (P_0 * expEucl H hCl (WithLp.toLp 2 y))).1.1 -
                  ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                    (P_0 * expEucl H hCl (WithLp.toLp 2 y))).1.1)) =
              ((((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1 -
                  ((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1) * P_0.1.1) *
                ((expEucl H hCl (WithLp.toLp 2 x)).1.1 -
                  (expEucl H hCl (WithLp.toLp 2 y)).1.1) := by
            change (((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1 *
                  (P_0.1.1 * (expEucl H hCl (WithLp.toLp 2 x)).1.1) -
                ((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1 *
                  (P_0.1.1 * (expEucl H hCl (WithLp.toLp 2 x)).1.1)) -
              (((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1 *
                  (P_0.1.1 * (expEucl H hCl (WithLp.toLp 2 y)).1.1) -
                ((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1 *
                  (P_0.1.1 * (expEucl H hCl (WithLp.toLp 2 y)).1.1)) = _
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          rw [halg]
          refine (abs_re_trace_mul_le_frob_mul_cccl _ _).trans ?_
          rw [frobNorm_unitary_mul_right_cccl _ P_0.1]
          have hinv : frobNorm (((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1 -
              ((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1) =
              frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 -
                (stapledPathHolonomy U₂ ℓ η σ).1.1) := by
            change frobNorm ((stapledPathHolonomy U₂ ℓ η σ).1.1ᴴ -
              (stapledPathHolonomy U₁ ℓ η σ).1.1ᴴ) = _
            rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
            have hneg : (stapledPathHolonomy U₂ ℓ η σ).1.1 -
                (stapledPathHolonomy U₁ ℓ η σ).1.1 =
                -((stapledPathHolonomy U₁ ℓ η σ).1.1 -
                  (stapledPathHolonomy U₂ ℓ η σ).1.1) := by abel
            rw [hneg, frobNorm_neg]
          rw [hinv]
          have hm := mul_le_mul (hP_diff η hη σ) hexp_diff (frobNorm_nonneg _)
            (by positivity)
          linarith
      have h192 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) = 192 := by
        have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
          intro μ_ℓ; fin_cases μ_ℓ <;> decide
        have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
        simp [Finset.sum_const, h8 ℓ.2, h24]; norm_num
      simp_rw [stapledLinkAct_def]
      have halg_sum :
          ((-((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x))))) -
            (-((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x)))))) -
          ((-((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 y))))) -
            (-((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 y)))))) =
          (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
                matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) -
              (matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 y))) -
                matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                  (P_0 * expEucl H hCl (WithLp.toLp 2 y))))) := by
        simp only [Finset.sum_sub_distrib]; ring
      rw [halg_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 192)]
      have hs_le : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
              matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) -
            (matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 y))) -
              matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ *
                (P_0 * expEucl H hCl (WithLp.toLp 2 y)))))| ≤
          192 * ((3 / 2 : ℝ) * δ_u * Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun η hη ↦
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun σ _ ↦ hpt η hη σ)).trans_eq ?_
        have h1 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            (3 / 2 : ℝ) * δ_u * Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2)) =
            (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) *
              ((3 / 2 : ℝ) * δ_u * Real.sqrt (∑ i : Fin m, (x i - y i) ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; simp
        rw [h1, h192]
      have hm := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ a / 192)
      linarith
    have hΦ_mfs := boxFreeEnergy_abs_mixed_difference_le (D := m) (a := -r_b) (b := r_b)
      (κ := a / 8) (ℓ₁ := 9 * a * δ₁) (ℓ₂ := 6 * a * δ₂)
      (m := 24 * sd * a * δ₁ * δ₂)
      (by linarith) (by positivity) (by positivity) (by positivity)
      hΦ_c hΦ_sc
      (fun s hs s' hs' t ht x y hx hy ↦ by
        have hcancel : (Φ s' t x - Φ s t x) - (Φ s' t y - Φ s t y) =
            ((-stapledLinkAct (matrixPlaq L) a (U s' t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
              (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) -
            ((-stapledLinkAct (matrixPlaq L) a (U s' t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 y))) -
              (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 y)))) := by
          dsimp only [Φ]; ring
        rw [hcancel]
        refine (hΦ_lip_x (δ_u := 6 * (δ₁ * |s' - s|)) (by positivity)
          (fun η hη σ ↦ ?_) x y hx hy).trans_eq (by ring)
        have hp := stapledPathHolonomy_frob_diff_le_cccl L hNf ℓ
          (δ₁ := δ₁ * |s' - s|) (δ₂ := 0) (by positivity) le_rfl
          (h1_move s hs s' hs' t ht)
          (fun e he ↦ by rw [h1_fix s hs s' hs' t ht e he, sub_self, frobNorm_zero]) hη σ
        linarith)
      (fun s hs t ht t' ht' x y hx hy ↦ by
        have hcancel : (Φ s t' x - Φ s t x) - (Φ s t' y - Φ s t y) =
            ((-stapledLinkAct (matrixPlaq L) a (U s t') ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
              (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) -
            ((-stapledLinkAct (matrixPlaq L) a (U s t') ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 y))) -
              (-stapledLinkAct (matrixPlaq L) a (U s t) ℓ
                (P_0 * expEucl H hCl (WithLp.toLp 2 y)))) := by
          dsimp only [Φ]; ring
        rw [hcancel]
        refine (hΦ_lip_x (δ_u := 4 * (δ₂ * |t' - t|)) (by positivity)
          (fun η hη σ ↦ ?_) x y hx hy).trans_eq (by ring)
        have hp := stapledPathHolonomy_frob_diff_le_cccl L hNf ℓ
          (δ₁ := 0) (δ₂ := δ₂ * |t' - t|) le_rfl (by positivity)
          (fun e he ↦ by rw [h2_fix s hs t ht t' ht' e he, sub_self, frobNorm_zero])
          (h2_move s hs t ht t' ht') hη σ
        linarith)
      (fun s hs s' hs' x _ ↦ by
        have hcancel : (Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x) =
            -((stapledLinkAct (matrixPlaq L) a (U s' 1) ℓ
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x)) -
                stapledLinkAct (matrixPlaq L) a (U s' 0) ℓ
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x))) -
              (stapledLinkAct (matrixPlaq L) a (U s 1) ℓ
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x)) -
                stapledLinkAct (matrixPlaq L) a (U s 0) ℓ
                  (P_0 * expEucl H hCl (WithLp.toLp 2 x)))) := by
          dsimp only [Φ]; ring
        rw [hcancel, abs_neg]
        have hm := (stapledLinkAct_mixedDiff_le L hNf a ℓ
          (U₀₀ := U s 0) (U₁₀ := U s' 0) (U₀₁ := U s 1) (U₁₁ := U s' 1)
          (δ₁ := δ₁ * |s' - s|) (δ₂ := δ₂) (by positivity) hδ₂
          (fun e he ↦ ⟨h1_move s hs s' hs' 0 h01 e he, h1_move s hs s' hs' 1 h11 e he⟩)
          (fun e he ↦ ⟨h1_fix s hs s' hs' 0 h01 e he, h1_fix s hs s' hs' 1 h11 e he⟩)
          (fun e he ↦ ⟨by simpa using h2_move s hs 0 h01 1 h11 e he,
                        by simpa using h2_move s' hs' 0 h01 1 h11 e he⟩)
          (fun e he ↦ ⟨h2_fix s hs 0 h01 1 h11 e he, h2_fix s' hs' 0 h01 1 h11 e he⟩)
          (P_0 * expEucl H hCl (WithLp.toLp 2 x))).2.2
        rw [abs_of_nonneg ha] at hm
        refine hm.trans_eq (by ring))
    have hZbox_mix : |((Real.log (Z_box 1 1) - Real.log (Z_box 0 1)) -
          (Real.log (Z_box 1 0) - Real.log (Z_box 0 0)))| ≤
        (24 * sd + 432) * a * δ₁ * δ₂ := by
      rw [hZbox_free 1 h11 1 h11, hZbox_free 0 h01 1 h11,
        hZbox_free 1 h11 0 h01, hZbox_free 0 h01 0 h01]
      have halg : ((Real.log (haarChartConst H hCl) - boxFreeEnergy m (-r_b) r_b (Φ 1 1)) -
            (Real.log (haarChartConst H hCl) - boxFreeEnergy m (-r_b) r_b (Φ 0 1))) -
          ((Real.log (haarChartConst H hCl) - boxFreeEnergy m (-r_b) r_b (Φ 1 0)) -
            (Real.log (haarChartConst H hCl) - boxFreeEnergy m (-r_b) r_b (Φ 0 0))) =
          -((boxFreeEnergy m (-r_b) r_b (Φ 1 1) - boxFreeEnergy m (-r_b) r_b (Φ 0 1)) -
            (boxFreeEnergy m (-r_b) r_b (Φ 1 0) - boxFreeEnergy m (-r_b) r_b (Φ 0 0))) := by
        ring
      rw [halg, abs_neg]
      refine hΦ_mfs.trans_eq ?_
      field_simp [ha_pos.ne']
      ring
    -- 4. Tail `log(1 + Z_tail / Z_box)` mixed difference via `log_one_add_tailRatio_...`
    let f_t : ℝ → ℝ → ℝ := fun s t ↦ Real.log (1 + Z_tail s t / Z_box s t)
    obtain ⟨R_max, hRmax_def⟩ : ∃ R_max : ℝ, R_max = tail_ratio_ceiling_const L := ⟨_, rfl⟩
    have hRmax_nn : 0 ≤ R_max := by
      rw [hRmax_def]
      unfold tail_ratio_ceiling_const
      dsimp only
      have hrg := (cleanCollarGapRadius_props L).1
      have hhc := haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)
      positivity
    have hft_mix : |((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0))| ≤
        (2 * R_max * (1 + R_max) * (7680 * sd + 15264 * (L.repDim : ℝ))) * a * δ₁ * δ₂ := by
      rw [hRmax_def]
      exact log_one_add_tailRatio_cleanCollar_mixedDiff_le_cccl L hNf ha1 ℓ U P_0
        hδ₁ hδ₂ hcollar h1_move h1_fix h2_move h2_fix
    -- Combine `-stapledLinkAct` (`24 * sd`), `log Z_box` (`24 * sd + 432`), and `f_t`
    have hK_split : (K 1 1 - K 0 1) - (K 1 0 - K 0 0) =
        (-((stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀) -
            (stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀))) +
          ((Real.log (Z_box 1 1) - Real.log (Z_box 0 1)) -
            (Real.log (Z_box 1 0) - Real.log (Z_box 0 0))) +
          ((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0)) := by
      rw [hK_eq 1 1, hK_eq 0 1, hK_eq 1 0, hK_eq 0 0,
        (hZ_split 1 h11 1 h11).2, (hZ_split 0 h01 1 h11).2,
        (hZ_split 1 h11 0 h01).2, (hZ_split 0 h01 0 h01).2]
      dsimp only [f_t]
      ring
    rw [hK_split]
    have hsum3 : |(-((stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀) -
            (stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀))) +
          ((Real.log (Z_box 1 1) - Real.log (Z_box 0 1)) -
            (Real.log (Z_box 1 0) - Real.log (Z_box 0 0))) +
          ((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0))| ≤
        (48 * sd + 432 +
          2 * R_max * (1 + R_max) * (7680 * sd + 30528 * (L.repDim : ℝ))) * a * δ₁ * δ₂ := by
      have t12 := abs_add_le
        ((-((stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀) -
            (stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀))) +
          ((Real.log (Z_box 1 1) - Real.log (Z_box 0 1)) -
            (Real.log (Z_box 1 0) - Real.log (Z_box 0 0))))
        ((f_t 1 1 - f_t 0 1) - (f_t 1 0 - f_t 0 0))
      have t1 := abs_add_le
        (-((stapledLinkAct (matrixPlaq L) a (U 1 1) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 1) ℓ v₀) -
            (stapledLinkAct (matrixPlaq L) a (U 1 0) ℓ v₀ -
              stapledLinkAct (matrixPlaq L) a (U 0 0) ℓ v₀)))
        ((Real.log (Z_box 1 1) - Real.log (Z_box 0 1)) -
          (Real.log (Z_box 1 0) - Real.log (Z_box 0 0)))
      have hft_le :
          (2 * R_max * (1 + R_max) * (7680 * sd + 15264 * (L.repDim : ℝ))) * a * δ₁ * δ₂ ≤
          (2 * R_max * (1 + R_max) * (7680 * sd + 30528 * (L.repDim : ℝ))) * a * δ₁ * δ₂ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ ha) hδ₁) hδ₂
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) L.repDim])
          (by positivity : 0 ≤ 2 * R_max * (1 + R_max))
      have hcomb_eq3 : 24 * sd * a * δ₁ * δ₂ + (24 * sd + 432) * a * δ₁ * δ₂ +
          (2 * R_max * (1 + R_max) * (7680 * sd + 30528 * (L.repDim : ℝ))) * a * δ₁ * δ₂ =
          (48 * sd + 432 +
            2 * R_max * (1 + R_max) * (7680 * sd + 30528 * (L.repDim : ℝ))) * a * δ₁ * δ₂ := by
        ring
      linarith [t12, t1, hact_mix, hZbox_mix, hft_mix, hft_le, hcomb_eq3]
    refine hsum3.trans ?_
    rw [hRmax_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) hδ₁) hδ₂

/-- **`CCCL1` (`frustratedTwoPoint_logMean_mixedDiff_quadratic_bed`).**
    Sharpness bed (`M = 0` antipodal two-point model `Z(s, t) = (exp(a(s+t)) + exp(-a(s+t))) / 2`):
    without the clean-collar hypothesis, when opposing stapled paths cancel at zero mean (`M = 0`),
    the mixed difference of `log Z(s, t)` over `[0, δ₁] × [0, δ₂]` (`a * δ₁ ≤ 1 / 2`,
    `a * δ₂ ≤ 1 / 2`) grows quadratically as at least `(1 / 6) * a ^ 2 * δ₁ * δ₂`, proving that the
    clean-collar hypothesis in `stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a` is essential
    for linear `O(a)` scaling. -/
theorem frustratedTwoPoint_logMean_mixedDiff_quadratic_bed
    {a δ₁ δ₂ : ℝ} (ha : 0 ≤ a) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hx_le : a * δ₁ ≤ 1 / 2) (hy_le : a * δ₂ ≤ 1 / 2) :
    let Z : ℝ → ℝ → ℝ := fun s t ↦
      (Real.exp (a * (s + t)) + Real.exp (-(a * (s + t)))) / 2
    (1 / 6 : ℝ) * a ^ 2 * δ₁ * δ₂ ≤
      (Real.log (Z δ₁ δ₂) - Real.log (Z 0 δ₂)) -
        (Real.log (Z δ₁ 0) - Real.log (Z 0 0)) := by
  intro Z
  set x := a * δ₁
  set y := a * δ₂
  have hx_nn : 0 ≤ x := mul_nonneg ha hδ₁
  have hy_nn : 0 ≤ y := mul_nonneg ha hδ₂
  let c : ℝ → ℝ := fun u ↦ (Real.exp u + Real.exp (-u)) / 2
  let sh : ℝ → ℝ := fun u ↦ (Real.exp u - Real.exp (-u)) / 2
  have hc_pos : ∀ u : ℝ, 0 < c u := fun u ↦ by dsimp [c]; positivity
  have hexp_le2 : ∀ {u : ℝ}, u ≤ 1 / 2 → Real.exp u ≤ 2 := fun {u} hu ↦ by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hpos : 0 < 1 - u := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hdiv : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr (by linarith)
    exact hdiv.trans ((div_le_iff₀ hpos).mpr (by linarith))
  have hc_le : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 → c u ≤ 3 / 2 := fun {u} hu0 hu2 ↦ by
    dsimp only [c]
    have he1 : Real.exp u ≤ 2 := hexp_le2 hu2
    have he2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsh_ge : ∀ {u : ℝ}, 0 ≤ u → u ≤ sh u := fun {u} hu0 ↦ by
    dsimp only [sh]
    have hp_sum := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two] at hp_sum
    have hp : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2] at hp_sum; linarith
    have hden_pos : 0 < 1 + u + u ^ 2 / 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hinv : Real.exp (-u) ≤ 1 / (1 + u + u ^ 2 / 2) :=
      (le_div_iff₀ hden_pos).mpr (by linarith)
    have hrat : 2 * u ≤ (1 + u + u ^ 2 / 2) - 1 / (1 + u + u ^ 2 / 2) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg (u ^ 2)]
    linarith
  have hadd_id : c (x + y) = c x * c y + sh x * sh y := by
    dsimp only [c, sh]
    have e1 : Real.exp (x + y) = Real.exp x * Real.exp y := Real.exp_add x y
    have e2 : Real.exp (-(x + y)) = Real.exp (-x) * Real.exp (-y) := by
      rw [neg_add, Real.exp_add]
    rw [e1, e2]; ring
  have hZ00 : Z 0 0 = 1 := by dsimp [Z]; simp
  have hZ10 : Z δ₁ 0 = c x := by dsimp [Z, c, x]; ring_nf
  have hZ01 : Z 0 δ₂ = c y := by dsimp [Z, c, y]; ring_nf
  have hZ11 : Z δ₁ δ₂ = c (x + y) := by
    dsimp [Z, c, x, y]
    have h : a * (δ₁ + δ₂) = a * δ₁ + a * δ₂ := by ring
    rw [h]
  rw [hZ00, hZ10, hZ01, hZ11, Real.log_one, sub_zero]
  set w := (sh x * sh y) / (c x * c y)
  have hshx : x ≤ sh x := hsh_ge hx_nn
  have hshy : y ≤ sh y := hsh_ge hy_nn
  have hw_nn : 0 ≤ w := div_nonneg (mul_nonneg (hx_nn.trans hshx) (hy_nn.trans hshy))
    (mul_pos (hc_pos x) (hc_pos y)).le
  have hlog_eq : (Real.log (c (x + y)) - Real.log (c y)) - Real.log (c x) =
      Real.log (1 + w) := by
    have h1w : 1 + w = c (x + y) / (c x * c y) := by
      dsimp only [w]; rw [hadd_id]; field_simp [(hc_pos x).ne', (hc_pos y).ne']
    rw [h1w, Real.log_div (hc_pos (x + y)).ne' (mul_pos (hc_pos x) (hc_pos y)).ne',
      Real.log_mul (hc_pos x).ne' (hc_pos y).ne']
    ring
  rw [hlog_eq]
  have hlog_lo : w / (1 + w) ≤ Real.log (1 + w) := by
    have h1 : 1 - w / (1 + w) ≤ Real.exp (-(w / (1 + w))) := by
      linarith [Real.add_one_le_exp (-(w / (1 + w)))]
    have h2 : 1 - w / (1 + w) = 1 / (1 + w) := by
      field_simp [(by linarith : 1 + w ≠ 0)]; ring
    rw [h2] at h1
    have hl := (Real.log_le_iff_le_exp (one_div_pos.mpr (by linarith))).mpr h1
    rw [one_div, Real.log_inv] at hl
    linarith
  have hw_ge : (4 / 9 : ℝ) * (x * y) ≤ w := by
    dsimp only [w]
    have hcx := hc_le hx_nn hx_le
    have hcy := hc_le hy_nn hy_le
    have hprod_c : c x * c y ≤ 9 / 4 := by
      have hm := mul_le_mul hcx hcy (hc_pos y).le (by norm_num)
      linarith
    have hprod_s : x * y ≤ sh x * sh y :=
      mul_le_mul hshx hshy hy_nn (hx_nn.trans hshx)
    rw [le_div_iff₀ (mul_pos (hc_pos x) (hc_pos y))]
    nlinarith [mul_nonneg hx_nn hy_nn]
  have h1w_le : 1 + w ≤ 5 / 2 := by
    have h1w : 1 + w = c (x + y) / (c x * c y) := by
      dsimp only [w]; rw [hadd_id]; field_simp [(hc_pos x).ne', (hc_pos y).ne']
    rw [h1w]
    have hcx1 : 1 ≤ c x := by
      dsimp only [c]
      have h : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have he3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hcy1 : 1 ≤ c y := by
      dsimp only [c]
      have h : 0 ≤ (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [sq, ← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(y / 2)) ^ 2 = Real.exp (-y) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have he3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hden1 : 1 ≤ c x * c y := by nlinarith
    have hcxy : c (x + y) ≤ 5 / 2 := by
      dsimp only [c]
      have hexp_xy : Real.exp (x + y) ≤ 4 := by
        rw [Real.exp_add]
        exact (mul_le_mul (hexp_le2 hx_le) (hexp_le2 hy_le)
          (Real.exp_pos y).le zero_le_two).trans_eq (by norm_num)
      have hexp_n : Real.exp (-(x + y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact (div_le_self (hc_pos (x + y)).le hden1).trans hcxy
  have hdiv_ge : (2 / 5 : ℝ) * w ≤ w / (1 + w) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + w)]
    nlinarith
  have hxy_eq : x * y = a ^ 2 * δ₁ * δ₂ := by dsimp [x, y]; ring
  nlinarith [hlog_lo, hdiv_ge, hw_ge, hxy_eq]


/-!
## Section 2 (`CCCL2`): Full `(Wilson + StapledKernel + HaarJacobian)` Clean-Collar Cross-Lipschitz
   Constant, `β`-Independent Contraction Ratio `< 1`, and Zero-Exponential Outer-Potential Bound
-/

/-- Full consecutive-shell cross-Lipschitz constant `ℓ_clean(L, a, β)` combining Root 886's
    `54 * √d * β` Wilson term, zero mixed-difference Haar Jacobian, and `18`-link Cauchy-Schwarz
    summation of `stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a`. -/
def annulusCleanCrossConst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a β : ℝ) : ℝ :=
  54 * Real.sqrt (L.repDim : ℝ) * β + 18 * cleanStapledKerCrossConst L * a

/-- `β`-independent concentric-annulus contraction ratio ceiling `q_clean(L, a_ker) ∈ [0, 1)` at
    coupling-tied sharpness `a = a_ker * β`. -/
def annulusCleanContractionRatio
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_ker : ℝ) : ℝ :=
  let C_ℓ := 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
  let C_κ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
  C_ℓ ^ 2 / (C_ℓ ^ 2 + C_κ ^ 2)

/-- **`CCCL2` (`annulusCleanContractionRatio_beta_independent`).**
    For every `a_ker > 0`, `0 ≤ annulusCleanContractionRatio L a_ker < 1`, and across **all**
    `β ≥ 0` (with zero degradation as `β → ∞`), the shell contraction ratio at `a = a_ker * β`
    and stiffness `kappaStapledChart L a_ker β` is uniformly bounded above by
    `annulusCleanContractionRatio L a_ker`. -/
theorem annulusCleanContractionRatio_beta_independent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_ker : 0 < a_ker) :
    0 ≤ annulusCleanContractionRatio L a_ker ∧
    annulusCleanContractionRatio L a_ker < 1 ∧
    ∀ {β : ℝ}, 0 ≤ β →
      (annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
          ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
            (kappaStapledChart L a_ker β) ^ 2) ≤
        annulusCleanContractionRatio L a_ker := by
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_ker (by norm_num))
  set C_ℓ := 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
  set C_κ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
  have hCκ_pos : 0 < C_κ := by dsimp [C_κ]; positivity
  have hden_pos : 0 < C_ℓ ^ 2 + C_κ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hCκ_pos 2)
  refine ⟨div_nonneg (sq_nonneg _) hden_pos.le, ?_, fun {β} hβ ↦ ?_⟩
  · unfold annulusCleanContractionRatio
    dsimp only
    rw [div_lt_one hden_pos]
    linarith [pow_pos hCκ_pos 2]
  · unfold annulusCleanContractionRatio
    dsimp only
    have hℓ_eq : annulusCleanCrossConst L (a_ker * β) β = C_ℓ * β := by
      unfold annulusCleanCrossConst; dsimp only [C_ℓ]; ring
    rw [hℓ_eq]
    have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hκ_pos : 0 < kappaStapledChart L a_ker β := by
      unfold kappaStapledChart
      exact add_pos_of_nonneg_of_pos (by positivity) hkr_pos
    have hκ_ge : C_κ * β ≤ kappaStapledChart L a_ker β := by
      unfold kappaStapledChart; dsimp only [C_κ]; linarith
    have hκ_sq : (C_κ * β) ^ 2 ≤ (kappaStapledChart L a_ker β) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCκ_pos.le hβ) hκ_ge 2
    have hden_β : 0 < (C_ℓ * β) ^ 2 + (kappaStapledChart L a_ker β) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hκ_pos 2)
    rw [div_le_div_iff₀ hden_β hden_pos]
    nlinarith [sq_nonneg C_ℓ, hκ_sq]

private lemma coordBlockSlice_annulusCoordPairEquiv_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (u : NonTreeIn4D Nc Nf hNf Λ) (r : Fin (blockFibreLieDim L)) :
    coordBlockSlice x (regNonTreeIndexEquiv hNf Λ u) r =
      x (annulusCoordPairEquiv4D L hNf Λ (u, r)) := rfl

private lemma finset_sum_mul_le_sqrt_mul_sqrt_cccl {α : Type*} (S : Finset α)
    (f g : α → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i) :
    (∑ i ∈ S, f i * g i) ≤
      Real.sqrt (∑ i ∈ S, (f i) ^ 2) * Real.sqrt (∑ i ∈ S, (g i) ^ 2) := by
  set SF := Real.sqrt (∑ i ∈ S, (f i) ^ 2)
  set SG := Real.sqrt (∑ i ∈ S, (g i) ^ 2)
  by_cases hF0 : (∑ i ∈ S, (f i) ^ 2) = 0
  · have hall0 : ∀ i ∈ S, f i = 0 := fun i hi ↦ by
      have hle : (f i) ^ 2 ≤ ∑ j ∈ S, (f j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) hi
      rw [hF0] at hle; nlinarith [sq_nonneg (f i)]
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_mul]]; positivity
  · by_cases hG0 : (∑ i ∈ S, (g i) ^ 2) = 0
    · have hall0 : ∀ i ∈ S, g i = 0 := fun i hi ↦ by
        have hle : (g i) ^ 2 ≤ ∑ j ∈ S, (g j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) hi
        rw [hG0] at hle; nlinarith [sq_nonneg (g i)]
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, mul_zero]]; positivity
    · have hFp : 0 < ∑ i ∈ S, (f i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hF0)
      have hGp : 0 < ∑ i ∈ S, (g i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hG0)
      have hSFp : 0 < SF := Real.sqrt_pos.mpr hFp
      have hSGp : 0 < SG := Real.sqrt_pos.mpr hGp
      have hpt : ∀ i ∈ S, 2 * ((f i / SF) * (g i / SG)) ≤
          (f i / SF) ^ 2 + (g i / SG) ^ 2 := fun i _ ↦ by
        nlinarith [sq_nonneg (f i / SF - g i / SG)]
      have hsum := Finset.sum_le_sum hpt
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, div_pow, ← Finset.sum_div] at hsum
      dsimp only [SF, SG] at hsum
      rw [Real.sq_sqrt hFp.le, Real.sq_sqrt hGp.le, div_self hFp.ne',
        div_self hGp.ne'] at hsum
      have hrew : (∑ i ∈ S, (f i / SF) * (g i / SG)) =
          (∑ i ∈ S, f i * g i) / (SF * SG) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hSFp.ne', hSGp.ne']
      rw [hrew] at hsum
      have hle1 : (∑ i ∈ S, f i * g i) / (SF * SG) ≤ 1 := by
        let _ := hf; let _ := hg; linarith
      rwa [div_le_one (mul_pos hSFp hSGp)] at hle1

private lemma singleShell_eq_twoShell_on_pair_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n k : ℕ)
    (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (x : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) (e_f : Link4D Nf) :
    (fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n (k + 1) →
      blockFibreGroupField L Nc Nf V_bg (embedTwoShellVec L hNf z₀ r_in n k y x) e_f =
        blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in n (k + 1) y) e_f) ∧
    (fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k →
      blockFibreGroupField L Nc Nf V_bg (embedTwoShellVec L hNf z₀ r_in n k y x) e_f =
        blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in n k x) e_f) ∧
    (fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n (k + 1) →
      fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n k →
      blockFibreGroupField L Nc Nf V_bg (embedTwoShellVec L hNf z₀ r_in n k y x) e_f =
        V_bg e_f) := by
  have hdisj := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 (Nat.succ_ne_self k)
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_, fun hn1 hn0 ↦ ?_⟩
  · have hnot0 : fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n k :=
      Finset.disjoint_left.mp hdisj h1
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedTwoShellVec embedSingleShellVec
      rw [dite_eq_left he, dite_eq_left he]
      congr 3; funext r
      have hz0 : coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ x ⟨e_f, he⟩ hnot0]; rfl
      change _ + coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = _
      rw [hz0, add_zero]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he]
  · have hnot1 : fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n (k + 1) :=
      Finset.disjoint_right.mp hdisj h0
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedTwoShellVec embedSingleShellVec
      rw [dite_eq_left he, dite_eq_left he]
      congr 3; funext r
      have hz1 : coordBlockSlice
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ y ⟨e_f, he⟩ hnot1]; rfl
      change coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r + _ = _
      rw [hz1, zero_add]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he]
  · by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedTwoShellVec embedSingleShellVec
      rw [dite_eq_left he]
      have hz : WithLp.toLp 2 (coordBlockSlice
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y +
            embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩)) = 0 := by
        ext r
        change coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y)
            (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r +
          coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
            (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ y ⟨e_f, he⟩ hn1,
          coordBlockSlice_embedRegChartVec_out L hNf _ x ⟨e_f, he⟩ hn0]
        simp
      rw [hz, expEucl_zero, mul_one]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, expEucl_zero, mul_one]

private def blockNonTreeDelta_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_s : Finset (Site4D Nc))
    (v₁ v₀ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ) (w : Site4D Nc) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt
    (∑ u ∈ Finset.univ.filter
        (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
      ∑ r : Fin (blockFibreLieDim L),
        (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
          v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)

private lemma blockNonTreeDelta_props_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_s : Finset (Site4D Nc))
    {r_sf : ℝ} (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    {v₁ v₀ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ}
    (hv₁ : ∀ j, v₁ j ∈ Set.Icc (-r_sf) r_sf)
    (hv₀ : ∀ j, v₀ j ∈ Set.Icc (-r_sf) r_sf) :
    (∀ w : Site4D Nc, 0 ≤ blockNonTreeDelta_cccl L hNf Λ_s v₁ v₀ w) ∧
    (∀ w : Site4D Nc, blockNonTreeDelta_cccl L hNf Λ_s v₁ v₀ w ≤ 2) ∧
    (∑ w : Site4D Nc, (blockNonTreeDelta_cccl L hNf Λ_s v₁ v₀ w) ^ 2) =
      (9 / 4 : ℝ) * ∑ j : Fin (regBlockFibreDim L hNf Λ_s), (v₁ j - v₀ j) ^ 2 ∧
    (∀ (V_bg : Link4D Nf → carrierRange L)
      (s s' : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (w : Site4D Nc) (e : Link4D Nf), fineBlock4D hNf e.1 = w →
        let vs := fun τ : ℝ ↦ fun j ↦ (1 - τ) * v₀ j + τ * v₁ j
        frobNorm ((blockFibreGroupField L Nc Nf V_bg
              (embedRegChartVec L hNf Λ_s (vs s')) e).1.1 -
            (blockFibreGroupField L Nc Nf V_bg
              (embedRegChartVec L hNf Λ_s (vs s)) e).1.1) ≤
          blockNonTreeDelta_cccl L hNf Λ_s v₁ v₀ w * |s' - s|) := by
  let m := blockFibreLieDim L
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  refine ⟨fun w ↦ by unfold blockNonTreeDelta_cccl; positivity,
    fun w ↦ ?_, ?_, fun V_bg s s' hs hs' w e hew ↦ ?_⟩
  · by_cases hD0 : regBlockFibreDim L hNf Λ_s = 0
    · unfold blockNonTreeDelta_cccl
      have hemp : (Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)) = ∅ := by
        ext u
        exact False.elim (Fin.elim0 (hD0 ▸ annulusCoordPairEquiv4D L hNf Λ_s
          (u, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L)⟩)))
      rw [hemp]; simp
    · have hrsf_nn : 0 ≤ r_sf := by
        have h0 := hv₀ ⟨0, Nat.pos_of_ne_zero hD0⟩; linarith [h0.1, h0.2]
      have hcard64 : (Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).card ≤ 64 := by
        let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
          fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
        have hsub : (Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).image
              (fun u ↦ u.1.1) ⊆ Finset.univ.image f := fun e_f hef ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hef
          have huw : ((blockSiteEquiv hNf).symm u.1.1.1).1 = w := (Finset.mem_filter.mp hu).2
          refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm u.1.1.1).2, u.1.1.2),
            Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm u.1.1.1).2 = u.1.1.1
            rw [← huw]; exact (blockSiteEquiv hNf).apply_symm_apply u.1.1.1
          · rfl
        have hinj : Set.InjOn (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ u.1.1) ↑(Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)) :=
          fun u₁ _ u₂ _ h ↦ Subtype.ext (Subtype.ext h)
        have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
      have hsum_le : (∑ u ∈ Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
          ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
            v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤ 1 := by
        have hinner : ∀ u : NonTreeIn4D Nc Nf hNf Λ_s,
            (∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
              v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤
            4 * (Real.sqrt (m : ℝ) * r_sf) ^ 2 := fun u ↦ by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          refine (Finset.sum_le_sum (g := fun _ ↦ 4 * r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
          · have b1 := hv₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))
            have b0 := hv₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))
            nlinarith [b1.1, b1.2, b0.1, b0.2, hrsf_nn]
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        let S_w := Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)
        have hSw64 : (S_w.card : ℝ) ≤ 64 := by exact_mod_cast hcard64
        have htot := (Finset.sum_le_sum (s := S_w)
          (g := fun _ ↦ 4 * (Real.sqrt (m : ℝ) * r_sf) ^ 2) fun u _ ↦ hinner u).trans
          (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hSw64 (by positivity))
        have hmr : (Real.sqrt (m : ℝ) * r_sf) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hr_sf 2
        nlinarith
      unfold blockNonTreeDelta_cccl
      have hsq1 : Real.sqrt (∑ u ∈ Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
          ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
            v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hsum_le
      linarith
  · have hpt : ∀ w : Site4D Nc, (blockNonTreeDelta_cccl L hNf Λ_s v₁ v₀ w) ^ 2 =
        (9 / 4 : ℝ) * ∑ u ∈ Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
          ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
            v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2 := fun w ↦ by
      unfold blockNonTreeDelta_cccl
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (NonTreeIn4D Nc Nf hNf Λ_s)))
      (t := (Finset.univ : Finset (Site4D Nc)))
      (g := fun u ↦ fineBlock4D hNf u.1.1.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun u ↦ ∑ r : Fin m,
        (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
          v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
    change (∑ w ∈ Finset.univ, _) = _
    rw [hfib]
    change (∑ u : NonTreeIn4D Nc Nf hNf Λ_s, _) = _
    rw [← Fintype.sum_prod_type (fun x ↦
        (v₁ (annulusCoordPairEquiv4D L hNf Λ_s x) -
          v₀ (annulusCoordPairEquiv4D L hNf Λ_s x)) ^ 2),
      Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ_s) (fun j ↦ (v₁ j - v₀ j) ^ 2)]
  · intro vs
    have hvs_in : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
        ∀ j, vs τ j ∈ Set.Icc (-r_sf) r_sf := fun {τ} hτ j ↦
      ⟨by dsimp [vs]; nlinarith [(hv₀ j).1, (hv₁ j).1, hτ.1, hτ.2],
       by dsimp [vs]; nlinarith [(hv₀ j).2, (hv₁ j).2, hτ.1, hτ.2]⟩
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hw_in : w ∈ Λ_s
      · have he_in : fineBlock4D hNf e.1 ∈ Λ_s := hew ▸ hw_in
        let u₀ : NonTreeIn4D Nc Nf hNf Λ_s := ⟨⟨e, he⟩, he_in⟩
        have hslice_tenth : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
            ‖WithLp.toLp 2 (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ≤
              1 / 10 := by
          intro τ hτ
          have hrsf_nn : 0 ≤ r_sf := by
            have b := hv₀ (annulusCoordPairEquiv4D L hNf Λ_s
              (u₀, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L)⟩))
            linarith [b.1, b.2]
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (vs τ)
              (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
            · change (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀) r) ^ 2 ≤ r_sf ^ 2
              rw [coordBlockSlice_annulusCoordPairEquiv_cccl]
              have b := hvs_in hτ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))
              nlinarith [b.1, b.2, hrsf_nn]
            · simp [Finset.sum_const, nsmul_eq_mul, m]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          exact habs.trans (hr_sf.trans (by norm_num))
        have hgf : ∀ τ : ℝ, blockFibreGroupField L Nc Nf V_bg
            (embedRegChartVec L hNf Λ_s (vs τ)) e =
            V_bg e * expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀))) := fun τ ↦ by
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_eq_left he, coordBlockSlice_embedRegChartVec_in L hNf Λ_s (vs τ) ⟨e, he⟩ he_in]
        rw [hgf s', hgf s]
        have hm : ((V_bg e * expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1 -
            (V_bg e * expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1) =
            (V_bg e).1.1 * ((expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1 -
            (expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1) := by
          change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _
          rw [← Matrix.mul_sub]
        rw [hm, frobNorm_unitary_mul_left_cccl (V_bg e).1]
        have hbi := (expEucl_biLipschitz_tenth H hCl (hslice_tenth hs') (hslice_tenth hs)).2
        refine hbi.trans ?_
        have hnorm_eq : ‖WithLp.toLp 2 (coordBlockSlice (vs s')
              (regNonTreeIndexEquiv hNf Λ_s u₀)) -
            WithLp.toLp 2 (coordBlockSlice (vs s)
              (regNonTreeIndexEquiv hNf Λ_s u₀))‖ =
            |s' - s| * Real.sqrt (∑ r : Fin m,
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2) := by
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (vs s')
                (regNonTreeIndexEquiv hNf Λ_s u₀)) -
              WithLp.toLp 2 (coordBlockSlice (vs s)
                (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ^ 2 =
              (s' - s) ^ 2 * ∑ r : Fin m,
                (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                  v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            change (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀) r -
              coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀) r) ^ 2 = _
            rw [coordBlockSlice_annulusCoordPairEquiv_cccl,
              coordBlockSlice_annulusCoordPairEquiv_cccl]
            dsimp only [vs]; ring
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq_eq_abs]
        rw [hnorm_eq]
        have hle_sum : Real.sqrt (∑ r : Fin m,
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2) ≤
            Real.sqrt (∑ u ∈ Finset.univ.filter
                (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
              ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum
            (f := fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦
              ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hew⟩))
        unfold blockNonTreeDelta_cccl
        have hm2 := mul_le_mul_of_nonneg_left hle_sum
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (abs_nonneg (s' - s)))
        linarith
      · have he_out : fineBlock4D hNf e.1 ∉ Λ_s := hew ▸ hw_in
        rw [((embedRegChartVec_laws L hNf Λ_s).2.2.2.2.2 V_bg (vs s') e he_out).2,
          ((embedRegChartVec_laws L hNf Λ_s).2.2.2.2.2 V_bg (vs s) e he_out).2,
          sub_self, frobNorm_zero]
        unfold blockNonTreeDelta_cccl; positivity
    · have htr : ∀ τ : ℝ, blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf Λ_s (vs τ)) e = V_bg e := fun τ ↦ by
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_eq_right he, expEucl_zero, mul_one]
      rw [htr s', htr s, sub_self, frobNorm_zero]
      unfold blockNonTreeDelta_cccl; positivity

private lemma annulusLayerLinkKer_cleanCollar_mixedDiff_le_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    {a r_sf r_align : ℝ} (ha : 0 ≤ a) (hrsf_nn : 0 ≤ r_sf)
    (hr_sf16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G) {k : ℕ} (hk : k < n)
    (halign : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k) →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (hcollar_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L)
    (y y' : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (x x' : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) :
    let S_k1 := annulusBlockShell4D z₀ r_in n (k + 1)
    let S_k0 := annulusBlockShell4D z₀ r_in n k
    let V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))
    let U_yx := fun (yv : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
        (xv : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) ↦
      blockFibreGroupField L Nc Nf V_bg₁ (embedTwoShellVec L hNf z₀ r_in n k yv xv)
    let Δy := blockNonTreeDelta_cccl L hNf S_k1 y' y
    let Δx := blockNonTreeDelta_cccl L hNf S_k0 x x'
    ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k) →
      |(((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
            (carrierOnto L (V ℓ))))) -
        ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
            (carrierOnto L (V ℓ))))))| ≤
        cleanStapledKerCrossConst L * a *
          (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) := by
  intro S_k1 S_k0 V_bg₁ U_yx Δy Δx ℓ hmx
  have hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10 :=
    hr_sf16.trans (by norm_num)
  obtain ⟨hΔy_nn, hΔy_2, _, hΔy_move⟩ :=
    blockNonTreeDelta_props_cccl L hNf S_k1 hr_sf16 hy' hy
  obtain ⟨hΔx_nn, hΔx_2, _, hΔx_move⟩ :=
    blockNonTreeDelta_props_cccl L hNf S_k0 hr_sf16 hx hx'
  let ys := fun s : ℝ ↦ fun j ↦ (1 - s) * y j + s * y' j
  let xt := fun t : ℝ ↦ fun i ↦ (1 - t) * x' i + t * x i
  have hys0 : ys 0 = y := by funext j; dsimp [ys]; ring
  have hys1 : ys 1 = y' := by funext j; dsimp [ys]; ring
  have hxt0 : xt 0 = x' := by funext i; dsimp [xt]; ring
  have hxt1 : xt 1 = x := by funext i; dsimp [xt]; ring
  have hcollar_st : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((stapledPathHolonomy (U_yx (ys s) (xt t)) ℓ η σ).1.1 -
          (carrierOnto L (V ℓ)).1.1) ≤ cleanCollarPathRadius L := by
    intro s hs t ht η hη σ
    have hbg_al := halign ℓ hmx η hη σ
    have hbg_frob : frobNorm ((stapledPathHolonomy V_bg₁ ℓ η σ).1.1 -
        (carrierOnto L (V ℓ)).1.1) ≤ 2 * r_align := by
      have hm : (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 *
          ((((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1) =
          (carrierOnto L (V ℓ)).1.1 - (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        have h1 : (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 *
            ((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1 =
            (stapledPathHolonomy V_bg₁ ℓ η σ *
              ((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ * carrierOnto L (V ℓ))).1.1 := rfl
        rw [h1, mul_inv_cancel_left]
      have hneg : (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 - (carrierOnto L (V ℓ)).1.1 =
          -((carrierOnto L (V ℓ)).1.1 - (stapledPathHolonomy V_bg₁ ℓ η σ).1.1) := by abel
      rw [hneg, frobNorm_neg, ← hm,
        frobNorm_unitary_mul_left_cccl (stapledPathHolonomy V_bg₁ ℓ η σ).1]
      exact hbg_al
    have hbond_move : ∀ e : Link4D Nf,
        frobNorm ((U_yx (ys s) (xt t) e).1.1 - (V_bg₁ e).1.1) ≤
          (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := fun e ↦ by
      have hbox : ∀ i, embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t) i ∈
          Set.Icc (-r_sf) r_sf := fun i ↦ by
        have hdisj := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1
          (Nat.succ_ne_self k)
        have hys_i : ∀ j, ys s j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ by
          dsimp only [ys]
          have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          refine ⟨?_, ?_⟩
          · have m1 := mul_le_mul_of_nonneg_left (hy j).1 h1s
            have m2 := mul_le_mul_of_nonneg_left (hy' j).1 hs.1
            linarith
          · have m1 := mul_le_mul_of_nonneg_left (hy j).2 h1s
            have m2 := mul_le_mul_of_nonneg_left (hy' j).2 hs.1
            linarith
        have hxt_i : ∀ j, xt t j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ by
          dsimp only [xt]
          have h1t : 0 ≤ 1 - t := by linarith [ht.2]
          refine ⟨?_, ?_⟩
          · have m1 := mul_le_mul_of_nonneg_left (hx' j).1 h1t
            have m2 := mul_le_mul_of_nonneg_left (hx j).1 ht.1
            linarith
          · have m1 := mul_le_mul_of_nonneg_left (hx' j).2 h1t
            have m2 := mul_le_mul_of_nonneg_left (hx j).2 ht.1
            linarith
        let w_nt := (nonTreeIndexEquiv Nc Nf).symm
          ⟨i.1 / blockFibreLieDim L,
            (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by norm_num : 0 < 3)
              (three_le_finrank_lieTangent L))).mpr i.2⟩
        let r_nt : Fin (blockFibreLieDim L) :=
          ⟨i.1 % blockFibreLieDim L, Nat.mod_lt i.1
            (lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L))⟩
        have hi_eq : ∀ v : Fin (blockFibreDim L Nc Nf) → ℝ,
            v i = coordBlockSlice v (nonTreeIndexEquiv Nc Nf w_nt) r_nt := fun v ↦ by
          dsimp only [coordBlockSlice, w_nt, r_nt]
          rw [(nonTreeIndexEquiv Nc Nf).apply_symm_apply]
          congr 1; apply Fin.ext; dsimp only
          rw [Nat.mul_comm (i.1 / blockFibreLieDim L), Nat.div_add_mod]
        rw [hi_eq (embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t))]
        change (coordBlockSlice (embedRegChartVec L hNf S_k1 (ys s))
            (nonTreeIndexEquiv Nc Nf w_nt) r_nt +
          coordBlockSlice (embedRegChartVec L hNf S_k0 (xt t))
            (nonTreeIndexEquiv Nc Nf w_nt) r_nt) ∈ Set.Icc (-r_sf) r_sf
        by_cases hw1 : fineBlock4D hNf w_nt.1.1 ∈ S_k1
        · have hw0 : fineBlock4D hNf w_nt.1.1 ∉ S_k0 :=
            Finset.disjoint_left.mp hdisj hw1
          rw [coordBlockSlice_embedRegChartVec_out L hNf S_k0 (xt t) w_nt hw0]
          change _ + (0 : ℝ) ∈ _
          rw [add_zero]
          have hb1 := (embedRegChartVec_laws L hNf S_k1).2.2.2.1 hrsf_nn (ys s) hys_i
          rw [← hi_eq (embedRegChartVec L hNf S_k1 (ys s))]
          exact hb1 i
        · rw [coordBlockSlice_embedRegChartVec_out L hNf S_k1 (ys s) w_nt hw1]
          change (0 : ℝ) + _ ∈ _
          rw [zero_add]
          have hb0 := (embedRegChartVec_laws L hNf S_k0).2.2.2.1 hrsf_nn (xt t) hxt_i
          rw [← hi_eq (embedRegChartVec L hNf S_k0 (xt t))]
          exact hb0 i
      by_cases he_nt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · dsimp only [U_yx]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        rw [dite_eq_left he_nt]
        have hm : ((V_bg₁ e * expEucl (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice
                (embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t))
                (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩)))).1.1 - (V_bg₁ e).1.1) =
            (V_bg₁ e).1.1 * ((expEucl (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice
                (embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t))
                (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩)))).1.1 - 1) := by
          change (V_bg₁ e).1.1 * _ - (V_bg₁ e).1.1 = _
          rw [Matrix.mul_sub, Matrix.mul_one]
        rw [hm, frobNorm_unitary_mul_left_cccl (V_bg₁ e).1]
        have hnorm_le : ‖WithLp.toLp 2 (coordBlockSlice
            (embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t))
            (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩))‖ ≤
            Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := by
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice
              (embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t))
              (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩))‖ ^ 2 ≤
              (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
              Real.sq_sqrt (Nat.cast_nonneg _)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans ?_
            · have hidx : (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 *
                  blockFibreLieDim L + r.1 < blockFibreDim L Nc Nf := by
                have h1 : (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 + 1 ≤
                    Fintype.card (NonTreeLink4D Nc Nf) :=
                  (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).2
                have h2 : r.1 < blockFibreLieDim L := r.2
                change _ < Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L
                calc (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 * blockFibreLieDim L + r.1
                    < (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 * blockFibreLieDim L +
                        blockFibreLieDim L := Nat.add_lt_add_left h2 _
                  _ = ((nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 + 1) *
                        blockFibreLieDim L := by ring
                  _ ≤ Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L :=
                      Nat.mul_le_mul_right _ h1
              have h_abs : |embedTwoShellVec L hNf z₀ r_in n k (ys s) (xt t)
                  ⟨(nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 * blockFibreLieDim L + r.1,
                    hidx⟩| ≤ r_sf := abs_le.mpr (hbox ⟨_, hidx⟩)
              dsimp only [coordBlockSlice]
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h_abs 2
            · simp [Finset.sum_const, nsmul_eq_mul]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          exact habs
        exact (expEucl_sub_one_le (carrierRange L) (isClosed_carrierRange L)
          (hnorm_le.trans hr_sf10)).trans (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
      · dsimp only [U_yx]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_eq_right he_nt, expEucl_zero, mul_one, sub_self, frobNorm_zero]
        positivity
    have hp_diff := stapledPathHolonomy_frob_diff_le_cccl L hNf ℓ
      (δ₁ := (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
      (δ₂ := (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
      (by positivity) (by positivity)
      (fun e _ ↦ hbond_move e) (fun e _ ↦ hbond_move e) hη σ
    have htri := frobNorm_add_le
      ((stapledPathHolonomy (U_yx (ys s) (xt t)) ℓ η σ).1.1 -
        (stapledPathHolonomy V_bg₁ ℓ η σ).1.1)
      ((stapledPathHolonomy V_bg₁ ℓ η σ).1.1 - (carrierOnto L (V ℓ)).1.1)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hspan := coarseLinkMaxShellDist_le_min_add_one z₀ ℓ
  have hends : (ℓ.1 ∈ S_k0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k0) ∨
      (ℓ.1 ∈ S_k1 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k0) ∨
      (ℓ.1 ∈ S_k0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k1) := by
    unfold coarseLinkMaxShellDist at hmx
    unfold coarseLinkMinShellDist coarseLinkMaxShellDist at hspan
    have hk1 : k + 1 ≤ n := hk
    by_cases h1 : siteInfDist z₀ ℓ.1 = r_in + (n - k)
    · by_cases h2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = r_in + (n - k)
      · exact Or.inl ⟨by simp [S_k0, annulusBlockShell4D, hk.le, h1],
                      by simp [S_k0, annulusBlockShell4D, hk.le, h2]⟩
      · have h2' : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = r_in + (n - (k + 1)) := by omega
        exact Or.inr (Or.inr ⟨by simp [S_k0, annulusBlockShell4D, hk.le, h1],
                              by simp [S_k1, annulusBlockShell4D, hk1, h2']⟩)
    · have h1' : siteInfDist z₀ ℓ.1 = r_in + (n - (k + 1)) := by omega
      have h2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = r_in + (n - k) := by omega
      exact Or.inr (Or.inl ⟨by simp [S_k1, annulusBlockShell4D, hk1, h1'],
                            by simp [S_k0, annulusBlockShell4D, hk.le, h2]⟩)
  rcases hends with ⟨h10, h20⟩ | ⟨h11, h20⟩ | ⟨h10, h21⟩
  · have hind_y : ∀ xv, stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' xv) ℓ
          (carrierOnto L (V ℓ)) =
        stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y xv) ℓ
          (carrierOnto L (V ℓ)) := fun xv ↦
      (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e he ↦ by
          dsimp only [U_yx]
          rcases he with he1 | he2
          · have hsh : fineBlock4D hNf e.1 ∈ S_k0 := he1 ▸ h10
            rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁ y' xv e).2.1 hsh,
              (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁ y xv e).2.1 hsh]
          · have hsh : fineBlock4D hNf e.1 ∈ S_k0 := he2 ▸ h20
            rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁ y' xv e).2.1 hsh,
              (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁ y xv e).2.1 hsh])
        _).2.2
    rw [hind_y x, hind_y x', sub_self, sub_self, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
      (add_nonneg (mul_nonneg (hΔy_nn _) (hΔx_nn _)) (mul_nonneg (hΔy_nn _) (hΔx_nn _)))
  · have hfwd := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a L hNf ha ℓ
      (fun s t ↦ U_yx (ys s) (xt t)) (carrierOnto L (V ℓ))
      (hΔy_nn ℓ.1) (hΔx_nn (shiftSite4D ℓ.1 ℓ.2))
      (hΔy_2 ℓ.1) (hΔx_2 (shiftSite4D ℓ.1 ℓ.2))
      hcollar_st
      (fun s hs s' hs' t _ e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h11
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s') (xt t) e).1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).1 hsh]
        exact hΔy_move V_bg₁ s s' hs hs' ℓ.1 e he)
      (fun s _ s' _ t _ e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h20
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s') (xt t) e).2.1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).2.1 hsh])
      (fun s _ t ht t' ht' e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h20
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s) (xt t') e).2.1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).2.1 hsh]
        exact hΔx_move V_bg₁ t t' ht ht' (shiftSite4D ℓ.1 ℓ.2) e he)
      (fun s _ t _ t' _ e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h11
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s) (xt t') e).1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).1 hsh])
      (carrierOnto L (V ℓ))
    dsimp only at hfwd
    rw [hys0, hys1, hxt0, hxt1] at hfwd
    refine hfwd.trans ?_
    have hc_nn := (cleanStapledKerCrossConst_pos L).le
    have hextra : 0 ≤ cleanStapledKerCrossConst L * a *
        (Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
      mul_nonneg (mul_nonneg hc_nn ha) (mul_nonneg (hΔy_nn _) (hΔx_nn _))
    linarith
  · have hbwd := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a L hNf ha ℓ
      (fun t s ↦ U_yx (ys s) (xt t)) (carrierOnto L (V ℓ))
      (hΔx_nn ℓ.1) (hΔy_nn (shiftSite4D ℓ.1 ℓ.2))
      (hΔx_2 ℓ.1) (hΔy_2 (shiftSite4D ℓ.1 ℓ.2))
      (fun t ht s hs ↦ hcollar_st s hs t ht)
      (fun t ht t' ht' s _ e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h10
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s) (xt t') e).2.1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).2.1 hsh]
        exact hΔx_move V_bg₁ t t' ht ht' ℓ.1 e he)
      (fun t _ t' _ s _ e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h21
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s) (xt t') e).1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).1 hsh])
      (fun t _ s hs s' hs' e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h21
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s') (xt t) e).1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).1 hsh]
        exact hΔy_move V_bg₁ s s' hs hs' (shiftSite4D ℓ.1 ℓ.2) e he)
      (fun t _ s _ s' _ e he ↦ by
        dsimp only [U_yx]
        have hsh : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h10
        rw [(singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
              (ys s') (xt t) e).2.1 hsh,
          (singleShell_eq_twoShell_on_pair_cccl L hNf z₀ r_in n k V_bg₁
            (ys s) (xt t) e).2.1 hsh])
      (carrierOnto L (V ℓ))
    dsimp only at hbwd
    rw [hys0, hys1, hxt0, hxt1] at hbwd
    have hsym : ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
            (carrierOnto L (V ℓ))))) -
        ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
            (carrierOnto L (V ℓ))))) =
        ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
            (carrierOnto L (V ℓ))))) -
        ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
            (carrierOnto L (V ℓ))))) := by ring
    rw [hsym]
    refine hbwd.trans ?_
    have hc_nn := (cleanStapledKerCrossConst_pos L).le
    have hextra : 0 ≤ cleanStapledKerCrossConst L * a *
        (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) :=
      mul_nonneg (mul_nonneg hc_nn ha) (mul_nonneg (hΔy_nn _) (hΔx_nn _))
    linarith

/-- **`CCCL2` (`annulusLayerCoupling_cleanCollar_crossLip_le`).**
    Clean-collar cross-Lipschitz bound on the full `(Wilson + StapledKernel + HaarJacobian)`
    consecutive-shell coupling `annulusLayerCoupling`: when `0 ≤ a`, `0 ≤ β`, `0 ≤ r_align`,
    the active coarse links at level `r_in + (n - k)` are `2 * r_align`-aligned with `V`, and
    `2 * r_align + 15 * √(blockFibreLieDim L) * r_sf ≤ cleanCollarPathRadius L`, the mixed
    difference of `annulusLayerCoupling` between shells `k + 1` and `k` is bounded by
    `annulusCleanCrossConst L a β * ‖y' - y‖₂ * ‖x - x'‖₂`, strictly linear in `(a, β)`. -/
theorem annulusLayerCoupling_cleanCollar_crossLip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    {a β r_sf r_align : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hr_align : 0 ≤ r_align)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G) {k : ℕ} (hk : k < n)
    (halign : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k) →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (hcollar_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L)
    (y y' : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (x x' : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) :
    let A := annulusLayerCoupling L hNf z₀ r_in n a β W_bg_Λ V k
    |(A y' x - A y x) - (A y' x' - A y x')| ≤
      annulusCleanCrossConst L a β *
        Real.sqrt (∑ j, (y' j - y j) ^ 2) *
        Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
  intro A
  by_cases hD1 : annulusShellDim4D L hNf z₀ r_in n (k + 1) = 0
  · have hy_eq : y' = y := funext fun j ↦ Fin.elim0 (hD1 ▸ j)
    rw [hy_eq, sub_self, sub_self, sub_self, abs_zero]
    have hc := (cleanStapledKerCrossConst_pos L).le
    unfold annulusCleanCrossConst
    positivity
  · by_cases hD0 : annulusShellDim4D L hNf z₀ r_in n k = 0
    · have hx_eq : x' = x := funext fun i ↦ Fin.elim0 (hD0 ▸ i)
      rw [hx_eq, sub_self, abs_zero]
      have hc := (cleanStapledKerCrossConst_pos L).le
      unfold annulusCleanCrossConst
      positivity
    · have hrsf_nn : 0 ≤ r_sf := by
        have b := hy ⟨0, Nat.pos_of_ne_zero hD1⟩; linarith [b.1, b.2]
      have hc_rad := (cleanCollarPathRadius_props L).2
      have hr_sf16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := by
        linarith
      have hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10 :=
        hr_sf16.trans (by norm_num)
      have hW_mix := annulusLayerWilsonPart_crossLip_le L hNf z₀ r_in n hβ hr_sf10
        W_bg_Λ hk y y' hy hy' x x' hx hx'
      dsimp only at hW_mix
      let S_k1 := annulusBlockShell4D z₀ r_in n (k + 1)
      let S_k0 := annulusBlockShell4D z₀ r_in n k
      let V_bg₁ := nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))
      let U_yx := fun (yv : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
          (xv : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) ↦
        blockFibreGroupField L Nc Nf V_bg₁ (embedTwoShellVec L hNf z₀ r_in n k yv xv)
      let L_filt := Finset.univ.filter
        (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k))
      have hA_split : (A y' x - A y x) - (A y' x' - A y x') =
          ((annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_Λ k y' x -
              annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_Λ k y x) -
            (annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_Λ k y' x' -
              annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_Λ k y x')) +
          ∑ ℓ ∈ L_filt,
            (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
                  (carrierOnto L (V ℓ))))) -
              ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
                  (carrierOnto L (V ℓ)))))) := by
        dsimp only [A, U_yx, V_bg₁, L_filt]
        unfold annulusLayerCoupling annulusLayerWilsonPart
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        ring
      rw [hA_split]
      obtain ⟨hΔy_nn, _, hΔy_sum, _⟩ :=
        blockNonTreeDelta_props_cccl L hNf S_k1 hr_sf16 hy' hy
      obtain ⟨hΔx_nn, _, hΔx_sum, _⟩ :=
        blockNonTreeDelta_props_cccl L hNf S_k0 hr_sf16 hx hx'
      let Δy := blockNonTreeDelta_cccl L hNf S_k1 y' y
      let Δx := blockNonTreeDelta_cccl L hNf S_k0 x x'
      have hlink_ker : ∀ ℓ ∈ L_filt,
          |(((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
                (carrierOnto L (V ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
                (carrierOnto L (V ℓ))))) -
            ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
                (carrierOnto L (V ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
                (carrierOnto L (V ℓ))))))| ≤
          cleanStapledKerCrossConst L * a *
            (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
        fun ℓ hℓ ↦ annulusLayerLinkKer_cleanCollar_mixedDiff_le_cccl L hNf z₀ r_in n
          ha hrsf_nn hr_sf16 W_bg_Λ V hk halign hcollar_cap y y' hy hy' x x' hx hx'
          ℓ (Finset.mem_filter.mp hℓ).2
      -- Sum over `L_filt ⊆ Link4D Nc` via Cauchy-Schwarz (`9 + 9 = 18`)
      have hshift_sum : ∀ (f : Site4D Nc → ℝ),
          (∑ ℓ : Link4D Nc, f ℓ.1) = 4 * ∑ w : Site4D Nc, f w ∧
          (∑ ℓ : Link4D Nc, f (shiftSite4D ℓ.1 ℓ.2)) = 4 * ∑ w : Site4D Nc, f w := fun f ↦ by
        have hc4 : Fintype.card (Fin 4) = 4 := by decide
        refine ⟨?_, ?_⟩
        · rw [Fintype.sum_prod_type_right]
          simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
        · rw [Fintype.sum_prod_type_right]
          have hbij : ∀ μ : Fin 4,
              (∑ w : Site4D Nc, f (shiftSite4D w μ)) = ∑ w : Site4D Nc, f w :=
            fun μ ↦ by
              let eqv : Site4D Nc ≃ Site4D Nc :=
                { toFun := fun w ↦ shiftSite4D w μ
                  invFun := fun w ↦ Function.update w μ (w μ - 1)
                  left_inv := fun w ↦ by
                    funext ρ; by_cases h : ρ = μ
                    · subst h; simp [shiftSite4D]
                    · simp [shiftSite4D, h]
                  right_inv := fun w ↦ by
                    funext ρ; by_cases h : ρ = μ
                    · subst h; simp [shiftSite4D]
                    · simp [shiftSite4D, h] }
              exact Equiv.sum_comp eqv f
          simp_rw [hbij]
          simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
      have hcs_18 : (∑ ℓ ∈ L_filt,
            (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
          18 * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        have hle_univ : (∑ ℓ ∈ L_filt,
              (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
            (∑ ℓ : Link4D Nc, Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) +
              (∑ ℓ : Link4D Nc, Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦
            add_nonneg (mul_nonneg (hΔy_nn _) (hΔx_nn _)) (mul_nonneg (hΔy_nn _) (hΔx_nn _))
        have cs1 := finset_sum_mul_le_sqrt_mul_sqrt_cccl Finset.univ
          (fun ℓ : Link4D Nc ↦ Δy ℓ.1) (fun ℓ : Link4D Nc ↦ Δx (shiftSite4D ℓ.1 ℓ.2))
          (fun ℓ _ ↦ hΔy_nn ℓ.1) (fun ℓ _ ↦ hΔx_nn _)
        have cs2 := finset_sum_mul_le_sqrt_mul_sqrt_cccl Finset.univ
          (fun ℓ : Link4D Nc ↦ Δy (shiftSite4D ℓ.1 ℓ.2)) (fun ℓ : Link4D Nc ↦ Δx ℓ.1)
          (fun ℓ _ ↦ hΔy_nn _) (fun ℓ _ ↦ hΔx_nn ℓ.1)
        rw [(hshift_sum (fun w ↦ (Δy w) ^ 2)).1, (hshift_sum (fun w ↦ (Δx w) ^ 2)).2] at cs1
        rw [(hshift_sum (fun w ↦ (Δy w) ^ 2)).2, (hshift_sum (fun w ↦ (Δx w) ^ 2)).1] at cs2
        rw [hΔy_sum, hΔx_sum] at cs1 cs2
        have h9y : Real.sqrt (4 * ((9 / 4 : ℝ) * ∑ j, (y' j - y j) ^ 2)) =
            3 * Real.sqrt (∑ j, (y' j - y j) ^ 2) := by
          have h1 : 4 * ((9 / 4 : ℝ) * ∑ j, (y' j - y j) ^ 2) =
              (3 : ℝ) ^ 2 * ∑ j, (y' j - y j) ^ 2 := by ring
          rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have h9x : Real.sqrt (4 * ((9 / 4 : ℝ) * ∑ i, (x i - x' i) ^ 2)) =
            3 * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
          have h1 : 4 * ((9 / 4 : ℝ) * ∑ i, (x i - x' i) ^ 2) =
              (3 : ℝ) ^ 2 * ∑ i, (x i - x' i) ^ 2 := by ring
          rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [h9y, h9x] at cs1 cs2
        linarith
      have hker_sum : |∑ ℓ ∈ L_filt,
            (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
                  (carrierOnto L (V ℓ))))) -
              ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
                  (carrierOnto L (V ℓ))))))| ≤
          (18 * cleanStapledKerCrossConst L * a) *
            Real.sqrt (∑ j, (y' j - y j) ^ 2) *
            Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum hlink_ker).trans ?_
        rw [← Finset.mul_sum]
        have hm := mul_le_mul_of_nonneg_left hcs_18
          (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
        linarith
      refine (abs_add_le _ _).trans ((add_le_add hW_mix hker_sum).trans_eq ?_)
      unfold annulusCleanCrossConst
      ring

/-- **`CCCL2` (`annulusOuterPot_twoExteriors_lip_le`).**
    Zero-exponential Lipschitz bound on the difference of `annulusOuterPot` between any two
    arbitrary exterior configurations `W_out₁, W_out₀`: whenever `0 ≤ β` and
    `√(blockFibreLieDim L) * r_sf ≤ 1 / 16`,
    `|(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
      (72 * √d * β + 480 * √d * |a|) * √(D 0) * √(∑_i (x i - y i)^2)`. -/
theorem annulusOuterPot_twoExteriors_lip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    {a β r_sf : ℝ} (hβ : 0 ≤ β)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G)
    (x y : Fin (annulusShellDim4D L hNf z₀ r_in n 0) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf) :
    let B₁ := annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out₁ V
    let B₀ := annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out₀ V
    |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
      ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * |a|) *
        Real.sqrt (annulusShellDim4D L hNf z₀ r_in n 0 : ℝ)) *
        Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  intro B₁ B₀
  let S_0 := annulusBlockShell4D z₀ r_in n 0
  let D0 := annulusShellDim4D L hNf z₀ r_in n 0
  let sd := Real.sqrt (L.repDim : ℝ)
  have hsingle_lip : ∀ W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G,
      |annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V x -
        annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V y| ≤
      ((36 * sd * β + 240 * sd * |a|) * Real.sqrt (D0 : ℝ)) *
        Real.sqrt (∑ i, (x i - y i) ^ 2) := fun W_out ↦ by
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ W_out)
    obtain ⟨hΔ_nn, _, hΔ_sum, hΔ_move⟩ :=
      blockNonTreeDelta_props_cccl L hNf S_0 hr_sf hx hy
    set Δ := blockNonTreeDelta_cccl L hNf S_0 x y
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let U_x := blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in n 0 x)
    let U_y := blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in n 0 y)
    -- Fine-link Frobenius difference `δ_f e`
    let δ_f : Link4D Nf → ℝ := fun e ↦
      if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
        if hs : fineBlock4D hNf e.1 ∈ S_0 then
          (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice x
              (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)) -
            WithLp.toLp 2 (coordBlockSlice y
              (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩))‖
        else 0
      else 0
    have hδf_nn : ∀ e, 0 ≤ δ_f e := fun e ↦ by dsimp [δ_f]; split_ifs <;> positivity
    have hU_frob : ∀ e : Link4D Nf, frobNorm ((U_x e).1.1 - (U_y e).1.1) ≤ δ_f e := fun e ↦ by
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases hs : fineBlock4D hNf e.1 ∈ S_0
        · dsimp only [U_x, U_y, δ_f]
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
            embedSingleShellVec
          rw [dite_eq_left he, dite_eq_left he, dite_eq_left he, dite_eq_left hs,
            coordBlockSlice_embedRegChartVec_in L hNf S_0 x ⟨e, he⟩ hs,
            coordBlockSlice_embedRegChartVec_in L hNf S_0 y ⟨e, he⟩ hs]
          have hm : ((V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
                (WithLp.toLp 2 (coordBlockSlice x
                  (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1 -
              (V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
                (WithLp.toLp 2 (coordBlockSlice y
                  (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1) =
              (V_bg e).1.1 * ((expEucl (carrierRange L) (isClosed_carrierRange L)
                (WithLp.toLp 2 (coordBlockSlice x
                  (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1 -
              (expEucl (carrierRange L) (isClosed_carrierRange L)
                (WithLp.toLp 2 (coordBlockSlice y
                  (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1) := by
            change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _
            rw [← Matrix.mul_sub]
          rw [hm, frobNorm_unitary_mul_left_cccl (V_bg e).1]
          have h10 : ∀ {v : Fin D0 → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
              ‖WithLp.toLp 2 (coordBlockSlice v
                (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩))‖ ≤ 1 / 10 := by
            intro v hv
            have hrsf_nn : 0 ≤ r_sf := by
              have b := hv (annulusCoordPairEquiv4D L hNf S_0
                (⟨⟨e, he⟩, hs⟩, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3)
                  (three_le_finrank_lieTangent L)⟩))
              linarith [b.1, b.2]
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v
                (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩))‖ ^ 2 ≤
                (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
                Real.sq_sqrt (Nat.cast_nonneg _)]
              refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
              · change (coordBlockSlice v (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩) r) ^ 2 ≤
                  r_sf ^ 2
                rw [coordBlockSlice_annulusCoordPairEquiv_cccl]
                have b := hv (annulusCoordPairEquiv4D L hNf S_0 (⟨⟨e, he⟩, hs⟩, r))
                nlinarith [b.1, b.2, hrsf_nn]
              · simp [Finset.sum_const, nsmul_eq_mul]
            have habs := sq_le_sq.mp hsq
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
            exact habs.trans (hr_sf.trans (by norm_num))
          exact (expEucl_biLipschitz_tenth (carrierRange L) (isClosed_carrierRange L)
            (h10 hx) (h10 hy)).2
        · dsimp only [U_x, U_y, δ_f, embedSingleShellVec]
          rw [dite_eq_left he, dite_eq_right hs,
            ((embedRegChartVec_laws L hNf S_0).2.2.2.2.2 V_bg x e hs).2,
            ((embedRegChartVec_laws L hNf S_0).2.2.2.2.2 V_bg y e hs).2,
            sub_self, frobNorm_zero]
      · dsimp only [U_x, U_y, δ_f]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one,
          sub_self, frobNorm_zero]
    -- Sum of `δ_f e` over all `e : Link4D Nf` bounded by `(3 / 2) * √(D0) * ‖x - y‖₂`
    have hsum_δf : (∑ e : Link4D Nf, δ_f e) ≤
        (3 / 2 : ℝ) * Real.sqrt (D0 : ℝ) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
      let eqvT := Equiv.sumCompl (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
      rw [← Equiv.sum_comp eqvT, Fintype.sum_sum_type]
      have htr0 : (∑ t : { e : Link4D Nf // ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) },
          δ_f (eqvT (Sum.inr t))) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          dsimp only [δ_f, eqvT, Equiv.sumCompl_apply_inr]
          exact dite_eq_right t.2
      rw [htr0, add_zero]
      let eqvS := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ S_0)
      have hnt_eq : (∑ w : NonTreeLink4D Nc Nf, δ_f (eqvT (Sum.inl w))) =
          ∑ u : NonTreeIn4D Nc Nf hNf S_0,
            (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice x
                (regNonTreeIndexEquiv hNf S_0 u)) -
              WithLp.toLp 2 (coordBlockSlice y
                (regNonTreeIndexEquiv hNf S_0 u))‖ := by
        rw [← Equiv.sum_comp eqvS, Fintype.sum_sum_type]
        have ho0 : (∑ v : NonTreeOut4D Nc Nf hNf S_0, δ_f (eqvT (Sum.inl (eqvS (Sum.inr v))))) =
            0 := Finset.sum_eq_zero fun v _ ↦ by
          dsimp only [δ_f, eqvT, eqvS, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
          rw [dite_eq_left v.1.2, dite_eq_right v.2]
        rw [ho0, add_zero]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [δ_f, eqvT, eqvS, Equiv.sumCompl_apply_inl]
        rw [dite_eq_left u.1.2, dite_eq_left u.2]
      rw [hnt_eq, ← Finset.mul_sum]
      have hcs := finset_sum_mul_le_sqrt_mul_sqrt_cccl Finset.univ
        (fun _ : NonTreeIn4D Nc Nf hNf S_0 ↦ (1 : ℝ))
        (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦
          ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
            WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      have hcard_le : (Fintype.card (NonTreeIn4D Nc Nf hNf S_0) : ℝ) ≤ (D0 : ℝ) := by
        have hm1 : 1 ≤ blockFibreLieDim L :=
          le_trans (by norm_num : 1 ≤ 3) (three_le_finrank_lieTangent L)
        have hnat : Fintype.card (NonTreeIn4D Nc Nf hNf S_0) ≤ D0 := by
          change Fintype.card (NonTreeIn4D Nc Nf hNf S_0) ≤
            Fintype.card (NonTreeIn4D Nc Nf hNf S_0) * blockFibreLieDim L
          exact Nat.le_mul_of_pos_right _ hm1
        exact_mod_cast hnat
      have hsum_norm : (∑ u : NonTreeIn4D Nc Nf hNf S_0,
          ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
            WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2) =
          ∑ i, (x i - y i) ^ 2 := by
        have hpt : ∀ u : NonTreeIn4D Nc Nf hNf S_0,
            ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
              WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2 =
            ∑ r : Fin (blockFibreLieDim L),
              (x (annulusCoordPairEquiv4D L hNf S_0 (u, r)) -
                y (annulusCoordPairEquiv4D L hNf S_0 (u, r))) ^ 2 := fun u ↦ by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          change (coordBlockSlice x _ r - coordBlockSlice y _ r) ^ 2 = _
          rw [coordBlockSlice_annulusCoordPairEquiv_cccl,
            coordBlockSlice_annulusCoordPairEquiv_cccl]
        simp_rw [hpt]
        rw [← Fintype.sum_prod_type (fun p ↦
            (x (annulusCoordPairEquiv4D L hNf S_0 p) -
              y (annulusCoordPairEquiv4D L hNf S_0 p)) ^ 2),
          Equiv.sum_comp (annulusCoordPairEquiv4D L hNf S_0) (fun i ↦ (x i - y i) ^ 2)]
      rw [hsum_norm] at hcs
      have hm1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le)
        (Real.sqrt_nonneg (∑ i, (x i - y i) ^ 2))
      linarith [mul_le_mul_of_nonneg_left (hcs.trans hm1) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    -- 1. Wilson part of `annulusOuterPot`: `≤ 36 * sd * β * √(D0) * ‖x - y‖₂`
    have hpl_pt : ∀ p : Plaquette4D Nf,
        |matrixPlaq L (plaquetteHolonomy4D U_x p) - matrixPlaq L (plaquetteHolonomy4D U_y p)| ≤
        sd * (δ_f (p.1, p.2.1.1) + δ_f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
          δ_f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + δ_f (p.1, p.2.1.2)) := fun p ↦ by
      unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
      dsimp only
      rw [← Complex.sub_re, ← Matrix.trace_sub]
      have h1 : |(Matrix.trace (1 * ((plaquetteHolonomy4D U_x p).1.1 -
            (plaquetteHolonomy4D U_y p).1.1))).re| ≤
          frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            frobNorm ((plaquetteHolonomy4D U_x p).1.1 - (plaquetteHolonomy4D U_y p).1.1) :=
        abs_re_trace_mul_le_frob_mul_cccl 1 _
      rw [Matrix.one_mul] at h1
      have hf1 : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = sd := by
        have hsq : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ 2 = (L.repDim : ℝ) := by
          rw [← frobInner_self_eq_frobNorm_sq]; unfold frobInner
          rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
            Complex.natCast_re]
        dsimp only [sd]
        rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
      rw [hf1] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      unfold plaquetteHolonomy4D
      have hinv : ∀ e, frobNorm (((U_x e)⁻¹).1.1 - ((U_y e)⁻¹).1.1) =
          frobNorm ((U_x e).1.1 - (U_y e).1.1) := fun e ↦ by
        change frobNorm ((U_x e).1.1ᴴ - (U_y e).1.1ᴴ) = _
        rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
      have m1 := frobNorm_sub_mul_carrier_cccl L
        (U_x (p.1, p.2.1.1)) (U_y (p.1, p.2.1.1))
        (U_x (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (U_y (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      have m2 := frobNorm_sub_mul_carrier_cccl L
        (U_x (p.1, p.2.1.1) * U_x (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U_y (p.1, p.2.1.1) * U_y (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U_x (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ (U_y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
      have m3 := frobNorm_sub_mul_carrier_cccl L
        (U_x (p.1, p.2.1.1) * U_x (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U_x (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        (U_y (p.1, p.2.1.1) * U_y (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U_y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        (U_x (p.1, p.2.1.2))⁻¹ (U_y (p.1, p.2.1.2))⁻¹
      rw [hinv] at m2 m3
      linarith [hU_frob (p.1, p.2.1.1), hU_frob (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        hU_frob (shiftSite4D p.1 p.2.1.2, p.2.1.1), hU_frob (p.1, p.2.1.2)]
    have h24_sum : (∑ p : Plaquette4D Nf,
          (δ_f (p.1, p.2.1.1) + δ_f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
            δ_f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + δ_f (p.1, p.2.1.2))) ≤
        24 * ∑ e : Link4D Nf, δ_f e := by
      have hsh : ∀ (μ ν : Fin 4),
          (∑ s_f : Site4D Nf, δ_f (shiftSite4D s_f μ, ν)) =
            ∑ s_f : Site4D Nf, δ_f (s_f, ν) := fun μ ν ↦ by
        let eqv : Site4D Nf ≃ Site4D Nf :=
          { toFun := fun s_f ↦ shiftSite4D s_f μ
            invFun := fun s_f ↦ Function.update s_f μ (s_f μ - 1)
            left_inv := fun s_f ↦ by
              funext ρ; by_cases h : ρ = μ
              · subst h; simp [shiftSite4D]
              · simp [shiftSite4D, h]
            right_inv := fun s_f ↦ by
              funext ρ; by_cases h : ρ = μ
              · subst h; simp [shiftSite4D]
              · simp [shiftSite4D, h] }
        exact Equiv.sum_comp eqv (fun s_f ↦ δ_f (s_f, ν))
      have hax : ∀ μ : Fin 4, (∑ s_f : Site4D Nf, δ_f (s_f, μ)) ≤ ∑ e : Link4D Nf, δ_f e :=
        fun μ ↦ by
          rw [Fintype.sum_prod_type_right]
          exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun s_f _ ↦ hδf_nn (s_f, ν))
            (Finset.mem_univ μ)
      rw [Fintype.sum_prod_type_right]
      have hpl : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (∑ s_f : Site4D Nf, (δ_f (s_f, pq.1.1) + δ_f (shiftSite4D s_f pq.1.1, pq.1.2) +
            δ_f (shiftSite4D s_f pq.1.2, pq.1.1) + δ_f (s_f, pq.1.2))) ≤
            4 * ∑ e : Link4D Nf, δ_f e := fun pq ↦ by
        simp only [Finset.sum_add_distrib, hsh]
        linarith [hax pq.1.1, hax pq.1.2]
      have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
      refine (Finset.sum_le_sum fun pq _ ↦ hpl pq).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
    have hW_part : |(-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
            plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧ r_in + n < plaquetteMaxShellDist hNf z₀ p),
          matrixPlaq L (plaquetteHolonomy4D U_x p)) -
        (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
            plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧ r_in + n < plaquetteMaxShellDist hNf z₀ p),
          matrixPlaq L (plaquetteHolonomy4D U_y p))| ≤
        (36 * sd * β * Real.sqrt (D0 : ℝ)) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_neg, abs_of_nonneg hβ]
      have hs1 : |∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
            plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧ r_in + n < plaquetteMaxShellDist hNf z₀ p),
          (matrixPlaq L (plaquetteHolonomy4D U_x p) -
            matrixPlaq L (plaquetteHolonomy4D U_y p))| ≤
          sd * (24 * ∑ e : Link4D Nf, δ_f e) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun p _ ↦ hpl_pt p).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (Finset.sum_le_univ_sum_of_nonneg fun p ↦
          add_nonneg (add_nonneg (add_nonneg (hδf_nn _) (hδf_nn _)) (hδf_nn _))
            (hδf_nn _)).trans h24_sum
      have hm1 := mul_le_mul_of_nonneg_left hs1 hβ
      have hm2 := mul_le_mul_of_nonneg_left hsum_δf (by positivity : 0 ≤ 24 * β * sd)
      linarith
    -- 2. Stapled-kernel part of `annulusOuterPot`: `≤ 240 * sd * |a| * √(D0) * ‖x - y‖₂`
    have hK_pt : ∀ ℓ : Link4D Nc,
        |(-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
            (carrierOnto L (V ℓ)))) -
          (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
            (carrierOnto L (V ℓ))))| ≤
        20 * sd * |a| * (Δ ℓ.1 + Δ (shiftSite4D ℓ.1 ℓ.2)) := fun ℓ ↦ by
      refine stapledLinkKer_negLog_lip_le L hNf a ℓ
        (add_nonneg (hΔ_nn ℓ.1) (hΔ_nn (shiftSite4D ℓ.1 ℓ.2))) (fun e he ↦ ?_) _
      have hm01 : frobNorm ((U_x e).1.1 - (U_y e).1.1) =
          frobNorm ((blockFibreGroupField L Nc Nf V_bg
              (embedRegChartVec L hNf S_0 (fun j ↦ (1 - (1 : ℝ)) * y j + (1 : ℝ) * x j)) e).1.1 -
            (blockFibreGroupField L Nc Nf V_bg
              (embedRegChartVec L hNf S_0 (fun j ↦ (1 - (0 : ℝ)) * y j + (0 : ℝ) * x j)) e).1.1) :=
        by
          have e1 : (fun j ↦ (1 - (1 : ℝ)) * y j + (1 : ℝ) * x j) = x := by funext j; ring
          have e0 : (fun j ↦ (1 - (0 : ℝ)) * y j + (0 : ℝ) * x j) = y := by funext j; ring
          rw [e1, e0]; rfl
      rcases he with he1 | he2
      · rw [hm01]
        have h := hΔ_move V_bg 0 1 h01 h11 ℓ.1 e he1
        change frobNorm _ ≤ Δ ℓ.1 * |(1 : ℝ) - 0| at h
        rw [sub_zero, abs_one, mul_one] at h
        linarith [hΔ_nn (shiftSite4D ℓ.1 ℓ.2)]
      · rw [hm01]
        have h := hΔ_move V_bg 0 1 h01 h11 (shiftSite4D ℓ.1 ℓ.2) e he2
        change frobNorm _ ≤ Δ (shiftSite4D ℓ.1 ℓ.2) * |(1 : ℝ) - 0| at h
        rw [sub_zero, abs_one, mul_one] at h
        linarith [hΔ_nn ℓ.1]
    have hsum_Δ : (∑ w : Site4D Nc, Δ w) ≤
        (3 / 2 : ℝ) * Real.sqrt (D0 : ℝ) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
      have hout0 : ∀ w : Site4D Nc, w ∉ S_0 → Δ w = 0 := fun w hw ↦ by
        dsimp only [Δ]
        unfold blockNonTreeDelta_cccl
        have hemp : (Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦ fineBlock4D hNf u.1.1.1 = w)) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; intro heq; exact hw (heq ▸ u.2)
        rw [hemp]; simp
      have hfilt : (∑ w : Site4D Nc, Δ w) = ∑ w ∈ S_0, Δ w := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Site4D Nc ↦ w ∈ S_0)]
        have h1 : Finset.univ.filter (fun w : Site4D Nc ↦ w ∈ S_0) = S_0 := by
          ext w; simp
        have h2 : (∑ w ∈ Finset.univ.filter (fun w : Site4D Nc ↦ ¬ w ∈ S_0), Δ w) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ hout0 w (Finset.mem_filter.mp hw).2
        rw [h1, h2, add_zero]
      rw [hfilt]
      have hcs := finset_sum_mul_le_sqrt_mul_sqrt_cccl S_0
        (fun _ ↦ (1 : ℝ)) Δ (fun _ _ ↦ zero_le_one) (fun w _ ↦ hΔ_nn w)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq_sub : (∑ w ∈ S_0, (Δ w) ^ 2) ≤ (9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2 :=
        (Finset.sum_le_univ_sum_of_nonneg fun w ↦ sq_nonneg (Δ w)).trans_eq hΔ_sum
      have hcard_D0 : (S_0.card : ℝ) ≤ (D0 : ℝ) := by
        have hm1 : 1 ≤ blockFibreLieDim L :=
          le_trans (by norm_num : 1 ≤ 3) (three_le_finrank_lieTangent L)
        have hnat : S_0.card ≤ D0 := by
          unfold D0 annulusShellDim4D regBlockFibreDim
          rw [card_nonTreeIn4D_eq_fortyNine_mul]
          have h1 : S_0.card ≤ 49 * S_0.card := by omega
          exact le_trans h1 (Nat.le_mul_of_pos_right _ hm1)
        exact_mod_cast hnat
      have hm1 := mul_le_mul (Real.sqrt_le_sqrt hcard_D0) (Real.sqrt_le_sqrt hsq_sub)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h94 : Real.sqrt ((9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2) =
          (3 / 2 : ℝ) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
        have h : (9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2 =
            (3 / 2 : ℝ) ^ 2 * ∑ i, (x i - y i) ^ 2 := by ring
        rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h94] at hm1
      linarith [hcs.trans hm1]
    have h8_sum : (∑ ℓ : Link4D Nc, (Δ ℓ.1 + Δ (shiftSite4D ℓ.1 ℓ.2))) =
        8 * ∑ w : Site4D Nc, Δ w := by
      have hc4 : Fintype.card (Fin 4) = 4 := by decide
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      have hbij : ∀ μ : Fin 4, (∑ w : Site4D Nc, Δ (shiftSite4D w μ)) = ∑ w : Site4D Nc, Δ w :=
        fun μ ↦ by
          let eqv : Site4D Nc ≃ Site4D Nc :=
            { toFun := fun w ↦ shiftSite4D w μ
              invFun := fun w ↦ Function.update w μ (w μ - 1)
              left_inv := fun w ↦ by
                funext ρ; by_cases h : ρ = μ
                · subst h; simp [shiftSite4D]
                · simp [shiftSite4D, h]
              right_inv := fun w ↦ by
                funext ρ; by_cases h : ρ = μ
                · subst h; simp [shiftSite4D]
                · simp [shiftSite4D, h] }
          exact Equiv.sum_comp eqv Δ
      simp_rw [hbij]
      simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]; ring
    have hK_part : |(-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
            (carrierOnto L (V ℓ))))) -
        (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
            (carrierOnto L (V ℓ)))))| ≤
        (240 * sd * |a| * Real.sqrt (D0 : ℝ)) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
      have hneg_sum : (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
              coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
              (carrierOnto L (V ℓ))))) -
          (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
              coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
              (carrierOnto L (V ℓ))))) =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
              coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
            ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
                (carrierOnto L (V ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
                (carrierOnto L (V ℓ))))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [hneg_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun ℓ _ ↦ hK_pt ℓ).trans ?_
      rw [← Finset.mul_sum]
      have hle_u : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
          (Δ ℓ.1 + Δ (shiftSite4D ℓ.1 ℓ.2))) ≤ 8 * ∑ w : Site4D Nc, Δ w :=
        (Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦ add_nonneg (hΔ_nn _) (hΔ_nn _)).trans_eq h8_sum
      have hm1 := mul_le_mul_of_nonneg_left hle_u (by positivity : 0 ≤ 20 * sd * |a|)
      have hm2 := mul_le_mul_of_nonneg_left hsum_Δ (by positivity : 0 ≤ 160 * sd * |a|)
      linarith
    have hsplit : annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V x -
        annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V y =
        ((-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
              plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
                r_in + n < plaquetteMaxShellDist hNf z₀ p),
            matrixPlaq L (plaquetteHolonomy4D U_x p)) -
          (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
              plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
                r_in + n < plaquetteMaxShellDist hNf z₀ p),
            matrixPlaq L (plaquetteHolonomy4D U_y p))) +
        ((-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
              coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
              (carrierOnto L (V ℓ))))) -
          (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
              coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
              (carrierOnto L (V ℓ)))))) := by
      unfold annulusOuterPot
      dsimp only [V_bg, U_x, U_y]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hW_part hK_part).trans_eq (by ring))
  have hord : (B₁ x - B₀ x) - (B₁ y - B₀ y) = (B₁ x - B₁ y) - (B₀ x - B₀ y) := by ring
  rw [hord]
  exact (abs_sub _ _).trans ((add_le_add (hsingle_lip W_out₁) (hsingle_lip W_out₀)).trans_eq
    (by ring))

/-!
## Section 3 (`CCCL3`): `W_out`-Independence of `annulusInnerPot` at `r_in = 0`, Full Annulus
   `boxProbExpect` Fading + Multiplicative Ratio, and `condFluctExpect` Clean-Collar Weld
-/

/-- **`CCCL3` (`annulusInnerPot_indep_of_W_out_at_zero`).**
    When `r_in = 0`, `concentricBlockAnnulus4D z₀ 0 m` fills the entire `ℓ^∞` ball of radius `m`
    around `z₀` (no interior hole), so every plaquette and coarse link with `max_dist = 0` has all
    its fine links inside `concentricBlockAnnulus4D z₀ 0 m`, making `annulusInnerPot` completely
    independent of the exterior configuration `W_out` for every `m : ℕ`. -/
theorem annulusInnerPot_indep_of_W_out_at_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (m : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 m) → G)
    (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 m) → G)
    (V : Link4D Nc → G)
    (y_m : Fin (annulusShellDim4D L hNf z₀ 0 m m) → ℝ) :
    annulusInnerPot L hNf z₀ 0 m a β W_bg_Λ W_out₁ V y_m =
      annulusInnerPot L hNf z₀ 0 m a β W_bg_Λ W_out₀ V y_m := by
  let Λ_ann := concentricBlockAnnulus4D z₀ 0 m
  have hbg_in : ∀ e_f : Link4D Nf, fineBlock4D hNf e_f.1 ∈ Λ_ann →
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedSingleShellVec L hNf z₀ 0 m m y_m) e_f =
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedSingleShellVec L hNf z₀ 0 m m y_m) e_f := fun e_f hmem ↦ by
    have hv : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁) e_f =
        nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀) e_f := by
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]; dsimp only
        rw [dite_eq_left hmem, dite_eq_left hmem]
      · rw [dite_eq_right he, dite_eq_right he]
    unfold blockFibreGroupField
    rw [hv]
  have hmem_zero : ∀ w : Site4D Nc, siteInfDist z₀ w ≤ 0 → w ∈ Λ_ann := fun w hw ↦ by
    simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  unfold annulusInnerPot
  dsimp only
  have hp_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = 0),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedSingleShellVec L hNf z₀ 0 m m y_m)) p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = 0),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedSingleShellVec L hNf z₀ 0 m m y_m)) p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hmx : plaquetteMaxShellDist hNf z₀ p = 0 := (Finset.mem_filter.mp hp).2
      have d0 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤ 0 := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d1 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤ 0 := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d2 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤ 0 := by
        unfold plaquetteMaxShellDist at hmx; omega
      refine congrArg (matrixPlaq L) ?_
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hbg_in (p.1, p.2.1.1) (hmem_zero _ d0),
        hbg_in (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hmem_zero _ d1),
        hbg_in (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hmem_zero _ d2),
        hbg_in (p.1, p.2.1.2) (hmem_zero _ d0)]
  have hl_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = 0),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedSingleShellVec L hNf z₀ 0 m m y_m)) ℓ (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = 0),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedSingleShellVec L hNf z₀ 0 m m y_m)) ℓ (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hmx : coarseLinkMaxShellDist z₀ ℓ = 0 := (Finset.mem_filter.mp hℓ).2
      refine congrArg Real.log ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hbg_in e_f (hmem_zero _ (by
          unfold coarseLinkMaxShellDist at hmx
          rcases he with h1 | h2
          · rw [h1]; omega
          · rw [h2]; omega))) _).2.2)
  dsimp only [Λ_ann] at hp_eq hl_eq
  rw [hp_eq, hl_eq]

private lemma continuous_finAppend_cccl {D₁ D₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin D₁ → ℝ} {g : X → Fin D₂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inl i))) =
          fun x ↦ f x i := funext fun x ↦ by simp
      rw [h]; exact (continuous_apply i).comp hf
  | inr i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inr i))) =
          fun x ↦ g x i := funext fun x ↦ by simp
      rw [h]; exact (continuous_apply i).comp hg

private lemma continuous_condStepHol_cccl
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → H ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

private lemma continuous_fwdTransPath_cccl
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol_cccl _ _ _).mul (continuous_condStepHol_cccl _ _ _)).mul
    (continuous_condStepHol_cccl _ _ _)).mul (continuous_condStepHol_cccl _ _ _)

private lemma continuous_stapledPathHolonomy_cccl
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  have hl : Continuous fun U : Link4D Nf → H ↦
      U (blockSite4D ℓ.1 η, ℓ.2) * U (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) :=
    (continuous_apply (blockSite4D ℓ.1 η, ℓ.2)).mul
      (continuous_apply (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
  exact ((continuous_fwdTransPath_cccl _ η σ).mul hl).mul
    (continuous_fwdTransPath_cccl _ η σ).inv

private lemma annulusComponents_continuous_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (V : Link4D Nc → G)
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V)) :
    let D := annulusShellDim4D L hNf z₀ r_in M
    Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    (∀ k < M, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V k p.1 p.2)) := by
  intro D
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hgrp_vec_c : ∀ (V_bg : Link4D Nf → H),
      Continuous (blockFibreGroupField L Nc Nf V_bg) := fun V_bg ↦ by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hker_link_c : ∀ (ℓ : Link4D Nc) (v₀ : H),
      Continuous (fun U : Link4D Nf → H ↦
        Real.log (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)) := fun ℓ v₀ ↦ by
    have hact_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_c.comp ((continuous_stapledPathHolonomy_cccl ℓ η σ).inv.mul continuous_const))
    have hnorm_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkNorm H (matrixPlaq L) a U ℓ) :=
      continuous_stapledLinkNorm H Nf Nc hs_c a ℓ
    have hker_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkKer H (matrixPlaq L) a U ℓ v₀) := by
      unfold stapledLinkKer
      exact (Real.continuous_exp.comp hact_c).div hnorm_c fun U ↦
        (stapledLinkNorm_pos H hs_c a U ℓ).ne'
    exact hker_c.log fun U ↦ (stapledLinkKer_pos H hs_c a U ℓ v₀).ne'
  -- 1. `Continuous annulusOuterPot`
  have hBout_c : Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    unfold annulusOuterPot embedSingleShellVec
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ W_out)
    have hU_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in M 0) x₀)) :=
      (hgrp_vec_c V_bg).comp (embedRegChartVec_laws L hNf _).1
    refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_c.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU_c)
  -- 2. For all `k`, `(y, x) ↦ A k y x - A k 0 x` is continuous (cancels `shellJacSum`!)
  let A_fn := annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V
  have hAdiff_c : ∀ k : ℕ,
      Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2 - A_fn k 0 p.2) := fun k ↦ by
    set V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ (fun _ ↦ 1))
    have hcancel : (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A_fn k p.1 p.2 - A_fn k 0 p.2) =
        fun p ↦
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) ℓ
                (carrierOnto L (V ℓ))))) -
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) ℓ
                (carrierOnto L (V ℓ))))) := by
      funext p
      dsimp only [A_fn, V_bg₁]
      unfold annulusLayerCoupling
      ring
    rw [hcancel]
    have hemb2_c : Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        embedTwoShellVec L hNf z₀ r_in M k p.1 p.2) := by
      unfold embedTwoShellVec embedSingleShellVec
      exact ((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
        ((embedRegChartVec_laws L hNf _).1.comp continuous_snd)
    have hU1_c := (hgrp_vec_c V_bg₁).comp hemb2_c
    have h0_c : Continuous fun _ : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        (0 : Fin (D (k + 1)) → ℝ) := continuous_const
    have hU0_c := (hgrp_vec_c V_bg₁).comp (hemb2_c.comp (h0_c.prodMk continuous_snd))
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU1_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU1_c)).sub
      ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU0_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU0_c))
  have hAy0_c : ∀ (k : ℕ) (x₀ : Fin (D k) → ℝ),
      Continuous (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) := fun k x₀ ↦ by
    have h : (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) =
        fun y ↦ (A_fn k y x₀ - A_fn k 0 x₀) + A_fn k 0 x₀ := by funext y; ring
    rw [h]
    exact ((hAdiff_c k).comp (continuous_id.prodMk continuous_const)).add continuous_const
  -- 3. Continuity of `annulusInnerPot` and `flatLayeredDensity`
  let e := annulusChartEquivFlatDim L hNf z₀ r_in M
  have hFtot_c : Continuous (fun z : Fin (flatDim D M) → ℝ ↦
      regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V
        (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hJin_c : Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    cases M with
    | zero =>
        have h : annulusInnerPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V =
            fun y : Fin (D 0) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in 0)
                  a β W_bg_Λ W_out V (fun i ↦ y (e i)) -
                annulusExtConst L hNf z₀ r_in 0 a β W_bg_Λ W_out V -
                annulusOuterPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V y := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in 0 a β W_bg_Λ W_out V y
          dsimp only [flatHead, flatLayeredDensity] at hlay
          linarith
        rw [h]
        exact (hFtot_c.sub continuous_const).sub hBout_c
    | succ m =>
        have h : annulusInnerPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V =
            fun y : Fin (D (m + 1)) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1))
                  a β W_bg_Λ W_out V
                  (fun i ↦ Fin.append y (0 : Fin (flatDim D m) → ℝ) (e i)) -
                annulusExtConst L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V -
                A_fn m y (flatHead D m 0) -
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V) m 0 0 := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V
            (Fin.append y (0 : Fin (flatDim D m) → ℝ))
          dsimp only at hlay
          rw [flatHead_succ_append, flatLayeredDensity_succ_append] at hlay
          dsimp only [A_fn]
          linarith
        rw [h]
        have happ_c : Continuous (fun y : Fin (D (m + 1)) → ℝ ↦
            Fin.append y (0 : Fin (flatDim D m) → ℝ)) :=
          continuous_finAppend_cccl continuous_id continuous_const
        exact (((hFtot_c.comp happ_c).sub continuous_const).sub
          (hAy0_c m (flatHead D m 0))).sub continuous_const
  have hFlat_M_c : Continuous (flatLayeredDensity D A_fn
      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0) := by
    have h : flatLayeredDensity D A_fn
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0 =
        fun z : Fin (flatDim D M) → ℝ ↦
          regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M)
              a β W_bg_Λ W_out V (fun i ↦ z (e i)) -
            annulusExtConst L hNf z₀ r_in M a β W_bg_Λ W_out V -
            annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V (flatHead D M z) := by
      funext z
      have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in M a β W_bg_Λ W_out V z
      dsimp only [A_fn] at hlay ⊢
      linarith
    rw [h]
    exact (hFtot_c.sub continuous_const).sub (hJin_c.comp (continuous_flatHead D M))
  -- 4. Top-down induction on `j` extracting `Continuous (fun p ↦ A_fn k p.1 p.2)` for all `k < j`
  have hind : ∀ j : ℕ,
      Continuous (flatLayeredDensity D A_fn
        (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) →
      ∀ k < j, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2) := by
    intro j
    induction j with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ j ih =>
        intro hFj1
        have hslice_w : Continuous (fun w : Fin (flatDim D j) → ℝ ↦
            A_fn j 0 (flatHead D j w) +
              flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) := by
          have heq : (fun w : Fin (flatDim D j) → ℝ ↦
                A_fn j 0 (flatHead D j w) +
                  flatLayeredDensity D A_fn
                    (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) =
              fun w ↦ flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) (j + 1) 0
                (Fin.append (0 : Fin (D (j + 1)) → ℝ) w) := by
            funext w; exact (flatLayeredDensity_succ_append D A_fn _ j 0 0 w).symm
          rw [heq]
          exact hFj1.comp (continuous_finAppend_cccl continuous_const continuous_id)
        have hAj0_c : Continuous (fun x : Fin (D j) → ℝ ↦ A_fn j 0 x) := by
          cases j with
          | zero =>
              have heq : (fun x : Fin (D 0) → ℝ ↦ A_fn 0 0 x) =
                  fun x ↦ (A_fn 0 0 (flatHead D 0 x) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) 0 0 x) -
                    annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V x := by
                funext x; dsimp only [flatHead, flatLayeredDensity]; ring
              rw [heq]; exact hslice_w.sub hBout_c
          | succ j' =>
              let emb : (Fin (D (j' + 1)) → ℝ) → (Fin (flatDim D (j' + 1)) → ℝ) :=
                fun x ↦ Fin.append x (0 : Fin (flatDim D j') → ℝ)
              have hemb_c : Continuous emb :=
                continuous_finAppend_cccl continuous_id continuous_const
              have heq : (fun x : Fin (D (j' + 1)) → ℝ ↦ A_fn (j' + 1) 0 x) =
                  fun x ↦ (A_fn (j' + 1) 0 (flatHead D (j' + 1) (emb x)) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V)
                      (j' + 1) 0 (emb x)) -
                    A_fn j' x (flatHead D j' 0) -
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j' 0 0 := by
                funext x
                dsimp only [emb]
                rw [flatHead_succ_append, flatLayeredDensity_succ_append]
                ring
              rw [heq]
              exact ((hslice_w.comp hemb_c).sub (hAy0_c j' (flatHead D j' 0))).sub
                continuous_const
        have hAj_c : Continuous (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦
            A_fn j p.1 p.2) := by
          have heq : (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦ A_fn j p.1 p.2) =
              fun p ↦ (A_fn j p.1 p.2 - A_fn j 0 p.2) + A_fn j 0 p.2 := by
            funext p; ring
          rw [heq]
          exact (hAdiff_c j).add (hAj0_c.comp continuous_snd)
        have hFj_c : Continuous (flatLayeredDensity D A_fn
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) := by
          have heq : flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 =
              fun w ↦ (A_fn j 0 (flatHead D j w) +
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) -
                A_fn j 0 (flatHead D j w) := by funext w; ring
          rw [heq]
          exact hslice_w.sub (hAj0_c.comp (continuous_flatHead D j))
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact hAj_c
        · exact ih hFj_c k hlt
  exact ⟨hBout_c, hJin_c, hind M hFlat_M_c⟩

/-- **`CCCL3` (`concentricBlockAnnulus_boxProbExpect_fading_and_ratio`).**
    Welds Root 852 (`regStapledChartNegLogDensity_collar_midpoint_strong_convex`), Root 886
    (`CAMS2`), Section 2 (`CCCL2`), Root 882 (`FJC4`), and Root 884 (`NPR3`) directly onto
    `boxProbExpect` of `regStapledChartNegLogDensity` over `concentricBlockAnnulus4D z₀ 0 (n + 1)`:
    for any two clean-collar exteriors `W_out₁, W_out₀`, any center-block pickup `G` receives
    both the bounded-pickup difference bound and (when `G ≥ 0`) the multiplicative ratio bound
    controlled by `chainSlopeConst (kappaStapledChart L a_ker β) (annulusCleanCrossConst L
    (a_ker * β) β) lam n`, whose geometric rate is uniformly bounded by
    `annulusCleanContractionRatio L a_ker < 1` across all `β ≥ 0`. -/
theorem concentricBlockAnnulus_boxProbExpect_fading_and_ratio
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        (∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ} {BG : ℝ},
          Continuous G_in →
          (∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → |G_in y| ≤ BG) →
          |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) -
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))| ≤
            2 * BG * (Real.exp (2 * Ω_n) - 1)) ∧
        (∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ},
          Continuous G_in →
          (∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ G_in y) →
          boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) ≤
            Real.exp (2 * Ω_n) *
              boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
                (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    Λ_ann D e κ ℓ_c lam Ω_n
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  have hlt : -r_sf < r_sf := by linarith
  have h2rsf : r_sf - (-r_sf) = 2 * r_sf := by ring
  obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₁ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₁ (Set.mem_insert _ _))
    (halign_act W_out₁ (Set.mem_insert _ _)) hr_cap
  obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₀ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hr_cap
  obtain ⟨hB1_c, _, hA_c⟩ := annulusComponents_continuous_cccl L hNf z₀ 0 (n + 1)
    (a_ker * β) β W_bg_Λ W_out₁ V hW1_c
  obtain ⟨hB0_c, hJ0_c, _⟩ := annulusComponents_continuous_cccl L hNf z₀ 0 (n + 1)
    (a_ker * β) β W_bg_Λ W_out₀ V hW0_c
  set J := annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V
  set A := annulusLayerCoupling L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ V
  set B₁ := annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V
  set B₀ := annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V
  have hJ1_eq : annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V = J :=
    funext fun y ↦ annulusInnerPot_indep_of_W_out_at_zero L hNf z₀ (n + 1)
      (a_ker * β) β W_bg_Λ W_out₁ W_out₀ V y
  -- Joint `FlatChainConvex` for `W_out₁` and `W_out₀` via flat-layered decomposition
  have hflat_of : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (hsc : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V
            (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V x_Λ +
            regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V y_Λ) / 2 -
            (κ / 8) * ∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (x_Λ i - y_Λ i) ^ 2),
      FlatChainConvex D (-r_sf) r_sf κ A
        (fun _ ↦ annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out V)
        0 (n + 1) J := fun W_out hsc z₁ z₂ hz₁ hz₂ ↦ by
    have h1 := hsc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
        W_bg_Λ W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
        W_bg_Λ W_out V z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
        W_bg_Λ W_out V z₂] at h1
    have hJ_w : annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out V = J :=
      funext fun y ↦ annulusInnerPot_indep_of_W_out_at_zero L hNf z₀ (n + 1)
        (a_ker * β) β W_bg_Λ W_out W_out₀ V y
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hJ_w, hnorm_e] at h1
    dsimp only [A] at h1 ⊢
    linarith
  have hflat1 := hflat_of W_out₁ hW1_sc
  have hflat0 := hflat_of W_out₀ hW0_sc
  -- Active-link alignment for `annulusLayerCoupling_cleanCollar_crossLip_le`
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 (n + 1)
      ha_nn hβ hralign W_bg_Λ V hk (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap y y' hy hy' x x' hx hx'
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h2_in : shiftSite4D ℓ.1 ℓ.2 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rwa [h2]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only
          rw [dite_eq_left hm_e, dite_eq_left hm_e]
        · rw [dite_eq_right hnt, dite_eq_right hnt]) hη σ
    rw [hhol_eq]
    exact halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ℓ hact_mem η hη σ
  -- Outer-potential difference Lipschitz bound
  have hB_diff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y hx hy ↦ by
    have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
      hrm_le.trans (hr_0_100.trans (by norm_num))
    have hb := annulusOuterPot_twoExteriors_lip_le L hNf z₀ 0 (n + 1) (a := a_ker * β)
      hβ hr16 W_bg_Λ W_out₁ W_out₀ V x y hx hy
    rwa [abs_of_nonneg ha_nn] at hb
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  refine ⟨fun {G_in BG} hG_c hGb ↦ ?_, fun {G_in} hG_c hG_nn ↦ ?_⟩
  · have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₁ V hW1_c hφ_c
    have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₀ V hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    rw [hJ1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    have hfjc := boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat
      hlt hκ_pos hℓ_nn hlam_nn n hA_c hX hB0_c hB1_c hB_diff hflat0 hflat1 hJ0_c hG_c hGb
    rwa [h2rsf] at hfjc
  · have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₁ V hW1_c hφ_c
    have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₀ V hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    rw [hJ1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    have hnpr := (boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors
      hlt hκ_pos hℓ_nn hlam_nn n hA_c hX hB0_c hB1_c hB_diff
      (fun y hy ↦ flatChainConvex_slice hflat0 y hy)
      (fun y hy ↦ flatChainConvex_slice hflat1 y hy) hJ0_c hG_c hG_nn).1
    rwa [h2rsf] at hnpr

private lemma cont_boxIterIntegral_param_cccl (P : Type*) [TopologicalSpace P] :
    ∀ (n : ℕ) (a b : ℝ) (h_j : P → (Fin n → ℝ) → ℝ),
      Continuous (fun p : P × (Fin n → ℝ) ↦ h_j p.1 p.2) →
      Continuous (fun p : P ↦ boxIterIntegral n a b (h_j p))
  | 0, _, _, _, hhj => by
      dsimp only [boxIterIntegral]
      exact hhj.comp (Continuous.prodMk continuous_id
        (continuous_const : Continuous fun _ : P ↦ (Fin.elim0 : Fin 0 → ℝ)))
  | d + 1, a, b, h_j, hhj => by
      dsimp only [boxIterIntegral]
      let h_next : (P × ℝ) → (Fin d → ℝ) → ℝ :=
        fun q xs ↦ h_j q.1 (Fin.cons q.2 xs)
      have hh_next : Continuous (fun q : (P × ℝ) × (Fin d → ℝ) ↦ h_next q.1 q.2) := by
        refine hhj.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
        refine continuous_pi fun idx ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_snd.comp continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hstep : Continuous (fun q : P × ℝ ↦ boxIterIntegral d a b (h_next q)) :=
        cont_boxIterIntegral_param_cccl (P × ℝ) d a b h_next hh_next
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : P) (t : ℝ) ↦
          boxIterIntegral d a b (fun xs ↦ h_j p (Fin.cons t xs)))
        hstep a b

private lemma integrableOn_abstract_Zbox_boxProbExpect_cccl
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [IsProbabilityMeasure μ]
    {D : ℕ} {a_b b_b : ℝ} (hlt : a_b < b_b) (S : Set Ω)
    (c_z C_fade : ℝ)
    (W_fn φ_fn : Ω → (Fin D → ℝ) → ℝ)
    (hW_pt : ∀ ω : Ω, Continuous (W_fn ω))
    (hW_jc : Continuous (fun p : Ω × (Fin D → ℝ) ↦ W_fn p.1 p.2))
    (hφ_jc : Continuous (fun p : Ω × (Fin D → ℝ) ↦ φ_fn p.1 p.2)) :
    IntegrableOn
      (fun ω : Ω ↦
        ‖(c_z * boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) *
          boxProbExpect D a_b b_b (W_fn ω) (φ_fn ω)‖) S μ ∧
    IntegrableOn
      (fun ω : Ω ↦
        C_fade * ((c_z * boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) *
          boxProbExpect D a_b b_b (W_fn ω) (fun _ ↦ (1 : ℝ))))
      S μ := by
  have hnum_c : Continuous (fun ω : Ω ↦
      boxIterIntegral D a_b b_b (fun x ↦ φ_fn ω x * Real.exp (-W_fn ω x))) :=
    cont_boxIterIntegral_param_cccl Ω D a_b b_b _
      (hφ_jc.mul (Real.continuous_exp.comp hW_jc.neg))
  have hden_c : Continuous (fun ω : Ω ↦
      boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) :=
    cont_boxIterIntegral_param_cccl Ω D a_b b_b _
      (Real.continuous_exp.comp hW_jc.neg)
  have hprod_c : Continuous (fun ω : Ω ↦
      ‖(c_z * boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) *
        boxProbExpect D a_b b_b (W_fn ω) (φ_fn ω)‖) := by
    refine Continuous.norm ((continuous_const.mul hden_c).mul (hnum_c.div hden_c fun ω ↦ ?_))
    exact (boxPartition_pos (D := D) (a := a_b) (b := b_b) hlt (hW_pt ω)).ne'
  have hr_c : Continuous (fun ω : Ω ↦
      C_fade * ((c_z * boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) *
        boxProbExpect D a_b b_b (W_fn ω) (fun _ ↦ (1 : ℝ)))) := by
    have heq : (fun ω : Ω ↦
        C_fade * ((c_z * boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) *
          boxProbExpect D a_b b_b (W_fn ω) (fun _ ↦ (1 : ℝ)))) =
        fun ω ↦ C_fade * (c_z * boxIterIntegral D a_b b_b (fun x ↦ Real.exp (-W_fn ω x))) := by
      funext ω
      rw [boxProbExpect_const hlt (hW_pt ω) (1 : ℝ), mul_one]
    rw [heq]
    exact continuous_const.mul (continuous_const.mul hden_c)
  exact ⟨(hprod_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn,
    (hr_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn⟩

private lemma integrableOn_annulus_Zbox_boxProbExpect_cccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ_ann : Finset (Site4D Nc))
    {a β r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ_ann → G)
    (S_out : Set (NonTreeOut4D Nc Nf hNf Λ_ann → G))
    (V : Link4D Nc → G)
    (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) (hΨ_c : Continuous Ψ_in)
    (E₀ C_fade : ℝ)
    (hW_c_pt : ∀ W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      Continuous (regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V)) :
    let Z_box : (NonTreeOut4D Nc Nf hNf Λ_ann → G) → ℝ := fun W_out ↦
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
        boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (fun x_Λ ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V x_Λ))
    IntegrableOn
      (fun W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G ↦
        ‖Z_box W_out * boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)) - E₀)‖)
      S_out (nonTreeOutHaar4D G Nc Nf hNf Λ_ann) ∧
    IntegrableOn
      (fun W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G ↦
        C_fade * (Z_box W_out * boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V)
          (fun _ ↦ (1 : ℝ))))
      S_out (nonTreeOutHaar4D G Nc Nf hNf Λ_ann) := by
  intro Z_box
  have : IsProbabilityMeasure (nonTreeOutHaar4D G Nc Nf hNf Λ_ann) := by
    unfold nonTreeOutHaar4D; infer_instance
  have hlt_r : -r_sf < r_sf := by linarith
  have hbg_c : Continuous (fun W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G ↦
      nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)) := by
    refine continuous_pi fun ef ↦ ?_
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf ef.1 ∈ Λ_ann
      · simp_rw [dite_eq_left hw]; exact continuous_const
      · simp_rw [dite_eq_right hw]
        exact (continuous_carrierOnto L).comp
          (continuous_apply (⟨⟨ef, he⟩, hw⟩ : NonTreeOut4D Nc Nf hNf Λ_ann))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hU_joint_c : Continuous (fun p : (NonTreeOut4D Nc Nf hNf Λ_ann → G) ×
      (Fin (regBlockFibreDim L hNf Λ_ann) → ℝ) ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ p.1))
        (embedRegChartVec L hNf Λ_ann p.2)) := by
    refine continuous_pi fun ef ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact (((continuous_apply ef).comp hbg_c).comp continuous_fst).mul
        ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
          ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ (continuous_apply _).comp
              ((embedRegChartVec_laws L hNf Λ_ann).1.comp continuous_snd))))
    · simp_rw [dite_eq_right he, expEucl_zero, mul_one]
      exact ((continuous_apply ef).comp hbg_c).comp continuous_fst
  have hW_joint_c : Continuous (fun p : (NonTreeOut4D Nc Nf hNf Λ_ann → G) ×
      (Fin (regBlockFibreDim L hNf Λ_ann) → ℝ) ↦
      regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ p.1 V p.2) := by
    unfold regStapledChartNegLogDensity stapledChartNegLogDensity wilsonAction4D
    have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D (carrierRange L) q).comp hU_joint_c))).neg.sub
      (((continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs_c
        a (fun ℓ ↦ carrierOnto L (V ℓ))).comp hU_joint_c).log
        (fun _ ↦ (stapledBlockKer_pos (carrierRange L) hs_c a _ _).ne'))).sub
      (continuous_finsetSum _ fun k _ ↦
        (continuous_const.max
          ((continuous_jacEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ (continuous_apply _).comp
                ((embedRegChartVec_laws L hNf Λ_ann).1.comp continuous_snd))))).log
          (fun _ ↦ (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2) ^ (blockFibreLieDim L))
            (le_max_left _ _)).ne'))
  dsimp only [Z_box]
  exact integrableOn_abstract_Zbox_boxProbExpect_cccl hlt_r S_out
    ((haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann))
    C_fade
    (fun W_out ↦ regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V)
    (fun W_out x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
      (embedRegChartVec L hNf Λ_ann x_Λ)) - E₀)
    hW_c_pt hW_joint_c ((hΨ_c.comp hU_joint_c).sub continuous_const)

/-- **`CCCL3` (`concentricBlockAnnulus_condFluctExpect_cleanCollar_weld`).**
    Pulls `concentricBlockAnnulus_boxProbExpect_fading_and_ratio` directly onto the one-step tower
    conditional expectation `condFluctExpect` via Root 852
    (`condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect`): for any measurable clean-collar
    exterior set `S_out`, any reference exterior `W_out₀ ∈ S_out`, and any intra-block-gauge-
    invariant center-cell pickup `Ψ_in` bounded by `BG`, the conditional fluctuation integral of
    `Ψ_in - E_ref` on `G_reg ∩ (outProj ⁻¹' S_out)` is bounded by
    `2 * BG * (exp(2 * Ω_n) - 1) * condFluctExpect((G_reg ∩ (outProj ⁻¹' S_out)).indicator 1) V`
    where `E_ref` depends exclusively on `(W_bg_Λ, W_out₀, V)` (independent of the live exterior
    `outProj U`). -/
theorem concentricBlockAnnulus_condFluctExpect_cleanCollar_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align BG : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        {S_out : Set (NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)}
        (W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (V : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        MeasurableSet S_out →
        W_out₀ ∈ S_out →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ BG →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ S_out,
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ S_out,
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BG) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let G_reg := regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
        let outProj : (Link4D Nf → G) → (NonTreeOut4D Nc Nf hNf Λ_ann → G) :=
          fun U v ↦ treeGaugeFixedNonTree hNf U v.1
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        let E_ref := boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ)))
        |condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun U ↦
              Ψ_in (fun e ↦ carrierOnto L (U e)) - E_ref) V| ≤
          2 * BG * (Real.exp (2 * Ω_n) - 1) *
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun _ ↦ (1 : ℝ)) V := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hbox_thm⟩ :=
    concentricBlockAnnulus_boxProbExpect_fading_and_ratio L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BG W_bg_Λ S_out W_out₀ V Ψ_in
    hSout_m hW0_mem ha_pos ha_max hβ hrsf_pos hrplaq hralign hBG_nn hrm_le hr_cap hcollar_cap
    hplaq_col halign_act hΨ_c hΨ_inv hΨ_bd hΨ_loc
    Λ_ann D G_reg outProj κ ℓ_c lam Ω_n E_ref
  obtain ⟨E₀, hE₀_def⟩ : ∃ E₀ : ℝ, E₀ = E_ref := ⟨_, rfl⟩
  rw [← hE₀_def]
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hZbox_props, hfact⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)
  let G_in : (Fin (D (n + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_in (blockFibreGroupField L Nc Nf V_bg₀
      (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y))
  have hGin_c : Continuous G_in := by
    dsimp only [G_in]; unfold embedSingleShellVec
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_eq_left he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_eq_right he]; exact continuous_const
    exact hΨ_c.comp (hbf_c.comp (embedRegChartVec_laws L hNf _).1)
  -- Show that on `z₀`, `blockFibreGroupField` agrees with `G_in`
  have hΨ_eq_Gin : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ),
      Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) := fun W_out x_Λ ↦ by
    refine hΨ_loc fun ef hef_z0 ↦ ?_
    have hz0_ann : z₀ ∈ Λ_ann := by
      simp [Λ_ann, concentricBlockAnnulus4D, siteInfDist_self]
    have hz0_sh : z₀ ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) := by
      rw [annulusBlockShell_zero_n_eq_singleton]; exact Finset.mem_singleton_self z₀
    have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := hef_z0 ▸ hz0_ann
    have hef_sh : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) :=
      hef_z0 ▸ hz0_sh
    have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef = V_bg₀ ef := by
      dsimp only [V_bg₀]
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only
        rw [dite_eq_left hef_ann, dite_eq_left hef_ann]
      · rw [dite_eq_right hnt, dite_eq_right hnt]
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedSingleShellVec
      rw [dite_eq_left hnt, dite_eq_left hnt, hbg_ef,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
        coordBlockSlice_embedRegChartVec_in L hNf _ _ ⟨ef, hnt⟩ hef_sh]
      congr 3; funext r
      rw [coordBlockSlice_annulusCoordPairEquiv_cccl, coordBlockSlice_annulusCoordPairEquiv_cccl]
      let hef_ann' : fineBlock4D hNf ef.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 1) := hef_ann
      let p_ann : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) ×
          Fin (blockFibreLieDim L) :=
        (⟨⟨ef, hnt⟩, hef_ann'⟩, r)
      let p_sh : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) ×
          Fin (blockFibreLieDim L) :=
        (⟨⟨ef, hnt⟩, hef_sh⟩, r)
      have he_eq : e (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
          Fin.castAdd (flatDim D n)
            (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh) := by
        dsimp only [e, annulusChartEquivFlatDim]
        have h1 : (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm
            (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
            p_ann :=
          (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm_apply_apply p_ann
        rw [Equiv.trans_apply, h1]
        dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, p_ann, p_sh]
        generalize hw_out_pf :
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 (n + 1)).2.symm ▸ hef_ann' = hout_pf
        change finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf
              (annulusBlockShell4D z₀ 0 (n + 1) (n + 1))).sumCongr _)
            (Equiv.sumProdDistrib _ _ _
              ((if h1 : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) then
                  Sum.inl ⟨⟨ef, hnt⟩, h1⟩
                else Sum.inr _), r))) = _
        rw [dite_eq_left hef_sh]
        rfl
      change x_Λ (annulusCoordPairEquiv4D L hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
        x_Λ (e.symm (Fin.castAdd (flatDim D n)
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh)))
      rw [← he_eq, e.symm_apply_apply]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right hnt, dite_eq_right hnt, hbg_ef]
  -- Apply `LBRC2a` to `Ψ_H := fun _ U_H ↦ Ψ_in U_H - E₀` and to `1`
  have hf_diff := (hfact hSout_m
    (Ψ_H := fun (_ : NonTreeOut4D Nc Nf hNf Λ_ann → G) (U_H : Link4D Nf → carrierRange L) ↦
      Ψ_in U_H - E₀)
    ((hΨ_c.sub continuous_const).comp continuous_snd)
    (fun _ g hgc U ↦ congrArg (fun t ↦ t - E₀) (hΨ_inv g hgc U))).1 V
  have hf_one := (hfact hSout_m
    (Ψ_H := fun (_ : NonTreeOut4D Nc Nf hNf Λ_ann → G) (_ : Link4D Nf → carrierRange L) ↦
      (1 : ℝ))
    continuous_const (fun _ _ _ _ ↦ rfl)).1 V
  rw [hf_diff, hf_one]
  set Z_c := coarseBoltzmann4D G
    (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β))
    L.carrier.wilsonPlaq β V
  have hZc_pos : 0 < Z_c :=
    coarseBoltzmann4D_stapled_pos G L.carrier.continuous_wilsonPlaq (a_ker * β) β V
  set C_fade := 2 * BG * (Real.exp (2 * Ω_n) - 1)
  have hΩ_nn : 0 ≤ Ω_n := by
    dsimp only [Ω_n]
    have hκ_pos : 0 < κ := by
      dsimp only [κ]; unfold kappaStapledChart
      have hca : 0 < sharpNonTreeCoercivityConst a_ker :=
        lt_min (by norm_num) (div_pos ha_pos (by norm_num))
      have hkr : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
      exact add_pos_of_nonneg_of_pos (by positivity) hkr
    have hℓ_nn : 0 ≤ ℓ_c := by
      dsimp only [ℓ_c]; unfold annulusCleanCrossConst
      have hc := (cleanStapledKerCrossConst_pos L).le
      have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
      positivity
    have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
    have hcs_nn : 0 ≤ chainSlopeConst κ ℓ_c lam n := by
      unfold chainSlopeConst
      exact mul_nonneg (div_nonneg (mul_nonneg hℓ_nn hlam_nn) hκ_pos.le) (Real.sqrt_nonneg _)
    positivity
  have hCfade_nn : 0 ≤ C_fade :=
    mul_nonneg (mul_nonneg zero_le_two hBG_nn)
      (by linarith [Real.one_le_exp (mul_nonneg zero_le_two hΩ_nn)])
  rw [abs_div, abs_of_pos hZc_pos, ← mul_div_assoc, div_le_div_iff_of_pos_right hZc_pos]
  -- Pointwise on `W_out ∈ S_out`: `|boxProbExpect ... (Ψ_in - E_ref)| ≤ C_fade`
  let Z_box : (NonTreeOut4D Nc Nf hNf Λ_ann → G) → ℝ := fun W_out ↦
    (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
        Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
      boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V x_Λ))
  have hpt_Wout : ∀ W_out ∈ S_out,
      |Z_box W_out * boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)) - E₀)| ≤
        C_fade * (Z_box W_out * boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
          (fun _ ↦ (1 : ℝ))) := fun W_out hWo ↦ by
    have hZ_pos := (hZbox_props W_out V).1
    have hW_c := (hZbox_props W_out V).2
    have hlt_r : -r_sf < r_sf := by linarith
    have hbox_one : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
        (fun _ ↦ (1 : ℝ)) = 1 :=
      boxProbExpect_const hlt_r hW_c (1 : ℝ)
    have hbox_sub : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) - E₀) =
        boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
          (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) - E₀ := by
      have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
          G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
        hGin_c.comp ((continuous_flatHead D (n + 1)).comp
          (continuous_pi fun j ↦ continuous_apply (e.symm j)))
      have hfn : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
          Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)) - E₀) =
          fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) + (-E₀) := by
        funext x_Λ
        rw [hΨ_eq_Gin W_out x_Λ, sub_eq_add_neg]
      rw [hfn, boxProbExpect_add hW_c hφ_c continuous_const,
        boxProbExpect_const hlt_r hW_c (-E₀), ← sub_eq_add_neg]
    have hEref_eq : E₀ = boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
        (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) := by
      rw [hE₀_def]
      exact congrArg
        (boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V))
        (funext fun x_Λ ↦ hΨ_eq_Gin W_out₀ x_Λ)
    rw [hbox_one, mul_one, hbox_sub, abs_mul, abs_of_pos hZ_pos, mul_comm C_fade]
    refine mul_le_mul_of_nonneg_left ?_ hZ_pos.le
    rw [hEref_eq]
    have hfade := (hbox_thm hNf z₀ n W_bg_Λ W_out W_out₀ V
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
      (fun W' hW' ↦ by
        rcases hW' with h1 | h0
        · rw [h1]; exact hplaq_col W_out hWo
        · rw [Set.mem_singleton_iff.mp h0]; exact hplaq_col W_out₀ hW0_mem)
      (fun W' hW' ↦ by
        rcases hW' with h1 | h0
        · rw [h1]; exact halign_act W_out hWo
        · rw [Set.mem_singleton_iff.mp h0]; exact halign_act W_out₀ hW0_mem)).1
      hGin_c (fun y _ ↦ hΨ_bd _)
    exact hfade
  -- Integrate `hpt_Wout` over `S_out` under `nonTreeOutHaar4D`
  have : IsProbabilityMeasure (nonTreeOutHaar4D G Nc Nf hNf Λ_ann) := by
    unfold nonTreeOutHaar4D; infer_instance
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  obtain ⟨hLHS_int, hRHS_int⟩ :=
    integrableOn_annulus_Zbox_boxProbExpect_cccl L hNf Λ_ann hrsf_pos W_bg_Λ S_out V
      Ψ_in hΨ_c E₀ C_fade (fun W_out ↦ (hZbox_props W_out V).2)
  refine (MeasureTheory.setIntegral_mono_on hLHS_int hRHS_int hSout_m
    fun W_out hWo ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact hpt_Wout W_out hWo
  · rw [MeasureTheory.integral_const_mul]

end

end Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
