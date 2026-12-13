/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
import Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

/-!
# Exponentially-Coupled Non-Markovian Layer Fading, Integrated Fine-Slice Rung Step, and
# Flattened Multiscale Block-Schur Increment Envelope in 4D

## What this file proves

1. **Section 1 (ECLF1): Exponentially-Coupled Flat-Box Layer Coordinates, Factored Block
   Cross-Coupling, and One-Shot Marginal Free-Energy Mixed-Difference Preservation**
   (`flatLayerProj`, `flatLayerSet`, `ExpLayerCrossLipOn`, `ExpLayerForceLipOn`,
   `flatRangeSplitEquiv`, `outerBlockMarginalNegLog`, `expLayerForce_block_lip_le`,
   `expLayerCross_block_mixed_le`, `outerBlockMarginal_midConvex_and_expLayerCross`):
   - Defines coordinate-level layer projection and single-layer update on flat layer dimensions,
     pairwise exponentially decaying layer mixed-difference regularity (`ExpLayerCrossLipOn`),
     per-layer exponentially decaying exterior-force Lipschitz regularity (`ExpLayerForceLipOn`),
     the index-preserving inner/outer range split equivalence `flatRangeSplitEquiv`, and the
     one-shot outer-block marginal negative log-density `outerBlockMarginalNegLog`;
   - Proves dimension-free and box-width-free Euclidean block Lipschitz and block mixed-difference
     bounds by exact geometric exponent factorization and Cauchy-Schwarz, and proves that
     integrating out any number of outer layers in a single free-energy step preserves strong
     midpoint convexity with zero loss and preserves `ExpLayerCrossLipOn` with a uniform constant
     free of the number of integrated layers.

2. **Section 2 (ECLF2): Stiff-Regime Non-Markovian Super-Shell Variance Contraction, Geometric
   Exterior Fading, and Integrated Fine-Slice Rung Step**
   (`boxProbExpect_param_total_variance`, `twoBlock_nonMarkov_variance_step`,
   `expLayerMacroStep`, `expLayerMacroStep_pos`, `macroBlock_expLayerForce_halving`,
   `expCoupledFlatBox_twoExteriors_lipschitzPickup_fading`,
   `integratedFineSlice_coarse_expLayerCross`):
   - Proves the parameter-dependent two-box tower and total-variance identity together with the
     stiff-regime (large cross-to-stiffness ratio admitted) non-Markovian super-shell
     variance-contraction step;
   - Defines the positive algebraic macro-block thickness `expLayerMacroStep` (depending solely on
     the scale-free cross-to-stiffness ratio and decay rate), proves per-macro-block halving of
     `ExpLayerForceLipOn` across integrated macro-blocks, and proves geometric exterior fading on
     flat boxes for all exponentially-coupled midpoint-convex densities;
   - Applies inner-head and outer-tail layer coalescing across doubled shell indices to prove that
     the free energy of an integrated fine slice inherits `ExpLayerCrossLipOn` on the coarse shells
     at the squared geometric rate (nearest-neighbour zero decay rate included).

3. **Section 3 (ECLF3): Flattened Multiscale Variational Trajectory Identity and Exact
   Uniform-Part Cancellation in the Block-Schur Increment**
   (`DescendTraj4D`, `trajTopField4D`, `trajLevelField4D`, `trajCouplerCost4D`,
   `descendBlockSchurForm4D_eq_ciInf_traj`, `inhomBlockSchurForm4D_concave`,
   `inhomBlockSchurForm4D_increment_twoSided_envelope`,
   `inhomBlockSchurForm4D_increment_of_localCurl_le`):
   - Flattens the multiscale block-Schur quadratic-form recursion into a single infimum over
     multiscale non-tree trajectories;
   - Proves exact concavity in nonnegative plaquette dials, proves the two-sided variational
     envelope sandwich for the dial-increment difference with exact cancellation of the baseline
     uniform form (admitting signed dial increments whenever both endpoints are nonnegative), and
     proves the one-sixteenth-per-rung localized-curl increment bound with zero uniform-coupler
     growth.

## Domain of the theorems

Sections 1 and 2 hold for all continuous densities and pickups on finite boxes with nonempty
interval sides, positive midpoint-convexity modulus, sub-unit nonnegative decay rate, arbitrary
layer dimension sequences, and arbitrary nonnegative cross-to-stiffness ratios. Section 3 holds on
arbitrary real seminormed spaces across all four-dimensional boxes with nonzero sides, all dyadic
heights, and all nonnegative coupler schedules.
GRADE AT ENTRY (2026-12-08, the desk; root 925).

WHAT IT BINDS. Box densities of a chain of layers on [a, b]^(flatDim D M) (flatDim, flatHead,
flatTail, boxFreeEnergy, boxProbExpect, MidConvexOn: the objects of roots 877, 882, 909 and
916), here with EVERY pair of layers coupled, at a geometric rate in the number of layers
between them; on the lattice the block-Schur quadratic form of a schedule of couplers with
plaquette dials on every box scaleBox4D J Nc (inhomBlockSchurForm4D,
descendBlockSchurForm4D, blockSchurStepForm4D, linStapledAvg, weightedPlaqCurlForm4D,
linPlaqCurl: roots 872 and 900).

WHAT IT PROVES.
(1) ECLF1 (flatLayerProj, flatLayerSet, ExpLayerCrossLipOn, ExpLayerForceLipOn,
    flatRangeSplitEquiv, outerBlockMarginalNegLog, expLayerForce_block_lip_le,
    expLayerCross_block_mixed_le, outerBlockMarginal_midConvex_and_expLayerCross). The
    reading and the replacement of one layer of a flat vector. ExpLayerCrossLipOn: for
    layers j < i <= M the mixed second difference of W in the layers i and j is at most
    l0 gamma^(i - j - 1) |u' - u| |v' - v|. ExpLayerForceLipOn: varying the layer k changes
    h by at most Lam0 gamma^k |v' - v|. An ExpLayerForceLipOn function is Lipschitz with
    the constant (Lam0 / sqrt(1 - gamma^2)) gamma^m1 between vectors that agree on the
    layers below m1; the mixed difference of an ExpLayerCrossLipOn function between a block
    of inner layers and a block of outer layers carries l0 / (1 - gamma^2) and gamma to the
    number of layers between the two perturbations (l0 / sqrt(1 - gamma^2) for one inner
    layer); the free energy of the outer m + 1 layers, taken in ONE step, is continuous,
    keeps the modulus kappa of midpoint convexity, and is ExpLayerCrossLipOn on the inner
    layers with the constant l0 + l0^2 gamma / ((1 - gamma^2) kappa), free of m and r.
(2) ECLF2 (boxProbExpect_param_total_variance, twoBlock_nonMarkov_variance_step,
    expLayerMacroStep, expLayerMacroStep_pos, macroBlock_expLayerForce_halving,
    expCoupledFlatBox_twoExteriors_lipschitzPickup_fading,
    integratedFineSlice_coarse_expLayerCross). The two-box tower identity and the identity
    of the total variance. For a kappa-convex W with the cross constant l between y and x
    and g with slope L_skip in y at fixed x:
    Var_y(f_y) <= (2 l^2 / (2 l^2 + kappa^2)) Var(g) + 2 kappa L_skip^2 / (2 l^2 + kappa^2),
    at every ratio l / kappa. expLayerMacroStep R gamma, a positive integer that depends on
    the ratio R and on gamma only. Across one macro block of integrated outer layers the
    conditional mean of an ExpLayerForceLipOn function with the constant Lam0 is
    ExpLayerForceLipOn with Lam0 / 2 on the remaining inner layers. THE FADING AT EVERY
    STIFFNESS RATIO: for two continuous kappa-convex densities W0, W1 with
    ExpLayerCrossLipOn (l0, gamma) whose difference is ExpLayerForceLipOn (Lam0, gamma), and
    an L_G-Lipschitz pickup G of the innermost layer,
    |E_W1 G - E_W0 G| <= (L_G Lam0 / (sqrt(1 - gamma^2) kappa)) (1/2)^(M / N_step) and
    <= (2 L_G Lam0 / (sqrt(1 - gamma^2) kappa)) rho^M, N_step = expLayerMacroStep (l0 / kappa)
    gamma, rho = (1/2)^(1 / N_step) in (0, 1). THE RUNG STEP ON BOXES: for a fine density
    W_fine(u, y), 2 M_c + 1 <= M_f, that at every coarse y of the coarse box is
    kappa_f-convex and ExpLayerCrossLipOn (l_f, gamma_f) in the fine layers, in which the
    coarse shell k acts on the fine shells 2k and 2k + 1 only, with the slope L_ker, and
    whose direct mixed difference between two coarse shells is at most
    m_dir (rho_f^2)^(I - J - 1): the free energy of the integrated fine slice is continuous
    and ExpLayerCrossLipOn on the coarse shells with the constant
    m_dir + 2 L_ker^2 / (sqrt(1 - gamma_f^2) kappa_f) and the rate rho_f^2,
    rho_f = (1/2)^(1 / expLayerMacroStep ((l_f / (1 - gamma_f^2)) / kappa_f) gamma_f).
(3) ECLF3 (DescendTraj4D, trajTopField4D, trajLevelField4D, trajCouplerCost4D,
    descendBlockSchurForm4D_eq_ciInf_traj, inhomBlockSchurForm4D_concave,
    inhomBlockSchurForm4D_increment_twoSided_envelope,
    inhomBlockSchurForm4D_increment_of_localCurl_le). The J-rung block-Schur form of a
    nonnegative top form and a nonnegative schedule of couplers is ONE infimum, over the
    trajectories of non-tree fields, of the top form at the finest field plus the sum of
    the coupler costs. The form with plaquette dials is concave in nonnegative dials. For
    w >= 0 and w + dw >= 0 (dw of either sign): along a trajectory within eps of the infimum
    at w, form(w + dw) - form(w) <= the dw-weighted curl form at its finest field + eps, and
    along one within eps of the infimum at w + dw the difference is >= that form - eps; if
    such trajectories have squared plaquette curl at most (1/16)^J M_loc on the support of
    dw, then |form(w + dw) - form(w)| <= (1/16)^J (sum |dw|) M_loc.

HOW IT MEETS THE OTHER ROOTS. The fading of (2) is root 909's response at two exteriors
for chains in which every pair of layers is coupled, at every ratio of the cross constant
to the stiffness. The rung step of (2) is the box form of the statement (E2) of the proof
line's 16.30 and 16.31, the levels below the finest: the free energy of an integrated fine
slice, as a density of the coarse shells, keeps a geometric cross coupling. (3) sits on
root 900's dial form (the sixteenth share of one rung) and root 872's recursion.

ITS STRENGTH. (1) and (2) are statements on box densities: ExpLayerCrossLipOn and
ExpLayerForceLipOn are hypotheses on the density and on the difference of two densities.
The rate of the fading is one half per expLayerMacroStep (l0 / kappa) gamma layers; the
statement of macroBlock_expLayerForce_halving names the two ceilings whose product that
number is, private definitions of the module. The conclusion of the rung step is the
continuity and the cross coupling of the slice free energy in the coarse shells; its
hypotheses on the fine density are asked at every coarse configuration of the coarse box,
the convexity in the fine layers among them, and the midpoint convexity of the slice free
energy in the coarse shells is the subject of other roots. In (3) the increment bound
takes as hypothesis that trajectories near the infimum at w and at w + dw have squared
plaquette curl at most (1/16)^J M_loc on the support of dw; the identity, the concavity
and the two-sided envelope have no such hypothesis.

THE DOMAIN OF ITS THEOREMS. (1), (2): continuous densities and pickups on boxes [a, b]^D,
a < b, kappa > 0, 0 <= gamma < 1, every sequence of layer dimensions, every ratio
l0 / kappa >= 0. (3): every real seminormed space, every 4D box with nonzero sides, every
height J, every nonnegative schedule of couplers.

THE CONTROL WORKS: the forged file claims that the macro block thickness
expLayerMacroStep 1 (1/2) is 0; the module proves it positive, and the claim is rejected
(omega cannot close the goal against the positivity), LEAN_RC=1.

Every one of the twenty-four names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D

noncomputable section

/-! ## Section 1 (ECLF1): Exponentially-Coupled Flat-Box Layer Coordinates, Factored Block
    Cross-Coupling, and One-Shot Marginal Free-Energy Mixed-Difference Preservation -/

/-- Coordinate projection onto layer k (returning 0 when k > M) of a flat vector on layers 0..M. -/
def flatLayerProj (D : ℕ → ℕ) : ∀ (M k : ℕ), (Fin (flatDim D M) → ℝ) → (Fin (D k) → ℝ)
  | 0, k, z =>
      if hk : k = 0 then fun i ↦ z (Fin.cast (congrArg D hk) i)
      else 0
  | M + 1, k, z =>
      if hk : k = M + 1 then fun i ↦ flatHead D (M + 1) z (Fin.cast (congrArg D hk) i)
      else flatLayerProj D M k (flatTail D M z)

/-- Single-layer update replacing layer k by v (unchanged when k > M) on layers 0..M. -/
def flatLayerSet (D : ℕ → ℕ) :
    ∀ (M k : ℕ), (Fin (flatDim D M) → ℝ) → (Fin (D k) → ℝ) → (Fin (flatDim D M) → ℝ)
  | 0, k, z, v =>
      if hk : k = 0 then fun i ↦ v (Fin.cast (congrArg D hk.symm) i)
      else z
  | M + 1, k, z, v =>
      if hk : k = M + 1 then
        Fin.append (fun i ↦ v (Fin.cast (congrArg D hk.symm) i)) (flatTail D M z)
      else
        Fin.append (flatHead D (M + 1) z) (flatLayerSet D M k (flatTail D M z) v)

private lemma flatLayerProj_zero_pos (D : ℕ → ℕ) {k : ℕ} (hk : k = 0)
    (z : Fin (flatDim D 0) → ℝ) :
    flatLayerProj D 0 k z = fun i ↦ z (Fin.cast (congrArg D hk) i) := by
  dsimp only [flatLayerProj]; exact dite_eq_left hk

private lemma flatLayerProj_zero_neg (D : ℕ → ℕ) {k : ℕ} (hk : k ≠ 0)
    (z : Fin (flatDim D 0) → ℝ) :
    flatLayerProj D 0 k z = 0 := by
  dsimp only [flatLayerProj]; exact dite_eq_right hk

private lemma flatLayerProj_succ_pos (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k = M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) :
    flatLayerProj D (M + 1) k z =
      fun i ↦ flatHead D (M + 1) z (Fin.cast (congrArg D hk) i) := by
  dsimp only [flatLayerProj]; exact dite_eq_left hk

private lemma flatLayerProj_succ_neg (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k ≠ M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) :
    flatLayerProj D (M + 1) k z = flatLayerProj D M k (flatTail D M z) := by
  dsimp only [flatLayerProj]; exact dite_eq_right hk

private lemma flatLayerSet_zero_pos (D : ℕ → ℕ) {k : ℕ} (hk : k = 0)
    (z : Fin (flatDim D 0) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D 0 k z v = fun i ↦ v (Fin.cast (congrArg D hk.symm) i) := by
  dsimp only [flatLayerSet]; exact dite_eq_left hk

private lemma flatLayerSet_zero_neg (D : ℕ → ℕ) {k : ℕ} (hk : k ≠ 0)
    (z : Fin (flatDim D 0) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D 0 k z v = z := by
  dsimp only [flatLayerSet]; exact dite_eq_right hk

private lemma flatLayerSet_succ_pos (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k = M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D (M + 1) k z v =
      Fin.append (fun i ↦ v (Fin.cast (congrArg D hk.symm) i)) (flatTail D M z) := by
  dsimp only [flatLayerSet]; exact dite_eq_left hk

private lemma flatLayerSet_succ_neg (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k ≠ M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D (M + 1) k z v =
      Fin.append (flatHead D (M + 1) z) (flatLayerSet D M k (flatTail D M z) v) := by
  dsimp only [flatLayerSet]; exact dite_eq_right hk

private lemma continuous_precomp_finCast_eclf {n₁ n₂ : ℕ} (h : n₂ = n₁) :
    Continuous (fun (z : Fin n₁ → ℝ) (idx : Fin n₂) ↦ z (Fin.cast h idx)) :=
  continuous_pi fun idx ↦ continuous_apply (Fin.cast h idx)

private lemma continuous_precomp_equiv_eclf {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    Continuous (fun (z : Fin n₁ → ℝ) (idx : Fin n₂) ↦ z (e.symm idx)) :=
  continuous_pi fun idx ↦ continuous_apply (e.symm idx)

private lemma sum_sq_append_flat_eclf (D : ℕ → ℕ) (M : ℕ)
    (x x' : Fin (D (M + 1)) → ℝ) (y y' : Fin (flatDim D M) → ℝ) :
    (∑ idx : Fin (flatDim D (M + 1)), (Fin.append x y idx - Fin.append x' y' idx) ^ 2) =
      (∑ i : Fin (D (M + 1)), (x i - x' i) ^ 2) +
        (∑ j : Fin (flatDim D M), (y j - y' j) ^ 2) :=
  sum_sq_append x x' y y'

private lemma flatHead_tail_append_eq_eclf (D : ℕ → ℕ) (M : ℕ) (z : Fin (flatDim D (M + 1)) → ℝ) :
    Fin.append (flatHead D (M + 1) z) (flatTail D M z) = z := by
  funext idx
  induction idx using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

private lemma flatHead_mem_box_eclf {D : ℕ → ℕ} {a b : ℝ} {M : ℕ}
    {z : Fin (flatDim D (M + 1)) → ℝ} (hz : ∀ idx, z idx ∈ Set.Icc a b) :
    ∀ i, flatHead D (M + 1) z i ∈ Set.Icc a b :=
  fun i ↦ hz (Fin.castAdd (flatDim D M) i)

private lemma flatTail_mem_box_eclf {D : ℕ → ℕ} {a b : ℝ} {M : ℕ}
    {z : Fin (flatDim D (M + 1)) → ℝ} (hz : ∀ idx, z idx ∈ Set.Icc a b) :
    ∀ j, flatTail D M z j ∈ Set.Icc a b :=
  fun j ↦ hz (Fin.natAdd (D (M + 1)) j)

private lemma flatLayerProj_mem_box_eclf {D : ℕ → ℕ} {a b : ℝ} :
    ∀ (M k : ℕ), k ≤ M → ∀ {z : Fin (flatDim D M) → ℝ},
      (∀ idx, z idx ∈ Set.Icc a b) → ∀ i, flatLayerProj D M k z i ∈ Set.Icc a b
  | 0, k, hk, z, hz, i => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [flatLayerProj_zero_pos D hk0]
      exact hz _
  | M + 1, k, hk, z, hz, i => by
      by_cases htop : k = M + 1
      · rw [flatLayerProj_succ_pos D M htop]
        exact flatHead_mem_box_eclf hz _
      · rw [flatLayerProj_succ_neg D M htop]
        exact flatLayerProj_mem_box_eclf M k (by omega) (flatTail_mem_box_eclf hz) i

private lemma flatLayerSet_mem_box_eclf {D : ℕ → ℕ} {a b : ℝ} :
    ∀ (M k : ℕ) {z : Fin (flatDim D M) → ℝ} {v : Fin (D k) → ℝ},
      (∀ idx, z idx ∈ Set.Icc a b) → (∀ i, v i ∈ Set.Icc a b) →
      ∀ idx, flatLayerSet D M k z v idx ∈ Set.Icc a b
  | 0, k, z, v, hz, hv, idx => by
      by_cases hk0 : k = 0
      · rw [flatLayerSet_zero_pos D hk0]; exact hv _
      · rw [flatLayerSet_zero_neg D hk0]; exact hz idx
  | M + 1, k, z, v, hz, hv, idx => by
      by_cases htop : k = M + 1
      · rw [flatLayerSet_succ_pos D M htop]
        exact append_mem_box (fun _ ↦ hv _) (flatTail_mem_box_eclf hz) idx
      · rw [flatLayerSet_succ_neg D M htop]
        exact append_mem_box (flatHead_mem_box_eclf hz)
          (flatLayerSet_mem_box_eclf M k (flatTail_mem_box_eclf hz) hv) idx

private lemma flatLayerSet_self_eclf (D : ℕ → ℕ) :
    ∀ (M k : ℕ) (z : Fin (flatDim D M) → ℝ),
      flatLayerSet D M k z (flatLayerProj D M k z) = z
  | 0, k, z => by
      by_cases hk0 : k = 0
      · subst hk0; dsimp only [flatLayerSet, flatLayerProj]; simp only [↓reduceDIte]; rfl
      · exact flatLayerSet_zero_neg D hk0 z _
  | M + 1, k, z => by
      by_cases htop : k = M + 1
      · erw [flatLayerSet_succ_pos D M htop, flatLayerProj_succ_pos D M htop]
        have hhd : (fun i : Fin (D (M + 1)) ↦
            flatHead D (M + 1) z (Fin.cast (congrArg D htop)
              (Fin.cast (congrArg D htop.symm) i))) =
            flatHead D (M + 1) z := by
          funext i; simp only [Fin.cast_cast, Fin.cast_refl, id_eq]
        rw [hhd, flatHead_tail_append_eq_eclf]
      · rw [flatLayerSet_succ_neg D M htop, flatLayerProj_succ_neg D M htop,
          flatLayerSet_self_eclf D M k (flatTail D M z), flatHead_tail_append_eq_eclf]

private lemma flatLayerSet_idem_eclf (D : ℕ → ℕ) :
    ∀ (M k : ℕ) (z : Fin (flatDim D M) → ℝ) (v₁ v₂ : Fin (D k) → ℝ),
      flatLayerSet D M k (flatLayerSet D M k z v₁) v₂ = flatLayerSet D M k z v₂
  | 0, k, z, v₁, v₂ => by
      by_cases hk0 : k = 0
      · subst hk0; dsimp only [flatLayerSet]; simp only [↓reduceDIte]
      · dsimp only [flatLayerSet]; simp only [hk0, ↓reduceDIte]
  | M + 1, k, z, v₁, v₂ => by
      by_cases htop : k = M + 1
      · erw [flatLayerSet_succ_pos D M htop, flatLayerSet_succ_pos D M htop,
          flatLayerSet_succ_pos D M htop]
        have htl : flatTail D M (Fin.append
            (fun i ↦ v₁ (Fin.cast (congrArg D htop.symm) i))
            (flatTail D M z)) = flatTail D M z :=
          funext fun j ↦ Fin.append_right _ _ j
        rw [htl]
      · erw [flatLayerSet_succ_neg D M htop, flatLayerSet_succ_neg D M htop,
          flatLayerSet_succ_neg D M htop]
        have hhd : flatHead D (M + 1) (Fin.append (flatHead D (M + 1) z)
            (flatLayerSet D M k (flatTail D M z) v₁)) = flatHead D (M + 1) z :=
          flatHead_succ_append D M _ _
        have htl : flatTail D M (Fin.append (flatHead D (M + 1) z)
            (flatLayerSet D M k (flatTail D M z) v₁)) =
            flatLayerSet D M k (flatTail D M z) v₁ :=
          funext fun j ↦ Fin.append_right _ _ j
        rw [hhd, htl, flatLayerSet_idem_eclf D M k (flatTail D M z) v₁ v₂]

private lemma flatLayerSet_comm_eclf (D : ℕ → ℕ) :
    ∀ (M i j : ℕ), i ≠ j → ∀ (z : Fin (flatDim D M) → ℝ)
      (u : Fin (D i) → ℝ) (v : Fin (D j) → ℝ),
      flatLayerSet D M i (flatLayerSet D M j z v) u =
        flatLayerSet D M j (flatLayerSet D M i z u) v
  | 0, i, j, hij, z, u, v => by
      by_cases hi0 : i = 0
      · have hj0 : j ≠ 0 := fun h ↦ hij (hi0.trans h.symm)
        subst hi0; dsimp only [flatLayerSet]; simp only [hj0, ↓reduceDIte]
      · by_cases hj0 : j = 0
        · subst hj0; dsimp only [flatLayerSet]; simp only [hi0, ↓reduceDIte]
        · dsimp only [flatLayerSet]; simp only [hi0, hj0, ↓reduceDIte]
  | M + 1, i, j, hij, z, u, v => by
      by_cases hi : i = M + 1
      · have hj : j ≠ M + 1 := fun h ↦ hij (hi.trans h.symm)
        erw [flatLayerSet_succ_neg D M hj, flatLayerSet_succ_pos D M hi,
          flatLayerSet_succ_pos D M hi, flatLayerSet_succ_neg D M hj]
        have htl1 : flatTail D M (Fin.append (flatHead D (M + 1) z)
            (flatLayerSet D M j (flatTail D M z) v)) =
            flatLayerSet D M j (flatTail D M z) v :=
          funext fun q ↦ Fin.append_right _ _ q
        have hhd2 : flatHead D (M + 1) (Fin.append
            (fun q ↦ u (Fin.cast (congrArg D hi.symm) q))
            (flatTail D M z)) = fun q ↦ u (Fin.cast (congrArg D hi.symm) q) :=
          flatHead_succ_append D M _ _
        have htl2 : flatTail D M (Fin.append
            (fun q ↦ u (Fin.cast (congrArg D hi.symm) q))
            (flatTail D M z)) = flatTail D M z :=
          funext fun q ↦ Fin.append_right _ _ q
        rw [htl1, hhd2, htl2]
      · by_cases hj : j = M + 1
        · erw [flatLayerSet_succ_neg D M hi, flatLayerSet_succ_pos D M hj,
            flatLayerSet_succ_pos D M hj, flatLayerSet_succ_neg D M hi]
          have hhd1 : flatHead D (M + 1) (Fin.append
              (fun q ↦ v (Fin.cast (congrArg D hj.symm) q))
              (flatTail D M z)) = fun q ↦ v (Fin.cast (congrArg D hj.symm) q) :=
            flatHead_succ_append D M _ _
          have htl1 : flatTail D M (Fin.append
              (fun q ↦ v (Fin.cast (congrArg D hj.symm) q))
              (flatTail D M z)) = flatTail D M z :=
            funext fun q ↦ Fin.append_right _ _ q
          have htl2 : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M i (flatTail D M z) u)) =
              flatLayerSet D M i (flatTail D M z) u :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [hhd1, htl1, htl2]
        · erw [flatLayerSet_succ_neg D M hi, flatLayerSet_succ_neg D M hj,
            flatLayerSet_succ_neg D M hj, flatLayerSet_succ_neg D M hi]
          have hhd1 : flatHead D (M + 1) (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M j (flatTail D M z) v)) = flatHead D (M + 1) z :=
            flatHead_succ_append D M _ _
          have htl1 : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M j (flatTail D M z) v)) =
              flatLayerSet D M j (flatTail D M z) v :=
            funext fun q ↦ Fin.append_right _ _ q
          have hhd2 : flatHead D (M + 1) (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M i (flatTail D M z) u)) = flatHead D (M + 1) z :=
            flatHead_succ_append D M _ _
          have htl2 : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M i (flatTail D M z) u)) =
              flatLayerSet D M i (flatTail D M z) u :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [hhd1, htl1, hhd2, htl2,
            flatLayerSet_comm_eclf D M i j hij (flatTail D M z) u v]

private lemma continuous_flatTail_eclf (D : ℕ → ℕ) (M : ℕ) :
    Continuous (flatTail D M) :=
  continuous_pi fun j ↦ continuous_apply (Fin.natAdd (D (M + 1)) j)

private lemma continuous_flatLayerSet_eclf (D : ℕ → ℕ) :
    ∀ (M k : ℕ) (z : Fin (flatDim D M) → ℝ),
      Continuous fun v : Fin (D k) → ℝ ↦ flatLayerSet D M k z v
  | 0, k, z => by
      by_cases hk0 : k = 0
      · simp_rw [flatLayerSet_zero_pos D hk0]
        exact continuous_pi fun i ↦ continuous_apply (Fin.cast (congrArg D hk0.symm) i)
      · simp_rw [flatLayerSet_zero_neg D hk0]
        exact continuous_const
  | M + 1, k, z => by
      by_cases htop : k = M + 1
      · simp_rw [flatLayerSet_succ_pos D M htop]
        have hf1 : Continuous fun (v : Fin (D k) → ℝ) (i : Fin (D (M + 1))) ↦
            v (Fin.cast (congrArg D htop.symm) i) :=
          continuous_precomp_finCast_eclf (congrArg D htop.symm)
        have hf2 : Continuous fun (_ : Fin (D k) → ℝ) ↦ flatTail D M z := continuous_const
        exact (continuous_append_pair (D (M + 1)) (flatDim D M)).comp (hf1.prodMk hf2)
      · simp_rw [flatLayerSet_succ_neg D M htop]
        exact (continuous_append_pair (D (M + 1)) (flatDim D M)).comp
          (continuous_const.prodMk (continuous_flatLayerSet_eclf D M k (flatTail D M z)))

private lemma flatLayerSet_gt_eq_eclf (D : ℕ → ℕ) :
    ∀ (M k : ℕ), M < k → ∀ (z : Fin (flatDim D M) → ℝ) (v : Fin (D k) → ℝ),
      flatLayerSet D M k z v = z
  | 0, k, hk, z, _ => flatLayerSet_zero_neg D (by omega : k ≠ 0) z _
  | M + 1, k, hk, z, v => by
      rw [flatLayerSet_succ_neg D M (by omega : k ≠ M + 1),
        flatLayerSet_gt_eq_eclf D M k (by omega) (flatTail D M z) v,
        flatHead_tail_append_eq_eclf]

private lemma sum_sq_flatLayerProj_eclf (D : ℕ → ℕ) :
    ∀ (M : ℕ) (z z' : Fin (flatDim D M) → ℝ),
      (∑ idx : Fin (flatDim D M), (z idx - z' idx) ^ 2) =
        ∑ k ∈ Finset.range (M + 1), ∑ i : Fin (D k),
          (flatLayerProj D M k z i - flatLayerProj D M k z' i) ^ 2
  | 0, z, z' => by
      rw [Finset.sum_range_one, flatLayerProj_zero_pos D rfl, flatLayerProj_zero_pos D rfl]
      rfl
  | M + 1, z, z' => by
      have hz := (flatHead_tail_append_eq_eclf D M z).symm
      have hz' := (flatHead_tail_append_eq_eclf D M z').symm
      conv_lhs => rw [hz, hz', sum_sq_append_flat_eclf]
      conv_rhs => rw [Finset.sum_range_succ, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [flatLayerProj_succ_pos D M rfl, flatLayerProj_succ_pos D M rfl]
        rfl
      · rw [sum_sq_flatLayerProj_eclf D M (flatTail D M z) (flatTail D M z')]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ M + 1 := ne_of_lt (Finset.mem_range.mp hk)
        rw [flatLayerProj_succ_neg D M hne, flatLayerProj_succ_neg D M hne]

private lemma sum_sq_flatLayerSet_sub_eclf (D : ℕ → ℕ) :
    ∀ (M k : ℕ), k ≤ M → ∀ (z : Fin (flatDim D M) → ℝ) (v v' : Fin (D k) → ℝ),
      (∑ idx : Fin (flatDim D M),
          (flatLayerSet D M k z v' idx - flatLayerSet D M k z v idx) ^ 2) =
        ∑ i : Fin (D k), (v' i - v i) ^ 2
  | 0, k, hk, z, v, v' => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [flatLayerSet_zero_pos D rfl, flatLayerSet_zero_pos D rfl]
      rfl
  | M + 1, k, hk, z, v, v' => by
      by_cases htop : k = M + 1
      · subst htop
        rw [flatLayerSet_succ_pos D M rfl, flatLayerSet_succ_pos D M rfl, sum_sq_append_flat_eclf]
        have h0 : ∑ j : Fin (flatDim D M), (flatTail D M z j - flatTail D M z j) ^ 2 = 0 := by
          simp
        rw [h0, add_zero]
        rfl
      · rw [flatLayerSet_succ_neg D M htop, flatLayerSet_succ_neg D M htop, sum_sq_append_flat_eclf]
        have h0 : ∑ i : Fin (D (M + 1)),
            (flatHead D (M + 1) z i - flatHead D (M + 1) z i) ^ 2 = 0 := by
          simp
        rw [h0, zero_add]
        exact sum_sq_flatLayerSet_sub_eclf D M k (by omega) (flatTail D M z) v v'

/-- Exponentially decaying pairwise cross-layer mixed-difference regularity on
    `[a, b]^{flatDim D M}`:
    varying layer `i` and layer `j` (`j < i ≤ M`) has mixed second difference at most
    `ℓ₀ * γ ^ (i - j - 1) * ‖u' - u‖₂ * ‖v' - v‖₂`. -/
def ExpLayerCrossLipOn (D : ℕ → ℕ) (a b ℓ₀ γ : ℝ) (M : ℕ)
    (W : (Fin (flatDim D M) → ℝ) → ℝ) : Prop :=
  ∀ (i j : ℕ), j < i → i ≤ M →
    ∀ (z : Fin (flatDim D M) → ℝ), (∀ idx, z idx ∈ Set.Icc a b) →
    ∀ (u u' : Fin (D i) → ℝ), (∀ q, u q ∈ Set.Icc a b) → (∀ q, u' q ∈ Set.Icc a b) →
    ∀ (v v' : Fin (D j) → ℝ), (∀ q, v q ∈ Set.Icc a b) → (∀ q, v' q ∈ Set.Icc a b) →
      |(W (flatLayerSet D M i (flatLayerSet D M j z v') u') -
            W (flatLayerSet D M i (flatLayerSet D M j z v') u)) -
          (W (flatLayerSet D M i (flatLayerSet D M j z v) u') -
            W (flatLayerSet D M i (flatLayerSet D M j z v) u))| ≤
        ℓ₀ * γ ^ (i - j - 1) *
          Real.sqrt (∑ q : Fin (D i), (u' q - u q) ^ 2) *
          Real.sqrt (∑ q : Fin (D j), (v' q - v q) ^ 2)

/-- Exponentially decaying per-layer Lipschitz regularity on `[a, b]^{flatDim D M}`:
    varying layer `k ≤ M` changes `h` by at most `Λ₀ * γ ^ k * ‖v' - v‖₂`. -/
def ExpLayerForceLipOn (D : ℕ → ℕ) (a b Λ₀ γ : ℝ) (M : ℕ)
    (h : (Fin (flatDim D M) → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ M →
    ∀ (z : Fin (flatDim D M) → ℝ), (∀ idx, z idx ∈ Set.Icc a b) →
    ∀ (v v' : Fin (D k) → ℝ), (∀ q, v q ∈ Set.Icc a b) → (∀ q, v' q ∈ Set.Icc a b) →
      |h (flatLayerSet D M k z v') - h (flatLayerSet D M k z v)| ≤
        Λ₀ * γ ^ k * Real.sqrt (∑ q : Fin (D k), (v' q - v q) ^ 2)

private lemma flatDim_range_split_eq_eclf (D : ℕ → ℕ) (m : ℕ) :
    ∀ r : ℕ, flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m = flatDim D (m + 1 + r)
  | 0 => rfl
  | r + 1 => by
      change (D (m + 1 + (r + 1)) + flatDim (fun q ↦ D (m + 1 + q)) r) + flatDim D m =
        D (m + 1 + (r + 1)) + flatDim D (m + 1 + r)
      rw [add_assoc, flatDim_range_split_eq_eclf D m r]

/-- `.val`-preserving coordinate equivalence splitting layers `0 .. m + 1 + r` into the inner
    `r + 1` layers `m + 1 .. m + 1 + r` followed by the outer `m + 1` layers `0 .. m`. -/
def flatRangeSplitEquiv (D : ℕ → ℕ) (m r : ℕ) :
    Fin (flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m) ≃ Fin (flatDim D (m + 1 + r)) :=
  finCongr (flatDim_range_split_eq_eclf D m r)

private lemma val_flatRangeSplitEquiv_eclf (D : ℕ → ℕ) (m r : ℕ)
    (k : Fin (flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m)) :
    (flatRangeSplitEquiv D m r k).val = k.val := by
  simp [flatRangeSplitEquiv, finCongr]

private lemma val_flatRangeSplitEquiv_symm_eclf (D : ℕ → ℕ) (m r : ℕ)
    (k : Fin (flatDim D (m + 1 + r))) :
    ((flatRangeSplitEquiv D m r).symm k).val = k.val := by
  simp [flatRangeSplitEquiv, finCongr]

/-- One-shot marginal negative log-density on the inner `r + 1` layers `m + 1 .. m + 1 + r` after
    integrating out the outer `m + 1` layers `0 .. m`. -/
def outerBlockMarginalNegLog (D : ℕ → ℕ) (a b : ℝ) (m r : ℕ)
    (W : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ)
    (y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) : ℝ :=
  boxFreeEnergy (flatDim D m) a b
    (fun w ↦ W (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)))

private lemma flatRangeSplit_head_tail_eclf (D : ℕ → ℕ) (m r' : ℕ)
    (y : Fin (flatDim (fun q ↦ D (m + 1 + q)) (r' + 1)) → ℝ) (w : Fin (flatDim D m) → ℝ) :
    flatHead D (m + 1 + (r' + 1))
        (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m (r' + 1)).symm idx)) =
      flatHead (fun q ↦ D (m + 1 + q)) (r' + 1) y ∧
    flatTail D (m + 1 + r')
        (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m (r' + 1)).symm idx)) =
      (fun idx ↦ Fin.append (flatTail (fun q ↦ D (m + 1 + q)) r' y) w
        ((flatRangeSplitEquiv D m r').symm idx)) := by
  let D' : ℕ → ℕ := fun q ↦ D (m + 1 + q)
  refine ⟨?_, ?_⟩
  · change (fun a : Fin (D (m + 1 + (r' + 1))) ↦
        Fin.append y w ((flatRangeSplitEquiv D m (r' + 1)).symm
          (Fin.castAdd (flatDim D (m + 1 + r')) a))) =
      (fun a ↦ y (Fin.castAdd (flatDim D' r') a))
    funext a
    have hc : ((flatRangeSplitEquiv D m (r' + 1)).symm
        (Fin.castAdd (flatDim D (m + 1 + r')) a)) =
        Fin.castAdd (flatDim D m) (Fin.castAdd (flatDim D' r') a) := by
      ext; rfl
    rw [hc]
    exact Fin.append_left y w (Fin.castAdd (flatDim D' r') a)
  · change (fun b : Fin (flatDim D (m + 1 + r')) ↦
        Fin.append y w ((flatRangeSplitEquiv D m (r' + 1)).symm
          (Fin.natAdd (D (m + 1 + (r' + 1))) b))) =
      (fun b ↦ Fin.append (flatTail D' r' y) w ((flatRangeSplitEquiv D m r').symm b))
    funext b
    let b' := (flatRangeSplitEquiv D m r').symm b
    have hb_eq : b = flatRangeSplitEquiv D m r' b' :=
      ((flatRangeSplitEquiv D m r').apply_symm_apply b).symm
    rw [hb_eq, (flatRangeSplitEquiv D m r').symm_apply_apply]
    induction b' using Fin.addCases with
    | left a =>
        let a1 : Fin (flatDim D' (r' + 1)) := Fin.natAdd (D' (r' + 1)) a
        have hc1 : ((flatRangeSplitEquiv D m (r' + 1)).symm
            (Fin.natAdd (D (m + 1 + (r' + 1)))
              (flatRangeSplitEquiv D m r' (Fin.castAdd (flatDim D m) a)))) =
            Fin.castAdd (flatDim D m) a1 := by
          ext; rfl
        rw [hc1, Fin.append_left y w a1, Fin.append_left (flatTail D' r' y) w a]
        rfl
    | right c =>
        have hc2 : ((flatRangeSplitEquiv D m (r' + 1)).symm
            (Fin.natAdd (D (m + 1 + (r' + 1)))
              (flatRangeSplitEquiv D m r' (Fin.natAdd (flatDim D' r') c)))) =
            Fin.natAdd (flatDim D' (r' + 1)) c := by
          ext
          change D (m + 1 + (r' + 1)) + (flatDim D' r' + c.val) =
            (D (m + 1 + (r' + 1)) + flatDim D' r') + c.val
          omega
        rw [hc2, Fin.append_right, Fin.append_right]

private lemma flatRangeSplit_inner_set_eclf (D : ℕ → ℕ) (m : ℕ) :
    ∀ (r q : ℕ), q ≤ r →
      ∀ (y : Fin (flatDim (fun p ↦ D (m + 1 + p)) r) → ℝ)
        (w : Fin (flatDim D m) → ℝ) (u : Fin (D (m + 1 + q)) → ℝ),
        (fun idx ↦ Fin.append (flatLayerSet (fun p ↦ D (m + 1 + p)) r q y u) w
          ((flatRangeSplitEquiv D m r).symm idx)) =
        flatLayerSet D (m + 1 + r) (m + 1 + q)
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)) u
  | 0, q, hq, y, w, u => by
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq; subst hq0
      have htl : flatTail D m
          (fun ix ↦ Fin.append y w ((flatRangeSplitEquiv D m 0).symm ix)) = w :=
        funext fun b ↦ Fin.append_right y w b
      erw [flatLayerSet_zero_pos (fun p ↦ D (m + 1 + p)) rfl,
        flatLayerSet_succ_pos D m (by omega : m + 1 + 0 = m + 1), htl]
      rfl
  | r' + 1, q, hq, y, w, u => by
      let D' : ℕ → ℕ := fun p ↦ D (m + 1 + p)
      obtain ⟨hhd, htl⟩ := flatRangeSplit_head_tail_eclf D m r' y w
      by_cases htop : q = r' + 1
      · subst htop
        let y_new : Fin (flatDim D' (r' + 1)) → ℝ := Fin.append u (flatTail D' r' y)
        let z_lhs : Fin (flatDim D ((m + 1 + r') + 1)) → ℝ :=
          fun idx ↦ Fin.append y_new w ((flatRangeSplitEquiv D m (r' + 1)).symm idx)
        obtain ⟨hhd', htl'⟩ := flatRangeSplit_head_tail_eclf D m r' y_new w
        have h1 : flatHead D' (r' + 1) y_new = u := flatHead_succ_append D' r' u _
        have h2 : flatTail D' r' y_new = flatTail D' r' y :=
          funext fun k ↦ Fin.append_right u _ k
        rw [h1] at hhd'; rw [h2] at htl'
        have hlhs_eq : (fun idx ↦ Fin.append (flatLayerSet D' (r' + 1) (r' + 1) y u) w
            ((flatRangeSplitEquiv D m (r' + 1)).symm idx)) = z_lhs := by
          erw [flatLayerSet_succ_pos D' r' rfl]; rfl
        have hdec : z_lhs = Fin.append u
            (fun idx ↦ Fin.append (flatTail D' r' y) w
              ((flatRangeSplitEquiv D m r').symm idx)) := by
          have h0 := (flatHead_tail_append_eq_eclf D (m + 1 + r') z_lhs).symm
          erw [hhd', htl'] at h0
          exact h0
        erw [hlhs_eq, hdec, flatLayerSet_succ_pos D (m + 1 + r') rfl, htl]
        rfl
      · have hq_le : q ≤ r' := by omega
        have hne_out : m + 1 + q ≠ (m + 1 + r') + 1 := by omega
        have hih := flatRangeSplit_inner_set_eclf D m r' q hq_le (flatTail D' r' y) w u
        let y_new : Fin (flatDim D' (r' + 1)) → ℝ :=
          Fin.append (flatHead D' (r' + 1) y) (flatLayerSet D' r' q (flatTail D' r' y) u)
        let z_lhs : Fin (flatDim D ((m + 1 + r') + 1)) → ℝ :=
          fun idx ↦ Fin.append y_new w ((flatRangeSplitEquiv D m (r' + 1)).symm idx)
        obtain ⟨hhd', htl'⟩ := flatRangeSplit_head_tail_eclf D m r' y_new w
        have h1 : flatHead D' (r' + 1) y_new = flatHead D' (r' + 1) y :=
          flatHead_succ_append D' r' _ _
        have h2 : flatTail D' r' y_new = flatLayerSet D' r' q (flatTail D' r' y) u :=
          funext fun k ↦ Fin.append_right _ _ k
        rw [h1] at hhd'; rw [h2] at htl'
        have hlhs_eq : (fun idx ↦ Fin.append (flatLayerSet D' (r' + 1) q y u) w
            ((flatRangeSplitEquiv D m (r' + 1)).symm idx)) = z_lhs := by
          erw [flatLayerSet_succ_neg D' r' htop]; rfl
        have hdec : z_lhs = Fin.append (flatHead D' (r' + 1) y)
            (fun idx ↦ Fin.append (flatLayerSet D' r' q (flatTail D' r' y) u) w
              ((flatRangeSplitEquiv D m r').symm idx)) := by
          have h0 := (flatHead_tail_append_eq_eclf D (m + 1 + r') z_lhs).symm
          erw [hhd', htl'] at h0
          exact h0
        erw [hlhs_eq, hdec, flatLayerSet_succ_neg D (m + 1 + r') hne_out, hhd, htl, ← hih]

private lemma flatRangeSplit_outer_set_eclf (D : ℕ → ℕ) (m : ℕ) :
    ∀ (r j : ℕ), j ≤ m →
      ∀ (y : Fin (flatDim (fun p ↦ D (m + 1 + p)) r) → ℝ)
        (w : Fin (flatDim D m) → ℝ) (v : Fin (D j) → ℝ),
        (fun idx ↦ Fin.append y (flatLayerSet D m j w v)
          ((flatRangeSplitEquiv D m r).symm idx)) =
        flatLayerSet D (m + 1 + r) j
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)) v
  | 0, j, _, y, w, v => by
      have hne : j ≠ m + 1 := by omega
      rw [flatLayerSet_succ_neg D m hne]
      have hhd : flatHead D (m + 1)
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m 0).symm idx)) = y :=
        funext fun a ↦ Fin.append_left y w a
      have htl : flatTail D m
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m 0).symm idx)) = w :=
        funext fun b ↦ Fin.append_right y w b
      rw [hhd, htl]; rfl
  | r' + 1, j, hj, y, w, v => by
      have hne : j ≠ (m + 1 + r') + 1 := by omega
      obtain ⟨hhd, htl⟩ := flatRangeSplit_head_tail_eclf D m r' y w
      let z_lhs : Fin (flatDim D ((m + 1 + r') + 1)) → ℝ :=
        fun idx ↦ Fin.append y (flatLayerSet D m j w v)
          ((flatRangeSplitEquiv D m (r' + 1)).symm idx)
      obtain ⟨hhd', htl'⟩ := flatRangeSplit_head_tail_eclf D m r' y (flatLayerSet D m j w v)
      have hih := flatRangeSplit_outer_set_eclf D m r' j hj
        (flatTail (fun p ↦ D (m + 1 + p)) r' y) w v
      have hdec : z_lhs = Fin.append (flatHead (fun p ↦ D (m + 1 + p)) (r' + 1) y)
          (fun idx ↦ Fin.append (flatTail (fun p ↦ D (m + 1 + p)) r' y)
            (flatLayerSet D m j w v) ((flatRangeSplitEquiv D m r').symm idx)) := by
        have h0 := (flatHead_tail_append_eq_eclf D (m + 1 + r') z_lhs).symm
        erw [hhd', htl'] at h0
        exact h0
      change z_lhs = _
      erw [hdec, flatLayerSet_succ_neg D (m + 1 + r') hne, hhd, htl, ← hih]

private lemma flatRangeSplit_proj_eclf (D : ℕ → ℕ) (m : ℕ) :
    ∀ (r : ℕ) (y : Fin (flatDim (fun p ↦ D (m + 1 + p)) r) → ℝ) (w : Fin (flatDim D m) → ℝ),
      (∀ q ≤ r,
        flatLayerProj D (m + 1 + r) (m + 1 + q)
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)) =
        flatLayerProj (fun p ↦ D (m + 1 + p)) r q y) ∧
      (∀ j ≤ m,
        flatLayerProj D (m + 1 + r) j
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)) =
        flatLayerProj D m j w)
  | 0, y, w => by
      refine ⟨fun q hq ↦ ?_, fun j _ ↦ ?_⟩
      · have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq; subst hq0
        rw [flatLayerProj_succ_pos D m (by omega : m + 1 + 0 = m + 1),
          flatLayerProj_zero_pos (fun p ↦ D (m + 1 + p)) rfl]
        funext a; exact Fin.append_left y w a
      · have hne : j ≠ m + 1 := by omega
        rw [flatLayerProj_succ_neg D m hne]
        have htl : flatTail D m
            (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m 0).symm idx)) = w :=
          funext fun b ↦ Fin.append_right y w b
        rw [htl]
  | r' + 1, y, w => by
      obtain ⟨hhd, htl⟩ := flatRangeSplit_head_tail_eclf D m r' y w
      obtain ⟨hih_in, hih_out⟩ := flatRangeSplit_proj_eclf D m r'
        (flatTail (fun p ↦ D (m + 1 + p)) r' y) w
      refine ⟨fun q hq ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases htop : q = r' + 1
        · subst htop
          erw [flatLayerProj_succ_pos D (m + 1 + r')
              (by omega : m + 1 + (r' + 1) = (m + 1 + r') + 1),
            flatLayerProj_succ_pos (fun p ↦ D (m + 1 + p)) r' rfl, hhd]
        · have hne : m + 1 + q ≠ (m + 1 + r') + 1 := by omega
          erw [flatLayerProj_succ_neg D (m + 1 + r') hne,
            flatLayerProj_succ_neg (fun p ↦ D (m + 1 + p)) r' htop, htl]
          exact hih_in q (by omega)
      · have hne : j ≠ (m + 1 + r') + 1 := by omega
        erw [flatLayerProj_succ_neg D (m + 1 + r') hne, htl]
        exact hih_out j hj

private lemma sum_mul_sq_le_eclf (n : ℕ) (f g : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, f k * g k) ^ 2 ≤
      (∑ k ∈ Finset.range n, f k ^ 2) * (∑ k ∈ Finset.range n, g k ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      set S_fg := ∑ k ∈ Finset.range n, f k * g k
      set S_f := ∑ k ∈ Finset.range n, f k ^ 2
      set S_g := ∑ k ∈ Finset.range n, g k ^ 2
      have hSf : 0 ≤ S_f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hSg : 0 ≤ S_g := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      -- Expand `(S_f + a^2)(S_g + b^2) - (S_fg + a b)^2`
      -- `= (S_f S_g - S_fg^2) + (S_f b^2 - 2 a b S_fg + S_g a^2)`
      -- Multiplication by `S_f ≥ 0` or direct Cauchy-Schwarz:
      by_cases h0 : S_f = 0
      · have hfg0 : S_fg = 0 := by
          have h1 : S_fg ^ 2 ≤ 0 := by rw [h0, zero_mul] at ih; exact ih
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        rw [h0, hfg0, zero_add, zero_add]
        nlinarith [sq_nonneg (f n), sq_nonneg (g n)]
      · have hSf_pos : 0 < S_f := lt_of_le_of_ne hSf (Ne.symm h0)
        have hdisc : 0 ≤ S_f * ((S_f + f n ^ 2) * (S_g + g n ^ 2) - (S_fg + f n * g n) ^ 2) := by
          have hid : S_f * ((S_f + f n ^ 2) * (S_g + g n ^ 2) - (S_fg + f n * g n) ^ 2) =
              (S_f + f n ^ 2) * (S_f * S_g - S_fg ^ 2) + (S_f * g n - f n * S_fg) ^ 2 := by ring
          rw [hid]
          nlinarith [ih, sq_nonneg (S_f * g n - f n * S_fg), sq_nonneg (f n)]
        nlinarith

private lemma geom_sum_le_inv_sub_eclf {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  have htel : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
  rw [htel]
  linarith [pow_nonneg hr0 n]

private lemma sum_gamma_mul_le_sqrt_eclf {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (n : ℕ) (e : ℕ → ℕ) (a : ℕ → ℝ) (he_inj : ∀ i < n, ∀ j < n, e i = e j → i = j)
    (ha_nn : ∀ k < n, 0 ≤ a k) :
    (∑ k ∈ Finset.range n, γ ^ (e k) * a k) ≤
      (1 / Real.sqrt (1 - γ ^ 2)) * Real.sqrt (∑ k ∈ Finset.range n, a k ^ 2) := by
  have hγ2_0 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_1 : γ ^ 2 < 1 := by nlinarith
  have h1m_pos : 0 < 1 - γ ^ 2 := by linarith
  -- Bound `∑ (γ ^ (e k)) ^ 2 ≤ 1 / (1 - γ ^ 2)` by embedding `e` into `Finset.range (M_max + 1)`
  have hsum_g : (∑ k ∈ Finset.range n, (γ ^ (e k)) ^ 2) ≤ 1 / (1 - γ ^ 2) := by
    by_cases hn0 : n = 0
    · subst hn0; rw [Finset.sum_range_zero]; exact div_nonneg zero_le_one h1m_pos.le
    · let M_max := (Finset.range n).sup e
      have hsub : Finset.image e (Finset.range n) ⊆ Finset.range (M_max + 1) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hk))
      have hinj : Set.InjOn e (Finset.range n : Set ℕ) :=
        fun i hi j hj hij ↦ he_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
      have himg : (∑ k ∈ Finset.range n, (γ ^ 2) ^ (e k)) =
          ∑ m ∈ Finset.image e (Finset.range n), (γ ^ 2) ^ m :=
        (Finset.sum_image hinj).symm
      have heq_sq : (∑ k ∈ Finset.range n, (γ ^ (e k)) ^ 2) =
          ∑ k ∈ Finset.range n, (γ ^ 2) ^ (e k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
      rw [heq_sq, himg]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ pow_nonneg hγ2_0 _)).trans (geom_sum_le_inv_sub_eclf hγ2_0 hγ2_1 _)
  have hcs := sum_mul_sq_le_eclf n (fun k ↦ γ ^ (e k)) a
  have hA_nn : 0 ≤ ∑ k ∈ Finset.range n, a k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ k ∈ Finset.range n, γ ^ (e k) * a k) ^ 2 ≤
      (1 / (1 - γ ^ 2)) * (∑ k ∈ Finset.range n, a k ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_right hsum_g hA_nn)
  have hL_nn : 0 ≤ ∑ k ∈ Finset.range n, γ ^ (e k) * a k :=
    Finset.sum_nonneg fun k hk ↦
      mul_nonneg (pow_nonneg hγ0 _) (ha_nn k (Finset.mem_range.mp hk))
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hL_nn, Real.sqrt_mul (one_div_pos.mpr h1m_pos).le,
    Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt
  exact hrt

private def layerPrefixVec (D : ℕ → ℕ) (M : ℕ)
    (z z' : Fin (flatDim D M) → ℝ) : ℕ → (Fin (flatDim D M) → ℝ)
  | 0 => z
  | n + 1 => flatLayerSet D M n (layerPrefixVec D M z z' n) (flatLayerProj D M n z')

private lemma flatLayerProj_flatLayerSet_eq_eclf (D : ℕ → ℕ) :
    ∀ (M k : ℕ), k ≤ M → ∀ (z : Fin (flatDim D M) → ℝ) (v : Fin (D k) → ℝ),
      flatLayerProj D M k (flatLayerSet D M k z v) = v
  | 0, k, hk, z, v => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      dsimp only [flatLayerSet, flatLayerProj]; simp only [↓reduceDIte]; rfl
  | M + 1, k, hk, z, v => by
      by_cases htop : k = M + 1
      · subst htop
        erw [flatLayerSet_succ_pos D M rfl, flatLayerProj_succ_pos D M rfl]
        funext i
        rw [flatHead_succ_append]
        rfl
      · erw [flatLayerSet_succ_neg D M htop, flatLayerProj_succ_neg D M htop]
        have htl : flatTail D M (Fin.append (flatHead D (M + 1) z)
            (flatLayerSet D M k (flatTail D M z) v)) =
            flatLayerSet D M k (flatTail D M z) v :=
          funext fun q ↦ Fin.append_right _ _ q
        rw [htl]
        exact flatLayerProj_flatLayerSet_eq_eclf D M k (by omega) (flatTail D M z) v

private lemma flatLayerProj_flatLayerSet_ne_eclf (D : ℕ → ℕ) :
    ∀ (M k j : ℕ), k ≠ j → ∀ (z : Fin (flatDim D M) → ℝ) (v : Fin (D j) → ℝ),
      flatLayerProj D M k (flatLayerSet D M j z v) = flatLayerProj D M k z
  | 0, k, j, hkj, z, v => by
      by_cases hk0 : k = 0
      · have hj0 : j ≠ 0 := fun h ↦ hkj (hk0.trans h.symm)
        rw [flatLayerSet_zero_neg D hj0]
      · rw [flatLayerProj_zero_neg D hk0, flatLayerProj_zero_neg D hk0]
  | M + 1, k, j, hkj, z, v => by
      by_cases hk : k = M + 1
      · have hj : j ≠ M + 1 := fun h ↦ hkj (hk.trans h.symm)
        erw [flatLayerSet_succ_neg D M hj, flatLayerProj_succ_pos D M hk,
          flatLayerProj_succ_pos D M hk]
        funext i
        rw [flatHead_succ_append]
      · erw [flatLayerProj_succ_neg D M hk, flatLayerProj_succ_neg D M hk]
        by_cases hj : j = M + 1
        · erw [flatLayerSet_succ_pos D M hj]
          have htl : flatTail D M (Fin.append
              (fun i ↦ v (Fin.cast (congrArg D hj.symm) i))
              (flatTail D M z)) = flatTail D M z :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [htl]
        · rw [flatLayerSet_succ_neg D M hj]
          have htl : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M j (flatTail D M z) v)) =
              flatLayerSet D M j (flatTail D M z) v :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [htl]
          exact flatLayerProj_flatLayerSet_ne_eclf D M k j hkj (flatTail D M z) v

private lemma eq_of_forall_flatLayerProj_eq_eclf (D : ℕ → ℕ) (M : ℕ)
    {z z' : Fin (flatDim D M) → ℝ}
    (h : ∀ k ≤ M, flatLayerProj D M k z = flatLayerProj D M k z') : z = z' := by
  have hsq : ∑ idx : Fin (flatDim D M), (z idx - z' idx) ^ 2 = 0 := by
    rw [sum_sq_flatLayerProj_eclf]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp
  funext idx
  have h0 : (z idx - z' idx) ^ 2 ≤ 0 := by
    rw [← hsq]
    exact Finset.single_le_sum (f := fun j : Fin (flatDim D M) ↦ (z j - z' j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
  linarith [sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))]

private lemma layerPrefixVec_proj_eclf (D : ℕ → ℕ) (M : ℕ)
    (z z' : Fin (flatDim D M) → ℝ) :
    ∀ (n k : ℕ), k ≤ M →
      flatLayerProj D M k (layerPrefixVec D M z z' n) =
        if k < n then flatLayerProj D M k z' else flatLayerProj D M k z
  | 0, k, _ => by
      have hnot : ¬ k < 0 := Nat.not_lt_zero k
      simp [layerPrefixVec, hnot]
  | n + 1, k, hk => by
      dsimp only [layerPrefixVec]
      by_cases hkn : k = n
      · subst hkn
        rw [flatLayerProj_flatLayerSet_eq_eclf D M k hk]
        simp
      · rw [flatLayerProj_flatLayerSet_ne_eclf D M k n hkn,
          layerPrefixVec_proj_eclf D M z z' n k hk]
        by_cases hlt : k < n
        · have hlt' : k < n + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < n + 1 := by omega
          simp [hlt, hlt']

private lemma layerPrefixVec_top_eclf (D : ℕ → ℕ) (M : ℕ) (z z' : Fin (flatDim D M) → ℝ) :
    layerPrefixVec D M z z' (M + 1) = z' := by
  refine eq_of_forall_flatLayerProj_eq_eclf D M fun k hk ↦ ?_
  rw [layerPrefixVec_proj_eclf D M z z' (M + 1) k hk]
  have hlt : k < M + 1 := Nat.lt_succ_of_le hk
  simp [hlt]

private lemma layerPrefixVec_mem_box_eclf {D : ℕ → ℕ} {a b : ℝ} {M : ℕ}
    {z z' : Fin (flatDim D M) → ℝ}
    (hz : ∀ idx, z idx ∈ Set.Icc a b) (hz' : ∀ idx, z' idx ∈ Set.Icc a b) :
    ∀ n : ℕ, ∀ idx, layerPrefixVec D M z z' n idx ∈ Set.Icc a b
  | 0, idx => hz idx
  | n + 1, idx => by
      dsimp only [layerPrefixVec]
      by_cases hn : n ≤ M
      · exact flatLayerSet_mem_box_eclf M n
          (layerPrefixVec_mem_box_eclf hz hz' n)
          (flatLayerProj_mem_box_eclf M n hn hz') idx
      · rw [flatLayerSet_gt_eq_eclf D M n (by omega)]
        exact layerPrefixVec_mem_box_eclf hz hz' n idx

private lemma layerPrefixVec_self_at_n_eclf (D : ℕ → ℕ) (M : ℕ)
    (z z' : Fin (flatDim D M) → ℝ) {n : ℕ} (hn : n ≤ M) :
    flatLayerSet D M n (layerPrefixVec D M z z' n) (flatLayerProj D M n z) =
      layerPrefixVec D M z z' n := by
  have hproj : flatLayerProj D M n (layerPrefixVec D M z z' n) = flatLayerProj D M n z := by
    rw [layerPrefixVec_proj_eclf D M z z' n n hn]
    simp
  rw [← hproj, flatLayerSet_self_eclf]

/-- **`ECLF1` (`expLayerForce_block_lip_le`).**
    Any `ExpLayerForceLipOn D a b Λ₀ γ M h` function (`0 ≤ Λ₀`, `0 ≤ γ < 1`) satisfies a
    dimension-free and box-width-free Euclidean Lipschitz bound with constant
    `(Λ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ m₁` across all vectors agreeing on outer layers `< m₁`. -/
theorem expLayerForce_block_lip_le {D : ℕ → ℕ} {a b Λ₀ γ : ℝ}
    (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {M m₁ : ℕ}
    {h : (Fin (flatDim D M) → ℝ) → ℝ} (hF : ExpLayerForceLipOn D a b Λ₀ γ M h)
    {z z' : Fin (flatDim D M) → ℝ}
    (hz : ∀ idx, z idx ∈ Set.Icc a b) (hz' : ∀ idx, z' idx ∈ Set.Icc a b)
    (hagree : ∀ k < m₁, flatLayerProj D M k z = flatLayerProj D M k z') :
    |h z' - h z| ≤
      (Λ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ m₁ *
        Real.sqrt (∑ idx : Fin (flatDim D M), (z' idx - z idx) ^ 2) := by
  by_cases hmM : M < m₁
  · have heq : z = z' := eq_of_forall_flatLayerProj_eq_eclf D M fun k hk ↦ hagree k (by omega)
    subst heq
    have h1m : 0 ≤ 1 - γ ^ 2 := by nlinarith
    simp only [sub_self, abs_zero, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]
    exact le_rfl
  · have hmM' : m₁ ≤ M := Nat.le_of_not_lt hmM
    let K_cnt := M + 1 - m₁
    let p := layerPrefixVec D M z z'
    have hlow_eq : p m₁ = z := by
      refine eq_of_forall_flatLayerProj_eq_eclf D M fun k hk ↦ ?_
      rw [layerPrefixVec_proj_eclf D M z z' m₁ k hk]
      by_cases hlt : k < m₁
      · simp [hlt, (hagree k hlt).symm]
      · simp [hlt]
    have htop_eq : p (m₁ + K_cnt) = z' := by
      have hmK : m₁ + K_cnt = M + 1 := by omega
      rw [hmK]; exact layerPrefixVec_top_eclf D M z z'
    have htel : h z' - h z =
        ∑ r ∈ Finset.range K_cnt, (h (p (m₁ + r + 1)) - h (p (m₁ + r))) := by
      have h1 := Finset.sum_range_sub (fun r ↦ h (p (m₁ + r))) K_cnt
      simp only [Nat.add_zero] at h1
      rw [← htop_eq, ← hlow_eq, ← h1]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_assoc m₁ r 1]
    let d_layer : ℕ → ℝ := fun r ↦ Real.sqrt (∑ q : Fin (D (m₁ + r)),
      (flatLayerProj D M (m₁ + r) z' q - flatLayerProj D M (m₁ + r) z q) ^ 2)
    have hstep : ∀ r ∈ Finset.range K_cnt,
        |h (p (m₁ + r + 1)) - h (p (m₁ + r))| ≤ Λ₀ * γ ^ m₁ * (γ ^ r * d_layer r) := by
      intro r hr
      have hrM : m₁ + r ≤ M := by have := Finset.mem_range.mp hr; omega
      have hp_self := layerPrefixVec_self_at_n_eclf D M z z' hrM
      have hbd := hF (m₁ + r) hrM (p (m₁ + r)) (layerPrefixVec_mem_box_eclf hz hz' _)
        (flatLayerProj D M (m₁ + r) z) (flatLayerProj D M (m₁ + r) z')
        (flatLayerProj_mem_box_eclf M _ hrM hz) (flatLayerProj_mem_box_eclf M _ hrM hz')
      rw [hp_self] at hbd
      dsimp only [p, layerPrefixVec]
      refine hbd.trans_eq ?_
      rw [pow_add]
      ring
    have habs : |h z' - h z| ≤
        Λ₀ * γ ^ m₁ * ∑ r ∈ Finset.range K_cnt, γ ^ r * d_layer r := by
      rw [htel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
      rw [← Finset.mul_sum]
    have hcs := sum_gamma_mul_le_sqrt_eclf hγ0 hγ1 K_cnt id d_layer
      (fun _ _ _ _ h ↦ h) (fun r _ ↦ Real.sqrt_nonneg _)
    have hsum_d_le : (∑ r ∈ Finset.range K_cnt, d_layer r ^ 2) ≤
        ∑ idx : Fin (flatDim D M), (z' idx - z idx) ^ 2 := by
      rw [sum_sq_flatLayerProj_eclf D M z' z]
      have heq : ∑ r ∈ Finset.range K_cnt, d_layer r ^ 2 =
          ∑ k ∈ (Finset.range K_cnt).image (fun r ↦ m₁ + r),
            ∑ q : Fin (D k), (flatLayerProj D M k z' q - flatLayerProj D M k z q) ^ 2 := by
        rw [Finset.sum_image (fun i _ j _ hij ↦ Nat.add_left_cancel hij)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [d_layer]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
    have hrt_le : Real.sqrt (∑ r ∈ Finset.range K_cnt, d_layer r ^ 2) ≤
        Real.sqrt (∑ idx : Fin (flatDim D M), (z' idx - z idx) ^ 2) :=
      Real.sqrt_le_sqrt hsum_d_le
    have hcomb := hcs.trans (mul_le_mul_of_nonneg_left hrt_le
      (one_div_pos.mpr (Real.sqrt_pos.mpr h1m_pos)).le)
    have hmul := mul_le_mul_of_nonneg_left hcomb (mul_nonneg hΛ (pow_nonneg hγ0 m₁))
    refine habs.trans (hmul.trans_eq ?_)
    ring

/-- **`ECLF1` (`expLayerCross_block_mixed_le`).**
    Factored block-to-block mixed-difference bound: for any `ExpLayerCrossLipOn D a b ℓ₀ γ M W`
    function (`0 ≤ ℓ₀`, `0 ≤ γ < 1`), any separation `m₂ < m₁`, and any inner perturbation on
    layers `≥ m₁` against an outer perturbation on layers `≤ m₂`, the mixed difference across
    `flatRangeSplitEquiv` is at most
    `(ℓ₀ / (1 - γ ^ 2)) * γ ^ (m₁ - m₂ - 1) * ‖y' - y‖₂ * ‖w' - w‖₂`.
    When only a single inner layer `i ≥ m + 1` varies, the sharper factor
    `(ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ (i - (m + 1))` holds. -/
theorem expLayerCross_block_mixed_le {D : ℕ → ℕ} {a b ℓ₀ γ : ℝ}
    (hℓ : 0 ≤ ℓ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m r : ℕ}
    {W : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ}
    (hX : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W) :
    let e := flatRangeSplitEquiv D m r
    let D' : ℕ → ℕ := fun q ↦ D (m + 1 + q)
    (∀ (q : ℕ), q ≤ r →
      ∀ (y : Fin (flatDim D' r) → ℝ), (∀ idx, y idx ∈ Set.Icc a b) →
      ∀ (u u' : Fin (D' q) → ℝ), (∀ i, u i ∈ Set.Icc a b) → (∀ i, u' i ∈ Set.Icc a b) →
      ∀ (w w' : Fin (flatDim D m) → ℝ),
        (∀ idx, w idx ∈ Set.Icc a b) → (∀ idx, w' idx ∈ Set.Icc a b) →
        |(W (fun idx ↦ Fin.append (flatLayerSet D' r q y u') w' (e.symm idx)) -
              W (fun idx ↦ Fin.append (flatLayerSet D' r q y u) w' (e.symm idx))) -
            (W (fun idx ↦ Fin.append (flatLayerSet D' r q y u') w (e.symm idx)) -
              W (fun idx ↦ Fin.append (flatLayerSet D' r q y u) w (e.symm idx)))| ≤
          (ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ q *
            Real.sqrt (∑ i : Fin (D' q), (u' i - u i) ^ 2) *
            Real.sqrt (∑ idx : Fin (flatDim D m), (w' idx - w idx) ^ 2)) ∧
    (∀ (m₁ m₂ : ℕ), m₂ ≤ m → m₁ ≤ r →
      ∀ (y y' : Fin (flatDim D' r) → ℝ),
        (∀ idx, y idx ∈ Set.Icc a b) → (∀ idx, y' idx ∈ Set.Icc a b) →
        (∀ q < m₁, flatLayerProj D' r q y = flatLayerProj D' r q y') →
      ∀ (w w' : Fin (flatDim D m) → ℝ),
        (∀ idx, w idx ∈ Set.Icc a b) → (∀ idx, w' idx ∈ Set.Icc a b) →
        (∀ j, m₂ < j → j ≤ m → flatLayerProj D m j w = flatLayerProj D m j w') →
        |(W (fun idx ↦ Fin.append y' w' (e.symm idx)) -
              W (fun idx ↦ Fin.append y w' (e.symm idx))) -
            (W (fun idx ↦ Fin.append y' w (e.symm idx)) -
              W (fun idx ↦ Fin.append y w (e.symm idx)))| ≤
          (ℓ₀ / (1 - γ ^ 2)) * γ ^ (m₁ + (m - m₂)) *
            Real.sqrt (∑ idx : Fin (flatDim D' r), (y' idx - y idx) ^ 2) *
            Real.sqrt (∑ idx : Fin (flatDim D m), (w' idx - w idx) ^ 2)) := by
  intro e D'
  have hsplit_inner := flatRangeSplit_inner_set_eclf D m
  have hsplit_outer := flatRangeSplit_outer_set_eclf D m
  -- Helper proving `ExpLayerForceLipOn` of `w ↦ W(y', w) - W(y, w)` on outer layers `0 .. m`
  have hsingle_outer : ∀ (q : ℕ), q ≤ r →
      ∀ (y : Fin (flatDim D' r) → ℝ), (∀ idx, y idx ∈ Set.Icc a b) →
      ∀ (u u' : Fin (D' q) → ℝ), (∀ i, u i ∈ Set.Icc a b) → (∀ i, u' i ∈ Set.Icc a b) →
      ∀ (m₂ : ℕ), m₂ ≤ m →
      ∀ (w w' : Fin (flatDim D m) → ℝ),
        (∀ idx, w idx ∈ Set.Icc a b) → (∀ idx, w' idx ∈ Set.Icc a b) →
        (∀ j, m₂ < j → j ≤ m → flatLayerProj D m j w = flatLayerProj D m j w') →
        |(W (fun idx ↦ Fin.append (flatLayerSet D' r q y u') w' (e.symm idx)) -
              W (fun idx ↦ Fin.append (flatLayerSet D' r q y u) w' (e.symm idx))) -
            (W (fun idx ↦ Fin.append (flatLayerSet D' r q y u') w (e.symm idx)) -
              W (fun idx ↦ Fin.append (flatLayerSet D' r q y u) w (e.symm idx)))| ≤
          (ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ (q + (m - m₂)) *
            Real.sqrt (∑ i : Fin (D' q), (u' i - u i) ^ 2) *
            Real.sqrt (∑ idx : Fin (flatDim D m), (w' idx - w idx) ^ 2) := by
    intro q hq y hy u u' hu hu' m₂ hm₂ w w' hw hw' hagree_w
    let Δ : (Fin (flatDim D m) → ℝ) → ℝ := fun w₀ ↦
      W (fun idx ↦ Fin.append (flatLayerSet D' r q y u') w₀ (e.symm idx)) -
        W (fun idx ↦ Fin.append (flatLayerSet D' r q y u) w₀ (e.symm idx))
    let p_w := layerPrefixVec D m w w'
    have htop_w : p_w (m₂ + 1) = w' := by
      refine eq_of_forall_flatLayerProj_eq_eclf D m fun j hj ↦ ?_
      rw [layerPrefixVec_proj_eclf D m w w' (m₂ + 1) j hj]
      by_cases hlt : j < m₂ + 1
      · simp [hlt]
      · simp [hlt, hagree_w j (by omega) hj]
    have htel : Δ w' - Δ w =
        ∑ j ∈ Finset.range (m₂ + 1), (Δ (p_w (j + 1)) - Δ (p_w j)) := by
      have h1 := Finset.sum_range_sub (fun j ↦ Δ (p_w j)) (m₂ + 1)
      rw [htop_w] at h1
      exact h1.symm
    let du := Real.sqrt (∑ i : Fin (D' q), (u' i - u i) ^ 2)
    let dw_j : ℕ → ℝ := fun j ↦ Real.sqrt (∑ i : Fin (D j),
      (flatLayerProj D m j w' i - flatLayerProj D m j w i) ^ 2)
    have hstep_w : ∀ j ∈ Finset.range (m₂ + 1),
        |Δ (p_w (j + 1)) - Δ (p_w j)| ≤
          ℓ₀ * du * γ ^ (q + (m - m₂)) * (γ ^ (m₂ - j) * dw_j j) := by
      intro j hj_mem
      have hjm₂ : j ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hjm : j ≤ m := hjm₂.trans hm₂
      have hp_self := layerPrefixVec_self_at_n_eclf D m w w' hjm
      let z_base : Fin (flatDim D (m + 1 + r)) → ℝ :=
        fun idx ↦ Fin.append (flatLayerSet D' r q y u) (p_w j) (e.symm idx)
      have hz_box : ∀ idx, z_base idx ∈ Set.Icc a b := fun idx ↦
        append_mem_box (flatLayerSet_mem_box_eclf r q hy hu)
          (layerPrefixVec_mem_box_eclf hw hw' j) (e.symm idx)
      have h1 : (fun idx ↦ Fin.append (flatLayerSet D' r q y u') (p_w (j + 1)) (e.symm idx)) =
          flatLayerSet D (m + 1 + r) (m + 1 + q)
            (flatLayerSet D (m + 1 + r) j z_base (flatLayerProj D m j w')) u' := by
        dsimp only [p_w, layerPrefixVec, z_base]
        rw [hsplit_inner r q hq y _ u', hsplit_outer r j hjm _ _ _,
          hsplit_inner r q hq y _ u,
          flatLayerSet_comm_eclf D (m + 1 + r) j (m + 1 + q) (by omega),
          flatLayerSet_idem_eclf]
      have h2 : (fun idx ↦ Fin.append (flatLayerSet D' r q y u) (p_w (j + 1)) (e.symm idx)) =
          flatLayerSet D (m + 1 + r) (m + 1 + q)
            (flatLayerSet D (m + 1 + r) j z_base (flatLayerProj D m j w')) u := by
        dsimp only [p_w, layerPrefixVec, z_base]
        rw [hsplit_inner r q hq y _ u, hsplit_outer r j hjm _ _ _,
          hsplit_inner r q hq y (p_w j) u,
          flatLayerSet_comm_eclf D (m + 1 + r) j (m + 1 + q) (by omega),
          flatLayerSet_idem_eclf]
      have hp_self' : p_w j = flatLayerSet D m j (p_w j) (flatLayerProj D m j w) :=
        hp_self.symm
      have h3 : (fun idx ↦ Fin.append (flatLayerSet D' r q y u') (p_w j) (e.symm idx)) =
          flatLayerSet D (m + 1 + r) (m + 1 + q)
            (flatLayerSet D (m + 1 + r) j z_base (flatLayerProj D m j w)) u' := by
        conv_lhs => rw [hp_self']
        dsimp only [z_base]
        rw [hsplit_inner r q hq y _ u', hsplit_outer r j hjm _ _ _,
          hsplit_inner r q hq y _ u,
          flatLayerSet_comm_eclf D (m + 1 + r) j (m + 1 + q) (by omega),
          flatLayerSet_idem_eclf]
      have h4 : (fun idx ↦ Fin.append (flatLayerSet D' r q y u) (p_w j) (e.symm idx)) =
          flatLayerSet D (m + 1 + r) (m + 1 + q)
            (flatLayerSet D (m + 1 + r) j z_base (flatLayerProj D m j w)) u := by
        conv_lhs => rw [hp_self']
        dsimp only [z_base]
        rw [hsplit_inner r q hq y _ u, hsplit_outer r j hjm _ _ _,
          hsplit_inner r q hq y (p_w j) u,
          flatLayerSet_comm_eclf D (m + 1 + r) j (m + 1 + q) (by omega),
          flatLayerSet_idem_eclf]
      dsimp only [Δ]
      rw [h1, h2, h3, h4]
      have hbd := hX (m + 1 + q) j (by omega) (by omega) z_base hz_box u u' hu hu'
        (flatLayerProj D m j w) (flatLayerProj D m j w')
        (flatLayerProj_mem_box_eclf m j hjm hw) (flatLayerProj_mem_box_eclf m j hjm hw')
      have hexp : (m + 1 + q) - j - 1 = (q + (m - m₂)) + (m₂ - j) := by omega
      rw [hexp, pow_add] at hbd
      refine hbd.trans_eq ?_
      dsimp only [du, dw_j]
      ring
    have habs : |Δ w' - Δ w| ≤
        ℓ₀ * du * γ ^ (q + (m - m₂)) *
          ∑ j ∈ Finset.range (m₂ + 1), γ ^ (m₂ - j) * dw_j j := by
      rw [htel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep_w).trans_eq ?_)
      rw [← Finset.mul_sum]
    have hcs := sum_gamma_mul_le_sqrt_eclf hγ0 hγ1 (m₂ + 1) (fun j ↦ m₂ - j) dw_j
      (fun i hi j hj hij ↦ by omega) (fun _ _ ↦ Real.sqrt_nonneg _)
    have hsum_w_le : (∑ j ∈ Finset.range (m₂ + 1), dw_j j ^ 2) ≤
        ∑ idx : Fin (flatDim D m), (w' idx - w idx) ^ 2 := by
      rw [sum_sq_flatLayerProj_eclf D m w' w]
      have heq : (∑ j ∈ Finset.range (m₂ + 1), dw_j j ^ 2) =
          ∑ j ∈ Finset.range (m₂ + 1), ∑ i : Fin (D j),
            (flatLayerProj D m j w' i - flatLayerProj D m j w i) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hm₂))
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
    have hcomb := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_w_le)
      (one_div_pos.mpr (Real.sqrt_pos.mpr h1m_pos)).le)
    have hdu_nn : 0 ≤ du := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (mul_nonneg hℓ hdu_nn) (pow_nonneg hγ0 (q + (m - m₂))))
    refine habs.trans (hmul.trans_eq ?_)
    ring
  refine ⟨?_, ?_⟩
  · intro q hq y hy u u' hu hu' w w' hw hw'
    have h := hsingle_outer q hq y hy u u' hu hu' m le_rfl w w' hw hw'
      (fun j hj1 hj2 ↦ absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl m))
    have hq_sub : q + (m - m) = q := by omega
    rwa [hq_sub] at h
  · intro m₁ m₂ hm₂ hm₁ y y' hy hy' hagree_y w w' hw hw' hagree_w
    let Ψ : (Fin (flatDim D' r) → ℝ) → ℝ := fun y₀ ↦
      W (fun idx ↦ Fin.append y₀ w' (e.symm idx)) -
        W (fun idx ↦ Fin.append y₀ w (e.symm idx))
    let dw := Real.sqrt (∑ idx : Fin (flatDim D m), (w' idx - w idx) ^ 2)
    have hF_Ψ : ExpLayerForceLipOn D' a b
        ((ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ (m - m₂) * dw) γ r Ψ := by
      intro q hq y₀ hy₀ u u' hu hu'
      have h1 := hsingle_outer q hq y₀ hy₀ u u' hu hu' m₂ hm₂ w w' hw hw' hagree_w
      have heq_ψ : Ψ (flatLayerSet D' r q y₀ u') - Ψ (flatLayerSet D' r q y₀ u) =
          (W (fun idx ↦ Fin.append (flatLayerSet D' r q y₀ u') w' (e.symm idx)) -
              W (fun idx ↦ Fin.append (flatLayerSet D' r q y₀ u) w' (e.symm idx))) -
            (W (fun idx ↦ Fin.append (flatLayerSet D' r q y₀ u') w (e.symm idx)) -
              W (fun idx ↦ Fin.append (flatLayerSet D' r q y₀ u) w (e.symm idx))) := by
        dsimp only [Ψ]; ring
      rw [heq_ψ]
      refine h1.trans_eq ?_
      rw [add_comm q (m - m₂), pow_add]
      ring
    have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
    have hΛ_nn : 0 ≤ (ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ (m - m₂) * dw :=
      mul_nonneg (mul_nonneg (div_nonneg hℓ (Real.sqrt_nonneg _)) (pow_nonneg hγ0 _))
        (Real.sqrt_nonneg _)
    have hres := expLayerForce_block_lip_le hΛ_nn hγ0 hγ1 hF_Ψ hy hy' hagree_y
    dsimp only [Ψ] at hres
    have heq_mix : (W (fun idx ↦ Fin.append y' w' (e.symm idx)) -
          W (fun idx ↦ Fin.append y w' (e.symm idx))) -
        (W (fun idx ↦ Fin.append y' w (e.symm idx)) -
          W (fun idx ↦ Fin.append y w (e.symm idx))) =
        (W (fun idx ↦ Fin.append y' w' (e.symm idx)) -
          W (fun idx ↦ Fin.append y' w (e.symm idx))) -
        (W (fun idx ↦ Fin.append y w' (e.symm idx)) -
          W (fun idx ↦ Fin.append y w (e.symm idx))) := by ring
    rw [heq_mix]
    refine hres.trans_eq ?_
    have hdiv_rt : ((ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ (m - m₂) * dw) /
        Real.sqrt (1 - γ ^ 2) = (ℓ₀ / (1 - γ ^ 2)) * γ ^ (m - m₂) * dw := by
      calc ((ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ (m - m₂) * dw) / Real.sqrt (1 - γ ^ 2)
          = (ℓ₀ / (Real.sqrt (1 - γ ^ 2) * Real.sqrt (1 - γ ^ 2))) *
              γ ^ (m - m₂) * dw := by rw [← div_div]; ring
        _ = (ℓ₀ / (1 - γ ^ 2)) * γ ^ (m - m₂) * dw := by
              rw [Real.mul_self_sqrt h1m_pos.le]
    rw [hdiv_rt, add_comm m₁ (m - m₂), pow_add]
    dsimp only [dw]; ring

/-- **`ECLF1` (`outerBlockMarginal_midConvex_and_expLayerCross`).**
    One-shot outer-block marginal regularity preservation: integrating out any number `m + 1` of
    outer layers `0 .. m` in a single `boxFreeEnergy` preserves continuity and strong
    midpoint-convexity modulus `κ` with zero loss, and maps `ExpLayerCrossLipOn` with `(ℓ₀, γ)` to
    `ExpLayerCrossLipOn` on the remaining inner layers `m + 1 .. m + 1 + r` with uniform cross
    constant `ℓ₀ + ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)` (independent of `m` and `r`). -/
theorem outerBlockMarginal_midConvex_and_expLayerCross
    {D : ℕ → ℕ} {a b κ ℓ₀ γ : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m r : ℕ)
    {W : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ} (hWc : Continuous W)
    (hWsc : MidConvexOn (flatDim D (m + 1 + r)) a b W κ)
    (hX : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W) :
    let D' : ℕ → ℕ := fun q ↦ D (m + 1 + q)
    Continuous (outerBlockMarginalNegLog D a b m r W) ∧
    MidConvexOn (flatDim D' r) a b (outerBlockMarginalNegLog D a b m r W) κ ∧
    ExpLayerCrossLipOn D' a b (ℓ₀ + ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)) γ r
      (outerBlockMarginalNegLog D a b m r W) := by
  intro D'
  let e := flatRangeSplitEquiv D m r
  have hjoint_c : Continuous fun p : (Fin (flatDim D' r) → ℝ) × (Fin (flatDim D m) → ℝ) ↦
      W (fun idx ↦ Fin.append p.1 p.2 (e.symm idx)) :=
    hWc.comp ((continuous_pi fun idx ↦ continuous_apply (e.symm idx)).comp
      (continuous_append_pair (flatDim D' r) (flatDim D m)))
  have hmarg_c : Continuous (outerBlockMarginalNegLog D a b m r W) := by
    have hE := continuous_fibreFreeEnergy (a := a) (b := b) hlt
      (A := fun y w ↦ W (fun idx ↦ Fin.append y w (e.symm idx))) (E₀ := fun _ ↦ 0)
      hjoint_c continuous_const
    simp only [add_zero] at hE; exact hE
  have hsum_sq_split : ∀ (y y' : Fin (flatDim D' r) → ℝ) (w w' : Fin (flatDim D m) → ℝ),
      (∑ idx : Fin (flatDim D (m + 1 + r)),
        (Fin.append y w (e.symm idx) - Fin.append y' w' (e.symm idx)) ^ 2) =
      (∑ i : Fin (flatDim D' r), (y i - y' i) ^ 2) +
        (∑ j : Fin (flatDim D m), (w j - w' j) ^ 2) := by
    intro y y' w w'
    rw [e.symm.sum_comp (fun k ↦ (Fin.append y w k - Fin.append y' w' k) ^ 2)]
    exact sum_sq_append y y' w w'
  have hmid_split : ∀ (y y' : Fin (flatDim D' r) → ℝ) (w w' : Fin (flatDim D m) → ℝ),
      (fun idx ↦ (Fin.append y w (e.symm idx) + Fin.append y' w' (e.symm idx)) / 2) =
      (fun idx ↦ Fin.append (fun i ↦ (y i + y' i) / 2) (fun j ↦ (w j + w' j) / 2)
        (e.symm idx)) := by
    intro y y' w w'
    funext idx
    have hm := congrFun (append_midpoint y y' w w') (e.symm idx)
    exact hm
  have hmarg_sc : MidConvexOn (flatDim D' r) a b (outerBlockMarginalNegLog D a b m r W) κ := by
    intro y y' hy hy'
    have hΦc : ∀ u : Fin (flatDim D' r) → ℝ,
        Continuous fun w : Fin (flatDim D m) → ℝ ↦
          W (fun idx ↦ Fin.append u w (e.symm idx)) :=
      fun u ↦ hjoint_c.comp ((continuous_const (y := u)).prodMk continuous_id)
    have hjoint_le : ∀ w w' : Fin (flatDim D m) → ℝ,
        (∀ j, w j ∈ Set.Icc a b) → (∀ j, w' j ∈ Set.Icc a b) →
        W (fun idx ↦ Fin.append (fun i ↦ (y i + y' i) / 2)
            (fun j ↦ (w j + w' j) / 2) (e.symm idx)) +
          (κ / 8) * ∑ i : Fin (flatDim D' r), (y i - y' i) ^ 2 ≤
        (W (fun idx ↦ Fin.append y w (e.symm idx)) +
          W (fun idx ↦ Fin.append y' w' (e.symm idx))) / 2 := by
      intro w w' hw hw'
      have h1 := hWsc (fun idx ↦ Fin.append y w (e.symm idx))
        (fun idx ↦ Fin.append y' w' (e.symm idx))
        (fun idx ↦ append_mem_box hy hw (e.symm idx))
        (fun idx ↦ append_mem_box hy' hw' (e.symm idx))
      rw [hmid_split, hsum_sq_split] at h1
      have hwnn : 0 ≤ (κ / 8) * ∑ j : Fin (flatDim D m), (w j - w' j) ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hpl := boxMarginalNegLog_midpoint_le hlt (flatDim D m)
      (Φ := fun (w : Fin (flatDim D m) → ℝ) (u : Fin (flatDim D' r) → ℝ) ↦
        W (fun idx ↦ Fin.append u w (e.symm idx)))
      (y := y) (y' := y') (ym := fun i ↦ (y i + y' i) / 2)
      (hΦc y) (hΦc y') (hΦc (fun i ↦ (y i + y' i) / 2))
      ((κ / 8) * ∑ i : Fin (flatDim D' r), (y i - y' i) ^ 2) hjoint_le
    dsimp only [outerBlockMarginalNegLog, boxFreeEnergy, boxMarginalNegLog]
      at hpl ⊢
    linarith
  refine ⟨hmarg_c, hmarg_sc, ?_⟩
  -- Cross-layer mixed difference of `outerBlockMarginalNegLog` via `MFS3`
  intro i j hji hir y hy u u' hu hu' v v' hv hv'
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  let u_seg : ℝ → Fin (D' i) → ℝ := fun s q ↦ (1 - s) * u q + s * u' q
  let v_seg : ℝ → Fin (D' j) → ℝ := fun t q ↦ (1 - t) * v q + t * v' q
  have hu_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q, u_seg s q ∈ Set.Icc a b := fun s hs q ↦
    ⟨by nlinarith [hs.1, hs.2, (hu q).1, (hu' q).1],
     by nlinarith [hs.1, hs.2, (hu q).2, (hu' q).2]⟩
  have hv_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q, v_seg t q ∈ Set.Icc a b := fun t ht q ↦
    ⟨by nlinarith [ht.1, ht.2, (hv q).1, (hv' q).1],
     by nlinarith [ht.1, ht.2, (hv q).2, (hv' q).2]⟩
  have hu_dist : ∀ s s' : ℝ,
      Real.sqrt (∑ q : Fin (D' i), (u_seg s' q - u_seg s q) ^ 2) =
        |s' - s| * Real.sqrt (∑ q : Fin (D' i), (u' q - u q) ^ 2) := fun s s' ↦ by
    have heq : (∑ q : Fin (D' i), (u_seg s' q - u_seg s q) ^ 2) =
        (s' - s) ^ 2 * ∑ q : Fin (D' i), (u' q - u q) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [u_seg]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hv_dist : ∀ t t' : ℝ,
      Real.sqrt (∑ q : Fin (D' j), (v_seg t' q - v_seg t q) ^ 2) =
        |t' - t| * Real.sqrt (∑ q : Fin (D' j), (v' q - v q) ^ 2) := fun t t' ↦ by
    have heq : (∑ q : Fin (D' j), (v_seg t' q - v_seg t q) ^ 2) =
        (t' - t) ^ 2 * ∑ q : Fin (D' j), (v' q - v q) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [v_seg]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  let y_st : ℝ → ℝ → Fin (flatDim D' r) → ℝ :=
    fun s t ↦ flatLayerSet D' r i (flatLayerSet D' r j y (v_seg t)) (u_seg s)
  let Φ : ℝ → ℝ → (Fin (flatDim D m) → ℝ) → ℝ :=
    fun s t w ↦ W (fun idx ↦ Fin.append (y_st s t) w (e.symm idx))
  have hy_st_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ idx, y_st s t idx ∈ Set.Icc a b := fun s hs t ht ↦
    flatLayerSet_mem_box_eclf r i
      (flatLayerSet_mem_box_eclf r j hy (hv_box t ht)) (hu_box s hs)
  have hΦ_c : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t) :=
    fun s _ t _ ↦ hjoint_c.comp ((continuous_const (y := y_st s t)).prodMk continuous_id)
  have hΦ_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ w₁ w₂ : Fin (flatDim D m) → ℝ,
        (∀ q, w₁ q ∈ Set.Icc a b) → (∀ q, w₂ q ∈ Set.Icc a b) →
        Φ s t (fun q ↦ (w₁ q + w₂ q) / 2) ≤
          (Φ s t w₁ + Φ s t w₂) / 2 - (κ / 8) * ∑ q : Fin (flatDim D m), (w₁ q - w₂ q) ^ 2 := by
    intro s hs t ht w₁ w₂ hw₁ hw₂
    have h1 := hWsc (fun idx ↦ Fin.append (y_st s t) w₁ (e.symm idx))
      (fun idx ↦ Fin.append (y_st s t) w₂ (e.symm idx))
      (fun idx ↦ append_mem_box (hy_st_box s hs t ht) hw₁ (e.symm idx))
      (fun idx ↦ append_mem_box (hy_st_box s hs t ht) hw₂ (e.symm idx))
    rw [hmid_split, hsum_sq_split] at h1
    have hysame : (fun q ↦ (y_st s t q + y_st s t q) / 2) = y_st s t := by
      funext q; ring
    have hy0 : ∑ q : Fin (flatDim D' r), (y_st s t q - y_st s t q) ^ 2 = 0 := by simp
    rw [hysame, hy0, zero_add] at h1
    exact h1
  let du := Real.sqrt (∑ q : Fin (D' i), (u' q - u q) ^ 2)
  let dv := Real.sqrt (∑ q : Fin (D' j), (v' q - v q) ^ 2)
  let ℓ₁ := (ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ i * du
  let ℓ₂ := (ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ j * dv
  let m_dir := ℓ₀ * γ ^ (i - j - 1) * du * dv
  have hℓ₁_nn : 0 ≤ ℓ₁ :=
    mul_nonneg (mul_nonneg (div_nonneg hℓ (Real.sqrt_nonneg _)) (pow_nonneg hγ0 i))
      (Real.sqrt_nonneg _)
  have hℓ₂_nn : 0 ≤ ℓ₂ :=
    mul_nonneg (mul_nonneg (div_nonneg hℓ (Real.sqrt_nonneg _)) (pow_nonneg hγ0 j))
      (Real.sqrt_nonneg _)
  obtain ⟨hsingle_blk, _⟩ := expLayerCross_block_mixed_le hℓ hγ0 hγ1 hX
  have hΦ_1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ w₁ w₂ : Fin (flatDim D m) → ℝ,
        (∀ q, w₁ q ∈ Set.Icc a b) → (∀ q, w₂ q ∈ Set.Icc a b) →
        |(Φ s' t w₁ - Φ s t w₁) - (Φ s' t w₂ - Φ s t w₂)| ≤
          ℓ₁ * |s' - s| * Real.sqrt (∑ q : Fin (flatDim D m), (w₁ q - w₂ q) ^ 2) := by
    intro s hs s' hs' t ht w₁ w₂ hw₁ hw₂
    have hb := hsingle_blk i hir (flatLayerSet D' r j y (v_seg t))
      (flatLayerSet_mem_box_eclf r j hy (hv_box t ht))
      (u_seg s) (u_seg s') (hu_box s hs) (hu_box s' hs') w₂ w₁ hw₂ hw₁
    dsimp only [Φ, y_st]
    rw [hu_dist] at hb
    refine hb.trans_eq ?_
    dsimp only [ℓ₁, du]; ring
  have hΦ_2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      ∀ w₁ w₂ : Fin (flatDim D m) → ℝ,
        (∀ q, w₁ q ∈ Set.Icc a b) → (∀ q, w₂ q ∈ Set.Icc a b) →
        |(Φ s t' w₁ - Φ s t w₁) - (Φ s t' w₂ - Φ s t w₂)| ≤
          ℓ₂ * |t' - t| * Real.sqrt (∑ q : Fin (flatDim D m), (w₁ q - w₂ q) ^ 2) := by
    intro s hs t ht t' ht' w₁ w₂ hw₁ hw₂
    have hcomm_t : ∀ τ : ℝ, y_st s τ =
        flatLayerSet D' r j (flatLayerSet D' r i y (u_seg s)) (v_seg τ) :=
      fun τ ↦ flatLayerSet_comm_eclf D' r i j (ne_of_gt hji) y (u_seg s) (v_seg τ)
    have hb := hsingle_blk j (hji.le.trans hir) (flatLayerSet D' r i y (u_seg s))
      (flatLayerSet_mem_box_eclf r i hy (hu_box s hs))
      (v_seg t) (v_seg t') (hv_box t ht) (hv_box t' ht') w₂ w₁ hw₂ hw₁
    dsimp only [Φ]
    rw [hcomm_t t', hcomm_t t]
    rw [hv_dist] at hb
    refine hb.trans_eq ?_
    dsimp only [ℓ₂, dv]; ring
  have hsplit_in_r := flatRangeSplit_inner_set_eclf D m
  have hΦ_3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ w : Fin (flatDim D m) → ℝ, (∀ q, w q ∈ Set.Icc a b) →
      |(Φ s' 1 w - Φ s 1 w) - (Φ s' 0 w - Φ s 0 w)| ≤ m_dir * |s' - s| := by
    intro s hs s' hs' w hw
    let z_base : Fin (flatDim D (m + 1 + r)) → ℝ :=
      fun idx ↦ Fin.append y w (e.symm idx)
    have hz_box : ∀ idx, z_base idx ∈ Set.Icc a b :=
      fun idx ↦ append_mem_box hy hw (e.symm idx)
    have hst_eq : ∀ (τ₁ τ₂ : ℝ),
        (fun idx ↦ Fin.append (y_st τ₁ τ₂) w (e.symm idx)) =
        flatLayerSet D (m + 1 + r) (m + 1 + i)
          (flatLayerSet D (m + 1 + r) (m + 1 + j) z_base (v_seg τ₂)) (u_seg τ₁) := by
      intro τ₁ τ₂
      dsimp only [y_st, z_base, e]
      rw [hsplit_in_r r i hir _ w _, hsplit_in_r r j (hji.le.trans hir) _ w _]
    dsimp only [Φ]
    rw [hst_eq s' 1, hst_eq s 1, hst_eq s' 0, hst_eq s 0]
    have hbd := hX (m + 1 + i) (m + 1 + j) (by omega) (by omega) z_base hz_box
      (u_seg s) (u_seg s') (hu_box s hs) (hu_box s' hs')
      (v_seg 0) (v_seg 1) (hv_box 0 ⟨le_rfl, zero_le_one⟩) (hv_box 1 ⟨zero_le_one, le_rfl⟩)
    have hexp : (m + 1 + i) - (m + 1 + j) - 1 = i - j - 1 := by omega
    rw [hexp, hu_dist, hv_dist, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 0), sub_zero, one_mul]
      at hbd
    refine hbd.trans_eq ?_
    dsimp only [m_dir, du, dv]; ring
  have hmfs := boxFreeEnergy_abs_mixed_difference_le (m := m_dir) hlt hκ hℓ₁_nn hℓ₂_nn
    hΦ_c hΦ_sc hΦ_1 hΦ_2 hΦ_3
  have hu1 : u_seg 1 = u' := by funext q; dsimp only [u_seg]; ring
  have hu0 : u_seg 0 = u := by funext q; dsimp only [u_seg]; ring
  have hv1 : v_seg 1 = v' := by funext q; dsimp only [v_seg]; ring
  have hv0 : v_seg 0 = v := by funext q; dsimp only [v_seg]; ring
  have hF11 : boxFreeEnergy (flatDim D m) a b (Φ 1 1) =
      outerBlockMarginalNegLog D a b m r W (flatLayerSet D' r i (flatLayerSet D' r j y v') u') := by
    dsimp only [outerBlockMarginalNegLog, Φ, y_st, e]; rw [hu1, hv1]
  have hF01 : boxFreeEnergy (flatDim D m) a b (Φ 0 1) =
      outerBlockMarginalNegLog D a b m r W (flatLayerSet D' r i (flatLayerSet D' r j y v') u) := by
    dsimp only [outerBlockMarginalNegLog, Φ, y_st, e]; rw [hu0, hv1]
  have hF10 : boxFreeEnergy (flatDim D m) a b (Φ 1 0) =
      outerBlockMarginalNegLog D a b m r W (flatLayerSet D' r i (flatLayerSet D' r j y v) u') := by
    dsimp only [outerBlockMarginalNegLog, Φ, y_st, e]; rw [hu1, hv0]
  have hF00 : boxFreeEnergy (flatDim D m) a b (Φ 0 0) =
      outerBlockMarginalNegLog D a b m r W (flatLayerSet D' r i (flatLayerSet D' r j y v) u) := by
    dsimp only [outerBlockMarginalNegLog, Φ, y_st, e]; rw [hu0, hv0]
  rw [hF11, hF01, hF10, hF00] at hmfs
  refine hmfs.trans ?_
  have hpow_le : γ ^ (i + j) ≤ γ ^ (i - j - 1) * γ := by
    have hexp : i + j = (i - j - 1) + 1 + 2 * j := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hγ0 _) hγ0)
      (pow_le_one₀ hγ0 hγ1.le)
  have hprod_eq : ℓ₁ * ℓ₂ / κ =
      (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * γ ^ (i + j) * du * dv := by
    have hmul_rt : (ℓ₀ / Real.sqrt (1 - γ ^ 2)) * (ℓ₀ / Real.sqrt (1 - γ ^ 2)) =
        ℓ₀ ^ 2 / (1 - γ ^ 2) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt h1m_pos.le, ← sq]
    dsimp only [ℓ₁, ℓ₂]
    calc ((ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ i * du) *
          ((ℓ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ j * dv) / κ
        = ((ℓ₀ / Real.sqrt (1 - γ ^ 2)) * (ℓ₀ / Real.sqrt (1 - γ ^ 2))) *
            (γ ^ i * γ ^ j) * du * dv / κ := by ring
      _ = (ℓ₀ ^ 2 / (1 - γ ^ 2)) * γ ^ (i + j) * du * dv / κ := by
            rw [hmul_rt, ← pow_add]
      _ = (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * γ ^ (i + j) * du * dv := by
            field_simp [h1m_pos.ne', hκ.ne']
  rw [hprod_eq]
  have hduv_nn : 0 ≤ (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * du * dv :=
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg ℓ₀) (mul_pos h1m_pos hκ).le)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hstep_le : (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * γ ^ (i + j) * du * dv ≤
      (ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)) * γ ^ (i - j - 1) * du * dv := by
    have hm := mul_le_mul_of_nonneg_left hpow_le hduv_nn
    linarith [show (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * du * dv * (γ ^ (i - j - 1) * γ) =
      (ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)) * γ ^ (i - j - 1) * du * dv by ring,
      show (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * du * dv * γ ^ (i + j) =
      (ℓ₀ ^ 2 / ((1 - γ ^ 2) * κ)) * γ ^ (i + j) * du * dv by ring]
  dsimp only [m_dir]
  linarith


/-! ## Section 2 (ECLF2): Stiff-Regime Non-Markovian Super-Shell Variance Contraction, Geometric
    Exterior Fading, and Integrated Fine-Slice Rung Step -/

private lemma continuous_outerBlockMarginal_eclf {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    (m r : ℕ) {W : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ} (hWc : Continuous W) :
    Continuous (outerBlockMarginalNegLog D a b m r W) := by
  let D' : ℕ → ℕ := fun q ↦ D (m + 1 + q)
  let e := flatRangeSplitEquiv D m r
  have hjoint_c : Continuous fun p : (Fin (flatDim D' r) → ℝ) × (Fin (flatDim D m) → ℝ) ↦
      W (fun idx ↦ Fin.append p.1 p.2 (e.symm idx)) :=
    hWc.comp ((continuous_precomp_equiv_eclf e).comp
      (continuous_append_pair (flatDim D' r) (flatDim D m)))
  have hE := continuous_fibreFreeEnergy (a := a) (b := b) hlt
    (A := fun y w ↦ W (fun idx ↦ Fin.append y w (e.symm idx))) (E₀ := fun _ ↦ 0)
    hjoint_c continuous_const
  simp only [add_zero] at hE; exact hE

private lemma continuous_param_boxProbExpect_eclf {α : Type*} [PseudoMetricSpace α]
    {a b : ℝ} (hlt : a < b) (D_x : ℕ)
    {W g : α → (Fin D_x → ℝ) → ℝ}
    (hW : Continuous fun p : α × (Fin D_x → ℝ) ↦ W p.1 p.2)
    (hg : Continuous fun p : α × (Fin D_x → ℝ) ↦ g p.1 p.2) :
    Continuous fun y : α ↦ boxProbExpect D_x a b (W y) (g y) := by
  have hjd : Continuous fun p : α × (Fin D_x → ℝ) ↦ Real.exp (-W p.1 p.2) :=
    Real.continuous_exp.comp hW.neg
  have hn := continuous_boxIterIntegral_parameter D_x a b
    (F := fun y x ↦ g y x * Real.exp (-W y x)) (hg.mul hjd)
  have hd := continuous_boxIterIntegral_parameter D_x a b
    (F := fun y x ↦ Real.exp (-W y x)) hjd
  exact hn.div hd (fun y ↦ (boxPartition_pos hlt
    (hW.comp ((continuous_const (y := y)).prodMk continuous_id))).ne')

private lemma midConvexOn_cast_eclf {a b κ : ℝ} {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {W : (Fin d₂ → ℝ) → ℝ} (hW : MidConvexOn d₂ a b W κ) :
    MidConvexOn d₁ a b (fun z ↦ W (fun idx ↦ z (Fin.cast hd.symm idx))) κ := by
  subst hd; exact hW

/-- **`ECLF2` (`boxProbExpect_param_total_variance`).**
    Parameter-dependent two-box tower identity and Law of Total Variance: for any jointly
    continuous density `W` and observable `g` on `[a, b]^{D_y + D_x}` (`a < b`), integrating out
    `x ∈ [a, b]^{D_x}` into `W_y y = boxFreeEnergy D_x a b (fun x ↦ W (Fin.append y x))` and
    `f_y y = boxProbExpect D_x a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x))`
    preserves `boxProbExpect` and decomposes the joint variance into the marginal mean conditional
    variance plus the variance of `f_y`. -/
theorem boxProbExpect_param_total_variance {a b : ℝ} (hlt : a < b) (D_y D_x : ℕ)
    {W g : (Fin (D_y + D_x) → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g) :
    let W_y : (Fin D_y → ℝ) → ℝ :=
      fun y ↦ boxFreeEnergy D_x a b (fun x ↦ W (Fin.append y x))
    let f_y : (Fin D_y → ℝ) → ℝ :=
      fun y ↦ boxProbExpect D_x a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x))
    boxProbExpect D_y a b W_y f_y = boxProbExpect (D_y + D_x) a b W g ∧
    boxProbExpect (D_y + D_x) a b W (fun z ↦ g z ^ 2) -
        (boxProbExpect (D_y + D_x) a b W g) ^ 2 =
      boxProbExpect D_y a b W_y
          (fun y ↦ boxProbExpect D_x a b (fun x ↦ W (Fin.append y x))
              (fun x ↦ g (Fin.append y x) ^ 2) - (f_y y) ^ 2) +
        (boxProbExpect D_y a b W_y (fun y ↦ (f_y y) ^ 2) -
          (boxProbExpect D_y a b W_y f_y) ^ 2) := by
  intro W_y f_y
  have happ_c := continuous_append_pair D_y D_x
  have hW_p : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦ W (Fin.append p.1 p.2) :=
    hW.comp happ_c
  have hWy_c : Continuous W_y := by
    have hE := continuous_fibreFreeEnergy (a := a) (b := b) hlt
      (A := fun y x ↦ W (Fin.append y x)) (E₀ := fun _ ↦ 0) hW_p continuous_const
    simp only [add_zero] at hE; exact hE
  have hWx_c : ∀ y : Fin D_y → ℝ, Continuous fun x : Fin D_x → ℝ ↦ W (Fin.append y x) :=
    fun y ↦ hW_p.comp ((continuous_const (y := y)).prodMk continuous_id)
  have htower_gen : ∀ {ψ : (Fin (D_y + D_x) → ℝ) → ℝ}, Continuous ψ →
      boxProbExpect D_y a b W_y
          (fun y ↦ boxProbExpect D_x a b (fun x ↦ W (Fin.append y x))
            (fun x ↦ ψ (Fin.append y x))) =
        boxProbExpect (D_y + D_x) a b W ψ := by
    intro ψ hψ
    have hψ_p : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦ ψ (Fin.append p.1 p.2) :=
      hψ.comp happ_c
    have hden_eq : boxIterIntegral D_y a b (fun y ↦ Real.exp (-W_y y)) =
        boxIterIntegral (D_y + D_x) a b (fun z ↦ Real.exp (-W z)) := by
      conv_rhs => rw [boxIterIntegral_append_split hlt.le D_y D_x
        (f := fun z ↦ Real.exp (-W z)) (Real.continuous_exp.comp hW.neg)]
      refine congrArg (boxIterIntegral D_y a b) (funext fun y ↦ ?_)
      exact exp_neg_boxFreeEnergy hlt (hWx_c y)
    have hnum_eq : boxIterIntegral D_y a b
        (fun y ↦ boxProbExpect D_x a b (fun x ↦ W (Fin.append y x))
          (fun x ↦ ψ (Fin.append y x)) * Real.exp (-W_y y)) =
        boxIterIntegral (D_y + D_x) a b (fun z ↦ ψ z * Real.exp (-W z)) := by
      conv_rhs => rw [boxIterIntegral_append_split hlt.le D_y D_x
        (f := fun z ↦ ψ z * Real.exp (-W z)) (hψ.mul (Real.continuous_exp.comp hW.neg))]
      refine congrArg (boxIterIntegral D_y a b) (funext fun y ↦ ?_)
      rw [exp_neg_boxFreeEnergy hlt (hWx_c y)]
      unfold boxProbExpect
      exact div_mul_cancel₀ _ (boxPartition_pos hlt (hWx_c y)).ne'
    unfold boxProbExpect
    exact congrArg₂ (· / ·) hnum_eq hden_eq
  have ht1 : boxProbExpect D_y a b W_y f_y = boxProbExpect (D_y + D_x) a b W g :=
    htower_gen hg
  have ht2 : boxProbExpect D_y a b W_y
      (fun y ↦ boxProbExpect D_x a b (fun x ↦ W (Fin.append y x))
        (fun x ↦ g (Fin.append y x) ^ 2)) =
      boxProbExpect (D_y + D_x) a b W (fun z ↦ g z ^ 2) :=
    htower_gen (hg.pow 2)
  have hfy_c : Continuous f_y := by
    have hjd : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        Real.exp (-W (Fin.append p.1 p.2)) := Real.continuous_exp.comp hW_p.neg
    have hjn : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        g (Fin.append p.1 p.2) * Real.exp (-W (Fin.append p.1 p.2)) := (hg.comp happ_c).mul hjd
    have hn := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ g (Fin.append y x) * Real.exp (-W (Fin.append y x))) hjn
    have hd := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ Real.exp (-W (Fin.append y x))) hjd
    exact hn.div hd (fun y ↦ (boxPartition_pos hlt (hWx_c y)).ne')
  have hfy2_c : Continuous fun y : Fin D_y → ℝ ↦
      boxProbExpect D_x a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x) ^ 2) := by
    have hjd : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        Real.exp (-W (Fin.append p.1 p.2)) := Real.continuous_exp.comp hW_p.neg
    have hjn : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        g (Fin.append p.1 p.2) ^ 2 * Real.exp (-W (Fin.append p.1 p.2)) :=
      ((hg.pow 2).comp happ_c).mul hjd
    have hn := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ g (Fin.append y x) ^ 2 * Real.exp (-W (Fin.append y x))) hjn
    have hd := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ Real.exp (-W (Fin.append y x))) hjd
    exact hn.div hd (fun y ↦ (boxPartition_pos hlt (hWx_c y)).ne')
  refine ⟨ht1, ?_⟩
  rw [boxProbExpect_sub (φ := fun y ↦ boxProbExpect D_x a b
        (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x) ^ 2))
      (ψ := fun y ↦ (f_y y) ^ 2) hWy_c hfy2_c (hfy_c.pow 2), ht2, ← ht1]
  ring

/-- **`ECLF2` (`twoBlock_nonMarkov_variance_step`).**
    Stiff-regime (`ℓ_adj / κ >> 1` admitted) non-Markovian variance-contraction step across a
    two-box split `(y, x)`: if `W` is `κ`-strongly midpoint-convex on `[a, b]^{D_y + D_x}`, has
    `(y, x)` cross-Lipschitz constant `ℓ_adj`, and `y ↦ g (Fin.append y x)` is uniformly
    `L_skip`-Lipschitz in `y` across `x ∈ [a, b]^{D_x}`, then the variance of
    `f_y y = boxProbExpect D_x a b (W(y, ·)) (g(y, ·))` under the `y`-marginal `W_y` satisfies
    `Var_y(f_y) ≤ (2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)) * Var_{y,x}(g) +
      2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)`. -/
theorem twoBlock_nonMarkov_variance_step
    {a b κ ℓ_adj L_skip Bg : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ_adj) (hLs : 0 ≤ L_skip) (D_y D_x : ℕ)
    {W g : (Fin (D_y + D_x) → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hW_sc : MidConvexOn (D_y + D_x) a b W κ)
    (hX : ∀ (y y' : Fin D_y → ℝ), (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ (x x' : Fin D_x → ℝ), (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(W (Fin.append y' x) - W (Fin.append y x)) -
          (W (Fin.append y' x') - W (Fin.append y x'))| ≤
        ℓ_adj * Real.sqrt (∑ j : Fin D_y, (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D_x, (x i - x' i) ^ 2))
    (hgb : ∀ z : Fin (D_y + D_x) → ℝ, (∀ idx, z idx ∈ Set.Icc a b) → |g z| ≤ Bg)
    (hg_y_lip : ∀ (y y' : Fin D_y → ℝ),
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ (x : Fin D_x → ℝ), (∀ i, x i ∈ Set.Icc a b) →
      |g (Fin.append y' x) - g (Fin.append y x)| ≤
        L_skip * Real.sqrt (∑ j : Fin D_y, (y' j - y j) ^ 2)) :
    let W_y : (Fin D_y → ℝ) → ℝ :=
      fun y ↦ boxFreeEnergy D_x a b (fun x ↦ W (Fin.append y x))
    let f_y : (Fin D_y → ℝ) → ℝ :=
      fun y ↦ boxProbExpect D_x a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x))
    boxProbExpect D_y a b W_y (fun y ↦ (f_y y) ^ 2) -
        (boxProbExpect D_y a b W_y f_y) ^ 2 ≤
      (2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)) *
        (boxProbExpect (D_y + D_x) a b W (fun z ↦ g z ^ 2) -
          (boxProbExpect (D_y + D_x) a b W g) ^ 2) +
      (2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)) := by
  intro W_y f_y
  have happ_c := continuous_append_pair D_y D_x
  have hW_p : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦ W (Fin.append p.1 p.2) :=
    hW.comp happ_c
  have hWx_c : ∀ y : Fin D_y → ℝ, Continuous fun x : Fin D_x → ℝ ↦ W (Fin.append y x) :=
    fun y ↦ hW_p.comp ((continuous_const (y := y)).prodMk continuous_id)
  have hgx_c : ∀ y : Fin D_y → ℝ, Continuous fun x : Fin D_x → ℝ ↦ g (Fin.append y x) :=
    fun y ↦ (hg.comp happ_c).comp ((continuous_const (y := y)).prodMk continuous_id)
  have hWy_c : Continuous W_y := by
    have hE := continuous_fibreFreeEnergy (a := a) (b := b) hlt
      (A := fun y x ↦ W (Fin.append y x)) (E₀ := fun _ ↦ 0) hW_p continuous_const
    simp only [add_zero] at hE; exact hE
  have hWy_sc : MidConvexOn D_y a b W_y κ := by
    intro y y' hy hy'
    have hjoint_le : ∀ x x' : Fin D_x → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        W (Fin.append (fun j ↦ (y j + y' j) / 2) (fun i ↦ (x i + x' i) / 2)) +
          (κ / 8) * ∑ j : Fin D_y, (y j - y' j) ^ 2 ≤
        (W (Fin.append y x) + W (Fin.append y' x')) / 2 := by
      intro x x' hx hx'
      have h1 := hW_sc (Fin.append y x) (Fin.append y' x')
        (append_mem_box hy hx) (append_mem_box hy' hx')
      rw [append_midpoint, sum_sq_append] at h1
      have hxnn : 0 ≤ (κ / 8) * ∑ i : Fin D_x, (x i - x' i) ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hpl := boxMarginalNegLog_midpoint_le hlt D_x
      (Φ := fun (x : Fin D_x → ℝ) (u : Fin D_y → ℝ) ↦ W (Fin.append u x))
      (y := y) (y' := y') (ym := fun j ↦ (y j + y' j) / 2)
      (hWx_c y) (hWx_c y') (hWx_c (fun j ↦ (y j + y' j) / 2))
      ((κ / 8) * ∑ j : Fin D_y, (y j - y' j) ^ 2) hjoint_le
    dsimp only [W_y, boxFreeEnergy, boxMarginalNegLog] at hpl ⊢
    linarith
  have hWx_sc : ∀ y : Fin D_y → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ∀ x x' : Fin D_x → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      W (Fin.append y (fun i ↦ (x i + x' i) / 2)) + 0 ≤
        ((W (Fin.append y x) + 0) + (W (Fin.append y x') + 0)) / 2 -
          (κ / 8) * ∑ i : Fin D_x, (x i - x' i) ^ 2 := by
    intro y hy x x' hx hx'
    have h1 := hW_sc (Fin.append y x) (Fin.append y x')
      (append_mem_box hy hx) (append_mem_box hy hx')
    rw [append_midpoint, sum_sq_append] at h1
    have hysame : (fun j ↦ (y j + y j) / 2) = y := by funext j; ring
    have hy0 : ∑ j : Fin D_y, (y j - y j) ^ 2 = 0 := by simp
    rw [hysame, hy0, zero_add] at h1
    linarith
  have hfy_c : Continuous f_y := by
    have hjd : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        Real.exp (-W (Fin.append p.1 p.2)) := Real.continuous_exp.comp hW_p.neg
    have hjn : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        g (Fin.append p.1 p.2) * Real.exp (-W (Fin.append p.1 p.2)) := (hg.comp happ_c).mul hjd
    have hn := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ g (Fin.append y x) * Real.exp (-W (Fin.append y x))) hjn
    have hd := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ Real.exp (-W (Fin.append y x))) hjd
    exact hn.div hd (fun y ↦ (boxPartition_pos hlt (hWx_c y)).ne')
  have hfy2_c : Continuous fun y : Fin D_y → ℝ ↦
      boxProbExpect D_x a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x) ^ 2) := by
    have hjd : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        Real.exp (-W (Fin.append p.1 p.2)) := Real.continuous_exp.comp hW_p.neg
    have hjn : Continuous fun p : (Fin D_y → ℝ) × (Fin D_x → ℝ) ↦
        g (Fin.append p.1 p.2) ^ 2 * Real.exp (-W (Fin.append p.1 p.2)) :=
      ((hg.pow 2).comp happ_c).mul hjd
    have hn := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ g (Fin.append y x) ^ 2 * Real.exp (-W (Fin.append y x))) hjn
    have hd := continuous_boxIterIntegral_parameter D_x a b
      (F := fun y x ↦ Real.exp (-W (Fin.append y x))) hjd
    exact hn.div hd (fun y ↦ (boxPartition_pos hlt (hWx_c y)).ne')
  let cvar : (Fin D_y → ℝ) → ℝ := fun y ↦
    boxProbExpect D_x a b (fun x ↦ W (Fin.append y x)) (fun x ↦ g (Fin.append y x) ^ 2) -
      (f_y y) ^ 2
  have hcvar_c : Continuous cvar := hfy2_c.sub (hfy_c.pow 2)
  have hcvar_nn : ∀ y : Fin D_y → ℝ, 0 ≤ cvar y := fun y ↦ by
    let m := f_y y
    have hcc : Continuous fun x : Fin D_x → ℝ ↦ (g (Fin.append y x) - m) ^ 2 :=
      ((hgx_c y).sub continuous_const).pow 2
    have hnn := boxProbExpect_nonneg hlt (hWx_c y) hcc (fun x _ ↦ sq_nonneg _)
    rw [boxProbExpect_centered_sq hlt (hWx_c y) (hgx_c y) m rfl] at hnn
    exact hnn
  let Γ : (Fin D_y → ℝ) → ℝ := fun y ↦ (2 * ℓ_adj ^ 2 / κ) * cvar y + 2 * L_skip ^ 2
  have hΓ_c : Continuous Γ := (continuous_const.mul hcvar_c).add continuous_const
  have hΓ_nn : ∀ y : Fin D_y → ℝ, 0 ≤ Γ y := fun y ↦
    add_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hκ.le) (hcvar_nn y))
      (mul_nonneg zero_le_two (sq_nonneg _))
  have hfy_bd : ∀ y : Fin D_y → ℝ, (∀ j, y j ∈ Set.Icc a b) → |f_y y| ≤ Bg := fun y hy ↦ by
    rw [abs_le]
    constructor
    · have h := boxProbExpect_mono hlt (hWx_c y) continuous_const (hgx_c y)
        (fun x hx ↦ (abs_le.mp (hgb (Fin.append y x) (append_mem_box hy hx))).1)
      rwa [boxProbExpect_const hlt (hWx_c y)] at h
    · have h := boxProbExpect_mono hlt (hWx_c y) (hgx_c y) continuous_const
        (fun x hx ↦ (abs_le.mp (hgb (Fin.append y x) (append_mem_box hy hx))).2)
      rwa [boxProbExpect_const hlt (hWx_c y)] at h
  have hloc : ∀ y y' : Fin D_y → ℝ,
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      |f_y y - f_y y'| ≤ Real.sqrt (Γ y) * Real.sqrt (∑ j : Fin D_y, (y j - y' j) ^ 2) +
        condMeanSlopeConst D_y a b κ ℓ_adj Bg * ∑ j : Fin D_y, (y j - y' j) ^ 2 := by
    intro y y' hy hy'
    -- Split `f_y y - f_y y'` into density shift at fixed integrand `g(y, ·)` + integrand shift
    let mid_val := boxProbExpect D_x a b (fun x ↦ W (Fin.append y' x))
      (fun x ↦ g (Fin.append y x))
    have htri : |f_y y - f_y y'| ≤ |f_y y - mid_val| + |mid_val - f_y y'| := by
      have heq : f_y y - f_y y' = (f_y y - mid_val) + (mid_val - f_y y') := by ring
      rw [heq]; exact abs_add_le _ _
    have hcms := condMean_local_slope (D := D_x) (D' := D_y) (a := a) (b := b) (κ := κ)
      (ℓ := ℓ_adj) (Bu := Bg) (A := fun u x ↦ W (Fin.append u x)) (E₀ := fun _ ↦ 0)
      (u := fun x ↦ g (Fin.append y x)) hlt hκ hℓ
      (fun u ↦ (hWx_c u).add continuous_const) (hgx_c y) hWx_sc
      (fun u u' hu hu' x x' hx hx' ↦ by
        simpa only [add_zero] using hX u u' hu hu' x x' hx hx')
      (fun x hx ↦ hgb (Fin.append y x) (append_mem_box hy hx)) y y' hy hy'
    simp only [add_zero] at hcms
    have hdiff_g : |mid_val - f_y y'| ≤
        L_skip * Real.sqrt (∑ j : Fin D_y, (y j - y' j) ^ 2) := by
      have hsub : mid_val - f_y y' = boxProbExpect D_x a b (fun x ↦ W (Fin.append y' x))
          (fun x ↦ g (Fin.append y x) - g (Fin.append y' x)) :=
        (boxProbExpect_sub (hWx_c y') (hgx_c y) (hgx_c y')).symm
      rw [hsub, abs_le]
      constructor
      · have h := boxProbExpect_mono hlt (hWx_c y')
          (φ := fun _ ↦ -(L_skip * Real.sqrt (∑ j : Fin D_y, (y j - y' j) ^ 2)))
          (ψ := fun x ↦ g (Fin.append y x) - g (Fin.append y' x))
          continuous_const ((hgx_c y).sub (hgx_c y'))
          (fun x hx ↦ (abs_le.mp (hg_y_lip y' y hy' hy x hx)).1)
        rwa [boxProbExpect_const hlt (hWx_c y')] at h
      · have h := boxProbExpect_mono hlt (hWx_c y')
          (φ := fun x ↦ g (Fin.append y x) - g (Fin.append y' x))
          (ψ := fun _ ↦ L_skip * Real.sqrt (∑ j : Fin D_y, (y j - y' j) ^ 2))
          ((hgx_c y).sub (hgx_c y')) continuous_const
          (fun x hx ↦ (abs_le.mp (hg_y_lip y' y hy' hy x hx)).2)
        rwa [boxProbExpect_const hlt (hWx_c y')] at h
    have ha_nn : 0 ≤ Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) := Real.sqrt_nonneg _
    have hsum_rt : Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) + L_skip ≤ Real.sqrt (Γ y) := by
      have h1 : (Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) + L_skip) ^ 2 ≤ Γ y := by
        have hsq_a : Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) ^ 2 = ℓ_adj ^ 2 / κ * cvar y :=
          Real.sq_sqrt (mul_nonneg (div_nonneg (sq_nonneg _) hκ.le) (hcvar_nn y))
        dsimp only [Γ]
        have hdiff : 2 * (ℓ_adj ^ 2 / κ * cvar y) + 2 * L_skip ^ 2 -
            (Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) + L_skip) ^ 2 =
            (Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) - L_skip) ^ 2 := by
          nlinarith [hsq_a]
        have hrew : (2 * ℓ_adj ^ 2 / κ) * cvar y = 2 * (ℓ_adj ^ 2 / κ * cvar y) := by ring
        rw [hrew]; nlinarith [sq_nonneg (Real.sqrt (ℓ_adj ^ 2 / κ * cvar y) - L_skip)]
      have hrt := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (add_nonneg ha_nn hLs)] at hrt
    have hmul_rt := mul_le_mul_of_nonneg_right hsum_rt
      (Real.sqrt_nonneg (∑ j : Fin D_y, (y j - y' j) ^ 2))
    dsimp only [mid_val, cvar, f_y] at htri hcms hdiff_g hmul_rt ⊢
    linarith
  have hpoinc := boxProbExpect_variance_le_of_local_lipschitz
    (M := condMeanSlopeConst D_y a b κ ℓ_adj Bg) (BF := Bg)
    (V := W_y) (F := f_y) (Γ := Γ)
    hlt hκ hWy_c hfy_c hΓ_c hΓ_nn hWy_sc hloc hfy_bd
  have hEΓ : boxProbExpect D_y a b W_y Γ =
      (2 * ℓ_adj ^ 2 / κ) * boxProbExpect D_y a b W_y cvar + 2 * L_skip ^ 2 := by
    dsimp only [Γ]
    rw [boxProbExpect_add (φ := fun y ↦ (2 * ℓ_adj ^ 2 / κ) * cvar y)
        (ψ := fun _ ↦ 2 * L_skip ^ 2) hWy_c (continuous_const.mul hcvar_c) continuous_const,
      boxProbExpect_const_mul (φ := cvar) hWy_c hcvar_c (2 * ℓ_adj ^ 2 / κ),
      boxProbExpect_const hlt hWy_c]
  rw [hEΓ] at hpoinc
  have htot := (boxProbExpect_param_total_variance hlt D_y D_x hW hg).2
  set Vf := boxProbExpect D_y a b W_y (fun y ↦ (f_y y) ^ 2) -
    (boxProbExpect D_y a b W_y f_y) ^ 2
  set Wm := boxProbExpect D_y a b W_y cvar
  set Vg := boxProbExpect (D_y + D_x) a b W (fun z ↦ g z ^ 2) -
    (boxProbExpect (D_y + D_x) a b W g) ^ 2
  change Vg = Wm + Vf at htot
  change Vf ≤ ((2 * ℓ_adj ^ 2 / κ) * Wm + 2 * L_skip ^ 2) / κ at hpoinc
  have hden_pos : 0 < 2 * ℓ_adj ^ 2 + κ ^ 2 := by positivity
  have hκ2_pos : 0 < κ ^ 2 := pow_pos hκ 2
  have h1 : Vf * κ ^ 2 ≤ 2 * ℓ_adj ^ 2 * (Vg - Vf) + 2 * κ * L_skip ^ 2 := by
    have hm := (le_div_iff₀ hκ).mp hpoinc
    have hm2 := mul_le_mul_of_nonneg_right hm hκ.le
    have hrhs : ((2 * ℓ_adj ^ 2 / κ) * Wm + 2 * L_skip ^ 2) * κ =
        2 * ℓ_adj ^ 2 * Wm + 2 * κ * L_skip ^ 2 := by
      field_simp [hκ.ne']
    rw [mul_assoc, ← sq, hrhs] at hm2
    have hmul_tot : 2 * ℓ_adj ^ 2 * Wm = 2 * ℓ_adj ^ 2 * (Vg - Vf) := by
      rw [htot]; ring
    linarith [hmul_tot, hm2]
  have h2 : Vf * (2 * ℓ_adj ^ 2 + κ ^ 2) ≤ 2 * ℓ_adj ^ 2 * Vg + 2 * κ * L_skip ^ 2 := by
    linarith
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden_pos]
  linarith

private lemma bernoulli_inv_pow_le_eclf {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ n : ℕ, (1 + (n : ℝ) * (1 - r)) * r ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_inv_pow_le_eclf hr0 hr1 n
      have h1 : ((1 + (n : ℝ) * (1 - r)) * r ^ n) * r ≤ 1 * r :=
        mul_le_mul_of_nonneg_right ih hr0
      have h2 : (1 - r) * r ^ (n + 1) ≤ (1 - r) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) (by linarith)
      push_cast
      rw [pow_succ] at h2 ⊢
      linarith

private def expLayerUnifRatio (R_ratio γ : ℝ) : ℝ :=
  let R := max 0 R_ratio
  R + R ^ 2 / (1 - γ ^ 2)

private def expLayerMacroK (R_cur γ : ℝ) : ℕ :=
  let R := max 0 R_cur
  let R1 := R + R ^ 2 / (1 - γ ^ 2)
  let A_adj := R1 / (1 - γ ^ 2)
  let C_Q := A_adj / Real.sqrt (1 - γ ^ 2)
  Nat.ceil (16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2)) + 2

private def expLayerMacroL (R_cur γ : ℝ) : ℕ :=
  let R := max 0 R_cur
  let R1 := R + R ^ 2 / (1 - γ ^ 2)
  let A_adj := R1 / (1 - γ ^ 2)
  let B_skip := (1 + R / (1 - γ ^ 2)) / Real.sqrt (1 - γ ^ 2)
  let C_g := (1 + Real.sqrt 2 * A_adj) * B_skip
  Nat.ceil (4 * C_g / (1 - γ)) + 1

/-- Explicit positive algebraic macro-block shell count `K₀ * L₀`, depending solely on the
    scale-free stiffness ratio `R_ratio = ℓ₀ / κ` and the cross-layer decay base `γ`. -/
def expLayerMacroStep (R_ratio γ : ℝ) : ℕ :=
  let R_u := expLayerUnifRatio R_ratio γ
  expLayerMacroK R_u γ * expLayerMacroL R_u γ

/-- **`ECLF2` (`expLayerMacroStep_pos`).**
    `expLayerMacroStep R_ratio γ` is strictly positive for all real parameters `R_ratio` and `γ`. -/
theorem expLayerMacroStep_pos (R_ratio γ : ℝ) : 0 < expLayerMacroStep R_ratio γ := by
  unfold expLayerMacroStep expLayerMacroK expLayerMacroL
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private lemma outerBlockMarginal_twoStep_eq_eclf
    {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b) (m₁ m₂ r : ℕ)
    {W g : (Fin (flatDim D ((m₁ + 1 + m₂) + 1 + r)) → ℝ) → ℝ}
    (hW : Continuous W) (hg : Continuous g) :
    let D₁ : ℕ → ℕ := fun q ↦ D (m₁ + 1 + q)
    let hm_ass : m₁ + 1 + (m₂ + 1 + r) = (m₁ + 1 + m₂) + 1 + r := by omega
    let hD_ass : (fun q ↦ D₁ (m₂ + 1 + q)) = (fun q ↦ D ((m₁ + 1 + m₂) + 1 + q)) := by
      funext q; dsimp only [D₁]; congr 1; omega
    let W_low : (Fin (flatDim D (m₁ + 1 + (m₂ + 1 + r))) → ℝ) → ℝ :=
      fun z ↦ W (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))
    let g_low : (Fin (flatDim D (m₁ + 1 + (m₂ + 1 + r))) → ℝ) → ℝ :=
      fun z ↦ g (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))
    let e_full := flatRangeSplitEquiv D (m₁ + 1 + m₂) r
    let e_mid := flatRangeSplitEquiv D₁ m₂ r
    let e_low := flatRangeSplitEquiv D m₁ (m₂ + 1 + r)
    (∀ y : Fin (flatDim (fun q ↦ D ((m₁ + 1 + m₂) + 1 + q)) r) → ℝ,
      outerBlockMarginalNegLog D₁ a b m₂ r
          (outerBlockMarginalNegLog D a b m₁ (m₂ + 1 + r) W_low)
          (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) =
        outerBlockMarginalNegLog D a b (m₁ + 1 + m₂) r W y) ∧
    (∀ y : Fin (flatDim (fun q ↦ D ((m₁ + 1 + m₂) + 1 + q)) r) → ℝ,
      boxProbExpect (flatDim D₁ m₂) a b
          (fun x ↦ outerBlockMarginalNegLog D a b m₁ (m₂ + 1 + r) W_low
            (fun idx ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
              (e_mid.symm idx)))
          (fun x ↦ boxProbExpect (flatDim D m₁) a b
            (fun w ↦ W_low (fun idx ↦ Fin.append
              (fun j ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
                (e_mid.symm j)) w (e_low.symm idx)))
            (fun w ↦ g_low (fun idx ↦ Fin.append
              (fun j ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
                (e_mid.symm j)) w (e_low.symm idx)))) =
        boxProbExpect (flatDim D (m₁ + 1 + m₂)) a b
          (fun xw ↦ W (fun idx ↦ Fin.append y xw (e_full.symm idx)))
          (fun xw ↦ g (fun idx ↦ Fin.append y xw (e_full.symm idx)))) := by
  intro D₁ hm_ass hD_ass W_low g_low e_full e_mid e_low
  let e_out : Fin (flatDim D₁ m₂ + flatDim D m₁) ≃ Fin (flatDim D (m₁ + 1 + m₂)) :=
    flatRangeSplitEquiv D m₁ m₂
  have hassoc_vec : ∀ (y : Fin (flatDim (fun q ↦ D ((m₁ + 1 + m₂) + 1 + q)) r) → ℝ)
      (x : Fin (flatDim D₁ m₂) → ℝ) (w : Fin (flatDim D m₁) → ℝ),
      (fun idx : Fin (flatDim D ((m₁ + 1 + m₂) + 1 + r)) ↦
          Fin.append (fun j ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
            (e_mid.symm j)) w
            (e_low.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))) =
        (fun idx ↦ Fin.append y (fun k ↦ Fin.append x w (e_out.symm k)) (e_full.symm idx)) := by
    intro y x w
    funext idx
    let Dy := flatDim (fun q ↦ D ((m₁ + 1 + m₂) + 1 + q)) r
    let Dy' := flatDim (fun q ↦ D₁ (m₂ + 1 + q)) r
    have hDy_eq : Dy' = Dy := by dsimp only [Dy', Dy]; rw [hD_ass]
    let Dx := flatDim D₁ m₂
    let Dw := flatDim D m₁
    have hidx_lt : idx.val < (Dy + Dx) + Dw := by
      have h1 : flatDim D ((m₁ + 1 + m₂) + 1 + r) = Dy + (Dx + Dw) := by
        dsimp only [Dy, Dx, Dw, D₁]
        rw [← flatDim_range_split_eq_eclf D (m₁ + 1 + m₂) r,
          ← flatDim_range_split_eq_eclf D m₁ m₂]
      linarith [idx.isLt]
    by_cases h1 : idx.val < Dy
    · have hl1 : e_low.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx) =
          Fin.castAdd Dw (e_mid (Fin.castAdd Dx ⟨idx.val, by omega⟩)) := by
        ext; simp [e_low, e_mid, flatRangeSplitEquiv, finCongr_symm, finCongr_apply]
      have hr1 : e_full.symm idx = Fin.castAdd (flatDim D (m₁ + 1 + m₂)) ⟨idx.val, h1⟩ := by
        ext; simp [e_full, flatRangeSplitEquiv, finCongr_symm]
      rw [hl1, hr1, Fin.append_left, e_mid.symm_apply_apply, Fin.append_left, Fin.append_left]
      rfl
    · have h1_ge : Dy ≤ idx.val := Nat.le_of_not_lt h1
      by_cases h2 : idx.val < Dy + Dx
      · have hx_lt : idx.val - Dy < Dx := by omega
        have hl2 : e_low.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx) =
            Fin.castAdd Dw (e_mid (Fin.natAdd Dy' ⟨idx.val - Dy, hx_lt⟩)) := by
          ext
          simp only [e_low, e_mid, flatRangeSplitEquiv, finCongr_symm, finCongr_apply,
            Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          omega
        have hr2 : e_full.symm idx = Fin.natAdd Dy
            (e_out (Fin.castAdd Dw ⟨idx.val - Dy, hx_lt⟩)) := by
          ext
          simp only [e_full, e_out, flatRangeSplitEquiv, finCongr_symm, finCongr_apply,
            Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          omega
        rw [hl2, hr2, Fin.append_left, e_mid.symm_apply_apply, Fin.append_right,
          Fin.append_right, e_out.symm_apply_apply, Fin.append_left]
      · have h2_ge : Dy + Dx ≤ idx.val := Nat.le_of_not_lt h2
        have hw_lt : idx.val - (Dy + Dx) < Dw := by omega
        have hl3 : e_low.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx) =
            Fin.natAdd (flatDim D₁ (m₂ + 1 + r)) ⟨idx.val - (Dy + Dx), hw_lt⟩ := by
          have hdim_mid : flatDim D₁ (m₂ + 1 + r) = Dy + Dx := by
            have hsp := (flatDim_range_split_eq_eclf D₁ m₂ r).symm
            rwa [hD_ass] at hsp
          ext
          simp only [e_low, flatRangeSplitEquiv, finCongr_symm, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd, hdim_mid]
          omega
        have hr3 : e_full.symm idx = Fin.natAdd Dy
            (e_out (Fin.natAdd Dx ⟨idx.val - (Dy + Dx), hw_lt⟩)) := by
          ext
          simp only [e_full, e_out, flatRangeSplitEquiv, finCongr_symm, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd]
          omega
        rw [hl3, hr3, Fin.append_right, Fin.append_right, e_out.symm_apply_apply,
          Fin.append_right]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · have hW_out_c : Continuous fun xw : Fin (flatDim D (m₁ + 1 + m₂)) → ℝ ↦
        W (fun idx ↦ Fin.append y xw (e_full.symm idx)) :=
      hW.comp ((continuous_pi fun idx ↦ continuous_apply (e_full.symm idx)).comp
        ((continuous_append_pair _ _).comp ((continuous_const (y := y)).prodMk continuous_id)))
    have hreidx := boxFreeEnergy_reindex hlt.le e_out hW_out_c
    unfold outerBlockMarginalNegLog
    rw [← hreidx]
    unfold boxFreeEnergy
    congr 1; congr 1
    have hW_sum_c : Continuous fun z : Fin (flatDim D₁ m₂ + flatDim D m₁) → ℝ ↦
        Real.exp (-W (fun idx ↦ Fin.append y (fun k ↦ z (e_out.symm k)) (e_full.symm idx))) :=
      Real.continuous_exp.comp (hW_out_c.comp
        (continuous_pi fun k ↦ continuous_apply (e_out.symm k))).neg
    rw [boxIterIntegral_append_split hlt.le (flatDim D₁ m₂) (flatDim D m₁) hW_sum_c]
    refine congrArg (boxIterIntegral (flatDim D₁ m₂) a b) (funext fun x ↦ ?_)
    have hWx_c : Continuous fun w : Fin (flatDim D m₁) → ℝ ↦
        W_low (fun idx ↦ Fin.append (fun j ↦ Fin.append
          (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x (e_mid.symm j)) w (e_low.symm idx)) := by
      dsimp only [W_low]
      simp_rw [hassoc_vec y x]
      exact hW_out_c.comp ((continuous_pi fun k ↦ continuous_apply (e_out.symm k)).comp
        ((continuous_append_pair _ _).comp ((continuous_const (y := x)).prodMk continuous_id)))
    rw [neg_neg, Real.exp_log (boxPartition_pos hlt hWx_c)]
    refine congrArg (boxIterIntegral (flatDim D m₁) a b) (funext fun w ↦ ?_)
    dsimp only [W_low]; rw [hassoc_vec y x w]
  · have hW_out_c : Continuous fun xw : Fin (flatDim D (m₁ + 1 + m₂)) → ℝ ↦
        W (fun idx ↦ Fin.append y xw (e_full.symm idx)) :=
      hW.comp ((continuous_pi fun idx ↦ continuous_apply (e_full.symm idx)).comp
        ((continuous_append_pair _ _).comp ((continuous_const (y := y)).prodMk continuous_id)))
    have hg_out_c : Continuous fun xw : Fin (flatDim D (m₁ + 1 + m₂)) → ℝ ↦
        g (fun idx ↦ Fin.append y xw (e_full.symm idx)) :=
      hg.comp ((continuous_pi fun idx ↦ continuous_apply (e_full.symm idx)).comp
        ((continuous_append_pair _ _).comp ((continuous_const (y := y)).prodMk continuous_id)))
    have hreidx := boxProbExpect_reindex hlt.le e_out hW_out_c hg_out_c
    rw [← hreidx]
    have hW_sum_c : Continuous fun z : Fin (flatDim D₁ m₂ + flatDim D m₁) → ℝ ↦
        W (fun idx ↦ Fin.append y (fun k ↦ z (e_out.symm k)) (e_full.symm idx)) :=
      hW_out_c.comp (continuous_pi fun k ↦ continuous_apply (e_out.symm k))
    have hg_sum_c : Continuous fun z : Fin (flatDim D₁ m₂ + flatDim D m₁) → ℝ ↦
        g (fun idx ↦ Fin.append y (fun k ↦ z (e_out.symm k)) (e_full.symm idx)) :=
      hg_out_c.comp (continuous_pi fun k ↦ continuous_apply (e_out.symm k))
    have htow := (boxProbExpect_param_total_variance hlt (flatDim D₁ m₂) (flatDim D m₁)
      hW_sum_c hg_sum_c).1
    rw [← htow]
    have hWeq : (fun x : Fin (flatDim D₁ m₂) → ℝ ↦
        outerBlockMarginalNegLog D a b m₁ (m₂ + 1 + r) W_low
          (fun idx ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
            (e_mid.symm idx))) =
        (fun x ↦ boxFreeEnergy (flatDim D m₁) a b fun w ↦
          W (fun idx ↦ Fin.append y (fun k ↦ Fin.append x w (e_out.symm k))
            (e_full.symm idx))) := by
      funext x; unfold outerBlockMarginalNegLog
      refine congrArg (boxFreeEnergy (flatDim D m₁) a b) (funext fun w ↦ ?_)
      dsimp only [W_low]
      exact congrArg W (hassoc_vec y x w)
    have hgeq : (fun x : Fin (flatDim D₁ m₂) → ℝ ↦
        boxProbExpect (flatDim D m₁) a b
          (fun w ↦ W_low (fun idx ↦ Fin.append
            (fun j ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
              (e_mid.symm j)) w (e_low.symm idx)))
          (fun w ↦ g_low (fun idx ↦ Fin.append
            (fun j ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_ass]) k)) x
              (e_mid.symm j)) w (e_low.symm idx)))) =
        (fun x ↦ boxProbExpect (flatDim D m₁) a b
          (fun w ↦ W (fun idx ↦ Fin.append y (fun k ↦ Fin.append x w (e_out.symm k))
            (e_full.symm idx)))
          (fun w ↦ g (fun idx ↦ Fin.append y (fun k ↦ Fin.append x w (e_out.symm k))
            (e_full.symm idx)))) := by
      funext x
      dsimp only [W_low, g_low]
      simp_rw [hassoc_vec y x]
    rw [hWeq, hgeq]

private lemma boxProbExpect_two_density_two_obs_le_eclf
    {a b κ Δ_W L_w Δ_h : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hΔW : 0 ≤ Δ_W) (hLw : 0 ≤ L_w) (D_w : ℕ)
    {W₀ W₁ h₀ h₁ : (Fin D_w → ℝ) → ℝ}
    (hW₀_c : Continuous W₀) (hW₁_c : Continuous W₁)
    (hh₀_c : Continuous h₀) (hh₁_c : Continuous h₁)
    (hW₀_sc : MidConvexOn D_w a b W₀ κ) (hW₁_sc : MidConvexOn D_w a b W₁ κ)
    (hW_diff_lip : ∀ w w' : Fin D_w → ℝ,
      (∀ j, w j ∈ Set.Icc a b) → (∀ j, w' j ∈ Set.Icc a b) →
      |(W₁ w - W₀ w) - (W₁ w' - W₀ w')| ≤
        Δ_W * Real.sqrt (∑ j : Fin D_w, (w j - w' j) ^ 2))
    (hh₀_lip : ∀ w w' : Fin D_w → ℝ,
      (∀ j, w j ∈ Set.Icc a b) → (∀ j, w' j ∈ Set.Icc a b) →
      |h₀ w - h₀ w'| ≤ L_w * Real.sqrt (∑ j : Fin D_w, (w j - w' j) ^ 2))
    (hh_diff : ∀ w : Fin D_w → ℝ, (∀ j, w j ∈ Set.Icc a b) → |h₁ w - h₀ w| ≤ Δ_h) :
    |boxProbExpect D_w a b W₁ h₁ - boxProbExpect D_w a b W₀ h₀| ≤
      Δ_h + L_w * Δ_W / κ := by
  have htri : |boxProbExpect D_w a b W₁ h₁ - boxProbExpect D_w a b W₀ h₀| ≤
      |boxProbExpect D_w a b W₁ h₁ - boxProbExpect D_w a b W₁ h₀| +
        |boxProbExpect D_w a b W₁ h₀ - boxProbExpect D_w a b W₀ h₀| := by
    have heq : boxProbExpect D_w a b W₁ h₁ - boxProbExpect D_w a b W₀ h₀ =
        (boxProbExpect D_w a b W₁ h₁ - boxProbExpect D_w a b W₁ h₀) +
          (boxProbExpect D_w a b W₁ h₀ - boxProbExpect D_w a b W₀ h₀) := by ring
    rw [heq]; exact abs_add_le _ _
  have h1 : |boxProbExpect D_w a b W₁ h₁ - boxProbExpect D_w a b W₁ h₀| ≤ Δ_h := by
    rw [← boxProbExpect_sub hW₁_c hh₁_c hh₀_c, abs_le]
    constructor
    · have hm := boxProbExpect_mono hlt hW₁_c continuous_const (hh₁_c.sub hh₀_c)
        (fun w hw ↦ (abs_le.mp (hh_diff w hw)).1)
      rwa [boxProbExpect_const hlt hW₁_c] at hm
    · have hm := boxProbExpect_mono hlt hW₁_c (hh₁_c.sub hh₀_c) continuous_const
        (fun w hw ↦ (abs_le.mp (hh_diff w hw)).2)
      rwa [boxProbExpect_const hlt hW₁_c] at hm
  let W_fam : ℝ → (Fin D_w → ℝ) → ℝ := fun s w ↦ (1 - s) * W₀ w + s * W₁ w
  have h2_raw := boxProbExpect_mean_response_le_of_family (D := D_w) (a := a) (b := b)
    (κ := κ) (L_g := L_w) (ℓ := Δ_W) hlt hκ hLw hΔW
    (W := W_fam) (g := h₀)
    (fun s _ ↦ (continuous_const.mul hW₀_c).add (continuous_const.mul hW₁_c)) hh₀_c
    (fun s hs ↦ midConvexOn_convexCombo hW₀_sc hW₁_sc hs.1 hs.2)
    hh₀_lip
    (fun s _ s' _ w w' hw hw' ↦ by
      have heq : (W_fam s' w - W_fam s w) - (W_fam s' w' - W_fam s w') =
          (s' - s) * ((W₁ w - W₀ w) - (W₁ w' - W₀ w')) := by
        dsimp only [W_fam]; ring
      rw [heq, abs_mul]
      have hm := mul_le_mul_of_nonneg_left (hW_diff_lip w w' hw hw') (abs_nonneg (s' - s))
      linarith [show |s' - s| * (Δ_W * Real.sqrt (∑ j : Fin D_w, (w j - w' j) ^ 2)) =
        Δ_W * |s' - s| * Real.sqrt (∑ j : Fin D_w, (w j - w' j) ^ 2) by ring])
  have hW1_eq : W_fam 1 = W₁ := by funext w; dsimp only [W_fam]; ring
  have hW0_eq : W_fam 0 = W₀ := by funext w; dsimp only [W_fam]; ring
  rw [hW1_eq, hW0_eq] at h2_raw
  linarith

private lemma expLayerCross_cast_eclf {D : ℕ → ℕ} {a b ℓ₀ γ : ℝ} {N₁ N₂ : ℕ}
    (hN : N₁ = N₂) {W : (Fin (flatDim D N₂) → ℝ) → ℝ}
    (hX : ExpLayerCrossLipOn D a b ℓ₀ γ N₂ W) :
    ExpLayerCrossLipOn D a b ℓ₀ γ N₁
      (fun z ↦ W (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hN.symm) idx))) := by
  subst hN; exact hX

private lemma expLayerForce_cast_eclf {D : ℕ → ℕ} {a b Λ₀ γ : ℝ} {N₁ N₂ : ℕ}
    (hN : N₁ = N₂) {h : (Fin (flatDim D N₂) → ℝ) → ℝ}
    (hF : ExpLayerForceLipOn D a b Λ₀ γ N₂ h) :
    ExpLayerForceLipOn D a b Λ₀ γ N₁
      (fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hN.symm) idx))) := by
  subst hN; exact hF

private lemma var_outerBlockMarginal_cast_eclf
    {D : ℕ → ℕ} {a b C_bd : ℝ} {M m₁ m₂ r₁ r₂ : ℕ}
    (hm : m₁ = m₂) (hr : r₁ = r₂)
    (h1 : m₁ + 1 + r₁ = M) (h2 : m₂ + 1 + r₂ = M)
    {W₀ h₀ : (Fin (flatDim D M) → ℝ) → ℝ}
    (hV :
      let Wc : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
        fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) h1.symm) idx))
      let hc : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
        fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) h1.symm) idx))
      let e := flatRangeSplitEquiv D m₁ r₁
      let W_m := outerBlockMarginalNegLog D a b m₁ r₁ Wc
      let f_m := fun z_in : Fin (flatDim (fun q ↦ D (m₁ + 1 + q)) r₁) → ℝ ↦
        boxProbExpect (flatDim D m₁) a b
          (fun w ↦ Wc (fun idx ↦ Fin.append z_in w (e.symm idx)))
          (fun w ↦ hc (fun idx ↦ Fin.append z_in w (e.symm idx)))
      boxProbExpect (flatDim (fun q ↦ D (m₁ + 1 + q)) r₁) a b W_m (fun z ↦ (f_m z) ^ 2) -
        (boxProbExpect (flatDim (fun q ↦ D (m₁ + 1 + q)) r₁) a b W_m f_m) ^ 2 ≤ C_bd) :
    let Wc : (Fin (flatDim D (m₂ + 1 + r₂)) → ℝ) → ℝ :=
      fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) h2.symm) idx))
    let hc : (Fin (flatDim D (m₂ + 1 + r₂)) → ℝ) → ℝ :=
      fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) h2.symm) idx))
    let e := flatRangeSplitEquiv D m₂ r₂
    let W_m := outerBlockMarginalNegLog D a b m₂ r₂ Wc
    let f_m := fun z_in : Fin (flatDim (fun q ↦ D (m₂ + 1 + q)) r₂) → ℝ ↦
      boxProbExpect (flatDim D m₂) a b
        (fun w ↦ Wc (fun idx ↦ Fin.append z_in w (e.symm idx)))
        (fun w ↦ hc (fun idx ↦ Fin.append z_in w (e.symm idx)))
    boxProbExpect (flatDim (fun q ↦ D (m₂ + 1 + q)) r₂) a b W_m (fun z ↦ (f_m z) ^ 2) -
      (boxProbExpect (flatDim (fun q ↦ D (m₂ + 1 + q)) r₂) a b W_m f_m) ^ 2 ≤ C_bd := by
  subst hm; subst hr; exact hV

private lemma expLayerForce_condExpect_cast_eclf
    {D : ℕ → ℕ} {a b Λ γ : ℝ} {M m₁ m₂ r₁ r₂ : ℕ}
    (hm : m₁ = m₂) (hr : r₁ = r₂)
    (h1 : m₁ + 1 + r₁ = M) (h2 : m₂ + 1 + r₂ = M)
    {W h : (Fin (flatDim D M) → ℝ) → ℝ}
    (hF : ExpLayerForceLipOn (fun p ↦ D (m₁ + 1 + p)) a b Λ γ r₁
      (fun y ↦ boxProbExpect (flatDim D m₁) a b
        (fun w ↦ W (fun idx ↦ Fin.append y w
          ((flatRangeSplitEquiv D m₁ r₁).symm (Fin.cast (congrArg (flatDim D) h1.symm) idx))))
        (fun w ↦ h (fun idx ↦ Fin.append y w
          ((flatRangeSplitEquiv D m₁ r₁).symm (Fin.cast (congrArg (flatDim D) h1.symm) idx)))))) :
    ExpLayerForceLipOn (fun p ↦ D (m₂ + 1 + p)) a b Λ γ r₂
      (fun y ↦ boxProbExpect (flatDim D m₂) a b
        (fun w ↦ W (fun idx ↦ Fin.append y w
          ((flatRangeSplitEquiv D m₂ r₂).symm (Fin.cast (congrArg (flatDim D) h2.symm) idx))))
        (fun w ↦ h (fun idx ↦ Fin.append y w
          ((flatRangeSplitEquiv D m₂ r₂).symm
            (Fin.cast (congrArg (flatDim D) h2.symm) idx))))) := by
  subst hm; subst hr; exact hF

private lemma superShell_skip_lip_eclf
    {D : ℕ → ℕ} {a b κ ℓ_cur Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ_cur)
    (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {L₀ m_lo m_mid r_nx : ℕ} (hm_mid_L0 : m_mid + 1 = L₀)
    {Wc_prev hc_prev : (Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))) → ℝ) → ℝ}
    (hWc_p : Continuous Wc_prev) (hhc_p : Continuous hc_prev)
    (hWsc_p : MidConvexOn (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))) a b Wc_prev κ)
    (hXc_p : ExpLayerCrossLipOn D a b ℓ_cur γ (m_lo + 1 + (m_mid + 1 + r_nx)) Wc_prev)
    (hFc_p : ExpLayerForceLipOn D a b Λ₀ γ (m_lo + 1 + (m_mid + 1 + r_nx)) hc_prev) :
    let D₁ := fun q ↦ D (m_lo + 1 + q)
    let e_mid := flatRangeSplitEquiv D₁ m_mid r_nx
    let e_lo := flatRangeSplitEquiv D m_lo (m_mid + 1 + r_nx)
    let L_w := Λ₀ / Real.sqrt (1 - γ ^ 2)
    let L_skip := (1 + ℓ_cur / ((1 - γ ^ 2) * κ)) * L_w * γ ^ L₀
    let f_sum : (Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) → ℝ) → ℝ :=
      fun z ↦ boxProbExpect (flatDim D m_lo) a b
        (fun w ↦ Wc_prev (fun idx ↦ Fin.append (fun j ↦ z (e_mid.symm j)) w (e_lo.symm idx)))
        (fun w ↦ hc_prev (fun idx ↦ Fin.append (fun j ↦ z (e_mid.symm j)) w (e_lo.symm idx)))
    ∀ (y y' : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) → ℝ),
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ (x : Fin (flatDim D₁ m_mid) → ℝ), (∀ i, x i ∈ Set.Icc a b) →
      |f_sum (Fin.append y' x) - f_sum (Fin.append y x)| ≤
        L_skip * Real.sqrt (∑ j : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx),
          (y' j - y j) ^ 2) := by
  intro D₁ e_mid e_lo L_w L_skip f_sum y y' hy hy' x hx
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hLw_nn : 0 ≤ L_w := div_nonneg hΛ (Real.sqrt_nonneg _)
  obtain ⟨_, hblk_lo⟩ := expLayerCross_block_mixed_le hℓ hγ0 hγ1 hXc_p
  let z_y : Fin (flatDim D₁ (m_mid + 1 + r_nx)) → ℝ :=
    fun idx ↦ Fin.append y x (e_mid.symm idx)
  let z_y' : Fin (flatDim D₁ (m_mid + 1 + r_nx)) → ℝ :=
    fun idx ↦ Fin.append y' x (e_mid.symm idx)
  have hzy_box : ∀ idx, z_y idx ∈ Set.Icc a b :=
    fun idx ↦ append_mem_box hy hx (e_mid.symm idx)
  have hzy'_box : ∀ idx, z_y' idx ∈ Set.Icc a b :=
    fun idx ↦ append_mem_box hy' hx (e_mid.symm idx)
  have hzy_agree : ∀ q < m_mid + 1,
      flatLayerProj D₁ (m_mid + 1 + r_nx) q z_y =
        flatLayerProj D₁ (m_mid + 1 + r_nx) q z_y' := fun q hq ↦ by
    have hle : q ≤ m_mid := by omega
    rw [(flatRangeSplit_proj_eclf D₁ m_mid r_nx y x).2 q hle,
      (flatRangeSplit_proj_eclf D₁ m_mid r_nx y' x).2 q hle]
  have hzy_dist : Real.sqrt (∑ idx : Fin (flatDim D₁ (m_mid + 1 + r_nx)),
      (z_y' idx - z_y idx) ^ 2) =
      Real.sqrt (∑ j : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx),
        (y' j - y j) ^ 2) := by
    congr 1
    rw [e_mid.symm.sum_comp (fun k ↦ (Fin.append y' x k - Fin.append y x k) ^ 2),
      sum_sq_append]
    have hx0 : ∑ i : Fin (flatDim D₁ m_mid), (x i - x i) ^ 2 = 0 := by simp
    rw [hx0, add_zero]
  let dy_norm := Real.sqrt (∑ j : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx),
    (y' j - y j) ^ 2)
  have htwo := boxProbExpect_two_density_two_obs_le_eclf
    (a := a) (b := b) (κ := κ)
    (Δ_W := (ℓ_cur / (1 - γ ^ 2)) * γ ^ L₀ * dy_norm)
    (L_w := L_w)
    (Δ_h := L_w * γ ^ L₀ * dy_norm)
    hlt hκ
    (mul_nonneg (mul_nonneg (div_nonneg hℓ h1m_pos.le) (pow_nonneg hγ0 L₀))
      (Real.sqrt_nonneg _))
    hLw_nn (flatDim D m_lo)
    (W₀ := fun w ↦ Wc_prev (fun idx ↦ Fin.append z_y w (e_lo.symm idx)))
    (W₁ := fun w ↦ Wc_prev (fun idx ↦ Fin.append z_y' w (e_lo.symm idx)))
    (h₀ := fun w ↦ hc_prev (fun idx ↦ Fin.append z_y w (e_lo.symm idx)))
    (h₁ := fun w ↦ hc_prev (fun idx ↦ Fin.append z_y' w (e_lo.symm idx)))
    (hWc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := z_y)).prodMk continuous_id))))
    (hWc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := z_y')).prodMk continuous_id))))
    (hhc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := z_y)).prodMk continuous_id))))
    (hhc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := z_y')).prodMk continuous_id))))
    (fun w₁ w₂ hw₁ hw₂ ↦ by
      have h1 := hWsc_p (fun idx ↦ Fin.append z_y w₁ (e_lo.symm idx))
        (fun idx ↦ Fin.append z_y w₂ (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy_box hw₁ (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy_box hw₂ (e_lo.symm idx))
      have hmid_eq : (fun idx ↦ (Fin.append z_y w₁ (e_lo.symm idx) +
          Fin.append z_y w₂ (e_lo.symm idx)) / 2) =
          (fun idx ↦ Fin.append z_y (fun j ↦ (w₁ j + w₂ j) / 2) (e_lo.symm idx)) := by
        funext idx
        have hm := congrFun (append_midpoint z_y z_y w₁ w₂) (e_lo.symm idx)
        have hzs : (fun q ↦ (z_y q + z_y q) / 2) = z_y := by funext q; ring
        rw [hzs] at hm; exact hm
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))),
          (Fin.append z_y w₁ (e_lo.symm idx) -
            Fin.append z_y w₂ (e_lo.symm idx)) ^ 2) =
          ∑ j : Fin (flatDim D m_lo), (w₁ j - w₂ j) ^ 2 := by
        rw [e_lo.symm.sum_comp (fun k ↦
          (Fin.append z_y w₁ k - Fin.append z_y w₂ k) ^ 2), sum_sq_append]
        have hz0 : ∑ q : Fin (flatDim D₁ (m_mid + 1 + r_nx)),
            (z_y q - z_y q) ^ 2 = 0 := by simp
        rw [hz0, zero_add]
      rw [hmid_eq, hsq] at h1; exact h1)
    (fun w₁ w₂ hw₁ hw₂ ↦ by
      have h1 := hWsc_p (fun idx ↦ Fin.append z_y' w₁ (e_lo.symm idx))
        (fun idx ↦ Fin.append z_y' w₂ (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy'_box hw₁ (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy'_box hw₂ (e_lo.symm idx))
      have hmid_eq : (fun idx ↦ (Fin.append z_y' w₁ (e_lo.symm idx) +
          Fin.append z_y' w₂ (e_lo.symm idx)) / 2) =
          (fun idx ↦ Fin.append z_y' (fun j ↦ (w₁ j + w₂ j) / 2) (e_lo.symm idx)) := by
        funext idx
        have hm := congrFun (append_midpoint z_y' z_y' w₁ w₂) (e_lo.symm idx)
        have hzs : (fun q ↦ (z_y' q + z_y' q) / 2) = z_y' := by funext q; ring
        rw [hzs] at hm; exact hm
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))),
          (Fin.append z_y' w₁ (e_lo.symm idx) -
            Fin.append z_y' w₂ (e_lo.symm idx)) ^ 2) =
          ∑ j : Fin (flatDim D m_lo), (w₁ j - w₂ j) ^ 2 := by
        rw [e_lo.symm.sum_comp (fun k ↦
          (Fin.append z_y' w₁ k - Fin.append z_y' w₂ k) ^ 2), sum_sq_append]
        have hz0 : ∑ q : Fin (flatDim D₁ (m_mid + 1 + r_nx)),
            (z_y' q - z_y' q) ^ 2 = 0 := by simp
        rw [hz0, zero_add]
      rw [hmid_eq, hsq] at h1; exact h1)
    (fun w w' hw hw' ↦ by
      have hb := hblk_lo (m_mid + 1) m_lo le_rfl (Nat.le_add_right _ _)
        z_y z_y' hzy_box hzy'_box hzy_agree w' w hw' hw
        (fun j hj1 hj2 ↦ absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl m_lo))
      have hexpL : γ ^ ((m_mid + 1) + (m_lo - m_lo)) = γ ^ L₀ := by
        rw [Nat.sub_self, Nat.add_zero, hm_mid_L0]
      rw [hexpL, hzy_dist] at hb
      exact hb)
    (fun w w' hw hw' ↦ by
      have hfl := expLayerForce_block_lip_le hΛ hγ0 hγ1 (m₁ := 0) hFc_p
        (z := fun idx ↦ Fin.append z_y w' (e_lo.symm idx))
        (z' := fun idx ↦ Fin.append z_y w (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy_box hw' (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy_box hw (e_lo.symm idx))
        (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
      rw [pow_zero, mul_one] at hfl
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))),
          (Fin.append z_y w (e_lo.symm idx) -
            Fin.append z_y w' (e_lo.symm idx)) ^ 2) =
          ∑ j : Fin (flatDim D m_lo), (w j - w' j) ^ 2 := by
        rw [e_lo.symm.sum_comp (fun k ↦
          (Fin.append z_y w k - Fin.append z_y w' k) ^ 2), sum_sq_append]
        have hz0 : ∑ q : Fin (flatDim D₁ (m_mid + 1 + r_nx)),
            (z_y q - z_y q) ^ 2 = 0 := by simp
        rw [hz0, zero_add]
      rw [hsq] at hfl; exact hfl)
    (fun w hw ↦ by
      have hfl := expLayerForce_block_lip_le hΛ hγ0 hγ1
        (m₁ := m_lo + 1 + (m_mid + 1)) hFc_p
        (z := fun idx ↦ Fin.append z_y w (e_lo.symm idx))
        (z' := fun idx ↦ Fin.append z_y' w (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy_box hw (e_lo.symm idx))
        (fun idx ↦ append_mem_box hzy'_box hw (e_lo.symm idx))
        (fun j hj ↦ by
          by_cases hj_lo : j ≤ m_lo
          · rw [(flatRangeSplit_proj_eclf D m_lo (m_mid + 1 + r_nx) z_y w).2 j hj_lo,
              (flatRangeSplit_proj_eclf D m_lo (m_mid + 1 + r_nx) z_y' w).2 j hj_lo]
          · have hj_gt : m_lo < j := Nat.lt_of_not_le hj_lo
            let q_in := j - (m_lo + 1)
            have hq_eq : j = m_lo + 1 + q_in := by omega
            have hq_lt : q_in < m_mid + 1 := by omega
            have hq_le : q_in ≤ m_mid + 1 + r_nx := by omega
            rw [hq_eq,
              (flatRangeSplit_proj_eclf D m_lo (m_mid + 1 + r_nx) z_y w).1 q_in hq_le,
              (flatRangeSplit_proj_eclf D m_lo (m_mid + 1 + r_nx) z_y' w).1 q_in hq_le]
            exact hzy_agree q_in hq_lt)
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))),
          (Fin.append z_y' w (e_lo.symm idx) -
            Fin.append z_y w (e_lo.symm idx)) ^ 2) = dy_norm ^ 2 := by
        rw [e_lo.symm.sum_comp (fun k ↦
          (Fin.append z_y' w k - Fin.append z_y w k) ^ 2), sum_sq_append]
        have hw0 : ∑ j : Fin (flatDim D m_lo), (w j - w j) ^ 2 = 0 := by simp
        rw [hw0, add_zero]
        dsimp only [dy_norm]; rw [← hzy_dist]
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      have hdy_nn : 0 ≤ dy_norm := Real.sqrt_nonneg _
      rw [hsq, Real.sqrt_sq hdy_nn] at hfl
      have hpow_le : γ ^ (m_lo + 1 + (m_mid + 1)) ≤ γ ^ L₀ :=
        pow_le_pow_of_le_one hγ0 hγ1.le (by omega)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hLw_nn) hdy_nn
      exact hfl.trans hm)
  dsimp only [f_sum]
  have hfin1 : (fun idx ↦ (Fin.append y' x :
      Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) → ℝ)
      (e_mid.symm idx)) = z_y' := rfl
  have hfin0 : (fun idx ↦ (Fin.append y x :
      Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) → ℝ)
      (e_mid.symm idx)) = z_y := rfl
  rw [hfin1, hfin0]
  refine htwo.trans_eq ?_
  dsimp only [L_skip, dy_norm]
  field_simp [hκ.ne', h1m_pos.ne']

private lemma superShell_var_decay_eclf
    {D : ℕ → ℕ} {a b κ ℓ_cur Λ₀ γ Bh : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ_cur)
    (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {K₀ L₀ : ℕ} (hK₀ : 2 ≤ K₀) (hL₀ : 1 ≤ L₀)
    {W₀ h₀ : (Fin (flatDim D (K₀ * L₀ - 1)) → ℝ) → ℝ}
    (hW₀_c : Continuous W₀) (hh₀_c : Continuous h₀)
    (hW₀_sc : MidConvexOn (flatDim D (K₀ * L₀ - 1)) a b W₀ κ)
    (hX₀ : ExpLayerCrossLipOn D a b ℓ_cur γ (K₀ * L₀ - 1) W₀)
    (hF₀ : ExpLayerForceLipOn D a b Λ₀ γ (K₀ * L₀ - 1) h₀)
    (hh₀_bd : ∀ u : Fin (flatDim D (K₀ * L₀ - 1)) → ℝ,
      (∀ idx, u idx ∈ Set.Icc a b) → |h₀ u| ≤ Bh) :
    let ℓ_eff := ℓ_cur + ℓ_cur ^ 2 * γ / ((1 - γ ^ 2) * κ)
    let ℓ_adj := ℓ_eff / (1 - γ ^ 2)
    let L_w := Λ₀ / Real.sqrt (1 - γ ^ 2)
    let L_skip := (1 + ℓ_cur / ((1 - γ ^ 2) * κ)) * L_w * γ ^ L₀
    let Q := 2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)
    ∀ (k : ℕ) (hk1_b : 1 ≤ k) (hkK_b : k < K₀),
      let m_k := k * L₀ - 1
      let r_k := (K₀ - k) * L₀ - 1
      let hm_eq : m_k + 1 + r_k = K₀ * L₀ - 1 := by
        have hk_pos : 0 < k * L₀ := Nat.mul_pos (by omega) (by omega)
        have hr_pos : 0 < (K₀ - k) * L₀ := Nat.mul_pos (by omega) (by omega)
        have hsum : k * L₀ + (K₀ - k) * L₀ = K₀ * L₀ := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hkK_b.le]
        dsimp only [m_k, r_k]; omega
      let W_cast : (Fin (flatDim D (m_k + 1 + r_k)) → ℝ) → ℝ :=
        fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq.symm) idx))
      let h_cast : (Fin (flatDim D (m_k + 1 + r_k)) → ℝ) → ℝ :=
        fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq.symm) idx))
      let e_k := flatRangeSplitEquiv D m_k r_k
      let W_k := outerBlockMarginalNegLog D a b m_k r_k W_cast
      let f_k := fun z_in : Fin (flatDim (fun q ↦ D (m_k + 1 + q)) r_k) → ℝ ↦
        boxProbExpect (flatDim D m_k) a b
          (fun w ↦ W_cast (fun idx ↦ Fin.append z_in w (e_k.symm idx)))
          (fun w ↦ h_cast (fun idx ↦ Fin.append z_in w (e_k.symm idx)))
      boxProbExpect (flatDim (fun q ↦ D (m_k + 1 + q)) r_k) a b W_k
          (fun z ↦ (f_k z) ^ 2) -
        (boxProbExpect (flatDim (fun q ↦ D (m_k + 1 + q)) r_k) a b W_k f_k) ^ 2 ≤
      Q ^ k * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ := by
  intro ℓ_eff ℓ_adj L_w L_skip Q
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hℓ_eff_nn : 0 ≤ ℓ_eff :=
    add_nonneg hℓ (div_nonneg (mul_nonneg (sq_nonneg _) hγ0) (mul_pos h1m_pos hκ).le)
  have hℓ_adj_nn : 0 ≤ ℓ_adj := div_nonneg hℓ_eff_nn h1m_pos.le
  have hLw_nn : 0 ≤ L_w := div_nonneg hΛ (Real.sqrt_nonneg _)
  have hLs_nn : 0 ≤ L_skip :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one
      (div_nonneg hℓ (mul_pos h1m_pos hκ).le)) hLw_nn) (pow_nonneg hγ0 L₀)
  have hQ_nn : 0 ≤ Q := div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity)
  -- Base variance `V_0 ≤ L_w ^ 2 / κ`
  have hh₀_lip : ∀ u u' : Fin (flatDim D (K₀ * L₀ - 1)) → ℝ,
      (∀ idx, u idx ∈ Set.Icc a b) → (∀ idx, u' idx ∈ Set.Icc a b) →
      |h₀ u - h₀ u'| ≤ L_w * Real.sqrt (∑ idx : Fin (flatDim D (K₀ * L₀ - 1)),
        (u idx - u' idx) ^ 2) := by
    intro u u' hu hu'
    have h1 := expLayerForce_block_lip_le hΛ hγ0 hγ1 (m₁ := 0) hF₀ hu' hu
      (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    rw [pow_zero, mul_one] at h1
    exact h1
  have hV₀ : boxProbExpect (flatDim D (K₀ * L₀ - 1)) a b W₀ (fun u ↦ h₀ u ^ 2) -
      (boxProbExpect (flatDim D (K₀ * L₀ - 1)) a b W₀ h₀) ^ 2 ≤ L_w ^ 2 / κ :=
    boxProbExpect_variance_le_of_midpoint_convex hlt hκ hLw_nn hW₀_c hh₀_c hW₀_sc hh₀_lip
  -- Helper transporting regularity across a propositional equality `N_eq : N₁ = K₀ * L₀ - 1`
  have hcast_reg : ∀ {N₁ : ℕ} (hN : N₁ = K₀ * L₀ - 1),
      let Wc : (Fin (flatDim D N₁) → ℝ) → ℝ :=
        fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hN.symm) idx))
      let hc : (Fin (flatDim D N₁) → ℝ) → ℝ :=
        fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hN.symm) idx))
      Continuous Wc ∧ Continuous hc ∧ MidConvexOn (flatDim D N₁) a b Wc κ ∧
        ExpLayerCrossLipOn D a b ℓ_cur γ N₁ Wc ∧ ExpLayerForceLipOn D a b Λ₀ γ N₁ hc ∧
        (∀ z, (∀ idx, z idx ∈ Set.Icc a b) → |hc z| ≤ Bh) ∧
        (boxProbExpect (flatDim D N₁) a b Wc (fun z ↦ hc z ^ 2) -
          (boxProbExpect (flatDim D N₁) a b Wc hc) ^ 2 ≤ L_w ^ 2 / κ) := by
    intro N₁ hN
    subst hN
    exact ⟨hW₀_c, hh₀_c, hW₀_sc, hX₀, hF₀, hh₀_bd, hV₀⟩
  intro k hk1
  induction k with
  | zero => omega
  | succ k' ih =>
      intro hk_lt
      by_cases hk0 : k' = 0
      · -- Base step `k = 1`
        subst hk0
        dsimp only [Nat.zero_add]
        let m₁ := 1 * L₀ - 1
        let r₁ := (K₀ - 1) * L₀ - 1
        have hm₁_eq : m₁ + 1 + r₁ = K₀ * L₀ - 1 := by
          have hr_pos : 0 < (K₀ - 1) * L₀ := Nat.mul_pos (by omega) (by omega)
          have hsum : 1 * L₀ + (K₀ - 1) * L₀ = K₀ * L₀ := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
          dsimp only [m₁, r₁]; omega
        obtain ⟨hWc, hhc, hWsc, hXc, hFc, hhbd, hVc⟩ := hcast_reg hm₁_eq
        let Wc : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
          fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm₁_eq.symm) idx))
        let hc : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
          fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm₁_eq.symm) idx))
        let e₁ := flatRangeSplitEquiv D m₁ r₁
        let D₁ := fun q ↦ D (m₁ + 1 + q)
        let W_sum : (Fin (flatDim D₁ r₁ + flatDim D m₁) → ℝ) → ℝ :=
          fun z ↦ Wc (fun idx ↦ z (e₁.symm idx))
        let h_sum : (Fin (flatDim D₁ r₁ + flatDim D m₁) → ℝ) → ℝ :=
          fun z ↦ hc (fun idx ↦ z (e₁.symm idx))
        have hWs_c : Continuous W_sum := hWc.comp (continuous_precomp_equiv_eclf e₁)
        have hhs_c : Continuous h_sum := hhc.comp (continuous_precomp_equiv_eclf e₁)
        have hWs_sc : MidConvexOn (flatDim D₁ r₁ + flatDim D m₁) a b W_sum κ := by
          intro x y hx hy
          have h1 := hWsc (fun idx ↦ x (e₁.symm idx)) (fun idx ↦ y (e₁.symm idx))
            (fun idx ↦ hx _) (fun idx ↦ hy _)
          have hsq : (∑ idx : Fin (flatDim D (m₁ + 1 + r₁)),
              (x (e₁.symm idx) - y (e₁.symm idx)) ^ 2) =
              ∑ j : Fin (flatDim D₁ r₁ + flatDim D m₁), (x j - y j) ^ 2 := by
            rw [e₁.symm.sum_comp (fun j ↦ (x j - y j) ^ 2)]
          rw [hsq] at h1; exact h1
        obtain ⟨_, hblk1⟩ := expLayerCross_block_mixed_le hℓ hγ0 hγ1 hXc
        have hℓ_le_adj : ℓ_cur / (1 - γ ^ 2) ≤ ℓ_adj := by
          dsimp only [ℓ_adj, ℓ_eff]
          exact div_le_div_of_nonneg_right
            (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg _) hγ0)
              (mul_pos h1m_pos hκ).le)) h1m_pos.le
        have hX_s : ∀ (y y' : Fin (flatDim D₁ r₁) → ℝ),
            (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
            ∀ (x x' : Fin (flatDim D m₁) → ℝ),
              (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
              |(W_sum (Fin.append y' x) - W_sum (Fin.append y x)) -
                  (W_sum (Fin.append y' x') - W_sum (Fin.append y x'))| ≤
                ℓ_adj * Real.sqrt (∑ j : Fin (flatDim D₁ r₁), (y' j - y j) ^ 2) *
                  Real.sqrt (∑ i : Fin (flatDim D m₁), (x i - x' i) ^ 2) := by
          intro y y' hy hy' x x' hx hx'
          have hb := hblk1 0 m₁ le_rfl (Nat.zero_le r₁) y y' hy hy'
            (fun q hq ↦ absurd hq (Nat.not_lt_zero q)) x' x hx' hx
            (fun j hj1 hj2 ↦ absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl m₁))
          have hexp0 : γ ^ (0 + (m₁ - m₁)) = 1 := by simp
          rw [hexp0, mul_one] at hb
          dsimp only [W_sum]
          exact hb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hℓ_le_adj (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        have hskip_s : ∀ (y y' : Fin (flatDim D₁ r₁) → ℝ),
            (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
            ∀ (x : Fin (flatDim D m₁) → ℝ), (∀ i, x i ∈ Set.Icc a b) →
            |h_sum (Fin.append y' x) - h_sum (Fin.append y x)| ≤
              L_skip * Real.sqrt (∑ j : Fin (flatDim D₁ r₁), (y' j - y j) ^ 2) := by
          intro y y' hy hy' x hx
          have hm1_L0 : m₁ + 1 = L₀ := by dsimp only [m₁]; omega
          have hfl := expLayerForce_block_lip_le hΛ hγ0 hγ1 (m₁ := m₁ + 1) hFc
            (z := fun idx ↦ Fin.append y x (e₁.symm idx))
            (z' := fun idx ↦ Fin.append y' x (e₁.symm idx))
            (fun idx ↦ append_mem_box hy hx (e₁.symm idx))
            (fun idx ↦ append_mem_box hy' hx (e₁.symm idx))
            (fun j hj ↦ by
              have hle : j ≤ m₁ := by omega
              rw [(flatRangeSplit_proj_eclf D m₁ r₁ y x).2 j hle,
                (flatRangeSplit_proj_eclf D m₁ r₁ y' x).2 j hle])
          have hsq : (∑ idx : Fin (flatDim D (m₁ + 1 + r₁)),
              (Fin.append y' x (e₁.symm idx) - Fin.append y x (e₁.symm idx)) ^ 2) =
              ∑ j : Fin (flatDim D₁ r₁), (y' j - y j) ^ 2 := by
            rw [e₁.symm.sum_comp (fun k ↦ (Fin.append y' x k - Fin.append y x k) ^ 2),
              sum_sq_append]
            have hx0 : ∑ i : Fin (flatDim D m₁), (x i - x i) ^ 2 = 0 := by simp
            rw [hx0, add_zero]
          have hexpL : γ ^ (m₁ + 1) = γ ^ L₀ := congrArg (γ ^ ·) hm1_L0
          rw [hexpL, hsq] at hfl
          have hcoef : (Λ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ L₀ ≤ L_skip := by
            dsimp only [L_skip, L_w]
            have h1 : 1 ≤ 1 + ℓ_cur / ((1 - γ ^ 2) * κ) :=
              le_add_of_nonneg_right (div_nonneg hℓ (mul_pos h1m_pos hκ).le)
            nlinarith [mul_nonneg hLw_nn (pow_nonneg hγ0 L₀)]
          exact hfl.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))
        have hstep := twoBlock_nonMarkov_variance_step (a := a) (b := b) (κ := κ)
          (ℓ_adj := ℓ_adj) (L_skip := L_skip) (Bg := Bh) hlt hκ hℓ_adj_nn hLs_nn
          (flatDim D₁ r₁) (flatDim D m₁) hWs_c hhs_c hWs_sc hX_s
          (fun z hz ↦ hhbd _ (fun idx ↦ hz _)) hskip_s
        have hre1 := boxProbExpect_reindex hlt.le e₁ (W := Wc)
          (φ := fun z ↦ hc z ^ 2) hWc (hhc.pow 2)
        have hre2 := boxProbExpect_reindex hlt.le e₁ (W := Wc) (φ := hc) hWc hhc
        dsimp only [W_sum, h_sum] at hstep
        rw [hre1, hre2] at hstep
        have hV_le : Q * (boxProbExpect (flatDim D (m₁ + 1 + r₁)) a b Wc (fun z ↦ hc z ^ 2) -
            (boxProbExpect (flatDim D (m₁ + 1 + r₁)) a b Wc hc) ^ 2) +
            2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2) ≤
            Q ^ 1 * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ := by
          rw [pow_one]
          have hm1 := mul_le_mul_of_nonneg_left hVc hQ_nn
          have h2 : 2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2) ≤ 2 * L_skip ^ 2 / κ := by
            rw [div_le_div_iff₀ (by positivity) hκ]
            nlinarith [sq_nonneg ℓ_adj, sq_nonneg L_skip]
          linarith
        exact hstep.trans hV_le
      · -- Inductive step from `k' ≥ 1` to `k' + 1 < K₀`
        have hk'_ge1 : 1 ≤ k' := by omega
        have hprev := ih hk'_ge1 (Nat.lt_of_succ_lt hk_lt)
        let m_lo := k' * L₀ - 1
        let m_mid := L₀ - 1
        let r_nx := (K₀ - (k' + 1)) * L₀ - 1
        have hm_mid_add : m_lo + 1 + m_mid = (k' + 1) * L₀ - 1 := by
          have hk_pos : 0 < k' * L₀ := Nat.mul_pos (by omega) (by omega)
          dsimp only [m_lo, m_mid]; rw [Nat.succ_mul]; omega
        have hr_prev_eq : m_mid + 1 + r_nx = (K₀ - k') * L₀ - 1 := by
          have hr_pos : 0 < (K₀ - (k' + 1)) * L₀ := Nat.mul_pos (by omega) (by omega)
          have hsub : K₀ - k' = (K₀ - (k' + 1)) + 1 := by omega
          dsimp only [m_mid, r_nx]; rw [hsub, Nat.succ_mul]; omega
        have hm_tot_eq : (m_lo + 1 + m_mid) + 1 + r_nx = K₀ * L₀ - 1 := by
          have hk_pos : 0 < (k' + 1) * L₀ := Nat.mul_pos (by omega) (by omega)
          have hr_pos : 0 < (K₀ - (k' + 1)) * L₀ := Nat.mul_pos (by omega) (by omega)
          have hsum : (k' + 1) * L₀ + (K₀ - (k' + 1)) * L₀ = K₀ * L₀ := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hk_lt)]
          rw [hm_mid_add]; dsimp only [r_nx]; omega
        obtain ⟨hWc, hhc, hWsc, hXc, hFc, hhbd, _⟩ := hcast_reg hm_tot_eq
        let Wc : (Fin (flatDim D ((m_lo + 1 + m_mid) + 1 + r_nx)) → ℝ) → ℝ :=
          fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot_eq.symm) idx))
        let hc : (Fin (flatDim D ((m_lo + 1 + m_mid) + 1 + r_nx)) → ℝ) → ℝ :=
          fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot_eq.symm) idx))
        -- Transport `hprev` across the dimension alignment `hr_prev_eq`
        have hm_prev_eq : m_lo + 1 + (m_mid + 1 + r_nx) = K₀ * L₀ - 1 := by omega
        let Wc_prev : (Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))) → ℝ) → ℝ :=
          fun z ↦ W₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_prev_eq.symm) idx))
        let hc_prev : (Fin (flatDim D (m_lo + 1 + (m_mid + 1 + r_nx))) → ℝ) → ℝ :=
          fun z ↦ h₀ (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_prev_eq.symm) idx))
        have hprev' := var_outerBlockMarginal_cast_eclf (D := D) rfl hr_prev_eq.symm
          (by
            have hk_pos : 0 < k' * L₀ := Nat.mul_pos (by omega) (by omega)
            have hr_pos : 0 < (K₀ - k') * L₀ := Nat.mul_pos (by omega) (by omega)
            have hsum : k' * L₀ + (K₀ - k') * L₀ = K₀ * L₀ := by
              rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
            dsimp only [m_lo]; omega)
          hm_prev_eq hprev
        -- Now apply `twoBlock_nonMarkov_variance_step` to `(W_p, f_p)` split via `e_mid`!
        let D₁ := fun q ↦ D (m_lo + 1 + q)
        let D₂ := fun q ↦ D ((m_lo + 1 + m_mid) + 1 + q)
        have hD₂_eq : (fun q ↦ D₁ (m_mid + 1 + q)) = D₂ := by
          funext q; dsimp only [D₁, D₂]; congr 1; omega
        let e_mid := flatRangeSplitEquiv D₁ m_mid r_nx
        let e_lo := flatRangeSplitEquiv D m_lo (m_mid + 1 + r_nx)
        obtain ⟨hWc_p, hhc_p, hWsc_p, hXc_p, hFc_p, hhbd_p, _⟩ := hcast_reg hm_prev_eq
        obtain ⟨hWp_c, hWp_sc, hWp_X⟩ := outerBlockMarginal_midConvex_and_expLayerCross
          hlt hκ hℓ hγ0 hγ1 m_lo (m_mid + 1 + r_nx) hWc_p hWsc_p hXc_p
        let W_p := outerBlockMarginalNegLog D a b m_lo (m_mid + 1 + r_nx) Wc_prev
        let f_p := fun z_in : Fin (flatDim D₁ (m_mid + 1 + r_nx)) → ℝ ↦
          boxProbExpect (flatDim D m_lo) a b
            (fun w ↦ Wc_prev (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
            (fun w ↦ hc_prev (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
        have hfp_c : Continuous f_p :=
          continuous_param_boxProbExpect_eclf hlt (flatDim D m_lo)
            (hWc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
              (continuous_append_pair _ _)))
            (hhc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
              (continuous_append_pair _ _)))
        let W_sum : (Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) → ℝ) → ℝ :=
          fun z ↦ W_p (fun idx ↦ z (e_mid.symm idx))
        let f_sum : (Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) → ℝ) → ℝ :=
          fun z ↦ f_p (fun idx ↦ z (e_mid.symm idx))
        have hWs_c : Continuous W_sum := by
          dsimp only [W_sum]
          exact hWp_c.comp (continuous_pi fun idx ↦ continuous_apply (e_mid.symm idx))
        have hfs_c : Continuous f_sum := by
          dsimp only [f_sum]
          exact hfp_c.comp (continuous_pi fun idx ↦ continuous_apply (e_mid.symm idx))
        have hWs_sc : MidConvexOn
            (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) a b W_sum κ := by
          intro x y hx hy
          have h1 := hWp_sc (fun idx ↦ x (e_mid.symm idx)) (fun idx ↦ y (e_mid.symm idx))
            (fun idx ↦ hx _) (fun idx ↦ hy _)
          have hsq : (∑ idx : Fin (flatDim D₁ (m_mid + 1 + r_nx)),
              (x (e_mid.symm idx) - y (e_mid.symm idx)) ^ 2) =
              ∑ j : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid),
                (x j - y j) ^ 2 := by
            rw [e_mid.symm.sum_comp (fun j ↦ (x j - y j) ^ 2)]
          rw [hsq] at h1; exact h1
        obtain ⟨_, hblk_p⟩ := expLayerCross_block_mixed_le hℓ_eff_nn hγ0 hγ1 hWp_X
        have hX_s : ∀ (y y' : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) → ℝ),
            (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
            ∀ (x x' : Fin (flatDim D₁ m_mid) → ℝ),
              (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
              |(W_sum (Fin.append y' x) - W_sum (Fin.append y x)) -
                  (W_sum (Fin.append y' x') - W_sum (Fin.append y x'))| ≤
                ℓ_adj * Real.sqrt (∑ j : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx),
                  (y' j - y j) ^ 2) *
                  Real.sqrt (∑ i : Fin (flatDim D₁ m_mid), (x i - x' i) ^ 2) := by
          intro y y' hy hy' x x' hx hx'
          have hb := hblk_p 0 m_mid le_rfl (Nat.zero_le r_nx) y y' hy hy'
            (fun q hq ↦ absurd hq (Nat.not_lt_zero q)) x' x hx' hx
            (fun j hj1 hj2 ↦ absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl m_mid))
          have hexp0 : γ ^ (0 + (m_mid - m_mid)) = 1 := by simp
          rw [hexp0, mul_one] at hb
          dsimp only [W_sum, W_p, ℓ_adj]; exact hb
        have hfs_bd : ∀ z : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx + flatDim D₁ m_mid) → ℝ,
            (∀ idx, z idx ∈ Set.Icc a b) → |f_sum z| ≤ Bh := by
          intro z hz
          let z_in : Fin (flatDim D₁ (m_mid + 1 + r_nx)) → ℝ := fun idx ↦ z (e_mid.symm idx)
          have hz_in : ∀ idx, z_in idx ∈ Set.Icc a b := fun idx ↦ hz (e_mid.symm idx)
          have hW_w : Continuous fun w : Fin (flatDim D m_lo) → ℝ ↦
              Wc_prev (fun idx ↦ Fin.append z_in w (e_lo.symm idx)) :=
            hWc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
              ((continuous_append_pair _ _).comp
                ((continuous_const (y := z_in)).prodMk continuous_id)))
          have hh_w : Continuous fun w : Fin (flatDim D m_lo) → ℝ ↦
              hc_prev (fun idx ↦ Fin.append z_in w (e_lo.symm idx)) :=
            hhc_p.comp ((continuous_precomp_equiv_eclf e_lo).comp
              ((continuous_append_pair _ _).comp
                ((continuous_const (y := z_in)).prodMk continuous_id)))
          change |boxProbExpect (flatDim D m_lo) a b
            (fun w ↦ Wc_prev (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
            (fun w ↦ hc_prev (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))| ≤ Bh
          rw [abs_le]
          constructor
          · have hm := boxProbExpect_mono hlt hW_w continuous_const hh_w
              (fun w hw ↦ (abs_le.mp (hhbd_p
                (fun idx ↦ Fin.append z_in w (e_lo.symm idx))
                (fun idx ↦ append_mem_box hz_in hw (e_lo.symm idx)))).1)
            rwa [boxProbExpect_const hlt hW_w] at hm
          · have hm := boxProbExpect_mono hlt hW_w hh_w continuous_const
              (fun w hw ↦ (abs_le.mp (hhbd_p
                (fun idx ↦ Fin.append z_in w (e_lo.symm idx))
                (fun idx ↦ append_mem_box hz_in hw (e_lo.symm idx)))).2)
            rwa [boxProbExpect_const hlt hW_w] at hm
        have hskip_s := superShell_skip_lip_eclf hlt hκ hℓ hΛ hγ0 hγ1
          (by dsimp only [m_mid]; omega : m_mid + 1 = L₀)
          hWc_p hhc_p hWsc_p hXc_p hFc_p
        have hstep := twoBlock_nonMarkov_variance_step (a := a) (b := b) (κ := κ)
          (ℓ_adj := ℓ_adj) (L_skip := L_skip) (Bg := Bh) hlt hκ hℓ_adj_nn hLs_nn
          (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) (flatDim D₁ m_mid)
          hWs_c hfs_c hWs_sc hX_s hfs_bd hskip_s
        have hre1 := boxProbExpect_reindex hlt.le e_mid (W := W_p)
          (φ := fun z ↦ f_p z ^ 2) hWp_c (hfp_c.pow 2)
        have hre2 := boxProbExpect_reindex hlt.le e_mid (W := W_p) (φ := f_p) hWp_c hfp_c
        have hsq_sum_eq : (fun z ↦ f_sum z ^ 2) =
            (fun z ↦ (fun u ↦ f_p u ^ 2) (fun idx ↦ z (e_mid.symm idx))) := rfl
        have hw_sum_eq : W_sum = (fun z ↦ W_p (fun idx ↦ z (e_mid.symm idx))) := rfl
        have hf_sum_eq : f_sum = (fun z ↦ f_p (fun idx ↦ z (e_mid.symm idx))) := rfl
        rw [hsq_sum_eq, hw_sum_eq, hf_sum_eq, hre1, hre2] at hstep
        -- Identify `(W_y, f_y)` of `hstep` via `outerBlockMarginal_twoStep_eq_eclf`
        obtain ⟨hW_two, hf_two⟩ := outerBlockMarginal_twoStep_eq_eclf hlt m_lo m_mid r_nx
          hWc hhc
        have halg : Q * (Q ^ k' * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ) +
            2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2) =
            Q ^ (k' + 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ := by
          have h1mQ : Q * (2 * L_skip ^ 2 / κ) +
              2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2) =
              2 * L_skip ^ 2 / κ := by
            have hden : 0 < 2 * ℓ_adj ^ 2 + κ ^ 2 := by positivity
            dsimp only [Q]
            field_simp [hden.ne', hκ.ne']
          rw [mul_add, add_assoc, h1mQ]
          congr 1
          rw [pow_succ' Q k']
          ring
        have hcomb : (2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)) *
            (boxProbExpect (flatDim D₁ (m_mid + 1 + r_nx)) a b W_p (fun z ↦ f_p z ^ 2) -
              (boxProbExpect (flatDim D₁ (m_mid + 1 + r_nx)) a b W_p f_p) ^ 2) +
            2 * κ * L_skip ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2) ≤
            Q ^ (k' + 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ := by
          have hm := mul_le_mul_of_nonneg_left hprev' hQ_nn
          have hQ_def : 2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2) = Q := rfl
          rw [hQ_def]
          linarith
        have hstep' := hstep.trans hcomb
        have hWy_eq : (fun y : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) → ℝ ↦
            boxFreeEnergy (flatDim D₁ m_mid) a b
              (fun x ↦ W_p (fun idx ↦ Fin.append y x (e_mid.symm idx)))) =
            (fun y ↦ outerBlockMarginalNegLog D a b (m_lo + 1 + m_mid) r_nx Wc
              (fun idx ↦ y (Fin.cast (by rw [hD₂_eq]) idx))) := by
          funext y
          have h1 := hW_two (fun idx ↦ y (Fin.cast (by rw [hD₂_eq]) idx))
          rw [← h1]
          rfl
        have hfy_eq : (fun y : Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) → ℝ ↦
            boxProbExpect (flatDim D₁ m_mid) a b
              (fun x ↦ W_p (fun idx ↦ Fin.append y x (e_mid.symm idx)))
              (fun x ↦ f_p (fun idx ↦ Fin.append y x (e_mid.symm idx)))) =
            (fun y ↦ boxProbExpect (flatDim D (m_lo + 1 + m_mid)) a b
              (fun xw ↦ Wc (fun idx ↦ Fin.append
                (fun k ↦ y (Fin.cast (by rw [hD₂_eq]) k)) xw
                ((flatRangeSplitEquiv D (m_lo + 1 + m_mid) r_nx).symm idx)))
              (fun xw ↦ hc (fun idx ↦ Fin.append
                (fun k ↦ y (Fin.cast (by rw [hD₂_eq]) k)) xw
                ((flatRangeSplitEquiv D (m_lo + 1 + m_mid) r_nx).symm idx)))) := by
          funext y
          rw [← hf_two (fun k ↦ y (Fin.cast (by rw [hD₂_eq]) k))]
          rfl
        rw [hWy_eq, hfy_eq] at hstep'
        dsimp only at hstep'
        let e_nx := flatRangeSplitEquiv D (m_lo + 1 + m_mid) r_nx
        let W_nx := outerBlockMarginalNegLog D a b (m_lo + 1 + m_mid) r_nx Wc
        let f_nx : (Fin (flatDim D₂ r_nx) → ℝ) → ℝ :=
          fun y ↦ boxProbExpect (flatDim D (m_lo + 1 + m_mid)) a b
            (fun xw ↦ Wc (fun idx ↦ Fin.append y xw (e_nx.symm idx)))
            (fun xw ↦ hc (fun idx ↦ Fin.append y xw (e_nx.symm idx)))
        have hWnx_c : Continuous W_nx :=
          continuous_outerBlockMarginal_eclf hlt (m_lo + 1 + m_mid) r_nx hWc
        have hfnx_c : Continuous f_nx :=
          continuous_param_boxProbExpect_eclf hlt (flatDim D (m_lo + 1 + m_mid))
            (hWc.comp ((continuous_precomp_equiv_eclf e_nx).comp
              (continuous_append_pair _ _)))
            (hhc.comp ((continuous_precomp_equiv_eclf e_nx).comp
              (continuous_append_pair _ _)))
        have hre_sq := boxProbExpect_reindex hlt.le
          (finCongr (by rw [hD₂_eq]) :
            Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) ≃ Fin (flatDim D₂ r_nx))
          (W := W_nx) (φ := fun y ↦ (f_nx y) ^ 2) hWnx_c (hfnx_c.pow 2)
        have hre_lin := boxProbExpect_reindex hlt.le
          (finCongr (by rw [hD₂_eq]) :
            Fin (flatDim (fun q ↦ D₁ (m_mid + 1 + q)) r_nx) ≃ Fin (flatDim D₂ r_nx))
          (W := W_nx) (φ := f_nx) hWnx_c hfnx_c
        simp only [finCongr_symm, finCongr_apply] at hre_sq hre_lin
        dsimp only [W_nx, f_nx, e_nx] at hre_sq hre_lin
        rw [hre_sq, hre_lin] at hstep'
        exact var_outerBlockMarginal_cast_eclf (D := D) hm_mid_add rfl hm_tot_eq
          (by
            have hk_pos : 0 < (k' + 1) * L₀ := Nat.mul_pos (by omega) (by omega)
            have hr_pos : 0 < (K₀ - (k' + 1)) * L₀ := Nat.mul_pos (by omega) (by omega)
            have hsum : (k' + 1) * L₀ + (K₀ - (k' + 1)) * L₀ = K₀ * L₀ := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hk_lt.le]
            dsimp only [r_nx]; omega)
          hstep'



private lemma macroBlock_slope_ceiling_le_half_eclf
    {κ ℓ_cur R_cur Λ₀ γ : ℝ}
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ_cur) (hR : 0 ≤ R_cur)
    (hrat : ℓ_cur / κ ≤ R_cur) (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let K₀ := expLayerMacroK R_cur γ
    let L₀ := expLayerMacroL R_cur γ
    let ℓ_eff := ℓ_cur + ℓ_cur ^ 2 * γ / ((1 - γ ^ 2) * κ)
    let ℓ_adj := ℓ_eff / (1 - γ ^ 2)
    let L_w := Λ₀ / Real.sqrt (1 - γ ^ 2)
    let L_skip := (1 + ℓ_cur / ((1 - γ ^ 2) * κ)) * L_w * γ ^ L₀
    let Q := 2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)
    (ℓ_adj / Real.sqrt κ) * Real.sqrt (Q ^ (K₀ - 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ) +
      L_skip ≤ Λ₀ / 2 := by
  intro K₀ L₀ ℓ_eff ℓ_adj L_w L_skip Q
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have h1mg_pos : 0 < 1 - γ := by linarith
  have hℓ_eff_nn : 0 ≤ ℓ_eff :=
    add_nonneg hℓ (div_nonneg (mul_nonneg (sq_nonneg _) hγ0) (mul_pos h1m_pos hκ).le)
  have hℓ_adj_nn : 0 ≤ ℓ_adj := div_nonneg hℓ_eff_nn h1m_pos.le
  have hLw_nn : 0 ≤ L_w := div_nonneg hΛ (Real.sqrt_nonneg _)
  have hLs_nn : 0 ≤ L_skip :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one
      (div_nonneg hℓ (mul_pos h1m_pos hκ).le)) hLw_nn) (pow_nonneg hγ0 L₀)
  have hQ_nn : 0 ≤ Q := div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity)
  have hQ_le1 : Q ≤ 1 := by
    dsimp only [Q]; rw [div_le_one (by positivity)]; linarith [sq_nonneg κ]
  let R1 := R_cur + R_cur ^ 2 / (1 - γ ^ 2)
  let A_adj := R1 / (1 - γ ^ 2)
  let C_Q := A_adj / Real.sqrt (1 - γ ^ 2)
  let B_skip := (1 + R_cur / (1 - γ ^ 2)) / Real.sqrt (1 - γ ^ 2)
  let C_g := (1 + Real.sqrt 2 * A_adj) * B_skip
  have hmax_R : max 0 R_cur = R_cur := max_eq_right hR
  have hR1_ge : ℓ_eff / κ ≤ R1 := by
    dsimp only [ℓ_eff, R1]
    have h1 : (ℓ_cur + ℓ_cur ^ 2 * γ / ((1 - γ ^ 2) * κ)) / κ =
        ℓ_cur / κ + (ℓ_cur / κ) ^ 2 * γ / (1 - γ ^ 2) := by
      field_simp [hκ.ne', h1m_pos.ne']
    rw [h1]
    have hrat0 : 0 ≤ ℓ_cur / κ := div_nonneg hℓ hκ.le
    have hsq : (ℓ_cur / κ) ^ 2 * γ ≤ R_cur ^ 2 * 1 := by
      have hm1 : (ℓ_cur / κ) ^ 2 ≤ R_cur ^ 2 := pow_le_pow_left₀ hrat0 hrat 2
      nlinarith [sq_nonneg (ℓ_cur / κ)]
    have hdiv : (ℓ_cur / κ) ^ 2 * γ / (1 - γ ^ 2) ≤ R_cur ^ 2 / (1 - γ ^ 2) := by
      rw [mul_one] at hsq
      exact div_le_div_of_nonneg_right hsq h1m_pos.le
    linarith
  have hA_ge : ℓ_adj / κ ≤ A_adj := by
    dsimp only [ℓ_adj, A_adj]
    have heq : ℓ_eff / (1 - γ ^ 2) / κ = (ℓ_eff / κ) / (1 - γ ^ 2) := by
      rw [div_right_comm]
    rw [heq]; exact div_le_div_of_nonneg_right hR1_ge h1m_pos.le
  have hA_nn : 0 ≤ A_adj := (div_nonneg hℓ_adj_nn hκ.le).trans hA_ge
  have hCQ_nn : 0 ≤ C_Q := div_nonneg hA_nn (Real.sqrt_nonneg _)
  have hBs_nn : 0 ≤ B_skip :=
    div_nonneg (add_nonneg zero_le_one (div_nonneg hR h1m_pos.le)) (Real.sqrt_nonneg _)
  have hrt_add : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → 0 ≤ u₂ →
      Real.sqrt (u₁ + u₂) ≤ Real.sqrt u₁ + Real.sqrt u₂ := fun {u₁ u₂} hu1 hu2 ↦ by
    have hsq : u₁ + u₂ ≤ (Real.sqrt u₁ + Real.sqrt u₂) ^ 2 := by
      have e1 := Real.sq_sqrt hu1
      have e2 := Real.sq_sqrt hu2
      nlinarith [mul_nonneg (Real.sqrt_nonneg u₁) (Real.sqrt_nonneg u₂)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
  have hu1_nn : 0 ≤ Q ^ (K₀ - 1) * (L_w ^ 2 / κ) :=
    mul_nonneg (pow_nonneg hQ_nn _) (div_nonneg (sq_nonneg _) hκ.le)
  have hu2_nn : 0 ≤ 2 * L_skip ^ 2 / κ :=
    div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hκ.le
  have hsplit_rt := mul_le_mul_of_nonneg_left (hrt_add hu1_nn hu2_nn)
    (div_nonneg hℓ_adj_nn (Real.sqrt_nonneg κ))
  have hterm1_eq : (ℓ_adj / Real.sqrt κ) * Real.sqrt (Q ^ (K₀ - 1) * (L_w ^ 2 / κ)) =
      ((ℓ_adj / κ) / Real.sqrt (1 - γ ^ 2)) * Real.sqrt (Q ^ (K₀ - 1)) * Λ₀ := by
    rw [Real.sqrt_mul (pow_nonneg hQ_nn _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hLw_nn]
    dsimp only [L_w]
    have hrtκ : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
    field_simp [hκ.ne', (Real.sqrt_pos.mpr hκ).ne', (Real.sqrt_pos.mpr h1m_pos).ne']
    rw [sq (Real.sqrt κ), hrtκ]
    ring
  have hterm2_eq : (ℓ_adj / Real.sqrt κ) * Real.sqrt (2 * L_skip ^ 2 / κ) =
      Real.sqrt 2 * (ℓ_adj / κ) * L_skip := by
    have h2s : 2 * L_skip ^ 2 / κ = 2 * (L_skip ^ 2 / κ) := by ring
    rw [h2s, Real.sqrt_mul zero_le_two, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hLs_nn]
    have hrtκ : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
    field_simp [hκ.ne', (Real.sqrt_pos.mpr hκ).ne']
    rw [sq (Real.sqrt κ), hrtκ]
    ring
  have hLskip_le : L_skip ≤ B_skip * γ ^ L₀ * Λ₀ := by
    dsimp only [L_skip, L_w, B_skip]
    have h1 : ℓ_cur / ((1 - γ ^ 2) * κ) = (ℓ_cur / κ) / (1 - γ ^ 2) := by
      rw [mul_comm (1 - γ ^ 2) κ, div_div]
    rw [h1]
    have h2 : 1 + (ℓ_cur / κ) / (1 - γ ^ 2) ≤ 1 + R_cur / (1 - γ ^ 2) :=
      add_le_add_right (div_le_div_of_nonneg_right hrat h1m_pos.le) 1
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (div_nonneg hΛ (Real.sqrt_nonneg (1 - γ ^ 2))))
      (pow_nonneg hγ0 L₀)
    linarith [show (1 + R_cur / (1 - γ ^ 2)) * (Λ₀ / Real.sqrt (1 - γ ^ 2)) * γ ^ L₀ =
      ((1 + R_cur / (1 - γ ^ 2)) / Real.sqrt (1 - γ ^ 2)) * γ ^ L₀ * Λ₀ by ring]
  have hQ_quarter : C_Q * Real.sqrt (Q ^ (K₀ - 1)) ≤ 1 / 4 := by
    have hK_eq : K₀ = Nat.ceil (16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2)) + 2 := by
      unfold K₀ expLayerMacroK; dsimp only; rw [hmax_R]
    have hK_ge : 16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2) ≤ ((K₀ - 1 : ℕ) : ℝ) := by
      rw [hK_eq]
      have hsub : Nat.ceil (16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2)) + 2 - 1 =
          Nat.ceil (16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2)) + 1 := by omega
      rw [hsub]
      exact (Nat.le_ceil _).trans (by push_cast; linarith)
    have h1mQ_ge : 1 / (1 + 2 * A_adj ^ 2) ≤ 1 - Q := by
      have h1mQ_eq : 1 - Q = 1 / (1 + 2 * (ℓ_adj / κ) ^ 2) := by
        dsimp only [Q]
        field_simp [hκ.ne', (by positivity : (0 : ℝ) < 2 * ℓ_adj ^ 2 + κ ^ 2).ne']
        ring
      rw [h1mQ_eq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq := pow_le_pow_left₀ (div_nonneg hℓ_adj_nn hκ.le) hA_ge 2
      linarith
    have hprod_ge : 16 * C_Q ^ 2 ≤ ((K₀ - 1 : ℕ) : ℝ) * (1 - Q) := by
      have hm1 := mul_le_mul_of_nonneg_right hK_ge (sub_nonneg.mpr hQ_le1)
      have hm2 := mul_le_mul_of_nonneg_left h1mQ_ge
        (by positivity : (0 : ℝ) ≤ 16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2))
      have hcancel : 16 * C_Q ^ 2 * (1 + 2 * A_adj ^ 2) * (1 / (1 + 2 * A_adj ^ 2)) =
          16 * C_Q ^ 2 := by
        field_simp [(by positivity : (0 : ℝ) < 1 + 2 * A_adj ^ 2).ne']
      linarith
    have hbern := bernoulli_inv_pow_le_eclf hQ_nn hQ_le1 (K₀ - 1)
    have hsq16 : 16 * C_Q ^ 2 * Q ^ (K₀ - 1) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hprod_ge (pow_nonneg hQ_nn (K₀ - 1))
      have h1 : ((K₀ - 1 : ℕ) : ℝ) * (1 - Q) * Q ^ (K₀ - 1) ≤
          (1 + ((K₀ - 1 : ℕ) : ℝ) * (1 - Q)) * Q ^ (K₀ - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hQ_nn (K₀ - 1))
      exact hm.trans (h1.trans hbern)
    have hsq4 : (4 * (C_Q * Real.sqrt (Q ^ (K₀ - 1)))) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg hQ_nn _)]
      linarith
    have hle1 : 4 * (C_Q * Real.sqrt (Q ^ (K₀ - 1))) ≤ 1 := by
      have hrt := Real.sqrt_le_sqrt hsq4
      rwa [Real.sqrt_sq (mul_nonneg (by norm_num)
        (mul_nonneg hCQ_nn (Real.sqrt_nonneg (Q ^ (K₀ - 1))))),
        Real.sqrt_sq zero_le_one] at hrt
    linarith
  have hg_quarter : C_g * γ ^ L₀ ≤ 1 / 4 := by
    have hL_eq : L₀ = Nat.ceil (4 * C_g / (1 - γ)) + 1 := by
      unfold L₀ expLayerMacroL; dsimp only; rw [hmax_R]
    have hL_ge : 4 * C_g / (1 - γ) ≤ (L₀ : ℝ) := by
      rw [hL_eq]
      exact (Nat.le_ceil _).trans (by push_cast; linarith)
    have hprod_ge : 4 * C_g ≤ (L₀ : ℝ) * (1 - γ) := (div_le_iff₀ h1mg_pos).mp hL_ge
    have hbern := bernoulli_inv_pow_le_eclf hγ0 hγ1.le L₀
    have h4 : 4 * C_g * γ ^ L₀ ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hprod_ge (pow_nonneg hγ0 L₀)
      have h1 : (L₀ : ℝ) * (1 - γ) * γ ^ L₀ ≤ (1 + (L₀ : ℝ) * (1 - γ)) * γ ^ L₀ :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0 L₀)
      exact hm.trans (h1.trans hbern)
    linarith
  have hCQ_ge : (ℓ_adj / κ) / Real.sqrt (1 - γ ^ 2) ≤ C_Q :=
    div_le_div_of_nonneg_right hA_ge (Real.sqrt_nonneg _)
  have hm_t1 : ((ℓ_adj / κ) / Real.sqrt (1 - γ ^ 2)) * Real.sqrt (Q ^ (K₀ - 1)) * Λ₀ ≤
      (1 / 4) * Λ₀ := by
    have h1 := mul_le_mul_of_nonneg_right hCQ_ge (Real.sqrt_nonneg (Q ^ (K₀ - 1)))
    exact mul_le_mul_of_nonneg_right (h1.trans hQ_quarter) hΛ
  have hm_t2 : Real.sqrt 2 * (ℓ_adj / κ) * L_skip + L_skip ≤ (1 / 4) * Λ₀ := by
    have hfac : Real.sqrt 2 * (ℓ_adj / κ) * L_skip + L_skip =
        (1 + Real.sqrt 2 * (ℓ_adj / κ)) * L_skip := by ring
    rw [hfac]
    have h1 : 1 + Real.sqrt 2 * (ℓ_adj / κ) ≤ 1 + Real.sqrt 2 * A_adj :=
      add_le_add_right (mul_le_mul_of_nonneg_left hA_ge (Real.sqrt_nonneg _)) 1
    have h2 : (1 + Real.sqrt 2 * (ℓ_adj / κ)) * L_skip ≤ C_g * γ ^ L₀ * Λ₀ := by
      have hm1 := mul_le_mul h1 hLskip_le hLs_nn
        (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) hA_nn))
      dsimp only [C_g]; linarith [show (1 + Real.sqrt 2 * A_adj) * (B_skip * γ ^ L₀ * Λ₀) =
        (1 + Real.sqrt 2 * A_adj) * B_skip * γ ^ L₀ * Λ₀ by ring]
    exact h2.trans (mul_le_mul_of_nonneg_right hg_quarter hΛ)
  linarith

private lemma macroBlock_topSlice_var_le_eclf
    {D : ℕ → ℕ} {a b κ ℓ_cur Λ₀ γ Bh : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ_cur)
    (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {K₀ L₀ : ℕ} (hK₀_ge2 : 2 ≤ K₀) (hL₀_ge1 : 1 ≤ L₀)
    (r_rem q : ℕ)
    {W h : (Fin (flatDim D ((K₀ * L₀ - 1) + 1 + r_rem)) → ℝ) → ℝ}
    (hW : Continuous W) (hh : Continuous h)
    (hW_sc : MidConvexOn (flatDim D ((K₀ * L₀ - 1) + 1 + r_rem)) a b W κ)
    (hX : ExpLayerCrossLipOn D a b ℓ_cur γ ((K₀ * L₀ - 1) + 1 + r_rem) W)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ ((K₀ * L₀ - 1) + 1 + r_rem) h)
    (hh_bd : ∀ z : Fin (flatDim D ((K₀ * L₀ - 1) + 1 + r_rem)) → ℝ,
      (∀ idx, z idx ∈ Set.Icc a b) → |h z| ≤ Bh)
    (y : Fin (flatDim (fun p ↦ D ((K₀ * L₀ - 1) + 1 + p)) r_rem) → ℝ)
    (hy : ∀ idx, y idx ∈ Set.Icc a b)
    (z₁ : Fin (D ((K₀ * L₀ - 1) + 1 + q)) → ℝ)
    (hz₁ : ∀ i, z₁ i ∈ Set.Icc a b) :
    let m_cut := K₀ * L₀ - 1
    let D' : ℕ → ℕ := fun p ↦ D (m_cut + 1 + p)
    let m_lo := (K₀ - 1) * L₀ - 1
    let m_top := L₀ - 1
    let hm_split : m_lo + 1 + m_top = m_cut := by
      have h1 : 0 < (K₀ - 1) * L₀ := Nat.mul_pos (by omega) (by omega)
      have h2 : (K₀ - 1) * L₀ + L₀ = K₀ * L₀ := by
        have hsub : (K₀ - 1) + 1 = K₀ := by omega
        calc (K₀ - 1) * L₀ + L₀ = (K₀ - 1) * L₀ + 1 * L₀ := by rw [Nat.one_mul]
          _ = K₀ * L₀ := by rw [← Nat.add_mul, hsub]
      dsimp only [m_lo, m_top, m_cut]; omega
    let D_top : ℕ → ℕ := fun p ↦ D (m_lo + 1 + p)
    let hm_tot : (m_lo + 1 + m_top) + 1 + r_rem = m_cut + 1 + r_rem := by rw [hm_split]
    let hm_ass : m_lo + 1 + (m_top + 1 + r_rem) = (m_lo + 1 + m_top) + 1 + r_rem := by omega
    let hDt_eq_D' : (fun p ↦ D_top (m_top + 1 + p)) = D' := by
      funext p; dsimp only [D_top, D']; congr 1; omega
    let W_sp : (Fin (flatDim D ((m_lo + 1 + m_top) + 1 + r_rem)) → ℝ) → ℝ :=
      fun z ↦ W (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
    let h_sp : (Fin (flatDim D ((m_lo + 1 + m_top) + 1 + r_rem)) → ℝ) → ℝ :=
      fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
    let W_sp2 : (Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) → ℝ) → ℝ :=
      fun z ↦ W_sp (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))
    let h_sp2 : (Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) → ℝ) → ℝ :=
      fun z ↦ h_sp (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))
    let e_mid_sp := flatRangeSplitEquiv D_top m_top r_rem
    let e_lo_sp := flatRangeSplitEquiv D m_lo (m_top + 1 + r_rem)
    let y_cast1 : Fin (flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem) → ℝ :=
      fun idx ↦ flatLayerSet D' r_rem q y z₁ (Fin.cast (by rw [hDt_eq_D']) idx)
    let A_top1 : (Fin (flatDim D_top m_top) → ℝ) → ℝ :=
      fun x ↦ outerBlockMarginalNegLog D a b m_lo (m_top + 1 + r_rem) W_sp2
        (fun idx ↦ Fin.append y_cast1 x (e_mid_sp.symm idx))
    let F_top1 : (Fin (flatDim D_top m_top) → ℝ) → ℝ :=
      fun x ↦ boxProbExpect (flatDim D m_lo) a b
        (fun w ↦ W_sp2 (fun idx ↦ Fin.append
          (fun j ↦ Fin.append y_cast1 x (e_mid_sp.symm j)) w (e_lo_sp.symm idx)))
        (fun w ↦ h_sp2 (fun idx ↦ Fin.append
          (fun j ↦ Fin.append y_cast1 x (e_mid_sp.symm j)) w (e_lo_sp.symm idx)))
    let ℓ_eff := ℓ_cur + ℓ_cur ^ 2 * γ / ((1 - γ ^ 2) * κ)
    let ℓ_adj := ℓ_eff / (1 - γ ^ 2)
    let L_w := Λ₀ / Real.sqrt (1 - γ ^ 2)
    let L_skip := (1 + ℓ_cur / ((1 - γ ^ 2) * κ)) * L_w * γ ^ L₀
    let Q := 2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)
    Continuous A_top1 → Continuous F_top1 →
    boxProbExpect (flatDim D_top m_top) a b A_top1 (fun x ↦ F_top1 x ^ 2) -
      (boxProbExpect (flatDim D_top m_top) a b A_top1 F_top1) ^ 2 ≤
    Q ^ (K₀ - 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ := by
  intro m_cut D' m_lo m_top hm_split D_top hm_tot hm_ass hDt_eq_D' W_sp h_sp W_sp2 h_sp2
    e_mid_sp e_lo_sp y_cast1 A_top1 F_top1 ℓ_eff ℓ_adj L_w L_skip Q hA1_c hF1_c
  let e := flatRangeSplitEquiv D m_cut r_rem
  let W_u1 : (Fin (flatDim D (K₀ * L₀ - 1)) → ℝ) → ℝ :=
    fun u ↦ W (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y z₁) u (e.symm idx))
  let h_u1 : (Fin (flatDim D (K₀ * L₀ - 1)) → ℝ) → ℝ :=
    fun u ↦ h (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y z₁) u (e.symm idx))
  have hWu1_c : Continuous W_u1 :=
    hW.comp ((continuous_precomp_equiv_eclf e).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := flatLayerSet D' r_rem q y z₁)).prodMk continuous_id)))
  have hhu1_c : Continuous h_u1 :=
    hh.comp ((continuous_precomp_equiv_eclf e).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := flatLayerSet D' r_rem q y z₁)).prodMk continuous_id)))
  have hWu1_sc : MidConvexOn (flatDim D (K₀ * L₀ - 1)) a b W_u1 κ := by
    intro u₁ u₂ hu₁ hu₂
    let y₁ := flatLayerSet D' r_rem q y z₁
    have hy₁ : ∀ j, y₁ j ∈ Set.Icc a b := flatLayerSet_mem_box_eclf r_rem q hy hz₁
    have h1 := hW_sc (fun idx ↦ Fin.append y₁ u₁ (e.symm idx))
      (fun idx ↦ Fin.append y₁ u₂ (e.symm idx))
      (fun idx ↦ append_mem_box hy₁ hu₁ (e.symm idx))
      (fun idx ↦ append_mem_box hy₁ hu₂ (e.symm idx))
    have hmid_eq : (fun idx ↦ (Fin.append y₁ u₁ (e.symm idx) +
        Fin.append y₁ u₂ (e.symm idx)) / 2) =
        (fun idx ↦ Fin.append y₁ (fun j ↦ (u₁ j + u₂ j) / 2) (e.symm idx)) := by
      funext idx
      have hm := congrFun (append_midpoint y₁ y₁ u₁ u₂) (e.symm idx)
      have hys : (fun j ↦ (y₁ j + y₁ j) / 2) = y₁ := by funext j; ring
      rw [hys] at hm; exact hm
    have hsq : (∑ idx : Fin (flatDim D (m_cut + 1 + r_rem)),
        (Fin.append y₁ u₁ (e.symm idx) - Fin.append y₁ u₂ (e.symm idx)) ^ 2) =
        ∑ j : Fin (flatDim D m_cut), (u₁ j - u₂ j) ^ 2 := by
      rw [e.symm.sum_comp (fun k ↦ (Fin.append y₁ u₁ k - Fin.append y₁ u₂ k) ^ 2),
        sum_sq_append]
      have hy0 : ∑ j : Fin (flatDim D' r_rem), (y₁ j - y₁ j) ^ 2 = 0 := by simp
      rw [hy0, zero_add]
    dsimp only [W_u1, m_cut] at h1 hmid_eq hsq ⊢
    rw [hmid_eq, hsq] at h1; exact h1
  have hWu1_X : ExpLayerCrossLipOn D a b ℓ_cur γ (K₀ * L₀ - 1) W_u1 := by
    intro i j hji him u₀ hu₀ w₁ w₂ hw₁ hw₂ s₁ s₂ hs₁ hs₂
    let y₁ := flatLayerSet D' r_rem q y z₁
    have hy₁ : ∀ k, y₁ k ∈ Set.Icc a b := flatLayerSet_mem_box_eclf r_rem q hy hz₁
    have heq : ∀ (a₁ : Fin (D i) → ℝ) (a₂ : Fin (D j) → ℝ),
        W_u1 (flatLayerSet D m_cut i (flatLayerSet D m_cut j u₀ a₂) a₁) =
        W (flatLayerSet D (m_cut + 1 + r_rem) i
          (flatLayerSet D (m_cut + 1 + r_rem) j
            (fun idx ↦ Fin.append y₁ u₀ (e.symm idx)) a₂) a₁) := by
      intro a₁ a₂; dsimp only [W_u1, e]
      rw [flatRangeSplit_outer_set_eclf D m_cut r_rem i him,
        flatRangeSplit_outer_set_eclf D m_cut r_rem j (hji.le.trans him)]
    rw [heq w₂ s₂, heq w₁ s₂, heq w₂ s₁, heq w₁ s₁]
    exact hX i j hji (by omega)
      (fun idx ↦ Fin.append y₁ u₀ (e.symm idx))
      (fun idx ↦ append_mem_box hy₁ hu₀ (e.symm idx)) w₁ w₂ hw₁ hw₂ s₁ s₂ hs₁ hs₂
  have hhu1_F : ExpLayerForceLipOn D a b Λ₀ γ (K₀ * L₀ - 1) h_u1 := by
    intro j hjm u₀ hu₀ s₁ s₂ hs₁ hs₂
    let y₁ := flatLayerSet D' r_rem q y z₁
    have hy₁ : ∀ k, y₁ k ∈ Set.Icc a b := flatLayerSet_mem_box_eclf r_rem q hy hz₁
    dsimp only [h_u1, e]
    rw [flatRangeSplit_outer_set_eclf D m_cut r_rem j hjm,
      flatRangeSplit_outer_set_eclf D m_cut r_rem j hjm]
    exact hF j (by omega)
      (fun idx ↦ Fin.append y₁ u₀ (e.symm idx))
      (fun idx ↦ append_mem_box hy₁ hu₀ (e.symm idx)) s₁ s₂ hs₁ hs₂
  have hvar_raw := superShell_var_decay_eclf hlt hκ hℓ hΛ hγ0 hγ1 hK₀_ge2 hL₀_ge1
    hWu1_c hhu1_c hWu1_sc hWu1_X hhu1_F
    (fun u hu ↦ hh_bd _ (fun idx ↦ append_mem_box
      (flatLayerSet_mem_box_eclf r_rem q hy hz₁) hu (e.symm idx)))
    (K₀ - 1) (by omega) (by omega)
  have hr_top_eq : (K₀ - (K₀ - 1)) * L₀ - 1 = m_top := by
    have h1 : K₀ - (K₀ - 1) = 1 := by omega
    rw [h1, Nat.one_mul]
  let e_k_top := flatRangeSplitEquiv D m_lo ((K₀ - (K₀ - 1)) * L₀ - 1)
  have hm_eq_top : m_lo + 1 + ((K₀ - (K₀ - 1)) * L₀ - 1) = K₀ * L₀ - 1 := by
    rw [hr_top_eq]; exact hm_split
  let e_cast_top : Fin (flatDim D_top ((K₀ - (K₀ - 1)) * L₀ - 1)) ≃ Fin (flatDim D_top m_top) :=
    finCongr (by rw [hr_top_eq])
  have hpt_arg : ∀ (x : Fin (flatDim D_top m_top) → ℝ) (w : Fin (flatDim D m_lo) → ℝ)
      (idx : Fin (flatDim D (m_cut + 1 + r_rem))),
      Fin.append (fun j ↦ Fin.append y_cast1 x (e_mid_sp.symm j)) w
        (e_lo_sp.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm)
          (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))) =
      Fin.append (flatLayerSet D' r_rem q y z₁)
        (fun u_ix ↦ Fin.append (fun k ↦ x (e_cast_top k)) w
          (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) u_ix)))
        (e.symm idx) := by
    intro x w idx
    let Dy := flatDim D' r_rem
    let Dy_t := flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem
    let Dx := flatDim D_top m_top
    let Dw := flatDim D m_lo
    have hDy_t : Dy_t = Dy := by dsimp only [Dy_t, Dy]; rw [hDt_eq_D']
    have hidx_lt : idx.val < Dy + (Dx + Dw) := by
      have htot_d : flatDim D (m_cut + 1 + r_rem) = Dy + (Dx + Dw) := by
        dsimp only [Dy, Dx, Dw, D', D_top]
        rw [← flatDim_range_split_eq_eclf D m_cut r_rem]
        congr 1
        have h1 := (flatDim_range_split_eq_eclf D m_lo m_top).symm
        rwa [hm_split] at h1
      linarith [idx.isLt]
    by_cases h1 : idx.val < Dy
    · have hl : e_lo_sp.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm)
          (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx)) =
          Fin.castAdd Dw (e_mid_sp (Fin.castAdd Dx ⟨idx.val, by omega⟩)) := by
        ext; rfl
      have hr : e.symm idx = Fin.castAdd (flatDim D m_cut) ⟨idx.val, h1⟩ := by
        ext; rfl
      rw [hl, hr, Fin.append_left, e_mid_sp.symm_apply_apply, Fin.append_left, Fin.append_left]
      dsimp only [y_cast1]; rfl
    · have h1_ge : Dy ≤ idx.val := Nat.le_of_not_lt h1
      by_cases h2 : idx.val < Dy + Dx
      · have hx_lt : idx.val - Dy < Dx := by omega
        have hl : e_lo_sp.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm)
            (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx)) =
            Fin.castAdd Dw (e_mid_sp (Fin.natAdd Dy_t ⟨idx.val - Dy, hx_lt⟩)) := by
          ext
          simp only [e_lo_sp, e_mid_sp, val_flatRangeSplitEquiv_symm_eclf,
            val_flatRangeSplitEquiv_eclf, Fin.val_cast, Fin.val_castAdd,
            Fin.val_natAdd, hDy_t]
          omega
        have hmc_lt : idx.val - Dy < flatDim D m_cut := by
          have h1' := (flatDim_range_split_eq_eclf D m_lo m_top).symm
          rw [hm_split] at h1'; dsimp only [Dx, Dw, D_top] at *; omega
        have hr : e.symm idx = Fin.natAdd Dy ⟨idx.val - Dy, hmc_lt⟩ := by
          ext; simp only [e, val_flatRangeSplitEquiv_symm_eclf, Fin.val_natAdd, Dy]; omega
        have hr_in : e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm)
            ⟨idx.val - Dy, hmc_lt⟩) =
            Fin.castAdd Dw (e_cast_top.symm ⟨idx.val - Dy, hx_lt⟩) := by
          ext; rfl
        rw [hl, hr, Fin.append_left, e_mid_sp.symm_apply_apply, Fin.append_right,
          Fin.append_right, hr_in, Fin.append_left, e_cast_top.apply_symm_apply]
      · have h2_ge : Dy + Dx ≤ idx.val := Nat.le_of_not_lt h2
        have hw_lt : idx.val - (Dy + Dx) < Dw := by omega
        have hmid_d : flatDim D_top (m_top + 1 + r_rem) = Dy + Dx := by
          have hsp := (flatDim_range_split_eq_eclf D_top m_top r_rem).symm
          rwa [hDt_eq_D'] at hsp
        have hl : e_lo_sp.symm (Fin.cast (congrArg (flatDim D) hm_ass.symm)
            (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx)) =
            Fin.natAdd (flatDim D_top (m_top + 1 + r_rem)) ⟨idx.val - (Dy + Dx), hw_lt⟩ := by
          ext
          simp only [e_lo_sp, val_flatRangeSplitEquiv_symm_eclf, Fin.val_cast,
            Fin.val_natAdd, hmid_d]
          omega
        have hmc_lt : idx.val - Dy < flatDim D m_cut := by
          have h1' := (flatDim_range_split_eq_eclf D m_lo m_top).symm
          rw [hm_split] at h1'; dsimp only [Dx, Dw, D_top] at *; omega
        have hr : e.symm idx = Fin.natAdd Dy ⟨idx.val - Dy, hmc_lt⟩ := by
          ext; simp only [e, val_flatRangeSplitEquiv_symm_eclf, Fin.val_natAdd, Dy]; omega
        have hdx_k : flatDim D_top ((K₀ - (K₀ - 1)) * L₀ - 1) = Dx := by rw [hr_top_eq]
        have hr_in : e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm)
            ⟨idx.val - Dy, hmc_lt⟩) =
            Fin.natAdd (flatDim D_top ((K₀ - (K₀ - 1)) * L₀ - 1))
              ⟨idx.val - (Dy + Dx), hw_lt⟩ := by
          ext
          simp only [e_k_top, val_flatRangeSplitEquiv_symm_eclf, Fin.val_cast,
            Fin.val_natAdd, hdx_k]
          omega
        rw [hl, hr, Fin.append_right, Fin.append_right, hr_in, Fin.append_right]
  have hpt_W : ∀ (x : Fin (flatDim D_top m_top) → ℝ) (w : Fin (flatDim D m_lo) → ℝ),
      W_sp2 (fun idx ↦ Fin.append (fun j ↦ Fin.append y_cast1 x (e_mid_sp.symm j)) w
        (e_lo_sp.symm idx)) =
      W_u1 (fun idx ↦ Fin.append (fun k ↦ x (e_cast_top k)) w
        (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))) :=
    fun x w ↦ congrArg W (funext (hpt_arg x w))
  have hpt_h : ∀ (x : Fin (flatDim D_top m_top) → ℝ) (w : Fin (flatDim D m_lo) → ℝ),
      h_sp2 (fun idx ↦ Fin.append (fun j ↦ Fin.append y_cast1 x (e_mid_sp.symm j)) w
        (e_lo_sp.symm idx)) =
      h_u1 (fun idx ↦ Fin.append (fun k ↦ x (e_cast_top k)) w
        (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))) :=
    fun x w ↦ congrArg h (funext (hpt_arg x w))
  have hre1 := boxProbExpect_reindex hlt.le e_cast_top (W := A_top1)
    (φ := fun x ↦ F_top1 x ^ 2) hA1_c (hF1_c.pow 2)
  have hre2 := boxProbExpect_reindex hlt.le e_cast_top (W := A_top1)
    (φ := F_top1) hA1_c hF1_c
  rw [← hre1, ← hre2]
  have hA_re : (fun x : Fin (flatDim D_top ((K₀ - (K₀ - 1)) * L₀ - 1)) → ℝ ↦
      A_top1 (fun j ↦ x (e_cast_top.symm j))) =
      outerBlockMarginalNegLog D a b m_lo ((K₀ - (K₀ - 1)) * L₀ - 1)
        (fun z ↦ W_u1 (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))) := by
    funext x; unfold outerBlockMarginalNegLog
    dsimp only [A_top1]
    refine congrArg (boxFreeEnergy (flatDim D m_lo) a b) (funext fun w ↦ ?_)
    rw [hpt_W]
    rfl
  have hF_re : (fun x : Fin (flatDim D_top ((K₀ - (K₀ - 1)) * L₀ - 1)) → ℝ ↦
      F_top1 (fun j ↦ x (e_cast_top.symm j))) =
      (fun x ↦ boxProbExpect (flatDim D m_lo) a b
        (fun w ↦ W_u1 (fun idx ↦ Fin.append x w
          (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))))
        (fun w ↦ h_u1 (fun idx ↦ Fin.append x w
          (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))))) := by
    funext x; dsimp only [F_top1]
    simp_rw [hpt_W, hpt_h]
    rfl
  have hF2_re : (fun x : Fin (flatDim D_top ((K₀ - (K₀ - 1)) * L₀ - 1)) → ℝ ↦
      (F_top1 (fun j ↦ x (e_cast_top.symm j))) ^ 2) =
      (fun x ↦ (boxProbExpect (flatDim D m_lo) a b
        (fun w ↦ W_u1 (fun idx ↦ Fin.append x w
          (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))))
        (fun w ↦ h_u1 (fun idx ↦ Fin.append x w
          (e_k_top.symm (Fin.cast (congrArg (flatDim D) hm_eq_top.symm) idx))))) ^ 2) := by
    funext x; exact congrArg (· ^ 2) (congrFun hF_re x)
  rw [hA_re, hF2_re, hF_re]
  exact hvar_raw

private lemma macroBlock_topSlice_obs_lip_eclf
    {D : ℕ → ℕ} {a b κ ℓ_cur Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ_cur)
    (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {L₀ m_lo m_top r_rem q : ℕ}
    (hm_top_L0 : m_top + 1 = L₀) (hq : q ≤ r_rem)
    {D' : ℕ → ℕ}
    (hDt_eq_D' : (fun p ↦ D (m_lo + 1 + (m_top + 1 + p))) = D')
    {W_sp2 h_sp2 : (Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) → ℝ) → ℝ}
    (hW_sp2_c : Continuous W_sp2) (hh_sp2_c : Continuous h_sp2)
    (hW_sp2_sc : MidConvexOn (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) a b W_sp2 κ)
    (hW_sp2_X : ExpLayerCrossLipOn D a b ℓ_cur γ (m_lo + 1 + (m_top + 1 + r_rem)) W_sp2)
    (hh_sp2_F : ExpLayerForceLipOn D a b Λ₀ γ (m_lo + 1 + (m_top + 1 + r_rem)) h_sp2)
    (y : Fin (flatDim D' r_rem) → ℝ) (hy : ∀ idx, y idx ∈ Set.Icc a b)
    (z₁ z₂ : Fin (D' q) → ℝ)
    (hz₁ : ∀ i, z₁ i ∈ Set.Icc a b) (hz₂ : ∀ i, z₂ i ∈ Set.Icc a b)
    (x : Fin (flatDim (fun p ↦ D (m_lo + 1 + p)) m_top) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc a b) :
    let D_top : ℕ → ℕ := fun p ↦ D (m_lo + 1 + p)
    let e_mid_sp := flatRangeSplitEquiv D_top m_top r_rem
    let e_lo_sp := flatRangeSplitEquiv D m_lo (m_top + 1 + r_rem)
    let y_cast : (Fin (D' q) → ℝ) → Fin (flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem) → ℝ :=
      fun z₀ idx ↦ flatLayerSet D' r_rem q y z₀ (Fin.cast (by rw [hDt_eq_D']) idx)
    let F_top : (Fin (D' q) → ℝ) → ℝ :=
      fun z₀ ↦ boxProbExpect (flatDim D m_lo) a b
        (fun w ↦ W_sp2 (fun idx ↦ Fin.append
          (fun j ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm j)) w (e_lo_sp.symm idx)))
        (fun w ↦ h_sp2 (fun idx ↦ Fin.append
          (fun j ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm j)) w (e_lo_sp.symm idx)))
    let L_w := Λ₀ / Real.sqrt (1 - γ ^ 2)
    let L_skip := (1 + ℓ_cur / ((1 - γ ^ 2) * κ)) * L_w * γ ^ L₀
    |F_top z₁ - F_top z₂| ≤
      L_skip * γ ^ q * Real.sqrt (∑ i : Fin (D' q), (z₁ i - z₂ i) ^ 2) := by
  intro D_top e_mid_sp e_lo_sp y_cast F_top L_w L_skip
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hLw_nn : 0 ≤ L_w := div_nonneg hΛ (Real.sqrt_nonneg _)
  obtain ⟨hsingle_sp2, _⟩ := expLayerCross_block_mixed_le hℓ hγ0 hγ1 hW_sp2_X
  have hy_cast_eq : ∀ z₀ : Fin (D' q) → ℝ,
      y_cast z₀ = flatLayerSet (fun p ↦ D_top (m_top + 1 + p)) r_rem q
        (fun idx ↦ y (Fin.cast (by rw [hDt_eq_D']) idx))
        (fun i ↦ z₀ (Fin.cast (congrFun hDt_eq_D' q) i)) := by
    intro z₀; dsimp only [y_cast]
    have hgen : ∀ (Da : ℕ → ℕ) (ha : Da = D'),
        (fun idx : Fin (flatDim Da r_rem) ↦
          flatLayerSet D' r_rem q y z₀ (Fin.cast (by rw [ha]) idx)) =
        flatLayerSet Da r_rem q (fun k ↦ y (Fin.cast (by rw [ha]) k))
          (fun i ↦ z₀ (Fin.cast (by rw [ha]) i)) := by
      intro Da ha; subst ha; rfl
    exact hgen (fun p ↦ D_top (m_top + 1 + p)) hDt_eq_D'
  have hy_cast_box : ∀ {z₀ : Fin (D' q) → ℝ}, (∀ i, z₀ i ∈ Set.Icc a b) →
      ∀ idx, y_cast z₀ idx ∈ Set.Icc a b := fun {z₀} hz₀ idx ↦
    flatLayerSet_mem_box_eclf r_rem q hy hz₀ _
  let dz := Real.sqrt (∑ i : Fin (D' q), (z₁ i - z₂ i) ^ 2)
  let z₁_sp : Fin (D_top (m_top + 1 + q)) → ℝ :=
    fun i ↦ z₁ (Fin.cast (congrFun hDt_eq_D' q) i)
  let z₂_sp : Fin (D_top (m_top + 1 + q)) → ℝ :=
    fun i ↦ z₂ (Fin.cast (congrFun hDt_eq_D' q) i)
  have hdz_eq : Real.sqrt (∑ i : Fin (D_top (m_top + 1 + q)), (z₁_sp i - z₂_sp i) ^ 2) = dz := by
    dsimp only [dz, z₁_sp, z₂_sp]
    congr 1
    have hh : D_top (m_top + 1 + q) = D' q := congrFun hDt_eq_D' q
    rw [← (finCongr hh).sum_comp (fun j ↦ (z₁ j - z₂ j) ^ 2)]
    rfl
  let mid_vec : (Fin (D' q) → ℝ) →
      Fin (flatDim (fun q ↦ D (m_lo + 1 + q)) (m_top + 1 + r_rem)) → ℝ :=
    fun z₀ j ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm j)
  have hmid_set : ∀ z₀ : Fin (D' q) → ℝ,
      let z₀_sp : Fin (D_top (m_top + 1 + q)) → ℝ :=
        fun i ↦ z₀ (Fin.cast (congrFun hDt_eq_D' q) i)
      mid_vec z₀ = flatLayerSet D_top (m_top + 1 + r_rem) (m_top + 1 + q)
        (mid_vec (flatLayerProj D' r_rem q y)) z₀_sp := by
    intro z₀ z₀_sp
    let y_top_base : Fin (flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem) → ℝ :=
      fun k ↦ y (Fin.cast (by rw [hDt_eq_D']) k)
    have h1 : mid_vec z₀ = fun j ↦ Fin.append
        (flatLayerSet (fun p ↦ D_top (m_top + 1 + p)) r_rem q y_top_base z₀_sp) x
        ((flatRangeSplitEquiv D_top m_top r_rem).symm j) := by
      funext j; dsimp only [mid_vec, e_mid_sp]
      rw [hy_cast_eq z₀]
    have h0 : mid_vec (flatLayerProj D' r_rem q y) = fun j ↦ Fin.append y_top_base x
        ((flatRangeSplitEquiv D_top m_top r_rem).symm j) := by
      funext j; dsimp only [mid_vec, y_cast, e_mid_sp]
      rw [flatLayerSet_self_eclf D' r_rem q y]
    rw [h1, h0]
    exact flatRangeSplit_inner_set_eclf D_top m_top r_rem q hq y_top_base x z₀_sp
  have htwo := boxProbExpect_two_density_two_obs_le_eclf
    (a := a) (b := b) (κ := κ)
    (Δ_W := (ℓ_cur / (1 - γ ^ 2)) * γ ^ L₀ * γ ^ q * dz)
    (L_w := L_w)
    (Δ_h := L_w * γ ^ L₀ * γ ^ q * dz)
    hlt hκ
    (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hℓ h1m_pos.le) (pow_nonneg hγ0 L₀))
      (pow_nonneg hγ0 q)) (Real.sqrt_nonneg _))
    hLw_nn (flatDim D m_lo)
    (W₀ := fun w ↦ W_sp2 (fun idx ↦ Fin.append (mid_vec z₂) w (e_lo_sp.symm idx)))
    (W₁ := fun w ↦ W_sp2 (fun idx ↦ Fin.append (mid_vec z₁) w (e_lo_sp.symm idx)))
    (h₀ := fun w ↦ h_sp2 (fun idx ↦ Fin.append (mid_vec z₂) w (e_lo_sp.symm idx)))
    (h₁ := fun w ↦ h_sp2 (fun idx ↦ Fin.append (mid_vec z₁) w (e_lo_sp.symm idx)))
    (hW_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := mid_vec z₂)).prodMk continuous_id))))
    (hW_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := mid_vec z₁)).prodMk continuous_id))))
    (hh_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := mid_vec z₂)).prodMk continuous_id))))
    (hh_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := mid_vec z₁)).prodMk continuous_id))))
    (fun w₁ w₂ hw₁ hw₂ ↦ by
      have hm_box : ∀ j, mid_vec z₂ j ∈ Set.Icc a b :=
        fun j ↦ append_mem_box (hy_cast_box hz₂) hx (e_mid_sp.symm j)
      have h1 := hW_sp2_sc (fun idx ↦ Fin.append (mid_vec z₂) w₁ (e_lo_sp.symm idx))
        (fun idx ↦ Fin.append (mid_vec z₂) w₂ (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm_box hw₁ (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm_box hw₂ (e_lo_sp.symm idx))
      have hmid_eq : (fun idx ↦ (Fin.append (mid_vec z₂) w₁ (e_lo_sp.symm idx) +
          Fin.append (mid_vec z₂) w₂ (e_lo_sp.symm idx)) / 2) =
          (fun idx ↦ Fin.append (mid_vec z₂) (fun j ↦ (w₁ j + w₂ j) / 2) (e_lo_sp.symm idx)) := by
        funext idx
        have hm := congrFun (append_midpoint (mid_vec z₂) (mid_vec z₂) w₁ w₂) (e_lo_sp.symm idx)
        have hms : (fun j ↦ (mid_vec z₂ j + mid_vec z₂ j) / 2) = mid_vec z₂ := by funext j; ring
        rw [hms] at hm; exact hm
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))),
          (Fin.append (mid_vec z₂) w₁ (e_lo_sp.symm idx) -
            Fin.append (mid_vec z₂) w₂ (e_lo_sp.symm idx)) ^ 2) =
          ∑ j : Fin (flatDim D m_lo), (w₁ j - w₂ j) ^ 2 := by
        rw [e_lo_sp.symm.sum_comp (fun k ↦ (Fin.append (mid_vec z₂) w₁ k -
          Fin.append (mid_vec z₂) w₂ k) ^ 2), sum_sq_append]
        have hm0 : ∑ j : Fin (flatDim D_top (m_top + 1 + r_rem)),
            (mid_vec z₂ j - mid_vec z₂ j) ^ 2 = 0 := by simp
        rw [hm0, zero_add]
      rw [hmid_eq, hsq] at h1; exact h1)
    (fun w₁ w₂ hw₁ hw₂ ↦ by
      have hm_box : ∀ j, mid_vec z₁ j ∈ Set.Icc a b :=
        fun j ↦ append_mem_box (hy_cast_box hz₁) hx (e_mid_sp.symm j)
      have h1 := hW_sp2_sc (fun idx ↦ Fin.append (mid_vec z₁) w₁ (e_lo_sp.symm idx))
        (fun idx ↦ Fin.append (mid_vec z₁) w₂ (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm_box hw₁ (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm_box hw₂ (e_lo_sp.symm idx))
      have hmid_eq : (fun idx ↦ (Fin.append (mid_vec z₁) w₁ (e_lo_sp.symm idx) +
          Fin.append (mid_vec z₁) w₂ (e_lo_sp.symm idx)) / 2) =
          (fun idx ↦ Fin.append (mid_vec z₁) (fun j ↦ (w₁ j + w₂ j) / 2) (e_lo_sp.symm idx)) := by
        funext idx
        have hm := congrFun (append_midpoint (mid_vec z₁) (mid_vec z₁) w₁ w₂) (e_lo_sp.symm idx)
        have hms : (fun j ↦ (mid_vec z₁ j + mid_vec z₁ j) / 2) = mid_vec z₁ := by funext j; ring
        rw [hms] at hm; exact hm
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))),
          (Fin.append (mid_vec z₁) w₁ (e_lo_sp.symm idx) -
            Fin.append (mid_vec z₁) w₂ (e_lo_sp.symm idx)) ^ 2) =
          ∑ j : Fin (flatDim D m_lo), (w₁ j - w₂ j) ^ 2 := by
        rw [e_lo_sp.symm.sum_comp (fun k ↦ (Fin.append (mid_vec z₁) w₁ k -
          Fin.append (mid_vec z₁) w₂ k) ^ 2), sum_sq_append]
        have hm0 : ∑ j : Fin (flatDim D_top (m_top + 1 + r_rem)),
            (mid_vec z₁ j - mid_vec z₁ j) ^ 2 = 0 := by simp
        rw [hm0, zero_add]
      rw [hmid_eq, hsq] at h1; exact h1)
    (fun w w' hw hw' ↦ by
      have hm0_box : ∀ j, mid_vec (flatLayerProj D' r_rem q y) j ∈ Set.Icc a b :=
        fun j ↦ append_mem_box (hy_cast_box (flatLayerProj_mem_box_eclf r_rem q hq hy)) hx
          (e_mid_sp.symm j)
      have hb := hsingle_sp2 (m_top + 1 + q) (Nat.add_le_add_left hq _)
        (mid_vec (flatLayerProj D' r_rem q y)) hm0_box
        z₂_sp z₁_sp (fun i ↦ hz₂ _) (fun i ↦ hz₁ _) w' w hw' hw
      have hexpL : γ ^ (m_top + 1 + q) = γ ^ L₀ * γ ^ q := by rw [hm_top_L0, pow_add]
      rw [← hmid_set z₁, ← hmid_set z₂, hexpL, hdz_eq] at hb
      have hcoef : ℓ_cur / Real.sqrt (1 - γ ^ 2) ≤ ℓ_cur / (1 - γ ^ 2) := by
        have h1 : 1 - γ ^ 2 ≤ Real.sqrt (1 - γ ^ 2) := by
          have hsq : (1 - γ ^ 2) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq h1m_pos.le] at hrt
        exact div_le_div_of_nonneg_left hℓ h1m_pos h1
      refine hb.trans ?_
      have hdz_nn : 0 ≤ dz := Real.sqrt_nonneg _
      have hdw_nn : 0 ≤ Real.sqrt (∑ j : Fin (flatDim D m_lo), (w j - w' j) ^ 2) :=
        Real.sqrt_nonneg _
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef
            (mul_nonneg (pow_nonneg hγ0 L₀) (pow_nonneg hγ0 q)))
          hdz_nn)
        hdw_nn
      exact hm.trans_eq (by ring))
    (fun w w' hw hw' ↦ by
      have hm_box : ∀ j, mid_vec z₂ j ∈ Set.Icc a b :=
        fun j ↦ append_mem_box (hy_cast_box hz₂) hx (e_mid_sp.symm j)
      have hfl := expLayerForce_block_lip_le hΛ hγ0 hγ1 (m₁ := 0) hh_sp2_F
        (z := fun idx ↦ Fin.append (mid_vec z₂) w' (e_lo_sp.symm idx))
        (z' := fun idx ↦ Fin.append (mid_vec z₂) w (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm_box hw' (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm_box hw (e_lo_sp.symm idx))
        (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
      rw [pow_zero, mul_one] at hfl
      have hsq : (∑ idx : Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))),
          (Fin.append (mid_vec z₂) w (e_lo_sp.symm idx) -
            Fin.append (mid_vec z₂) w' (e_lo_sp.symm idx)) ^ 2) =
          ∑ j : Fin (flatDim D m_lo), (w j - w' j) ^ 2 := by
        rw [e_lo_sp.symm.sum_comp (fun k ↦ (Fin.append (mid_vec z₂) w k -
          Fin.append (mid_vec z₂) w' k) ^ 2), sum_sq_append]
        have hm0 : ∑ j : Fin (flatDim D_top (m_top + 1 + r_rem)),
            (mid_vec z₂ j - mid_vec z₂ j) ^ 2 = 0 := by simp
        rw [hm0, zero_add]
      rw [hsq] at hfl; exact hfl)
    (fun w hw ↦ by
      have hm0_box : ∀ j, mid_vec (flatLayerProj D' r_rem q y) j ∈ Set.Icc a b :=
        fun j ↦ append_mem_box (hy_cast_box (flatLayerProj_mem_box_eclf r_rem q hq hy)) hx
          (e_mid_sp.symm j)
      have hset_w : ∀ z₀ : Fin (D' q) → ℝ,
          let z₀_sp : Fin (D_top (m_top + 1 + q)) → ℝ :=
            fun i ↦ z₀ (Fin.cast (congrFun hDt_eq_D' q) i)
          (fun idx ↦ Fin.append (mid_vec z₀) w (e_lo_sp.symm idx)) =
          flatLayerSet D (m_lo + 1 + (m_top + 1 + r_rem)) (m_lo + 1 + (m_top + 1 + q))
            (fun idx ↦ Fin.append (mid_vec (flatLayerProj D' r_rem q y)) w (e_lo_sp.symm idx))
            z₀_sp := by
        intro z₀ z₀_sp
        rw [hmid_set z₀]
        exact flatRangeSplit_inner_set_eclf D m_lo (m_top + 1 + r_rem) (m_top + 1 + q)
          (Nat.add_le_add_left hq _) (mid_vec (flatLayerProj D' r_rem q y)) w z₀_sp
      rw [hset_w z₁, hset_w z₂]
      have hfl := hh_sp2_F (m_lo + 1 + (m_top + 1 + q)) (by omega)
        (fun idx ↦ Fin.append (mid_vec (flatLayerProj D' r_rem q y)) w (e_lo_sp.symm idx))
        (fun idx ↦ append_mem_box hm0_box hw (e_lo_sp.symm idx))
        z₂_sp z₁_sp (fun i ↦ hz₂ _) (fun i ↦ hz₁ _)
      rw [hdz_eq] at hfl
      have hpow_le : γ ^ (m_lo + 1 + (m_top + 1 + q)) ≤ γ ^ L₀ * γ ^ q :=
        (pow_le_pow_of_le_one hγ0 hγ1.le (by omega)).trans_eq (pow_add γ L₀ q)
      have hΛ_le : Λ₀ ≤ L_w := by
        dsimp only [L_w]
        have hrt_le1 : Real.sqrt (1 - γ ^ 2) ≤ 1 := by
          have h1 : 1 - γ ^ 2 ≤ 1 := by nlinarith
          have hrt := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_one] at hrt
        exact (le_div_iff₀ (Real.sqrt_pos.mpr h1m_pos)).mpr
          ((mul_le_mul_of_nonneg_left hrt_le1 hΛ).trans_eq (mul_one Λ₀))
      have hdz_nn : 0 ≤ dz := Real.sqrt_nonneg _
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul hΛ_le hpow_le (pow_nonneg hγ0 (m_lo + 1 + (m_top + 1 + q))) hLw_nn)
        hdz_nn
      exact hfl.trans (hm.trans_eq (by ring)))
  dsimp only [F_top]
  refine htwo.trans_eq ?_
  dsimp only [L_skip, dz]
  field_simp [hκ.ne', h1m_pos.ne']

/-- **`ECLF2` (`macroBlock_expLayerForce_halving`).**
    Across one macro-block of `N_blk = expLayerMacroK R_cur γ * expLayerMacroL R_cur γ` integrated
    outer layers (`m_cut = N_blk - 1`, `ℓ_cur / κ ≤ R_cur`, `0 ≤ R_cur`, `0 < κ`, `0 ≤ γ < 1`),
    taking the conditional mean of any `ExpLayerForceLipOn` function `h` with constant `Λ₀` halves
    its `ExpLayerForceLipOn` constant to `Λ₀ / 2` on the remaining inner layers. -/
theorem macroBlock_expLayerForce_halving
    {D : ℕ → ℕ} {a b κ ℓ_cur R_cur Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ_cur) (hR : 0 ≤ R_cur)
    (hrat : ℓ_cur / κ ≤ R_cur) (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r_rem : ℕ) :
    let K₀ := expLayerMacroK R_cur γ
    let L₀ := expLayerMacroL R_cur γ
    let m_cut := K₀ * L₀ - 1
    let D' : ℕ → ℕ := fun q ↦ D (m_cut + 1 + q)
    let e := flatRangeSplitEquiv D m_cut r_rem
    ∀ {W h : (Fin (flatDim D (m_cut + 1 + r_rem)) → ℝ) → ℝ},
      Continuous W → Continuous h →
      MidConvexOn (flatDim D (m_cut + 1 + r_rem)) a b W κ →
      ExpLayerCrossLipOn D a b ℓ_cur γ (m_cut + 1 + r_rem) W →
      ExpLayerForceLipOn D a b Λ₀ γ (m_cut + 1 + r_rem) h →
      ExpLayerForceLipOn D' a b (Λ₀ / 2) γ r_rem
        (fun y ↦ boxProbExpect (flatDim D m_cut) a b
          (fun u ↦ W (fun idx ↦ Fin.append y u (e.symm idx)))
          (fun u ↦ h (fun idx ↦ Fin.append y u (e.symm idx)))) := by
  intro K₀ L₀ m_cut D' e W h hW hh hW_sc hX hF
  have hK₀_ge2 : 2 ≤ K₀ := by unfold K₀ expLayerMacroK; dsimp only; omega
  have hL₀_ge1 : 1 ≤ L₀ := by unfold L₀ expLayerMacroL; dsimp only; omega
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  obtain ⟨Bh_raw, hBh_raw⟩ := (isCompact_univ_pi
    fun (_ : Fin (flatDim D (m_cut + 1 + r_rem))) ↦
      isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hh.continuousOn
  let Bh := max 0 Bh_raw
  have hh_bd : ∀ z : Fin (flatDim D (m_cut + 1 + r_rem)) → ℝ,
      (∀ idx, z idx ∈ Set.Icc a b) → |h z| ≤ Bh := fun z hz ↦ by
    have hm : z ∈ (Set.univ.pi fun _ ↦ Set.Icc a b) := fun idx _ ↦ hz idx
    have hb := hBh_raw z hm
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right 0 Bh_raw)
  let ℓ_eff := ℓ_cur + ℓ_cur ^ 2 * γ / ((1 - γ ^ 2) * κ)
  let ℓ_adj := ℓ_eff / (1 - γ ^ 2)
  let L_w := Λ₀ / Real.sqrt (1 - γ ^ 2)
  let L_skip := (1 + ℓ_cur / ((1 - γ ^ 2) * κ)) * L_w * γ ^ L₀
  let Q := 2 * ℓ_adj ^ 2 / (2 * ℓ_adj ^ 2 + κ ^ 2)
  have hℓ_eff_nn : 0 ≤ ℓ_eff :=
    add_nonneg hℓ (div_nonneg (mul_nonneg (sq_nonneg _) hγ0) (mul_pos h1m_pos hκ).le)
  have hℓ_adj_nn : 0 ≤ ℓ_adj := div_nonneg hℓ_eff_nn h1m_pos.le
  have hLw_nn : 0 ≤ L_w := div_nonneg hΛ (Real.sqrt_nonneg _)
  have hLs_nn : 0 ≤ L_skip :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one
      (div_nonneg hℓ (mul_pos h1m_pos hκ).le)) hLw_nn) (pow_nonneg hγ0 L₀)
  have hQ_nn : 0 ≤ Q := div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity)
  have hQ_le1 : Q ≤ 1 := by
    dsimp only [Q]; rw [div_le_one (by positivity)]; linarith [sq_nonneg κ]
  have hcoef_half := macroBlock_slope_ceiling_le_half_eclf hκ hℓ hR hrat hΛ hγ0 hγ1
  -- Now prove the Lipschitz bound of `v₀ ↦ g (flatLayerSet D' r_rem q y v₀)` via `LCS0`
  intro q hq y hy v v' hv hv'
  let G_fn : (Fin (D' q) → ℝ) → ℝ := fun v₀ ↦
    boxProbExpect (flatDim D m_cut) a b
      (fun u ↦ W (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y v₀) u (e.symm idx)))
      (fun u ↦ h (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y v₀) u (e.symm idx)))
  -- Split `m_cut` into `m_lo := (K₀ - 1) * L₀ - 1` and `m_top := L₀ - 1`
  let m_lo := (K₀ - 1) * L₀ - 1
  let m_top := L₀ - 1
  have hm_split : m_lo + 1 + m_top = m_cut := by
    have h1 : 0 < (K₀ - 1) * L₀ := Nat.mul_pos (by omega) (by omega)
    have h2 : (K₀ - 1) * L₀ + L₀ = K₀ * L₀ := by
      have hsub : (K₀ - 1) + 1 = K₀ := by omega
      calc (K₀ - 1) * L₀ + L₀ = (K₀ - 1) * L₀ + 1 * L₀ := by rw [Nat.one_mul]
        _ = K₀ * L₀ := by rw [← Nat.add_mul, hsub]
    dsimp only [m_lo, m_top, m_cut]; omega
  let D_top : ℕ → ℕ := fun p ↦ D (m_lo + 1 + p)
  refine abs_sub_le_of_local_quadratic
    (M := condMeanSlopeConst (D' q) a b κ (ℓ_adj * γ ^ q) Bh)
    (F := G_fn) ?_ v' v hv' hv
  intro z₁ z₂ hz₁ hz₂
  -- Rewrite `G_fn z₁` and `G_fn z₂` through `outerBlockMarginal_twoStep_eq_eclf`
  have hm_tot : (m_lo + 1 + m_top) + 1 + r_rem = m_cut + 1 + r_rem := by rw [hm_split]
  let W_sp : (Fin (flatDim D ((m_lo + 1 + m_top) + 1 + r_rem)) → ℝ) → ℝ :=
    fun z ↦ W (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
  let h_sp : (Fin (flatDim D ((m_lo + 1 + m_top) + 1 + r_rem)) → ℝ) → ℝ :=
    fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
  have hW_sp_c : Continuous W_sp :=
    hW.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_tot.symm))
  have hh_sp_c : Continuous h_sp :=
    hh.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_tot.symm))
  obtain ⟨_, hf_two_sp⟩ := outerBlockMarginal_twoStep_eq_eclf hlt m_lo m_top r_rem hW_sp_c hh_sp_c
  let D'' : ℕ → ℕ := fun p ↦ D ((m_lo + 1 + m_top) + 1 + p)
  have hD''_eq : D'' = D' := by funext p; dsimp only [D'', D']; rw [hm_split]
  have hDt_eq_D' : (fun p ↦ D_top (m_top + 1 + p)) = D' := by
    funext p; dsimp only [D_top, D']; congr 1; omega
  have hm_ass : m_lo + 1 + (m_top + 1 + r_rem) = (m_lo + 1 + m_top) + 1 + r_rem := by omega
  let W_sp2 : (Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) → ℝ) → ℝ :=
    fun z ↦ W_sp (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))
  let h_sp2 : (Fin (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) → ℝ) → ℝ :=
    fun z ↦ h_sp (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_ass.symm) idx))
  let e_mid_sp := flatRangeSplitEquiv D_top m_top r_rem
  let e_lo_sp := flatRangeSplitEquiv D m_lo (m_top + 1 + r_rem)
  let y_cast : (Fin (D' q) → ℝ) → Fin (flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem) → ℝ :=
    fun z₀ idx ↦ flatLayerSet D' r_rem q y z₀ (Fin.cast (by rw [hDt_eq_D']) idx)
  let A_top : (Fin (D' q) → ℝ) → (Fin (flatDim D_top m_top) → ℝ) → ℝ :=
    fun z₀ x ↦ outerBlockMarginalNegLog D a b m_lo (m_top + 1 + r_rem) W_sp2
      (fun idx ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm idx))
  let F_top : (Fin (D' q) → ℝ) → (Fin (flatDim D_top m_top) → ℝ) → ℝ :=
    fun z₀ x ↦ boxProbExpect (flatDim D m_lo) a b
      (fun w ↦ W_sp2 (fun idx ↦ Fin.append
        (fun j ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm j)) w (e_lo_sp.symm idx)))
      (fun w ↦ h_sp2 (fun idx ↦ Fin.append
        (fun j ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm j)) w (e_lo_sp.symm idx)))
  have hG_eq : ∀ z₀ : Fin (D' q) → ℝ,
      G_fn z₀ = boxProbExpect (flatDim D_top m_top) a b (A_top z₀) (F_top z₀) := by
    intro z₀
    let y_d2 : Fin (flatDim D'' r_rem) → ℝ :=
      fun idx ↦ flatLayerSet D' r_rem q y z₀ (Fin.cast (by rw [hD''_eq]) idx)
    have h1 := hf_two_sp y_d2
    have h2 : boxProbExpect (flatDim D (m_lo + 1 + m_top)) a b
        (fun xw ↦ W_sp (fun idx ↦ Fin.append y_d2 xw
          ((flatRangeSplitEquiv D (m_lo + 1 + m_top) r_rem).symm idx)))
        (fun xw ↦ h_sp (fun idx ↦ Fin.append y_d2 xw
          ((flatRangeSplitEquiv D (m_lo + 1 + m_top) r_rem).symm idx))) = G_fn z₀ := by
      have hre := boxProbExpect_reindex hlt.le
        (finCongr (congrArg (flatDim D) hm_split) :
          Fin (flatDim D (m_lo + 1 + m_top)) ≃ Fin (flatDim D m_cut))
        (W := fun u ↦ W (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y z₀) u (e.symm idx)))
        (φ := fun u ↦ h (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y z₀) u (e.symm idx)))
        (hW.comp ((continuous_precomp_equiv_eclf e).comp
          ((continuous_append_pair _ _).comp
            ((continuous_const (y := flatLayerSet D' r_rem q y z₀)).prodMk continuous_id))))
        (hh.comp ((continuous_precomp_equiv_eclf e).comp
          ((continuous_append_pair _ _).comp
            ((continuous_const (y := flatLayerSet D' r_rem q y z₀)).prodMk continuous_id))))
      dsimp only [G_fn]
      rw [← hre]
      have hvec : ∀ xw : Fin (flatDim D (m_lo + 1 + m_top)) → ℝ,
          (fun idx : Fin (flatDim D (m_cut + 1 + r_rem)) ↦
            Fin.append y_d2 xw
              ((flatRangeSplitEquiv D (m_lo + 1 + m_top) r_rem).symm
                (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))) =
          (fun idx ↦ Fin.append (flatLayerSet D' r_rem q y z₀)
            (fun j ↦ xw ((finCongr (congrArg (flatDim D) hm_split)).symm j))
            (e.symm idx)) := by
        intro xw; funext idx
        let Dy := flatDim D' r_rem
        have hDy2 : flatDim D'' r_rem = Dy := by rw [hD''_eq]
        by_cases hlt_i : idx.val < Dy
        · have hlt_d2 : idx.val < flatDim (fun q ↦ D ((m_lo + 1 + m_top) + 1 + q)) r_rem :=
            hDy2.symm ▸ hlt_i
          have hl : ((flatRangeSplitEquiv D (m_lo + 1 + m_top) r_rem).symm
              (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx)) =
              Fin.castAdd (flatDim D (m_lo + 1 + m_top)) ⟨idx.val, hlt_d2⟩ := by
            ext; rfl
          have hr : e.symm idx = Fin.castAdd (flatDim D m_cut) ⟨idx.val, hlt_i⟩ := by
            ext; rfl
          rw [hl, hr, Fin.append_left, Fin.append_left]; rfl
        · have hge_i : Dy ≤ idx.val := Nat.le_of_not_lt hlt_i
          have hrem : idx.val - Dy < flatDim D m_cut := by
            have := idx.isLt
            have hsp := (flatDim_range_split_eq_eclf D m_cut r_rem).symm
            dsimp only [Dy, D'] at *; omega
          have hrem_sp : idx.val - Dy < flatDim D (m_lo + 1 + m_top) := by
            have he : flatDim D m_cut = flatDim D (m_lo + 1 + m_top) :=
              congrArg (flatDim D) hm_split.symm
            omega
          have hl : ((flatRangeSplitEquiv D (m_lo + 1 + m_top) r_rem).symm
              (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx)) =
              Fin.natAdd (flatDim D'' r_rem)
                ⟨idx.val - Dy, hrem_sp⟩ := by
            ext
            simp only [flatRangeSplitEquiv, finCongr_symm, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd, hDy2]
            omega
          have hr : e.symm idx = Fin.natAdd Dy ⟨idx.val - Dy, hrem⟩ := by
            ext
            simp only [e, flatRangeSplitEquiv, finCongr_symm, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd]
            omega
          rw [hl, hr, Fin.append_right, Fin.append_right]; rfl
      dsimp only [W_sp, h_sp]
      simp_rw [hvec]
    rw [← h2, ← h1]
    dsimp only [A_top, F_top, W_sp2, h_sp2, e_mid_sp, e_lo_sp, y_d2, y_cast]
    simp_rw [Fin.cast_cast]
    rfl
  rw [hG_eq z₁, hG_eq z₂]
  have hW_sp_sc : MidConvexOn (flatDim D ((m_lo + 1 + m_top) + 1 + r_rem)) a b W_sp κ := by
    intro u₁ u₂ hu₁ hu₂
    have h1 := hW_sc (fun idx ↦ u₁ (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
      (fun idx ↦ u₂ (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
      (fun idx ↦ hu₁ _) (fun idx ↦ hu₂ _)
    have hsq : (∑ idx : Fin (flatDim D (m_cut + 1 + r_rem)),
        (u₁ (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx) -
          u₂ (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx)) ^ 2) =
        ∑ j : Fin (flatDim D ((m_lo + 1 + m_top) + 1 + r_rem)), (u₁ j - u₂ j) ^ 2 :=
      (finCongr (congrArg (flatDim D) hm_tot)).symm.sum_comp (fun j ↦ (u₁ j - u₂ j) ^ 2)
    rw [hsq] at h1; exact h1
  have hW_sp_X : ExpLayerCrossLipOn D a b ℓ_cur γ ((m_lo + 1 + m_top) + 1 + r_rem) W_sp :=
    expLayerCross_cast_eclf hm_tot hX
  have hh_sp_F : ExpLayerForceLipOn D a b Λ₀ γ ((m_lo + 1 + m_top) + 1 + r_rem) h_sp :=
    expLayerForce_cast_eclf hm_tot hF
  have hW_sp2_c : Continuous W_sp2 :=
    hW_sp_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_ass.symm))
  have hh_sp2_c : Continuous h_sp2 :=
    hh_sp_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_ass.symm))
  have hW_sp2_sc : MidConvexOn (flatDim D (m_lo + 1 + (m_top + 1 + r_rem))) a b W_sp2 κ :=
    midConvexOn_cast_eclf (congrArg (flatDim D) hm_ass) hW_sp_sc
  have hW_sp2_X : ExpLayerCrossLipOn D a b ℓ_cur γ (m_lo + 1 + (m_top + 1 + r_rem)) W_sp2 :=
    expLayerCross_cast_eclf hm_ass hW_sp_X
  have hh_sp2_F : ExpLayerForceLipOn D a b Λ₀ γ (m_lo + 1 + (m_top + 1 + r_rem)) h_sp2 :=
    expLayerForce_cast_eclf hm_ass hh_sp_F
  obtain ⟨hWml_c, hWml_sc, hWml_X⟩ := outerBlockMarginal_midConvex_and_expLayerCross
    hlt hκ hℓ hγ0 hγ1 m_lo (m_top + 1 + r_rem) hW_sp2_c hW_sp2_sc hW_sp2_X
  -- Split `|E_{A_top z₁}[F_top z₁] - E_{A_top z₂}[F_top z₂]|` at fixed integrand `F_top z₁`
  let mid_top := boxProbExpect (flatDim D_top m_top) a b (A_top z₂) (F_top z₁)
  have htri_top : |boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (F_top z₁) -
        boxProbExpect (flatDim D_top m_top) a b (A_top z₂) (F_top z₂)| ≤
      |boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (F_top z₁) - mid_top| +
        |mid_top - boxProbExpect (flatDim D_top m_top) a b (A_top z₂) (F_top z₂)| := by
    have heq : boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (F_top z₁) -
        boxProbExpect (flatDim D_top m_top) a b (A_top z₂) (F_top z₂) =
        (boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (F_top z₁) - mid_top) +
          (mid_top - boxProbExpect (flatDim D_top m_top) a b (A_top z₂) (F_top z₂)) := by ring
    rw [heq]; exact abs_add_le _ _
  have hy_cast_eq : ∀ z₀ : Fin (D' q) → ℝ,
      y_cast z₀ = flatLayerSet (fun p ↦ D_top (m_top + 1 + p)) r_rem q
        (fun idx ↦ y (Fin.cast (by rw [hDt_eq_D']) idx))
        (fun i ↦ z₀ (Fin.cast (by dsimp only [D_top, D']; congr 1; omega) i)) := by
    intro z₀
    dsimp only [y_cast]
    have hgen : ∀ (Da : ℕ → ℕ) (ha : Da = D'),
        (fun idx : Fin (flatDim Da r_rem) ↦
          flatLayerSet D' r_rem q y z₀ (Fin.cast (by rw [ha]) idx)) =
        flatLayerSet Da r_rem q (fun k ↦ y (Fin.cast (by rw [ha]) k))
          (fun i ↦ z₀ (Fin.cast (by rw [ha]) i)) := by
      intro Da ha; subst ha; rfl
    exact hgen (fun p ↦ D_top (m_top + 1 + p)) hDt_eq_D'
  have hy_cast_box : ∀ {z₀ : Fin (D' q) → ℝ}, (∀ i, z₀ i ∈ Set.Icc a b) →
      ∀ idx, y_cast z₀ idx ∈ Set.Icc a b := fun {z₀} hz₀ idx ↦
    flatLayerSet_mem_box_eclf r_rem q hy hz₀ _
  have hA_top_c : ∀ z₀ : Fin (D' q) → ℝ, Continuous (A_top z₀) := fun z₀ ↦
    hWml_c.comp ((continuous_pi fun idx ↦ continuous_apply (e_mid_sp.symm idx)).comp
      ((continuous_append_pair _ _).comp
        ((continuous_const (y := y_cast z₀)).prodMk continuous_id)))
  have hF_top_c : ∀ z₀ : Fin (D' q) → ℝ, Continuous (F_top z₀) := fun z₀ ↦ by
    have hmid_p : Continuous fun p : (Fin (flatDim D_top m_top) → ℝ) × (Fin (flatDim D m_lo) → ℝ) ↦
        (fun j : Fin (flatDim (fun q ↦ D (m_lo + 1 + q)) (m_top + 1 + r_rem)) ↦
          Fin.append (y_cast z₀) p.1 (e_mid_sp.symm j)) :=
      (continuous_precomp_equiv_eclf e_mid_sp).comp
        ((continuous_append_pair _ _).comp
          ((continuous_const (y := y_cast z₀)).prodMk continuous_fst))
    exact continuous_param_boxProbExpect_eclf hlt (flatDim D m_lo)
      (hW_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
        ((continuous_append_pair _ _).comp (hmid_p.prodMk continuous_snd))))
      (hh_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
        ((continuous_append_pair _ _).comp (hmid_p.prodMk continuous_snd))))
  have hF_top_bd : ∀ {z₀ : Fin (D' q) → ℝ}, (∀ i, z₀ i ∈ Set.Icc a b) →
      ∀ x : Fin (flatDim D_top m_top) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F_top z₀ x| ≤ Bh := by
    intro z₀ hz₀ x hx
    let yx_mid : Fin (flatDim (fun q ↦ D (m_lo + 1 + q)) (m_top + 1 + r_rem)) → ℝ :=
      fun j ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm j)
    have hWw : Continuous fun w : Fin (flatDim D m_lo) → ℝ ↦
        W_sp2 (fun idx ↦ Fin.append yx_mid w (e_lo_sp.symm idx)) :=
      hW_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
        ((continuous_append_pair _ _).comp ((continuous_const (y := yx_mid)).prodMk continuous_id)))
    have hhw : Continuous fun w : Fin (flatDim D m_lo) → ℝ ↦
        h_sp2 (fun idx ↦ Fin.append yx_mid w (e_lo_sp.symm idx)) :=
      hh_sp2_c.comp ((continuous_precomp_equiv_eclf e_lo_sp).comp
        ((continuous_append_pair _ _).comp ((continuous_const (y := yx_mid)).prodMk continuous_id)))
    dsimp only [F_top]
    rw [abs_le]
    constructor
    · have hm := boxProbExpect_mono hlt hWw continuous_const hhw (fun w hw ↦
        (abs_le.mp (hh_bd _ (fun idx ↦ append_mem_box
          (fun j ↦ append_mem_box (hy_cast_box hz₀) hx (e_mid_sp.symm j)) hw _))).1)
      rwa [boxProbExpect_const hlt hWw] at hm
    · have hm := boxProbExpect_mono hlt hWw hhw continuous_const (fun w hw ↦
        (abs_le.mp (hh_bd _ (fun idx ↦ append_mem_box
          (fun j ↦ append_mem_box (hy_cast_box hz₀) hx (e_mid_sp.symm j)) hw _))).2)
      rwa [boxProbExpect_const hlt hWw] at hm
  have hA_top_sc : ∀ {z₀ : Fin (D' q) → ℝ}, (∀ i, z₀ i ∈ Set.Icc a b) →
      ∀ x x' : Fin (flatDim D_top m_top) → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        A_top z₀ (fun i ↦ (x i + x' i) / 2) + 0 ≤
          ((A_top z₀ x + 0) + (A_top z₀ x' + 0)) / 2 -
            (κ / 8) * ∑ i : Fin (flatDim D_top m_top), (x i - x' i) ^ 2 := by
    intro z₀ hz₀ x x' hx hx'
    have h1 := hWml_sc (fun idx ↦ Fin.append (y_cast z₀) x (e_mid_sp.symm idx))
      (fun idx ↦ Fin.append (y_cast z₀) x' (e_mid_sp.symm idx))
      (fun idx ↦ append_mem_box (hy_cast_box hz₀) hx (e_mid_sp.symm idx))
      (fun idx ↦ append_mem_box (hy_cast_box hz₀) hx' (e_mid_sp.symm idx))
    have hmid_eq : (fun idx ↦ (Fin.append (y_cast z₀) x (e_mid_sp.symm idx) +
        Fin.append (y_cast z₀) x' (e_mid_sp.symm idx)) / 2) =
        (fun idx ↦ Fin.append (y_cast z₀) (fun i ↦ (x i + x' i) / 2) (e_mid_sp.symm idx)) := by
      funext idx
      have hm := congrFun (append_midpoint (y_cast z₀) (y_cast z₀) x x') (e_mid_sp.symm idx)
      have hys : (fun j ↦ (y_cast z₀ j + y_cast z₀ j) / 2) = y_cast z₀ := by funext j; ring
      rw [hys] at hm; exact hm
    have hsq : (∑ idx : Fin (flatDim D_top (m_top + 1 + r_rem)),
        (Fin.append (y_cast z₀) x (e_mid_sp.symm idx) -
          Fin.append (y_cast z₀) x' (e_mid_sp.symm idx)) ^ 2) =
        ∑ i : Fin (flatDim D_top m_top), (x i - x' i) ^ 2 := by
      rw [e_mid_sp.symm.sum_comp (fun k ↦ (Fin.append (y_cast z₀) x k -
        Fin.append (y_cast z₀) x' k) ^ 2), sum_sq_append]
      have hy0 : ∑ j : Fin (flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem),
          (y_cast z₀ j - y_cast z₀ j) ^ 2 = 0 := by simp
      rw [hy0, zero_add]
    dsimp only [A_top]
    rw [hmid_eq, hsq] at h1; linarith
  -- Cross-Lipschitz of `A_top` between `z₀, z₀'` and `x, x'`: `≤ ℓ_adj * γ ^ q`
  obtain ⟨hsingle_ml, _⟩ := expLayerCross_block_mixed_le hℓ_eff_nn hγ0 hγ1 hWml_X
  have hA_top_X : ∀ (u₁ u₂ : Fin (D' q) → ℝ),
      (∀ i, u₁ i ∈ Set.Icc a b) → (∀ i, u₂ i ∈ Set.Icc a b) →
      ∀ (x x' : Fin (flatDim D_top m_top) → ℝ),
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |(A_top u₂ x - A_top u₁ x) -
            (A_top u₂ x' - A_top u₁ x')| ≤
          (ℓ_adj * γ ^ q) * Real.sqrt (∑ i : Fin (D' q), (u₂ i - u₁ i) ^ 2) *
            Real.sqrt (∑ i : Fin (flatDim D_top m_top), (x i - x' i) ^ 2) := by
    intro u₁ u₂ hu₁ hu₂ x x' hx hx'
    have hD_top_eq : (fun p ↦ D_top (m_top + 1 + p)) = D' := by
      funext p; dsimp only [D_top, D']; congr 1; omega
    let y_top_base : Fin (flatDim (fun p ↦ D_top (m_top + 1 + p)) r_rem) → ℝ :=
      fun k ↦ y (Fin.cast (by rw [hD_top_eq]) k)
    let u₁_c : Fin (D_top (m_top + 1 + q)) → ℝ :=
      fun i ↦ u₁ (Fin.cast (by dsimp only [D_top, D']; congr 1; omega) i)
    let u₂_c : Fin (D_top (m_top + 1 + q)) → ℝ :=
      fun i ↦ u₂ (Fin.cast (by dsimp only [D_top, D']; congr 1; omega) i)
    have hb := hsingle_ml q hq y_top_base (fun k ↦ hy _) u₁_c u₂_c
      (fun i ↦ hu₁ _) (fun i ↦ hu₂ _) x' x hx' hx
    have halign : ∀ (u₀ : Fin (D' q) → ℝ),
        let u₀_c : Fin (D_top (m_top + 1 + q)) → ℝ :=
          fun i ↦ u₀ (Fin.cast (by dsimp only [D_top, D']; congr 1; omega) i)
        ∀ x₀ : Fin (flatDim D_top m_top) → ℝ,
          A_top u₀ x₀ = outerBlockMarginalNegLog D a b m_lo (m_top + 1 + r_rem) W_sp2
            (fun idx ↦ Fin.append
              (flatLayerSet (fun p ↦ D_top (m_top + 1 + p)) r_rem q y_top_base u₀_c) x₀
              (e_mid_sp.symm idx)) := by
      intro u₀ u₀_c x₀
      dsimp only [A_top, y_top_base, u₀_c]
      congr 1; funext idx
      rw [hy_cast_eq u₀]
    rw [halign u₂ x, halign u₁ x, halign u₂ x', halign u₁ x']
    have hdu_eq : (∑ i : Fin (D_top (m_top + 1 + q)), (u₂_c i - u₁_c i) ^ 2) =
        ∑ i : Fin (D' q), (u₂ i - u₁ i) ^ 2 := by
      have hh : D_top (m_top + 1 + q) = D' q := by dsimp only [D_top, D']; congr 1; omega
      rw [← (finCongr hh).sum_comp (fun j ↦ (u₂ j - u₁ j) ^ 2)]
      rfl
    rw [hdu_eq] at hb
    have hcoef_le : ℓ_eff / Real.sqrt (1 - γ ^ 2) ≤ ℓ_adj := by
      dsimp only [ℓ_adj]
      have h1 : 1 - γ ^ 2 ≤ Real.sqrt (1 - γ ^ 2) := by
        have hle1 : 1 - γ ^ 2 ≤ 1 := by nlinarith
        have hsq : (1 - γ ^ 2) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq h1m_pos.le] at hrt
      exact div_le_div_of_nonneg_left hℓ_eff_nn h1m_pos h1
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hγ0 q))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  -- Apply `CMS1` (`condMean_local_slope`) to the first piece
  have hcms := condMean_local_slope (D := flatDim D_top m_top) (D' := D' q)
    (a := a) (b := b) (κ := κ) (ℓ := ℓ_adj * γ ^ q) (Bu := Bh)
    (A := A_top) (E₀ := fun _ ↦ 0) (u := F_top z₁)
    hlt hκ (mul_nonneg hℓ_adj_nn (pow_nonneg hγ0 q))
    (fun z₀ ↦ (hA_top_c z₀).add continuous_const) (hF_top_c z₁)
    (fun z₀ hz₀ ↦ hA_top_sc hz₀) hA_top_X (hF_top_bd hz₁) z₁ z₂ hz₁ hz₂
  simp only [add_zero] at hcms
  have hvar_top :
      boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (fun x ↦ F_top z₁ x ^ 2) -
        (boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (F_top z₁)) ^ 2 ≤
      Q ^ (K₀ - 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ :=
    macroBlock_topSlice_var_le_eclf hlt hκ hℓ hΛ hγ0 hγ1 hK₀_ge2 hL₀_ge1 r_rem q
      hW hh hW_sc hX hF hh_bd y hy z₁ hz₁ (hA_top_c z₁) (hF_top_c z₁)
  have hm_top_L0 : m_top + 1 = L₀ := by dsimp only [m_top]; omega
  have hF_top_lip : ∀ x : Fin (flatDim D_top m_top) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      |F_top z₁ x - F_top z₂ x| ≤
        L_skip * γ ^ q * Real.sqrt (∑ i : Fin (D' q), (z₁ i - z₂ i) ^ 2) :=
    fun x hx ↦ macroBlock_topSlice_obs_lip_eclf hlt hκ hℓ hΛ hγ0 hγ1 hm_top_L0 hq hDt_eq_D'
      hW_sp2_c hh_sp2_c hW_sp2_sc hW_sp2_X hh_sp2_F y hy z₁ z₂ hz₁ hz₂ x hx
  have hdiff_2 : |mid_top - boxProbExpect (flatDim D_top m_top) a b (A_top z₂) (F_top z₂)| ≤
      L_skip * γ ^ q * Real.sqrt (∑ i : Fin (D' q), (z₁ i - z₂ i) ^ 2) := by
    dsimp only [mid_top]
    rw [← boxProbExpect_sub (φ := F_top z₁) (ψ := F_top z₂)
      (hA_top_c z₂) (hF_top_c z₁) (hF_top_c z₂), abs_le]
    constructor
    · have hm := boxProbExpect_mono hlt (hA_top_c z₂) continuous_const
        ((hF_top_c z₁).sub (hF_top_c z₂)) (fun x hx ↦ (abs_le.mp (hF_top_lip x hx)).1)
      rwa [boxProbExpect_const hlt (hA_top_c z₂)] at hm
    · have hm := boxProbExpect_mono hlt (hA_top_c z₂)
        ((hF_top_c z₁).sub (hF_top_c z₂)) continuous_const
        (fun x hx ↦ (abs_le.mp (hF_top_lip x hx)).2)
      rwa [boxProbExpect_const hlt (hA_top_c z₂)] at hm
  -- Combine `hcms`, `hvar_top`, `hdiff_2`, and `hcoef_half`!
  have hrt_var : Real.sqrt ((ℓ_adj * γ ^ q) ^ 2 / κ *
      (boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (fun x ↦ F_top z₁ x ^ 2) -
        (boxProbExpect (flatDim D_top m_top) a b (A_top z₁) (F_top z₁)) ^ 2)) ≤
      (ℓ_adj / Real.sqrt κ) *
        Real.sqrt (Q ^ (K₀ - 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ) * γ ^ q := by
    have hm := mul_le_mul_of_nonneg_left hvar_top
      (div_nonneg (sq_nonneg (ℓ_adj * γ ^ q)) hκ.le)
    have hrt := Real.sqrt_le_sqrt hm
    have heq : (ℓ_adj * γ ^ q) ^ 2 / κ *
        (Q ^ (K₀ - 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ) =
        ((ℓ_adj / Real.sqrt κ) * γ ^ q) ^ 2 *
          (Q ^ (K₀ - 1) * (L_w ^ 2 / κ) + 2 * L_skip ^ 2 / κ) := by
      conv_rhs => rw [mul_pow, div_pow, Real.sq_sqrt hκ.le]
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (div_nonneg hℓ_adj_nn (Real.sqrt_nonneg _)) (pow_nonneg hγ0 q))]
      at hrt
    refine hrt.trans_eq ?_; ring
  have hm_slope := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef_half (pow_nonneg hγ0 q))
    (Real.sqrt_nonneg (∑ i : Fin (D' q), (z₁ i - z₂ i) ^ 2))
  have hm_cms := mul_le_mul_of_nonneg_right hrt_var
    (Real.sqrt_nonneg (∑ i : Fin (D' q), (z₁ i - z₂ i) ^ 2))
  linarith

private lemma expLayerCross_convexCombo_eclf {D : ℕ → ℕ} {a b ℓ₀ γ s : ℝ} {M : ℕ}
    {W₀ W₁ : (Fin (flatDim D M) → ℝ) → ℝ}
    (h₀ : ExpLayerCrossLipOn D a b ℓ₀ γ M W₀) (h₁ : ExpLayerCrossLipOn D a b ℓ₀ γ M W₁)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ExpLayerCrossLipOn D a b ℓ₀ γ M (fun z ↦ (1 - s) * W₀ z + s * W₁ z) := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  have b₀ := h₀ i j hji hiM z hz u u' hu hu' v v' hv hv'
  have b₁ := h₁ i j hji hiM z hz u u' hu hu' v v' hv hv'
  set z11 := flatLayerSet D M i (flatLayerSet D M j z v') u'
  set z01 := flatLayerSet D M i (flatLayerSet D M j z v') u
  set z10 := flatLayerSet D M i (flatLayerSet D M j z v) u'
  set z00 := flatLayerSet D M i (flatLayerSet D M j z v) u
  have heq : (((1 - s) * W₀ z11 + s * W₁ z11) - ((1 - s) * W₀ z01 + s * W₁ z01)) -
      (((1 - s) * W₀ z10 + s * W₁ z10) - ((1 - s) * W₀ z00 + s * W₁ z00)) =
      (1 - s) * ((W₀ z11 - W₀ z01) - (W₀ z10 - W₀ z00)) +
        s * ((W₁ z11 - W₁ z01) - (W₁ z10 - W₁ z00)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
  have hm₀ := mul_le_mul_of_nonneg_left b₀ (sub_nonneg.mpr hs1)
  have hm₁ := mul_le_mul_of_nonneg_left b₁ hs0
  linarith

private lemma boxProbExpect_outerBlockMarginal_head_eq_eclf
    {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b) (m r : ℕ)
    {W : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ}
    {G : (Fin (D (m + 1 + r)) → ℝ) → ℝ}
    (hW : Continuous W) (hG : Continuous G) :
    let D' : ℕ → ℕ := fun q ↦ D (m + 1 + q)
    boxProbExpect (flatDim D (m + 1 + r)) a b W (fun z ↦ G (flatHead D (m + 1 + r) z)) =
      boxProbExpect (flatDim D' r) a b (outerBlockMarginalNegLog D a b m r W)
        (fun y ↦ G (flatHead D' r y)) := by
  intro D'
  let e := flatRangeSplitEquiv D m r
  have hhead_split : ∀ (y : Fin (flatDim D' r) → ℝ) (w : Fin (flatDim D m) → ℝ),
      flatHead D (m + 1 + r) (fun idx ↦ Fin.append y w (e.symm idx)) = flatHead D' r y := by
    intro y w
    cases r with
    | zero =>
        funext i; exact Fin.append_left y w i
    | succ r' =>
        exact (flatRangeSplit_head_tail_eclf D m r' y w).1
  have hG_z : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦ G (flatHead D (m + 1 + r) z) :=
    hG.comp (continuous_flatHead D (m + 1 + r))
  have hre := boxProbExpect_reindex hlt.le e hW hG_z
  rw [← hre]
  have hWs_c : Continuous fun s : Fin (flatDim D' r + flatDim D m) → ℝ ↦
      W (fun idx ↦ s (e.symm idx)) :=
    hW.comp (continuous_pi fun idx ↦ continuous_apply (e.symm idx))
  have hGs_c : Continuous fun s : Fin (flatDim D' r + flatDim D m) → ℝ ↦
      G (flatHead D (m + 1 + r) (fun idx ↦ s (e.symm idx))) :=
    hG_z.comp (continuous_pi fun idx ↦ continuous_apply (e.symm idx))
  rw [← (boxProbExpect_param_total_variance hlt (flatDim D' r) (flatDim D m) hWs_c hGs_c).1]
  have hWy_eq : (fun y : Fin (flatDim D' r) → ℝ ↦
      boxFreeEnergy (flatDim D m) a b (fun w ↦ W (fun idx ↦ Fin.append y w (e.symm idx)))) =
      outerBlockMarginalNegLog D a b m r W := rfl
  have hGy_eq : (fun y : Fin (flatDim D' r) → ℝ ↦
      boxProbExpect (flatDim D m) a b (fun w ↦ W (fun idx ↦ Fin.append y w (e.symm idx)))
        (fun w ↦ G (flatHead D (m + 1 + r) (fun idx ↦ Fin.append y w (e.symm idx))))) =
      (fun y ↦ G (flatHead D' r y)) := by
    funext y
    simp_rw [hhead_split y]
    have hWw : Continuous fun w : Fin (flatDim D m) → ℝ ↦
        W (fun idx ↦ Fin.append y w (e.symm idx)) :=
      hWs_c.comp ((continuous_append_pair _ _).comp
        ((continuous_const (y := y)).prodMk continuous_id))
    exact boxProbExpect_const hlt hWw (G (flatHead D' r y))
  rw [hWy_eq, hGy_eq]

/-- **`ECLF2` (`expCoupledFlatBox_twoExteriors_lipschitzPickup_fading`).**
    Geometric exterior fading on `[a, b]^{flatDim D M}` for non-Markovian exponentially-coupled
    `κ`-strongly midpoint-convex densities (`ℓ₀ / κ >> 1` admitted): for any continuous `W₀, W₁`
    with `MidConvexOn _ a b W₀ κ`, `MidConvexOn _ a b W₁ κ`, `ExpLayerCrossLipOn D a b ℓ₀ γ M W₀`,
    `ExpLayerCrossLipOn D a b ℓ₀ γ M W₁`, `ExpLayerForceLipOn D a b Λ₀ γ M (W₁ - W₀)`, and any
    continuous `L_G`-Lipschitz innermost pickup `G`, with `N_step := expLayerMacroStep (ℓ₀ / κ) γ`
    and `ρ_long := (1 / 2 : ℝ) ^ (1 / (N_step : ℝ))`, we have `0 < ρ_long < 1`,
    `|E_{W₁}[G(head)] - E_{W₀}[G(head)]| ≤
      (L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * (1 / 2 : ℝ) ^ (M / N_step)`, and
    `≤ (2 * L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * ρ_long ^ M`. -/
theorem expCoupledFlatBox_twoExteriors_lipschitzPickup_fading
    {D : ℕ → ℕ} {a b κ ℓ₀ Λ₀ γ L_G : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hLG : 0 ≤ L_G) (M : ℕ)
    {W₀ W₁ : (Fin (flatDim D M) → ℝ) → ℝ} (hW₀ : Continuous W₀) (hW₁ : Continuous W₁)
    (hW₀_sc : MidConvexOn (flatDim D M) a b W₀ κ)
    (hW₁_sc : MidConvexOn (flatDim D M) a b W₁ κ)
    (hX₀ : ExpLayerCrossLipOn D a b ℓ₀ γ M W₀)
    (hX₁ : ExpLayerCrossLipOn D a b ℓ₀ γ M W₁)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ M (fun z ↦ W₁ z - W₀ z))
    {G : (Fin (D M) → ℝ) → ℝ} (hG : Continuous G)
    (hG_lip : ∀ x y : Fin (D M) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D M), (x i - y i) ^ 2)) :
    let N_step := expLayerMacroStep (ℓ₀ / κ) γ
    let ρ_long := (1 / 2 : ℝ) ^ (1 / (N_step : ℝ))
    0 < ρ_long ∧ ρ_long < 1 ∧
    |boxProbExpect (flatDim D M) a b W₁ (fun z ↦ G (flatHead D M z)) -
        boxProbExpect (flatDim D M) a b W₀ (fun z ↦ G (flatHead D M z))| ≤
      (L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * (1 / 2 : ℝ) ^ (M / N_step) ∧
    |boxProbExpect (flatDim D M) a b W₁ (fun z ↦ G (flatHead D M z)) -
        boxProbExpect (flatDim D M) a b W₀ (fun z ↦ G (flatHead D M z))| ≤
      (2 * L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * ρ_long ^ M := by
  intro N_step ρ_long
  have hN_pos : 0 < N_step := expLayerMacroStep_pos (ℓ₀ / κ) γ
  have hNr_pos : (0 : ℝ) < (N_step : ℝ) := by exact_mod_cast hN_pos
  have hρ_pos : 0 < ρ_long := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ_long < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hNr_pos)
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hhead_sq_le : ∀ (D_seq : ℕ → ℕ) (r : ℕ) (z z' : Fin (flatDim D_seq r) → ℝ),
      (∑ i : Fin (D_seq r), (flatHead D_seq r z i - flatHead D_seq r z' i) ^ 2) ≤
        ∑ idx : Fin (flatDim D_seq r), (z idx - z' idx) ^ 2 := by
    intro D_seq r z z'
    cases r with
    | zero => exact le_rfl
    | succ r' =>
        have hz_eq := (flatHead_tail_append_eq_eclf D_seq r' z).symm
        have hz'_eq := (flatHead_tail_append_eq_eclf D_seq r' z').symm
        conv_rhs => rw [hz_eq, hz'_eq, sum_sq_append_flat_eclf]
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun j : Fin (flatDim D_seq r') ↦ (flatTail D_seq r' z j -
            flatTail D_seq r' z' j) ^ 2) (fun _ _ ↦ sq_nonneg _)]
  have hhead_box : ∀ (D_seq : ℕ → ℕ) (r : ℕ) {z : Fin (flatDim D_seq r) → ℝ},
      (∀ idx, z idx ∈ Set.Icc a b) → ∀ i, flatHead D_seq r z i ∈ Set.Icc a b := by
    intro D_seq r z hz i
    cases r with
    | zero => exact hz i
    | succ r' => exact flatHead_mem_box_eclf hz i
  -- Prove the primary `(1 / 2) ^ (M / N_step)` bound first!
  have hmain_bound :
      |boxProbExpect (flatDim D M) a b W₁ (fun z ↦ G (flatHead D M z)) -
          boxProbExpect (flatDim D M) a b W₀ (fun z ↦ G (flatHead D M z))| ≤
        (L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * (1 / 2 : ℝ) ^ (M / N_step) := by
    let h : (Fin (flatDim D M) → ℝ) → ℝ := fun z ↦ W₁ z - W₀ z
    let W_s : ℝ → (Fin (flatDim D M) → ℝ) → ℝ := fun s z ↦ (1 - s) * W₀ z + s * W₁ z
    have hh_c : Continuous h := hW₁.sub hW₀
    have hWs_c : ∀ s : ℝ, Continuous (W_s s) :=
      fun s ↦ (continuous_const.mul hW₀).add (continuous_const.mul hW₁)
    have hWs_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (flatDim D M) a b (W_s s) κ :=
      fun s hs ↦ midConvexOn_convexCombo hW₀_sc hW₁_sc hs.1 hs.2
    have hWs_X : ∀ s ∈ Set.Icc (0 : ℝ) 1, ExpLayerCrossLipOn D a b ℓ₀ γ M (W_s s) :=
      fun s hs ↦ expLayerCross_convexCombo_eclf hX₀ hX₁ hs.1 hs.2
    have hWs_diff : ∀ (s s' : ℝ) (z : Fin (flatDim D M) → ℝ),
        W_s s' z - W_s s z = (s' - s) * h z := fun s s' z ↦ by dsimp only [W_s, h]; ring
    have hW1_eq : W_s 1 = W₁ := by funext z; dsimp only [W_s]; ring
    have hW0_eq : W_s 0 = W₀ := by funext z; dsimp only [W_s]; ring
    let q_blk := M / N_step
    by_cases hq0 : q_blk = 0
    · change _ ≤ _ * (1 / 2 : ℝ) ^ q_blk
      rw [hq0, pow_zero, mul_one, ← hW1_eq, ← hW0_eq]
      have hresp := boxProbExpect_mean_response_le_of_family (D := flatDim D M) (a := a) (b := b)
        (κ := κ) (L_g := L_G) (ℓ := Λ₀ / Real.sqrt (1 - γ ^ 2))
        hlt hκ hLG (div_nonneg hΛ (Real.sqrt_nonneg _))
        (W := W_s) (g := fun z ↦ G (flatHead D M z))
        (fun s _ ↦ hWs_c s) (hG.comp (continuous_flatHead D M)) hWs_sc
        (fun z z' hz hz' ↦ (hG_lip _ _ (hhead_box D M hz) (hhead_box D M hz')).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hhead_sq_le D M z z')) hLG))
        (fun s _ s' _ z z' hz hz' ↦ by
          rw [hWs_diff s s' z, hWs_diff s s' z']
          have heq : (s' - s) * h z - (s' - s) * h z' = (s' - s) * (h z - h z') := by ring
          rw [heq, abs_mul]
          have hfl := expLayerForce_block_lip_le hΛ hγ0 hγ1 (m₁ := 0) hF hz' hz
            (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
          rw [pow_zero, mul_one] at hfl
          have hm := mul_le_mul_of_nonneg_left hfl (abs_nonneg (s' - s))
          linarith [show |s' - s| * ((Λ₀ / Real.sqrt (1 - γ ^ 2)) *
              Real.sqrt (∑ idx : Fin (flatDim D M), (z idx - z' idx) ^ 2)) =
            (Λ₀ / Real.sqrt (1 - γ ^ 2)) * |s' - s| *
              Real.sqrt (∑ idx : Fin (flatDim D M), (z idx - z' idx) ^ 2) by ring])
      refine hresp.trans_eq ?_
      field_simp [hκ.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
    · have hq_ge1 : 1 ≤ q_blk := Nat.pos_of_ne_zero hq0
      have hqM : q_blk * N_step ≤ M := Nat.div_mul_le_self M N_step
      let R_u := expLayerUnifRatio (ℓ₀ / κ) γ
      have hRu_nn : 0 ≤ R_u := by
        dsimp only [R_u, expLayerUnifRatio]
        exact add_nonneg (le_max_left 0 _) (div_nonneg (sq_nonneg _) h1m_pos.le)
      have hrat0_Ru : ℓ₀ / κ ≤ R_u := by
        dsimp only [R_u, expLayerUnifRatio]
        exact (le_max_right 0 (ℓ₀ / κ)).trans
          (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h1m_pos.le))
      let ℓ_unif := ℓ₀ + ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)
      have hℓ_unif_nn : 0 ≤ ℓ_unif :=
        add_nonneg hℓ (div_nonneg (mul_nonneg (sq_nonneg _) hγ0) (mul_pos h1m_pos hκ).le)
      have hrat_unif_Ru : ℓ_unif / κ ≤ R_u := by
        dsimp only [ℓ_unif, R_u, expLayerUnifRatio]
        have h1 : (ℓ₀ + ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)) / κ =
            ℓ₀ / κ + (ℓ₀ / κ) ^ 2 * γ / (1 - γ ^ 2) := by
          field_simp [hκ.ne', h1m_pos.ne']
        rw [h1]
        have hm0 : ℓ₀ / κ ≤ max 0 (ℓ₀ / κ) := le_max_right 0 _
        have hsq : (ℓ₀ / κ) ^ 2 * γ ≤ (max 0 (ℓ₀ / κ)) ^ 2 * 1 := by
          have hp := pow_le_pow_left₀ (div_nonneg hℓ hκ.le) hm0 2
          nlinarith [sq_nonneg (ℓ₀ / κ)]
        rw [mul_one] at hsq
        exact add_le_add hm0 (div_le_div_of_nonneg_right hsq h1m_pos.le)
      -- Induction over `1 ≤ k ≤ q_blk` halving `ExpLayerForceLipOn` of the `k`-macro-block mean!
      have hhalve_ind : ∀ (k : ℕ) (hk1_b : 1 ≤ k) (hkq_b : k ≤ q_blk),
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            let m_k := k * N_step - 1
            let r_k := M - k * N_step
            let hm_eq : m_k + 1 + r_k = M := by
              have hk_pos : 0 < k * N_step := Nat.mul_pos (by omega) hN_pos
              have hk_le : k * N_step ≤ M := (Nat.mul_le_mul_right N_step hkq_b).trans hqM
              dsimp only [m_k, r_k]; omega
            let W_c : (Fin (flatDim D (m_k + 1 + r_k)) → ℝ) → ℝ :=
              fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq.symm) idx))
            let h_c : (Fin (flatDim D (m_k + 1 + r_k)) → ℝ) → ℝ :=
              fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq.symm) idx))
            let e_k := flatRangeSplitEquiv D m_k r_k
            ExpLayerForceLipOn (fun p ↦ D (m_k + 1 + p)) a b (Λ₀ * (1 / 2 : ℝ) ^ k) γ r_k
              (fun y ↦ boxProbExpect (flatDim D m_k) a b
                (fun w ↦ W_c (fun idx ↦ Fin.append y w (e_k.symm idx)))
                (fun w ↦ h_c (fun idx ↦ Fin.append y w (e_k.symm idx)))) := by
        intro k hk1
        induction k with
        | zero => omega
        | succ k' ih =>
            intro hk_le s hs
            by_cases hk0 : k' = 0
            · subst hk0
              dsimp only [Nat.zero_add]
              let m₁ := 1 * N_step - 1
              let r₁ := M - 1 * N_step
              have hm₁_eq : m₁ + 1 + r₁ = M := by
                have hle : 1 * N_step ≤ M :=
                  (Nat.mul_le_mul_right N_step hq_ge1).trans hqM
                dsimp only [m₁, r₁]; omega
              have hm₁_def : m₁ = expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1 := by
                dsimp only [m₁, N_step, expLayerMacroStep, R_u]; rw [Nat.one_mul]
              have hstep1 :
                  let W_c : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
                    fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm₁_eq.symm) idx))
                  let h_c : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
                    fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm₁_eq.symm) idx))
                  let e₁ := flatRangeSplitEquiv D m₁ r₁
                  ExpLayerForceLipOn (fun p ↦ D (m₁ + 1 + p)) a b (Λ₀ / 2) γ r₁
                    (fun y ↦ boxProbExpect (flatDim D m₁) a b
                      (fun w ↦ W_c (fun idx ↦ Fin.append y w (e₁.symm idx)))
                      (fun w ↦ h_c (fun idx ↦ Fin.append y w (e₁.symm idx)))) := by
                have hM_eq2 : (expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1) + 1 + r₁ = M := by
                  rw [← hm₁_def]; exact hm₁_eq
                let W_m : (Fin (flatDim D ((expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1) +
                    1 + r₁)) → ℝ) → ℝ :=
                  fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_eq2.symm) idx))
                let h_m : (Fin (flatDim D ((expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1) +
                    1 + r₁)) → ℝ) → ℝ :=
                  fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_eq2.symm) idx))
                have hWm_c : Continuous W_m :=
                  (hWs_c s).comp
                    (continuous_precomp_finCast_eclf (congrArg (flatDim D) hM_eq2.symm))
                have hhm_c : Continuous h_m :=
                  hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hM_eq2.symm))
                have hWm_sc : MidConvexOn _ a b W_m κ :=
                  midConvexOn_cast_eclf (congrArg (flatDim D) hM_eq2) (hWs_sc s hs)
                have happ := macroBlock_expLayerForce_halving (D := D) hlt hκ hℓ hRu_nn
                  hrat0_Ru hΛ hγ0 hγ1 r₁ hWm_c hhm_c hWm_sc
                  (expLayerCross_cast_eclf hM_eq2 (hWs_X s hs))
                  (expLayerForce_cast_eclf hM_eq2 hF)
                have htr : ∀ (m_v : ℕ) (hM_v : m_v + 1 + r₁ = M),
                    let Wv : (Fin (flatDim D (m_v + 1 + r₁)) → ℝ) → ℝ :=
                      fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_v.symm) idx))
                    let hv : (Fin (flatDim D (m_v + 1 + r₁)) → ℝ) → ℝ :=
                      fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_v.symm) idx))
                    let ev := flatRangeSplitEquiv D m_v r₁
                    m_v = expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1 →
                    ExpLayerForceLipOn (fun p ↦ D (m_v + 1 + p)) a b (Λ₀ / 2) γ r₁
                      (fun y ↦ boxProbExpect (flatDim D m_v) a b
                        (fun w ↦ Wv (fun idx ↦ Fin.append y w (ev.symm idx)))
                        (fun w ↦ hv (fun idx ↦ Fin.append y w (ev.symm idx)))) := by
                  intro m_v hM_v Wv hv ev hmv_eq
                  subst hmv_eq
                  exact happ
                exact htr m₁ hm₁_eq hm₁_def
              have hpow1 : Λ₀ * (1 / 2 : ℝ) ^ 1 = Λ₀ / 2 := by ring
              rw [hpow1]; exact hstep1
            · -- Step `k' ≥ 1` to `k' + 1 ≤ q_blk`
              have hk'_ge1 : 1 ≤ k' := by omega
              have hprev := ih hk'_ge1 (Nat.le_of_succ_le hk_le) s hs
              let m_lo := k' * N_step - 1
              let m_blk := expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1
              let r_nx := M - (k' + 1) * N_step
              have hm_blk_N : m_blk + 1 = N_step := by
                change N_step - 1 + 1 = N_step
                exact Nat.sub_add_cancel hN_pos
              have hm_nx_eq : m_lo + 1 + m_blk = (k' + 1) * N_step - 1 := by
                have hp : 0 < k' * N_step := Nat.mul_pos (by omega) hN_pos
                dsimp only [m_lo]; rw [Nat.succ_mul]; omega
              have hr_p_eq : m_blk + 1 + r_nx = M - k' * N_step := by
                have hle : (k' + 1) * N_step ≤ M :=
                  (Nat.mul_le_mul_right N_step hk_le).trans hqM
                dsimp only [r_nx]; rw [hm_blk_N, Nat.succ_mul]; omega
              have hm_tot : (m_lo + 1 + m_blk) + 1 + r_nx = M := by
                have hle : (k' + 1) * N_step ≤ M :=
                  (Nat.mul_le_mul_right N_step hk_le).trans hqM
                have hp : 0 < (k' + 1) * N_step := Nat.mul_pos (by omega) hN_pos
                rw [hm_nx_eq]; dsimp only [r_nx]; omega
              have hm_prev_M : m_lo + 1 + (m_blk + 1 + r_nx) = M := by omega
              let W_pM : (Fin (flatDim D (m_lo + 1 + (m_blk + 1 + r_nx))) → ℝ) → ℝ :=
                fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_prev_M.symm) idx))
              let h_pM : (Fin (flatDim D (m_lo + 1 + (m_blk + 1 + r_nx))) → ℝ) → ℝ :=
                fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_prev_M.symm) idx))
              have hreg_pM : Continuous W_pM ∧ Continuous h_pM ∧
                  MidConvexOn _ a b W_pM κ ∧ ExpLayerCrossLipOn D a b ℓ₀ γ _ W_pM :=
                ⟨(hWs_c s).comp
                   (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_prev_M.symm)),
                 hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_prev_M.symm)),
                 midConvexOn_cast_eclf (congrArg (flatDim D) hm_prev_M) (hWs_sc s hs),
                 expLayerCross_cast_eclf hm_prev_M (hWs_X s hs)⟩
              obtain ⟨hWml_c, hWml_sc, hWml_X⟩ := outerBlockMarginal_midConvex_and_expLayerCross
                hlt hκ hℓ hγ0 hγ1 m_lo (m_blk + 1 + r_nx)
                hreg_pM.1 hreg_pM.2.2.1 hreg_pM.2.2.2
              let e_lo := flatRangeSplitEquiv D m_lo (m_blk + 1 + r_nx)
              let g_prev : (Fin (flatDim (fun p ↦ D (m_lo + 1 + p))
                  (m_blk + 1 + r_nx)) → ℝ) → ℝ :=
                fun z_in ↦ boxProbExpect (flatDim D m_lo) a b
                  (fun w ↦ W_pM (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
                  (fun w ↦ h_pM (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
              have hg_prev_F : ExpLayerForceLipOn (fun p ↦ D (m_lo + 1 + p)) a b
                  (Λ₀ * (1 / 2 : ℝ) ^ k') γ (m_blk + 1 + r_nx) g_prev :=
                expLayerForce_condExpect_cast_eclf (D := D) rfl hr_p_eq.symm
                  (by
                    have hk_pos : 0 < k' * N_step := Nat.mul_pos (by omega) hN_pos
                    have hk_le' : k' * N_step ≤ M :=
                      (Nat.mul_le_mul_right N_step (Nat.le_of_succ_le hk_le)).trans hqM
                    dsimp only [m_lo]; omega)
                  hm_prev_M hprev
              have hg_prev_c : Continuous g_prev :=
                continuous_param_boxProbExpect_eclf hlt (flatDim D m_lo)
                  (hreg_pM.1.comp ((continuous_precomp_equiv_eclf e_lo).comp
                    (continuous_append_pair _ _)))
                  (hreg_pM.2.1.comp ((continuous_precomp_equiv_eclf e_lo).comp
                    (continuous_append_pair _ _)))
              -- Apply `macroBlock_expLayerForce_halving` on `D₁ := fun p ↦ D (m_lo + 1 + p)`!
              have hstep_nx := macroBlock_expLayerForce_halving
                (D := fun p ↦ D (m_lo + 1 + p)) hlt hκ hℓ_unif_nn hRu_nn hrat_unif_Ru
                (mul_nonneg hΛ (pow_nonneg (by norm_num) k')) hγ0 hγ1 r_nx
                hWml_c hg_prev_c hWml_sc hWml_X hg_prev_F
              -- Collapse two-step conditional expectation via `outerBlockMarginal_twoStep_eq_eclf`!
              let W_tM : (Fin (flatDim D ((m_lo + 1 + m_blk) + 1 + r_nx)) → ℝ) → ℝ :=
                fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
              let h_tM : (Fin (flatDim D ((m_lo + 1 + m_blk) + 1 + r_nx)) → ℝ) → ℝ :=
                fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
              have hW_tM_c : Continuous W_tM :=
                (hWs_c s).comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_tot.symm))
              have hh_tM_c : Continuous h_tM :=
                hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_tot.symm))
              obtain ⟨_, hf_two⟩ := outerBlockMarginal_twoStep_eq_eclf hlt m_lo m_blk r_nx
                hW_tM_c hh_tM_c
              have hpow_succ : Λ₀ * (1 / 2 : ℝ) ^ k' / 2 = Λ₀ * (1 / 2 : ℝ) ^ (k' + 1) := by
                rw [pow_succ]; ring
              rw [hpow_succ] at hstep_nx
              -- Align `(m_lo + 1) + (m_blk + 1 + q)` with `(m_lo + 1 + m_blk) + 1 + q`
              have hD_shift : (fun q ↦ D (m_lo + 1 + (m_blk + 1 + q))) =
                  (fun q ↦ D ((m_lo + 1 + m_blk) + 1 + q)) := by
                funext q; congr 1; omega
              have hfn_eq : ∀ y : Fin (flatDim (fun q ↦ D ((m_lo + 1 + m_blk) + 1 + q))
                  r_nx) → ℝ,
                  boxProbExpect (flatDim D (m_lo + 1 + m_blk)) a b
                    (fun xw ↦ W_tM (fun idx ↦ Fin.append y xw
                      ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx)))
                    (fun xw ↦ h_tM (fun idx ↦ Fin.append y xw
                      ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx))) =
                  boxProbExpect (flatDim (fun p ↦ D (m_lo + 1 + p)) m_blk) a b
                    (fun u ↦ outerBlockMarginalNegLog D a b m_lo (m_blk + 1 + r_nx) W_pM
                      (fun idx ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_shift]) k)) u
                        ((flatRangeSplitEquiv (fun p ↦ D (m_lo + 1 + p)) m_blk r_nx).symm idx)))
                    (fun u ↦ g_prev
                      (fun idx ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_shift]) k)) u
                        ((flatRangeSplitEquiv (fun p ↦ D (m_lo + 1 + p))
                          m_blk r_nx).symm idx))) := by
                intro y
                rw [← hf_two y]
                dsimp only [W_tM, h_tM, W_pM, h_pM, g_prev, outerBlockMarginalNegLog, e_lo]
                simp_rw [Fin.cast_cast]
              have hstep_tM : ExpLayerForceLipOn
                  (fun q ↦ D ((m_lo + 1 + m_blk) + 1 + q)) a b
                  (Λ₀ * (1 / 2 : ℝ) ^ (k' + 1)) γ r_nx
                  (fun y ↦ boxProbExpect (flatDim D (m_lo + 1 + m_blk)) a b
                    (fun xw ↦ W_tM (fun idx ↦ Fin.append y xw
                      ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx)))
                    (fun xw ↦ h_tM (fun idx ↦ Fin.append y xw
                      ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx)))) := by
                simp_rw [hfn_eq]
                -- Transport `ExpLayerForceLipOn` across `hD_shift : Da = Db`
                have htr : ∀ (Da Db : ℕ → ℕ) (hD : Da = Db)
                    (Φ : (Fin (flatDim Da r_nx) → ℝ) → ℝ),
                    ExpLayerForceLipOn Da a b (Λ₀ * (1 / 2 : ℝ) ^ (k' + 1)) γ r_nx Φ →
                    ExpLayerForceLipOn Db a b (Λ₀ * (1 / 2 : ℝ) ^ (k' + 1)) γ r_nx
                      (fun y ↦ Φ (fun k ↦ y (Fin.cast (by rw [hD]) k))) := by
                  intro Da Db hD Φ hΦ; subst hD; exact hΦ
                exact htr _ _ hD_shift _ hstep_nx
              exact expLayerForce_condExpect_cast_eclf (D := D) hm_nx_eq rfl hm_tot
                (by
                  have hk_pos : 0 < (k' + 1) * N_step := Nat.mul_pos (by omega) hN_pos
                  have hk_le' : (k' + 1) * N_step ≤ M :=
                    (Nat.mul_le_mul_right N_step hk_le).trans hqM
                  dsimp only [r_nx]; omega)
                hstep_tM
      -- Apply `hhalve_ind` at `k = q_blk`!
      let m_q := q_blk * N_step - 1
      let r_q := M - q_blk * N_step
      have hm_q_eq : m_q + 1 + r_q = M := by
        have hp : 0 < q_blk * N_step := Nat.mul_pos (by omega) hN_pos
        dsimp only [m_q, r_q]; omega
      let D_q : ℕ → ℕ := fun p ↦ D (m_q + 1 + p)
      let e_q := flatRangeSplitEquiv D m_q r_q
      let W_qc : ℝ → (Fin (flatDim D (m_q + 1 + r_q)) → ℝ) → ℝ :=
        fun s z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_q_eq.symm) idx))
      let h_qc : (Fin (flatDim D (m_q + 1 + r_q)) → ℝ) → ℝ :=
        fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_q_eq.symm) idx))
      let V_q : ℝ → (Fin (flatDim D_q r_q) → ℝ) → ℝ :=
        fun s ↦ outerBlockMarginalNegLog D a b m_q r_q (W_qc s)
      let g_q : ℝ → (Fin (flatDim D_q r_q) → ℝ) → ℝ :=
        fun s y ↦ boxProbExpect (flatDim D m_q) a b
          (fun w ↦ W_qc s (fun idx ↦ Fin.append y w (e_q.symm idx)))
          (fun w ↦ h_qc (fun idx ↦ Fin.append y w (e_q.symm idx)))
      have hreg_qc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Continuous (W_qc s) ∧ Continuous h_qc ∧
            MidConvexOn _ a b (W_qc s) κ ∧ ExpLayerCrossLipOn D a b ℓ₀ γ _ (W_qc s) :=
        fun s hs ↦
          ⟨(hWs_c s).comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm)),
           hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm)),
           midConvexOn_cast_eclf (congrArg (flatDim D) hm_q_eq) (hWs_sc s hs),
           expLayerCross_cast_eclf hm_q_eq (hWs_X s hs)⟩
      have hVq_c : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (V_q s) := fun s hs ↦
        (outerBlockMarginal_midConvex_and_expLayerCross hlt hκ hℓ hγ0 hγ1 m_q r_q
          (hreg_qc s hs).1 (hreg_qc s hs).2.2.1 (hreg_qc s hs).2.2.2).1
      have hVq_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (flatDim D_q r_q) a b (V_q s) κ :=
        fun s hs ↦ (outerBlockMarginal_midConvex_and_expLayerCross hlt hκ hℓ hγ0 hγ1 m_q r_q
          (hreg_qc s hs).1 (hreg_qc s hs).2.2.1 (hreg_qc s hs).2.2.2).2.1
      -- Boundedness of `|g_q s y| ≤ Bh` for `LPC0` subdivision
      obtain ⟨Bh_raw, hBh_raw⟩ := (isCompact_univ_pi fun (_ : Fin (flatDim D M)) ↦
        isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hh_c.continuousOn
      let Bh := max 0 Bh_raw
      have hgq_bd : ∀ (s : ℝ) (y : Fin (flatDim D_q r_q) → ℝ),
          (∀ j, y j ∈ Set.Icc a b) → |g_q s y| ≤ Bh := by
        intro s y hy
        have hWw : Continuous fun w : Fin (flatDim D m_q) → ℝ ↦
            W_qc s (fun idx ↦ Fin.append y w (e_q.symm idx)) :=
          ((hWs_c s).comp
            (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm))).comp
            ((continuous_precomp_equiv_eclf e_q).comp
              ((continuous_append_pair _ _).comp
                ((continuous_const (y := y)).prodMk continuous_id)))
        have hhw : Continuous fun w : Fin (flatDim D m_q) → ℝ ↦
            h_qc (fun idx ↦ Fin.append y w (e_q.symm idx)) :=
          (hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm))).comp
            ((continuous_precomp_equiv_eclf e_q).comp
              ((continuous_append_pair _ _).comp
                ((continuous_const (y := y)).prodMk continuous_id)))
        dsimp only [g_q]
        rw [abs_le]
        constructor
        · have hm := boxProbExpect_mono hlt hWw continuous_const hhw (fun w hw ↦ by
            have hmem : (fun idx : Fin (flatDim D M) ↦
                Fin.append y w (e_q.symm (Fin.cast (congrArg (flatDim D) hm_q_eq.symm) idx))) ∈
                (Set.univ.pi fun _ ↦ Set.Icc a b) :=
              fun idx _ ↦ append_mem_box hy hw _
            have hb := hBh_raw _ hmem
            rw [Real.norm_eq_abs] at hb
            exact (abs_le.mp (hb.trans (le_max_right 0 Bh_raw))).1)
          rwa [boxProbExpect_const hlt hWw] at hm
        · have hm := boxProbExpect_mono hlt hWw hhw continuous_const (fun w hw ↦ by
            have hmem : (fun idx : Fin (flatDim D M) ↦
                Fin.append y w (e_q.symm (Fin.cast (congrArg (flatDim D) hm_q_eq.symm) idx))) ∈
                (Set.univ.pi fun _ ↦ Set.Icc a b) :=
              fun idx _ ↦ append_mem_box hy hw _
            have hb := hBh_raw _ hmem
            rw [Real.norm_eq_abs] at hb
            exact (abs_le.mp (hb.trans (le_max_right 0 Bh_raw))).2)
          rwa [boxProbExpect_const hlt hWw] at hm
      -- Free-energy sandwich + `sub_le_of_uniform_subdivision` gives path cross-Lipschitzness
      let L_q := (Λ₀ * (1 / 2 : ℝ) ^ q_blk) / Real.sqrt (1 - γ ^ 2)
      have hLq_nn : 0 ≤ L_q :=
        div_nonneg (mul_nonneg hΛ (pow_nonneg (by norm_num) q_blk)) (Real.sqrt_nonneg _)
      have hVq_cross_ord : ∀ {s s' : ℝ}, 0 ≤ s → s ≤ s' → s' ≤ 1 →
          ∀ (y y' : Fin (flatDim D_q r_q) → ℝ),
            (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
            (V_q s' y' - V_q s y') - (V_q s' y - V_q s y) ≤
              (s' - s) * (L_q * Real.sqrt (∑ j : Fin (flatDim D_q r_q), (y' j - y j) ^ 2)) := by
        intro s s' hs0 hss' hs'1 y y' hy hy'
        have hsub := sub_le_of_uniform_subdivision (Φ := fun τ ↦ V_q τ y' - V_q τ y)
          (G := fun τ ↦ g_q τ y)
          (c := L_q * Real.sqrt (∑ j : Fin (flatDim D_q r_q), (y' j - y j) ^ 2))
          (M := Bh) hss' (fun τ _ _ ↦ hgq_bd τ y hy) fun τ₁ τ₂ hτ₁ h₁₂ hτ₂ ↦ by
            have hWw : ∀ (τ : ℝ) (y₀ : Fin (flatDim D_q r_q) → ℝ),
                Continuous fun w : Fin (flatDim D m_q) → ℝ ↦
                  W_qc τ (fun idx ↦ Fin.append y₀ w (e_q.symm idx)) := fun τ y₀ ↦
              ((hWs_c τ).comp
                (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm))).comp
                ((continuous_precomp_equiv_eclf e_q).comp
                  ((continuous_append_pair _ _).comp
                    ((continuous_const (y := y₀)).prodMk continuous_id)))
            have hhw : ∀ y₀ : Fin (flatDim D_q r_q) → ℝ,
                Continuous fun w : Fin (flatDim D m_q) → ℝ ↦
                  h_qc (fun idx ↦ Fin.append y₀ w (e_q.symm idx)) := fun y₀ ↦
              (hh_c.comp
                (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm))).comp
                ((continuous_precomp_equiv_eclf e_q).comp
                  ((continuous_append_pair _ _).comp
                    ((continuous_const (y := y₀)).prodMk continuous_id)))
            have hup := boxFreeEnergy_sub_le hlt (hWw τ₁ y') (hWw τ₂ y')
            have hlo := le_boxFreeEnergy_sub hlt (hWw τ₁ y) (hWw τ₂ y)
            have hdiff_w : ∀ (y₀ : Fin (flatDim D_q r_q) → ℝ),
                (fun w : Fin (flatDim D m_q) → ℝ ↦
                  W_qc τ₂ (fun idx ↦ Fin.append y₀ w (e_q.symm idx)) -
                    W_qc τ₁ (fun idx ↦ Fin.append y₀ w (e_q.symm idx))) =
                (fun w ↦ (τ₂ - τ₁) * h_qc (fun idx ↦ Fin.append y₀ w (e_q.symm idx))) := by
              intro y₀; funext w; dsimp only [W_qc, h_qc]; exact hWs_diff τ₁ τ₂ _
            rw [hdiff_w y', boxProbExpect_const_mul
              (φ := fun w ↦ h_qc (fun idx ↦ Fin.append y' w (e_q.symm idx)))
              (hWw τ₁ y') (hhw y') (τ₂ - τ₁)] at hup
            rw [hdiff_w y, boxProbExpect_const_mul
              (φ := fun w ↦ h_qc (fun idx ↦ Fin.append y w (e_q.symm idx)))
              (hWw τ₂ y) (hhw y) (τ₂ - τ₁)] at hlo
            change V_q τ₂ y' - V_q τ₁ y' ≤ (τ₂ - τ₁) * g_q τ₁ y' at hup
            change (τ₂ - τ₁) * g_q τ₂ y ≤ V_q τ₂ y - V_q τ₁ y at hlo
            have hg_lip := expLayerForce_block_lip_le
              (mul_nonneg hΛ (pow_nonneg (by norm_num) q_blk)) hγ0 hγ1 (m₁ := 0)
              (hhalve_ind q_blk hq_ge1 le_rfl τ₁ ⟨hs0.trans hτ₁, h₁₂.trans (hτ₂.trans hs'1)⟩)
              hy hy' (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
            rw [pow_zero, mul_one] at hg_lip
            have hmul := mul_le_mul_of_nonneg_left (le_of_abs_le hg_lip) (sub_nonneg.mpr h₁₂)
            dsimp only [L_q, g_q] at hmul ⊢
            linarith
        linarith
      have hVq_cross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
          ∀ (y y' : Fin (flatDim D_q r_q) → ℝ),
            (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
            |(V_q s' y - V_q s y) - (V_q s' y' - V_q s y')| ≤
              L_q * |s' - s| * Real.sqrt (∑ j : Fin (flatDim D_q r_q), (y - y') j ^ 2) := by
        intro s hs s' hs' y y' hy hy'
        have hsym_d : ∀ (u v : Fin (flatDim D_q r_q) → ℝ),
            Real.sqrt (∑ j : Fin (flatDim D_q r_q), (u j - v j) ^ 2) =
              Real.sqrt (∑ j : Fin (flatDim D_q r_q), (u - v) j ^ 2) ∧
            Real.sqrt (∑ j : Fin (flatDim D_q r_q), (v j - u j) ^ 2) =
              Real.sqrt (∑ j : Fin (flatDim D_q r_q), (u - v) j ^ 2) := fun u v ↦
          ⟨rfl, by congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring⟩
        rcases le_total s s' with hle | hge
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
          have h1 := hVq_cross_ord hs.1 hle hs'.2 y' y hy' hy
          have h2 := hVq_cross_ord hs.1 hle hs'.2 y y' hy hy'
          rw [(hsym_d y y').1] at h1
          rw [(hsym_d y y').2] at h2
          constructor <;> linarith
        · have hneg : |s' - s| = s - s' := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
          rw [hneg, abs_le]
          have h1 := hVq_cross_ord hs'.1 hge hs.2 y y' hy hy'
          have h2 := hVq_cross_ord hs'.1 hge hs.2 y' y hy' hy
          rw [(hsym_d y y').2] at h1
          rw [(hsym_d y y').1] at h2
          constructor <;> linarith
      let G_q : (Fin (D_q r_q) → ℝ) → ℝ :=
        fun x ↦ G (fun i ↦ x (Fin.cast (by dsimp only [D_q]; rw [hm_q_eq]) i))
      have hGq_c : Continuous G_q :=
        hG.comp (continuous_precomp_finCast_eclf (by dsimp only [D_q]; rw [hm_q_eq]))
      have hresp := boxProbExpect_mean_response_le_of_family (D := flatDim D_q r_q)
        (a := a) (b := b) (κ := κ) (L_g := L_G) (ℓ := L_q)
        hlt hκ hLG hLq_nn (W := V_q) (g := fun y ↦ G_q (flatHead D_q r_q y))
        hVq_c (hGq_c.comp (continuous_flatHead D_q r_q)) hVq_sc
        (fun y y' hy hy' ↦ by
          have hb := hG_lip
            (fun i ↦ flatHead D_q r_q y (Fin.cast (by dsimp only [D_q]; rw [hm_q_eq]) i))
            (fun i ↦ flatHead D_q r_q y' (Fin.cast (by dsimp only [D_q]; rw [hm_q_eq]) i))
            (fun i ↦ hhead_box D_q r_q hy _) (fun i ↦ hhead_box D_q r_q hy' _)
          have hsq : (∑ i : Fin (D M),
              (flatHead D_q r_q y (Fin.cast (by dsimp only [D_q]; rw [hm_q_eq]) i) -
                flatHead D_q r_q y' (Fin.cast (by dsimp only [D_q]; rw [hm_q_eq]) i)) ^ 2) =
              ∑ j : Fin (D_q r_q), (flatHead D_q r_q y j - flatHead D_q r_q y' j) ^ 2 := by
            have hh : D_q r_q = D M := by dsimp only [D_q]; rw [hm_q_eq]
            exact (finCongr hh).symm.sum_comp
              (fun j ↦ (flatHead D_q r_q y j - flatHead D_q r_q y' j) ^ 2)
          rw [hsq] at hb
          exact hb.trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hhead_sq_le D_q r_q y y')) hLG))
        (fun s hs s' hs' y y' hy hy' ↦ hVq_cross s hs s' hs' y y' hy hy')
      -- Identify `boxProbExpect` on `V_q` with `boxProbExpect` on `W_s`
      have hmarg_eq : ∀ s : ℝ,
          boxProbExpect (flatDim D_q r_q) a b (V_q s) (fun y ↦ G_q (flatHead D_q r_q y)) =
            boxProbExpect (flatDim D M) a b (W_s s) (fun z ↦ G (flatHead D M z)) := by
        intro s
        have hWqc_c : Continuous (W_qc s) :=
          (hWs_c s).comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_q_eq.symm))
        have h1 := (boxProbExpect_outerBlockMarginal_head_eq_eclf hlt m_q r_q
          (W := W_qc s) (G := G_q) hWqc_c hGq_c).symm
        dsimp only [V_q, D_q]
        rw [h1]
        have hre := boxProbExpect_reindex hlt.le
          (finCongr (by rw [hm_q_eq]) : Fin (flatDim D (m_q + 1 + r_q)) ≃ Fin (flatDim D M))
          (W := W_s s) (φ := fun z ↦ G (flatHead D M z))
          (hWs_c s) (hG.comp (continuous_flatHead D M))
        rw [← hre]
        congr 1; funext z; dsimp only [G_q, finCongr_symm]
        congr 1
        clear h1 hre hresp hVq_cross hVq_cross_ord hgq_bd hVq_c hVq_sc hreg_qc
        revert z
        have hgen : ∀ (M' : ℕ) (hM' : m_q + 1 + r_q = M')
            (z : Fin (flatDim D (m_q + 1 + r_q)) → ℝ),
            (fun i : Fin (D M') ↦ flatHead D (m_q + 1 + r_q) z
              (Fin.cast (congrArg D hM'.symm) i)) =
              flatHead D M' (fun idx ↦ z (Fin.cast (by rw [hM']) idx)) := by
          intro M' hM' z; subst hM'; rfl
        exact hgen M hm_q_eq
      rw [hmarg_eq 1, hmarg_eq 0, hW1_eq, hW0_eq] at hresp
      change _ ≤ _ * (1 / 2 : ℝ) ^ q_blk
      refine hresp.trans_eq ?_
      dsimp only [L_q]
      field_simp [hκ.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
  refine ⟨hρ_pos, hρ_lt1, hmain_bound, hmain_bound.trans ?_⟩
  -- Deduce `(1 / 2) ^ (M / N_step) ≤ 2 * ρ_long ^ M`
  have hρ_pow : ρ_long ^ M = (1 / 2 : ℝ) ^ ((M : ℝ) / (N_step : ℝ)) := by
    dsimp only [ρ_long]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hdiv_lt : (M : ℝ) / (N_step : ℝ) ≤ ((M / N_step + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hNr_pos]
    have hlt_mod : M < (M / N_step + 1) * N_step := by
      have h1 := Nat.lt_mul_div_succ M hN_pos
      linarith [show N_step * (M / N_step + 1) = (M / N_step + 1) * N_step by ring]
    exact_mod_cast hlt_mod.le
  have hrpow_le : (1 / 2 : ℝ) ^ (((M / N_step + 1 : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) ^ ((M : ℝ) / (N_step : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv_lt
  rw [Real.rpow_natCast, pow_succ] at hrpow_le
  have h2_pow : (1 / 2 : ℝ) ^ (M / N_step) ≤ 2 * ρ_long ^ M := by
    rw [hρ_pow]; linarith
  have hpre_nn : 0 ≤ L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ) :=
    div_nonneg (mul_nonneg hLG hΛ) (mul_pos (Real.sqrt_pos.mpr h1m_pos) hκ).le
  have hm := mul_le_mul_of_nonneg_left h2_pow hpre_nn
  linarith [show (L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * (2 * ρ_long ^ M) =
    (2 * L_G * Λ₀ / (Real.sqrt (1 - γ ^ 2) * κ)) * ρ_long ^ M by ring]

private def coalTwoEndDim (D_f : ℕ → ℕ) (J I M_f : ℕ) : ℕ → ℕ
  | 0 => flatDim D_f (2 * J + 1)
  | p + 1 =>
      if p < 2 * (I - J - 1) then D_f (2 * J + 2 + p)
      else flatDim (fun q ↦ D_f (2 * I + q)) (M_f - 2 * I)

private lemma flatDim_mono_eclf (D_s : ℕ → ℕ) :
    ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → flatDim D_s a₁ ≤ flatDim D_s a₂
  | _, 0, hle => by
      have h0 := Nat.eq_zero_of_le_zero hle; subst h0; exact le_rfl
  | a₁, a₂ + 1, hle => by
      by_cases ht : a₁ = a₂ + 1
      · subst ht; exact le_rfl
      · exact (flatDim_mono_eclf D_s (by omega : a₁ ≤ a₂)).trans (Nat.le_add_left _ _)

private lemma flatDim_add_le_of_lt_eclf (D_s : ℕ → ℕ) {m f : ℕ} (h : m < f) :
    D_s f + flatDim D_s m ≤ flatDim D_s f := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
  have h1 : flatDim D_s m ≤ flatDim D_s f' := flatDim_mono_eclf D_s (by omega)
  change D_s (f' + 1) + flatDim D_s m ≤ D_s (f' + 1) + flatDim D_s f'
  omega

private lemma flatDim_coalTwoEndDim_mid_eclf (D_f : ℕ → ℕ) (J I M_f : ℕ) :
    ∀ n : ℕ, n ≤ 2 * (I - J - 1) →
      flatDim (coalTwoEndDim D_f J I M_f) n = flatDim D_f (2 * J + 1 + n)
  | 0, _ => rfl
  | n + 1, hn => by
      have hlt : n < 2 * (I - J - 1) := by omega
      change coalTwoEndDim D_f J I M_f (n + 1) + flatDim (coalTwoEndDim D_f J I M_f) n =
        flatDim D_f (2 * J + 1 + (n + 1))
      dsimp only [coalTwoEndDim]
      rw [ite_eq_left hlt, flatDim_coalTwoEndDim_mid_eclf D_f J I M_f n (by omega)]
      have hadd : 2 * J + 1 + (n + 1) = (2 * J + 1 + n) + 1 := by omega
      have h2 : 2 * J + 2 + n = (2 * J + 1 + n) + 1 := by omega
      rw [hadd, h2]; rfl

private lemma flatDim_coalTwoEndDim_top_eclf (D_f : ℕ → ℕ) {J I M_f : ℕ}
    (hJI : J < I) (hIM : 2 * I ≤ M_f) :
    flatDim (coalTwoEndDim D_f J I M_f) (2 * (I - J - 1) + 1) = flatDim D_f M_f := by
  let K_mid := 2 * (I - J - 1)
  change coalTwoEndDim D_f J I M_f (K_mid + 1) + flatDim (coalTwoEndDim D_f J I M_f) K_mid =
    flatDim D_f M_f
  dsimp only [coalTwoEndDim]
  rw [ite_eq_right (lt_irrefl K_mid), flatDim_coalTwoEndDim_mid_eclf D_f J I M_f K_mid le_rfl]
  have hm_eq : 2 * J + 1 + K_mid = 2 * I - 1 := by dsimp only [K_mid]; omega
  rw [hm_eq]
  have h1 := flatDim_range_split_eq_eclf D_f (2 * I - 1) (M_f - 2 * I)
  have hfn : (fun q ↦ D_f (2 * I - 1 + 1 + q)) = (fun q ↦ D_f (2 * I + q)) := by
    funext q; congr 1; omega
  have htop : 2 * I - 1 + 1 + (M_f - 2 * I) = M_f := by omega
  rw [hfn, htop] at h1
  exact h1

/-- **`ECLF2` (`integratedFineSlice_coarse_expLayerCross`).**
    Integrated fine-slice rung-to-rung regularity step (`(E2)`): given a jointly continuous fine
    regional density `W_fine u y` on `[a_f, b_f]^{flatDim D_f M_f} × [a_c, b_c]^{flatDim D_c M_c}`
    (`2 * M_c + 1 ≤ M_f`, `a_f < b_f`) such that for every coarse
    `y ∈ [a_c, b_c]^{flatDim D_c M_c}`,
    `u ↦ W_fine u y` is `κ_f`-strongly midpoint-convex and satisfies
    `ExpLayerCrossLipOn D_f a_f b_f ℓ_f γ_f M_f` (`0 < κ_f`, `0 ≤ ℓ_f`, `0 ≤ γ_f < 1`), where
    varying coarse shell `k ≤ M_c` perturbs `W_fine` locally on fine shells `{2 * k, 2 * k + 1}`
    with Lipschitz slope `L_ker` and direct coarse-coarse mixed difference bounded by `m_dir` at
    the squared geometric rate, the integrated slice free energy
    `F_slice y = boxFreeEnergy (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u y)` satisfies
    `ExpLayerCrossLipOn D_c a_c b_c (m_dir + 2 * L_ker ^ 2 / (Real.sqrt (1 - γ_f ^ 2) * κ_f))
      (ρ_fine ^ 2) M_c F_slice` with `0 < ρ_fine ^ 2 < 1`
    (`ρ_fine := (1 / 2 : ℝ) ^ (1 / (expLayerMacroStep ((ℓ_f / (1 - γ_f ^ 2)) / κ_f) γ_f : ℝ))`),
    valid for all `0 ≤ γ_f < 1` (nearest-neighbour `γ_f = 0` included). -/
theorem integratedFineSlice_coarse_expLayerCross
    {D_f D_c : ℕ → ℕ} {a_f b_f a_c b_c κ_f ℓ_f γ_f L_ker m_dir : ℝ}
    (hlt_f : a_f < b_f) (hκ_f : 0 < κ_f) (hℓ_f : 0 ≤ ℓ_f)
    (hγ0 : 0 ≤ γ_f) (hγ1 : γ_f < 1) (hLk : 0 ≤ L_ker)
    {M_f M_c : ℕ} (hM_fc : 2 * M_c + 1 ≤ M_f)
    {W_fine : (Fin (flatDim D_f M_f) → ℝ) → (Fin (flatDim D_c M_c) → ℝ) → ℝ}
    (hWf_c : Continuous fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
      W_fine p.1 p.2)
    (hWf_sc : ∀ y : Fin (flatDim D_c M_c) → ℝ, (∀ idx, y idx ∈ Set.Icc a_c b_c) →
      MidConvexOn (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u y) κ_f)
    (hWf_X : ∀ y : Fin (flatDim D_c M_c) → ℝ, (∀ idx, y idx ∈ Set.Icc a_c b_c) →
      ExpLayerCrossLipOn D_f a_f b_f ℓ_f γ_f M_f (fun u ↦ W_fine u y))
    (hloc_lip : ∀ (k : ℕ), k ≤ M_c →
      ∀ (y : Fin (flatDim D_c M_c) → ℝ), (∀ idx, y idx ∈ Set.Icc a_c b_c) →
      ∀ (v v' : Fin (D_c k) → ℝ), (∀ i, v i ∈ Set.Icc a_c b_c) → (∀ i, v' i ∈ Set.Icc a_c b_c) →
        (∀ (f : ℕ), f ≤ M_f → f ≠ 2 * k → f ≠ 2 * k + 1 →
          ∀ (u : Fin (flatDim D_f M_f) → ℝ) (w : Fin (D_f f) → ℝ),
            W_fine (flatLayerSet D_f M_f f u w) (flatLayerSet D_c M_c k y v') -
              W_fine (flatLayerSet D_f M_f f u w) (flatLayerSet D_c M_c k y v) =
            W_fine u (flatLayerSet D_c M_c k y v') -
              W_fine u (flatLayerSet D_c M_c k y v)) ∧
        (∀ (u u' : Fin (flatDim D_f M_f) → ℝ),
          (∀ idx, u idx ∈ Set.Icc a_f b_f) → (∀ idx, u' idx ∈ Set.Icc a_f b_f) →
          |(W_fine u' (flatLayerSet D_c M_c k y v') - W_fine u' (flatLayerSet D_c M_c k y v)) -
              (W_fine u (flatLayerSet D_c M_c k y v') - W_fine u (flatLayerSet D_c M_c k y v))| ≤
            L_ker * Real.sqrt (∑ i : Fin (D_c k), (v' i - v i) ^ 2) *
              Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2)))
    (hdir_mix :
      let N_st := expLayerMacroStep ((ℓ_f / (1 - γ_f ^ 2)) / κ_f) γ_f
      let ρ_f := (1 / 2 : ℝ) ^ (1 / (N_st : ℝ))
      ∀ (I J : ℕ), J < I → I ≤ M_c →
        ∀ (y : Fin (flatDim D_c M_c) → ℝ), (∀ idx, y idx ∈ Set.Icc a_c b_c) →
        ∀ (u₁ u₂ : Fin (D_c I) → ℝ),
          (∀ i, u₁ i ∈ Set.Icc a_c b_c) → (∀ i, u₂ i ∈ Set.Icc a_c b_c) →
        ∀ (v₁ v₂ : Fin (D_c J) → ℝ),
          (∀ i, v₁ i ∈ Set.Icc a_c b_c) → (∀ i, v₂ i ∈ Set.Icc a_c b_c) →
        ∀ (u : Fin (flatDim D_f M_f) → ℝ), (∀ idx, u idx ∈ Set.Icc a_f b_f) →
          |(W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₂) -
                W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₁)) -
              (W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₂) -
                W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₁))| ≤
            m_dir * (ρ_f ^ 2) ^ (I - J - 1) *
              Real.sqrt (∑ i : Fin (D_c I), (u₂ i - u₁ i) ^ 2) *
              Real.sqrt (∑ i : Fin (D_c J), (v₂ i - v₁ i) ^ 2)) :
    let N_st := expLayerMacroStep ((ℓ_f / (1 - γ_f ^ 2)) / κ_f) γ_f
    let ρ_f := (1 / 2 : ℝ) ^ (1 / (N_st : ℝ))
    let F_slice : (Fin (flatDim D_c M_c) → ℝ) → ℝ :=
      fun y ↦ boxFreeEnergy (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u y)
    0 < ρ_f ^ 2 ∧ ρ_f ^ 2 < 1 ∧
    Continuous F_slice ∧
    ExpLayerCrossLipOn D_c a_c b_c
      (m_dir + 2 * L_ker ^ 2 / (Real.sqrt (1 - γ_f ^ 2) * κ_f)) (ρ_f ^ 2) M_c F_slice := by
  intro N_st ρ_f F_slice
  have hN_pos : 0 < N_st := expLayerMacroStep_pos _ _
  have hNr_pos : (0 : ℝ) < (N_st : ℝ) := by exact_mod_cast hN_pos
  have hρ_pos : 0 < ρ_f := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ_f < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hNr_pos)
  have hρ2_pos : 0 < ρ_f ^ 2 := pow_pos hρ_pos 2
  have hρ2_lt1 : ρ_f ^ 2 < 1 := by nlinarith
  have h1m_pos : 0 < 1 - γ_f ^ 2 := by nlinarith
  have hFs_c : Continuous F_slice := by
    have hswap : Continuous fun p : (Fin (flatDim D_c M_c) → ℝ) × (Fin (flatDim D_f M_f) → ℝ) ↦
        W_fine p.2 p.1 := hWf_c.comp (continuous_snd.prodMk continuous_fst)
    have hE := continuous_fibreFreeEnergy (a := a_f) (b := b_f) hlt_f
      (A := fun y u ↦ W_fine u y) (E₀ := fun _ ↦ 0) hswap continuous_const
    simp only [add_zero] at hE; exact hE
  refine ⟨hρ2_pos, hρ2_lt1, hFs_c, ?_⟩
  -- Prove `ExpLayerCrossLipOn` of `F_slice` across any coarse pair `J < I ≤ M_c`
  intro I J hJI hIMc y hy u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂
  have h2I_le : 2 * I ≤ M_f := by omega
  let K_mid := 2 * (I - J - 1)
  let M_coal := K_mid + 1
  let D_coal := coalTwoEndDim D_f J I M_f
  let e_coal : Fin (flatDim D_coal M_coal) ≃ Fin (flatDim D_f M_f) :=
    finCongr (flatDim_coalTwoEndDim_top_eclf D_f hJI h2I_le)
  let lo_f : ℕ → ℕ := fun p ↦ if p = 0 then 0 else 2 * J + 1 + p
  let hi_f : ℕ → ℕ := fun p ↦ if p < M_coal then 2 * J + 1 + p else M_f
  have hcoal_pair :
      (∀ (p : ℕ), p ≤ M_coal →
        ∀ (z : Fin (flatDim D_coal M_coal) → ℝ) (w₁ w₂ : Fin (D_coal p) → ℝ),
          let u_1 : Fin (flatDim D_f M_f) → ℝ :=
            fun idx ↦ flatLayerSet D_coal M_coal p z w₁ (e_coal.symm idx)
          let u_2 : Fin (flatDim D_f M_f) → ℝ :=
            fun idx ↦ flatLayerSet D_coal M_coal p z w₂ (e_coal.symm idx)
          (∑ idx : Fin (flatDim D_f M_f), (u_2 idx - u_1 idx) ^ 2 =
            ∑ q : Fin (D_coal p), (w₂ q - w₁ q) ^ 2) ∧
          (∀ f ≤ M_f, (f < lo_f p ∨ hi_f p < f) →
            flatLayerProj D_f M_f f u_1 = flatLayerProj D_f M_f f u_2)) ∧
      (∀ {y₀ : Fin (flatDim D_c M_c) → ℝ}, (∀ idx, y₀ idx ∈ Set.Icc a_c b_c) →
        ExpLayerCrossLipOn D_coal a_f b_f (ℓ_f / (1 - γ_f ^ 2)) γ_f M_coal
          (fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) y₀)) := by
    -- Verify that `flatLayerSet D_coal M_coal p z w` only alters fine layers in `[lo_f p, hi_f p]`
    -- and preserves squared Euclidean distance!
    have hset_coal_props : ∀ (p : ℕ), p ≤ M_coal →
        ∀ (z : Fin (flatDim D_coal M_coal) → ℝ) (w₁ w₂ : Fin (D_coal p) → ℝ),
          let u_1 : Fin (flatDim D_f M_f) → ℝ :=
            fun idx ↦ flatLayerSet D_coal M_coal p z w₁ (e_coal.symm idx)
          let u_2 : Fin (flatDim D_f M_f) → ℝ :=
            fun idx ↦ flatLayerSet D_coal M_coal p z w₂ (e_coal.symm idx)
          (∑ idx : Fin (flatDim D_f M_f), (u_2 idx - u_1 idx) ^ 2 =
            ∑ q : Fin (D_coal p), (w₂ q - w₁ q) ^ 2) ∧
          (∀ f ≤ M_f, (f < lo_f p ∨ hi_f p < f) →
            flatLayerProj D_f M_f f u_1 = flatLayerProj D_f M_f f u_2) := by
      intro p hp z w₁ w₂
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [e_coal.symm.sum_comp (fun k ↦ (flatLayerSet D_coal M_coal p z w₂ k -
          flatLayerSet D_coal M_coal p z w₁ k) ^ 2)]
        exact sum_sq_flatLayerSet_sub_eclf D_coal M_coal p hp z w₁ w₂
      · -- Compare `.val` range of `flatLayerProj D_f M_f f` vs `flatLayerSet D_coal M_coal p`!
        intro f hf h_out
        -- `flatLayerProj D_seq N k u` reads `u` only at indices inside the `k`-th slice
        -- Prove a tiny index-locality helper: if `u_1` and `u_2` agree at all indices where
        -- `flatLayerSet D_f M_f f 0 (1_i)` is nonzero, `flatLayerProj` agrees!
        -- Compare `.val` intervals of `flatLayerProj` and `flatLayerSet`
        -- Let's check `.val` intervals directly:
        -- In `flatDim D_f M_f`, layer `f` sits at `.val ∈ [offset_f, offset_f + D_f f)` where
        -- `offset_f = ∑_{k = f + 1}^{M_f} D_f k` (`flatDim D_f M_f - flatDim D_f f`)!
        have hproj_val : ∀ (D_s : ℕ → ℕ) (N k : ℕ) (hk : k ≤ N)
            (a₁ a₂ : Fin (flatDim D_s N) → ℝ),
            (∀ idx : Fin (flatDim D_s N),
              flatDim D_s N - flatDim D_s k ≤ idx.val →
              idx.val < flatDim D_s N - flatDim D_s k + D_s k →
              a₁ idx = a₂ idx) →
            flatLayerProj D_s N k a₁ = flatLayerProj D_s N k a₂ := by
          intro D_s N
          induction N with
          | zero =>
              intro k hk a₁ a₂ hval
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
              rw [flatLayerProj_zero_pos D_s rfl, flatLayerProj_zero_pos D_s rfl]
              funext i; exact hval i (by simp) (by simp [flatDim])
          | succ N' ih =>
              intro k hk a₁ a₂ hval
              have hle_dim : ∀ m ≤ N', flatDim D_s m ≤ flatDim D_s N' :=
                fun _ hm ↦ flatDim_mono_eclf D_s hm
              by_cases htop : k = N' + 1
              · subst htop
                rw [flatLayerProj_succ_pos D_s N' rfl, flatLayerProj_succ_pos D_s N' rfl]
                funext i
                exact hval (Fin.castAdd (flatDim D_s N') i) (by simp) (by simp [flatDim])
              · rw [flatLayerProj_succ_neg D_s N' htop, flatLayerProj_succ_neg D_s N' htop]
                have hk_le : k ≤ N' := by omega
                have hfk : flatDim D_s k ≤ flatDim D_s N' := hle_dim k hk_le
                refine ih k hk_le (flatTail D_s N' a₁) (flatTail D_s N' a₂) fun idx hlo hhi ↦ ?_
                exact hval (Fin.natAdd (D_s (N' + 1)) idx)
                  (by simp [flatDim]; omega) (by simp [flatDim]; omega)
        have hset_val_off : ∀ (D_s : ℕ → ℕ) (N k : ℕ) (hk : k ≤ N)
            (z₀ : Fin (flatDim D_s N) → ℝ) (v₀ : Fin (D_s k) → ℝ)
            (idx : Fin (flatDim D_s N)),
            (idx.val < flatDim D_s N - flatDim D_s k ∨
              flatDim D_s N - flatDim D_s k + D_s k ≤ idx.val) →
            flatLayerSet D_s N k z₀ v₀ idx = z₀ idx := by
          intro D_s N
          induction N with
          | zero =>
              intro k hk _ _ idx h_off
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
              have := idx.isLt; simp [flatDim] at h_off this; omega
          | succ N' ih =>
              intro k hk z₀ v₀ idx h_off
              have hle_dim : ∀ m ≤ N', flatDim D_s m ≤ flatDim D_s N' :=
                fun _ hm ↦ flatDim_mono_eclf D_s hm
              by_cases htop : k = N' + 1
              · subst htop
                rw [flatLayerSet_succ_pos D_s N' rfl]
                induction idx using Fin.addCases with
                | left a =>
                    have ha := a.isLt; simp [flatDim] at h_off; omega
                | right b => rw [Fin.append_right]; rfl
              · rw [flatLayerSet_succ_neg D_s N' htop]
                have hk_le : k ≤ N' := by omega
                have hfk : flatDim D_s k ≤ flatDim D_s N' := hle_dim k hk_le
                induction idx using Fin.addCases with
                | left a => rw [Fin.append_left]; rfl
                | right b =>
                    rw [Fin.append_right]
                    refine ih k hk_le (flatTail D_s N' z₀) v₀ b ?_
                    simp [flatDim] at h_off; omega
        have hmono_Df : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ → flatDim D_f a₁ ≤ flatDim D_f a₂ :=
          fun _ _ hle ↦ flatDim_mono_eclf D_f hle
        have htop_dim := flatDim_coalTwoEndDim_top_eclf D_f hJI h2I_le
        refine hproj_val D_f M_f f hf _ _ fun idx hlo hhi ↦ ?_
        -- Show `e_coal.symm idx` lies outside the `p`-th slice of `D_coal`!
        have hoff_p : (e_coal.symm idx).val < flatDim D_coal M_coal - flatDim D_coal p ∨
            flatDim D_coal M_coal - flatDim D_coal p + D_coal p ≤ (e_coal.symm idx).val := by
          have hval_eq : (e_coal.symm idx).val = idx.val := rfl
          rw [hval_eq, htop_dim]
          by_cases hp0 : p = 0
          · subst hp0
            dsimp only [lo_f, hi_f] at h_out
            have hM_pos : 0 < M_coal := Nat.succ_pos _
            simp only [ ↓reduceIte, hM_pos, Nat.add_zero] at h_out
            rcases h_out with hlt0 | hgt
            · omega
            · left
              have hfd0 : flatDim D_coal 0 = flatDim D_f (2 * J + 1) := rfl
              have hstep_f : D_f f + flatDim D_f (2 * J + 1) ≤ flatDim D_f f :=
                flatDim_add_le_of_lt_eclf D_f hgt
              have hle_Mf : flatDim D_f f ≤ flatDim D_f M_f := hmono_Df f M_f hf
              rw [hfd0]; omega
          · by_cases hp_top : p = M_coal
            · subst hp_top
              dsimp only [lo_f, hi_f, M_coal, K_mid] at h_out
              have hne0 : 2 * (I - J - 1) + 1 ≠ 0 := Nat.succ_ne_zero _
              simp only [hne0, ↓reduceIte, lt_irrefl] at h_out
              rcases h_out with hlt_top | hgt_Mf
              · right
                have hfd_top : flatDim D_coal M_coal = flatDim D_f M_f := htop_dim
                have hDc_top : D_coal M_coal =
                    flatDim (fun q ↦ D_f (2 * I + q)) (M_f - 2 * I) := by
                  dsimp only [D_coal, M_coal, coalTwoEndDim]
                  rw [ite_eq_right (lt_irrefl K_mid)]
                have hr_sp := flatDim_range_split_eq_eclf D_f (2 * I - 1) (M_f - 2 * I)
                have hfn : (fun q ↦ D_f (2 * I - 1 + 1 + q)) = (fun q ↦ D_f (2 * I + q)) := by
                  funext q; congr 1; omega
                have htop_i : 2 * I - 1 + 1 + (M_f - 2 * I) = M_f := by omega
                rw [hfn, htop_i] at hr_sp
                have hle_f : flatDim D_f f ≤ flatDim D_f (2 * I - 1) := hmono_Df _ _ (by omega)
                rw [hfd_top, hDc_top]; omega
              · omega
            · -- Middle layer `1 ≤ p < M_coal` (`p = p' + 1`, `p' < K_mid`)
              have hp_lt : p < M_coal := by omega
              have hp_le_K : p ≤ K_mid := by dsimp only [M_coal] at hp_lt; omega
              have hfd_p : flatDim D_coal p = flatDim D_f (2 * J + 1 + p) :=
                flatDim_coalTwoEndDim_mid_eclf D_f J I M_f p hp_le_K
              have hDc_p : D_coal p = D_f (2 * J + 1 + p) := by
                obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
                dsimp only [D_coal, coalTwoEndDim]
                rw [ite_eq_left (by omega : p' < K_mid)]
                congr 1; omega
              dsimp only [lo_f, hi_f] at h_out
              simp only [hp0, hp_lt, ↓reduceIte] at h_out
              rw [hfd_p, hDc_p]
              rcases h_out with hlt_p | hgt_p
              · right
                have hle1 : flatDim D_f f ≤ flatDim D_f (2 * J + p) := hmono_Df _ _ (by omega)
                have hle_Mf : flatDim D_f (2 * J + 1 + p) ≤ flatDim D_f M_f :=
                  hmono_Df _ _ (by dsimp only [M_coal, K_mid] at hp_lt; omega)
                have hsucc : flatDim D_f (2 * J + 1 + p) =
                    D_f (2 * J + 1 + p) + flatDim D_f (2 * J + p) := by
                  have ha : 2 * J + 1 + p = (2 * J + p) + 1 := by omega
                  rw [ha]; rfl
                rw [hsucc] at hle_Mf ⊢
                omega
              · left
                have hstep_f : D_f f + flatDim D_f (2 * J + 1 + p) ≤ flatDim D_f f :=
                  flatDim_add_le_of_lt_eclf D_f hgt_p
                have hle_Mf : flatDim D_f f ≤ flatDim D_f M_f := hmono_Df f M_f hf
                omega
        rw [hset_val_off D_coal M_coal p hp z w₁ (e_coal.symm idx) hoff_p,
          hset_val_off D_coal M_coal p hp z w₂ (e_coal.symm idx) hoff_p]
    refine ⟨hset_coal_props, fun {y₀} hy₀ ↦ ?_⟩
    have hX_y := hWf_X y₀ hy₀
    -- Now conclude `ExpLayerCrossLipOn` on `D_coal` from `expLayerCross_block_mixed_le` on `D_f`!
    intro p q hqp hpM z hz w₁ w₂ hw₁ hw₂ s₁ s₂ hs₁ hs₂
    -- Split `D_f M_f` at `m_cut := hi_f q` (`hi_f q < lo_f p ≤ M_f` since `q < p ≤ M_coal`!)
    have hq_lt_M : q < M_coal := lt_of_lt_of_le hqp hpM
    have hhi_q : hi_f q = 2 * J + 1 + q := by dsimp only [hi_f]; rw [ite_eq_left hq_lt_M]
    have hlo_p : lo_f p = 2 * J + 1 + p := by
      dsimp only [lo_f]; rw [ite_eq_right (by omega : p ≠ 0)]
    let m_cut := 2 * J + 1 + q
    let r_cut := M_f - (m_cut + 1)
    have hm_cut_eq : m_cut + 1 + r_cut = M_f := by
      dsimp only [m_cut, r_cut, M_coal, K_mid] at *; omega
    have hm_cut_dim : flatDim D_f (m_cut + 1 + r_cut) = flatDim D_f M_f :=
      congrArg (flatDim D_f) hm_cut_eq
    let W_c : (Fin (flatDim D_f (m_cut + 1 + r_cut)) → ℝ) → ℝ :=
      fun u ↦ W_fine (fun idx ↦ u (Fin.cast hm_cut_dim.symm idx)) y₀
    have hWc_X : ExpLayerCrossLipOn D_f a_f b_f ℓ_f γ_f (m_cut + 1 + r_cut) W_c :=
      expLayerCross_cast_eclf hm_cut_eq hX_y
    obtain ⟨_, hblk_c⟩ := expLayerCross_block_mixed_le hℓ_f hγ0 hγ1 hWc_X
    -- Express the four vectors through `e_cut := flatRangeSplitEquiv D_f m_cut r_cut`!
    let e_cut := flatRangeSplitEquiv D_f m_cut r_cut
    let D_in_cut := fun k ↦ D_f (m_cut + 1 + k)
    -- Project `z` with `w₁/w₂` on `p` (inner to `m_cut`) and `s₁/s₂` on `q` (outer to `m_cut`)!
    let y_in1 : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
      flatLayerSet D_coal M_coal p z w₁
        (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
    let y_in2 : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
      flatLayerSet D_coal M_coal p z w₂
        (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
    let w_out1 : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
      flatLayerSet D_coal M_coal q z s₁
        (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
    let w_out2 : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
      flatLayerSet D_coal M_coal q z s₂
        (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
    -- Express each of the 4 corner points `(w_a, s_b)` via `Fin.append` across `e_cut`
    have hcorner : ∀ (wa : Fin (D_coal p) → ℝ) (sb : Fin (D_coal q) → ℝ),
        let y_a : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
          flatLayerSet D_coal M_coal p z wa
            (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
        let w_b : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
          flatLayerSet D_coal M_coal q z sb
            (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
        (fun idx : Fin (flatDim D_f M_f) ↦
          flatLayerSet D_coal M_coal p (flatLayerSet D_coal M_coal q z sb) wa (e_coal.symm idx)) =
        (fun idx ↦ Fin.append y_a w_b (e_cut.symm (Fin.cast hm_cut_dim.symm idx))) := by
      intro wa sb y_a w_b
      funext idx
      generalize hj_def : e_cut.symm (Fin.cast hm_cut_dim.symm idx) = j
      have hidx_eq : Fin.cast hm_cut_dim (e_cut j) = idx := by
        rw [← hj_def, e_cut.apply_symm_apply]; ext; rfl
      -- Notice `flatDim D_in_cut r_cut = flatDim D_f M_f - flatDim D_f m_cut`!
      have hDin_val : flatDim D_in_cut r_cut = flatDim D_f M_f - flatDim D_f m_cut := by
        have hr := flatDim_range_split_eq_eclf D_f m_cut r_cut
        rw [hm_cut_eq] at hr; dsimp only [D_in_cut]; omega
      have htop_dim := flatDim_coalTwoEndDim_top_eclf D_f hJI h2I_le
      have hfd_q : flatDim D_coal q = flatDim D_f m_cut := by
        by_cases hq0 : q = 0
        · subst hq0; rfl
        · exact flatDim_coalTwoEndDim_mid_eclf D_f J I M_f q
            (by dsimp only [M_coal] at hq_lt_M; omega)
      induction j using Fin.addCases with
      | left a =>
          rw [Fin.append_left]
          dsimp only [y_a]
          have h1 : Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) a)) = idx := hidx_eq
          rw [h1]
          -- On `a`, `idx.val < flatDim D_in_cut r_cut = flatDim D_coal M_coal - flatDim D_coal q`,
          -- so `flatLayerSet ... q z sb` leaves `z` untouched outside `p`!
          -- Commute `q` outside `p` via `flatLayerSet_comm_eclf` and check `q` is off-slice
          rw [flatLayerSet_comm_eclf D_coal M_coal p q (ne_of_gt hqp)]
          have ha_lt : (e_coal.symm idx).val < flatDim D_coal M_coal - flatDim D_coal q := by
            have hv : (e_coal.symm idx).val = a.val := by
              rw [← h1]; simp [e_coal, e_cut, flatRangeSplitEquiv, finCongr_symm, finCongr_apply]
            rw [hv, htop_dim, hfd_q]; linarith [a.isLt]
          -- Reuse off-slice property of `flatLayerSet`!
          have hoff_q : ∀ (D_s : ℕ → ℕ) (N k : ℕ), k ≤ N →
              ∀ (z₀ : Fin (flatDim D_s N) → ℝ) (v₀ : Fin (D_s k) → ℝ) (ix : Fin (flatDim D_s N)),
                ix.val < flatDim D_s N - flatDim D_s k →
                flatLayerSet D_s N k z₀ v₀ ix = z₀ ix := by
            intro D_s N
            induction N with
            | zero =>
                intro k hk _ _ ix hlt_ix
                have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
                simp at hlt_ix
            | succ N' ih =>
                intro k hk z₀ v₀ ix hlt_ix
                have hle_d : ∀ m ≤ N', flatDim D_s m ≤ flatDim D_s N' :=
                  fun _ hm ↦ flatDim_mono_eclf D_s hm
                by_cases htop : k = N' + 1
                · subst htop; simp at hlt_ix
                · rw [flatLayerSet_succ_neg D_s N' htop]
                  have hk_le : k ≤ N' := by omega
                  have hfk := hle_d k hk_le
                  induction ix using Fin.addCases with
                  | left a' => rw [Fin.append_left]; rfl
                  | right b' =>
                      rw [Fin.append_right]
                      exact ih k hk_le _ _ b' (by simp [flatDim] at hlt_ix; omega)
          exact hoff_q D_coal M_coal q hq_lt_M.le _ sb (e_coal.symm idx) ha_lt
      | right b =>
          rw [Fin.append_right]
          dsimp only [w_b]
          have h1 : Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) b)) = idx :=
            hidx_eq
          rw [h1]
          -- On `b`, `idx.val` lies strictly past the `p`-th slice of `D_coal`
          have hb_ge : flatDim D_coal M_coal - flatDim D_coal p + D_coal p ≤
              (e_coal.symm idx).val := by
            have hv : (e_coal.symm idx).val = flatDim D_in_cut r_cut + b.val := by
              rw [← h1]; simp [e_coal, e_cut, flatRangeSplitEquiv, finCongr_symm, finCongr_apply]
            rw [hv, htop_dim, hDin_val]
            -- Need `flatDim D_f m_cut ≤ flatDim D_coal p - D_coal p` for `q < p ≤ M_coal`!
            have hqp_dim : flatDim D_f m_cut + D_coal p ≤ flatDim D_coal p := by
              obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
              have hle_qp' : flatDim D_f m_cut ≤ flatDim D_coal p' := by
                have hp'_le : p' ≤ K_mid := by dsimp only [M_coal] at hpM; omega
                rw [flatDim_coalTwoEndDim_mid_eclf D_f J I M_f p' hp'_le]
                exact flatDim_mono_eclf D_f (by dsimp only [m_cut]; omega)
              change flatDim D_f m_cut + D_coal (p' + 1) ≤ D_coal (p' + 1) + flatDim D_coal p'
              omega
            have hle_M : flatDim D_coal p ≤ flatDim D_f M_f := by
              rw [← htop_dim]; exact flatDim_mono_eclf D_coal hpM
            omega
          have hoff_p : ∀ (D_s : ℕ → ℕ) (N k : ℕ), k ≤ N →
              ∀ (z₀ : Fin (flatDim D_s N) → ℝ) (v₀ : Fin (D_s k) → ℝ) (ix : Fin (flatDim D_s N)),
                flatDim D_s N - flatDim D_s k + D_s k ≤ ix.val →
                flatLayerSet D_s N k z₀ v₀ ix = z₀ ix := by
            intro D_s N
            induction N with
            | zero =>
                intro k hk _ _ ix hge_ix
                have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
                have := ix.isLt; simp [flatDim] at hge_ix this; omega
            | succ N' ih =>
                intro k hk z₀ v₀ ix hge_ix
                have hle_d : ∀ m ≤ N', flatDim D_s m ≤ flatDim D_s N' :=
                  fun _ hm ↦ flatDim_mono_eclf D_s hm
                by_cases htop : k = N' + 1
                · subst htop
                  rw [flatLayerSet_succ_pos D_s N' rfl]
                  induction ix using Fin.addCases with
                  | left a' => have := a'.isLt; simp [flatDim] at hge_ix; omega
                  | right b' => rw [Fin.append_right]; rfl
                · rw [flatLayerSet_succ_neg D_s N' htop]
                  have hk_le : k ≤ N' := by omega
                  have hfk := hle_d k hk_le
                  induction ix using Fin.addCases with
                  | left a' => have := a'.isLt; simp [flatDim] at hge_ix; omega
                  | right b' =>
                      rw [Fin.append_right]
                      exact ih k hk_le _ _ b' (by simp [flatDim] at hge_ix; omega)
          exact hoff_p D_coal M_coal p hpM _ wa (e_coal.symm idx) hb_ge
    -- Apply `hblk_c` with `m₁ := p - q - 1` and `m₂ := m_cut`
    have hm₁_le : p - q - 1 ≤ r_cut := by
      dsimp only [r_cut, m_cut, M_coal, K_mid] at *; omega
    let w_z0 : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
      z (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
    let y_z0 : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
      z (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
    have hz_in_eq : ∀ (wa : Fin (D_coal p) → ℝ),
        let y_a : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
          flatLayerSet D_coal M_coal p z wa
            (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
        (fun idx : Fin (flatDim D_f M_f) ↦
          flatLayerSet D_coal M_coal p z wa (e_coal.symm idx)) =
        (fun idx ↦ Fin.append y_a w_z0 (e_cut.symm (Fin.cast hm_cut_dim.symm idx))) := by
      intro wa y_a
      have hc0 := hcorner wa (flatLayerProj D_coal M_coal q z)
      simpa only [flatLayerSet_self_eclf D_coal M_coal q z] using hc0
    have hz_out_eq : ∀ (sb : Fin (D_coal q) → ℝ),
        let w_b : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
          flatLayerSet D_coal M_coal q z sb
            (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
        (fun idx : Fin (flatDim D_f M_f) ↦
          flatLayerSet D_coal M_coal q z sb (e_coal.symm idx)) =
        (fun idx ↦ Fin.append y_z0 w_b (e_cut.symm (Fin.cast hm_cut_dim.symm idx))) := by
      intro sb w_b
      have hc0 := hcorner (flatLayerProj D_coal M_coal p z) sb
      have hpr_ne : flatLayerProj D_coal M_coal p (flatLayerSet D_coal M_coal q z sb) =
          flatLayerProj D_coal M_coal p z :=
        flatLayerProj_flatLayerSet_ne_eclf D_coal M_coal p q (ne_of_gt hqp) z sb
      have hlhs : flatLayerSet D_coal M_coal p (flatLayerSet D_coal M_coal q z sb)
          (flatLayerProj D_coal M_coal p z) = flatLayerSet D_coal M_coal q z sb := by
        rw [← hpr_ne, flatLayerSet_self_eclf]
      simpa only [hlhs, flatLayerSet_self_eclf D_coal M_coal p z] using hc0
    have hbd := hblk_c (p - q - 1) m_cut le_rfl hm₁_le
      y_in1 y_in2
      (fun k ↦ flatLayerSet_mem_box_eclf M_coal p hz hw₁ _)
      (fun k ↦ flatLayerSet_mem_box_eclf M_coal p hz hw₂ _)
      (fun r' hr' ↦ by
        have h1 := (flatRangeSplit_proj_eclf D_f m_cut r_cut y_in1 w_z0).1 r'
          (hr'.le.trans hm₁_le)
        have h2 := (flatRangeSplit_proj_eclf D_f m_cut r_cut y_in2 w_z0).1 r'
          (hr'.le.trans hm₁_le)
        rw [← h1, ← h2]
        have hp_prop := (hset_coal_props p hpM z w₁ w₂).2 (m_cut + 1 + r') (by omega)
          (Or.inl (by rw [hlo_p]; dsimp only [m_cut]; omega))
        have htr : ∀ (N' : ℕ) (hN' : m_cut + 1 + r_cut = N')
            (a₁ a₂ : Fin (flatDim D_f N') → ℝ),
            flatLayerProj D_f N' (m_cut + 1 + r') a₁ =
              flatLayerProj D_f N' (m_cut + 1 + r') a₂ →
            flatLayerProj D_f (m_cut + 1 + r_cut) (m_cut + 1 + r')
              (fun ix ↦ a₁ (Fin.cast (congrArg (flatDim D_f) hN') ix)) =
            flatLayerProj D_f (m_cut + 1 + r_cut) (m_cut + 1 + r')
              (fun ix ↦ a₂ (Fin.cast (congrArg (flatDim D_f) hN') ix)) := by
          intro N' hN' a₁ a₂ heq; subst hN'; exact heq
        have hp_tr := htr M_f hm_cut_eq _ _ hp_prop
        have hc1 : (fun ix : Fin (flatDim D_f (m_cut + 1 + r_cut)) ↦
            flatLayerSet D_coal M_coal p z w₁ (e_coal.symm (Fin.cast hm_cut_dim ix))) =
            (fun ix ↦ Fin.append y_in1 w_z0 (e_cut.symm ix)) := by
          funext ix
          have h := congrFun (hz_in_eq w₁) (Fin.cast hm_cut_dim ix)
          simpa using h
        have hc2 : (fun ix : Fin (flatDim D_f (m_cut + 1 + r_cut)) ↦
            flatLayerSet D_coal M_coal p z w₂ (e_coal.symm (Fin.cast hm_cut_dim ix))) =
            (fun ix ↦ Fin.append y_in2 w_z0 (e_cut.symm ix)) := by
          funext ix
          have h := congrFun (hz_in_eq w₂) (Fin.cast hm_cut_dim ix)
          simpa using h
        rwa [hc1, hc2] at hp_tr)
      w_out1 w_out2
      (fun k ↦ flatLayerSet_mem_box_eclf M_coal q hz hs₁ _)
      (fun k ↦ flatLayerSet_mem_box_eclf M_coal q hz hs₂ _)
      (fun j hgt hle ↦ absurd (lt_of_lt_of_le hgt hle) (lt_irrefl m_cut))
    -- Identify the four corner values and the two Euclidean norms in `hbd`
    have hWc_eval : ∀ (wa : Fin (D_coal p) → ℝ) (sb : Fin (D_coal q) → ℝ),
        let y_a : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
          flatLayerSet D_coal M_coal p z wa
            (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
        let w_b : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
          flatLayerSet D_coal M_coal q z sb
            (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
        W_c (fun ix ↦ Fin.append y_a w_b (e_cut.symm ix)) =
          W_fine (fun idx ↦ flatLayerSet D_coal M_coal p
            (flatLayerSet D_coal M_coal q z sb) wa (e_coal.symm idx)) y₀ := by
      intro wa sb y_a w_b
      dsimp only [W_c]
      rw [← hcorner wa sb]
    rw [hWc_eval w₂ s₂, hWc_eval w₁ s₂, hWc_eval w₂ s₁, hWc_eval w₁ s₁] at hbd
    have hnorm_in : (∑ idx : Fin (flatDim D_in_cut r_cut), (y_in2 idx - y_in1 idx) ^ 2) =
        ∑ k : Fin (D_coal p), (w₂ k - w₁ k) ^ 2 := by
      have h1 := (hset_coal_props p hpM z w₁ w₂).1
      rw [← h1, hz_in_eq w₁, hz_in_eq w₂]
      let e_tot : Fin (flatDim D_in_cut r_cut + flatDim D_f m_cut) ≃ Fin (flatDim D_f M_f) :=
        e_cut.trans (finCongr hm_cut_dim)
      have harg : ∀ idx : Fin (flatDim D_f M_f),
          e_cut.symm (Fin.cast hm_cut_dim.symm idx) = e_tot.symm idx := fun _ ↦ rfl
      simp_rw [harg]
      rw [e_tot.symm.sum_comp (fun j ↦
        (Fin.append y_in2 w_z0 j - Fin.append y_in1 w_z0 j) ^ 2), sum_sq_append]
      have h0 : ∑ j : Fin (flatDim D_f m_cut), (w_z0 j - w_z0 j) ^ 2 = 0 := by simp
      linarith
    have hnorm_out : (∑ idx : Fin (flatDim D_f m_cut), (w_out2 idx - w_out1 idx) ^ 2) =
        ∑ k : Fin (D_coal q), (s₂ k - s₁ k) ^ 2 := by
      have h1 := (hset_coal_props q hq_lt_M.le z s₁ s₂).1
      rw [← h1, hz_out_eq s₁, hz_out_eq s₂]
      let e_tot : Fin (flatDim D_in_cut r_cut + flatDim D_f m_cut) ≃ Fin (flatDim D_f M_f) :=
        e_cut.trans (finCongr hm_cut_dim)
      have harg : ∀ idx : Fin (flatDim D_f M_f),
          e_cut.symm (Fin.cast hm_cut_dim.symm idx) = e_tot.symm idx := fun _ ↦ rfl
      simp_rw [harg]
      rw [e_tot.symm.sum_comp (fun j ↦
        (Fin.append y_z0 w_out2 j - Fin.append y_z0 w_out1 j) ^ 2), sum_sq_append]
      have h0 : ∑ j : Fin (flatDim D_in_cut r_cut), (y_z0 j - y_z0 j) ^ 2 = 0 := by simp
      linarith
    have hexp_eq : p - q - 1 + (m_cut - m_cut) = p - q - 1 := by omega
    rw [hnorm_in, hnorm_out, hexp_eq] at hbd
    exact hbd
  obtain ⟨hset_coal_props, hcoal_X⟩ := hcoal_pair
  -- One-sided mixed free-energy bound along `u_seg s := (1 - s) • u₁ + s • u₂` for any `(va, vb)`
  let du := Real.sqrt (∑ i : Fin (D_c I), (u₂ i - u₁ i) ^ 2)
  have hdu_nn : 0 ≤ du := Real.sqrt_nonneg _
  let u_seg : ℝ → Fin (D_c I) → ℝ := fun s i ↦ (1 - s) * u₁ i + s * u₂ i
  have hu_seg_0 : u_seg 0 = u₁ := by funext i; dsimp only [u_seg]; ring
  have hu_seg_1 : u_seg 1 = u₂ := by funext i; dsimp only [u_seg]; ring
  have hu_seg_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, u_seg s i ∈ Set.Icc a_c b_c :=
    fun s hs i ↦ ⟨by nlinarith [hs.1, hs.2, (hu₁ i).1, (hu₂ i).1],
      by nlinarith [hs.1, hs.2, (hu₁ i).2, (hu₂ i).2]⟩
  have hu_seg_c : Continuous u_seg :=
    continuous_pi fun i ↦ ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hu_seg_dist : ∀ s s' : ℝ,
      Real.sqrt (∑ i : Fin (D_c I), (u_seg s' i - u_seg s i) ^ 2) = |s' - s| * du := by
    intro s s'
    have heq : (∑ i : Fin (D_c I), (u_seg s' i - u_seg s i) ^ 2) =
        (s' - s) ^ 2 * ∑ i : Fin (D_c I), (u₂ i - u₁ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u_seg]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- Fine multi-layer constancy helper for `(hloc_lip k ...).1`
  have hfine_const_off : ∀ {k : ℕ} (hk : k ≤ M_c)
      {y₀ : Fin (flatDim D_c M_c) → ℝ} (hy₀ : ∀ idx, y₀ idx ∈ Set.Icc a_c b_c)
      {wa wb : Fin (D_c k) → ℝ}
      (hwa : ∀ i, wa i ∈ Set.Icc a_c b_c) (hwb : ∀ i, wb i ∈ Set.Icc a_c b_c)
      (u u' : Fin (flatDim D_f M_f) → ℝ),
      (∀ f ≤ M_f, (f = 2 * k ∨ f = 2 * k + 1) →
        flatLayerProj D_f M_f f u = flatLayerProj D_f M_f f u') →
      W_fine u' (flatLayerSet D_c M_c k y₀ wb) - W_fine u' (flatLayerSet D_c M_c k y₀ wa) =
        W_fine u (flatLayerSet D_c M_c k y₀ wb) - W_fine u (flatLayerSet D_c M_c k y₀ wa) := by
    intro k hk y₀ hy₀ wa wb hwa hwb u u' hsame
    have hloc1 := (hloc_lip k hk y₀ hy₀ wa wb hwa hwb).1
    let p_seq := layerPrefixVec D_f M_f u u'
    have hstep_eq : ∀ n ≤ M_f + 1,
        W_fine (p_seq n) (flatLayerSet D_c M_c k y₀ wb) -
          W_fine (p_seq n) (flatLayerSet D_c M_c k y₀ wa) =
        W_fine u (flatLayerSet D_c M_c k y₀ wb) -
          W_fine u (flatLayerSet D_c M_c k y₀ wa) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro hn
          have hnM : n ≤ M_f := by omega
          rw [← ih (by omega)]
          dsimp only [p_seq, layerPrefixVec]
          by_cases h2k : n = 2 * k ∨ n = 2 * k + 1
          · have hpr : flatLayerProj D_f M_f n u' = flatLayerProj D_f M_f n (p_seq n) := by
              rw [layerPrefixVec_proj_eclf D_f M_f u u' n n hnM, ite_eq_right (lt_irrefl n)]
              exact (hsame n hnM h2k).symm
            rw [hpr, flatLayerSet_self_eclf]
          · have h2k' : n ≠ 2 * k ∧ n ≠ 2 * k + 1 := not_or.mp h2k
            exact hloc1 n hnM h2k'.1 h2k'.2 (p_seq n) (flatLayerProj D_f M_f n u')
    have htop := hstep_eq (M_f + 1) le_rfl
    dsimp only [p_seq] at htop
    rwa [layerPrefixVec_top_eclf D_f M_f u u'] at htop
  have hone_side : ∀ (va vb : Fin (D_c J) → ℝ),
      (∀ i, va i ∈ Set.Icc a_c b_c) → (∀ i, vb i ∈ Set.Icc a_c b_c) →
      (F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y vb) u₂) -
          F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y vb) u₁)) -
        (F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y va) u₂) -
          F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y va) u₁)) ≤
      (m_dir + 2 * L_ker ^ 2 / (Real.sqrt (1 - γ_f ^ 2) * κ_f)) * (ρ_f ^ 2) ^ (I - J - 1) *
        du * Real.sqrt (∑ i : Fin (D_c J), (vb i - va i) ^ 2) := by
    intro va vb hva hvb
    let dva := Real.sqrt (∑ i : Fin (D_c J), (vb i - va i) ^ 2)
    have hdva_nn : 0 ≤ dva := Real.sqrt_nonneg _
    let y_base_a := flatLayerSet D_c M_c J y va
    let y_base_b := flatLayerSet D_c M_c J y vb
    have hy_ba : ∀ idx, y_base_a idx ∈ Set.Icc a_c b_c :=
      flatLayerSet_mem_box_eclf M_c J hy hva
    have hy_bb : ∀ idx, y_base_b idx ∈ Set.Icc a_c b_c :=
      flatLayerSet_mem_box_eclf M_c J hy hvb
    let y_a : ℝ → Fin (flatDim D_c M_c) → ℝ := fun s ↦ flatLayerSet D_c M_c I y_base_a (u_seg s)
    let y_b : ℝ → Fin (flatDim D_c M_c) → ℝ := fun s ↦ flatLayerSet D_c M_c I y_base_b (u_seg s)
    have hya_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ idx, y_a s idx ∈ Set.Icc a_c b_c :=
      fun s hs ↦ flatLayerSet_mem_box_eclf M_c I hy_ba (hu_seg_box s hs)
    have hyb_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ idx, y_b s idx ∈ Set.Icc a_c b_c :=
      fun s hs ↦ flatLayerSet_mem_box_eclf M_c I hy_bb (hu_seg_box s hs)
    have hya_c : Continuous y_a := (continuous_flatLayerSet_eclf D_c M_c I y_base_a).comp hu_seg_c
    have hWa_c : ∀ s : ℝ, Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦ W_fine u (y_a s) :=
      fun s ↦ hWf_c.comp (continuous_id.prodMk (continuous_const (y := y_a s)))
    have hWb_c : ∀ s : ℝ, Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦ W_fine u (y_b s) :=
      fun s ↦ hWf_c.comp (continuous_id.prodMk (continuous_const (y := y_b s)))
    let m_eff := m_dir * (ρ_f ^ 2) ^ (I - J - 1) * du * dva
    let C_fade := (2 * L_ker ^ 2 / (Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
      (ρ_f ^ 2) ^ (I - J - 1) * du * dva
    let ℓ₁ := L_ker * du
    have hℓ₁_nn : 0 ≤ ℓ₁ := mul_nonneg hLk hdu_nn
    -- Sub-step bound across any `s, s' ∈ [0, 1]`
    have hstep_sub : ∀ {s s' : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
        (F_slice (y_b s') - F_slice (y_b s)) - (F_slice (y_a s') - F_slice (y_a s)) ≤
          (m_eff + C_fade) * |s' - s| + (ℓ₁ ^ 2 / κ_f) * |s' - s| ^ 2 := by
      intro s s' hs hs'
      have hup := boxFreeEnergy_sub_le hlt_f (hWb_c s) (hWb_c s')
      have hlow := le_boxFreeEnergy_sub hlt_f (hWa_c s) (hWa_c s')
      have hda_c : Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦
          W_fine u (y_a s') - W_fine u (y_a s) := (hWa_c s').sub (hWa_c s)
      have hdb_c : Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦
          W_fine u (y_b s') - W_fine u (y_b s) := (hWb_c s').sub (hWb_c s)
      -- 1. Direct mixed difference `ht1`
      have ht1 : boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_b s))
            (fun u ↦ W_fine u (y_b s') - W_fine u (y_b s)) ≤
          boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_b s))
            (fun u ↦ W_fine u (y_a s') - W_fine u (y_a s)) + m_eff * |s' - s| := by
        have hm := boxProbExpect_mono hlt_f (hWb_c s)
          (φ := fun u ↦ W_fine u (y_b s') - W_fine u (y_b s))
          (ψ := fun u ↦ (W_fine u (y_a s') - W_fine u (y_a s)) + m_eff * |s' - s|)
          hdb_c (hda_c.add continuous_const)
          (fun u hu ↦ by
            have hd := hdir_mix I J hJI hIMc y hy (u_seg s) (u_seg s')
              (hu_seg_box s hs) (hu_seg_box s' hs') va vb hva hvb u hu
            rw [hu_seg_dist s s'] at hd
            have hd2 := (abs_le.mp hd).2
            dsimp only [y_a, y_b, y_base_a, y_base_b, m_eff] at hd2 ⊢
            linarith [show m_dir * (ρ_f ^ 2) ^ (I - J - 1) * (|s' - s| * du) * dva =
              m_dir * (ρ_f ^ 2) ^ (I - J - 1) * du * dva * |s' - s| by ring])
        rw [boxProbExpect_add (φ := fun u ↦ W_fine u (y_a s') - W_fine u (y_a s))
          (ψ := fun _ ↦ m_eff * |s' - s|) (hWb_c s) hda_c continuous_const,
          boxProbExpect_const hlt_f (hWb_c s)] at hm
        exact hm
      -- 2. Exterior fading `ht2` across `M_coal = 2 * (I - J - 1) + 1` coalesced fine shells
      have ht2 : |boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_b s))
              (fun u ↦ W_fine u (y_a s') - W_fine u (y_a s)) -
            boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_a s))
              (fun u ↦ W_fine u (y_a s') - W_fine u (y_a s))| ≤
          C_fade * |s' - s| := by
        let W₀_c : (Fin (flatDim D_coal M_coal) → ℝ) → ℝ :=
          fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) (y_a s)
        let W₁_c : (Fin (flatDim D_coal M_coal) → ℝ) → ℝ :=
          fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) (y_b s)
        have hW₀_c : Continuous W₀_c :=
          (hWa_c s).comp (continuous_pi fun idx ↦ continuous_apply (e_coal.symm idx))
        have hW₁_c : Continuous W₁_c :=
          (hWb_c s).comp (continuous_pi fun idx ↦ continuous_apply (e_coal.symm idx))
        have hsc_pull : ∀ {y₀ : Fin (flatDim D_c M_c) → ℝ},
            (∀ idx, y₀ idx ∈ Set.Icc a_c b_c) →
            MidConvexOn (flatDim D_coal M_coal) a_f b_f
              (fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) y₀) κ_f := by
          intro y₀ hy₀ z₁ z₂ hz₁ hz₂
          have h := hWf_sc y₀ hy₀ (fun idx ↦ z₁ (e_coal.symm idx))
            (fun idx ↦ z₂ (e_coal.symm idx)) (fun idx ↦ hz₁ _) (fun idx ↦ hz₂ _)
          have hsq : (∑ idx : Fin (flatDim D_f M_f),
              (z₁ (e_coal.symm idx) - z₂ (e_coal.symm idx)) ^ 2) =
              ∑ k : Fin (flatDim D_coal M_coal), (z₁ k - z₂ k) ^ 2 := by
            rw [e_coal.symm.sum_comp (fun k ↦ (z₁ k - z₂ k) ^ 2)]
          rwa [hsq] at h
        -- Pickup `G_head` reading only `flatHead D_coal M_coal` (`fine shells ≥ 2 * I`)
        let z_tail0 : Fin (flatDim D_coal K_mid) → ℝ := fun _ ↦ a_f
        have hz_tail0_box : ∀ j, z_tail0 j ∈ Set.Icc a_f b_f :=
          fun _ ↦ ⟨le_rfl, hlt_f.le⟩
        let G_head : (Fin (D_coal M_coal) → ℝ) → ℝ := fun x ↦
          W_fine (fun idx ↦ Fin.append x z_tail0 (e_coal.symm idx)) (y_a s') -
            W_fine (fun idx ↦ Fin.append x z_tail0 (e_coal.symm idx)) (y_a s)
        have hG_c : Continuous G_head := by
          dsimp only [G_head]
          exact hda_c.comp ((continuous_pi fun idx ↦ continuous_apply (e_coal.symm idx)).comp
            ((continuous_append_pair (D_coal M_coal) (flatDim D_coal K_mid)).comp
              (continuous_id.prodMk (continuous_const (y := z_tail0)))))
        have hG_eq : ∀ z : Fin (flatDim D_coal M_coal) → ℝ,
            G_head (flatHead D_coal M_coal z) =
              W_fine (fun idx ↦ z (e_coal.symm idx)) (y_a s') -
                W_fine (fun idx ↦ z (e_coal.symm idx)) (y_a s) := by
          intro z
          dsimp only [G_head, y_a]
          refine (hfine_const_off hIMc hy_ba (hu_seg_box s hs) (hu_seg_box s' hs')
            (fun idx ↦ Fin.append (flatHead D_coal M_coal z) z_tail0 (e_coal.symm idx))
            (fun idx ↦ z (e_coal.symm idx)) ?_).symm
          intro f hf h2I
          let z_init : Fin (flatDim D_coal M_coal) → ℝ :=
            Fin.append (flatHead D_coal M_coal z) z_tail0
          let p_c := layerPrefixVec D_coal M_coal z_init z
          have hp_top : p_c M_coal = z := by
            refine eq_of_forall_flatLayerProj_eq_eclf D_coal M_coal fun p hp ↦ ?_
            rw [layerPrefixVec_proj_eclf D_coal M_coal z_init z M_coal p hp]
            by_cases hlt_p : p < M_coal
            · simp [hlt_p]
            · have hp_eq : p = M_coal := by omega
              subst hp_eq
              simp only [lt_irrefl, ↓reduceIte]
              dsimp only [z_init, M_coal]
              erw [flatLayerProj_succ_pos D_coal K_mid rfl,
                flatLayerProj_succ_pos D_coal K_mid rfl]
              funext q
              rw [flatHead_succ_append]
          have hstep_f : ∀ n ≤ M_coal,
              flatLayerProj D_f M_f f (fun idx ↦ z_init (e_coal.symm idx)) =
                flatLayerProj D_f M_f f (fun idx ↦ p_c n (e_coal.symm idx)) := by
            intro n
            induction n with
            | zero => intro _; rfl
            | succ n ih =>
                intro hn_le
                have hn_lt : n < M_coal := by omega
                rw [ih hn_lt.le]
                dsimp only [p_c, layerPrefixVec]
                have hhi_lt_f : hi_f n < f := by
                  dsimp only [hi_f, M_coal, K_mid] at hn_lt ⊢
                  rw [ite_eq_left hn_lt]
                  rcases h2I with rfl | rfl <;> omega
                have hpr := (hset_coal_props n hn_lt.le (p_c n)
                  (flatLayerProj D_coal M_coal n (p_c n))
                  (flatLayerProj D_coal M_coal n z)).2 f hf (Or.inr hhi_lt_f)
                rwa [flatLayerSet_self_eclf] at hpr
          have hfin := hstep_f M_coal le_rfl
          rwa [hp_top] at hfin
        have hG_lip : ∀ x₁ x₂ : Fin (D_coal M_coal) → ℝ,
            (∀ i, x₁ i ∈ Set.Icc a_f b_f) → (∀ i, x₂ i ∈ Set.Icc a_f b_f) →
            |G_head x₁ - G_head x₂| ≤
              (ℓ₁ * |s' - s|) * Real.sqrt (∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2) := by
          intro x₁ x₂ hx₁ hx₂
          have hb := (hloc_lip I hIMc y_base_a hy_ba (u_seg s) (u_seg s')
            (hu_seg_box s hs) (hu_seg_box s' hs')).2
            (fun idx ↦ Fin.append x₂ z_tail0 (e_coal.symm idx))
            (fun idx ↦ Fin.append x₁ z_tail0 (e_coal.symm idx))
            (fun idx ↦ append_mem_box hx₂ hz_tail0_box _)
            (fun idx ↦ append_mem_box hx₁ hz_tail0_box _)
          have hsq : (∑ idx : Fin (flatDim D_f M_f),
              (Fin.append x₁ z_tail0 (e_coal.symm idx) -
                Fin.append x₂ z_tail0 (e_coal.symm idx)) ^ 2) =
              ∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2 := by
            rw [e_coal.symm.sum_comp (fun k ↦
              (Fin.append x₁ z_tail0 k - Fin.append x₂ z_tail0 k) ^ 2),
              sum_sq_append_flat_eclf D_coal K_mid x₁ x₂ z_tail0 z_tail0]
            have h0 : ∑ j : Fin (flatDim D_coal K_mid), (z_tail0 j - z_tail0 j) ^ 2 = 0 := by simp
            linarith
          rw [hu_seg_dist s s', hsq] at hb
          dsimp only [G_head, y_a, ℓ₁] at hb ⊢
          linarith [show L_ker * (|s' - s| * du) *
              Real.sqrt (∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2) =
            L_ker * du * |s' - s| *
              Real.sqrt (∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2) by ring]
        -- `ExpLayerForceLipOn` of `W₁_c - W₀_c` on `D_coal` (`p = 0` via `hloc_lip J`)
        have hF_coal : ExpLayerForceLipOn D_coal a_f b_f (L_ker * dva) γ_f M_coal
            (fun z ↦ W₁_c z - W₀_c z) := by
          intro p hp z hz w₁ w₂ hw₁ hw₂
          let y_mid_s := flatLayerSet D_c M_c I y (u_seg s)
          have hym_box : ∀ idx, y_mid_s idx ∈ Set.Icc a_c b_c :=
            flatLayerSet_mem_box_eclf M_c I hy (hu_seg_box s hs)
          have hya_eq : y_a s = flatLayerSet D_c M_c J y_mid_s va :=
            flatLayerSet_comm_eclf D_c M_c I J (ne_of_gt hJI) y (u_seg s) va
          have hyb_eq : y_b s = flatLayerSet D_c M_c J y_mid_s vb :=
            flatLayerSet_comm_eclf D_c M_c I J (ne_of_gt hJI) y (u_seg s) vb
          dsimp only [W₁_c, W₀_c]
          rw [hya_eq, hyb_eq]
          by_cases hp0 : p = 0
          · subst hp0
            rw [pow_zero, mul_one]
            have hb := (hloc_lip J (hJI.le.trans hIMc) y_mid_s hym_box va vb hva hvb).2
              (fun idx ↦ flatLayerSet D_coal M_coal 0 z w₁ (e_coal.symm idx))
              (fun idx ↦ flatLayerSet D_coal M_coal 0 z w₂ (e_coal.symm idx))
              (fun idx ↦ flatLayerSet_mem_box_eclf M_coal 0 hz hw₁ _)
              (fun idx ↦ flatLayerSet_mem_box_eclf M_coal 0 hz hw₂ _)
            rwa [(hset_coal_props 0 (Nat.zero_le _) z w₁ w₂).1] at hb
          · have heq0 := hfine_const_off (hJI.le.trans hIMc) hym_box hva hvb
              (fun idx ↦ flatLayerSet D_coal M_coal p z w₁ (e_coal.symm idx))
              (fun idx ↦ flatLayerSet D_coal M_coal p z w₂ (e_coal.symm idx))
              (fun f hf h2J ↦ by
                have hlt_lo : f < lo_f p := by
                  dsimp only [lo_f]; rw [ite_eq_right hp0]
                  rcases h2J with rfl | rfl <;> omega
                exact (hset_coal_props p hp z w₁ w₂).2 f hf (Or.inl hlt_lo))
            rw [heq0, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg hLk hdva_nn) (pow_nonneg hγ0 p))
              (Real.sqrt_nonneg _)
        -- Apply `expCoupledFlatBox_twoExteriors_lipschitzPickup_fading` on `(D_coal, M_coal)`
        obtain ⟨_, _, _, hfade⟩ := expCoupledFlatBox_twoExteriors_lipschitzPickup_fading
          (D := D_coal) (a := a_f) (b := b_f) (κ := κ_f)
          (ℓ₀ := ℓ_f / (1 - γ_f ^ 2)) (Λ₀ := L_ker * dva) (γ := γ_f)
          (L_G := ℓ₁ * |s' - s|) hlt_f hκ_f (div_nonneg hℓ_f h1m_pos.le)
          (mul_nonneg hLk hdva_nn) hγ0 hγ1 (mul_nonneg hℓ₁_nn (abs_nonneg _)) M_coal
          hW₀_c hW₁_c (hsc_pull (hya_box s hs)) (hsc_pull (hyb_box s hs))
          (hcoal_X (hya_box s hs)) (hcoal_X (hyb_box s hs)) hF_coal hG_c hG_lip
        -- Identify `boxProbExpect` across `e_coal`
        have hre_a := boxProbExpect_reindex hlt_f.le e_coal (hWa_c s) hda_c
        have hre_b := boxProbExpect_reindex hlt_f.le e_coal (hWb_c s) hdb_c
        have hre_ba := boxProbExpect_reindex hlt_f.le e_coal (hWb_c s) hda_c
        simp_rw [hG_eq] at hfade
        change |boxProbExpect (flatDim D_coal M_coal) a_f b_f W₁_c _ -
          boxProbExpect (flatDim D_coal M_coal) a_f b_f W₀_c _| ≤ _ at hfade
        rw [← hre_ba, ← hre_a]
        have hpow_le : ρ_f ^ M_coal ≤ (ρ_f ^ 2) ^ (I - J - 1) := by
          dsimp only [M_coal, K_mid]
          rw [pow_succ, pow_mul]
          have hp_nn : 0 ≤ (ρ_f ^ 2) ^ (I - J - 1) := pow_nonneg hρ2_pos.le _
          nlinarith [hρ_lt1]
        have hpre_nn : 0 ≤ 2 * (ℓ₁ * |s' - s|) * (L_ker * dva) /
            (Real.sqrt (1 - γ_f ^ 2) * κ_f) :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hℓ₁_nn (abs_nonneg _)))
            (mul_nonneg hLk hdva_nn)) (mul_pos (Real.sqrt_pos.mpr h1m_pos) hκ_f).le
        refine hfade.trans ((mul_le_mul_of_nonneg_left hpow_le hpre_nn).trans_eq ?_)
        dsimp only [C_fade, ℓ₁]
        ring
      -- 3. Diagonal `O(|s' - s|^2)` response `ht3` at `va`
      have hmem_seg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, s + τ * (s' - s) ∈ Set.Icc (0 : ℝ) 1 :=
        fun τ hτ ↦ ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) hs.1, mul_nonneg hτ.1 hs'.1],
          by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hs.2),
            mul_nonneg hτ.1 (sub_nonneg.mpr hs'.2)]⟩
      have hga_lip : ∀ u u' : Fin (flatDim D_f M_f) → ℝ,
          (∀ idx, u idx ∈ Set.Icc a_f b_f) → (∀ idx, u' idx ∈ Set.Icc a_f b_f) →
          |(W_fine u (y_a s') - W_fine u (y_a s)) - (W_fine u' (y_a s') - W_fine u' (y_a s))| ≤
            (ℓ₁ * |s' - s|) * Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u - u') idx ^ 2) := by
        intro u u' hu hu'
        have hb := (hloc_lip I hIMc y_base_a hy_ba (u_seg s) (u_seg s')
          (hu_seg_box s hs) (hu_seg_box s' hs')).2 u' u hu' hu
        rw [hu_seg_dist s s'] at hb
        dsimp only [y_a, ℓ₁] at hb ⊢
        have hsq : (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) =
            ∑ idx : Fin (flatDim D_f M_f), (u - u') idx ^ 2 := rfl
        rw [hsq] at hb
        linarith [show L_ker * (|s' - s| * du) *
            Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u - u') idx ^ 2) =
          L_ker * du * |s' - s| *
            Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u - u') idx ^ 2) by ring]
      have ht3_raw := boxProbExpect_mean_response_le_of_family (D := flatDim D_f M_f)
        (a := a_f) (b := b_f) (κ := κ_f) (L_g := ℓ₁ * |s' - s|) (ℓ := ℓ₁ * |s' - s|)
        hlt_f hκ_f (mul_nonneg hℓ₁_nn (abs_nonneg _)) (mul_nonneg hℓ₁_nn (abs_nonneg _))
        (W := fun τ u ↦ W_fine u (y_a (s + τ * (s' - s))))
        (g := fun u ↦ W_fine u (y_a s') - W_fine u (y_a s))
        (fun τ _ ↦ hWa_c (s + τ * (s' - s))) hda_c
        (fun τ hτ ↦ hWf_sc _ (hya_box _ (hmem_seg τ hτ)))
        hga_lip
        (fun τ hτ τ' hτ' u u' hu hu' ↦ by
          have hb := (hloc_lip I hIMc y_base_a hy_ba
            (u_seg (s + τ * (s' - s))) (u_seg (s + τ' * (s' - s)))
            (hu_seg_box _ (hmem_seg τ hτ)) (hu_seg_box _ (hmem_seg τ' hτ'))).2 u' u hu' hu
          rw [hu_seg_dist (s + τ * (s' - s)) (s + τ' * (s' - s))] at hb
          have hgap : |(s + τ' * (s' - s)) - (s + τ * (s' - s))| = |τ' - τ| * |s' - s| := by
            have he : (s + τ' * (s' - s)) - (s + τ * (s' - s)) = (τ' - τ) * (s' - s) := by ring
            rw [he, abs_mul]
          rw [hgap] at hb
          dsimp only [y_a, ℓ₁] at hb ⊢
          linarith [show L_ker * (|τ' - τ| * |s' - s| * du) *
              Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) =
            L_ker * du * |s' - s| * |τ' - τ| *
              Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) by ring])
      have he1 : s + 1 * (s' - s) = s' := by ring
      have he0 : s + 0 * (s' - s) = s := by ring
      rw [he1, he0] at ht3_raw
      have h2' := (abs_le.mp ht2).2
      have h3' := (abs_le.mp ht3_raw).1
      change F_slice (y_b s') - F_slice (y_b s) ≤ _ at hup
      change _ ≤ F_slice (y_a s') - F_slice (y_a s) at hlow
      have hsq_step : (ℓ₁ * |s' - s|) * (ℓ₁ * |s' - s|) / κ_f =
          (ℓ₁ ^ 2 / κ_f) * |s' - s| ^ 2 := by ring
      linarith
    -- Subdivide `[0, 1]` into `N` steps of width `1 / N` and pass `N → ∞`
    have h1_eq_a : y_a 1 = flatLayerSet D_c M_c I y_base_a u₂ := by dsimp [y_a]; rw [hu_seg_1]
    have h0_eq_a : y_a 0 = flatLayerSet D_c M_c I y_base_a u₁ := by dsimp [y_a]; rw [hu_seg_0]
    have h1_eq_b : y_b 1 = flatLayerSet D_c M_c I y_base_b u₂ := by dsimp [y_b]; rw [hu_seg_1]
    have h0_eq_b : y_b 0 = flatLayerSet D_c M_c I y_base_b u₁ := by dsimp [y_b]; rw [hu_seg_0]
    rw [← h1_eq_b, ← h0_eq_b, ← h1_eq_a, ← h0_eq_a]
    have hsum_target : (m_dir + 2 * L_ker ^ 2 / (Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
        (ρ_f ^ 2) ^ (I - J - 1) * du * dva = m_eff + C_fade := by
      dsimp only [m_eff, C_fade]; ring
    rw [hsum_target]
    refine le_of_forall_nat_le_add_div (K := ℓ₁ ^ 2 / κ_f)
      (div_nonneg (sq_nonneg _) hκ_f.le) fun N hNpos ↦ ?_
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    let h := (1 : ℝ) / (N : ℝ)
    have hNh : (N : ℝ) * h = 1 := mul_one_div_cancel hNr.ne'
    have hs_mem : ∀ k : ℕ, k ≤ N → ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨div_nonneg (Nat.cast_nonneg k) hNr.le, (div_le_one hNr).mpr (by exact_mod_cast hk)⟩
    have hstepN : ∀ k ∈ Finset.range N,
        (F_slice (y_b (((k + 1 : ℕ) : ℝ) / (N : ℝ))) - F_slice (y_b ((k : ℝ) / (N : ℝ)))) -
          (F_slice (y_a (((k + 1 : ℕ) : ℝ) / (N : ℝ))) - F_slice (y_a ((k : ℝ) / (N : ℝ)))) ≤
        (m_eff + C_fade) * h + (ℓ₁ ^ 2 / κ_f) * h ^ 2 := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hst := hstep_sub (hs_mem k hkN.le) (hs_mem (k + 1) hkN)
      have hgap : |((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)| = h := by
        have he : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; ring
        rw [he, abs_of_pos (one_div_pos.mpr hNr)]
      rwa [hgap] at hst
    have htel_b := Finset.sum_range_sub (fun k : ℕ ↦ F_slice (y_b ((k : ℝ) / (N : ℝ)))) N
    have htel_a := Finset.sum_range_sub (fun k : ℕ ↦ F_slice (y_a ((k : ℝ) / (N : ℝ)))) N
    simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at htel_b htel_a
    have hsum := Finset.sum_le_sum hstepN
    rw [Finset.sum_sub_distrib, htel_b, htel_a, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have hcal : (N : ℝ) * ((m_eff + C_fade) * h + (ℓ₁ ^ 2 / κ_f) * h ^ 2) =
        (m_eff + C_fade) * ((N : ℝ) * h) + (ℓ₁ ^ 2 / κ_f) * ((N : ℝ) * h) * h := by ring
    rw [hcal, hNh, mul_one, mul_one] at hsum
    simpa [h, div_eq_mul_inv] using hsum
  -- Combine `(v₁, v₂)` and `(v₂, v₁)` for the two-sided absolute bound
  have hup_v := hone_side v₁ v₂ hv₁ hv₂
  have hlo_v := hone_side v₂ v₁ hv₂ hv₁
  have hdv_symm : Real.sqrt (∑ i : Fin (D_c J), (v₁ i - v₂ i) ^ 2) =
      Real.sqrt (∑ i : Fin (D_c J), (v₂ i - v₁ i) ^ 2) := by
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdv_symm] at hlo_v
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 3 (ECLF3): Flattened Multiscale Variational Trajectory Identity and Exact
    Uniform-Part Cancellation in the Block-Schur Increment -/

private instance neZero_scaleBox4D_eclf {Nc : Fin 4 → ℕ} [h : ∀ μ, NeZero (Nc μ)]
    (J : ℕ) (μ : Fin 4) : NeZero (scaleBox4D J Nc μ) := by
  induction J with
  | zero => exact h μ
  | succ J ih =>
      exact ⟨Nat.mul_ne_zero (by decide) (@NeZero.ne ℕ _ (scaleBox4D J Nc μ) ih)⟩

universe u

/-- Bottom-up `J`-step non-tree trajectory space from `Nc` up to `scaleBox4D J Nc`. -/
def DescendTraj4D (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : ℕ → Type u → Type u
  | 0, _ => PUnit.{u + 1}
  | J + 1, E =>
      DescendTraj4D Nc J E ×
        (NonTreeLink4D (scaleBox4D J Nc) (scaleBox4D (J + 1) Nc) → E)

private def zeroDescendTraj4D {E : Type u} [Zero E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ J : ℕ, DescendTraj4D Nc J E
  | 0 => PUnit.unit
  | J + 1 => (zeroDescendTraj4D Nc J, 0)

private instance nonempty_descendTraj4D_eclf {E : Type u} [Zero E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ) :
    Nonempty (DescendTraj4D Nc J E) :=
  ⟨zeroDescendTraj4D Nc J⟩

/-- Finest-level field `Link4D (scaleBox4D J Nc) → E` induced by a `J`-step trajectory `T`
    above a coarse field `Y : Link4D Nc → E`. -/
def trajTopField4D {E : Type*} [Zero E] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ), (Link4D Nc → E) → DescendTraj4D Nc J E → (Link4D (scaleBox4D J Nc) → E)
  | 0, Y, _ => Y
  | J + 1, _, T =>
      extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2

/-- Intermediate-rung field `Link4D (scaleBox4D k Nc) → E` (`0` if `k > J`) along a `J`-step
    trajectory `T` above `Y : Link4D Nc → E`. -/
def trajLevelField4D {E : Type*} [Zero E] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (J k : ℕ), (Link4D Nc → E) → DescendTraj4D Nc J E → (Link4D (scaleBox4D k Nc) → E)
  | 0, 0, Y, _ => Y
  | 0, _ + 1, _, _ => 0
  | J + 1, k, Y, T =>
      if hk : k = J + 1 then
        hk ▸ extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2
      else
        trajLevelField4D Nc J k Y T.1

/-- Cumulative coupler mismatch cost `∑_{k < J} aSeq k * ∑_ℓ ‖stap X_{k+1} ℓ - X_k ℓ‖ ^ 2`
    along a `J`-step trajectory `T` above `Y : Link4D Nc → E` (dial-independent). -/
def trajCouplerCost4D {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ), (Link4D Nc → E) → DescendTraj4D Nc J E → ℝ
  | 0, _, _ => 0
  | J + 1, Y, T =>
      trajCouplerCost4D aSeq Nc J Y T.1 +
        aSeq J * ∑ ℓ : Link4D (scaleBox4D J Nc),
          ‖linStapledAvg (Nc := scaleBox4D J Nc)
              (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2) ℓ -
            trajTopField4D Nc J Y T.1 ℓ‖ ^ 2

private lemma trajCouplerCost4D_nonneg_eclf
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (J : ℕ) (Y : Link4D Nc → E) (T : DescendTraj4D Nc J E) :
    0 ≤ trajCouplerCost4D aSeq Nc J Y T := by
  induction J with
  | zero => exact le_rfl
  | succ J ih =>
      exact add_nonneg (ih T.1)
        (mul_nonneg (ha J) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **`ECLF3` (`descendBlockSchurForm4D_eq_ciInf_traj`).**
    Flattened `J`-rung variational trajectory identity: for any nonnegative coupler schedule `aSeq`
    and any nonnegative top-level form `q_top`, `descendBlockSchurForm4D E aSeq Nc J q_top Y`
    equals the single infimum over `T : DescendTraj4D Nc J E` of
    `q_top (trajTopField4D Nc J Y T) + trajCouplerCost4D aSeq Nc J Y T`. -/
theorem descendBlockSchurForm4D_eq_ciInf_traj
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ) {q_top : (Link4D (scaleBox4D J Nc) → E) → ℝ},
      (∀ A, 0 ≤ q_top A) →
      ∀ Y : Link4D Nc → E,
        descendBlockSchurForm4D E aSeq Nc J q_top Y =
          ⨅ T : DescendTraj4D Nc J E,
            q_top (trajTopField4D Nc J Y T) + trajCouplerCost4D aSeq Nc J Y T
  | 0, q_top, _, Y => by
      dsimp only [descendBlockSchurForm4D, trajTopField4D, trajCouplerCost4D]
      simp only [add_zero, ciInf_const]
  | J + 1, q_top, hq, Y => by
      let q_step : (Link4D (scaleBox4D J Nc) → E) → ℝ :=
        blockSchurStepForm4D (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (aSeq J) q_top
      have hq_step_nn : ∀ A : Link4D (scaleBox4D J Nc) → E, 0 ≤ q_step A := fun A ↦
        le_ciInf fun X ↦ add_nonneg (hq _)
          (mul_nonneg (ha J) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hih := descendBlockSchurForm4D_eq_ciInf_traj E ha Nc J hq_step_nn Y
      change descendBlockSchurForm4D E aSeq Nc J q_step Y = _
      rw [hih]
      have hbdd_J : BddBelow (Set.range fun T₁ : DescendTraj4D Nc J E ↦
          q_step (trajTopField4D Nc J Y T₁) + trajCouplerCost4D aSeq Nc J Y T₁) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨T₁, rfl⟩
        exact add_nonneg (hq_step_nn _) (trajCouplerCost4D_nonneg_eclf ha Nc J Y T₁)
      have hbdd_step : ∀ A : Link4D (scaleBox4D J Nc) → E,
          BddBelow (Set.range fun X : NonTreeLink4D (scaleBox4D J Nc) (scaleBox4D (J + 1) Nc) → E ↦
            q_top (extendTreeZero X) + aSeq J * ∑ ℓ : Link4D (scaleBox4D J Nc),
              ‖linStapledAvg (Nc := scaleBox4D J Nc) (extendTreeZero X) ℓ - A ℓ‖ ^ 2) := by
        intro _
        refine ⟨0, ?_⟩
        rintro _ ⟨_, rfl⟩
        exact add_nonneg (hq _) (mul_nonneg (ha J) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hbdd_succ : BddBelow (Set.range fun T : DescendTraj4D Nc (J + 1) E ↦
          q_top (trajTopField4D Nc (J + 1) Y T) + trajCouplerCost4D aSeq Nc (J + 1) Y T) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨T, rfl⟩
        exact add_nonneg (hq _) (trajCouplerCost4D_nonneg_eclf ha Nc (J + 1) Y T)
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun T ↦ ?_
        have h1 : (⨅ T₁ : DescendTraj4D Nc J E,
            q_step (trajTopField4D Nc J Y T₁) + trajCouplerCost4D aSeq Nc J Y T₁) ≤
            q_step (trajTopField4D Nc J Y T.1) + trajCouplerCost4D aSeq Nc J Y T.1 :=
          ciInf_le hbdd_J T.1
        have h2 : q_step (trajTopField4D Nc J Y T.1) ≤
            q_top (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2) +
              aSeq J * ∑ ℓ : Link4D (scaleBox4D J Nc),
                ‖linStapledAvg (Nc := scaleBox4D J Nc)
                    (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2) ℓ -
                  trajTopField4D Nc J Y T.1 ℓ‖ ^ 2 :=
          ciInf_le (hbdd_step (trajTopField4D Nc J Y T.1)) T.2
        have hgoal_eq : q_top (trajTopField4D Nc (J + 1) Y T) +
            trajCouplerCost4D aSeq Nc (J + 1) Y T =
          q_top (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2) +
            (trajCouplerCost4D aSeq Nc J Y T.1 +
              aSeq J * ∑ ℓ : Link4D (scaleBox4D J Nc),
                ‖linStapledAvg (Nc := scaleBox4D J Nc)
                    (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) T.2) ℓ -
                  trajTopField4D Nc J Y T.1 ℓ‖ ^ 2) := rfl
        rw [hgoal_eq]
        linarith [h1, h2]
      · refine le_ciInf fun T₁ ↦ ?_
        rw [← sub_le_iff_le_add]
        dsimp only [q_step, blockSchurStepForm4D]
        refine le_ciInf fun X_J ↦ ?_
        rw [sub_le_iff_le_add]
        have h1 : (⨅ T : DescendTraj4D Nc (J + 1) E,
            q_top (trajTopField4D Nc (J + 1) Y T) + trajCouplerCost4D aSeq Nc (J + 1) Y T) ≤
            q_top (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) X_J) +
              (trajCouplerCost4D aSeq Nc J Y T₁ +
                aSeq J * ∑ ℓ : Link4D (scaleBox4D J Nc),
                  ‖linStapledAvg (Nc := scaleBox4D J Nc)
                      (extendTreeZero (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) X_J) ℓ -
                    trajTopField4D Nc J Y T₁ ℓ‖ ^ 2) :=
          ciInf_le hbdd_succ (T₁, X_J)
        linarith [h1]

/-- **`ECLF3` (`inhomBlockSchurForm4D_concave`).**
    Exact concavity of `w ↦ inhomBlockSchurForm4D E aSeq Nc J w Y` on nonnegative plaquette dials
    across arbitrarily many dyadic doublings `J : ℕ`. -/
theorem inhomBlockSchurForm4D_concave
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    {w₀ w₁ : Plaquette4D (scaleBox4D J Nc) → ℝ}
    (hw₀ : ∀ p, 0 ≤ w₀ p) (hw₁ : ∀ p, 0 ≤ w₁ p)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (Y : Link4D Nc → E) :
    (1 - θ) * inhomBlockSchurForm4D E aSeq Nc J w₀ Y +
        θ * inhomBlockSchurForm4D E aSeq Nc J w₁ Y ≤
      inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ (1 - θ) * w₀ p + θ * w₁ p) Y := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hw_nn : ∀ {w : Plaquette4D (scaleBox4D J Nc) → ℝ}, (∀ p, 0 ≤ w p) →
      ∀ A : Link4D (scaleBox4D J Nc) → E, 0 ≤ weightedPlaqCurlForm4D E w A :=
    fun hw A ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)
  have hw_cb : ∀ p, 0 ≤ (1 - θ) * w₀ p + θ * w₁ p :=
    fun p ↦ add_nonneg (mul_nonneg h1θ (hw₀ p)) (mul_nonneg hθ0 (hw₁ p))
  unfold inhomBlockSchurForm4D
  rw [descendBlockSchurForm4D_eq_ciInf_traj E ha Nc J (hw_nn hw₀) Y,
    descendBlockSchurForm4D_eq_ciInf_traj E ha Nc J (hw_nn hw₁) Y,
    descendBlockSchurForm4D_eq_ciInf_traj E ha Nc J (hw_nn hw_cb) Y]
  have hbdd0 : BddBelow (Set.range fun T : DescendTraj4D Nc J E ↦
      weightedPlaqCurlForm4D E w₀ (trajTopField4D Nc J Y T) +
        trajCouplerCost4D aSeq Nc J Y T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact add_nonneg (hw_nn hw₀ _) (trajCouplerCost4D_nonneg_eclf ha Nc J Y T)
  have hbdd1 : BddBelow (Set.range fun T : DescendTraj4D Nc J E ↦
      weightedPlaqCurlForm4D E w₁ (trajTopField4D Nc J Y T) +
        trajCouplerCost4D aSeq Nc J Y T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact add_nonneg (hw_nn hw₁ _) (trajCouplerCost4D_nonneg_eclf ha Nc J Y T)
  refine le_ciInf fun T ↦ ?_
  have h0 := mul_le_mul_of_nonneg_left (ciInf_le hbdd0 T) h1θ
  have h1 := mul_le_mul_of_nonneg_left (ciInf_le hbdd1 T) hθ0
  have hw_lin : weightedPlaqCurlForm4D E (fun p ↦ (1 - θ) * w₀ p + θ * w₁ p)
        (trajTopField4D Nc J Y T) =
      (1 - θ) * weightedPlaqCurlForm4D E w₀ (trajTopField4D Nc J Y T) +
        θ * weightedPlaqCurlForm4D E w₁ (trajTopField4D Nc J Y T) := by
    unfold weightedPlaqCurlForm4D
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  linarith

/-- **`ECLF3` (`inhomBlockSchurForm4D_increment_twoSided_envelope`).**
    Two-sided variational increment envelope for `inhomBlockSchurForm4D (w + dw) Y -
    inhomBlockSchurForm4D w Y` (`w ≥ 0`, `w + dw ≥ 0`, signed `dw` admitted): along any `ε`-near
    minimizer `T` of `form(w)(Y)`, both `form(w)(Y)` and `trajCouplerCost4D` cancel identically,
    leaving `form(w + dw)(Y) - form(w)(Y) ≤ weightedPlaqCurlForm4D E dw (trajTopField4D T) + ε`,
    and symmetrically `≥ weightedPlaqCurlForm4D E dw (trajTopField4D T') - ε` along any `ε`-near
    minimizer `T'` of `form(w + dw)(Y)`. -/
theorem inhomBlockSchurForm4D_increment_twoSided_envelope
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    {w dw : Plaquette4D (scaleBox4D J Nc) → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hwdw : ∀ p, 0 ≤ w p + dw p)
    (Y : Link4D Nc → E) :
    (∀ (T : DescendTraj4D Nc J E) {ε : ℝ},
      weightedPlaqCurlForm4D E w (trajTopField4D Nc J Y T) +
          trajCouplerCost4D aSeq Nc J Y T ≤
        inhomBlockSchurForm4D E aSeq Nc J w Y + ε →
      inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y -
          inhomBlockSchurForm4D E aSeq Nc J w Y ≤
        weightedPlaqCurlForm4D E dw (trajTopField4D Nc J Y T) + ε) ∧
    (∀ (T' : DescendTraj4D Nc J E) {ε : ℝ},
      weightedPlaqCurlForm4D E (fun p ↦ w p + dw p) (trajTopField4D Nc J Y T') +
          trajCouplerCost4D aSeq Nc J Y T' ≤
        inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y + ε →
      weightedPlaqCurlForm4D E dw (trajTopField4D Nc J Y T') - ε ≤
        inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y -
          inhomBlockSchurForm4D E aSeq Nc J w Y) := by
  have hw_nn : ∀ {v : Plaquette4D (scaleBox4D J Nc) → ℝ}, (∀ p, 0 ≤ v p) →
      ∀ A : Link4D (scaleBox4D J Nc) → E, 0 ≤ weightedPlaqCurlForm4D E v A :=
    fun hv A ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hv p) (sq_nonneg _)
  have hw_add : ∀ A : Link4D (scaleBox4D J Nc) → E,
      weightedPlaqCurlForm4D E (fun p ↦ w p + dw p) A =
        weightedPlaqCurlForm4D E w A + weightedPlaqCurlForm4D E dw A := fun A ↦ by
    unfold weightedPlaqCurlForm4D
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have heq_w := descendBlockSchurForm4D_eq_ciInf_traj E ha Nc J (hw_nn hw) Y
  have heq_wdw := descendBlockSchurForm4D_eq_ciInf_traj E ha Nc J (hw_nn hwdw) Y
  have hbdd_w : BddBelow (Set.range fun T : DescendTraj4D Nc J E ↦
      weightedPlaqCurlForm4D E w (trajTopField4D Nc J Y T) +
        trajCouplerCost4D aSeq Nc J Y T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact add_nonneg (hw_nn hw _) (trajCouplerCost4D_nonneg_eclf ha Nc J Y T)
  have hbdd_wdw : BddBelow (Set.range fun T : DescendTraj4D Nc J E ↦
      weightedPlaqCurlForm4D E (fun p ↦ w p + dw p) (trajTopField4D Nc J Y T) +
        trajCouplerCost4D aSeq Nc J Y T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact add_nonneg (hw_nn hwdw _) (trajCouplerCost4D_nonneg_eclf ha Nc J Y T)
  refine ⟨fun T {ε} hT ↦ ?_, fun T' {ε} hT' ↦ ?_⟩
  · have hle : inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y ≤
        weightedPlaqCurlForm4D E (fun p ↦ w p + dw p) (trajTopField4D Nc J Y T) +
          trajCouplerCost4D aSeq Nc J Y T := by
      unfold inhomBlockSchurForm4D; rw [heq_wdw]; exact ciInf_le hbdd_wdw T
    rw [hw_add] at hle
    linarith
  · have hle : inhomBlockSchurForm4D E aSeq Nc J w Y ≤
        weightedPlaqCurlForm4D E w (trajTopField4D Nc J Y T') +
          trajCouplerCost4D aSeq Nc J Y T' := by
      unfold inhomBlockSchurForm4D; rw [heq_w]; exact ciInf_le hbdd_w T'
    rw [hw_add] at hT'
    linarith

/-- **`ECLF3` (`inhomBlockSchurForm4D_increment_of_localCurl_le`).**
    Localized `(1 / 16) ^ J` multiscale block-Schur increment bound with zero `descendCouplerSum`
    uniform-part growth: whenever near-minimizers of `form(w)(Y)` and `form(w + dw)(Y)` have
    finest-level squared plaquette curl bounded by `(1 / 16) ^ J * M_loc` on the support
    `{p | dw p ≠ 0}`,
    `|inhomBlockSchurForm4D (w + dw) Y - inhomBlockSchurForm4D w Y| ≤
      (1 / 16) ^ J * (∑ p, |dw p|) * M_loc`. -/
theorem inhomBlockSchurForm4D_increment_of_localCurl_le
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    {w dw : Plaquette4D (scaleBox4D J Nc) → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hwdw : ∀ p, 0 ≤ w p + dw p)
    {Y : Link4D Nc → E} {M_loc : ℝ}
    (hloc_w : ∀ ε : ℝ, 0 < ε → ∃ T : DescendTraj4D Nc J E,
      weightedPlaqCurlForm4D E w (trajTopField4D Nc J Y T) +
          trajCouplerCost4D aSeq Nc J Y T ≤
        inhomBlockSchurForm4D E aSeq Nc J w Y + ε ∧
      ∀ p : Plaquette4D (scaleBox4D J Nc), dw p ≠ 0 →
        ‖linPlaqCurl (trajTopField4D Nc J Y T) p‖ ^ 2 ≤ (1 / 16 : ℝ) ^ J * M_loc)
    (hloc_wdw : ∀ ε : ℝ, 0 < ε → ∃ T' : DescendTraj4D Nc J E,
      weightedPlaqCurlForm4D E (fun p ↦ w p + dw p) (trajTopField4D Nc J Y T') +
          trajCouplerCost4D aSeq Nc J Y T' ≤
        inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y + ε ∧
      ∀ p : Plaquette4D (scaleBox4D J Nc), dw p ≠ 0 →
        ‖linPlaqCurl (trajTopField4D Nc J Y T') p‖ ^ 2 ≤ (1 / 16 : ℝ) ^ J * M_loc) :
    |inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y -
        inhomBlockSchurForm4D E aSeq Nc J w Y| ≤
      (1 / 16 : ℝ) ^ J * (∑ p : Plaquette4D (scaleBox4D J Nc), |dw p|) * M_loc := by
  obtain ⟨hup_env, hlo_env⟩ :=
    inhomBlockSchurForm4D_increment_twoSided_envelope E ha Nc J hw hwdw Y
  have hcurl_abs : ∀ {A : Link4D (scaleBox4D J Nc) → E},
      (∀ p : Plaquette4D (scaleBox4D J Nc), dw p ≠ 0 →
        ‖linPlaqCurl A p‖ ^ 2 ≤ (1 / 16 : ℝ) ^ J * M_loc) →
      |weightedPlaqCurlForm4D E dw A| ≤
        (1 / 16 : ℝ) ^ J * (∑ p : Plaquette4D (scaleBox4D J Nc), |dw p|) * M_loc := by
    intro A hA
    unfold weightedPlaqCurlForm4D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ p ∈ (Finset.univ : Finset (Plaquette4D (scaleBox4D J Nc))),
        |dw p * ‖linPlaqCurl A p‖ ^ 2| ≤ |dw p| * ((1 / 16 : ℝ) ^ J * M_loc) := by
      intro p _
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖linPlaqCurl A p‖)]
      by_cases h0 : dw p = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hA p h0) (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [← Finset.sum_mul]
    ring
  rw [abs_le]
  constructor
  · have hneg : inhomBlockSchurForm4D E aSeq Nc J w Y -
        inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ w p + dw p) Y ≤
      (1 / 16 : ℝ) ^ J * (∑ p : Plaquette4D (scaleBox4D J Nc), |dw p|) * M_loc := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨T', hT'_min, hT'_loc⟩ := hloc_wdw ε hε
      have h1 := hlo_env T' hT'_min
      have h2 := (abs_le.mp (hcurl_abs hT'_loc)).1
      linarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T, hT_min, hT_loc⟩ := hloc_w ε hε
    have h1 := hup_env T hT_min
    have h2 := (abs_le.mp (hcurl_abs hT_loc)).2
    linarith

end

end Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
