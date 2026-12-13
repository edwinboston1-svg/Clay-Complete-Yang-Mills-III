/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalLipschitzL2PoincareOnBox4D
import Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-!
# Concentric 4D Block-Annulus 2-Shell Markov Decomposition, Sub-Annulus Slice Convexity,
# Unitary-Telescoping Cross-Lipschitz Bound, and Linearized Convex Exterior Interpolation

## What this file proves

* CAMS1 (`fineBlock4D_shiftSite4D_eq_or_shift`, `siteInfDist_three_shift_twoShell`,
  `plaquetteMinShellDist`, `plaquetteMaxShellDist`, `plaquetteMaxShellDist_le_min_add_one`,
  `coarseLinkMinShellDist`, `coarseLinkMaxShellDist`, `coarseLinkMaxShellDist_le_min_add_one`,
  `stapledPathHolonomy_congr_pair`, `stapledLinkKer_congr_pair`).
  Proves on every doubled 4D torus Nf = 2 * Nc that for any coarse center z_0, every fine
  plaquette p and every 192-path coarse stapled link l meets at most two adjacent 1-block
  concentric l^infty shells around z_0 (max_dist <= min_dist + 1, zero 3-shell plaquettes or
  stapled links).
* CAMS2 (`concentricBlockAnnulus4D`, `annulusBlockShell4D`, `annulusOuterShells4D`,
  `annulusShellDim4D`, `concentricBlockAnnulus_zero_eq_ball`,
  `annulusBlockShell_zero_n_eq_singleton`, `concentricBlockAnnulus_biUnion_disjoint`,
  `regBlockFibreDim_annulus_eq_flatDim`, `annulusCoordPairEquiv4D`, `annulusChartEquivFlatDim`,
  `flatLayerProj`, `embedSingleShellVec`, `embedTwoShellVec`, `annulusExtConst`,
  `annulusInnerPot`, `annulusLayerCoupling`, `annulusOuterPot`,
  `regStapledChartNegLogDensity_annulus_eq_flatLayered`,
  `boxProbExpect_annulus_eq_flatLayered`).
  Partitions the concentric block annulus { z | r_in <= siteInfDist z_0 z <= r_in + n } (leaving
  the interior hole siteInfDist < r_in unconstrained when r_in >= 1) into n + 1 disjoint shells,
  constructs the shell-ordered bijection onto flatDim, and proves that
  regStapledChartNegLogDensity decomposes identically on [-r_sf, r_sf]^D as
  C_ext + J_in (flatHead) + flatLayeredDensity D A B_out n, where A k depends exclusively on
  consecutive shells (k + 1, k) and interior V (zero dependence on W_out).
* CAMS3 (`midConvexOn_append_right_slice`, `midConvexOn_convex_comb`,
  `midConvexOn_outerSubAnnulus_slice`, `convexStepCount`,
  `convex_interp_step_sum_le_two_mul_linear`).
  Proves that restricting any jointly kappa-strongly midpoint-convex regional density on
  [-r_sf, r_sf]^{flatDim D n} to any pinned inner-shell configuration preserves joint
  kappa-strong midpoint convexity on every outer sub-annulus [-r_sf, r_sf]^{flatDim D k} with
  zero loss in r_sf or kappa, and that subdividing linear exterior interpolation
  (1 - t) B_0 + t B_1 into convexStepCount lam kappa steps collapses sqrt(exp(lam^2 / kappa) - 1)
  to at most 2 * (lam / sqrt kappa) for all lam >= 0.
* CAMS4 (`frobNorm_mixedDiff_unitary_mul_le`, `frobNorm_mixedDiff_unitary_prod4_le`,
  `abs_mixedDiff_log_probIntegral_exp_le`, `annulusLayerWilsonPart`,
  `annulusLayerWilsonPart_crossLip_le`).
  Proves the calculus-free unitary-product mixed-difference bound and the probability-space
  log-exponential mixed-difference bound, and derives the explicit radius-free, volume-free
  cross-Lipschitz constant 54 * sqrt(d) * beta for the Wilson plaquette coupling between any two
  consecutive concentric shells.

## Domain of the theorems

CAMS1 holds on arbitrary doubled 4D tori Nf = 2 * Nc. CAMS2, CAMS3, and CAMS4 hold for all
compact connected simple Lie groups (G, L) on arbitrary 4D coarse boxes Nc with Nf = 2 * Nc,
arbitrary inner radius r_in : Nat, and arbitrary shell count n : Nat.
GRADE AT ENTRY (2026-12-08, the desk; root 886).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE. It binds root 852's regional chart density
regStapledChartNegLogDensity on a concentric annulus of blocks (CAMS2) and the Wilson part of
the coupling of two neighbouring shells (CAMS4). CAMS1 is geometry of the doubled torus;
CAMS3 is a tool on box functions.
(1) CAMS1 (fineBlock4D_shiftSite4D_eq_or_shift, siteInfDist_three_shift_twoShell,
    plaquetteMinShellDist, plaquetteMaxShellDist, plaquetteMaxShellDist_le_min_add_one,
    coarseLinkMinShellDist, coarseLinkMaxShellDist, coarseLinkMaxShellDist_le_min_add_one,
    stapledPathHolonomy_congr_pair, stapledLinkKer_congr_pair). On a doubled torus
    Nf = 2 Nc and for a block z0: every fine plaquette and every stapled coarse link meets
    at most two neighbouring shells around z0 (its largest shell distance is at most its
    smallest plus one); the stapled holonomy, action, norm and kernel of a coarse link are
    equal on two configurations that agree on the fine links of its two end blocks.
(2) CAMS2 (concentricBlockAnnulus4D, annulusBlockShell4D, annulusOuterShells4D,
    annulusShellDim4D, concentricBlockAnnulus_zero_eq_ball,
    annulusBlockShell_zero_n_eq_singleton, concentricBlockAnnulus_biUnion_disjoint,
    regBlockFibreDim_annulus_eq_flatDim, annulusCoordPairEquiv4D, annulusChartEquivFlatDim,
    flatLayerProj, embedSingleShellVec, embedTwoShellVec, annulusExtConst, annulusInnerPot,
    annulusLayerCoupling, annulusOuterPot,
    regStapledChartNegLogDensity_annulus_eq_flatLayered,
    boxProbExpect_annulus_eq_flatLayered). The annulus
    {r_in <= dist(z0, z) <= r_in + n} is the disjoint union of n + 1 shells (the shell 0
    outermost); the dimension of its regional chart is flatDim of the shell dimensions; a
    bijection of the chart coordinates in the order of the shells; and THE FLAT LAYERED
    FORM: at every point of the chart space, regStapledChartNegLogDensity of the annulus,
    read through the bijection, EQUALS
    annulusExtConst + annulusInnerPot (flatHead) +
    flatLayeredDensity D annulusLayerCoupling (fun _ => annulusOuterPot) n 0,
    where the coupling of the shells k + 1 and k takes the two shells, the background
    inside the annulus and the coarse field (it has no argument for the data outside the
    annulus). The box mean under the regional density equals the box mean under
    annulusInnerPot (flatHead) + the flat layered density (the constant cancels).
(3) CAMS3 (midConvexOn_append_right_slice, midConvexOn_convex_comb,
    midConvexOn_outerSubAnnulus_slice, convexStepCount,
    convex_interp_step_sum_le_two_mul_linear). The slice of a function of modulus kappa on
    [a, b]^(D1 + D2) at a value of the first D1 coordinates has the modulus kappa; a convex
    combination keeps the modulus; for a jointly kappa-convex flat layered density, the
    density of the layers 0..k given a value of the layer k + 1 has the modulus kappa, for
    every k < n; with M = floor(lam / sqrt kappa) + 1 steps, (lam / M)^2 / kappa <= 1 and
    M sqrt(exp((lam / M)^2 / kappa) - 1) <= 2 lam / sqrt kappa.
(4) CAMS4 (frobNorm_mixedDiff_unitary_mul_le, frobNorm_mixedDiff_unitary_prod4_le,
    abs_mixedDiff_log_probIntegral_exp_le, annulusLayerWilsonPart,
    annulusLayerWilsonPart_crossLip_le). The mixed difference of a product of unitary
    matrices and of the logarithm of an integral of an exponential; and for the Wilson part
    of the coupling of two neighbouring shells, when sqrt(blockFibreLieDim L) r_sf <= 1/10
    and beta >= 0, the cross constant 54 sqrt(repDim) beta in the Euclidean norms of the two
    shells' chart coordinates on [-r_sf, r_sf], with no factor of the radius or of the area
    of the shells.

HOW IT MEETS ROOTS 882 AND 884. CAMS2's flat layered form is the first input of root 882's
boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat and of root 884's ratio
(the same flatLayeredDensity D A (fun _ => B) n 0); CAMS4 is the Wilson part of their cross
constant. CAMS3's slice is root 882's flatChainConvex_slice in this module's words: two
proofs of one fact.

THE DOMAIN OF ITS THEOREMS. CAMS1: every doubled 4D torus Nf = 2 Nc. CAMS2, CAMS4: every
compact connected simple Lie group, every coarse box with Nf = 2 Nc, every inner radius r_in
and every number of shells n; CAMS4 on the chart boxes with sqrt(blockFibreLieDim L) r_sf
<= 1/10. CAMS3: functions on boxes [a, b]^D.

THE CONTROL WORKS: the forged file claims that a fine plaquette of the box of side 8 (coarse
side 4) spans three shells (smallest shell distance + 2 <= largest); `decide` proves the
claimed proposition false, LEAN_RC=1; the file also holds the proof that CAMS1 gives False
from that claim.

Every one of the thirty-nine names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D

noncomputable section

/-!
## Section 1 (`CAMS1`): Zero 3-Shell Plaquettes and Zero 3-Shell Stapled Coarse Links
-/

private lemma shiftSite4D_blockSite4D_false_cams {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma shiftSite4D_blockSite4D_true_cams {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) (shiftSite4D z ν) (Function.update ξ ν false) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp only [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hξ,
      Bool.cond_true, Function.update_self, Bool.cond_false, Pi.add_apply,
      Nat.cast_zero, add_zero]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, blockSite4D, fineOffset, dblSite4D, h]

/-- **`CAMS1` (`fineBlock4D_shiftSite4D_eq_or_shift`).**
    Shifting a fine site `y : Site4D Nf` by `+1` along axis `μ` either stays in the same coarse
    block `fineBlock4D hNf y` or moves to `shiftSite4D (fineBlock4D hNf y) μ`. -/
theorem fineBlock4D_shiftSite4D_eq_or_shift
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) (μ : Fin 4) :
    fineBlock4D hNf (shiftSite4D y μ) = fineBlock4D hNf y ∨
      fineBlock4D hNf (shiftSite4D y μ) = shiftSite4D (fineBlock4D hNf y) μ := by
  let q := (blockSiteEquiv hNf).symm y
  have hy : y = blockSite4D (Nf := Nf) q.1 q.2 := ((blockSiteEquiv hNf).apply_symm_apply y).symm
  have hfb : fineBlock4D hNf y = q.1 := rfl
  rw [hfb, hy]
  cases hq : q.2 μ
  · left
    rw [shiftSite4D_blockSite4D_false_cams q.1 hq, fineBlock4D_blockSite4D]
  · right
    rw [shiftSite4D_blockSite4D_true_cams hNf q.1 hq, fineBlock4D_blockSite4D]

private lemma torusCoordDist_add_one_le {M : ℕ} [NeZero M] (u v : ZMod M) :
    torusCoordDist M u (v + 1) ≤ torusCoordDist M u v + 1 := by
  have h1 : torusCoordDist M v (v + 1) ≤ 1 := by
    unfold torusCoordDist
    have hsub : (v + 1) - v = (1 : ZMod M) := add_sub_cancel_left v 1
    refine (min_le_right _ _).trans ?_
    rw [hsub]
    rcases eq_or_ne M 1 with hM1 | hne1
    · subst hM1
      have hv0 : (1 : ZMod 1).val < 1 := ZMod.val_lt 1
      omega
    · have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
      have : Fact (1 < M) := ⟨by omega⟩
      rw [ZMod.val_one]
  have htri : torusCoordDist M u (v + 1) ≤
      torusCoordDist M u v + torusCoordDist M v (v + 1) := by
    have hadd : ∀ a b : ZMod M, (a + b).val ≤ a.val + b.val := fun a b ↦ by
      rw [ZMod.val_add]; exact Nat.mod_le _ _
    unfold torusCoordDist
    rcases le_total ((u - v).val) ((v - u).val) with huv | huv <;>
      rcases le_total ((v - (v + 1)).val) (((v + 1) - v).val) with hvw | hvw
    · rw [min_eq_left huv, min_eq_left hvw]
      refine (min_le_left _ _).trans ?_
      have heq : u - (v + 1) = (u - v) + (v - (v + 1)) := by ring
      rw [heq]; exact hadd _ _
    · rw [min_eq_left huv, min_eq_right hvw]
      rcases le_total (((v + 1) - v).val) ((u - v).val) with h2 | h2
      · refine (min_le_left _ _).trans ?_
        have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
        have heq : u - (v + 1) = (u - v) + (v - (v + 1)) := by ring
        have hlt1 := ZMod.val_lt (u - v)
        have hlt2 := ZMod.val_lt ((v + 1) - v)
        by_cases hzero : (v + 1) - v = 0
        · have hv0 : v - (v + 1) = 0 := by linear_combination -hzero
          rw [heq, hv0, add_zero]
          omega
        · have hneg : (v - (v + 1)).val = M - ((v + 1) - v).val := by
            have hn : v - (v + 1) = -((v + 1) - v) := by ring
            rw [hn, ZMod.neg_val, ite_eq_right hzero]
          have hsum : u - (v + 1) = (u - v) - ((v + 1) - v) := by ring
          rw [hsum]
          have hval_sub : ((u - v) - ((v + 1) - v)).val =
              (u - v).val - ((v + 1) - v).val := ZMod.val_sub h2
          omega
      · refine (min_le_right _ _).trans ?_
        have hsum : (v + 1) - u = ((v + 1) - v) - (u - v) := by ring
        rw [hsum, ZMod.val_sub h2]
        omega
    · rw [min_eq_right huv, min_eq_left hvw]
      rcases le_total ((v - (v + 1)).val) ((v - u).val) with h2 | h2
      · refine (min_le_right _ _).trans ?_
        have hsum : (v + 1) - u = (v - u) - (v - (v + 1)) := by ring
        rw [hsum, ZMod.val_sub h2]
        omega
      · refine (min_le_left _ _).trans ?_
        have hsum : u - (v + 1) = (v - (v + 1)) - (v - u) := by ring
        rw [hsum, ZMod.val_sub h2]
        omega
    · rw [min_eq_right huv, min_eq_right hvw]
      refine (min_le_right _ _).trans ?_
      have heq : (v + 1) - u = (v - u) + ((v + 1) - v) := by ring
      rw [heq]; exact hadd _ _
  exact htri.trans (Nat.add_le_add_left h1 _)

/-- **`CAMS1` (`siteInfDist_three_shift_twoShell`).**
    For any center `z₀`, site `z : Site4D Nc`, and distinct axes `μ ≠ ν`, the three distances
    `siteInfDist z₀ z`, `siteInfDist z₀ (shiftSite4D z μ)`, and
    `siteInfDist z₀ (shiftSite4D z ν)`
    have maximum at most minimum plus `1` (never three distinct shells `{d - 1, d, d + 1}`). -/
theorem siteInfDist_three_shift_twoShell
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ z : Site4D Nc) {μ ν : Fin 4} (hne : μ ≠ ν) :
    let d₀ := siteInfDist z₀ z
    let d₁ := siteInfDist z₀ (shiftSite4D z μ)
    let d₂ := siteInfDist z₀ (shiftSite4D z ν)
    max d₀ (max d₁ d₂) ≤ min d₀ (min d₁ d₂) + 1 := by
  intro d₀ d₁ d₂
  have hs1 : siteInfDist z (shiftSite4D z μ) ≤ 1 := siteInfDist_shiftSite4D_le_one z μ
  have hs2 : siteInfDist z (shiftSite4D z ν) ≤ 1 := siteInfDist_shiftSite4D_le_one z ν
  have h1_le : d₁ ≤ d₀ + 1 :=
    (siteInfDist_triangle z₀ z _).trans (Nat.add_le_add_left hs1 _)
  have h0_le1 : d₀ ≤ d₁ + 1 := by
    have hs1' : siteInfDist (shiftSite4D z μ) z ≤ 1 := by rwa [siteInfDist_symm]
    exact (siteInfDist_triangle z₀ _ z).trans (Nat.add_le_add_left hs1' _)
  have h2_le : d₂ ≤ d₀ + 1 :=
    (siteInfDist_triangle z₀ z _).trans (Nat.add_le_add_left hs2 _)
  have h0_le2 : d₂ + 1 ≥ d₀ := by
    have hs2' : siteInfDist (shiftSite4D z ν) z ≤ 1 := by rwa [siteInfDist_symm]
    exact (siteInfDist_triangle z₀ _ z).trans (Nat.add_le_add_left hs2' _)
  have hcross : ∀ {α β : Fin 4}, α ≠ β →
      siteInfDist z₀ (shiftSite4D z β) < d₀ →
      siteInfDist z₀ (shiftSite4D z α) ≤ d₀ := fun {α β} hαβ hlt ↦ by
    unfold siteInfDist
    refine Finset.sup_le fun ρ _ ↦ ?_
    by_cases hρα : ρ = α
    · subst hρα
      have hcoord_le : torusCoordDist (Nc ρ) (z₀ ρ) (z ρ) ≤
          siteInfDist z₀ (shiftSite4D z β) := by
        have heq : z ρ = shiftSite4D z β ρ := by
          unfold shiftSite4D
          rw [Function.update_of_ne hαβ]
        rw [heq]
        exact Finset.le_sup (f := fun τ : Fin 4 ↦
          torusCoordDist (Nc τ) (z₀ τ) (shiftSite4D z β τ)) (Finset.mem_univ ρ)
      have hsh : shiftSite4D z ρ ρ = z ρ + 1 := by simp [shiftSite4D]
      rw [hsh]
      have hstep := torusCoordDist_add_one_le (z₀ ρ) (z ρ)
      omega
    · have heq : shiftSite4D z α ρ = z ρ := by
        unfold shiftSite4D
        rw [Function.update_of_ne hρα]
      rw [heq]
      exact Finset.le_sup (f := fun τ : Fin 4 ↦ torusCoordDist (Nc τ) (z₀ τ) (z τ))
        (Finset.mem_univ ρ)
  by_cases hd2 : d₂ < d₀
  · have hd1_le : d₁ ≤ d₀ := hcross hne hd2
    by_cases hd1 : d₁ < d₀
    · have hd2_le : d₂ ≤ d₀ := hcross hne.symm hd1
      omega
    · omega
  · by_cases hd1 : d₁ < d₀
    · have hd2_le : d₂ ≤ d₀ := hcross hne.symm hd1
      omega
    · omega

/-- Minimum `siteInfDist z₀ (fineBlock4D hNf ·)` across the four boundary links of `p`. -/
def plaquetteMinShellDist
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (p : Plaquette4D Nf) : ℕ :=
  min (siteInfDist z₀ (fineBlock4D hNf p.1))
    (min (siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)))
      (siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2))))

/-- Maximum `siteInfDist z₀ (fineBlock4D hNf ·)` across the four boundary links of `p`. -/
def plaquetteMaxShellDist
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (p : Plaquette4D Nf) : ℕ :=
  max (siteInfDist z₀ (fineBlock4D hNf p.1))
    (max (siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)))
      (siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2))))

/-- **`CAMS1` (`plaquetteMaxShellDist_le_min_add_one`).**
    Every fine plaquette `p` has `plaquetteMaxShellDist ≤ plaquetteMinShellDist + 1`
    (zero 3-shell fine plaquettes). -/
theorem plaquetteMaxShellDist_le_min_add_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (p : Plaquette4D Nf) :
    plaquetteMinShellDist hNf z₀ p ≤ plaquetteMaxShellDist hNf z₀ p ∧
    plaquetteMaxShellDist hNf z₀ p ≤ plaquetteMinShellDist hNf z₀ p + 1 := by
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have h3 := siteInfDist_three_shift_twoShell z₀ (fineBlock4D hNf p.1) hne
  dsimp only at h3
  unfold plaquetteMinShellDist plaquetteMaxShellDist
  rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 p.2.1.1 with h1 | h1 <;>
    rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 p.2.1.2 with h2 | h2
  · rw [h1, h2]
    omega
  · rw [h1, h2]
    have hs := siteInfDist_shiftSite4D_le_one (fineBlock4D hNf p.1) p.2.1.2
    have hle1 : siteInfDist z₀ (shiftSite4D (fineBlock4D hNf p.1) p.2.1.2) ≤
        siteInfDist z₀ (fineBlock4D hNf p.1) + 1 :=
      (siteInfDist_triangle z₀ (fineBlock4D hNf p.1) _).trans (Nat.add_le_add_left hs _)
    have hle2 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤
        siteInfDist z₀ (shiftSite4D (fineBlock4D hNf p.1) p.2.1.2) + 1 := by
      have hs' : siteInfDist (shiftSite4D (fineBlock4D hNf p.1) p.2.1.2)
          (fineBlock4D hNf p.1) ≤ 1 := by rwa [siteInfDist_symm]
      exact (siteInfDist_triangle z₀ _ (fineBlock4D hNf p.1)).trans
        (Nat.add_le_add_left hs' _)
    omega
  · rw [h1, h2]
    have hs := siteInfDist_shiftSite4D_le_one (fineBlock4D hNf p.1) p.2.1.1
    have hle1 : siteInfDist z₀ (shiftSite4D (fineBlock4D hNf p.1) p.2.1.1) ≤
        siteInfDist z₀ (fineBlock4D hNf p.1) + 1 :=
      (siteInfDist_triangle z₀ (fineBlock4D hNf p.1) _).trans (Nat.add_le_add_left hs _)
    have hle2 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤
        siteInfDist z₀ (shiftSite4D (fineBlock4D hNf p.1) p.2.1.1) + 1 := by
      have hs' : siteInfDist (shiftSite4D (fineBlock4D hNf p.1) p.2.1.1)
          (fineBlock4D hNf p.1) ≤ 1 := by rwa [siteInfDist_symm]
      exact (siteInfDist_triangle z₀ _ (fineBlock4D hNf p.1)).trans
        (Nat.add_le_add_left hs' _)
    omega
  · rw [h1, h2]
    omega

/-- Minimum `siteInfDist z₀ ·` across `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}` of `ℓ`. -/
def coarseLinkMinShellDist {Nc : Fin 4 → ℕ} (z₀ : Site4D Nc) (ℓ : Link4D Nc) : ℕ :=
  min (siteInfDist z₀ ℓ.1) (siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2))

/-- Maximum `siteInfDist z₀ ·` across `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}` of `ℓ`. -/
def coarseLinkMaxShellDist {Nc : Fin 4 → ℕ} (z₀ : Site4D Nc) (ℓ : Link4D Nc) : ℕ :=
  max (siteInfDist z₀ ℓ.1) (siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2))

/-- **`CAMS1` (`coarseLinkMaxShellDist_le_min_add_one`).**
    Every coarse link `ℓ` spans at most two adjacent concentric shells around `z₀`. -/
theorem coarseLinkMaxShellDist_le_min_add_one
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (ℓ : Link4D Nc) :
    coarseLinkMinShellDist z₀ ℓ ≤ coarseLinkMaxShellDist z₀ ℓ ∧
    coarseLinkMaxShellDist z₀ ℓ ≤ coarseLinkMinShellDist z₀ ℓ + 1 := by
  unfold coarseLinkMinShellDist coarseLinkMaxShellDist
  have hs := siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
  have h1 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) ≤ siteInfDist z₀ ℓ.1 + 1 :=
    (siteInfDist_triangle z₀ ℓ.1 _).trans (Nat.add_le_add_left hs _)
  have h2 : siteInfDist z₀ ℓ.1 ≤ siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) + 1 := by
    have hs' : siteInfDist (shiftSite4D ℓ.1 ℓ.2) ℓ.1 ≤ 1 := by rwa [siteInfDist_symm]
    exact (siteInfDist_triangle z₀ _ ℓ.1).trans (Nat.add_le_add_left hs' _)
  omega

private lemma condStepSite_blockSite4D_false_cams {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    rw [Function.update_eq_self]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_cams z (hb rfl)

private lemma fwdTransPath_congr_block_cams {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → G} (w : Site4D Nc)
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = w → U₁ e = U₂ e)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ =
      fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ := by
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
  have hs0 := condStepSite_blockSite4D_false_cams (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
    (η (σ 0)) (fun _ ↦ rfl)
  have hs1 := condStepSite_blockSite4D_false_cams (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
    (η (σ 1)) h1_ζ
  have hs2 := condStepSite_blockSite4D_false_cams (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
    (η (σ 2)) h2_ζ
  have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b =
        condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b := fun ζ ν b ↦ by
    cases b
    · rfl
    · dsimp only [condStepHol, Bool.cond_true]
      exact hU _ (fineBlock4D_blockSite4D hNf w ζ)
  unfold fwdTransPath
  dsimp only
  rw [hy0, hs0, hs1, hs2, hc, hc, hc, hc]

/-- **`CAMS1` (`stapledPathHolonomy_congr_pair`).**
    For any coarse link `ℓ` and `η ∈ faceOffsets4D ℓ.2`, `stapledPathHolonomy U ℓ η σ`
    depends only on fine links `e` in `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}`. -/
theorem stapledPathHolonomy_congr_pair {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → G} (ℓ : Link4D Nc)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U₁ ℓ η σ = stapledPathHolonomy U₂ ℓ η σ := by
  have hη0 : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hf1 := fwdTransPath_congr_block_cams hNf ℓ.1 (fun e he ↦ hU e (Or.inl he)) η σ
  have hf2 := fwdTransPath_congr_block_cams hNf (shiftSite4D ℓ.1 ℓ.2)
    (fun e he ↦ hU e (Or.inr he)) η σ
  have hlong : longTwoStep U₁ (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
      longTwoStep U₂ (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
    unfold longTwoStep
    have he1 : U₁ (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) =
        U₂ (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) :=
      hU _ (Or.inl (fineBlock4D_blockSite4D hNf ℓ.1 η))
    have he2 : U₁ (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) =
        U₂ (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) := by
      rw [shiftSite4D_blockSite4D_false_cams ℓ.1 hη0]
      exact hU _ (Or.inl (fineBlock4D_blockSite4D hNf ℓ.1 _))
    rw [he1, he2]
  unfold stapledPathHolonomy
  rw [hf1, hf2, hlong]

/-- **`CAMS1` (`stapledLinkKer_congr_pair`).**
    `stapledLinkAct`, `stapledLinkNorm`, and `stapledLinkKer` on `ℓ` depend exclusively
    on fine links whose coarse block lies in `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}`. -/
theorem stapledLinkKer_congr_pair
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    {U₁ U₂ : Link4D Nf → G} (ℓ : Link4D Nc)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e) (v : G) :
    stapledLinkAct s a U₁ ℓ v = stapledLinkAct s a U₂ ℓ v ∧
    stapledLinkNorm G s a U₁ ℓ = stapledLinkNorm G s a U₂ ℓ ∧
    stapledLinkKer G s a U₁ ℓ v = stapledLinkKer G s a U₂ ℓ v := by
  have hact : ∀ w : G,
      stapledLinkAct s a U₁ ℓ w = stapledLinkAct s a U₂ ℓ w := fun w ↦ by
    rw [stapledLinkAct_def, stapledLinkAct_def]
    congr 1
    refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [stapledPathHolonomy_congr_pair hNf ℓ hU hη σ]
  have hnorm : stapledLinkNorm G s a U₁ ℓ = stapledLinkNorm G s a U₂ ℓ := by
    unfold stapledLinkNorm
    simp_rw [hact]
  refine ⟨hact v, hnorm, ?_⟩
  unfold stapledLinkKer
  rw [hact v, hnorm]

/-!
## Section 2 (`CAMS2`): Concentric Block Annulus & Exact `flatLayeredDensity` Decomposition
-/

/-- Concentric coarse-block annulus `{ z | r_in ≤ siteInfDist z₀ z ≤ r_in + n }`. -/
def concentricBlockAnnulus4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) : Finset (Site4D Nc) :=
  Finset.univ.filter fun z ↦ r_in ≤ siteInfDist z₀ z ∧ siteInfDist z₀ z ≤ r_in + n

/-- Concentric `1`-block shell `k` (`0 ≤ k ≤ n`) of `concentricBlockAnnulus4D z₀ r_in n`,
    ordered from outermost (`k = 0`, `siteInfDist = r_in + n`) to innermost (`k = n`, `r_in`).
-/
def annulusBlockShell4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n k : ℕ) : Finset (Site4D Nc) :=
  if k ≤ n then Finset.univ.filter fun z ↦ siteInfDist z₀ z = r_in + (n - k) else ∅

/-- Union of the `j + 1` outermost annulus shells `0, …, j`. -/
def annulusOuterShells4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n j : ℕ) : Finset (Site4D Nc) :=
  (Finset.range (j + 1)).biUnion (annulusBlockShell4D z₀ r_in n)

/-- Regional chart dimension of shell `k` inside `concentricBlockAnnulus4D z₀ r_in n`. -/
abbrev annulusShellDim4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n k : ℕ) : ℕ :=
  regBlockFibreDim L hNf (annulusBlockShell4D z₀ r_in n k)

/-- **`CAMS2` (`concentricBlockAnnulus_zero_eq_ball`).**
    At `r_in = 0`, `concentricBlockAnnulus4D z₀ 0 n` is the full concentric ball
    `{ z | siteInfDist z₀ z ≤ n }`. -/
theorem concentricBlockAnnulus_zero_eq_ball
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) :
    concentricBlockAnnulus4D z₀ 0 n =
      Finset.univ.filter (fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ n) := by
  ext z
  simp [concentricBlockAnnulus4D]

private lemma siteInfDist_eq_zero_iff_cams {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x y : Site4D N) : siteInfDist x y = 0 ↔ x = y := by
  constructor
  · intro h0
    funext μ
    have hμ : torusCoordDist (N μ) (x μ) (y μ) ≤ 0 := by
      rw [← h0]
      exact Finset.le_sup (f := fun ρ : Fin 4 ↦ torusCoordDist (N ρ) (x ρ) (y ρ))
        (Finset.mem_univ μ)
    have heq0 : torusCoordDist (N μ) (x μ) (y μ) = 0 := Nat.eq_zero_of_le_zero hμ
    unfold torusCoordDist at heq0
    rcases min_cases (x μ - y μ).val (y μ - x μ).val with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at heq0
      exact sub_eq_zero.mp ((ZMod.val_eq_zero (x μ - y μ)).mp heq0)
    · rw [hm] at heq0
      exact (sub_eq_zero.mp ((ZMod.val_eq_zero (y μ - x μ)).mp heq0)).symm
  · rintro rfl
    exact siteInfDist_self x

/-- **`CAMS2` (`annulusBlockShell_zero_n_eq_singleton`).**
    At `r_in = 0`, the innermost shell `k = n` is the origin block singleton `{z₀}`. -/
theorem annulusBlockShell_zero_n_eq_singleton
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) :
    annulusBlockShell4D z₀ 0 n n = {z₀} := by
  ext z
  simp only [annulusBlockShell4D, le_rfl, ↓reduceIte, Nat.sub_self, Nat.add_zero,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    siteInfDist_eq_zero_iff_cams]
  exact eq_comm

/-- **`CAMS2` (`concentricBlockAnnulus_biUnion_disjoint`).**
    `concentricBlockAnnulus4D z₀ r_in n` is the pairwise-disjoint union of the `n + 1` shells
    `annulusBlockShell4D z₀ r_in n k` (`0 ≤ k ≤ n`). -/
theorem concentricBlockAnnulus_biUnion_disjoint
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ) :
    (Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint (annulusBlockShell4D z₀ r_in n k₁) (annulusBlockShell4D z₀ r_in n k₂)) ∧
    annulusOuterShells4D z₀ r_in n n = concentricBlockAnnulus4D z₀ r_in n := by
  refine ⟨fun k₁ k₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_, ?_⟩
  · unfold annulusBlockShell4D at hz₁ hz₂
    split_ifs at hz₁ with hk₁
    · split_ifs at hz₂ with hk₂
      · have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        omega
      · exact Finset.notMem_empty z hz₂
    · exact Finset.notMem_empty z hz₁
  · ext z
    simp only [annulusOuterShells4D, Finset.mem_biUnion, Finset.mem_range,
      concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hz⟩
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      simp only [annulusBlockShell4D, hkn, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      omega
    · rintro ⟨hge, hle⟩
      refine ⟨r_in + n - siteInfDist z₀ z, by omega, ?_⟩
      have hkn : r_in + n - siteInfDist z₀ z ≤ n := by omega
      simp only [annulusBlockShell4D, hkn, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega

private lemma annulusOuterShells4D_zero {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) :
    annulusOuterShells4D z₀ r_in n 0 = annulusBlockShell4D z₀ r_in n 0 := by
  simp [annulusOuterShells4D]

private lemma annulusOuterShells4D_succ {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n j : ℕ) :
    annulusOuterShells4D z₀ r_in n (j + 1) =
      annulusBlockShell4D z₀ r_in n (j + 1) ∪ annulusOuterShells4D z₀ r_in n j ∧
    Disjoint (annulusBlockShell4D z₀ r_in n (j + 1)) (annulusOuterShells4D z₀ r_in n j) := by
  have hpw := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1
  refine ⟨?_, ?_⟩
  · unfold annulusOuterShells4D
    rw [Finset.range_add_one, Finset.biUnion_insert]
  · unfold annulusOuterShells4D
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz₂
    have hne : j + 1 ≠ k := by
      have hlt : k < j + 1 := Finset.mem_range.mp hk
      omega
    exact Finset.disjoint_left.mp (hpw hne) hz₁ hzk

private lemma regBlockFibreDim_union_disjoint_cams
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hdisj : Disjoint Λ₁ Λ₂) :
    regBlockFibreDim L hNf (Λ₁ ∪ Λ₂) =
      regBlockFibreDim L hNf Λ₁ + regBlockFibreDim L hNf Λ₂ := by
  unfold regBlockFibreDim
  rw [card_nonTreeIn4D_eq_fortyNine_mul, card_nonTreeIn4D_eq_fortyNine_mul,
    card_nonTreeIn4D_eq_fortyNine_mul, Finset.card_union_of_disjoint hdisj]
  ring

private lemma regBlockFibreDim_annulusOuter_eq_flatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ) :
    ∀ j : ℕ, regBlockFibreDim L hNf (annulusOuterShells4D z₀ r_in n j) =
      flatDim (annulusShellDim4D L hNf z₀ r_in n) j
  | 0 => by rw [annulusOuterShells4D_zero]; rfl
  | j + 1 => by
      obtain ⟨hun, hdisj⟩ := annulusOuterShells4D_succ z₀ r_in n j
      rw [hun, regBlockFibreDim_union_disjoint_cams L hNf hdisj,
        regBlockFibreDim_annulusOuter_eq_flatDim L hNf z₀ r_in n j]
      rfl

/-- **`CAMS2` (`regBlockFibreDim_annulus_eq_flatDim`).**
    The regional chart dimension of `concentricBlockAnnulus4D z₀ r_in n` equals
    `flatDim (annulusShellDim4D L hNf z₀ r_in n) n`. -/
theorem regBlockFibreDim_annulus_eq_flatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ) :
    regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in n) =
      flatDim (annulusShellDim4D L hNf z₀ r_in n) n := by
  rw [← (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2]
  exact regBlockFibreDim_annulusOuter_eq_flatDim L hNf z₀ r_in n n

/-- Coordinate-pair equivalence `(NonTreeIn4D Nc Nf hNf Λ × Fin (blockFibreLieDim L)) ≃
    Fin (regBlockFibreDim L hNf Λ)`. -/
def annulusCoordPairEquiv4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (NonTreeIn4D Nc Nf hNf Λ × Fin (blockFibreLieDim L)) ≃
      Fin (regBlockFibreDim L hNf Λ) :=
  have hm_pos : 0 < blockFibreLieDim L := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  ((regNonTreeIndexEquiv hNf Λ).prodCongr (Equiv.refl (Fin (blockFibreLieDim L)))).trans
    { toFun := fun p ↦ ⟨p.1.1 * blockFibreLieDim L + p.2.1, by
        have hk : p.1.1 + 1 ≤ Fintype.card (NonTreeIn4D Nc Nf hNf Λ) := p.1.2
        have hj : p.2.1 < blockFibreLieDim L := p.2.2
        have hmul := Nat.mul_le_mul_right (blockFibreLieDim L) hk
        change p.1.1 * blockFibreLieDim L + p.2.1 <
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ) * blockFibreLieDim L
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / blockFibreLieDim L, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % blockFibreLieDim L, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / blockFibreLieDim L) (blockFibreLieDim L),
          Nat.div_add_mod] }

private lemma coordBlockSlice_annulusCoordPairEquiv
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

private def nonTreeUnionSplitEquiv_cams
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ Λ : Finset (Site4D Nc)} (hun : Λ = Λ₁ ∪ Λ₂)
    (hdisj : Disjoint Λ₁ Λ₂) :
    NonTreeIn4D Nc Nf hNf Λ ≃
      (NonTreeIn4D Nc Nf hNf Λ₁ ⊕ NonTreeIn4D Nc Nf hNf Λ₂) where
  toFun u :=
    if h1 : fineBlock4D hNf u.1.1.1 ∈ Λ₁ then
      Sum.inl ⟨u.1, h1⟩
    else
      Sum.inr ⟨u.1, by
        have hm : fineBlock4D hNf u.1.1.1 ∈ Λ₁ ∪ Λ₂ := hun ▸ u.2
        exact (Finset.mem_union.mp hm).resolve_left h1⟩
  invFun
    | Sum.inl u₁ => ⟨u₁.1, hun.symm ▸ Finset.mem_union_left Λ₂ u₁.2⟩
    | Sum.inr u₂ => ⟨u₂.1, hun.symm ▸ Finset.mem_union_right Λ₁ u₂.2⟩
  left_inv u := by dsimp only; split_ifs with h1 <;> rfl
  right_inv s := by
    cases s with
    | inl u₁ => dsimp only; rw [dite_eq_left u₁.2]
    | inr u₂ =>
        have hnot1 : fineBlock4D hNf u₂.1.1.1 ∉ Λ₁ :=
          Finset.disjoint_right.mp hdisj u₂.2
        dsimp only; rw [dite_eq_right hnot1]

private def annulusOuterPairToFlatEquiv_cams
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ) :
    ∀ j : ℕ,
      (NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ r_in n j) × Fin (blockFibreLieDim L)) ≃
        Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) j)
  | 0 =>
      let h0 := annulusOuterShells4D_zero z₀ r_in n
      let eSub : NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ r_in n 0) ≃
          NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ r_in n 0) :=
        { toFun := fun u ↦ ⟨u.1, h0 ▸ u.2⟩
          invFun := fun u ↦ ⟨u.1, h0.symm ▸ u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      (eSub.prodCongr (Equiv.refl _)).trans
        (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ r_in n 0))
  | j + 1 =>
      let hs := annulusOuterShells4D_succ z₀ r_in n j
      let eSplit := nonTreeUnionSplitEquiv_cams hNf hs.1 hs.2
      ((eSplit.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
        (((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ r_in n (j + 1))).sumCongr
          (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n j)).trans finSumFinEquiv)

/-- **`CAMS2` (`annulusChartEquivFlatDim`).**
    Shell-ordered coordinate bijection between
    `Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in n))` and
    `Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) n)`. -/
def annulusChartEquivFlatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ) :
    Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in n)) ≃
      Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) n) :=
  let hann := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2
  let eAnn : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) ≃
      NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ r_in n n) :=
    { toFun := fun u ↦ ⟨u.1, hann.symm ▸ u.2⟩
      invFun := fun u ↦ ⟨u.1, hann ▸ u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ r_in n)).symm.trans
    ((eAnn.prodCongr (Equiv.refl _)).trans
      (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n n))

/-- Projects layer `k` (`0 ≤ k ≤ j`) out of `z : Fin (flatDim D j) → ℝ` (`0` if `j < k`). -/
def flatLayerProj (D : ℕ → ℕ) :
    (j k : ℕ) → (Fin (flatDim D j) → ℝ) → (Fin (D k) → ℝ)
  | 0, k, z =>
      if hk : k = 0 then
        fun i ↦ z (Fin.cast (congrArg D hk) i)
      else
        fun _ ↦ 0
  | j + 1, k, z =>
      if hk : k = j + 1 then
        fun i ↦ flatHead D (j + 1) z (Fin.cast (congrArg D hk) i)
      else
        flatLayerProj D j k (flatTail D j z)

private lemma flatLayerProj_self (D : ℕ → ℕ) (j : ℕ) (z : Fin (flatDim D j) → ℝ) :
    flatLayerProj D j j z = flatHead D j z := by
  cases j with
  | zero =>
      dsimp only [flatLayerProj]
      rw [dite_eq_left rfl]
      rfl
  | succ m =>
      dsimp only [flatLayerProj]
      rw [dite_eq_left rfl]
      rfl

private lemma flatLayerProj_lt_succ (D : ℕ → ℕ) {j k : ℕ} (hlt : k < j + 1)
    (z : Fin (flatDim D (j + 1)) → ℝ) :
    flatLayerProj D (j + 1) k z = flatLayerProj D j k (flatTail D j z) := by
  dsimp only [flatLayerProj]
  rw [dite_eq_right (Nat.ne_of_lt hlt)]

private lemma outerPairEquiv_reads_flatLayerProj
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ) :
    ∀ (j : ℕ) (z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) j) → ℝ)
      (k : ℕ), k ≤ j →
      ∀ (w : NonTreeLink4D Nc Nf)
      (hw : fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ r_in n k)
      (hw_out : fineBlock4D hNf w.1.1 ∈ annulusOuterShells4D z₀ r_in n j)
      (r : Fin (blockFibreLieDim L)),
      z (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n j (⟨w, hw_out⟩, r)) =
        flatLayerProj (annulusShellDim4D L hNf z₀ r_in n) j k z
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ r_in n k) (⟨w, hw⟩, r))
  | 0, z, k, hkj, w, hw, hw_out, r => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkj
      subst hk0
      rw [flatLayerProj_self]
      rfl
  | j + 1, z, k, hkj, w, hw, hw_out, r => by
      have hstep_eq : annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n (j + 1)
          (⟨w, hw_out⟩, r) =
        finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ r_in n (j + 1))).sumCongr
            (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n j))
            (Equiv.sumProdDistrib _ _ _
              (nonTreeUnionSplitEquiv_cams hNf
                (annulusOuterShells4D_succ z₀ r_in n j).1
                (annulusOuterShells4D_succ z₀ r_in n j).2 ⟨w, hw_out⟩, r))) := rfl
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · rw [flatLayerProj_self]
        have hsp : nonTreeUnionSplitEquiv_cams hNf
            (annulusOuterShells4D_succ z₀ r_in n j).1
            (annulusOuterShells4D_succ z₀ r_in n j).2 ⟨w, hw_out⟩ = Sum.inl ⟨w, hw⟩ := by
          unfold nonTreeUnionSplitEquiv_cams
          dsimp only [Equiv.coe_fn_mk]
          rw [dite_eq_left hw]
        have hidx : annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n (j + 1)
            (⟨w, hw_out⟩, r) =
            Fin.castAdd (flatDim (annulusShellDim4D L hNf z₀ r_in n) j)
              (annulusCoordPairEquiv4D L hNf
                (annulusBlockShell4D z₀ r_in n (j + 1)) (⟨w, hw⟩, r)) :=
          hstep_eq.trans (congrArg (fun s ↦ finSumFinEquiv
            (((annulusCoordPairEquiv4D L hNf
              (annulusBlockShell4D z₀ r_in n (j + 1))).sumCongr
              (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n j))
              (Equiv.sumProdDistrib _ _ _ (s, r)))) hsp)
        exact congrArg z hidx
      · rw [flatLayerProj_lt_succ _ hlt]
        have hne : k ≠ j + 1 := Nat.ne_of_lt hlt
        have hnot_top : fineBlock4D hNf w.1.1 ∉ annulusBlockShell4D z₀ r_in n (j + 1) :=
          Finset.disjoint_left.mp ((concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 hne) hw
        have hw_j : fineBlock4D hNf w.1.1 ∈ annulusOuterShells4D z₀ r_in n j := by
          have hm : fineBlock4D hNf w.1.1 ∈
              annulusBlockShell4D z₀ r_in n (j + 1) ∪ annulusOuterShells4D z₀ r_in n j :=
            (annulusOuterShells4D_succ z₀ r_in n j).1 ▸ hw_out
          exact (Finset.mem_union.mp hm).resolve_left hnot_top
        have hsp : nonTreeUnionSplitEquiv_cams hNf
            (annulusOuterShells4D_succ z₀ r_in n j).1
            (annulusOuterShells4D_succ z₀ r_in n j).2 ⟨w, hw_out⟩ =
              Sum.inr ⟨w, hw_j⟩ := by
          unfold nonTreeUnionSplitEquiv_cams
          dsimp only [Equiv.coe_fn_mk]
          rw [dite_eq_right hnot_top]
        have hidx : annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n (j + 1)
            (⟨w, hw_out⟩, r) =
            Fin.natAdd (annulusShellDim4D L hNf z₀ r_in n (j + 1))
              (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n j (⟨w, hw_j⟩, r)) :=
          hstep_eq.trans (congrArg (fun s ↦ finSumFinEquiv
            (((annulusCoordPairEquiv4D L hNf
              (annulusBlockShell4D z₀ r_in n (j + 1))).sumCongr
              (annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n j))
              (Equiv.sumProdDistrib _ _ _ (s, r)))) hsp)
        exact (congrArg z hidx).trans
          (outerPairEquiv_reads_flatLayerProj L hNf z₀ r_in n j
            (flatTail (annulusShellDim4D L hNf z₀ r_in n) j z) k (Nat.lt_succ_iff.mp hlt)
            w hw hw_j r)

/-- Zero-extends a single-shell vector `v_k` on shell `k` to the full fine
    chart `Fin (blockFibreDim L Nc Nf) → ℝ`. -/
def embedSingleShellVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n k : ℕ)
    (v_k : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) v_k

/-- Zero-extends a pair of consecutive shell vectors `(y, x)` on shells `(k + 1, k)` to the full
    fine chart `Fin (blockFibreDim L Nc Nf) → ℝ`. -/
def embedTwoShellVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n k : ℕ)
    (y : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (x : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  embedSingleShellVec L hNf z₀ r_in n (k + 1) y + embedSingleShellVec L hNf z₀ r_in n k x

private lemma groupField_annulus_eq_on_shell
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (V_bg : Link4D Nf → carrierRange L)
    (z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) n) → ℝ) :
    let Λ_ann := concentricBlockAnnulus4D z₀ r_in n
    let e := annulusChartEquivFlatDim L hNf z₀ r_in n
    let D := annulusShellDim4D L hNf z₀ r_in n
    (∀ e_f : Link4D Nf, fineBlock4D hNf e_f.1 ∉ Λ_ann →
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf Λ_ann (fun i ↦ z (e i))) e_f = V_bg e_f) ∧
    (∀ (k : ℕ) (_hk : k ≤ n) (e_f : Link4D Nf),
      fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k →
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf Λ_ann (fun i ↦ z (e i))) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedSingleShellVec L hNf z₀ r_in n k (flatLayerProj D n k z)) e_f) := by
  intro Λ_ann e D
  refine ⟨fun e_f hout ↦ ((embedRegChartVec_laws L hNf Λ_ann).2.2.2.2.2
    V_bg (fun i ↦ z (e i)) e_f hout).2, fun k hk e_f hshell ↦ ?_⟩
  have hann_mem : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
    dsimp only [Λ_ann]
    rw [← (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2]
    simp only [annulusOuterShells4D]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hshell⟩
  by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      embedSingleShellVec
    rw [dite_eq_left he, dite_eq_left he,
      coordBlockSlice_embedRegChartVec_in L hNf Λ_ann (fun i ↦ z (e i)) ⟨e_f, he⟩ hann_mem,
      coordBlockSlice_embedRegChartVec_in L hNf (annulusBlockShell4D z₀ r_in n k)
        (flatLayerProj D n k z) ⟨e_f, he⟩ hshell]
    congr 3
    funext r
    rw [coordBlockSlice_annulusCoordPairEquiv, coordBlockSlice_annulusCoordPairEquiv]
    have hout_mem : fineBlock4D hNf e_f.1 ∈ annulusOuterShells4D z₀ r_in n n :=
      (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2.symm ▸ hann_mem
    have hkey := outerPairEquiv_reads_flatLayerProj L hNf z₀ r_in n n z k hk
      ⟨e_f, he⟩ hshell hout_mem r
    have hpair : e (annulusCoordPairEquiv4D L hNf Λ_ann (⟨⟨e_f, he⟩, hann_mem⟩, r)) =
        annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n n
          (⟨⟨e_f, he⟩, hout_mem⟩, r) := by
      dsimp [e, annulusChartEquivFlatDim]
      rw [(annulusCoordPairEquiv4D L hNf Λ_ann).symm_apply_apply]
      rfl
    rw [← hkey, ← hpair]
  · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
    rw [dite_eq_right he, dite_eq_right he]

private lemma singleShell_eq_twoShell_on_pair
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
        blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in n k x) e_f) := by
  have hdisj := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1
    (Nat.succ_ne_self k)
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hnot0 : fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n k :=
      Finset.disjoint_left.mp hdisj h1
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedTwoShellVec embedSingleShellVec
      rw [dite_eq_left he, dite_eq_left he]
      congr 3
      funext r
      change (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y _ +
          embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x _) =
        embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y _
      have hz0 : coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ x ⟨e_f, he⟩ hnot0]; rfl
      change _ + coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = _
      rw [hz0, add_zero]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he]
  · have hnot1 : fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n (k + 1) :=
      Finset.disjoint_right.mp hdisj h0
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedTwoShellVec embedSingleShellVec
      rw [dite_eq_left he, dite_eq_left he]
      congr 3
      funext r
      have hz1 : coordBlockSlice
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ y ⟨e_f, he⟩ hnot1]; rfl
      change coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r +
        coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r =
        coordBlockSlice (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in n k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r
      rw [hz1, zero_add]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he]

private def shellJacSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n k : ℕ)
    (v_k : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) : ℝ :=
  ∑ idx : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ r_in n k))),
    Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
      (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (WithLp.toLp 2 (coordBlockSlice v_k idx)))))

/-- Constant exterior contribution (plaquettes & coarse links strictly outside
    `concentricBlockAnnulus4D z₀ r_in n`), independent of `z`. -/
def annulusExtConst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G) : ℝ :=
  let U₀ := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ W_out)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + n < plaquetteMinShellDist hNf z₀ p),
    matrixPlaq L (plaquetteHolonomy4D U₀ p)) -
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + n < coarseLinkMinShellDist z₀ ℓ),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ (carrierOnto L (V ℓ)))

/-- Innermost-shell (`k = n`, `siteInfDist = r_in`) potential `J_in`, absorbing inner-hole boundary
    straddles `{r_in - 1, r_in}`, intra-shell `n` terms, and shell-`n` Haar Jacobians. -/
def annulusInnerPot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G)
    (y_n : Fin (annulusShellDim4D L hNf z₀ r_in n n) → ℝ) : ℝ :=
  let V_bg := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ W_out)
  let U_y := blockFibreGroupField L Nc Nf V_bg
    (embedSingleShellVec L hNf z₀ r_in n n y_n)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in),
    matrixPlaq L (plaquetteHolonomy4D U_y p)) -
  (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = r_in),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ)))) -
  shellJacSum L hNf z₀ r_in n n y_n

/-- Consecutive-shell (`k + 1` and `k`, `0 ≤ k < n`) coupling potential `A k y x`, using only
    `W_bg_Λ` and `V` (**zero `W_out` argument**: every plaquette and coarse link with
    `max_dist = r_in + (n - k)` for `k < n` lies strictly inside `concentricBlockAnnulus4D`). -/
def annulusLayerCoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G) (k : ℕ)
    (y : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (x : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) : ℝ :=
  let V_bg₁ := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))
  let U_yx := blockFibreGroupField L Nc Nf V_bg₁
    (embedTwoShellVec L hNf z₀ r_in n k y x)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
    matrixPlaq L (plaquetteHolonomy4D U_yx p)) -
  (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_yx ℓ (carrierOnto L (V ℓ)))) -
  shellJacSum L hNf z₀ r_in n k x

/-- Outermost-shell (`k = 0`, `siteInfDist = r_in + n`) exterior straddle potential `B_out`,
    containing exclusively the plaquettes and coarse links crossing `{r_in + n, r_in + n + 1}`. -/
def annulusOuterPot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G)
    (x₀ : Fin (annulusShellDim4D L hNf z₀ r_in n 0) → ℝ) : ℝ :=
  let V_bg := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ W_out)
  let U_x0 := blockFibreGroupField L Nc Nf V_bg
    (embedSingleShellVec L hNf z₀ r_in n 0 x₀)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
        r_in + n < plaquetteMaxShellDist hNf z₀ p),
    matrixPlaq L (plaquetteHolonomy4D U_x0 p)) -
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x0 ℓ (carrierOnto L (V ℓ)))

private lemma flatLayeredDensity_eq_sum_layers {D : ℕ → ℕ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) :
    ∀ (j : ℕ) (t : ℝ) (z : Fin (flatDim D j) → ℝ),
      flatLayeredDensity D A B j t z =
        (∑ k ∈ Finset.range j, A k (flatLayerProj D j (k + 1) z) (flatLayerProj D j k z)) +
          B t (flatLayerProj D j 0 z)
  | 0, t, z => by
      dsimp only [flatLayeredDensity]
      rw [flatLayerProj_self D 0 z]
      simp; rfl
  | j + 1, t, z => by
      change A j (flatHead D (j + 1) z) (flatHead D j (flatTail D j z)) +
          flatLayeredDensity D A B j t (flatTail D j z) = _
      rw [flatLayeredDensity_eq_sum_layers A B j t (flatTail D j z),
        Finset.sum_range_succ]
      have htop : flatLayerProj D (j + 1) (j + 1) z = flatHead D (j + 1) z :=
        flatLayerProj_self D (j + 1) z
      have hsub : flatLayerProj D (j + 1) j z = flatHead D j (flatTail D j z) := by
        rw [flatLayerProj_lt_succ D (Nat.lt_succ_self j), flatLayerProj_self]
      have h0 : flatLayerProj D (j + 1) 0 z = flatLayerProj D j 0 (flatTail D j z) :=
        flatLayerProj_lt_succ D (Nat.zero_lt_succ j) z
      have hsum : (∑ k ∈ Finset.range j,
            A k (flatLayerProj D (j + 1) (k + 1) z) (flatLayerProj D (j + 1) k z)) =
          ∑ k ∈ Finset.range j,
            A k (flatLayerProj D j (k + 1) (flatTail D j z))
              (flatLayerProj D j k (flatTail D j z)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < j := Finset.mem_range.mp hk
        rw [flatLayerProj_lt_succ D (Nat.succ_lt_succ hlt),
          flatLayerProj_lt_succ D (Nat.lt_succ_of_lt hlt)]
      rw [htop, hsub, h0, hsum]
      ring

private lemma sum_bucket_partition {ι : Type*} [Fintype ι]
    (r_in n : ℕ) (mn mx : ι → ℕ) (hmn_le : ∀ i, mn i ≤ mx i) (f : ι → ℝ) :
    (∑ i : ι, f i) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ mx i < r_in ∨ r_in + n < mn i), f i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ mx i = r_in), f i) +
      (∑ k ∈ Finset.range n,
        ∑ i ∈ Finset.univ.filter (fun i ↦ mx i = r_in + (n - k)), f i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ mn i ≤ r_in + n ∧ r_in + n < mx i), f i) := by
  classical
  let S₁ := Finset.univ.filter (fun i : ι ↦ mx i < r_in ∨ r_in + n < mn i)
  let S₂ := Finset.univ.filter (fun i : ι ↦ mx i = r_in)
  let S₃ := (Finset.range n).biUnion
    (fun k ↦ Finset.univ.filter (fun i : ι ↦ mx i = r_in + (n - k)))
  let S₄ := Finset.univ.filter (fun i : ι ↦ mn i ≤ r_in + n ∧ r_in + n < mx i)
  have hpw3 : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.univ.filter (fun i : ι ↦ mx i = r_in + (n - k))) := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hlt₁ : k₁ < n := Finset.mem_range.mp hk₁
    have hlt₂ : k₂ < n := Finset.mem_range.mp hk₂
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    omega
  have hbi3 : (∑ k ∈ Finset.range n,
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ mx i = r_in + (n - k)), f i) =
      ∑ i ∈ S₃, f i := (Finset.sum_biUnion hpw3).symm
  rw [hbi3]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    have hle := hmn_le i; omega
  have hd12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun i h12 h3 ↦ by
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h3
    have hlt : k < n := Finset.mem_range.mp hk
    have a3 := (Finset.mem_filter.mp hik).2
    have hle := hmn_le i
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have a1 := (Finset.mem_filter.mp h1).2; omega
    · have a2 := (Finset.mem_filter.mp h2).2; omega
  have hd123_4 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ :=
    Finset.disjoint_left.mpr fun i h123 h4 ↦ by
    have a4 := (Finset.mem_filter.mp h4).2
    have hle := hmn_le i
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have a1 := (Finset.mem_filter.mp h1).2; omega
      · have a2 := (Finset.mem_filter.mp h2).2; omega
    · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h3
      have hlt : k < n := Finset.mem_range.mp hk
      have a3 := (Finset.mem_filter.mp hik).2; omega
  rw [← Finset.sum_union hd12, ← Finset.sum_union hd12_3, ← Finset.sum_union hd123_4]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_univ, true_iff, Finset.mem_union, S₁, S₂, S₃, S₄,
    Finset.mem_filter, true_and, Finset.mem_biUnion, Finset.mem_range]
  have hle := hmn_le i
  by_cases hlt1 : mx i < r_in
  · exact Or.inl (Or.inl (Or.inl (Or.inl hlt1)))
  · by_cases heq1 : mx i = r_in
    · exact Or.inl (Or.inl (Or.inr heq1))
    · by_cases hle_top : mx i ≤ r_in + n
      · have hgt : r_in < mx i := by omega
        refine Or.inl (Or.inr ⟨r_in + n - mx i, by omega, by omega⟩)
      · by_cases hmn_top : mn i ≤ r_in + n
        · exact Or.inr ⟨hmn_top, by omega⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))

/-- **`CAMS2` (`regStapledChartNegLogDensity_annulus_eq_flatLayered`).**
    Under `annulusChartEquivFlatDim`, `regStapledChartNegLogDensity` on
    `concentricBlockAnnulus4D z₀ r_in n` decomposes identically across the entire chart space into
    `annulusExtConst + annulusInnerPot (flatHead) + flatLayeredDensity D A B_out n`. -/
theorem regStapledChartNegLogDensity_annulus_eq_flatLayered
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G)
    (z : Fin (flatDim (annulusShellDim4D L hNf z₀ r_in n) n) → ℝ) :
    let Λ_ann := concentricBlockAnnulus4D z₀ r_in n
    let D := annulusShellDim4D L hNf z₀ r_in n
    let e := annulusChartEquivFlatDim L hNf z₀ r_in n
    regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V (fun i ↦ z (e i)) =
      annulusExtConst L hNf z₀ r_in n a β W_bg_Λ W_out V +
        annulusInnerPot L hNf z₀ r_in n a β W_bg_Λ W_out V (flatHead D n z) +
        flatLayeredDensity D
          (annulusLayerCoupling L hNf z₀ r_in n a β W_bg_Λ V)
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V) n 0 z := by
  intro Λ_ann D e
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)
  set V_bg₁ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
  set U_z := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ_ann (fun i ↦ z (e i)))
  obtain ⟨hUz_out, hUz_shell⟩ := groupField_annulus_eq_on_shell L hNf z₀ r_in n V_bg z
  have hUz_out' : ∀ e_f : Link4D Nf, fineBlock4D hNf e_f.1 ∉ Λ_ann → U_z e_f = V_bg e_f :=
    hUz_out
  have hUz_shell' : ∀ (k : ℕ) (_hk : k ≤ n) (e_f : Link4D Nf),
      fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n k (flatLayerProj D n k z)) e_f :=
    hUz_shell
  have hVbg_eq : ∀ e_f : Link4D Nf,
      fineBlock4D hNf e_f.1 ∈ Λ_ann → V_bg e_f = V_bg₁ e_f := by
    intro e_f hmem
    dsimp only [V_bg, V_bg₁]
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he]
      dsimp only
      rw [dite_eq_left hmem, dite_eq_left hmem]
    · rw [dite_eq_right he, dite_eq_right he]
  have hker_log : Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
        (matrixPlaq L) a U_z (fun ℓ ↦ carrierOnto L (V ℓ))) =
      ∑ ℓ : Link4D Nc,
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
          (carrierOnto L (V ℓ))) := by
    unfold stapledBlockKer
    exact Real.log_prod fun ℓ _ ↦
      (stapledLinkKer_pos (carrierRange L) hs_c a U_z ℓ (carrierOnto L (V ℓ))).ne'
  have hplaq_links : ∀ (p : Plaquette4D Nf) {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e_f : Link4D Nf,
        plaquetteMinShellDist hNf z₀ p ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
        siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ plaquetteMaxShellDist hNf z₀ p →
        U₁ e_f = U₂ e_f) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := fun p {U₁ U₂} hU ↦ by
    have d0 : plaquetteMinShellDist hNf z₀ p ≤ siteInfDist z₀ (fineBlock4D hNf p.1) ∧
        siteInfDist z₀ (fineBlock4D hNf p.1) ≤ plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    have d1 : plaquetteMinShellDist hNf z₀ p ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤
          plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    have d2 : plaquetteMinShellDist hNf z₀ p ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤
          plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    dsimp only [plaquetteHolonomy4D]
    rw [hU (p.1, p.2.1.1) d0.1 d0.2,
      hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) d1.1 d1.2,
      hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) d2.1 d2.2,
      hU (p.1, p.2.1.2) d0.1 d0.2]
  have hp_split := sum_bucket_partition r_in n
    (plaquetteMinShellDist hNf z₀) (plaquetteMaxShellDist hNf z₀)
    (fun p ↦ (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).1)
    (fun p ↦ matrixPlaq L (plaquetteHolonomy4D U_z p))
  have hl_split := sum_bucket_partition r_in n
    (coarseLinkMinShellDist z₀) (coarseLinkMaxShellDist z₀)
    (fun ℓ ↦ (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).1)
    (fun ℓ ↦ Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
      (carrierOnto L (V ℓ))))
  have hlink_b1 : ∀ {mn mx : ℕ}, (mx < r_in ∨ r_in + n < mn) →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx → U_z e_f = V_bg e_f := by
    intro mn mx hb e_f hge hle
    refine hUz_out' e_f fun hmem ↦ ?_
    have hd := (Finset.mem_filter.mp hmem).2
    omega
  have hlink_b2 : ∀ {mn mx : ℕ}, mx = r_in → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n n (flatHead D n z)) e_f := by
    intro mn mx hmx hspan e_f hge hle
    by_cases hmem : fineBlock4D hNf e_f.1 ∈ Λ_ann
    · have hd := (Finset.mem_filter.mp hmem).2
      have hdeq : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in := by omega
      have hsh : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n n := by
        simp [annulusBlockShell4D, hdeq]
      rw [hUz_shell' n le_rfl e_f hsh, flatLayerProj_self]
    · have hnot_sh : fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n n := fun hsh ↦
        hmem (by
          have hd : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in := by
            simpa [annulusBlockShell4D] using hsh
          simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
            true_and]
          omega)
      rw [hUz_out' e_f hmem]
      unfold embedSingleShellVec
      exact (((embedRegChartVec_laws L hNf _).2.2.2.2.2
        V_bg _ e_f hnot_sh).2).symm
  have hlink_b3 : ∀ {k : ℕ} (hk : k < n) {mn mx : ℕ},
      mx = r_in + (n - k) → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg₁
        (embedTwoShellVec L hNf z₀ r_in n k
          (flatLayerProj D n (k + 1) z) (flatLayerProj D n k z)) e_f := by
    intro k hk mn mx hmx hspan e_f hge hle
    have hmem : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hbg_e := hVbg_eq e_f hmem
    rcases eq_or_ne (siteInfDist z₀ (fineBlock4D hNf e_f.1)) (r_in + (n - k)) with heq | hne
    · have hkn : k ≤ n := hk.le
      have hsh : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k := by
        simp [annulusBlockShell4D, hkn, heq]
      rw [hUz_shell' k hkn e_f hsh]
      have hpair := (singleShell_eq_twoShell_on_pair L hNf z₀ r_in n k V_bg₁
        (flatLayerProj D n (k + 1) z) (flatLayerProj D n k z) e_f).2 hsh
      rw [hpair]
      unfold blockFibreGroupField
      rw [hbg_e]
    · have hkn1 : k + 1 ≤ n := hk
      have heq1 : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in + (n - (k + 1)) := by omega
      have hsh1 : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n (k + 1) := by
        simp [annulusBlockShell4D, hkn1, heq1]
      rw [hUz_shell' (k + 1) hkn1 e_f hsh1]
      have hpair := (singleShell_eq_twoShell_on_pair L hNf z₀ r_in n k V_bg₁
        (flatLayerProj D n (k + 1) z) (flatLayerProj D n k z) e_f).1 hsh1
      rw [hpair]
      unfold blockFibreGroupField
      rw [hbg_e]
  have hlink_b4 : ∀ {mn mx : ℕ}, mn ≤ r_in + n → r_in + n < mx → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n 0 (flatLayerProj D n 0 z)) e_f := by
    intro mn mx hmn hmx hspan e_f hge hle
    by_cases hmem : fineBlock4D hNf e_f.1 ∈ Λ_ann
    · have hd := (Finset.mem_filter.mp hmem).2
      have hdeq : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in + n := by omega
      have hsh0 : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n 0 := by
        simp [annulusBlockShell4D, hdeq]
      exact hUz_shell' 0 (Nat.zero_le n) e_f hsh0
    · have hnot0 : fineBlock4D hNf e_f.1 ∉ annulusBlockShell4D z₀ r_in n 0 := fun hsh0 ↦
        hmem (by
          have hd : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in + n := by
            simpa [annulusBlockShell4D] using hsh0
          simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
            true_and]
          omega)
      rw [hUz_out' e_f hmem]
      unfold embedSingleShellVec
      exact (((embedRegChartVec_laws L hNf _).2.2.2.2.2
        V_bg _ e_f hnot0).2).symm
  have hclink_bounds : ∀ (ℓ : Link4D Nc) (e_f : Link4D Nf),
      (fineBlock4D hNf e_f.1 = ℓ.1 ∨ fineBlock4D hNf e_f.1 = shiftSite4D ℓ.1 ℓ.2) →
      coarseLinkMinShellDist z₀ ℓ ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) ∧
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ coarseLinkMaxShellDist z₀ ℓ := by
    rintro ℓ e_f (h1 | h2)
    · rw [h1]; unfold coarseLinkMinShellDist coarseLinkMaxShellDist; omega
    · rw [h2]; unfold coarseLinkMinShellDist coarseLinkMaxShellDist; omega
  have hp1_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + n < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + n < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D V_bg p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b1 (Finset.mem_filter.mp hp).2))
  have hp2_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n n (flatHead D n z))) p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b2 (Finset.mem_filter.mp hp).2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hp3_eq : ∀ k ∈ Finset.range n,
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
        matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
          (embedTwoShellVec L hNf z₀ r_in n k
            (flatLayerProj D n (k + 1) z) (flatLayerProj D n k z))) p) :=
    fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b3 (Finset.mem_range.mp hk) (Finset.mem_filter.mp hp).2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hp4_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
        r_in + n < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
          r_in + n < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n 0 (flatLayerProj D n 0 z))) p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b4 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hl1_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + n < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + n < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a V_bg ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b1 (Finset.mem_filter.mp hℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl2_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedSingleShellVec L hNf z₀ r_in n n (flatHead D n z))) ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b2 (Finset.mem_filter.mp hℓ).2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl3_eq : ∀ k ∈ Finset.range n,
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
          (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg₁
          (embedTwoShellVec L hNf z₀ r_in n k
            (flatLayerProj D n (k + 1) z) (flatLayerProj D n k z))) ℓ
        (carrierOnto L (V ℓ))) :=
    fun k hk ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b3 (Finset.mem_range.mp hk) (Finset.mem_filter.mp hℓ).2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl4_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧ r_in + n < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧
          r_in + n < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedSingleShellVec L hNf z₀ r_in n 0 (flatLayerProj D n 0 z))) ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b4 (Finset.mem_filter.mp hℓ).2.1 (Finset.mem_filter.mp hℓ).2.2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hjac_split : (∑ idx : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
        (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice
            (embedRegChartVec L hNf Λ_ann (fun i ↦ z (e i))) idx)))))) =
      shellJacSum L hNf z₀ r_in n n (flatHead D n z) +
        ∑ k ∈ Finset.range n, shellJacSum L hNf z₀ r_in n k (flatLayerProj D n k z) := by
    rw [← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)]
    let f_jac : NonTreeLink4D Nc Nf → ℝ := fun w ↦
      Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
        (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ_ann (fun i ↦ z (e i)))
            (nonTreeIndexEquiv Nc Nf w))))))
    change (∑ w : NonTreeLink4D Nc Nf, f_jac w) = _
    have hzero_out : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∉ Λ_ann →
        f_jac w = 0 := fun w hout ↦ by
      dsimp only [f_jac]
      rw [coordBlockSlice_embedRegChartVec_out L hNf Λ_ann (fun i ↦ z (e i)) w hout]
      have h0 : WithLp.toLp 2 (0 : Fin (blockFibreLieDim L) → ℝ) = 0 := rfl
      rw [h0, map_zero, haarExpJacobian_zero,
        max_eq_right (pow_le_one₀ (by norm_num) (by norm_num)), Real.log_one]
    have hfilt_ann : (∑ w : NonTreeLink4D Nc Nf, f_jac w) =
        ∑ w ∈ Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ_ann),
          f_jac w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ_ann
      · simp [hw]
      · simp [hw, hzero_out w hw]
    rw [hfilt_ann]
    have hpw_sh : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ r_in n k)) := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      exact Finset.disjoint_left.mp
        ((concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 hne)
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
    have hset_eq : Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ_ann) =
        (Finset.range (n + 1)).biUnion (fun k ↦ Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ r_in n k)) := by
      ext w
      dsimp only [Λ_ann]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      rw [← (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2]
      simp [annulusOuterShells4D]
    rw [hset_eq, Finset.sum_biUnion hpw_sh, Finset.sum_range_succ, add_comm]
    have hshell_jac : ∀ (k : ℕ) (hk : k ≤ n),
        (∑ w ∈ Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ r_in n k), f_jac w) =
        shellJacSum L hNf z₀ r_in n k (flatLayerProj D n k z) := fun k hk ↦ by
      unfold shellJacSum
      rw [← Equiv.sum_comp (regNonTreeIndexEquiv hNf (annulusBlockShell4D z₀ r_in n k))]
      let eSub : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ r_in n k) ≃
          { w : NonTreeLink4D Nc Nf //
            w ∈ Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦
              fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ r_in n k) } :=
        { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.filter
        (fun w : NonTreeLink4D Nc Nf ↦
          fineBlock4D hNf w.1.1 ∈ annulusBlockShell4D z₀ r_in n k)),
        ← Equiv.sum_comp eSub]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change f_jac u.1 = _
      dsimp only [f_jac]
      have hann_u : fineBlock4D hNf u.1.1.1 ∈ Λ_ann := by
        dsimp only [Λ_ann]
        rw [← (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2]
        simp only [annulusOuterShells4D]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), u.2⟩
      have hout_u : fineBlock4D hNf u.1.1.1 ∈ annulusOuterShells4D z₀ r_in n n :=
        (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2.symm ▸ hann_u
      rw [coordBlockSlice_embedRegChartVec_in L hNf Λ_ann (fun i ↦ z (e i)) u.1 hann_u]
      congr 4; congr 1
      funext r
      rw [coordBlockSlice_annulusCoordPairEquiv, coordBlockSlice_annulusCoordPairEquiv]
      have hkey := outerPairEquiv_reads_flatLayerProj L hNf z₀ r_in n n z k hk
        u.1 u.2 hout_u r
      have hpair : e (annulusCoordPairEquiv4D L hNf Λ_ann (⟨u.1, hann_u⟩, r)) =
          annulusOuterPairToFlatEquiv_cams L hNf z₀ r_in n n (⟨u.1, hout_u⟩, r) := by
        dsimp [e, annulusChartEquivFlatDim]
        rw [(annulusCoordPairEquiv4D L hNf Λ_ann).symm_apply_apply]
        rfl
      rw [← hkey, ← hpair]
    rw [hshell_jac n le_rfl, flatLayerProj_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ hshell_jac k (Finset.mem_range.mp hk).le
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity wilsonAction4D
  change (- (β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U_z p))) -
    Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_z
      (fun ℓ ↦ carrierOnto L (V ℓ))) - _ = _
  rw [hker_log, hp_split, hl_split, hjac_split, hp1_eq, hp2_eq, hp4_eq, hl1_eq, hl2_eq, hl4_eq,
    Finset.sum_congr rfl hp3_eq, Finset.sum_congr rfl hl3_eq,
    flatLayeredDensity_eq_sum_layers]
  dsimp only [annulusExtConst, annulusInnerPot, annulusLayerCoupling, annulusOuterPot,
    V_bg, V_bg₁]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma boxProbExpect_add_const_density {D : ℕ} {a b : ℝ} (hlt : a < b) (c : ℝ)
    {W φ : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hφ : Continuous φ) :
    boxProbExpect D a b (fun z ↦ c + W z) φ = boxProbExpect D a b W φ := by
  unfold boxProbExpect
  have hE : Continuous fun z : Fin D → ℝ ↦ Real.exp (-W z) := Real.continuous_exp.comp hW.neg
  have hnum : (fun z : Fin D → ℝ ↦ φ z * Real.exp (-(c + W z))) =
      fun z ↦ Real.exp (-c) * (φ z * Real.exp (-W z)) := by
    funext z; rw [neg_add, Real.exp_add]; ring
  have hden : (fun z : Fin D → ℝ ↦ Real.exp (-(c + W z))) =
      fun z ↦ Real.exp (-c) * Real.exp (-W z) := by
    funext z; rw [neg_add, Real.exp_add]
  rw [hnum, hden,
    boxIterIntegral_const_mul' (f := fun z ↦ φ z * Real.exp (-W z))
      hlt.le D (Real.exp (-c)) (hφ.mul hE),
    boxIterIntegral_const_mul' hlt.le D (Real.exp (-c)) hE,
    mul_div_mul_left _ _ (Real.exp_pos (-c)).ne']

/-- **`CAMS2` (`boxProbExpect_annulus_eq_flatLayered`).**
    Carries `boxProbExpect` of `regStapledChartNegLogDensity` on
    `concentricBlockAnnulus4D z₀ r_in n`
    directly onto `boxProbExpect` of `J_in (flatHead) + flatLayeredDensity D A B_out n` (cancelling
    `annulusExtConst` identically). -/
theorem boxProbExpect_annulus_eq_flatLayered
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    {r_sf : ℝ} (hr : 0 < r_sf) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (V : Link4D Nc → G)
    {φ : (Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ r_in n)) → ℝ) → ℝ}
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (concentricBlockAnnulus4D z₀ r_in n) a β W_bg_Λ W_out V))
    (hφ : Continuous φ) :
    let Λ_ann := concentricBlockAnnulus4D z₀ r_in n
    let D := annulusShellDim4D L hNf z₀ r_in n
    let e := annulusChartEquivFlatDim L hNf z₀ r_in n
    boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V) φ =
      boxProbExpect (flatDim D n) (-r_sf) r_sf
        (fun z ↦ annulusInnerPot L hNf z₀ r_in n a β W_bg_Λ W_out V (flatHead D n z) +
          flatLayeredDensity D (annulusLayerCoupling L hNf z₀ r_in n a β W_bg_Λ V)
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V) n 0 z)
        (fun z ↦ φ (fun i ↦ z (e i))) := by
  intro Λ_ann D e
  have hlt : -r_sf < r_sf := by linarith
  have hre := (boxProbExpect_reindex hlt.le e.symm hW_c hφ).symm
  dsimp only [Equiv.symm_symm] at hre
  rw [hre]
  have heq : (fun z : Fin (flatDim D n) → ℝ ↦
      regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V (fun i ↦ z (e i))) =
      fun z ↦ annulusExtConst L hNf z₀ r_in n a β W_bg_Λ W_out V +
        (annulusInnerPot L hNf z₀ r_in n a β W_bg_Λ W_out V (flatHead D n z) +
          flatLayeredDensity D (annulusLayerCoupling L hNf z₀ r_in n a β W_bg_Λ V)
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V) n 0 z) := by
    funext z
    rw [regStapledChartNegLogDensity_annulus_eq_flatLayered, add_assoc]
  have hWc_re : Continuous (fun z : Fin (flatDim D n) → ℝ ↦
      regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hW_lay_c : Continuous (fun z : Fin (flatDim D n) → ℝ ↦
      annulusInnerPot L hNf z₀ r_in n a β W_bg_Λ W_out V (flatHead D n z) +
        flatLayeredDensity D (annulusLayerCoupling L hNf z₀ r_in n a β W_bg_Λ V)
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V) n 0 z) := by
    have hsub : (fun z : Fin (flatDim D n) → ℝ ↦
        annulusInnerPot L hNf z₀ r_in n a β W_bg_Λ W_out V (flatHead D n z) +
          flatLayeredDensity D (annulusLayerCoupling L hNf z₀ r_in n a β W_bg_Λ V)
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in n a β W_bg_Λ W_out V) n 0 z) =
        fun z ↦
          regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V (fun i ↦ z (e i)) -
          annulusExtConst L hNf z₀ r_in n a β W_bg_Λ W_out V := by
      funext z
      have hz := congrFun heq z
      linarith
    rw [hsub]
    exact hWc_re.sub continuous_const
  change boxProbExpect (flatDim D n) (-r_sf) r_sf
      (fun z ↦ regStapledChartNegLogDensity L hNf Λ_ann a β W_bg_Λ W_out V (fun i ↦ z (e i)))
      (fun z ↦ φ (fun i ↦ z (e i))) = _
  rw [heq]
  exact boxProbExpect_add_const_density hlt _ hW_lay_c
    (hφ.comp (continuous_pi fun i ↦ continuous_apply (e i)))

/-!
## Section 3 (`CAMS3`): Outer Sub-Annulus Slice Joint `κ`-Convexity & Linearized Exterior Steps
-/

/-- **`CAMS3` (`midConvexOn_append_right_slice`).**
    Restricting any `MidConvexOn (D₁ + D₂) a b W κ` density to a pinned left slice
    `w_in ∈ [a, b]^{D₁}` preserves `MidConvexOn D₂ a b (fun u ↦ W (Fin.append w_in u)) κ`
    with the exact same modulus `κ`. -/
theorem midConvexOn_append_right_slice {D₁ D₂ : ℕ} {a b κ : ℝ}
    {W : (Fin (D₁ + D₂) → ℝ) → ℝ} (hW : MidConvexOn (D₁ + D₂) a b W κ)
    {w_in : Fin D₁ → ℝ} (hw : ∀ i : Fin D₁, w_in i ∈ Set.Icc a b) :
    MidConvexOn D₂ a b (fun u : Fin D₂ → ℝ ↦ W (Fin.append w_in u)) κ := by
  intro u₁ u₂ hu₁ hu₂
  have hz₁ : ∀ j : Fin (D₁ + D₂), Fin.append w_in u₁ j ∈ Set.Icc a b := fun j ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i => simp [hw i]
    | inr i => simp [hu₁ i]
  have hz₂ : ∀ j : Fin (D₁ + D₂), Fin.append w_in u₂ j ∈ Set.Icc a b := fun j ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i => simp [hw i]
    | inr i => simp [hu₂ i]
  have hmid : (fun j : Fin (D₁ + D₂) ↦
      (Fin.append w_in u₁ j + Fin.append w_in u₂ j) / 2) =
      Fin.append w_in (fun i ↦ (u₁ i + u₂ i) / 2) := by
    funext j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i => simp
    | inr i => simp
  have hnorm : (∑ j : Fin (D₁ + D₂), (Fin.append w_in u₁ j - Fin.append w_in u₂ j) ^ 2) =
      ∑ i : Fin D₂, (u₁ i - u₂ i) ^ 2 := by
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin D₁ ⊕ Fin D₂ ≃ Fin (D₁ + D₂)),
      Fintype.sum_sum_type]
    have h0 : (∑ i : Fin D₁,
        (Fin.append w_in u₁ (finSumFinEquiv (Sum.inl i)) -
          Fin.append w_in u₂ (finSumFinEquiv (Sum.inl i))) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp
    have h1 : (∑ i : Fin D₂,
        (Fin.append w_in u₁ (finSumFinEquiv (Sum.inr i)) -
          Fin.append w_in u₂ (finSumFinEquiv (Sum.inr i))) ^ 2) =
        ∑ i : Fin D₂, (u₁ i - u₂ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [h0, h1, zero_add]
  have h := hW (Fin.append w_in u₁) (Fin.append w_in u₂) hz₁ hz₂
  rwa [hmid, hnorm] at h

/-- **`CAMS3` (`midConvexOn_convex_comb`).**
    Any convex combination `(1 - t) W₀ + t W₁` (`t ∈ [0, 1]`) of two `MidConvexOn D a b · κ`
    potentials has `MidConvexOn D a b · κ`. -/
theorem midConvexOn_convex_comb {D : ℕ} {a b κ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {W₀ W₁ : (Fin D → ℝ) → ℝ}
    (h₀ : MidConvexOn D a b W₀ κ) (h₁ : MidConvexOn D a b W₁ κ) :
    MidConvexOn D a b (fun z ↦ (1 - t) * W₀ z + t * W₁ z) κ := by
  intro x y hx hy
  have c₀ := h₀ x y hx hy
  have c₁ := h₁ x y hx hy
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  nlinarith [mul_le_mul_of_nonneg_left c₀ ht1, mul_le_mul_of_nonneg_left c₁ ht0]

/-- **`CAMS3` (`midConvexOn_outerSubAnnulus_slice`).**
    If `J_in (flatHead D n ·) + flatLayeredDensity D A B n t` is jointly `κ`-strongly midpoint
    convex on `[a, b]^{flatDim D n}` (`a ≤ b`), then for every outer level `k < n` and pinned
    layer-`(k + 1)` vector `y ∈ [a, b]^{D (k + 1)}`, the outer sub-annulus density
    `w ↦ A k y (flatHead D k w) + flatLayeredDensity D A B k t w` on `[a, b]^{flatDim D k}` is
    jointly `κ`-strongly midpoint convex with the exact same modulus `κ`. -/
theorem midConvexOn_outerSubAnnulus_slice {D : ℕ → ℕ} {a b κ t : ℝ} (hab : a ≤ b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} :
    ∀ {n : ℕ} {J_top : (Fin (D n) → ℝ) → ℝ},
      MidConvexOn (flatDim D n) a b
        (fun z ↦ J_top (flatHead D n z) + flatLayeredDensity D A B n t z) κ →
      ∀ {k : ℕ}, k < n →
        ∀ {y : Fin (D (k + 1)) → ℝ}, (∀ i, y i ∈ Set.Icc a b) →
          MidConvexOn (flatDim D k) a b
            (fun w ↦ A k y (flatHead D k w) + flatLayeredDensity D A B k t w) κ
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, J_top, hW, k, hk, y, hy => by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · have hsl := midConvexOn_append_right_slice hW hy
        have hconst : ∀ w : Fin (flatDim D k) → ℝ,
            J_top (flatHead D (k + 1) (Fin.append y w)) +
              flatLayeredDensity D A B (k + 1) t (Fin.append y w) =
            J_top y + (A k y (flatHead D k w) + flatLayeredDensity D A B k t w) := fun w ↦ by
          rw [flatHead_succ_append, flatLayeredDensity_succ_append]
        intro u₁ u₂ hu₁ hu₂
        have h1 := hsl u₁ u₂ hu₁ hu₂
        dsimp only at h1
        rw [hconst, hconst, hconst] at h1
        linarith
      · have ha_mem : ∀ i : Fin (D (m + 1)), a ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hab⟩
        have hsl := midConvexOn_append_right_slice hW (w_in := fun _ ↦ a) ha_mem
        have hnext : MidConvexOn (flatDim D m) a b
            (fun w ↦ A m (fun _ ↦ a) (flatHead D m w) + flatLayeredDensity D A B m t w) κ := by
          intro u₁ u₂ hu₁ hu₂
          have h1 := hsl u₁ u₂ hu₁ hu₂
          dsimp only at h1
          simp only [flatHead_succ_append, flatLayeredDensity_succ_append] at h1
          linarith
        exact @midConvexOn_outerSubAnnulus_slice D a b κ t hab A B m
          (fun x_m ↦ A m (fun _ ↦ a) x_m) hnext k hlt y hy

/-- Number of uniform linear steps `⌊lam / √κ⌋₊ + 1` so `(lam / M)^2 / κ ≤ 1`.
-/
def convexStepCount (lam κ : ℝ) : ℕ :=
  Nat.floor (lam / Real.sqrt κ) + 1

/-- **`CAMS3` (`convex_interp_step_sum_le_two_mul_linear`).**
    Subdividing `[0, 1]` into `M = convexStepCount lam κ` steps ensures `(lam / M)^2 / κ ≤ 1`
    at every step and collapses the `M`-step telescopic sum `M * √(exp((lam / M)^2 / κ) - 1)` to
    at most `2 * (lam / √κ)` for all `lam ≥ 0` and `κ > 0` (eliminating `exp(lam^2 / κ)`). -/
theorem convex_interp_step_sum_le_two_mul_linear {lam κ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 < κ) :
    let M := convexStepCount lam κ
    0 < M ∧
    ((lam / (M : ℝ)) ^ 2) / κ ≤ 1 ∧
    (M : ℝ) * Real.sqrt (Real.exp (((lam / (M : ℝ)) ^ 2) / κ) - 1) ≤
      2 * (lam / Real.sqrt κ) := by
  intro M
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlt_M : lam / Real.sqrt κ < (M : ℝ) := by
    dsimp [M, convexStepCount]
    push_cast
    exact Nat.lt_floor_add_one (lam / Real.sqrt κ)
  have hstep_le : (lam / (M : ℝ)) / Real.sqrt κ ≤ 1 := by
    rw [div_le_one hsq_pos, div_le_iff₀ hMR_pos]
    exact (mul_comm (Real.sqrt κ) (M : ℝ)) ▸ ((div_le_iff₀ hsq_pos).mp hlt_M.le)
  have hstep_nn : 0 ≤ (lam / (M : ℝ)) / Real.sqrt κ := by positivity
  set u : ℝ := ((lam / (M : ℝ)) ^ 2) / κ
  have hu_eq : u = ((lam / (M : ℝ)) / Real.sqrt κ) ^ 2 := by
    dsimp [u]
    symm
    rw [div_pow, Real.sq_sqrt hκ.le]
  have hu_le1 : u ≤ 1 := by
    rw [hu_eq]
    nlinarith [hstep_le, hstep_nn]
  have hu_nn : 0 ≤ u := by positivity
  have hexp_le : Real.exp u - 1 ≤ 4 * u := by
    have h1 : 1 - u ≤ Real.exp (-u) := by
      have h := Real.add_one_le_exp (-u)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have he1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le1
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos u]
  have hsqrt_le : Real.sqrt (Real.exp u - 1) ≤ 2 * ((lam / (M : ℝ)) / Real.sqrt κ) := by
    refine (Real.sqrt_le_sqrt hexp_le).trans ?_
    rw [hu_eq, show (4 : ℝ) * ((lam / (M : ℝ)) / Real.sqrt κ) ^ 2 =
      (2 * ((lam / (M : ℝ)) / Real.sqrt κ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  refine ⟨hM_pos, hu_le1, ?_⟩
  calc (M : ℝ) * Real.sqrt (Real.exp u - 1)
      ≤ (M : ℝ) * (2 * ((lam / (M : ℝ)) / Real.sqrt κ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hMR_pos.le
    _ = 2 * (lam / Real.sqrt κ) := by
        field_simp [hMR_pos.ne', hsq_pos.ne']

/-!
## Section 4 (`CAMS4`): Unitary-Telescoping & Log-Integral Mixed Differences and Wilson Shell `ℓ`
-/

private lemma frobNorm_sub_mul_unitary_le {d : ℕ} {A B C D : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (hD : D ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm (A * C - B * D) ≤ frobNorm (A - B) + frobNorm (C - D) := by
  have hid : A * C - B * D = A * (C - D) + (A - B) * D := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hid]
  have h1 := frobNorm_add_le (A * (C - D)) ((A - B) * D)
  rw [frobNorm_unitary_mul_left ⟨A, hA⟩ (C - D),
    frobNorm_unitary_mul_right (A - B) ⟨D, hD⟩] at h1
  linarith

/-- **`CAMS4` (`frobNorm_mixedDiff_unitary_mul_le`).**
    Calculus-free two-factor unitary mixed-difference inequality: if `P` has `(y, x)`-increments and
    mixed increment `(a_P, b_P, m_P)` and `Q` has `(a_Q, b_Q, m_Q)`, then `P * Q` has increments
    `(a_P + a_Q, b_P + b_Q)` and mixed increment `m_P + a_P * b_Q + b_P * a_Q + m_Q`. -/
theorem frobNorm_mixedDiff_unitary_mul_le {d : ℕ}
    {P₀₀ P₁₀ P₀₁ P₁₁ : Matrix.unitaryGroup (Fin d) ℂ}
    {Q₀₀ Q₁₀ Q₀₁ Q₁₁ : Matrix.unitaryGroup (Fin d) ℂ}
    {a_P b_P m_P a_Q b_Q m_Q : ℝ}
    (haP : frobNorm (P₁₀.1 - P₀₀.1) ≤ a_P)
    (haP' : frobNorm (P₁₁.1 - P₀₁.1) ≤ a_P)
    (hbP : frobNorm (P₀₁.1 - P₀₀.1) ≤ b_P)
    (hbP' : frobNorm (P₁₁.1 - P₁₀.1) ≤ b_P)
    (hmP : frobNorm ((P₁₁.1 - P₀₁.1) - (P₁₀.1 - P₀₀.1)) ≤ m_P)
    (haQ : frobNorm (Q₁₀.1 - Q₀₀.1) ≤ a_Q)
    (haQ' : frobNorm (Q₁₁.1 - Q₀₁.1) ≤ a_Q)
    (hbQ : frobNorm (Q₀₁.1 - Q₀₀.1) ≤ b_Q)
    (hbQ' : frobNorm (Q₁₁.1 - Q₁₀.1) ≤ b_Q)
    (hmQ : frobNorm ((Q₁₁.1 - Q₀₁.1) - (Q₁₀.1 - Q₀₀.1)) ≤ m_Q) :
    frobNorm ((P₁₀ * Q₁₀).1 - (P₀₀ * Q₀₀).1) ≤ a_P + a_Q ∧
    frobNorm ((P₁₁ * Q₁₁).1 - (P₀₁ * Q₀₁).1) ≤ a_P + a_Q ∧
    frobNorm ((P₀₁ * Q₀₁).1 - (P₀₀ * Q₀₀).1) ≤ b_P + b_Q ∧
    frobNorm ((P₁₁ * Q₁₁).1 - (P₁₀ * Q₁₀).1) ≤ b_P + b_Q ∧
    frobNorm (((P₁₁ * Q₁₁).1 - (P₀₁ * Q₀₁).1) -
      ((P₁₀ * Q₁₀).1 - (P₀₀ * Q₀₀).1)) ≤
      m_P + a_P * b_Q + b_P * a_Q + m_Q := by
  refine ⟨(frobNorm_sub_mul_unitary_le P₁₀.2 Q₀₀.2).trans (add_le_add haP haQ),
    (frobNorm_sub_mul_unitary_le P₁₁.2 Q₀₁.2).trans (add_le_add haP' haQ'),
    (frobNorm_sub_mul_unitary_le P₀₁.2 Q₀₀.2).trans (add_le_add hbP hbQ),
    (frobNorm_sub_mul_unitary_le P₁₁.2 Q₁₀.2).trans (add_le_add hbP' hbQ'), ?_⟩
  have hid : ((P₁₁.1 * Q₁₁.1 - P₀₁.1 * Q₀₁.1) -
        (P₁₀.1 * Q₁₀.1 - P₀₀.1 * Q₀₀.1)) =
      (((P₁₁.1 - P₀₁.1) - (P₁₀.1 - P₀₀.1)) * Q₁₁.1 +
        (P₁₀.1 - P₀₀.1) * (Q₁₁.1 - Q₁₀.1)) +
      ((P₀₁.1 - P₀₀.1) * (Q₁₁.1 - Q₀₁.1) +
        P₀₀.1 * ((Q₁₁.1 - Q₀₁.1) - (Q₁₀.1 - Q₀₀.1))) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  change frobNorm ((P₁₁.1 * Q₁₁.1 - P₀₁.1 * Q₀₁.1) -
    (P₁₀.1 * Q₁₀.1 - P₀₀.1 * Q₀₀.1)) ≤ _
  rw [hid]
  have h1 := frobNorm_add_le
    (((P₁₁.1 - P₀₁.1) - (P₁₀.1 - P₀₀.1)) * Q₁₁.1 +
      (P₁₀.1 - P₀₀.1) * (Q₁₁.1 - Q₁₀.1))
    ((P₀₁.1 - P₀₀.1) * (Q₁₁.1 - Q₀₁.1) +
      P₀₀.1 * ((Q₁₁.1 - Q₀₁.1) - (Q₁₀.1 - Q₀₀.1)))
  have h2 := frobNorm_add_le
    (((P₁₁.1 - P₀₁.1) - (P₁₀.1 - P₀₀.1)) * Q₁₁.1)
    ((P₁₀.1 - P₀₀.1) * (Q₁₁.1 - Q₁₀.1))
  have h3 := frobNorm_add_le
    ((P₀₁.1 - P₀₀.1) * (Q₁₁.1 - Q₀₁.1))
    (P₀₀.1 * ((Q₁₁.1 - Q₀₁.1) - (Q₁₀.1 - Q₀₀.1)))
  rw [frobNorm_unitary_mul_right _ Q₁₁] at h2
  rw [frobNorm_unitary_mul_left P₀₀ _] at h3
  have hm1 : frobNorm ((P₁₀.1 - P₀₀.1) * (Q₁₁.1 - Q₁₀.1)) ≤ a_P * b_Q :=
    (frobNorm_mul_le _ _).trans (mul_le_mul haP hbQ' (frobNorm_nonneg _)
      ((frobNorm_nonneg _).trans haP))
  have hm2 : frobNorm ((P₀₁.1 - P₀₀.1) * (Q₁₁.1 - Q₀₁.1)) ≤ b_P * a_Q :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hbP haQ' (frobNorm_nonneg _)
      ((frobNorm_nonneg _).trans hbP))
  linarith

/-- **`CAMS4` (`frobNorm_mixedDiff_unitary_prod4_le`).**
    For any `4`-factor unitary product `u 0 * u 1 * u 2 * u 3` (such as a 4D plaquette holonomy)
    where each factor `u r` (`r : Fin 4`) satisfies `m_r ≤ a_r * b_r` (in particular whenever each
    `u r` depends on at most one of `y` or `x`, so `m_r = 0 = a_r * b_r`), the mixed difference is
    bounded by `(∑_{r : Fin 4} a_r) * (∑_{r : Fin 4} b_r)`. -/
theorem frobNorm_mixedDiff_unitary_prod4_le {d : ℕ}
    (u₀₀ u₁₀ u₀₁ u₁₁ : Fin 4 → Matrix.unitaryGroup (Fin d) ℂ)
    (a b : Fin 4 → ℝ)
    (ha : ∀ r, frobNorm ((u₁₀ r).1 - (u₀₀ r).1) ≤ a r ∧
      frobNorm ((u₁₁ r).1 - (u₀₁ r).1) ≤ a r)
    (hb : ∀ r, frobNorm ((u₀₁ r).1 - (u₀₀ r).1) ≤ b r ∧
      frobNorm ((u₁₁ r).1 - (u₁₀ r).1) ≤ b r)
    (hm : ∀ r,
      frobNorm (((u₁₁ r).1 - (u₀₁ r).1) - ((u₁₀ r).1 - (u₀₀ r).1)) ≤ a r * b r) :
    let P := fun w : Fin 4 → Matrix.unitaryGroup (Fin d) ℂ ↦ w 0 * w 1 * w 2 * w 3
    frobNorm (((P u₁₁).1 - (P u₀₁).1) - ((P u₁₀).1 - (P u₀₀).1)) ≤
      (∑ r : Fin 4, a r) * (∑ r : Fin 4, b r) := by
  intro P
  have h01 := frobNorm_mixedDiff_unitary_mul_le
    (ha 0).1 (ha 0).2 (hb 0).1 (hb 0).2 (hm 0)
    (ha 1).1 (ha 1).2 (hb 1).1 (hb 1).2 (hm 1)
  have hm01 : frobNorm (((u₁₁ 0 * u₁₁ 1).1 - (u₀₁ 0 * u₀₁ 1).1) -
        ((u₁₀ 0 * u₁₀ 1).1 - (u₀₀ 0 * u₀₀ 1).1)) ≤
      (a 0 + a 1) * (b 0 + b 1) := by
    linarith [h01.2.2.2.2, show a 0 * b 0 + a 0 * b 1 + b 0 * a 1 + a 1 * b 1 =
      (a 0 + a 1) * (b 0 + b 1) by ring]
  have h012 := frobNorm_mixedDiff_unitary_mul_le
    h01.1 h01.2.1 h01.2.2.1 h01.2.2.2.1 hm01
    (ha 2).1 (ha 2).2 (hb 2).1 (hb 2).2 (hm 2)
  have hm012 : frobNorm (((u₁₁ 0 * u₁₁ 1 * u₁₁ 2).1 -
          (u₀₁ 0 * u₀₁ 1 * u₀₁ 2).1) -
        ((u₁₀ 0 * u₁₀ 1 * u₁₀ 2).1 - (u₀₀ 0 * u₀₀ 1 * u₀₀ 2).1)) ≤
      (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) := by
    linarith [h012.2.2.2.2,
      show (a 0 + a 1) * (b 0 + b 1) + (a 0 + a 1) * b 2 + (b 0 + b 1) * a 2 + a 2 * b 2 =
        (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) by ring]
  have h0123 := frobNorm_mixedDiff_unitary_mul_le
    h012.1 h012.2.1 h012.2.2.1 h012.2.2.2.1 hm012
    (ha 3).1 (ha 3).2 (hb 3).1 (hb 3).2 (hm 3)
  have hsum_a : ∑ r : Fin 4, a r = a 0 + a 1 + a 2 + a 3 := by
    rw [Fin.sum_univ_four]
  have hsum_b : ∑ r : Fin 4, b r = b 0 + b 1 + b 2 + b 3 := by
    rw [Fin.sum_univ_four]
  rw [hsum_a, hsum_b]
  linarith [h0123.2.2.2.2,
    show (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) + (a 0 + a 1 + a 2) * b 3 +
        (b 0 + b 1 + b 2) * a 3 + a 3 * b 3 =
      (a 0 + a 1 + a 2 + a 3) * (b 0 + b 1 + b 2 + b 3) by ring]

private lemma log_ratio_prob_exp_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W₀₀ W₁₀ W₀₁ W₁₁ : Ω → ℝ}
    (h00 : Integrable (fun ω ↦ Real.exp (W₀₀ ω)) μ)
    (h10 : Integrable (fun ω ↦ Real.exp (W₁₀ ω)) μ)
    (h01 : Integrable (fun ω ↦ Real.exp (W₀₁ ω)) μ)
    (h11 : Integrable (fun ω ↦ Real.exp (W₁₁ ω)) μ)
    {A_m B_m M_m : ℝ} (hA_nn : 0 ≤ A_m) (hB_nn : 0 ≤ B_m)
    (hA : ∀ ω, |W₁₀ ω - W₀₀ ω| ≤ A_m)
    (hB : ∀ ω, |W₀₁ ω - W₀₀ ω| ≤ B_m)
    (hM : ∀ ω, |(W₁₁ ω - W₁₀ ω) - (W₀₁ ω - W₀₀ ω)| ≤ M_m) :
    Real.log ((∫ ω, Real.exp (W₁₁ ω) ∂μ) * (∫ ω, Real.exp (W₀₀ ω) ∂μ) /
        ((∫ ω, Real.exp (W₁₀ ω) ∂μ) * (∫ ω, Real.exp (W₀₁ ω) ∂μ))) ≤
      M_m + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) := by
  set Z₀₀ := ∫ ω, Real.exp (W₀₀ ω) ∂μ
  set Z₁₀ := ∫ ω, Real.exp (W₁₀ ω) ∂μ
  set Z₀₁ := ∫ ω, Real.exp (W₀₁ ω) ∂μ
  set Z₁₁ := ∫ ω, Real.exp (W₁₁ ω) ∂μ
  have hZ00 : 0 < Z₀₀ := integral_exp_pos h00
  have hZ10 : 0 < Z₁₀ := integral_exp_pos h10
  have hZ01 : 0 < Z₀₁ := integral_exp_pos h01
  have hZ11 : 0 < Z₁₁ := integral_exp_pos h11
  have hZ10_ge : Real.exp (-A_m) * Z₀₀ ≤ Z₁₀ := by
    rw [← integral_const_mul]
    refine integral_mono (h00.const_mul _) h10 fun ω ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hA ω)).1])
  have hZ10_le : Z₁₀ ≤ Real.exp A_m * Z₀₀ := by
    rw [← integral_const_mul]
    refine integral_mono h10 (h00.const_mul _) fun ω ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hA ω)).2])
  have hZ01_ge : Real.exp (-B_m) * Z₀₀ ≤ Z₀₁ := by
    rw [← integral_const_mul]
    refine integral_mono (h00.const_mul _) h01 fun ω ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hB ω)).1])
  have hZ01_le : Z₀₁ ≤ Real.exp B_m * Z₀₀ := by
    rw [← integral_const_mul]
    refine integral_mono h01 (h00.const_mul _) fun ω ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hB ω)).2])
  have h11_le : Z₁₁ ≤ Real.exp M_m *
      ∫ ω, Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
        Real.exp (W₀₁ ω - W₀₀ ω) ∂μ := by
    have hAB_eq : (fun ω ↦ Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
          Real.exp (W₀₁ ω - W₀₀ ω)) =
        fun ω ↦ Real.exp (W₁₀ ω + W₀₁ ω - W₀₀ ω) := by
      funext ω; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hAB_int : Integrable (fun ω ↦ Real.exp (W₁₀ ω + W₀₁ ω - W₀₀ ω)) μ := by
      refine Integrable.mono' (h00.const_mul (Real.exp (A_m + B_m))) ?_
        (Eventually.of_forall fun ω ↦ ?_)
      · exact (Real.continuous_exp.measurable.comp_aemeasurable
          ((h10.aemeasurable.log.add h01.aemeasurable.log).sub
            h00.aemeasurable.log)).aestronglyMeasurable.congr
          (Eventually.of_forall fun ω ↦ by
            dsimp; simp only [Real.log_exp])
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [(abs_le.mp (hA ω)).2, (abs_le.mp (hB ω)).2])
    rw [hAB_eq, ← integral_const_mul]
    refine integral_mono h11 (hAB_int.const_mul _) fun ω ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hM ω)).2])
  set I_AB := ∫ ω, Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
    Real.exp (W₀₁ ω - W₀₀ ω) ∂μ
  have hcov : I_AB * Z₀₀ - Z₁₀ * Z₀₁ =
      (∫ ω, Real.exp (W₀₀ ω) *
        (Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
        (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁) ∂μ) / Z₀₀ := by
    have hexp1 : ∀ ω,
        Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) = Real.exp (W₁₀ ω) :=
      fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
    have hexp2 : ∀ ω,
        Real.exp (W₀₀ ω) * Real.exp (W₀₁ ω - W₀₀ ω) = Real.exp (W₀₁ ω) :=
      fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
    have hAB_int : Integrable
        (fun ω ↦ Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
          Real.exp (W₀₁ ω - W₀₀ ω)) μ := by
      refine Integrable.mono' (h10.const_mul (Real.exp B_m)) ?_
        (Eventually.of_forall fun ω ↦ ?_)
      · simp_rw [hexp1]
        exact (h10.aestronglyMeasurable.mul
          (Real.continuous_exp.measurable.comp_aemeasurable
            (h01.aemeasurable.log.sub h00.aemeasurable.log)).aestronglyMeasurable).congr
          (Eventually.of_forall fun ω ↦ by dsimp; simp only [Real.log_exp])
      · rw [hexp1, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (abs_le.mp (hB ω)).2) (Real.exp_pos _).le
    have hid : (fun ω ↦ Real.exp (W₀₀ ω) *
        (Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
        (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁)) =
        fun ω ↦ ((Z₀₀ ^ 2) * (Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
            Real.exp (W₀₁ ω - W₀₀ ω)) -
          (Z₀₀ * Z₀₁) * Real.exp (W₁₀ ω)) -
          ((Z₀₀ * Z₁₀) * Real.exp (W₀₁ ω) -
            (Z₁₀ * Z₀₁) * Real.exp (W₀₀ ω)) := by
      funext ω
      have e1 := hexp1 ω
      have e2 := hexp2 ω
      linear_combination -(Z₀₀ * Z₀₁) * e1 - (Z₀₀ * Z₁₀) * e2
    rw [hid,
      integral_sub (f := fun ω ↦ (Z₀₀ ^ 2) *
          (Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
            Real.exp (W₀₁ ω - W₀₀ ω)) -
        (Z₀₀ * Z₀₁) * Real.exp (W₁₀ ω))
        (g := fun ω ↦ (Z₀₀ * Z₁₀) * Real.exp (W₀₁ ω) -
          (Z₁₀ * Z₀₁) * Real.exp (W₀₀ ω))
        ((hAB_int.const_mul _).sub (h10.const_mul _))
        ((h01.const_mul _).sub (h00.const_mul _)),
      integral_sub (f := fun ω ↦ (Z₀₀ ^ 2) *
          (Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
            Real.exp (W₀₁ ω - W₀₀ ω)))
        (g := fun ω ↦ (Z₀₀ * Z₀₁) * Real.exp (W₁₀ ω))
        (hAB_int.const_mul _) (h10.const_mul _),
      integral_sub (f := fun ω ↦ (Z₀₀ * Z₁₀) * Real.exp (W₀₁ ω))
        (g := fun ω ↦ (Z₁₀ * Z₀₁) * Real.exp (W₀₀ ω))
        (h01.const_mul _) (h00.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    change I_AB * Z₀₀ - Z₁₀ * Z₀₁ =
      (((Z₀₀ ^ 2) * I_AB - (Z₀₀ * Z₀₁) * Z₁₀) -
        ((Z₀₀ * Z₁₀) * Z₀₁ - (Z₁₀ * Z₀₁) * Z₀₀)) / Z₀₀
    rw [eq_div_iff hZ00.ne']
    ring
  have hcov_le : I_AB * Z₀₀ - Z₁₀ * Z₀₁ ≤
      (Real.exp A_m - Real.exp (-A_m)) * (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2 := by
    rw [hcov, div_le_iff₀ hZ00]
    have hpt : ∀ ω, Real.exp (W₀₀ ω) *
        (Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
        (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁) ≤
        ((Real.exp A_m - Real.exp (-A_m)) * (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2) *
          Real.exp (W₀₀ ω) := fun ω ↦ by
      have ha1 : Real.exp (-A_m) ≤ Real.exp (W₁₀ ω - W₀₀ ω) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hA ω)).1])
      have ha2 : Real.exp (W₁₀ ω - W₀₀ ω) ≤ Real.exp A_m :=
        Real.exp_le_exp.mpr (abs_le.mp (hA ω)).2
      have hb1 : Real.exp (-B_m) ≤ Real.exp (W₀₁ ω - W₀₀ ω) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hB ω)).1])
      have hb2 : Real.exp (W₀₁ ω - W₀₀ ω) ≤ Real.exp B_m :=
        Real.exp_le_exp.mpr (abs_le.mp (hB ω)).2
      have habsA : |Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀| ≤
          (Real.exp A_m - Real.exp (-A_m)) * Z₀₀ := by
        rw [abs_le]; constructor <;> nlinarith
      have habsB : |Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁| ≤
          (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ := by
        rw [abs_le]; constructor <;> nlinarith
      have hprod := mul_le_mul habsA habsB (abs_nonneg _)
        (mul_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -A_m ≤ A_m)]) hZ00.le)
      rw [← abs_mul] at hprod
      have hle_abs := (le_abs_self _).trans hprod
      have hm := mul_le_mul_of_nonneg_left hle_abs (Real.exp_pos (W₀₀ ω)).le
      linarith [show Real.exp (W₀₀ ω) *
          ((Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
            (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁)) =
        Real.exp (W₀₀ ω) * (Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
          (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁) by ring,
        show Real.exp (W₀₀ ω) *
          (((Real.exp A_m - Real.exp (-A_m)) * Z₀₀) *
            ((Real.exp B_m - Real.exp (-B_m)) * Z₀₀)) =
        ((Real.exp A_m - Real.exp (-A_m)) * (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2) *
          Real.exp (W₀₀ ω) by ring]
    have hlhs_int : Integrable (fun ω ↦ Real.exp (W₀₀ ω) *
        (Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
        (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁)) μ := by
      have hexp1 : ∀ ω,
          Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) = Real.exp (W₁₀ ω) :=
        fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
      have hexp2 : ∀ ω,
          Real.exp (W₀₀ ω) * Real.exp (W₀₁ ω - W₀₀ ω) = Real.exp (W₀₁ ω) :=
        fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
      have hAB_int : Integrable
          (fun ω ↦ Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
          Real.exp (W₀₁ ω - W₀₀ ω)) μ := by
        refine Integrable.mono' (h10.const_mul (Real.exp B_m)) ?_
          (Eventually.of_forall fun ω ↦ ?_)
        · simp_rw [hexp1]
          exact (h10.aestronglyMeasurable.mul
            (Real.continuous_exp.measurable.comp_aemeasurable
              (h01.aemeasurable.log.sub h00.aemeasurable.log)).aestronglyMeasurable).congr
            (Eventually.of_forall fun ω ↦ by dsimp; simp only [Real.log_exp])
        · rw [hexp1, Real.norm_of_nonneg (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (abs_le.mp (hB ω)).2) (Real.exp_pos _).le
      have hid : (fun ω ↦ Real.exp (W₀₀ ω) *
          (Real.exp (W₁₀ ω - W₀₀ ω) * Z₀₀ - Z₁₀) *
          (Real.exp (W₀₁ ω - W₀₀ ω) * Z₀₀ - Z₀₁)) =
          fun ω ↦ ((Z₀₀ ^ 2) * (Real.exp (W₀₀ ω) * Real.exp (W₁₀ ω - W₀₀ ω) *
              Real.exp (W₀₁ ω - W₀₀ ω)) -
            (Z₀₀ * Z₀₁) * Real.exp (W₁₀ ω)) -
            ((Z₀₀ * Z₁₀) * Real.exp (W₀₁ ω) -
            (Z₁₀ * Z₀₁) * Real.exp (W₀₀ ω)) := by
        funext ω
        linear_combination -(Z₀₀ * Z₀₁) * (hexp1 ω) - (Z₀₀ * Z₁₀) * (hexp2 ω)
      rw [hid]
      exact ((hAB_int.const_mul _).sub (h10.const_mul _)).sub
        ((h01.const_mul _).sub (h00.const_mul _))
    refine (integral_mono hlhs_int (h00.const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul]
  have hden_ge : Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 ≤ Z₁₀ * Z₀₁ := by
    have hp := mul_le_mul hZ10_ge hZ01_ge (by positivity) hZ10.le
    linarith [show (Real.exp (-A_m) * Z₀₀) * (Real.exp (-B_m) * Z₀₀) =
      Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 by ring]
  have hrat_AB : I_AB * Z₀₀ / (Z₁₀ * Z₀₁) ≤
      1 + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) := by
    rw [div_le_iff₀ (mul_pos hZ10 hZ01)]
    have hfac : (Real.exp A_m - Real.exp (-A_m)) * (Real.exp B_m - Real.exp (-B_m)) =
        Real.exp (-A_m) * Real.exp (-B_m) *
          ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) := by
      have eA : Real.exp (-A_m) * (Real.exp (2 * A_m) - 1) =
          Real.exp A_m - Real.exp (-A_m) := by
        rw [mul_sub, ← Real.exp_add, mul_one]; congr 1; congr 1; ring
      have eB : Real.exp (-B_m) * (Real.exp (2 * B_m) - 1) =
          Real.exp B_m - Real.exp (-B_m) := by
        rw [mul_sub, ← Real.exp_add, mul_one]; congr 1; congr 1; ring
      linear_combination -(Real.exp B_m - Real.exp (-B_m)) * eA -
        Real.exp (-A_m) * (Real.exp (2 * A_m) - 1) * eB
    have hnn2 : 0 ≤ (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) :=
      mul_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * A_m)])
        (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * B_m)])
    have hstep := mul_le_mul_of_nonneg_right hden_ge hnn2
    have hcov_fac : I_AB * Z₀₀ - Z₁₀ * Z₀₁ ≤
        Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 *
          ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) := by
      rw [hfac] at hcov_le
      linarith [show Real.exp (-A_m) * Real.exp (-B_m) *
          ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) * Z₀₀ ^ 2 =
        Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 *
          ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) by ring]
    linarith
  have hrat_full : Z₁₁ * Z₀₀ / (Z₁₀ * Z₀₁) ≤
      Real.exp M_m * (1 + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) := by
    have h1 : Z₁₁ * Z₀₀ / (Z₁₀ * Z₀₁) ≤
        Real.exp M_m * (I_AB * Z₀₀ / (Z₁₀ * Z₀₁)) := by
      rw [div_le_iff₀ (mul_pos hZ10 hZ01)]
      have hm := mul_le_mul_of_nonneg_right h11_le hZ00.le
      have heq : Real.exp M_m * (I_AB * Z₀₀ / (Z₁₀ * Z₀₁)) * (Z₁₀ * Z₀₁) =
          (Real.exp M_m * I_AB) * Z₀₀ := by
        field_simp [(mul_pos hZ10 hZ01).ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hrat_AB (Real.exp_pos M_m).le)
  have hnn2 : 0 ≤ (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) :=
    mul_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * A_m)])
      (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * B_m)])
  have hlog := Real.log_le_log (div_pos (mul_pos hZ11 hZ00) (mul_pos hZ10 hZ01)) hrat_full
  rw [Real.log_mul (Real.exp_pos M_m).ne' (by positivity), Real.log_exp] at hlog
  have hlog1 : Real.log (1 + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) ≤
      (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) := by
    have h := Real.add_one_le_exp ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1))
    have hl := Real.log_le_log (by positivity) h
    rwa [Real.log_exp, add_comm] at hl
  linarith

/-- **`CAMS4` (`abs_mixedDiff_log_probIntegral_exp_le`).**
    Calculus-free probability-space log-exponential mixed-difference bound: for any four integrable
    potentials `W₀₀, W₁₀, W₀₁, W₁₁` with
    `|W₁₀ - W₀₀|, |W₁₁ - W₀₁| ≤ A_m ≤ R_A`,
    `|W₀₁ - W₀₀|, |W₁₁ - W₁₀| ≤ B_m ≤ R_B`, and
    `|(W₁₁ - W₁₀) - (W₀₁ - W₀₀)| ≤ M_m`,
    `|(log ∫ exp W₁₁ - log ∫ exp W₁₀) - (log ∫ exp W₀₁ - log ∫ exp W₀₀)| ≤
      M_m + 4 * exp(2 * (R_A + R_B)) * A_m * B_m`. -/
theorem abs_mixedDiff_log_probIntegral_exp_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W₀₀ W₁₀ W₀₁ W₁₁ : Ω → ℝ}
    (h00 : Integrable (fun ω ↦ Real.exp (W₀₀ ω)) μ)
    (h10 : Integrable (fun ω ↦ Real.exp (W₁₀ ω)) μ)
    (h01 : Integrable (fun ω ↦ Real.exp (W₀₁ ω)) μ)
    (h11 : Integrable (fun ω ↦ Real.exp (W₁₁ ω)) μ)
    {A_m B_m M_m R_A R_B : ℝ}
    (hA_nn : 0 ≤ A_m) (hB_nn : 0 ≤ B_m) (hRA : A_m ≤ R_A) (hRB : B_m ≤ R_B)
    (hA : ∀ ω, |W₁₀ ω - W₀₀ ω| ≤ A_m ∧ |W₁₁ ω - W₀₁ ω| ≤ A_m)
    (hB : ∀ ω, |W₀₁ ω - W₀₀ ω| ≤ B_m ∧ |W₁₁ ω - W₁₀ ω| ≤ B_m)
    (hM : ∀ ω, |(W₁₁ ω - W₁₀ ω) - (W₀₁ ω - W₀₀ ω)| ≤ M_m) :
    |((Real.log (∫ ω, Real.exp (W₁₁ ω) ∂μ) -
          Real.log (∫ ω, Real.exp (W₁₀ ω) ∂μ)) -
        (Real.log (∫ ω, Real.exp (W₀₁ ω) ∂μ) -
          Real.log (∫ ω, Real.exp (W₀₀ ω) ∂μ)))| ≤
      M_m + 4 * Real.exp (2 * (R_A + R_B)) * A_m * B_m := by
  have hZ00 : 0 < ∫ ω, Real.exp (W₀₀ ω) ∂μ := integral_exp_pos h00
  have hZ10 : 0 < ∫ ω, Real.exp (W₁₀ ω) ∂μ := integral_exp_pos h10
  have hZ01 : 0 < ∫ ω, Real.exp (W₀₁ ω) ∂μ := integral_exp_pos h01
  have hZ11 : 0 < ∫ ω, Real.exp (W₁₁ ω) ∂μ := integral_exp_pos h11
  have hlog_fwd :
      (Real.log (∫ ω, Real.exp (W₁₁ ω) ∂μ) -
          Real.log (∫ ω, Real.exp (W₁₀ ω) ∂μ)) -
        (Real.log (∫ ω, Real.exp (W₀₁ ω) ∂μ) -
          Real.log (∫ ω, Real.exp (W₀₀ ω) ∂μ)) =
      Real.log ((∫ ω, Real.exp (W₁₁ ω) ∂μ) * (∫ ω, Real.exp (W₀₀ ω) ∂μ) /
        ((∫ ω, Real.exp (W₁₀ ω) ∂μ) * (∫ ω, Real.exp (W₀₁ ω) ∂μ))) := by
    rw [Real.log_div (mul_pos hZ11 hZ00).ne' (mul_pos hZ10 hZ01).ne',
      Real.log_mul hZ11.ne' hZ00.ne', Real.log_mul hZ10.ne' hZ01.ne']
    ring
  have hlog_rev :
      -((Real.log (∫ ω, Real.exp (W₁₁ ω) ∂μ) -
            Real.log (∫ ω, Real.exp (W₁₀ ω) ∂μ)) -
          (Real.log (∫ ω, Real.exp (W₀₁ ω) ∂μ) -
            Real.log (∫ ω, Real.exp (W₀₀ ω) ∂μ))) =
      Real.log ((∫ ω, Real.exp (W₀₁ ω) ∂μ) * (∫ ω, Real.exp (W₁₀ ω) ∂μ) /
        ((∫ ω, Real.exp (W₁₁ ω) ∂μ) * (∫ ω, Real.exp (W₀₀ ω) ∂μ))) := by
    rw [Real.log_div (mul_pos hZ01 hZ10).ne' (mul_pos hZ11 hZ00).ne',
      Real.log_mul hZ01.ne' hZ10.ne', Real.log_mul hZ11.ne' hZ00.ne']
    ring
  have hup1 := log_ratio_prob_exp_le μ h00 h10 h01 h11 hA_nn hB_nn
    (fun ω ↦ (hA ω).1) (fun ω ↦ (hB ω).1) hM
  have hup2 := log_ratio_prob_exp_le μ h10 h00 h11 h01 hA_nn hB_nn
    (fun ω ↦ by rw [abs_sub_comm]; exact (hA ω).1)
    (fun ω ↦ (hB ω).2)
    (fun ω ↦ by
      have heq : (W₀₁ ω - W₀₀ ω) - (W₁₁ ω - W₁₀ ω) =
          -((W₁₁ ω - W₁₀ ω) - (W₀₁ ω - W₀₀ ω)) := by
        ring
      rw [heq, abs_neg]; exact hM ω)
  have hexpA : Real.exp (2 * A_m) - 1 ≤ 2 * Real.exp (2 * R_A) * A_m := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * A_m)))
      (Real.exp_pos (2 * A_m)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have h2 : Real.exp (2 * A_m) ≤ Real.exp (2 * R_A) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hexpB : Real.exp (2 * B_m) - 1 ≤ 2 * Real.exp (2 * R_B) * B_m := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * B_m)))
      (Real.exp_pos (2 * B_m)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have h2 : Real.exp (2 * B_m) ≤ Real.exp (2 * R_B) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hprod_le : (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) ≤
      4 * Real.exp (2 * (R_A + R_B)) * A_m * B_m := by
    have hnnA : 0 ≤ Real.exp (2 * A_m) - 1 := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * A_m)]
    have hnnB : 0 ≤ Real.exp (2 * B_m) - 1 := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * B_m)]
    have hm := mul_le_mul hexpA hexpB hnnB (by positivity)
    have hrew : (2 * Real.exp (2 * R_A) * A_m) * (2 * Real.exp (2 * R_B) * B_m) =
        4 * Real.exp (2 * (R_A + R_B)) * A_m * B_m := by
      have he : Real.exp (2 * R_A) * Real.exp (2 * R_B) = Real.exp (2 * (R_A + R_B)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination 4 * A_m * B_m * he
    linarith
  rw [mul_comm (∫ ω, Real.exp (W₀₀ ω) ∂μ) (∫ ω, Real.exp (W₁₁ ω) ∂μ)] at hup2
  rw [abs_le]
  constructor
  · linarith [hlog_rev, hup2, hprod_le]
  · linarith [hlog_fwd, hup1, hprod_le]

/-- Wilson-plaquette part of `annulusLayerCoupling` between consecutive shells `(k + 1, k)`. -/
def annulusLayerWilsonPart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    (k : ℕ)
    (y : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (x : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) : ℝ :=
  let V_bg₁ := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))
  let U_yx := blockFibreGroupField L Nc Nf V_bg₁
    (embedTwoShellVec L hNf z₀ r_in n k y x)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
    matrixPlaq L (plaquetteHolonomy4D U_yx p))

private def plaqBoundaryLink {Nf : Fin 4 → ℕ} (p : Plaquette4D Nf) : Fin 4 → Link4D Nf
  | 0 => (p.1, p.2.1.1)
  | 1 => (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  | 2 => (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  | 3 => (p.1, p.2.1.2)

private lemma card_plaquettes_containing_link_le_six
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (e₀ : Link4D Nf) :
    (Finset.univ.filter (fun pr : Plaquette4D Nf × Fin 4 ↦
      plaqBoundaryLink pr.1 pr.2 = e₀)).card ≤ 6 := by
  let enc : { pr : Plaquette4D Nf × Fin 4 // plaqBoundaryLink pr.1 pr.2 = e₀ } →
      Bool × { ν : Fin 4 // ν ≠ e₀.2 } := fun ⟨⟨p, r⟩, hpr⟩ ↦
    match r, hpr with
    | 0, h0 =>
        have hlt : e₀.2 < p.2.1.2 := by
          have hm : p.2.1.1 = e₀.2 := congrArg Prod.snd h0
          rw [← hm]; exact p.2.2
        (false, ⟨p.2.1.2, (ne_of_lt hlt).symm⟩)
    | 1, h1 =>
        have hlt : p.2.1.1 < e₀.2 := by
          have hm : p.2.1.2 = e₀.2 := congrArg Prod.snd h1
          rw [← hm]; exact p.2.2
        (true, ⟨p.2.1.1, ne_of_lt hlt⟩)
    | 2, h2 =>
        have hlt : e₀.2 < p.2.1.2 := by
          have hm : p.2.1.1 = e₀.2 := congrArg Prod.snd h2
          rw [← hm]; exact p.2.2
        (true, ⟨p.2.1.2, (ne_of_lt hlt).symm⟩)
    | 3, h3 =>
        have hlt : p.2.1.1 < e₀.2 := by
          have hm : p.2.1.2 = e₀.2 := congrArg Prod.snd h3
          rw [← hm]; exact p.2.2
        (false, ⟨p.2.1.1, ne_of_lt hlt⟩)
  have shift_inj : ∀ (ν : Fin 4),
      Function.Injective (fun x : Site4D Nf ↦ shiftSite4D x ν) := by
    intro ν x₁ x₂ heq
    funext ρ
    by_cases hρ : ρ = ν
    · subst hρ
      have h := congrFun heq ρ
      simp only [shiftSite4D, Function.update_self] at h
      exact add_right_cancel h
    · have h := congrFun heq ρ
      simpa [shiftSite4D, hρ] using h
  have hinj : Function.Injective enc := by
    rintro ⟨⟨⟨x₁, ⟨⟨μ₁, ν₁⟩, hlt₁⟩⟩, r₁⟩, h₁⟩
      ⟨⟨⟨x₂, ⟨⟨μ₂, ν₂⟩, hlt₂⟩⟩, r₂⟩, h₂⟩ henc
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp [enc, plaqBoundaryLink] at h₁ h₂ henc
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have hν' : ν₁ = ν₂ := Subtype.ext_iff.mp hν
      have hx : x₁ = x₂ := (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
      have hμ : μ₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      subst hx hμ hν'; rfl
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : ν₁ = μ₂ := Subtype.ext_iff.mp hν
      have h2 : μ₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h1 ▸ hlt₁) (h2 ▸ hlt₂)) (lt_irrefl _)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hμ⟩ := Prod.mk.inj henc
      have hμ' : μ₁ = μ₂ := Subtype.ext_iff.mp hμ
      have hν' : ν₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      subst hμ' hν'
      have hx : x₁ = x₂ :=
        shift_inj μ₁ ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm)
      subst hx; rfl
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : μ₁ = ν₂ := Subtype.ext_iff.mp hν
      have h2 : ν₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h2 ▸ hlt₁) (h1 ▸ hlt₂)) (lt_irrefl _)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : ν₁ = μ₂ := Subtype.ext_iff.mp hν
      have h2 : μ₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h1 ▸ hlt₁) (h2 ▸ hlt₂)) (lt_irrefl _)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have hν' : ν₁ = ν₂ := Subtype.ext_iff.mp hν
      have hμ' : μ₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      subst hμ' hν'
      have hx : x₁ = x₂ :=
        shift_inj ν₁ ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm)
      subst hx; rfl
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : μ₁ = ν₂ := Subtype.ext_iff.mp hν
      have h2 : ν₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h2 ▸ hlt₁) (h1 ▸ hlt₂)) (lt_irrefl _)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hμ⟩ := Prod.mk.inj henc
      have hμ' : μ₁ = μ₂ := Subtype.ext_iff.mp hμ
      have hν' : ν₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      have hx : x₁ = x₂ := (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
      subst hx hμ' hν'; rfl
  have hcard_cod : Fintype.card (Bool × { ν : Fin 4 // ν ≠ e₀.2 }) = 6 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have hc : ∀ α₀ : Fin 4, Fintype.card { ν : Fin 4 // ν ≠ α₀ } = 3 :=
      fun α₀ ↦ by fin_cases α₀ <;> decide
    rw [hc e₀.2]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_le_of_injective enc hinj).trans (le_of_eq hcard_cod)

private lemma abs_re_trace_le_sqrt_mul_frobNorm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace A).re| ≤ Real.sqrt (d : ℝ) * frobNorm A := by
  have hfrob : (Matrix.trace A).re = frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A := by
    unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hfrob]
  have hcs : |frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm A := by
    by_cases h10 : (1 : Matrix (Fin d) (Fin d) ℂ) = 0
    · rw [h10]; simp
    · have hp : 0 < frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := frobNorm_pos_iff.mpr h10
      let t : ℝ := frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A /
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2
      have hnn : 0 ≤ frobInner (A - t • (1 : Matrix (Fin d) (Fin d) ℂ))
          (A - t • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
        rw [frobInner_self_eq_frobNorm_sq]; positivity
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
        frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
        frobInner_symm A 1, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq] at hnn
      have hsimp : frobNorm A ^ 2 - t * frobInner 1 A -
            (t * frobInner 1 A - t * (t * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2)) =
          frobNorm A ^ 2 - (frobInner 1 A) ^ 2 /
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 := by
        dsimp [t]; field_simp [hp.ne']; ring
      rw [hsimp] at hnn
      have hmul := mul_nonneg hnn (sq_nonneg (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)))
      have hdiv : (frobNorm A ^ 2 - (frobInner 1 A) ^ 2 /
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2) *
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 =
          (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm A) ^ 2 - (frobInner 1 A) ^ 2 := by
        field_simp [hp.ne']
      have hsq : |frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A| ^ 2 ≤
          (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm A) ^ 2 := by
        rw [sq_abs]; linarith only [hmul, hdiv]
      nlinarith only [hsq, abs_nonneg (frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A),
        mul_nonneg (frobNorm_nonneg (1 : Matrix (Fin d) (Fin d) ℂ)) (frobNorm_nonneg A)]
  have h1 : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt (d : ℝ) := by
    have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
      rw [← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      exact Complex.natCast_re d
    rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
  rwa [h1] at hcs

private lemma finset_sum_mul_le_sqrt_mul_sqrt {α : Type*} (S : Finset α)
    (f g : α → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i) :
    (∑ i ∈ S, f i * g i) ≤
      Real.sqrt (∑ i ∈ S, (f i) ^ 2) * Real.sqrt (∑ i ∈ S, (g i) ^ 2) := by
  set SF := Real.sqrt (∑ i ∈ S, (f i) ^ 2)
  set SG := Real.sqrt (∑ i ∈ S, (g i) ^ 2)
  by_cases hF0 : (∑ i ∈ S, (f i) ^ 2) = 0
  · have hall0 : ∀ i ∈ S, f i = 0 := fun i hi ↦ by
      have hle : (f i) ^ 2 ≤ ∑ j ∈ S, (f j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) hi
      rw [hF0] at hle
      nlinarith [sq_nonneg (f i)]
    have hsum0 : (∑ i ∈ S, f i * g i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_mul]
    rw [hsum0]
    positivity
  · by_cases hG0 : (∑ i ∈ S, (g i) ^ 2) = 0
    · have hall0 : ∀ i ∈ S, g i = 0 := fun i hi ↦ by
        have hle : (g i) ^ 2 ≤ ∑ j ∈ S, (g j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) hi
        rw [hG0] at hle
        nlinarith [sq_nonneg (g i)]
      have hsum0 : (∑ i ∈ S, f i * g i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, mul_zero]
      rw [hsum0]
      positivity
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
      rw [Real.sq_sqrt hFp.le, Real.sq_sqrt hGp.le, div_self hFp.ne', div_self hGp.ne'] at hsum
      have hrew : (∑ i ∈ S, (f i / SF) * (g i / SG)) =
          (∑ i ∈ S, f i * g i) / (SF * SG) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hSFp.ne', hSGp.ne']
      rw [hrew] at hsum
      have hle1 : (∑ i ∈ S, f i * g i) / (SF * SG) ≤ 1 := by
        let _ := hf; let _ := hg; linarith
      rwa [div_le_one (mul_pos hSFp hSGp)] at hle1

/-- **`CAMS4` (`annulusLayerWilsonPart_crossLip_le`).**
    Radius-free, shell-area-free, volume-free cross-Lipschitz bound on `annulusLayerWilsonPart`:
    whenever `√(blockFibreLieDim L) * r_sf ≤ 1 / 10` and `0 ≤ β`, for every `k < n` and all
    `y, y' ∈ [-r_sf, r_sf]^{D (k + 1)}` and `x, x' ∈ [-r_sf, r_sf]^{D k}`:
    `|(A_W y' x - A_W y x) - (A_W y' x' - A_W y x')| ≤
      (54 * √(L.repDim) * β) * √(∑_j (y' j - y j)^2) * √(∑_i (x i - x' i)^2)`. -/
theorem annulusLayerWilsonPart_crossLip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    {β r_sf : ℝ} (hβ : 0 ≤ β)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G)
    {k : ℕ} (hk : k < n)
    (y y' : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (x x' : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) :
    let A_W := annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_Λ k
    |(A_W y' x - A_W y x) - (A_W y' x' - A_W y x')| ≤
      (54 * Real.sqrt (L.repDim : ℝ) * β) *
        Real.sqrt (∑ j, (y' j - y j) ^ 2) *
        Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
  intro A_W
  by_cases hDy : annulusShellDim4D L hNf z₀ r_in n (k + 1) = 0
  · have hy_eq : y' = y := funext fun j ↦ Fin.elim0 (hDy ▸ j)
    rw [hy_eq, sub_self, sub_self, sub_self, abs_zero]
    positivity
  · by_cases hDx : annulusShellDim4D L hNf z₀ r_in n k = 0
    · have hx_eq : x' = x := funext fun i ↦ Fin.elim0 (hDx ▸ i)
      rw [hx_eq, sub_self, abs_zero]
      positivity
    · have hrsf_nn : 0 ≤ r_sf := by
        have h0 := hy ⟨0, Nat.pos_of_ne_zero hDy⟩
        linarith [h0.1, h0.2]
      set H := carrierRange L
      set hCl := isClosed_carrierRange L
      set S_k1 := annulusBlockShell4D z₀ r_in n (k + 1)
      set S_k0 := annulusBlockShell4D z₀ r_in n k
      set V_bg₁ := nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_Λ (fun _ ↦ 1))
      let U_fn := fun (yv : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ)
          (xv : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ) ↦
        blockFibreGroupField L Nc Nf V_bg₁ (embedTwoShellVec L hNf z₀ r_in n k yv xv)
      let δy : Link4D Nf → ℝ := fun e ↦
        if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
          if hs : fineBlock4D hNf e.1 ∈ S_k1 then
            (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice y'
                (regNonTreeIndexEquiv hNf S_k1 ⟨⟨e, he⟩, hs⟩)) -
              WithLp.toLp 2 (coordBlockSlice y
                (regNonTreeIndexEquiv hNf S_k1 ⟨⟨e, he⟩, hs⟩))‖
          else 0
        else 0
      let δx : Link4D Nf → ℝ := fun e ↦
        if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
          if hs : fineBlock4D hNf e.1 ∈ S_k0 then
            (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice x'
                (regNonTreeIndexEquiv hNf S_k0 ⟨⟨e, he⟩, hs⟩)) -
              WithLp.toLp 2 (coordBlockSlice x
                (regNonTreeIndexEquiv hNf S_k0 ⟨⟨e, he⟩, hs⟩))‖
          else 0
        else 0
      have hδy_nn : ∀ e, 0 ≤ δy e := fun e ↦ by
        dsimp only [δy]; split_ifs <;> positivity
      have hδx_nn : ∀ e, 0 ≤ δx e := fun e ↦ by
        dsimp only [δx]; split_ifs <;> positivity
      have hslice_tenth : ∀ {Λ_s : Finset (Site4D Nc)}
          {v : Fin (regBlockFibreDim L hNf Λ_s) → ℝ}
          (hv : ∀ j, v j ∈ Set.Icc (-r_sf) r_sf)
          (idx : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ_s))),
          ‖WithLp.toLp 2 (coordBlockSlice v idx)‖ ≤ 1 / 10 := fun {Λ_s} {v} hv idx ↦ by
        have hsq : ‖WithLp.toLp 2 (coordBlockSlice v idx)‖ ^ 2 ≤
            (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hle : ∀ r : Fin (blockFibreLieDim L),
              ‖coordBlockSlice v idx r‖ ^ 2 ≤ r_sf ^ 2 :=
            fun r ↦ by
              rw [Real.norm_eq_abs, sq_abs]
              have hr := hv ((annulusCoordPairEquiv4D L hNf Λ_s)
                ((regNonTreeIndexEquiv hNf Λ_s).symm idx, r))
              have hu₀ :
                  regNonTreeIndexEquiv hNf Λ_s
                    ((regNonTreeIndexEquiv hNf Λ_s).symm idx) = idx :=
                (regNonTreeIndexEquiv hNf Λ_s).apply_symm_apply idx
              have heq : coordBlockSlice v idx r =
                  v ((annulusCoordPairEquiv4D L hNf Λ_s)
                    ((regNonTreeIndexEquiv hNf Λ_s).symm idx, r)) := by
                conv_lhs => rw [← hu₀]
                exact coordBlockSlice_annulusCoordPairEquiv L hNf Λ_s v _ r
              rw [heq]
              nlinarith [hr.1, hr.2, hrsf_nn]
          refine (Finset.sum_le_sum fun r _ ↦ hle r).trans ?_
          simp [Finset.sum_const, nsmul_eq_mul]
        have hnn : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := by positivity
        have habs := sq_le_sq.mp hsq
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnn] at habs
        exact habs.trans hr_sf
      have hdisj_k : Disjoint S_k1 S_k0 :=
        (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 (Nat.succ_ne_self k)
      have hlink_step : ∀ (e : Link4D Nf),
          fineBlock4D hNf e.1 ∈ S_k1 ∨ fineBlock4D hNf e.1 ∈ S_k0 →
          (∀ x₀ : Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ,
            frobNorm (((U_fn y' x₀ e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              ((U_fn y x₀ e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ≤ δy e) ∧
          (∀ y₀ : Fin (annulusShellDim4D L hNf z₀ r_in n (k + 1)) → ℝ,
            frobNorm (((U_fn y₀ x' e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              ((U_fn y₀ x e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ≤ δx e) ∧
          frobNorm ((((U_fn y' x' e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              ((U_fn y x' e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) -
            (((U_fn y' x e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              ((U_fn y x e).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))) ≤
            δy e * δx e := by
        intro e hmem
        have hmul_bg : ∀ g₁ g₂ : H,
            frobNorm (((V_bg₁ e * g₁).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              ((V_bg₁ e * g₂).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) =
            frobNorm ((g₁.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              (g₂.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) := fun g₁ g₂ ↦ by
          have hm : ((V_bg₁ e * g₁).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
              ((V_bg₁ e * g₂).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
              (V_bg₁ e).1.1 * ((g₁.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - g₂.1) := by
            simp [Matrix.mul_sub]
          rw [hm, frobNorm_unitary_mul_left (V_bg₁ e).1]
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rcases hmem with hs1 | hs0
          · have hnot0 : fineBlock4D hNf e.1 ∉ S_k0 := Finset.disjoint_left.mp hdisj_k hs1
            have heq_s : ∀ yv xv, U_fn yv xv e =
                V_bg₁ e * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice yv
                  (regNonTreeIndexEquiv hNf S_k1 ⟨⟨e, he⟩, hs1⟩))) := fun yv xv ↦ by
              dsimp only [U_fn]
              rw [(singleShell_eq_twoShell_on_pair L hNf z₀ r_in n k V_bg₁ yv xv e).1 hs1]
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
                embedSingleShellVec
              rw [dite_eq_left he,
                coordBlockSlice_embedRegChartVec_in L hNf S_k1 yv ⟨e, he⟩ hs1]
            refine ⟨fun x₀ ↦ ?_, fun y₀ ↦ ?_, ?_⟩
            · rw [heq_s y' x₀, heq_s y x₀, hmul_bg]
              dsimp only [δy]; rw [dite_eq_left he, dite_eq_left hs1]
              exact (expEucl_biLipschitz_tenth H hCl (hslice_tenth hy' _) (hslice_tenth hy _)).2
            · rw [heq_s y₀ x', heq_s y₀ x, sub_self, frobNorm_zero]
              exact hδx_nn e
            · rw [heq_s y' x', heq_s y x', heq_s y' x, heq_s y x, sub_self, frobNorm_zero]
              exact mul_nonneg (hδy_nn e) (hδx_nn e)
          · have hnot1 : fineBlock4D hNf e.1 ∉ S_k1 := Finset.disjoint_right.mp hdisj_k hs0
            have heq_s : ∀ yv xv, U_fn yv xv e =
                V_bg₁ e * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice xv
                  (regNonTreeIndexEquiv hNf S_k0 ⟨⟨e, he⟩, hs0⟩))) := fun yv xv ↦ by
              dsimp only [U_fn]
              rw [(singleShell_eq_twoShell_on_pair L hNf z₀ r_in n k V_bg₁ yv xv e).2 hs0]
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
                embedSingleShellVec
              rw [dite_eq_left he,
                coordBlockSlice_embedRegChartVec_in L hNf S_k0 xv ⟨e, he⟩ hs0]
            refine ⟨fun x₀ ↦ ?_, fun y₀ ↦ ?_, ?_⟩
            · rw [heq_s y' x₀, heq_s y x₀, sub_self, frobNorm_zero]
              exact hδy_nn e
            · rw [heq_s y₀ x', heq_s y₀ x, hmul_bg]
              dsimp only [δx]; rw [dite_eq_left he, dite_eq_left hs0]
              exact (expEucl_biLipschitz_tenth H hCl (hslice_tenth hx' _) (hslice_tenth hx _)).2
            · simp only [heq_s, sub_self, frobNorm_zero]
              exact mul_nonneg (hδy_nn e) (hδx_nn e)
        · have heq_t : ∀ yv xv, U_fn yv xv e = V_bg₁ e := fun yv xv ↦ by
            dsimp only [U_fn]
            unfold blockFibreGroupField blockFibreEuclField extendTreeZero
            rw [dite_eq_right he, expEucl_zero, mul_one]
          refine ⟨fun x₀ ↦ ?_, fun y₀ ↦ ?_, ?_⟩
          · rw [heq_t, heq_t, sub_self, frobNorm_zero]; exact hδy_nn e
          · rw [heq_t, heq_t, sub_self, frobNorm_zero]; exact hδx_nn e
          · simp only [heq_t, sub_self, frobNorm_zero]
            exact mul_nonneg (hδy_nn e) (hδx_nn e)
      set P_filt := Finset.univ.filter
        (fun p : Plaquette4D Nf ↦ plaquetteMaxShellDist hNf z₀ p = r_in + (n - k))
      have hplaq_diff : ∀ p ∈ P_filt,
          |((matrixPlaq L (plaquetteHolonomy4D (U_fn y' x) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_fn y x) p)) -
            (matrixPlaq L (plaquetteHolonomy4D (U_fn y' x') p) -
              matrixPlaq L (plaquetteHolonomy4D (U_fn y x') p)))| ≤
          Real.sqrt (L.repDim : ℝ) *
            ((∑ r : Fin 4, δy (plaqBoundaryLink p r)) *
              (∑ r : Fin 4, δx (plaqBoundaryLink p r))) := by
        intro p hp
        have hmx_p : plaquetteMaxShellDist hNf z₀ p = r_in + (n - k) :=
          (Finset.mem_filter.mp hp).2
        have hspan_p := plaquetteMaxShellDist_le_min_add_one hNf z₀ p
        have hmem_r : ∀ r : Fin 4,
            fineBlock4D hNf (plaqBoundaryLink p r).1 ∈ S_k1 ∨
            fineBlock4D hNf (plaqBoundaryLink p r).1 ∈ S_k0 := fun r ↦ by
          have hbd : plaquetteMinShellDist hNf z₀ p ≤
                siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink p r).1) ∧
              siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink p r).1) ≤
                plaquetteMaxShellDist hNf z₀ p := by
            fin_cases r
            · dsimp [plaqBoundaryLink]; unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
            · dsimp [plaqBoundaryLink]; unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
            · dsimp [plaqBoundaryLink]; unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
            · dsimp [plaqBoundaryLink]; unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
          rcases eq_or_ne (siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink p r).1))
              (r_in + (n - k)) with heq | hne
          · right; simp [S_k0, annulusBlockShell4D, hk.le, heq]
          · left
            have hk1 : k + 1 ≤ n := hk
            have heq1 : siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink p r).1) =
                r_in + (n - (k + 1)) := by omega
            simp [S_k1, annulusBlockShell4D, hk1, heq1]
        let u_of := fun (U₀ : Link4D Nf → H) (r : Fin 4) ↦
          match r with
          | 0 => (U₀ (plaqBoundaryLink p 0)).1
          | 1 => (U₀ (plaqBoundaryLink p 1)).1
          | 2 => ((U₀ (plaqBoundaryLink p 2)).1)⁻¹
          | 3 => ((U₀ (plaqBoundaryLink p 3)).1)⁻¹
        have hinv_mat : ∀ u : Matrix.unitaryGroup (Fin L.repDim) ℂ,
            ((u⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
              Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = u.1ᴴ := fun _ ↦ rfl
        have hinv_frob : ∀ u₁ u₂ : Matrix.unitaryGroup (Fin L.repDim) ℂ,
            frobNorm ((u₁⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ).1 - (u₂⁻¹).1) =
              frobNorm (u₁.1 - u₂.1) := fun u₁ u₂ ↦ by
          rw [hinv_mat, hinv_mat, ← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
        have hinv_mix : ∀ (u₁₁ u₀₁ u₁₀ u₀₀ :
            Matrix.unitaryGroup (Fin L.repDim) ℂ),
            frobNorm (((u₁₁⁻¹ :
                Matrix.unitaryGroup (Fin L.repDim) ℂ).1 - (u₀₁⁻¹).1) -
              ((u₁₀⁻¹).1 - (u₀₀⁻¹).1)) =
            frobNorm ((u₁₁.1 - u₀₁.1) - (u₁₀.1 - u₀₀.1)) :=
          fun u₁₁ u₀₁ u₁₀ u₀₀ ↦ by
          simp only [hinv_mat, ← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
        have hu_step := frobNorm_mixedDiff_unitary_prod4_le
          (u_of (U_fn y x)) (u_of (U_fn y' x)) (u_of (U_fn y x')) (u_of (U_fn y' x'))
          (fun r ↦ δy (plaqBoundaryLink p r)) (fun r ↦ δx (plaqBoundaryLink p r))
          (fun r ↦ by
            have hs := (hlink_step (plaqBoundaryLink p r) (hmem_r r)).1
            fin_cases r <;> dsimp only [u_of]
            · exact ⟨hs x, hs x'⟩
            · exact ⟨hs x, hs x'⟩
            · rw [hinv_frob, hinv_frob]; exact ⟨hs x, hs x'⟩
            · rw [hinv_frob, hinv_frob]; exact ⟨hs x, hs x'⟩)
          (fun r ↦ by
            have hs := (hlink_step (plaqBoundaryLink p r) (hmem_r r)).2.1
            fin_cases r <;> dsimp only [u_of]
            · exact ⟨hs y, hs y'⟩
            · exact ⟨hs y, hs y'⟩
            · rw [hinv_frob, hinv_frob]; exact ⟨hs y, hs y'⟩
            · rw [hinv_frob, hinv_frob]; exact ⟨hs y, hs y'⟩)
          (fun r ↦ by
            have hs := (hlink_step (plaqBoundaryLink p r) (hmem_r r)).2.2
            fin_cases r <;> dsimp only [u_of]
            · exact hs
            · exact hs
            · rw [hinv_mix]; exact hs
            · rw [hinv_mix]; exact hs)
        have htr_lin : ((matrixPlaq L (plaquetteHolonomy4D (U_fn y' x) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_fn y x) p)) -
            (matrixPlaq L (plaquetteHolonomy4D (U_fn y' x') p) -
              matrixPlaq L (plaquetteHolonomy4D (U_fn y x') p))) =
            -(Matrix.trace ((((plaquetteHolonomy4D (U_fn y' x') p).1.1 -
                (plaquetteHolonomy4D (U_fn y x') p).1.1) -
              ((plaquetteHolonomy4D (U_fn y' x) p).1.1 -
                (plaquetteHolonomy4D (U_fn y x) p).1.1)))).re := by
          unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
          dsimp only
          simp only [Matrix.trace_sub, Complex.sub_re]
          ring
        rw [htr_lin, abs_neg]
        refine (abs_re_trace_le_sqrt_mul_frobNorm _).trans ?_
        exact mul_le_mul_of_nonneg_left hu_step (Real.sqrt_nonneg _)
      have hsum_δ_sq : ∀ {Λ_s : Finset (Site4D Nc)}
          (v₁ v₂ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ),
          (∑ e : Link4D Nf,
            (if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
              if hs : fineBlock4D hNf e.1 ∈ Λ_s then
                (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨e, he⟩, hs⟩)) -
                  WithLp.toLp 2 (coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨e, he⟩, hs⟩))‖
              else 0
            else 0) ^ 2) =
          (9 / 4 : ℝ) * ∑ j : Fin (regBlockFibreDim L hNf Λ_s), (v₁ j - v₂ j) ^ 2 := by
        intro Λ_s v₁ v₂
        let eqvT := Equiv.sumCompl
          (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
        rw [← Equiv.sum_comp eqvT, Fintype.sum_sum_type]
        have htree0 : (∑ t : { e : Link4D Nf // ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) },
            (if he : (eqvT (Sum.inr t)) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
              if hs : fineBlock4D hNf (eqvT (Sum.inr t)).1 ∈ Λ_s then
                (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inr t), he⟩, hs⟩)) -
                  WithLp.toLp 2 (coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inr t), he⟩, hs⟩))‖
              else 0
            else 0) ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          change (if he : t.1 ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
              _ else (0 : ℝ)) ^ 2 = 0
          rw [dite_eq_right t.2]; norm_num
        rw [htree0, add_zero]
        have hnt : (∑ w : NonTreeLink4D Nc Nf,
            (if he : (eqvT (Sum.inl w)) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
              if hs : fineBlock4D hNf (eqvT (Sum.inl w)).1 ∈ Λ_s then
                (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inl w), he⟩, hs⟩)) -
                  WithLp.toLp 2 (coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inl w), he⟩, hs⟩))‖
              else 0
            else 0) ^ 2) =
            ∑ w : NonTreeLink4D Nc Nf,
              (if hs : fineBlock4D hNf w.1.1 ∈ Λ_s then
                (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                  (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨w, hs⟩) r -
                    coordBlockSlice v₂ (regNonTreeIndexEquiv hNf Λ_s ⟨w, hs⟩) r) ^ 2
              else 0) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          change (if he : w.1 ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
              if hs : fineBlock4D hNf w.1.1 ∈ Λ_s then
                (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨w.1, he⟩, hs⟩)) -
                  WithLp.toLp 2 (coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨w.1, he⟩, hs⟩))‖
              else 0
            else 0) ^ 2 = _
          rw [dite_eq_left w.2]
          by_cases hs : fineBlock4D hNf w.1.1 ∈ Λ_s
          · rw [dite_eq_left hs, dite_eq_left hs, mul_pow,
              EuclideanSpace.norm_sq_eq]
            have h94 : ((3 / 2 : ℝ) ^ 2) = 9 / 4 := by norm_num
            rw [h94]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            rfl
          · rw [dite_eq_right hs, dite_eq_right hs]; norm_num
        rw [hnt]
        let eqvS := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ_s)
        rw [← Equiv.sum_comp eqvS, Fintype.sum_sum_type]
        have hout0 : (∑ v : NonTreeOut4D Nc Nf hNf Λ_s,
            (if hs : fineBlock4D hNf (eqvS (Sum.inr v)).1.1 ∈ Λ_s then
              (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inr v), hs⟩) r -
                  coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inr v), hs⟩) r) ^ 2
            else 0)) = 0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          dsimp only [eqvS, Equiv.sumCompl_apply_inr]
          exact dite_eq_right v.2
        rw [hout0, add_zero]
        have hin_eq : (∑ u : NonTreeIn4D Nc Nf hNf Λ_s,
            (if hs : fineBlock4D hNf (eqvS (Sum.inl u)).1.1 ∈ Λ_s then
              (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inl u), hs⟩) r -
                  coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inl u), hs⟩) r) ^ 2
            else 0)) =
            (9 / 4 : ℝ) * ∑ u : NonTreeIn4D Nc Nf hNf Λ_s, ∑ r : Fin (blockFibreLieDim L),
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                v₂ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          change (if hs : fineBlock4D hNf u.1.1.1 ∈ Λ_s then
              (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨u.1, hs⟩) r -
                  coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨u.1, hs⟩) r) ^ 2
            else 0) = _
          exact dite_eq_left u.2
        rw [hin_eq, ← Fintype.sum_prod_type (fun x ↦
            (v₁ (annulusCoordPairEquiv4D L hNf Λ_s x) -
              v₂ (annulusCoordPairEquiv4D L hNf Λ_s x)) ^ 2),
          Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ_s)
            (fun j ↦ (v₁ j - v₂ j) ^ 2)]
      have hdeg24 : ∀ (δ : Link4D Nf → ℝ) (hδ : ∀ e, 0 ≤ δ e),
          (∑ p ∈ P_filt, (∑ r : Fin 4, δ (plaqBoundaryLink p r)) ^ 2) ≤
            24 * ∑ e : Link4D Nf, (δ e) ^ 2 := fun δ _hδ ↦ by
        have h4 : ∀ p : Plaquette4D Nf,
            (∑ r : Fin 4, δ (plaqBoundaryLink p r)) ^ 2 ≤
              4 * ∑ r : Fin 4, (δ (plaqBoundaryLink p r)) ^ 2 := fun p ↦ by
          simp only [Fin.sum_univ_four]
          nlinarith [sq_nonneg (δ (plaqBoundaryLink p 0) - δ (plaqBoundaryLink p 1)),
            sq_nonneg (δ (plaqBoundaryLink p 0) - δ (plaqBoundaryLink p 2)),
            sq_nonneg (δ (plaqBoundaryLink p 0) - δ (plaqBoundaryLink p 3)),
            sq_nonneg (δ (plaqBoundaryLink p 1) - δ (plaqBoundaryLink p 2)),
            sq_nonneg (δ (plaqBoundaryLink p 1) - δ (plaqBoundaryLink p 3)),
            sq_nonneg (δ (plaqBoundaryLink p 2) - δ (plaqBoundaryLink p 3))]
        have hsub_all : (∑ p ∈ P_filt, (∑ r : Fin 4, δ (plaqBoundaryLink p r)) ^ 2) ≤
            4 * ∑ p : Plaquette4D Nf, ∑ r : Fin 4, (δ (plaqBoundaryLink p r)) ^ 2 := by
          refine (Finset.sum_le_sum fun p _ ↦ h4 p).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun p ↦
              Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
            (by norm_num)
        have hfiber : (∑ p : Plaquette4D Nf, ∑ r : Fin 4, (δ (plaqBoundaryLink p r)) ^ 2) ≤
            6 * ∑ e : Link4D Nf, (δ e) ^ 2 := by
          rw [← Fintype.sum_prod_type' (fun p r ↦ (δ (plaqBoundaryLink p r)) ^ 2)]
          have hpart := (Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Plaquette4D Nf × Fin 4)))
            (t := (Finset.univ : Finset (Link4D Nf)))
            (g := fun pr ↦ plaqBoundaryLink pr.1 pr.2)
            (fun _ _ ↦ Finset.mem_univ _)
            (f := fun pr ↦ (δ (plaqBoundaryLink pr.1 pr.2)) ^ 2)).symm
          change (∑ pr : Plaquette4D Nf × Fin 4,
            (δ (plaqBoundaryLink pr.1 pr.2)) ^ 2) ≤ _
          rw [hpart, Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hconst : (∑ pr ∈ Finset.univ.filter
              (fun pr : Plaquette4D Nf × Fin 4 ↦ plaqBoundaryLink pr.1 pr.2 = e),
              (δ (plaqBoundaryLink pr.1 pr.2)) ^ 2) =
              ((Finset.univ.filter (fun pr : Plaquette4D Nf × Fin 4 ↦
                plaqBoundaryLink pr.1 pr.2 = e)).card : ℝ) * (δ e) ^ 2 := by
            trans (∑ _pr ∈ Finset.univ.filter
                (fun pr : Plaquette4D Nf × Fin 4 ↦ plaqBoundaryLink pr.1 pr.2 = e),
                (δ e) ^ 2)
            · refine Finset.sum_congr rfl fun pr hpr ↦ ?_
              rw [(Finset.mem_filter.mp hpr).2]
            · simp [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hc6 : ((Finset.univ.filter (fun pr : Plaquette4D Nf × Fin 4 ↦
              plaqBoundaryLink pr.1 pr.2 = e)).card : ℝ) ≤ 6 := by
            exact_mod_cast card_plaquettes_containing_link_le_six e
          exact mul_le_mul_of_nonneg_right hc6 (sq_nonneg _)
        linarith
      have hA_expand : (A_W y' x - A_W y x) - (A_W y' x' - A_W y x') =
          -β * ∑ p ∈ P_filt,
            ((matrixPlaq L (plaquetteHolonomy4D (U_fn y' x) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn y x) p)) -
              (matrixPlaq L (plaquetteHolonomy4D (U_fn y' x') p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn y x') p))) := by
        dsimp only [A_W, annulusLayerWilsonPart, U_fn, V_bg₁, P_filt]
        simp only [Finset.sum_sub_distrib]
        ring
      rw [hA_expand, abs_mul, abs_neg, abs_of_nonneg hβ]
      have hsum_abs : |∑ p ∈ P_filt,
            ((matrixPlaq L (plaquetteHolonomy4D (U_fn y' x) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn y x) p)) -
              (matrixPlaq L (plaquetteHolonomy4D (U_fn y' x') p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn y x') p)))| ≤
          Real.sqrt (L.repDim : ℝ) *
            (Real.sqrt (∑ p ∈ P_filt, (∑ r : Fin 4, δy (plaqBoundaryLink p r)) ^ 2) *
              Real.sqrt (∑ p ∈ P_filt, (∑ r : Fin 4, δx (plaqBoundaryLink p r)) ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum hplaq_diff).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact finset_sum_mul_le_sqrt_mul_sqrt P_filt
          (fun p ↦ ∑ r : Fin 4, δy (plaqBoundaryLink p r))
          (fun p ↦ ∑ r : Fin 4, δx (plaqBoundaryLink p r))
          (fun p _ ↦ Finset.sum_nonneg fun r _ ↦ hδy_nn _)
          (fun p _ ↦ Finset.sum_nonneg fun r _ ↦ hδx_nn _)
      have hsq_y : Real.sqrt (∑ p ∈ P_filt, (∑ r : Fin 4, δy (plaqBoundaryLink p r)) ^ 2) ≤
          Real.sqrt 54 * Real.sqrt (∑ j, (y' j - y j) ^ 2) := by
        have hb : (∑ p ∈ P_filt, (∑ r : Fin 4, δy (plaqBoundaryLink p r)) ^ 2) ≤
            54 * ∑ j, (y' j - y j) ^ 2 := by
          refine (hdeg24 δy hδy_nn).trans_eq ?_
          dsimp only [δy]
          rw [hsum_δ_sq y' y]
          ring
        refine (Real.sqrt_le_sqrt hb).trans_eq ?_
        exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 54) _
      have hsq_x : Real.sqrt (∑ p ∈ P_filt, (∑ r : Fin 4, δx (plaqBoundaryLink p r)) ^ 2) ≤
          Real.sqrt 54 * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        have hx_sym : (∑ i, (x' i - x i) ^ 2) = ∑ i, (x i - x' i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        have hb : (∑ p ∈ P_filt, (∑ r : Fin 4, δx (plaqBoundaryLink p r)) ^ 2) ≤
            54 * ∑ i, (x i - x' i) ^ 2 := by
          refine (hdeg24 δx hδx_nn).trans_eq ?_
          dsimp only [δx]
          rw [hsum_δ_sq x' x, hx_sym]
          ring
        refine (Real.sqrt_le_sqrt hb).trans_eq ?_
        exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 54) _
      have h54 : Real.sqrt 54 * Real.sqrt 54 = (54 : ℝ) :=
        Real.mul_self_sqrt (by norm_num)
      have hprod := mul_le_mul hsq_y hsq_x (Real.sqrt_nonneg _) (by positivity)
      have hstep := hsum_abs.trans
        (mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _))
      have hm_step := mul_le_mul_of_nonneg_left hstep hβ
      have hrhs_eq : β * (Real.sqrt (L.repDim : ℝ) *
          ((Real.sqrt 54 * Real.sqrt (∑ j, (y' j - y j) ^ 2)) *
            (Real.sqrt 54 * Real.sqrt (∑ i, (x i - x' i) ^ 2)))) =
          54 * Real.sqrt (L.repDim : ℝ) * β *
            Real.sqrt (∑ j, (y' j - y j) ^ 2) *
            Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        calc β * (Real.sqrt (L.repDim : ℝ) *
              ((Real.sqrt 54 * Real.sqrt (∑ j, (y' j - y j) ^ 2)) *
                (Real.sqrt 54 * Real.sqrt (∑ i, (x i - x' i) ^ 2))))
            = (Real.sqrt 54 * Real.sqrt 54) * Real.sqrt (L.repDim : ℝ) * β *
                Real.sqrt (∑ j, (y' j - y j) ^ 2) *
                Real.sqrt (∑ i, (x i - x' i) ^ 2) := by ring
          _ = 54 * Real.sqrt (L.repDim : ℝ) * β *
                Real.sqrt (∑ j, (y' j - y j) ^ 2) *
                Real.sqrt (∑ i, (x i - x' i) ^ 2) := by rw [h54]
      exact hm_step.trans_eq hrhs_eq

end

end Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
