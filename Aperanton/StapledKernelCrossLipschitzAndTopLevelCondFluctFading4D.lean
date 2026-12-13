/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LayerChainConditionalMeanVarianceDecay4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

/-!
# Stapled-Kernel Two-Block Cross-Lipschitz Bound, Joint-to-Chain Convexity Discharge, and
# Sharp Arbitrary-Inner-Potential Bounded-Pickup Exterior Fading

## What this file proves

* SKCF1 (`stapledStartFactor`, `stapledEndFactor`, `stapledPathHolonomy_eq_start_mul_end_inv`,
  `stapledLinkAct_mixedDiff_le`, `stapledLinkKer_negLog_mixedDiff_le`).
  Factors every 192-path coarse stapled holonomy along l = (z, mu) into a 6-bond factor in block z
  times the inverse of a 4-bond factor in block (shiftSite4D z mu), and proves the calculus-free
  mixed-difference bound on -log(stapledLinkKer) across two adjacent blocks.
* SKCF2 (`stapledLinkKer_negLog_lip_le`, `stapledLinkKer_diff_two_exteriors_lip_le`).
  Proves that -log(stapledLinkKer) is (20 * sqrt(d) * |a|)-Lipschitz in the block links (with zero
  exponential prefactor from stapledLinkNorm), so the difference between any two exterior coarse
  configurations is (40 * sqrt(d) * |a|)-Lipschitz in the outermost shell links.
* SKCF3 (`midConvexOn_boxFreeEnergy_append_right`, `midConvexOn_boxFreeEnergy_append_left`,
  `chainConvex_of_joint_midConvexOn`).
  Proves via Prekopa-Leindler on split boxes [a, b]^{D_1 + D_2} that integrating out either factor
  preserves the full joint midpoint-convexity modulus kappa without Schur loss, and discharges
  ChainConvex D a b kappa A B t K C across all K : Nat from joint MidConvexOn on flatDim D K.
* SKCF4 (`condMean_global_slope_of_sup_var`, `layeredExteriorV_sub_eq_neg_log_condMeanV`,
  `layeredExteriorV_two_exteriors_lip_decay`, `boxProbExpect_osc_tilt_response`,
  `flatLayered_arbitraryInnerPot_boundedPickup_fading`).
  Proves by N-step segment subdivision and M-step linear potential interpolation (letting N, M
  tend to infinity) that for any two exterior potentials B_0, B_1 whose difference is
  lam-Lipschitz, the difference of their effective potentials seen through K + 1 jointly
  kappa-convex shells is globally ((ell * lam / kappa) * sqrt((ell^2 / (ell^2 + kappa^2))^K))
  -Lipschitz for every lam >= 0 (with prefactor 1 and zero exp(lam^2 / kappa) factor), and bounds
  |E_1[G(flatHead)] - E_0[G(flatHead)]| under any arbitrary non-convex continuous inner potential
  J_in and any bounded continuous pickup |G| <= B_G.

## Domain of the theorems

SKCF1 and SKCF2 hold for all compact connected simple Lie groups (G, L) on arbitrary doubled 4D
tori Nf = 2 * Nc. SKCF3 and SKCF4 hold on continuous layered densities over finite boxes [a, b]^D
with a < b, kappa > 0, and arbitrary non-convex continuous inner potential J_in.
GRADE AT ENTRY (2026-12-08, the desk; root 888).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE. SKCF1 and SKCF2 bind the stapled kernel of the block
step itself (the library's stapledPathHolonomy, stapledLinkAct and stapledLinkKer on the
matrix carrier). SKCF3 and SKCF4 are theorems on box densities.
(1) SKCF1 (stapledStartFactor, stapledEndFactor, stapledPathHolonomy_eq_start_mul_end_inv,
    stapledLinkAct_mixedDiff_le, stapledLinkKer_negLog_mixedDiff_le). Every stapled path
    holonomy of a coarse link (z, mu) is the product of a factor of six bonds that reads the
    block z and the inverse of a factor of four bonds that reads the block z + mu. For four
    configurations of which the first move changes the links of the block z by at most
    delta1 (Frobenius norm) and fixes the block z + mu, and the second changes the block
    z + mu by at most delta2 and fixes the block z: the action of the link has the first
    differences 6 sqrt(d) |a| delta1 and 4 sqrt(d) |a| delta2 and the mixed difference
    24 sqrt(d) |a| delta1 delta2, uniformly in the coarse value; and, for delta1, delta2 <= 2,
    -log stapledLinkKer has the mixed difference at most
    48 sqrt(d) |a| (1 + 2 sqrt(d) |a| exp(40 sqrt(d) |a|)) delta1 delta2.
(2) SKCF2 (stapledLinkKer_negLog_lip_le, stapledLinkKer_diff_two_exteriors_lip_le).
    -log stapledLinkKer moves by at most 20 sqrt(d) |a| delta when the links of the two end
    blocks move by at most delta (no exponential factor); the difference of the two values
    of -log stapledLinkKer at two exterior data moves by at most 40 sqrt(d) |a| delta.
(3) SKCF3 (midConvexOn_boxFreeEnergy_append_right, midConvexOn_boxFreeEnergy_append_left,
    chainConvex_of_joint_midConvexOn). On a split box [a, b]^(D1 + D2), integrating out
    either group of coordinates keeps the joint midpoint modulus kappa (kappa >= 0); and
    ChainConvex for every number of layers from ONE joint modulus on the flat box.
(4) SKCF4 (condMean_global_slope_of_sup_var, layeredExteriorV_sub_eq_neg_log_condMeanV,
    layeredExteriorV_two_exteriors_lip_decay, boxProbExpect_osc_tilt_response,
    flatLayered_arbitraryInnerPot_boundedPickup_fading). The slope
    sqrt((ell^2 / kappa) V_max) of a conditional mean from a bound V_max of the fibre
    variances, with no quadratic remainder; THE EXACT IDENTITY
    layeredExteriorV (t1) - layeredExteriorV (t0) = -log (condMeanV at t0 of
    exp(-(B t1 - B t0))) at every layer; the slope (ell lam / kappa) sqrt(q^K),
    q = ell^2 / (ell^2 + kappa^2), of the difference of the effective potentials of two
    exteriors seen through K + 1 jointly convex layers; the response
    B_G (exp(2 Omega) - 1) of the mean of a pickup bounded by B_G between two densities
    whose difference has the oscillation Omega; and the bounded pickup behind K + 1 jointly
    convex layers with ANY continuous inner potential, B_G (exp(2 Omega) - 1) with
    Omega = (ell lam / kappa) sqrt(q^K) sqrt(D (K + 1)) (b - a).

HOW IT MEETS THE OTHER ROOTS. SKCF2's 40 sqrt(d) |a| is, for the kernel, the constant lam of
the difference of two exterior potentials (the third input of the proof line's 15.2).
SKCF1's mixed difference of -log stapledLinkKer is the kernel part of the cross constant
ell of two neighbouring shells, AT THE STRENGTH IT HAS: its constant carries the factor
exp(40 sqrt(d) |a|). In root 852's use a = a_ker beta, and the modulus kappa is of the
order of beta, so the rate sqrt(q) computed with this constant tends to one as beta grows.
A RATE INDEPENDENT OF BETA ASKS THE KERNEL'S CROSS CONSTANT AT THE ORDER |a|: the mixed
difference of the logarithm of the kernel's normaliser at second order, which is a
covariance under the kernel's weight in the coarse link, of the order
(6 sqrt(d) |a|) (4 sqrt(d) |a|) over the stiffness of the action in the coarse link; root
866's bound m + ell1 ell2 / kappa is that statement on a chart box of the coarse link.
SKCF3's chainConvex_of_joint_midConvexOn and root 882's chainConvex_of_flatChainConvex are
two proofs of one fact. SKCF4's two-exterior slope and its bounded pickup are second proofs
of roots 881 and 882, with the constant B_G in the place of 2 B_G; its exact identity for
the difference of two effective potentials is not in those roots.

THE DOMAIN OF ITS THEOREMS. SKCF1, SKCF2: every compact connected simple Lie group, every
doubled 4D torus Nf = 2 Nc, every real a, the matrix carrier; the mixed difference of
-log stapledLinkKer for delta1, delta2 <= 2. SKCF3, SKCF4: continuous densities on boxes
[a, b]^D with a < b and kappa > 0 (kappa >= 0 in SKCF3), any continuous inner potential.

THE CONTROL WORKS: the forged file claims a shift of at least 1 of the mean of the zero
pickup between two equal densities; the module's response theorem gives at most 0 for it,
and the claim is rejected, LEAN_RC=1.

Every one of the fifteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D

noncomputable section

/-!
## Section 1 (`SKCF1` & `SKCF2`): Two-Block Stapled-Kernel Factorization, Cross-Lipschitz, and
   Outer-Boundary Difference Lipschitz Bounds
-/

/-- The `6`-bond start-block factor of `stapledPathHolonomy` in coarse block `ℓ.1`. -/
def stapledStartFactor {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : G :=
  fwdTransPath U (dblSite4D ℓ.1) η σ * longTwoStep U (blockSite4D ℓ.1 η) ℓ.2

/-- The `4`-bond end-block factor of `stapledPathHolonomy` in coarse block
    `shiftSite4D ℓ.1 ℓ.2`. -/
def stapledEndFactor {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : G :=
  fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ

/-- **`SKCF1` (`stapledPathHolonomy_eq_start_mul_end_inv`).**
    Every stapled path holonomy factors identically into
    `stapledStartFactor * stapledEndFactor⁻¹`. -/
theorem stapledPathHolonomy_eq_start_mul_end_inv
    {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U ℓ η σ =
      stapledStartFactor U ℓ η σ * (stapledEndFactor U ℓ η σ)⁻¹ := rfl

private lemma shiftSite4D_blockSite4D_false_skcf {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_skcf {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    rw [Function.update_eq_self]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_skcf z (hb rfl)

private lemma frobNorm_sub_mul_unitary_skcf {d : ℕ}
    (A B C D : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((A * C).1 - (B * D).1) ≤ frobNorm (A.1 - B.1) + frobNorm (C.1 - D.1) := by
  have hid : A.1 * C.1 - B.1 * D.1 = A.1 * (C.1 - D.1) + (A.1 - B.1) * D.1 := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  change frobNorm (A.1 * C.1 - B.1 * D.1) ≤ _
  rw [hid]
  have h1 := frobNorm_add_le (A.1 * (C.1 - D.1)) ((A.1 - B.1) * D.1)
  rw [frobNorm_unitary_mul_left A (C.1 - D.1),
    frobNorm_unitary_mul_right (A.1 - B.1) D] at h1
  linarith

private lemma frobNorm_sub_mul_carrier_skcf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (A B C D : carrierRange L) :
    frobNorm ((A * C).1.1 - (B * D).1.1) ≤
      frobNorm (A.1.1 - B.1.1) + frobNorm (C.1.1 - D.1.1) :=
  frobNorm_sub_mul_unitary_skcf A.1 B.1 C.1 D.1

private lemma abs_re_trace_le_sqrt_mul_frob_skcf {d : ℕ}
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
          (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm A) ^ 2 -
            (frobInner 1 A) ^ 2 := by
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

private lemma fwdTransPath_frob_diff_le_four_skcf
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
      (fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ).1.1) ≤ 4 * δ ∧
    ((∀ e : Link4D Nf, fineBlock4D hNf e.1 = w → U₁ e = U₂ e) →
      fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ =
        fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ) := by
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
  have hs0 : condStepSite (blockSite4D (Nf := Nf) w ζ0) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) w ζ1 :=
    condStepSite_blockSite4D_false_skcf (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
      (η (σ 0)) (fun _ ↦ rfl)
  have hs1 : condStepSite (blockSite4D (Nf := Nf) w ζ1) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) w ζ2 :=
    condStepSite_blockSite4D_false_skcf (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
      (η (σ 1)) h1_ζ
  have hs2 : condStepSite (blockSite4D (Nf := Nf) w ζ2) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) w ζ3 :=
    condStepSite_blockSite4D_false_skcf (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
      (η (σ 2)) h2_ζ
  have hstep : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      frobNorm ((condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b).1.1 -
        (condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b).1.1) ≤ δ := fun ζ ν b ↦ by
    cases b
    · dsimp only [condStepHol, Bool.cond_false]
      rw [sub_self, frobNorm_zero]; exact hδ
    · dsimp only [condStepHol, Bool.cond_true]
      exact hU _ (fineBlock4D_blockSite4D hNf w ζ)
  refine ⟨?_, fun hEq ↦ ?_⟩
  · unfold fwdTransPath
    dsimp only
    rw [hy0, hs0, hs1, hs2]
    have m1 := frobNorm_sub_mul_carrier_skcf L
      (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)))
      (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)))
      (condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
      (condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    have m2 := frobNorm_sub_mul_carrier_skcf L
      (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
        condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
      (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
        condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
      (condStepHol U₁ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
      (condStepHol U₂ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    have m3 := frobNorm_sub_mul_carrier_skcf L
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
  · have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b =
          condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b := fun ζ ν b ↦ by
      cases b
      · rfl
      · exact hEq _ (fineBlock4D_blockSite4D hNf w ζ)
    unfold fwdTransPath; dsimp only
    rw [hy0, hs0, hs1, hs2, hc, hc, hc, hc]

private lemma startFactor_frob_diff_le_six_skcf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → carrierRange L} (ℓ : Link4D Nc) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((stapledStartFactor U₁ ℓ η σ).1.1 -
      (stapledStartFactor U₂ ℓ η σ).1.1) ≤ 6 * δ ∧
    ((∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 → U₁ e = U₂ e) →
      stapledStartFactor U₁ ℓ η σ = stapledStartFactor U₂ ℓ η σ) := by
  have hη0 : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hf := fwdTransPath_frob_diff_le_four_skcf L hNf ℓ.1 hδ hU η σ
  have hl1 : frobNorm ((U₁ (blockSite4D ℓ.1 η, ℓ.2)).1.1 -
      (U₂ (blockSite4D ℓ.1 η, ℓ.2)).1.1) ≤ δ :=
    hU _ (fineBlock4D_blockSite4D hNf ℓ.1 η)
  have hl2 : frobNorm ((U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1 -
      (U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1) ≤ δ := by
    rw [shiftSite4D_blockSite4D_false_skcf ℓ.1 hη0]
    exact hU _ (fineBlock4D_blockSite4D hNf ℓ.1 _)
  have hlong := frobNorm_sub_mul_carrier_skcf L
    (U₁ (blockSite4D ℓ.1 η, ℓ.2)) (U₂ (blockSite4D ℓ.1 η, ℓ.2))
    (U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
    (U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
  have htot := frobNorm_sub_mul_carrier_skcf L
    (fwdTransPath U₁ (dblSite4D ℓ.1) η σ) (fwdTransPath U₂ (dblSite4D ℓ.1) η σ)
    (longTwoStep U₁ (blockSite4D ℓ.1 η) ℓ.2)
    (longTwoStep U₂ (blockSite4D ℓ.1 η) ℓ.2)
  refine ⟨by
      unfold stapledStartFactor longTwoStep
      unfold longTwoStep at htot
      linarith [hf.1, hlong, hl1, hl2, htot],
    fun hEq ↦ ?_⟩
  unfold stapledStartFactor longTwoStep
  rw [hf.2 hEq, hEq _ (fineBlock4D_blockSite4D hNf ℓ.1 η)]
  have he2 : U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) =
      U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) := by
    rw [shiftSite4D_blockSite4D_false_skcf ℓ.1 hη0]
    exact hEq _ (fineBlock4D_blockSite4D hNf ℓ.1 _)
  rw [he2]

/-- **`SKCF1` (`stapledLinkAct_mixedDiff_le`).**
    For any coarse link `ℓ` with `ℓ.1 ≠ shiftSite4D ℓ.1 ℓ.2` and four fields
    `(U₀₀, U₁₀, U₀₁, U₁₁)` where `1`-shifts move block `ℓ.1` by at most `δ₁`
    (fixing `shiftSite4D ℓ.1 ℓ.2`) and `2`-shifts move `shiftSite4D ℓ.1 ℓ.2`
    by at most `δ₂` (fixing `ℓ.1`), `stapledLinkAct` has increments
    `6 * √d * |a| * δ₁` and `4 * √d * |a| * δ₂` and mixed increment
    `24 * √d * |a| * δ₁ * δ₂` uniformly in `v`. -/
theorem stapledLinkAct_mixedDiff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a : ℝ) (ℓ : Link4D Nc)
    {U₀₀ U₁₀ U₀₁ U₁₁ : Link4D Nf → carrierRange L} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1_move : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      frobNorm ((U₁₀ e).1.1 - (U₀₀ e).1.1) ≤ δ₁ ∧
      frobNorm ((U₁₁ e).1.1 - (U₀₁ e).1.1) ≤ δ₁)
    (h1_fix : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      U₁₀ e = U₀₀ e ∧ U₁₁ e = U₀₁ e)
    (h2_move : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      frobNorm ((U₀₁ e).1.1 - (U₀₀ e).1.1) ≤ δ₂ ∧
      frobNorm ((U₁₁ e).1.1 - (U₁₀ e).1.1) ≤ δ₂)
    (h2_fix : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      U₀₁ e = U₀₀ e ∧ U₁₁ e = U₁₀ e)
    (v : carrierRange L) :
    let act := fun U ↦ stapledLinkAct (matrixPlaq L) a U ℓ v
    (|act U₁₀ - act U₀₀| ≤ 6 * Real.sqrt (L.repDim : ℝ) * |a| * δ₁ ∧
     |act U₁₁ - act U₀₁| ≤ 6 * Real.sqrt (L.repDim : ℝ) * |a| * δ₁) ∧
    (|act U₀₁ - act U₀₀| ≤ 4 * Real.sqrt (L.repDim : ℝ) * |a| * δ₂ ∧
     |act U₁₁ - act U₁₀| ≤ 4 * Real.sqrt (L.repDim : ℝ) * |a| * δ₂) ∧
    |(act U₁₁ - act U₁₀) - (act U₀₁ - act U₀₀)| ≤
      24 * Real.sqrt (L.repDim : ℝ) * |a| * δ₁ * δ₂ := by
  intro act
  have hinv_frob : ∀ u₁ u₂ : Matrix.unitaryGroup (Fin L.repDim) ℂ,
      frobNorm ((u₁⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ).1 - (u₂⁻¹).1) =
        frobNorm (u₁.1 - u₂.1) := fun u₁ u₂ ↦ by
    change frobNorm (u₁.1ᴴ - u₂.1ᴴ) = _
    rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
  have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      let s := fun U ↦ matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)
      |s U₁₀ - s U₀₀| ≤ 6 * Real.sqrt (L.repDim : ℝ) * δ₁ ∧
      |s U₁₁ - s U₀₁| ≤ 6 * Real.sqrt (L.repDim : ℝ) * δ₁ ∧
      |s U₀₁ - s U₀₀| ≤ 4 * Real.sqrt (L.repDim : ℝ) * δ₂ ∧
      |s U₁₁ - s U₁₀| ≤ 4 * Real.sqrt (L.repDim : ℝ) * δ₂ ∧
      |(s U₁₁ - s U₁₀) - (s U₀₁ - s U₀₀)| ≤
        24 * Real.sqrt (L.repDim : ℝ) * δ₁ * δ₂ := by
    intro η hη σ s
    set F00 := stapledStartFactor U₀₀ ℓ η σ
    set F10 := stapledStartFactor U₁₀ ℓ η σ
    set F01 := stapledStartFactor U₀₁ ℓ η σ
    set F11 := stapledStartFactor U₁₁ ℓ η σ
    set E00 := stapledEndFactor U₀₀ ℓ η σ
    set E10 := stapledEndFactor U₁₀ ℓ η σ
    set E01 := stapledEndFactor U₀₁ ℓ η σ
    set E11 := stapledEndFactor U₁₁ ℓ η σ
    have hF_01 : F01 = F00 := (startFactor_frob_diff_le_six_skcf L hNf ℓ hδ₁
      (fun e he ↦ by rw [(h2_fix e he).1, sub_self, frobNorm_zero]; exact hδ₁) hη σ).2
      (fun e he ↦ (h2_fix e he).1)
    have hF_11 : F11 = F10 := (startFactor_frob_diff_le_six_skcf L hNf ℓ hδ₁
      (fun e he ↦ by rw [(h2_fix e he).2, sub_self, frobNorm_zero]; exact hδ₁) hη σ).2
      (fun e he ↦ (h2_fix e he).2)
    have hE_10 : E10 = E00 :=
      (fwdTransPath_frob_diff_le_four_skcf L hNf (shiftSite4D ℓ.1 ℓ.2) hδ₂
        (fun e he ↦ by rw [(h1_fix e he).1, sub_self, frobNorm_zero]; exact hδ₂) η σ).2
        (fun e he ↦ (h1_fix e he).1)
    have hE_11 : E11 = E01 :=
      (fwdTransPath_frob_diff_le_four_skcf L hNf (shiftSite4D ℓ.1 ℓ.2) hδ₂
        (fun e he ↦ by rw [(h1_fix e he).2, sub_self, frobNorm_zero]; exact hδ₂) η σ).2
        (fun e he ↦ (h1_fix e he).2)
    have hdF : frobNorm (F10.1.1 - F00.1.1) ≤ 6 * δ₁ :=
      (startFactor_frob_diff_le_six_skcf L hNf ℓ hδ₁ (fun e he ↦ (h1_move e he).1) hη σ).1
    have hdE : frobNorm (E01.1.1 - E00.1.1) ≤ 4 * δ₂ :=
      (fwdTransPath_frob_diff_le_four_skcf L hNf (shiftSite4D ℓ.1 ℓ.2) hδ₂
        (fun e he ↦ (h2_move e he).1) η σ).1
    have hhol_inv : ∀ U : Link4D Nf → carrierRange L,
        ((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 =
          (stapledEndFactor U ℓ η σ).1.1 *
            ((stapledStartFactor U ℓ η σ).1⁻¹).1 * v.1.1 :=
      fun U ↦ by
        rw [stapledPathHolonomy_eq_start_mul_end_inv, _root_.mul_inv_rev, inv_inv]
        rfl
    have hb1 : |s U₁₀ - s U₀₀| ≤ 6 * Real.sqrt (L.repDim : ℝ) * δ₁ := by
      have hlin : s U₁₀ - s U₀₀ =
          (Matrix.trace (E00.1.1 * ((F10.1⁻¹).1 - (F00.1⁻¹).1) * v.1.1)).re := by
        dsimp only [s]
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        dsimp only
        rw [hhol_inv U₁₀, hhol_inv U₀₀]
        change (Matrix.trace (E10.1.1 * (F10.1⁻¹).1 * v.1.1)).re -
          (Matrix.trace (E00.1.1 * (F00.1⁻¹).1 * v.1.1)).re = _
        rw [hE_10, ← Complex.sub_re, ← Matrix.trace_sub]
        congr 2; simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]
      refine (abs_re_trace_le_sqrt_mul_frob_skcf _).trans ?_
      rw [frobNorm_unitary_mul_right _ v.1, frobNorm_unitary_mul_left E00.1 _, hinv_frob]
      nlinarith [hdF, Real.sqrt_nonneg (L.repDim : ℝ)]
    have hb2 : |s U₁₁ - s U₀₁| ≤ 6 * Real.sqrt (L.repDim : ℝ) * δ₁ := by
      have hlin : s U₁₁ - s U₀₁ =
          (Matrix.trace (E01.1.1 * ((F10.1⁻¹).1 - (F00.1⁻¹).1) * v.1.1)).re := by
        dsimp only [s]
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        dsimp only
        rw [hhol_inv U₁₁, hhol_inv U₀₁]
        change (Matrix.trace (E11.1.1 * (F11.1⁻¹).1 * v.1.1)).re -
          (Matrix.trace (E01.1.1 * (F01.1⁻¹).1 * v.1.1)).re = _
        rw [hE_11, hF_11, hF_01, ← Complex.sub_re, ← Matrix.trace_sub]
        congr 2; simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]
      refine (abs_re_trace_le_sqrt_mul_frob_skcf _).trans ?_
      rw [frobNorm_unitary_mul_right _ v.1, frobNorm_unitary_mul_left E01.1 _, hinv_frob]
      nlinarith [hdF, Real.sqrt_nonneg (L.repDim : ℝ)]
    have hb3 : |s U₀₁ - s U₀₀| ≤ 4 * Real.sqrt (L.repDim : ℝ) * δ₂ := by
      have hlin : s U₀₁ - s U₀₀ =
          (Matrix.trace ((E01.1.1 - E00.1.1) * (F00.1⁻¹).1 * v.1.1)).re := by
        dsimp only [s]
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        dsimp only
        rw [hhol_inv U₀₁, hhol_inv U₀₀]
        change (Matrix.trace (E01.1.1 * (F01.1⁻¹).1 * v.1.1)).re -
          (Matrix.trace (E00.1.1 * (F00.1⁻¹).1 * v.1.1)).re = _
        rw [hF_01, ← Complex.sub_re, ← Matrix.trace_sub]
        congr 2; simp [Matrix.sub_mul]
      rw [hlin]
      refine (abs_re_trace_le_sqrt_mul_frob_skcf _).trans ?_
      rw [frobNorm_unitary_mul_right _ v.1, frobNorm_unitary_mul_right _ F00.1⁻¹]
      nlinarith [hdE, Real.sqrt_nonneg (L.repDim : ℝ)]
    have hb4 : |s U₁₁ - s U₁₀| ≤ 4 * Real.sqrt (L.repDim : ℝ) * δ₂ := by
      have hlin : s U₁₁ - s U₁₀ =
          (Matrix.trace ((E01.1.1 - E00.1.1) * (F10.1⁻¹).1 * v.1.1)).re := by
        dsimp only [s]
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        dsimp only
        rw [hhol_inv U₁₁, hhol_inv U₁₀]
        change (Matrix.trace (E11.1.1 * (F11.1⁻¹).1 * v.1.1)).re -
          (Matrix.trace (E10.1.1 * (F10.1⁻¹).1 * v.1.1)).re = _
        rw [hE_11, hE_10, hF_11, ← Complex.sub_re, ← Matrix.trace_sub]
        congr 2; simp [Matrix.sub_mul]
      rw [hlin]
      refine (abs_re_trace_le_sqrt_mul_frob_skcf _).trans ?_
      rw [frobNorm_unitary_mul_right _ v.1, frobNorm_unitary_mul_right _ F10.1⁻¹]
      nlinarith [hdE, Real.sqrt_nonneg (L.repDim : ℝ)]
    have hbm : |(s U₁₁ - s U₁₀) - (s U₀₁ - s U₀₀)| ≤
        24 * Real.sqrt (L.repDim : ℝ) * δ₁ * δ₂ := by
      have hlin : (s U₁₁ - s U₁₀) - (s U₀₁ - s U₀₀) =
          (Matrix.trace ((E01.1.1 - E00.1.1) * ((F10.1⁻¹).1 - (F00.1⁻¹).1) * v.1.1)).re := by
        dsimp only [s]
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        dsimp only
        rw [hhol_inv U₁₁, hhol_inv U₁₀, hhol_inv U₀₁, hhol_inv U₀₀]
        change ((Matrix.trace (E11.1.1 * (F11.1⁻¹).1 * v.1.1)).re -
            (Matrix.trace (E10.1.1 * (F10.1⁻¹).1 * v.1.1)).re) -
          ((Matrix.trace (E01.1.1 * (F01.1⁻¹).1 * v.1.1)).re -
            (Matrix.trace (E00.1.1 * (F00.1⁻¹).1 * v.1.1)).re) = _
        rw [hE_11, hE_10, hF_11, hF_01, ← Complex.sub_re, ← Complex.sub_re, ← Complex.sub_re,
          ← Matrix.trace_sub, ← Matrix.trace_sub, ← Matrix.trace_sub]
        congr 2; simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]
      refine (abs_re_trace_le_sqrt_mul_frob_skcf _).trans ?_
      rw [frobNorm_unitary_mul_right _ v.1]
      have hprod : frobNorm ((E01.1.1 - E00.1.1) * ((F10.1⁻¹).1 - (F00.1⁻¹).1)) ≤
          (4 * δ₂) * (6 * δ₁) := by
        refine (frobNorm_mul_le _ _).trans ?_
        rw [hinv_frob]
        exact mul_le_mul hdE hdF (frobNorm_nonneg _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (L.repDim : ℝ))
      linarith [show Real.sqrt (L.repDim : ℝ) * (4 * δ₂ * (6 * δ₁)) =
        24 * Real.sqrt (L.repDim : ℝ) * δ₁ * δ₂ by ring]
    exact ⟨hb1, hb2, hb3, hb4, hbm⟩
  have havg : ∀ (g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ℝ) {C : ℝ},
      (∀ η ∈ faceOffsets4D ℓ.2, ∀ σ, |g η σ| ≤ C) →
      |(a / 192) * ∑ η ∈ faceOffsets4D ℓ.2,
        ∑ σ : Equiv.Perm (Fin 4), g η σ| ≤ |a| * C := by
    intro g C hg
    rw [abs_mul, abs_div, show |(192 : ℝ)| = 192 by norm_num]
    have hs : |∑ η ∈ faceOffsets4D ℓ.2,
        ∑ σ : Equiv.Perm (Fin 4), g η σ| ≤ 192 * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun η hη ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hg η hη σ)).trans_eq ?_
      have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
        intro μ_ℓ; fin_cases μ_ℓ <;> decide
      have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      simp only [Finset.sum_const, Finset.card_univ, h8 ℓ.2, h24, nsmul_eq_mul]
      push_cast; ring
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ |a| / 192)
    linarith
  have re_diff : ∀ U₁ U₂, act U₁ - act U₂ =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * v) -
          matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * v)) := fun U₁ U₂ ↦ by
    dsimp only [act]
    rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun η _ ↦ (Finset.sum_sub_distrib _ _).symm
  have re_mix : (act U₁₁ - act U₁₀) - (act U₀₁ - act U₀₀) =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((matrixPlaq L ((stapledPathHolonomy U₁₁ ℓ η σ)⁻¹ * v) -
            matrixPlaq L ((stapledPathHolonomy U₁₀ ℓ η σ)⁻¹ * v)) -
          (matrixPlaq L ((stapledPathHolonomy U₀₁ ℓ η σ)⁻¹ * v) -
            matrixPlaq L ((stapledPathHolonomy U₀₀ ℓ η σ)⁻¹ * v))) := by
    rw [re_diff U₁₁ U₁₀, re_diff U₀₁ U₀₀, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun η _ ↦ (Finset.sum_sub_distrib _ _).symm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [re_diff]; refine (havg _ fun η hη σ ↦ (hpath η hη σ).1).trans_eq (by ring)
  · rw [re_diff]; refine (havg _ fun η hη σ ↦ (hpath η hη σ).2.1).trans_eq (by ring)
  · rw [re_diff]; refine (havg _ fun η hη σ ↦ (hpath η hη σ).2.2.1).trans_eq (by ring)
  · rw [re_diff]; refine (havg _ fun η hη σ ↦ (hpath η hη σ).2.2.2.1).trans_eq (by ring)
  · rw [re_mix]; refine (havg _ fun η hη σ ↦ (hpath η hη σ).2.2.2.2).trans_eq (by ring)

private lemma log_probHaar_mixedDiff_le_skcf
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {W₀₀ W₁₀ W₀₁ W₁₁ : H → ℝ}
    (hc00 : Continuous W₀₀) (hc10 : Continuous W₁₀)
    (hc01 : Continuous W₀₁) (hc11 : Continuous W₁₁)
    {A_m B_m M_m R_A R_B : ℝ}
    (hA_nn : 0 ≤ A_m) (hB_nn : 0 ≤ B_m) (hRA : A_m ≤ R_A) (hRB : B_m ≤ R_B)
    (hA : ∀ v, |W₁₀ v - W₀₀ v| ≤ A_m ∧ |W₁₁ v - W₀₁ v| ≤ A_m)
    (hB : ∀ v, |W₀₁ v - W₀₀ v| ≤ B_m ∧ |W₁₁ v - W₁₀ v| ≤ B_m)
    (hM : ∀ v, |(W₁₁ v - W₁₀ v) - (W₀₁ v - W₀₀ v)| ≤ M_m) :
    let μ := probHaar H
    |((Real.log (∫ v, Real.exp (W₁₁ v) ∂μ) -
          Real.log (∫ v, Real.exp (W₁₀ v) ∂μ)) -
        (Real.log (∫ v, Real.exp (W₀₁ v) ∂μ) -
          Real.log (∫ v, Real.exp (W₀₀ v) ∂μ)))| ≤
      M_m + 4 * Real.exp (2 * (R_A + R_B)) * A_m * B_m := by
  intro μ
  have cint : ∀ {W : H → ℝ}, Continuous W → Integrable (fun v ↦ Real.exp (W v)) μ :=
    fun hW ↦ (Real.continuous_exp.comp hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have one_dir : ∀ {V₀₀ V₁₀ V₀₁ V₁₁ : H → ℝ},
      Continuous V₀₀ → Continuous V₁₀ → Continuous V₀₁ → Continuous V₁₁ →
      (∀ v, |V₁₀ v - V₀₀ v| ≤ A_m) →
      (∀ v, |V₀₁ v - V₀₀ v| ≤ B_m) →
      (∀ v, |(V₁₁ v - V₁₀ v) - (V₀₁ v - V₀₀ v)| ≤ M_m) →
      Real.log ((∫ v, Real.exp (V₁₁ v) ∂μ) * (∫ v, Real.exp (V₀₀ v) ∂μ) /
          ((∫ v, Real.exp (V₁₀ v) ∂μ) * (∫ v, Real.exp (V₀₁ v) ∂μ))) ≤
        M_m + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) := by
    intro V₀₀ V₁₀ V₀₁ V₁₁ c00 c10 c01 c11 gA gB gM
    have i00 := cint c00; have i10 := cint c10; have i01 := cint c01; have i11 := cint c11
    set Z₀₀ := ∫ v, Real.exp (V₀₀ v) ∂μ
    set Z₁₀ := ∫ v, Real.exp (V₁₀ v) ∂μ
    set Z₀₁ := ∫ v, Real.exp (V₀₁ v) ∂μ
    set Z₁₁ := ∫ v, Real.exp (V₁₁ v) ∂μ
    have hZ00 : 0 < Z₀₀ := integral_exp_pos i00
    have hZ10 : 0 < Z₁₀ := integral_exp_pos i10
    have hZ01 : 0 < Z₀₁ := integral_exp_pos i01
    have hZ11 : 0 < Z₁₁ := integral_exp_pos i11
    have hZ10_ge : Real.exp (-A_m) * Z₀₀ ≤ Z₁₀ := by
      rw [← integral_const_mul]
      refine integral_mono (i00.const_mul _) i10 fun v ↦ ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gA v)).1])
    have hZ10_le : Z₁₀ ≤ Real.exp A_m * Z₀₀ := by
      rw [← integral_const_mul]
      refine integral_mono i10 (i00.const_mul _) fun v ↦ ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gA v)).2])
    have hZ01_ge : Real.exp (-B_m) * Z₀₀ ≤ Z₀₁ := by
      rw [← integral_const_mul]
      refine integral_mono (i00.const_mul _) i01 fun v ↦ ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gB v)).1])
    have hZ01_le : Z₀₁ ≤ Real.exp B_m * Z₀₀ := by
      rw [← integral_const_mul]
      refine integral_mono i01 (i00.const_mul _) fun v ↦ ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gB v)).2])
    have iAB : Integrable (fun v ↦ Real.exp (V₁₀ v + V₀₁ v - V₀₀ v)) μ :=
      cint ((c10.add c01).sub c00)
    have h11_le : Z₁₁ ≤ Real.exp M_m *
        ∫ v, Real.exp (V₁₀ v + V₀₁ v - V₀₀ v) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono i11 (iAB.const_mul _) fun v ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gM v)).2])
    set I_AB := ∫ v, Real.exp (V₁₀ v + V₀₁ v - V₀₀ v) ∂μ
    have hcov_c : Continuous (fun v ↦ Real.exp (V₀₀ v) *
        (Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀) *
        (Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁)) :=
      ((Real.continuous_exp.comp c00).mul
        (((Real.continuous_exp.comp (c10.sub c00)).mul continuous_const).sub
          continuous_const)).mul
        (((Real.continuous_exp.comp (c01.sub c00)).mul continuous_const).sub
          continuous_const)
    have hcov_i : Integrable (fun v ↦ Real.exp (V₀₀ v) *
        (Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀) *
        (Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁)) μ :=
      hcov_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcov_eq : I_AB * Z₀₀ - Z₁₀ * Z₀₁ =
        (∫ v, Real.exp (V₀₀ v) *
          (Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀) *
          (Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁) ∂μ) / Z₀₀ := by
      have hid : (fun v ↦ Real.exp (V₀₀ v) *
          (Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀) *
          (Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁)) =
          fun v ↦ ((Z₀₀ ^ 2) * Real.exp (V₁₀ v + V₀₁ v - V₀₀ v) -
            (Z₀₀ * Z₀₁) * Real.exp (V₁₀ v)) -
            ((Z₀₀ * Z₁₀) * Real.exp (V₀₁ v) -
              (Z₁₀ * Z₀₁) * Real.exp (V₀₀ v)) := by
        funext v
        have e0 : Real.exp (V₀₀ v) * Real.exp (V₁₀ v - V₀₀ v) *
            Real.exp (V₀₁ v - V₀₀ v) =
            Real.exp (V₁₀ v + V₀₁ v - V₀₀ v) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e1 : Real.exp (V₀₀ v) * Real.exp (V₁₀ v - V₀₀ v) =
            Real.exp (V₁₀ v) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (V₀₀ v) * Real.exp (V₀₁ v - V₀₀ v) =
            Real.exp (V₀₁ v) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (Z₀₀ ^ 2) * e0 - (Z₀₀ * Z₀₁) * e1 - (Z₀₀ * Z₁₀) * e2
      have iL : Integrable
          (fun v ↦ (Z₀₀ ^ 2) * Real.exp (V₁₀ v + V₀₁ v - V₀₀ v) -
            (Z₀₀ * Z₀₁) * Real.exp (V₁₀ v)) μ :=
        (iAB.const_mul _).sub (i10.const_mul _)
      have iR : Integrable
          (fun v ↦ (Z₀₀ * Z₁₀) * Real.exp (V₀₁ v) -
            (Z₁₀ * Z₀₁) * Real.exp (V₀₀ v)) μ :=
        (i01.const_mul _).sub (i00.const_mul _)
      rw [hid, integral_sub iL iR,
        integral_sub (iAB.const_mul _) (i10.const_mul _),
        integral_sub (i01.const_mul _) (i00.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      change I_AB * Z₀₀ - Z₁₀ * Z₀₁ =
        (((Z₀₀ ^ 2) * I_AB - (Z₀₀ * Z₀₁) * Z₁₀) -
          ((Z₀₀ * Z₁₀) * Z₀₁ - (Z₁₀ * Z₀₁) * Z₀₀)) / Z₀₀
      rw [eq_div_iff hZ00.ne']; ring
    have hcov_le : I_AB * Z₀₀ - Z₁₀ * Z₀₁ ≤
        (Real.exp A_m - Real.exp (-A_m)) * (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2 := by
      rw [hcov_eq, div_le_iff₀ hZ00]
      refine (integral_mono hcov_i
        (i00.const_mul
          ((Real.exp A_m - Real.exp (-A_m)) *
            (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2))
        fun v ↦ ?_).trans_eq ?_
      · have ha1 : Real.exp (-A_m) ≤ Real.exp (V₁₀ v - V₀₀ v) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gA v)).1])
        have ha2 : Real.exp (V₁₀ v - V₀₀ v) ≤ Real.exp A_m :=
          Real.exp_le_exp.mpr (abs_le.mp (gA v)).2
        have hb1 : Real.exp (-B_m) ≤ Real.exp (V₀₁ v - V₀₀ v) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (gB v)).1])
        have hb2 : Real.exp (V₀₁ v - V₀₀ v) ≤ Real.exp B_m :=
          Real.exp_le_exp.mpr (abs_le.mp (gB v)).2
        have habsA : |Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀| ≤
            (Real.exp A_m - Real.exp (-A_m)) * Z₀₀ := by
          rw [abs_le]; constructor <;> nlinarith
        have habsB : |Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁| ≤
            (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ := by
          rw [abs_le]; constructor <;> nlinarith
        have hpr := mul_le_mul habsA habsB (abs_nonneg _)
          (mul_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -A_m ≤ A_m)]) hZ00.le)
        rw [← abs_mul] at hpr
        have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hpr)
          (Real.exp_pos (V₀₀ v)).le
        linarith [show Real.exp (V₀₀ v) *
            ((Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀) *
              (Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁)) =
          Real.exp (V₀₀ v) * (Real.exp (V₁₀ v - V₀₀ v) * Z₀₀ - Z₁₀) *
            (Real.exp (V₀₁ v - V₀₀ v) * Z₀₀ - Z₀₁) by ring,
          show Real.exp (V₀₀ v) *
            (((Real.exp A_m - Real.exp (-A_m)) * Z₀₀) *
              ((Real.exp B_m - Real.exp (-B_m)) * Z₀₀)) =
          ((Real.exp A_m - Real.exp (-A_m)) * (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2) *
            Real.exp (V₀₀ v) by ring]
      · rw [integral_const_mul]
    have hden_ge : Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 ≤ Z₁₀ * Z₀₁ := by
      have hp := mul_le_mul hZ10_ge hZ01_ge (by positivity) hZ10.le
      linarith [show (Real.exp (-A_m) * Z₀₀) * (Real.exp (-B_m) * Z₀₀) =
        Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 by ring]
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
    have hrat_AB : I_AB * Z₀₀ / (Z₁₀ * Z₀₁) ≤
        1 + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) := by
      rw [div_le_iff₀ (mul_pos hZ10 hZ01)]
      have hstep := mul_le_mul_of_nonneg_right hden_ge hnn2
      have hfacZ : (Real.exp A_m - Real.exp (-A_m)) *
            (Real.exp B_m - Real.exp (-B_m)) * Z₀₀ ^ 2 =
          Real.exp (-A_m) * Real.exp (-B_m) * Z₀₀ ^ 2 *
            ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) := by
        linear_combination Z₀₀ ^ 2 * hfac
      have hdistr :
          (1 + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) * (Z₁₀ * Z₀₁) =
            Z₁₀ * Z₀₁ +
              Z₁₀ * Z₀₁ * ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) := by
        ring
      linarith [hcov_le, hfacZ, hstep, hdistr]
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
    have hlog := Real.log_le_log (div_pos (mul_pos hZ11 hZ00) (mul_pos hZ10 hZ01)) hrat_full
    rw [Real.log_mul (Real.exp_pos M_m).ne' (by positivity), Real.log_exp] at hlog
    have hlog1 : Real.log (1 + (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1)) ≤
        (Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1) := by
      have h := Real.add_one_le_exp ((Real.exp (2 * A_m) - 1) * (Real.exp (2 * B_m) - 1))
      have hl := Real.log_le_log (by positivity) h
      rwa [Real.log_exp, add_comm] at hl
    linarith
  have hZ00 : 0 < ∫ v, Real.exp (W₀₀ v) ∂μ := integral_exp_pos (cint hc00)
  have hZ10 : 0 < ∫ v, Real.exp (W₁₀ v) ∂μ := integral_exp_pos (cint hc10)
  have hZ01 : 0 < ∫ v, Real.exp (W₀₁ v) ∂μ := integral_exp_pos (cint hc01)
  have hZ11 : 0 < ∫ v, Real.exp (W₁₁ v) ∂μ := integral_exp_pos (cint hc11)
  have hup1 := one_dir hc00 hc10 hc01 hc11 (fun v ↦ (hA v).1) (fun v ↦ (hB v).1) hM
  have hup2 := one_dir hc10 hc00 hc11 hc01
    (fun v ↦ by rw [abs_sub_comm]; exact (hA v).1) (fun v ↦ (hB v).2)
    (fun v ↦ by
      have heq : (W₀₁ v - W₀₀ v) - (W₁₁ v - W₁₀ v) =
          -((W₁₁ v - W₁₀ v) - (W₀₁ v - W₀₀ v)) := by ring
      rw [heq, abs_neg]; exact hM v)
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
    have hm := mul_le_mul hexpA hexpB
      (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * B_m)]) (by positivity)
    have hrew : (2 * Real.exp (2 * R_A) * A_m) * (2 * Real.exp (2 * R_B) * B_m) =
        4 * Real.exp (2 * (R_A + R_B)) * A_m * B_m := by
      have he : Real.exp (2 * R_A) * Real.exp (2 * R_B) = Real.exp (2 * (R_A + R_B)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination 4 * A_m * B_m * he
    linarith
  have hlog_fwd :
      (Real.log (∫ v, Real.exp (W₁₁ v) ∂μ) -
          Real.log (∫ v, Real.exp (W₁₀ v) ∂μ)) -
        (Real.log (∫ v, Real.exp (W₀₁ v) ∂μ) -
          Real.log (∫ v, Real.exp (W₀₀ v) ∂μ)) =
      Real.log ((∫ v, Real.exp (W₁₁ v) ∂μ) * (∫ v, Real.exp (W₀₀ v) ∂μ) /
        ((∫ v, Real.exp (W₁₀ v) ∂μ) * (∫ v, Real.exp (W₀₁ v) ∂μ))) := by
    rw [Real.log_div (mul_pos hZ11 hZ00).ne' (mul_pos hZ10 hZ01).ne',
      Real.log_mul hZ11.ne' hZ00.ne', Real.log_mul hZ10.ne' hZ01.ne']; ring
  have hlog_rev :
      -((Real.log (∫ v, Real.exp (W₁₁ v) ∂μ) -
            Real.log (∫ v, Real.exp (W₁₀ v) ∂μ)) -
          (Real.log (∫ v, Real.exp (W₀₁ v) ∂μ) -
            Real.log (∫ v, Real.exp (W₀₀ v) ∂μ))) =
      Real.log ((∫ v, Real.exp (W₀₁ v) ∂μ) * (∫ v, Real.exp (W₁₀ v) ∂μ) /
        ((∫ v, Real.exp (W₁₁ v) ∂μ) * (∫ v, Real.exp (W₀₀ v) ∂μ))) := by
    rw [Real.log_div (mul_pos hZ01 hZ10).ne' (mul_pos hZ11 hZ00).ne',
      Real.log_mul hZ01.ne' hZ10.ne', Real.log_mul hZ11.ne' hZ00.ne']; ring
  rw [mul_comm (∫ v, Real.exp (W₀₀ v) ∂μ) (∫ v, Real.exp (W₁₁ v) ∂μ)] at hup2
  rw [abs_le]
  exact ⟨by linarith [hlog_rev, hup2, hprod_le], by linarith [hlog_fwd, hup1, hprod_le]⟩

/-- **`SKCF1` (`stapledLinkKer_negLog_mixedDiff_le`).**
    Two-block mixed-difference bound on `-Real.log (stapledLinkKer ...)` across coarse link `ℓ`:
    whenever `δ₁ ≤ 2` and `δ₂ ≤ 2`, the mixed difference of `-log(stapledLinkKer)` is at
    most `48 * √d * |a| * (1 + 2 * √d * |a| * exp(40 * √d * |a|)) * δ₁ * δ₂`. -/
theorem stapledLinkKer_negLog_mixedDiff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a : ℝ) (ℓ : Link4D Nc)
    {U₀₀ U₁₀ U₀₁ U₁₁ : Link4D Nf → carrierRange L} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ₁_le : δ₁ ≤ 2) (hδ₂_le : δ₂ ≤ 2)
    (h1_move : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      frobNorm ((U₁₀ e).1.1 - (U₀₀ e).1.1) ≤ δ₁ ∧
      frobNorm ((U₁₁ e).1.1 - (U₀₁ e).1.1) ≤ δ₁)
    (h1_fix : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      U₁₀ e = U₀₀ e ∧ U₁₁ e = U₀₁ e)
    (h2_move : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      frobNorm ((U₀₁ e).1.1 - (U₀₀ e).1.1) ≤ δ₂ ∧
      frobNorm ((U₁₁ e).1.1 - (U₁₀ e).1.1) ≤ δ₂)
    (h2_fix : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      U₀₁ e = U₀₀ e ∧ U₁₁ e = U₁₀ e)
    (v₀ : carrierRange L) :
    let K := fun U ↦ -Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v₀)
    |(K U₁₁ - K U₁₀) - (K U₀₁ - K U₀₀)| ≤
      48 * Real.sqrt (L.repDim : ℝ) * |a| *
        (1 + 2 * Real.sqrt (L.repDim : ℝ) * |a| *
          Real.exp (40 * Real.sqrt (L.repDim : ℝ) * |a|)) * δ₁ * δ₂ := by
  intro K
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hact_c : ∀ U : Link4D Nf → carrierRange L,
      Continuous (fun v : carrierRange L ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v) := fun U ↦ by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun _ _ ↦ hs_c.comp (continuous_const.mul continuous_id))
  have hK_eq : ∀ U : Link4D Nf → carrierRange L,
      K U = -stapledLinkAct (matrixPlaq L) a U ℓ v₀ +
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ) := fun U ↦ by
    dsimp only [K]
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne'
      (stapledLinkNorm_pos (carrierRange L) hs_c a U ℓ).ne', Real.log_exp]
    ring
  have hbd := fun v ↦ stapledLinkAct_mixedDiff_le L hNf a ℓ hδ₁ hδ₂
    h1_move h1_fix h2_move h2_fix v
  set sd := Real.sqrt (L.repDim : ℝ)
  have hsd : 0 ≤ sd := Real.sqrt_nonneg _
  have hnorm_mix := log_probHaar_mixedDiff_le_skcf
    (hact_c U₀₀) (hact_c U₁₀) (hact_c U₀₁) (hact_c U₁₁)
    (A_m := 6 * sd * |a| * δ₁) (B_m := 4 * sd * |a| * δ₂)
    (M_m := 24 * sd * |a| * δ₁ * δ₂)
    (R_A := 12 * sd * |a|) (R_B := 8 * sd * |a|)
    (by positivity) (by positivity)
    (by nlinarith [hδ₁_le, mul_nonneg hsd (abs_nonneg a)])
    (by nlinarith [hδ₂_le, mul_nonneg hsd (abs_nonneg a)])
    (fun v ↦ (hbd v).1) (fun v ↦ (hbd v).2.1) (fun v ↦ (hbd v).2.2)
  have hact_mix := (hbd v₀).2.2
  have hsplit : (K U₁₁ - K U₁₀) - (K U₀₁ - K U₀₀) =
      -((stapledLinkAct (matrixPlaq L) a U₁₁ ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a U₁₀ ℓ v₀) -
          (stapledLinkAct (matrixPlaq L) a U₀₁ ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a U₀₀ ℓ v₀)) +
      ((Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₁₁ ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₁₀ ℓ)) -
          (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₀₁ ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₀₀ ℓ))) := by
    rw [hK_eq, hK_eq, hK_eq, hK_eq]; ring
  rw [hsplit]
  have hneg_mix :
      |-((stapledLinkAct (matrixPlaq L) a U₁₁ ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a U₁₀ ℓ v₀) -
          (stapledLinkAct (matrixPlaq L) a U₀₁ ℓ v₀ -
            stapledLinkAct (matrixPlaq L) a U₀₀ ℓ v₀))| ≤
        24 * sd * |a| * δ₁ * δ₂ := by
    rw [abs_neg]; exact hact_mix
  refine (abs_add_le _ _).trans ((add_le_add hneg_mix hnorm_mix).trans_eq ?_)
  have he : 2 * (12 * sd * |a| + 8 * sd * |a|) = 40 * sd * |a| := by ring
  rw [he]
  dsimp only [sd]
  ring

/-- **`SKCF2` (`stapledLinkKer_negLog_lip_le`).**
    Single-field Lipschitz bound on `-Real.log (stapledLinkKer ...)` with **zero exponential
    prefactor**: if `U₁` and `U₂` differ by at most `δ` on `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}`,
    then `|-log(stapledLinkKer ... U₁ ℓ v₀) - (-log(stapledLinkKer ... U₂ ℓ v₀))|`
    `≤ 20 * √d * |a| * δ`. -/
theorem stapledLinkKer_negLog_lip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a : ℝ) (ℓ : Link4D Nc)
    {U₁ U₂ : Link4D Nf → carrierRange L} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ)
    (v₀ : carrierRange L) :
    |(-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ v₀)) -
      (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₂ ℓ v₀))| ≤
      20 * Real.sqrt (L.repDim : ℝ) * |a| * δ := by
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hact_diff : ∀ v : carrierRange L,
      |stapledLinkAct (matrixPlaq L) a U₁ ℓ v -
        stapledLinkAct (matrixPlaq L) a U₂ ℓ v| ≤
        10 * Real.sqrt (L.repDim : ℝ) * |a| * δ := fun v ↦ by
    have hpt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        |matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * v) -
          matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * v)| ≤
          10 * Real.sqrt (L.repDim : ℝ) * δ := fun η hη σ ↦ by
      have hf := (startFactor_frob_diff_le_six_skcf L hNf ℓ hδ
        (fun e he ↦ hU e (Or.inl he)) hη σ).1
      have he : frobNorm ((stapledEndFactor U₁ ℓ η σ).1.1 -
          (stapledEndFactor U₂ ℓ η σ).1.1) ≤ 4 * δ :=
        (fwdTransPath_frob_diff_le_four_skcf L hNf (shiftSite4D ℓ.1 ℓ.2) hδ
          (fun e he' ↦ hU e (Or.inr he')) η σ).1
      have hinv : ∀ u₁ u₂ : Matrix.unitaryGroup (Fin L.repDim) ℂ,
          frobNorm ((u₁⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ).1 - (u₂⁻¹).1) =
            frobNorm (u₁.1 - u₂.1) := fun u₁ u₂ ↦ by
        change frobNorm (u₁.1ᴴ - u₂.1ᴴ) = _
        rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
      have hinv_c : ∀ u₁ u₂ : carrierRange L,
          frobNorm ((u₁⁻¹).1.1 - (u₂⁻¹).1.1) = frobNorm (u₁.1.1 - u₂.1.1) :=
        fun u₁ u₂ ↦ hinv u₁.1 u₂.1
      have hhol := frobNorm_sub_mul_carrier_skcf L
        (stapledStartFactor U₁ ℓ η σ) (stapledStartFactor U₂ ℓ η σ)
        (stapledEndFactor U₁ ℓ η σ)⁻¹ (stapledEndFactor U₂ ℓ η σ)⁻¹
      rw [hinv_c] at hhol
      have hlin : matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * v) -
          matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * v) =
          (Matrix.trace ((((stapledPathHolonomy U₁ ℓ η σ).1⁻¹).1 -
            ((stapledPathHolonomy U₂ ℓ η σ).1⁻¹).1) * v.1.1)).re := by
        unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
        dsimp only
        rw [← Complex.sub_re, ← Matrix.trace_sub]
        congr 2; simp [Matrix.sub_mul]
      rw [hlin]
      refine (abs_re_trace_le_sqrt_mul_frob_skcf _).trans ?_
      rw [frobNorm_unitary_mul_right _ v.1, hinv]
      have h10 : frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 -
          (stapledPathHolonomy U₂ ℓ η σ).1.1) ≤ 10 * δ := by
        change frobNorm
          ((stapledStartFactor U₁ ℓ η σ * (stapledEndFactor U₁ ℓ η σ)⁻¹).1.1 -
            (stapledStartFactor U₂ ℓ η σ * (stapledEndFactor U₂ ℓ η σ)⁻¹).1.1) ≤ _
        linarith
      nlinarith [Real.sqrt_nonneg (L.repDim : ℝ)]
    rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : |∑ η ∈ faceOffsets4D ℓ.2,
        (∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * v) -
          ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * v))| ≤
        192 * (10 * Real.sqrt (L.repDim : ℝ) * δ) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun η hη ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hpt η hη σ)).trans_eq ?_
      have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
        intro μ_ℓ; fin_cases μ_ℓ <;> decide
      have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      simp only [Finset.sum_const, Finset.card_univ, h8 ℓ.2, h24, nsmul_eq_mul]
      push_cast; ring
    rw [abs_mul, abs_div, show |(192 : ℝ)| = 192 by norm_num]
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ |a| / 192)
    linarith
  set L_a := 10 * Real.sqrt (L.repDim : ℝ) * |a| * δ
  have hact_c : ∀ U : Link4D Nf → carrierRange L,
      Integrable (fun v : carrierRange L ↦
        Real.exp (stapledLinkAct (matrixPlaq L) a U ℓ v)) (probHaar (carrierRange L)) :=
    fun U ↦ by
      have hc_u : Continuous (fun v : carrierRange L ↦
          stapledLinkAct (matrixPlaq L) a U ℓ v) := by
        simp_rw [stapledLinkAct_def]
        exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦ hs_c.comp
            (continuous_const.mul continuous_id))
      exact (Real.continuous_exp.comp hc_u).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hnorm_le1 : stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₁ ℓ ≤
      Real.exp L_a * stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₂ ℓ := by
    unfold stapledLinkNorm
    rw [← integral_const_mul]
    refine integral_mono (hact_c U₁) ((hact_c U₂).const_mul _) fun v ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hact_diff v)).2])
  have hnorm_le2 : stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₂ ℓ ≤
      Real.exp L_a * stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₁ ℓ := by
    unfold stapledLinkNorm
    rw [← integral_const_mul]
    refine integral_mono (hact_c U₂) ((hact_c U₁).const_mul _) fun v ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hact_diff v)).1])
  have hZ1 := stapledLinkNorm_pos (carrierRange L) hs_c a U₁ ℓ
  have hZ2 := stapledLinkNorm_pos (carrierRange L) hs_c a U₂ ℓ
  have hlog_abs : |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₁ ℓ) -
      Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₂ ℓ)| ≤ L_a := by
    rw [abs_le]
    have u1 := Real.log_le_log hZ1 hnorm_le1
    rw [Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp] at u1
    have u2 := Real.log_le_log hZ2 hnorm_le2
    rw [Real.log_mul (Real.exp_pos _).ne' hZ1.ne', Real.log_exp] at u2
    exact ⟨by linarith, by linarith⟩
  have hrew : (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ v₀)) -
      (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₂ ℓ v₀)) =
      -(stapledLinkAct (matrixPlaq L) a U₁ ℓ v₀ -
          stapledLinkAct (matrixPlaq L) a U₂ ℓ v₀) +
        (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₁ ℓ) -
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U₂ ℓ)) := by
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' hZ1.ne',
      Real.log_div (Real.exp_pos _).ne' hZ2.ne', Real.log_exp, Real.log_exp]
    ring
  rw [hrew]
  have hneg_act :
      |-(stapledLinkAct (matrixPlaq L) a U₁ ℓ v₀ -
          stapledLinkAct (matrixPlaq L) a U₂ ℓ v₀)| ≤ L_a := by
    rw [abs_neg]; exact hact_diff v₀
  refine (abs_add_le _ _).trans ((add_le_add hneg_act hlog_abs).trans_eq ?_)
  dsimp only [L_a]
  ring

/-- **`SKCF2` (`stapledLinkKer_diff_two_exteriors_lip_le`).**
    For any two exterior coarse values `v₀, v₁` and two exterior backgrounds `(U_a, U_b)` vs
    `(U_a', U_b')` whose shell-`0` links change identically by at most `δ` (while exterior links
    stay fixed inside each pair), the difference `h = K₁ - K₀` changes by at most
    `40 * √d * |a| * δ`. -/
theorem stapledLinkKer_diff_two_exteriors_lip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a : ℝ) (ℓ : Link4D Nc)
    {U₀ U₀' U₁ U₁' : Link4D Nf → carrierRange L} {δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      frobNorm ((U₀' e).1.1 - (U₀ e).1.1) ≤ δ)
    (h1 : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      frobNorm ((U₁' e).1.1 - (U₁ e).1.1) ≤ δ)
    (v₀ v₁ : carrierRange L) :
    |((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁' ℓ v₁) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀' ℓ v₀))) -
      (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ v₁) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ v₀))))| ≤
      40 * Real.sqrt (L.repDim : ℝ) * |a| * δ := by
  have b0 := stapledLinkKer_negLog_lip_le L hNf a ℓ hδ h0 v₀
  have b1 := stapledLinkKer_negLog_lip_le L hNf a ℓ hδ h1 v₁
  have hid : ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁' ℓ v₁) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀' ℓ v₀))) -
      (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ v₁) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ v₀)))) =
      ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁' ℓ v₁)) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ v₁))) -
      ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀' ℓ v₀)) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₀ ℓ v₀))) := by ring
  rw [hid, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [b0, b1]

/-!
## Section 2 (`SKCF3`): Prékopa–Leindler Split-Box Marginals & `ChainConvex`
-/

/-- **`SKCF3` (`midConvexOn_boxFreeEnergy_append_right`).**
    Integrating out the right coordinates `w ∈ [a, b]^{D₂}` (`a < b`) of a continuous jointly
    `κ`-midpoint-convex density `W` on `[a, b]^{D₁ + D₂}` (`0 ≤ κ`) preserves the **full**
    modulus `κ` on `[a, b]^{D₁}` (zero Schur loss). -/
theorem midConvexOn_boxFreeEnergy_append_right
    {D₁ D₂ : ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {W : (Fin (D₁ + D₂) → ℝ) → ℝ} (hW_c : Continuous W)
    (hW : MidConvexOn (D₁ + D₂) a b W κ) :
    MidConvexOn D₁ a b
      (fun y : Fin D₁ → ℝ ↦ boxFreeEnergy D₂ a b (fun w ↦ W (Fin.append y w))) κ := by
  intro y y' hy hy'
  have hym : ∀ j : Fin D₁, (y j + y' j) / 2 ∈ Set.Icc a b := fun j ↦
    ⟨by linarith [(hy j).1, (hy' j).1], by linarith [(hy j).2, (hy' j).2]⟩
  set S : ℝ := ∑ j : Fin D₁, (y j - y' j) ^ 2
  have hcy : ∀ y₀ : Fin D₁ → ℝ,
      Continuous (fun w : Fin D₂ → ℝ ↦ W (Fin.append y₀ w)) :=
    fun y₀ ↦ hW_c.comp ((continuous_append_pair D₁ D₂).comp
      ((continuous_const (y := y₀)).prodMk continuous_id))
  set g₁ : (Fin D₂ → ℝ) → ℝ := fun w ↦ Real.exp (-(W (Fin.append y w)))
  set g₂ : (Fin D₂ → ℝ) → ℝ := fun w' ↦ Real.exp (-(W (Fin.append y' w')))
  set g_m : (Fin D₂ → ℝ) → ℝ :=
    fun wm ↦ Real.exp (-(W (Fin.append (fun j ↦ (y j + y' j) / 2) wm)))
  have hg₁_c : Continuous g₁ := Real.continuous_exp.comp (hcy y).neg
  have hg₂_c : Continuous g₂ := Real.continuous_exp.comp (hcy y').neg
  have hgm_c : Continuous g_m := Real.continuous_exp.comp (hcy _).neg
  have hgm_mul_c : Continuous (fun wm ↦ Real.exp (-((κ / 8) * S)) * g_m wm) :=
    continuous_const.mul hgm_c
  have hpl := prekopa_leindler_box_pos_midpoint hlt D₂ hg₁_c hg₂_c
    hgm_mul_c
    (fun _ _ ↦ Real.exp_pos _) (fun _ _ ↦ Real.exp_pos _)
    (fun w w' hw hw' ↦ by
      have hz : ∀ k : Fin (D₁ + D₂), Fin.append y w k ∈ Set.Icc a b := fun k ↦ by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        cases s with
        | inl j => simp [hy j]
        | inr i => simp [hw i]
      have hz' : ∀ k : Fin (D₁ + D₂), Fin.append y' w' k ∈ Set.Icc a b := fun k ↦ by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        cases s with
        | inl j => simp [hy' j]
        | inr i => simp [hw' i]
      have hmid_app : (fun k : Fin (D₁ + D₂) ↦
          (Fin.append y w k + Fin.append y' w' k) / 2) =
          Fin.append (fun j ↦ (y j + y' j) / 2) (fun i ↦ (w i + w' i) / 2) := by
        funext k
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        cases s <;> simp
      have hsum_ge : S ≤ ∑ k : Fin (D₁ + D₂),
          (Fin.append y w k - Fin.append y' w' k) ^ 2 := by
        rw [← Equiv.sum_comp (finSumFinEquiv : Fin D₁ ⊕ Fin D₂ ≃ Fin (D₁ + D₂)),
          Fintype.sum_sum_type]
        have hl : (∑ j : Fin D₁, (Fin.append y w (finSumFinEquiv (Sum.inl j)) -
            Fin.append y' w' (finSumFinEquiv (Sum.inl j))) ^ 2) = S := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
        rw [hl]
        have hr : 0 ≤ ∑ i : Fin D₂, (Fin.append y w (finSumFinEquiv (Sum.inr i)) -
            Fin.append y' w' (finSumFinEquiv (Sum.inr i))) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      have hsc := hW _ _ hz hz'
      rw [hmid_app] at hsc
      have hsc' : W (Fin.append (fun j ↦ (y j + y' j) / 2) (fun i ↦ (w i + w' i) / 2)) ≤
          (W (Fin.append y w) + W (Fin.append y' w')) / 2 - (κ / 8) * S := by
        have hm := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ κ / 8)
        linarith
      dsimp only [g₁, g₂, g_m]
      rw [sqrt_exp_mul_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith))
  rw [boxIterIntegral_const_mul' hlt.le D₂ _ hgm_c] at hpl
  have hZ1 : 0 < boxIterIntegral D₂ a b g₁ := boxPartition_pos hlt (hcy y)
  have hZ2 : 0 < boxIterIntegral D₂ a b g₂ := boxPartition_pos hlt (hcy y')
  have hZm : 0 < boxIterIntegral D₂ a b g_m := boxPartition_pos hlt (hcy _)
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr (mul_pos hZ1 hZ2)) hpl
  rw [Real.log_sqrt (mul_pos hZ1 hZ2).le, Real.log_mul hZ1.ne' hZ2.ne',
    Real.log_mul (Real.exp_pos _).ne' hZm.ne', Real.log_exp] at hlog
  unfold boxFreeEnergy
  change -Real.log (boxIterIntegral D₂ a b g_m) ≤
    (-Real.log (boxIterIntegral D₂ a b g₁) + -Real.log (boxIterIntegral D₂ a b g₂)) / 2 -
      (κ / 8) * S
  linarith

/-- **`SKCF3` (`midConvexOn_boxFreeEnergy_append_left`).**
    Integrating out the left coordinates `y ∈ [a, b]^{D₁}` (`a < b`) of a continuous jointly
    `κ`-midpoint-convex density `W` on `[a, b]^{D₁ + D₂}` (`0 ≤ κ`) preserves the **full**
    modulus `κ` on `[a, b]^{D₂}`. -/
theorem midConvexOn_boxFreeEnergy_append_left
    {D₁ D₂ : ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {W : (Fin (D₁ + D₂) → ℝ) → ℝ} (hW_c : Continuous W)
    (hW : MidConvexOn (D₁ + D₂) a b W κ) :
    MidConvexOn D₂ a b
      (fun w : Fin D₂ → ℝ ↦ boxFreeEnergy D₁ a b (fun y ↦ W (Fin.append y w))) κ := by
  let swapEqv : Fin (D₂ + D₁) ≃ Fin (D₁ + D₂) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin D₂) (Fin D₁)).trans finSumFinEquiv)
  have hswap_app : ∀ (w : Fin D₂ → ℝ) (y : Fin D₁ → ℝ),
      (fun k : Fin (D₁ + D₂) ↦ Fin.append w y (swapEqv.symm k)) = Fin.append y w := by
    intro w y; funext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s with
    | inl j =>
        have hs : swapEqv.symm (finSumFinEquiv (Sum.inl j)) =
            finSumFinEquiv (Sum.inr j) := by
          apply swapEqv.injective
          rw [swapEqv.apply_symm_apply]
          change finSumFinEquiv (Sum.inl j) =
            finSumFinEquiv (Equiv.sumComm (Fin D₂) (Fin D₁)
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))))
          rw [finSumFinEquiv.symm_apply_apply]
          rfl
        rw [hs]; simp
    | inr i =>
        have hs : swapEqv.symm (finSumFinEquiv (Sum.inr i)) =
            finSumFinEquiv (Sum.inl i) := by
          apply swapEqv.injective
          rw [swapEqv.apply_symm_apply]
          change finSumFinEquiv (Sum.inr i) =
            finSumFinEquiv (Equiv.sumComm (Fin D₂) (Fin D₁)
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))))
          rw [finSumFinEquiv.symm_apply_apply]
          rfl
        rw [hs]; simp
  let W' : (Fin (D₂ + D₁) → ℝ) → ℝ := fun z ↦ W (fun k ↦ z (swapEqv.symm k))
  have hW'_c : Continuous W' :=
    hW_c.comp (continuous_pi fun k ↦ continuous_apply (swapEqv.symm k))
  have hW'_sc : MidConvexOn (D₂ + D₁) a b W' κ := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW (fun k ↦ z₁ (swapEqv.symm k)) (fun k ↦ z₂ (swapEqv.symm k))
      (fun k ↦ hz₁ (swapEqv.symm k)) (fun k ↦ hz₂ (swapEqv.symm k))
    have hnorm : (∑ k : Fin (D₁ + D₂), (z₁ (swapEqv.symm k) - z₂ (swapEqv.symm k)) ^ 2) =
        ∑ j : Fin (D₂ + D₁), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp swapEqv.symm (fun j ↦ (z₁ j - z₂ j) ^ 2)
    dsimp only [W']
    rwa [hnorm] at h1
  have hr := midConvexOn_boxFreeEnergy_append_right hlt hκ hW'_c hW'_sc
  have hfe : (fun w : Fin D₂ → ℝ ↦ boxFreeEnergy D₁ a b (fun y ↦ W' (Fin.append w y))) =
      fun w : Fin D₂ → ℝ ↦ boxFreeEnergy D₁ a b (fun y ↦ W (Fin.append y w)) := by
    funext w; congr 1; funext y; dsimp only [W']; rw [hswap_app]
  rwa [hfe] at hr

/-- **`SKCF3` (`chainConvex_of_joint_midConvexOn`).**
    Discharges `ChainConvex D a b κ A B t K C` (`Root 877`) across all `K : ℕ` from a single
    joint `MidConvexOn (flatDim D K) a b`
    `(fun z ↦ C (flatHead D K z) + flatLayeredDensity D A B K t z) κ`
    hypothesis (`a < b`, `0 ≤ κ`). -/
theorem chainConvex_of_joint_midConvexOn {D : ℕ → ℕ} {a b κ : ℝ}
    (hlt : a < b) (hκ : 0 ≤ κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) :
    ∀ (K : ℕ) {C : (Fin (D K) → ℝ) → ℝ},
      Continuous C →
      (∀ k < K,
        Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2) →
      MidConvexOn (flatDim D K) a b
        (fun z ↦ C (flatHead D K z) + flatLayeredDensity D A B K t z) κ →
      ChainConvex D a b κ A B t K C
  | 0, C, hCc, _, hW => ⟨hCc, hW⟩
  | K + 1, C, hCc, hAc, hW => by
      have hAc' : ∀ k < K,
          Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2 :=
        fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have hAK_c := hAc K (Nat.lt_succ_self K)
      have hflat_c : Continuous (flatLayeredDensity D A B (K + 1) t) :=
        continuous_flatLayeredDensity hBc (K + 1) hAc
      have hWK_c : Continuous
          (fun z : Fin (flatDim D (K + 1)) → ℝ ↦
            C (flatHead D (K + 1) z) + flatLayeredDensity D A B (K + 1) t z) :=
        (hCc.comp (continuous_flatHead D (K + 1))).add hflat_c
      have hLE_eq : ∀ (m : ℕ)
          (hm_c : ∀ k < m,
            Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
          (H_top : (Fin (D m) → ℝ) → ℝ) (hHc : Continuous H_top),
          boxFreeEnergy (flatDim D m) a b
            (fun w ↦ H_top (flatHead D m w) + flatLayeredDensity D A B m t w) =
          boxFreeEnergy (D m) a b
            (fun x ↦ H_top x + layeredExteriorV D a b A B m t x) := by
        intro m hm_c H_top hHc
        unfold boxFreeEnergy
        congr 1; congr 1
        have hrew1 : (fun w : Fin (flatDim D m) → ℝ ↦
            Real.exp (-(H_top (flatHead D m w) + flatLayeredDensity D A B m t w))) =
            fun w ↦ Real.exp (-H_top (flatHead D m w)) *
              Real.exp (-flatLayeredDensity D A B m t w) := by
          funext w; rw [neg_add, Real.exp_add]
        have hrew2 : (fun x : Fin (D m) → ℝ ↦
            Real.exp (-(H_top x + layeredExteriorV D a b A B m t x))) =
            fun x ↦ Real.exp (-H_top x) *
              Real.exp (-layeredExteriorV D a b A B m t x) := by
          funext x; rw [neg_add, Real.exp_add]
        rw [hrew1, hrew2]
        exact boxIterIntegral_flatLayered_eq hlt hBc m hm_c
          (fun x ↦ Real.exp (-H_top x)) (Real.continuous_exp.comp hHc.neg)
      have h1_mid : MidConvexOn (D (K + 1)) a b
          (fun y ↦ C y + layeredExteriorV D a b A B (K + 1) t y) κ := by
        have hr := midConvexOn_boxFreeEnergy_append_right hlt hκ hWK_c hW
        have hfe_eq : (fun y : Fin (D (K + 1)) → ℝ ↦
            boxFreeEnergy (flatDim D K) a b (fun w ↦
              C (flatHead D (K + 1) (Fin.append y w)) +
                flatLayeredDensity D A B (K + 1) t (Fin.append y w))) =
            fun y ↦ C y + layeredExteriorV D a b A B (K + 1) t y := by
          funext y
          have hpull : (fun w : Fin (flatDim D K) → ℝ ↦
              Real.exp (-(C (flatHead D (K + 1) (Fin.append y w)) +
                flatLayeredDensity D A B (K + 1) t (Fin.append y w)))) =
              fun w ↦ Real.exp (-C y) * Real.exp (-(A K y (flatHead D K w) +
                flatLayeredDensity D A B K t w)) := by
            funext w
            rw [flatHead_succ_append, flatLayeredDensity_succ_append,
              neg_add, Real.exp_add]
          have hw_c : Continuous (fun w : Fin (flatDim D K) → ℝ ↦
              Real.exp (-(A K y (flatHead D K w) + flatLayeredDensity D A B K t w))) :=
            Real.continuous_exp.comp
              (((hAK_c.comp ((continuous_const (y := y)).prodMk
                (continuous_flatHead D K))).add
                (continuous_flatLayeredDensity hBc K hAc')).neg)
          have hZ_pos : 0 < boxIterIntegral (flatDim D K) a b
              (fun w ↦ Real.exp (-(A K y (flatHead D K w) +
                flatLayeredDensity D A B K t w))) :=
            boxPartition_pos hlt
              ((hAK_c.comp ((continuous_const (y := y)).prodMk
                (continuous_flatHead D K))).add (continuous_flatLayeredDensity hBc K hAc'))
          have hstep1 : boxFreeEnergy (flatDim D K) a b (fun w ↦
              C (flatHead D (K + 1) (Fin.append y w)) +
                flatLayeredDensity D A B (K + 1) t (Fin.append y w)) =
              C y + boxFreeEnergy (flatDim D K) a b (fun w ↦
                A K y (flatHead D K w) + flatLayeredDensity D A B K t w) := by
            unfold boxFreeEnergy
            rw [hpull, boxIterIntegral_const_mul' hlt.le _ _ hw_c,
              Real.log_mul (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
            ring
          rw [hstep1, hLE_eq K hAc' (A K y)
            (hAK_c.comp ((continuous_const (y := y)).prodMk continuous_id))]
          rfl
        rwa [hfe_eq] at hr
      have h2_fib : ∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
          MidConvexOn (D K) a b (fun x ↦ A K y x + layeredExteriorV D a b A B K t x) κ := by
        intro y hy
        have hslice : MidConvexOn (flatDim D K) a b
            (fun w ↦ A K y (flatHead D K w) + flatLayeredDensity D A B K t w) κ := by
          intro w₁ w₂ hw₁ hw₂
          have hz₁ : ∀ idx : Fin (flatDim D (K + 1)),
              Fin.append y w₁ idx ∈ Set.Icc a b := by
            intro (idx : Fin (D (K + 1) + flatDim D K))
            obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
            cases s with
            | inl j => simp [hy j]
            | inr i => simp [hw₁ i]
          have hz₂ : ∀ idx : Fin (flatDim D (K + 1)),
              Fin.append y w₂ idx ∈ Set.Icc a b := by
            intro (idx : Fin (D (K + 1) + flatDim D K))
            obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
            cases s with
            | inl j => simp [hy j]
            | inr i => simp [hw₂ i]
          have hmid_app : (fun idx : Fin (flatDim D (K + 1)) ↦
              (Fin.append y w₁ idx + Fin.append y w₂ idx) / 2) =
              Fin.append y (fun i ↦ (w₁ i + w₂ i) / 2) := by
            funext (idx : Fin (D (K + 1) + flatDim D K))
            obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
            cases s with
            | inl j => simp
            | inr i => simp
          have hnorm : (∑ idx : Fin (flatDim D (K + 1)),
              (Fin.append y w₁ idx - Fin.append y w₂ idx) ^ 2) =
              ∑ i : Fin (flatDim D K), (w₁ i - w₂ i) ^ 2 := by
            change (∑ idx : Fin (D (K + 1) + flatDim D K),
              (Fin.append y w₁ idx - Fin.append y w₂ idx) ^ 2) = _
            rw [← Equiv.sum_comp (finSumFinEquiv :
                Fin (D (K + 1)) ⊕ Fin (flatDim D K) ≃ Fin (D (K + 1) + flatDim D K)),
              Fintype.sum_sum_type]
            have h0 : (∑ j : Fin (D (K + 1)),
                (Fin.append y w₁ (finSumFinEquiv (Sum.inl j)) -
                  Fin.append y w₂ (finSumFinEquiv (Sum.inl j))) ^ 2) = 0 :=
              Finset.sum_eq_zero fun _ _ ↦ by simp
            have h1 : (∑ i : Fin (flatDim D K),
                (Fin.append y w₁ (finSumFinEquiv (Sum.inr i)) -
                  Fin.append y w₂ (finSumFinEquiv (Sum.inr i))) ^ 2) =
                ∑ i : Fin (flatDim D K), (w₁ i - w₂ i) ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ by simp
            rw [h0, h1, zero_add]
          have hm := hW (Fin.append y w₁) (Fin.append y w₂) hz₁ hz₂
          rw [hmid_app, hnorm] at hm
          simp only [flatHead_succ_append, flatLayeredDensity_succ_append] at hm
          linarith
        cases K with
        | zero => exact hslice
        | succ m =>
            have hAc_m : ∀ k < m,
                Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
                  A k p.1 p.2 :=
              fun k hk ↦ hAc' k (Nat.lt_succ_of_lt hk)
            have hAm_c := hAc' m (Nat.lt_succ_self m)
            have hAKy_c : Continuous (A (m + 1) y) :=
              hAK_c.comp ((continuous_const (y := y)).prodMk continuous_id)
            have hWs_c : Continuous
                (fun w : Fin (flatDim D (m + 1)) → ℝ ↦
                  A (m + 1) y (flatHead D (m + 1) w) +
                    flatLayeredDensity D A B (m + 1) t w) :=
              (hAKy_c.comp (continuous_flatHead D (m + 1))).add
                (continuous_flatLayeredDensity hBc (m + 1) hAc')
            have hr := midConvexOn_boxFreeEnergy_append_right hlt hκ hWs_c hslice
            have hfe_eq : (fun x : Fin (D (m + 1)) → ℝ ↦
                boxFreeEnergy (flatDim D m) a b (fun u ↦
                  A (m + 1) y (flatHead D (m + 1) (Fin.append x u)) +
                    flatLayeredDensity D A B (m + 1) t (Fin.append x u))) =
                fun x ↦ A (m + 1) y x + layeredExteriorV D a b A B (m + 1) t x := by
              funext x
              have hpull : (fun u : Fin (flatDim D m) → ℝ ↦
                  Real.exp (-(A (m + 1) y (flatHead D (m + 1) (Fin.append x u)) +
                    flatLayeredDensity D A B (m + 1) t (Fin.append x u)))) =
                  fun u ↦ Real.exp (-A (m + 1) y x) *
                    Real.exp (-(A m x (flatHead D m u) +
                      flatLayeredDensity D A B m t u)) := by
                funext u
                rw [flatHead_succ_append, flatLayeredDensity_succ_append,
                  neg_add, Real.exp_add]
              have hu_c : Continuous (fun u : Fin (flatDim D m) → ℝ ↦
                  Real.exp (-(A m x (flatHead D m u) + flatLayeredDensity D A B m t u))) :=
                Real.continuous_exp.comp
                  (((hAm_c.comp ((continuous_const (y := x)).prodMk
                    (continuous_flatHead D m))).add
                    (continuous_flatLayeredDensity hBc m hAc_m)).neg)
              have hZu : 0 < boxIterIntegral (flatDim D m) a b
                  (fun u ↦ Real.exp (-(A m x (flatHead D m u) +
                    flatLayeredDensity D A B m t u))) :=
                boxPartition_pos hlt
                  ((hAm_c.comp ((continuous_const (y := x)).prodMk
                    (continuous_flatHead D m))).add
                    (continuous_flatLayeredDensity hBc m hAc_m))
              have hst : boxFreeEnergy (flatDim D m) a b (fun u ↦
                  A (m + 1) y (flatHead D (m + 1) (Fin.append x u)) +
                    flatLayeredDensity D A B (m + 1) t (Fin.append x u)) =
                  A (m + 1) y x + boxFreeEnergy (flatDim D m) a b (fun u ↦
                    A m x (flatHead D m u) + flatLayeredDensity D A B m t u) := by
                unfold boxFreeEnergy
                rw [hpull, boxIterIntegral_const_mul' hlt.le _ _ hu_c,
                  Real.log_mul (Real.exp_pos _).ne' hZu.ne', Real.log_exp]
                ring
              rw [hst, hLE_eq m hAc_m (A m x)
                (hAm_c.comp ((continuous_const (y := x)).prodMk continuous_id))]
              rfl
            rwa [hfe_eq] at hr
      set C_next : (Fin (D K) → ℝ) → ℝ :=
        fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x)
      have hCn_c : Continuous C_next := by
        dsimp only [C_next]
        unfold boxFreeEnergy
        have hj : Continuous (fun p : (Fin (D K) → ℝ) × (Fin (D (K + 1)) → ℝ) ↦
            Real.exp (-(C p.2 + A K p.2 p.1))) :=
          Real.continuous_exp.comp
            (((hCc.comp continuous_snd).add
              (hAK_c.comp (continuous_snd.prodMk continuous_fst))).neg)
        have hI : Continuous (fun x : Fin (D K) → ℝ ↦
            boxIterIntegral (D (K + 1)) a b (fun y ↦ Real.exp (-(C y + A K y x)))) :=
          continuous_boxIterIntegral_parameter (D (K + 1)) a b
            (F := fun x y ↦ Real.exp (-(C y + A K y x))) hj
        exact (hI.log fun x ↦ (boxPartition_pos hlt
          (hCc.add (hAK_c.comp (continuous_id.prodMk (continuous_const (y := x)))))).ne').neg
      have hleft := midConvexOn_boxFreeEnergy_append_left hlt hκ hWK_c hW
      have hleft_eq : (fun w : Fin (flatDim D K) → ℝ ↦
          boxFreeEnergy (D (K + 1)) a b (fun y ↦
            C (flatHead D (K + 1) (Fin.append y w)) +
              flatLayeredDensity D A B (K + 1) t (Fin.append y w))) =
          fun w ↦ C_next (flatHead D K w) + flatLayeredDensity D A B K t w := by
        funext w
        unfold boxFreeEnergy
        dsimp only [C_next]
        unfold boxFreeEnergy
        have hpull : (fun y : Fin (D (K + 1)) → ℝ ↦
            Real.exp (-(C (flatHead D (K + 1) (Fin.append y w)) +
              flatLayeredDensity D A B (K + 1) t (Fin.append y w)))) =
            fun y ↦ Real.exp (-flatLayeredDensity D A B K t w) *
              Real.exp (-(C y + A K y (flatHead D K w))) := by
          funext y
          rw [flatHead_succ_append, flatLayeredDensity_succ_append]
          have hr : -((C y) + (A K y (flatHead D K w) + flatLayeredDensity D A B K t w)) =
              (-flatLayeredDensity D A B K t w) + (-(C y + A K y (flatHead D K w))) := by ring
          rw [hr, Real.exp_add]
        have hy_c : Continuous (fun y : Fin (D (K + 1)) → ℝ ↦
            Real.exp (-(C y + A K y (flatHead D K w)))) :=
          Real.continuous_exp.comp
            ((hCc.add (hAK_c.comp (continuous_id.prodMk
              (continuous_const (y := flatHead D K w))))).neg)
        have hZy : 0 < boxIterIntegral (D (K + 1)) a b
            (fun y ↦ Real.exp (-(C y + A K y (flatHead D K w)))) :=
          boxPartition_pos hlt
            (hCc.add (hAK_c.comp (continuous_id.prodMk
              (continuous_const (y := flatHead D K w)))))
        rw [hpull, boxIterIntegral_const_mul' hlt.le _ _ hy_c,
          Real.log_mul (Real.exp_pos _).ne' hZy.ne', Real.log_exp]
        ring
      rw [hleft_eq] at hleft
      exact ⟨hCc, h1_mid, h2_fib,
        chainConvex_of_joint_midConvexOn hlt hκ hBc K hCn_c hAc' hleft⟩

/-!
## Section 3 (`SKCF4`): Sharp Global Slope, Multi-Shell Exterior Potential Decay, and Arbitrary
   Inner-Potential Bounded-Pickup Fading
-/

private lemma le_of_forall_pos_nat_add_div_skcf {X L C : ℝ}
    (h : ∀ N : ℕ, 0 < N → X ≤ L + C / (N : ℝ)) : X ≤ L := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt C 0 with hC | hC
  · have h1 := h 1 Nat.one_pos
    simp only [Nat.cast_one, div_one] at h1
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (C / (X - L))
    have hgap : 0 < X - L := sub_pos.mpr hlt
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := (div_pos hC hgap).trans hN
    have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_r
    have hCN : C / (N : ℝ) < X - L := by
      rw [div_lt_iff₀ hN_pos_r]
      have hm := (div_lt_iff₀ hgap).mp hN
      linarith
    linarith [h N hN_pos]

private lemma le_of_forall_pos_nat_exp_mul_skcf {X L R : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : ∀ M : ℕ, 0 < M → X ≤ Real.exp (R / (M : ℝ)) * L) : X ≤ L := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * R)
  refine le_of_forall_pos_nat_add_div_skcf (C := 2 * R * L) fun N hN ↦ ?_
  set M := N + K₀
  have hM_pos : 0 < M := Nat.add_pos_left hN K₀
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_add_right N K₀
  have h2R_lt : 2 * R < (M : ℝ) := by
    have hKM : (K₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_add_left K₀ N
    linarith
  set u := R / (M : ℝ)
  have hu_nn : 0 ≤ u := div_nonneg hR hMR_pos.le
  have hu_half : u < 1 / 2 := by
    dsimp [u]
    rw [div_lt_iff₀ hMR_pos]
    linarith
  have hexp := exp_sub_one_le_div (by linarith : u < 1)
  have hdiv2 : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - u)]
    nlinarith
  have hexp_mul : Real.exp u * L ≤ L + (2 * R * L) / (M : ℝ) := by
    have h1 : Real.exp u ≤ 1 + 2 * u := by linarith
    have hm := mul_le_mul_of_nonneg_right h1 hL
    have heq : (1 + 2 * u) * L = L + (2 * R * L) / (M : ℝ) := by
      dsimp [u]; ring
    rwa [heq] at hm
  refine (h M hM_pos).trans (hexp_mul.trans ?_)
  have hdiv_le : (2 * R * L) / (M : ℝ) ≤ (2 * R * L) / (N : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hNR_pos hNM
  linarith

private lemma abs_exp_sub_exp_le_max_skcf {u v R : ℝ}
    (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |Real.exp u - Real.exp v| ≤ Real.exp R * |u - v| := by
  have one_le : ∀ {x y : ℝ}, x ≤ y → y ≤ R →
      Real.exp y - Real.exp x ≤ Real.exp R * (y - x) := fun {x y} hxy hyR ↦ by
    have h1 := Real.add_one_le_exp (x - y)
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
    have he : Real.exp (x - y) * Real.exp y = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he] at hm
    have hsub : Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by nlinarith
    exact hsub.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyR) (by linarith))
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm (Real.exp u) (Real.exp v),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact one_le huv (abs_le.mp hv).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact one_le hvu (abs_le.mp hu).2

private lemma abs_log_sub_log_le_div_min_skcf {x y c : ℝ}
    (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have one_le : ∀ {a₁ a₂ : ℝ}, c ≤ a₂ → a₂ ≤ a₁ →
      Real.log a₁ - Real.log a₂ ≤ (a₁ - a₂) / c := fun {a₁ a₂} ha₂ hle ↦ by
    have ha₂_pos : 0 < a₂ := lt_of_lt_of_le hc ha₂
    have ha₁_pos : 0 < a₁ := lt_of_lt_of_le ha₂_pos hle
    have hlog : Real.log (a₁ / a₂) ≤ a₁ / a₂ - 1 := by
      have h := Real.add_one_le_exp (Real.log (a₁ / a₂))
      rw [Real.exp_log (div_pos ha₁_pos ha₂_pos)] at h
      linarith
    rw [Real.log_div ha₁_pos.ne' ha₂_pos.ne', div_sub_one ha₂_pos.ne'] at hlog
    exact hlog.trans (div_le_div_of_nonneg_left (by linarith) hc ha₂)
  rcases le_total y x with hyx | hxy
  · have hlog_nn : 0 ≤ Real.log x - Real.log y :=
      sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc hy) hyx)
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact one_le hy hyx
  · have hlog_nn : 0 ≤ Real.log y - Real.log x :=
      sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc hx) hxy)
    rw [abs_sub_comm (Real.log x) (Real.log y), abs_of_nonneg hlog_nn,
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact one_le hx hxy

/-- **`SKCF4` (`condMean_global_slope_of_sup_var`).**
    Eliminates the quadratic remainder `M * |y - y'|^2` from `condMean_local_slope` by `N`-step
    segment subdivision (`N → ∞`): if every fibre variance on `[a, b]^{D'}` is at most `V_max`,
    then `|F y - F y'| ≤ √((ℓ^2 / κ) * V_max) * |y - y'|` globally with prefactor `1`. -/
theorem condMean_global_slope_of_sup_var
    {D D' : ℕ} {a b κ ℓ Bu V_max : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ)
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {E₀ u : (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, Continuous fun x ↦ A y x + E₀ x)
    (hu : Continuous u)
    (hub : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |u x| ≤ Bu)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn D a b (fun x ↦ A y x + E₀ x) κ)
    (hA : ∀ y y' : Fin D' → ℝ,
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hvar : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2 ≤ V_max)
    (y y' : Fin D' → ℝ) (hy : ∀ j, y j ∈ Set.Icc a b) (hy' : ∀ j, y' j ∈ Set.Icc a b) :
    |boxProbExpect D a b (fun x ↦ A y x + E₀ x) u -
        boxProbExpect D a b (fun x ↦ A y' x + E₀ x) u| ≤
      Real.sqrt (ℓ ^ 2 / κ * V_max) * Real.sqrt (∑ j : Fin D', (y j - y' j) ^ 2) := by
  set F : (Fin D' → ℝ) → ℝ := fun z ↦ boxProbExpect D a b (fun x ↦ A z x + E₀ x) u
  set d2 : ℝ := ∑ j : Fin D', (y j - y' j) ^ 2
  set d : ℝ := Real.sqrt d2
  set S : ℝ := Real.sqrt (ℓ ^ 2 / κ * V_max)
  set M_c : ℝ := condMeanSlopeConst D' a b κ ℓ Bu
  refine le_of_forall_pos_nat_add_div_skcf (C := M_c * d2) fun N hN ↦ ?_
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : ℕ → Fin D' → ℝ := fun k j ↦ y' j + ((k : ℝ) / (N : ℝ)) * (y j - y' j)
  have hp0 : p 0 = y' := by funext j; simp [p]
  have hpN : p N = y := by
    funext j; dsimp only [p]; rw [div_self hNR_pos.ne']; ring
  have hp_mem : ∀ {k : ℕ}, k ≤ N → ∀ j, p k j ∈ Set.Icc a b := fun {k} hk j ↦ by
    have hs0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNR_pos.le
    have hs1 : (k : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNR_pos).mpr (by exact_mod_cast hk)
    dsimp only [p]
    constructor
    · nlinarith [(hy j).1, (hy' j).1, hs0, hs1]
    · nlinarith [(hy j).2, (hy' j).2, hs0, hs1]
  have hstep_bd : ∀ k ∈ Finset.range N,
      |F (p (k + 1)) - F (p k)| ≤ S * (d / (N : ℝ)) + M_c * (d2 / (N : ℝ) ^ 2) := by
    intro k hk
    have hlt_k : k < N := Finset.mem_range.mp hk
    have hloc := condMean_local_slope hlt hκ hℓ hc hu hsc hA hub
      (p (k + 1)) (p k) (hp_mem (Nat.succ_le_of_lt hlt_k)) (hp_mem (Nat.le_of_lt hlt_k))
    have hdiff_sq : (∑ j : Fin D', (p (k + 1) j - p k j) ^ 2) = d2 / (N : ℝ) ^ 2 := by
      have hcoord : ∀ j : Fin D', p (k + 1) j - p k j = (y j - y' j) / (N : ℝ) := fun j ↦ by
        dsimp only [p]; push_cast; ring
      simp_rw [hcoord, div_pow, ← Finset.sum_div]; rfl
    have hdiff_sqrt : Real.sqrt (∑ j : Fin D', (p (k + 1) j - p k j) ^ 2) = d / (N : ℝ) := by
      rw [hdiff_sq, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_sq hNR_pos.le]
    have hS_le : Real.sqrt (ℓ ^ 2 / κ *
          (boxProbExpect D a b (fun x ↦ A (p (k + 1)) x + E₀ x) (fun x ↦ u x ^ 2) -
            (boxProbExpect D a b (fun x ↦ A (p (k + 1)) x + E₀ x) u) ^ 2)) ≤ S :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (hvar (p (k + 1)) (hp_mem (Nat.succ_le_of_lt hlt_k)))
        (div_nonneg (sq_nonneg ℓ) hκ.le))
    dsimp only [F, M_c] at hloc ⊢
    rw [hdiff_sqrt, hdiff_sq] at hloc
    refine hloc.trans ?_
    have hm := mul_le_mul_of_nonneg_right hS_le
      (div_nonneg (Real.sqrt_nonneg d2) hNR_pos.le)
    linarith
  have htele : F y - F y' = ∑ k ∈ Finset.range N, (F (p (k + 1)) - F (p k)) := by
    rw [Finset.sum_range_sub (fun k ↦ F (p k)) N, hpN, hp0]
  change |F y - F y'| ≤ S * d + (M_c * d2) / (N : ℝ)
  rw [htele]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hstep_bd).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hNR_pos.ne']

private lemma condMeanV_ge_of_lower_skcf {D : ℕ → ℕ} {a b c : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hge : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → c ≤ h x) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      ∀ y : Fin (D n) → ℝ, (∀ j, y j ∈ Set.Icc a b) → c ≤ condMeanV D a b A B t h n y
  | 0, _, y, hy => hge y hy
  | n + 1, hAc, y, _ => by
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have ih := condMeanV_ge_of_lower_skcf hlt hBc hh hge n hAc'
      have hcu : Continuous (condMeanV D a b A B t h n) :=
        continuous_condMeanV hlt hBc hh n hAc'
      have hW : Continuous fun x : Fin (D n) → ℝ ↦
          A n y x + layeredExteriorV D a b A B n t x :=
        ((hAc n (Nat.lt_succ_self n)).comp
          ((continuous_const (y := y)).prodMk continuous_id)).add
          (continuous_layeredExteriorV hlt hBc n hAc')
      have hm := boxProbExpect_mono hlt hW (φ := fun _ ↦ c)
        (ψ := condMeanV D a b A B t h n) continuous_const hcu ih
      rwa [boxProbExpect_const hlt hW] at hm

/-- **`SKCF4` (`layeredExteriorV_sub_eq_neg_log_condMeanV`).**
    Exact multi-layer exponential-ratio identity: for any two exterior parameters `t₀, t₁` with
    continuous `B t₀` and `B t₁`, setting `u₀ x = exp(-(B t₁ x - B t₀ x))` gives
    `0 < condMeanV D a b A B t₀ u₀ n y` and
    `layeredExteriorV D a b A B n t₁ y - layeredExteriorV D a b A B n t₀ y =
      -log(condMeanV D a b A B t₀ u₀ n y)` across all `n : ℕ`. -/
theorem layeredExteriorV_sub_eq_neg_log_condMeanV
    {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t₀ t₁ : ℝ}
    (hB₀ : Continuous (B t₀)) (hB₁ : Continuous (B t₁)) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      let u₀ := fun x : Fin (D 0) → ℝ ↦ Real.exp (-(B t₁ x - B t₀ x))
      (∀ y : Fin (D n) → ℝ, 0 < condMeanV D a b A B t₀ u₀ n y) ∧
      (∀ y : Fin (D n) → ℝ,
        layeredExteriorV D a b A B n t₁ y - layeredExteriorV D a b A B n t₀ y =
          -Real.log (condMeanV D a b A B t₀ u₀ n y))
  | 0, _ => by
      refine ⟨fun x ↦ Real.exp_pos _, fun x ↦ ?_⟩
      change B t₁ x - B t₀ x = -Real.log (Real.exp (-(B t₁ x - B t₀ x)))
      rw [Real.log_exp]; ring
  | n + 1, hAc => by
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      obtain ⟨ih_pos, ih_eq⟩ :=
        layeredExteriorV_sub_eq_neg_log_condMeanV hlt hB₀ hB₁ n hAc'
      set u₀ : (Fin (D 0) → ℝ) → ℝ := fun x ↦ Real.exp (-(B t₁ x - B t₀ x))
      have hu₀_c : Continuous u₀ := Real.continuous_exp.comp (hB₁.sub hB₀).neg
      have hcu : Continuous (condMeanV D a b A B t₀ u₀ n) :=
        continuous_condMeanV hlt hB₀ hu₀_c n hAc'
      have hAn := hAc n (Nat.lt_succ_self n)
      have hLE₀ : Continuous (layeredExteriorV D a b A B n t₀) :=
        continuous_layeredExteriorV hlt hB₀ n hAc'
      have hLE₁ : Continuous (layeredExteriorV D a b A B n t₁) :=
        continuous_layeredExteriorV hlt hB₁ n hAc'
      have hpos_next : ∀ y : Fin (D (n + 1)) → ℝ,
          0 < condMeanV D a b A B t₀ u₀ (n + 1) y := fun y ↦ by
        have hW₀ : Continuous fun x : Fin (D n) → ℝ ↦
            A n y x + layeredExteriorV D a b A B n t₀ x :=
          (hAn.comp ((continuous_const (y := y)).prodMk continuous_id)).add hLE₀
        exact boxProbExpect_pos hlt hW₀ hcu fun x _ ↦ ih_pos x
      refine ⟨hpos_next, fun y ↦ ?_⟩
      have hW₀ : Continuous fun x : Fin (D n) → ℝ ↦
          A n y x + layeredExteriorV D a b A B n t₀ x :=
        (hAn.comp ((continuous_const (y := y)).prodMk continuous_id)).add hLE₀
      have hW₁ : Continuous fun x : Fin (D n) → ℝ ↦
          A n y x + layeredExteriorV D a b A B n t₁ x :=
        (hAn.comp ((continuous_const (y := y)).prodMk continuous_id)).add hLE₁
      have hZ₀ := boxPartition_pos hlt hW₀
      have hZ₁ := boxPartition_pos hlt hW₁
      have hint_eq : (fun x : Fin (D n) → ℝ ↦
          Real.exp (-(A n y x + layeredExteriorV D a b A B n t₁ x))) =
          fun x ↦ condMeanV D a b A B t₀ u₀ n x *
            Real.exp (-(A n y x + layeredExteriorV D a b A B n t₀ x)) := by
        funext x
        have hx := ih_eq x
        have h1 : -(A n y x + layeredExteriorV D a b A B n t₁ x) =
            Real.log (condMeanV D a b A B t₀ u₀ n x) +
              (-(A n y x + layeredExteriorV D a b A B n t₀ x)) := by linarith
        rw [h1, Real.exp_add, Real.exp_log (ih_pos x)]
      have hcm_eq : condMeanV D a b A B t₀ u₀ (n + 1) y =
          boxIterIntegral (D n) a b
            (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t₁ x))) /
          boxIterIntegral (D n) a b
            (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t₀ x))) := by
        change boxProbExpect (D n) a b _ _ = _
        unfold boxProbExpect
        rw [hint_eq]
      rw [layeredExteriorV_succ, layeredExteriorV_succ]
      unfold boxFreeEnergy
      rw [hcm_eq, Real.log_div hZ₁.ne' hZ₀.ne']
      ring

private lemma layeredExteriorV_add_const_skcf {D : ℕ → ℕ} {a b c : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₁ B₂ : ℝ → (Fin (D 0) → ℝ) → ℝ} {t₁ t₂ : ℝ}
    (hBc : Continuous (B₁ t₁))
    (hsh : ∀ x : Fin (D 0) → ℝ, B₂ t₂ x = B₁ t₁ x + c) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      ∀ y : Fin (D n) → ℝ,
        layeredExteriorV D a b A B₂ n t₂ y = layeredExteriorV D a b A B₁ n t₁ y + c
  | 0, _, y => hsh y
  | n + 1, hAc, y => by
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have ih := layeredExteriorV_add_const_skcf hlt hBc hsh n hAc'
      rw [layeredExteriorV_succ, layeredExteriorV_succ]
      unfold boxFreeEnergy
      have hpull : (fun x : Fin (D n) → ℝ ↦
          Real.exp (-(A n y x + layeredExteriorV D a b A B₂ n t₂ x))) =
          fun x ↦ Real.exp (-c) *
            Real.exp (-(A n y x + layeredExteriorV D a b A B₁ n t₁ x)) := by
        funext x
        rw [ih x]
        have hr : -(A n y x + (layeredExteriorV D a b A B₁ n t₁ x + c)) =
            (-c) + (-(A n y x + layeredExteriorV D a b A B₁ n t₁ x)) := by ring
        rw [hr, Real.exp_add]
      have hW₁_c : Continuous (fun x : Fin (D n) → ℝ ↦
          A n y x + layeredExteriorV D a b A B₁ n t₁ x) :=
        ((hAc n (Nat.lt_succ_self n)).comp
          ((continuous_const (y := y)).prodMk continuous_id)).add
          (continuous_layeredExteriorV hlt hBc n hAc')
      have hEW₁_c : Continuous (fun x : Fin (D n) → ℝ ↦
          Real.exp (-(A n y x + layeredExteriorV D a b A B₁ n t₁ x))) :=
        Real.continuous_exp.comp hW₁_c.neg
      have hZ₁ := boxPartition_pos hlt hW₁_c
      rw [hpull, boxIterIntegral_const_mul' hlt.le (D n) (Real.exp (-c)) hEW₁_c,
        Real.log_mul (Real.exp_pos (-c)).ne' hZ₁.ne', Real.log_exp]
      dsimp only
      ring

private lemma flatLayeredDensity_lin_comb_skcf {D : ℕ → ℕ} (c₀ s : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) :
    let B_lin : ℝ → (Fin (D 0) → ℝ) → ℝ :=
      fun t x ↦ (1 - t) * B 0 x + t * (B 1 x - c₀)
    ∀ (n : ℕ) (w : Fin (flatDim D n) → ℝ),
      flatLayeredDensity D A B_lin n s w =
        (1 - s) * flatLayeredDensity D A B n 0 w +
          s * flatLayeredDensity D A B n 1 w - s * c₀ := by
  intro B_lin n
  induction n with
  | zero =>
      intro w
      change (1 - s) * B 0 w + s * (B 1 w - c₀) =
        (1 - s) * B 0 w + s * B 1 w - s * c₀
      ring
  | succ m ih =>
      intro w
      change A m (flatHead D (m + 1) w) (flatHead D m (flatTail D m w)) +
          flatLayeredDensity D A B_lin m s (flatTail D m w) =
        (1 - s) * (A m (flatHead D (m + 1) w) (flatHead D m (flatTail D m w)) +
            flatLayeredDensity D A B m 0 (flatTail D m w)) +
          s * (A m (flatHead D (m + 1) w) (flatHead D m (flatTail D m w)) +
            flatLayeredDensity D A B m 1 (flatTail D m w)) - s * c₀
      rw [ih (flatTail D m w)]
      ring

/-- **`SKCF4` (`layeredExteriorV_two_exteriors_lip_decay`).**
    Sharp multi-shell exterior potential difference Lipschitz decay with **prefactor `1` and zero
    `exp(lam^2 / κ)` factor**: for any two exterior potentials `B 0` and `B 1` whose difference
    `B 1 - B 0` is `lam`-Lipschitz on `[a, b]^{D 0}`, if for every `y ∈ [a, b]^{D (K + 1)}` the
    `K + 1` outer layers `0, …, K` have joint midpoint-convexity modulus `κ > 0` at `t = 0` and
    at `t = 1` (zero convexity required on layer `K + 1`), then for all
    `y, y' ∈ [a, b]^{D (K + 1)}`:
    `|(LE₁ y - LE₀ y) - (LE₁ y' - LE₀ y')| ≤
      (ℓ * lam / κ) * √((ℓ^2 / (ℓ^2 + κ^2))^K) * |y - y'|`. -/
theorem layeredExteriorV_two_exteriors_lip_decay
    {D : ℕ → ℕ} {a b κ ℓ lam : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (K : ℕ)
    (hB₀ : Continuous (B 0)) (hB₁ : Continuous (B 1))
    (hB_lip : ∀ x x' : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(B 1 x - B 0 x) - (B 1 x' - B 0 x')| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - x' i) ^ 2))
    (hAc : ∀ k < K + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hA_lip : ∀ k < K + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hconv₀ : ∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (flatDim D K) a b
        (fun w ↦ A K y (flatHead D K w) + flatLayeredDensity D A B K 0 w) κ)
    (hconv₁ : ∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (flatDim D K) a b
        (fun w ↦ A K y (flatHead D K w) + flatLayeredDensity D A B K 1 w) κ)
    (y y' : Fin (D (K + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc a b) (hy' : ∀ j, y' j ∈ Set.Icc a b) :
    |((layeredExteriorV D a b A B (K + 1) 1 y -
          layeredExteriorV D a b A B (K + 1) 0 y) -
        (layeredExteriorV D a b A B (K + 1) 1 y' -
          layeredExteriorV D a b A B (K + 1) 0 y'))| ≤
      (ℓ * lam / κ) * Real.sqrt ((ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ K) *
        Real.sqrt (∑ j : Fin (D (K + 1)), (y j - y' j) ^ 2) := by
  let x₀ : Fin (D 0) → ℝ := fun _ ↦ a
  have hx₀ : ∀ i : Fin (D 0), x₀ i ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hlt.le⟩
  set c₀ : ℝ := B 1 x₀ - B 0 x₀
  let B_lin : ℝ → (Fin (D 0) → ℝ) → ℝ :=
    fun s x ↦ (1 - s) * B 0 x + s * (B 1 x - c₀)
  have hBlin_c : ∀ s : ℝ, Continuous (B_lin s) := fun s ↦
    (continuous_const.mul hB₀).add (continuous_const.mul (hB₁.sub continuous_const))
  let Δ : (Fin (D 0) → ℝ) → ℝ := fun x ↦ (B 1 x - B 0 x) - c₀
  set R_Δ : ℝ := lam * (Real.sqrt (D 0) * (b - a))
  have hR_nn : 0 ≤ R_Δ := by
    dsimp only [R_Δ]
    exact mul_nonneg hlam (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  have hΔ_bd : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |Δ x| ≤ R_Δ :=
    fun x hx ↦ by
      have h1 := hB_lip x x₀ hx hx₀
      have h0 : B 1 x₀ - B 0 x₀ = c₀ := rfl
      have hd := sqrt_sum_sq_sub_le_diam hlt.le hx₀ hx
      dsimp only [Δ, R_Δ]
      rw [h0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hd hlam)
  have hΔ_lip : ∀ x₁ x₂ : Fin (D 0) → ℝ,
      (∀ i, x₁ i ∈ Set.Icc a b) → (∀ i, x₂ i ∈ Set.Icc a b) →
      |Δ x₁ - Δ x₂| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x₁ i - x₂ i) ^ 2) :=
    fun x₁ x₂ hx₁ hx₂ ↦ by
      have hid : Δ x₁ - Δ x₂ = (B 1 x₁ - B 0 x₁) - (B 1 x₂ - B 0 x₂) := by
        dsimp only [Δ]; ring
      rw [hid]
      exact hB_lip x₁ x₂ hx₁ hx₂
  have hLE0_eq : ∀ z : Fin (D (K + 1)) → ℝ,
      layeredExteriorV D a b A B_lin (K + 1) 0 z =
        layeredExteriorV D a b A B (K + 1) 0 z := by
    have h0 : ∀ x, B_lin 0 x = B 0 x + 0 := fun x ↦ by dsimp only [B_lin]; ring
    intro z
    have h := layeredExteriorV_add_const_skcf hlt hB₀ h0 (K + 1) hAc z
    linarith
  have hLE1_eq : ∀ z : Fin (D (K + 1)) → ℝ,
      layeredExteriorV D a b A B_lin (K + 1) 1 z =
        layeredExteriorV D a b A B (K + 1) 1 z + (-c₀) := by
    have h1 : ∀ x, B_lin 1 x = B 1 x + (-c₀) := fun x ↦ by dsimp only [B_lin]; ring
    exact layeredExteriorV_add_const_skcf hlt hB₁ h1 (K + 1) hAc
  have hgoal_shift : ((layeredExteriorV D a b A B (K + 1) 1 y -
          layeredExteriorV D a b A B (K + 1) 0 y) -
        (layeredExteriorV D a b A B (K + 1) 1 y' -
          layeredExteriorV D a b A B (K + 1) 0 y')) =
      ((layeredExteriorV D a b A B_lin (K + 1) 1 y -
          layeredExteriorV D a b A B_lin (K + 1) 0 y) -
        (layeredExteriorV D a b A B_lin (K + 1) 1 y' -
          layeredExteriorV D a b A B_lin (K + 1) 0 y')) := by
    rw [hLE0_eq y, hLE0_eq y', hLE1_eq y, hLE1_eq y']
    ring
  rw [hgoal_shift]
  set q : ℝ := ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)
  have hq_nn : 0 ≤ q := div_nonneg (sq_nonneg ℓ) (by positivity)
  set L_out : ℝ := (ℓ * lam / κ) * Real.sqrt (q ^ K) *
    Real.sqrt (∑ j : Fin (D (K + 1)), (y j - y' j) ^ 2)
  have hL_nn : 0 ≤ L_out := by
    dsimp only [L_out]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hℓ hlam) hκ.le)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hAc_K : ∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
  have hAlip_K : ∀ k < K, ∀ y₁ y₂ : Fin (D (k + 1)) → ℝ,
      (∀ j, y₁ j ∈ Set.Icc a b) → (∀ j, y₂ j ∈ Set.Icc a b) →
      ∀ x₁ x₂ : Fin (D k) → ℝ,
      (∀ i, x₁ i ∈ Set.Icc a b) → (∀ i, x₂ i ∈ Set.Icc a b) →
      |(A k y₂ x₁ - A k y₁ x₁) - (A k y₂ x₂ - A k y₁ x₂)| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y₂ j - y₁ j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x₁ i - x₂ i) ^ 2) :=
    fun k hk ↦ hA_lip k (Nat.lt_succ_of_lt hk)
  have hAK_c := hAc K (Nat.lt_succ_self K)
  have hchain : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ z : Fin (D (K + 1)) → ℝ, (∀ j, z j ∈ Set.Icc a b) →
      ChainConvex D a b κ A B_lin s K (A K z) := fun {s} hs z hz ↦ by
    have hAz_c : Continuous (A K z) :=
      hAK_c.comp ((continuous_const (y := z)).prodMk continuous_id)
    refine chainConvex_of_joint_midConvexOn hlt hκ.le (hBlin_c s) K hAz_c hAc_K ?_
    intro w₁ w₂ hw₁ hw₂
    have c0 := hconv₀ z hz w₁ w₂ hw₁ hw₂
    have c1 := hconv₁ z hz w₁ w₂ hw₁ hw₂
    have hfl := flatLayeredDensity_lin_comb_skcf c₀ s A B K
    dsimp only at hfl ⊢
    rw [hfl w₁, hfl w₂, hfl (fun i ↦ (w₁ i + w₂ i) / 2)]
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    nlinarith [mul_le_mul_of_nonneg_left c0 hs1, mul_le_mul_of_nonneg_left c1 hs0]
  refine le_of_forall_pos_nat_exp_mul_skcf hL_nn (by positivity : 0 ≤ 2 * R_Δ) fun M hM ↦ ?_
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g : ℕ → ℝ := fun m ↦
    layeredExteriorV D a b A B_lin (K + 1) ((m : ℝ) / (M : ℝ)) y -
      layeredExteriorV D a b A B_lin (K + 1) ((m : ℝ) / (M : ℝ)) y'
  have hg0 : g 0 = layeredExteriorV D a b A B_lin (K + 1) 0 y -
      layeredExteriorV D a b A B_lin (K + 1) 0 y' := by
    dsimp only [g]; simp
  have hgM : g M = layeredExteriorV D a b A B_lin (K + 1) 1 y -
      layeredExteriorV D a b A B_lin (K + 1) 1 y' := by
    dsimp only [g]; rw [div_self hMR_pos.ne']
  have htele : (layeredExteriorV D a b A B_lin (K + 1) 1 y -
        layeredExteriorV D a b A B_lin (K + 1) 0 y) -
      (layeredExteriorV D a b A B_lin (K + 1) 1 y' -
        layeredExteriorV D a b A B_lin (K + 1) 0 y') =
      ∑ m ∈ Finset.range M, (g (m + 1) - g m) := by
    rw [Finset.sum_range_sub g M, hgM, hg0]; ring
  rw [htele]
  have hstep_m : ∀ m ∈ Finset.range M,
      |g (m + 1) - g m| ≤
        (Real.exp ((2 * R_Δ) / (M : ℝ)) * L_out) / (M : ℝ) := fun m hm ↦ by
    have hlt_m : m < M := Finset.mem_range.mp hm
    set s₀ : ℝ := (m : ℝ) / (M : ℝ)
    set s₁ : ℝ := ((m + 1 : ℕ) : ℝ) / (M : ℝ)
    have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg m) hMR_pos.le,
        (div_le_one hMR_pos).mpr (by exact_mod_cast hlt_m.le)⟩
    let u₀ : (Fin (D 0) → ℝ) → ℝ := fun x ↦ Real.exp (-(B_lin s₁ x - B_lin s₀ x))
    have hu₀_eq : ∀ x : Fin (D 0) → ℝ,
        u₀ x = Real.exp (-(Δ x / (M : ℝ))) := fun x ↦ by
      dsimp only [u₀, B_lin, Δ, s₀, s₁]
      congr 1; push_cast; field_simp [hMR_pos.ne']; ring
    have hu₀_c : Continuous u₀ :=
      Real.continuous_exp.comp ((hBlin_c s₁).sub (hBlin_c s₀)).neg
    have hu₀_bd : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
        |u₀ x| ≤ Real.exp (R_Δ / (M : ℝ)) := fun x hx ↦ by
      rw [hu₀_eq x, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hd := (abs_le.mp (hΔ_bd x hx)).1
      have hdiv : -(R_Δ / (M : ℝ)) ≤ Δ x / (M : ℝ) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hd hMR_pos.le
      linarith
    have hu₀_ge : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
        Real.exp (-(R_Δ / (M : ℝ))) ≤ u₀ x := fun x hx ↦ by
      rw [hu₀_eq x]
      refine Real.exp_le_exp.mpr ?_
      have hd := (abs_le.mp (hΔ_bd x hx)).2
      exact neg_le_neg (div_le_div_of_nonneg_right hd hMR_pos.le)
    set lam_m : ℝ := (lam / (M : ℝ)) * Real.exp (R_Δ / (M : ℝ))
    have hlam_m_nn : 0 ≤ lam_m := by positivity
    have hu₀_lip : ∀ x₁ x₂ : Fin (D 0) → ℝ,
        (∀ i, x₁ i ∈ Set.Icc a b) → (∀ i, x₂ i ∈ Set.Icc a b) →
        |u₀ x₁ - u₀ x₂| ≤
          lam_m * Real.sqrt (∑ i : Fin (D 0), (x₁ i - x₂ i) ^ 2) :=
      fun x₁ x₂ hx₁ hx₂ ↦ by
        rw [hu₀_eq x₁, hu₀_eq x₂]
        have ha1 : |-(Δ x₁ / (M : ℝ))| ≤ R_Δ / (M : ℝ) := by
          rw [abs_neg, abs_div, abs_of_pos hMR_pos]
          exact div_le_div_of_nonneg_right (hΔ_bd x₁ hx₁) hMR_pos.le
        have ha2 : |-(Δ x₂ / (M : ℝ))| ≤ R_Δ / (M : ℝ) := by
          rw [abs_neg, abs_div, abs_of_pos hMR_pos]
          exact div_le_div_of_nonneg_right (hΔ_bd x₂ hx₂) hMR_pos.le
        refine (abs_exp_sub_exp_le_max_skcf ha1 ha2).trans ?_
        have hsub : |-(Δ x₁ / (M : ℝ)) - (-(Δ x₂ / (M : ℝ)))| =
            |Δ x₁ - Δ x₂| / (M : ℝ) := by
          have hr : -(Δ x₁ / (M : ℝ)) - (-(Δ x₂ / (M : ℝ))) =
              -((Δ x₁ - Δ x₂) / (M : ℝ)) := by ring
          rw [hr, abs_neg, abs_div, abs_of_pos hMR_pos]
        rw [hsub]
        have hl := div_le_div_of_nonneg_right (hΔ_lip x₁ x₂ hx₁ hx₂) hMR_pos.le
        have hm' := mul_le_mul_of_nonneg_left hl (Real.exp_pos (R_Δ / (M : ℝ))).le
        dsimp only [lam_m]
        linarith [show Real.exp (R_Δ / (M : ℝ)) *
            ((lam * Real.sqrt (∑ i : Fin (D 0), (x₁ i - x₂ i) ^ 2)) / (M : ℝ)) =
          ((lam / (M : ℝ)) * Real.exp (R_Δ / (M : ℝ))) *
            Real.sqrt (∑ i : Fin (D 0), (x₁ i - x₂ i) ^ 2) by ring]
    have hvar_z : ∀ z : Fin (D (K + 1)) → ℝ, (∀ j, z j ∈ Set.Icc a b) →
        boxProbExpect (D K) a b
            (fun x ↦ A K z x + layeredExteriorV D a b A B_lin K s₀ x)
            (fun x ↦ (condMeanV D a b A B_lin s₀ u₀ K x) ^ 2) -
          (boxProbExpect (D K) a b
            (fun x ↦ A K z x + layeredExteriorV D a b A B_lin K s₀ x)
            (condMeanV D a b A B_lin s₀ u₀ K)) ^ 2 ≤
          q ^ K * (lam_m ^ 2 / κ) := fun z hz ↦
      condMeanV_variance_decay hlt hκ hℓ hlam_m_nn (hBlin_c s₀) hu₀_c hu₀_bd hu₀_lip
        K (A K z) hAc_K hAlip_K (hchain hs₀_mem z hz)
    have hLE_K_c : Continuous (layeredExteriorV D a b A B_lin K s₀) :=
      continuous_layeredExteriorV hlt (hBlin_c s₀) K hAc_K
    have hcm_K_c : Continuous (condMeanV D a b A B_lin s₀ u₀ K) :=
      continuous_condMeanV hlt (hBlin_c s₀) hu₀_c K hAc_K
    have hcm_K_bd := abs_condMeanV_le hlt (hBlin_c s₀) hu₀_c hu₀_bd K hAc_K
    have hfib_c : ∀ z : Fin (D (K + 1)) → ℝ,
        Continuous (fun x : Fin (D K) → ℝ ↦
          A K z x + layeredExteriorV D a b A B_lin K s₀ x) :=
      fun z ↦ (hAK_c.comp ((continuous_const (y := z)).prodMk continuous_id)).add hLE_K_c
    have hfib_sc : ∀ z : Fin (D (K + 1)) → ℝ, (∀ j, z j ∈ Set.Icc a b) →
        MidConvexOn (D K) a b
          (fun x ↦ A K z x + layeredExteriorV D a b A B_lin K s₀ x) κ := by
      intro z hz
      cases K with
      | zero => exact (hchain hs₀_mem z hz).2
      | succ K' => exact (hchain hs₀_mem z hz).2.1
    have hcm_slope := condMean_global_slope_of_sup_var hlt hκ hℓ hfib_c hcm_K_c hcm_K_bd
      hfib_sc (hA_lip K (Nat.lt_succ_self K)) hvar_z y y' hy hy'
    change |condMeanV D a b A B_lin s₀ u₀ (K + 1) y -
        condMeanV D a b A B_lin s₀ u₀ (K + 1) y'| ≤ _ at hcm_slope
    have hcm_ge : ∀ z : Fin (D (K + 1)) → ℝ, (∀ j, z j ∈ Set.Icc a b) →
        Real.exp (-(R_Δ / (M : ℝ))) ≤ condMeanV D a b A B_lin s₀ u₀ (K + 1) z :=
      condMeanV_ge_of_lower_skcf hlt (hBlin_c s₀) hu₀_c hu₀_ge (K + 1) hAc
    have hlog_id := (layeredExteriorV_sub_eq_neg_log_condMeanV hlt
      (hBlin_c s₀) (hBlin_c s₁) (K + 1) hAc).2
    have hgm_eq : g (m + 1) - g m =
        -(Real.log (condMeanV D a b A B_lin s₀ u₀ (K + 1) y) -
          Real.log (condMeanV D a b A B_lin s₀ u₀ (K + 1) y')) := by
      have hy1 := hlog_id y
      have hy2 := hlog_id y'
      dsimp only [g, s₀, s₁, u₀] at hy1 hy2 ⊢
      linarith
    rw [hgm_eq, abs_neg]
    have hlog_bd := abs_log_sub_log_le_div_min_skcf (Real.exp_pos _)
      (hcm_ge y hy) (hcm_ge y' hy')
    refine hlog_bd.trans ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    have hm1 := mul_le_mul_of_nonneg_right hcm_slope (Real.exp_pos (R_Δ / (M : ℝ))).le
    refine hm1.trans_eq ?_
    have hsq_fac : Real.sqrt (ℓ ^ 2 / κ * (q ^ K * (lam_m ^ 2 / κ))) =
        (ℓ * lam_m / κ) * Real.sqrt (q ^ K) := by
      have hrw : ℓ ^ 2 / κ * (q ^ K * (lam_m ^ 2 / κ)) =
          ((ℓ * lam_m / κ) ^ 2) * q ^ K := by
        field_simp [hκ.ne']
      rw [hrw, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg (mul_nonneg hℓ hlam_m_nn) hκ.le)]
    rw [hsq_fac]
    dsimp only [lam_m, L_out]
    have hexp2 : Real.exp (R_Δ / (M : ℝ)) * Real.exp (R_Δ / (M : ℝ)) =
        Real.exp ((2 * R_Δ) / (M : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination ((ℓ * lam / κ) * Real.sqrt (q ^ K) *
      Real.sqrt (∑ j : Fin (D (K + 1)), (y j - y' j) ^ 2) / (M : ℝ)) * hexp2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hstep_m).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hMR_pos.ne']

private lemma boxProbExpect_add_const_pot_skcf {D : ℕ} {a b : ℝ} (hlt : a < b) (c : ℝ)
    {W φ : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hφ : Continuous φ) :
    boxProbExpect D a b (fun z ↦ W z + c) φ = boxProbExpect D a b W φ := by
  unfold boxProbExpect
  have hE : Continuous fun z : Fin D → ℝ ↦ Real.exp (-W z) := Real.continuous_exp.comp hW.neg
  have hnum : (fun z : Fin D → ℝ ↦ φ z * Real.exp (-(W z + c))) =
      fun z ↦ Real.exp (-c) * (φ z * Real.exp (-W z)) := by
    funext z; rw [neg_add, Real.exp_add]; ring
  have hden : (fun z : Fin D → ℝ ↦ Real.exp (-(W z + c))) =
      fun z ↦ Real.exp (-c) * Real.exp (-W z) := by
    funext z; rw [neg_add, Real.exp_add]; ring
  rw [hnum, hden,
    boxIterIntegral_const_mul' (f := fun z ↦ φ z * Real.exp (-W z))
      hlt.le D (Real.exp (-c)) (hφ.mul hE),
    boxIterIntegral_const_mul' hlt.le D (Real.exp (-c)) hE,
    mul_div_mul_left _ _ (Real.exp_pos (-c)).ne']

/-- **`SKCF4` (`boxProbExpect_osc_tilt_response`).**
    Zero-convexity, zero-Lipschitz bounded-pickup tilt response: for **any** continuous potentials
    `W₀, W₁` on `[a, b]^D` whose difference `W₁ - W₀` has oscillation at most `Ω ≥ 0` on
    `[a, b]^D`, and **any** continuous pickup `G` with `|G y| ≤ B_G` on `[a, b]^D`,
    `|boxProbExpect D a b W₁ G - boxProbExpect D a b W₀ G| ≤ B_G * (exp(2 * Ω) - 1)`. -/
theorem boxProbExpect_osc_tilt_response
    {D : ℕ} {a b Ω B_G : ℝ} (hlt : a < b) (hΩ : 0 ≤ Ω) (hBG : 0 ≤ B_G)
    {W₀ W₁ G : (Fin D → ℝ) → ℝ}
    (hW₀ : Continuous W₀) (hW₁ : Continuous W₁) (hG : Continuous G)
    (hG_bd : ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ B_G)
    (hosc : ∀ y y' : Fin D → ℝ,
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      |(W₁ y - W₀ y) - (W₁ y' - W₀ y')| ≤ Ω) :
    |boxProbExpect D a b W₁ G - boxProbExpect D a b W₀ G| ≤
      B_G * (Real.exp (2 * Ω) - 1) := by
  let y₀ : Fin D → ℝ := fun _ ↦ a
  have hy₀ : ∀ j : Fin D, y₀ j ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hlt.le⟩
  set c₀ : ℝ := W₁ y₀ - W₀ y₀
  let W_s : (Fin D → ℝ) → ℝ := fun y ↦ W₁ y + (-c₀)
  have hWs_c : Continuous W_s := hW₁.add continuous_const
  have hWs_eq : boxProbExpect D a b W₁ G = boxProbExpect D a b W_s G := by
    have h := boxProbExpect_add_const_pot_skcf hlt (-c₀) hW₁ hG
    exact h.symm
  rw [hWs_eq]
  have hdiff_bd : ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      |-(W_s y - W₀ y)| ≤ Ω := fun y hy ↦ by
    rw [abs_neg]
    have h := hosc y y₀ hy hy₀
    have heq : W_s y - W₀ y = (W₁ y - W₀ y) - (W₁ y₀ - W₀ y₀) := by
      dsimp only [W_s, c₀]; ring
    rwa [heq]
  set m : ℝ := boxProbExpect D a b W₀ G
  have hm_bd : |m| ≤ B_G := by
    have h1 := boxProbExpect_mono hlt hW₀ (φ := fun _ ↦ -B_G) (ψ := G)
      continuous_const hG fun y hy ↦ (abs_le.mp (hG_bd y hy)).1
    rw [boxProbExpect_const hlt hW₀] at h1
    have h2 := boxProbExpect_mono hlt hW₀ (φ := G) (ψ := fun _ ↦ B_G)
      hG continuous_const fun y hy ↦ (abs_le.mp (hG_bd y hy)).2
    rw [boxProbExpect_const hlt hW₀] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  let u : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(W_s y - W₀ y))
  have hu_c : Continuous u := Real.continuous_exp.comp (hWs_c.sub hW₀).neg
  set q : ℝ := boxProbExpect D a b W₀ u
  have hq_ge : Real.exp (-Ω) ≤ q := by
    have hm := boxProbExpect_mono hlt hW₀ (φ := fun _ ↦ Real.exp (-Ω)) (ψ := u)
      continuous_const hu_c fun y hy ↦
        Real.exp_le_exp.mpr (abs_le.mp (hdiff_bd y hy)).1
    rwa [boxProbExpect_const hlt hW₀] at hm
  have hq_pos : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hq_ge
  set c_mid : ℝ := (Real.exp Ω + Real.exp (-Ω)) / 2
  have hgm_c : Continuous (fun y : Fin D → ℝ ↦ G y - m) := hG.sub continuous_const
  have hum_c : Continuous (fun y : Fin D → ℝ ↦ u y - c_mid) := hu_c.sub continuous_const
  have hmean0 : boxProbExpect D a b W₀ (fun y ↦ G y - m) = 0 := by
    rw [boxProbExpect_sub hW₀ hG continuous_const, boxProbExpect_const hlt hW₀]
    dsimp only [m]; ring
  have htilt_id : boxProbExpect D a b W_s G - m =
      boxProbExpect D a b W₀ (fun y ↦ (G y - m) * (u y - c_mid)) / q := by
    have h1 : boxProbExpect D a b W_s (fun y ↦ G y - m) =
        boxProbExpect D a b W_s G - m := by
      rw [boxProbExpect_sub hWs_c hG continuous_const, boxProbExpect_const hlt hWs_c]
    rw [← h1, boxProbExpect_tilt hlt hW₀ (W' := W_s) (φ := fun y ↦ G y - m)]
    congr 1
    have hsp : (fun y : Fin D → ℝ ↦ (G y - m) * u y) =
        fun y ↦ (G y - m) * (u y - c_mid) + c_mid * (G y - m) := by
      funext y; ring
    change boxProbExpect D a b W₀ (fun y ↦ (G y - m) * u y) = _
    rw [hsp,
      boxProbExpect_add (φ := fun y ↦ (G y - m) * (u y - c_mid))
        (ψ := fun y ↦ c_mid * (G y - m)) hW₀ (hgm_c.mul hum_c)
        (continuous_const.mul hgm_c),
      boxProbExpect_const_mul (φ := fun y ↦ G y - m) hW₀ hgm_c c_mid,
      hmean0, mul_zero, add_zero]
  set B_num : ℝ := B_G * (Real.exp Ω - Real.exp (-Ω))
  have hprod_bd : ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      |(G y - m) * (u y - c_mid)| ≤ B_num := fun y hy ↦ by
    have hg_2 : |G y - m| ≤ 2 * B_G :=
      (abs_sub _ _).trans (by linarith [hG_bd y hy, hm_bd])
    have hu_lo : Real.exp (-Ω) ≤ u y :=
      Real.exp_le_exp.mpr (abs_le.mp (hdiff_bd y hy)).1
    have hu_hi : u y ≤ Real.exp Ω :=
      Real.exp_le_exp.mpr (abs_le.mp (hdiff_bd y hy)).2
    have hu_mid : |u y - c_mid| ≤ (Real.exp Ω - Real.exp (-Ω)) / 2 := by
      dsimp only [c_mid]; rw [abs_le]; constructor <;> linarith
    rw [abs_mul]
    have hnn_u : 0 ≤ (Real.exp Ω - Real.exp (-Ω)) / 2 := by
      linarith [Real.exp_le_exp.mpr (by linarith : -Ω ≤ Ω)]
    have hm' := mul_le_mul hg_2 hu_mid (abs_nonneg _) (by positivity)
    dsimp only [B_num]
    linarith
  have hnum_abs : |boxProbExpect D a b W₀ (fun y ↦ (G y - m) * (u y - c_mid))| ≤ B_num := by
    have h1 := boxProbExpect_mono hlt hW₀ (φ := fun _ ↦ -B_num)
      (ψ := fun y ↦ (G y - m) * (u y - c_mid)) continuous_const (hgm_c.mul hum_c)
      fun y hy ↦ (abs_le.mp (hprod_bd y hy)).1
    rw [boxProbExpect_const hlt hW₀] at h1
    have h2 := boxProbExpect_mono hlt hW₀ (φ := fun y ↦ (G y - m) * (u y - c_mid))
      (ψ := fun _ ↦ B_num) (hgm_c.mul hum_c) continuous_const
      fun y hy ↦ (abs_le.mp (hprod_bd y hy)).2
    rw [boxProbExpect_const hlt hW₀] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  change |boxProbExpect D a b W_s G - m| ≤ _
  rw [htilt_id, abs_div, abs_of_pos hq_pos]
  have hB_nn : 0 ≤ B_num := by
    dsimp only [B_num]
    exact mul_nonneg hBG (by linarith [Real.exp_le_exp.mpr (by linarith : -Ω ≤ Ω)])
  refine (div_le_div_of_nonneg_right hnum_abs hq_pos.le).trans ?_
  refine (div_le_div_of_nonneg_left hB_nn (Real.exp_pos (-Ω)) hq_ge).trans_eq ?_
  dsimp only [B_num]
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have he : (Real.exp Ω - Real.exp (-Ω)) * Real.exp Ω = Real.exp (2 * Ω) - 1 := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    congr 1; congr 1; ring
  linear_combination B_G * he

/-- **`SKCF4` (`flatLayered_arbitraryInnerPot_boundedPickup_fading`).**
    Sharp exterior fading on `flatDim D (K + 1)` with **arbitrary non-convex continuous inner
    potential `J_in`** and **any bounded continuous pickup `|G| ≤ B_G`**: under joint
    `κ`-convexity of the `K + 1` outer layers `0, …, K` at `t = 0` and `t = 1`, setting
    `Ω = (ℓ * lam / κ) * √((ℓ^2 / (ℓ^2 + κ^2))^K) * (√(D (K + 1)) * (b - a))`,
    `|E_1[G(flatHead)] - E_0[G(flatHead)]| ≤ B_G * (exp(2 * Ω) - 1)`. -/
theorem flatLayered_arbitraryInnerPot_boundedPickup_fading
    {D : ℕ → ℕ} {a b κ ℓ lam B_G : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hBG : 0 ≤ B_G)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (K : ℕ)
    {J_in G : (Fin (D (K + 1)) → ℝ) → ℝ}
    (hJin : Continuous J_in) (hG : Continuous G)
    (hG_bd : ∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ B_G)
    (hB₀ : Continuous (B 0)) (hB₁ : Continuous (B 1))
    (hB_lip : ∀ x x' : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(B 1 x - B 0 x) - (B 1 x' - B 0 x')| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - x' i) ^ 2))
    (hAc : ∀ k < K + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hA_lip : ∀ k < K + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hconv₀ : ∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (flatDim D K) a b
        (fun w ↦ A K y (flatHead D K w) + flatLayeredDensity D A B K 0 w) κ)
    (hconv₁ : ∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (flatDim D K) a b
        (fun w ↦ A K y (flatHead D K w) + flatLayeredDensity D A B K 1 w) κ) :
    let Ω := (ℓ * lam / κ) * Real.sqrt ((ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ K) *
      (Real.sqrt (D (K + 1)) * (b - a))
    |boxProbExpect (flatDim D (K + 1)) a b
        (fun z ↦ J_in (flatHead D (K + 1) z) + flatLayeredDensity D A B (K + 1) 1 z)
        (fun z ↦ G (flatHead D (K + 1) z)) -
      boxProbExpect (flatDim D (K + 1)) a b
        (fun z ↦ J_in (flatHead D (K + 1) z) + flatLayeredDensity D A B (K + 1) 0 z)
        (fun z ↦ G (flatHead D (K + 1) z))| ≤
      B_G * (Real.exp (2 * Ω) - 1) := by
  intro Ω
  rw [boxProbExpect_flatLayered_head_eq hlt hB₁ (K + 1) hAc hJin hG,
    boxProbExpect_flatLayered_head_eq hlt hB₀ (K + 1) hAc hJin hG]
  have hΩ_nn : 0 ≤ Ω := by
    dsimp only [Ω]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg hℓ hlam) hκ.le) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  have hW₀_c : Continuous
      (fun y : Fin (D (K + 1)) → ℝ ↦ J_in y + layeredExteriorV D a b A B (K + 1) 0 y) :=
    hJin.add (continuous_layeredExteriorV hlt hB₀ (K + 1) hAc)
  have hW₁_c : Continuous
      (fun y : Fin (D (K + 1)) → ℝ ↦ J_in y + layeredExteriorV D a b A B (K + 1) 1 y) :=
    hJin.add (continuous_layeredExteriorV hlt hB₁ (K + 1) hAc)
  refine boxProbExpect_osc_tilt_response hlt hΩ_nn hBG hW₀_c hW₁_c hG hG_bd
    fun y y' hy hy' ↦ ?_
  have hcancel : ((J_in y + layeredExteriorV D a b A B (K + 1) 1 y) -
        (J_in y + layeredExteriorV D a b A B (K + 1) 0 y)) -
      ((J_in y' + layeredExteriorV D a b A B (K + 1) 1 y') -
        (J_in y' + layeredExteriorV D a b A B (K + 1) 0 y')) =
      (layeredExteriorV D a b A B (K + 1) 1 y -
        layeredExteriorV D a b A B (K + 1) 0 y) -
      (layeredExteriorV D a b A B (K + 1) 1 y' -
        layeredExteriorV D a b A B (K + 1) 0 y') := by ring
  rw [hcancel]
  have hlip := layeredExteriorV_two_exteriors_lip_decay hlt hκ hℓ hlam K
    hB₀ hB₁ hB_lip hAc hA_lip hconv₀ hconv₁ y y' hy hy'
  have hdiam : Real.sqrt (∑ j : Fin (D (K + 1)), (y j - y' j) ^ 2) ≤
      Real.sqrt (D (K + 1)) * (b - a) := by
    have hsym : (∑ j : Fin (D (K + 1)), (y j - y' j) ^ 2) =
        ∑ j : Fin (D (K + 1)), (y' j - y j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsym]
    exact sqrt_sum_sq_sub_le_diam hlt.le hy hy'
  refine hlip.trans ?_
  exact mul_le_mul_of_nonneg_left hdiam
    (mul_nonneg (div_nonneg (mul_nonneg hℓ hlam) hκ.le) (Real.sqrt_nonneg _))

end

end Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
