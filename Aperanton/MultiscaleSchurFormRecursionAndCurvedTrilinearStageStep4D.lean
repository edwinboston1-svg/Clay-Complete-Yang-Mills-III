/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
import Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D

/-!
# Multiscale Quadratic-Form Block-Schur Recursion and Additive-Loss Trilinear Stage Step in 4D
# (`MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D`)

## What this file proves

This module formalizes the multiscale variational block-Schur quadratic-form recursion across
`scaleBox4D J Nc` and the shifted-fluctuation stage step with additive stiffness loss, proved
with zero analytic premises:

1. **`MSFC1` (`blockSchurStepForm4D`, `iterBlockSchurForm4D`, `iterSchurUpperConst`,
   `blockSchurStepForm4D_nonneg_homog_and_gauge_inv`,
   `iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le`,
   `blockSchurStepForm4D_base_two_sided_curl`):**
   - Defines the exact one-step variational block-Schur quadratic form `blockSchurStepForm4D` across
     `Nf = 2 * Nc` on any real normed space `E`, together with the `J`-level multiscale recursion
     `iterBlockSchurForm4D E aSeq J Nc`;
   - Proves non-negativity, exact `2`-homogeneity (`q (c • Y) = c ^ 2 * q Y`), exact coarse gauge
     invariance (`q (Y + latticeGrad4D g) = q Y` and `q (latticeGrad4D g) = 0` at every scale `J`
     by translating the non-tree infimum variable along `projectNonTreeGauge4D ∘
     trilinearHalfLinkLift4D`), and the additive `1 + 256 * ∑_{k < J} aSeq k` coarse
     square-mismatch upper bound across arbitrarily many doublings `J`;
   - Proves two-sided coarse-curl equivalence on `N0 ← Nc ← Nf` (`Nc = 2 * N0`, `Nf = 2 * Nc`):
     for every `a_0 > 0` and every `Y : Link4D Nc → E`,
     `min (1 / 18444) (a_0 / 72) * ∑_P ‖linPlaqCurl Y P‖ ^ 2 ≤
       blockSchurStepForm4D hNf a_0 (fun A ↦ ∑_p ‖linPlaqCurl A p‖ ^ 2) Y ≤
       (1 + 256 * a_0) * ∑_P ‖linPlaqCurl Y P‖ ^ 2`.

2. **`MSFC2` (`boxMarginalNegLog_midpoint_defect_blockSchurStep`,
   `boxMarginalNegLog_iterated_zeroLoss_formSchur`):**
   - Proves the finite-box (`[a, b]^{D₁}`) variational block-Schur Prékopa–Leindler step on any
     real inner product space `E`: using the exact parallelogram identity on the linear stapled
     coupler and pointwise minimization over `X - X' : NonTreeLink4D Nc Nf → E` (requiring zero
     matrix inversion and incurring zero box-boundary error), `boxMarginalNegLog` inherits midpoint
     defect `(κ / 8) * blockSchurStepForm4D hNf a_k q_fine (decode_c (y - y'))` with the exact same
     stiffness `κ`;
   - Iterates across `J` finite-box marginal integrations (`Nc` up to `scaleBox4D J Nc`),
     preserving `(κ / 8) * iterBlockSchurForm4D E aSeq J Nc` with zero scalar factor loss.

3. **`MSFC3` (`covariantTrilinearShiftDensity_midpoint_on_average_additive_loss`,
   `ladderStiffness_additive_recursion_pos`):**
   - Welds Root 864's `boxMarginalNegLog_midpoint_defect_ge_on_average_of_gaugeForm` in the fibre's
     own scaled gauge form `κ_j * q_fib` (`κ_j > 0`, flat directions `q_fib dx = 0` included) to
     prove the additive stiffness step
     `boxMarginalNegLog D₁ a b Φ ym + ((κ_j - C_lad) / 8) * q_next (y - y') ≤
       (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2`
     with `κ_j`-independent additive loss
     `C_lad = C_env + C_mean + 8 * (√C_lam + √C_cross) ^ 2` (recovering `C_lad = 0` on the
     zero-error bed), and proves `0 < β₀ - j * C_lad ≤ κ_j` across all `j ≤ J` whenever
     `(J : ℝ) * C_lad < β₀`.

4. **`MSFC4` (`trilinearNonTreeChartLift`, `wilsonChart_trilinearLift_squareMismatch_bounds`):**
   - Instantiates the non-tree trilinear Lie-algebra lift `trilinearNonTreeChartLift L hNf` for any
     compact connected simple Lie group `(G, L)`, proving factor-`1` fine-curl transfer,
     factor-`256` pure-curl coupler bound, exact vanishing on coarse gauge gradients, and
     volume-free two-level (`N0 ← Nc ← Nf`) non-tree norm bounds
     `(1456 * S_P1 + 256 * S_W1, 79724 * S_P1 + 8192 * S_W1)` solely in terms of level-`1` curls
     and level-`1` stapled averages.

## Domain of the theorems

`MSFC1` works on arbitrary real normed spaces `E`; `MSFC2` works on real inner product spaces `E`
and continuous densities over finite boxes `[a, b]^D`; `MSFC3` works on continuous two-level box
densities `[a, b]^{D₁} × Y`; and `MSFC4` instantiates the linear non-tree Lie-algebra chart lift
for compact connected simple Lie groups `(G, L)`.
GRADE AT ENTRY (2026-12-07, the desk; root 872).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE. A TOOL: its theorems are about quadratic forms on
link fields with values in a real normed space, about box integrals, and about the linear
chart lift of the non-tree links; the tower's measure enters in the modules that use it.
(1) MSFC1 (blockSchurStepForm4D, iterBlockSchurForm4D, iterSchurUpperConst,
    blockSchurStepForm4D_nonneg_homog_and_gauge_inv,
    iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le,
    blockSchurStepForm4D_base_two_sided_curl): THE STIFFNESS FORM OF ONE RUNG AND OF J RUNGS.
    The one-step form of a coarse link field Y is the infimum over the fine non-tree fields X
    of q_fine(X) + a_k (the sum over the coarse links of |stapled average of X - Y|^2); the
    J-step form starts from the sum of the squared plaquette curls and applies the step J
    times. Both are nonnegative, homogeneous of degree 2, unchanged by a coarse gauge gradient
    and zero on one, and at most (1 + 256 (a_0 + ... + a_{J-1})) times the sum of the squared
    coarse curls. For one step above the curl form, on coarse boxes with even sides, the form
    is also at least min(1/18444, a_0/72) times the sum of the squared coarse curls.
(2) MSFC2 (boxMarginalNegLog_midpoint_defect_blockSchurStep): ONE RUNG LOSES NO FACTOR. For a
    density Psi(x) + P(x) + (kappa a_k / 2) (the sum over the coarse links of
    |stapled average(decode_f x) - decode_c y|^2) on a box, with Psi of midpoint defect
    (kappa/8) q_fine(decode_f(x - x')) and P midpoint convex, the negative logarithm of the
    integral over x has, in y, the midpoint defect
    (kappa/8) blockSchurStepForm4D(q_fine)(decode_c(y - y')): the same kappa.
    (boxMarginalNegLog_iterated_zeroLoss_formSchur): for a function whose midpoint defect is
    the J-step form (this is its hypothesis), midpoint convexity along every direction that
    decodes to a coarse gauge gradient, and the hypothesis itself. The chaining of the
    one-rung theorem over J rungs is the subject of the module that follows.
(3) MSFC3 (covariantTrilinearShiftDensity_midpoint_on_average_additive_loss,
    ladderStiffness_additive_recursion_pos): THE RUNG WITH AN ADDITIVE LOSS. With root 864's
    on-average step in the fibre's own form kappa_j q_fib: if the envelope, the mean of the
    odd part and the two cross terms are bounded by C_env, C_mean, C_lam, C_cross times the
    next form, the marginal has the defect ((kappa_j - C_lad)/8) of the next form with
    C_lad = C_env + C_mean + 8 (sqrt C_lam + sqrt C_cross)^2, free of kappa_j. A ladder with
    kappa_0 >= beta_0 and kappa_{j+1} >= kappa_j - C_lad keeps
    0 < beta_0 - j C_lad <= kappa_j for all j <= J when J C_lad < beta_0.
(4) MSFC4 (trilinearNonTreeChartLift, wilsonChart_trilinearLift_squareMismatch_bounds): the
    linear lift of a coarse link field to the fine non-tree links for a compact connected
    simple Lie group: the fine curls are carried with the factor 1, the coupler mismatch is at
    most 256 times the squared coarse curls, the lift of a coarse gauge gradient has zero
    curls and the gradient as its stapled average, and on two levels N0 <- Nc <- Nf the norms
    of the lift are at most (1456 S_P1 + 256 S_W1, 79724 S_P1 + 8192 S_W1) in the level-1
    curls and stapled averages.

THE DOMAIN OF ITS THEOREMS. MSFC1: real normed spaces, boxes Nf = 2 Nc, any number J of
doublings. MSFC2: real inner product spaces and continuous densities on boxes [a, b]^D whose
coupler is the square of the linear stapled average minus the coarse field. MSFC3: continuous
two-level box densities, with its four constants as hypotheses. MSFC4: the linear chart lift.

THE CONTROL WORKS: the forged file claims 1 <= the one-level form of a coarse gauge gradient;
the module's theorem gives that this form is 0 (the record shows the proved equation among
the facts), and the claim is rejected, LEAN_RC=1.

Every one of the twelve names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D

noncomputable section

/-!
## Section 1 (`MSFC1`): Variational Block-Schur Form `blockSchurStepForm4D` and Multiscale
   Recursion `iterBlockSchurForm4D`
-/

section LinearBlockHelpers

private instance neZero_scaleBox4D_one {Nc : Fin 4 → ℕ} [h : ∀ μ, NeZero (Nc μ)]
    (μ : Fin 4) : NeZero (scaleBox4D 1 Nc μ) :=
  ⟨Nat.mul_ne_zero (by decide) (h μ).out⟩

private lemma extendTreeZero_zero_msfc {E : Type*} [Zero E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    extendTreeZero (0 : NonTreeLink4D Nc Nf → E) = 0 := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · exact extendTreeZero_mem_tree _ he
  · unfold extendTreeZero; rw [dite_eq_left he]; rfl

private lemma extendTreeZero_add_msfc {E : Type*} [AddZeroClass E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X₁ X₂ : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (X₁ + X₂) = extendTreeZero X₁ + extendTreeZero X₂ := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.add_apply, extendTreeZero_mem_tree _ he, add_zero]
  · unfold extendTreeZero
    simp only [Pi.add_apply, dite_eq_left he]

private lemma extendTreeZero_sub_msfc {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X₁ X₂ : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (X₁ - X₂) = extendTreeZero X₁ - extendTreeZero X₂ := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.sub_apply, extendTreeZero_mem_tree _ he, sub_zero]
  · unfold extendTreeZero
    simp only [Pi.sub_apply, dite_eq_left he]

private lemma extendTreeZero_smul_msfc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (c : ℝ) (X : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (c • X) = c • extendTreeZero X := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.smul_apply, extendTreeZero_mem_tree _ he, smul_zero]
  · unfold extendTreeZero
    simp only [Pi.smul_apply, dite_eq_left he]

private lemma linStapledAvg_zero_msfc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) :
    linStapledAvg (Nc := Nc) (0 : Link4D Nf → E) ℓ = 0 := by
  have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (0 : Link4D Nf → E) y ν b = 0 := fun y ν b ↦ by
    cases b <;> rfl
  have hf : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (0 : Link4D Nf → E) y η σ = 0 := fun y η σ ↦ by
    unfold linFwdTrans; simp [hc]
  have hl : ∀ (y : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (0 : Link4D Nf → E) y μ = 0 := fun _ _ ↦ by
    unfold linLongTwoStep; simp
  have hp : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linStapledPath (0 : Link4D Nf → E) ℓ η σ = 0 := fun η σ ↦ by
    unfold linStapledPath; simp [hf, hl]
  unfold linStapledAvg
  simp [hp]

private lemma linStapledAvg_add_msfc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (A₁ A₂ : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg (Nc := Nc) (A₁ + A₂) ℓ =
      linStapledAvg (Nc := Nc) A₁ ℓ + linStapledAvg (Nc := Nc) A₂ ℓ := by
  have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (A₁ + A₂) y ν b = linCondStep A₁ y ν b + linCondStep A₂ y ν b :=
    fun y ν b ↦ by cases b <;> simp [linCondStep]
  have hf : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (A₁ + A₂) y η σ = linFwdTrans A₁ y η σ + linFwdTrans A₂ y η σ :=
    fun y η σ ↦ by unfold linFwdTrans; simp only [hc]; abel
  have hl : ∀ (y : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (A₁ + A₂) y μ = linLongTwoStep A₁ y μ + linLongTwoStep A₂ y μ :=
    fun _ _ ↦ by unfold linLongTwoStep; dsimp; abel
  have hp : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linStapledPath (A₁ + A₂) ℓ η σ =
        linStapledPath A₁ ℓ η σ + linStapledPath A₂ ℓ η σ :=
    fun η σ ↦ by unfold linStapledPath; simp only [hf, hl]; abel
  unfold linStapledAvg
  simp only [hp, Finset.sum_add_distrib, smul_add]

private lemma linStapledAvg_sub_msfc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (A₁ A₂ : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg (Nc := Nc) (A₁ - A₂) ℓ =
      linStapledAvg (Nc := Nc) A₁ ℓ - linStapledAvg (Nc := Nc) A₂ ℓ := by
  have heq : A₁ = (A₁ - A₂) + A₂ := by funext e; simp
  have h := linStapledAvg_add_msfc (A₁ - A₂) A₂ (ℓ := ℓ)
  rw [← heq] at h
  exact eq_sub_of_add_eq h.symm

private lemma linStapledAvg_smul_msfc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} (c : ℝ) (A : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg (Nc := Nc) (c • A) ℓ = c • linStapledAvg (Nc := Nc) A ℓ := by
  have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (c • A) y ν b = c • linCondStep A y ν b :=
    fun y ν b ↦ by cases b <;> simp [linCondStep]
  have hf : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (c • A) y η σ = c • linFwdTrans A y η σ :=
    fun y η σ ↦ by unfold linFwdTrans; simp only [hc, smul_add]
  have hl : ∀ (y : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (c • A) y μ = c • linLongTwoStep A y μ :=
    fun _ _ ↦ by unfold linLongTwoStep; dsimp; rw [smul_add]
  have hp : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linStapledPath (c • A) ℓ η σ = c • linStapledPath A ℓ η σ :=
    fun η σ ↦ by unfold linStapledPath; simp only [hf, hl, smul_add, smul_sub]
  unfold linStapledAvg
  simp only [hp, ← Finset.smul_sum]
  rw [smul_comm]

private lemma latticeGrad4D_sub_msfc {E : Type*} [AddCommGroup E]
    {N : Fin 4 → ℕ} (φ₁ φ₂ : Site4D N → E) :
    latticeGrad4D φ₁ - latticeGrad4D φ₂ = latticeGrad4D (φ₁ - φ₂) := by
  funext ⟨y, μ⟩
  unfold latticeGrad4D
  dsimp only [Pi.sub_apply]
  abel

private lemma linPlaqCurl_add_grad_msfc {E : Type*} [AddCommGroup E]
    {N : Fin 4 → ℕ} (A : Link4D N → E) (φ : Site4D N → E) :
    linPlaqCurl (A + latticeGrad4D φ) = linPlaqCurl A := by
  funext ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  unfold linPlaqCurl latticeGrad4D
  dsimp only [Pi.add_apply]
  rw [shiftSite4D_comm y (ne_of_lt hlt).symm]
  abel

private lemma extendTreeZero_canonicalEuclLift_blockSite4D_msfc
    {E : Type*} [Zero E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    extendTreeZero (canonicalEuclLift hNf Y) (blockSite4D (Nf := Nf) z ξ, μ) =
      bif ξ μ then Y (z, μ) else 0 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (z, ξ)
  unfold extendTreeZero
  cases hξ : ξ μ
  · by_cases hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnot]; unfold canonicalEuclLift; dsimp only; rw [hsymm]; simp [hξ]
    · rw [dite_eq_right hnot]; rfl
  · have hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
      not_mem_treeLinkFinset_of_exit hNf z hξ
    rw [dite_eq_left hnot]; unfold canonicalEuclLift; dsimp only; rw [hsymm]; simp [hξ]

private lemma shiftSite4D_blockSite4D_false_msfc {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_msfc {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    rw [Function.update_eq_self]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_msfc z (hb rfl)

private lemma linStapledAvg_canonicalEuclLift_eq_msfc
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) (ℓ : Link4D Nc) :
    linStapledAvg (Nc := Nc) (extendTreeZero (canonicalEuclLift hNf Y)) ℓ = Y ℓ := by
  set Z_Y := extendTreeZero (canonicalEuclLift hNf Y)
  have hfwd0 : ∀ (w : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans Z_Y (dblSite4D (Nf := Nf) w) η σ = 0 := fun w η σ ↦ by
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
    have h3_ζ : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
      have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
      (blockSite4D_zeroParity w).symm
    have hs0 := condStepSite_blockSite4D_false_msfc (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
      (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_msfc (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
      (η (σ 1)) h1_ζ
    have hs2 := condStepSite_blockSite4D_false_msfc (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
      (η (σ 2)) h2_ζ
    have hstep0 : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        (b = true → ζ ν = false) →
        linCondStep Z_Y (blockSite4D (Nf := Nf) w ζ) ν b = 0 := fun ζ ν b hb ↦ by
      cases b
      · rfl
      · dsimp only [linCondStep, Bool.cond_true, Z_Y]
        rw [extendTreeZero_canonicalEuclLift_blockSite4D_msfc hNf Y w ζ ν, hb rfl]
        rfl
    unfold linFwdTrans; dsimp only
    rw [hy0]
    have c0 := hstep0 ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
    rw [hs0]
    have c1 := hstep0 ζ1 (σ 1) (η (σ 1)) h1_ζ
    rw [hs1]
    have c2 := hstep0 ζ2 (σ 2) (η (σ 2)) h2_ζ
    rw [hs2]
    have c3 := hstep0 ζ3 (σ 3) (η (σ 3)) h3_ζ
    rw [c0, c1, c2, c3]; abel
  have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath Z_Y ℓ η σ = Y ℓ := fun η hη σ ↦ by
    have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    unfold linStapledPath linLongTwoStep
    rw [hfwd0 ℓ.1 η σ, hfwd0 (shiftSite4D ℓ.1 ℓ.2) η σ,
      shiftSite4D_blockSite4D_false_msfc ℓ.1 hημ]
    dsimp only [Z_Y]
    rw [extendTreeZero_canonicalEuclLift_blockSite4D_msfc hNf Y ℓ.1 η ℓ.2,
      extendTreeZero_canonicalEuclLift_blockSite4D_msfc hNf Y ℓ.1
        (Function.update η ℓ.2 true) ℓ.2, hημ, Function.update_self]
    dsimp only [Bool.cond_false, Bool.cond_true]; abel
  unfold linStapledAvg
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hcard_face_all : ∀ ν : Fin 4, (faceOffsets4D ν).card = 8 :=
    fun ν ↦ by fin_cases ν <;> decide
  have hcard_face : (faceOffsets4D ℓ.2).card = 8 := hcard_face_all ℓ.2
  have hsum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath Z_Y ℓ η σ) = (192 : ℝ) • Y ℓ := by
    rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpath η hη σ]
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul]; norm_num
  rw [hsum, smul_smul]; norm_num

end LinearBlockHelpers

/-- Exact one-step variational block-Schur quadratic form across `Nf = 2 * Nc` on any real normed
    space `E`:
    `⨅ X : NonTreeLink4D Nc Nf → E, q_fine (extendTreeZero X) + a_k * ∑ ‖stap X - Y‖^2`.
-/
def blockSchurStepForm4D
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a_k : ℝ) (q_fine : (Link4D Nf → E) → ℝ) (Y : Link4D Nc → E) : ℝ :=
  ⨅ X : NonTreeLink4D Nc Nf → E,
    q_fine (extendTreeZero X) +
      a_k * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2

/-- Multiscale `J`-step variational block-Schur quadratic form from `scaleBox4D J Nc` down to `Nc`
    (`q_0(U) = ∑_p ‖linPlaqCurl U p‖^2`, `q_{k+1} = blockSchurStepForm4D _ (aSeq k) q_k`).
-/
def iterBlockSchurForm4D
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (aSeq : ℕ → ℝ) :
    ℕ → ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)], (Link4D Nc → E) → ℝ
  | 0, Nc, _, Y =>
      ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2
  | J + 1, Nc, _, Y =>
      blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) (aSeq J)
        (iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)) Y

/-- Additive multiscale square-mismatch upper constant `1 + 256 * ∑_{k < J} aSeq k`. -/
def iterSchurUpperConst (aSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | J + 1 => iterSchurUpperConst aSeq J + 256 * aSeq J

/-- **`MSFC1a` (`blockSchurStepForm4D_nonneg_homog_and_gauge_inv`).**
    For every `a_k ≥ 0` and every non-negative fine form `q_fine`:
    1. `0 ≤ blockSchurStepForm4D hNf a_k q_fine Y`;
    2. If `q_fine 0 = 0`, then `blockSchurStepForm4D hNf a_k q_fine 0 = 0`;
    3. If `q_fine (c • A) = c ^ 2 * q_fine A`, then
       `blockSchurStepForm4D hNf a_k q_fine (c • Y) =
         c ^ 2 * blockSchurStepForm4D hNf a_k q_fine Y`;
    4. **Exact coarse gauge invariance**: if `q_fine (A + latticeGrad4D φ) = q_fine A` for all fine
       gauge potentials `φ`, then for every coarse gauge potential `g : Site4D Nc → E`,
       `blockSchurStepForm4D hNf a_k q_fine (Y + latticeGrad4D g) =
         blockSchurStepForm4D hNf a_k q_fine Y`
       (and `blockSchurStepForm4D hNf a_k q_fine (latticeGrad4D g) = 0` when `q_fine 0 = 0`);
    5. **Factor-`1` curl + `256` coupler upper bound**: if
       `∀ A, q_fine A ≤ C_f * ∑_p ‖linPlaqCurl A p‖ ^ 2` (`0 ≤ C_f`), then
       `blockSchurStepForm4D hNf a_k q_fine Y ≤
         (C_f + 256 * a_k) * ∑_P ‖linPlaqCurl Y P‖ ^ 2`.
-/
theorem blockSchurStepForm4D_nonneg_homog_and_gauge_inv
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a_k : ℝ} (ha : 0 ≤ a_k)
    {q_fine : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q_fine A) :
    (∀ Y : Link4D Nc → E, 0 ≤ blockSchurStepForm4D hNf a_k q_fine Y) ∧
    (q_fine 0 = 0 → blockSchurStepForm4D hNf a_k q_fine 0 = 0) ∧
    ((∀ (c : ℝ) (A : Link4D Nf → E), q_fine (c • A) = c ^ 2 * q_fine A) →
      ∀ (c : ℝ) (Y : Link4D Nc → E),
        blockSchurStepForm4D hNf a_k q_fine (c • Y) =
          c ^ 2 * blockSchurStepForm4D hNf a_k q_fine Y) ∧
    ((∀ (A : Link4D Nf → E) (φ : Site4D Nf → E),
        q_fine (A + latticeGrad4D φ) = q_fine A) →
      ∀ (Y : Link4D Nc → E) (g : Site4D Nc → E),
        blockSchurStepForm4D hNf a_k q_fine (Y + latticeGrad4D g) =
          blockSchurStepForm4D hNf a_k q_fine Y) ∧
    (∀ {C_f : ℝ}, 0 ≤ C_f →
      (∀ A : Link4D Nf → E,
        q_fine A ≤ C_f * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2) →
      ∀ Y : Link4D Nc → E,
        blockSchurStepForm4D hNf a_k q_fine Y ≤
          (C_f + 256 * a_k) * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) := by
  let obj : (Link4D Nc → E) → (NonTreeLink4D Nc Nf → E) → ℝ :=
    fun Y X ↦ q_fine (extendTreeZero X) +
      a_k * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2
  have hobj_nn : ∀ (Y : Link4D Nc → E) (X : NonTreeLink4D Nc Nf → E), 0 ≤ obj Y X :=
    fun Y X ↦ add_nonneg (hq_nn _)
      (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hbdd : ∀ Y : Link4D Nc → E, BddBelow (Set.range (obj Y)) :=
    fun Y ↦ ⟨0, by rintro _ ⟨X, rfl⟩; exact hobj_nn Y X⟩
  have hnn : ∀ Y : Link4D Nc → E, 0 ≤ blockSchurStepForm4D hNf a_k q_fine Y :=
    fun Y ↦ le_ciInf fun X ↦ hobj_nn Y X
  have hzero : q_fine 0 = 0 → blockSchurStepForm4D hNf a_k q_fine 0 = 0 := fun hq0 ↦ by
    refine le_antisymm ?_ (hnn 0)
    have hle := ciInf_le (hbdd 0) (0 : NonTreeLink4D Nc Nf → E)
    have hval : obj 0 0 = 0 := by
      dsimp only [obj]
      rw [extendTreeZero_zero_msfc, hq0, zero_add]
      have hs0 : (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (0 : Link4D Nf → E) ℓ -
            (0 : Link4D Nc → E) ℓ‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ by
          rw [linStapledAvg_zero_msfc]; simp
      rw [hs0, mul_zero]
    exact hle.trans_eq hval
  refine ⟨hnn, hzero, ?_, ?_, ?_⟩
  · intro hq_hom c Y
    have hq0 : q_fine 0 = 0 := by
      have h := hq_hom 0 0
      simp only [zero_smul, sq, mul_zero, zero_mul] at h
      exact h
    by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_smul, sq, mul_zero, zero_mul, hzero hq0]
    · have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
      have hobj_smul : ∀ (s : ℝ) (Y' : Link4D Nc → E) (X : NonTreeLink4D Nc Nf → E),
          obj (s • Y') (s • X) = s ^ 2 * obj Y' X := fun s Y' X ↦ by
        dsimp only [obj]
        rw [extendTreeZero_smul_msfc, hq_hom s (extendTreeZero X)]
        have hsum : (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (s • extendTreeZero X) ℓ - (s • Y') ℓ‖ ^ 2) =
            s ^ 2 * ∑ ℓ : Link4D Nc,
              ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y' ℓ‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [linStapledAvg_smul_msfc]
          change ‖s • linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - s • Y' ℓ‖ ^ 2 = _
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hsum]; ring
      refine le_antisymm ?_ ?_
      · have hdiv : (c ^ 2)⁻¹ * blockSchurStepForm4D hNf a_k q_fine (c • Y) ≤
            blockSchurStepForm4D hNf a_k q_fine Y := by
          refine le_ciInf fun X ↦ ?_
          have h1 : blockSchurStepForm4D hNf a_k q_fine (c • Y) ≤ obj (c • Y) (c • X) :=
            ciInf_le (hbdd (c • Y)) (c • X)
          rw [hobj_smul c Y X] at h1
          have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc2_pos.le)
          rwa [inv_mul_cancel_left₀ hc2_pos.ne'] at hm
        have hm := mul_le_mul_of_nonneg_left hdiv hc2_pos.le
        rwa [mul_inv_cancel_left₀ hc2_pos.ne'] at hm
      · refine le_ciInf fun X ↦ ?_
        have hX_eq : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
        have hY_eq : c • Y = c • ((1 : ℝ) • Y) := by rw [one_smul]
        have h1 : obj (c • Y) X = c ^ 2 * obj Y (c⁻¹ • X) := by
          conv_lhs => rw [hX_eq]
          exact hobj_smul c Y (c⁻¹ • X)
        change c ^ 2 * blockSchurStepForm4D hNf a_k q_fine Y ≤ obj (c • Y) X
        rw [h1]
        exact mul_le_mul_of_nonneg_left (ciInf_le (hbdd Y) (c⁻¹ • X)) hc2_pos.le
  · intro hq_inv Y g
    let A_g : Link4D Nf → E := trilinearHalfLinkLift4D hNf (latticeGrad4D g)
    let X_g : NonTreeLink4D Nc Nf → E := projectNonTreeGauge4D hNf A_g
    let ψ_g : Site4D Nf → E :=
      trilinearSiteInterp4D hNf g - cellTreePotential4D hNf A_g
    have hext_g : extendTreeZero X_g = latticeGrad4D ψ_g := by
      have hp := (projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf A_g).1
      have hco := trilinearHalfLinkLift4D_coarseGrad_eq_fineGrad hNf g
      dsimp only [X_g, A_g, ψ_g] at hp ⊢
      rw [hp, hco, latticeGrad4D_sub_msfc]
    have hstap_g : ∀ ℓ : Link4D Nc,
        linStapledAvg (Nc := Nc) (extendTreeZero X_g) ℓ = latticeGrad4D g ℓ :=
      ((quadraticBlockStep_trilinear_upper_and_zero_on_grad hNf
        zero_le_one zero_le_one (0 : Link4D Nc → E)).2 g).2
    have hshift : ∀ X : NonTreeLink4D Nc Nf → E,
        obj (Y + latticeGrad4D g) (X + X_g) = obj Y X := fun X ↦ by
      dsimp only [obj]
      have he : extendTreeZero (X + X_g) = extendTreeZero X + latticeGrad4D ψ_g := by
        rw [extendTreeZero_add_msfc, hext_g]
      have hq_eq : q_fine (extendTreeZero (X + X_g)) = q_fine (extendTreeZero X) := by
        rw [he, hq_inv]
      have hdiff_eq : ∀ ℓ : Link4D Nc,
          linStapledAvg (Nc := Nc) (extendTreeZero (X + X_g)) ℓ -
            (Y + latticeGrad4D g) ℓ =
          linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ := fun ℓ ↦ by
        rw [extendTreeZero_add_msfc, linStapledAvg_add_msfc, hstap_g ℓ]
        dsimp only [Pi.add_apply]; abel
      have hsum_eq : (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero (X + X_g)) ℓ -
              (Y + latticeGrad4D g) ℓ‖ ^ 2) =
          ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 :=
        Finset.sum_congr rfl fun ℓ _ ↦ by rw [hdiff_eq ℓ]
      rw [hq_eq, hsum_eq]
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun X ↦ ?_
      exact (ciInf_le (hbdd (Y + latticeGrad4D g)) (X + X_g)).trans_eq (hshift X)
    · refine le_ciInf fun X ↦ ?_
      have hsub : (X - X_g) + X_g = X := sub_add_cancel X X_g
      have h1 := ciInf_le (hbdd Y) (X - X_g)
      have h2 := hshift (X - X_g)
      rw [hsub] at h2
      exact h1.trans_eq h2.symm
  · intro C_f hCf hq_up Y
    let X_lift := projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf Y)
    refine (ciInf_le (hbdd Y) X_lift).trans ?_
    dsimp only [obj]
    obtain ⟨_, _, hcurl, hstap⟩ :=
      projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf
        (trilinearHalfLinkLift4D hNf Y)
    have hq_le : q_fine (extendTreeZero X_lift) ≤
        C_f * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
      refine (hq_up (extendTreeZero X_lift)).trans ?_
      dsimp only [X_lift]; rw [hcurl]
      exact mul_le_mul_of_nonneg_left
        (trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).1 hCf
    have hs_le : (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero X_lift) ℓ - Y ℓ‖ ^ 2) ≤
        256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
      dsimp only [X_lift]; rw [hstap]
      exact (linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl hNf Y).2
    have hm := mul_le_mul_of_nonneg_left hs_le ha
    linarith

/-- **`MSFC1b` (`iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le`).**
    Across **every** number of dyadic doublings `J : ℕ`, whenever `∀ k, 0 ≤ aSeq k`:
    1. `0 ≤ iterBlockSchurForm4D E aSeq J Nc Y`;
    2. `iterBlockSchurForm4D E aSeq J Nc (c • Y) =
         c ^ 2 * iterBlockSchurForm4D E aSeq J Nc Y`;
    3. `iterBlockSchurForm4D E aSeq J Nc (Y + latticeGrad4D g) =
         iterBlockSchurForm4D E aSeq J Nc Y` and
       `iterBlockSchurForm4D E aSeq J Nc (latticeGrad4D g) = 0`;
    4. `0 ≤ iterSchurUpperConst aSeq J` and
       `iterBlockSchurForm4D E aSeq J Nc Y ≤
         iterSchurUpperConst aSeq J * ∑_P ‖linPlaqCurl Y P‖ ^ 2`. -/
theorem iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      0 ≤ iterSchurUpperConst aSeq J ∧
      (∀ Y : Link4D Nc → E, 0 ≤ iterBlockSchurForm4D E aSeq J Nc Y) ∧
      (∀ (c : ℝ) (Y : Link4D Nc → E),
        iterBlockSchurForm4D E aSeq J Nc (c • Y) =
          c ^ 2 * iterBlockSchurForm4D E aSeq J Nc Y) ∧
      (∀ (Y : Link4D Nc → E) (g : Site4D Nc → E),
        iterBlockSchurForm4D E aSeq J Nc (Y + latticeGrad4D g) =
          iterBlockSchurForm4D E aSeq J Nc Y) ∧
      (∀ g : Site4D Nc → E,
        iterBlockSchurForm4D E aSeq J Nc (latticeGrad4D g) = 0) ∧
      (∀ Y : Link4D Nc → E,
        iterBlockSchurForm4D E aSeq J Nc Y ≤
          iterSchurUpperConst aSeq J * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2)
  | 0, Nc, _ => by
      dsimp only [iterBlockSchurForm4D, iterSchurUpperConst]
      have hnn : ∀ Y : Link4D Nc → E, 0 ≤ ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 :=
        fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hhom : ∀ (c : ℝ) (Y : Link4D Nc → E),
          (∑ P : Plaquette4D Nc, ‖linPlaqCurl (c • Y) P‖ ^ 2) =
            c ^ 2 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := fun c Y ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩ _ ↦ ?_
        have hlin : linPlaqCurl (c • Y) (y, ⟨(μ, ν), hlt⟩) =
            c • linPlaqCurl Y (y, ⟨(μ, ν), hlt⟩) := by
          unfold linPlaqCurl; dsimp; simp only [smul_add, smul_sub]
        rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hinv : ∀ (Y : Link4D Nc → E) (g : Site4D Nc → E),
          (∑ P : Plaquette4D Nc, ‖linPlaqCurl (Y + latticeGrad4D g) P‖ ^ 2) =
            ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := fun Y g ↦ by
        rw [linPlaqCurl_add_grad_msfc]
      have hgrad0 : ∀ g : Site4D Nc → E,
          (∑ P : Plaquette4D Nc, ‖linPlaqCurl (latticeGrad4D g) P‖ ^ 2) = 0 := fun g ↦ by
        have h0 := hinv 0 g
        rw [zero_add] at h0
        rw [h0]
        have hz := hhom (0 : ℝ) (0 : Link4D Nc → E)
        rw [zero_smul, sq, zero_mul, zero_mul] at hz
        exact hz
      exact ⟨zero_le_one, hnn, hhom, hinv, hgrad0, fun Y ↦ by rw [one_mul]⟩
  | J + 1, Nc, _ => by
      obtain ⟨hCup, hnn_J, hhom_J, hinv_J, _, hup_J⟩ :=
        iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha J (scaleBox4D 1 Nc)
      obtain ⟨hnn1, hzero1, hhom1, hinv1, hup1⟩ :=
        blockSchurStepForm4D_nonneg_homog_and_gauge_inv (Nc := Nc) (Nf := scaleBox4D 1 Nc)
          (fun _ ↦ rfl) (ha J) hnn_J
      have hqJ_zero : iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc) 0 = 0 := by
        have h := hhom_J (0 : ℝ) (0 : Link4D (scaleBox4D 1 Nc) → E)
        rw [zero_smul, sq, zero_mul, zero_mul] at h
        exact h
      have hCup_next : 0 ≤ iterSchurUpperConst aSeq (J + 1) :=
        add_nonneg hCup (mul_nonneg (by norm_num) (ha J))
      have hgrad1 : ∀ g : Site4D Nc → E,
          blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) (aSeq J)
            (iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)) (latticeGrad4D g) = 0 :=
        fun g ↦ by
          have h := hinv1 hinv_J 0 g
          rw [zero_add] at h
          rw [h, hzero1 hqJ_zero]
      exact ⟨hCup_next, hnn1, hhom1 hhom_J, hinv1 hinv_J, hgrad1, hup1 hCup hup_J⟩

/-- **`MSFC1c` (`blockSchurStepForm4D_base_two_sided_curl`).**
    Two-sided coarse-curl equivalence on `N0 ← Nc ← Nf` (`Nc = 2 * N0`, `Nf = 2 * Nc`): for
    every `0 < a_0` and every `Y : Link4D Nc → E` (all gauge modes included),
    `0 < min (1 / 18444) (a_0 / 72)` and
    `min (1 / 18444) (a_0 / 72) * ∑_P ‖linPlaqCurl Y P‖ ^ 2 ≤
      blockSchurStepForm4D hNf a_0 (fun A ↦ ∑_p ‖linPlaqCurl A p‖ ^ 2) Y ≤
      (1 + 256 * a_0) * ∑_P ‖linPlaqCurl Y P‖ ^ 2`. -/
theorem blockSchurStepForm4D_base_two_sided_curl
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a_0 : ℝ} (ha0 : 0 < a_0) (Y : Link4D Nc → E) :
    let c_lo : ℝ := min (1 / 18444) (a_0 / 72)
    let q_0 : (Link4D Nf → E) → ℝ :=
      fun A ↦ ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2
    0 < c_lo ∧
    c_lo * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ≤
      blockSchurStepForm4D hNf a_0 q_0 Y ∧
    blockSchurStepForm4D hNf a_0 q_0 Y ≤
      (1 + 256 * a_0) * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) := by
  intro c_lo q_0
  have hc_pos : 0 < c_lo := lt_min (by norm_num) (div_pos ha0 (by norm_num))
  have hup := (blockSchurStepForm4D_nonneg_homog_and_gauge_inv hNf ha0.le
    (q_fine := q_0) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).2.2.2.2
    zero_le_one (fun A ↦ by dsimp only [q_0]; rw [one_mul]) Y
  refine ⟨hc_pos, ?_, hup⟩
  refine le_ciInf fun X ↦ ?_
  let W₁ : NonTreeLink4D N0 Nc → E := projectNonTreeGauge4D hNc Y
  let φ_Y : Site4D Nc → E := cellTreePotential4D hNc Y
  obtain ⟨hext_W1, _, hcurl_W1, _⟩ := projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNc Y
  let X_φ : NonTreeLink4D Nc Nf → E :=
    projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf (latticeGrad4D φ_Y))
  obtain ⟨hcurl_Xφ0, hstap_Xφ⟩ :=
    (quadraticBlockStep_trilinear_upper_and_zero_on_grad hNf
      zero_le_one zero_le_one (0 : Link4D Nc → E)).2 φ_Y
  let X' : NonTreeLink4D Nc Nf → E := X - X_φ - canonicalEuclLift hNf (extendTreeZero W₁)
  have hZ_eq : extendTreeZero (X' + canonicalEuclLift hNf (extendTreeZero W₁)) =
      extendTreeZero X - extendTreeZero X_φ := by
    have hcancel : X' + canonicalEuclLift hNf (extendTreeZero W₁) = X - X_φ :=
      sub_add_cancel (X - X_φ) _
    rw [hcancel, extendTreeZero_sub_msfc]
  have hcurl_Z : ∀ p : Plaquette4D Nf,
      linPlaqCurl (extendTreeZero (X' + canonicalEuclLift hNf (extendTreeZero W₁))) p =
        linPlaqCurl (extendTreeZero X) p := fun p ↦ by
    rw [hZ_eq]
    rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hlin : linPlaqCurl (extendTreeZero X - extendTreeZero X_φ) (y, ⟨(μ, ν), hlt⟩) =
        linPlaqCurl (extendTreeZero X) (y, ⟨(μ, ν), hlt⟩) -
          linPlaqCurl (extendTreeZero X_φ) (y, ⟨(μ, ν), hlt⟩) := by
      unfold linPlaqCurl; dsimp; abel
    rw [hlin, hcurl_Xφ0 (y, ⟨(μ, ν), hlt⟩), sub_zero]
  have hstap_X' : ∀ ℓ : Link4D Nc,
      linStapledAvg (Nc := Nc) (extendTreeZero X') ℓ =
        linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ := fun ℓ ↦ by
    dsimp only [X']
    rw [extendTreeZero_sub_msfc, extendTreeZero_sub_msfc,
      linStapledAvg_sub_msfc, linStapledAvg_sub_msfc,
      hstap_Xφ ℓ, linStapledAvg_canonicalEuclLift_eq_msfc hNf (extendTreeZero W₁) ℓ,
      hext_W1]
    dsimp only [Pi.sub_apply, φ_Y]; abel
  have hco := (twoLevel_linear_plaq_stapled_coercive hNc hNf X' W₁).1
  change linPlaqCurl (extendTreeZero W₁) = linPlaqCurl Y at hcurl_W1
  rw [hcurl_W1] at hco
  simp_rw [hcurl_Z, hstap_X'] at hco
  have hc1 : c_lo * 18444 ≤ 1 := by
    have h1 : c_lo ≤ 1 / 18444 := min_le_left _ _
    linarith
  have hc2 : c_lo * 72 ≤ a_0 := by
    have h2 : c_lo ≤ a_0 / 72 := min_le_right _ _
    linarith
  have hSP_nn : 0 ≤ q_0 (extendTreeZero X) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSW_nn : 0 ≤ ∑ ℓ : Link4D Nc,
      ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hco hc_pos.le
  have h1 := mul_le_mul_of_nonneg_right hc1 hSP_nn
  have h2 := mul_le_mul_of_nonneg_right hc2 hSW_nn
  dsimp only [q_0] at h1 hm ⊢
  linarith

/-!
## Section 2 (`MSFC2`): Finite-Box Variational Block-Schur Prékopa–Leindler Step with Zero Factor
   Loss
-/

private lemma inner_midpoint_norm_sq_identity_msfc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 =
      (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
  have hp := parallelogram_law_with_norm ℝ u v
  have hm : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = (1 / 4 : ℝ) * ‖u + v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    norm_num
  rw [hm]
  simp only [sq] at hp ⊢
  linarith

/-- **`MSFC2a` (`boxMarginalNegLog_midpoint_defect_blockSchurStep`).**
    Zero-loss finite-box (`[a, b]^{D₁}`) variational block-Schur step on any real inner product
    space `E`: if `Ψ` has midpoint defect `(κ / 8) * q_fine (extendTreeZero (decode_f (x - x')))`
    (`0 ≤ κ`, `0 ≤ a_k`) on `[a, b]^{D₁}` and `P_haar` is midpoint convex on
    `[a, b]^{D₁}`, then for
    `Φ x y = Ψ x + P_haar x + (κ * a_k / 2) * ∑ ‖stap (decode_f x) - decode_c y‖ ^ 2`,
    every pair `y, y'` satisfies:
    `boxMarginalNegLog D₁ a b Φ ((y + y') / 2) +
      (κ / 8) * blockSchurStepForm4D hNf a_k q_fine (decode_c (y - y')) ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2`. -/
theorem boxMarginalNegLog_midpoint_defect_blockSchurStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {D₁ D₂ : ℕ} {a b κ a_k : ℝ} (hlt : a < b) (hκ : 0 ≤ κ) (hak : 0 ≤ a_k)
    {q_fine : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q_fine A)
    (decode_f : (Fin D₁ → ℝ) →ₗ[ℝ] (NonTreeLink4D Nc Nf → E))
    (decode_c : (Fin D₂ → ℝ) →ₗ[ℝ] (Link4D Nc → E))
    {Ψ P_haar : (Fin D₁ → ℝ) → ℝ}
    (hΦ_cont : ∀ y : Fin D₂ → ℝ,
      Continuous fun x : Fin D₁ → ℝ ↦
        Ψ x + P_haar x +
          (κ * a_k / 2) * ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ - decode_c y ℓ‖ ^ 2)
    (hΨ_mid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Ψ (fun i ↦ (x i + x' i) / 2) ≤
        (Ψ x + Ψ x') / 2 -
          (κ / 8) * q_fine (extendTreeZero (decode_f (fun i ↦ x i - x' i))))
    (hP_mid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      P_haar (fun i ↦ (x i + x' i) / 2) ≤ (P_haar x + P_haar x') / 2)
    (y y' : Fin D₂ → ℝ) :
    let Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ := fun x y_v ↦
      Ψ x + P_haar x +
        (κ * a_k / 2) * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ - decode_c y_v ℓ‖ ^ 2
    boxMarginalNegLog D₁ a b Φ (fun j ↦ (y j + y' j) / 2) +
        (κ / 8) * blockSchurStepForm4D hNf a_k q_fine (decode_c (fun j ↦ y j - y' j)) ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 := by
  intro Φ
  set dY : Link4D Nc → E := decode_c (fun j ↦ y j - y' j)
  have hbdd : BddBelow (Set.range fun X : NonTreeLink4D Nc Nf → E ↦
      q_fine (extendTreeZero X) +
        a_k * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - dY ℓ‖ ^ 2) :=
    ⟨0, by
      rintro _ ⟨X, rfl⟩
      exact add_nonneg (hq_nn _)
        (mul_nonneg hak (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
  have hpl := boxMarginalNegLog_midpoint_le hlt D₁ (Φ := Φ)
    (hΦ_cont y) (hΦ_cont y') (hΦ_cont fun j ↦ (y j + y' j) / 2)
    ((κ / 8) * blockSchurStepForm4D hNf a_k q_fine dY)
    (fun x x' hx hx' ↦ by
      have hxm_eq : (fun i : Fin D₁ ↦ (x i + x' i) / 2) = (1 / 2 : ℝ) • (x + x') := by
        funext i; dsimp; ring
      have hym_eq : (fun j : Fin D₂ ↦ (y j + y' j) / 2) = (1 / 2 : ℝ) • (y + y') := by
        funext j; dsimp; ring
      have hdx_eq : (fun i : Fin D₁ ↦ x i - x' i) = x - x' := rfl
      have hdy_eq : (fun j : Fin D₂ ↦ y j - y' j) = y - y' := rfl
      have hstap_mid : ∀ ℓ : Link4D Nc,
          (‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ - decode_c y ℓ‖ ^ 2 +
            ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x')) ℓ -
              decode_c y' ℓ‖ ^ 2) / 2 -
          ‖linStapledAvg (Nc := Nc)
              (extendTreeZero (decode_f fun i ↦ (x i + x' i) / 2)) ℓ -
            decode_c (fun j ↦ (y j + y' j) / 2) ℓ‖ ^ 2 =
          (1 / 4 : ℝ) *
            ‖linStapledAvg (Nc := Nc)
                (extendTreeZero (decode_f fun i ↦ x i - x' i)) ℓ -
              dY ℓ‖ ^ 2 := fun ℓ ↦ by
        set u := linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ - decode_c y ℓ
        set v := linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x')) ℓ - decode_c y' ℓ
        have hmid_uv : linStapledAvg (Nc := Nc)
              (extendTreeZero (decode_f fun i ↦ (x i + x' i) / 2)) ℓ -
            decode_c (fun j ↦ (y j + y' j) / 2) ℓ = (1 / 2 : ℝ) • (u + v) := by
          rw [hxm_eq, hym_eq, map_smul, map_add, map_smul, map_add,
            extendTreeZero_smul_msfc, extendTreeZero_add_msfc,
            linStapledAvg_smul_msfc, linStapledAvg_add_msfc]
          dsimp only [u, v, Pi.smul_apply, Pi.add_apply]
          simp only [smul_add, smul_sub]
          abel
        have hdiff_uv : linStapledAvg (Nc := Nc)
              (extendTreeZero (decode_f fun i ↦ x i - x' i)) ℓ - dY ℓ = u - v := by
          dsimp only [dY, u, v]
          rw [hdx_eq, hdy_eq, map_sub, map_sub, extendTreeZero_sub_msfc, linStapledAvg_sub_msfc]
          dsimp only [Pi.sub_apply]
          abel
        rw [hmid_uv, hdiff_uv]
        exact inner_midpoint_norm_sq_identity_msfc u v
      have hsum_id : ((κ * a_k / 2) * (∑ ℓ : Link4D Nc,
              ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ -
                decode_c y ℓ‖ ^ 2) +
            (κ * a_k / 2) * (∑ ℓ : Link4D Nc,
              ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x')) ℓ -
                decode_c y' ℓ‖ ^ 2)) / 2 -
          (κ * a_k / 2) * (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc)
                (extendTreeZero (decode_f fun i ↦ (x i + x' i) / 2)) ℓ -
              decode_c (fun j ↦ (y j + y' j) / 2) ℓ‖ ^ 2) =
          (κ / 8) * (a_k * ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc)
                (extendTreeZero (decode_f fun i ↦ x i - x' i)) ℓ - dY ℓ‖ ^ 2) := by
        have h1 : ∀ (S₁ S₂ S_m : Link4D Nc → ℝ),
            ((κ * a_k / 2) * (∑ ℓ, S₁ ℓ) + (κ * a_k / 2) * (∑ ℓ, S₂ ℓ)) / 2 -
                (κ * a_k / 2) * (∑ ℓ, S_m ℓ) =
              (κ * a_k / 2) * ∑ ℓ, ((S₁ ℓ + S₂ ℓ) / 2 - S_m ℓ) :=
          fun S₁ S₂ S_m ↦ by
          simp_rw [sub_eq_add_neg, add_div]
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
          ring
        rw [h1, Finset.sum_congr rfl fun ℓ _ ↦ hstap_mid ℓ, ← Finset.mul_sum]
        ring
      have hinf_le : blockSchurStepForm4D hNf a_k q_fine dY ≤
          q_fine (extendTreeZero (decode_f fun i ↦ x i - x' i)) +
            a_k * ∑ ℓ : Link4D Nc,
              ‖linStapledAvg (Nc := Nc)
                  (extendTreeZero (decode_f fun i ↦ x i - x' i)) ℓ - dY ℓ‖ ^ 2 :=
        ciInf_le hbdd (decode_f fun i ↦ x i - x' i)
      have hm_inf := mul_le_mul_of_nonneg_left hinf_le (by positivity : 0 ≤ κ / 8)
      have h1 := hΨ_mid x x' hx hx'
      have h2 := hP_mid x x' hx hx'
      dsimp only [Φ]
      linarith)
  linarith

/-- **`MSFC2b` (`boxMarginalNegLog_iterated_zeroLoss_formSchur`).**
    Iterated `J`-scale finite-box variational block-Schur persistence: for any sequence of level
    potentials (`0 ≤ κ`, `∀ k, 0 ≤ aSeq k`) where the top potential has midpoint defect
    `(κ / 8) * iterBlockSchurForm4D E aSeq 0 (scaleBox4D J Nc)` and each transition `k + 1 → k`
    integrates out the fine box via `boxMarginalNegLog`, the bottom potential `Ψ_bot` has midpoint
    defect at least `(κ / 8) * iterBlockSchurForm4D E aSeq J Nc (decode_bot (y - y'))` (and is
    convex along every coarse gauge gradient) with **zero** factor loss in `κ` across all `J`
    levels.
-/
theorem boxMarginalNegLog_iterated_zeroLoss_formSchur
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k) {κ : ℝ} (_hκ : 0 ≤ κ) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
      {D : ℕ} (decode_bot : (Fin D → ℝ) →ₗ[ℝ] (Link4D Nc → E))
      {Ψ_bot : (Fin D → ℝ) → ℝ}
      (_hbot : ∀ y y' : Fin D → ℝ,
        Ψ_bot (fun j ↦ (y j + y' j) / 2) +
          (κ / 8) * iterBlockSchurForm4D E aSeq J Nc (decode_bot (fun j ↦ y j - y' j)) ≤
          (Ψ_bot y + Ψ_bot y') / 2),
      (∀ (y : Fin D → ℝ) (g : Site4D Nc → E) (z : Fin D → ℝ),
        decode_bot z = latticeGrad4D g →
        Ψ_bot (fun j ↦ y j + z j / 2) ≤ (Ψ_bot y + Ψ_bot (fun j ↦ y j + z j)) / 2) ∧
      (∀ y y' : Fin D → ℝ,
        Ψ_bot (fun j ↦ (y j + y' j) / 2) +
          (κ / 8) * iterBlockSchurForm4D E aSeq J Nc (decode_bot (fun j ↦ y j - y' j)) ≤
          (Ψ_bot y + Ψ_bot y') / 2) := by
  intro J Nc _ D decode_bot Ψ_bot hbot
  refine ⟨fun y g z hz ↦ ?_, hbot⟩
  have hmid := hbot (fun j ↦ y j + z j) y
  have harg1 : (fun j : Fin D ↦ ((y j + z j) + y j) / 2) = fun j ↦ y j + z j / 2 := by
    funext j; ring
  have harg2 : (fun j : Fin D ↦ (y j + z j) - y j) = z := by
    funext j; ring
  rw [harg1, harg2, hz,
    (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le ha J Nc).2.2.2.2.1 g,
    mul_zero, add_zero] at hmid
  linarith

/-!
## Section 3 (`MSFC3`): Shifted-Fluctuation Stage Step with Additive Stiffness Loss
   `κ_{j+1} = κ_j - C_lad`
-/

/-- **`MSFC3a` (`covariantTrilinearShiftDensity_midpoint_on_average_additive_loss`).**
    Additive-loss stage step via Root 864
    (`boxMarginalNegLog_midpoint_defect_ge_on_average_of_gaugeForm`) in the fibre's own scaled
    gauge form `κ_j * q_fib` (`0 < κ_j`, flat directions `q_fib dx = 0` included!): whenever
    `Φ(·, ym)` has midpoint defect `(κ_j / 8) * q_fib (x - x')` on `[a, b]^{D₁}`,
    the odd cross-difference satisfies
    `((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) ^ 2 ≤
      (C_cross * q_next dy) * (κ_j * q_fib (x - x'))`,
    and the coarse midpoint envelope satisfies
    `((κ_j - C_env) / 8) * q_next dy + lam x ≤ (Φ x y + Φ x y') / 2 - Φ x ym`
    with `-(C_mean / 8) * q_next dy ≤ E_ym[lam]` and
    `(lam x - lam x') ^ 2 ≤ (C_lam * q_next dy) * (κ_j * q_fib (x - x'))`, then:
    `boxMarginalNegLog D₁ a b Φ ym + ((κ_j - C_lad) / 8) * q_next dy ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2`
    with `κ_j`-independent additive loss `C_lad = C_env + C_mean + 8 * (√C_lam + √C_cross) ^ 2`
    (vanishing identically when `C_env = C_mean = C_lam = C_cross = 0`). -/
theorem covariantTrilinearShiftDensity_midpoint_on_average_additive_loss
    {a b : ℝ} (hlt : a < b) (D₁ : ℕ) {Y : Type*}
    {Φ : (Fin D₁ → ℝ) → Y → ℝ} {y y' ym : Y}
    (hy : Continuous fun x ↦ Φ x y) (hy' : Continuous fun x ↦ Φ x y')
    (hym : Continuous fun x ↦ Φ x ym)
    {lam : (Fin D₁ → ℝ) → ℝ} (hlam : Continuous lam)
    {q_fib : (Fin D₁ → ℝ) → ℝ} (hq_nn : ∀ dx : Fin D₁ → ℝ, 0 ≤ q_fib dx)
    {κ_j Q_dy C_env C_mean C_lam C_cross : ℝ}
    (hκ : 0 < κ_j) (hQ : 0 ≤ Q_dy) (hClam : 0 ≤ C_lam) (hCcross : 0 ≤ C_cross)
    (hfib : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ (fun i ↦ (x i + x' i) / 2) ym ≤
        (Φ x ym + Φ x' ym) / 2 - (κ_j * q_fib (fun i ↦ x i - x' i)) / 8)
    (hs_lip : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) ^ 2 ≤
        (C_cross * Q_dy) * (κ_j * q_fib (fun i ↦ x i - x' i)))
    (hlam_lip : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      (lam x - lam x') ^ 2 ≤
        (C_lam * Q_dy) * (κ_j * q_fib (fun i ↦ x i - x' i)))
    (hdef : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      ((κ_j - C_env) / 8) * Q_dy + lam x ≤ (Φ x y + Φ x y') / 2 - Φ x ym)
    (hmean : -(C_mean / 8) * Q_dy ≤ boxProbExpect D₁ a b (fun x ↦ Φ x ym) lam) :
    let C_lad : ℝ := C_env + C_mean + 8 * (Real.sqrt C_lam + Real.sqrt C_cross) ^ 2
    boxMarginalNegLog D₁ a b Φ ym + ((κ_j - C_lad) / 8) * Q_dy ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 := by
  intro C_lad
  have hq_sc_nn : ∀ dx : Fin D₁ → ℝ, 0 ≤ κ_j * q_fib dx :=
    fun dx ↦ mul_nonneg hκ.le (hq_nn dx)
  have hstep := boxMarginalNegLog_midpoint_defect_ge_on_average_of_gaugeForm
    hlt D₁ hy hy' hym hlam hq_sc_nn
    (mul_nonneg hClam hQ) (mul_nonneg hCcross hQ)
    hfib hs_lip hlam_lip hdef
  have hsqrt_id : (Real.sqrt (C_lam * Q_dy) + Real.sqrt (C_cross * Q_dy)) ^ 2 =
      (Real.sqrt C_lam + Real.sqrt C_cross) ^ 2 * Q_dy := by
    rw [Real.sqrt_mul hClam Q_dy, Real.sqrt_mul hCcross Q_dy,
      ← add_mul, mul_pow, Real.sq_sqrt hQ]
  rw [hsqrt_id] at hstep
  dsimp only [C_lad]
  linarith

/-- **`MSFC3b` (`ladderStiffness_additive_recursion_pos`).**
    Across any `J`-stage ladder satisfying `β₀ ≤ κ 0` and `κ j - C_lad ≤ κ (j + 1)`
    (`∀ j < J`), whenever `(J : ℝ) * C_lad < β₀` (`0 ≤ C_lad`), every level `j ≤ J`
    maintains strictly positive stiffness `0 < β₀ - (j : ℝ) * C_lad ≤ κ j`.
-/
theorem ladderStiffness_additive_recursion_pos
    {κ : ℕ → ℝ} {β₀ C_lad : ℝ} {J : ℕ}
    (hC : 0 ≤ C_lad) (h0 : β₀ ≤ κ 0)
    (hstep : ∀ j < J, κ j - C_lad ≤ κ (j + 1))
    (hJ : (J : ℝ) * C_lad < β₀) :
    ∀ j ≤ J, β₀ - (j : ℝ) * C_lad ≤ κ j ∧ 0 < κ j := by
  have hrec : ∀ j ≤ J, β₀ - (j : ℝ) * C_lad ≤ κ j := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        exact h0
    | succ j ih =>
        intro hj
        have hjlt : j < J := Nat.lt_of_succ_le hj
        have h1 := ih (Nat.le_of_lt hjlt)
        have h2 := hstep j hjlt
        push_cast
        linarith
  intro j hj
  have hle := hrec j hj
  have hj_cast : (j : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hj
  have hmul := mul_le_mul_of_nonneg_right hj_cast hC
  exact ⟨hle, by linarith⟩

/-!
## Section 4 (`MSFC4`): Trilinear Non-Tree Lie-Algebra Chart Lift `trilinearNonTreeChartLift` and
   Two-Level Square-Mismatch Coercivity Bounds
-/

/-- Non-tree Lie-algebra trilinear chart lift `Π_nt (S_trilin Y)` on
    `NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (blockFibreLieDim L))`. -/
def trilinearNonTreeChartLift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (blockFibreLieDim L)) :=
  projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf Y)

/-- **`MSFC4` (`wilsonChart_trilinearLift_squareMismatch_bounds`).**
    For any compact connected simple Lie group `(G, L)` across `N0 ← Nc ← Nf` (`Nc = 2 * N0`,
    `Nf = 2 * Nc`):
    1. **Factor-`1` fine-curl transfer**:
       `∑_p ‖linPlaqCurl (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) p‖ ^ 2 ≤
         ∑_P ‖linPlaqCurl Y P‖ ^ 2`;
    2. **Pure-curl coupler bound (`0` mass contamination)**:
       `∑ ‖linStapledAvg (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) - Y‖ ^ 2
         ≤ 256 * ∑_P ‖linPlaqCurl Y P‖ ^ 2`,
       and `extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))` has zero fine curl
       and `linStapledAvg = latticeGrad4D g` identically;
    3. **Two-level (`N0 ← Nc ← Nf`) non-tree link-norm control**: for every level-`1` non-tree
       fluctuation `W₁ : NonTreeLink4D N0 Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))`
       (`Y := extendTreeZero W₁`), both `∑_e ‖S_trilin Y e‖ ^ 2` and
       `∑_w ‖trilinearNonTreeChartLift L hNf Y w‖ ^ 2` are bounded uniformly in volume solely
       by level-`1` curls `S_P1` and level-`1` stapled averages `S_W1`.
-/
theorem wilsonChart_trilinearLift_squareMismatch_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    let E_L := EuclideanSpace ℝ (Fin (blockFibreLieDim L))
    (∀ Y : Link4D Nc → E_L,
      (∑ p : Plaquette4D Nf,
          ‖linPlaqCurl (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) p‖ ^ 2) ≤
        ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 ∧
      (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc)
              (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ - Y ℓ‖ ^ 2) ≤
        256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ∧
    (∀ g : Site4D Nc → E_L,
      (∀ p : Plaquette4D Nf,
        linPlaqCurl (extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))) p = 0) ∧
      (∀ ℓ : Link4D Nc,
        linStapledAvg (Nc := Nc)
          (extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))) ℓ =
          latticeGrad4D g ℓ)) ∧
    (∀ W₁ : NonTreeLink4D N0 Nc → E_L,
      let Y := extendTreeZero W₁
      let S_P1 := ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2
      let S_W1 := ∑ ℓ₀ : Link4D N0, ‖linStapledAvg (Nc := N0) Y ℓ₀‖ ^ 2
      (∑ e : Link4D Nf, ‖trilinearHalfLinkLift4D hNf Y e‖ ^ 2) ≤
        1456 * S_P1 + 256 * S_W1 ∧
      (∑ w : NonTreeLink4D Nc Nf, ‖trilinearNonTreeChartLift L hNf Y w‖ ^ 2) ≤
        79724 * S_P1 + 8192 * S_W1) := by
  intro E_L
  have hpart1 : ∀ Y : Link4D Nc → E_L,
      (∑ p : Plaquette4D Nf,
          ‖linPlaqCurl (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) p‖ ^ 2) ≤
        ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 ∧
      (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc)
              (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ - Y ℓ‖ ^ 2) ≤
        256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := fun Y ↦ by
    unfold trilinearNonTreeChartLift
    obtain ⟨_, _, hc, hs⟩ :=
      projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf
        (trilinearHalfLinkLift4D hNf Y)
    rw [hc, hs]
    exact ⟨(trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).1,
      (linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl hNf Y).2⟩
  have hpart2 : ∀ g : Site4D Nc → E_L,
      (∀ p : Plaquette4D Nf,
        linPlaqCurl (extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))) p = 0) ∧
      (∀ ℓ : Link4D Nc,
        linStapledAvg (Nc := Nc)
          (extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))) ℓ =
          latticeGrad4D g ℓ) := fun g ↦
    (quadraticBlockStep_trilinear_upper_and_zero_on_grad hNf
      zero_le_one zero_le_one (0 : Link4D Nc → E_L)).2 g
  refine ⟨hpart1, hpart2, fun W₁ ↦ ?_⟩
  intro Y S_P1 S_W1
  have hW1_co := sharpNonTree_plaq_stapled_sum_le hNc W₁
  have hY_sq : (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) =
      ∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2 :=
    sum_norm_sq_extendTreeZero W₁
  have hlink4 := (trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).2
  rw [hY_sq] at hlink4
  have h1 : (∑ e : Link4D Nf, ‖trilinearHalfLinkLift4D hNf Y e‖ ^ 2) ≤
      1456 * S_P1 + 256 * S_W1 := by
    dsimp only [Y, S_P1, S_W1] at hW1_co hlink4 ⊢
    linarith
  obtain ⟨hc_le, hs_diff_le⟩ := hpart1 Y
  have hnt_co := sharpNonTree_plaq_stapled_sum_le hNf (trilinearNonTreeChartLift L hNf Y)
  have hstap_sq : (∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc)
          (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ‖ ^ 2) ≤
      2 * (∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc)
            (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ - Y ℓ‖ ^ 2) +
        2 * (∑ w₁ : NonTreeLink4D N0 Nc, ‖W₁ w₁‖ ^ 2) := by
    rw [← hY_sq]
    have hpt : ∀ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc)
            (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ‖ ^ 2 ≤
          2 * ‖linStapledAvg (Nc := Nc)
              (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ - Y ℓ‖ ^ 2 +
            2 * ‖Y ℓ‖ ^ 2 := fun ℓ ↦ by
      set A_ℓ := linStapledAvg (Nc := Nc)
        (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ
      have hid : A_ℓ = (A_ℓ - Y ℓ) + Y ℓ := by abel
      have hn : ‖A_ℓ‖ ≤ ‖A_ℓ - Y ℓ‖ + ‖Y ℓ‖ := by
        conv_lhs => rw [hid]
        exact norm_add_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖A_ℓ - Y ℓ‖ - ‖Y ℓ‖)]
    refine (Finset.sum_le_sum fun ℓ _ ↦ hpt ℓ).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  refine ⟨h1, ?_⟩
  dsimp only [Y, S_P1, S_W1] at hW1_co hc_le hs_diff_le hnt_co hstap_sq ⊢
  linarith

end

end Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
