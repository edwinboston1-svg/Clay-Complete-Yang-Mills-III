/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

/-!
# Square-Varying Plaquette-Dial Block-Schur Stiffness and Sixteenth Tilt Share in 4D

## What this file proves

This module formalizes the multiscale block-Schur quadratic-form recursion under a coupling dial
that varies from plaquette to plaquette, proves the exact one-sixteenth per-rung total-mass scaling
and non-spreading unit-hypercube support invariance of the coarse plaquette-weight pushforward
across arbitrarily many dyadic doublings, and proves the two-sided free-energy local tilt
difference-quotient sandwich:

1. **Square-varying plaquette curl form and coarse weight pushforward**
   (`weightedPlaqCurlForm4D`, `pushCoarsePlaqWeight4D`, `descendCoarsePlaqWeight4D`,
   `pushCoarsePlaqWeight4D_laws`, `weightedPlaqCurlForm4D_trilinearHalfLinkLift4D_le`,
   `descendCoarsePlaqWeight4D_laws`):
   - Defines the plaquette-weighted curl form, the one-rung coarse plaquette-weight pushforward,
     and its top-down multiscale descent;
   - Proves monotonicity, linearity, constant preservation, exact one-sixteenth per-rung total-mass
     scaling, strict non-spreading unit-hypercube support invariance across all rungs, and the
     weighted trilinear cochain curl inequality (with equality on spatially uniform coarse curls).

2. **Top-down multiscale block-Schur descent under square-varying plaquette dials**
   (`descendBlockSchurForm4D`, `inhomBlockSchurForm4D`, `descendCouplerSum`,
   `inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv`,
   `inhomBlockSchurForm4D_floor_and_decoupled_tilt_le`,
   `boxMarginalNegLog_midpoint_defect_inhomBaseStep`):
   - Proves nonnegativity, degree-two homogeneity, coarse gauge invariance, the uniform stiffness
     floor across positive and negative local plaquette tilts, the base coarse-curl lower bound on
     even-side boxes, the decoupled uniform-plus-local-tilt upper bound across arbitrarily many
     rungs, and the finite-box marginal midpoint-defect step for a square-varying plaquette dial.

3. **Free-energy local tilt difference-quotient sandwich**
   (`boxFreeEnergy_tilt_diffQuot_sandwich`,
   `boxProbExpect_sub_le_of_freeEnergy_tilt_diffQuot`):
   - Proves both the positive-tilt free-energy difference-quotient sandwich and the single-density
     concave straddling sandwich between forward and backward tilts, together with the resulting
     two-density pickup difference bound.

## Domain of the theorems

Sections 1 and 2 hold on arbitrary real normed spaces across all four-dimensional boxes with
nonzero sides and all numbers of dyadic doublings, with the finite-box marginal step on real inner
product spaces and continuous box densities. Section 3 holds for all continuous densities and
pickups on finite boxes.
GRADE AT ENTRY (2026-12-08, the desk; root 900).

WHAT IT BINDS. The LINEAR cochain model and the box densities: the plaquette-weighted curl
form on Link4D N -> E (E a real normed space), blockSchurStepForm4D and
trilinearHalfLinkLift4D of roots 872 and 864, and boxMarginalNegLog, boxFreeEnergy,
boxProbExpect on finite boxes. It does not name ymExpect4D, stapledBlockKer or the ladder:
it is a tool of the quadratic model, and it is graded as a tool.

WHAT IT PROVES.
(1) IPDS1 (weightedPlaqCurlForm4D, pushCoarsePlaqWeight4D, descendCoarsePlaqWeight4D,
    pushCoarsePlaqWeight4D_laws, weightedPlaqCurlForm4D_trilinearHalfLinkLift4D_le,
    descendCoarsePlaqWeight4D_laws). A dial w that varies from plaquette to plaquette is
    pushed one rung down to a dial on the coarse plaquettes. The push is monotone, linear,
    keeps constants, has the EXACT total sum_P push(w)(P) = (1/16) sum_p w(p), and does not
    spread: a dial that vanishes off the plaquettes based in the unit cube
    Set.range fineOffset is pushed to a dial with the same property. For w >= 0 and every
    coarse cochain Y,
      sum_p w(p) |curl (trilinearHalfLinkLift4D Y)(p)|^2 <= sum_P push(w)(P) |curl Y(P)|^2,
    with equality when the coarse curl does not depend on the site. The J-rung descent has
    the same laws, the total (1/16)^J.
(2) IPDS2 (descendBlockSchurForm4D, inhomBlockSchurForm4D, descendCouplerSum,
    inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv,
    inhomBlockSchurForm4D_floor_and_decoupled_tilt_le,
    boxMarginalNegLog_midpoint_defect_inhomBaseStep). The J-rung block-Schur form generated
    by a dial w on the finest plaquettes, for a nonnegative schedule aSeq: it is
    nonnegative, homogeneous of degree two, unchanged by a coarse gauge gradient and zero on
    one. FLOOR: for w >= w_min >= 0, min 1 w_min times the form of the dial 1 is at most
    the form of w. BASE COERCIVITY at one rung on a box with even sides and aSeq 0 > 0: the
    form of w is at least min 1 w_min * min (1/18444) (aSeq 0 / 72) * sum_P |curl Y(P)|^2.
    UPPER BOUND for a dial c0 + dw, c0 >= 0, dw >= 0, every J:
      form(c0 + dw)(Y) <= sum_P ((c0 + 256 descendCouplerSum aSeq J) + descend(dw)(P))
                            |curl Y(P)|^2,
    and, when every |curl Y(P)|^2 <= M_curl,
      form(c0 + dw)(Y) <= (c0 + 256 descendCouplerSum aSeq J) sum_P |curl Y(P)|^2
                            + (1/16)^J (sum_p dw(p)) M_curl.
    The marginal midpoint-defect step of root 872 with the dial in the fine action.
(3) IPDS3 (boxFreeEnergy_tilt_diffQuot_sandwich,
    boxProbExpect_sub_le_of_freeEnergy_tilt_diffQuot). For continuous W, psi on a finite
    box and t > 0: E_{W + t psi}[psi] <= (F(W + t psi) - F(W)) / t <= E_W[psi] <=
    (F(W) - F(W - t psi)) / t; and for two densities the difference of the two means of psi
    is at most the difference of a backward quotient at W1 and a forward quotient at W0.

ITS STRENGTH, IN THE WORDS OF THE PROOF LINE'S 16.16 (iii). The exact sixteenth is the push's
total (IPDS1) and the tilt term of the upper bound (IPDS2). The upper bound is a bound on
the FORM at each Y: its uniform part carries c0 + 256 (aSeq 0 + ... + aSeq (J - 1)), which
grows by 256 aSeq k at each rung, and the floor is min 1 w_min times the form of the dial 1.
The statement that the pickup's share asks is about the INCREMENT, form(c0 + dw) -
form(c0) <= the tilt term (with a matching lower bound); it needs the uniform part on both
sides at the precision of the tilt, and is the next statement on this road. IPDS3 is the
convexity sandwich that turns such an increment bound into a bound on a pickup's mean.

THE DOMAIN OF ITS THEOREMS. IPDS1 and IPDS2: every real seminormed space E, every 4D box
with nonzero sides, every doubled box Nf = 2 Nc, every number J of doublings, every
nonnegative schedule; the base coercivity at J = 1 on a box Nc = 2 N0 with aSeq 0 > 0; the
marginal step on a real inner product space, a < b, kappa >= 0, a_k >= 0, w >= 0, a
midpoint-convex P_haar on the box. IPDS3: every finite box a < b, every t > 0, continuous
W and psi.

THE CONTROL WORKS: the forged file claims that the push of the constant dial 1/2 is at least
1 at a plaquette; the module proves the push keeps constants and the claim is rejected,
LEAN_RC=1.

Every one of the fourteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

noncomputable section

/-!
## Section 1 (`IPDS1`): Square-Varying Plaquette Curl Form and Coarse Weight Pushforward
-/

private instance neZero_scaleBox4D_ipds {Nc : Fin 4 → ℕ} [h : ∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ) (μ : Fin 4), NeZero (scaleBox4D J Nc μ)
  | 0, μ => h μ
  | J + 1, μ =>
      haveI : NeZero (scaleBox4D J Nc μ) := neZero_scaleBox4D_ipds J μ
      ⟨Nat.mul_ne_zero (by decide) (NeZero.ne (scaleBox4D J Nc μ))⟩

/-- Plaquette-weighted quadratic curl form `∑ p, w p * ‖linPlaqCurl A p‖ ^ 2` on `Link4D N → E`. -/
def weightedPlaqCurlForm4D
    (E : Type*) [SeminormedAddCommGroup E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (w : Plaquette4D N → ℝ) (A : Link4D N → E) : ℝ :=
  ∑ p : Plaquette4D N, w p * ‖linPlaqCurl A p‖ ^ 2

/-- One-rung coarse plaquette-weight pushforward across `Nf = 2 * Nc`, dual to the pointwise
    trilinear cochain square-curl bound of Root 864 (`GFSC3c`). -/
def pushCoarsePlaqWeight4D
    {Nc Nf : Fin 4 → ℕ} (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (w : Plaquette4D Nf → ℝ) (P : Plaquette4D Nc) : ℝ :=
  (1 / 256 : ℝ) * ∑ ξ : Fin 4 → Bool, ∑ ζ : Fin 4 → Bool,
    w (blockSite4D (Nf := Nf)
      (P.1 - fineOffset (Nf := Nc)
        (maskAnd4D (Function.update (Function.update ξ P.2.1.1 false) P.2.1.2 false) ζ))
      ξ, P.2)

/-- Top-down `J`-rung coarse plaquette-weight pushforward from `scaleBox4D J Nc` down to `Nc`. -/
def descendCoarsePlaqWeight4D (Nc : Fin 4 → ℕ) :
    ∀ (J : ℕ), (Plaquette4D (scaleBox4D J Nc) → ℝ) → (Plaquette4D Nc → ℝ)
  | 0, w => w
  | J + 1, w =>
      descendCoarsePlaqWeight4D Nc J
        (pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) w)

private lemma blockSite4D_zero_eq_fineOffset_ipds
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (ξ : Fin 4 → Bool) :
    blockSite4D (Nf := Nf) (0 : Site4D Nc) ξ = fineOffset (Nf := Nf) ξ := by
  funext ρ
  simp [blockSite4D, dblSite4D, ZMod.val_zero]

private lemma blockSite4D_mem_range_fineOffset_iff_ipds
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) :
    blockSite4D (Nf := Nf) z ξ ∈ Set.range (fineOffset (Nf := Nf)) ↔ z = 0 := by
  constructor
  · rintro ⟨η, hη⟩
    rw [← blockSite4D_zero_eq_fineOffset_ipds (Nc := Nc) (Nf := Nf) η] at hη
    have hinj : ((0 : Site4D Nc), η) = (z, ξ) :=
      (blockSiteEquiv hNf).injective hη
    exact (Prod.mk.inj hinj).1.symm
  · rintro rfl
    exact ⟨ξ, (blockSite4D_zero_eq_fineOffset_ipds (Nc := Nc) (Nf := Nf) ξ).symm⟩

private lemma norm_avg16_sq_le_ipds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : (Fin 4 → Bool) → E) :
    ‖(1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, v ζ‖ ^ 2 ≤
      (1 / 16 : ℝ) * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hn : ‖(1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, v ζ‖ ≤
      (1 / 16 : ℝ) * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcs : (∑ ζ : Fin 4 → Bool, ‖v ζ‖) ^ 2 ≤
      16 * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
      (f := fun ζ ↦ ‖v ζ‖)
    simpa [hc16] using h1
  nlinarith

/-- **`IPDS1a` (`pushCoarsePlaqWeight4D_laws`).**
    Algebraic, mass-scaling, and `{0, 1} ^ 4` non-spreading support laws of the one-rung coarse
    plaquette-weight pushforward `pushCoarsePlaqWeight4D`. -/
theorem pushCoarsePlaqWeight4D_laws
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (∀ {w₁ w₂ : Plaquette4D Nf → ℝ}, (∀ p, w₁ p ≤ w₂ p) →
      ∀ P : Plaquette4D Nc,
        pushCoarsePlaqWeight4D hNf w₁ P ≤ pushCoarsePlaqWeight4D hNf w₂ P) ∧
    (∀ (w₁ w₂ : Plaquette4D Nf → ℝ) (P : Plaquette4D Nc),
      pushCoarsePlaqWeight4D hNf (fun p ↦ w₁ p + w₂ p) P =
        pushCoarsePlaqWeight4D hNf w₁ P + pushCoarsePlaqWeight4D hNf w₂ P) ∧
    (∀ (c : ℝ) (w : Plaquette4D Nf → ℝ) (P : Plaquette4D Nc),
      pushCoarsePlaqWeight4D hNf (fun p ↦ c * w p) P =
        c * pushCoarsePlaqWeight4D hNf w P) ∧
    (∀ (c : ℝ) (P : Plaquette4D Nc),
      pushCoarsePlaqWeight4D hNf (fun _ ↦ c) P = c) ∧
    (∀ w : Plaquette4D Nf → ℝ,
      (∑ P : Plaquette4D Nc, pushCoarsePlaqWeight4D hNf w P) =
        (1 / 16 : ℝ) * ∑ p : Plaquette4D Nf, w p) ∧
    (∀ {w : Plaquette4D Nf → ℝ},
      (∀ (y : Site4D Nf) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        y ∉ Set.range (fineOffset (Nf := Nf)) → w (y, pq) = 0) →
      ∀ (Z : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        Z ∉ Set.range (fineOffset (Nf := Nc)) →
        pushCoarsePlaqWeight4D hNf w (Z, pq) = 0) := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w₁ w₂ hle P
    unfold pushCoarsePlaqWeight4D
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun ζ _ ↦ hle _)
      (by norm_num)
  · intro w₁ w₂ P
    unfold pushCoarsePlaqWeight4D
    simp only [Finset.sum_add_distrib, mul_add]
  · intro c w P
    unfold pushCoarsePlaqWeight4D
    simp_rw [← Finset.mul_sum]
    ring
  · intro c P
    unfold pushCoarsePlaqWeight4D
    simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul]
    ring
  · intro w
    let eqvP : (Site4D Nc × (Fin 4 → Bool)) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≃
        Plaquette4D Nf :=
      (blockSiteEquiv hNf).prodCongr (Equiv.refl _)
    rw [Fintype.sum_prod_type]
    unfold pushCoarsePlaqWeight4D
    dsimp only
    calc ∑ Z : Site4D Nc, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (1 / 256 : ℝ) * ∑ ξ : Fin 4 → Bool, ∑ ζ : Fin 4 → Bool,
            w (blockSite4D (Nf := Nf)
              (Z - fineOffset (Nf := Nc)
                (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ))
              ξ, pq)
        = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (1 / 256 : ℝ) * ∑ ξ : Fin 4 → Bool, ∑ ζ : Fin 4 → Bool, ∑ Z : Site4D Nc,
              w (blockSite4D (Nf := Nf)
                (Z - fineOffset (Nf := Nc)
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ))
                ξ, pq) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pq _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (1 / 256 : ℝ) * ∑ ξ : Fin 4 → Bool, ∑ _ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
              w (blockSite4D (Nf := Nf) z ξ, pq) := by
          refine Finset.sum_congr rfl fun pq _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          refine Finset.sum_congr rfl fun ζ _ ↦ ?_
          exact Equiv.sum_comp
            (Equiv.subRight (fineOffset (Nf := Nc)
              (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ)))
            (fun z ↦ w (blockSite4D (Nf := Nf) z ξ, pq))
      _ = (1 / 16 : ℝ) * ∑ p : Plaquette4D Nf, w p := by
          rw [← Equiv.sum_comp eqvP, Fintype.sum_prod_type, Fintype.sum_prod_type]
          change _ = (1 / 16 : ℝ) * ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool,
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              w (blockSite4D (Nf := Nf) z ξ, pq)
          simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, Nat.cast_ofNat]
          have hpull :
              (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                (1 / 256 : ℝ) * ∑ ξ : Fin 4 → Bool,
                  (16 : ℝ) * ∑ z : Site4D Nc, w (blockSite4D (Nf := Nf) z ξ, pq)) =
              (1 / 16 : ℝ) * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                ∑ ξ : Fin 4 → Bool, ∑ z : Site4D Nc,
                  w (blockSite4D (Nf := Nf) z ξ, pq) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun pq _ ↦ ?_
            rw [← Finset.mul_sum]
            ring
          rw [hpull]
          congr 1
          calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                ∑ ξ : Fin 4 → Bool, ∑ z : Site4D Nc,
                  w (blockSite4D (Nf := Nf) z ξ, pq))
              = ∑ ξ : Fin 4 → Bool,
                  ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ z : Site4D Nc,
                    w (blockSite4D (Nf := Nf) z ξ, pq) := Finset.sum_comm
            _ = ∑ ξ : Fin 4 → Bool, ∑ z : Site4D Nc,
                  ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                    w (blockSite4D (Nf := Nf) z ξ, pq) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
  · intro w hsupp Z pq hZ
    unfold pushCoarsePlaqWeight4D
    dsimp only
    suffices h0 : ∀ (ξ ζ : Fin 4 → Bool),
        w (blockSite4D (Nf := Nf)
          (Z - fineOffset (Nf := Nc)
            (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ))
          ξ, pq) = 0 by
      simp [h0]
    intro ξ ζ
    refine hsupp _ pq fun hmem ↦ hZ ?_
    have hz0 :
        Z - fineOffset (Nf := Nc)
          (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ) = 0 :=
      (blockSite4D_mem_range_fineOffset_iff_ipds hNf _ ξ).mp hmem
    exact ⟨_, (sub_eq_zero.mp hz0).symm⟩

/-- **`IPDS1b` (`weightedPlaqCurlForm4D_trilinearHalfLinkLift4D_le`).**
    Weighted fine-to-coarse trilinear curl inequality across `Nf = 2 * Nc`, with exact equality on
    spatially uniform coarse curls (`§16.3` / `§16.9 (iii)`). -/
theorem weightedPlaqCurlForm4D_trilinearHalfLinkLift4D_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (∀ {w : Plaquette4D Nf → ℝ}, (∀ p, 0 ≤ w p) →
      ∀ Y : Link4D Nc → E,
        weightedPlaqCurlForm4D E w (trilinearHalfLinkLift4D hNf Y) ≤
          weightedPlaqCurlForm4D E (pushCoarsePlaqWeight4D hNf w) Y) ∧
    (∀ (w : Plaquette4D Nf → ℝ) (Y : Link4D Nc → E)
       (v : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → E),
      (∀ (z : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        linPlaqCurl Y (z, pq) = v pq) →
      weightedPlaqCurlForm4D E w (trilinearHalfLinkLift4D hNf Y) =
        weightedPlaqCurlForm4D E (pushCoarsePlaqWeight4D hNf w) Y) := by
  let eqvP : (Site4D Nc × (Fin 4 → Bool)) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≃
      Plaquette4D Nf :=
    (blockSiteEquiv hNf).prodCongr (Equiv.refl _)
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hreidx : ∀ (w : Plaquette4D Nf → ℝ) (C : Plaquette4D Nc → ℝ),
      (∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
            w (blockSite4D (Nf := Nf) z ξ, pq) *
              C (shiftSiteByMask z
                (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
                pq)) =
      ∑ P : Plaquette4D Nc, pushCoarsePlaqWeight4D hNf w P * C P := fun w C ↦ by
    have hstep1 :
        (∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
              w (blockSite4D (Nf := Nf) z ξ, pq) *
                C (shiftSiteByMask z
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
                  pq)) =
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ ξ : Fin 4 → Bool, ∑ ζ : Fin 4 → Bool,
            (1 / 256 : ℝ) * ∑ z : Site4D Nc,
              w (blockSite4D (Nf := Nf) z ξ, pq) *
                C (shiftSiteByMask z
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
                  pq) := by
      rw [Finset.sum_comm]
      have hs2 :
          (∑ ξ : Fin 4 → Bool, ∑ z : Site4D Nc,
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
                w (blockSite4D (Nf := Nf) z ξ, pq) *
                  C (shiftSiteByMask z
                    (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
                    pq)) =
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            ∑ ξ : Fin 4 → Bool, ∑ z : Site4D Nc,
              (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
                w (blockSite4D (Nf := Nf) z ξ, pq) *
                  C (shiftSiteByMask z
                    (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
                    pq) := by
        calc _ = ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                ∑ z : Site4D Nc, (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
                  w (blockSite4D (Nf := Nf) z ξ, pq) *
                    C (shiftSiteByMask z
                      (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false)
                        ζ), pq) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hs2]
      refine Finset.sum_congr rfl fun pq _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hstep1]
    have hstep2 : ∀ (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ξ ζ : Fin 4 → Bool),
        (∑ z : Site4D Nc,
          w (blockSite4D (Nf := Nf) z ξ, pq) *
            C (shiftSiteByMask z
              (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
              pq)) =
        ∑ Z : Site4D Nc,
          w (blockSite4D (Nf := Nf)
            (Z - fineOffset (Nf := Nc)
              (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ))
            ξ, pq) * C (Z, pq) := fun pq ξ ζ ↦ by
      set m := maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ
      rw [← Equiv.sum_comp (Equiv.subRight (fineOffset (Nf := Nc) m))]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      change w (blockSite4D (Nf := Nf) (Z - fineOffset (Nf := Nc) m) ξ, pq) *
          C (shiftSiteByMask (Z - fineOffset (Nf := Nc) m) m, pq) = _
      unfold shiftSiteByMask
      rw [sub_add_cancel]
    simp_rw [hstep2]
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    calc (∑ ξ : Fin 4 → Bool, ∑ ζ : Fin 4 → Bool,
            (1 / 256 : ℝ) * ∑ Z : Site4D Nc,
              w (blockSite4D (Nf := Nf)
                (Z - fineOffset (Nf := Nc)
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ))
                ξ, pq) * C (Z, pq))
        = ∑ Z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ ζ : Fin 4 → Bool,
            (1 / 256 : ℝ) *
              (w (blockSite4D (Nf := Nf)
                (Z - fineOffset (Nf := Nc)
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ))
                ξ, pq) * C (Z, pq)) := by
          simp_rw [Finset.mul_sum]
          calc _ = ∑ ξ : Fin 4 → Bool, ∑ Z : Site4D Nc, ∑ ζ : Fin 4 → Bool, _ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ Z : Site4D Nc, pushCoarsePlaqWeight4D hNf w (Z, pq) * C (Z, pq) := by
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          unfold pushCoarsePlaqWeight4D; dsimp only
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · intro w hw Y
    unfold weightedPlaqCurlForm4D
    rw [← hreidx w (fun P ↦ ‖linPlaqCurl Y P‖ ^ 2),
      ← Equiv.sum_comp eqvP, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun ξ _ ↦
      Finset.sum_le_sum fun pq _ ↦ ?_
    change w (blockSite4D (Nf := Nf) z ξ, pq) *
        ‖linPlaqCurl (trilinearHalfLinkLift4D hNf Y)
          (blockSite4D (Nf := Nf) z ξ, pq)‖ ^ 2 ≤ _
    rw [trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf Y z ξ pq,
      norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    unfold transversePlaqAvg4D; dsimp only
    have hj := norm_avg16_sq_le_ipds fun ζ ↦
      linPlaqCurl Y
        (shiftSiteByMask z
          (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ), pq)
    have hsq : ((1 / 4 : ℝ) ^ 2) *
        ‖(1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool,
          linPlaqCurl Y
            (shiftSiteByMask z
              (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
              pq)‖ ^ 2 ≤
        (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
          ‖linPlaqCurl Y
            (shiftSiteByMask z
              (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
              pq)‖ ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hsq (hw (blockSite4D (Nf := Nf) z ξ, pq))
    refine hm.trans_eq ?_
    rw [← mul_assoc, mul_comm (w (blockSite4D (Nf := Nf) z ξ, pq)) (1 / 256 : ℝ),
      mul_assoc, Finset.mul_sum]
  · intro w Y v hv
    unfold weightedPlaqCurlForm4D
    have hcu : ∀ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 = ‖v P.2‖ ^ 2 :=
      fun ⟨z, pq⟩ ↦ by rw [hv z pq]
    simp_rw [hcu]
    rw [← hreidx w (fun P ↦ ‖v P.2‖ ^ 2),
      ← Equiv.sum_comp eqvP, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun ξ _ ↦
      Finset.sum_congr rfl fun pq _ ↦ ?_
    change w (blockSite4D (Nf := Nf) z ξ, pq) *
        ‖linPlaqCurl (trilinearHalfLinkLift4D hNf Y)
          (blockSite4D (Nf := Nf) z ξ, pq)‖ ^ 2 = _
    rw [trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf Y z ξ pq]
    unfold transversePlaqAvg4D; dsimp only
    simp only [hv, Finset.sum_const, Finset.card_univ, hc16,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h14 : ((1 / 4 : ℝ) * ((1 / 16 : ℝ) * (16 : ℕ))) = (1 / 4 : ℝ) := by norm_num
    rw [h14, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring

/-- **`IPDS1c` (`descendCoarsePlaqWeight4D_laws`).**
    Top-down `J`-rung coarse plaquette-weight pushforward laws across arbitrarily many dyadic
    doublings `J : ℕ`: monotonicity, linearity, constant preservation, exact `(1 / 16) ^ J`
    total-mass scaling, and strict `{0, 1} ^ 4` (`Set.range fineOffset`) non-spreading support
    invariance. -/
theorem descendCoarsePlaqWeight4D_laws
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ J : ℕ,
      (∀ {w₁ w₂ : Plaquette4D (scaleBox4D J Nc) → ℝ}, (∀ p, w₁ p ≤ w₂ p) →
        ∀ P : Plaquette4D Nc,
          descendCoarsePlaqWeight4D Nc J w₁ P ≤ descendCoarsePlaqWeight4D Nc J w₂ P) ∧
      (∀ (w₁ w₂ : Plaquette4D (scaleBox4D J Nc) → ℝ) (P : Plaquette4D Nc),
        descendCoarsePlaqWeight4D Nc J (fun p ↦ w₁ p + w₂ p) P =
          descendCoarsePlaqWeight4D Nc J w₁ P + descendCoarsePlaqWeight4D Nc J w₂ P) ∧
      (∀ (c : ℝ) (w : Plaquette4D (scaleBox4D J Nc) → ℝ) (P : Plaquette4D Nc),
        descendCoarsePlaqWeight4D Nc J (fun p ↦ c * w p) P =
          c * descendCoarsePlaqWeight4D Nc J w P) ∧
      (∀ (c : ℝ) (P : Plaquette4D Nc),
        descendCoarsePlaqWeight4D Nc J (fun _ ↦ c) P = c) ∧
      (∀ w : Plaquette4D (scaleBox4D J Nc) → ℝ,
        (∑ P : Plaquette4D Nc, descendCoarsePlaqWeight4D Nc J w P) =
          (1 / 16 : ℝ) ^ J * ∑ p : Plaquette4D (scaleBox4D J Nc), w p) ∧
      (∀ {w : Plaquette4D (scaleBox4D J Nc) → ℝ},
        (∀ (y : Site4D (scaleBox4D J Nc)) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
          y ∉ Set.range (fineOffset (Nf := scaleBox4D J Nc)) → w (y, pq) = 0) →
        ∀ (Z : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
          Z ∉ Set.range (fineOffset (Nf := Nc)) →
          descendCoarsePlaqWeight4D Nc J w (Z, pq) = 0)
  | 0 => by
      dsimp only [descendCoarsePlaqWeight4D, scaleBox4D]
      refine ⟨fun h P ↦ h P, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ ↦ by rw [pow_zero, one_mul]; rfl, fun h Z pq hZ ↦ h Z pq hZ⟩
  | J + 1 => by
      obtain ⟨hmono_J, hadd_J, hsmul_J, hconst_J, hsum_J, hsupp_J⟩ :=
        descendCoarsePlaqWeight4D_laws Nc J
      obtain ⟨hmono_1, hadd_1, hsmul_1, hconst_1, hsum_1, hsupp_1⟩ :=
        pushCoarsePlaqWeight4D_laws (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl)
      dsimp only [descendCoarsePlaqWeight4D]
      refine ⟨fun h P ↦ hmono_J (fun P₁ ↦ hmono_1 h P₁) P,
        fun w₁ w₂ P ↦ by
          have heq : pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc)
                (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (fun p ↦ w₁ p + w₂ p) =
              fun P₁ ↦ pushCoarsePlaqWeight4D (fun _ ↦ rfl) w₁ P₁ +
                pushCoarsePlaqWeight4D (fun _ ↦ rfl) w₂ P₁ :=
            funext fun P₁ ↦ hadd_1 w₁ w₂ P₁
          rw [heq]; exact hadd_J _ _ P,
        fun c w P ↦ by
          have heq : pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc)
                (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (fun p ↦ c * w p) =
              fun P₁ ↦ c * pushCoarsePlaqWeight4D (fun _ ↦ rfl) w P₁ :=
            funext fun P₁ ↦ hsmul_1 c w P₁
          rw [heq]; exact hsmul_J c _ P,
        fun c P ↦ by
          have heq : pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc)
                (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (fun _ ↦ c) = fun _ ↦ c :=
            funext fun P₁ ↦ hconst_1 c P₁
          rw [heq]; exact hconst_J c P,
        fun w ↦ by
          rw [hsum_J, hsum_1, pow_succ]
          ring,
        fun h Z pq hZ ↦ hsupp_J (hsupp_1 h) Z pq hZ⟩

/-!
## Section 2 (`IPDS2`): Square-Varying Plaquette-Dial Multiscale Block-Schur Recursion
-/

/-- Top-down `J`-rung block-Schur quadratic-form descent from `scaleBox4D J Nc` down to `Nc`,
    stepping `scaleBox4D (k + 1) Nc → scaleBox4D k Nc` at sharpness `aSeq k`. -/
def descendBlockSchurForm4D
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ), ((Link4D (scaleBox4D J Nc) → E) → ℝ) → (Link4D Nc → E) → ℝ
  | 0, q_top => q_top
  | J + 1, q_top =>
      descendBlockSchurForm4D E aSeq Nc J
        (blockSchurStepForm4D (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (aSeq J) q_top)

/-- Multiscale `J`-rung block-Schur quadratic form generated by a square-varying finest-level
    plaquette dial `w : Plaquette4D (scaleBox4D J Nc) → ℝ`. -/
def inhomBlockSchurForm4D
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (J : ℕ) (w : Plaquette4D (scaleBox4D J Nc) → ℝ) : (Link4D Nc → E) → ℝ :=
  descendBlockSchurForm4D E aSeq Nc J (weightedPlaqCurlForm4D E w)

/-- Cumulative coupler sharpness sum `∑_{k < J} aSeq k` accumulated across `J` rungs. -/
def descendCouplerSum (aSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | J + 1 => descendCouplerSum aSeq J + aSeq J

private lemma linPlaqCurl_smul_ipds {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : Fin 4 → ℕ} (c : ℝ) (A : Link4D N → E) (p : Plaquette4D N) :
    linPlaqCurl (c • A) p = c • linPlaqCurl A p := by
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  unfold linPlaqCurl; dsimp; simp only [smul_add, smul_sub]

private lemma linPlaqCurl_add_grad_ipds {E : Type*} [AddCommGroup E]
    {N : Fin 4 → ℕ} (A : Link4D N → E) (φ : Site4D N → E) (p : Plaquette4D N) :
    linPlaqCurl (A + latticeGrad4D φ) p = linPlaqCurl A p := by
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  unfold linPlaqCurl latticeGrad4D
  dsimp only [Pi.add_apply]
  rw [shiftSite4D_comm y (ne_of_lt hlt).symm]
  abel

private lemma descendBlockSchurForm4D_nonneg_homog_and_gauge_inv_aux
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ) {q : (Link4D (scaleBox4D J Nc) → E) → ℝ},
      (∀ A, 0 ≤ q A) →
      (∀ (c : ℝ) (A : Link4D (scaleBox4D J Nc) → E), q (c • A) = c ^ 2 * q A) →
      (∀ (A : Link4D (scaleBox4D J Nc) → E) (φ : Site4D (scaleBox4D J Nc) → E),
        q (A + latticeGrad4D φ) = q A) →
      (∀ Y : Link4D Nc → E, 0 ≤ descendBlockSchurForm4D E aSeq Nc J q Y) ∧
      (∀ (c : ℝ) (Y : Link4D Nc → E),
        descendBlockSchurForm4D E aSeq Nc J q (c • Y) =
          c ^ 2 * descendBlockSchurForm4D E aSeq Nc J q Y) ∧
      (∀ (Y : Link4D Nc → E) (g : Site4D Nc → E),
        descendBlockSchurForm4D E aSeq Nc J q (Y + latticeGrad4D g) =
          descendBlockSchurForm4D E aSeq Nc J q Y) ∧
      (∀ g : Site4D Nc → E,
        descendBlockSchurForm4D E aSeq Nc J q (latticeGrad4D g) = 0)
  | 0, q, hnn, hhom, hinv => by
      dsimp only [descendBlockSchurForm4D]
      have hgrad0 : ∀ g : Site4D Nc → E, q (latticeGrad4D g) = 0 := fun g ↦ by
        have h1 := hinv 0 g
        rw [zero_add] at h1
        rw [h1]
        have h0 := hhom 0 0
        simp only [zero_smul, sq, mul_zero, zero_mul] at h0
        exact h0
      exact ⟨hnn, hhom, hinv, hgrad0⟩
  | J + 1, q, hnn, hhom, hinv => by
      obtain ⟨hnn1, _, hhom1, hinv1, _⟩ :=
        blockSchurStepForm4D_nonneg_homog_and_gauge_inv
          (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (ha J) hnn
      exact descendBlockSchurForm4D_nonneg_homog_and_gauge_inv_aux ha Nc J
        hnn1 (hhom1 hhom) (hinv1 hinv)

/-- **`IPDS2a` (`inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv`).**
    For every nonnegative coupler schedule `aSeq`, every `J : ℕ`, and every nonnegative
    square-varying plaquette dial `w : Plaquette4D (scaleBox4D J Nc) → ℝ`,
    `inhomBlockSchurForm4D E aSeq Nc J w` is nonnegative, `2`-homogeneous, invariant under coarse
    gauge gradients, and identically `0` on pure coarse gauge gradients. -/
theorem inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    {w : Plaquette4D (scaleBox4D J Nc) → ℝ} (hw : ∀ p, 0 ≤ w p) :
    (∀ Y : Link4D Nc → E, 0 ≤ inhomBlockSchurForm4D E aSeq Nc J w Y) ∧
    (∀ (c : ℝ) (Y : Link4D Nc → E),
      inhomBlockSchurForm4D E aSeq Nc J w (c • Y) =
        c ^ 2 * inhomBlockSchurForm4D E aSeq Nc J w Y) ∧
    (∀ (Y : Link4D Nc → E) (g : Site4D Nc → E),
      inhomBlockSchurForm4D E aSeq Nc J w (Y + latticeGrad4D g) =
        inhomBlockSchurForm4D E aSeq Nc J w Y) ∧
    (∀ g : Site4D Nc → E,
      inhomBlockSchurForm4D E aSeq Nc J w (latticeGrad4D g) = 0) := by
  unfold inhomBlockSchurForm4D
  refine descendBlockSchurForm4D_nonneg_homog_and_gauge_inv_aux ha Nc J
    (fun A ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _))
    (fun c A ↦ ?_) (fun A φ ↦ ?_)
  · unfold weightedPlaqCurlForm4D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [linPlaqCurl_smul_ipds, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  · unfold weightedPlaqCurlForm4D
    refine Finset.sum_congr rfl fun p _ ↦ by rw [linPlaqCurl_add_grad_ipds]

private lemma blockSchurStepForm4D_mono_and_subscale_ipds
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a_k : ℝ} (ha : 0 ≤ a_k) :
    (∀ {q₁ q₂ : (Link4D Nf → E) → ℝ},
      (∀ A, 0 ≤ q₁ A) → (∀ A, q₁ A ≤ q₂ A) →
      ∀ Y : Link4D Nc → E,
        blockSchurStepForm4D hNf a_k q₁ Y ≤ blockSchurStepForm4D hNf a_k q₂ Y) ∧
    (∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      ∀ {q : (Link4D Nf → E) → ℝ}, (∀ A, 0 ≤ q A) →
      ∀ Y : Link4D Nc → E,
        c * blockSchurStepForm4D hNf a_k q Y ≤
          blockSchurStepForm4D hNf a_k (fun A ↦ c * q A) Y) ∧
    (∀ {q : (Link4D Nf → E) → ℝ} {w : Plaquette4D Nf → ℝ},
      (∀ p, 0 ≤ w p) → (∀ A, 0 ≤ q A) →
      (∀ A, q A ≤ weightedPlaqCurlForm4D E w A) →
      ∀ Y : Link4D Nc → E,
        blockSchurStepForm4D hNf a_k q Y ≤
          weightedPlaqCurlForm4D E
            (fun P ↦ pushCoarsePlaqWeight4D hNf w P + 256 * a_k) Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ hq1_nn hle Y
    have hbdd1 : BddBelow (Set.range fun X : NonTreeLink4D Nc Nf → E ↦
        q₁ (extendTreeZero X) +
          a_k * ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) :=
      ⟨0, by
        rintro _ ⟨X, rfl⟩
        exact add_nonneg (hq1_nn _)
          (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
    refine le_ciInf fun X ↦ (ciInf_le hbdd1 X).trans ?_
    linarith [hle (extendTreeZero X)]
  · intro c hc0 hc1 q hq_nn Y
    have hbdd : BddBelow (Set.range fun X : NonTreeLink4D Nc Nf → E ↦
        q (extendTreeZero X) +
          a_k * ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) :=
      ⟨0, by
        rintro _ ⟨X, rfl⟩
        exact add_nonneg (hq_nn _)
          (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
    refine le_ciInf fun X ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (ciInf_le hbdd X) hc0
    have hsw_nn : 0 ≤ a_k * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 :=
      mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : c * (a_k * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) ≤
        1 * (a_k * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc1 hsw_nn
    unfold blockSchurStepForm4D
    dsimp only
    linarith
  · intro q w hw hq_nn hq_up Y
    have hbdd : BddBelow (Set.range fun X : NonTreeLink4D Nc Nf → E ↦
        q (extendTreeZero X) +
          a_k * ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) :=
      ⟨0, by
        rintro _ ⟨X, rfl⟩
        exact add_nonneg (hq_nn _)
          (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
    let X_lift := projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf Y)
    refine (ciInf_le hbdd X_lift).trans ?_
    obtain ⟨_, _, hcurl, hstap⟩ :=
      projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf
        (trilinearHalfLinkLift4D hNf Y)
    have hcurl_eq : weightedPlaqCurlForm4D E w (extendTreeZero X_lift) =
        weightedPlaqCurlForm4D E w (trilinearHalfLinkLift4D hNf Y) := by
      unfold weightedPlaqCurlForm4D
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [X_lift]
      rw [hcurl]
    have hq_le : q (extendTreeZero X_lift) ≤
        weightedPlaqCurlForm4D E (pushCoarsePlaqWeight4D hNf w) Y :=
      (hq_up (extendTreeZero X_lift)).trans
        (hcurl_eq.trans_le ((weightedPlaqCurlForm4D_trilinearHalfLinkLift4D_le hNf).1 hw Y))
    have hs_le : (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero X_lift) ℓ - Y ℓ‖ ^ 2) ≤
        256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
      dsimp only [X_lift]; rw [hstap]
      exact (linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl hNf Y).2
    have hm := mul_le_mul_of_nonneg_left hs_le ha
    have hadd_w :
        weightedPlaqCurlForm4D E (pushCoarsePlaqWeight4D hNf w) Y +
          a_k * (256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) =
        weightedPlaqCurlForm4D E
          (fun P ↦ pushCoarsePlaqWeight4D hNf w P + 256 * a_k) Y := by
      unfold weightedPlaqCurlForm4D
      rw [← mul_assoc, mul_comm a_k 256, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ by ring
    linarith

private lemma descendBlockSchurForm4D_mono_scale_upper_aux
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ J : ℕ,
      (∀ {q₁ q₂ : (Link4D (scaleBox4D J Nc) → E) → ℝ},
        (∀ A, 0 ≤ q₁ A) → (∀ A, q₁ A ≤ q₂ A) →
        ∀ Y : Link4D Nc → E,
          descendBlockSchurForm4D E aSeq Nc J q₁ Y ≤
            descendBlockSchurForm4D E aSeq Nc J q₂ Y) ∧
      (∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
        ∀ {q : (Link4D (scaleBox4D J Nc) → E) → ℝ}, (∀ A, 0 ≤ q A) →
        ∀ Y : Link4D Nc → E,
          c * descendBlockSchurForm4D E aSeq Nc J q Y ≤
            descendBlockSchurForm4D E aSeq Nc J (fun A ↦ c * q A) Y) ∧
      (∀ {q : (Link4D (scaleBox4D J Nc) → E) → ℝ}
         {u : Plaquette4D (scaleBox4D J Nc) → ℝ},
        (∀ p, 0 ≤ u p) → (∀ A, 0 ≤ q A) →
        (∀ A, q A ≤ weightedPlaqCurlForm4D E u A) →
        ∀ Y : Link4D Nc → E,
          descendBlockSchurForm4D E aSeq Nc J q Y ≤
            weightedPlaqCurlForm4D E
              (fun P ↦ descendCoarsePlaqWeight4D Nc J u P +
                256 * descendCouplerSum aSeq J) Y)
  | 0 => by
      dsimp only [descendBlockSchurForm4D, descendCoarsePlaqWeight4D,
        descendCouplerSum, scaleBox4D]
      refine ⟨fun _ hle Y ↦ hle Y, fun _ _ _ _ _ ↦ le_rfl, fun _ _ hup Y ↦ ?_⟩
      refine (hup Y).trans_eq ?_
      unfold weightedPlaqCurlForm4D
      refine Finset.sum_congr rfl fun P _ ↦ by ring
  | J + 1 => by
      obtain ⟨hmono_J, hsc_J, hup_J⟩ :=
        descendBlockSchurForm4D_mono_scale_upper_aux (E := E) ha Nc J
      obtain ⟨hmono_1, hsc_1, hup_1⟩ :=
        blockSchurStepForm4D_mono_and_subscale_ipds (E := E)
          (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (ha J)
      dsimp only [descendBlockSchurForm4D]
      refine ⟨?_, ?_, ?_⟩
      · intro q₁ q₂ hq1_nn hle Y
        have hs1_nn := (blockSchurStepForm4D_nonneg_homog_and_gauge_inv
          (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (ha J) hq1_nn).1
        exact hmono_J hs1_nn (hmono_1 hq1_nn hle) Y
      · intro c hc0 hc1 q hq_nn Y
        have hs_nn := (blockSchurStepForm4D_nonneg_homog_and_gauge_inv
          (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (ha J) hq_nn).1
        have hcs_nn : ∀ Y₁ : Link4D (scaleBox4D J Nc) → E,
            0 ≤ c * blockSchurStepForm4D (Nc := scaleBox4D J Nc)
              (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (aSeq J) q Y₁ :=
          fun Y₁ ↦ mul_nonneg hc0 (hs_nn Y₁)
        exact (hsc_J hc0 hc1 hs_nn Y).trans
          (hmono_J hcs_nn (hsc_1 hc0 hc1 hq_nn) Y)
      · intro q u hu_nn hq_nn hq_up Y
        obtain ⟨hpush_mono, _, _, _, _, _⟩ :=
          pushCoarsePlaqWeight4D_laws (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
            (fun _ ↦ rfl)
        obtain ⟨_, hdesc_add, _, hdesc_const, _, _⟩ := descendCoarsePlaqWeight4D_laws Nc J
        have hs_nn := (blockSchurStepForm4D_nonneg_homog_and_gauge_inv
          (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (ha J) hq_nn).1
        let u' : Plaquette4D (scaleBox4D J Nc) → ℝ :=
          fun P₁ ↦ pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc)
            (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) u P₁ + 256 * aSeq J
        have hu'_nn : ∀ P₁, 0 ≤ u' P₁ := fun P₁ ↦ by
          have hp0 : (0 : ℝ) = pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc)
              (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (fun _ ↦ 0) P₁ := by
            unfold pushCoarsePlaqWeight4D; simp
          have hp_nn : 0 ≤ pushCoarsePlaqWeight4D (Nc := scaleBox4D J Nc)
              (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) u P₁ := by
            rw [hp0]; exact hpush_mono hu_nn P₁
          have ha_nn := ha J
          dsimp only [u']; positivity
        have hstep := hup_J hu'_nn hs_nn (hup_1 hu_nn hq_nn hq_up) Y
        refine hstep.trans_eq ?_
        unfold weightedPlaqCurlForm4D
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        congr 1
        dsimp only [u', descendCoarsePlaqWeight4D, descendCouplerSum]
        rw [hdesc_add, hdesc_const]
        ring

/-- **`IPDS2b` (`inhomBlockSchurForm4D_floor_and_decoupled_tilt_le`).**
    Uniform stiffness floor, base two-sided coarse-curl coercivity, and decoupled
    uniform-plus-`(1 / 16) ^ J` local-tilt upper bound for `inhomBlockSchurForm4D`. -/
theorem inhomBlockSchurForm4D_floor_and_decoupled_tilt_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (∀ (J : ℕ) {w : Plaquette4D (scaleBox4D J Nc) → ℝ} {w_min : ℝ},
      0 ≤ w_min → (∀ p, w_min ≤ w p) →
      ∀ Y : Link4D Nc → E,
        min 1 w_min * inhomBlockSchurForm4D E aSeq Nc J (fun _ ↦ 1) Y ≤
          inhomBlockSchurForm4D E aSeq Nc J w Y) ∧
    (∀ {N0 : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)],
      (∀ μ : Fin 4, Nc μ = 2 * N0 μ) → 0 < aSeq 0 →
      ∀ {w : Plaquette4D (scaleBox4D 1 Nc) → ℝ} {w_min : ℝ},
        0 ≤ w_min → (∀ p, w_min ≤ w p) →
        ∀ Y : Link4D Nc → E,
          min 1 w_min * min (1 / 18444) (aSeq 0 / 72) *
              (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ≤
            inhomBlockSchurForm4D E aSeq Nc 1 w Y) ∧
    (∀ (J : ℕ) {c₀ : ℝ} {δw : Plaquette4D (scaleBox4D J Nc) → ℝ},
      0 ≤ c₀ → (∀ p, 0 ≤ δw p) →
      ∀ Y : Link4D Nc → E,
        inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ c₀ + δw p) Y ≤
          weightedPlaqCurlForm4D E
            (fun P ↦ (c₀ + 256 * descendCouplerSum aSeq J) +
              descendCoarsePlaqWeight4D Nc J δw P) Y ∧
        (∀ {M_curl : ℝ}, (∀ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 ≤ M_curl) →
          inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ c₀ + δw p) Y ≤
            (c₀ + 256 * descendCouplerSum aSeq J) *
                (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) +
              (1 / 16 : ℝ) ^ J * (∑ p : Plaquette4D (scaleBox4D J Nc), δw p) * M_curl)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro J w w_min hw_min hle Y
    obtain ⟨hmono_J, hsc_J, _⟩ :=
      descendBlockSchurForm4D_mono_scale_upper_aux (E := E) ha Nc J
    set c : ℝ := min 1 w_min
    have hc0 : 0 ≤ c := le_min zero_le_one hw_min
    have hc1 : c ≤ 1 := min_le_left _ _
    have hq1_nn : ∀ A : Link4D (scaleBox4D J Nc) → E,
        0 ≤ weightedPlaqCurlForm4D E (fun _ ↦ (1 : ℝ)) A :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_one (sq_nonneg _)
    have hcq_nn : ∀ A : Link4D (scaleBox4D J Nc) → E,
        0 ≤ c * weightedPlaqCurlForm4D E (fun _ ↦ (1 : ℝ)) A :=
      fun A ↦ mul_nonneg hc0 (hq1_nn A)
    have hcq_le : ∀ A : Link4D (scaleBox4D J Nc) → E,
        c * weightedPlaqCurlForm4D E (fun _ ↦ (1 : ℝ)) A ≤ weightedPlaqCurlForm4D E w A :=
      fun A ↦ by
        unfold weightedPlaqCurlForm4D
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right ((min_le_right 1 w_min).trans (hle p)) (sq_nonneg _)
    unfold inhomBlockSchurForm4D
    exact (hsc_J hc0 hc1 hq1_nn Y).trans (hmono_J hcq_nn hcq_le Y)
  · intro N0 _ hNc ha0 w w_min hw_min hle Y
    obtain ⟨hmono_1, hsc_1, _⟩ :=
      descendBlockSchurForm4D_mono_scale_upper_aux (E := E) ha Nc 1
    set c : ℝ := min 1 w_min
    have hc0 : 0 ≤ c := le_min zero_le_one hw_min
    have hc1 : c ≤ 1 := min_le_left _ _
    have hq1_eq : weightedPlaqCurlForm4D E (fun _ : Plaquette4D (scaleBox4D 1 Nc) ↦ (1 : ℝ)) =
        fun A ↦ ∑ p : Plaquette4D (scaleBox4D 1 Nc), ‖linPlaqCurl A p‖ ^ 2 := by
      funext A; unfold weightedPlaqCurlForm4D; simp
    have hbase := (blockSchurStepForm4D_base_two_sided_curl
      (E := E) (N0 := N0) (Nc := Nc) (Nf := scaleBox4D 1 Nc) hNc (fun _ ↦ rfl) ha0 Y).2.1
    have hfl : c * inhomBlockSchurForm4D E aSeq Nc 1 (fun _ ↦ 1) Y ≤
        inhomBlockSchurForm4D E aSeq Nc 1 w Y := by
      have hq1_nn : ∀ A : Link4D (scaleBox4D 1 Nc) → E,
          0 ≤ weightedPlaqCurlForm4D E (fun _ ↦ (1 : ℝ)) A :=
        fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_one (sq_nonneg _)
      have hcq_nn : ∀ A : Link4D (scaleBox4D 1 Nc) → E,
          0 ≤ c * weightedPlaqCurlForm4D E (fun _ ↦ (1 : ℝ)) A :=
        fun A ↦ mul_nonneg hc0 (hq1_nn A)
      have hcq_le : ∀ A : Link4D (scaleBox4D 1 Nc) → E,
          c * weightedPlaqCurlForm4D E (fun _ ↦ (1 : ℝ)) A ≤ weightedPlaqCurlForm4D E w A :=
        fun A ↦ by
          unfold weightedPlaqCurlForm4D; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun p _ ↦ by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right ((min_le_right 1 w_min).trans (hle p)) (sq_nonneg _)
      exact (hsc_1 hc0 hc1 hq1_nn Y).trans (hmono_1 hcq_nn hcq_le Y)
    have h1_def : inhomBlockSchurForm4D E aSeq Nc 1 (fun _ ↦ 1) Y =
        blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) (aSeq 0)
          (fun A ↦ ∑ p : Plaquette4D (scaleBox4D 1 Nc), ‖linPlaqCurl A p‖ ^ 2) Y := by
      dsimp only [inhomBlockSchurForm4D, descendBlockSchurForm4D]
      rw [hq1_eq]
      congr
    rw [h1_def] at hfl
    have hm := mul_le_mul_of_nonneg_left hbase hc0
    linarith
  · intro J c₀ δw hc₀ hδw Y
    obtain ⟨_, _, hup_J⟩ :=
      descendBlockSchurForm4D_mono_scale_upper_aux (E := E) ha Nc J
    obtain ⟨hdesc_mono, hdesc_add, _, hdesc_const, hdesc_sum, _⟩ :=
      descendCoarsePlaqWeight4D_laws Nc J
    have hw_nn : ∀ p, 0 ≤ c₀ + δw p := fun p ↦ add_nonneg hc₀ (hδw p)
    have hqw_nn : ∀ A : Link4D (scaleBox4D J Nc) → E,
        0 ≤ weightedPlaqCurlForm4D E (fun p ↦ c₀ + δw p) A :=
      fun _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw_nn p) (sq_nonneg _)
    have hmain : inhomBlockSchurForm4D E aSeq Nc J (fun p ↦ c₀ + δw p) Y ≤
        weightedPlaqCurlForm4D E
          (fun P ↦ (c₀ + 256 * descendCouplerSum aSeq J) +
            descendCoarsePlaqWeight4D Nc J δw P) Y := by
      refine (hup_J hw_nn hqw_nn (fun _ ↦ le_rfl) Y).trans_eq ?_
      unfold weightedPlaqCurlForm4D
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      congr 1
      dsimp only
      rw [hdesc_add (fun _ ↦ c₀) δw P, hdesc_const c₀ P]
      ring
    refine ⟨hmain, fun {M_curl} hM ↦ hmain.trans ?_⟩
    unfold weightedPlaqCurlForm4D
    have hsplit :
        (∑ P : Plaquette4D Nc,
          ((c₀ + 256 * descendCouplerSum aSeq J) +
              descendCoarsePlaqWeight4D Nc J δw P) * ‖linPlaqCurl Y P‖ ^ 2) =
        (c₀ + 256 * descendCouplerSum aSeq J) *
            (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) +
          ∑ P : Plaquette4D Nc,
            descendCoarsePlaqWeight4D Nc J δw P * ‖linPlaqCurl Y P‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ by ring
    rw [hsplit]
    have hδ_coarse_nn : ∀ P : Plaquette4D Nc, 0 ≤ descendCoarsePlaqWeight4D Nc J δw P :=
      fun P ↦ by
        have h0 : descendCoarsePlaqWeight4D Nc J (fun _ ↦ (0 : ℝ)) P = 0 := hdesc_const 0 P
        rw [← h0]
        exact hdesc_mono hδw P
    have htail :
        (∑ P : Plaquette4D Nc,
          descendCoarsePlaqWeight4D Nc J δw P * ‖linPlaqCurl Y P‖ ^ 2) ≤
        (1 / 16 : ℝ) ^ J * (∑ p : Plaquette4D (scaleBox4D J Nc), δw p) * M_curl := by
      calc (∑ P : Plaquette4D Nc,
              descendCoarsePlaqWeight4D Nc J δw P * ‖linPlaqCurl Y P‖ ^ 2)
          ≤ ∑ P : Plaquette4D Nc, descendCoarsePlaqWeight4D Nc J δw P * M_curl :=
            Finset.sum_le_sum fun P _ ↦
              mul_le_mul_of_nonneg_left (hM P) (hδ_coarse_nn P)
        _ = (∑ P : Plaquette4D Nc, descendCoarsePlaqWeight4D Nc J δw P) * M_curl := by
            rw [← Finset.sum_mul]
        _ = (1 / 16 : ℝ) ^ J * (∑ p : Plaquette4D (scaleBox4D J Nc), δw p) * M_curl := by
            rw [hdesc_sum]
    linarith

private lemma inner_midpoint_norm_sq_identity_ipds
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

private lemma extendTreeZero_add_ipds {E : Type*} [AddZeroClass E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X₁ X₂ : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (X₁ + X₂) = extendTreeZero X₁ + extendTreeZero X₂ := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.add_apply, extendTreeZero_mem_tree _ he, add_zero]
  · unfold extendTreeZero; simp only [Pi.add_apply, dite_eq_left he]

private lemma extendTreeZero_sub_ipds {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X₁ X₂ : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (X₁ - X₂) = extendTreeZero X₁ - extendTreeZero X₂ := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.sub_apply, extendTreeZero_mem_tree _ he, sub_zero]
  · unfold extendTreeZero; simp only [Pi.sub_apply, dite_eq_left he]

private lemma extendTreeZero_smul_ipds {E : Type*} [Zero E] [SMulZeroClass ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (c : ℝ) (X : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (c • X) = c • extendTreeZero X := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.smul_apply, extendTreeZero_mem_tree _ he, smul_zero]
  · unfold extendTreeZero; simp only [Pi.smul_apply, dite_eq_left he]

private lemma linPlaqCurl_add_ipds {E : Type*} [AddCommGroup E]
    {N : Fin 4 → ℕ} (A₁ A₂ : Link4D N → E) (p : Plaquette4D N) :
    linPlaqCurl (A₁ + A₂) p = linPlaqCurl A₁ p + linPlaqCurl A₂ p := by
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  unfold linPlaqCurl; dsimp; abel

private lemma linPlaqCurl_sub_ipds {E : Type*} [AddCommGroup E]
    {N : Fin 4 → ℕ} (A₁ A₂ : Link4D N → E) (p : Plaquette4D N) :
    linPlaqCurl (A₁ - A₂) p = linPlaqCurl A₁ p - linPlaqCurl A₂ p := by
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  unfold linPlaqCurl; dsimp; abel

/-- **`IPDS2c` (`boxMarginalNegLog_midpoint_defect_inhomBaseStep`).**
    Zero-loss finite-box (`[a, b] ^ {D₁}`) Prékopa–Leindler marginal midpoint-defect step when the
    fine action carries a square-varying nonnegative plaquette dial `w : Plaquette4D Nf → ℝ`. -/
theorem boxMarginalNegLog_midpoint_defect_inhomBaseStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {D₁ D₂ : ℕ} {a b κ a_k : ℝ} (hlt : a < b) (hκ : 0 ≤ κ) (hak : 0 ≤ a_k)
    {w : Plaquette4D Nf → ℝ} (hw : ∀ p, 0 ≤ w p)
    (decode_f : (Fin D₁ → ℝ) →ₗ[ℝ] (NonTreeLink4D Nc Nf → E))
    (decode_c : (Fin D₂ → ℝ) →ₗ[ℝ] (Link4D Nc → E))
    {P_haar : (Fin D₁ → ℝ) → ℝ}
    (hΦ_cont : ∀ y : Fin D₂ → ℝ,
      Continuous fun x : Fin D₁ → ℝ ↦
        (κ / 2) * weightedPlaqCurlForm4D E w (extendTreeZero (decode_f x)) + P_haar x +
          (κ * a_k / 2) * ∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ - decode_c y ℓ‖ ^ 2)
    (hP_mid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      P_haar (fun i ↦ (x i + x' i) / 2) ≤ (P_haar x + P_haar x') / 2)
    (y y' : Fin D₂ → ℝ) :
    let Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ := fun x y_v ↦
      (κ / 2) * weightedPlaqCurlForm4D E w (extendTreeZero (decode_f x)) + P_haar x +
        (κ * a_k / 2) * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero (decode_f x)) ℓ - decode_c y_v ℓ‖ ^ 2
    boxMarginalNegLog D₁ a b Φ (fun j ↦ (y j + y' j) / 2) +
        (κ / 8) * blockSchurStepForm4D hNf a_k (weightedPlaqCurlForm4D E w)
          (decode_c (fun j ↦ y j - y' j)) ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 := by
  have hqw_nn : ∀ A : Link4D Nf → E, 0 ≤ weightedPlaqCurlForm4D E w A :=
    fun _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)
  refine boxMarginalNegLog_midpoint_defect_blockSchurStep hNf hlt hκ hak hqw_nn
    decode_f decode_c hΦ_cont (fun x x' _ _ ↦ ?_) hP_mid y y'
  have hxm : (fun i : Fin D₁ ↦ (x i + x' i) / 2) = (1 / 2 : ℝ) • (x + x') := by
    funext i; dsimp; ring
  have hxd : (fun i : Fin D₁ ↦ x i - x' i) = x - x' := rfl
  rw [hxm, hxd, map_smul, map_add, map_sub, extendTreeZero_smul_ipds,
    extendTreeZero_add_ipds, extendTreeZero_sub_ipds]
  suffices hquad :
      (weightedPlaqCurlForm4D E w (extendTreeZero (decode_f x)) +
          weightedPlaqCurlForm4D E w (extendTreeZero (decode_f x'))) / 2 -
        weightedPlaqCurlForm4D E w
          ((1 / 2 : ℝ) • (extendTreeZero (decode_f x) + extendTreeZero (decode_f x'))) =
      (1 / 4 : ℝ) * weightedPlaqCurlForm4D E w
        (extendTreeZero (decode_f x) - extendTreeZero (decode_f x')) by
    have hm := congrArg ((κ / 2) * ·) hquad
    linarith
  unfold weightedPlaqCurlForm4D
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [linPlaqCurl_smul_ipds, linPlaqCurl_add_ipds, linPlaqCurl_sub_ipds]
  have hid := inner_midpoint_norm_sq_identity_ipds
    (linPlaqCurl (extendTreeZero (decode_f x)) p)
    (linPlaqCurl (extendTreeZero (decode_f x')) p)
  calc (w p * ‖linPlaqCurl (extendTreeZero (decode_f x)) p‖ ^ 2 +
          w p * ‖linPlaqCurl (extendTreeZero (decode_f x')) p‖ ^ 2) / 2 -
        w p * ‖(1 / 2 : ℝ) • (linPlaqCurl (extendTreeZero (decode_f x)) p +
          linPlaqCurl (extendTreeZero (decode_f x')) p)‖ ^ 2
      = w p * ((‖linPlaqCurl (extendTreeZero (decode_f x)) p‖ ^ 2 +
            ‖linPlaqCurl (extendTreeZero (decode_f x')) p‖ ^ 2) / 2 -
          ‖(1 / 2 : ℝ) • (linPlaqCurl (extendTreeZero (decode_f x)) p +
            linPlaqCurl (extendTreeZero (decode_f x')) p)‖ ^ 2) := by ring
    _ = (1 / 4 : ℝ) * (w p * ‖linPlaqCurl (extendTreeZero (decode_f x)) p -
          linPlaqCurl (extendTreeZero (decode_f x')) p‖ ^ 2) := by
        rw [hid]; ring

/-!
## Section 3 (`IPDS3`): Free-Energy Local Tilt Difference-Quotient Sandwich (`§16.9 (iii)` & `(E2)`)
-/

/-- **`IPDS3a` (`boxFreeEnergy_tilt_diffQuot_sandwich`).**
    Two-sided difference-quotient sandwich tying `boxProbExpect D a b W ψ` to `boxFreeEnergy` under
    local coupling tilts `W ± t • ψ` (`0 < t`):
    1. Positive-tilt sandwich:
       `E_{W + t ψ}[ψ] ≤ (F(W + t ψ) - F(W)) / t ≤ E_W[ψ]`;
    2. Single-density concave straddling sandwich:
       `(F(W + t ψ) - F(W)) / t ≤ E_W[ψ] ≤ (F(W) - F(W - t ψ)) / t`. -/
theorem boxFreeEnergy_tilt_diffQuot_sandwich
    {D : ℕ} {a b t : ℝ} (hlt : a < b) (ht : 0 < t)
    {W ψ : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hψ : Continuous ψ) :
    (boxProbExpect D a b (fun x ↦ W x + t * ψ x) ψ ≤
      (boxFreeEnergy D a b (fun x ↦ W x + t * ψ x) - boxFreeEnergy D a b W) / t ∧
    (boxFreeEnergy D a b (fun x ↦ W x + t * ψ x) - boxFreeEnergy D a b W) / t ≤
      boxProbExpect D a b W ψ) ∧
    ((boxFreeEnergy D a b (fun x ↦ W x + t * ψ x) - boxFreeEnergy D a b W) / t ≤
      boxProbExpect D a b W ψ ∧
    boxProbExpect D a b W ψ ≤
      (boxFreeEnergy D a b W - boxFreeEnergy D a b (fun x ↦ W x - t * ψ x)) / t) := by
  have hWp : Continuous fun x : Fin D → ℝ ↦ W x + t * ψ x :=
    hW.add (continuous_const.mul hψ)
  have hWm : Continuous fun x : Fin D → ℝ ↦ W x - t * ψ x :=
    hW.sub (continuous_const.mul hψ)
  have hdiff_p : (fun x : Fin D → ℝ ↦ (W x + t * ψ x) - W x) = fun x ↦ t * ψ x := by
    funext x; ring
  have hdiff_m : (fun x : Fin D → ℝ ↦ W x - (W x - t * ψ x)) = fun x ↦ t * ψ x := by
    funext x; ring
  have hup_p :
      (boxFreeEnergy D a b (fun x ↦ W x + t * ψ x) - boxFreeEnergy D a b W) / t ≤
        boxProbExpect D a b W ψ := by
    have h1 := boxFreeEnergy_sub_le hlt hW hWp
    rw [hdiff_p, boxProbExpect_const_mul hW hψ t] at h1
    exact (div_le_iff₀ ht).mpr (by linarith)
  have hlo_p :
      boxProbExpect D a b (fun x ↦ W x + t * ψ x) ψ ≤
        (boxFreeEnergy D a b (fun x ↦ W x + t * ψ x) - boxFreeEnergy D a b W) / t := by
    have h1 := le_boxFreeEnergy_sub hlt hW hWp
    rw [hdiff_p, boxProbExpect_const_mul hWp hψ t] at h1
    exact (le_div_iff₀ ht).mpr (by linarith)
  have hup_m :
      boxProbExpect D a b W ψ ≤
        (boxFreeEnergy D a b W - boxFreeEnergy D a b (fun x ↦ W x - t * ψ x)) / t := by
    have h1 := le_boxFreeEnergy_sub hlt hWm hW
    rw [hdiff_m, boxProbExpect_const_mul hW hψ t] at h1
    exact (le_div_iff₀ ht).mpr (by linarith)
  exact ⟨⟨hlo_p, hup_p⟩, ⟨hup_p, hup_m⟩⟩

/-- **`IPDS3b` (`boxProbExpect_sub_le_of_freeEnergy_tilt_diffQuot`).**
    Bounds the shift `boxProbExpect D a b W₁ ψ - boxProbExpect D a b W₀ ψ` between any two
    continuous box densities directly by their backward/forward tilted free-energy difference
    quotients at scale `t > 0`. -/
theorem boxProbExpect_sub_le_of_freeEnergy_tilt_diffQuot
    {D : ℕ} {a b t : ℝ} (hlt : a < b) (ht : 0 < t)
    {W₁ W₀ ψ : (Fin D → ℝ) → ℝ} (hW₁ : Continuous W₁) (hW₀ : Continuous W₀)
    (hψ : Continuous ψ) :
    boxProbExpect D a b W₁ ψ - boxProbExpect D a b W₀ ψ ≤
      (boxFreeEnergy D a b W₁ - boxFreeEnergy D a b (fun x ↦ W₁ x - t * ψ x)) / t -
        (boxFreeEnergy D a b (fun x ↦ W₀ x + t * ψ x) - boxFreeEnergy D a b W₀) / t := by
  have h1 := (boxFreeEnergy_tilt_diffQuot_sandwich hlt ht hW₁ hψ).2.2
  have h0 := (boxFreeEnergy_tilt_diffQuot_sandwich hlt ht hW₀ hψ).2.1
  linarith

end

end Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
