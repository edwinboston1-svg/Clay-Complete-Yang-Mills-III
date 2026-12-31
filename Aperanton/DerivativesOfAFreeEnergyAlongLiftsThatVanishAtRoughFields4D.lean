/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
/-!
# Derivatives of a free energy along lifts that vanish at rough fields

Namespace
`Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linDer`, the derivative along a linear field (root 2684); `LawInvariant`, `paramMean`,
`paramFree`, `paramCov`, `paramCumThree`, `paramCumFour`, `LinDerIs` (root 2694): the means, the
free energy, the covariance and the cumulants of a weight `exp (-P (v, ·))` that depends on a
parameter `v`.

## What it proves

1. `LiftRule μ ι P B T J`: a map `T` of the smooth functions of the parameter and of the point with
   the rule of a product, and a function `J`, with `∂_B E[Q] = E[T Q] - Cov (Q, J)` and
   `∂_B (free energy) = E[J]`. `liftRule_two`, `liftRule_three`, `liftRule_four`: THE FORMULAS OF
   THE SECOND, THIRD AND FOURTH DERIVATIVE OF THE FREE ENERGY BY ANY RULES, one for each
   direction, in means, covariances and cumulants.
2. `cutDer B A χ Q = ∂_B Q + χ ∂_A Q`, `cutForce B A χ P = cutDer B A χ P - ∂_A χ`.
   `linDer_integral_cut`: for a linear field `A` of the point along which the law has no mean
   derivative and ANY smooth function `χ` of the parameter and of the point,

       ∂_B ∫ G = ∫ (∂_B G + χ ∂_A G + G ∂_A χ).

   `liftRule_cut`: EVERY LIFT WITH A CUT-OFF GIVES A RULE, `T = cutDer B A χ`,
   `J = cutForce B A χ P`. `liftRule_lin`: the lifts of root 2694 are the case without a cut-off.
3. `cutDers_at_one`: near a point where the cut-offs are one the functions of the formulas are the
   joint derivatives along the direction and its lift. `cutDers_at_zero`: NEAR A POINT WHERE THE
   CUT-OFFS ARE ZERO they are the derivatives along the parameter alone, and of a potential
   `f (point) + K (parameter, point)` they read `K` alone.
4. `JetLe S n Q z C`: the derivatives of `Q` at `z` along the fields of a set `S` up to the order
   `n` are at most `C`. `jetLe_mul`, `jetLe_cutDer`, `jetLe_cutForce`: its rules.
   `abs_cutDers_le`: THE THREE FUNCTIONS OF THE FORMULAS AT ANY POINT, also where a cut-off is
   between zero and one, are at most `C (1 + 4 X) + X`, that times `1 + 2 X`, that times `1 + X`,
   `C` a bound of the potential's derivatives and `X` one of the cut-offs'.

## The row

Root 2694 has the formulas for lifts that are linear in the point at every field. Here a lift is
multiplied by a function of the field, and the divergence of the function enters the force; the
formulas of the orders two to four stand for any rule of differentiation of the means.

## The constants at the values the hypotheses force

`X >= 1` for a cut-off that is one somewhere; at `X = 1` the three bounds of 4 are `5 C + 1`,
`3 (5 C + 1)`, `6 (5 C + 1)`. AGAINST THE QUANTITY THEY STAND BESIDE: in units of a stiffness `κ`
the potential's derivatives at a field where the cut-off changes are `O (κ)`, so the three
functions are `O (κ)` there; the formulas read them under the mean over those fields, whose
share is `exp (-c κ r²)` for a cut-off of radius `r`.

## The controls

`χ = 0`: `cutDer` is the derivative along the parameter alone and 2 is the derivative under the
integral. `χ = 1`: the formulas of root 2694. `P = 0`, `B = 0`: `∂_A χ` has the mean zero, which is
the hypothesis on the law. `Q = R = 1`: the bound of a product at the order `n` is `2^n` against
the value 1.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the texts
(S3) and (S4): the weight of a level is the integral of the weight of the level below over the
fluctuations, and its derivatives along coarse directions are read along lifts of the directions.
The class of the weights bounds the derivatives of the finer weight at CLEAN fields; with lifts that
vanish at rough fields the formulas read the finer weight's derivatives at clean fields only, and at
rough ones the derivatives of the block kernel along the coarse direction (`cutDers_at_zero`,
`f` the finer weight, `K` the kernel). For the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845; parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`LiftRule`; `liftRule_mean_two`; `liftRule_mean_three`; `liftRule_cov`; `liftRule_cumThree`;
`liftRule_two`; `liftRule_three`; `liftRule_four`; `cutDer`; `cutForce`; `contDiff_cutDer`;
`contDiff_cutForce`; `cutDer_mul`; `cutDer_exp_neg`; `linDer_prodMap_split`;
`linDer_integral_cut`; `linDer_weight_cut`; `linDer_paramMean_cut`; `linDer_paramFree_cut`;
`liftRule_cut`; `liftRule_lin`; `linDer_congr_nhds`; `eventuallyEq_linDer`; `linDer_const_near`;
`eventuallyEq_cutDer_one`; `eventuallyEq_cutForce_one`; `eventuallyEq_cutDer_zero`;
`eventuallyEq_cutForce_zero`; `linDer_param_add_point`; `cutDers_at_one`; `cutDers_at_zero`;
`linDers`; `linDers_append`; `linDers_snoc`; `contDiff_linDers`; `linDers_add`; `linDers_sub`;
`JetLe`; `jetLe_nonneg`; `jetLe_mono`; `jetLe_self`; `jetLe_linDer`; `jetLe_add`; `jetLe_sub`;
`abs_linDers_mul_le`; `jetLe_mul`; `jetLe_cutDer`; `jetLe_cutForce`; `abs_cutDers_le`.

## The domain of the statements

1: every probability space on a compact space with a continuous map into a real normed space, every
smooth potential; 2: finite-dimensional real normed spaces of the parameter and of the point, a
second countable compact space, every continuous linear field `B` of the parameter, every continuous
linear field `A` of the point along which the law has no mean derivative, every smooth cut-off; 3
and 4: every real normed space.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer contDiff_linDer linDer_add_fun linDer_sub_fun hasFDerivAt_of_smooth)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potInt_pos)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (LawInvariant lawInvariant_zero integrable_comp_compact linDer_mul_fun linDer_exp_neg_fun
    LinDerIs linDerIs_add linDerIs_sub linDerIs_mul linDerIs_const_mul linDer_integral_param
    paramMean paramFree paramCov paramCumThree paramCumFour bddMeas_param contDiff_paramInt
    contDiff_paramMean contDiff_paramFree paramMean_add linDerIs_mean linDer_paramFree)

/-! ## Section 1. The rules of differentiation of the means along a field of the parameter -/

section Rules

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Type*} [MeasurableSpace Ω]

/-- **A RULE OF DIFFERENTIATION OF THE MEANS under the weight `exp (-P (v, ·))` along a field `B`
    of the parameter**: a map `T` of the smooth functions of the parameter and of the point with the
    rule of a product, and a smooth function `J`, such that the derivative of the mean of `Q` is the
    mean of `T Q` less the covariance of `Q` and `J`, and the derivative of the free energy is the
    mean of `J`. -/
structure LiftRule (μ : Measure Ω) (ι : Ω → F) (P : E × F → ℝ) (B : E →L[ℝ] E)
    (T : (E × F → ℝ) → E × F → ℝ) (J : E × F → ℝ) : Prop where
  smooth : ∀ Q : E × F → ℝ, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ (T Q)
  mul : ∀ Q R : E × F → ℝ, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ R →
    T (fun z ↦ Q z * R z) = fun z ↦ T Q z * R z + Q z * T R z
  force : ContDiff ℝ ∞ J
  mean : ∀ Q : E × F → ℝ, ContDiff ℝ ∞ Q → ∀ v, LinDerIs B v (paramMean μ ι P Q)
    (paramMean μ ι P (T Q) v - paramCov μ ι P Q J v)
  free : ∀ v, linDer B (paramFree μ ι P) v = paramMean μ ι P J v

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ι : Ω → F} {P : E × F → ℝ} {B : E →L[ℝ] E}
  {T : (E × F → ℝ) → E × F → ℝ} {J : E × F → ℝ}

theorem liftRule_mean_two (hι : Continuous ι) (hP : ContDiff ℝ ∞ P) (h : LiftRule μ ι P B T J)
    {Q R : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (v : E) :
    LinDerIs B v (paramMean μ ι P fun z ↦ Q z * R z)
      (paramMean μ ι P (fun z ↦ T Q z * R z) v + paramMean μ ι P (fun z ↦ Q z * T R z) v -
        paramCov μ ι P (fun z ↦ Q z * R z) J v) := by
  have h1 := h.mean _ (hQ.mul hR) v
  rw [h.mul Q R hQ hR, paramMean_add hι hP.continuous ((h.smooth Q hQ).mul hR).continuous
    (hQ.mul (h.smooth R hR)).continuous] at h1
  exact h1

theorem liftRule_mean_three (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h : LiftRule μ ι P B T J) {Q R S : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) (v : E) :
    LinDerIs B v (paramMean μ ι P fun z ↦ Q z * R z * S z)
      (paramMean μ ι P (fun z ↦ T Q z * R z * S z) v +
        paramMean μ ι P (fun z ↦ Q z * T R z * S z) v +
        paramMean μ ι P (fun z ↦ Q z * R z * T S z) v -
        paramCov μ ι P (fun z ↦ Q z * R z * S z) J v) := by
  have h1 := liftRule_mean_two hι hP h (hQ.mul hR) hS v
  have e : (fun z ↦ T (fun z ↦ Q z * R z) z * S z) =
      fun z ↦ T Q z * R z * S z + Q z * T R z * S z :=
    funext fun z ↦ by rw [h.mul Q R hQ hR, add_mul]
  rw [e, paramMean_add hι hP.continuous (((h.smooth Q hQ).mul hR).mul hS).continuous
    ((hQ.mul (h.smooth R hR)).mul hS).continuous] at h1
  exact h1

/-- **The derivative of a covariance by a rule**: the covariances with one entry under `T`, less
    the third cumulant with `J`. -/
theorem liftRule_cov (hι : Continuous ι) (hP : ContDiff ℝ ∞ P) (h : LiftRule μ ι P B T J)
    {Q R : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (v : E) :
    LinDerIs B v (paramCov μ ι P Q R) (paramCov μ ι P (T Q) R v + paramCov μ ι P Q (T R) v -
      paramCumThree μ ι P Q R J v) := by
  have h1 := linDerIs_sub (liftRule_mean_two hι hP h hQ hR v)
    (linDerIs_mul (h.mean Q hQ v) (h.mean R hR v))
  refine ⟨h1.1, h1.2.trans ?_⟩
  unfold paramCumThree paramCov
  ring

/-- **The derivative of a third cumulant by a rule**: the third cumulants with one entry under
    `T`, less the fourth cumulant with `J`. -/
theorem liftRule_cumThree (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h : LiftRule μ ι P B T J) {Q R S : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) (v : E) :
    LinDerIs B v (paramCumThree μ ι P Q R S)
      (paramCumThree μ ι P (T Q) R S v + paramCumThree μ ι P Q (T R) S v +
        paramCumThree μ ι P Q R (T S) v - paramCumFour μ ι P Q R S J v) := by
  have mQ := h.mean Q hQ v
  have mR := h.mean R hR v
  have mS := h.mean S hS v
  have h1 := linDerIs_add (linDerIs_sub (linDerIs_sub (linDerIs_sub
    (liftRule_mean_three hι hP h hQ hR hS v)
    (linDerIs_mul (liftRule_mean_two hι hP h hQ hR v) mS))
    (linDerIs_mul (liftRule_mean_two hι hP h hQ hS v) mR))
    (linDerIs_mul (liftRule_mean_two hι hP h hR hS v) mQ))
    (linDerIs_mul (linDerIs_mul (linDerIs_const_mul mQ 2) mR) mS)
  refine ⟨h1.1, h1.2.trans ?_⟩
  have e4 : paramCumFour μ ι P Q R S J v =
      paramMean μ ι P (fun z ↦ Q z * R z * S z * J z) v -
        paramMean μ ι P (fun z ↦ Q z * R z * S z) v * paramMean μ ι P J v -
        paramMean μ ι P (fun z ↦ Q z * R z * J z) v * paramMean μ ι P S v -
        paramMean μ ι P (fun z ↦ Q z * S z * J z) v * paramMean μ ι P R v -
        paramMean μ ι P (fun z ↦ R z * S z * J z) v * paramMean μ ι P Q v -
        paramMean μ ι P (fun z ↦ Q z * R z) v * paramMean μ ι P (fun z ↦ S z * J z) v -
        paramMean μ ι P (fun z ↦ Q z * S z) v * paramMean μ ι P (fun z ↦ R z * J z) v -
        paramMean μ ι P (fun z ↦ Q z * J z) v * paramMean μ ι P (fun z ↦ R z * S z) v +
        2 * (paramMean μ ι P (fun z ↦ Q z * R z) v * paramMean μ ι P S v *
            paramMean μ ι P J v +
          paramMean μ ι P (fun z ↦ Q z * S z) v * paramMean μ ι P R v *
            paramMean μ ι P J v +
          paramMean μ ι P (fun z ↦ Q z * J z) v * paramMean μ ι P R v *
            paramMean μ ι P S v +
          paramMean μ ι P (fun z ↦ R z * S z) v * paramMean μ ι P Q v *
            paramMean μ ι P J v +
          paramMean μ ι P (fun z ↦ R z * J z) v * paramMean μ ι P Q v *
            paramMean μ ι P S v +
          paramMean μ ι P (fun z ↦ S z * J z) v * paramMean μ ι P Q v *
            paramMean μ ι P R v) -
        6 * (paramMean μ ι P Q v * paramMean μ ι P R v * paramMean μ ι P S v *
          paramMean μ ι P J v) := rfl
  rw [e4]
  unfold paramCumThree paramCov
  ring

variable {B₁ B₂ B₃ B₄ : E →L[ℝ] E} {T₁ T₂ T₃ T₄ : (E × F → ℝ) → E × F → ℝ}
  {J₁ J₂ J₃ J₄ : E × F → ℝ}

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY by two rules.** -/
theorem liftRule_two (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂) (v : E) :
    linDer B₂ (linDer B₁ (paramFree μ ι P)) v =
      paramMean μ ι P (T₂ J₁) v - paramCov μ ι P J₁ J₂ v := by
  have e : linDer B₁ (paramFree μ ι P) = paramMean μ ι P J₁ := funext h₁.free
  rw [e]
  exact (h₂.mean J₁ h₁.force v).2

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY by three rules**: the mean of `T₃ T₂ J₁`, less three
    covariances, plus the third cumulant of the functions `J`. -/
theorem liftRule_three (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂)
    (h₃ : LiftRule μ ι P B₃ T₃ J₃) (v : E) :
    linDer B₃ (linDer B₂ (linDer B₁ (paramFree μ ι P))) v =
      paramMean μ ι P (T₃ (T₂ J₁)) v - paramCov μ ι P (T₂ J₁) J₃ v -
        (paramCov μ ι P (T₃ J₁) J₂ v + paramCov μ ι P J₁ (T₃ J₂) v -
          paramCumThree μ ι P J₁ J₂ J₃ v) := by
  have e : linDer B₂ (linDer B₁ (paramFree μ ι P)) =
      fun w ↦ paramMean μ ι P (T₂ J₁) w - paramCov μ ι P J₁ J₂ w :=
    funext (liftRule_two h₁ h₂)
  rw [e]
  exact (linDerIs_sub (h₃.mean _ (h₂.smooth _ h₁.force) v)
    (liftRule_cov hι hP h₃ h₁.force h₂.force v)).2

/-- **THE FOURTH DERIVATIVE OF THE FREE ENERGY by four rules**: the mean of `T₄ T₃ T₂ J₁`, less
    seven covariances, plus six third cumulants, less the fourth cumulant of the functions `J`. -/
theorem liftRule_four (hι : Continuous ι) (hP : ContDiff ℝ ∞ P)
    (h₁ : LiftRule μ ι P B₁ T₁ J₁) (h₂ : LiftRule μ ι P B₂ T₂ J₂)
    (h₃ : LiftRule μ ι P B₃ T₃ J₃) (h₄ : LiftRule μ ι P B₄ T₄ J₄) (v : E) :
    linDer B₄ (linDer B₃ (linDer B₂ (linDer B₁ (paramFree μ ι P)))) v =
      (paramMean μ ι P (T₄ (T₃ (T₂ J₁))) v - paramCov μ ι P (T₃ (T₂ J₁)) J₄ v -
        (paramCov μ ι P (T₄ (T₂ J₁)) J₃ v + paramCov μ ι P (T₂ J₁) (T₄ J₃) v -
          paramCumThree μ ι P (T₂ J₁) J₃ J₄ v)) -
      ((paramCov μ ι P (T₄ (T₃ J₁)) J₂ v + paramCov μ ι P (T₃ J₁) (T₄ J₂) v -
            paramCumThree μ ι P (T₃ J₁) J₂ J₄ v) +
          (paramCov μ ι P (T₄ J₁) (T₃ J₂) v + paramCov μ ι P J₁ (T₄ (T₃ J₂)) v -
            paramCumThree μ ι P J₁ (T₃ J₂) J₄ v) -
        (paramCumThree μ ι P (T₄ J₁) J₂ J₃ v + paramCumThree μ ι P J₁ (T₄ J₂) J₃ v +
          paramCumThree μ ι P J₁ J₂ (T₄ J₃) v - paramCumFour μ ι P J₁ J₂ J₃ J₄ v)) := by
  have h21 := h₂.smooth _ h₁.force
  have h31 := h₃.smooth _ h₁.force
  have h32 := h₃.smooth _ h₂.force
  have e := funext (liftRule_three hι hP h₁ h₂ h₃)
  rw [e]
  exact (linDerIs_sub
    (linDerIs_sub (h₄.mean _ (h₃.smooth _ h21) v) (liftRule_cov hι hP h₄ h21 h₃.force v))
    (linDerIs_sub (linDerIs_add (liftRule_cov hι hP h₄ h31 h₂.force v)
        (liftRule_cov hι hP h₄ h₁.force h32 v))
      (liftRule_cumThree hι hP h₄ h₁.force h₂.force h₃.force v))).2

end Rules

/-! ## Section 2. The lift with a cut-off -/

section CutDefinitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The derivative along the field `B` of the parameter and along `χ A` of the point**, `χ` a
    function of both. -/
def cutDer (B : E →L[ℝ] E) (A : F →L[ℝ] F) (χ Q : E × F → ℝ) (z : E × F) : ℝ :=
  linDer (B.prodMap 0) Q z + χ z * linDer ((0 : E →L[ℝ] E).prodMap A) Q z

/-- **The force of the potential along the lift with a cut-off**: the derivative of the potential
    less the derivative of the cut-off along the lift. -/
def cutForce (B : E →L[ℝ] E) (A : F →L[ℝ] F) (χ P : E × F → ℝ) (z : E × F) : ℝ :=
  cutDer B A χ P z - linDer ((0 : E →L[ℝ] E).prodMap A) χ z

variable {B : E →L[ℝ] E} {A : F →L[ℝ] F} {χ : E × F → ℝ}

theorem contDiff_cutDer (hχ : ContDiff ℝ ∞ χ) {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (cutDer B A χ Q) :=
  (contDiff_linDer hQ _).add (hχ.mul (contDiff_linDer hQ _))

theorem contDiff_cutForce (hχ : ContDiff ℝ ∞ χ) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (cutForce B A χ P) :=
  (contDiff_cutDer hχ hP).sub (contDiff_linDer hχ _)

theorem cutDer_mul {Q R : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (z : E × F) :
    cutDer B A χ (fun z ↦ Q z * R z) z = cutDer B A χ Q z * R z + Q z * cutDer B A χ R z := by
  unfold cutDer
  rw [linDer_mul_fun hQ hR, linDer_mul_fun hQ hR]
  ring

theorem cutDer_exp_neg {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) (z : E × F) :
    cutDer B A χ (fun z ↦ Real.exp (-P z)) z = -(Real.exp (-P z) * cutDer B A χ P z) := by
  unfold cutDer
  rw [linDer_exp_neg_fun hP, linDer_exp_neg_fun hP]
  ring

/-- The derivative along `(B, A)` is the one along `B` plus the one along `A`. -/
theorem linDer_prodMap_split (B : E →L[ℝ] E) (A : F →L[ℝ] F) (Q : E × F → ℝ) (z : E × F) :
    linDer (B.prodMap A) Q z =
      linDer (B.prodMap 0) Q z + linDer ((0 : E →L[ℝ] E).prodMap A) Q z := by
  have h : (B.prodMap A) z = (B.prodMap (0 : F →L[ℝ] F)) z +
      ((0 : E →L[ℝ] E).prodMap A) z := by
    change (B z.1, A z.2) = (B z.1, (0 : F)) + ((0 : E), A z.2)
    rw [Prod.mk_add_mk, add_zero, zero_add]
  unfold linDer
  rw [h, map_add]

end CutDefinitions

section Cut

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Ω → F}

/-- **THE INTEGRAL AND THE DERIVATIVE ALONG A LIFT WITH A CUT-OFF.** For a linear field `A` of the
    point along which the law has no mean derivative and ANY smooth function `χ`, the derivative of
    the integral along `B` is the integral of the derivative along `(B, χ A)` plus the function
    times the derivative of `χ` along `A`. -/
theorem linDer_integral_cut (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {χ G : E × F → ℝ} (hχ : ContDiff ℝ ∞ χ) (hG : ContDiff ℝ ∞ G) (v : E) :
    linDer B (fun w ↦ ∫ ξ, G (w, ι ξ) ∂μ) v =
      ∫ ξ, (cutDer B A χ G (v, ι ξ) +
        G (v, ι ξ) * linDer ((0 : E →L[ℝ] E).prodMap A) χ (v, ι ξ)) ∂μ := by
  have hp : Continuous fun ξ ↦ (v, ι ξ) := continuous_const.prodMk hι
  have h1 := linDer_integral_param hι (lawInvariant_zero μ ι) B hG v
  have h2 := linDer_integral_param hι hA (0 : E →L[ℝ] E) (hχ.mul hG) v
  have h3 : linDer (0 : E →L[ℝ] E) (fun w ↦ ∫ ξ, χ (w, ι ξ) * G (w, ι ξ) ∂μ) v = 0 :=
    map_zero _
  rw [h3] at h2
  have i1 : Integrable (fun ξ ↦ linDer (B.prodMap 0) G (v, ι ξ)) μ :=
    integrable_comp_compact μ ((contDiff_linDer hG _).continuous.comp hp)
  have i2 : Integrable (fun ξ ↦ linDer ((0 : E →L[ℝ] E).prodMap A)
      (fun z ↦ χ z * G z) (v, ι ξ)) μ :=
    integrable_comp_compact μ ((contDiff_linDer (hχ.mul hG) _).continuous.comp hp)
  rw [h1, ← add_zero (∫ ξ, linDer (B.prodMap 0) G (v, ι ξ) ∂μ), h2, ← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change linDer (B.prodMap 0) G (v, ι ξ) +
      linDer ((0 : E →L[ℝ] E).prodMap A) (fun z ↦ χ z * G z) (v, ι ξ) = _
  rw [linDer_mul_fun hχ hG]
  unfold cutDer
  ring

/-- The derivative of the integral of the weight, and of the weight times a function. -/
theorem linDer_weight_cut (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {χ P : E × F → ℝ} (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P) (v : E) :
    linDer B (fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ) v =
        -∫ ξ, Real.exp (-P (v, ι ξ)) * cutForce B A χ P (v, ι ξ) ∂μ ∧
      ∀ Q : E × F → ℝ, ContDiff ℝ ∞ Q →
        linDer B (fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) * Q (w, ι ξ) ∂μ) v =
          (∫ ξ, Real.exp (-P (v, ι ξ)) * cutDer B A χ Q (v, ι ξ) ∂μ) -
            ∫ ξ, Real.exp (-P (v, ι ξ)) * (Q (v, ι ξ) * cutForce B A χ P (v, ι ξ)) ∂μ := by
  have hE : ContDiff ℝ ∞ fun z ↦ Real.exp (-P z) := hP.neg.exp
  have hp : Continuous fun ξ ↦ (v, ι ξ) := continuous_const.prodMk hι
  constructor
  · refine (linDer_integral_cut hι hA B hχ hE v).trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change cutDer B A χ (fun z ↦ Real.exp (-P z)) (v, ι ξ) + Real.exp (-P (v, ι ξ)) *
      linDer ((0 : E →L[ℝ] E).prodMap A) χ (v, ι ξ) = _
    rw [cutDer_exp_neg hP]
    unfold cutForce
    ring
  · intro Q hQ
    refine (linDer_integral_cut hι hA B hχ (hE.mul hQ) v).trans ?_
    have i1 : Integrable (fun ξ ↦ Real.exp (-P (v, ι ξ)) * cutDer B A χ Q (v, ι ξ)) μ :=
      integrable_comp_compact μ
        ((hE.continuous.mul (contDiff_cutDer hχ hQ).continuous).comp hp)
    have i2 : Integrable (fun ξ ↦ Real.exp (-P (v, ι ξ)) *
        (Q (v, ι ξ) * cutForce B A χ P (v, ι ξ))) μ :=
      integrable_comp_compact μ ((hE.continuous.mul
        (hQ.continuous.mul (contDiff_cutForce hχ hP).continuous)).comp hp)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change cutDer B A χ (fun z ↦ Real.exp (-P z) * Q z) (v, ι ξ) +
      Real.exp (-P (v, ι ξ)) * Q (v, ι ξ) *
        linDer ((0 : E →L[ℝ] E).prodMap A) χ (v, ι ξ) = _
    rw [cutDer_mul hE hQ, cutDer_exp_neg hP]
    unfold cutForce
    ring

/-- **THE DERIVATIVE OF A MEAN ALONG A LIFT WITH A CUT-OFF.** -/
theorem linDer_paramMean_cut (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {χ P Q : E × F → ℝ} (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) (v : E) :
    linDer B (paramMean μ ι P Q) v =
      paramMean μ ι P (cutDer B A χ Q) v - paramCov μ ι P Q (cutForce B A χ P) v := by
  have hz : ∀ w, 0 < ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ := fun w ↦
    potInt_pos μ (bddMeas_param hι hP.continuous w)
  obtain ⟨dZ, dN⟩ := linDer_weight_cut hι hA B hχ hP v
  have hprod : (fun w ↦ paramMean μ ι P Q w * ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ) =
      fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) * Q (w, ι ξ) ∂μ :=
    funext fun w ↦ div_mul_cancel₀ _ (hz w).ne'
  have h2 := linDer_mul_fun (contDiff_paramMean (μ := μ) hι hP hQ)
    (contDiff_paramInt (μ := μ) hι hP) B v
  rw [hprod, dN Q hQ, dZ] at h2
  have m : ∀ R : E × F → ℝ, paramMean μ ι P R v * ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ =
      ∫ ξ, Real.exp (-P (v, ι ξ)) * R (v, ι ξ) ∂μ := fun R ↦ div_mul_cancel₀ _ (hz v).ne'
  have c1 := m (cutDer B A χ Q)
  have c2 := m fun z ↦ Q z * cutForce B A χ P z
  have c3 := m (cutForce B A χ P)
  refine mul_right_cancel₀ (hz v).ne' ?_
  unfold paramCov
  linear_combination (-1 : ℝ) * h2 - c1 + c2 - paramMean μ ι P Q v * c3

/-- **THE FIRST DERIVATIVE OF THE FREE ENERGY** is the mean of the force along the lift with a
    cut-off. -/
theorem linDer_paramFree_cut (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {χ P : E × F → ℝ} (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P) (v : E) :
    linDer B (paramFree μ ι P) v = paramMean μ ι P (cutForce B A χ P) v := by
  have hz : ∀ w, 0 < ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ := fun w ↦
    potInt_pos μ (bddMeas_param hι hP.continuous w)
  have dZ := (linDer_weight_cut hι hA B hχ hP v).1
  have e : (fun w ↦ Real.exp (-paramFree μ ι P w)) =
      fun w ↦ ∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ := funext fun w ↦ by
    change Real.exp (- -Real.log (∫ ξ, Real.exp (-P (w, ι ξ)) ∂μ)) = _
    rw [neg_neg, Real.exp_log (hz w)]
  have h := linDer_exp_neg_fun (contDiff_paramFree (μ := μ) hι hP) B v
  have ev : Real.exp (-paramFree μ ι P v) = ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ := congrFun e v
  rw [e, dZ, ev, neg_inj] at h
  change linDer B (paramFree μ ι P) v =
    (∫ ξ, Real.exp (-P (v, ι ξ)) * cutForce B A χ P (v, ι ξ) ∂μ) /
      ∫ ξ, Real.exp (-P (v, ι ξ)) ∂μ
  rw [h, mul_div_cancel_left₀ _ (hz v).ne']

/-- **EVERY LIFT WITH A CUT-OFF GIVES A RULE**: for a linear field `A` of the point along which the
    law has no mean derivative and any smooth `χ`. -/
theorem liftRule_cut (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {χ P : E × F → ℝ} (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P) :
    LiftRule μ ι P B (cutDer B A χ) (cutForce B A χ P) where
  smooth := fun _ hQ ↦ contDiff_cutDer hχ hQ
  mul := fun _ _ hQ hR ↦ funext fun z ↦ cutDer_mul hQ hR z
  force := contDiff_cutForce hχ hP
  mean := fun _ hQ v ↦ ⟨contDiff_paramMean hι hP hQ, linDer_paramMean_cut hι hA B hχ hP hQ v⟩
  free := linDer_paramFree_cut hι hA B hχ hP

/-- The lifts of root 2694 give the rules with the joint derivative. -/
theorem liftRule_lin (hι : Continuous ι) {A : F →L[ℝ] F} (hA : LawInvariant μ ι A)
    (B : E →L[ℝ] E) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P) :
    LiftRule μ ι P B (linDer (B.prodMap A)) (linDer (B.prodMap A) P) where
  smooth := fun _ hQ ↦ contDiff_linDer hQ _
  mul := fun _ _ hQ hR ↦ funext fun z ↦ linDer_mul_fun hQ hR _ z
  force := contDiff_linDer hP _
  mean := fun _ hQ v ↦ linDerIs_mean hι hA B hP hQ v
  free := linDer_paramFree hι hA B hP

end Cut

/-! ## Section 3. Near a point where the cut-off is one, and where it is zero -/

section Near

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem linDer_congr_nhds (K : Z →L[ℝ] Z) {Q R : Z → ℝ} {z : Z} (h : Q =ᶠ[𝓝 z] R) :
    linDer K Q z = linDer K R z := by
  unfold linDer
  rw [h.fderiv_eq]

theorem eventuallyEq_linDer (K : Z →L[ℝ] Z) {Q R : Z → ℝ} {z : Z} (h : Q =ᶠ[𝓝 z] R) :
    linDer K Q =ᶠ[𝓝 z] linDer K R :=
  h.eventuallyEq_nhds.mono fun _ hy ↦ linDer_congr_nhds K hy

theorem linDer_const_near (K : Z →L[ℝ] Z) {χ : Z → ℝ} {c : ℝ} {z : Z}
    (h : χ =ᶠ[𝓝 z] fun _ ↦ c) : linDer K χ =ᶠ[𝓝 z] fun _ ↦ 0 := by
  refine (eventuallyEq_linDer K h).trans (Filter.Eventually.of_forall fun y ↦ ?_)
  change fderiv ℝ (fun _ ↦ c) y (K y) = 0
  rw [fderiv_const_apply]
  rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {B : E →L[ℝ] E} {A : F →L[ℝ] F} {χ : E × F → ℝ} {z : E × F}

/-- **Near a point where the cut-off is one** the derivative along the lift with the cut-off is the
    joint derivative along the field and its lift. -/
theorem eventuallyEq_cutDer_one (h1 : χ =ᶠ[𝓝 z] fun _ ↦ 1) {Q R : E × F → ℝ}
    (h : Q =ᶠ[𝓝 z] R) : cutDer B A χ Q =ᶠ[𝓝 z] linDer (B.prodMap A) R := by
  filter_upwards [h1, eventuallyEq_linDer (B.prodMap 0) h,
    eventuallyEq_linDer ((0 : E →L[ℝ] E).prodMap A) h] with y hy a1 a2
  unfold cutDer
  rw [hy, a1, a2, one_mul, ← linDer_prodMap_split]

theorem eventuallyEq_cutForce_one (h1 : χ =ᶠ[𝓝 z] fun _ ↦ 1) (P : E × F → ℝ) :
    cutForce B A χ P =ᶠ[𝓝 z] linDer (B.prodMap A) P := by
  filter_upwards [eventuallyEq_cutDer_one (B := B) (A := A) h1 (Filter.EventuallyEq.refl _ P),
    linDer_const_near ((0 : E →L[ℝ] E).prodMap A) h1] with y a1 a2
  unfold cutForce
  rw [a1, a2, sub_zero]

/-- **Near a point where the cut-off is zero** the derivative along the lift with the cut-off is the
    derivative along the field of the parameter alone: the lift is not read. -/
theorem eventuallyEq_cutDer_zero (h0 : χ =ᶠ[𝓝 z] fun _ ↦ 0) {Q R : E × F → ℝ}
    (h : Q =ᶠ[𝓝 z] R) : cutDer B A χ Q =ᶠ[𝓝 z] linDer (B.prodMap 0) R := by
  filter_upwards [h0, eventuallyEq_linDer (B.prodMap 0) h] with y hy a1
  unfold cutDer
  rw [hy, a1, zero_mul, add_zero]

theorem eventuallyEq_cutForce_zero (h0 : χ =ᶠ[𝓝 z] fun _ ↦ 0) (P : E × F → ℝ) :
    cutForce B A χ P =ᶠ[𝓝 z] linDer (B.prodMap 0) P := by
  filter_upwards [eventuallyEq_cutDer_zero (B := B) (A := A) h0 (Filter.EventuallyEq.refl _ P),
    linDer_const_near ((0 : E →L[ℝ] E).prodMap A) h0] with y a1 a2
  unfold cutForce
  rw [a1, a2, sub_zero]

/-- **A part of the potential that reads the point alone** has no derivative along a field of the
    parameter. -/
theorem linDer_param_add_point {f : F → ℝ} (hf : ContDiff ℝ ∞ f) {K : E × F → ℝ}
    (hK : ContDiff ℝ ∞ K) (B : E →L[ℝ] E) :
    linDer (B.prodMap 0) (fun z ↦ f z.2 + K z) = linDer (B.prodMap (0 : F →L[ℝ] F)) K := by
  funext z
  have h1 : ContDiff ℝ ∞ fun z : E × F ↦ f z.2 := hf.comp contDiff_snd
  rw [linDer_add_fun h1 hK]
  have h2 : linDer (B.prodMap (0 : F →L[ℝ] F)) (fun z : E × F ↦ f z.2) z = 0 := by
    have h : HasFDerivAt (fun z : E × F ↦ f z.2)
        ((fderiv ℝ f z.2).comp (ContinuousLinearMap.snd ℝ E F)) z :=
      (hasFDerivAt_of_smooth hf z.2).comp z hasFDerivAt_snd
    change fderiv ℝ (fun z : E × F ↦ f z.2) z (B z.1, (0 : F)) = 0
    rw [h.fderiv]
    change fderiv ℝ f z.2 (0 : F) = 0
    exact map_zero _
  rw [h2, zero_add]

variable {B₁ B₂ B₃ : E →L[ℝ] E} {A₁ A₂ A₃ : F →L[ℝ] F} {χ₁ χ₂ χ₃ : E × F → ℝ}

/-- **The joint derivatives up to the third order near a point where the cut-offs are one.** -/
theorem cutDers_at_one (h1 : χ₁ =ᶠ[𝓝 z] fun _ ↦ 1) (h2 : χ₂ =ᶠ[𝓝 z] fun _ ↦ 1)
    (h3 : χ₃ =ᶠ[𝓝 z] fun _ ↦ 1) (P : E × F → ℝ) :
    cutForce B₁ A₁ χ₁ P z = linDer (B₁.prodMap A₁) P z ∧
      cutDer B₂ A₂ χ₂ (cutForce B₁ A₁ χ₁ P) z =
        linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P) z ∧
      cutDer B₃ A₃ χ₃ (cutDer B₂ A₂ χ₂ (cutForce B₁ A₁ χ₁ P)) z =
        linDer (B₃.prodMap A₃) (linDer (B₂.prodMap A₂) (linDer (B₁.prodMap A₁) P)) z := by
  have a1 := eventuallyEq_cutForce_one (B := B₁) (A := A₁) h1 P
  have a2 := eventuallyEq_cutDer_one (B := B₂) (A := A₂) h2 a1
  have a3 := eventuallyEq_cutDer_one (B := B₃) (A := A₃) h3 a2
  exact ⟨a1.self_of_nhds, a2.self_of_nhds, a3.self_of_nhds⟩

/-- **The joint derivatives up to the third order near a point where the three cut-offs are zero**:
    the derivatives along the fields of the parameter alone of the part of the potential that reads
    the parameter. -/
theorem cutDers_at_zero (h1 : χ₁ =ᶠ[𝓝 z] fun _ ↦ 0) (h2 : χ₂ =ᶠ[𝓝 z] fun _ ↦ 0)
    (h3 : χ₃ =ᶠ[𝓝 z] fun _ ↦ 0) {f : F → ℝ} (hf : ContDiff ℝ ∞ f) {K : E × F → ℝ}
    (hK : ContDiff ℝ ∞ K) :
    cutForce B₁ A₁ χ₁ (fun z ↦ f z.2 + K z) z = linDer (B₁.prodMap 0) K z ∧
      cutDer B₂ A₂ χ₂ (cutForce B₁ A₁ χ₁ fun z ↦ f z.2 + K z) z =
        linDer (B₂.prodMap 0) (linDer (B₁.prodMap 0) K) z ∧
      cutDer B₃ A₃ χ₃ (cutDer B₂ A₂ χ₂ (cutForce B₁ A₁ χ₁ fun z ↦ f z.2 + K z)) z =
        linDer (B₃.prodMap 0) (linDer (B₂.prodMap 0) (linDer (B₁.prodMap 0) K)) z := by
  have a1 := eventuallyEq_cutForce_zero (B := B₁) (A := A₁) h1 fun z ↦ f z.2 + K z
  rw [linDer_param_add_point hf hK] at a1
  have a2 := eventuallyEq_cutDer_zero (B := B₂) (A := A₂) h2 a1
  have a3 := eventuallyEq_cutDer_zero (B := B₃) (A := A₃) h3 a2
  exact ⟨a1.self_of_nhds, a2.self_of_nhds, a3.self_of_nhds⟩

end Near

/-! ## Section 4. Bounds of the derivatives along a set of linear fields at a point -/

section Jets

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The iterated derivative along a list of linear fields; the head of the list acts last. -/
def linDers (l : List (Z →L[ℝ] Z)) (Q : Z → ℝ) : Z → ℝ := l.foldr linDer Q

theorem linDers_append (l l' : List (Z →L[ℝ] Z)) (Q : Z → ℝ) :
    linDers (l ++ l') Q = linDers l (linDers l' Q) := List.foldr_append

theorem linDers_snoc (l : List (Z →L[ℝ] Z)) (K : Z →L[ℝ] Z) (Q : Z → ℝ) :
    linDers (l ++ [K]) Q = linDers l (linDer K Q) := linDers_append l [K] Q

theorem contDiff_linDers {Q : Z → ℝ} (hQ : ContDiff ℝ ∞ Q) (l : List (Z →L[ℝ] Z)) :
    ContDiff ℝ ∞ (linDers l Q) := by
  induction l with
  | nil => exact hQ
  | cons K l ih => exact contDiff_linDer ih K

theorem linDers_add {Q R : Z → ℝ} (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (l : List (Z →L[ℝ] Z)) :
    linDers l (fun z ↦ Q z + R z) = fun z ↦ linDers l Q z + linDers l R z := by
  induction l with
  | nil => rfl
  | cons K l ih =>
    funext z
    change linDer K (linDers l fun z ↦ Q z + R z) z = _
    rw [ih, linDer_add_fun (contDiff_linDers hQ l) (contDiff_linDers hR l)]
    rfl

theorem linDers_sub {Q R : Z → ℝ} (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (l : List (Z →L[ℝ] Z)) :
    linDers l (fun z ↦ Q z - R z) = fun z ↦ linDers l Q z - linDers l R z := by
  induction l with
  | nil => rfl
  | cons K l ih =>
    funext z
    change linDer K (linDers l fun z ↦ Q z - R z) z = _
    rw [ih, linDer_sub_fun (contDiff_linDers hQ l) (contDiff_linDers hR l)]
    rfl

/-- **The derivatives of `Q` at `z` along the fields of the set `S`, up to the order `n`, are at
    most `C`.** -/
def JetLe (S : Set (Z →L[ℝ] Z)) (n : ℕ) (Q : Z → ℝ) (z : Z) (C : ℝ) : Prop :=
  ∀ l : List (Z →L[ℝ] Z), (∀ K ∈ l, K ∈ S) → l.length ≤ n → |linDers l Q z| ≤ C

variable {S : Set (Z →L[ℝ] Z)} {n m : ℕ} {Q R : Z → ℝ} {z : Z} {C D : ℝ}

theorem jetLe_nonneg (h : JetLe S n Q z C) : 0 ≤ C :=
  (abs_nonneg _).trans (h [] (fun _ hK ↦ absurd hK List.not_mem_nil) (Nat.zero_le n))

theorem jetLe_mono (h : JetLe S n Q z C) (hm : m ≤ n) (hC : C ≤ D) : JetLe S m Q z D :=
  fun l hl hlm ↦ (h l hl (hlm.trans hm)).trans hC

theorem jetLe_self (h : JetLe S n Q z C) : |Q z| ≤ C :=
  h [] (fun _ hK ↦ absurd hK List.not_mem_nil) (Nat.zero_le n)

theorem jetLe_linDer (h : JetLe S (n + 1) Q z C) {K : Z →L[ℝ] Z} (hK : K ∈ S) :
    JetLe S n (linDer K Q) z C := by
  intro l hl hln
  rw [← linDers_snoc]
  refine h (l ++ [K]) (fun K' hK' ↦ ?_) ?_
  · rcases List.mem_append.mp hK' with h' | h'
    · exact hl K' h'
    · rw [List.mem_singleton.mp h']
      exact hK
  · rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ hln

theorem jetLe_add (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (h : JetLe S n Q z C)
    (h' : JetLe S n R z D) : JetLe S n (fun z ↦ Q z + R z) z (C + D) := by
  intro l hl hln
  rw [linDers_add hQ hR]
  exact (abs_add_le _ _).trans (add_le_add (h l hl hln) (h' l hl hln))

theorem jetLe_sub (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (h : JetLe S n Q z C)
    (h' : JetLe S n R z D) : JetLe S n (fun z ↦ Q z - R z) z (C + D) := by
  intro l hl hln
  rw [linDers_sub hQ hR]
  exact (abs_sub _ _).trans (add_le_add (h l hl hln) (h' l hl hln))

/-- **The derivatives of a product** up to the order `n` are at most `2^n` times the product of the
    two bounds. -/
theorem abs_linDers_mul_le (l : List (Z →L[ℝ] Z)) (hl : ∀ K ∈ l, K ∈ S) :
    ∀ {Q R : Z → ℝ}, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ R → JetLe S l.length Q z C →
      JetLe S l.length R z D → |linDers l (fun z ↦ Q z * R z) z| ≤ 2 ^ l.length * (C * D) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro Q R _ _ h h'
    change |Q z * R z| ≤ 2 ^ 0 * (C * D)
    rw [abs_mul, pow_zero, one_mul]
    exact mul_le_mul (jetLe_self h) (jetLe_self h') (abs_nonneg _) (jetLe_nonneg h)
  | append_singleton l K ih =>
    intro Q R hQ hR h h'
    have hl' : ∀ K' ∈ l, K' ∈ S := fun K' hK' ↦ hl K' (List.mem_append_left _ hK')
    have hK : K ∈ S := hl K (List.mem_append_right _ (List.mem_singleton_self K))
    rw [List.length_append, List.length_singleton] at h h' ⊢
    have a1 := ih hl' (contDiff_linDer hQ K) hR (jetLe_linDer h hK)
      (jetLe_mono h' (Nat.le_succ _) le_rfl)
    have a2 := ih hl' hQ (contDiff_linDer hR K) (jetLe_mono h (Nat.le_succ _) le_rfl)
      (jetLe_linDer h' hK)
    have e : linDer K (fun z ↦ Q z * R z) = fun z ↦ linDer K Q z * R z + Q z * linDer K R z :=
      funext fun z ↦ linDer_mul_fun hQ hR K z
    rw [linDers_snoc, e, linDers_add ((contDiff_linDer hQ K).mul hR)
      (hQ.mul (contDiff_linDer hR K))]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    rw [pow_succ]
    ring

theorem jetLe_mul (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R) (h : JetLe S n Q z C)
    (h' : JetLe S n R z D) : JetLe S n (fun z ↦ Q z * R z) z (2 ^ n * (C * D)) := by
  intro l hl hln
  refine (abs_linDers_mul_le l hl hQ hR (jetLe_mono h hln le_rfl)
    (jetLe_mono h' hln le_rfl)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hln)
    (mul_nonneg (jetLe_nonneg h) (jetLe_nonneg h'))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {W : Set (E × F →L[ℝ] E × F)} {B : E →L[ℝ] E} {A : F →L[ℝ] F}
  {χ H : E × F → ℝ} {y : E × F} {X : ℝ}

/-- **The derivative along a lift with a cut-off lowers the order by one** and multiplies the bound
    by `1 + 2^n X`, `X` a bound of the derivatives of the cut-off. -/
theorem jetLe_cutDer (hχ : ContDiff ℝ ∞ χ) (hH : ContDiff ℝ ∞ H) (hB : B.prodMap 0 ∈ W)
    (hA : (0 : E →L[ℝ] E).prodMap A ∈ W) (h : JetLe W (n + 1) H y C) (hX : JetLe W n χ y X) :
    JetLe W n (cutDer B A χ H) y (C * (1 + 2 ^ n * X)) := by
  have h1 := jetLe_add (contDiff_linDer hH (B.prodMap 0))
    (hχ.mul (contDiff_linDer hH ((0 : E →L[ℝ] E).prodMap A))) (jetLe_linDer h hB)
    (jetLe_mul hχ (contDiff_linDer hH ((0 : E →L[ℝ] E).prodMap A)) hX (jetLe_linDer h hA))
  exact jetLe_mono h1 le_rfl (le_of_eq (by ring))

theorem jetLe_cutForce (hχ : ContDiff ℝ ∞ χ) (hH : ContDiff ℝ ∞ H) (hB : B.prodMap 0 ∈ W)
    (hA : (0 : E →L[ℝ] E).prodMap A ∈ W) (h : JetLe W (n + 1) H y C)
    (hX : JetLe W (n + 1) χ y X) :
    JetLe W n (cutForce B A χ H) y (C * (1 + 2 ^ n * X) + X) :=
  jetLe_sub (contDiff_cutDer hχ hH) (contDiff_linDer hχ _)
    (jetLe_cutDer hχ hH hB hA h (jetLe_mono hX (Nat.le_succ n) le_rfl)) (jetLe_linDer hX hA)

variable {B₁ B₂ B₃ : E →L[ℝ] E} {A₁ A₂ A₃ : F →L[ℝ] F} {χ₁ χ₂ χ₃ P : E × F → ℝ}

/-- **THE FUNCTIONS OF THE FORMULAS UP TO THE THIRD ORDER AT ANY POINT**, from bounds of the
    derivatives of the potential and of the cut-offs there. It is used where the cut-offs are
    between zero and one. -/
theorem abs_cutDers_le (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hP : ContDiff ℝ ∞ P)
    (hB₁ : B₁.prodMap 0 ∈ W) (hB₂ : B₂.prodMap 0 ∈ W) (hB₃ : B₃.prodMap 0 ∈ W)
    (hA₁ : (0 : E →L[ℝ] E).prodMap A₁ ∈ W) (hA₂ : (0 : E →L[ℝ] E).prodMap A₂ ∈ W)
    (hA₃ : (0 : E →L[ℝ] E).prodMap A₃ ∈ W) (h : JetLe W 3 P y C) (h1 : JetLe W 3 χ₁ y X)
    (h2 : JetLe W 3 χ₂ y X) (h3 : JetLe W 3 χ₃ y X) (hχ₃ : ContDiff ℝ ∞ χ₃) :
    |cutForce B₁ A₁ χ₁ P y| ≤ C * (1 + 4 * X) + X ∧
      |cutDer B₂ A₂ χ₂ (cutForce B₁ A₁ χ₁ P) y| ≤ (C * (1 + 4 * X) + X) * (1 + 2 * X) ∧
      |cutDer B₃ A₃ χ₃ (cutDer B₂ A₂ χ₂ (cutForce B₁ A₁ χ₁ P)) y| ≤
        (C * (1 + 4 * X) + X) * (1 + 2 * X) * (1 + X) := by
  have e1 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have a1 := jetLe_cutForce (n := 2) hχ₁ hP hB₁ hA₁ h h1
  rw [e1] at a1
  have s1 := contDiff_cutForce (B := B₁) (A := A₁) hχ₁ hP
  have a2 := jetLe_cutDer (n := 1) hχ₂ s1 hB₂ hA₂ a1 (jetLe_mono h2 (by norm_num) le_rfl)
  rw [pow_one] at a2
  have s2 := contDiff_cutDer (B := B₂) (A := A₂) hχ₂ s1
  have a3 := jetLe_cutDer (n := 0) hχ₃ s2 hB₃ hA₃ a2 (jetLe_mono h3 (by norm_num) le_rfl)
  rw [pow_zero, one_mul] at a3
  exact ⟨jetLe_self a1, jetLe_self a2, jetLe_self a3⟩

end Jets

end

end Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
