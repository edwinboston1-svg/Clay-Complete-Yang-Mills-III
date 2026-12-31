/-
  Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D
  For ANY joint potential `Φ τ x` on a box (no form of the kernel is assumed) and ANY fine
  direction `w`: the first variation of the marginal is the fibre mean of the JOINT derivative
  `J = ∂_τ Φ + Σ_i w_i ∂_i Φ` plus a face term, and the fibre mean of `J` has the derivative
  (mean of the joint derivative of `J`) minus (variance of `J`) plus face terms.
-/
import Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D

/-!
# The derivatives of a marginal along any joint direction, with the face terms

## What it binds

The box mean `boxProbExpect`, the effective potential `boxMarginalNegLog` of a joint potential
`Φ τ x` on a chart box, its first variation and the response of a box mean (root 983), and
the Schwinger-Dyson identity of a box along a direction (root 991, `boxProbExpect_dir_ibp`).

## What the module proves

* `JDW0` (`dir_force_mean_eq`). THE MEAN FORCE ALONG A DIRECTION IS A FACE TERM:
  `(b − a) E[Σ_i w_i ∂_i u] = −S₀(w)`.
* `JDW1` (`boxMarginal_first_variation_along_joint_direction`). THE FIRST VARIATION ALONG A
  JOINT DIRECTION: the effective potential has in `τ` a derivative `Dv` with
  `(b − a) Dv = (b − a) E[∂_τ Φ + Σ_i w_i ∂_i Φ] + S₀(w)`, for EVERY fine direction `w`.
* `JDW2` (`hasDerivAt_jointDerivative_mean`). THE RESPONSE OF THE MEAN OF THE JOINT DERIVATIVE:
  for `J` equal at the time `t` to `∂_τ Φ + Σ_i w_i ∂_i Φ`, with its derivative `Jt` in `τ` and
  its coordinate derivatives `dJ i`, the fibre mean of `J` has a derivative `Dv` with
  `(b − a) Dv = (b − a) (E[Jt + Σ_i w_i dJ_i] − Var(J)) − S_J(w) + E[J] S₀(w)`.
* `JDW3` (`jointDerivative_mean_response_sandwich`). THE TWO SIDES: FROM a midpoint modulus `κ`
  of the potential at the time `t` and an `L`-Lipschitz `J t` on the box, that response lies
  between the value with `Var(J)` replaced by `L² / κ` and the value with it replaced by `0`.

## How it meets the other roots

Root 983 is the case `w = 0`: the first variation is the mean of `∂_τ Φ` and the response of
that mean is `E[∂_τ² Φ] − Var(∂_τ Φ)`. Root 993 is the case of a Gaussian kernel at the
identity block map with `w` the coarse direction: there the joint derivative of the fibre
potential is the fine force alone. Here no form of the kernel is assumed: for the stapled
kernel of the lattice in a chart, the joint derivative along a lift is the fine force along
the lift plus the defect of the kernel under the joint move, and `JDW1`, `JDW2` read the
variations of the integrated slice through it. That is the form parts (d1), (d2) of the rung
tool take on a chart box (Task B1 of the plan of the seven statements): the classical term
is the mean of the second joint derivative, the one-loop term is minus the variance of the
first. The count read from root 961 stays seven.

## Its strength

Identities, multiplied through by `b − a` (no division). `JDW2` takes `J`, `Jt`, `dJ` as data
with their derivative relations; no derivative of a finite sum is formed. The face terms are
explicit and are not bounded here.

## The domain of the theorems

Every dimension, every box with `a < b`, every fine direction `w`, every jointly continuous
potential with the stated derivatives, every time.
-/

set_option autoImplicit false

namespace Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D

noncomputable section

/-! ## Section 0 (`JDW0`). The mean force along a direction -/

/-- **`JDW0` (`dir_force_mean_eq`).** THE MEAN FORCE ALONG A DIRECTION IS A FACE TERM. -/
theorem dir_force_mean_eq {a b : ℝ} (hlt : a < b) {D : ℕ} (w : Fin D → ℝ)
    {u : (Fin D → ℝ) → ℝ} {du : Fin D → (Fin D → ℝ) → ℝ}
    (hu : Continuous u) (hdu : ∀ i, Continuous (du i))
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ u (Function.update x i r)) (du i (Function.update x i s)) s) :
    (b - a) * boxProbExpect D a b u (fun x ↦ ∑ i, w i * du i x) =
      -∑ i, w i *
        ((boxIterIntegral D a b
              (fun x ↦ (1 : ℝ) * Real.exp (-u (Function.update x i b))) -
            boxIterIntegral D a b
              (fun x ↦ (1 : ℝ) * Real.exp (-u (Function.update x i a)))) /
          boxIterIntegral D a b (fun x ↦ Real.exp (-u x))) := by
  have hP : Continuous fun x : Fin D → ℝ ↦ ∑ i, w i * du i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdu i)
  have hsd : (b - a) * boxProbExpect D a b u
        (fun x ↦ ∑ i, w i * ((0 : ℝ) - 1 * du i x)) =
      ∑ i, w i *
        ((boxIterIntegral D a b
              (fun x ↦ (1 : ℝ) * Real.exp (-u (Function.update x i b))) -
            boxIterIntegral D a b
              (fun x ↦ (1 : ℝ) * Real.exp (-u (Function.update x i a)))) /
          boxIterIntegral D a b (fun x ↦ Real.exp (-u x))) :=
    boxProbExpect_dir_ibp hlt w (g := fun _ ↦ 1) (dg := fun _ _ ↦ 0) hu hdu
      continuous_const (fun _ ↦ continuous_const) hud (fun _ _ s ↦ hasDerivAt_const s 1)
  have efun : (fun x : Fin D → ℝ ↦ ∑ i, w i * ((0 : ℝ) - 1 * du i x)) =
      fun x ↦ (-1 : ℝ) * ∑ i, w i * du i x := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [efun, boxProbExpect_const_mul (φ := fun x ↦ ∑ i, w i * du i x) hu hP (-1)] at hsd
  linear_combination (-1 : ℝ) * hsd

/-! ## Section 1 (`JDW1`). The first variation along a joint direction -/

/-- **`JDW1` (`boxMarginal_first_variation_along_joint_direction`).** THE FIRST VARIATION OF A
    MARGINAL ALONG ANY JOINT DIRECTION: for every fine direction `w`, the effective potential
    has in the parameter a derivative `Dv` with
    `(b − a) Dv = (b − a) E[∂_τ Φ + Σ_i w_i ∂_i Φ] + S₀(w)`. -/
theorem boxMarginal_first_variation_along_joint_direction {a b : ℝ} (hlt : a < b) {D : ℕ}
    (w : Fin D → ℝ) {Φ Φ₁ : ℝ → (Fin D → ℝ) → ℝ} {dΦ : Fin D → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (t : ℝ) (hdΦ : ∀ i, Continuous (dΦ i))
    (hxd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ Φ t (Function.update x i r)) (dΦ i (Function.update x i s)) s) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) τ) Dv t ∧
      (b - a) * Dv =
        (b - a) * boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x + ∑ i, w i * dΦ i x) +
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) := by
  have hU := continuous_param_slice Φ hΦ t
  have hΦ₁t := continuous_param_slice Φ₁ hΦ₁ t
  have hP : Continuous fun x : Fin D → ℝ ↦ ∑ i, w i * dΦ i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdΦ i)
  have h1 := hasDerivAt_boxMarginalNegLog_of_continuous hlt D (Φ := Φ) (Φ₁ := Φ₁) hΦ hΦ₁ hd t
  have h0 := dir_force_mean_eq hlt w hU hdΦ hxd
  refine ⟨_, h1, ?_⟩
  rw [boxProbExpect_add (φ := Φ₁ t) (ψ := fun x ↦ ∑ i, w i * dΦ i x) hU hΦ₁t hP]
  linear_combination (-1 : ℝ) * h0

/-! ## Section 2 (`JDW2`). The response of the mean of the joint derivative -/

/-- **`JDW2` (`hasDerivAt_jointDerivative_mean`).** THE RESPONSE OF THE MEAN OF THE JOINT
    DERIVATIVE: the fibre mean of `J = ∂_τ Φ + Σ_i w_i ∂_i Φ` has a derivative `Dv` with
    `(b − a) Dv = (b − a) (E[Jt + Σ_i w_i dJ_i] − Var(J)) − S_J(w) + E[J] S₀(w)`. -/
theorem hasDerivAt_jointDerivative_mean {a b : ℝ} (hlt : a < b) {D : ℕ} (w : Fin D → ℝ)
    {Φ Φ₁ J Jt : ℝ → (Fin D → ℝ) → ℝ} {dΦ dJ : Fin D → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hJc : Continuous fun p : ℝ × (Fin D → ℝ) ↦ J p.1 p.2)
    (hJtc : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Jt p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hJd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ J σ x) (Jt τ x) τ)
    (t : ℝ) (hdΦ : ∀ i, Continuous (dΦ i)) (hdJ : ∀ i, Continuous (dJ i))
    (hxd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ Φ t (Function.update x i r)) (dΦ i (Function.update x i s)) s)
    (hJx : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ J t (Function.update x i r)) (dJ i (Function.update x i s)) s)
    (hJ : ∀ x, J t x = Φ₁ t x + ∑ i, w i * dΦ i x) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (J τ)) Dv t ∧
      (b - a) * Dv =
        (b - a) *
            (boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) -
              (boxProbExpect D a b (Φ t) (fun x ↦ J t x ^ 2) -
                boxProbExpect D a b (Φ t) (J t) ^ 2)) -
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ J t (Function.update x i b) *
                    Real.exp (-Φ t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ J t (Function.update x i a) *
                    Real.exp (-Φ t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) +
          boxProbExpect D a b (Φ t) (J t) *
            ∑ i, w i *
              ((boxIterIntegral D a b
                    (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i b))) -
                  boxIterIntegral D a b
                    (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) := by
  have hU := continuous_param_slice Φ hΦ t
  have hΦ₁t := continuous_param_slice Φ₁ hΦ₁ t
  have hJt := continuous_param_slice J hJc t
  have hJtt := continuous_param_slice Jt hJtc t
  have hP : Continuous fun x : Fin D → ℝ ↦ ∑ i, w i * dΦ i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdΦ i)
  have hC : Continuous fun x : Fin D → ℝ ↦ ∑ i, w i * dJ i x :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdJ i)
  have hresp := hasDerivAt_boxProbExpect_observable hlt D (Φ := Φ) (Φ₁ := Φ₁) (g := J)
    (g₁ := Jt) hΦ hΦ₁ hJc hJtc hd hJd t
  have h0 := dir_force_mean_eq hlt w hU hdΦ hxd
  have eΦ₁ : Φ₁ t = fun x ↦ J t x - ∑ i, w i * dΦ i x := by
    funext x
    rw [hJ x]
    ring
  have hEΦ₁ : boxProbExpect D a b (Φ t) (Φ₁ t) =
      boxProbExpect D a b (Φ t) (J t) -
        boxProbExpect D a b (Φ t) (fun x ↦ ∑ i, w i * dΦ i x) := by
    rw [eΦ₁, boxProbExpect_sub (φ := J t) (ψ := fun x ↦ ∑ i, w i * dΦ i x) hU hJt hP]
  have hEJΦ₁ : boxProbExpect D a b (Φ t) (fun x ↦ J t x * Φ₁ t x) =
      boxProbExpect D a b (Φ t) (fun x ↦ J t x ^ 2) -
        boxProbExpect D a b (Φ t) (fun x ↦ J t x * ∑ i, w i * dΦ i x) := by
    have e : (fun x : Fin D → ℝ ↦ J t x * Φ₁ t x) =
        fun x ↦ J t x ^ 2 - J t x * ∑ i, w i * dΦ i x := by
      funext x
      rw [congrFun eΦ₁ x]
      ring
    rw [e, boxProbExpect_sub (φ := fun x ↦ J t x ^ 2)
      (ψ := fun x ↦ J t x * ∑ i, w i * dΦ i x) hU (hJt.pow 2) (hJt.mul hP)]
  have hEsum : boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) =
      boxProbExpect D a b (Φ t) (Jt t) +
        boxProbExpect D a b (Φ t) (fun x ↦ ∑ i, w i * dJ i x) :=
    boxProbExpect_add (φ := Jt t) (ψ := fun x ↦ ∑ i, w i * dJ i x) hU hJtt hC
  have hsd := boxProbExpect_dir_ibp hlt w (g := J t) (du := dΦ) (dg := dJ) hU hdΦ hJt hdJ
    hxd hJx
  have efun : (fun x : Fin D → ℝ ↦ ∑ i, w i * (dJ i x - J t x * dΦ i x)) =
      fun x ↦ (∑ i, w i * dJ i x) - J t x * ∑ i, w i * dΦ i x := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [efun, boxProbExpect_sub (φ := fun x ↦ ∑ i, w i * dJ i x)
    (ψ := fun x ↦ J t x * ∑ i, w i * dΦ i x) hU hC (hJt.mul hP)] at hsd
  have key : (b - a) *
        (boxProbExpect D a b (Φ t) (Jt t) -
          (boxProbExpect D a b (Φ t) (fun x ↦ J t x * Φ₁ t x) -
            boxProbExpect D a b (Φ t) (J t) * boxProbExpect D a b (Φ t) (Φ₁ t))) =
      (b - a) *
          (boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) -
            (boxProbExpect D a b (Φ t) (fun x ↦ J t x ^ 2) -
              boxProbExpect D a b (Φ t) (J t) ^ 2)) -
        ∑ i, w i *
          ((boxIterIntegral D a b
                (fun x ↦ J t (Function.update x i b) *
                  Real.exp (-Φ t (Function.update x i b))) -
              boxIterIntegral D a b
                (fun x ↦ J t (Function.update x i a) *
                  Real.exp (-Φ t (Function.update x i a)))) /
            boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) +
        boxProbExpect D a b (Φ t) (J t) *
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) := by
    rw [hEΦ₁, hEJΦ₁, hEsum]
    linear_combination (-1 : ℝ) * hsd - boxProbExpect D a b (Φ t) (J t) * h0
  exact ⟨_, hresp, key⟩

/-! ## Section 3 (`JDW3`). The two sides of the response -/

/-- **`JDW3` (`jointDerivative_mean_response_sandwich`).** THE TWO SIDES OF THE RESPONSE: FROM a
    midpoint modulus `κ > 0` of the potential at the time `t` on the box and an `L`-Lipschitz
    joint derivative `J t` on the box, the response `Dv` of the mean of `J` lies between
    `(b − a) (E[Jt + Σ_i w_i dJ_i] − L² / κ)` and `(b − a) E[Jt + Σ_i w_i dJ_i]`, each with the
    face terms `− S_J(w) + E[J] S₀(w)`. -/
theorem jointDerivative_mean_response_sandwich {a b : ℝ} (hlt : a < b) {D : ℕ}
    (w : Fin D → ℝ)
    {Φ Φ₁ J Jt : ℝ → (Fin D → ℝ) → ℝ} {dΦ dJ : Fin D → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hJc : Continuous fun p : ℝ × (Fin D → ℝ) ↦ J p.1 p.2)
    (hJtc : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Jt p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hJd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ J σ x) (Jt τ x) τ)
    (t : ℝ) (hdΦ : ∀ i, Continuous (dΦ i)) (hdJ : ∀ i, Continuous (dJ i))
    (hxd : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ Φ t (Function.update x i r)) (dΦ i (Function.update x i s)) s)
    (hJx : ∀ (i : Fin D) (x : Fin D → ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ J t (Function.update x i r)) (dJ i (Function.update x i s)) s)
    (hJ : ∀ x, J t x = Φ₁ t x + ∑ i, w i * dΦ i x)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hsc : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ t (fun i ↦ (x i + x' i) / 2) ≤
        (Φ t x + Φ t x') / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hlip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |J t x - J t x'| ≤ L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    ∃ Dv : ℝ,
      HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (J τ)) Dv t ∧
      (b - a) *
            (boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) - L ^ 2 / κ) -
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ J t (Function.update x i b) *
                    Real.exp (-Φ t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ J t (Function.update x i a) *
                    Real.exp (-Φ t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) +
          boxProbExpect D a b (Φ t) (J t) *
            ∑ i, w i *
              ((boxIterIntegral D a b
                    (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i b))) -
                  boxIterIntegral D a b
                    (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) ≤
        (b - a) * Dv ∧
      (b - a) * Dv ≤
        (b - a) * boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) -
          ∑ i, w i *
            ((boxIterIntegral D a b
                  (fun x ↦ J t (Function.update x i b) *
                    Real.exp (-Φ t (Function.update x i b))) -
                boxIterIntegral D a b
                  (fun x ↦ J t (Function.update x i a) *
                    Real.exp (-Φ t (Function.update x i a)))) /
              boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) +
          boxProbExpect D a b (Φ t) (J t) *
            ∑ i, w i *
              ((boxIterIntegral D a b
                    (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i b))) -
                  boxIterIntegral D a b
                    (fun x ↦ (1 : ℝ) * Real.exp (-Φ t (Function.update x i a)))) /
                boxIterIntegral D a b (fun x ↦ Real.exp (-Φ t x))) := by
  obtain ⟨Dv, hD, hEq⟩ := hasDerivAt_jointDerivative_mean hlt w hΦ hΦ₁ hJc hJtc hd hJd t hdΦ
    hdJ hxd hJx hJ
  have hU := continuous_param_slice Φ hΦ t
  have hJt := continuous_param_slice J hJc t
  have hup := boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL hU hJt hsc hlip
  have hlo := boxVariance_nonneg hlt hU hJt
  have hba : 0 ≤ b - a := by linarith
  have m1 := mul_le_mul_of_nonneg_left
    (show boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) - L ^ 2 / κ ≤
        boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) -
          (boxProbExpect D a b (Φ t) (fun x ↦ J t x ^ 2) -
            boxProbExpect D a b (Φ t) (J t) ^ 2) by linarith) hba
  have m2 := mul_le_mul_of_nonneg_left
    (show boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) -
          (boxProbExpect D a b (Φ t) (fun x ↦ J t x ^ 2) -
            boxProbExpect D a b (Φ t) (J t) ^ 2) ≤
        boxProbExpect D a b (Φ t) (fun x ↦ Jt t x + ∑ i, w i * dJ i x) by linarith) hba
  refine ⟨Dv, hD, ?_, ?_⟩
  · rw [hEq]
    linarith
  · rw [hEq]
    linarith

end

end Aperanton.MarginalDerivativesAlongAnyJointDirectionWithFaces4D
