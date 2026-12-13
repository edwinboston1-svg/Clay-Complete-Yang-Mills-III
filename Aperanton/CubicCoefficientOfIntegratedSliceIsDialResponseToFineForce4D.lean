/-
  Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D
  The third centred moment of the first coordinate of a box density, times ANY number `κ`, is
  minus the covariance of the squared deviation with the anharmonic force `∂₀u − κ x₀`, plus two
  face terms (three rungs of the moment ladder of the box integration by parts).  Under a
  Gaussian kernel the choice `κ = α` removes the kernel: the cubic coefficient of the integrated
  slice along the first coordinate is `α²` times the fibre covariance of the squared deviation
  with the fine force, the dial response of the stiffness at the dial observable `∂₀W`, minus
  the face terms.
-/
import Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D

/-!
# The cubic coefficient of the integrated slice is the dial response to the fine force

## What it binds

The box mean `boxProbExpect`, the integration by parts on a box in its first coordinate with
the two face weights `faceWeight` (root 988), the block kernel of root 984 at the identity
block map along the first coordinate with its fibre force `firstCoordFibreForce` (root 990),
the third variation of the stiffness (`blockKernel_stiffness_third_variation`, root 984) and
the dial response of the stiffness (`dial_stiffness_response`, root 984).

## What the module proves

* `CCD0` (`boxProbExpect_centred_cube`, `boxProbExpect_centredSq_mul`). The centred third
  moment of a continuous `f` is `E[f³] − 3 E[f²] m + 2 m³` at `m = E[f]`; the box mean of
  `(f − m)² R` is `E[f² R] − 2 m E[f R] + m² E[R]`.
* `CCD1` (`boxProbExpect_succ_force_mean_eq`, `boxProbExpect_succ_second_virial_eq`). TWO MORE
  RUNGS OF THE MOMENT LADDER: the mean force is minus the difference of the two face weights
  over the normaliser; the box mean of `2 (x₀ − m) − (x₀ − m)² ∂₀u` is
  `((b − m)² W_b − (a − m)² W_a) / Z`.
* `CCD2` (`boxProbExpect_succ_centredCube_mul_eq`). THE THIRD CENTRED MOMENT AGAINST ANY
  STIFFNESS: for every number `κ`, with `m` the box mean of `x₀`,
  `κ E[(x₀ − m)³] = −(E[(x₀ − m)² r] − E[(x₀ − m)²] E[r]) + f₀ E[(x₀ − m)²] − f₂`,
  `r = ∂₀u − κ x₀` the anharmonic force, `f₀ = (W_b − W_a) / Z`,
  `f₂ = ((b − m)² W_b − (a − m)² W_a) / Z`.
* `CCD3` (`boxProbExpect_succ_centredCube_mul_sq_le`). THE BOUND:
  `(κ E[(x₀ − m)³] − f₀ E[(x₀ − m)²] + f₂)² ≤ E[(x₀ − m)⁴] E[(r − E[r])²]`.
* `CCD4` (`firstCoord_fibre_centredCube_mul_sharpness_eq`). UNDER THE KERNEL, `κ = α`: the
  kernel's force drops out of the covariance,
  `α E[(x₀ − m)³] = −(E[(x₀ − m)² ∂₀W] − E[(x₀ − m)²] E[∂₀W]) + f₀ E[(x₀ − m)²] − f₂`,
  the means under the fibre.
* `CCD5` (`firstCoord_kernel_stiffness_third_variation`). THE CUBIC COEFFICIENT: the stiffness
  `α − α² (E[x₀²] − E[x₀]²)` of the marginal of the box has along the line the derivative
  `α² ((E[x₀² ∂₀W] − E[x₀²] E[∂₀W]) − 2 E[x₀] (E[x₀ ∂₀W] − E[x₀] E[∂₀W]))
    − α² (f₀ E[(x₀ − m)²] − f₂)`.
* `CCD6` (`firstCoord_kernel_cubic_eq_dial_response`). THE CUBIC COEFFICIENT IS THE DIAL
  RESPONSE TO THE FINE FORCE: the derivative of the stiffness along the coarse line and its
  derivative in the dial `λ` of the fibre potential `Φ + λ ∂₀W` at `λ = 0` differ by
  `α² (f₀ E[(x₀ − m)²] − f₂)`.
* `CCD7` (`blockKernelForce_id_single_zero`, `blockKernelForce_eq_fineForce_sub_fibreForce`,
  `firstCoord_kernelForce_mean_eq_fineForce_mean`). THE MEAN KERNEL FORCE IS THE MEAN FINE FORCE
  PLUS THE FACE TERM `f₀`.
* `CCD8` (`hasDerivAt_firstCoord_fineForce_mean`). THE KERNEL DROPS OUT: along the coarse line
  the fibre mean of `∂₀W` has the derivative `E[∂₀²W] − Var(∂₀W)` minus the face term of the
  fine force plus `E[∂₀W] f₀`. The sharpness `α` does not occur in it.
* `CCD9` (`firstCoord_boxMarginal_first_variation_eq_fineForce_mean`). THE FIRST VARIATION OF
  THE INTEGRATED SLICE: the effective potential of the box has along the first coordinate the
  derivative `E[∂₀W] + f₀`.

## How it meets the other roots

Root 984 holds the third variation as `−α³` times the third cumulant of the block variable and
the dial response as `α²` times the covariance of the centred square with the dial's
observable. `CCD6` joins the two: part (d1)'s clause on the third derivatives of the
integrated slice (Task B1 of the plan of the seven statements) and part (d3) read ONE
functional of the fibre, the covariance of the squared deviation of the block variable, at the
observables `∂₀W` and the action of a region. The variance bounds on file give the third
cumulant one order short of (d1)'s clause; `CCD2` is the identity behind the missing order: the
third centred moment is a covariance with the ANHARMONIC part of the force, which is `0` for a
quadratic potential in one variable. The count read from root 961 stays seven.

## Its strength

Identities and one Cauchy-Schwarz. The derivative of the potential is asked along the first
coordinate at every point. The module bounds neither the face weights nor the covariance with
the fine force; in more than one variable the fine force holds the couplings to the other
coordinates.

## The domain of the theorems

Every dimension `D + 1`, every box with `a < b` (`a ≤ b` in `CCD1`), every number `κ`, every
sharpness `α`, every `y`, every time; the first coordinate.
-/

set_option autoImplicit false

namespace Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BlockKernelStiffnessIsFibreVarianceWithCumulantResponses4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
open Aperanton.BoxCramerRaoWithMeanCurvature4D
open Aperanton.KernelStiffnessUpperSideByMeanCurvatureOnABox4D

noncomputable section

/-! ## Section 0 (`CCD0`). Centred moments of a box mean -/

/-- **`CCD0` (`boxProbExpect_centred_cube`).** The centred third moment of a continuous `f`
    under a box density is `E[f³] − 3 E[f²] m + 2 m³` at `m = E[f]`. -/
theorem boxProbExpect_centred_cube {a b : ℝ} (hlt : a < b) {D : ℕ}
    {U f : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) (m : ℝ)
    (hm : m = boxProbExpect D a b U f) :
    boxProbExpect D a b U (fun x ↦ (f x - m) ^ 3) =
      boxProbExpect D a b U (fun x ↦ f x ^ 3) -
        3 * boxProbExpect D a b U (fun x ↦ f x ^ 2) * m + 2 * m ^ 3 := by
  have e : (fun x : Fin D → ℝ ↦ (f x - m) ^ 3) =
      fun x ↦ (f x ^ 3 + (-3 * m) * f x ^ 2) + ((3 * m ^ 2) * f x + (-(m ^ 3))) := by
    funext x
    ring
  rw [e, boxProbExpect_add (φ := fun x ↦ f x ^ 3 + (-3 * m) * f x ^ 2)
      (ψ := fun x ↦ (3 * m ^ 2) * f x + (-(m ^ 3))) hU
      ((hf.pow 3).add (continuous_const.mul (hf.pow 2)))
      ((continuous_const.mul hf).add continuous_const),
    boxProbExpect_add (φ := fun x ↦ f x ^ 3) (ψ := fun x ↦ (-3 * m) * f x ^ 2) hU (hf.pow 3)
      (continuous_const.mul (hf.pow 2)),
    boxProbExpect_const_mul (φ := fun x ↦ f x ^ 2) hU (hf.pow 2) (-3 * m),
    boxProbExpect_add (φ := fun x ↦ (3 * m ^ 2) * f x) (ψ := fun _ ↦ -(m ^ 3)) hU
      (continuous_const.mul hf) continuous_const,
    boxProbExpect_const_mul (φ := f) hU hf (3 * m ^ 2),
    boxProbExpect_const hlt hU (-(m ^ 3)), ← hm]
  ring

/-- **`CCD0` (`boxProbExpect_centredSq_mul`).** The box mean of `(f − m)² R` in the moments of
    `f` against `R`. -/
theorem boxProbExpect_centredSq_mul {a b : ℝ} {D : ℕ}
    {U f R : (Fin D → ℝ) → ℝ} (hU : Continuous U) (hf : Continuous f) (hR : Continuous R)
    (m : ℝ) :
    boxProbExpect D a b U (fun x ↦ (f x - m) ^ 2 * R x) =
      boxProbExpect D a b U (fun x ↦ f x ^ 2 * R x) -
        2 * m * boxProbExpect D a b U (fun x ↦ f x * R x) +
        m ^ 2 * boxProbExpect D a b U R := by
  have e : (fun x : Fin D → ℝ ↦ (f x - m) ^ 2 * R x) =
      fun x ↦ (f x ^ 2 * R x + (-2 * m) * (f x * R x)) + (m ^ 2) * R x := by
    funext x
    ring
  rw [e, boxProbExpect_add (φ := fun x ↦ f x ^ 2 * R x + (-2 * m) * (f x * R x))
      (ψ := fun x ↦ (m ^ 2) * R x) hU
      (((hf.pow 2).mul hR).add (continuous_const.mul (hf.mul hR)))
      (continuous_const.mul hR),
    boxProbExpect_add (φ := fun x ↦ f x ^ 2 * R x) (ψ := fun x ↦ (-2 * m) * (f x * R x)) hU
      ((hf.pow 2).mul hR) (continuous_const.mul (hf.mul hR)),
    boxProbExpect_const_mul (φ := fun x ↦ f x * R x) hU (hf.mul hR) (-2 * m),
    boxProbExpect_const_mul (φ := R) hU hR (m ^ 2)]
  ring

/-! ## Section 1 (`CCD1`). Two more rungs of the moment ladder -/

/-- **`CCD1` (`boxProbExpect_succ_force_mean_eq`).** THE MEAN FORCE: the box mean of the
    derivative of the potential in the first coordinate is minus the difference of the two
    face weights over the normaliser. -/
theorem boxProbExpect_succ_force_mean_eq {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀) :
    boxProbExpect (D + 1) a b u du =
      -((faceWeight D a b u b - faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x))) := by
  have h : boxProbExpect (D + 1) a b u (fun x ↦ (0 : ℝ) - 1 * du x) =
      (boxIterIntegral D a b (fun xs ↦ (1 : ℝ) * Real.exp (-u (Fin.cons b xs))) -
        boxIterIntegral D a b (fun xs ↦ (1 : ℝ) * Real.exp (-u (Fin.cons a xs)))) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) :=
    boxProbExpect_succ_ibp hab D (g := fun _ ↦ 1) (dg := fun _ ↦ 0) hu hdu
      continuous_const continuous_const hud (fun x₀ _ ↦ hasDerivAt_const x₀ 1)
  have e1 : (fun x : Fin (D + 1) → ℝ ↦ (0 : ℝ) - 1 * du x) = fun x ↦ (-1 : ℝ) * du x := by
    funext x
    ring
  have e2 : ∀ c : ℝ, (fun xs : Fin D → ℝ ↦ (1 : ℝ) * Real.exp (-u (Fin.cons c xs))) =
      fun xs ↦ Real.exp (-u (Fin.cons c xs)) := fun c ↦ by
    funext xs
    rw [one_mul]
  rw [e1, boxProbExpect_const_mul (φ := du) hu hdu (-1), e2 b, e2 a] at h
  unfold faceWeight
  linarith

/-- **`CCD1` (`boxProbExpect_succ_second_virial_eq`).** THE SECOND VIRIAL: the box mean of
    `2 (x₀ − m) − (x₀ − m)² ∂₀u` is `((b − m)² W_b − (a − m)² W_a) / Z`. -/
theorem boxProbExpect_succ_second_virial_eq {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀) (m : ℝ) :
    boxProbExpect (D + 1) a b u (fun x ↦ 2 * (x 0 - m) - (x 0 - m) ^ 2 * du x) =
      ((b - m) ^ 2 * faceWeight D a b u b - (a - m) ^ 2 * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) := by
  have hxm : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 - m :=
    (continuous_apply 0).sub continuous_const
  have hgd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ ((Fin.cons s xs : Fin (D + 1) → ℝ) 0 - m) ^ 2)
        (2 * ((Fin.cons x₀ xs : Fin (D + 1) → ℝ) 0 - m)) x₀ := by
    intro x₀ xs
    have e : (fun s : ℝ ↦ ((Fin.cons s xs : Fin (D + 1) → ℝ) 0 - m) ^ 2) =
        fun s ↦ (s - m) * (s - m) := by
      funext s
      rw [Fin.cons_zero, pow_two]
    rw [e, Fin.cons_zero]
    have h1 : HasDerivAt (fun s : ℝ ↦ s - m) 1 x₀ := (hasDerivAt_id' x₀).sub_const m
    exact (h1.mul h1).congr_deriv (by ring)
  have h := boxProbExpect_succ_ibp hab D (g := fun x ↦ (x 0 - m) ^ 2)
    (dg := fun x ↦ 2 * (x 0 - m)) hu hdu (hxm.pow 2) (continuous_const.mul hxm) hud hgd
  have hface : ∀ c : ℝ,
      boxIterIntegral D a b
          (fun xs ↦ ((Fin.cons c xs : Fin (D + 1) → ℝ) 0 - m) ^ 2 *
            Real.exp (-u (Fin.cons c xs))) =
        (c - m) ^ 2 * faceWeight D a b u c := by
    intro c
    have e : (fun xs : Fin D → ℝ ↦ ((Fin.cons c xs : Fin (D + 1) → ℝ) 0 - m) ^ 2 *
          Real.exp (-u (Fin.cons c xs))) =
        fun xs ↦ (c - m) ^ 2 * Real.exp (-u (Fin.cons c xs)) := by
      funext xs
      rw [Fin.cons_zero]
    rw [e]
    exact boxIterIntegral_const_mul_left D a b ((c - m) ^ 2)
      (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D c)).neg)
  rw [hface b, hface a] at h
  exact h

/-! ## Section 2 (`CCD2`, `CCD3`). The third centred moment against any stiffness -/

/-- **`CCD2` (`boxProbExpect_succ_centredCube_mul_eq`).** THE THIRD CENTRED MOMENT AGAINST ANY
    STIFFNESS: for every number `κ`, with `m` the box mean of the first coordinate, `κ` times
    the third centred moment is minus the covariance of the squared deviation with the
    anharmonic force `∂₀u − κ x₀`, plus the two face terms. -/
theorem boxProbExpect_succ_centredCube_mul_eq {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (κ m : ℝ) (hm : m = boxProbExpect (D + 1) a b u (fun x ↦ x 0)) :
    κ * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 3) =
      -(boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0)) -
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) *
            boxProbExpect (D + 1) a b u (fun x ↦ du x - κ * x 0)) +
        (faceWeight D a b u b - faceWeight D a b u a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) *
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) -
        ((b - m) ^ 2 * faceWeight D a b u b - (a - m) ^ 2 * faceWeight D a b u a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) := by
  have hx0 : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 := continuous_apply 0
  have hxm : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 - m := hx0.sub continuous_const
  have hxm2 : Continuous fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) ^ 2 := hxm.pow 2
  have hxm3 : Continuous fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) ^ 3 := hxm.pow 3
  have hmean0 : boxProbExpect (D + 1) a b u (fun x ↦ x 0 - m) = 0 := by
    rw [boxProbExpect_sub (φ := fun x ↦ x 0) (ψ := fun _ ↦ m) hu hx0 continuous_const,
      boxProbExpect_const hlt hu m, ← hm, sub_self]
  have hA : boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * du x) =
      -(((b - m) ^ 2 * faceWeight D a b u b - (a - m) ^ 2 * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x))) := by
    have h2 := boxProbExpect_succ_second_virial_eq hlt.le D hu hdu hud m
    have e : boxProbExpect (D + 1) a b u (fun x ↦ 2 * (x 0 - m) - (x 0 - m) ^ 2 * du x) =
        2 * boxProbExpect (D + 1) a b u (fun x ↦ x 0 - m) -
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * du x) := by
      rw [boxProbExpect_sub (φ := fun x ↦ 2 * (x 0 - m))
          (ψ := fun x ↦ (x 0 - m) ^ 2 * du x) hu (continuous_const.mul hxm) (hxm2.mul hdu),
        boxProbExpect_const_mul (φ := fun x ↦ x 0 - m) hu hxm 2]
    rw [e, hmean0] at h2
    linarith
  have hB := boxProbExpect_succ_force_mean_eq hlt.le D hu hdu hud
  have hC : boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0)) =
      boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * du x) -
        κ * (boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 3) +
          m * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2)) := by
    have e : (fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) ^ 2 * (du x - κ * x 0)) =
        fun x ↦ (x 0 - m) ^ 2 * du x - κ * ((x 0 - m) ^ 3 + m * (x 0 - m) ^ 2) := by
      funext x
      ring
    rw [e, boxProbExpect_sub (φ := fun x ↦ (x 0 - m) ^ 2 * du x)
        (ψ := fun x ↦ κ * ((x 0 - m) ^ 3 + m * (x 0 - m) ^ 2)) hu (hxm2.mul hdu)
        (continuous_const.mul (hxm3.add (continuous_const.mul hxm2))),
      boxProbExpect_const_mul (φ := fun x ↦ (x 0 - m) ^ 3 + m * (x 0 - m) ^ 2) hu
        (hxm3.add (continuous_const.mul hxm2)) κ,
      boxProbExpect_add (φ := fun x ↦ (x 0 - m) ^ 3) (ψ := fun x ↦ m * (x 0 - m) ^ 2) hu hxm3
        (continuous_const.mul hxm2),
      boxProbExpect_const_mul (φ := fun x ↦ (x 0 - m) ^ 2) hu hxm2 m]
  have hR : boxProbExpect (D + 1) a b u (fun x ↦ du x - κ * x 0) =
      boxProbExpect (D + 1) a b u du - κ * m := by
    rw [boxProbExpect_sub (φ := du) (ψ := fun x ↦ κ * x 0) hu hdu (continuous_const.mul hx0),
      boxProbExpect_const_mul (φ := fun x ↦ x 0) hu hx0 κ, ← hm]
  rw [hC, hR, hA, hB]
  ring

/-- **`CCD3` (`boxProbExpect_succ_centredCube_mul_sq_le`).** THE BOUND: `κ` times the third
    centred moment, corrected by the two face terms, is in square at most the fourth centred
    moment times the variance of the anharmonic force. -/
theorem boxProbExpect_succ_centredCube_mul_sq_le {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (κ m : ℝ) (hm : m = boxProbExpect (D + 1) a b u (fun x ↦ x 0)) :
    (κ * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 3) -
        (faceWeight D a b u b - faceWeight D a b u a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) *
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) +
        ((b - m) ^ 2 * faceWeight D a b u b - (a - m) ^ 2 * faceWeight D a b u a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x))) ^ 2 ≤
      boxProbExpect (D + 1) a b u (fun x ↦ ((x 0 - m) ^ 2) ^ 2) *
        boxProbExpect (D + 1) a b u
          (fun x ↦ (du x - κ * x 0 -
            boxProbExpect (D + 1) a b u (fun x ↦ du x - κ * x 0)) ^ 2) := by
  obtain ⟨rbar, hrbar⟩ : ∃ rbar : ℝ,
      rbar = boxProbExpect (D + 1) a b u (fun x ↦ du x - κ * x 0) := ⟨_, rfl⟩
  rw [← hrbar]
  have hx0 : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 := continuous_apply 0
  have hxm2 : Continuous fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) ^ 2 :=
    (hx0.sub continuous_const).pow 2
  have hr : Continuous fun x : Fin (D + 1) → ℝ ↦ du x - κ * x 0 :=
    hdu.sub (continuous_const.mul hx0)
  have hrc : Continuous fun x : Fin (D + 1) → ℝ ↦ du x - κ * x 0 - rbar :=
    hr.sub continuous_const
  have hid := boxProbExpect_succ_centredCube_mul_eq hlt D hu hdu hud κ m hm
  rw [← hrbar] at hid
  have hcov : boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0 - rbar)) =
      boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0)) -
        rbar * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) := by
    have e : (fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) ^ 2 * (du x - κ * x 0 - rbar)) =
        fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0) - rbar * (x 0 - m) ^ 2 := by
      funext x
      ring
    rw [e, boxProbExpect_sub (φ := fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0))
        (ψ := fun x ↦ rbar * (x 0 - m) ^ 2) hu (hxm2.mul hr) (continuous_const.mul hxm2),
      boxProbExpect_const_mul (φ := fun x ↦ (x 0 - m) ^ 2) hu hxm2 rbar]
  have hcs := boxProbExpect_mul_sq_le hlt hu hxm2 hrc
  rw [hcov] at hcs
  have hval : κ * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 3) -
        (faceWeight D a b u b - faceWeight D a b u a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) *
          boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2) +
        ((b - m) ^ 2 * faceWeight D a b u b - (a - m) ^ 2 * faceWeight D a b u a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) =
      -(boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2 * (du x - κ * x 0)) -
        rbar * boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) ^ 2)) := by
    rw [hid]
    ring
  rw [hval, neg_sq]
  exact hcs

/-! ## Section 3 (`CCD4`, `CCD5`, `CCD6`). Under the kernel: the cubic coefficient -/

/-- **`CCD4` (`firstCoord_fibre_centredCube_mul_sharpness_eq`).** UNDER THE KERNEL, AT THE
    STIFFNESS `α`: the kernel's force drops out of the covariance, and the sharpness times the
    third centred moment of the first coordinate under the fibre is minus the fibre covariance
    of the squared deviation with the fine force, plus the two face terms. -/
theorem firstCoord_fibre_centredCube_mul_sharpness_eq {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W dW : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t m : ℝ)
    (hm : m = boxProbExpect (D + 1) a b
      (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0)) :
    α * boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ (x 0 - m) ^ 3) =
      -(boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ (x 0 - m) ^ 2 * dW x) -
          boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ (x 0 - m) ^ 2) *
            boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW) +
        (faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
            faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) *
          boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ (x 0 - m) ^ 2) -
        ((b - m) ^ 2 * faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
            (a - m) ^ 2 * faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
            (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) := by
  have hB : ∀ j : Fin (D + 1), Continuous fun x : Fin (D + 1) → ℝ ↦ x j := fun j ↦
    continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))) hΦ t
  have hx0 : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 := continuous_apply 0
  have hxm2 : Continuous fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) ^ 2 :=
    (hx0.sub continuous_const).pow 2
  have hforce_c : Continuous (firstCoordFibreForce dW α y t) := by
    unfold firstCoordFibreForce
    exact hdW.sub (continuous_const.mul (continuous_const.sub (continuous_apply 0)))
  have h := boxProbExpect_succ_centredCube_mul_eq hlt D hU hforce_c
    (hasDerivAt_blockKernelPotential_firstCoord hWd α y t) α m hm
  have e1 : (fun x : Fin (D + 1) → ℝ ↦
        (x 0 - m) ^ 2 * (firstCoordFibreForce dW α y t x - α * x 0)) =
      fun x ↦ (x 0 - m) ^ 2 * dW x - (α * (y 0 + t)) * (x 0 - m) ^ 2 := by
    funext x
    unfold firstCoordFibreForce
    ring
  have e2 : (fun x : Fin (D + 1) → ℝ ↦ firstCoordFibreForce dW α y t x - α * x 0) =
      fun x ↦ dW x - α * (y 0 + t) := by
    funext x
    unfold firstCoordFibreForce
    ring
  rw [e1, e2, boxProbExpect_sub (φ := fun x ↦ (x 0 - m) ^ 2 * dW x)
      (ψ := fun x ↦ (α * (y 0 + t)) * (x 0 - m) ^ 2) hU (hxm2.mul hdW)
      (continuous_const.mul hxm2),
    boxProbExpect_const_mul (φ := fun x ↦ (x 0 - m) ^ 2) hU hxm2 (α * (y 0 + t)),
    boxProbExpect_sub (φ := dW) (ψ := fun _ ↦ α * (y 0 + t)) hU hdW continuous_const,
    boxProbExpect_const hlt hU (α * (y 0 + t))] at h
  exact h.trans (by ring)

/-- **`CCD5` (`firstCoord_kernel_stiffness_third_variation`).** THE CUBIC COEFFICIENT OF THE
    INTEGRATED SLICE ALONG THE FIRST COORDINATE: the stiffness of the marginal of the box has
    along the line the derivative `α²` times the fibre covariance of the squared deviation with
    the fine force (written in the moments of `x₀`), minus `α²` times the two face terms. -/
theorem firstCoord_kernel_stiffness_third_variation {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W dW : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t m : ℝ)
    (hm : m = boxProbExpect (D + 1) a b
      (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0)) :
    HasDerivAt
      (fun τ : ℝ ↦ α -
        α ^ 2 * (boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ) (fun x ↦ x 0 ^ 2) -
          boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ) (fun x ↦ x 0) ^ 2))
      (α ^ 2 * ((boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0 ^ 2 * dW x) -
            boxProbExpect (D + 1) a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0 ^ 2) *
              boxProbExpect (D + 1) a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW) -
          2 * boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0) *
            (boxProbExpect (D + 1) a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0 * dW x) -
              boxProbExpect (D + 1) a b
                  (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                    α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0) *
                boxProbExpect (D + 1) a b
                  (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                    α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW)) -
        α ^ 2 * ((faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
              faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
              boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
                (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) *
            boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ (x 0 - m) ^ 2) -
          ((b - m) ^ 2 * faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
              (a - m) ^ 2 * faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)))) t := by
  have hB : ∀ j : Fin (D + 1), Continuous fun x : Fin (D + 1) → ℝ ↦ x j := fun j ↦
    continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))) hΦ t
  have hx0 : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 := continuous_apply 0
  have h3 := blockKernel_stiffness_third_variation hlt hW hB α y
    (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t
  have hbv := blockVariable_id_single_zero D
  have hbv2 : (fun x : Fin (D + 1) → ℝ ↦
        blockVariable (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) x ^ 2) = fun x ↦ x 0 ^ 2 := by
    funext x
    rw [congrFun hbv x]
  have hbv3 : (fun x : Fin (D + 1) → ℝ ↦
        blockVariable (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) x ^ 3) = fun x ↦ x 0 ^ 3 := by
    funext x
    rw [congrFun hbv x]
  rw [hbv2, hbv3, hbv, sum_single_zero_sq D, mul_one] at h3
  have hcube := boxProbExpect_centred_cube hlt hU hx0 m hm
  have hsq := boxProbExpect_centredSq_mul (a := a) (b := b) hU hx0 hdW m
  have hV := boxProbExpect_centered_sq hlt hU hx0 m hm
  have key := firstCoord_fibre_centredCube_mul_sharpness_eq hlt D hW hdW hWd α y t m hm
  rw [hsq] at key
  refine h3.congr_deriv ?_
  rw [hV] at key ⊢
  rw [← hm]
  linear_combination α ^ 3 * hcube - α ^ 2 * key

/-- **`CCD6` (`firstCoord_kernel_cubic_eq_dial_response`).** THE CUBIC COEFFICIENT IS THE DIAL
    RESPONSE TO THE FINE FORCE: the derivative of the stiffness along the coarse line and its
    derivative in the dial `λ` of the fibre potential `Φ + λ ∂₀W` at `λ = 0` differ by `α²`
    times the two face terms. -/
theorem firstCoord_kernel_cubic_eq_dial_response {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W dW : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t m : ℝ)
    (hm : m = boxProbExpect (D + 1) a b
      (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ x 0)) :
    ∃ Dline Ddial : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ α -
          α ^ 2 * (boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ) (fun x ↦ x 0 ^ 2) -
            boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ) (fun x ↦ x 0) ^ 2))
        Dline t ∧
      HasDerivAt
        (fun lam : ℝ ↦ α * 1 -
          α ^ 2 * (boxProbExpect (D + 1) a b
              (fun x ↦ blockKernelPotential W
                  (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x + lam * dW x)
              (fun x ↦ x 0 ^ 2) -
            boxProbExpect (D + 1) a b
              (fun x ↦ blockKernelPotential W
                  (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x + lam * dW x)
              (fun x ↦ x 0) ^ 2))
        Ddial 0 ∧
      Dline = Ddial -
        α ^ 2 * ((faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
              faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
              boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
                (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) *
            boxProbExpect (D + 1) a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ (x 0 - m) ^ 2) -
          ((b - m) ^ 2 * faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
              (a - m) ^ 2 * faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x))) := by
  have hB : ∀ j : Fin (D + 1), Continuous fun x : Fin (D + 1) → ℝ ↦ x j := fun j ↦
    continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))) hΦ t
  have hx0 : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 := continuous_apply 0
  have hline := firstCoord_kernel_stiffness_third_variation hlt D hW hdW hWd α y t m hm
  have hdial := dial_stiffness_response hlt (D + 1)
    (V := blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
    (R := dW) hU hdW hx0 α 1 0
  have e0 : (fun x : Fin (D + 1) → ℝ ↦
        blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x + 0 * dW x) =
      blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
        α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t := by
    funext x
    rw [zero_mul, add_zero]
  rw [e0] at hdial
  exact ⟨_, _, hline, hdial, by ring⟩

/-! ## Section 4 (`CCD7`, `CCD8`, `CCD9`). The kernel drops out: the lift in the first coordinate -/

/-- **`CCD7` (`blockKernelForce_id_single_zero`).** Along the first unit vector, at the identity
    block map, the kernel force is `α (y₀ + t − x₀)`. -/
theorem blockKernelForce_id_single_zero (D : ℕ) (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) :
    blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j) α y
        (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t = fun x ↦ α * (y 0 + t - x 0) := by
  funext x
  unfold blockKernelForce
  rw [Finset.sum_eq_single (0 : Fin (D + 1))
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul, mul_one]

/-- **`CCD7` (`blockKernelForce_eq_fineForce_sub_fibreForce`).** The kernel force is the fine
    force minus the fibre force. -/
theorem blockKernelForce_eq_fineForce_sub_fibreForce (D : ℕ)
    (dW : (Fin (D + 1) → ℝ) → ℝ) (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) :
    blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j) α y
        (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t =
      fun x ↦ dW x - firstCoordFibreForce dW α y t x := by
  rw [blockKernelForce_id_single_zero]
  funext x
  unfold firstCoordFibreForce
  ring

/-- **`CCD7` (`firstCoord_kernelForce_mean_eq_fineForce_mean`).** THE MEAN KERNEL FORCE IS THE
    MEAN FINE FORCE PLUS THE FACE TERM: under the fibre, the box mean of the kernel force is the
    box mean of the derivative of the fine weight in the first coordinate plus the difference
    of the two face weights over the normaliser. -/
theorem firstCoord_kernelForce_mean_eq_fineForce_mean {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W dW : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) :
    boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
        (blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j) α y
          (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) =
      boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW +
        (faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
            faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
            (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) := by
  have hB : ∀ j : Fin (D + 1), Continuous fun x : Fin (D + 1) → ℝ ↦ x j := fun j ↦
    continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))) hΦ t
  have hforce_c : Continuous (firstCoordFibreForce dW α y t) := by
    unfold firstCoordFibreForce
    exact hdW.sub (continuous_const.mul (continuous_const.sub (continuous_apply 0)))
  have hmean := boxProbExpect_succ_force_mean_eq hlt.le D hU hforce_c
    (hasDerivAt_blockKernelPotential_firstCoord hWd α y t)
  rw [blockKernelForce_eq_fineForce_sub_fibreForce D dW α y t,
    boxProbExpect_sub (φ := dW) (ψ := firstCoordFibreForce dW α y t) hU hdW hforce_c, hmean]
  ring

/-- **`CCD8` (`hasDerivAt_firstCoord_fineForce_mean`).** THE RESPONSE OF THE MEAN FINE FORCE: THE
    KERNEL DROPS OUT. Along the coarse line, the fibre mean of the fine force has the derivative
    the fibre mean of the fine curvature minus the fibre variance of the fine force, minus the
    face term of the fine force, plus the mean fine force times the face term of the weight.
    The sharpness of the kernel does not occur in it. -/
theorem hasDerivAt_firstCoord_fineForce_mean {a b : ℝ} (hlt : a < b) (D : ℕ)
    {W dW d2W : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hd2W : Continuous d2W)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (hdWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ dW (Fin.cons s xs)) (d2W (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) τ) dW)
      (boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) d2W -
        (boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ dW x ^ 2) -
          boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW ^ 2) -
        (boxIterIntegral D a b (fun xs ↦ dW (Fin.cons b xs) * Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons b xs))) -
            boxIterIntegral D a b (fun xs ↦ dW (Fin.cons a xs) * Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons a xs)))) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
            (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) +
        boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW *
          ((faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
              faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)))) t := by
  have hB : ∀ j : Fin (D + 1), Continuous fun x : Fin (D + 1) → ℝ ↦ x j := fun j ↦
    continuous_apply j
  have hΦ := continuous_blockKernelPotential hW hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
  have hU := continuous_param_slice
    (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))) hΦ t
  have hforce_c : Continuous (firstCoordFibreForce dW α y t) := by
    unfold firstCoordFibreForce
    exact hdW.sub (continuous_const.mul (continuous_const.sub (continuous_apply 0)))
  have hresp := hasDerivAt_boxProbExpect_observable hlt (D + 1)
    (Φ := blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
      α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)))
    (Φ₁ := blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j) α y
      (Pi.single (0 : Fin (D + 1)) (1 : ℝ)))
    (g := fun _ ↦ dW) (g₁ := fun _ _ ↦ 0)
    hΦ (continuous_blockKernelForce hB α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)))
    (hdW.comp continuous_snd) continuous_const
    (hasDerivAt_blockKernelPotential W
      (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j) α y
      (Pi.single (0 : Fin (D + 1)) (1 : ℝ)))
    (fun τ x ↦ hasDerivAt_const τ (dW x)) t
  have h0 := boxProbExpect_const hlt hU (0 : ℝ)
  have e := blockKernelForce_eq_fineForce_sub_fibreForce D dW α y t
  have h1 : boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
        (fun x ↦ dW x * blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x) =
      boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ dW x ^ 2) -
        boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
          (fun x ↦ dW x * firstCoordFibreForce dW α y t x) := by
    have e' : (fun x : Fin (D + 1) → ℝ ↦ dW x *
          blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x) =
        fun x ↦ dW x ^ 2 - dW x * firstCoordFibreForce dW α y t x := by
      funext x
      rw [congrFun e x]
      ring
    rw [e', boxProbExpect_sub (φ := fun x ↦ dW x ^ 2)
      (ψ := fun x ↦ dW x * firstCoordFibreForce dW α y t x) hU (hdW.pow 2)
      (hdW.mul hforce_c)]
  have h2 := boxProbExpect_succ_ibp hlt.le D (g := dW) (dg := d2W) hU hforce_c hdW hd2W
    (hasDerivAt_blockKernelPotential_firstCoord hWd α y t) hdWd
  rw [boxProbExpect_sub (φ := d2W) (ψ := fun x ↦ dW x * firstCoordFibreForce dW α y t x) hU
    hd2W (hdW.mul hforce_c)] at h2
  have h3 := firstCoord_kernelForce_mean_eq_fineForce_mean hlt D hW hdW hWd α y t
  have key : boxProbExpect (D + 1) a b
        (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun _ ↦ (0 : ℝ)) -
      (boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
          (fun x ↦ dW x * blockKernelForce
            (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x) -
        boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW *
          boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)
            (blockKernelForce (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j) α y
              (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t)) =
      boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) d2W -
        (boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) (fun x ↦ dW x ^ 2) -
          boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW ^ 2) -
        (boxIterIntegral D a b (fun xs ↦ dW (Fin.cons b xs) * Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons b xs))) -
            boxIterIntegral D a b (fun xs ↦ dW (Fin.cons a xs) * Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t (Fin.cons a xs)))) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
            (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x)) +
        boxProbExpect (D + 1) a b
            (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW *
          ((faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
              faceWeight D a b
                (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                  α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
            boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
              (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x))) := by
    rw [h0, h1, h3]
    linear_combination (-1 : ℝ) * h2
  exact hresp.congr_deriv key

/-- **`CCD9` (`firstCoord_boxMarginal_first_variation_eq_fineForce_mean`).** THE FIRST VARIATION
    OF THE INTEGRATED SLICE IS THE FIBRE MEAN OF THE FINE FORCE PLUS THE FACE TERM: the
    effective potential of the box along the first coordinate has the derivative the fibre
    mean of the derivative of the fine weight plus the difference of the two face weights
    over the normaliser. -/
theorem firstCoord_boxMarginal_first_variation_eq_fineForce_mean {a b : ℝ} (hlt : a < b)
    (D : ℕ) {W dW : (Fin (D + 1) → ℝ) → ℝ} (hW : Continuous W) (hdW : Continuous dW)
    (hWd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ W (Fin.cons s xs)) (dW (Fin.cons x₀ xs)) x₀)
    (α : ℝ) (y : Fin (D + 1) → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ boxMarginalNegLog (D + 1) a b
        (fun x σ ↦ blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
          α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) σ x) τ)
      (boxProbExpect (D + 1) a b
          (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
            α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) dW +
        (faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) b -
            faceWeight D a b
              (blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
                α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t) a) /
          boxIterIntegral (D + 1) a b (fun x ↦ Real.exp
            (-blockKernelPotential W (fun (j : Fin (D + 1)) (x : Fin (D + 1) → ℝ) ↦ x j)
              α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ)) t x))) t :=
  (blockKernel_boxMarginal_first_variation hlt hW
    (fun j : Fin (D + 1) ↦ continuous_apply j) α y (Pi.single (0 : Fin (D + 1)) (1 : ℝ))
    t).congr_deriv (firstCoord_kernelForce_mean_eq_fineForce_mean hlt D hW hdW hWd α y t)

end

end Aperanton.CubicCoefficientOfIntegratedSliceIsDialResponseToFineForce4D
