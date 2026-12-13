/-
  Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
  The integration by parts on a box in its first coordinate as an identity with its two face
  terms; the exact virial identity (the mean of `(x₀ − m) ∂₀u` is `1` minus the weights of the
  two faces); and the Cramér-Rao bound of the variance of the first coordinate on a box, with
  the face defect.
-/
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

/-!
# The integration by parts on a box with its face terms, and Cramér-Rao on a box

## What it binds

The iterated box integral `boxIterIntegral` of the chart boxes (the first coordinate is the
outermost integral), the box mean `boxProbExpect`, the derivative of a box integral in a
parameter (root 983), and the Cauchy-Schwarz inequality of the box mean (root 874).

## What the module proves

* `BIP0` (`boxIterIntegral_succ_deriv_eq_faces`). THE FUNDAMENTAL THEOREM ON A BOX, FIRST
  COORDINATE: for `a ≤ b`, a continuous `G` on `ℝ^(D+1)` with a continuous derivative `dG` in
  the first coordinate, the box integral of `dG` is the box integral of `G` over the face
  `x₀ = b` minus the box integral over the face `x₀ = a`.
* `BIP1` (`boxIterIntegral_succ_weighted_ibp`, `boxProbExpect_succ_ibp`). THE INTEGRATION BY
  PARTS: for a potential `u` and an observable `g` with derivatives `du`, `dg` in the first
  coordinate, the box mean of `dg − g du` under `u` is the difference of the two face integrals
  of `g exp(−u)` divided by the normaliser.
* `BIP2` (`boxProbExpect_succ_ibp_of_zero_faces`). For an observable that vanishes on the two
  faces the mean of `dg − g du` is `0`: the Schwinger-Dyson identity of the box.
* `BIP3` (`faceWeight`, `boxProbExpect_succ_virial_eq`). THE EXACT VIRIAL: the box mean of
  `1 − (x₀ − m) du` is `((b − m) W_b − (a − m) W_a) / Z`, `W_c` the weight of the face `x₀ = c`.
* `BIP4` (`boxProbExpect_succ_cramerRao`). CRAMÉR-RAO ON A BOX: with `m` the box mean of `x₀`,
  for every number `c`,
  `(1 − ((b − m) W_b − (a − m) W_a) / Z)² ≤ E[(x₀ − m)²] E[(du − c)²]`.

## How it meets the other roots

Root 954 holds the virial as the inequality `boxProbExpect_coord_virial_le_one`: the face
terms have a sign and were dropped. Here they are kept, so the variance of a coordinate has
a bound from BELOW: the upper side of the stiffness of a box marginal (root 984:
`α |c|² − α² Var(h)`) on the chart boxes, where roots 848, 983 and 984 hold the lower side.
Root 985 is the same bound on the link Haar measure, where the identity has no face term.
The count read from root 961 stays seven.

## Its strength

Identities and one Cauchy-Schwarz. The derivatives are asked along the first coordinate at
every point (`HasDerivAt` of `s ↦ G (Fin.cons s xs)`), with `dG` continuous. The module does
not bound the face weights.

## The domain of the theorems

Every dimension `D + 1`, every box with `a < b` (`a ≤ b` in `BIP0`, `BIP1`), the first
coordinate.
-/

set_option autoImplicit false

namespace Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D

noncomputable section

/-! ## Section 0 (`BIP0`). The fundamental theorem on a box, first coordinate -/

/-- **`BIP0` (`boxIterIntegral_succ_deriv_eq_faces`).** THE FUNDAMENTAL THEOREM ON A BOX IN THE
    FIRST COORDINATE: the box integral of the derivative in the first coordinate is the
    difference of the box integrals over the two faces. -/
theorem boxIterIntegral_succ_deriv_eq_faces {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {G dG : (Fin (D + 1) → ℝ) → ℝ} (hG : Continuous G) (hdG : Continuous dG)
    (hd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ G (Fin.cons s xs)) (dG (Fin.cons x₀ xs)) x₀) :
    boxIterIntegral (D + 1) a b dG =
      boxIterIntegral D a b (fun xs ↦ G (Fin.cons b xs)) -
        boxIterIntegral D a b (fun xs ↦ G (Fin.cons a xs)) := by
  have hF : ∀ τ : ℝ, Continuous fun xs : Fin D → ℝ ↦ G (Fin.cons τ xs) := fun τ ↦
    hG.comp (continuous_cons_fixed D τ)
  have hF' : Continuous fun p : ℝ × (Fin D → ℝ) ↦ dG (Fin.cons p.1 p.2) :=
    hdG.comp (continuous_cons_pair D)
  have hder : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ boxIterIntegral D a b (fun xs ↦ G (Fin.cons τ xs)))
      (boxIterIntegral D a b (fun xs ↦ dG (Fin.cons t xs))) t := fun t ↦
    hasDerivAt_boxIterIntegral_param_of_continuous hab D
      (F := fun τ xs ↦ G (Fin.cons τ xs)) (F' := fun τ xs ↦ dG (Fin.cons τ xs))
      hF hF' hd t
  have hcont : Continuous fun x₀ : ℝ ↦
      boxIterIntegral D a b (fun xs ↦ dG (Fin.cons x₀ xs)) :=
    continuous_boxIterIntegral_parameter D a b
      (F := fun (x₀ : ℝ) (xs : Fin D → ℝ) ↦ dG (Fin.cons x₀ xs)) hF'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ boxIterIntegral D a b (fun xs ↦ G (Fin.cons τ xs)))
    (f' := fun x₀ : ℝ ↦ boxIterIntegral D a b (fun xs ↦ dG (Fin.cons x₀ xs)))
    (a := a) (b := b) (fun t _ ↦ hder t) (hcont.intervalIntegrable a b)
  have e : boxIterIntegral (D + 1) a b dG =
      ∫ x₀ in a..b, boxIterIntegral D a b (fun xs ↦ dG (Fin.cons x₀ xs)) := rfl
  rw [e]
  exact hftc

/-! ## Section 1 (`BIP1`, `BIP2`). The integration by parts -/

/-- **`BIP1` (`boxIterIntegral_succ_weighted_ibp`).** THE INTEGRATION BY PARTS ON A BOX IN THE
    FIRST COORDINATE, with the weight `exp(−u)`. -/
theorem boxIterIntegral_succ_weighted_ibp {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du g dg : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hgd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Fin.cons s xs)) (dg (Fin.cons x₀ xs)) x₀) :
    boxIterIntegral (D + 1) a b (fun x ↦ (dg x - g x * du x) * Real.exp (-u x)) =
      boxIterIntegral D a b
          (fun xs ↦ g (Fin.cons b xs) * Real.exp (-u (Fin.cons b xs))) -
        boxIterIntegral D a b
          (fun xs ↦ g (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs))) := by
  have hw : Continuous fun x : Fin (D + 1) → ℝ ↦ Real.exp (-u x) :=
    Real.continuous_exp.comp hu.neg
  exact boxIterIntegral_succ_deriv_eq_faces hab D
    (G := fun x ↦ g x * Real.exp (-u x))
    (dG := fun x ↦ (dg x - g x * du x) * Real.exp (-u x))
    (hg.mul hw) ((hdg.sub (hg.mul hdu)).mul hw)
    (fun x₀ xs ↦ by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-u (Fin.cons s xs)))
          (Real.exp (-u (Fin.cons x₀ xs)) * (-du (Fin.cons x₀ xs))) x₀ :=
        ((hud x₀ xs).neg).exp
      exact ((hgd x₀ xs).mul he).congr_deriv (by ring))

/-- **`BIP1` (`boxProbExpect_succ_ibp`).** The integration by parts as a statement about the
    box mean: the mean of `dg − g du` is the difference of the two face integrals of
    `g exp(−u)` divided by the normaliser. -/
theorem boxProbExpect_succ_ibp {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du g dg : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hgd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Fin.cons s xs)) (dg (Fin.cons x₀ xs)) x₀) :
    boxProbExpect (D + 1) a b u (fun x ↦ dg x - g x * du x) =
      (boxIterIntegral D a b
          (fun xs ↦ g (Fin.cons b xs) * Real.exp (-u (Fin.cons b xs))) -
        boxIterIntegral D a b
          (fun xs ↦ g (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs)))) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) := by
  unfold boxProbExpect
  rw [boxIterIntegral_succ_weighted_ibp hab D hu hdu hg hdg hud hgd]

/-- **`BIP2` (`boxProbExpect_succ_ibp_of_zero_faces`).** THE SCHWINGER-DYSON IDENTITY OF THE
    BOX: for an observable that vanishes on the two faces of the first coordinate the box mean
    of `dg − g du` is `0`. -/
theorem boxProbExpect_succ_ibp_of_zero_faces {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du g dg : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hgd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Fin.cons s xs)) (dg (Fin.cons x₀ xs)) x₀)
    (hga : ∀ xs : Fin D → ℝ, g (Fin.cons a xs) = 0)
    (hgb : ∀ xs : Fin D → ℝ, g (Fin.cons b xs) = 0) :
    boxProbExpect (D + 1) a b u (fun x ↦ dg x - g x * du x) = 0 := by
  have hzero : boxIterIntegral D a b (fun _ : Fin D → ℝ ↦ (0 : ℝ)) = 0 := by
    have h := boxIterIntegral_const_mul_left D a b (0 : ℝ) (f := fun _ : Fin D → ℝ ↦ (1 : ℝ))
      continuous_const
    have e : (fun _ : Fin D → ℝ ↦ (0 : ℝ) * 1) = fun _ ↦ 0 := by
      funext _
      ring
    rw [e, zero_mul] at h
    exact h
  have eb : (fun xs : Fin D → ℝ ↦ g (Fin.cons b xs) * Real.exp (-u (Fin.cons b xs))) =
      fun _ ↦ 0 := by
    funext xs
    rw [hgb xs, zero_mul]
  have ea : (fun xs : Fin D → ℝ ↦ g (Fin.cons a xs) * Real.exp (-u (Fin.cons a xs))) =
      fun _ ↦ 0 := by
    funext xs
    rw [hga xs, zero_mul]
  rw [boxProbExpect_succ_ibp hab D hu hdu hg hdg hud hgd, eb, ea, hzero, sub_zero, zero_div]

/-! ## Section 2 (`BIP3`). The exact virial -/

/-- The weight of the face `x₀ = c` of the box under the potential `u`. -/
def faceWeight (D : ℕ) (a b : ℝ) (u : (Fin (D + 1) → ℝ) → ℝ) (c : ℝ) : ℝ :=
  boxIterIntegral D a b (fun xs ↦ Real.exp (-u (Fin.cons c xs)))

/-- **`BIP3` (`boxProbExpect_succ_virial_eq`).** THE EXACT VIRIAL: the box mean of
    `1 − (x₀ − m) du` is `((b − m) W_b − (a − m) W_a) / Z`. -/
theorem boxProbExpect_succ_virial_eq {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀) (m : ℝ) :
    boxProbExpect (D + 1) a b u (fun x ↦ 1 - (x 0 - m) * du x) =
      ((b - m) * faceWeight D a b u b - (a - m) * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) := by
  have hg : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 - m :=
    (continuous_apply 0).sub continuous_const
  have hgd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ (Fin.cons s xs : Fin (D + 1) → ℝ) 0 - m)
        ((fun _ : Fin (D + 1) → ℝ ↦ (1 : ℝ)) (Fin.cons x₀ xs)) x₀ := by
    intro x₀ xs
    have e : (fun s : ℝ ↦ (Fin.cons s xs : Fin (D + 1) → ℝ) 0 - m) = fun s ↦ s - m := by
      funext s
      rw [Fin.cons_zero]
    rw [e]
    exact (hasDerivAt_id' x₀).sub_const m
  have h := boxProbExpect_succ_ibp hab D (g := fun x ↦ x 0 - m) (dg := fun _ ↦ 1)
    hu hdu hg continuous_const hud hgd
  have hface : ∀ c : ℝ,
      boxIterIntegral D a b
          (fun xs ↦ ((Fin.cons c xs : Fin (D + 1) → ℝ) 0 - m) *
            Real.exp (-u (Fin.cons c xs))) =
        (c - m) * faceWeight D a b u c := by
    intro c
    have e : (fun xs : Fin D → ℝ ↦ ((Fin.cons c xs : Fin (D + 1) → ℝ) 0 - m) *
          Real.exp (-u (Fin.cons c xs))) =
        fun xs ↦ (c - m) * Real.exp (-u (Fin.cons c xs)) := by
      funext xs
      rw [Fin.cons_zero]
    rw [e]
    exact boxIterIntegral_const_mul_left D a b (c - m)
      (Real.continuous_exp.comp (hu.comp (continuous_cons_fixed D c)).neg)
  rw [hface b, hface a] at h
  exact h

/-! ## Section 3 (`BIP4`). Cramér-Rao on a box -/

/-- **`BIP4` (`boxProbExpect_succ_cramerRao`).** CRAMÉR-RAO ON A BOX: with `m` the box mean of
    the first coordinate and every number `c`, the square of `1` minus the face defect is at
    most the variance of the first coordinate times the box mean of `(du − c)²`. -/
theorem boxProbExpect_succ_cramerRao {a b : ℝ} (hlt : a < b) (D : ℕ)
    {u du : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀) (c : ℝ) :
    (1 - ((b - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) * faceWeight D a b u b -
          (a - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x))) ^ 2 ≤
      boxProbExpect (D + 1) a b u
          (fun x ↦ (x 0 - boxProbExpect (D + 1) a b u (fun x ↦ x 0)) ^ 2) *
        boxProbExpect (D + 1) a b u (fun x ↦ (du x - c) ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect (D + 1) a b u (fun x ↦ x 0) := ⟨_, rfl⟩
  rw [← hm]
  have hx0 : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 := continuous_apply 0
  have hxm : Continuous fun x : Fin (D + 1) → ℝ ↦ x 0 - m := hx0.sub continuous_const
  have hdc : Continuous fun x : Fin (D + 1) → ℝ ↦ du x - c := hdu.sub continuous_const
  have hprod : Continuous fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) * du x := hxm.mul hdu
  have hvir := boxProbExpect_succ_virial_eq hlt.le D hu hdu hud m
  have h1 : boxProbExpect (D + 1) a b u (fun x ↦ 1 - (x 0 - m) * du x) =
      1 - boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) * du x) := by
    rw [boxProbExpect_sub (φ := fun _ ↦ (1 : ℝ)) (ψ := fun x ↦ (x 0 - m) * du x) hu
      continuous_const hprod, boxProbExpect_const hlt hu 1]
  have hmean0 : boxProbExpect (D + 1) a b u (fun x ↦ x 0 - m) = 0 := by
    rw [boxProbExpect_sub (φ := fun x ↦ x 0) (ψ := fun _ ↦ m) hu hx0 continuous_const,
      boxProbExpect_const hlt hu m, ← hm, sub_self]
  have h2 : boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) * (du x - c)) =
      boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) * du x) := by
    have e : (fun x : Fin (D + 1) → ℝ ↦ (x 0 - m) * (du x - c)) =
        fun x ↦ (x 0 - m) * du x - c * (x 0 - m) := by
      funext x
      ring
    rw [e, boxProbExpect_sub (φ := fun x ↦ (x 0 - m) * du x) (ψ := fun x ↦ c * (x 0 - m)) hu
      hprod (continuous_const.mul hxm),
      boxProbExpect_const_mul (φ := fun x ↦ x 0 - m) hu hxm c, hmean0, mul_zero, sub_zero]
  have hcs := boxProbExpect_mul_sq_le hlt hu hxm hdc
  rw [h2] at hcs
  have hval : 1 - ((b - m) * faceWeight D a b u b - (a - m) * faceWeight D a b u a) /
        boxIterIntegral (D + 1) a b (fun x ↦ Real.exp (-u x)) =
      boxProbExpect (D + 1) a b u (fun x ↦ (x 0 - m) * du x) := by
    rw [← hvir, h1]
    ring
  rw [hval]
  exact hcs

end

end Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D
