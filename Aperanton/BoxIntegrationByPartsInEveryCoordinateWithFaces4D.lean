/-
  Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
  The integration by parts on a box in EVERY coordinate, as an identity with its two face terms,
  and along every direction: the Schwinger-Dyson identity of a box density with a direction
  field of constant coefficients.
-/
import Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

/-!
# The integration by parts on a box in every coordinate, with its face terms

## What it binds

The iterated box integral `boxIterIntegral` and the box mean `boxProbExpect` of the chart
boxes, the integration by parts in the first coordinate (root 988,
`boxIterIntegral_succ_deriv_eq_faces`), the continuity of a box integral in a parameter.

## What the module proves

* `BEC0` (`boxIterIntegral_coord_deriv_eq_faces`). THE FUNDAMENTAL THEOREM ON A BOX IN THE
  COORDINATE `i`: for `a ≤ b`, a continuous `G` with a continuous derivative `dG` along the
  coordinate `i` (`HasDerivAt` of `s ↦ G (Function.update x i s)`), `(b − a)` times the box
  integral of `dG` is the box integral of `G` with the coordinate `i` set to `b` minus the one
  with the coordinate set to `a`. By induction on the dimension: the coordinate `0` is root
  988's theorem, the coordinate `j + 1` is the theorem in one dimension less under the
  outermost integral.
* `BEC1` (`boxIterIntegral_coord_weighted_ibp`, `boxProbExpect_coord_ibp`). THE INTEGRATION BY
  PARTS IN THE COORDINATE `i`: `(b − a) E[dg − g du]` is the difference of the two frozen
  integrals of `g exp(−u)` over the normaliser.
* `BEC2` (`boxProbExpect_finsetSum`). The box mean of a finite sum of continuous functions is
  the sum of the box means.
* `BEC3` (`boxProbExpect_dir_ibp`). THE SCHWINGER-DYSON IDENTITY ALONG A DIRECTION: for a
  vector `w`, `(b − a) E[Σ_i w_i (d_i g − g d_i u)]` is the sum over the coordinates of `w_i`
  times the face term of the coordinate `i`.

## How it meets the other roots

Root 988 holds the first coordinate, the outermost integral of `boxIterIntegral`. Root 954
holds the virial of every coordinate as an inequality (`boxProbExpect_coord_virial_le_one`),
the face terms dropped. Here the identity is exact in every coordinate, in the form with
`Function.update` that root 954's hypothesis has. Part (d) of the rung tool (Task B1 of the
plan of the seven statements) reads the fibre along a direction of a block: the lift of a
coarse direction is a vector `w` of the fine block, and `BEC3` is the identity that turns a
covariance with the fibre force along `w` into a mean of a derivative along `w`. The count
read from root 961 stays seven.

## Its strength

Identities. The derivative is asked along the coordinate at every point and every time, with
a continuous derivative. The face terms are box integrals over all `D` coordinates of the
function with one coordinate frozen (the frozen coordinate is integrated over as a dummy: a
factor `b − a`); the module does not bound them.

## The domain of the theorems

Every dimension, every coordinate, every box with `a ≤ b` (`a < b` in `BEC2`, `BEC3`).
-/

set_option autoImplicit false

namespace Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

noncomputable section

/-! ## Section 0 (`BEC0`). The fundamental theorem on a box in the coordinate `i` -/

/-- **`BEC0` (`boxIterIntegral_coord_deriv_eq_faces`).** THE FUNDAMENTAL THEOREM ON A BOX IN THE
    COORDINATE `i`: `(b − a)` times the box integral of the derivative along the coordinate `i`
    is the box integral of the function with that coordinate set to `b` minus the one with the
    coordinate set to `a`. -/
theorem boxIterIntegral_coord_deriv_eq_faces {a b : ℝ} (hab : a ≤ b) (D : ℕ) :
    ∀ (i : Fin D) {G dG : (Fin D → ℝ) → ℝ}, Continuous G → Continuous dG →
      (∀ (x : Fin D → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ G (Function.update x i s)) (dG (Function.update x i t)) t) →
      (b - a) * boxIterIntegral D a b dG =
        boxIterIntegral D a b (fun x ↦ G (Function.update x i b)) -
          boxIterIntegral D a b (fun x ↦ G (Function.update x i a)) := by
  induction D with
  | zero =>
    intro i
    exact i.elim0
  | succ D ih =>
    intro i G dG hG hdG hd
    rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨j, hj⟩
    · subst h0
      have hd0 : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
          HasDerivAt (fun s : ℝ ↦ G (Fin.cons s xs)) (dG (Fin.cons x₀ xs)) x₀ := by
        intro x₀ xs
        have h := hd (Fin.cons x₀ xs) x₀
        simp only [Fin.update_cons_zero] at h
        exact h
      have h1 := boxIterIntegral_succ_deriv_eq_faces hab D hG hdG hd0
      have hconst : ∀ c : ℝ,
          boxIterIntegral (D + 1) a b (fun x ↦ G (Function.update x 0 c)) =
            (b - a) * boxIterIntegral D a b (fun xs ↦ G (Fin.cons c xs)) := by
        intro c
        have e : boxIterIntegral (D + 1) a b (fun x ↦ G (Function.update x 0 c)) =
            ∫ x₀ in a..b, boxIterIntegral D a b
              (fun xs ↦ G (Function.update (Fin.cons x₀ xs : Fin (D + 1) → ℝ) 0 c)) := rfl
        rw [e]
        simp only [Fin.update_cons_zero]
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1, hconst b, hconst a]
      ring
    · subst hj
      have hpt : ∀ x₀ : ℝ,
          (b - a) * boxIterIntegral D a b (fun xs ↦ dG (Fin.cons x₀ xs)) =
            boxIterIntegral D a b (fun xs ↦ G (Fin.cons x₀ (Function.update xs j b))) -
              boxIterIntegral D a b (fun xs ↦ G (Fin.cons x₀ (Function.update xs j a))) := by
        intro x₀
        refine ih j (G := fun xs ↦ G (Fin.cons x₀ xs)) (dG := fun xs ↦ dG (Fin.cons x₀ xs))
          (hG.comp (continuous_cons_fixed D x₀)) (hdG.comp (continuous_cons_fixed D x₀)) ?_
        intro xs t
        have h := hd (Fin.cons x₀ xs) t
        simp only [← Fin.cons_update] at h
        exact h
      have hFc : ∀ c : ℝ, Continuous fun x₀ : ℝ ↦
          boxIterIntegral D a b (fun xs ↦ G (Fin.cons x₀ (Function.update xs j c))) := by
        intro c
        refine continuous_boxIterIntegral_parameter D a b
          (F := fun (x₀ : ℝ) (xs : Fin D → ℝ) ↦ G (Fin.cons x₀ (Function.update xs j c))) ?_
        exact hG.comp ((continuous_cons_pair D).comp
          (continuous_fst.prodMk (continuous_snd.update j continuous_const)))
      have hface : ∀ c : ℝ,
          boxIterIntegral (D + 1) a b (fun x ↦ G (Function.update x j.succ c)) =
            ∫ x₀ in a..b, boxIterIntegral D a b
              (fun xs ↦ G (Fin.cons x₀ (Function.update xs j c))) := by
        intro c
        have e : boxIterIntegral (D + 1) a b (fun x ↦ G (Function.update x j.succ c)) =
            ∫ x₀ in a..b, boxIterIntegral D a b
              (fun xs ↦ G (Function.update (Fin.cons x₀ xs : Fin (D + 1) → ℝ) j.succ c)) :=
          rfl
        rw [e]
        simp only [← Fin.cons_update]
      have e0 : boxIterIntegral (D + 1) a b dG =
          ∫ x₀ in a..b, boxIterIntegral D a b (fun xs ↦ dG (Fin.cons x₀ xs)) := rfl
      rw [hface b, hface a, e0, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hFc b).intervalIntegrable a b)
          ((hFc a).intervalIntegrable a b)]
      exact intervalIntegral.integral_congr fun x₀ _ ↦ hpt x₀

/-! ## Section 1 (`BEC1`). The integration by parts in the coordinate `i` -/

/-- **`BEC1` (`boxIterIntegral_coord_weighted_ibp`).** THE INTEGRATION BY PARTS ON A BOX IN THE
    COORDINATE `i`, with the weight `exp(−u)`. -/
theorem boxIterIntegral_coord_weighted_ibp {a b : ℝ} (hab : a ≤ b) {D : ℕ} (i : Fin D)
    {u du g dg : (Fin D → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (du (Function.update x i t)) t)
    (hgd : ∀ (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Function.update x i s)) (dg (Function.update x i t)) t) :
    (b - a) * boxIterIntegral D a b (fun x ↦ (dg x - g x * du x) * Real.exp (-u x)) =
      boxIterIntegral D a b
          (fun x ↦ g (Function.update x i b) * Real.exp (-u (Function.update x i b))) -
        boxIterIntegral D a b
          (fun x ↦ g (Function.update x i a) * Real.exp (-u (Function.update x i a))) := by
  have hw : Continuous fun x : Fin D → ℝ ↦ Real.exp (-u x) :=
    Real.continuous_exp.comp hu.neg
  exact boxIterIntegral_coord_deriv_eq_faces hab D i
    (G := fun x ↦ g x * Real.exp (-u x))
    (dG := fun x ↦ (dg x - g x * du x) * Real.exp (-u x))
    (hg.mul hw) ((hdg.sub (hg.mul hdu)).mul hw)
    (fun x t ↦ by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-u (Function.update x i s)))
          (Real.exp (-u (Function.update x i t)) * (-du (Function.update x i t))) t :=
        ((hud x t).neg).exp
      exact ((hgd x t).mul he).congr_deriv (by ring))

/-- **`BEC1` (`boxProbExpect_coord_ibp`).** The integration by parts in the coordinate `i` as a
    statement about the box mean. -/
theorem boxProbExpect_coord_ibp {a b : ℝ} (hab : a ≤ b) {D : ℕ} (i : Fin D)
    {u du g dg : (Fin D → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (du (Function.update x i t)) t)
    (hgd : ∀ (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Function.update x i s)) (dg (Function.update x i t)) t) :
    (b - a) * boxProbExpect D a b u (fun x ↦ dg x - g x * du x) =
      (boxIterIntegral D a b
          (fun x ↦ g (Function.update x i b) * Real.exp (-u (Function.update x i b))) -
        boxIterIntegral D a b
          (fun x ↦ g (Function.update x i a) * Real.exp (-u (Function.update x i a)))) /
        boxIterIntegral D a b (fun x ↦ Real.exp (-u x)) := by
  unfold boxProbExpect
  rw [← mul_div_assoc, boxIterIntegral_coord_weighted_ibp hab i hu hdu hg hdg hud hgd]

/-! ## Section 2 (`BEC2`). The box mean of a finite sum -/

/-- **`BEC2` (`boxProbExpect_finsetSum`).** The box mean of a finite sum of continuous
    functions is the sum of the box means. -/
theorem boxProbExpect_finsetSum {D : ℕ} {a b : ℝ} (hlt : a < b)
    {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) {ι : Type*} (s : Finset ι)
    {φ : ι → (Fin D → ℝ) → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    boxProbExpect D a b W (fun x ↦ ∑ i ∈ s, φ i x) =
      ∑ i ∈ s, boxProbExpect D a b W (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact boxProbExpect_const hlt hW 0
  | @insert k t hk ih =>
      have hk_cont : Continuous (φ k) := hφ k (Finset.mem_insert_self k t)
      have ht_cont : ∀ i ∈ t, Continuous (φ i) :=
        fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
      have hsum_cont : Continuous (fun x ↦ ∑ i ∈ t, φ i x) :=
        continuous_finsetSum t fun i hi ↦ ht_cont i hi
      have hfn : (fun x ↦ ∑ i ∈ insert k t, φ i x) =
          fun x ↦ φ k x + ∑ i ∈ t, φ i x := by
        funext x
        exact Finset.sum_insert hk
      rw [hfn, boxProbExpect_add (a := a) (b := b) hW hk_cont hsum_cont, ih ht_cont,
        Finset.sum_insert hk]

/-! ## Section 3 (`BEC3`). The Schwinger-Dyson identity along a direction -/

/-- **`BEC3` (`boxProbExpect_dir_ibp`).** THE SCHWINGER-DYSON IDENTITY OF A BOX ALONG A
    DIRECTION: for a vector `w`, `(b − a)` times the box mean of `Σ_i w_i (d_i g − g d_i u)` is
    the sum over the coordinates of `w_i` times the face term of the coordinate `i`. -/
theorem boxProbExpect_dir_ibp {a b : ℝ} (hlt : a < b) {D : ℕ} (w : Fin D → ℝ)
    {u g : (Fin D → ℝ) → ℝ} {du dg : Fin D → (Fin D → ℝ) → ℝ}
    (hu : Continuous u) (hdu : ∀ i, Continuous (du i))
    (hg : Continuous g) (hdg : ∀ i, Continuous (dg i))
    (hud : ∀ (i : Fin D) (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (du i (Function.update x i t)) t)
    (hgd : ∀ (i : Fin D) (x : Fin D → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Function.update x i s)) (dg i (Function.update x i t)) t) :
    (b - a) * boxProbExpect D a b u (fun x ↦ ∑ i, w i * (dg i x - g x * du i x)) =
      ∑ i, w i *
        ((boxIterIntegral D a b
              (fun x ↦ g (Function.update x i b) * Real.exp (-u (Function.update x i b))) -
            boxIterIntegral D a b
              (fun x ↦ g (Function.update x i a) * Real.exp (-u (Function.update x i a)))) /
          boxIterIntegral D a b (fun x ↦ Real.exp (-u x))) := by
  have hterm : ∀ i : Fin D, Continuous fun x : Fin D → ℝ ↦ dg i x - g x * du i x :=
    fun i ↦ (hdg i).sub (hg.mul (hdu i))
  rw [boxProbExpect_finsetSum hlt hu Finset.univ
    (φ := fun i x ↦ w i * (dg i x - g x * du i x))
    (fun i _ ↦ continuous_const.mul (hterm i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boxProbExpect_const_mul (φ := fun x ↦ dg i x - g x * du i x) hu (hterm i) (w i),
    ← boxProbExpect_coord_ibp hlt.le i hu (hdu i) hg (hdg i) (hud i) (hgd i)]
  ring

end

end Aperanton.BoxIntegrationByPartsInEveryCoordinateWithFaces4D
