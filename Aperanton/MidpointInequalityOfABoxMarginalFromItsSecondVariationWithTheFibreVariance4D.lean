/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
import Aperanton.LocalLipschitzL2PoincareOnBox4D

/-!
# The midpoint inequality of a box marginal from its second variation, with the fibre variance

Namespace
`Aperanton.MidpointInequalityOfABoxMarginalFromItsSecondVariationWithTheFibreVariance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The box marginal `boxMarginalNegLog` of a family of potentials `Φ τ` on `[a, b]^D` in a real
parameter, its first variation (the box mean of `Φ₁`) and its second variation (the box mean
of `Φ₂` less the box variance of `Φ₁`) of root 983, the variance bound of a Lipschitz
function under a midpoint convex potential of root 865, and the variance bound with the mean
of the squared local slope of root 874.

## What it proves

1. `midpoint_le_of_second_deriv_ge`: a real function with a derivative at every point whose
   derivative has a derivative at least `m` on `[-1, 1]` satisfies
   `g 0 + m / 2 ≤ (g (-1) + g 1) / 2`.
2. `boxMarginalNegLog_midpoint_of_second_variation_ge`: THE MIDPOINT INEQUALITY FROM THE
   SECOND VARIATION. For a family `Φ τ` with two derivatives `Φ₁`, `Φ₂` in the parameter,
   jointly continuous: if at every `t` of `[-1, 1]`
   `m ≤ E_t[Φ₂ t] - (E_t[(Φ₁ t)²] - E_t[Φ₁ t]²)`, `E_t` the box mean under `Φ t`, then
   `G 0 + m / 2 ≤ (G (-1) + G 1) / 2` for the marginal `G`.
3. `boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le`: the same from a floor `e` of the
   means of `Φ₂` and a ceiling `v` of the variances of `Φ₁` along the segment, with
   `m = e - v`.
4. `boxMarginalNegLog_midpoint_of_mean_ge_and_lipschitz`: the same from a midpoint modulus
   `κ` of every `Φ t` on the box and an `L`-Lipschitz `Φ₁ t`, with `m = e - L² / κ`.
5. `boxMarginalNegLog_midpoint_of_mean_ge_and_local_slope`: THE STEP WITH THE MEAN OF THE
   SQUARED LOCAL SLOPE. The same from a midpoint modulus `κ` of every `Φ t` and a local slope
   of `Φ₁ t`, `|Φ₁ t x - Φ₁ t y| ≤ sqrt (Γ t x) |x - y| + M |x - y|²`, with a ceiling `g` of the
   box means of `Γ t`: `m = e - g / κ`.

## The row

The steps of the ladder for the marginal of a two-level density (roots 853, 854, 864, 872 and
the sets 1223xk, 1223xl) are stated at three coarse points and lose, on the odd difference of
the density in the coarse variable, a constant that bounds its slope at every point of the
box, or the mean of half the square of a slope function. For an odd difference that is a
form of the second degree in the fine coordinates the mean of the square of the slope is
TWICE the variance. Root 983 holds the second variation of the marginal along a parameter as
an identity: the mean of the second derivative less the VARIANCE of the first derivative
under the fibre at the point. Here that identity is carried to the midpoint inequality the
ladder consumes: the loss on the segment is the fibre variance itself, at every point of the
segment, with no constant in front of it. With the variance bound of root 874 (statement 5)
the loss is the mean under the fibre of the squared local slope of the first derivative over
the modulus: no largest value of a slope on the box enters, and so no radius of the box.

## The constant at the values its hypotheses force

For a quadratic family `Φ τ x = ⟨x, H x⟩ / 2 + τ ⟨ℓ, x⟩ + τ² A / 2` the mean of `Φ₂` is `A` and
the variance of `Φ₁` is `⟨ℓ, H⁻¹ ℓ⟩` on the whole space, and the marginal is
`τ² (A - ⟨ℓ, H⁻¹ ℓ⟩) / 2` up to a constant: (2) holds with equality at
`m = A - ⟨ℓ, H⁻¹ ℓ⟩`, the Schur complement (argued at the desk; no statement of this module is
on a quadratic family). The parameter runs over `[-1, 1]`: for two coarse points `y`, `y'`
with the midpoint `ym` the family is `Φ τ x = Ψ x (ym + τ (y - y') / 2)`, and a second
variation at least `κ q ((y - y') / 2) = (κ / 4) q (y - y')` gives the defect
`(κ / 8) q (y - y')`.

For statement 5 at a first derivative `Φ₁ t x = ⟨x, A x⟩ / 2` of the second degree with no
linear part, under a fibre of the modulus `κ`: `Γ t x = |A x|²`, whose mean is of the order
`tr (A²) / κ`, and the loss is of the order `tr (A²) / κ²`, where statement 4 has
`|A|² r² / κ` on a box of the radius `r` (argued at the desk).

## The controls

With `Φ₁ = 0` the marginal is constant and `m = 0` gives `G 0 ≤ (G (-1) + G 1) / 2` with
equality. With the variance left out of (2) the statement fails for the quadratic family:
its marginal has the second derivative `A - ⟨ℓ, H⁻¹ ℓ⟩`, below `A`.

## The field it works towards

The loss per level of `ladderStiffness_additive_recursion_pos` (root 872) as a fibre
variance, on the way to the stiffness of the integrated slices at the rungs below the top
(part (d2) of the rung theorem; the fields `hrung`, `hpos`, `hneg` of root 2215; the moment
clause of root 626).

## Domain of the theorems

Families of potentials on boxes `[a, b]^D`, `a < b`, jointly continuous with two derivatives
in the parameter at every point, each jointly continuous.
-/

set_option autoImplicit false

namespace Aperanton.MidpointInequalityOfABoxMarginalFromItsSecondVariationWithTheFibreVariance4D

noncomputable section

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D

/-! ## Section 1. A function of one real variable -/

/-- **(1) `midpoint_le_of_second_deriv_ge`.** A function with a derivative `g'` at every point
    whose derivative has a derivative `g''` at every point, with `m ≤ g''` on `[-1, 1]`:
    `g 0 + m / 2 ≤ (g (-1) + g 1) / 2`. -/
theorem midpoint_le_of_second_deriv_ge {g g' g'' : ℝ → ℝ} {m : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, m ≤ g'' t) :
    g 0 + m / 2 ≤ (g (-1) + g 1) / 2 := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s ↦ g s - m / 2 * s ^ 2 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ h1 : ℝ → ℝ, h1 = fun s ↦ g' s - m * s := ⟨_, rfl⟩
  have hquad : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ m / 2 * s ^ 2) (m * t) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ m / 2 * s ^ 2)
        (m / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) t := (hasDerivAt_pow 2 t).const_mul (m / 2)
    have e1 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have e2 : t ^ (2 - 1) = t := by norm_num
    have e : m / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = m * t := by
      rw [e1, e2]
      ring
    exact h0.congr_deriv e
  have hdh : ∀ t, HasDerivAt h (h1 t) t := fun t ↦ by
    rw [hh, hh1]
    exact (hg t).sub (hquad t)
  have hdh1 : ∀ t, HasDerivAt h1 (g'' t - m) t := fun t ↦ by
    rw [hh1]
    have h0 : HasDerivAt (fun s : ℝ ↦ m * s) m t := hasDerivAt_const_mul m
    exact (hg' t).sub h0
  have hderiv : deriv h = h1 := funext fun t ↦ (hdh t).deriv
  have hcont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) := fun t _ ↦
    (hdh t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc (-1 : ℝ) 1)) := fun t _ ↦
    (hdh t).differentiableAt.differentiableWithinAt
  have hcont1 : ContinuousOn h1 (Set.Icc (-1 : ℝ) 1) := fun t _ ↦
    (hdh1 t).continuousAt.continuousWithinAt
  have hdiff1 : DifferentiableOn ℝ h1 (interior (Set.Icc (-1 : ℝ) 1)) := fun t _ ↦
    (hdh1 t).differentiableAt.differentiableWithinAt
  have hmono1 : MonotoneOn h1 (Set.Icc (-1 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 1) hcont1 hdiff1 fun t ht ↦ by
      rw [(hdh1 t).deriv]
      linarith [hm t (interior_subset ht)]
  have hmono : MonotoneOn (deriv h) (interior (Set.Icc (-1 : ℝ) 1)) := by
    rw [hderiv]
    exact fun x hx y hy hxy ↦ hmono1 (interior_subset hx) (interior_subset hy) hxy
  have hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) h :=
    hmono.convexOn_of_deriv (convex_Icc (-1 : ℝ) 1) hcont hdiff
  have key := hconv.2 (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have e0 : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by
    simp only [smul_eq_mul]
    norm_num
  rw [e0, hh] at key
  simp only [smul_eq_mul] at key
  have e3 : ((0 : ℝ)) ^ 2 = 0 := by norm_num
  have e4 : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have e5 : ((1 : ℝ)) ^ 2 = 1 := by norm_num
  rw [e3, e4, e5] at key
  linarith

/-! ## Section 2. The marginal of a family on a box -/

/-- **(2) `boxMarginalNegLog_midpoint_of_second_variation_ge`.** THE MIDPOINT INEQUALITY OF THE
    MARGINAL FROM ITS SECOND VARIATION: if at every point of `[-1, 1]` the box mean of `Φ₂`
    less the box variance of `Φ₁` is at least `m`, the marginal at `0` plus `m / 2` is at most
    the mean of the marginals at `-1` and `1`. -/
theorem boxMarginalNegLog_midpoint_of_second_variation_ge {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hΦ₂ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₂ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) {m : ℝ}
    (hm : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      m ≤ boxProbExpect D a b (Φ t) (Φ₂ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
          boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2)) :
    boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 0 + m / 2 ≤
      (boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) (-1) +
        boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 1) / 2 :=
  midpoint_le_of_second_deriv_ge
    (g := fun τ : ℝ ↦ boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) τ)
    (g' := fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ))
    (g'' := fun t : ℝ ↦ boxProbExpect D a b (Φ t) (Φ₂ t) -
      (boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
        boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2))
    (fun t ↦ hasDerivAt_boxMarginalNegLog_of_continuous hlt D hΦ hΦ₁ hd t)
    (fun t ↦ hasDerivAt_boxProbExpect_potentialDeriv hlt D hΦ hΦ₁ hΦ₂ hd hd1 t) hm

/-- **(3) `boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le`.** The same from a floor `e`
    of the box means of `Φ₂` and a ceiling `v` of the box variances of `Φ₁` at the points of
    `[-1, 1]`. -/
theorem boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hΦ₂ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₂ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) {e v : ℝ}
    (he : ∀ t ∈ Set.Icc (-1 : ℝ) 1, e ≤ boxProbExpect D a b (Φ t) (Φ₂ t))
    (hv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
        boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2 ≤ v) :
    boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 0 + (e - v) / 2 ≤
      (boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) (-1) +
        boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 1) / 2 :=
  boxMarginalNegLog_midpoint_of_second_variation_ge hlt D hΦ hΦ₁ hΦ₂ hd hd1
    fun t ht ↦ by linarith [he t ht, hv t ht]

/-- **(4) `boxMarginalNegLog_midpoint_of_mean_ge_and_lipschitz`.** The same from a midpoint
    modulus `κ` of every `Φ t` on the box and an `L`-Lipschitz `Φ₁ t`, at the points of
    `[-1, 1]`: the variance is at most `L² / κ`. -/
theorem boxMarginalNegLog_midpoint_of_mean_ge_and_lipschitz {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hΦ₂ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₂ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) {κ L e : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L)
    (hsc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ t (fun i ↦ (x i + x' i) / 2) ≤
        (Φ t x + Φ t x') / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hlip : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |Φ₁ t x - Φ₁ t x'| ≤ L * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (he : ∀ t ∈ Set.Icc (-1 : ℝ) 1, e ≤ boxProbExpect D a b (Φ t) (Φ₂ t)) :
    boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 0 + (e - L ^ 2 / κ) / 2 ≤
      (boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) (-1) +
        boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 1) / 2 :=
  boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le hlt D hΦ hΦ₁ hΦ₂ hd hd1 he
    fun t ht ↦ boxProbExpect_variance_le_of_midpoint_convex hlt hκ hL
      (continuous_param_slice Φ hΦ t) (continuous_param_slice Φ₁ hΦ₁ t)
      (hsc t ht) (hlip t ht)

/-- **(5) `boxMarginalNegLog_midpoint_of_mean_ge_and_local_slope`.** THE STEP WITH THE MEAN OF
    THE SQUARED LOCAL SLOPE: from a midpoint modulus `κ` of every `Φ t` on the box, a local
    slope `Γ t` of `Φ₁ t` and a ceiling `g` of the box means of `Γ t`, at the points of
    `[-1, 1]`: the variance is at most `g / κ`. -/
theorem boxMarginalNegLog_midpoint_of_mean_ge_and_local_slope {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ}
    (hΦ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ p.1 p.2)
    (hΦ₁ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₁ p.1 p.2)
    (hΦ₂ : Continuous fun p : ℝ × (Fin D → ℝ) ↦ Φ₂ p.1 p.2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) {κ M BF e g : ℝ}
    (hκ : 0 < κ) {Γ : ℝ → (Fin D → ℝ) → ℝ}
    (hΓc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Continuous (Γ t))
    (hΓ0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x, 0 ≤ Γ t x)
    (hsc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      Φ t (fun i ↦ (x i + x' i) / 2) ≤
        (Φ t x + Φ t x') / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hloc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |Φ₁ t x - Φ₁ t y| ≤ Real.sqrt (Γ t x) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) +
        M * ∑ i : Fin D, (x i - y i) ^ 2)
    (hFb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      |Φ₁ t x| ≤ BF)
    (he : ∀ t ∈ Set.Icc (-1 : ℝ) 1, e ≤ boxProbExpect D a b (Φ t) (Φ₂ t))
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, boxProbExpect D a b (Φ t) (Γ t) ≤ g) :
    boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 0 + (e - g / κ) / 2 ≤
      (boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) (-1) +
        boxMarginalNegLog D a b (fun x σ ↦ Φ σ x) 1) / 2 :=
  boxMarginalNegLog_midpoint_of_mean_ge_and_variance_le hlt D hΦ hΦ₁ hΦ₂ hd hd1 he
    fun t ht ↦ (boxProbExpect_variance_le_of_local_lipschitz hlt hκ
      (continuous_param_slice Φ hΦ t) (continuous_param_slice Φ₁ hΦ₁ t) (hΓc t ht)
      (hΓ0 t ht) (hsc t ht) (hloc t ht) (hFb t ht)).trans
        (div_le_div_of_nonneg_right (hg t ht) hκ.le)

end

end Aperanton.MidpointInequalityOfABoxMarginalFromItsSecondVariationWithTheFibreVariance4D
