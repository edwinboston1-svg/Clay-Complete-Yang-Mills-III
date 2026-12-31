/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D
import Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
import Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
/-!
# The scale-invariant norm of a framed block step is below its linear form

Namespace `Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D`.

## What it binds

`stepForm L w η` is the quadratic form of a framed block step of the side `L` at the unit field, for
a real link field `w` and real frames `η`: the squares of the curls, of the means of the framed
lines, and of the energies of the frames above their least values, over `L²`. `allDiff u` is the sum
of the squares of all differences of a link field `u`, every component along every axis, and
`divReal u` its divergence.

## What it proves

1. `allDiff_eq`: ALL DIFFERENCES FROM THE CURLS AND THE DIVERGENCE on a torus, for real link fields:
   `allDiff u = ∑ curl(u)² + ∑ div(u)²`.
2. `exists_screened`, `screened_bounds`: for `c > 0` and every link field `v` there is a function
   `f` of the sites with `c f = div (v + grad f)`, and `2 c ∑ f² + ∑ (v + grad f)² ≤ ∑ v²`.
3. `sqrt_sum_four_links_le`: `√(∑ u⁴) ≤ 2 (∑ u²) / n² + 72 allDiff u` on tori with sides at least
   `n`.
4. `exists_gauge_norms_le_stepForm`: THE SCALE-INVARIANT NORM. For every side `L` and every torus
   with at least four coarse sites a side there is one function `ρ` of the fine sites such that, for
   `u = w + grad ρ`,

       ∑ u²  ≤  10^12 L² stepForm ,      allDiff u  ≤  10^12 stepForm ,
       √(∑ u⁴)  ≤  10^14 stepForm ,      ∑ (η (y, z) - ρ z)²  ≤  10^15 L⁴ stepForm .

## The proof

The gauge of the coercivity bounds the squares of the links and of the frames. The screened equation
with `c = 1 / L²` moves it by a function whose squares are of the order `L⁴` times the form, and
makes the divergence of the links `1 / L²` times this function; so the divergence is bounded by the
form, all differences by statement 1, and the fourth powers by the inequality of Sobolev on the
torus.

## The row

The errors of the second and third derivative of a gauge invariant weight at a clean field are sums
of plaquettes times products of a field with itself. The square sum of the plaquettes, times the
root of the fourth powers of the field, bounds them; no bound at single links is asked. This is the
norm in which a step has a number free of the side.

## The constants at the values the hypotheses force

All four quantities scale as the form does when a profile is spread over `ℓ` links with the size
`1 / ℓ`: the numbers read neither the side nor the torus. `10^14` is `74 · 10^12` rounded up.

## The controls

A gradient `w = - grad ρ` with all frames equal to `ρ`: every quantity is zero. The forged claim
leaves the gauge out of the fourth powers: a gradient that is not zero refutes it.

## The field it works towards

The second derivative of the potential of a framed step over the weight of a finer level at a clean
field, and the lifts through the step, for the exchange of outsides at every level (roots 2982,
3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`sum_symm_pairs`; `sideDiff`; `curl_eq_sideDiff`; `curl_add_grad`; `back_shift`; `divReal`;
`allDiff`; `sum_side_mul`; `allDiff_eq`; `divReal_add`; `divReal_smul`; `sum_mul_divReal`;
`screened`; `screened_apply`; `exists_screened`; `screened_bounds`; `sqrt_sum_four_links_le`;
`mem_nearSites`; `sum_sq_frames_shift_le`; `exists_gauge_norms_le_stepForm`.

## The domain of the statements

Statements 1 to 3: every torus with four sides, all real link fields. Statement 4: tori with
`Nf = L Nc`, `Nc` at least four, every side `L > 0`.
-/

set_option autoImplicit false

namespace Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D (backDiff)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (sum_pairs)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D (shift_shift)
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
  (sqrt_sum_norm_pow_four_le sum_shift_site_eq)
open Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D
  (stepForm stepForm_nonneg stepForm_parts nearSites card_near_le sum_sum_le_of_count
    exists_gauge_le_stepForm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock)

open scoped BigOperators

/-! ## Section 1. All differences of a link field by its curls and its divergence -/

section Flat

variable {N : Fin 4 → ℕ}

/-- A sum over all ordered pairs of axes of a symmetric function that is zero on the diagonal is
    twice the sum over the planes. -/
theorem sum_symm_pairs {F : Fin 4 → Fin 4 → ℝ} (hs : ∀ μ ν, F μ ν = F ν μ)
    (h0 : ∀ μ, F μ μ = 0) : ∑ μ, ∑ ν, F μ ν =
      2 * ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, F d.1.1 d.1.2 := by
  have h1 : ∀ μ ν, F μ ν = (if μ < ν then F μ ν else 0) + if ν < μ then F ν μ else 0 :=
    fun μ ν ↦ by
      rcases lt_trichotomy μ ν with h | h | h
      · rw [ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
      · rw [h, ite_eq_right (lt_irrefl ν), add_zero, h0]
      · rw [ite_eq_right (lt_asymm h), ite_eq_left h, zero_add, hs]
  have h2 : ∑ μ, ∑ ν, (if μ < ν then F μ ν else 0) =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, F d.1.1 d.1.2 := by
    rw [← sum_pairs F]
    exact sum_congr rfl fun μ _ ↦ (sum_filter _ _).symm
  have h3 : ∑ μ : Fin 4, ∑ ν : Fin 4, (if ν < μ then F ν μ else 0) =
      ∑ μ, ∑ ν, (if μ < ν then F μ ν else 0) := sum_comm
  have h4 : ∑ μ, ∑ ν, F μ ν = ∑ μ, ∑ ν, (if μ < ν then F μ ν else 0) +
      ∑ μ : Fin 4, ∑ ν : Fin 4, (if ν < μ then F ν μ else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun ν _ ↦ h1 μ ν
  rw [h4, h3, h2]
  ring

/-- The difference of the component `μ` of a link field along the axis `ν`. -/
def sideDiff (v : Link4D N → ℝ) (x : Site4D N) (μ ν : Fin 4) : ℝ :=
  v (shiftSite4D x ν, μ) - v (x, μ)

theorem curl_eq_sideDiff (v : Link4D N → ℝ) (x : Site4D N)
    (d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl v (x, d) = sideDiff v x d.1.2 d.1.1 - sideDiff v x d.1.1 d.1.2 := by
  change v (x, d.1.1) + v (shiftSite4D x d.1.1, d.1.2) - v (shiftSite4D x d.1.2, d.1.1) -
    v (x, d.1.2) = (v (shiftSite4D x d.1.1, d.1.2) - v (x, d.1.2)) -
      (v (shiftSite4D x d.1.2, d.1.1) - v (x, d.1.1))
  ring

/-- The curls do not see a gradient. -/
theorem curl_add_grad (w : Link4D N → ℝ) (φ : Site4D N → ℝ) (p : Plaquette4D N) :
    linPlaqCurl (fun e ↦ w e + latticeGrad4D φ e) p = linPlaqCurl w p := by
  have h : φ (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) =
      φ (shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1) :=
    congrArg φ (shift_shift p.1 p.2.1.1 p.2.1.2)
  change (w (p.1, p.2.1.1) + (φ (shiftSite4D p.1 p.2.1.1) - φ p.1)) +
      (w (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        (φ (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) - φ (shiftSite4D p.1 p.2.1.1))) -
      (w (shiftSite4D p.1 p.2.1.2, p.2.1.1) +
        (φ (shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1) - φ (shiftSite4D p.1 p.2.1.2))) -
      (w (p.1, p.2.1.2) + (φ (shiftSite4D p.1 p.2.1.2) - φ p.1)) =
    w (p.1, p.2.1.1) + w (shiftSite4D p.1 p.2.1.1, p.2.1.2) -
      w (shiftSite4D p.1 p.2.1.2, p.2.1.1) - w (p.1, p.2.1.2)
  linear_combination h

variable [∀ μ, NeZero (N μ)]

theorem back_shift (x : Site4D N) (μ : Fin 4) :
    (stepEquiv μ).symm (shiftSite4D x μ) = x := (stepEquiv μ).symm_apply_apply x

/-- The divergence of a real link field. -/
def divReal (v : Link4D N → ℝ) (x : Site4D N) : ℝ := ∑ μ, backDiff v x μ

/-- The sum of the squares of all differences of a link field. -/
def allDiff (v : Link4D N → ℝ) : ℝ := ∑ ν, ∑ x, ∑ μ, sideDiff v x μ ν ^ 2

/-- Two mixed differences are, in the sum over the torus, the two differences of each component
    along its own axis. -/
theorem sum_side_mul (v : Link4D N → ℝ) (μ ν : Fin 4) :
    ∑ x, sideDiff v x ν μ * sideDiff v x μ ν = ∑ x, backDiff v x ν * backDiff v x μ := by
  have hs1 : ∑ x, v (shiftSite4D (shiftSite4D x ν) μ, ν) * v (shiftSite4D x ν, μ) =
      ∑ x, v (shiftSite4D x μ, ν) * v (x, μ) :=
    sum_shift_site_eq (fun x : Site4D N ↦ v (shiftSite4D x μ, ν) * v (x, μ)) ν
  have hs2 : ∑ x, v (shiftSite4D x μ, ν) * v (shiftSite4D (shiftSite4D x μ) ν, μ) =
      ∑ x, v (x, ν) * v (shiftSite4D x ν, μ) :=
    sum_shift_site_eq (fun x : Site4D N ↦ v (x, ν) * v (shiftSite4D x ν, μ)) μ
  have hs3 : ∑ x, v (shiftSite4D (shiftSite4D x μ) ν, ν) *
      v (shiftSite4D (shiftSite4D x μ) ν, μ) = ∑ x, v (x, ν) * v (x, μ) :=
    (sum_shift_site_eq (fun x : Site4D N ↦ v (shiftSite4D x ν, ν) * v (shiftSite4D x ν, μ))
      μ).trans (sum_shift_site_eq (fun x : Site4D N ↦ v (x, ν) * v (x, μ)) ν)
  have hb : ∑ x, backDiff v (shiftSite4D (shiftSite4D x μ) ν) ν *
      backDiff v (shiftSite4D (shiftSite4D x μ) ν) μ = ∑ x, backDiff v x ν * backDiff v x μ :=
    (sum_shift_site_eq (fun x : Site4D N ↦ backDiff v (shiftSite4D x ν) ν *
      backDiff v (shiftSite4D x ν) μ) μ).trans
        (sum_shift_site_eq (fun x : Site4D N ↦ backDiff v x ν * backDiff v x μ) ν)
  have h1 : ∀ x : Site4D N, backDiff v (shiftSite4D (shiftSite4D x μ) ν) ν =
      v (shiftSite4D (shiftSite4D x μ) ν, ν) - v (shiftSite4D x μ, ν) := fun x ↦
    congrArg (fun y : Site4D N ↦ v (shiftSite4D (shiftSite4D x μ) ν, ν) - v (y, ν))
      (back_shift (shiftSite4D x μ) ν)
  have h2 : ∀ x : Site4D N, backDiff v (shiftSite4D (shiftSite4D x μ) ν) μ =
      v (shiftSite4D (shiftSite4D x μ) ν, μ) - v (shiftSite4D x ν, μ) := fun x ↦ by
    rw [shift_shift x μ ν]
    exact congrArg (fun y : Site4D N ↦ v (shiftSite4D (shiftSite4D x ν) μ, μ) - v (y, μ))
      (back_shift (shiftSite4D x ν) μ)
  have h3 : ∀ x : Site4D N, backDiff v (shiftSite4D (shiftSite4D x μ) ν) ν *
      backDiff v (shiftSite4D (shiftSite4D x μ) ν) μ = sideDiff v x ν μ * sideDiff v x μ ν +
        (v (shiftSite4D (shiftSite4D x μ) ν, ν) * v (shiftSite4D (shiftSite4D x μ) ν, μ) -
          v (x, ν) * v (x, μ)) -
        (v (shiftSite4D (shiftSite4D x ν) μ, ν) * v (shiftSite4D x ν, μ) -
          v (shiftSite4D x μ, ν) * v (x, μ)) -
        (v (shiftSite4D x μ, ν) * v (shiftSite4D (shiftSite4D x μ) ν, μ) -
          v (x, ν) * v (shiftSite4D x ν, μ)) := fun x ↦ by
    rw [h1, h2, shift_shift x ν μ]
    unfold sideDiff
    ring
  rw [← hb, sum_congr rfl fun x _ ↦ h3 x]
  simp only [sum_add_distrib, sum_sub_distrib]
  linarith only [hs1, hs2, hs3]

/-- **ALL DIFFERENCES FROM THE CURLS AND THE DIVERGENCE**: for a real link field on a torus the sum
    of the squares of all differences is that of its curls plus that of its divergence. -/
theorem allDiff_eq (v : Link4D N → ℝ) :
    allDiff v = ∑ p : Plaquette4D N, linPlaqCurl v p ^ 2 + ∑ x, divReal v x ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Fin 4 → ℝ, ∀ μ ν, S μ ν = ∑ x, sideDiff v x μ ν ^ 2 :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Fin 4 → Fin 4 → ℝ, ∀ μ ν, C μ ν =
      ∑ x, sideDiff v x ν μ * sideDiff v x μ ν := ⟨_, fun _ _ ↦ rfl⟩
  have h1 : ∑ p : Plaquette4D N, linPlaqCurl v p ^ 2 =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (S d.1.2 d.1.1 + S d.1.1 d.1.2 - 2 * C d.1.1 d.1.2) := by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [hS, hS, hC, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [curl_eq_sideDiff]
    ring
  have h2 : ∑ μ, ∑ ν, (S ν μ + S μ ν - 2 * C μ ν) =
      2 * ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (S d.1.2 d.1.1 + S d.1.1 d.1.2 - 2 * C d.1.1 d.1.2) := by
    have hsym : ∀ μ ν, S ν μ + S μ ν - 2 * C μ ν = S μ ν + S ν μ - 2 * C ν μ := fun μ ν ↦ by
      have h3 : C μ ν = C ν μ := by
        rw [hC, hC]
        exact sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [h3]
      ring
    have hdiag : ∀ μ, S μ μ + S μ μ - 2 * C μ μ = 0 := fun μ ↦ by
      have h3 : C μ μ = S μ μ := by
        rw [hC, hS]
        exact sum_congr rfl fun x _ ↦ (pow_two _).symm
      rw [h3]
      ring
    exact sum_symm_pairs (F := fun μ ν ↦ S ν μ + S μ ν - 2 * C μ ν) hsym hdiag
  have h4 : ∑ μ, ∑ ν, C μ ν = ∑ x, divReal v x ^ 2 := by
    have h5 : ∀ μ ν, C μ ν = ∑ x, backDiff v x ν * backDiff v x μ := fun μ ν ↦
      (hC μ ν).trans (sum_side_mul v μ ν)
    have h6 : ∀ μ, ∑ ν, C μ ν = ∑ x, divReal v x * backDiff v x μ := fun μ ↦ by
      rw [sum_congr rfl fun ν _ ↦ h5 μ ν, sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      unfold divReal
      rw [sum_mul]
    rw [sum_congr rfl fun μ _ ↦ h6 μ, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sum, pow_two]
    rfl
  have h5 : ∑ μ, ∑ ν, S μ ν = allDiff v := by
    unfold allDiff
    rw [sum_comm]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [sum_congr rfl fun μ _ ↦ hS μ ν, sum_comm]
  have h6 : ∑ μ, ∑ ν, S ν μ = allDiff v := sum_comm.trans h5
  have h7 : ∑ μ, ∑ ν, (S ν μ + S μ ν - 2 * C μ ν) =
      allDiff v + allDiff v - 2 * ∑ x, divReal v x ^ 2 := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [h4, h5, h6]
  rw [h1]
  linarith only [h2, h7]

end Flat

/-! ## Section 2. The screened equation for a gauge -/

section Screened

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem divReal_add (u v : Link4D N → ℝ) (x : Site4D N) :
    divReal (fun e ↦ u e + v e) x = divReal u x + divReal v x := by
  unfold divReal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  change (u (x, μ) + v (x, μ)) - (u ((stepEquiv μ).symm x, μ) + v ((stepEquiv μ).symm x, μ)) =
    (u (x, μ) - u ((stepEquiv μ).symm x, μ)) + (v (x, μ) - v ((stepEquiv μ).symm x, μ))
  ring

theorem divReal_smul (r : ℝ) (u : Link4D N → ℝ) (x : Site4D N) :
    divReal (fun e ↦ r * u e) x = r * divReal u x := by
  unfold divReal
  rw [mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  change r * u (x, μ) - r * u ((stepEquiv μ).symm x, μ) =
    r * (u (x, μ) - u ((stepEquiv μ).symm x, μ))
  ring

/-- The divergence is minus the transpose of the gradient. -/
theorem sum_mul_divReal (f : Site4D N → ℝ) (u : Link4D N → ℝ) :
    ∑ x, f x * divReal u x = -∑ e, latticeGrad4D f e * u e := by
  have h1 : ∀ μ, ∑ x, f x * backDiff u x μ =
      -∑ x, latticeGrad4D f (x, μ) * u (x, μ) := fun μ ↦ by
    have h2 : ∑ x, f (shiftSite4D x μ) * u ((stepEquiv μ).symm (shiftSite4D x μ), μ) =
        ∑ x, f x * u ((stepEquiv μ).symm x, μ) :=
      sum_shift_site_eq (fun x : Site4D N ↦ f x * u ((stepEquiv μ).symm x, μ)) μ
    have h3 : ∑ x, f x * backDiff u x μ =
        ∑ x, f x * u (x, μ) - ∑ x, f x * u ((stepEquiv μ).symm x, μ) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ mul_sub _ _ _
    rw [h3, ← h2, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [back_shift]
    change f x * u (x, μ) - f (shiftSite4D x μ) * u (x, μ) =
      -((f (shiftSite4D x μ) - f x) * u (x, μ))
    ring
  have h4 : ∑ x, f x * divReal u x = ∑ μ, ∑ x, f x * backDiff u x μ := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold divReal
    rw [mul_sum]
  rw [h4, sum_congr rfl fun μ _ ↦ h1 μ, sum_neg_distrib, Fintype.sum_prod_type_right]

/-- The operator `c - div grad` on the functions of the sites. -/
def screened (c : ℝ) : (Site4D N → ℝ) →ₗ[ℝ] (Site4D N → ℝ) where
  toFun f x := c * f x - divReal (latticeGrad4D f) x
  map_add' f g := funext fun x ↦ by
    have h : latticeGrad4D (f + g) = fun e ↦ latticeGrad4D f e + latticeGrad4D g e :=
      funext fun e ↦ by
        change (f (shiftSite4D e.1 e.2) + g (shiftSite4D e.1 e.2)) - (f e.1 + g e.1) =
          (f (shiftSite4D e.1 e.2) - f e.1) + (g (shiftSite4D e.1 e.2) - g e.1)
        ring
    change c * (f x + g x) - divReal (latticeGrad4D (f + g)) x =
      (c * f x - divReal (latticeGrad4D f) x) + (c * g x - divReal (latticeGrad4D g) x)
    rw [h, divReal_add]
    ring
  map_smul' r f := funext fun x ↦ by
    have h : latticeGrad4D (r • f) = fun e ↦ r * latticeGrad4D f e := funext fun e ↦ by
      change r * f (shiftSite4D e.1 e.2) - r * f e.1 = r * (f (shiftSite4D e.1 e.2) - f e.1)
      ring
    change c * (r * f x) - divReal (latticeGrad4D (r • f)) x =
      r * (c * f x - divReal (latticeGrad4D f) x)
    rw [h, divReal_smul]
    ring

theorem screened_apply (c : ℝ) (f : Site4D N → ℝ) (x : Site4D N) :
    screened c f x = c * f x - divReal (latticeGrad4D f) x := rfl

/-- **THE SCREENED EQUATION HAS A SOLUTION** for every link field. -/
theorem exists_screened {c : ℝ} (hc : 0 < c) (v : Link4D N → ℝ) : ∃ f : Site4D N → ℝ,
    ∀ x, c * f x = divReal (fun e ↦ v e + latticeGrad4D f e) x := by
  have hinj : Function.Injective (screened (N := N) c) := by
    refine (injective_iff_map_eq_zero (screened (N := N) c)).mpr fun f hf ↦ ?_
    have h1 : ∑ x, f x * screened c f x = 0 := by
      rw [hf]
      exact sum_eq_zero fun x _ ↦ mul_zero (f x)
    have h2 : ∑ x, f x * screened c f x =
        c * ∑ x, f x ^ 2 + ∑ e, latticeGrad4D f e ^ 2 := by
      have h3 : ∀ x, f x * screened c f x =
          c * f x ^ 2 - f x * divReal (latticeGrad4D f) x := fun x ↦ by
        rw [screened_apply]
        ring
      rw [sum_congr rfl fun x _ ↦ h3 x, sum_sub_distrib, ← mul_sum, sum_mul_divReal,
        sub_neg_eq_add]
      refine congrArg (fun t : ℝ ↦ c * ∑ x, f x ^ 2 + t) ?_
      exact sum_congr rfl fun e _ ↦ (pow_two _).symm
    have h4 : 0 ≤ ∑ e, latticeGrad4D f e ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h5 : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h6 : ∑ x, f x ^ 2 = 0 := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ hc) h5
      rw [mul_zero]
      linarith only [h1, h2, h4]
    funext x
    have h7 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg (f x)).mp h6 x (mem_univ x)
    exact (pow_eq_zero_iff two_ne_zero).mp h7
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.mp hinj) (divReal v)
  refine ⟨f, fun x ↦ ?_⟩
  have h1 : c * f x - divReal (latticeGrad4D f) x = divReal v x :=
    (screened_apply c f x).symm.trans (congrFun hf x)
  rw [divReal_add]
  linarith only [h1]

/-- The size of the solution and of the new link field. -/
theorem screened_bounds {c : ℝ} {v : Link4D N → ℝ} {f : Site4D N → ℝ}
    (h : ∀ x, c * f x = divReal (fun e ↦ v e + latticeGrad4D f e) x) :
    2 * c * ∑ x, f x ^ 2 + ∑ e, (v e + latticeGrad4D f e) ^ 2 ≤ ∑ e, v e ^ 2 := by
  have h1 : c * ∑ x, f x ^ 2 =
      -∑ e, latticeGrad4D f e * (v e + latticeGrad4D f e) := by
    rw [← sum_mul_divReal f fun e ↦ v e + latticeGrad4D f e, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← h x]
    ring
  have h2 : ∀ e, (v e + latticeGrad4D f e) ^ 2 ≤
      v e ^ 2 + 2 * (latticeGrad4D f e * (v e + latticeGrad4D f e)) := fun e ↦ by
    have h3 := sq_nonneg (latticeGrad4D f e)
    linarith only [h3, show (v e + latticeGrad4D f e) ^ 2 + latticeGrad4D f e ^ 2 =
      v e ^ 2 + 2 * (latticeGrad4D f e * (v e + latticeGrad4D f e)) by ring]
  have h4 := sum_le_sum fun e (_ : e ∈ (univ : Finset (Link4D N))) ↦ h2 e
  rw [sum_add_distrib, ← mul_sum] at h4
  linarith only [h1, h4]

end Screened

/-! ## Section 3. The fourth powers of a link field -/

section Fourth

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE FOURTH POWERS OF A LINK FIELD** by its squares and all its differences. -/
theorem sqrt_sum_four_links_le {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) (u : Link4D N → ℝ) :
    √(∑ e, u e ^ 4) ≤ 2 * ((∑ e, u e ^ 2) / n ^ 2) + 72 * allDiff u := by
  obtain ⟨Y, hY⟩ : ∃ Y : Site4D N → EuclideanSpace ℝ (Fin 4), ∀ x μ, Y x μ = u (x, μ) :=
    ⟨fun x ↦ WithLp.toLp 2 fun μ ↦ u (x, μ), fun _ _ ↦ rfl⟩
  have h1 : ∀ x, ‖Y x‖ ^ 2 = ∑ μ, u (x, μ) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl fun μ _ ↦ by rw [hY]
  have h2 : ∀ x ν, ‖Y (shiftSite4D x ν) - Y x‖ ^ 2 = ∑ μ, sideDiff u x μ ν ^ 2 := fun x ν ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [PiLp.sub_apply, hY, hY]
    rfl
  have h3 : ∑ e, u e ^ 4 ≤ ∑ x, ‖Y x‖ ^ 4 := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun x _ ↦ ?_
    have h4 : ‖Y x‖ ^ 4 = (∑ μ, u (x, μ) ^ 2) ^ 2 := by
      rw [← h1]
      ring
    rw [h4]
    refine le_trans (le_of_eq (sum_congr rfl fun μ _ ↦ ?_))
      (sum_sq_le_sq_sum_of_nonneg fun μ _ ↦ sq_nonneg (u (x, μ)))
    ring
  have h4 : ∑ x, ‖Y x‖ ^ 2 = ∑ e, u e ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ ↦ h1 x
  have h5 : ∑ ν, ∑ x, ‖Y (shiftSite4D x ν) - Y x‖ ^ 2 = allDiff u := by
    unfold allDiff
    exact sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ h2 x ν
  have h6 := sqrt_sum_norm_pow_four_le hn hN Y
  rw [h4, h5] at h6
  exact (Real.sqrt_le_sqrt h3).trans h6

end Fourth

/-! ## Section 4. The scale-invariant norm of a framed step -/

section Norm

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nc μ)] in
theorem mem_nearSites {y : Site4D Nc} {z : Site4D Nf} :
    z ∈ nearSites L y ↔ NearBlock L y z := by
  classical
  unfold nearSites
  rw [mem_filter]
  exact and_iff_right (mem_univ z)

/-- The frames after a further gauge. -/
theorem sum_sq_frames_shift_le (η : Site4D Nc × Site4D Nf → ℝ) (ρ f : Site4D Nf → ℝ) :
    ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (η (y, z) - (ρ z + f z)) ^ 2 ≤
      2 * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (η (y, z) - ρ z) ^ 2 +
        162 * ∑ z, f z ^ 2 := by
  have h1 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, f z ^ 2 ≤ (81 : ℕ) * ∑ z, f z ^ 2 :=
    sum_sum_le_of_count (S := fun y : Site4D Nc ↦ (nearSites L y : Finset (Site4D Nf)))
      (fun z T hT ↦ card_near_le z T fun y hy ↦ mem_nearSites.mp (hT y hy))
      (F := fun z ↦ f z ^ 2) fun z ↦ sq_nonneg _
  have h2 : ∀ (y : Site4D Nc) (z : Site4D Nf), (η (y, z) - (ρ z + f z)) ^ 2 ≤
      2 * (η (y, z) - ρ z) ^ 2 + 2 * f z ^ 2 := fun y z ↦ by
    have h3 := sq_nonneg (η (y, z) - ρ z + f z)
    linarith only [h3, show (η (y, z) - (ρ z + f z)) ^ 2 + (η (y, z) - ρ z + f z) ^ 2 =
      2 * (η (y, z) - ρ z) ^ 2 + 2 * f z ^ 2 by ring]
  have h3 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (η (y, z) - (ρ z + f z)) ^ 2 ≤
      ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (2 * (η (y, z) - ρ z) ^ 2 + 2 * f z ^ 2) :=
    sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ h2 y z
  simp only [sum_add_distrib, ← mul_sum] at h3
  rw [Nat.cast_ofNat] at h1
  linarith only [h1, h3]

/-- **THE SCALE-INVARIANT NORM OF A FRAMED STEP IS BELOW ITS QUADRATIC FORM**, with numbers free of
    the side: up to one gauge `ρ` the squares of the links over the square of the side, all
    differences of the links, the root of the sum of the fourth powers of the links, and the squares
    of the frames over the fourth power of the side. -/
theorem exists_gauge_norms_le_stepForm (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (w : Link4D Nf → ℝ) (η : Site4D Nc × Site4D Nf → ℝ) :
    ∃ ρ : Site4D Nf → ℝ,
      ∑ e, (w e + latticeGrad4D ρ e) ^ 2 ≤ 10 ^ 12 * (L : ℝ) ^ 2 * stepForm L w η ∧
      allDiff (fun e ↦ w e + latticeGrad4D ρ e) ≤ 10 ^ 12 * stepForm L w η ∧
      √(∑ e, (w e + latticeGrad4D ρ e) ^ 4) ≤ 10 ^ 14 * stepForm L w η ∧
      ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (η (y, z) - ρ z) ^ 2 ≤
        10 ^ 15 * (L : ℝ) ^ 4 * stepForm L w η := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hL1 2
  have hc : (0 : ℝ) < ((L : ℝ) ^ 2)⁻¹ := inv_pos.mpr hL2
  have hi : ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hL2.ne'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = stepForm L w η := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact stepForm_nonneg hL w η
  obtain ⟨ρ₀, h1, h2⟩ := exists_gauge_le_stepForm hL hNf h4 w η
  rw [← hQ] at h1 h2 ⊢
  obtain ⟨v, hv⟩ : ∃ v : Link4D Nf → ℝ, ∀ e, v e = w e + latticeGrad4D ρ₀ e :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ := exists_screened hc v
  obtain ⟨u, hu⟩ : ∃ u : Link4D Nf → ℝ, u = fun e ↦ v e + latticeGrad4D f e := ⟨_, rfl⟩
  have hu' : ∀ e, u e = w e + latticeGrad4D (fun z ↦ ρ₀ z + f z) e := fun e ↦ by
    rw [hu]
    change v e + (f (shiftSite4D e.1 e.2) - f e.1) =
      w e + ((ρ₀ (shiftSite4D e.1 e.2) + f (shiftSite4D e.1 e.2)) - (ρ₀ e.1 + f e.1))
    rw [hv]
    change w e + (ρ₀ (shiftSite4D e.1 e.2) - ρ₀ e.1) + (f (shiftSite4D e.1 e.2) - f e.1) = _
    ring
  -- the squares
  have h5 : 2 * ((L : ℝ) ^ 2)⁻¹ * ∑ z, f z ^ 2 + ∑ e, u e ^ 2 ≤ 10 ^ 12 * (L : ℝ) ^ 2 * Q := by
    have h6 := screened_bounds hf
    rw [hu]
    refine h6.trans (le_trans (le_of_eq (sum_congr rfl fun e _ ↦ ?_)) h1)
    rw [hv]
  have hf0 : 0 ≤ ∑ z, f z ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu0 : 0 ≤ ∑ e, u e ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h7 : ∑ e, u e ^ 2 ≤ 10 ^ 12 * (L : ℝ) ^ 2 * Q :=
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hf0)).trans h5
  have h8 : ∑ z, f z ^ 2 ≤ 5 * 10 ^ 11 * (L : ℝ) ^ 4 * Q := by
    have h9 : 2 * ((L : ℝ) ^ 2)⁻¹ * ∑ z, f z ^ 2 ≤ 10 ^ 12 * (L : ℝ) ^ 2 * Q :=
      (le_add_of_nonneg_right hu0).trans h5
    have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ (L : ℝ) ^ 2 / 2 by positivity)
    have h11 : (L : ℝ) ^ 2 / 2 * (2 * ((L : ℝ) ^ 2)⁻¹ * ∑ z, f z ^ 2) = ∑ z, f z ^ 2 := by
      linear_combination (∑ z, f z ^ 2) * hi
    rw [h11] at h10
    exact h10.trans (le_of_eq (by ring))
  -- the divergence and all differences
  have h12 : ∑ x, divReal u x ^ 2 ≤ 5 * 10 ^ 11 * Q := by
    have h13 : ∀ x, divReal u x ^ 2 = (((L : ℝ) ^ 2)⁻¹) ^ 2 * f x ^ 2 := fun x ↦ by
      rw [hu, ← hf x, mul_pow]
    rw [sum_congr rfl fun x _ ↦ h13 x, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left h8 (sq_nonneg _)).trans (le_of_eq ?_)
    linear_combination (5 * 10 ^ 11 * Q * (((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 + 1)) * hi
  have h14 : allDiff u ≤ 10 ^ 12 * Q := by
    rw [allDiff_eq]
    have h15 : ∑ p : Plaquette4D Nf, linPlaqCurl u p ^ 2 ≤ Q := by
      have h16 : ∀ p, linPlaqCurl u p = linPlaqCurl w p := fun p ↦ by
        rw [funext hu']
        exact curl_add_grad w (fun z ↦ ρ₀ z + f z) p
      obtain ⟨-, h17, h18⟩ := stepForm_parts hL w η
      have h23 : ∑ p, linPlaqCurl u p ^ 2 = ∑ p, linPlaqCurl w p ^ 2 :=
        sum_congr rfl fun p _ ↦ by rw [h16 p]
      rw [h23, hQ]
      unfold stepForm
      linarith only [h17, h18]
    linarith only [h12, h15, hQ0]
  -- the fourth powers
  have h19 : √(∑ e, u e ^ 4) ≤ 10 ^ 14 * Q := by
    have hN : ∀ μ, (L : ℝ) ≤ Nf μ := fun μ ↦ by
      rw [hNf μ]
      exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right L (lt_of_lt_of_le (by norm_num) (h4 μ)))
    have h20 := sqrt_sum_four_links_le hL1 hN u
    have h21 : (∑ e, u e ^ 2) / (L : ℝ) ^ 2 ≤ 10 ^ 12 * Q := by
      rw [div_le_iff₀ hL2]
      exact h7.trans (le_of_eq (by ring))
    linarith only [h14, h20, h21, hQ0]
  refine ⟨fun z ↦ ρ₀ z + f z, ?_, ?_, ?_, ?_⟩
  · simp only [← hu']
    exact h7
  · simp only [← hu']
    exact h14
  · simp only [← hu']
    exact h19
  · refine (sum_sq_frames_shift_le η ρ₀ f).trans ?_
    have h22 : 0 ≤ (L : ℝ) ^ 4 * Q := mul_nonneg (by positivity) hQ0
    linarith only [h2, h8, h22]

end Norm

end

end Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D
