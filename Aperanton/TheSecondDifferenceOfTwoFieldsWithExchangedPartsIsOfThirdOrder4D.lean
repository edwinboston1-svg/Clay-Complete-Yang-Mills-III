/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D
import Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
/-!
# The second difference of two fields with exchanged parts is of the third order

Namespace `Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D`.

## What it binds

Two SU(2) link fields `U₁`, `U₂` on a torus of four dimensions and the two fields with exchanged
parts (root 3015, `swapField`). At a site `z` the data are a structure `NearSite l e U₁ U₂ z ...`:
on the links within two cells of `l` places of `z` the parts are near one number `η` with the slope
`τ` and the weight `w ≤ 2 f f'`, where `f ≥ η` and `f' ≥ 1 - η`; the two fields are within `β`
there, their squares have the size `q` and part by at most `g`. The number of the site is
`siteSize q β τ = q + β ^ 2 + τ ^ 2`. A function `Φ` of the fields has the symmetries of the
lattice, the exchange for one link and for a set of links, and small second differences near the
unit field (`SmallFour`, set 1222ud).

## What it proves

1. `fourSize_mixed_le`, `loop_mixed`, `square_near`: the links and the squares of the four fields
   `U₁, V₁, V₂, U₂` are two elements and their mixtures, and their sizes with weights.
2. `exists_weight`: the weight of a site for the two directions.
3. `sizes_near`: THE SIZES OF THE FOUR FIELDS NEAR A SITE. With weights that belong to the site the
   links have an excess of at most `1 / (8 l)` over one and the squares a size of at most `400 T`.
   The density of the second difference is then `f f' (T β ^ 2 + g ^ 2)` times a number of the cell.
4. `abs_exchanged_le`: THE SECOND DIFFERENCE OVER A WINDOW. The value of `Φ` at `U₁` and `U₂` less
   its value at the two fields with exchanged parts is at most the sum of this density over the
   sites at which a link is changed, up to the errors of the exchange.

## The proof

The difference in the first direction carries the part `η`, that in the second one `1 - η`, and the
second difference the weight `w`. So the two weights of the directions are `A / f` and `A / f'`, and
one number `A` is left. It is chosen at each site: `A β` is at most the root of `T` over `192 l`,
`A g` at most `T` over `192 l`. Then the size of the squares is a number times `T`, and the inverse
square of `A` is a number times `β ^ 2 / T + g ^ 2 / T ^ 2`.

## The row

One weight for a whole window would put the largest size of the window beside every difference of
the links, and a sum over a cube of the side of the step would lose the square of the side. With the
weight of the site the size stands beside the difference at the same place.

## The constants at the values the hypotheses force

`11059200 = 57600 * 192`, and with the count of the tiles the factor is `26244 * 11059200 ^ 2` times
the eighth power of the cell, a power of the logarithm of the side of a step. The number `T` has to
be below `1 / (28800 l)`: the clean threshold, the square of the difference of the links and the
square of the slope are high negative powers of this logarithm.

## The controls

Parts zero or one: `U₁, V₁` and `V₂, U₂` are equal or exchanged, and no link is changed or the
difference is zero. The forged claim leaves out the errors of the mixtures on a square, which are
products of differences.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`fourSize_mixed_le`; `mixed_top_le`; `link_mixed`; `loop_mixed`; `exists_weight`; `nearLinks`;
`mem_nearLinks`; `NearSite`; `square_near`; `siteSize`; `sizes_near`; `abs_exchanged_le`.

## The domain of the statements

Tori whose sides are multiples of the period of the run through the box, SU(2), every function with
the listed properties, every pair of fields and parts with the data at the changed sites.
-/

set_option autoImplicit false

namespace Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (loop)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat
  quat_one)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom)
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
  (swapField)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
open Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D

/-! ## Section 1. The sizes of four points that are two points and their mixtures -/

section Sizes

variable {η E K D a b s : ℝ} {q : Fin 4 → ℍ}

/-- **THE WEIGHTED SIZE OF TWO POINTS AND THEIR MIXTURES.** The differences in the first direction
    carry the part `η`, those in the second one the part `1 - η`. -/
theorem fourSize_mixed_le (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h : MixedAt η E K D q) (hs : ∀ i, ‖q i‖ ≤ s) :
    fourSize a b q ≤ s + a * (η * D + E) + b * ((1 - η) * D + E) + a * b * K := by
  have hd := h.diff
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  have t1 : ‖η • (q 0 - q 3)‖ ≤ η * D := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hd h0
  have t2 : ‖(1 - η) • (q 0 - q 3)‖ ≤ (1 - η) * D := by
    rw [norm_smul, Real.norm_of_nonneg h1']
    exact mul_le_mul_of_nonneg_left hd h1'
  refine fourSize_le ha hb hs ?_ ?_ ?_ ?_ h.both
  · have e : q 1 - q 0 = q 1 - (q 0 - η • (q 0 - q 3)) - η • (q 0 - q 3) := by module
    rw [e]
    have k := norm_sub_le (q 1 - (q 0 - η • (q 0 - q 3))) (η • (q 0 - q 3))
    linarith only [k, t1, h.one]
  · have e : q 3 - q 2 = -(q 2 - (q 3 + η • (q 0 - q 3))) - η • (q 0 - q 3) := by module
    rw [e]
    have k := norm_sub_le (-(q 2 - (q 3 + η • (q 0 - q 3)))) (η • (q 0 - q 3))
    rw [norm_neg] at k
    linarith only [k, t1, h.two]
  · have e : q 2 - q 0 = q 2 - (q 3 + η • (q 0 - q 3)) - (1 - η) • (q 0 - q 3) := by module
    rw [e]
    have k := norm_sub_le (q 2 - (q 3 + η • (q 0 - q 3))) ((1 - η) • (q 0 - q 3))
    linarith only [k, t2, h.two]
  · have e : q 3 - q 1 = -(q 1 - (q 0 - η • (q 0 - q 3))) - (1 - η) • (q 0 - q 3) := by module
    rw [e]
    have k := norm_sub_le (-(q 1 - (q 0 - η • (q 0 - q 3)))) ((1 - η) • (q 0 - q 3))
    rw [norm_neg] at k
    linarith only [k, t2, h.one]

/-- The two mixtures are as near a third point as the two points, up to the errors. -/
theorem mixed_top_le (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : MixedAt η E K D q) (r0 : ‖q 0‖ ≤ s)
    (r3 : ‖q 3‖ ≤ s) (i : Fin 4) : ‖q i‖ ≤ s + E := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans h.one
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  have a1 := mul_le_mul_of_nonneg_left r0 h1'
  have a2 := mul_le_mul_of_nonneg_left r3 h0
  have a3 := mul_le_mul_of_nonneg_left r0 h0
  have a4 := mul_le_mul_of_nonneg_left r3 h1'
  have n1 : ∀ x : ℍ, ‖η • x‖ = η * ‖x‖ := fun x ↦ by rw [norm_smul, Real.norm_of_nonneg h0]
  have n2 : ∀ x : ℍ, ‖(1 - η) • x‖ = (1 - η) * ‖x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg h1']
  fin_cases i
  · exact r0.trans (le_add_of_nonneg_right hE0)
  · change ‖q 1‖ ≤ s + E
    have e : q 1 = q 1 - (q 0 - η • (q 0 - q 3)) + ((1 - η) • q 0 + η • q 3) := by module
    rw [e]
    have k1 := norm_add_le (q 1 - (q 0 - η • (q 0 - q 3))) ((1 - η) • q 0 + η • q 3)
    have k2 := norm_add_le ((1 - η) • q 0) (η • q 3)
    rw [n1, n2] at k2
    linarith only [k1, k2, a1, a2, h.one]
  · change ‖q 2‖ ≤ s + E
    have e : q 2 = q 2 - (q 3 + η • (q 0 - q 3)) + (η • q 0 + (1 - η) • q 3) := by module
    rw [e]
    have k1 := norm_add_le (q 2 - (q 3 + η • (q 0 - q 3))) (η • q 0 + (1 - η) • q 3)
    have k2 := norm_add_le (η • q 0) ((1 - η) • q 3)
    rw [n1, n2] at k2
    linarith only [k1, k2, a3, a4, h.two]
  · exact r3.trans (le_add_of_nonneg_right hE0)

end Sizes

/-! ## Section 2. A square of two fields and of the two with exchanged parts -/

section Squares

variable {N : Fin 4 → ℕ} {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group} {η w β τ : ℝ}

/-- One link of the four fields: two elements and their mixtures. -/
theorem link_mixed {A : Set (Link4D N)} (h : Parts e U₁ U₂ A η w β τ) (hβ1 : β ≤ 1)
    {k : Link4D N} (hk : k ∈ A) : MixedWord η w β τ 1 (exchanged e U₁ U₂ k) 0 :=
  mixed_letter (h.low k hk) (h.high k hk) (h.weight k hk) (h.slow k hk) (h.near k hk) hβ1 0

/-- **A SQUARE OF THE FOUR FIELDS** is two elements and their mixtures. -/
theorem loop_mixed (h0 : 0 ≤ η) (h1 : η ≤ 1) (hw : η * (1 - η) ≤ w) (hw1 : w ≤ 1) (hβ : 0 ≤ β)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (h4 : 4 * β ≤ 1) {A : Set (Link4D N)}
    (h : Parts e U₁ U₂ A η w β τ) {z : Site4D N} {μ ν : Fin 4} (k1 : (z, μ) ∈ A)
    (k2 : (shiftSite4D z μ, ν) ∈ A) (k3 : (shiftSite4D z ν, μ) ∈ A) (k4 : (z, ν) ∈ A) :
    MixedAt η (w * (16 * β ^ 2 + 4 * (τ * β))) (112 * w * β ^ 2) (4 * β)
      (quat4 (loop (exchanged e U₁ U₂) z μ ν)) := by
  have hβ1 : β ≤ 1 := by linarith only [hβ, h4]
  have L := wordLaw_mixed h0 h1 hw hw1 hβ hτ hτ1
  have h5 := L.mul (L.mul (L.mul (link_mixed h hβ1 k1) (link_mixed h hβ1 k2))
    (L.inv (link_mixed h hβ1 k3))) (L.inv (link_mixed h hβ1 k4))
  have c4 : ((1 + 1 + 1 + 1 : ℕ) : ℝ) = 4 := by norm_num
  have h6 := h5 (by rw [c4]; exact h4)
  rw [c4] at h6
  exact mixed_mono h6 (le_of_eq (by ring)) (le_of_eq (by ring)) le_rfl

end Squares

/-! ## Section 3. The weights of the two directions at one site -/

section Weights

/-- **THE WEIGHT OF A SITE.** For a number `T` that holds the square of the difference `β` of the
    links and at most one, and for the difference `g` of the squares, there is a number `A` with
    `A β` at most `√T / Λ` and `A g` at most `T / Λ`, and its inverse square is `Λ ^ 2` times
    `β ^ 2 / T + g ^ 2 / T ^ 2`. -/
theorem exists_weight {T β g Λ : ℝ} (hβ : 0 < β) (hT : β ^ 2 ≤ T) (hΛ : 0 < Λ) :
    ∃ A : ℝ, 0 < A ∧ (A * β) ^ 2 * Λ ^ 2 ≤ T ∧ (A * g) ^ 2 * Λ ^ 2 ≤ T ^ 2 ∧
      T ^ 2 = A ^ 2 * (Λ ^ 2 * (T * β ^ 2 + g ^ 2)) := by
  have hβ2 : 0 < β ^ 2 := pow_pos hβ 2
  have hT0 : 0 < T := hβ2.trans_le hT
  have hM : 0 < T * β ^ 2 + g ^ 2 := add_pos_of_pos_of_nonneg (mul_pos hT0 hβ2) (sq_nonneg g)
  have hΛ2 : 0 < Λ ^ 2 := pow_pos hΛ 2
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = T * (Λ * √(T * β ^ 2 + g ^ 2))⁻¹ := ⟨_, rfl⟩
  have hs : 0 < √(T * β ^ 2 + g ^ 2) := Real.sqrt_pos.mpr hM
  have hA0 : 0 < A := by
    rw [hA]
    exact mul_pos hT0 (inv_pos.mpr (mul_pos hΛ hs))
  have key : T ^ 2 = A ^ 2 * (Λ ^ 2 * (T * β ^ 2 + g ^ 2)) := by
    have e1 : A * (Λ * √(T * β ^ 2 + g ^ 2)) = T := by
      rw [hA, mul_assoc, inv_mul_cancel₀ (mul_pos hΛ hs).ne', mul_one]
    have e2 : √(T * β ^ 2 + g ^ 2) ^ 2 = T * β ^ 2 + g ^ 2 := Real.sq_sqrt hM.le
    calc T ^ 2 = (A * (Λ * √(T * β ^ 2 + g ^ 2))) ^ 2 := by rw [e1]
      _ = A ^ 2 * (Λ ^ 2 * √(T * β ^ 2 + g ^ 2) ^ 2) := by ring
      _ = _ := by rw [e2]
  refine ⟨A, hA0, ?_, ?_, key⟩
  · have h1 : (A * β) ^ 2 * Λ ^ 2 * T ≤ T * T := by
      have h2 : 0 ≤ A ^ 2 * (Λ ^ 2 * g ^ 2) := by positivity
      have h3 : T * T = (A * β) ^ 2 * Λ ^ 2 * T + A ^ 2 * (Λ ^ 2 * g ^ 2) := by
        rw [← sq, key]
        ring
      linarith only [h2, h3]
    exact le_of_mul_le_mul_right h1 hT0
  · have h2 : 0 ≤ A ^ 2 * (Λ ^ 2 * (T * β ^ 2)) := by positivity
    have h3 : T ^ 2 = (A * g) ^ 2 * Λ ^ 2 + A ^ 2 * (Λ ^ 2 * (T * β ^ 2)) := by
      rw [key]
      ring
    linarith only [h2, h3]

end Weights

/-! ## Section 4. The data of two fields with exchanged parts near one site -/

section Near

variable {N : Fin 4 → ℕ} {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group}

/-- The links with both ends within two cells of a site. -/
def nearLinks (l : ℕ) (z : Site4D N) : Set (Link4D N) :=
  {k | Close l z k.1 ∧ Close l z (shiftSite4D k.1 k.2)}

theorem mem_nearLinks {l : ℕ} {z y : Site4D N} {ν : Fin 4} (h1 : Close l z y)
    (h2 : Close l z (shiftSite4D y ν)) : (y, ν) ∈ nearLinks l z :=
  And.intro h1 h2

/-- **TWO FIELDS WITH EXCHANGED PARTS NEAR A SITE.** On the links within two cells of `z` the parts
    are near one number `η` (`Parts`), and the weights are at most twice the product of two numbers
    `f ≥ η` and `f' ≥ 1 - η`; the two fields are within `β` there, their squares have the size `q`
    and part by at most `g`. -/
structure NearSite (l : ℕ) (e : Site4D N → ℝ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N)
    (η f f' w β τ q g : ℝ) : Prop where
  /-- The parts near the site. -/
  parts : Parts e U₁ U₂ (nearLinks l z) η w β τ
  /-- The part of the site is not negative. -/
  low : 0 ≤ η
  /-- The part of the site is at most one. -/
  high : η ≤ 1
  /-- The first factor is positive. -/
  pos : 0 < f
  /-- The first factor is at least the part. -/
  left : η ≤ f
  /-- The first factor is at most one. -/
  left_le : f ≤ 1
  /-- The second factor is positive. -/
  pos' : 0 < f'
  /-- The second factor is at least the rest of the part. -/
  right : 1 - η ≤ f'
  /-- The second factor is at most one. -/
  right_le : f' ≤ 1
  /-- The weight of the part itself. -/
  own : η * (1 - η) ≤ w
  /-- The weight is at most one. -/
  weight_le : w ≤ 1
  /-- The weight and the two factors. -/
  weight : w ≤ 2 * (f * f')
  /-- The slope of the parts is not negative. -/
  slope : 0 ≤ τ
  /-- The slope of the parts is at most one. -/
  slope_le : τ ≤ 1
  /-- The difference of the links is positive. -/
  dist : 0 < β
  /-- The difference of the links is small. -/
  dist_le : 4 * β ≤ 1
  /-- The size of the squares is not negative. -/
  size : 0 ≤ q
  /-- The squares of the two fields. -/
  squares : ∀ y μ ν, μ ≠ ν → Close l z y → Close l z (shiftSite4D y μ) →
    Close l z (shiftSite4D y ν) → Close l z (shiftSite4D (shiftSite4D y μ) ν) →
      ‖dev (loop U₁ y μ ν)‖ ≤ q ∧ ‖dev (loop U₂ y μ ν)‖ ≤ q ∧
        ‖quat (loop U₁ y μ ν) - quat (loop U₂ y μ ν)‖ ≤ g

variable {l : ℕ} {z : Site4D N} {η f f' w β τ q g : ℝ}

/-- **THE FOUR FIELDS ON A SQUARE NEAR THE SITE**: the mixtures with the difference of the squares
    themselves, and the size of all four squares. -/
theorem square_near (h : NearSite l e U₁ U₂ z η f f' w β τ q g) {y : Site4D N} {μ ν : Fin 4}
    (hμν : μ ≠ ν) (h1 : Close l z y) (h2 : Close l z (shiftSite4D y μ))
    (h3 : Close l z (shiftSite4D y ν)) (h4 : Close l z (shiftSite4D (shiftSite4D y μ) ν)) :
    MixedAt η (w * (16 * β ^ 2 + 4 * (τ * β))) (112 * w * β ^ 2) g
        (quat4 (loop (exchanged e U₁ U₂) y μ ν) - 1) ∧
      ∀ i, ‖(quat4 (loop (exchanged e U₁ U₂) y μ ν) - 1) i‖ ≤
        q + w * (16 * β ^ 2 + 4 * (τ * β)) := by
  obtain ⟨s1, s2, s3⟩ := h.squares y μ ν hμν h1 h2 h3 h4
  have h5 := loop_mixed h.low h.high h.own h.weight_le h.dist.le h.slope h.slope_le h.dist_le
    h.parts (z := y) (μ := μ) (ν := ν) (mem_nearLinks h1 h2) (mem_nearLinks h2 h4)
    (mem_nearLinks h3 (by
      rw [← shiftSite4D_comm y hμν]
      exact h4)) (mem_nearLinks h1 h3)
  have h6 : MixedAt η (w * (16 * β ^ 2 + 4 * (τ * β))) (112 * w * β ^ 2) g
      (quat4 (loop (exchanged e U₁ U₂) y μ ν)) := ⟨s3, h5.one, h5.two, h5.both⟩
  have h7 := mixed_sub_one h6
  exact ⟨h7, fun i ↦ mixed_top_le h.low h.high h7 s1 s2 i⟩

/-- The number of a site with the size of the squares, the square of the difference of the links and
    the square of the slope of the parts. -/
def siteSize (q β τ : ℝ) : ℝ := q + β ^ 2 + τ ^ 2

/-- **THE SIZES OF THE FOUR FIELDS NEAR A SITE** (`SizesNear`), with weights of the two directions
    that belong to the site: the links have an excess of at most `1 / (8 l)`, the squares a size of
    at most `400 T`, `T` the number of the site, and the density of the second difference is
    `f f' (T β ^ 2 + g ^ 2)` times a number of the cell. -/
theorem sizes_near (hl : 0 < l) (h : NearSite l e U₁ U₂ z η f f' w β τ q g)
    (hT : 28800 * (l : ℝ) * siteSize q β τ ≤ 1) :
    ∃ a b, SizesNear l (exchanged e U₁ U₂) z a b (1 / (8 * (l : ℝ))) (400 * siteSize q β τ) ∧
      ∀ H₀ H₁, fourDensity l H₀ H₁ a b (400 * siteSize q β τ) =
        (H₀ + 57600 * H₁ * l * siteSize q β τ) * (11059200 ^ 2 * (l : ℝ) ^ 4) *
          (f * f' * (siteSize q β τ * β ^ 2 + g ^ 2)) := by
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans_le hl1
  obtain ⟨T, hTd⟩ : ∃ T, T = siteSize q β τ := ⟨_, rfl⟩
  rw [← hTd] at hT ⊢
  have hTe : T = q + β ^ 2 + τ ^ 2 := hTd
  have hβ2 : β ^ 2 ≤ T := by
    rw [hTe]
    linarith only [h.size, sq_nonneg τ]
  have hτ2 : τ ^ 2 ≤ T := by
    rw [hTe]
    linarith only [h.size, sq_nonneg β]
  have hq2 : q ≤ T := by
    rw [hTe]
    linarith only [sq_nonneg β, sq_nonneg τ]
  have hT0 : 0 < T := (pow_pos h.dist 2).trans_le hβ2
  have hT1 : T ≤ 1 := by
    have k1 := mul_le_mul_of_nonneg_right hl1 hT0.le
    linarith only [k1, hT, hT0]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 192 * l := ⟨_, rfl⟩
  have hΛ1 : 192 ≤ Λ := by
    rw [hΛ]
    linarith only [hl1]
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  obtain ⟨A, hA, A1, A2, A3⟩ := exists_weight (g := g) h.dist hβ2 hΛ0
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Λ⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact inv_pos.mpr hΛ0
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact inv_le_one_of_one_le₀ (by linarith only [hΛ1])
  have hθΛ : θ * Λ = 1 := by
    rw [hθ]
    exact inv_mul_cancel₀ hΛ0.ne'
  -- the products of the weight with the differences
  have u0 : 0 ≤ A * β := (mul_pos hA h.dist).le
  have u1 : (A * β) ^ 2 ≤ T * θ ^ 2 := by
    have k1 := mul_le_mul_of_nonneg_right A1 (sq_nonneg θ)
    have k2 : (A * β) ^ 2 * Λ ^ 2 * θ ^ 2 = (A * β) ^ 2 * (θ * Λ) ^ 2 := by ring
    rw [k2, hθΛ, one_pow, mul_one] at k1
    exact k1
  have u2 : A * g ≤ T * θ := by
    refine le_of_sq_le_sq ?_ (mul_pos hT0 hθ0).le
    have k1 := mul_le_mul_of_nonneg_right A2 (sq_nonneg θ)
    have k2 : (A * g) ^ 2 * Λ ^ 2 * θ ^ 2 = (A * g) ^ 2 * (θ * Λ) ^ 2 := by ring
    rw [k2, hθΛ, one_pow, mul_one] at k1
    refine k1.trans (le_of_eq ?_)
    ring
  have u3 : ∀ {r : ℝ}, r ^ 2 ≤ T → A * β * r ≤ T * θ := by
    intro r hr
    refine le_of_sq_le_sq ?_ (mul_pos hT0 hθ0).le
    rw [mul_pow]
    refine (mul_le_mul u1 hr (sq_nonneg r) (mul_nonneg hT0.le (sq_nonneg θ))).trans (le_of_eq ?_)
    ring
  have u4 := u3 hβ2
  have u5 := u3 hτ2
  have u6 : A * β ≤ θ := by
    refine le_of_sq_le_sq (u1.trans ?_) hθ0.le
    exact mul_le_of_le_one_left (sq_nonneg θ) hT1
  have hf := h.pos
  have hf' := h.pos'
  have a0 : 0 < A / f := div_pos hA hf
  have b0 : 0 < A / f' := div_pos hA hf'
  have hβ0 := h.dist
  have hβ1 : β ≤ 1 := by linarith only [h.dist_le, hβ0]
  have hτ0 := h.slope
  have hτ1 := h.slope_le
  -- one weight over its factor, times a number that carries the factor
  have over_f : ∀ {x y : ℝ}, x ≤ f * y → A / f * x ≤ A * y := by
    intro x y hx
    have k1 := mul_le_mul_of_nonneg_left hx a0.le
    have k2 : A / f * (f * y) = A * y := by
      rw [← mul_assoc, div_mul_cancel₀ A hf.ne']
    rwa [k2] at k1
  have over_f' : ∀ {x y : ℝ}, x ≤ f' * y → A / f' * x ≤ A * y := by
    intro x y hx
    have k1 := mul_le_mul_of_nonneg_left hx b0.le
    have k2 : A / f' * (f' * y) = A * y := by
      rw [← mul_assoc, div_mul_cancel₀ A hf'.ne']
    rwa [k2] at k1
  have hab : A / f * (A / f') = A ^ 2 / (f * f') := by
    rw [div_mul_div_comm, sq]
  have over_ff : ∀ {x y : ℝ}, x ≤ f * f' * y → A / f * (A / f') * x ≤ A ^ 2 * y := by
    intro x y hx
    have hff : 0 < f * f' := mul_pos hf hf'
    have k1 := mul_le_mul_of_nonneg_left hx (mul_pos a0 b0).le
    have k2 : A / f * (A / f') * (f * f' * y) = A ^ 2 * y := by
      rw [hab, ← mul_assoc, div_mul_cancel₀ _ hff.ne']
    rwa [k2] at k1
  -- a rest with the weight of the parts, over one of the factors
  have rest_f : ∀ {D R : ℝ}, 0 ≤ D → 0 ≤ R → η * D + w * R ≤ f * (D + 2 * R) := by
    intro D R hD hR
    have k1 := mul_le_mul_of_nonneg_right h.left hD
    have k2 := mul_le_mul_of_nonneg_right h.weight hR
    have k3 : f * f' * R ≤ f * R := by
      have k4 := mul_le_mul_of_nonneg_left h.right_le (mul_nonneg hf.le hR)
      linarith only [k4]
    linarith only [k1, k2, k3]
  have rest_f' : ∀ {D R : ℝ}, 0 ≤ D → 0 ≤ R → (1 - η) * D + w * R ≤ f' * (D + 2 * R) := by
    intro D R hD hR
    have k1 := mul_le_mul_of_nonneg_right h.right hD
    have k2 := mul_le_mul_of_nonneg_right h.weight hR
    have k3 : f * f' * R ≤ f' * R := by
      have k4 := mul_le_mul_of_nonneg_left h.left_le (mul_nonneg hf'.le hR)
      linarith only [k4]
    linarith only [k1, k2, k3]
  have w0 : 0 ≤ w := (mul_nonneg h.low (sub_nonneg.mpr h.high)).trans h.own
  have hττ : 0 ≤ τ * β := mul_nonneg hτ0 hβ0.le
  refine ⟨A / f, A / f', ⟨a0, b0, by positivity, by positivity, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the links
    intro y ν h1 h2
    have m1 := link_mixed h.parts hβ1 (mem_nearLinks h1 h2)
    have c1 : ((1 : ℕ) : ℝ) * β = β := by rw [Nat.cast_one, one_mul]
    have m2 := m1 (by rw [c1]; exact hβ1)
    rw [c1] at m2
    have m3 := fourSize_mixed_le a0.le b0.le h.low h.high m2 (s := 1)
      fun i ↦ (norm_quat4 _ i).le
    refine m3.trans ?_
    have R0 : 0 ≤ β ^ 2 + τ * β := add_nonneg (sq_nonneg β) hττ
    have n1 := over_f (rest_f hβ0.le R0)
    have n2 := over_f' (rest_f' hβ0.le R0)
    have n3 : A / f * (A / f') * (7 * w * β ^ 2) ≤ A ^ 2 * (14 * β ^ 2) := by
      refine over_ff ?_
      have k1 := mul_le_mul_of_nonneg_right h.weight (sq_nonneg β)
      linarith only [k1]
    have n4 : A * (β + 2 * (β ^ 2 + τ * β)) ≤ 5 * θ := by
      have k1 : A * β * β ≤ A * β * 1 := mul_le_mul_of_nonneg_left hβ1 u0
      have k2 : A * β * τ ≤ A * β * 1 := mul_le_mul_of_nonneg_left hτ1 u0
      have k3 : A * (β + 2 * (β ^ 2 + τ * β)) = A * β + 2 * (A * β * β + A * β * τ) := by ring
      rw [k3]
      linarith only [k1, k2, u6]
    have n5 : A ^ 2 * (14 * β ^ 2) ≤ 14 * θ := by
      have k1 : (A * β) ^ 2 ≤ θ * 1 := by
        rw [sq]
        exact mul_le_mul u6 (u6.trans hθ1) u0 hθ0.le
      have k2 : A ^ 2 * (14 * β ^ 2) = 14 * (A * β) ^ 2 := by ring
      rw [k2]
      linarith only [k1]
    have n6 : 24 * θ = 1 / (8 * (l : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      have k1 : θ * (192 * l) = 1 := by rw [← hΛ, hθΛ]
      linarith only [k1]
    rw [← n6]
    linarith only [n1, n2, n3, n4, n5]
  · -- the squares
    intro y μ ν hμν h1 h2 h3 h4
    obtain ⟨m1, m2⟩ := square_near h hμν h1 h2 h3 h4
    have m3 := fourSize_mixed_le a0.le b0.le h.low h.high m1 m2
    refine m3.trans ?_
    have hg0 : 0 ≤ g := (norm_nonneg _).trans m1.diff
    have R0 : 0 ≤ 16 * β ^ 2 + 4 * (τ * β) := by
      linarith only [sq_nonneg β, hττ]
    have n1 := over_f (rest_f hg0 R0)
    have n2 := over_f' (rest_f' hg0 R0)
    have n3 : A / f * (A / f') * (112 * w * β ^ 2) ≤ A ^ 2 * (224 * β ^ 2) := by
      refine over_ff ?_
      have k1 := mul_le_mul_of_nonneg_right h.weight (sq_nonneg β)
      linarith only [k1]
    have hθT : T * θ ≤ T := mul_le_of_le_one_right hT0.le hθ1
    have n4 : A * (g + 2 * (16 * β ^ 2 + 4 * (τ * β))) ≤ 41 * T := by
      have k3 : A * (g + 2 * (16 * β ^ 2 + 4 * (τ * β))) =
          A * g + (32 * (A * β * β) + 8 * (A * β * τ)) := by ring
      rw [k3]
      linarith only [u2, u4, u5, hθT]
    have n5 : A ^ 2 * (224 * β ^ 2) ≤ 224 * T := by
      have k1 : T * θ ^ 2 ≤ T * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0.le hθ1) hT0.le
      have k2 : A ^ 2 * (224 * β ^ 2) = 224 * (A * β) ^ 2 := by ring
      rw [k2]
      linarith only [k1, u1]
    have n6 : w * (16 * β ^ 2 + 4 * (τ * β)) ≤ 24 * T := by
      have k1 := mul_le_mul_of_nonneg_right h.weight_le R0
      have k2 := sq_nonneg (τ - β)
      linarith only [k1, k2, hβ2, hτ2, hT0]
    linarith only [n1, n2, n3, n4, n5, n6, hq2, hT0]
  · -- the walks
    exact le_of_eq (mul_one_div_cancel (by positivity))
  · -- the smallness of the squares
    refine le_trans (le_of_eq ?_) hT
    ring
  · -- the density
    intro H₀ H₁
    unfold fourDensity
    have e1 : (H₀ + H₁ * (144 * (l : ℝ) * (400 * T))) * (144 * (l : ℝ) * (400 * T)) ^ 2 =
        A / f * (A / f') * ((H₀ + 57600 * H₁ * l * T) * (11059200 ^ 2 * (l : ℝ) ^ 4) *
          (f * f' * (T * β ^ 2 + g ^ 2))) := by
      have e2 : A / f * (A / f') * ((H₀ + 57600 * H₁ * l * T) * (11059200 ^ 2 * (l : ℝ) ^ 4) *
          (f * f' * (T * β ^ 2 + g ^ 2))) =
          A ^ 2 / (f * f') * (f * f') * ((H₀ + 57600 * H₁ * l * T) *
            (11059200 ^ 2 * (l : ℝ) ^ 4) * (T * β ^ 2 + g ^ 2)) := by
        rw [hab]
        ring
      rw [e2, div_mul_cancel₀ _ (mul_pos hf hf').ne']
      have e3 : (H₀ + H₁ * (144 * (l : ℝ) * (400 * T))) * (144 * (l : ℝ) * (400 * T)) ^ 2 =
          (H₀ + 57600 * H₁ * l * T) * (57600 ^ 2 * (l : ℝ) ^ 2) * T ^ 2 := by ring
      rw [e3, A3, hΛ]
      ring
    rw [e1, mul_div_cancel_left₀ _ (mul_pos a0 b0).ne']

end Near

/-! ## Section 5. The second difference over a window -/

section Window

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {l K : ℕ} {m r : Fin 4 → ℕ}

/-- **THE SECOND DIFFERENCE OF TWO FIELDS WITH EXCHANGED PARTS IS OF THE THIRD ORDER.** For a
    function with the symmetries of a lattice, with the exchange for one link and for a set of
    links, and with small second differences near the unit field, the value at `U₁` and `U₂`
    less that at the two fields with exchanged parts is at most the sum over the sites at which a
    link is changed of the weight `f f'` of the parts times `T β ^ 2 + g ^ 2`, where `T` is
    the number of the site (`siteSize`), up to the errors of the exchange. -/
theorem abs_exchanged_le {t ζ ζ' : ℝ} (h0 : 0 ≤ t) (hζ : 0 ≤ ζ) {D : ℕ} (hl : D + 1 ≤ l)
    (T : TileNumbers N l K m r) {Φ : (Link4D N → SU2Group) → ℝ}
    (hΦ : LinkExchange (offOne quatHom) (t + 4 * t) D ζ Φ)
    (hΦ' : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' Φ)
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour Φ H₀ H₁ s₀) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group}
    (hU : ∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l))
      (fieldOf (exchanged e U₁ U₂) i))
    (hin : ∀ z ν, swapField e U₁ U₂ (z, ν) ≠ U₁ (z, ν) ∨ U₂ (z, ν) ≠ swapField e U₂ U₁ (z, ν) →
      z ∈ innerBox N ((K + 1) * l) (D + 1) ∧ shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1))
    {S : Finset (Site4D N)}
    (hS : ∀ z ν, swapField e U₁ U₂ (z, ν) ≠ U₁ (z, ν) ∨ U₂ (z, ν) ≠ swapField e U₂ U₁ (z, ν) →
      z ∈ S) {η f f' w β τ q g : Site4D N → ℝ}
    (hloc : ∀ z ∈ S, NearSite l e U₁ U₂ z (η z) (f z) (f' z) (w z) (β z) (τ z) (q z) (g z))
    (hT : ∀ z ∈ S, 28800 * (l : ℝ) * siteSize (q z) (β z) (τ z) ≤ 1)
    (hs0 : ∀ z ∈ S, 57600 * (l : ℝ) * siteSize (q z) (β z) (τ z) ≤ s₀) :
    |Φ U₁ - Φ (swapField e U₁ U₂) - Φ (swapField e U₂ U₁) + Φ U₂| ≤
      26244 * (l : ℝ) ^ 4 * ∑ z ∈ S, (H₀ + 57600 * H₁ * l * siteSize (q z) (β z) (τ z)) *
          (11059200 ^ 2 * (l : ℝ) ^ 4) *
            (f z * f' z * (siteSize (q z) (β z) (τ z) * β z ^ 2 + g z ^ 2)) +
        320 * ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * (((K : ℝ) + 1) * l) ^ 4 * (4 * ζ) +
          4 * ζ' := by
  classical
  have hl0 : 0 < l := by omega
  have h5 : ∀ z, ∃ a b : ℝ, z ∈ S →
      SizesNear l (exchanged e U₁ U₂) z a b (1 / (8 * (l : ℝ)))
          (400 * siteSize (q z) (β z) (τ z)) ∧
        ∀ H₀ H₁, fourDensity l H₀ H₁ a b (400 * siteSize (q z) (β z) (τ z)) =
          (H₀ + 57600 * H₁ * l * siteSize (q z) (β z) (τ z)) * (11059200 ^ 2 * (l : ℝ) ^ 4) *
            (f z * f' z * (siteSize (q z) (β z) (τ z) * β z ^ 2 + g z ^ 2)) := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨a, b, h6⟩ := sizes_near hl0 (hloc z hz) (hT z hz)
      exact ⟨a, b, fun _ ↦ h6⟩
    · exact ⟨0, 0, fun h ↦ absurd h hz⟩
  choose a b hab using h5
  have main := abs_crossOf_le h0 hζ hl T hΦ hΦ' hg ht hiso hs hH₀ hH₁ hU hin hS
    (a := a) (b := b) (x := fun _ ↦ 1 / (8 * (l : ℝ)))
    (s := fun z ↦ 400 * siteSize (q z) (β z) (τ z)) (fun z hz ↦ (hab z hz).1) fun z hz ↦ by
      refine le_trans (le_of_eq ?_) (hs0 z hz)
      ring
  rw [sum_congr rfl fun z hz ↦ (hab z hz).2 H₀ H₁] at main
  exact main

end Window

end

end Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D
