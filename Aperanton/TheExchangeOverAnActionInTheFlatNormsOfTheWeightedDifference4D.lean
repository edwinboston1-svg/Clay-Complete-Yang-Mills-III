/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLogisticPartsOfTwoPairsAreSlowAtTheScaleOfEveryCoarseSite4D
import Aperanton.TwoPairsOverTheActionOfALevelAreOneAtARateThatReadsTheRowsAlone4D
/-!
# The exchange over an action in the flat norms of the weighted difference

Namespace `Aperanton.TheExchangeOverAnActionInTheFlatNormsOfTheWeightedDifference4D`.

## What it binds

An action `F` of the SU(2) link fields of a torus in four dimensions that falls when two clean
fields exchange their parts, read at two radii (`ExchangesPartsTwo`, set 1222ut; the action of a
level has the property). Two fields run as arcs round a reference `P` on a box of heights: their
links are `arcOf (w k)` times those of `P`, with imaginary exponents of at most `b`. The parts are
the logistic function of a slowly varying position, cut to zero off the box (`cutPart`,
`PositionBox`). `weighted` is the difference of the two exponents times the weight of the parts.

## What it proves

1. `partsData_of_position`: THE CUT LOGISTIC PARTS ARE DATA FOR THE EXCHANGE.
2. `norm_arcOf_sub_le`, `norm_four_sub_le`, `norm_plaquette_sub_le`: THE DIFFERENCE OF A PLAQUETTE
   OF TWO FIELDS ROUND A REFERENCE is the flat curl of the difference of their exponents, up to the
   distance of the reference from one and the size of the exponents.
3. `weighted_site_error_le`, `sq_curl_weighted_le`: the error and the gain of the exchange at one
   site, in the weighted difference near it.
4. `sum_sides_le`, `sum_site_error_le`, `sum_gain_ge`: the sums over the box.
5. `exchange_in_flat_norms`: THE ACTION FALLS by at least `c₀ / 2` times the squares of the flat
   curls of the weighted difference, up to small multiples of its squares and of the root of its
   fourth powers, and the walls of the box.

## The proof

With logistic parts the product of the two parts is the square of one slowly varying weight, so the
gain of the exchange, a sum of weighted squares of differences of plaquettes, is a sum of squares of
curls of the weighted difference. The errors of the exchange are the squares of the links times the
plaquettes near them. By the inequality of Cauchy and Schwarz they are the root of the fourth powers
of the weighted difference times the root of the energy of the two fields, and the fourth powers are
paid by the flat form of a framed step.

## The row

In the inequality between four values of the effective weight of a level this is the part of the
finer action. The curls are the first part of the flat form of a framed step (`flatForm`, set
1222tz); the other two are those of set 1222va.

## The constants at the values the hypotheses force

The slope `s` over the cell of the exchange is `8 l ε / L`, so `s ^ 2` times the squares of the
links is `64 l ^ 2 ε ^ 2` times their size over `L ^ 2`. The numbers `q₀`, `d₀` are the roots of the
energy and of the fourth powers of the reference, powers of the closeness of a clean pair. The wall
enters with `ξ`, below every power of the coupling.

## The controls

For two equal fields the weighted difference is zero and the walls are left. The forged claim leaves
out that the exponents of two arcs are at most one half long: near the length one the real part of
an arc has the slope of a root.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`cutPart`; `cutPart_mem`; `cutPart_off`; `cutPart_bounds`; `PositionBox`; `positionBox_mono`;
`slope_le_one`; `abs_partOf_near_le`; `partsData_of_position`; `norm_arcOf_sub_le`;
`norm_middle_le`; `norm_mul_sub_one_le`; `norm_star_sub_one`; `norm_four_sub_le`; `sideLinks`;
`sideSum`; `ArcsRound`; `quat_plaquette`; `norm_arcOf_sub_one_le`; `norm_plaquette_sub_le`;
`boxLinks`; `mem_boxLinks`; `weighted`; `nearTwo`; `nearFour`; `nearTwo_nonneg`; `nearFour_nonneg`;
`sqrt_nearFour_le`; `near_inner`; `partMass_near_le`; `norm_link_sub_le`; `weight_mul_linkFour_le`;
`weighted_site_error_le`; `curl_weighted_eq`; `gain_numbers`; `sq_curl_weighted_le`;
`sideLinks_injective`; `sum_sides_le`; `sum_site_error_le`; `sum_gain_ge`; `linkFour_mono`;
`squareSum_mono`; `sum_rim_le`; `siteErrors`; `exchange_in_flat_norms`.

## The domain of the statements

Tori in four dimensions, SU(2), every action with the exchange at two radii, among them the action
of every level in the class of set 1222tw, and every two clean fields that are arcs round one
reference on a box.
-/

set_option autoImplicit false

namespace Aperanton.TheExchangeOverAnActionInTheFlatNormsOfTheWeightedDifference4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
  (swapField)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D (within_mono)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (pt_rel)
open Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D (pt_mem_place)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D (Close)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D (nearLinks siteSize)
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
open Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D
open Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D (nearNumber
  nearNumber_ge sum_near_le sum_sqrt_mul_le site_error_le)
open Aperanton.TheExchangeOfPartsOverAnActionReadsTheirSlopeAtTheRadiusOfItsRows4D
open Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D (arcOf)
open Aperanton.TheLogisticPartsOfTwoPairsAreSlowAtTheScaleOfEveryCoarseSite4D

/-! ## Section 1. The cut logistic parts on a box are data for the exchange -/

section Data

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l lo hi : ℕ} {x₀ z y : Site4D N} {ψ : Site4D N → ℝ}
  {s ξ T₀ : ℝ} {U₁ U₂ : Link4D N → SU2Group}

/-- **THE CUT PARTS**: the logistic parts of a position on a box of heights, and zero off it. -/
noncomputable def cutPart (ψ : Site4D N → ℝ) (x₀ : Site4D N) (lo hi : ℕ) (z : Site4D N) : ℝ :=
  if z ∈ heightSet x₀ lo hi then partOf (ψ z) else 0

theorem cutPart_mem (h : z ∈ heightSet x₀ lo hi) : cutPart ψ x₀ lo hi z = partOf (ψ z) :=
  ite_eq_left h

theorem cutPart_off (h : z ∉ heightSet x₀ lo hi) : cutPart ψ x₀ lo hi z = 0 := ite_eq_right h

theorem cutPart_bounds (ψ : Site4D N → ℝ) (x₀ : Site4D N) (lo hi : ℕ) (z : Site4D N) :
    0 ≤ cutPart ψ x₀ lo hi z ∧ cutPart ψ x₀ lo hi z < 1 := by
  by_cases h : z ∈ heightSet x₀ lo hi
  · rw [cutPart_mem h]
    exact ⟨(partOf_pos _).le, partOf_lt_one _⟩
  · rw [cutPart_off h]
    exact ⟨le_rfl, zero_lt_one⟩

/-- **A POSITION ON A BOX OF HEIGHTS**: it varies by at most `s` between near sites, and near the
    walls of the box the first part is at most `ξ / 2`. -/
structure PositionBox (ψ : Site4D N → ℝ) (x₀ : Site4D N) (lo hi l : ℕ) (s ξ T₀ : ℝ) : Prop where
  /-- The room below the box. -/
  below : 4 * l + 1 ≤ lo
  /-- The room above the box. -/
  above : ∀ κ, hi + (4 * l + 1) ≤ N κ
  /-- The box is wide enough for its deep sites. -/
  wide : lo + (8 * l + 2) ≤ hi
  /-- The position varies slowly. -/
  slope : ∀ z y, Close l z y → |ψ y - ψ z| ≤ s
  /-- The slope is not negative. -/
  slope_nonneg : 0 ≤ s
  /-- The slope is small. -/
  slope_le : 144 * s ^ 2 ≤ T₀
  /-- The number of the sites is positive. -/
  pos : 0 < T₀
  /-- The number of the sites is at most one. -/
  le_one : T₀ ≤ 1
  /-- The part near the walls is positive. -/
  wall_pos : 0 < ξ
  /-- The part near the walls is small. -/
  wall_le : 4 * ξ ≤ T₀
  /-- The first part near the walls. -/
  wall : ∀ z ∈ heightSet x₀ lo hi, z ∉ heightSet x₀ (lo + (4 * l + 1)) (hi - (4 * l + 1)) →
    partOf (ψ z) ≤ ξ / 2

/-- A box for a radius is one for every shorter radius. -/
theorem positionBox_mono {l' : ℕ} (h : PositionBox ψ x₀ lo hi l s ξ T₀) (hl : l' ≤ l) :
    PositionBox ψ x₀ lo hi l' s ξ T₀ where
  below := by have := h.below; omega
  above κ := by have := h.above κ; omega
  wide := by have := h.wide; omega
  slope z y hy := h.slope z y fun κ ↦ within_mono (by omega) (hy κ)
  slope_nonneg := h.slope_nonneg
  slope_le := h.slope_le
  pos := h.pos
  le_one := h.le_one
  wall_pos := h.wall_pos
  wall_le := h.wall_le
  wall z hz hz' := h.wall z hz fun h1 ↦ hz' (heightSet_mono (by omega) (by omega) h1)

/-- The slope of a position on a box is at most one. -/
theorem slope_le_one (h : PositionBox ψ x₀ lo hi l s ξ T₀) : s ≤ 1 := by
  have h1 := h.slope_le
  have h2 := h.le_one
  refine le_of_sq_le_sq ?_ zero_le_one
  linarith only [h1, h2, sq_nonneg s]

/-- The parts at two near positions. -/
theorem abs_partOf_near_le {t r d : ℝ} (h : |t - r| ≤ d) (d1 : d ≤ 1) :
    |partOf t - partOf r| ≤ 2 * (partOf r * (1 - partOf r)) * (6 * d) := by
  have m0 := partMass_pos r
  have h1 := mul_le_mul_of_nonneg_right (abs_partOf_sub_mul_le (h.trans d1)) m0.le
  have h2 := partMass_mul r
  have h3 : partMass t ≤ 3 * partMass r := by
    refine (partMass_le t r).trans (mul_le_mul_of_nonneg_right ?_ m0.le)
    have a1 := Real.abs_exp_sub_one_le (x := |t - r|) (by rw [abs_abs]; exact h.trans d1)
    rw [abs_abs] at a1
    have a2 := (le_abs_self _).trans a1
    linarith only [a2, h, d1]
  have h4 : |partOf t - partOf r| ≤ 4 * |t - r| * partMass t * partMass r := by
    calc |partOf t - partOf r| = |partOf t - partOf r| *
          (partMass r * (Real.exp r + Real.exp (-r))) := by rw [h2, mul_one]
      _ = |partOf t - partOf r| * (Real.exp r + Real.exp (-r)) * partMass r := by ring
      _ ≤ _ := h1
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (abs_nonneg (t - r))) m0.le)
  have h6 := mul_le_mul_of_nonneg_right h (sq_nonneg (partMass r))
  rw [partOf_mul]
  linarith only [h4, h5, h6]

/-- **THE CUT LOGISTIC PARTS ARE DATA FOR THE EXCHANGE** of two fields whose links and plaquettes
    are near each other on the box. -/
theorem partsData_of_position (h : PositionBox ψ x₀ lo hi l s ξ T₀)
    (hq : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), 4 * squareSize l U₁ U₂ z ≤ T₀)
    (hβ : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), 4 * √(linkFour l U₁ U₂ z) ≤ T₀) :
    PartsData l (cutPart ψ x₀ lo hi) U₁ U₂ (heightSet x₀ (lo + 4 * l) (hi - 4 * l))
      (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (heightSet x₀ (lo - 2 * l) (hi + 2 * l))
      (siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀))
      (linkSize l ξ U₁ U₂)
      (siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2))
      (squareSize l U₁ U₂) T₀ := by
  have r0 : 0 < √T₀ := Real.sqrt_pos.mpr h.pos
  have r2 : √T₀ ^ 2 = T₀ := Real.sq_sqrt h.pos.le
  have r1 : T₀ ≤ √T₀ := Real.le_sqrt_of_sq_le (by
    have h1 := mul_le_mul_of_nonneg_left h.le_one h.pos.le
    linarith only [h1])
  have b1 := h.below
  have b2 := h.wide
  have sup : ∀ z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l), ∀ y, Close l z y →
      y ∈ heightSet x₀ lo hi := by
    intro z hz y hy
    have h1 := close_heightSet hz hy (by omega) fun κ ↦ by
      have := h.above κ
      omega
    exact heightSet_mono (by omega) (by omega) h1
  have rim : ∀ z, z ∉ heightSet x₀ (lo + 2 * l) (hi - 2 * l) → ∀ y, Close l z y →
      cutPart ψ x₀ lo hi y ≤ ξ / 2 := by
    intro z hz y hy
    by_cases h1 : y ∈ heightSet x₀ lo hi
    · rw [cutPart_mem h1]
      refine h.wall y h1 fun h2 ↦ hz ?_
      have h3 := close_heightSet h2 (close_symm hy) (by omega) fun κ ↦ by
        have := h.above κ
        omega
      exact heightSet_mono (by omega) (by omega) h3
    · rw [cutPart_off h1]
      exact div_nonneg h.wall_pos.le zero_le_two
  refine
    { low := fun z ↦ (cutPart_bounds ψ x₀ lo hi z).1
      high := fun z ↦ (cutPart_bounds ψ x₀ lo hi z).2.le
      deep := fun z hz y hy ↦ ?_
      inner := fun z hz ↦ heightSet_mono (by omega) (by omega) hz
      pos := fun z hz ↦ ?_
      lt_one := fun z _ ↦ (cutPart_bounds ψ x₀ lo hi z).2
      weight := fun z hz ↦ ite_eq_left hz
      slow := fun z hz y hy ↦ ?_
      rim_pos := fun z _ hz' ↦ ?_
      rim_le := fun z _ hz' ↦ ?_
      rim := fun z _ hz' y hy ↦ ?_
      off := fun z hz y hy ↦ ?_
      links := fun z _ k hk ↦ link_le_linkSize h.wall_pos.le hk
      one := fun z _ P' hP' ↦ (square_le_squareSize hP').1
      two := fun z _ P' hP' ↦ (square_le_squareSize hP').2
      dist := fun z _ ↦ linkSize_pos h.wall_pos
      slope := fun z _ ↦ ?_
      size := fun z _ ↦ Real.sqrt_nonneg _
      small := fun z hz ↦ ?_ }
  · have h1 := close_heightSet hz hy (by omega) fun κ ↦ by
      have := h.above κ
      omega
    exact heightSet_mono (by omega) (by omega) h1
  · rw [cutPart_mem (sup z hz z (close_self l z))]
    exact partOf_pos _
  · have e1 : siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀) z =
        2 * (cutPart ψ x₀ lo hi z * (1 - cutPart ψ x₀ lo hi z)) := ite_eq_left hz
    have e2 : siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2) z = 6 * s :=
      ite_eq_left hz
    rw [e1, e2, cutPart_mem (sup z hz z (close_self l z)), cutPart_mem (sup z hz y hy)]
    exact abs_partOf_near_le (h.slope z y hy) (slope_le_one h)
  · have e1 : siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    rw [e1]
    exact div_pos h.wall_pos r0
  · have e1 : siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    rw [e1, div_le_one₀ r0]
    linarith only [h.wall_le, r1, h.wall_pos]
  · have e1 : siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    have e2 : siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2) z = √T₀ / 2 :=
      ite_eq_right hz'
    have e3 : ξ / √T₀ * (√T₀ / 2) = ξ / 2 := by
      rw [div_mul_div_comm, mul_comm ξ, mul_div_mul_left _ _ r0.ne']
    rw [e1, e2, e3]
    exact rim z hz' y hy
  · by_contra h1
    have h2 : y ∈ heightSet x₀ lo hi := by
      by_contra h3
      exact h1 (cutPart_off h3)
    exact hz (close_heightSet h2 (close_symm hy) (by omega) fun κ ↦ by
      have := h.above κ
      omega)
  · unfold siteSlope
    split_ifs
    · exact mul_nonneg (by norm_num) h.slope_nonneg
    · exact div_nonneg r0.le zero_le_two
  · have h1 := hq z hz
    have h2 := hβ z hz
    have h3 := sq_linkSize (l := l) (U₁ := U₁) (U₂ := U₂) (z := z) h.wall_pos.le
    have h4 : siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2) z ^ 2 ≤
        T₀ / 4 := by
      unfold siteSlope
      split_ifs
      · linarith only [h.slope_le]
      · rw [div_pow, r2]
        norm_num
    unfold siteSize
    rw [h3]
    linarith only [h1, h2, h4, h.wall_le]

end Data

/-! ## Section 2. The difference of a plaquette of two fields round a reference -/

section Loops

/-- **THE DIFFERENCE OF TWO ARCS** is the difference of their exponents up to a small multiple. -/
theorem norm_arcOf_sub_le {x y : ℍ} {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) (hb : b ≤ 1 / 2) :
    ‖arcOf x - arcOf y - (x - y)‖ ≤ 2 * b * ‖x - y‖ := by
  have b0 : 0 ≤ b := (norm_nonneg x).trans hx
  have sq : ∀ z : ℍ, ‖z‖ ≤ b → 1 / 4 ≤ 1 - ‖z‖ ^ 2 := fun z hz ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg z) (hz.trans hb) 2
    norm_num at h1
    linarith only [h1]
  have root : ∀ z : ℍ, ‖z‖ ≤ b → 1 / 2 ≤ √(1 - ‖z‖ ^ 2) := fun z hz ↦
    Real.le_sqrt_of_sq_le (by
      have h1 := sq z hz
      norm_num
      linarith only [h1])
  have e1 : arcOf x - arcOf y - (x - y) =
      ((√(1 - ‖x‖ ^ 2) - √(1 - ‖y‖ ^ 2) : ℝ) : ℍ) := by
    unfold arcOf
    rw [Quaternion.coe_sub]
    abel
  rw [e1, Quaternion.norm_coe, Real.norm_eq_abs]
  have p1 := Real.sq_sqrt (by linarith only [sq x hx] : (0 : ℝ) ≤ 1 - ‖x‖ ^ 2)
  have p2 := Real.sq_sqrt (by linarith only [sq y hy] : (0 : ℝ) ≤ 1 - ‖y‖ ^ 2)
  have r1 := root x hx
  have r2 := root y hy
  generalize √(1 - ‖x‖ ^ 2) = u at p1 r1 ⊢
  generalize √(1 - ‖y‖ ^ 2) = v at p2 r2 ⊢
  have h1 : |u - v| * (u + v) = |‖y‖ ^ 2 - ‖x‖ ^ 2| := by
    have a1 : (u - v) * (u + v) = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by linarith only [p1, p2]
    rw [← a1, abs_mul, abs_of_pos (by linarith only [r1, r2] : 0 < u + v)]
  have h2 : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * b * ‖x - y‖ := by
    have a1 : ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ + ‖x‖) * (‖y‖ - ‖x‖) := by ring
    rw [a1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
    have a2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le x y
    exact mul_le_mul (by linarith only [hx, hy]) a2 (abs_nonneg _) (by linarith only [b0])
  have h3 := mul_le_mul_of_nonneg_left (by linarith only [r1, r2] : 1 ≤ u + v) (abs_nonneg (u - v))
  rw [mul_one, h1] at h3
  exact h3.trans h2

/-- One factor of a product of unit quaternions is changed. -/
theorem norm_middle_le {A B l r a : ℍ} {t f : ℝ} (hr : ‖r‖ = 1) (h1 : ‖l - 1‖ + ‖r - 1‖ ≤ t)
    (hf : ‖A - B - a‖ ≤ f * ‖a‖) (f1 : f ≤ 1) :
    ‖l * (A - B) * r - a‖ ≤ (2 * t + f) * ‖a‖ := by
  have a0 := norm_nonneg a
  have h2 : ‖A - B‖ ≤ 2 * ‖a‖ := by
    have b1 : A - B = (A - B - a) + a := (sub_add_cancel _ _).symm
    rw [b1]
    have b2 := mul_le_mul_of_nonneg_right f1 a0
    refine (norm_add_le _ _).trans ?_
    linarith only [hf, b2]
  have h3 : l * (A - B) * r - a = (l - 1) * (A - B) * r + (A - B) * (r - 1) + (A - B - a) := by
    noncomm_ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖(l - 1) * (A - B) * r + (A - B) * (r - 1)‖ ≤ (‖l - 1‖ + ‖r - 1‖) * ‖A - B‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hr, mul_one]
    linarith only
  have h5 := mul_le_mul h1 h2 (norm_nonneg _)
    ((add_nonneg (norm_nonneg (l - 1)) (norm_nonneg (r - 1))).trans h1)
  linarith only [h4, h5, hf]

/-- The distance of a product of two unit quaternions from one. -/
theorem norm_mul_sub_one_le {p q : ℍ} (hq : ‖q‖ = 1) : ‖p * q - 1‖ ≤ ‖p - 1‖ + ‖q - 1‖ := by
  have h1 : p * q - 1 = (p - 1) * q + (q - 1) := by noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hq, mul_one]

theorem norm_star_sub_one (q : ℍ) : ‖star q - 1‖ = ‖q - 1‖ := by
  rw [← Quaternion.norm_star (q - 1), star_sub, star_one]

/-- **THE DIFFERENCE OF TWO PLAQUETTES OF UNIT QUATERNIONS NEAR ONE** is the sum of the differences
    of their sides, up to their distance from one. -/
theorem norm_four_sub_le {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ a₁ a₂ a₃ a₄ : ℍ} {t f : ℝ} (f1 : f ≤ 1)
    (hA : ‖A₂‖ = 1 ∧ ‖A₃‖ = 1 ∧ ‖A₄‖ = 1) (hB : ‖B₂‖ = 1 ∧ ‖B₃‖ = 1) (h₃ : star a₃ = -a₃)
    (h₄ : star a₄ = -a₄) (tA : ‖A₂ - 1‖ + ‖A₃ - 1‖ + ‖A₄ - 1‖ ≤ t)
    (tB : ‖B₁ - 1‖ + ‖B₂ - 1‖ + ‖B₃ - 1‖ ≤ t) (e₁ : ‖A₁ - B₁ - a₁‖ ≤ f * ‖a₁‖)
    (e₂ : ‖A₂ - B₂ - a₂‖ ≤ f * ‖a₂‖) (e₃ : ‖A₃ - B₃ - a₃‖ ≤ f * ‖a₃‖)
    (e₄ : ‖A₄ - B₄ - a₄‖ ≤ f * ‖a₄‖) :
    ‖A₁ * A₂ * star A₃ * star A₄ - B₁ * B₂ * star B₃ * star B₄ - (a₁ + a₂ - a₃ - a₄)‖ ≤
      (4 * t + f) * (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖) := by
  obtain ⟨u2, u3, u4⟩ := hA
  obtain ⟨v2, v3⟩ := hB
  have s3 : ‖star A₃‖ = 1 := by rw [Quaternion.norm_star, u3]
  have s4 : ‖star A₄‖ = 1 := by rw [Quaternion.norm_star, u4]
  have w3 : ‖star B₃‖ = 1 := by rw [Quaternion.norm_star, v3]
  have key : ∀ {A B l r a : ℍ}, ‖r‖ = 1 → ‖l - 1‖ + ‖r - 1‖ ≤ 2 * t → ‖A - B - a‖ ≤ f * ‖a‖ →
      ‖l * (A - B) * r - a‖ ≤ (4 * t + f) * ‖a‖ := fun hr h1 hf ↦ by
    have b1 := norm_middle_le hr h1 hf f1
    linarith only [b1]
  have n2 := norm_nonneg (A₂ - 1)
  have n3 := norm_nonneg (A₃ - 1)
  have n4 := norm_nonneg (A₄ - 1)
  have m1 := norm_nonneg (B₁ - 1)
  have m2 := norm_nonneg (B₂ - 1)
  have m3 := norm_nonneg (B₃ - 1)
  have one0 : ‖(1 : ℍ) - 1‖ = 0 := by rw [sub_self, norm_zero]
  have t1 : ‖(1 : ℍ) * (A₁ - B₁) * (A₂ * star A₃ * star A₄) - a₁‖ ≤ (4 * t + f) * ‖a₁‖ := by
    refine key (by rw [norm_mul, norm_mul, u2, s3, s4, one_mul, one_mul]) ?_ e₁
    have b1 := norm_mul_sub_one_le (p := A₂ * star A₃) s4
    have b2 := norm_mul_sub_one_le (p := A₂) s3
    rw [norm_star_sub_one] at b1 b2
    rw [one0]
    linarith only [b1, b2, tA, n2, n3, n4]
  have t2 : ‖B₁ * (A₂ - B₂) * (star A₃ * star A₄) - a₂‖ ≤ (4 * t + f) * ‖a₂‖ := by
    refine key (by rw [norm_mul, s3, s4, one_mul]) ?_ e₂
    have b1 := norm_mul_sub_one_le (p := star A₃) s4
    rw [norm_star_sub_one, norm_star_sub_one] at b1
    linarith only [b1, tA, tB, n2, m2, m3]
  have t3 : ‖B₁ * B₂ * (star A₃ - star B₃) * star A₄ - -a₃‖ ≤ (4 * t + f) * ‖-a₃‖ := by
    refine key s4 ?_ ?_
    · have b1 := norm_mul_sub_one_le (p := B₁) v2
      rw [norm_star_sub_one]
      linarith only [b1, tA, tB, n2, n3, m3]
    · rw [← h₃, ← star_sub, ← star_sub, Quaternion.norm_star, Quaternion.norm_star]
      exact e₃
  have t4 : ‖B₁ * B₂ * star B₃ * (star A₄ - star B₄) * 1 - -a₄‖ ≤ (4 * t + f) * ‖-a₄‖ := by
    refine key norm_one ?_ ?_
    · have b1 := norm_mul_sub_one_le (p := B₁ * B₂) w3
      have b2 := norm_mul_sub_one_le (p := B₁) v2
      rw [norm_star_sub_one] at b1
      rw [one0]
      linarith only [b1, b2, tB, m1, m2, m3]
    · rw [← h₄, ← star_sub, ← star_sub, Quaternion.norm_star, Quaternion.norm_star]
      exact e₄
  rw [norm_neg] at t3 t4
  have tele : A₁ * A₂ * star A₃ * star A₄ - B₁ * B₂ * star B₃ * star B₄ - (a₁ + a₂ - a₃ - a₄) =
      ((1 : ℍ) * (A₁ - B₁) * (A₂ * star A₃ * star A₄) - a₁) +
        (B₁ * (A₂ - B₂) * (star A₃ * star A₄) - a₂) +
          ((B₁ * B₂ * (star A₃ - star B₃) * star A₄ - -a₃) +
            (B₁ * B₂ * star B₃ * (star A₄ - star B₄) * 1 - -a₄)) := by noncomm_ring
  rw [tele]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith only [t1, t2, t3, t4]

variable {N : Fin 4 → ℕ} {P U₁ U₂ : Link4D N → SU2Group} {w₁ w₂ : Link4D N → ℍ} {b : ℝ}

/-- The four links of a plaquette. -/
def sideLinks (p : Plaquette4D N) : Fin 4 → Link4D N :=
  ![(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)]

/-- The sum of a function over the four links of a plaquette. -/
def sideSum (f : Link4D N → ℝ) (p : Plaquette4D N) : ℝ := ∑ i, f (sideLinks p i)

/-- **THE LINKS OF A FIELD AS ARCS ROUND A REFERENCE** on a set of links: the exponents are
    imaginary and at most `b` long. -/
structure ArcsRound (P U : Link4D N → SU2Group) (w : Link4D N → ℍ) (b : ℝ) (A : Set (Link4D N)) :
    Prop where
  /-- The link is the arc of its exponent times the link of the reference. -/
  eq : ∀ k ∈ A, quat (U k) = arcOf (w k) * quat (P k)
  /-- The exponent is imaginary. -/
  re : ∀ k ∈ A, (w k).re = 0
  /-- The size of the exponent. -/
  le : ∀ k ∈ A, ‖w k‖ ≤ b

/-- The plaquette as a product of quaternions. -/
theorem quat_plaquette (U : Link4D N → SU2Group) (p : Plaquette4D N) :
    quat (plaquetteHolonomy4D U p) = quat (U (sideLinks p 0)) * quat (U (sideLinks p 1)) *
      star (quat (U (sideLinks p 2))) * star (quat (U (sideLinks p 3))) := by
  change quat (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
    (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹) = _
  rw [quat_mul, quat_mul, quat_mul, quat_inv_star, quat_inv_star]
  rfl

/-- The distance of an arc from one. -/
theorem norm_arcOf_sub_one_le {x : ℍ} (hx : ‖x‖ ≤ b) (hb : b ≤ 1 / 2) : ‖arcOf x - 1‖ ≤ 2 * b := by
  have b0 : 0 ≤ b := (norm_nonneg x).trans hx
  have h1 := norm_arcOf_sub_le (y := 0) hx (by rw [norm_zero]; exact b0) hb
  have h2 : arcOf (0 : ℍ) = 1 := by
    unfold arcOf
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, Quaternion.coe_one, add_zero]
  rw [h2, sub_zero] at h1
  have h3 : ‖arcOf x - 1‖ ≤ ‖arcOf x - 1 - x‖ + ‖x‖ := by
    have a1 : arcOf x - 1 = (arcOf x - 1 - x) + x := (sub_add_cancel _ _).symm
    rw [a1]
    exact (norm_add_le _ _).trans (by rw [← a1])
  have h4 := mul_le_mul hx hx (norm_nonneg x) b0
  have h5 := mul_le_mul_of_nonneg_left hb b0
  have h6 : 2 * b * ‖x‖ ≤ b := by
    have a1 := mul_le_mul_of_nonneg_left hx (by linarith only [b0] : 0 ≤ 2 * b)
    linarith only [a1, h5]
  linarith only [h1, h3, h6, hx]

/-- **THE DIFFERENCE OF A PLAQUETTE OF TWO FIELDS ROUND A REFERENCE** is the flat curl of the
    difference of their exponents, up to the distance of the reference from one and the size of
    the exponents. -/
theorem norm_plaquette_sub_le {A : Set (Link4D N)} (h₁ : ArcsRound P U₁ w₁ b A)
    (h₂ : ArcsRound P U₂ w₂ b A) (hb : 16 * b ≤ 1) {p : Plaquette4D N}
    (hp : ∀ i, sideLinks p i ∈ A) (hP : ∀ i, ‖quat (P (sideLinks p i)) - 1‖ ≤ 1 / 8) :
    ‖dev (plaquetteHolonomy4D U₁ p) - dev (plaquetteHolonomy4D U₂ p) -
        linPlaqCurl (fun k ↦ w₁ k - w₂ k) p‖ ≤
      (40 * b + 5 * sideSum (fun k ↦ ‖quat (P k) - 1‖) p) *
        sideSum (fun k ↦ ‖w₁ k - w₂ k‖) p := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans (h₁.le _ (hp 0))
  have hb2 : b ≤ 1 / 2 := by linarith only [hb]
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℝ, ∀ i, d i = ‖quat (P (sideLinks p i)) - 1‖ := ⟨_, fun _ ↦ rfl⟩
  have d0 : ∀ i, 0 ≤ d i := fun i ↦ by rw [hd]; exact norm_nonneg _
  have dS : sideSum (fun k ↦ ‖quat (P k) - 1‖) p = d 0 + d 1 + d 2 + d 3 := by
    unfold sideSum
    rw [Fin.sum_univ_four, hd, hd, hd, hd]
  have near : ∀ {U : Link4D N → SU2Group} {w : Link4D N → ℍ}, ArcsRound P U w b A → ∀ i,
      ‖quat (U (sideLinks p i)) - 1‖ ≤ 2 * b + d i := fun h i ↦ by
    rw [h.eq _ (hp i), hd]
    exact (norm_mul_sub_one_le (norm_quat _)).trans
      (add_le_add (norm_arcOf_sub_one_le (h.le _ (hp i)) hb2) le_rfl)
  have diff : ∀ i, ‖quat (U₁ (sideLinks p i)) - quat (U₂ (sideLinks p i)) -
      (w₁ (sideLinks p i) - w₂ (sideLinks p i))‖ ≤
        (2 * b + (d 0 + d 1 + d 2 + d 3)) * ‖w₁ (sideLinks p i) - w₂ (sideLinks p i)‖ := fun i ↦ by
    obtain ⟨x, hx⟩ : ∃ x, x = w₁ (sideLinks p i) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = w₂ (sideLinks p i) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = quat (P (sideLinks p i)) := ⟨_, rfl⟩
    have c1 : d i ≤ d 0 + d 1 + d 2 + d 3 := by
      have a1 := d0 0
      have a2 := d0 1
      have a3 := d0 2
      have a4 := d0 3
      fin_cases i
      · change d 0 ≤ _
        linarith only [a2, a3, a4]
      · change d 1 ≤ _
        linarith only [a1, a3, a4]
      · change d 2 ≤ _
        linarith only [a1, a2, a4]
      · change d 3 ≤ _
        linarith only [a1, a2, a3]
    have c2 := norm_arcOf_sub_le (h₁.le _ (hp i)) (h₂.le _ (hp i)) hb2
    have c3 := hd i
    have nq : ‖q‖ = 1 := by rw [hq]; exact norm_quat _
    rw [h₁.eq _ (hp i), h₂.eq _ (hp i), ← hx, ← hy, ← hq]
    rw [← hx, ← hy] at c2
    rw [← hq] at c3
    have c4 : arcOf x * q - arcOf y * q - (x - y) =
        (arcOf x - arcOf y - (x - y)) * q + (x - y) * (q - 1) := by noncomm_ring
    rw [c4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nq, mul_one, ← c3]
    have c5 := mul_le_mul_of_nonneg_right c1 (norm_nonneg (x - y))
    linarith only [c2, c5]
  have skew : ∀ i, star (w₁ (sideLinks p i) - w₂ (sideLinks p i)) =
      -(w₁ (sideLinks p i) - w₂ (sideLinks p i)) := fun i ↦
    Quaternion.star_eq_neg.mpr (by
      rw [Quaternion.re_sub, h₁.re _ (hp i), h₂.re _ (hp i), sub_zero])
  have dle : ∀ i, d i ≤ 1 / 8 := fun i ↦ by rw [hd]; exact hP i
  have f1 : 2 * b + (d 0 + d 1 + d 2 + d 3) ≤ 1 := by
    linarith only [hb, dle 0, dle 1, dle 2, dle 3]
  have main := norm_four_sub_le (A₁ := quat (U₁ (sideLinks p 0))) (B₄ := quat (U₂ (sideLinks p 3)))
    (t := 6 * b + (d 0 + d 1 + d 2 + d 3)) f1 ⟨norm_quat _, norm_quat _, norm_quat _⟩
    ⟨norm_quat _, norm_quat _⟩ (skew 2) (skew 3)
    (by linarith only [near h₁ 1, near h₁ 2, near h₁ 3, d0 0])
    (by linarith only [near h₂ 0, near h₂ 1, near h₂ 2, d0 3]) (diff 0) (diff 1) (diff 2) (diff 3)
  have e1 : dev (plaquetteHolonomy4D U₁ p) - dev (plaquetteHolonomy4D U₂ p) -
      linPlaqCurl (fun k ↦ w₁ k - w₂ k) p =
        quat (plaquetteHolonomy4D U₁ p) - quat (plaquetteHolonomy4D U₂ p) -
          (w₁ (sideLinks p 0) - w₂ (sideLinks p 0) + (w₁ (sideLinks p 1) - w₂ (sideLinks p 1)) -
            (w₁ (sideLinks p 2) - w₂ (sideLinks p 2)) -
              (w₁ (sideLinks p 3) - w₂ (sideLinks p 3))) := by
    change quat (plaquetteHolonomy4D U₁ p) - 1 - (quat (plaquetteHolonomy4D U₂ p) - 1) - _ = _
    rw [sub_sub_sub_cancel_right]
    rfl
  have e2 : sideSum (fun k ↦ ‖w₁ k - w₂ k‖) p = ‖w₁ (sideLinks p 0) - w₂ (sideLinks p 0)‖ +
      ‖w₁ (sideLinks p 1) - w₂ (sideLinks p 1)‖ + ‖w₁ (sideLinks p 2) - w₂ (sideLinks p 2)‖ +
        ‖w₁ (sideLinks p 3) - w₂ (sideLinks p 3)‖ := by
    unfold sideSum
    rw [Fin.sum_univ_four]
  rw [e1, quat_plaquette, quat_plaquette, dS, e2]
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith only [b0]

end Loops

/-! ## Section 3. The errors and the gain at one site -/

section Site

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l lo hi : ℕ} {x₀ z : Site4D N} {ψ : Site4D N → ℝ}
  {s ξ T₀ β₀ b : ℝ} {P U₁ U₂ : Link4D N → SU2Group} {w₁ w₂ : Link4D N → ℍ}

/-- The links that start in a box of heights. -/
def boxLinks (x₀ : Site4D N) (lo hi : ℕ) : Finset (Link4D N) :=
  univ.filter fun k ↦ k.1 ∈ heightSet x₀ lo hi

theorem mem_boxLinks {k : Link4D N} : k ∈ boxLinks x₀ lo hi ↔ k.1 ∈ heightSet x₀ lo hi := by
  unfold boxLinks
  exact mem_filter.trans (and_iff_right (mem_univ k))

/-- **THE WEIGHTED DIFFERENCE** of the exponents of two fields: the weight of the parts is read at
    the first site of a link. -/
noncomputable def weighted (ψ : Site4D N → ℝ) (w₁ w₂ : Link4D N → ℍ) : Link4D N → ℍ :=
  fun k ↦ partMass (ψ k.1) • (w₁ k - w₂ k)

/-- The squares of a field near a site. -/
def nearTwo (l : ℕ) (u : Link4D N → ℍ) (z : Site4D N) : ℝ := ∑ k ∈ closeLinks l z, ‖u k‖ ^ 2

/-- The fourth powers of a field near a site. -/
def nearFour (l : ℕ) (u : Link4D N → ℍ) (z : Site4D N) : ℝ := ∑ k ∈ closeLinks l z, ‖u k‖ ^ 4

theorem nearTwo_nonneg (l : ℕ) (u : Link4D N → ℍ) (z : Site4D N) : 0 ≤ nearTwo l u z :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem nearFour_nonneg (l : ℕ) (u : Link4D N → ℍ) (z : Site4D N) : 0 ≤ nearFour l u z :=
  sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4

/-- The root of the fourth powers is at most the squares. -/
theorem sqrt_nearFour_le (l : ℕ) (u : Link4D N → ℍ) (z : Site4D N) :
    √(nearFour l u z) ≤ nearTwo l u z := by
  refine Real.sqrt_le_iff.mpr ⟨nearTwo_nonneg l u z, ?_⟩
  have h1 := sum_sq_le_sq_sum_of_nonneg (s := closeLinks l z) (f := fun k ↦ ‖u k‖ ^ 2)
    fun _ _ ↦ sq_nonneg _
  refine (le_of_eq (sum_congr rfl fun k _ ↦ ?_)).trans h1
  rw [← pow_mul]

/-- The sites near an inner site lie in the box. -/
theorem near_inner (h : PositionBox ψ x₀ lo hi l s ξ T₀) {z y : Site4D N}
    (hz : z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (hy : Close l z y) :
    y ∈ heightSet x₀ lo hi := by
  have b1 := h.below
  have b2 := h.wide
  have h1 := close_heightSet hz hy (by omega) fun κ ↦ by
    have := h.above κ
    omega
  exact heightSet_mono (by omega) (by omega) h1

/-- The weight at a site against the weight at a near one. -/
theorem partMass_near_le (h : PositionBox ψ x₀ lo hi l s ξ T₀) {z y : Site4D N}
    (hy : Close l z y) : partMass (ψ z) ≤ 3 * partMass (ψ y) := by
  have s1 := slope_le_one h
  have h1 := h.slope z y hy
  rw [abs_sub_comm] at h1
  refine (partMass_le (ψ z) (ψ y)).trans (mul_le_mul_of_nonneg_right ?_ (partMass_pos _).le)
  have a1 := Real.abs_exp_sub_one_le (x := |ψ z - ψ y|) (by rw [abs_abs]; exact h1.trans s1)
  rw [abs_abs] at a1
  have a2 := (le_abs_self _).trans a1
  linarith only [a2, h1, s1]

omit [∀ μ, NeZero (N μ)] in
/-- The difference of the links of two fields round a reference. -/
theorem norm_link_sub_le {A : Set (Link4D N)} (h₁ : ArcsRound P U₁ w₁ b A)
    (h₂ : ArcsRound P U₂ w₂ b A) (hb : b ≤ 1 / 2) {k : Link4D N} (hk : k ∈ A) :
    ‖quat (U₁ k) - quat (U₂ k)‖ ≤ 2 * ‖w₁ k - w₂ k‖ := by
  have h1 := norm_arcOf_sub_le (h₁.le k hk) (h₂.le k hk) hb
  rw [h₁.eq k hk, h₂.eq k hk, ← sub_mul, norm_mul, norm_quat, mul_one]
  have h2 : arcOf (w₁ k) - arcOf (w₂ k) =
      (arcOf (w₁ k) - arcOf (w₂ k) - (w₁ k - w₂ k)) + (w₁ k - w₂ k) := (sub_add_cancel _ _).symm
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have h3 := mul_le_mul_of_nonneg_right (by linarith only [hb] : 2 * b ≤ 1)
    (norm_nonneg (w₁ k - w₂ k))
  linarith only [h1, h3]

/-- The fourth powers of the differences of the links near an inner site, with the weight of the
    site. -/
theorem weight_mul_linkFour_le (h : PositionBox ψ x₀ lo hi l s ξ T₀)
    (h₁ : ArcsRound P U₁ w₁ b ↑(boxLinks x₀ lo hi)) (h₂ : ArcsRound P U₂ w₂ b ↑(boxLinks x₀ lo hi))
    (hb : b ≤ 1 / 2) (hz : z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l)) :
    partMass (ψ z) ^ 2 * √(linkFour l U₁ U₂ z) ≤ 36 * √(nearFour l (weighted ψ w₁ w₂) z) := by
  have m0 := (partMass_pos (ψ z)).le
  have key : partMass (ψ z) ^ 4 * linkFour l U₁ U₂ z ≤
      36 ^ 2 * nearFour l (weighted ψ w₁ w₂) z := by
    unfold linkFour nearFour
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have a1 := (mem_closeLinks.mp hk).1
    have a2 := partMass_near_le h a1
    have a3 := norm_link_sub_le h₁ h₂ hb (mem_coe.mpr (mem_boxLinks.mpr (near_inner h hz a1)))
    have a4 := mul_le_mul a2 a3 (norm_nonneg _)
      (mul_nonneg (by norm_num) (partMass_pos (ψ k.1)).le)
    have a5 := pow_le_pow_left₀ (mul_nonneg m0 (norm_nonneg _)) a4 4
    have a6 : ‖weighted ψ w₁ w₂ k‖ = partMass (ψ k.1) * ‖w₁ k - w₂ k‖ := by
      unfold weighted
      rw [norm_smul, Real.norm_of_nonneg (partMass_pos _).le]
    rw [a6]
    refine (le_of_eq (mul_pow _ _ _).symm).trans (a5.trans (le_of_eq ?_))
    ring
  have h1 := Real.sqrt_le_sqrt key
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)] at h1
  have h2 : √(partMass (ψ z) ^ 4) = partMass (ψ z) ^ 2 := by
    rw [show partMass (ψ z) ^ 4 = (partMass (ψ z) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rwa [h2] at h1

/-- **THE ERROR OF THE EXCHANGE AT AN INNER SITE** by the weighted difference near it. -/
theorem weighted_site_error_le (h : PositionBox ψ x₀ lo hi l s ξ T₀)
    (h₁ : ArcsRound P U₁ w₁ b ↑(boxLinks x₀ lo hi)) (h₂ : ArcsRound P U₂ w₂ b ↑(boxLinks x₀ lo hi))
    (hb : b ≤ 1 / 2) (hz : z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l))
    (hq : 4 * squareSize l U₁ U₂ z ≤ T₀) (hβ : √(linkFour l U₁ U₂ z) ≤ β₀) (β1 : 4 * β₀ ≤ T₀) :
    partWeight (cutPart ψ x₀ lo hi) z * (linkSize l ξ U₁ U₂ z ^ 2 *
        siteSize (squareSize l U₁ U₂ z) (linkSize l ξ U₁ U₂ z)
          (siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2) z)) ≤
      36 * (√(nearFour l (weighted ψ w₁ w₂) z) * √(squareSum l U₁ U₂ z)) +
        36 * (β₀ + 36 * s ^ 2) * nearTwo l (weighted ψ w₁ w₂) z + 5 * ξ := by
  have T1 := h.le_one
  have ξ0 := h.wall_pos.le
  have e1 : partWeight (cutPart ψ x₀ lo hi) z = partMass (ψ z) ^ 2 := by
    unfold partWeight
    rw [cutPart_mem (near_inner h hz (close_self l z)), partOf_mul]
  have e2 : siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2) z = 6 * s :=
    ite_eq_left hz
  have e3 := sq_linkSize (l := l) (U₁ := U₁) (U₂ := U₂) (z := z) ξ0
  have F0 := linkFour_nonneg l U₁ U₂ z
  have m2 : partMass (ψ z) ^ 2 ≤ 1 := pow_le_one₀ (partMass_pos _).le (partMass_le_one _)
  have m0 := sq_nonneg (partMass (ψ z))
  have a1 := site_error_le (F := linkFour l U₁ U₂ z) (S := squareSum l U₁ U₂ z) (ξ := ξ)
    (v := (6 * s) ^ 2) ξ0 (by linarith only [hβ, β1, T1, h.pos])
    (by
      have b1 : √(squareSum l U₁ U₂ z) = squareSize l U₁ U₂ z := rfl
      rw [b1]
      linarith only [hq, T1, h.pos])
    (by linarith only [h.wall_le, T1]) (by linarith only [h.slope_le, T1, sq_nonneg s]) F0
  have a2 := mul_le_mul_of_nonneg_left a1 m0
  have a3 := weight_mul_linkFour_le h h₁ h₂ hb hz
  have a4 := sqrt_nearFour_le l (weighted ψ w₁ w₂) z
  have a5 := mul_le_mul_of_nonneg_right a3 (Real.sqrt_nonneg (squareSum l U₁ U₂ z))
  have a6 : partMass (ψ z) ^ 2 * linkFour l U₁ U₂ z ≤
      β₀ * (36 * nearTwo l (weighted ψ w₁ w₂) z) := by
    have b1 : linkFour l U₁ U₂ z = √(linkFour l U₁ U₂ z) * √(linkFour l U₁ U₂ z) :=
      (Real.mul_self_sqrt F0).symm
    have b2 := mul_le_mul (a3.trans (mul_le_mul_of_nonneg_left a4 (by norm_num))) hβ
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (nearTwo_nonneg l _ z))
    calc partMass (ψ z) ^ 2 * linkFour l U₁ U₂ z =
          partMass (ψ z) ^ 2 * √(linkFour l U₁ U₂ z) * √(linkFour l U₁ U₂ z) := by
            rw [mul_assoc, ← b1]
      _ ≤ _ := b2
      _ = _ := by ring
  have a7 := mul_le_mul_of_nonneg_left (a3.trans (mul_le_mul_of_nonneg_left a4 (by norm_num)))
    (sq_nonneg (6 * s))
  have a8 := mul_le_mul_of_nonneg_right m2 ξ0
  unfold siteSize
  rw [e1, e2, e3]
  have e4 : squareSize l U₁ U₂ z = √(squareSum l U₁ U₂ z) := rfl
  rw [e4]
  linarith only [a2, a5, a6, a7, a8]

omit [∀ μ, NeZero (N μ)] in
/-- The curl of the weighted difference. -/
theorem curl_weighted_eq (ψ : Site4D N → ℝ) (w₁ w₂ : Link4D N → ℍ) (p : Plaquette4D N) :
    linPlaqCurl (weighted ψ w₁ w₂) p =
      partMass (ψ p.1) • linPlaqCurl (fun k ↦ w₁ k - w₂ k) p +
        ((partMass (ψ (shiftSite4D p.1 p.2.1.1)) - partMass (ψ p.1)) •
            (w₁ (sideLinks p 1) - w₂ (sideLinks p 1)) -
          (partMass (ψ (shiftSite4D p.1 p.2.1.2)) - partMass (ψ p.1)) •
            (w₁ (sideLinks p 2) - w₂ (sideLinks p 2))) := by
  change partMass (ψ p.1) • (w₁ (sideLinks p 0) - w₂ (sideLinks p 0)) +
    partMass (ψ (shiftSite4D p.1 p.2.1.1)) • (w₁ (sideLinks p 1) - w₂ (sideLinks p 1)) -
      partMass (ψ (shiftSite4D p.1 p.2.1.2)) • (w₁ (sideLinks p 2) - w₂ (sideLinks p 2)) -
        partMass (ψ p.1) • (w₁ (sideLinks p 3) - w₂ (sideLinks p 3)) =
    partMass (ψ p.1) • (w₁ (sideLinks p 0) - w₂ (sideLinks p 0) +
      (w₁ (sideLinks p 1) - w₂ (sideLinks p 1)) - (w₁ (sideLinks p 2) - w₂ (sideLinks p 2)) -
        (w₁ (sideLinks p 3) - w₂ (sideLinks p 3))) + _
  module

/-- The numbers of the gain at one plaquette. -/
theorem gain_numbers {A B D S₂ : ℝ} {x y : Fin 4 → ℝ} (hB : 0 ≤ B) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hD : D = ∑ i, x i) (hS : S₂ = ∑ i, y i)
    (h : B ≤ A + (2 * s + 120 * b + 15 * D) * S₂) :
    B ^ 2 ≤ 2 * A ^ 2 + (96 * s ^ 2 + 345600 * b ^ 2) * ∑ i, y i ^ 2 +
      86400 * (√(∑ i, x i ^ 4) * √(∑ i, y i ^ 4)) := by
  have D0 : 0 ≤ D := by rw [hD]; exact sum_nonneg fun i _ ↦ hx i
  have S0 : 0 ≤ S₂ := by rw [hS]; exact sum_nonneg fun i _ ↦ hy i
  have h1 := pow_le_pow_left₀ hB h 2
  have four : ∀ f : Fin 4 → ℝ, (∑ i, f i) ^ 2 ≤ 4 * ∑ i, f i ^ 2 := fun f ↦ by
    have a1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := f)
    rw [card_univ, Fintype.card_fin] at a1
    exact_mod_cast a1
  have root : ∀ f : Fin 4 → ℝ, (∀ i, 0 ≤ f i) → ∑ i, f i ^ 2 ≤ 2 * √(∑ i, f i ^ 4) := fun f _ ↦ by
    have a1 := four fun i ↦ f i ^ 2
    have a2 : ∑ i, (f i ^ 2) ^ 2 = ∑ i, f i ^ 4 := sum_congr rfl fun i _ ↦ by rw [← pow_mul]
    rw [a2] at a1
    have a3 := Real.sqrt_le_sqrt a1
    rw [Real.sqrt_sq (sum_nonneg fun i _ ↦ sq_nonneg (f i)), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at a3
    exact a3
  have s1 := four x
  have s2 := four y
  rw [← hD] at s1
  rw [← hS] at s2
  have r1 := root x hx
  have r2 := root y hy
  have p1 : (2 * s + 120 * b + 15 * D) ^ 2 ≤ 3 * (4 * s ^ 2 + 14400 * b ^ 2 + 225 * D ^ 2) := by
    linarith only [sq_nonneg (2 * s - 120 * b), sq_nonneg (2 * s - 15 * D),
      sq_nonneg (120 * b - 15 * D)]
  have p2 := mul_le_mul p1 s2 (sq_nonneg S₂) (by positivity)
  have p3 : D ^ 2 * ∑ i, y i ^ 2 ≤ 16 * (√(∑ i, x i ^ 4) * √(∑ i, y i ^ 4)) := by
    have a1 := mul_le_mul (s1.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))) r2
      (sum_nonneg fun i _ ↦ sq_nonneg (y i)) (by positivity)
    linarith only [a1]
  have p4 : B ^ 2 ≤ 2 * A ^ 2 + 2 * ((2 * s + 120 * b + 15 * D) ^ 2 * S₂ ^ 2) := by
    have a1 := sq_nonneg (A - (2 * s + 120 * b + 15 * D) * S₂)
    linarith only [h1, a1]
  linarith only [p2, p3, p4]

/-- **THE GAIN AT ONE PLAQUETTE**: the square of the flat curl of the weighted difference is at most
    twice the weighted gap of the plaquette, up to a small multiple of the weighted difference. -/
theorem sq_curl_weighted_le (h : PositionBox ψ x₀ lo hi l s ξ T₀)
    (h₁ : ArcsRound P U₁ w₁ b ↑(boxLinks x₀ lo hi)) (h₂ : ArcsRound P U₂ w₂ b ↑(boxLinks x₀ lo hi))
    (hb : 16 * b ≤ 1) {p : Plaquette4D N} (hp : ∀ i, Close l p.1 (sideLinks p i).1)
    (hp' : ∀ i, sideLinks p i ∈ boxLinks x₀ lo hi)
    (hP : ∀ i, ‖quat (P (sideLinks p i)) - 1‖ ≤ 1 / 8) :
    ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2 ≤ 2 * (partMass (ψ p.1) ^ 2 * plaqGap U₁ U₂ p) +
      (96 * s ^ 2 + 345600 * b ^ 2) * ∑ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ ^ 2 +
        86400 * (√(∑ i, ‖quat (P (sideLinks p i)) - 1‖ ^ 4) *
          √(∑ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ ^ 4)) := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans (h₁.le _ (mem_coe.mpr (hp' 0)))
  have m0 := (partMass_pos (ψ p.1)).le
  have size : ∀ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ =
      partMass (ψ (sideLinks p i).1) * ‖w₁ (sideLinks p i) - w₂ (sideLinks p i)‖ := fun i ↦ by
    unfold weighted
    rw [norm_smul, Real.norm_of_nonneg (partMass_pos _).le]
  have main := norm_plaquette_sub_le h₁ h₂ hb (fun i ↦ mem_coe.mpr (hp' i)) hP
  obtain ⟨d, hd⟩ : ∃ d, d = sideSum (fun k ↦ ‖quat (P k) - 1‖) p := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact sum_nonneg fun _ _ ↦ norm_nonneg _
  have near : partMass (ψ p.1) * sideSum (fun k ↦ ‖w₁ k - w₂ k‖) p ≤
      3 * ∑ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ := by
    unfold sideSum
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [size, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (partMass_near_le h (hp i)) (norm_nonneg _)
  have slope : ∀ i, |partMass (ψ (sideLinks p i).1) - partMass (ψ p.1)| *
      ‖w₁ (sideLinks p i) - w₂ (sideLinks p i)‖ ≤
        2 * s * ‖weighted ψ w₁ w₂ (sideLinks p i)‖ := fun i ↦ by
    have a1 := h.slope p.1 _ (hp i)
    rw [abs_sub_comm] at a1
    have a2 := abs_partMass_sub_le (a1.trans (slope_le_one h))
    have a3 := mul_le_mul_of_nonneg_right a1 (partMass_pos (ψ (sideLinks p i).1)).le
    rw [abs_sub_comm, size, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith only [a2, a3]
  have gap : ‖dev (plaquetteHolonomy4D U₁ p) - dev (plaquetteHolonomy4D U₂ p)‖ =
      √(plaqGap U₁ U₂ p) := by
    unfold plaqGap
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  have curl : partMass (ψ p.1) * ‖linPlaqCurl (fun k ↦ w₁ k - w₂ k) p‖ ≤
      partMass (ψ p.1) * √(plaqGap U₁ U₂ p) +
        (120 * b + 15 * d) * ∑ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ := by
    have a1 : ‖linPlaqCurl (fun k ↦ w₁ k - w₂ k) p‖ ≤ √(plaqGap U₁ U₂ p) +
        (40 * b + 5 * d) * sideSum (fun k ↦ ‖w₁ k - w₂ k‖) p := by
      rw [← gap, hd]
      have c1 := norm_sub_norm_le (linPlaqCurl (fun k ↦ w₁ k - w₂ k) p)
        (dev (plaquetteHolonomy4D U₁ p) - dev (plaquetteHolonomy4D U₂ p))
      rw [norm_sub_rev (linPlaqCurl (fun k ↦ w₁ k - w₂ k) p)] at c1
      linarith only [c1, main]
    have a2 := mul_le_mul_of_nonneg_left a1 m0
    have a3 := mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ 40 * b + 5 * d)
    linarith only [a2, a3]
  have total : ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ≤ partMass (ψ p.1) * √(plaqGap U₁ U₂ p) +
      (2 * s + 120 * b + 15 * d) * ∑ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ := by
    rw [curl_weighted_eq]
    refine (norm_add_le _ _).trans ?_
    have a1 := norm_sub_le ((partMass (ψ (shiftSite4D p.1 p.2.1.1)) - partMass (ψ p.1)) •
        (w₁ (sideLinks p 1) - w₂ (sideLinks p 1)))
      ((partMass (ψ (shiftSite4D p.1 p.2.1.2)) - partMass (ψ p.1)) •
        (w₁ (sideLinks p 2) - w₂ (sideLinks p 2)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at a1
    rw [norm_smul, Real.norm_of_nonneg m0]
    have a2 : |partMass (ψ (shiftSite4D p.1 p.2.1.1)) - partMass (ψ p.1)| *
        ‖w₁ (sideLinks p 1) - w₂ (sideLinks p 1)‖ ≤
          2 * s * ‖weighted ψ w₁ w₂ (sideLinks p 1)‖ := slope 1
    have a3 : |partMass (ψ (shiftSite4D p.1 p.2.1.2)) - partMass (ψ p.1)| *
        ‖w₁ (sideLinks p 2) - w₂ (sideLinks p 2)‖ ≤
          2 * s * ‖weighted ψ w₁ w₂ (sideLinks p 2)‖ := slope 2
    have a4 : ‖weighted ψ w₁ w₂ (sideLinks p 1)‖ + ‖weighted ψ w₁ w₂ (sideLinks p 2)‖ ≤
        ∑ i, ‖weighted ψ w₁ w₂ (sideLinks p i)‖ := by
      rw [Fin.sum_univ_four]
      linarith only [norm_nonneg (weighted ψ w₁ w₂ (sideLinks p 0)),
        norm_nonneg (weighted ψ w₁ w₂ (sideLinks p 3))]
    have a5 := mul_le_mul_of_nonneg_left a4 (mul_nonneg zero_le_two h.slope_nonneg)
    linarith only [a1, a2, a3, a5, curl]
  have nums := gain_numbers (s := s) (b := b) (A := partMass (ψ p.1) * √(plaqGap U₁ U₂ p))
    (x := fun i ↦ ‖quat (P (sideLinks p i)) - 1‖)
    (y := fun i ↦ ‖weighted ψ w₁ w₂ (sideLinks p i)‖) (norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hd rfl total
  rw [mul_pow, Real.sq_sqrt (plaqGap_nonneg U₁ U₂ p)] at nums
  exact nums

end Site

/-! ## Section 4. The sums over the box -/

section Sums

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l lo hi : ℕ} {x₀ : Site4D N} {ψ : Site4D N → ℝ}
  {s ξ T₀ β₀ b q₀ d₀ : ℝ} {P U₁ U₂ : Link4D N → SU2Group} {w₁ w₂ : Link4D N → ℍ}

omit [∀ μ, NeZero (N μ)] in
/-- The fine site of a plaquette is read off each of its links. -/
theorem sideLinks_injective (d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (i : Fin 4) :
    Function.Injective fun x : Site4D N ↦ sideLinks (x, d) i := by
  have shift : ∀ μ : Fin 4, Function.Injective fun x : Site4D N ↦ shiftSite4D x μ := by
    intro μ x y h
    funext κ
    have h1 := congrFun h κ
    change Function.update x μ (x μ + 1) κ = Function.update y μ (y μ + 1) κ at h1
    by_cases hκ : κ = μ
    · subst hκ
      rw [Function.update_self, Function.update_self] at h1
      exact add_right_cancel h1
    · rwa [Function.update_of_ne hκ, Function.update_of_ne hκ] at h1
  intro x y h
  fin_cases i
  · exact (Prod.mk.inj h).1
  · exact shift _ (Prod.mk.inj h).1
  · exact shift _ (Prod.mk.inj h).1
  · exact (Prod.mk.inj h).1

/-- **THE SUM OVER THE SIDES OF ALL PLAQUETTES**: every link is a side of at most 24 plaquettes. -/
theorem sum_sides_le {f : Link4D N → ℝ} (f0 : ∀ k, 0 ≤ f k) :
    ∑ p : Plaquette4D N, ∑ i, f (sideLinks p i) ≤ 24 * ∑ k, f k := by
  classical
  have h1 : ∑ p : Plaquette4D N, ∑ i, f (sideLinks p i) =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ i, ∑ x : Site4D N, f (sideLinks (x, d) i) := by
    rw [Fintype.sum_prod_type_right]
    exact sum_congr rfl fun d _ ↦ sum_comm
  have h2 : ∀ (d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (i : Fin 4),
      ∑ x : Site4D N, f (sideLinks (x, d) i) ≤ ∑ k, f k := fun d i ↦ by
    rw [← sum_image (f := f) (g := fun x : Site4D N ↦ sideLinks (x, d) i)
      fun x _ y _ h ↦ sideLinks_injective d i h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ f0 k
  rw [h1]
  refine (sum_le_sum fun d _ ↦ sum_le_sum fun i _ ↦ h2 d i).trans (le_of_eq ?_)
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin]
  have h3 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  rw [h3, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The inner sites of the box and their errors, summed. -/
theorem sum_site_error_le (h : PositionBox ψ x₀ lo hi l s ξ T₀)
    (h₁ : ArcsRound P U₁ w₁ b ↑(boxLinks x₀ lo hi)) (h₂ : ArcsRound P U₂ w₂ b ↑(boxLinks x₀ lo hi))
    (hb : b ≤ 1 / 2)
    (hq : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), 4 * squareSize l U₁ U₂ z ≤ T₀)
    (hβ : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), √(linkFour l U₁ U₂ z) ≤ β₀)
    (β1 : 4 * β₀ ≤ T₀) (β0 : 0 ≤ β₀) (q0 : 0 ≤ q₀)
    (hsq : ∑ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), squareSum l U₁ U₂ z ≤ q₀ ^ 2) :
    ∑ z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l), partWeight (cutPart ψ x₀ lo hi) z *
        (linkSize l ξ U₁ U₂ z ^ 2 * siteSize (squareSize l U₁ U₂ z) (linkSize l ξ U₁ U₂ z)
          (siteSlope (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (6 * s) (√T₀ / 2) z)) ≤
      36 * (√(nearNumber l) * q₀ * √(∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4)) +
        36 * (β₀ + 36 * s ^ 2) * (nearNumber l * ∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 2) +
          5 * ξ * (hi : ℝ) ^ 4 := by
  have sub : heightSet x₀ (lo + 2 * l) (hi - 2 * l) ⊆ heightSet x₀ (lo - 2 * l) (hi + 2 * l) :=
    heightSet_mono (by omega) (by omega)
  have n1 := (zero_le_one.trans (nearNumber_ge l))
  have h3 := sum_le_sum fun z (hz : z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l)) ↦
    weighted_site_error_le h h₁ h₂ hb hz (hq z (sub hz)) (hβ z (sub hz)) β1
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at h3
  have near : ∀ f : Link4D N → ℝ, (∀ k, 0 ≤ f k) →
      ∑ z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l), ∑ k ∈ closeLinks l z, f k ≤
        nearNumber l * ∑ k, f k := fun f f0 ↦
    sum_near_le _ univ (closeLinks l) (fun k ↦ k.1) f f0 (fun _ _ ↦ subset_univ _)
      fun z k hk ↦ (mem_closeLinks.mp hk).1
  have h4 := near (fun k ↦ ‖weighted ψ w₁ w₂ k‖ ^ 2) fun _ ↦ sq_nonneg _
  have h5 := near (fun k ↦ ‖weighted ψ w₁ w₂ k‖ ^ 4) fun _ ↦ pow_nonneg (norm_nonneg _) 4
  have four0 : 0 ≤ ∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4 := sum_nonneg fun _ _ ↦
    pow_nonneg (norm_nonneg _) 4
  have h6 : ∑ z ∈ heightSet x₀ (lo + 2 * l) (hi - 2 * l),
      √(nearFour l (weighted ψ w₁ w₂) z) * √(squareSum l U₁ U₂ z) ≤
        √(nearNumber l) * √(∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4) * q₀ := by
    refine sum_sqrt_mul_le _ (fun z ↦ nearFour_nonneg l _ z) (fun z ↦ squareSum_nonneg l U₁ U₂ z)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) q0 ?_ ?_
    · rw [mul_pow, Real.sq_sqrt n1, Real.sq_sqrt four0]
      exact h5
    · exact (sum_le_sum_of_subset_of_nonneg sub fun z _ _ ↦ squareSum_nonneg l U₁ U₂ z).trans hsq
  have h7 : (#(heightSet x₀ (lo + 2 * l) (hi - 2 * l)) : ℝ) ≤ (hi : ℝ) ^ 4 := by
    have a1 := (card_heightSet_le x₀ (lo + 2 * l) (hi - 2 * l)).trans
      (Nat.pow_le_pow_left (Nat.sub_le hi (2 * l)) 4)
    exact_mod_cast a1
  have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) h.wall_pos.le)
  have h9 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36)
    (add_nonneg β0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) (sq_nonneg s))))
  unfold nearTwo at h3
  linarith only [h3, h6, h8, h9]

/-- **THE GAIN OF THE EXCHANGE IN THE FLAT NORM**: the squares of the curls of the weighted
    difference at the deep plaquettes are at most twice the weighted gaps, up to a small multiple of
    the weighted difference. -/
theorem sum_gain_ge (h : PositionBox ψ x₀ lo hi l s ξ T₀) (hl : 0 < l)
    (h₁ : ArcsRound P U₁ w₁ b ↑(boxLinks x₀ lo hi)) (h₂ : ArcsRound P U₂ w₂ b ↑(boxLinks x₀ lo hi))
    (hb : 16 * b ≤ 1) (d0 : 0 ≤ d₀)
    (hP : ∀ k ∈ boxLinks x₀ lo hi, ‖quat (P k) - 1‖ ≤ 1 / 8)
    (hP4 : ∑ k ∈ boxLinks x₀ lo hi, ‖quat (P k) - 1‖ ^ 4 ≤ d₀ ^ 2) :
    ∑ p : Plaquette4D N, (if p.1 ∈ heightSet x₀ (lo + 4 * l) (hi - 4 * l) then
        ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2 else 0) ≤
      2 * ∑ p : Plaquette4D N, onSet (heightSet x₀ (lo + 4 * l) (hi - 4 * l))
        (partWeight (cutPart ψ x₀ lo hi)) p.1 * plaqGap U₁ U₂ p +
        (2304 * s ^ 2 + 8294400 * b ^ 2) * ∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 2 +
          2073600 * (d₀ * √(∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4)) := by
  classical
  have b1 := h.below
  have b2 := h.wide
  obtain ⟨D, hD⟩ : ∃ D, D = heightSet x₀ (lo + 4 * l) (hi - 4 * l) := ⟨_, rfl⟩
  -- the reference inside the box
  obtain ⟨f, hf⟩ : ∃ f : Link4D N → ℝ, ∀ k, f k =
      if k ∈ boxLinks x₀ lo hi then ‖quat (P k) - 1‖ else 0 := ⟨_, fun _ ↦ rfl⟩
  have f0 : ∀ k, 0 ≤ f k ^ 4 := fun k ↦ by
    rw [hf]
    split_ifs
    · exact pow_nonneg (norm_nonneg _) 4
    · positivity
  have fsum : ∑ k, f k ^ 4 ≤ d₀ ^ 2 := by
    refine (le_of_eq ?_).trans hP4
    rw [← sum_filter_add_sum_filter_not univ (fun k ↦ k ∈ boxLinks x₀ lo hi)]
    have a1 : ∑ k ∈ univ.filter (fun k ↦ k ∉ boxLinks x₀ lo hi), f k ^ 4 = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [hf, ite_eq_right (mem_filter.mp hk).2, zero_pow (by norm_num)]
    rw [a1, add_zero, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun k hk ↦ by rw [hf, ite_eq_left hk]
  -- the sides of a deep plaquette
  have deep : ∀ p : Plaquette4D N, p.1 ∈ D → (∀ i, Close l p.1 (sideLinks p i).1) ∧
      ∀ i, sideLinks p i ∈ boxLinks x₀ lo hi := by
    intro p hp
    have c1 : ∀ i, Close l p.1 (sideLinks p i).1 := fun i ↦ by
      fin_cases i
      · exact close_self l p.1
      · exact close_shift hl p.1 p.2.1.1
      · exact close_shift hl p.1 p.2.1.2
      · exact close_self l p.1
    refine ⟨c1, fun i ↦ mem_boxLinks.mpr (near_inner h ?_ (c1 i))⟩
    rw [hD] at hp
    exact heightSet_mono (by omega) (by omega) hp
  -- one plaquette
  obtain ⟨u, hu⟩ : ∃ u, u = weighted ψ w₁ w₂ := ⟨_, rfl⟩
  have one : ∀ p : Plaquette4D N, (if p.1 ∈ D then ‖linPlaqCurl u p‖ ^ 2 else 0) ≤
      2 * (onSet D (partWeight (cutPart ψ x₀ lo hi)) p.1 * plaqGap U₁ U₂ p) +
        (96 * s ^ 2 + 345600 * b ^ 2) * ∑ i, ‖u (sideLinks p i)‖ ^ 2 +
          86400 * (√(∑ i, f (sideLinks p i) ^ 4) * √(∑ i, ‖u (sideLinks p i)‖ ^ 4)) := by
    intro p
    by_cases hp : p.1 ∈ D
    · obtain ⟨c1, c2⟩ := deep p hp
      have a1 := sq_curl_weighted_le h h₁ h₂ hb c1 c2 fun i ↦ hP _ (c2 i)
      have a2 : partWeight (cutPart ψ x₀ lo hi) p.1 = partMass (ψ p.1) ^ 2 := by
        have b1 : p.1 ∈ heightSet x₀ lo hi := mem_boxLinks.mp (c2 0)
        unfold partWeight
        rw [cutPart_mem b1, partOf_mul]
      have a3 : ∑ i, f (sideLinks p i) ^ 4 = ∑ i, ‖quat (P (sideLinks p i)) - 1‖ ^ 4 :=
        sum_congr rfl fun i _ ↦ by rw [hf, ite_eq_left (c2 i)]
      rw [ite_eq_left hp, onSet_mem hp, a2, a3, hu]
      exact a1
    · have a1 : onSet D (partWeight (cutPart ψ x₀ lo hi)) p.1 = 0 := ite_eq_right hp
      rw [ite_eq_right hp, a1, zero_mul, mul_zero, zero_add]
      positivity
  rw [← hD, ← hu]
  refine (sum_le_sum fun p _ ↦ one p).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have s1 := sum_sides_le (N := N) (f := fun k ↦ ‖u k‖ ^ 2) fun _ ↦ sq_nonneg _
  have s2 := sum_sides_le (N := N) (f := fun k ↦ ‖u k‖ ^ 4) fun _ ↦ pow_nonneg (norm_nonneg _) 4
  have s3 := (sum_sides_le (N := N) (f := fun k ↦ f k ^ 4) f0).trans
    (mul_le_mul_of_nonneg_left fsum (by norm_num))
  have four0 : 0 ≤ ∑ k, ‖u k‖ ^ 4 := sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have r0 : 0 ≤ √(24 : ℝ) := Real.sqrt_nonneg _
  have r1 : √(24 : ℝ) * √24 = 24 := Real.mul_self_sqrt (by norm_num)
  have s4 : ∑ p : Plaquette4D N, √(∑ i, f (sideLinks p i) ^ 4) * √(∑ i, ‖u (sideLinks p i)‖ ^ 4) ≤
      √24 * d₀ * (√24 * √(∑ k, ‖u k‖ ^ 4)) := by
    refine sum_sqrt_mul_le _ (fun p ↦ sum_nonneg fun i _ ↦ f0 _)
      (fun p ↦ sum_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) 4) (mul_nonneg r0 d0)
      (mul_nonneg r0 (Real.sqrt_nonneg _)) ?_ ?_
    · rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact s3
    · rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt four0]
      exact s2
  have s5 : √24 * d₀ * (√24 * √(∑ k, ‖u k‖ ^ 4)) = 24 * (d₀ * √(∑ k, ‖u k‖ ^ 4)) := by
    calc √24 * d₀ * (√24 * √(∑ k, ‖u k‖ ^ 4)) =
          √24 * √24 * (d₀ * √(∑ k, ‖u k‖ ^ 4)) := by ring
      _ = _ := by rw [r1]
  rw [s5] at s4
  have s6 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 96 * s ^ 2 + 345600 * b ^ 2)
  linarith only [s4, s6]

end Sums

/-! ## Section 5. The exchange over an action -/

section Exchange

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l l₁ lo hi : ℕ} {x₀ : Site4D N} {ψ : Site4D N → ℝ}
  {s ξ T₀ β₀ b q₀ d₀ χ : ℝ} {P U₁ U₂ : Link4D N → SU2Group} {w₁ w₂ : Link4D N → ℍ}

/-- The sums near a site grow with the radius. -/
theorem linkFour_mono (hl : l₁ ≤ l) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) :
    linkFour l₁ U₁ U₂ z ≤ linkFour l U₁ U₂ z := by
  refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have h1 := mem_closeLinks.mp hk
  exact mem_closeLinks.mpr ⟨fun κ ↦ within_mono (by omega) (h1.1 κ), fun κ ↦
    within_mono (by omega) (h1.2 κ)⟩

theorem squareSum_mono (hl : l₁ ≤ l) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) :
    squareSum l₁ U₁ U₂ z ≤ squareSum l U₁ U₂ z := by
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 := mem_nearSquares.mp hp
  have big : ∀ y, Close l₁ z y → Close l z y := fun y hy κ ↦ within_mono (by omega) (hy κ)
  exact mem_nearSquares.mpr ⟨big _ h1.1, big _ h1.2.1, big _ h1.2.2.1, big _ h1.2.2.2⟩

/-- The weights of the rim of the box, summed. -/
theorem sum_rim_le (h : PositionBox ψ x₀ lo hi l s ξ T₀) :
    ∑ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l) \ heightSet x₀ (lo + 4 * l) (hi - 4 * l),
        siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀) z ≤
      ((hi + 2 * l : ℕ) : ℝ) ^ 4 * (ξ / √T₀) := by
  have r0 : 0 < √T₀ := Real.sqrt_pos.mpr h.pos
  have r1 : √T₀ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [h.le_one]⟩
  have x0 : 0 ≤ ξ / √T₀ := div_nonneg h.wall_pos.le r0.le
  have x1 : ξ ≤ ξ / √T₀ := by
    rw [le_div_iff₀ r0]
    exact mul_le_of_le_one_right h.wall_pos.le r1
  have b1 := h.below
  have b2 := h.wide
  have one : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l) \ heightSet x₀ (lo + 4 * l) (hi - 4 * l),
      siteWeight (cutPart ψ x₀ lo hi) (heightSet x₀ (lo + 2 * l) (hi - 2 * l)) (ξ / √T₀) z ≤
        ξ / √T₀ := by
    intro z hz
    unfold siteWeight
    split_ifs with hz'
    · have a1 : z ∈ heightSet x₀ lo hi := near_inner h hz' (close_self l z)
      have a2 := h.wall z a1 fun h3 ↦ (mem_sdiff.mp hz).2
        (heightSet_mono (by omega) (by omega) h3)
      obtain ⟨a3, a4⟩ := cutPart_bounds ψ x₀ lo hi z
      rw [← cutPart_mem (ψ := ψ) a1] at a2
      have a5 := mul_nonneg a3 a3
      linarith only [a2, a5, x1]
    · exact le_rfl
  refine (sum_le_card_nsmul _ _ _ one).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ x0
  exact_mod_cast (card_le_card sdiff_subset).trans (card_heightSet_le x₀ (lo - 2 * l) (hi + 2 * l))

/-- The error of the exchange at the radius `l`, in the norms `u₂` (squares) and `u₄` (the root of
    the fourth powers) of the weighted difference. -/
noncomputable def siteErrors (l hi : ℕ) (s ξ β₀ q₀ u₂ u₄ : ℝ) : ℝ :=
  36 * (√(nearNumber l) * q₀ * u₄) + 36 * (β₀ + 36 * s ^ 2) * (nearNumber l * u₂) +
    5 * ξ * (hi : ℝ) ^ 4

/-- **THE EXCHANGE OVER AN ACTION IN THE FLAT NORMS OF THE WEIGHTED DIFFERENCE.** Two clean fields
    run as arcs round a reference that is near one in the fourth powers, and they exchange their cut
    logistic parts on a box. Then the action falls by at least `c₀ / 2` times the squares of the
    flat curls of the weighted difference of their exponents, up to small multiples of its squares
    and of the root of its fourth powers, and the walls of the box. -/
theorem exchange_in_flat_norms {F : (Link4D N → SU2Group) → ℝ} {t c₀ K₁ Q K₂ E : ℝ} {R T : ℕ}
    (hF : ExchangesPartsTwo F t T₀ c₀ K₁ Q K₂ E l₁ l R T) (c0 : 0 ≤ c₀) (K0 : 0 ≤ K₁) (Q0 : 0 ≤ Q)
    (R0 : 0 ≤ K₂) (h : PositionBox ψ x₀ lo hi l s ξ T₀) (hl₁ : 0 < l₁) (hl : l₁ ≤ l) (hR : R ≤ lo)
    (hT : hi + R ≤ T) (clean₁ : CleanOn (offOne quatHom) t (placeBox x₀ 0 (T + 1)) U₁)
    (clean₂ : CleanOn (offOne quatHom) t (placeBox x₀ 0 (T + 1)) U₂)
    (h₁ : ArcsRound P U₁ w₁ b ↑(boxLinks x₀ lo hi)) (h₂ : ArcsRound P U₂ w₂ b ↑(boxLinks x₀ lo hi))
    (hb : 16 * b ≤ 1) (d0 : 0 ≤ d₀) (hP : ∀ k ∈ boxLinks x₀ lo hi, ‖quat (P k) - 1‖ ≤ 1 / 8)
    (hP4 : ∑ k ∈ boxLinks x₀ lo hi, ‖quat (P k) - 1‖ ^ 4 ≤ d₀ ^ 2)
    (hq : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), 4 * squareSize l U₁ U₂ z ≤ T₀)
    (hβ : ∀ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), √(linkFour l U₁ U₂ z) ≤ β₀)
    (β1 : 4 * β₀ ≤ T₀) (β0 : 0 ≤ β₀) (q0 : 0 ≤ q₀)
    (hsq : ∑ z ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l), squareSum l U₁ U₂ z ≤ q₀ ^ 2)
    (out : ∑ p : Plaquette4D N, (if p.1 ∈ heightSet x₀ (lo + 4 * l₁) (hi - 4 * l₁) then 0 else
      ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2) ≤ χ) :
    F (swapField (cutPart ψ x₀ lo hi) U₁ U₂) + F (swapField (cutPart ψ x₀ lo hi) U₂ U₁) +
        c₀ / 2 * ∑ p, ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2 ≤
      F U₁ + F U₂ +
        c₀ / 2 * ((2304 * s ^ 2 + 8294400 * b ^ 2) * ∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 2 +
          2073600 * (d₀ * √(∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4)) + χ) +
        K₁ * siteErrors l₁ hi s ξ β₀ q₀ (∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 2)
          (√(∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4)) +
        Q * siteErrors l hi s ξ β₀ q₀ (∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 2)
          (√(∑ k, ‖weighted ψ w₁ w₂ k‖ ^ 4)) +
        K₂ * (2 * (((hi + 2 * l : ℕ) : ℝ) ^ 4 * (ξ / √T₀))) + E := by
  have hs := positionBox_mono h hl
  have b1 := h.below
  have b2 := h.wide
  have sub : heightSet x₀ (lo - 2 * l₁) (hi + 2 * l₁) ⊆ heightSet x₀ (lo - 2 * l) (hi + 2 * l) :=
    heightSet_mono (by omega) (by omega)
  -- the sizes at the short radius
  have hq' : ∀ z ∈ heightSet x₀ (lo - 2 * l₁) (hi + 2 * l₁), 4 * squareSize l₁ U₁ U₂ z ≤ T₀ :=
    fun z hz ↦ by
      have a1 : squareSize l₁ U₁ U₂ z ≤ squareSize l U₁ U₂ z :=
        Real.sqrt_le_sqrt (squareSum_mono hl U₁ U₂ z)
      linarith only [a1, hq z (sub hz)]
  have hβ' : ∀ z ∈ heightSet x₀ (lo - 2 * l₁) (hi + 2 * l₁), √(linkFour l₁ U₁ U₂ z) ≤ β₀ :=
    fun z hz ↦ (Real.sqrt_le_sqrt (linkFour_mono hl U₁ U₂ z)).trans (hβ z (sub hz))
  have hsq' : ∑ z ∈ heightSet x₀ (lo - 2 * l₁) (hi + 2 * l₁), squareSum l₁ U₁ U₂ z ≤ q₀ ^ 2 :=
    ((sum_le_sum fun z _ ↦ squareSum_mono hl U₁ U₂ z).trans
      (sum_le_sum_of_subset_of_nonneg sub fun z _ _ ↦ squareSum_nonneg l U₁ U₂ z)).trans hsq
  have four : ∀ {x : ℝ}, x ≤ β₀ → 4 * x ≤ T₀ := fun hx ↦ by linarith only [hx, β1]
  -- the exchange
  have main := hF x₀ lo hi (cutPart ψ x₀ lo hi) U₁ U₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hT
    (partsData_of_position hs hq' fun z hz ↦ four (hβ' z hz))
    (partsData_of_position h hq fun z hz ↦ four (hβ z hz))
    (heightSet_mono (by omega) (by omega)) clean₁ clean₂ fun z hz ↦ by
      have a1 : z ∈ heightSet x₀ lo hi := by
        by_contra a2
        exact hz (cutPart_off a2)
      have a3 := pt_mem_place (v := x₀) (mem_heightSet.mp a1)
      rwa [pt_rel] at a3
  have gain := sum_gain_ge hs hl₁ h₁ h₂ hb d0 hP hP4
  have hb2 : b ≤ 1 / 2 := by linarith only [hb]
  have e1 := sum_site_error_le hs h₁ h₂ hb2 hq' hβ' β1 β0 q0 hsq'
  have e2 := sum_site_error_le h h₁ h₂ hb2 hq hβ β1 β0 q0 hsq
  have r1 := sum_rim_le hs
  have r2 := sum_rim_le h
  have r3 : ((hi + 2 * l₁ : ℕ) : ℝ) ^ 4 * (ξ / √T₀) ≤ ((hi + 2 * l : ℕ) : ℝ) ^ 4 * (ξ / √T₀) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by omega)) 4) (div_nonneg h.wall_pos.le (Real.sqrt_nonneg _))
  have split : ∑ p, ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2 =
      ∑ p : Plaquette4D N, (if p.1 ∈ heightSet x₀ (lo + 4 * l₁) (hi - 4 * l₁) then
        ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2 else 0) +
      ∑ p : Plaquette4D N, (if p.1 ∈ heightSet x₀ (lo + 4 * l₁) (hi - 4 * l₁) then 0 else
        ‖linPlaqCurl (weighted ψ w₁ w₂) p‖ ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have g1 := mul_le_mul_of_nonneg_left (split.le.trans (add_le_add gain out))
    (div_nonneg c0 zero_le_two)
  have g2 := mul_le_mul_of_nonneg_left e1 K0
  have g3 := mul_le_mul_of_nonneg_left e2 Q0
  have g4 := mul_le_mul_of_nonneg_left (add_le_add (r1.trans r3) r2) R0
  unfold siteErrors
  linarith only [main, g1, g2, g3, g4]

end Exchange

end

end Aperanton.TheExchangeOverAnActionInTheFlatNormsOfTheWeightedDifference4D
