/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
import Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
/-!
# The squares of two fields with exchanged parts fall by the differences of their rows

Namespace `Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D`.

## What it binds

Two SU(2) link fields `U₁`, `U₂` on a torus of four dimensions, a function `e` of the sites with
values between zero and one, and the two fields with exchanged parts (root 3015): `V₁` is `U₁` with
the part `e` of `U₂`, `V₂` is `U₂` with the part `e` of `U₁`. The sums of the squares of weighted
sums of the links of a box (`boxRow`, `boxSquares`, set 1222tk), read through a move of the torus.
`Parts e U₁ U₂ A η w β τ` holds the data on a set `A` of links: the weights `e (1 - e)` are at most
`w`, the parts are within `w τ` of one number `η`, and the two fields are within `β`.

## What it proves

1. `mixed_mul`, `mixed_star`, `mixed_sum`: TWO POINTS AND THEIR MIXTURES (`MixedAt`) are stable
   under products, inverses and weighted sums. The errors of the mixtures carry the weight of the
   part, and in the second difference of the four points the errors of the first order cancel.
2. `wordLaw_mixed`, `mixed_letter`: exchanged parts are a law of words in the sense of set 1222ue.
3. `rows_mixed`: THE ROWS OF THE NEW FIELDS ARE THE MIXTURES OF THE OLD ROWS, in the gauge of the
   comb of the row, with errors of the weight of the part times `G ^ 2 + τ G`, where `G` is the
   number of the letters times `β`; the second difference is at most a number times `G ^ 2`.
4. `boxSquares_exchanged_le`: THE SQUARES OF ONE MOVE FALL by `2 η (1 - η)` times the squares of the
   differences of the rows of `U₁` and `U₂`, up to errors.
5. `boxSquares_exchanged_inner`: where the parts change slowly, half of the gain stands and all
   errors carry the same factor `η (1 - η)`.

## The proof

A product of two mixtures is the mixture of the products less `η (1 - η)` times the product of the
two differences. The squares of a mixture and of the opposite one add up to the squares of the two
points less `2 η (1 - η)` times the square of the distance; the errors enter with the rows
themselves only through their sum, which is the second difference.

## The row

Root 3015 has this for the plaquettes of Wilson's energy. Here the square is that of any weighted
sum of links in the gauge of a comb, so the statement holds for the sum of squares that stands for
the action of a level near the unit field (set 1222tw).

## The constants at the values the hypotheses force

The errors of one row are `28 R C G ^ 2 + 6 C ^ 2 (G ^ 2 + τ G) ^ 2`, `C` the sum of the weights of
the row and `R` its size, which is a number times the size of the plaquettes. Against the gain, the
square of the difference of the rows, they are of the third order in the size of the fields or of
the second order in the slope `τ` of the parts.

## The controls

Equal fields: `β = 0`, both sides are equal. Parts zero or one: the new fields are the old ones and
the weight is zero. The forged claim leaves out the square of the error of the mixtures.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`MixedAt`; `mixed_mono`; `norm_mix_le`; `norm_mix_le'`; `first_mix_mul`; `second_mix_mul`;
`cross_mix_mul`; `norm_seven_le`; `mixed_mul`; `mixed_star`; `pointAt`; `norm_map_sum_le`;
`mixed_sum`; `mixed_sub_one`; `sq_mixed_le`; `MixedWord`; `norm_quat4`; `wordLaw_mixed`;
`mixed_letter`; `exchanged`; `Parts`; `parts_mono`; `rows_mixed`; `boxSquares_exchanged_le`;
`boxSquares_exchanged_inner`.

## The domain of the statements

Every torus of four dimensions, SU(2), every finite family of rows with weights that are zero at the
links that leave the box, every move, `17 n β ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt num
  num_lt)
open Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D (chord part
  norm_chord_le one_sub_norm_chord_le le_norm_chord norm_unit_sub sq_add_sq_swap)
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D (swapped
  quat_swapped swapField)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D (movedLink
  pullBack_isoMap_congr)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (combLink)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D (quat4
  quat4_apply fieldOf)
open Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
  (WordLaw word_place)
open Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
  (fourRow_eq)

/-! ## Section 1. Four points that are two points and their mixtures -/

section Four

variable {η w E E' K K' D D' : ℝ} {p q : Fin 4 → ℍ}

/-- **TWO POINTS AND THEIR MIXTURES.** The first and the last of four points are given; the second
    is the first one with the part `η` of the last one, up to `E`, and the third is the last one
    with the part `η` of the first one, up to `E`. The second difference of the four points is at
    most `K`: the errors of the two mixtures cancel up to this number. -/
structure MixedAt (η E K D : ℝ) (q : Fin 4 → ℍ) : Prop where
  /-- The distance of the two given points. -/
  diff : ‖q 0 - q 3‖ ≤ D
  /-- The error of the first mixture. -/
  one : ‖q 1 - (q 0 - η • (q 0 - q 3))‖ ≤ E
  /-- The error of the second mixture. -/
  two : ‖q 2 - (q 3 + η • (q 0 - q 3))‖ ≤ E
  /-- The second difference. -/
  both : ‖cross q‖ ≤ K

theorem mixed_mono (h : MixedAt η E K D q) (hE : E ≤ E') (hK : K ≤ K') (hD : D ≤ D') :
    MixedAt η E' K' D' q :=
  ⟨h.diff.trans hD, h.one.trans hE, h.two.trans hE, h.both.trans hK⟩

theorem norm_mix_le {x y : ℍ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ‖x - η • (x - y)‖ ≤ 1 := by
  have e : x - η • (x - y) = (1 - η) • x + η • y := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg h0]
  have a1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h1)
  have a2 := mul_le_mul_of_nonneg_left hy h0
  linarith only [a1, a2]

theorem norm_mix_le' {x y : ℍ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ‖y + η • (x - y)‖ ≤ 1 := by
  have e : y + η • (x - y) = y - η • (y - x) := by module
  rw [e]
  exact norm_mix_le hy hx h0 h1

/-- The first mixture of a product: the algebra. -/
theorem first_mix_mul (a b x c d y : ℍ) (η : ℝ) :
    x * y - (a * c - η • (a * c - b * d)) =
      (x - (a - η • (a - b))) * y + (a - η • (a - b)) * (y - (c - η • (c - d))) -
        (η * (1 - η)) • ((a - b) * (c - d)) := by
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

/-- The second mixture of a product: the algebra. -/
theorem second_mix_mul (a b x c d y : ℍ) (η : ℝ) :
    x * y - (b * d + η • (a * c - b * d)) =
      (x - (b + η • (a - b))) * y + (b + η • (a - b)) * (y - (d + η • (c - d))) -
        (η * (1 - η)) • ((a - b) * (c - d)) := by
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul]
  module

/-- The second difference of a product: the algebra. The errors of the mixtures stand in it with
    their sums, which are second differences, or beside a difference of the given points. -/
theorem cross_mix_mul (a b x z c d y t : ℍ) (η : ℝ) :
    a * c - x * y - z * t + b * d =
      (2 * (η * (1 - η))) • ((a - b) * (c - d)) + (a - x - z + b) * (c - η • (c - d)) +
        (1 - 2 * η) • ((z - (b + η • (a - b))) * (c - d)) + (a - η • (a - b)) * (c - y - t + d) +
          (1 - 2 * η) • ((a - b) * (t - (d + η • (c - d)))) -
            (x - (a - η • (a - b))) * (y - (c - η • (c - d))) -
              (z - (b + η • (a - b))) * (t - (d + η • (c - d))) := by
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul]
  module

theorem norm_seven_le (a b c d e f g : ℍ) :
    ‖a + b + c + d + e - f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_sub_le (a + b + c + d + e - f) g
  have h2 := norm_sub_le (a + b + c + d + e) f
  have h3 := norm_add_le (a + b + c + d) e
  have h4 := norm_add_le (a + b + c) d
  have h5 := norm_add_le (a + b) c
  have h6 := norm_add_le a b
  linarith only [h1, h2, h3, h4, h5, h6]

/-- **PRODUCTS OF MIXTURES ARE MIXTURES** with the same part, up to products of two differences with
    the weight of the part in front. -/
theorem mixed_mul (h0 : 0 ≤ η) (h1 : η ≤ 1) (hw : η * (1 - η) ≤ w) (hp : ∀ i, ‖p i‖ = 1)
    (hq : ∀ i, ‖q i‖ = 1) (h : MixedAt η E K D p) (h' : MixedAt η E' K' D' q) :
    MixedAt η (E + E' + w * (D * D'))
      (K + K' + 2 * (w * (D * D')) + (D * E' + D' * E) + 2 * (E * E')) (D + D') (p * q) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans h.diff
  have hD0' : 0 ≤ D' := (norm_nonneg _).trans h'.diff
  have hE0 : 0 ≤ E := (norm_nonneg _).trans h.one
  have hE0' : 0 ≤ E' := (norm_nonneg _).trans h'.one
  have hη : 0 ≤ η * (1 - η) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hd : ‖(p 0 - p 3) * (q 0 - q 3)‖ ≤ D * D' := by
    rw [norm_mul]
    exact mul_le_mul h.diff h'.diff (norm_nonneg _) hD0
  have hwd : ‖(η * (1 - η)) • ((p 0 - p 3) * (q 0 - q 3))‖ ≤ w * (D * D') := by
    rw [norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_mul hw hd (norm_nonneg _) (hη.trans hw)
  have m1 := norm_mix_le (hp 0).le (hp 3).le h0 h1
  have m2 := norm_mix_le' (hp 0).le (hp 3).le h0 h1
  have n1 := norm_mix_le (hq 0).le (hq 3).le h0 h1
  have habs : |1 - 2 * η| ≤ 1 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h0]⟩
  have hb : ‖p 0 - p 1 - p 2 + p 3‖ ≤ K := h.both
  have hb' : ‖q 0 - q 1 - q 2 + q 3‖ ≤ K' := h'.both
  constructor
  · change ‖p 0 * q 0 - p 3 * q 3‖ ≤ D + D'
    have e : p 0 * q 0 - p 3 * q 3 = (p 0 - p 3) * q 0 + p 3 * (q 0 - q 3) := by noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hq 0, hp 3, mul_one, one_mul]
    exact add_le_add h.diff h'.diff
  · change ‖p 1 * q 1 - (p 0 * q 0 - η • (p 0 * q 0 - p 3 * q 3))‖ ≤ _
    rw [first_mix_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hwd)
    rw [norm_mul, norm_mul, hq 1, mul_one]
    refine add_le_add h.one ?_
    have a1 := mul_le_mul m1 h'.one (norm_nonneg _) zero_le_one
    rwa [one_mul] at a1
  · change ‖p 2 * q 2 - (p 3 * q 3 + η • (p 0 * q 0 - p 3 * q 3))‖ ≤ _
    rw [second_mix_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hwd)
    rw [norm_mul, norm_mul, hq 2, mul_one]
    refine add_le_add h.two ?_
    have a1 := mul_le_mul m2 h'.two (norm_nonneg _) zero_le_one
    rwa [one_mul] at a1
  · change ‖p 0 * q 0 - p 1 * q 1 - p 2 * q 2 + p 3 * q 3‖ ≤ _
    rw [cross_mix_mul (p 0) (p 3) (p 1) (p 2) (q 0) (q 3) (q 1) (q 2) η]
    have b1 : ‖(2 * (η * (1 - η))) • ((p 0 - p 3) * (q 0 - q 3))‖ ≤ 2 * (w * (D * D')) := by
      rw [mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hwd (by norm_num)
    have b2 : ‖(p 0 - p 1 - p 2 + p 3) * (q 0 - η • (q 0 - q 3))‖ ≤ K := by
      rw [norm_mul]
      have a1 := mul_le_mul hb n1 (norm_nonneg _) ((norm_nonneg _).trans hb)
      rwa [mul_one] at a1
    have b3 : ‖(1 - 2 * η) • ((p 2 - (p 3 + η • (p 0 - p 3))) * (q 0 - q 3))‖ ≤ D' * E := by
      rw [norm_smul, Real.norm_eq_abs, norm_mul]
      have a1 := mul_le_mul h.two h'.diff (norm_nonneg _) hE0
      have a2 := mul_le_mul habs a1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      rwa [one_mul, mul_comm E D'] at a2
    have b4 : ‖(p 0 - η • (p 0 - p 3)) * (q 0 - q 1 - q 2 + q 3)‖ ≤ K' := by
      rw [norm_mul]
      have a1 := mul_le_mul m1 hb' (norm_nonneg _) zero_le_one
      rwa [one_mul] at a1
    have b5 : ‖(1 - 2 * η) • ((p 0 - p 3) * (q 2 - (q 3 + η • (q 0 - q 3))))‖ ≤ D * E' := by
      rw [norm_smul, Real.norm_eq_abs, norm_mul]
      have a1 := mul_le_mul h.diff h'.two (norm_nonneg _) hD0
      have a2 := mul_le_mul habs a1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      rwa [one_mul] at a2
    have b6 : ‖(p 1 - (p 0 - η • (p 0 - p 3))) * (q 1 - (q 0 - η • (q 0 - q 3)))‖ ≤ E * E' := by
      rw [norm_mul]
      exact mul_le_mul h.one h'.one (norm_nonneg _) hE0
    have b7 : ‖(p 2 - (p 3 + η • (p 0 - p 3))) * (q 2 - (q 3 + η • (q 0 - q 3)))‖ ≤ E * E' := by
      rw [norm_mul]
      exact mul_le_mul h.two h'.two (norm_nonneg _) hE0
    refine (norm_seven_le _ _ _ _ _ _ _).trans ?_
    linarith only [b1, b2, b3, b4, b5, b6, b7]

theorem mixed_star (h : MixedAt η E K D q) : MixedAt η E K D fun i ↦ star (q i) := by
  constructor
  · rw [← star_sub, Quaternion.norm_star]
    exact h.diff
  · rw [← star_sub, ← Quaternion.star_smul, ← star_sub, ← star_sub, Quaternion.norm_star]
    exact h.one
  · rw [← star_sub, ← Quaternion.star_smul, ← star_add, ← star_sub, Quaternion.norm_star]
    exact h.two
  · change ‖star (q 0) - star (q 1) - star (q 2) + star (q 3)‖ ≤ K
    rw [← star_sub, ← star_sub, ← star_add, Quaternion.norm_star]
    exact h.both

/-- One of the four points, as a linear map. -/
def pointAt (i : Fin 4) : (Fin 4 → ℍ) →ₗ[ℝ] ℍ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℍ) i

/-- A weighted sum of four points under a linear map. -/
theorem norm_map_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) {Q : ι → Fin 4 → ℍ} {B : ℝ}
    (T : (Fin 4 → ℍ) →ₗ[ℝ] ℍ) (h : ∀ j ∈ s, ‖T (Q j)‖ ≤ B) :
    ‖T (∑ j ∈ s, c j • Q j)‖ ≤ (∑ j ∈ s, |c j|) * B := by
  rw [map_sum, sum_mul]
  refine norm_sum_le_of_le _ fun j hj ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

/-- **WEIGHTED SUMS OF MIXTURES ARE MIXTURES.** -/
theorem mixed_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {Q : ι → Fin 4 → ℍ}
    (h : ∀ j ∈ s, MixedAt η E K D (Q j)) :
    MixedAt η ((∑ j ∈ s, |c j|) * E) ((∑ j ∈ s, |c j|) * K) ((∑ j ∈ s, |c j|) * D)
      (∑ j ∈ s, c j • Q j) := by
  have h1 := norm_map_sum_le s c (Q := Q) (pointAt 0 - pointAt 3) fun j hj ↦ (h j hj).diff
  have h2 := norm_map_sum_le s c (Q := Q) (pointAt 1 - (pointAt 0 - η • (pointAt 0 - pointAt 3)))
    fun j hj ↦ (h j hj).one
  have h3 := norm_map_sum_le s c (Q := Q) (pointAt 2 - (pointAt 3 + η • (pointAt 0 - pointAt 3)))
    fun j hj ↦ (h j hj).two
  have h4 := norm_map_sum_le s c (Q := Q) (pointAt 0 - pointAt 1 - pointAt 2 + pointAt 3)
    fun j hj ↦ (h j hj).both
  exact ⟨h1, h2, h3, h4⟩

theorem mixed_sub_one (h : MixedAt η E K D q) : MixedAt η E K D (q - 1) := by
  constructor
  · change ‖q 0 - 1 - (q 3 - 1)‖ ≤ D
    rw [sub_sub_sub_cancel_right]
    exact h.diff
  · change ‖q 1 - 1 - (q 0 - 1 - η • (q 0 - 1 - (q 3 - 1)))‖ ≤ E
    rw [sub_sub_sub_cancel_right, sub_right_comm (q 0), sub_sub_sub_cancel_right]
    exact h.one
  · change ‖q 2 - 1 - (q 3 - 1 + η • (q 0 - 1 - (q 3 - 1)))‖ ≤ E
    rw [sub_sub_sub_cancel_right, sub_add_eq_add_sub, sub_sub_sub_cancel_right]
    exact h.two
  · change ‖q 0 - 1 - (q 1 - 1) - (q 2 - 1) + (q 3 - 1)‖ ≤ K
    have e : q 0 - 1 - (q 1 - 1) - (q 2 - 1) + (q 3 - 1) = q 0 - q 1 - q 2 + q 3 := by abel
    rw [e]
    exact h.both

/-- **THE SQUARES OF TWO MIXTURES** are less than the squares of the two points by twice the weight
    of the part times the square of their distance. The error of the first order in the distance is
    not there: only the second difference stands beside the points themselves. -/
theorem sq_mixed_le {R : ℝ} (h : MixedAt η E K D q) (h0 : 0 ≤ η) (h1 : η ≤ 1) (r0 : ‖q 0‖ ≤ R)
    (r3 : ‖q 3‖ ≤ R) :
    ‖q 1‖ ^ 2 + ‖q 2‖ ^ 2 + 2 * (η * (1 - η)) * ‖q 0 - q 3‖ ^ 2 ≤
      ‖q 0‖ ^ 2 + ‖q 3‖ ^ 2 + 2 * (R * K) + 2 * (‖q 0 - q 3‖ * E) + 2 * E ^ 2 := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans h.one
  obtain ⟨k, hk⟩ : ∃ k, k = q 0 - η • (q 0 - q 3) - q 1 := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = q 2 - (q 3 + η • (q 0 - q 3)) := ⟨_, rfl⟩
  have e1 : q 0 - η • (q 0 - q 3) - k = q 1 := by
    rw [hk]
    abel
  have e2 : q 3 + η • (q 0 - q 3) + k' = q 2 := by
    rw [hk']
    abel
  have e3 : k - k' = cross q := by
    rw [hk, hk']
    unfold cross
    abel
  have n1 : ‖k‖ ≤ E := by
    rw [hk, norm_sub_rev]
    exact h.one
  have n2 : ‖k'‖ ≤ E := by
    rw [hk']
    exact h.two
  have main := sq_add_sq_swap (q 0) (q 3) k k' η
  rw [e1, e2, e3] at main
  have hR : 0 ≤ R := (norm_nonneg _).trans r0
  have m1 : ‖q 0 - η • (q 0 - q 3)‖ ≤ R := by
    have e : q 0 - η • (q 0 - q 3) = (1 - η) • q 0 + η • q 3 := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg h0]
    have a1 := mul_le_mul_of_nonneg_left r0 (sub_nonneg.mpr h1)
    have a2 := mul_le_mul_of_nonneg_left r3 h0
    linarith only [a1, a2]
  have i1 : -inner ℝ (q 0 - η • (q 0 - q 3)) (cross q) ≤ R * K := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact mul_le_mul m1 h.both (norm_nonneg _) hR
  have i2 : -((1 - 2 * η) * inner ℝ (q 0 - q 3) k') ≤ ‖q 0 - q 3‖ * E := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    have habs : |1 - 2 * η| ≤ 1 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h0]⟩
    have a1 : |inner ℝ (q 0 - q 3) k'| ≤ ‖q 0 - q 3‖ * E :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left n2 (norm_nonneg _))
    have a2 := mul_le_mul habs a1 (abs_nonneg _) zero_le_one
    rwa [one_mul] at a2
  have s1 := pow_le_pow_left₀ (norm_nonneg _) n1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) n2 2
  linarith only [main, i1, i2, s1, s2]

end Four

/-! ## Section 2. The law of the words of fields with exchanged parts -/

section Letters

variable {η w β τ : ℝ}

/-- **THE WORDS OF TWO FIELDS AND OF THE TWO WITH EXCHANGED PARTS**: with `m` letters whose
    differences are at most `β` the four products are two elements and their mixtures, as long as
    `m β` is at most one. The errors carry the weight `w` of the parts. -/
def MixedWord (η w β τ : ℝ) (m : ℕ) (g : Fin 4 → SU2Group) (_ : ℝ) : Prop :=
  (m : ℝ) * β ≤ 1 → MixedAt η (w * (((m : ℝ) * β) ^ 2 + τ * ((m : ℝ) * β)))
    (7 * w * ((m : ℝ) * β) ^ 2) ((m : ℝ) * β) (quat4 g)

theorem norm_quat4 (g : Fin 4 → SU2Group) (i : Fin 4) : ‖quat4 g i‖ = 1 := by
  rw [quat4_apply, norm_quat]

/-- **EXCHANGED PARTS ARE A LAW OF WORDS.** -/
theorem wordLaw_mixed (h0 : 0 ≤ η) (h1 : η ≤ 1) (hw : η * (1 - η) ≤ w) (hw1 : w ≤ 1)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : WordLaw (MixedWord η w β τ) where
  one := fun _ ↦ by
    have e : quat4 (1 : Fin 4 → SU2Group) = 1 := map_one quat4
    rw [e, Nat.cast_zero, zero_mul]
    constructor
    · change ‖(1 : ℍ) - 1‖ ≤ 0
      rw [sub_self, norm_zero]
    · change ‖(1 : ℍ) - (1 - η • (1 - 1))‖ ≤ w * (0 ^ 2 + τ * 0)
      rw [sub_self, smul_zero, sub_zero, sub_self, norm_zero]
      exact le_of_eq (by ring)
    · change ‖(1 : ℍ) - (1 + η • (1 - 1))‖ ≤ w * (0 ^ 2 + τ * 0)
      rw [sub_self, smul_zero, add_zero, sub_self, norm_zero]
      exact le_of_eq (by ring)
    · change ‖(1 : ℍ) - 1 - 1 + 1‖ ≤ 7 * w * 0 ^ 2
      rw [sub_self, zero_sub, neg_add_cancel, norm_zero]
      exact le_of_eq (by ring)
  mul := fun {m m' g g' _ _} hg hg' hm ↦ by
    have hw0 : 0 ≤ w := (mul_nonneg h0 (sub_nonneg.mpr h1)).trans hw
    have e2 : ((m + m' : ℕ) : ℝ) * β = (m : ℝ) * β + (m' : ℝ) * β := by
      rw [Nat.cast_add, add_mul]
    have hm' : (m : ℝ) * β + (m' : ℝ) * β ≤ 1 := by
      rw [← e2]
      exact hm
    have x0 : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hβ
    have y0 : 0 ≤ (m' : ℝ) * β := mul_nonneg (Nat.cast_nonneg m') hβ
    have h2 := mixed_mul h0 h1 hw (norm_quat4 g) (norm_quat4 g')
      (hg (by linarith only [hm', y0])) (hg' (by linarith only [hm', x0]))
    have e : quat4 (g * g') = quat4 g * quat4 g' := map_mul quat4 g g'
    rw [e, e2]
    obtain ⟨x, hx⟩ : ∃ x, x = (m : ℝ) * β := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (m' : ℝ) * β := ⟨_, rfl⟩
    rw [← hx] at x0
    rw [← hy] at y0
    rw [← hx, ← hy] at h2 hm' ⊢
    have p0 : 0 ≤ w * (x * y) := mul_nonneg hw0 (mul_nonneg x0 y0)
    refine mixed_mono h2 ?_ ?_ le_rfl
    · have e3 : w * ((x + y) ^ 2 + τ * (x + y)) - (w * (x ^ 2 + τ * x) + w * (y ^ 2 + τ * y) +
          w * (x * y)) = w * (x * y) := by ring
      linarith only [e3, p0]
    · have a1 : x * (w * (y ^ 2 + τ * y)) ≤ 2 * (w * (x * y)) := by
        have h3 : y + τ ≤ 2 := by linarith only [hm', x0, hτ1]
        have h4 := mul_le_mul_of_nonneg_left h3 p0
        have e3 : x * (w * (y ^ 2 + τ * y)) = w * (x * y) * (y + τ) := by ring
        linarith only [h4, e3]
      have a2 : y * (w * (x ^ 2 + τ * x)) ≤ 2 * (w * (x * y)) := by
        have h3 : x + τ ≤ 2 := by linarith only [hm', y0, hτ1]
        have h4 := mul_le_mul_of_nonneg_left h3 p0
        have e3 : y * (w * (x ^ 2 + τ * x)) = w * (x * y) * (x + τ) := by ring
        linarith only [h4, e3]
      have a3 : w * (x ^ 2 + τ * x) * (w * (y ^ 2 + τ * y)) ≤ 4 * (w * (x * y)) := by
        have h3 : (x + τ) * (y + τ) ≤ 2 * 2 :=
          mul_le_mul (by linarith only [hm', y0, hτ1]) (by linarith only [hm', x0, hτ1])
            (add_nonneg y0 hτ) (by norm_num)
        have h4 : w * ((x + τ) * (y + τ)) ≤ 1 * (2 * 2) :=
          mul_le_mul hw1 h3 (mul_nonneg (add_nonneg x0 hτ) (add_nonneg y0 hτ)) zero_le_one
        have h5 := mul_le_mul_of_nonneg_left h4 p0
        have e3 : w * (x ^ 2 + τ * x) * (w * (y ^ 2 + τ * y)) =
            w * (x * y) * (w * ((x + τ) * (y + τ))) := by ring
        linarith only [h5, e3]
      have e4 : 7 * w * (x + y) ^ 2 = 7 * w * x ^ 2 + 7 * w * y ^ 2 + 14 * (w * (x * y)) := by
        ring
      rw [e4]
      linarith only [a1, a2, a3]
  inv := fun {m g _} hg hm ↦ by
    have e : quat4 g⁻¹ = fun i ↦ star (quat4 g i) := funext fun i ↦ quat_inv_star (g i)
    rw [e]
    exact mixed_star (hg hm)
  mono := fun {m m' _ _} hmm hg hm ↦ by
    have hw0 : 0 ≤ w := (mul_nonneg h0 (sub_nonneg.mpr h1)).trans hw
    have h2 : (m : ℝ) * β ≤ (m' : ℝ) * β := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmm) hβ
    have x0 : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hβ
    have h3 := pow_le_pow_left₀ x0 h2 2
    refine mixed_mono (hg (h2.trans hm)) ?_ ?_ h2
    · refine mul_le_mul_of_nonneg_left ?_ hw0
      exact add_le_add h3 (mul_le_mul_of_nonneg_left h2 hτ)
    · exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hw0)

/-- **ONE LINK WITH EXCHANGED PARTS.** Two elements within `β ≤ 1` of each other and the two with
    the parts `η'` exchanged are two points and their mixtures with any part `η` within `w τ`. -/
theorem mixed_letter {η' : ℝ} (h0 : 0 ≤ η') (h1 : η' ≤ 1) (hw : η' * (1 - η') ≤ w)
    (hη : |η' - η| ≤ w * τ) {x y : SU2Group} (hxy : ‖quat x - quat y‖ ≤ β) (hβ : β ≤ 1) (r : ℝ) :
    MixedWord η w β τ 1 ![x, swapped η' x y, swapped η' y x, y] r := by
  intro _
  have hw0 : 0 ≤ w := (mul_nonneg h0 (sub_nonneg.mpr h1)).trans hw
  have hyx : ‖quat y - quat x‖ ≤ β := by
    rw [norm_sub_rev]
    exact hxy
  rw [Nat.cast_one, one_mul]
  have e1 := quat_swapped h0 h1 (g₁ := x) (g₂ := y) (Or.inr (hxy.trans hβ))
  have e2 := quat_swapped h0 h1 (g₁ := y) (g₂ := x) (Or.inr (hyx.trans hβ))
  have e3 : quat4 ![x, swapped η' x y, swapped η' y x, y] =
      ![quat x, part η' (quat x) (quat y), part η' (quat y) (quat x), quat y] := by
    funext i
    fin_cases i
    · rfl
    · exact e1
    · exact e2
    · rfl
  rw [e3]
  have nX := norm_quat x
  have nY := norm_quat y
  obtain ⟨X, hX⟩ : ∃ X, X = quat x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = quat y := ⟨_, rfl⟩
  rw [← hX] at nX
  rw [← hY] at nY
  rw [← hX, ← hY] at hxy hyx ⊢
  have near : ∀ {a b : ℍ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖a - b‖ ≤ β →
      ‖part η' a b - chord η' a b‖ ≤ w * β ^ 2 := by
    intro a b ha hb hab
    have h2 := le_norm_chord ha hb h0 h1 (hab.trans hβ)
    have h3 : 0 < ‖chord η' a b‖ := by linarith only [h2]
    have h4 : ‖part η' a b - chord η' a b‖ = 1 - ‖chord η' a b‖ :=
      norm_unit_sub h3 (norm_chord_le ha hb h0 h1)
    rw [h4]
    exact (one_sub_norm_chord_le ha hb h0 h1).trans
      (mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hab 2) (sq_nonneg _) hw0)
  have p1 := near nX nY hxy
  have p2 := near nY nX hyx
  have p3 : ‖(η' - η) • (X - Y)‖ ≤ w * τ * β := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hη hxy (norm_nonneg _) ((abs_nonneg _).trans hη)
  have b0 : 0 ≤ w * β ^ 2 := mul_nonneg hw0 (sq_nonneg β)
  constructor
  · exact hxy
  · change ‖part η' X Y - (X - η • (X - Y))‖ ≤ _
    have e : part η' X Y - (X - η • (X - Y)) =
        part η' X Y - chord η' X Y - (η' - η) • (X - Y) := by
      unfold chord
      module
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add p1 p3).trans (le_of_eq ?_))
    ring
  · change ‖part η' Y X - (Y + η • (X - Y))‖ ≤ _
    have e : part η' Y X - (Y + η • (X - Y)) =
        part η' Y X - chord η' Y X + (η' - η) • (X - Y) := by
      unfold chord
      module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add p2 p3).trans (le_of_eq ?_))
    ring
  · change ‖X - part η' X Y - part η' Y X + Y‖ ≤ _
    have e : X - part η' X Y - part η' Y X + Y =
        -(part η' X Y - chord η' X Y) - (part η' Y X - chord η' Y X) := by
      unfold chord
      module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith only [p1, p2, b0]

end Letters

/-! ## Section 3. The rows of two fields and of the two with exchanged parts -/

section Rows

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group} {η w β τ G : ℝ}
  {p : (Fin 4 → Bool) × Site4D N}

/-- **THE TWO FIELDS AND THE TWO WITH EXCHANGED PARTS**, as one field of four values. -/
def exchanged (e : Site4D N → ℝ) (U₁ U₂ : Link4D N → SU2Group) (l : Link4D N) :
    Fin 4 → SU2Group := ![U₁ l, swapField e U₁ U₂ l, swapField e U₂ U₁ l, U₂ l]

/-- **THE PARTS NEAR ONE PLACE**: on the links of a set the parts `e` lie between zero and one,
    their weights `e (1 - e)` are at most `w`, they are within `w τ` of one number `η`, and the two
    fields are within `β` of each other. -/
structure Parts (e : Site4D N → ℝ) (U₁ U₂ : Link4D N → SU2Group) (A : Set (Link4D N))
    (η w β τ : ℝ) : Prop where
  /-- The parts are not negative. -/
  low : ∀ l ∈ A, 0 ≤ e l.1
  /-- The parts are at most one. -/
  high : ∀ l ∈ A, e l.1 ≤ 1
  /-- The weights of the parts. -/
  weight : ∀ l ∈ A, e l.1 * (1 - e l.1) ≤ w
  /-- The parts change slowly. -/
  slow : ∀ l ∈ A, |e l.1 - η| ≤ w * τ
  /-- The two fields are near each other. -/
  near : ∀ l ∈ A, ‖quat (U₁ l) - quat (U₂ l)‖ ≤ β

theorem parts_mono {A B : Set (Link4D N)} (h : Parts e U₁ U₂ A η w β τ) (hB : B ⊆ A) :
    Parts e U₁ U₂ B η w β τ :=
  ⟨fun l hl ↦ h.low l (hB hl), fun l hl ↦ h.high l (hB hl), fun l hl ↦ h.weight l (hB hl),
    fun l hl ↦ h.slow l (hB hl), fun l hl ↦ h.near l (hB hl)⟩

/-- **THE ROWS OF THE FIELDS WITH EXCHANGED PARTS ARE THE MIXTURES OF THE TWO ROWS**, all in the
    gauge of the comb of the row, up to errors with the weight of the parts in front. Only the
    links that the move reads count. -/
theorem rows_mixed (hc : Inside c) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hw : η * (1 - η) ≤ w) (hw1 : w ≤ 1) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hG : G = ((17 * n : ℕ) : ℝ) * β) (hG1 : G ≤ 1)
    (h : Parts e U₁ U₂ (movedLink p.1 p.2 '' boxSet (0 : Site4D N) n) η w β τ) (r : α) :
    MixedAt η ((∑ q, |c r q|) * (w * (G ^ 2 + τ * G))) ((∑ q, |c r q|) * (7 * w * G ^ 2))
      ((∑ q, |c r q|) * G)
      fun i ↦ boxRow b c (pullBack (isoMap p.1 p.2) (fieldOf (exchanged e U₁ U₂) i)) r := by
  classical
  subst hG
  have hβ1 : β ≤ 1 := by
    have h2 : (1 : ℝ) ≤ ((17 * n : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 hβ
    rw [one_mul] at h3
    exact h3.trans hG1
  obtain ⟨V, hV⟩ : ∃ V : Link4D N → Fin 4 → SU2Group, ∀ l, V l =
      if l ∈ movedLink p.1 p.2 '' boxSet (0 : Site4D N) n then exchanged e U₁ U₂ l else 1 :=
    ⟨_, fun _ ↦ rfl⟩
  have L := wordLaw_mixed h0 h1 hw hw1 hβ hτ hτ1
  have letters : ∀ l, MixedWord η w β τ 1 (V l) ((fun _ : Link4D N ↦ (0 : ℝ)) l) := by
    intro l
    rw [hV]
    split_ifs with hl
    · exact mixed_letter (h.low l hl) (h.high l hl) (h.weight l hl) (h.slow l hl) (h.near l hl)
        hβ1 _
    · exact L.mono (Nat.zero_le 1) L.one
  have rows : ∀ i, boxRow b c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r =
      boxRow b c (pullBack (isoMap p.1 p.2) (fieldOf (exchanged e U₁ U₂) i)) r := by
    intro i
    refine boxRow_congr hc (fun l hl ↦ pullBack_isoMap_congr p.1 p.2 ?_) r
    change V (movedLink p.1 p.2 l) i = exchanged e U₁ U₂ (movedLink p.1 p.2 l) i
    rw [hV, ite_eq_left (Set.mem_image_of_mem _ hl)]
  have e1 : (fun i ↦ boxRow b c
      (pullBack (isoMap p.1 p.2) (fieldOf (exchanged e U₁ U₂) i)) r) =
      ∑ q, c r q •
        (quat4 (combLink (pullBack (isoMap p.1 p.2) V) 0 (num (b r)) (num q.1) q.2) - 1) :=
    (funext fun i ↦ (rows i).symm).trans (fourRow_eq (w := b) (c := c) V p r)
  rw [e1]
  exact mixed_sum univ (c r) fun q _ ↦ mixed_sub_one (word_place L letters p (b r) q hG1)

variable [Fintype α]

/-- **THE SQUARES OF ONE MOVE UNDER THE EXCHANGE OF PARTS**: the squares of the two new fields are
    less than those of the two old ones by twice the weight of the part times the squares of the
    differences of the rows, up to errors. -/
theorem boxSquares_exchanged_le (hc : Inside c) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hw : η * (1 - η) ≤ w) (hw1 : w ≤ 1) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hG : G = ((17 * n : ℕ) : ℝ) * β) (hG1 : G ≤ 1)
    (h : Parts e U₁ U₂ (movedLink p.1 p.2 '' boxSet (0 : Site4D N) n) η w β τ) {R : α → ℝ}
    (r1 : ∀ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r‖ ≤ R r)
    (r2 : ∀ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ≤ R r) :
    boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₁ U₂)) +
        boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₂ U₁)) +
          2 * (η * (1 - η)) * ∑ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
            boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ^ 2 ≤
      boxSquares b c (pullBack (isoMap p.1 p.2) U₁) +
        boxSquares b c (pullBack (isoMap p.1 p.2) U₂) +
          ∑ r, (2 * (R r * ((∑ q, |c r q|) * (7 * w * G ^ 2))) +
            2 * (‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
              boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ *
                ((∑ q, |c r q|) * (w * (G ^ 2 + τ * G)))) +
              2 * ((∑ q, |c r q|) * (w * (G ^ 2 + τ * G))) ^ 2) := by
  unfold boxSquares
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  have h2 := sq_mixed_le
    (rows_mixed (b := b) hc h0 h1 hw hw1 hβ hτ hτ1 hn hG hG1 h r) h0 h1 (r1 r) (r2 r)
  have h3 : ‖boxRow b c (pullBack (isoMap p.1 p.2) (swapField e U₁ U₂)) r‖ ^ 2 +
      ‖boxRow b c (pullBack (isoMap p.1 p.2) (swapField e U₂ U₁)) r‖ ^ 2 +
        2 * (η * (1 - η)) * ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
          boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ^ 2 ≤
      ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r‖ ^ 2 +
        ‖boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ^ 2 +
          2 * (R r * ((∑ q, |c r q|) * (7 * w * G ^ 2))) +
            2 * (‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
              boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ *
                ((∑ q, |c r q|) * (w * (G ^ 2 + τ * G)))) +
              2 * ((∑ q, |c r q|) * (w * (G ^ 2 + τ * G))) ^ 2 := h2
  linarith only [h3]

/-- **THE GAIN OF ONE MOVE WHERE THE PARTS CHANGE SLOWLY**: with `η (1 - η)` for the weight itself,
    half of the gain stands after the errors, and all errors carry the same weight. -/
theorem boxSquares_exchanged_inner (hc : Inside c) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hG : G = ((17 * n : ℕ) : ℝ) * β)
    (hG1 : G ≤ 1) (h : Parts e U₁ U₂ (movedLink p.1 p.2 '' boxSet (0 : Site4D N) n) η
      (2 * (η * (1 - η))) β τ) {R : α → ℝ}
    (r1 : ∀ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r‖ ≤ R r)
    (r2 : ∀ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ≤ R r) :
    boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₁ U₂)) +
        boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₂ U₁)) +
          η * (1 - η) * ∑ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
            boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ^ 2 ≤
      boxSquares b c (pullBack (isoMap p.1 p.2) U₁) +
        boxSquares b c (pullBack (isoMap p.1 p.2) U₂) +
          η * (1 - η) * ∑ r, (28 * (R r * (∑ q, |c r q|) * G ^ 2) +
            6 * ((∑ q, |c r q|) * (G ^ 2 + τ * G)) ^ 2) := by
  have w0 : 0 ≤ η * (1 - η) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have w1 : η * (1 - η) ≤ 1 / 4 := by
    have h2 := sq_nonneg (1 - 2 * η)
    linarith only [h2]
  have main := boxSquares_exchanged_le (b := b) hc h0 h1 (w := 2 * (η * (1 - η)))
    (by linarith only [w0]) (by linarith only [w1]) hβ hτ hτ1 hn hG hG1 h r1 r2
  obtain ⟨D, hD⟩ : ∃ D : α → ℝ, ∀ r, D r = ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
      boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : α → ℝ, ∀ r, C r = ∑ q, |c r q| := ⟨_, fun _ ↦ rfl⟩
  simp only [← hD, ← hC] at main ⊢
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = η * (1 - η) := ⟨_, rfl⟩
  rw [← hw'] at main w0 w1 ⊢
  have key : ∑ r, (2 * (R r * (C r * (7 * (2 * w') * G ^ 2))) +
      2 * (D r * (C r * (2 * w' * (G ^ 2 + τ * G)))) +
        2 * (C r * (2 * w' * (G ^ 2 + τ * G))) ^ 2) ≤
      w' * ∑ r, D r ^ 2 + w' * ∑ r, (28 * (R r * C r * G ^ 2) +
        6 * (C r * (G ^ 2 + τ * G)) ^ 2) := by
    rw [← mul_add, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun r _ ↦ ?_
    obtain ⟨H, hH⟩ : ∃ H : ℝ, H = C r * (G ^ 2 + τ * G) := ⟨_, rfl⟩
    have e2 : C r * (2 * w' * (G ^ 2 + τ * G)) = 2 * w' * H := by
      rw [hH]
      ring
    rw [e2, ← hH]
    have a1 := mul_nonneg w0 (sq_nonneg (D r - 2 * H))
    have a2 := mul_nonneg (mul_nonneg w0 (sub_nonneg.mpr w1)) (sq_nonneg H)
    have e3 : w' * (D r ^ 2 + (28 * (R r * C r * G ^ 2) + 6 * H ^ 2)) -
        (2 * (R r * (C r * (7 * (2 * w') * G ^ 2))) + 2 * (D r * (2 * w' * H)) +
          2 * (2 * w' * H) ^ 2) =
        w' * (D r - 2 * H) ^ 2 + 8 * (w' * (1 / 4 - w') * H ^ 2) := by ring
    linarith only [a1, a2, e3]
  linarith only [main, key]

end Rows

end

end Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D
