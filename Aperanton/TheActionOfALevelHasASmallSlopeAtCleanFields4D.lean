/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D
import Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
/-!
# The action of a level has a small slope at clean fields

Namespace `Aperanton.TheActionOfALevelHasASmallSlopeAtCleanFields4D`.

## What it binds

Functions of the SU(2) link fields of a torus in four dimensions with the symmetries of the lattice,
the exchanges for one link and for a box, and small second differences near the unit field
(`SmallFour`, set 1222ud); among them the action of a level over its coupling (`LevelAction`, set
1222tw). Two fields that are clean at `T` in a box and differ inside it by at most `d` at every
link.

## What it proves

1. `crossOf_pairFour`: THE FIRST DIFFERENCE OF A FUNCTION IS A SECOND DIFFERENCE, over the four
   fields `U, U', U', U'`. `sizesNear_pair`: with the weights `1` and `T / d` of the two
   differences, all parts of the size of these four fields near a site are of the order `T`.
2. `abs_sub_le_of_smallFour`: THE SLOPE AT CLEAN FIELDS. The difference of the two values is at most
   `slopeNumber` times `T d` for each site where the fields differ, up to the exchanges.
3. `SlopeAtClean`: the same as a property of an action, in a box anywhere on the torus.
   `smallFour_action`: the action of a level itself has small second differences near the unit
   field. `slopeAtClean_of_levelAction`: THE ACTION OF A LEVEL HAS A SLOPE AT CLEAN FIELDS.

## The proof

Set 1222ud bounds a second difference by a sum over the sites near the change of the product of the
two numbers near the unit field with `s ^ 2 / (a b)`, `s` the size of the four fields there with the
weights `a`, `b`. For `U, U', U', U'` both first differences and the second one have the size `d`,
so `a = 1` and `b = T / d` give `s` of the order `T` and `s ^ 2 / (a b)` of the order `T d`. For the
action of a level the form at the unit field is bounded by the linear forms of the level, and the
change of the second derivatives by the class.

## The row

A small ball round a clean field has nearly the weight of its centre once the action has a slope
there. This is what the chance of a pair that can save asks of the action of a level; for Wilson's
energy the same bound holds at every field (root 3009).

## The constants at the values the hypotheses force

`slopeNumber l H₀ H₁ T` is `26244 l ^ 4 (1872 l) ^ 2 (H₀ + 1872 l T H₁)`, a power of the cell, and
the product `H T d` stands beside the volume of the change. With `d` a high negative power of the
side of a step it is as small as one asks. The hypothesis `936 l T ≤ 1` holds for `T` an inverse
power of the logarithm of the side.

## The controls

Equal fields are left out by `0 < d`; as `d` goes to zero the bound goes to the error of the
exchanges alone. The forged claim leaves the weight of the second difference out of the size of the
four fields.

## The field it works towards

The chance of a pair that can save over the action of a level at every outside, and with it the
exchange of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`quat_mul_sub_le`; `norm_quat_inv_sub`; `norm_loop_sub_le`; `pairFour`; `crossOf_pairFour`;
`fourSize_pair_le`; `sizesNear_pair`; `slopeNumber`; `fourDensity_pair`; `abs_sub_le_of_smallFour`;
`SlopeAtClean`; `card_placeBox_le`; `placeBox_subset_heightBox`; `moveSum_empty`; `rowEnergy_empty`;
`abs_unitForm_le`; `smallFour_action`; `slopeAtClean_of_levelAction`.

## The domain of the statements

Tori whose sides are multiples of the period of the run through the box, SU(2), fields that are
clean in a box anywhere on the torus, changes that keep the margin of three cells from its walls.
-/

set_option autoImplicit false

namespace Aperanton.TheActionOfALevelHasASmallSlopeAtCleanFields4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom pt)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.MovingMirror4D (loop)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2)
open Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D (exchangeError)
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
open Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
open Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D
open Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D (place_of_mem)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
open Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
  (FourCoordinates)
open Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
  (smallFour_sub_squares)

/-! ## Section 1. The first difference of a function as a second difference -/

section Pair

/-- A product of two group elements against another one. -/
theorem quat_mul_sub_le (g h g' h' : SU2Group) :
    ‖quat (g * h) - quat (g' * h')‖ ≤ ‖quat g - quat g'‖ + ‖quat h - quat h'‖ := by
  have e : quat (g * h) - quat (g' * h') =
      (quat g - quat g') * quat h + quat g' * (quat h - quat h') := by
    rw [quat_mul, quat_mul, sub_mul, mul_sub, sub_add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul]

/-- The inverses of two group elements have the same distance. -/
theorem norm_quat_inv_sub (g h : SU2Group) : ‖quat g⁻¹ - quat h⁻¹‖ = ‖quat g - quat h‖ := by
  rw [quat_inv_star, quat_inv_star, ← star_sub, Quaternion.norm_star]

variable {N : Fin 4 → ℕ} {U U' : Link4D N → SU2Group} {d T : ℝ}

/-- The products of two fields round one square. -/
theorem norm_loop_sub_le (h : ∀ e, ‖quat (U e) - quat (U' e)‖ ≤ d) (y : Site4D N) (μ ν : Fin 4) :
    ‖quat (loop U y μ ν) - quat (loop U' y μ ν)‖ ≤ 4 * d := by
  change ‖quat (U (y, μ) * U (shiftSite4D y μ, ν) * (U (shiftSite4D y ν, μ))⁻¹ * (U (y, ν))⁻¹) -
    quat (U' (y, μ) * U' (shiftSite4D y μ, ν) * (U' (shiftSite4D y ν, μ))⁻¹ *
      (U' (y, ν))⁻¹)‖ ≤ _
  have h1 := quat_mul_sub_le (U (y, μ) * U (shiftSite4D y μ, ν) * (U (shiftSite4D y ν, μ))⁻¹)
    (U (y, ν))⁻¹ (U' (y, μ) * U' (shiftSite4D y μ, ν) * (U' (shiftSite4D y ν, μ))⁻¹)
      (U' (y, ν))⁻¹
  have h2 := quat_mul_sub_le (U (y, μ) * U (shiftSite4D y μ, ν)) (U (shiftSite4D y ν, μ))⁻¹
    (U' (y, μ) * U' (shiftSite4D y μ, ν)) (U' (shiftSite4D y ν, μ))⁻¹
  have h3 := quat_mul_sub_le (U (y, μ)) (U (shiftSite4D y μ, ν)) (U' (y, μ))
    (U' (shiftSite4D y μ, ν))
  rw [norm_quat_inv_sub] at h1 h2
  linarith only [h1, h2, h3, h (y, μ), h (shiftSite4D y μ, ν), h (shiftSite4D y ν, μ), h (y, ν)]

/-- **(1) `pairFour`.** Two fields as four: the first at one corner of the parallelogram, the second
    at the three others. -/
def pairFour (U U' : Link4D N → SU2Group) (e : Link4D N) : Fin 4 → SU2Group :=
  ![U e, U' e, U' e, U' e]

/-- **(1) `crossOf_pairFour`.** THE FIRST DIFFERENCE OF A FUNCTION IS A SECOND DIFFERENCE. -/
theorem crossOf_pairFour (Φ : (Link4D N → SU2Group) → ℝ) (U U' : Link4D N → SU2Group) :
    crossOf Φ (pairFour U U') = Φ U - Φ U' := by
  have h0 : fieldOf (pairFour U U') 0 = U := rfl
  have h1 : fieldOf (pairFour U U') 1 = U' := rfl
  have h2 : fieldOf (pairFour U U') 2 = U' := rfl
  have h3 : fieldOf (pairFour U U') 3 = U' := rfl
  change Φ (fieldOf (pairFour U U') 0) - Φ (fieldOf (pairFour U U') 1) -
    Φ (fieldOf (pairFour U U') 2) + Φ (fieldOf (pairFour U U') 3) = _
  rw [h0, h1, h2, h3]
  ring

/-- The size of four points of which the last three are one. -/
theorem fourSize_pair_le {x y : ℍ} {b : ℝ} (hb : 0 ≤ b) (h1 : ‖x‖ ≤ T) (h2 : ‖y‖ ≤ T)
    (h3 : ‖x - y‖ ≤ d) {q : Fin 4 → ℍ} (q0 : q 0 = x) (q1 : q 1 = y) (q2 : q 2 = y)
    (q3 : q 3 = y) : fourSize 1 b q ≤ T + (1 + 2 * b) * d := by
  have d0 : 0 ≤ d := (norm_nonneg _).trans h3
  have h4 : ‖y - x‖ ≤ d := by
    rw [norm_sub_rev]
    exact h3
  have t : topOf q ≤ T := max_le (max_le (by rw [q0]; exact h1) (by rw [q1]; exact h2))
    (max_le (by rw [q2]; exact h2) (by rw [q3]; exact h2))
  have f : firstOf q ≤ d := max_le (by rw [q1, q0]; exact h4)
    (by rw [q3, q2, sub_self, norm_zero]; exact d0)
  have g : secondOf q ≤ d := max_le (by rw [q2, q0]; exact h4)
    (by rw [q3, q1, sub_self, norm_zero]; exact d0)
  have c : ‖cross q‖ ≤ d := by
    change ‖q 0 - q 1 - q 2 + q 3‖ ≤ d
    rw [q0, q1, q2, q3, sub_add_cancel]
    exact h3
  have h5 := mul_le_mul_of_nonneg_left g hb
  have h6 := mul_le_mul_of_nonneg_left c hb
  unfold fourSize
  linarith only [t, f, h5, h6]

/-- **(1) `sizesNear_pair`.** THE SIZES OF THE FOUR FIELDS NEAR A SITE where the squares of the two
    fields are within `T` of one and their links within `d` of each other: with the weights `1` and
    `T / d` all four parts of the size are of the order `T`. -/
theorem sizesNear_pair {l : ℕ} {z : Site4D N} (d0 : 0 < d) (dT : d ≤ T)
    (hl : 936 * (l : ℝ) * T ≤ 1) (h : ∀ e, ‖quat (U e) - quat (U' e)‖ ≤ d)
    (hU : ∀ y μ ν, μ ≠ ν → Close l z y → Close l z (shiftSite4D y μ) →
      Close l z (shiftSite4D y ν) → Close l z (shiftSite4D (shiftSite4D y μ) ν) →
        offOne quatHom (loop U y μ ν) ≤ T ∧ offOne quatHom (loop U' y μ ν) ≤ T) :
    SizesNear l (pairFour U U') z 1 (T / d) (3 * T) (13 * T) := by
  have T0 : 0 < T := d0.trans_le dT
  have b0 : 0 ≤ T / d := div_nonneg T0.le d0.le
  have l0 : 0 ≤ (l : ℝ) * T := mul_nonneg (Nat.cast_nonneg l) T0.le
  have e1 : T / d * d = T := div_mul_cancel₀ T d0.ne'
  have e2 : ∀ x : ℝ, (1 + 2 * (T / d)) * (x * d) = x * (d + 2 * T) := fun x ↦ by
    linear_combination 2 * x * e1
  refine ⟨zero_lt_one, div_pos T0 d0, by linarith only [T0], by linarith only [T0],
    fun y ν _ _ ↦ ?_, fun y μ ν hμν h1 h2 h3 h4 ↦ ?_, by linarith only [hl, l0],
      by linarith only [hl]⟩
  · refine (fourSize_pair_le (x := quat (U (y, ν))) (y := quat (U' (y, ν))) b0 (norm_quat _).le
      (norm_quat _).le (h (y, ν)) rfl rfl rfl rfl).trans ?_
    have h1 := e2 1
    rw [one_mul, one_mul] at h1
    rw [h1]
    linarith only [dT]
  · obtain ⟨h5, h6⟩ := hU y μ ν hμν h1 h2 h3 h4
    have h7 : ‖quat (loop U y μ ν) - 1 - (quat (loop U' y μ ν) - 1)‖ ≤ 4 * d := by
      rw [sub_sub_sub_cancel_right]
      exact norm_loop_sub_le h y μ ν
    refine (fourSize_pair_le (x := quat (loop U y μ ν) - 1) (y := quat (loop U' y μ ν) - 1) b0 h5 h6
      h7 rfl rfl rfl rfl).trans ?_
    rw [e2]
    linarith only [dT]

end Pair

/-! ## Section 2. The slope of a function with small second differences -/

section Slope

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {l K : ℕ} {m r : Fin 4 → ℕ}

/-- **(2) `slopeNumber`.** The number of the slope: it reads the cell and the two numbers of the
    second differences near the unit field. -/
def slopeNumber (l : ℕ) (H₀ H₁ T : ℝ) : ℝ :=
  26244 * (l : ℝ) ^ 4 * ((H₀ + H₁ * (1872 * l * T)) * (1872 * l) ^ 2)

/-- The density of the second difference at the sizes of two fields. -/
theorem fourDensity_pair {H₀ H₁ T d : ℝ} (T0 : 0 < T) :
    26244 * (l : ℝ) ^ 4 * fourDensity l H₀ H₁ 1 (T / d) (13 * T) =
      slopeNumber l H₀ H₁ T * (T * d) := by
  have e1 : (T * T) / (T / d) = T * d := by
    rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ (T * d) T0.ne']
  have e2 : fourDensity l H₀ H₁ 1 (T / d) (13 * T) =
      (H₀ + H₁ * (1872 * l * T)) * (1872 * l) ^ 2 * ((T * T) / (T / d)) := by
    unfold fourDensity
    ring
  rw [e2, e1]
  unfold slopeNumber
  ring

/-- **(2) `abs_sub_le_of_smallFour`.** THE SLOPE OF A FUNCTION AT CLEAN FIELDS. Two fields clean at
    `T` in a box differ in its inner part only, by at most `d` at every link. For a function with
    the symmetries of a lattice, with the exchanges for one link and for a set of links and with
    small second differences near the unit field, the difference of the two values is at most
    `slopeNumber` times `T d` for each site where the fields differ, up to the errors of the
    exchanges. -/
theorem abs_sub_le_of_smallFour {t η η' : ℝ} (h0 : 0 ≤ t) (hη : 0 ≤ η) {D : ℕ} (hl : D + 1 ≤ l)
    (Tn : TileNumbers N l K m r) {Φ : (Link4D N → SU2Group) → ℝ}
    (hΦ : LinkExchange (offOne quatHom) (t + 4 * t) D η Φ)
    (hΦ' : BoxExchange (offOne quatHom) t D ((K + 1) * l) η' Φ)
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour Φ H₀ H₁ s₀) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    {U U' : Link4D N → SU2Group} {T d : ℝ} (Tt : T ≤ t)
    (hU : CleanOn (offOne quatHom) T (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn (offOne quatHom) T (heightBox N ((K + 1) * l)) U')
    {S : Finset (Site4D N)}
    (hin : ∀ z ∈ S, ∀ ν, z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1))
    (hnear : ∀ z ∈ S, ∀ y, Close l z y → y ∈ heightBox N ((K + 1) * l))
    (hS : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ S) (d0 : 0 < d) (dT : d ≤ T)
    (hd : ∀ e, ‖quat (U e) - quat (U' e)‖ ≤ d) (h1 : 936 * (l : ℝ) * T ≤ 1)
    (h2 : 1872 * (l : ℝ) * T ≤ s₀) :
    |Φ U - Φ U'| ≤ slopeNumber l H₀ H₁ T * (T * d) * S.card + 4 * exchangeError K l η η' := by
  have T0 : 0 < T := d0.trans_le dT
  have ht : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V := fun v V ↦ by
    rw [moveBy_eq_isoMap]
    exact hiso _ v V
  have cl : ∀ {W : Link4D N → SU2Group}, CleanOn (offOne quatHom) T (heightBox N ((K + 1) * l)) W →
      CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) W :=
    fun h x μ ν hne a1 a2 a3 a4 ↦ (h x μ ν hne a1 a2 a3 a4).trans Tt
  have dif : ∀ z ν, pairFour U U' (z, ν) 1 ≠ pairFour U U' (z, ν) 0 ∨
      pairFour U U' (z, ν) 3 ≠ pairFour U U' (z, ν) 2 → z ∈ S := by
    intro z ν h
    rcases h with h | h
    · exact hS z ν h
    · exact absurd rfl h
  have main := abs_crossOf_le (U := pairFour U U') (S := S) (a := fun _ ↦ 1) (b := fun _ ↦ T / d)
    (x := fun _ ↦ 3 * T) (s := fun _ ↦ 13 * T) h0 hη hl Tn hΦ hΦ' hg ht hiso hs hH₀ hH₁
    (fun i ↦ by
      have h3 : fieldOf (pairFour U U') i = U ∨ fieldOf (pairFour U U') i = U' := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
      rcases h3 with h3 | h3
      · rw [h3]
        exact cl hU
      · rw [h3]
        exact cl hU') (fun z ν h ↦ hin z (dif z ν h) ν) dif
    (fun z hz ↦ sizesNear_pair d0 dT h1 hd fun y μ ν hμν a1 a2 a3 a4 ↦
      ⟨hU y μ ν hμν (hnear z hz _ a1) (hnear z hz _ a2) (hnear z hz _ a3) (hnear z hz _ a4),
        hU' y μ ν hμν (hnear z hz _ a1) (hnear z hz _ a2) (hnear z hz _ a3) (hnear z hz _ a4)⟩)
    fun z _ ↦ by linarith only [h2]
  rw [crossOf_pairFour, sum_const, nsmul_eq_mul] at main
  have e1 : 26244 * (l : ℝ) ^ 4 * ((S.card : ℝ) * fourDensity l H₀ H₁ 1 (T / d) (13 * T)) =
      slopeNumber l H₀ H₁ T * (T * d) * S.card := by
    rw [← fourDensity_pair T0]
    ring
  rw [e1] at main
  unfold exchangeError
  refine main.trans (le_of_eq ?_)
  ring

end Slope

/-! ## Section 3. The action of a level -/

section Property

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **(3) `SlopeAtClean`.** AN ACTION WITH A SLOPE AT CLEAN FIELDS. If two fields are clean at `t`
    in a box of the side `T` anywhere on the torus and differ in a part of it that keeps the margin
    `R` from its walls, by at most `d ≤ t` at every link, then the two values of the action differ
    by at most `H t d` for each site of a box of the side `hi`, up to `E`. -/
def SlopeAtClean (F : (Link4D N → SU2Group) → ℝ) (t H E : ℝ) (R T : ℕ) : Prop :=
  ∀ (v : Site4D N) (lo hi : ℕ) (U U' : Link4D N → SU2Group) (d : ℝ), R ≤ lo → hi + R ≤ T →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U' →
    (∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ placeBox v lo hi) → 0 < d → d ≤ t →
    (∀ e, ‖quat (U e) - quat (U' e)‖ ≤ d) → |F U - F U'| ≤ H * (t * d) * (hi : ℝ) ^ 4 + E

omit [∀ μ, NeZero (N μ)] in
/-- The number of the sites of a box. -/
theorem card_placeBox_le (v : Site4D N) (lo hi : ℕ) {S : Finset (Site4D N)}
    (hS : ∀ z ∈ S, z ∈ placeBox v lo hi) : S.card ≤ hi ^ 4 := by
  classical
  have h1 : S ⊆ (Fintype.piFinset fun _ : Fin 4 ↦ range hi).image (pt v) := fun z hz ↦ by
    obtain ⟨a, ha, h2⟩ := place_of_mem (hS z hz)
    exact mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr fun μ ↦ mem_range.mpr (ha μ).2, h2.symm⟩
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_range]

omit [∀ μ, NeZero (N μ)] in
/-- A box of places is part of the box of the heights. -/
theorem placeBox_subset_heightBox {lo hi T : ℕ} (h : hi ≤ T + 1) :
    placeBox (0 : Site4D N) lo hi ⊆ heightBox N T := by
  intro z hz κ
  obtain ⟨a, ha, h1⟩ := hz κ
  refine ⟨(a : ℤ), ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr (by omega)⟩, ?_⟩
  rw [h1, Int.cast_natCast]
  exact zero_add _

/-- The sum of no squares over all moves. -/
theorem moveSum_empty {α : Type*} [Fintype α] [IsEmpty α] {n : ℕ} (w : α → Fin 4 → Fin n)
    (c : α → Place n → ℝ) (V : Link4D N → SU2Group) : moveSum (boxSquares w c) V = 0 := by
  unfold moveSum boxSquares
  exact sum_eq_zero fun p _ ↦ Fintype.sum_empty _

/-- The energy of no rows. -/
theorem rowEnergy_empty {α : Type*} [Fintype α] [IsEmpty α] {n : ℕ} (w : α → Fin 4 → Fin n)
    (c : α → Place n → ℝ) (A : Link4D N → ℝ) : rowEnergy w c A = 0 := by
  unfold rowEnergy
  exact sum_eq_zero fun p _ ↦ Fintype.sum_empty _

variable {β : Type*} [Fintype β] {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N}
  {δ C t ηe ηb R₀ h ε₁ : ℝ} {F : (Link4D N → SU2Group) → ℝ}

/-- **(3) `abs_unitForm_le`.** The form of the action of a level at the unit field is bounded, by
    the linear forms of the level. -/
theorem abs_unitForm_le {D P : ℕ} (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D P) (hδ : 0 < δ)
    (y : Link4D N × Fin dim2 → ℝ) :
    |unitForm F y| ≤ (4 * shell δ * C + ε₁) * ∑ i, y i ^ 2 := by
  have h1 := hF.near y
  have h2 : ∑ k, ∑ b, W b (fun e ↦ y (e, k)) ^ 2 ≤ 4 * shell δ * C * ∑ i, y i ^ 2 := by
    have h3 : ∑ i, y i ^ 2 = ∑ k, ∑ e, y (e, k) ^ 2 := Fintype.sum_prod_type_right _
    rw [h3, mul_sum]
    exact sum_le_sum fun k _ ↦ sum_sq_form_le hF.forms hδ fun e ↦ y (e, k)
  have h4 : 0 ≤ ∑ k, ∑ b, W b (fun e ↦ y (e, k)) ^ 2 :=
    sum_nonneg fun k _ ↦ sum_nonneg fun b _ ↦ sq_nonneg _
  have h5 := abs_le.mp h1
  rw [abs_le]
  constructor
  · linarith only [h5.1, h2, h4]
  · linarith only [h5.2, h2]

/-- **(3) `smallFour_action`.** THE ACTION OF A LEVEL HAS SMALL SECOND DIFFERENCES NEAR THE UNIT
    FIELD, with a number of the first order: nothing is subtracted. -/
theorem smallFour_action {D P : ℕ} (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D P) (hδ : 0 < δ)
    (hR : 0 < R₀) (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {Cx ρ₀ r₀ : ℝ} (hCx1 : 1 ≤ Cx)
    (hCx : FourCoordinates Cx ρ₀) (hr1 : 34 * r₀ ≤ 1) (hrρ : 3 * r₀ ≤ ρ₀)
    (hrR : 5 * (Cx * r₀) ≤ R₀)
    (hrf : 3 / 2 * r₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup) :
    SmallFour F (6 * Cx ^ 2 * (4 * shell δ * C + ε₁)) (33 * h * Cx ^ 3) r₀ := by
  obtain ⟨w, c, e0, e1⟩ : ∃ (w : Fin 0 → Fin 4 → Fin 1) (c : Fin 0 → Place 1 → ℝ),
      (∀ A : Link4D N → ℝ, rowEnergy w c A = 0) ∧
        ∀ V : Link4D N → SU2Group, moveSum (boxSquares w c) V = 0 :=
    ⟨Fin.elim0, Fin.elim0, fun A ↦ rowEnergy_empty _ _ A, fun V ↦ moveSum_empty _ _ V⟩
  have ε0 : 0 ≤ 4 * shell δ * C + ε₁ := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (shell_nonneg δ)) (forms_nonneg hF.forms)) hε₁
  have key := smallFour_sub_squares (w := w) (c := c) hCx1 hCx hF.gauge hF.smooth hF.rows hh0 ε0
    (fun y ↦ by
      rw [sum_congr rfl fun k _ ↦ e0 fun e ↦ y (e, k), sum_const_zero, sub_zero]
      exact abs_unitForm_le hF hδ y) (s₀ := r₀) (by linarith only [hr1]) hrρ hR.le hrR hrf le_rfl
        (by
          rw [Nat.mul_one, Nat.cast_ofNat]
          linarith only [hr1])
  have e2 : (fun V ↦ F V - moveSum (boxSquares w c) V) = F := funext fun V ↦ by
    rw [e1, sub_zero]
  rw [e2, Fintype.sum_empty, mul_zero, zero_mul, zero_mul, add_zero] at key
  exact key

/-- **(3) `slopeAtClean_of_levelAction`.** THE ACTION OF A LEVEL HAS A SLOPE AT CLEAN FIELDS in
    every box of the size `(K + 1) l` with the margin `3 l`: its number is `slopeNumber` at the
    bound of the form at the unit field and at the change of the second derivatives there. -/
theorem slopeAtClean_of_levelAction {D K l : ℕ} {mt r : Fin 4 → ℕ}
    (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D ((K + 1) * l)) (hδ : 0 < δ)
    (T : TileNumbers N l K mt r) (hl : D + 1 ≤ l) (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hR : 0 < R₀)
    (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {Cx ρ₀ r₀ : ℝ} (hCx1 : 1 ≤ Cx) (hCx : FourCoordinates Cx ρ₀)
    (hr1 : 34 * r₀ ≤ 1) (hrρ : 3 * r₀ ≤ ρ₀) (hrR : 5 * (Cx * r₀) ≤ R₀)
    (hrf : 3 / 2 * r₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup) {T₀ : ℝ} (hTt : T₀ ≤ t)
    (hTl : 936 * (l : ℝ) * T₀ ≤ 1) (hTr : 1872 * (l : ℝ) * T₀ ≤ r₀) :
    SlopeAtClean F T₀
      (slopeNumber l (6 * Cx ^ 2 * (4 * shell δ * C + ε₁)) (33 * h * Cx ^ 3) T₀)
        (4 * exchangeError K l ηe ηb) (3 * l) ((K + 1) * l) := by
  classical
  intro v lo hi U U' d hlo hhi hU hU' hch d0 dT hd
  have hFv : ∀ V, F (movedBy v V) = F V := by
    intro V
    have h1 := hF.move (fun _ ↦ true) v V
    rw [← moveBy_eq_isoMap, pullBack_moveBy] at h1
    exact h1
  have Cx0 : 0 ≤ Cx := zero_le_one.trans hCx1
  have hH₀ : 0 ≤ 6 * Cx ^ 2 * (4 * shell δ * C + ε₁) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cx)) (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (shell_nonneg δ)) (forms_nonneg hF.forms)) hε₁)
  have hH₁ : 0 ≤ 33 * h * Cx ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) hh0) (pow_nonneg Cx0 3)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site4D N), ∀ z, z ∈ S ↔ z ∈ placeBox (0 : Site4D N) lo hi :=
    ⟨univ.filter fun z ↦ z ∈ placeBox (0 : Site4D N) lo hi,
      fun z ↦ mem_filter.trans (and_iff_right (mem_univ z))⟩
  have main := abs_sub_le_of_smallFour (Φ := F) (U := movedBy v U) (U' := movedBy v U') (S := S)
    h0 hηe hl T hF.link hF.box hF.gauge hF.move
    (smallFour_action hF hδ hR hh0 hε₁ hCx1 hCx hr1 hrρ hrR hrf) hH₀ hH₁ hTt
    (cleanOn_movedBy hU) (cleanOn_movedBy hU')
    (fun z hz ν ↦ inner_of_place (by omega) (by omega) ((hS z).mp hz) ν)
    (fun z hz y hy ↦ placeBox_subset_heightBox (by omega)
      (mem_of_within (D := 2 * l) (by omega) ((hS z).mp hz) hy))
    (fun z ν h1 ↦ (hS z).mpr (mem_placeBox_add.mp (hch (z + v) ν h1))) d0 dT
    (fun e ↦ hd (e.1 + v, e.2)) hTl hTr
  rw [hFv, hFv] at main
  have h1 : (S.card : ℝ) ≤ (hi : ℝ) ^ 4 := by
    exact_mod_cast card_placeBox_le (0 : Site4D N) lo hi fun z hz ↦ (hS z).mp hz
  have T0 : 0 < T₀ := d0.trans_le dT
  have h2 : 0 ≤ slopeNumber l (6 * Cx ^ 2 * (4 * shell δ * C + ε₁)) (33 * h * Cx ^ 3) T₀ *
      (T₀ * d) := by
    unfold slopeNumber
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg l) 4))
      (mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ ?_)) (sq_nonneg _))) (mul_pos T0 d0).le
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg l)) T0.le
  exact main.trans (add_le_add (mul_le_mul_of_nonneg_left h1 h2) le_rfl)

end Property

end

end Aperanton.TheActionOfALevelHasASmallSlopeAtCleanFields4D
