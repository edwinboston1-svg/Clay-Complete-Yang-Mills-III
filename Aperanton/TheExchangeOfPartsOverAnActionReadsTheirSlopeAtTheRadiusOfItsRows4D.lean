/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D
/-!
# The exchange of parts over an action reads their slope at the radius of its rows

Namespace `Aperanton.TheExchangeOfPartsOverAnActionReadsTheirSlopeAtTheRadiusOfItsRows4D`.

## What it binds

An action `F` of the SU(2) link fields of a torus in four dimensions that is near its squares: less
the sum over all moves of the squares of weighted sums of the links of a box it has small second
differences near the unit field, and the squares see the differences of the plaquettes. Among them
is the action of a level over its coupling in the class of set 1222tw (`LevelAction`). Two clean
fields exchange the parts `e` and `1 - e`. The data of the sites (`PartsData`, set 1222uj) are given
twice: at a short radius `l₁` that holds the boxes of the rows, and over the cell `l` of the
exchange.

## What it proves

1. `sum_onSet_le`: the weighted differences of the plaquettes over a set of sites are read at the
   sites of the short radius and at the rim of the long one.
2. `two_radii_numbers`: the last step in numbers.
3. `exchanged_two_le`: AN ACTION NEAR ITS SQUARES FALLS WHEN TWO FIELDS EXCHANGE THEIR PARTS, WITH
   THE DATA AT TWO RADII. The squares read the slope of the parts and the difference of the links at
   the short radius alone. What the action is beside its squares reads them over the cell of the
   exchange, with its own number `thirdNumber`.
4. `ExchangesPartsTwo F t T₀ c₀ K₁ Q K₂ E l₁ l R T`: this as a property of an action that names its
   numbers and no form. `exchangesPartsTwo_of_levelAction`: THE ACTION OF A LEVEL HAS IT in every
   box of the size `(K + 1) l` with the margin `3 l`, anywhere on the torus.

## The proof

Set 1222uj splits the change of the action into that of its squares and that of the rest. The
estimate of the squares and the gain of the plaquettes hold at every radius that holds the box of
the rows; the estimate of the rest needs the cell. The gain is read at the sites of the short radius
and pays for the differences of the plaquettes over the long one, for the number of the third order
times the number of the sites of a cell is below the inverse of the numbers of the forms.

## The row

The closeness of two pairs that cannot save falls from the wall of a window at a rate that is the
inverse of the number `K₁` beside the slope of the parts. With one radius (set 1222uk) this number
holds a power of the cell `l`, which is the distance of the exchange of the finer level, so the
distance grows from level to level. With two radii `K₁` reads the short radius alone.

## The constants at the values the hypotheses force

The short radius has to hold boxes of the side `2 m₀ + 2 + k + 1`, where the rows fall as
`exp (-δ m₀)`: for a rest below a power of the cell `m₀` is a multiple of `log l`. So `K₁`, which is
`fourthNumber δ C m₀ k`, is a power of `log l`. The number `Q`, which is `thirdNumber l`, is as
small as the distance of the forms and the clean number make it: the hypothesis `hQ` asks it below
the inverse of `cellCount l` and of the numbers of the forms.

## The controls

For equal fields both sides agree up to the errors. With `l₁ = l` and one family of data the
statement is that of set 1222uk with `K₁ + Q` in the place of `K₁`. The forged claim leaves the
error of the exchanges out of the last step.

## The field it works towards

Two pairs that cannot save over the action of a level are one, at a rate that is the same at every
level, and with it the exchange of outsides at every level (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`sum_onSet_le`; `two_radii_numbers`; `exchanged_two_le`; `ExchangesPartsTwo`;
`exchangesPartsTwo_of_levelAction`.

## The domain of the statements

Tori whose sides are multiples of the period of the run through the box, SU(2), every action that is
a `LevelAction`, every place of the box on the torus, every short radius with
`2 m₀ + 2 + k + 1 ≤ 2 l₁`.
-/

set_option autoImplicit false

namespace Aperanton.TheExchangeOfPartsOverAnActionReadsTheirSlopeAtTheRadiusOfItsRows4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom)
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
  (swapField)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (SeesPlaquette)
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D (nearMoves)
open Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D (exchangeError)
open Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D
open Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
open Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
open Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
  (FourCoordinates)
open Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
  (smallFour_sub_squares)
open Aperanton.TheDifferenceOfTwoPlaquettesIsSeenByTheDifferencesOfTheRowsNearIt4D (gapError
  gapRest gapRest_nonneg)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D

open Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D

/-! ## Section 1. Two radii for the data of two fields that exchange their parts -/

section Action

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n m l l₁ K : ℕ} {mt r : Fin 4 → ℕ} {α : Type*}
  [Fintype α] {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {e : Site4D N → ℝ}
  {U₁ U₂ : Link4D N → SU2Group} {A₁ I₁ S₁ A I S : Finset (Site4D N)}
  {w₁ β₁ τ₁ q₁ w β τ q : Site4D N → ℝ} {T₀ : ℝ}
  {ω : Plaquette4D N → (Fin 4 → Bool) × Site4D N → α → ℝ} {τ' W C : ℝ}

/-- The weighted differences of the plaquettes at the sites of `S`, by those at the sites of a set
    `A₁` that holds `A`, and those at the sites of `S` that are not in `A`. -/
theorem sum_onSet_le (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hA : A ⊆ A₁) :
    ∑ P, onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      ∑ P, onSet A₁ (partWeight e) P.1 * plaqGap U₁ U₂ P +
        ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun P _ ↦ ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (plaqGap_nonneg U₁ U₂ P)
  have h1 := onSet_weight_nonneg h A₁ P.1
  have h2 := onSet_weight_nonneg h (S \ A) P.1
  by_cases hS : P.1 ∈ S
  · by_cases hP : P.1 ∈ A
    · rw [onSet_mem hS, onSet_mem (hA hP)]
      linarith only [h2]
    · rw [onSet_mem hS, onSet_mem (mem_sdiff.mpr ⟨hS, hP⟩)]
      linarith only [h1]
  · rw [onSet_notMem hS]
    exact add_nonneg h1 h2

/-- The last step of the exchange with two radii, in numbers. The letters are the sums of the two
    data and the numbers of the action. -/
theorem two_radii_numbers {f f' g₃ g₄ g₁ g₂ X X' Y Y₁ G J J₁ R R₁ R' R₁' B g a Q M Z ν C : ℝ}
    (hν : ν * C = 1) (ν0 : 0 < ν) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (J0 : 0 ≤ J₁)
    (R0 : 0 ≤ R) (B0 : 0 ≤ B) (g0 : 0 ≤ g) (a1 : 1 ≤ a) (Q0 : 0 ≤ Q) (R1 : 0 ≤ R₁')
    (R2 : 0 ≤ R') (r0 : X' ≤ X + Y)
    (r1 : f - g₃ + (f' - g₄) ≤ g₁ + g₂ + Q * (J + 8 * a * X' + 25 * a * R) + 4 * Z)
    (r2 : g₃ + g₄ + G ≤ M * J₁ + 304 * B * R₁)
    (r3 : X ≤ 16 * C * G + Y₁ + 12 * g * J₁) (r4 : Y₁ ≤ 24 * R₁') (r4' : Y ≤ 24 * R')
    (r5 : R₁ ≤ R₁') (r5' : R ≤ R') (hQ : 256 * C * (a * Q) ≤ 1) :
    f + f' + ν / 32 * X ≤ g₁ + g₂ + (M + ν * (1 + g)) * J₁ + Q * J +
      (304 * B + 3 * ν) * (R₁' + R') + 4 * Z := by
  have p1 : ν * X ≤ 16 * G + ν * Y₁ + 12 * (ν * g * J₁) := by
    have k := mul_le_mul_of_nonneg_left r3 ν0.le
    have k2 : ν * (16 * C * G + Y₁ + 12 * g * J₁) =
        16 * (ν * C) * G + ν * Y₁ + 12 * (ν * g * J₁) := by ring
    rw [k2, hν] at k
    linarith only [k]
  have aQ : 0 ≤ a * Q := mul_nonneg (zero_le_one.trans a1) Q0
  have p2 : 256 * (a * Q) ≤ ν := by
    have k := mul_le_mul_of_nonneg_left hQ ν0.le
    have k2 : ν * (256 * C * (a * Q)) = ν * C * (256 * (a * Q)) := by ring
    rw [k2, hν, one_mul, mul_one] at k
    exact k
  have p3 := mul_le_mul_of_nonneg_left r0 aQ
  have p4 := mul_le_mul_of_nonneg_right p2 (add_nonneg X0 Y0)
  have p6 := mul_le_mul_of_nonneg_right p2 R0
  have p7 := mul_le_mul_of_nonneg_left r4 ν0.le
  have p7' := mul_le_mul_of_nonneg_left r4' ν0.le
  have p8 := mul_le_mul_of_nonneg_left r5' ν0.le
  have p9 := mul_le_mul_of_nonneg_left r5 B0
  have q1 : 0 ≤ ν * J₁ := mul_nonneg ν0.le J0
  have q2 : 0 ≤ ν * g * J₁ := mul_nonneg (mul_nonneg ν0.le g0) J0
  have q3 : 0 ≤ ν * R₁' := mul_nonneg ν0.le R1
  have q4 : 0 ≤ ν * R' := mul_nonneg ν0.le R2
  have q5 : 0 ≤ B * R' := mul_nonneg B0 R2
  linarith only [r1, r2, p1, p3, p4, p6, p7, p7', p8, p9, q1, q2, q3, q4, q5]

/-- **TWO FIELDS EXCHANGE THEIR PARTS OVER AN ACTION NEAR ITS SQUARES, WITH THE DATA OF THE SITES AT
    TWO RADII.** The squares of the rows read the two fields and the parts at the radius `l₁` alone,
    which has to hold the boxes of the rows. What the action is beside its squares reads them over
    the cell `l` of the exchange, and stands with its own number, which is small. So the slope of
    the parts and the difference of the links over the larger radius enter with that small number
    only. -/
theorem exchanged_two_le (hc : Inside c) {t ζ ζ' : ℝ} (h0 : 0 ≤ t) (hζ : 0 ≤ ζ) {D : ℕ}
    (hD : n + 1 ≤ D) (hl : D + 1 ≤ l) (hn : 1 ≤ n) (hl₁ : 0 < l₁) (hn₁ : n ≤ 2 * l₁)
    (hm : m + 1 ≤ 2 * l₁) (T : TileNumbers N l K mt r) {F : (Link4D N → SU2Group) → ℝ}
    (hF : LinkExchange (offOne quatHom) (t + 4 * t) D ζ F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour (fun V ↦ F V - moveSum (boxSquares b c) V) H₀ H₁ s₀)
    (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁) (hτ : 0 ≤ τ') (hN : ∀ κ, 2 * m + 2 < N κ)
    (hω : ∀ P p a, 0 ≤ ω P p a)
    (hsee : ∀ P, SeesPlaquette b c (ω P) (nearMoves n m P) τ' P) (hW0 : 0 ≤ W)
    (hW : ∀ P, ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W) (hC0 : 0 < C)
    (hC : ∀ p a, ∑ P, ω P p a ≤ C) (hT0 : 0 ≤ T₀) (hT : 16 * T₀ ≤ 1)
    (hL : ((17 * n : ℕ) : ℝ) ^ 2 * T₀ ≤ 1) (hTl : 28800 * (l : ℝ) * T₀ ≤ 1)
    (hs0 : 57600 * (l : ℝ) * T₀ ≤ s₀) (hTt : 19 * T₀ ≤ t)
    (hE : gapError n m W τ' T₀ * (6 * (2 * (m : ℝ) + 2) ^ 4) ≤ 1 / 4)
    (hQ : 256 * C * (cellCount l * thirdNumber l H₀ H₁ T₀) ≤ 1)
    (h₁ : PartsData l₁ e U₁ U₂ A₁ I₁ S₁ w₁ β₁ τ₁ q₁ T₀)
    (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hA : A ⊆ A₁)
    (hU₁ : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U₁)
    (hU₂ : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U₂)
    (hin : ∀ z, e z ≠ 0 → ∀ ν, z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) :
    F (swapField e U₁ U₂) + F (swapField e U₂ U₁) +
        C⁻¹ / 32 * ∑ P, onSet A₁ (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      F U₁ + F U₂ + (224 * ((17 * n : ℕ) : ℝ) ^ 4 * rowMass b c + C⁻¹ * (1 + gapRest n m W τ')) *
          ∑ z ∈ I₁, partWeight e z * (β₁ z ^ 2 * siteSize (q₁ z) (β₁ z) (τ₁ z)) +
        thirdNumber l H₀ H₁ T₀ *
          ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
        (304 * rowMass b c + 3 * C⁻¹) * (∑ z ∈ S₁ \ A₁, w₁ z + ∑ z ∈ S \ A, w z) +
          4 * exchangeError K l ζ ζ' := by
  have hl0 : 0 < l := by omega
  have r1 := rest_exchanged_le hc h0 hζ hD hl T hF hF' hg hiso hs hH₀ hH₁ h hT0 hT hTl hs0 hTt hU₁
    hU₂ hin
  have r2 := moveSum_exchanged_le (b := b) hc hn hn₁ h₁ hT hL
  have r3 := gain_le (b := b) (ω := ω) hc hm hn h₁ hT hτ hN hω hsee hW0 hW hC hE
  have r4 := rim_gap_le hl₁ h₁ hT
  have r4' := rim_gap_le hl0 h hT
  have r0 := sum_onSet_le h hA
  have rim : ∀ {l : ℕ} {A I S : Finset (Site4D N)} {w β τ q : Site4D N → ℝ},
      PartsData l e U₁ U₂ A I S w β τ q T₀ → ∑ z ∈ S \ I, w z ≤ ∑ z ∈ S \ A, w z ∧
        0 ≤ ∑ z ∈ S \ I, w z := by
    intro l A I S w β τ q h
    have w0 : ∀ z ∈ S, 0 ≤ w z := fun z hz ↦ (data_weight h hz).1.le
    exact ⟨sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff (Finset.Subset.refl S) fun z hz ↦ (deep_mem h hz).1)
      fun z hz _ ↦ w0 z (mem_sdiff.mp hz).1, sum_nonneg fun z hz ↦ w0 z (mem_sdiff.mp hz).1⟩
  obtain ⟨r5, R1⟩ := rim h₁
  obtain ⟨r5', R0⟩ := rim h
  have J0 : 0 ≤ ∑ z ∈ I₁, partWeight e z * (β₁ z ^ 2 * siteSize (q₁ z) (β₁ z) (τ₁ z)) :=
    sum_nonneg fun z hz ↦ mul_nonneg (partWeight_nonneg h₁ z) (mul_nonneg (sq_nonneg _)
      ((h₁.size z (h₁.inner z hz)).trans (data_parts h₁ (h₁.inner z hz)).1))
  have X0 : 0 ≤ ∑ P, onSet A₁ (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    sum_nonneg fun P _ ↦ mul_nonneg (onSet_weight_nonneg h A₁ _) (plaqGap_nonneg _ _ _)
  have Y0 : 0 ≤ ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    sum_nonneg fun P _ ↦ mul_nonneg (onSet_weight_nonneg h _ _) (plaqGap_nonneg _ _ _)
  have Q0 : 0 ≤ thirdNumber l H₀ H₁ T₀ := by
    unfold thirdNumber
    positivity
  have key := two_radii_numbers
    (f := F (swapField e U₁ U₂) - moveSum (boxSquares b c) U₁ - moveSum (boxSquares b c) U₂)
    (f' := F (swapField e U₂ U₁)) (g₁ := F U₁ + F U₂)
    (g₂ := -moveSum (boxSquares b c) U₁ - moveSum (boxSquares b c) U₂)
    (g₃ := moveSum (boxSquares b c) (swapField e U₁ U₂) - moveSum (boxSquares b c) U₁ -
      moveSum (boxSquares b c) U₂) (g₄ := moveSum (boxSquares b c) (swapField e U₂ U₁))
    (M := 224 * ((17 * n : ℕ) : ℝ) ^ 4 * rowMass b c) (Z := exchangeError K l ζ ζ')
    (J := ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)))
    (inv_mul_cancel₀ hC0.ne') (inv_pos.mpr hC0) X0 Y0 J0 R0 rowMass_nonneg
    (gapRest_nonneg hW0 hτ) (one_le_cellCount l) Q0 (R1.trans r5) (R0.trans r5') r0
    (by linarith only [r1]) (by linarith only [r2]) r3 r4 r4' r5 r5' hQ
  linarith only [key]

end Action

/-! ## Section 2. The exchange with two radii as a property of an action -/

section Property

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **AN ACTION FALLS WHEN TWO CLEAN FIELDS EXCHANGE THEIR PARTS, READ AT TWO RADII**, with the
    numbers `c₀`, `K₁`, `Q`, `K₂`, `E` at the margin `R` in boxes of the size `T`, for sites of the
    number `T₀`. The data at the short radius `l₁` stand with `K₁`, those over the cell `l` of the
    exchange with `Q`; the gain is read at the sites of the set `A₁` of the short radius. -/
def ExchangesPartsTwo (F : (Link4D N → SU2Group) → ℝ) (t T₀ c₀ K₁ Q K₂ E : ℝ) (l₁ l R T : ℕ) :
    Prop :=
  ∀ (v : Site4D N) (lo hi : ℕ) (e : Site4D N → ℝ) (U₁ U₂ : Link4D N → SU2Group)
    (A₁ I₁ S₁ : Finset (Site4D N)) (w₁ β₁ τ₁ q₁ : Site4D N → ℝ) (A I S : Finset (Site4D N))
    (w β τ q : Site4D N → ℝ), R ≤ lo → hi + R ≤ T →
    PartsData l₁ e U₁ U₂ A₁ I₁ S₁ w₁ β₁ τ₁ q₁ T₀ → PartsData l e U₁ U₂ A I S w β τ q T₀ →
    A ⊆ A₁ → CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U₁ →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U₂ →
    (∀ z, e z ≠ 0 → z ∈ placeBox v lo hi) →
    F (swapField e U₁ U₂) + F (swapField e U₂ U₁) +
        c₀ * ∑ P, onSet A₁ (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      F U₁ + F U₂ +
        K₁ * ∑ z ∈ I₁, partWeight e z * (β₁ z ^ 2 * siteSize (q₁ z) (β₁ z) (τ₁ z)) +
          Q * ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
            K₂ * (∑ z ∈ S₁ \ A₁, w₁ z + ∑ z ∈ S \ A, w z) + E

end Property

/-! ## Section 3. The action of a level -/

section Level

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C t ηe ηb R₀ h ε₁ : ℝ}
  {F : (Link4D N → SU2Group) → ℝ}

/-- **THE ACTION OF A LEVEL FALLS WHEN TWO CLEAN FIELDS EXCHANGE THEIR PARTS, READ AT TWO
    RADII**, in every box of the size `(K + 1) l` with the margin `3 l`. The rows of a level fall
    at the rate `δ`, so a short radius `l₁`, which has to hold the boxes of the side `2 m₀ + 2`
    and what is `k` links round them, is enough for the squares; the cell `l` of the exchange
    enters with `thirdNumber` alone, which is as small as the distance of the forms and the clean
    number are. -/
theorem exchangesPartsTwo_of_levelAction {D K l l₁ m₀ k : ℕ} {mt r : Fin 4 → ℕ}
    (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D ((K + 1) * l)) (hδ : 0 < δ) (hC : 0 < C)
    (T : TileNumbers N l K mt r) (hD : 2 * m₀ + 2 + 1 ≤ D) (hl : D + 1 ≤ l) (hk : k ≤ l)
    (hl₁ : 2 * m₀ + 2 + k + 1 ≤ 2 * l₁) (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hR : 0 < R₀) (hh0 : 0 ≤ h)
    (hε₁ : 0 ≤ ε₁) {η : ℝ} (hη : 0 < η)
    {Cx ρ₀ r₀ : ℝ} (hCx1 : 1 ≤ Cx) (hCx : FourCoordinates Cx ρ₀) (hr1 : r₀ ≤ 1)
    (hrρ : 3 * r₀ ≤ ρ₀) (hrR : 5 * (Cx * r₀) ≤ R₀)
    (hrf : 3 / 2 * r₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (hrn : ((17 * (2 * m₀ + 2) : ℕ) : ℝ) * r₀ ≤ 1 / 2) {T₀ : ℝ} (hT0 : 0 ≤ T₀) (hT : 16 * T₀ ≤ 1)
    (hL : ((17 * (2 * m₀ + 2) : ℕ) : ℝ) ^ 2 * T₀ ≤ 1) (hTl : 28800 * (l : ℝ) * T₀ ≤ 1)
    (hTr : 57600 * (l : ℝ) * T₀ ≤ r₀) (hTt : 19 * T₀ ≤ t)
    (hE : gapError (2 * m₀ + 2) (2 * m₀ + 2 + k) (32 * (C * shell δ) ^ 2) (seeError δ C m₀ k) T₀ *
      (6 * (2 * ((2 * m₀ + 2 + k : ℕ) : ℝ) + 2) ^ 4) ≤ 1 / 4)
    (hQ : 256 * (192 * C * shell δ) * (cellCount l *
      thirdNumber l (firstRest δ C ε₁ η Cx m₀) (secondRest δ C h Cx m₀) T₀) ≤ 1) :
    ExchangesPartsTwo F t T₀ ((192 * C * shell δ)⁻¹ / 32) (fourthNumber δ C m₀ k)
      (thirdNumber l (firstRest δ C ε₁ η Cx m₀) (secondRest δ C h Cx m₀) T₀) (wallNumber δ C)
      (4 * exchangeError K l ηe ηb) l₁ l (3 * l) ((K + 1) * l) := by
  classical
  intro v lo hi e U₁ U₂ A₁ I₁ S₁ w₁ β₁ τ₁ q₁ A I S w β' τ q hlo hhi hP₁ hP hA hU₁ hU₂ hin
  have hf := hF.forms
  have hsh := shell_pos hδ
  have hN : ∀ μ, 2 * (2 * m₀ + 2 + k) + 2 < N μ := by
    intro μ
    have h1 := T.eight μ
    have h2 : 16 * l ≤ 2 * (2 * mt μ) * l := Nat.mul_le_mul_right l (by omega)
    rw [T.sides μ] at h2
    omega
  have hN1 : ∀ μ, 2 * m₀ + 2 ≤ N μ := fun μ ↦ by
    have h1 := hN μ
    omega
  have hN2 : ∀ μ, 2 * (2 * m₀ + 2 + k) < N μ := fun μ ↦ by
    have h1 := hN μ
    omega
  have hFv : ∀ V, F (movedBy v V) = F V := by
    intro V
    have h1 := hF.move (fun _ ↦ true) v V
    rw [← moveBy_eq_isoMap, pullBack_moveBy] at h1
    exact h1
  have hcard : (0 : ℝ) < 16 * Fintype.card (Site4D N) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨s₀, hs⟩ : ∃ s₀ : ℝ, s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1 := by
    refine ⟨(√(16 * (Fintype.card (Site4D N) : ℝ)))⁻¹, ?_⟩
    rw [inv_pow, Real.sq_sqrt hcard.le, inv_mul_cancel₀ (ne_of_gt hcard)]
  have hCx0 : 0 ≤ Cx := zero_le_one.trans hCx1
  have hrow0 : 0 ≤ rowError δ C m₀ := rowError_nonneg hf
  have hH₀ : 0 ≤ firstRest δ C ε₁ η Cx m₀ := by
    unfold firstRest formError
    positivity
  have hH₁ : 0 ≤ secondRest δ C h Cx m₀ := by
    unfold secondRest
    positivity
  have hsee0 : 0 ≤ seeError δ C m₀ k := by
    unfold seeError
    positivity
  have hin' : ∀ z, e (z + v) ≠ 0 → ∀ ν, z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1) := fun z h1 ν ↦
    inner_of_place (by omega) (by omega) (mem_placeBox_add.mp (hin (z + v) h1)) ν
  have hA' : movedSet v A ⊆ movedSet v A₁ := fun z hz ↦ mem_movedSet.mpr (hA (mem_movedSet.mp hz))
  have main := exchanged_two_le (b := starts β m₀) (c := levelRows W x s₀ m₀)
    (ω := nearWeight β δ C m₀) (m := 2 * m₀ + 2 + k) (τ' := seeError δ C m₀ k)
    (W := 32 * (C * shell δ) ^ 2) (C := 192 * C * shell δ) inside_boxCoeff h0 hηe hD hl (by omega)
    (by omega) (by omega) hl₁ T hF.link hF.box hF.gauge hF.move
    (smallFour_of_levelAction hF hδ hN1 hR hh0 hε₁ hη hCx1 hCx hr1 hrρ hrR hrf hrn hs) hH₀ hH₁
    hsee0 hN (fun P p b ↦ nearWeight_nonneg hC.le P p b)
    (fun P ↦ sees_of_levelForms hf hδ hN2 hs P) (by positivity)
    (fun P ↦ sum_nearWeight_sq_le hf hδ hN1 hs P _) (by positivity)
    (fun p b ↦ sum_nearWeight_plaq_le hδ hC.le univ p b) hT0 hT hL hTl hTr hTt hE hQ
    (partsData_movedBy v hP₁) (partsData_movedBy v hP) hA' (cleanOn_movedBy hU₁)
    (cleanOn_movedBy hU₂) hin'
  have f1 : F (swapField (fun z ↦ e (z + v)) (movedBy v U₁) (movedBy v U₂)) =
      F (swapField e U₁ U₂) := hFv (swapField e U₁ U₂)
  have f2 : F (swapField (fun z ↦ e (z + v)) (movedBy v U₂) (movedBy v U₁)) =
      F (swapField e U₂ U₁) := hFv (swapField e U₂ U₁)
  have g1 : ∑ P, onSet (movedSet v A₁) (partWeight fun z ↦ e (z + v)) P.1 *
      plaqGap (movedBy v U₁) (movedBy v U₂) P =
        ∑ P, onSet A₁ (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    sum_plaqGap_movedBy v A₁ (partWeight e) U₁ U₂
  have g2 : ∑ z ∈ movedSet v I₁, partWeight (fun z ↦ e (z + v)) z *
      (β₁ (z + v) ^ 2 * siteSize (q₁ (z + v)) (β₁ (z + v)) (τ₁ (z + v))) =
        ∑ z ∈ I₁, partWeight e z * (β₁ z ^ 2 * siteSize (q₁ z) (β₁ z) (τ₁ z)) :=
    sum_movedSet v I₁ fun z ↦ partWeight e z * (β₁ z ^ 2 * siteSize (q₁ z) (β₁ z) (τ₁ z))
  have g3 : ∑ z ∈ movedSet v I, partWeight (fun z ↦ e (z + v)) z *
      (β' (z + v) ^ 2 * siteSize (q (z + v)) (β' (z + v)) (τ (z + v))) =
        ∑ z ∈ I, partWeight e z * (β' z ^ 2 * siteSize (q z) (β' z) (τ z)) :=
    sum_movedSet v I fun z ↦ partWeight e z * (β' z ^ 2 * siteSize (q z) (β' z) (τ z))
  have g4 : ∑ z ∈ movedSet v S₁ \ movedSet v A₁, w₁ (z + v) = ∑ z ∈ S₁ \ A₁, w₁ z := by
    rw [movedSet_sdiff]
    exact sum_movedSet v (S₁ \ A₁) w₁
  have g5 : ∑ z ∈ movedSet v S \ movedSet v A, w (z + v) = ∑ z ∈ S \ A, w z := by
    rw [movedSet_sdiff]
    exact sum_movedSet v (S \ A) w
  rw [f1, f2, hFv U₁, hFv U₂, g1, g2, g3, g4, g5] at main
  refine main.trans ?_
  have hB := rowMass_level_le hf hδ hN1 hs
  obtain ⟨B, hBd⟩ : ∃ B, B = rowMass (starts β m₀) (levelRows W x s₀ m₀) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = massNumber δ C + C * shell δ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J =
      ∑ z ∈ I₁, partWeight e z * (β₁ z ^ 2 * siteSize (q₁ z) (β₁ z) (τ₁ z)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ z ∈ S₁ \ A₁, w₁ z + ∑ z ∈ S \ A, w z := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    exact sum_nonneg fun z hz ↦ mul_nonneg (partWeight_nonneg hP₁ z) (mul_nonneg (sq_nonneg _)
      ((hP₁.size z (hP₁.inner z hz)).trans (data_parts hP₁ (hP₁.inner z hz)).1))
  have Z0 : 0 ≤ Z := by
    rw [hZ]
    exact add_nonneg
      (sum_nonneg fun z hz ↦ (data_weight hP₁ (mem_sdiff.mp hz).1).1.le)
      (sum_nonneg fun z hz ↦ (data_weight hP (mem_sdiff.mp hz).1).1.le)
  unfold fourthNumber wallNumber
  rw [← hBd, ← hM] at hB
  rw [← hBd, ← hM, ← hJ, ← hZ]
  have p1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
    (by positivity : 0 ≤ 224 * ((17 * (2 * m₀ + 2) : ℕ) : ℝ) ^ 4)) J0
  have p2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
    (by norm_num : (0 : ℝ) ≤ 304)) Z0
  linarith only [p1, p2]

end Level

end

end Aperanton.TheExchangeOfPartsOverAnActionReadsTheirSlopeAtTheRadiusOfItsRows4D
