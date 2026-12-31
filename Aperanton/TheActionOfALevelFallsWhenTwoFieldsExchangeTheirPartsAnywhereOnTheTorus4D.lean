/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
/-!
# The action of a level falls when two fields exchange their parts anywhere on the torus

Namespace `Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D`.

## What it binds

The action `F` of a level over its coupling in the class of set 1222tw (`LevelAction`): linear forms
with numbers `δ`, `C`, the exchanges for one link and for a box, the symmetries of the lattice, the
rows of the second derivatives near the unit field that change by at most `h s`, and the form at the
unit field within `ε₁` of the squares of the linear forms. Two SU(2) link fields that are clean in a
box anywhere on the torus, and parts with the data of the sites (`PartsData`, set 1222uj).

## What it proves

1. `partsData_movedBy`: THE DATA MOVE WITH THE TORUS, and the weighted sums over the sites and the
   plaquettes stay the same (`sum_movedSet`, `sum_plaqGap_movedBy`).
2. `ExchangesParts F t T₀ c₀ K₁ K₂ E l R T`: AN ACTION FALLS WHEN TWO CLEAN FIELDS EXCHANGE THEIR
   PARTS, as a property of the action that names its numbers and no form.
3. `smallFour_of_levelAction`: THE REST OF A LEVEL. The action less its sum of squares has small
   second differences, with the numbers `firstRest` and `secondRest` of the level.
4. `exchangesParts_of_levelAction`: THE ACTION OF A LEVEL HAS THIS PROPERTY in every box of the size
   `(K + 1) l` with the margin `3 l`, with `1 / (6144 C shell δ)` of the weighted squares of the
   differences of the plaquettes, `fourthNumber` and `wallNumber` for the errors, and four times the
   error of the exchanges.

## The proof

The squares of the rows of a level near one box, summed over all moves, have the form of the action
at the unit field up to `formError` (set 1222tu), the rows see every plaquette with weights that
fall with the distance (set 1222tt), and set 1222uf bounds the second differences of what is left.
So the inequality of set 1222uj applies in the box at the origin, and the shift of the torus carries
it to every place.

## The row

The comparison of two pairs that cannot save asks this inequality of the action alone. The numbers
read the forms of the level and the side of the cell, and are free of the box, of the torus and of
the level.

## The constants at the values the hypotheses force

For the chain of block averages `C` is `4 * 10 ^ 21` and `δ` is `1.25 * 10 ^ (-24)`. The hypothesis
`hQ` asks the number of the third order to be below the inverse of `C shell δ` and of powers of the
cell: `firstRest` is the distance of the forms, `secondRest` stands beside `T₀`, and both are high
negative powers of the logarithm of the side of a step for large couplings.

## The controls

Equal fields: the two new fields are the old ones and both sides agree up to the errors. Parts that
vanish: the same. The forged claim leaves the number of the third order out.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`close_add`; `nearLinks_add`; `nearSquares_add`; `movedSet`; `mem_movedSet`; `movedSet_sdiff`;
`onSet_movedSet`; `sum_movedSet`; `sum_plaqGap_movedBy`; `partsData_movedBy`; `ExchangesParts`;
`shell_pos`; `smallFour_mono`; `rowMass_level_le`; `firstRest`; `secondRest`; `fourthNumber`;
`wallNumber`; `smallFour_of_levelAction`; `exchangesParts_of_levelAction`.

## The domain of the statements

Tori whose sides are multiples of the period of the run through the box, SU(2), every action that is
a `LevelAction`, every place of the box on the torus.
-/

set_option autoImplicit false

namespace Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D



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
  gapRest)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D

/-! ## Section 1. The data of two fields after a shift of the torus -/

section Shift

variable {N : Fin 4 → ℕ} {l : ℕ}

theorem close_add {y z : Site4D N} (h : Close l z y) (v : Site4D N) : Close l (z + v) (y + v) :=
  fun κ ↦ within_add (h κ) (v κ)

theorem nearLinks_add (v : Site4D N) {z : Site4D N} {k : Link4D N} (hk : k ∈ nearLinks l z) :
    (k.1 + v, k.2) ∈ nearLinks l (z + v) := by
  refine mem_nearLinks (close_add hk.1 v) ?_
  rw [shift_add_site]
  exact close_add hk.2 v

variable [∀ μ, NeZero (N μ)]

theorem nearSquares_add (v : Site4D N) {z : Site4D N} {P : Plaquette4D N}
    (hP : P ∈ nearSquares l z) : ((P.1 + v, P.2) : Plaquette4D N) ∈ nearSquares l (z + v) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_nearSquares.mp hP
  refine mem_nearSquares.mpr ⟨close_add h1 v, ?_, ?_, ?_⟩
  · change Close l (z + v) (shiftSite4D (P.1 + v) P.2.1.1)
    rw [shift_add_site]
    exact close_add h2 v
  · change Close l (z + v) (shiftSite4D (P.1 + v) P.2.1.2)
    rw [shift_add_site]
    exact close_add h3 v
  · change Close l (z + v) (shiftSite4D (shiftSite4D (P.1 + v) P.2.1.1) P.2.1.2)
    rw [shift_add_site, shift_add_site]
    exact close_add h4 v

/-- The sites that a shift takes into a set. -/
def movedSet (v : Site4D N) (T : Finset (Site4D N)) : Finset (Site4D N) :=
  univ.filter fun z ↦ z + v ∈ T

theorem mem_movedSet {v z : Site4D N} {T : Finset (Site4D N)} : z ∈ movedSet v T ↔ z + v ∈ T :=
  mem_filter.trans (and_iff_right (mem_univ z))

theorem movedSet_sdiff (v : Site4D N) (T T' : Finset (Site4D N)) :
    movedSet v T \ movedSet v T' = movedSet v (T \ T') := by
  ext z
  rw [mem_sdiff, mem_movedSet, mem_movedSet, mem_movedSet, mem_sdiff]

theorem onSet_movedSet (v : Site4D N) (T : Finset (Site4D N)) (f : Site4D N → ℝ) (z : Site4D N) :
    onSet (movedSet v T) (fun z ↦ f (z + v)) z = onSet T f (z + v) := by
  by_cases hz : z + v ∈ T
  · rw [onSet_mem hz]
    exact onSet_mem (mem_movedSet.mpr hz)
  · rw [onSet_notMem hz]
    exact onSet_notMem fun h ↦ hz (mem_movedSet.mp h)

theorem sum_movedSet (v : Site4D N) (T : Finset (Site4D N)) (f : Site4D N → ℝ) :
    ∑ z ∈ movedSet v T, f (z + v) = ∑ z ∈ T, f z := by
  have h1 : ∑ z, onSet (movedSet v T) (fun z ↦ f (z + v)) z =
      ∑ z ∈ movedSet v T, f (z + v) := sum_onSet _ _
  have h2 := sum_onSet T f
  rw [← h1, ← h2]
  exact (sum_congr rfl fun z _ ↦ onSet_movedSet v T f z).trans
    (Equiv.sum_comp (Equiv.addRight v) (onSet T f))

/-- The weighted differences of the plaquettes of two fields after a shift. -/
theorem sum_plaqGap_movedBy (v : Site4D N) (T : Finset (Site4D N)) (f : Site4D N → ℝ)
    (U₁ U₂ : Link4D N → SU2Group) :
    ∑ P, onSet (movedSet v T) (fun z ↦ f (z + v)) P.1 * plaqGap (movedBy v U₁) (movedBy v U₂) P =
      ∑ P, onSet T f P.1 * plaqGap U₁ U₂ P := by
  refine sum_nbij' (fun P ↦ (P.1 + v, P.2)) (fun P ↦ (P.1 - v, P.2)) (fun P _ ↦ mem_univ _)
    (fun P _ ↦ mem_univ _) (fun P _ ↦ Prod.ext (add_sub_cancel_right P.1 v) rfl)
    (fun P _ ↦ Prod.ext (sub_add_cancel P.1 v) rfl) fun P _ ↦ ?_
  change onSet (movedSet v T) (fun z ↦ f (z + v)) P.1 * plaqGap (movedBy v U₁) (movedBy v U₂) P =
    onSet T f (P.1 + v) * plaqGap U₁ U₂ (P.1 + v, P.2)
  rw [onSet_movedSet]
  unfold plaqGap
  rw [hol_movedBy, hol_movedBy]

variable {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group} {A I S : Finset (Site4D N)}
  {w β τ q : Site4D N → ℝ} {T₀ : ℝ}

/-- **THE DATA OF TWO FIELDS THAT EXCHANGE PARTS MOVE WITH THE TORUS.** -/
theorem partsData_movedBy (v : Site4D N) (h : PartsData l e U₁ U₂ A I S w β τ q T₀) :
    PartsData l (fun z ↦ e (z + v)) (movedBy v U₁) (movedBy v U₂) (movedSet v A) (movedSet v I)
      (movedSet v S) (fun z ↦ w (z + v)) (fun z ↦ β (z + v)) (fun z ↦ τ (z + v))
      (fun z ↦ q (z + v)) T₀ where
  low y := h.low (y + v)
  high y := h.high (y + v)
  deep _ hz _ hy := mem_movedSet.mpr (h.deep _ (mem_movedSet.mp hz) _ (close_add hy v))
  inner _ hz := mem_movedSet.mpr (h.inner _ (mem_movedSet.mp hz))
  pos _ hz := h.pos _ (mem_movedSet.mp hz)
  lt_one _ hz := h.lt_one _ (mem_movedSet.mp hz)
  weight _ hz := h.weight _ (mem_movedSet.mp hz)
  slow _ hz _ hy := h.slow _ (mem_movedSet.mp hz) _ (close_add hy v)
  rim_pos _ hz hI := h.rim_pos _ (mem_movedSet.mp hz) fun h1 ↦ hI (mem_movedSet.mpr h1)
  rim_le _ hz hI := h.rim_le _ (mem_movedSet.mp hz) fun h1 ↦ hI (mem_movedSet.mpr h1)
  rim _ hz hI _ hy := h.rim _ (mem_movedSet.mp hz) (fun h1 ↦ hI (mem_movedSet.mpr h1)) _
    (close_add hy v)
  off _ hz _ hy := h.off _ (fun h1 ↦ hz (mem_movedSet.mpr h1)) _ (close_add hy v)
  links _ hz _ hk := h.links _ (mem_movedSet.mp hz) _ (nearLinks_add v hk)
  one _ hz _ hP := by
    rw [hol_movedBy]
    exact h.one _ (mem_movedSet.mp hz) _ (nearSquares_add v hP)
  two _ hz _ hP := by
    rw [hol_movedBy]
    exact h.two _ (mem_movedSet.mp hz) _ (nearSquares_add v hP)
  dist _ hz := h.dist _ (mem_movedSet.mp hz)
  slope _ hz := h.slope _ (mem_movedSet.mp hz)
  size _ hz := h.size _ (mem_movedSet.mp hz)
  small _ hz := h.small _ (mem_movedSet.mp hz)

end Shift

/-! ## Section 2. The exchange of parts as a property of an action -/

section Property

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **AN ACTION FALLS WHEN TWO CLEAN FIELDS EXCHANGE THEIR PARTS**, with the numbers `c₀`, `K₁`,
    `K₂`, `E` at the margin `R` in boxes of the size `T`, for sites of the number `T₀` and cells of
    the side `l`. For two fields that are `t`-clean in a box and parts that vanish off a part of it
    with the margin `R` from its walls, the values at the two fields with exchanged parts, and `c₀`
    times the weighted squares of the differences of the plaquettes at the sites of `A`, are at
    most the values at the two fields, `K₁` times the terms of the fourth order at the inner sites,
    `K₂` times the weights of the other sites, and `E`. -/
def ExchangesParts (F : (Link4D N → SU2Group) → ℝ) (t T₀ c₀ K₁ K₂ E : ℝ) (l R T : ℕ) : Prop :=
  ∀ (v : Site4D N) (lo hi : ℕ) (e : Site4D N → ℝ) (U₁ U₂ : Link4D N → SU2Group)
    (A I S : Finset (Site4D N)) (w β τ q : Site4D N → ℝ), R ≤ lo → hi + R ≤ T →
    PartsData l e U₁ U₂ A I S w β τ q T₀ →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U₁ →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U₂ →
    (∀ z, e z ≠ 0 → z ∈ placeBox v lo hi) →
    F (swapField e U₁ U₂) + F (swapField e U₂ U₁) +
        c₀ * ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      F U₁ + F U₂ + K₁ *
          ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
        K₂ * ∑ z ∈ S \ A, w z + E

theorem shell_pos {γ : ℝ} (hγ : 0 < γ) : 0 < shell γ := by
  unfold shell
  have h1 : Real.exp (-(γ / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hγ])
  exact pow_pos (div_pos two_pos (sub_pos.mpr h1)) 4

/-- A larger number of the third order. -/
theorem smallFour_mono {Φ : (Link4D N → SU2Group) → ℝ} {H₀ H₁ H₁' s₀ : ℝ} (hH : H₁ ≤ H₁')
    (h : SmallFour Φ H₀ H₁ s₀) : SmallFour Φ H₀ H₁' s₀ := by
  intro V a b s ha hb hs hss hV
  refine (h V a b s ha hb hs hss hV).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hH hs
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h1])
    (sq_nonneg s)) (Nat.cast_nonneg _)

variable {β : Type*} [Fintype β] {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ}
  {m₀ : ℕ}

/-- The squares of the rows of a level and of their masses. -/
theorem rowMass_level_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ)
    {s₀ : ℝ} (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) :
    rowMass (starts β m₀) (levelRows W x s₀ m₀) ≤ massNumber δ C + C * shell δ := by
  unfold rowMass
  rw [sum_add_distrib]
  exact add_le_add (sum_sq_mass_le h hδ hN hs) (sum_sq_sum_abs_le h hδ hN hs)

/-- The number of the linear differences of the rest of a level: the distance of the quadratic form
    of the rows from that of the action, with the square of the number of the chart. -/
def firstRest (δ C ε₁ η Cx : ℝ) (m₀ : ℕ) : ℝ := 6 * Cx ^ 2 * formError δ C ε₁ η m₀

/-- The number of the third order of the rest of a level. -/
def secondRest (δ C h Cx : ℝ) (m₀ : ℕ) : ℝ :=
  33 * h * Cx ^ 3 + 4 * (C * shell δ) * (5 + 3 * Cx) ^ 2 * ((17 * (2 * m₀ + 2) : ℕ) : ℝ) ^ 3

/-- The number of the terms of the fourth order for a level. -/
def fourthNumber (δ C : ℝ) (m₀ k : ℕ) : ℝ :=
  224 * ((17 * (2 * m₀ + 2) : ℕ) : ℝ) ^ 4 * (massNumber δ C + C * shell δ) +
    (192 * C * shell δ)⁻¹ * (1 + gapRest (2 * m₀ + 2) (2 * m₀ + 2 + k) (32 * (C * shell δ) ^ 2)
      (seeError δ C m₀ k))

/-- The number of the weights of the wall for a level. -/
def wallNumber (δ C : ℝ) : ℝ := 304 * (massNumber δ C + C * shell δ) + 3 * (192 * C * shell δ)⁻¹

end Property

/-! ## Section 3. The action of a level -/

section Level

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C t ηe ηb R₀ h ε₁ : ℝ}
  {F : (Link4D N → SU2Group) → ℝ}

/-- **THE ACTION OF A LEVEL LESS ITS SQUARES HAS SMALL SECOND DIFFERENCES**, with the numbers of the
    level. -/
theorem smallFour_of_levelAction {D P m₀ : ℕ} (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D P)
    (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) (hR : 0 < R₀) (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {η : ℝ}
    (hη : 0 < η) {Cx ρ₀ r₀ : ℝ} (hCx1 : 1 ≤ Cx) (hCx : FourCoordinates Cx ρ₀) (hr1 : r₀ ≤ 1)
    (hrρ : 3 * r₀ ≤ ρ₀) (hrR : 5 * (Cx * r₀) ≤ R₀)
    (hrf : 3 / 2 * r₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (hrn : ((17 * (2 * m₀ + 2) : ℕ) : ℝ) * r₀ ≤ 1 / 2) {s₀ : ℝ}
    (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) :
    SmallFour (fun V ↦ F V - moveSum (boxSquares (starts β m₀) (levelRows W x s₀ m₀)) V)
      (firstRest δ C ε₁ η Cx m₀) (secondRest δ C h Cx m₀) r₀ := by
  have hL := hF.forms
  have hC := forms_nonneg hL
  have hsh := shell_nonneg δ
  have hCx0 : 0 ≤ Cx := zero_le_one.trans hCx1
  have hrow0 : 0 ≤ rowError δ C m₀ := rowError_nonneg hL
  have hform0 : 0 ≤ formError δ C ε₁ η m₀ := by
    unfold formError
    positivity
  have h1 := smallFour_sub_squares (w := starts β m₀) (c := levelRows W x s₀ m₀) hCx1 hCx hF.gauge
    hF.smooth hF.rows hh0 hform0
    (fun y ↦ unitForm_near_rows hL hδ hN hs hF.gauge hF.move hR hh0 hF.smooth hF.rows hF.near hε₁
      hη y) hr1 hrρ hR.le hrR hrf (by omega) hrn
  refine smallFour_mono ?_ h1
  unfold secondRest
  have h2 := mul_le_mul_of_nonneg_right (sum_sq_sum_abs_le hL hδ hN hs)
    (by positivity : 0 ≤ 4 * (5 + 3 * Cx) ^ 2 * ((17 * (2 * m₀ + 2) : ℕ) : ℝ) ^ 3)
  linarith only [h2]

/-- **THE ACTION OF A LEVEL FALLS WHEN TWO CLEAN FIELDS EXCHANGE THEIR PARTS**, in every box of the
    size `(K + 1) l` with the margin `3 l`. The multiple of the weighted squares of the differences
    of the plaquettes is `1 / (6144 C shell δ)`; the numbers of the errors are those of the forms of
    the level and see neither the box nor the torus. -/
theorem exchangesParts_of_levelAction {D K l m₀ k : ℕ} {mt r : Fin 4 → ℕ}
    (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D ((K + 1) * l)) (hδ : 0 < δ) (hC : 0 < C)
    (T : TileNumbers N l K mt r) (hD : 2 * m₀ + 2 + 1 ≤ D) (hl : D + 1 ≤ l) (hk : k ≤ l)
    (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hR : 0 < R₀) (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {η : ℝ} (hη : 0 < η)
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
    ExchangesParts F t T₀ ((192 * C * shell δ)⁻¹ / 32) (fourthNumber δ C m₀ k) (wallNumber δ C)
      (4 * exchangeError K l ηe ηb) l (3 * l) ((K + 1) * l) := by
  classical
  intro v lo hi e U₁ U₂ A I S w β' τ q hlo hhi hP hU₁ hU₂ hin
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
  have main := exchanged_le (b := starts β m₀) (c := levelRows W x s₀ m₀)
    (ω := nearWeight β δ C m₀) (m := 2 * m₀ + 2 + k) (τ' := seeError δ C m₀ k)
    (W := 32 * (C * shell δ) ^ 2) (C := 192 * C * shell δ) inside_boxCoeff h0 hηe hD hl (by omega)
    (by omega) T hF.link hF.box hF.gauge hF.move
    (smallFour_of_levelAction hF hδ hN1 hR hh0 hε₁ hη hCx1 hCx hr1 hrρ hrR hrf hrn hs) hH₀ hH₁
    hsee0 hN (fun P p b ↦ nearWeight_nonneg hC.le P p b)
    (fun P ↦ sees_of_levelForms hf hδ hN2 hs P) (by positivity)
    (fun P ↦ sum_nearWeight_sq_le hf hδ hN1 hs P _) (by positivity)
    (fun p b ↦ sum_nearWeight_plaq_le hδ hC.le univ p b) hT0 hT hL hTl hTr hTt hE hQ
    (partsData_movedBy v hP) (cleanOn_movedBy hU₁) (cleanOn_movedBy hU₂) hin'
  have f1 : F (swapField (fun z ↦ e (z + v)) (movedBy v U₁) (movedBy v U₂)) =
      F (swapField e U₁ U₂) := hFv (swapField e U₁ U₂)
  have f2 : F (swapField (fun z ↦ e (z + v)) (movedBy v U₂) (movedBy v U₁)) =
      F (swapField e U₂ U₁) := hFv (swapField e U₂ U₁)
  have g1 : ∑ P, onSet (movedSet v A) (partWeight fun z ↦ e (z + v)) P.1 *
      plaqGap (movedBy v U₁) (movedBy v U₂) P =
        ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    sum_plaqGap_movedBy v A (partWeight e) U₁ U₂
  have g2 : ∑ z ∈ movedSet v I, partWeight (fun z ↦ e (z + v)) z *
      (β' (z + v) ^ 2 * siteSize (q (z + v)) (β' (z + v)) (τ (z + v))) =
        ∑ z ∈ I, partWeight e z * (β' z ^ 2 * siteSize (q z) (β' z) (τ z)) :=
    sum_movedSet v I fun z ↦ partWeight e z * (β' z ^ 2 * siteSize (q z) (β' z) (τ z))
  have g3 : ∑ z ∈ movedSet v S \ movedSet v A, w (z + v) = ∑ z ∈ S \ A, w z := by
    rw [movedSet_sdiff]
    exact sum_movedSet v (S \ A) w
  rw [f1, f2, hFv U₁, hFv U₂, g1, g2, g3] at main
  refine main.trans ?_
  have hB := rowMass_level_le hf hδ hN1 hs
  obtain ⟨B, hBd⟩ : ∃ B, B = rowMass (starts β m₀) (levelRows W x s₀ m₀) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = massNumber δ C + C * shell δ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J =
      ∑ z ∈ I, partWeight e z * (β' z ^ 2 * siteSize (q z) (β' z) (τ z)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ z ∈ S \ A, w z := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    exact sum_nonneg fun z hz ↦ mul_nonneg (partWeight_nonneg hP z) (mul_nonneg (sq_nonneg _)
      ((hP.size z (hP.inner z hz)).trans (data_parts hP (hP.inner z hz)).1))
  have Z0 : 0 ≤ Z := by
    rw [hZ]
    exact sum_nonneg fun z hz ↦ (data_weight hP (mem_sdiff.mp hz).1).1.le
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

end Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D
