/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D
/-!
# The second difference of the action of a level is read off its plaquettes at two radii

Namespace `Aperanton.TheSecondDifferenceOfTheActionOfALevelIsReadOffItsPlaquettesAtTwoRadii4D`.

## What it binds

An action `F` of the SU(2) link fields of a torus in four dimensions, among them the action of a
level over its coupling in the class of set 1222tw (`LevelAction`), and four fields `U 0, …, U 3`
that are clean in a box. `crossOf F U` is `F (U 0) - F (U 1) - F (U 2) + F (U 3)`. The first
direction leads from `U 0` to `U 1` and from `U 2` to `U 3`, the second one from `U 0` to `U 2` and
from `U 1` to `U 3`. `FourNear l U z T D₁ D₂` collects the sizes near a site: the plaquettes are
within `T` of one, `D₁` and `D₂` bound their differences in the two directions, and the links enter
with the factor `48 l T`.

## What it proves

1. `sizesNear_of_fourNear`: these sizes with the weights `T / D₁` and `T / D₂` are the data of the
   calculus of four fields (sets 1222ua, 1222ud).
2. `abs_crossOf_squares_le`: THE SECOND DIFFERENCE OF THE SQUARES OF ALL MOVES is at most a number
   times the sum of `D₁ D₂` over the sites near a changed link.
3. `abs_crossOf_action_le`: THE SECOND DIFFERENCE OF AN ACTION NEAR ITS SQUARES, with the squares
   read at a short radius `l₁` that holds their boxes, and the rest over the cell `l` of the
   exchange.
4. `CrossAtClean F t T₀ K₃ Q₃ E l₁ l R T`: this as a property of an action that names its numbers
   and no form. `crossAtClean_of_levelAction`: THE ACTION OF A LEVEL HAS IT in every box of the size
   `(K + 1) l` with the margin `3 l`, anywhere on the torus.

## The proof

Four values of a quaternion are a ring with a size that weighs their differences (set 1222ua). In
the gauge of a comb the links of a box are products of plaquettes carried along walks (set 1222ub),
so every row of a move has the size `n l T` in this ring, and its square has the second difference
`(n l) ^ 2 D₁ D₂`. The rest of the action has small second differences near the unit field, and over
the cells of a box they are added by the tiles (set 1222ud).

## The row

The exchange of parts between two configurations near a least pair is carried out after one of them
is turned. The turn of the mixed configurations and the mixture of the turned ones differ by a
change of the links of the size of the slope of the parts times the turn, and this module bounds
what the action pays for it: a product of the curls and of the plaquettes times the links, in the
two directions.

## The constants at the values the hypotheses force

`squaresNumber n l₁ M = 256 (19584 n l₁) ^ 2 M` holds the side `n = 2 m₀ + 2` of the boxes, a
multiple of the logarithm of the cell, and `M`, a number of the forms: a power of the logarithm of
the cell. `restNumber l H₀ H₁ T₀` is `l ^ 6` times the second differences of the rest, as small as
the clean number and the distance of the forms make them. The errors of the exchange stand beside.

## The controls

For `U 1 = U 0` and `U 3 = U 2` the set of the sites is empty and both sides are the errors of the
exchange alone. The forged claim leaves out that the plaquettes near the site are below the clean
number: for the clean number zero the right side is zero and the left side is positive.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`abs_cross_sq_row_le`; `NearLoop`; `FourNear`; `weights_le`; `firstOf_sub_one`; `secondOf_sub_one`;
`cross_sub_one`; `sizesNear_of_fourNear`; `density_eq`; `moved_around`; `abs_cross_sq_moved_le`;
`Changed`; `cross_sq_moved_eq_zero`; `squaresNumber`; `abs_crossOf_squares_le`; `restNumber`;
`fourDensity_le`; `abs_crossOf_action_le`; `CrossData`; `CrossAtClean`; `nearLoop_add`;
`fourNear_movedBy`; `crossData_movedBy`; `fieldOf_movedBy`; `changed_movedBy`; `crossOf_movedBy`;
`crossAtClean_of_heightBox`; `abs_crossOf_level_le`; `crossAtClean_of_levelAction`.

## The domain of the statements

Tori whose sides are multiples of the period of the run through the box, SU(2), every action near
its squares with the two exchanges, among them the action of every level in the class of set 1222tw,
and every four fields that are clean in the box and part inside its margin.
-/

set_option autoImplicit false

namespace Aperanton.TheSecondDifferenceOfTheActionOfALevelIsReadOffItsPlaquettesAtTwoRadii4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.MovingMirror4D (loop)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt num
  shift_pt quatHom)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
open Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D
  (exists_gauge_size)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
open Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D (exchangeError)
open Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D
open Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
open Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
open Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
open Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
  (abs_cross_sq_sub_le fourSize_smul_le fourRow_eq cross_sum)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
open Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D

/-! ## Section 1. One square of a row over four fields near the unit field -/

section Row

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {a b : ℝ}

/-- **ONE SQUARE OVER FOUR FIELDS NEAR THE UNIT FIELD** has a second difference of the second order
    in the size of the four fields. -/
theorem abs_cross_sq_row_le (ha : 0 ≤ a) (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s)
    (hn : ((17 * n : ℕ) : ℝ) * s ≤ 1 / 2) {V : Link4D N → Fin 4 → SU2Group}
    (hV : ∀ e, fourSize a b (quat4 (V e) - 1) ≤ s) (p : (Fin 4 → Bool) × Site4D N) (r : α) :
    a * b * |cross fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2| ≤
      ((∑ q, |c r q|) * (4 * (((17 * n : ℕ) : ℝ) * s))) ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → ℍ,
      P = fun i ↦ boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r := ⟨_, rfl⟩
  have hS := ringSize_fourSize (A := ℍ) ha hb
  have hsm := fourSize_smul_le ha hb
  have h0 : a * b * |cross fun i ↦
      ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2| ≤
        fourSize a b P * fourSize a b P := by
    have k1 := abs_cross_sq_sub_le ha hb P 0
    have k2 : (cross fun i ↦ ‖(0 : Fin 4 → ℍ) i‖ ^ 2) = 0 := by
      have k3 : (fun i ↦ ‖(0 : Fin 4 → ℍ) i‖ ^ 2) = fun _ ↦ 0 := funext fun i ↦ by
        rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      rw [k3]
      unfold cross
      ring
    rw [k2, sub_zero, sub_zero, add_zero] at k1
    rw [hP] at k1 ⊢
    exact k1
  have h1 := size_row_sub_le (w := w) (c := c) hS hsm hs hn quat4 hV
    (fun e ↦ (fourSize_quat4_inv_sub a b (V e)).le.trans (hV e)) p r
  have h2 := size_rowForm_le (w := w) (c := c) hS hsm hs hV p r
  rw [← fourRow_eq V p r, ← hP] at h1
  obtain ⟨L, hL⟩ : ∃ L, L = rowForm w c p (fun e ↦ quat4 (V e) - 1) r := ⟨_, rfl⟩
  rw [← hL] at h1 h2
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((17 * n : ℕ) : ℝ) * s := ⟨_, rfl⟩
  rw [← hσ] at hn h1 h2 ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ q, |c r q| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact sum_nonneg fun q _ ↦ abs_nonneg _
  rw [← hM] at h1 h2 ⊢
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact mul_nonneg (Nat.cast_nonneg _) hs
  have d1 : fourSize a b P ≤ M * (4 * σ) := by
    have t1 := hS.add (P - L) L
    rw [sub_add_cancel] at t1
    have t2 : σ ^ 2 ≤ 1 / 2 * σ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn hσ0
    have t3 := mul_le_mul_of_nonneg_left t2 hM0
    have t4 := mul_nonneg hM0 hσ0
    linarith only [t1, t3, t4, h1, h2]
  have d0 := hS.nonneg P
  refine h0.trans ?_
  rw [sq]
  exact mul_le_mul d1 d1 d0 (d0.trans d1)

end Row

/-! ## Section 2. The differences of four fields near a site -/

section Near

variable {N : Fin 4 → ℕ} {l : ℕ}

/-- A square near a site: its two directions are different, and its corners are at most two cells
    from the site on every axis. -/
def NearLoop (l : ℕ) (z y : Site4D N) (μ ν : Fin 4) : Prop :=
  μ ≠ ν ∧ Close l z y ∧ Close l z (shiftSite4D y μ) ∧ Close l z (shiftSite4D y ν) ∧
    Close l z (shiftSite4D (shiftSite4D y μ) ν)

/-- **THE DIFFERENCES OF FOUR FIELDS NEAR A SITE.** The plaquettes near `z` are within `T` of one,
    their differences in the two directions are at most `D₁` and `D₂`, and their second difference
    is at most `D₁ D₂ / T`. The links enter with the factor `48 l T`: their differences are at most
    `D₁ / (48 l T)` and `D₂ / (48 l T)`, their second difference at most `D₁ D₂ / (48 l T ^ 2)`. -/
structure FourNear (l : ℕ) (U : Link4D N → Fin 4 → SU2Group) (z : Site4D N) (T D₁ D₂ : ℝ) :
    Prop where
  /-- The number of the plaquettes is positive. -/
  pos : 0 < T
  /-- The number of the first direction is positive. -/
  first : 0 < D₁
  /-- The number of the second direction is positive. -/
  second : 0 < D₂
  /-- The differences of the links in the first direction. -/
  links₁ : ∀ k ∈ nearLinks l z, 48 * l * T * firstOf (quat4 (U k)) ≤ D₁
  /-- The differences of the links in the second direction. -/
  links₂ : ∀ k ∈ nearLinks l z, 48 * l * T * secondOf (quat4 (U k)) ≤ D₂
  /-- The second differences of the links. -/
  links₃ : ∀ k ∈ nearLinks l z, 48 * l * T ^ 2 * ‖cross (quat4 (U k))‖ ≤ D₁ * D₂
  /-- The size of the plaquettes. -/
  size : ∀ y μ ν, NearLoop l z y μ ν → topOf (quat4 (loop U y μ ν) - 1) ≤ T
  /-- The differences of the plaquettes in the first direction. -/
  loops₁ : ∀ y μ ν, NearLoop l z y μ ν → firstOf (quat4 (loop U y μ ν)) ≤ D₁
  /-- The differences of the plaquettes in the second direction. -/
  loops₂ : ∀ y μ ν, NearLoop l z y μ ν → secondOf (quat4 (loop U y μ ν)) ≤ D₂
  /-- The second differences of the plaquettes. -/
  loops₃ : ∀ y μ ν, NearLoop l z y μ ν → T * ‖cross (quat4 (loop U y μ ν))‖ ≤ D₁ * D₂

/-- The weights `T / D₁` and `T / D₂` of the two directions. -/
theorem weights_le {T D₁ D₂ B u v w : ℝ} (h1 : 0 < D₁) (h2 : 0 < D₂) (hu : T * u ≤ B * D₁)
    (hv : T * v ≤ B * D₂) (hw : T ^ 2 * w ≤ B * (D₁ * D₂)) :
    T / D₁ * u + T / D₂ * v + T / D₁ * (T / D₂) * w ≤ 3 * B := by
  have k1 : T / D₁ * u ≤ B := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ h1).mpr hu
  have k2 : T / D₂ * v ≤ B := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ h2).mpr hv
  have k3 : T / D₁ * (T / D₂) * w ≤ B := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, ← sq]
    exact (div_le_iff₀ (mul_pos h1 h2)).mpr hw
  linarith only [k1, k2, k3]

theorem firstOf_sub_one (q : Fin 4 → ℍ) : firstOf (q - 1) = firstOf q := by
  unfold firstOf
  have h : ∀ i j, (q - 1) i - (q - 1) j = q i - q j := fun i j ↦ sub_sub_sub_cancel_right _ _ _
  rw [h, h]

theorem secondOf_sub_one (q : Fin 4 → ℍ) : secondOf (q - 1) = secondOf q := by
  unfold secondOf
  have h : ∀ i j, (q - 1) i - (q - 1) j = q i - q j := fun i j ↦ sub_sub_sub_cancel_right _ _ _
  rw [h, h]

theorem cross_sub_one (q : Fin 4 → ℍ) : cross (q - 1) = cross q := by
  change q 0 - 1 - (q 1 - 1) - (q 2 - 1) + (q 3 - 1) = q 0 - q 1 - q 2 + q 3
  abel

/-- **THE SIZES OF FOUR FIELDS FROM THEIR DIFFERENCES** (`SizesNear`), with the weights `T / D₁` and
    `T / D₂` of the two directions. -/
theorem sizesNear_of_fourNear (hl : 0 < l) {U : Link4D N → Fin 4 → SU2Group} {z : Site4D N}
    {T D₁ D₂ : ℝ} (h : FourNear l U z T D₁ D₂) (hT : 576 * (l : ℝ) * T ≤ 1) :
    SizesNear l U z (T / D₁) (T / D₂) (1 / (16 * (l : ℝ))) (4 * T) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have h48 : (0 : ℝ) < 48 * l := mul_pos (by norm_num) hl0
  have h16 : (0 : ℝ) < 16 * l := mul_pos (by norm_num) hl0
  have hTl : 0 < (l : ℝ) * T := mul_pos hl0 h.pos
  have share : ∀ {X Y : ℝ}, 48 * l * X ≤ Y → X ≤ 1 / (48 * l) * Y := fun hX ↦ by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ h48).mpr (by linarith only [hX])
  refine ⟨div_pos h.pos h.first, div_pos h.pos h.second, (one_div_pos.mpr h16).le,
    by linarith only [h.pos], fun y ν h1 h2 ↦ ?_, fun y μ ν hne h1 h2 h3 h4 ↦ ?_, ?_, ?_⟩
  · have hk : (y, ν) ∈ nearLinks l z := mem_nearLinks h1 h2
    have k1 : topOf (quat4 (U (y, ν))) ≤ 1 := topOf_le fun i ↦ (norm_quat (U (y, ν) i)).le
    have l1 : T * firstOf (quat4 (U (y, ν))) ≤ 1 / (48 * l) * D₁ :=
      share (by linarith only [h.links₁ _ hk])
    have l2 : T * secondOf (quat4 (U (y, ν))) ≤ 1 / (48 * l) * D₂ :=
      share (by linarith only [h.links₂ _ hk])
    have l3 : T ^ 2 * ‖cross (quat4 (U (y, ν)))‖ ≤ 1 / (48 * l) * (D₁ * D₂) :=
      share (by linarith only [h.links₃ _ hk])
    have k2 := weights_le h.first h.second l1 l2 l3
    have k3 : 3 * (1 / (48 * (l : ℝ))) = 1 / (16 * l) := by
      rw [mul_one_div, div_eq_div_iff h48.ne' h16.ne']
      ring
    rw [k3] at k2
    unfold fourSize
    linarith only [k1, k2]
  · have hy : NearLoop l z y μ ν := ⟨hne, h1, h2, h3, h4⟩
    have k2 := weights_le (T := T) (B := T) h.first h.second
      (mul_le_mul_of_nonneg_left (h.loops₁ y μ ν hy) h.pos.le)
      (mul_le_mul_of_nonneg_left (h.loops₂ y μ ν hy) h.pos.le)
      (by
        have k4 := mul_le_mul_of_nonneg_left (h.loops₃ y μ ν hy) h.pos.le
        rw [sq, mul_assoc]
        exact k4)
    have k1 := h.size y μ ν hy
    unfold fourSize
    rw [firstOf_sub_one, secondOf_sub_one, cross_sub_one]
    linarith only [k1, k2]
  · have k1 : 8 * (l : ℝ) * (1 / (16 * l)) = 1 / 2 := by
      rw [mul_one_div, div_eq_div_iff h16.ne' two_ne_zero]
      ring
    rw [k1]
    norm_num
  · linarith only [hT, hTl]

/-- The number of the second difference at a site with these weights. -/
theorem density_eq (T : ℝ) {D₁ D₂ : ℝ} (h1 : 0 < D₁) (h2 : 0 < D₂) :
    T / D₁ * (T / D₂) * (D₁ * D₂) = T ^ 2 := by
  rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_pos h1 h2).ne', sq]

end Near

/-! ## Section 3. The squares of one move over four fields -/

section Move

variable {N : Fin 4 → ℕ} {n l : ℕ} {α : Type*} {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {U : Link4D N → Fin 4 → SU2Group} {a b x s : ℝ}

/-- The links that a move reads lie in the box round its site. -/
theorem moved_around (p : (Fin 4 → Bool) × Site4D N) {e : Link4D N}
    (he : e ∈ boxSet (0 : Site4D N) n) : (movedLink p.1 p.2 e).1 ∈ around n p.2 ∧
      shiftSite4D (movedLink p.1 p.2 e).1 (movedLink p.1 p.2 e).2 ∈ around n p.2 := by
  obtain ⟨d, k, hd, hk, rfl⟩ := he
  have key : ∀ {d' : Fin 4 → ℕ}, (∀ μ, d' μ < n) →
      onSites (isoMap p.1 p.2) (pt (0 : Site4D N) d') ∈ around n p.2 := by
    intro d' hd'
    refine (around_of_within (fun κ ↦ ?_) 0).1
    have h1 := within_moved p.1 p.2 (a := fun _ ↦ 0) (b := d') (κ := κ)
      ((Nat.zero_le _).trans_lt (hd' κ)) (hd' κ)
    rw [onSites_origin] at h1
    exact h1
  refine movedLink_mem (key hd) ?_
  rw [shift_pt]
  exact key (update_lt hd hk)

/-- **ONE SQUARE OF ONE MOVE OVER FOUR FIELDS.** Its second difference reads the sizes of the four
    fields near the site of the move: the plaquettes, and the links through the walks of the
    gauge. -/
theorem abs_cross_sq_moved_le (hc : Inside c) (hN : ∀ κ, 2 * n + 2 < N κ) (hl : n + 1 ≤ 2 * l)
    (p : (Fin 4 → Bool) × Site4D N) (h : SizesNear l U p.2 a b x s) (hx : 16 * (l : ℝ) * x ≤ 1)
    (hs : 144 * (l : ℝ) * s ≤ 1) (hn : ((17 * n : ℕ) : ℝ) * (288 * l * s) ≤ 1 / 2) (r : α) :
    a * b * |cross fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U i)) r‖ ^ 2| ≤
      ((∑ q, |c r q|) * (4 * (((17 * n : ℕ) : ℝ) * (288 * l * s)))) ^ 2 := by
  classical
  have ha := h.first.le
  have hb := h.second.le
  have hS := ringSize_fourSize (A := ℍ) ha hb
  have near : ∀ {y : Site4D N}, y ∈ around n p.2 → Close l p.2 y := fun hy ↦ close_around hl hy
  have cL : ((4 * l : ℕ) : ℝ) = 4 * l := by rw [Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨g, hg⟩ := exists_gauge_size (ρ := quat4) (U := U) hS
    (x₀ := fun κ ↦ p.2 κ - (n : ZMod (N κ))) (n := fun _ ↦ 2 * n + 1) (L := 4 * l)
    (fun κ ↦ hN κ) (fun _ ↦ by omega) h.excess h.size
    (fun y ν h1 h2 ↦ ⟨h.links y ν (near h1) (near h2), by
      rw [fourSize_quat4_inv]
      exact h.links y ν (near h1) (near h2)⟩)
    (fun y μ ν hne h1 h2 h3 h4 ↦
      h.squares y μ ν hne (near h1) (near h2) (near h3) (near h4))
    (by rw [cL]; linarith only [hx]) (by rw [cL]; linarith only [hs])
  have e288 : 72 * ((4 * l : ℕ) : ℝ) * s = 288 * l * s := by
    rw [cL]
    ring
  rw [e288] at hg
  have h288 : 0 ≤ 288 * (l : ℝ) * s :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg l)) h.size
  obtain ⟨V, hV⟩ : ∃ V : Link4D N → Fin 4 → SU2Group, ∀ k, V k =
      if k.1 ∈ around n p.2 ∧ shiftSite4D k.1 k.2 ∈ around n p.2 then gaugeTransform4D g U k
        else 1 := ⟨_, fun _ ↦ rfl⟩
  have hVs : ∀ k, fourSize a b (quat4 (V k) - 1) ≤ 288 * l * s := by
    intro k
    rw [hV]
    split_ifs with h1
    · exact (hg k.1 k.2 h1.1 h1.2).1
    · rw [map_one, sub_self, hS.zero]
      exact h288
  have main := abs_cross_sq_row_le (w := w) (c := c) ha hb h288 hn hVs p r
  have e : ∀ i, ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ =
      ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U i)) r‖ := by
    intro i
    have e1 : boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r =
        boxRow w c (pullBack (isoMap p.1 p.2)
          (gaugeTransform4D (fun y ↦ g y i) (fieldOf U i))) r := by
      refine boxRow_congr hc (fun k hk ↦ pullBack_isoMap_congr p.1 p.2 ?_) r
      have h1 := moved_around p hk
      change V (movedLink p.1 p.2 k) i = gaugeTransform4D g U (movedLink p.1 p.2 k) i
      rw [hV, ite_eq_left h1]
    rw [e1, pullBack_gauge (isoMap_fit p.1 p.2), norm_boxRow_gauge]
  have e2 : (fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2) =
      fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U i)) r‖ ^ 2 :=
    funext fun i ↦ by rw [e i]
  rw [e2] at main
  exact main

/-- A link on which the first two or the last two of four fields part. -/
def Changed (U : Link4D N → Fin 4 → SU2Group) (k : Link4D N) : Prop :=
  U k 1 ≠ U k 0 ∨ U k 3 ≠ U k 2

/-- A move that reads no changed link has no second difference. -/
theorem cross_sq_moved_eq_zero (hc : Inside c) (hl : n ≤ 2 * l) (p : (Fin 4 → Bool) × Site4D N)
    (h : ∀ k ∈ nearLinks l p.2, ¬Changed U k) (r : α) :
    (cross fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U i)) r‖ ^ 2) = 0 := by
  have h1 : ∀ i j, (∀ k ∈ nearLinks l p.2, U k i = U k j) →
      boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U i)) r =
        boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U j)) r := fun i j hij ↦
    boxRow_congr hc (fun k hk ↦ pullBack_isoMap_congr p.1 p.2
      (hij _ (moved_near hl p (Set.mem_image_of_mem _ hk)))) r
  have h2 := h1 1 0 fun k hk ↦ not_not.mp fun h3 ↦ h k hk (Or.inl h3)
  have h3 := h1 3 2 fun k hk ↦ not_not.mp fun h4 ↦ h k hk (Or.inr h4)
  change ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U 0)) r‖ ^ 2 -
      ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U 1)) r‖ ^ 2 -
        ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U 2)) r‖ ^ 2 +
          ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U 3)) r‖ ^ 2 = 0
  rw [h2, h3]
  ring

end Move

/-! ## Section 4. The squares of all moves over four fields -/

section Sum

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n l : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {U : Link4D N → Fin 4 → SU2Group}

/-- The number of the second difference of the sum of the squares over all moves, for rows of a box
    of the side `n` whose absolute sums have squares with the sum `M`. -/
def squaresNumber (n l : ℕ) (M : ℝ) : ℝ := 256 * (19584 * (n : ℝ) * l) ^ 2 * M

/-- **THE SECOND DIFFERENCE OF THE SQUARES OF ALL MOVES** is at most the sum over the sites near a
    change of the products of the differences in the two directions. -/
theorem abs_crossOf_squares_le (hc : Inside c) (hl0 : 0 < l) (hN : ∀ κ, 2 * n + 2 < N κ)
    (hl : n + 1 ≤ 2 * l) {S : Finset (Site4D N)} {T D₁ D₂ : Site4D N → ℝ} {T₀ : ℝ}
    (hS : ∀ z, ∀ k ∈ nearLinks l z, Changed U k → z ∈ S)
    (h : ∀ z ∈ S, FourNear l U z (T z) (D₁ z) (D₂ z)) (hT : ∀ z ∈ S, T z ≤ T₀)
    (hT1 : 576 * (l : ℝ) * T₀ ≤ 1) (hT2 : 39168 * (n : ℝ) * l * T₀ ≤ 1) :
    |crossOf (moveSum (boxSquares w c)) U| ≤
      squaresNumber n l (∑ r, (∑ q, |c r q|) ^ 2) * ∑ z ∈ S, D₁ z * D₂ z := by
  have hl1 : (0 : ℝ) < l := Nat.cast_pos.mpr hl0
  have c17 : ((17 * n : ℕ) : ℝ) = 17 * n := by rw [Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨X, hX⟩ : ∃ X : (Fin 4 → Bool) × Site4D N → α → ℝ, ∀ p r, X p r =
      cross fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf U i)) r‖ ^ 2 :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site4D N → ℝ, f = fun z ↦ 16 * (19584 * (n : ℝ) * l) ^ 2 *
    (D₁ z * D₂ z) := ⟨_, rfl⟩
  have one : ∀ p r, |X p r| ≤ onSet S f p.2 * (∑ q, |c r q|) ^ 2 := by
    intro p r
    by_cases hp : p.2 ∈ S
    · have k := h _ hp
      have t1 : 576 * (l : ℝ) * T p.2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hT _ hp) (by positivity)).trans hT1
      have t2 : 39168 * (n : ℝ) * l * T p.2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hT _ hp) (by positivity)).trans hT2
      have k1 := abs_cross_sq_moved_le (w := w) (r := r) hc hN hl p (sizesNear_of_fourNear hl0 k t1)
        (by rw [mul_one_div_cancel (mul_pos (by norm_num) hl1).ne'])
        (by linarith only [t1]) (by rw [c17]; linarith only [t2])
      rw [← hX, c17] at k1
      have ab : 0 < T p.2 / D₁ p.2 * (T p.2 / D₂ p.2) :=
        mul_pos (div_pos k.pos k.first) (div_pos k.pos k.second)
      refine le_of_mul_le_mul_left (k1.trans (le_of_eq ?_)) ab
      rw [onSet_mem hp, hf]
      change _ = T p.2 / D₁ p.2 * (T p.2 / D₂ p.2) *
        (16 * (19584 * (n : ℝ) * l) ^ 2 * (D₁ p.2 * D₂ p.2) * (∑ q, |c r q|) ^ 2)
      have e := density_eq (T p.2) k.first k.second
      linear_combination (-(16 * (19584 * (n : ℝ) * l) ^ 2 * (∑ q, |c r q|) ^ 2)) * e
    · rw [hX, cross_sq_moved_eq_zero hc (by omega) p (fun k hk h1 ↦ hp (hS _ k hk h1)) r, abs_zero,
        onSet_notMem hp, zero_mul]
  have e1 : crossOf (moveSum (boxSquares w c)) U = ∑ p, ∑ r, X p r := by
    change (cross fun i ↦ moveSum (boxSquares w c) (fieldOf U i)) = _
    unfold moveSum boxSquares
    rw [cross_sum]
    refine sum_congr rfl fun p _ ↦ (cross_sum _ _).trans ?_
    exact sum_congr rfl fun r _ ↦ (hX p r).symm
  rw [e1]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun r _ ↦ one p r))).trans (le_of_eq ?_)
  have e2 : ∀ p : (Fin 4 → Bool) × Site4D N, ∑ r, onSet S f p.2 * (∑ q, |c r q|) ^ 2 =
      onSet S f p.2 * ∑ r, (∑ q, |c r q|) ^ 2 := fun p ↦ (mul_sum _ _ _).symm
  rw [sum_congr rfl fun p _ ↦ e2 p, ← sum_mul, sum_moves_onSet, hf, ← mul_sum]
  unfold squaresNumber
  ring

end Sum

/-! ## Section 5. An action near its squares over four fields -/

section Action

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n l l₁ K : ℕ} {mt r : Fin 4 → ℕ} {α : Type*}
  [Fintype α] {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {U : Link4D N → Fin 4 → SU2Group}

/-- The number of the second difference of the rest of an action beside its squares. -/
def restNumber (l : ℕ) (H₀ H₁ T₀ : ℝ) : ℝ :=
  26244 * (l : ℝ) ^ 4 * ((H₀ + 576 * H₁ * l * T₀) * (576 * (l : ℝ)) ^ 2)

/-- The density of the second difference with the weights of the differences. -/
theorem fourDensity_le {H₀ H₁ T D₁ D₂ T₀ : ℝ} (hH₁ : 0 ≤ H₁) (hT : 0 < T) (h1 : 0 < D₁)
    (h2 : 0 < D₂) (hT0 : T ≤ T₀) : fourDensity l H₀ H₁ (T / D₁) (T / D₂) (4 * T) ≤
      (H₀ + 576 * H₁ * l * T₀) * (576 * (l : ℝ)) ^ 2 * (D₁ * D₂) := by
  have ab : 0 < T / D₁ * (T / D₂) := mul_pos (div_pos hT h1) (div_pos hT h2)
  have e := density_eq T h1 h2
  unfold fourDensity
  rw [div_le_iff₀ ab]
  have k1 : (H₀ + H₁ * (144 * l * (4 * T))) * (144 * l * (4 * T)) ^ 2 =
      (H₀ + 576 * H₁ * l * T) * (576 * (l : ℝ)) ^ 2 * T ^ 2 := by ring
  have k2 : (H₀ + 576 * H₁ * l * T₀) * (576 * (l : ℝ)) ^ 2 * (D₁ * D₂) * (T / D₁ * (T / D₂)) =
      (H₀ + 576 * H₁ * l * T₀) * (576 * (l : ℝ)) ^ 2 * T ^ 2 := by
    rw [← e]
    ring
  rw [k1, k2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
  have k3 := mul_le_mul_of_nonneg_left hT0 (by positivity : 0 ≤ 576 * H₁ * (l : ℝ))
  linarith only [k3]

/-- **THE SECOND DIFFERENCE OF AN ACTION NEAR ITS SQUARES.** Let `F` be an action with the two
    exchanges, unchanged by gauge transformations and by the moves of the torus, whose rest beside
    its sum of squares has small second differences near the unit field. Four fields are clean in a
    box and part only in its inner part. Then the second difference of `F` is read off the
    differences of the plaquettes: for the squares at the radius `l₁`, which has to hold their boxes
    alone, and for the rest at the cell `l` of the exchange, with a number that is as small as the
    second differences of the rest are. -/
theorem abs_crossOf_action_le (hc : Inside c) {t ζ ζ' : ℝ} (h0 : 0 ≤ t) (hζ : 0 ≤ ζ) {D : ℕ}
    (hD : n + 1 ≤ D) (hl : D + 1 ≤ l) (hl₁ : n + 1 ≤ 2 * l₁) (hN : ∀ κ, 2 * n + 2 < N κ)
    (T : TileNumbers N l K mt r) {F : (Link4D N → SU2Group) → ℝ}
    (hF : LinkExchange (offOne quatHom) (t + 4 * t) D ζ F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour (fun V ↦ F V - moveSum (boxSquares b c) V) H₀ H₁ s₀)
    (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hU : ∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) (fieldOf U i))
    (hin : ∀ z ν, Changed U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1))
    {S₁ S : Finset (Site4D N)} {T₁ D₁ D₂ T₂ G₁ G₂ : Site4D N → ℝ} {T₀ : ℝ}
    (hS₁ : ∀ z, ∀ k ∈ nearLinks l₁ z, Changed U k → z ∈ S₁)
    (hS : ∀ z ν, Changed U (z, ν) → z ∈ S)
    (h₁ : ∀ z ∈ S₁, FourNear l₁ U z (T₁ z) (D₁ z) (D₂ z)) (hT₁ : ∀ z ∈ S₁, T₁ z ≤ T₀)
    (h₂ : ∀ z ∈ S, FourNear l U z (T₂ z) (G₁ z) (G₂ z)) (hT₂ : ∀ z ∈ S, T₂ z ≤ T₀)
    (hll : l₁ ≤ l) (hT0 : 0 ≤ T₀) (hTl : 576 * (l : ℝ) * T₀ ≤ 1) (hTs : 576 * (l : ℝ) * T₀ ≤ s₀)
    (hTn : 39168 * (n : ℝ) * l₁ * T₀ ≤ 1) :
    |crossOf F U| ≤
      squaresNumber n l₁ (∑ j, (∑ q, |c j q|) ^ 2) * ∑ z ∈ S₁, D₁ z * D₂ z +
        restNumber l H₀ H₁ T₀ * ∑ z ∈ S, G₁ z * G₂ z + 4 * exchangeError K l ζ ζ' := by
  have hl0 : 0 < l := by omega
  have hl₁0 : 0 < l₁ := by omega
  have tight := tight_boxSet (0 : Site4D N) n
  have reads := boxSquares_reads (N := N) (w := b) hc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Link4D N → SU2Group) → ℝ,
      Φ = fun V ↦ F V - moveSum (boxSquares b c) V := ⟨_, rfl⟩
  have k1 : LinkExchange (offOne quatHom) (t + 4 * t) D ζ Φ := by
    have k := linkExchange_sub hF (linkExchange_mono hD le_rfl
      (linkExchange_moveSum (δ := offOne quatHom) tight reads (t + 4 * t)))
    rw [hΦ]
    rwa [add_zero] at k
  have k2 : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' Φ := by
    have k := boxExchange_sub hF' (boxExchange_mono hD le_rfl
      (boxExchange_moveSum (δ := offOne quatHom) tight reads t ((K + 1) * l)))
    rw [hΦ]
    rwa [add_zero] at k
  have k3 : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V := by
    intro g V
    rw [hΦ]
    change F (gaugeTransform4D g V) - moveSum (boxSquares b c) (gaugeTransform4D g V) =
      F V - moveSum (boxSquares b c) V
    rw [hg, moveSum_gauge (E := boxSquares b c) fun g V ↦ boxSquares_gauge g V]
  have k4 : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V := by
    intro σ v V
    rw [hΦ]
    change F (pullBack (isoMap σ v) V) - moveSum (boxSquares b c) (pullBack (isoMap σ v) V) =
      F V - moveSum (boxSquares b c) V
    rw [hiso, moveSum_isoMap]
  have k5 : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V := by
    intro v V
    rw [moveBy_eq_isoMap, k4]
  have up : ∀ z ∈ S, 576 * (l : ℝ) * T₂ z ≤ 576 * (l : ℝ) * T₀ := fun z hz ↦
    mul_le_mul_of_nonneg_left (hT₂ z hz) (by positivity)
  have rest := abs_crossOf_le (Φ := Φ) (U := U) (S := S) (a := fun z ↦ T₂ z / G₁ z)
    (b := fun z ↦ T₂ z / G₂ z) (x := fun _ ↦ 1 / (16 * (l : ℝ))) (s := fun z ↦ 4 * T₂ z) h0 hζ hl T
    k1 k2 k3 k5 k4 (by rw [hΦ]; exact hs) hH₀ hH₁ hU hin hS
    (fun z hz ↦ sizesNear_of_fourNear hl0 (h₂ z hz) ((up z hz).trans hTl))
    fun z hz ↦ (le_of_eq (by ring)).trans ((up z hz).trans hTs)
  have squares := abs_crossOf_squares_le (w := b) hc hl₁0 hN hl₁ hS₁ h₁ hT₁
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hll) (by norm_num))
      hT0).trans hTl) hTn
  have e1 : crossOf F U = crossOf (moveSum (boxSquares b c)) U + crossOf Φ U := by
    rw [hΦ]
    change F (fieldOf U 0) - F (fieldOf U 1) - F (fieldOf U 2) + F (fieldOf U 3) =
      moveSum (boxSquares b c) (fieldOf U 0) - moveSum (boxSquares b c) (fieldOf U 1) -
          moveSum (boxSquares b c) (fieldOf U 2) + moveSum (boxSquares b c) (fieldOf U 3) +
        (F (fieldOf U 0) - moveSum (boxSquares b c) (fieldOf U 0) -
          (F (fieldOf U 1) - moveSum (boxSquares b c) (fieldOf U 1)) -
            (F (fieldOf U 2) - moveSum (boxSquares b c) (fieldOf U 2)) +
              (F (fieldOf U 3) - moveSum (boxSquares b c) (fieldOf U 3)))
    ring
  have dens : 26244 * (l : ℝ) ^ 4 *
      ∑ z ∈ S, fourDensity l H₀ H₁ (T₂ z / G₁ z) (T₂ z / G₂ z) (4 * T₂ z) ≤
        restNumber l H₀ H₁ T₀ * ∑ z ∈ S, G₁ z * G₂ z := by
    have d1 : ∑ z ∈ S, fourDensity l H₀ H₁ (T₂ z / G₁ z) (T₂ z / G₂ z) (4 * T₂ z) ≤
        (H₀ + 576 * H₁ * l * T₀) * (576 * (l : ℝ)) ^ 2 * ∑ z ∈ S, G₁ z * G₂ z := by
      rw [mul_sum]
      exact sum_le_sum fun z hz ↦
        fourDensity_le hH₁ (h₂ z hz).pos (h₂ z hz).first (h₂ z hz).second (hT₂ z hz)
    refine (mul_le_mul_of_nonneg_left d1 (by positivity)).trans (le_of_eq ?_)
    unfold restNumber
    ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have e2 : 320 * ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * (((K : ℝ) + 1) * l) ^ 4 *
      (4 * ζ) + 4 * ζ' = 4 * exchangeError K l ζ ζ' := by
    unfold exchangeError
    ring
  linarith only [rest, squares, dens, e2]

end Action

/-! ## Section 6. The second difference as a property of an action -/

section Property

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l : ℕ}

/-- **THE DATA OF FOUR FIELDS FOR THE SECOND DIFFERENCE OF AN ACTION**: the sites near a link that
    the first change moves, those at which such a link starts, and at each of them the size of the
    plaquettes and the differences in the two directions, read at the radii `l₁` and `l`. -/
structure CrossData (l₁ l : ℕ) (T₀ : ℝ) (U : Link4D N → Fin 4 → SU2Group)
    (S₁ S : Finset (Site4D N)) (T₁ D₁ D₂ T₂ G₁ G₂ : Site4D N → ℝ) : Prop where
  /-- The sites near a changed link. -/
  near : ∀ z, ∀ k ∈ nearLinks l₁ z, Changed U k → z ∈ S₁
  /-- The sites at which a changed link starts. -/
  start : ∀ z ν, Changed U (z, ν) → z ∈ S
  /-- The differences read at the short radius. -/
  short : ∀ z ∈ S₁, FourNear l₁ U z (T₁ z) (D₁ z) (D₂ z)
  /-- The differences read at the long radius. -/
  long : ∀ z ∈ S, FourNear l U z (T₂ z) (G₁ z) (G₂ z)
  /-- The plaquettes read at the short radius are small. -/
  small₁ : ∀ z ∈ S₁, T₁ z ≤ T₀
  /-- The plaquettes read at the long radius are small. -/
  small₂ : ∀ z ∈ S, T₂ z ≤ T₀

/-- **AN ACTION WHOSE SECOND DIFFERENCES ARE READ OFF THE PLAQUETTES**, with the numbers `K₃`, `Q₃`,
    `E` at the margin `R` in boxes of the size `T`, for plaquettes within `T₀` of one and the radii
    `l₁` and `l`. For four fields that are `t`-clean in a box and part only on links that start in a
    part of it with the margin `R` from its walls, the second difference of the action is at most
    `K₃` times the sum over the sites near a change of the products of the differences in the two
    directions, read at the radius `l₁`, `Q₃` times the sum of the same products read at the radius
    `l`, and `E`. -/
def CrossAtClean (F : (Link4D N → SU2Group) → ℝ) (t T₀ K₃ Q₃ E : ℝ) (l₁ l R T : ℕ) : Prop :=
  ∀ (v : Site4D N) (lo hi : ℕ) (U : Link4D N → Fin 4 → SU2Group) (S₁ S : Finset (Site4D N))
    (T₁ D₁ D₂ T₂ G₁ G₂ : Site4D N → ℝ), R ≤ lo → hi + R ≤ T →
    (∀ i, CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) (fieldOf U i)) →
    (∀ z ν, Changed U (z, ν) → z ∈ placeBox v lo hi) →
    CrossData l₁ l T₀ U S₁ S T₁ D₁ D₂ T₂ G₁ G₂ →
    |crossOf F U| ≤ K₃ * ∑ z ∈ S₁, D₁ z * D₂ z + Q₃ * ∑ z ∈ S, G₁ z * G₂ z + E

omit [∀ μ, NeZero (N μ)] in
/-- The squares near a site after a shift of the torus. -/
theorem nearLoop_add {z y : Site4D N} {μ ν : Fin 4} (v : Site4D N) (h : NearLoop l z y μ ν) :
    NearLoop l (z + v) (y + v) μ ν := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨h0, close_add h1 v, ?_, ?_, ?_⟩
  · rw [shift_add_site]
    exact close_add h2 v
  · rw [shift_add_site]
    exact close_add h3 v
  · rw [shift_add_site, shift_add_site]
    exact close_add h4 v

omit [∀ μ, NeZero (N μ)] in
/-- **THE DIFFERENCES OF FOUR FIELDS MOVE WITH THE TORUS.** -/
theorem fourNear_movedBy {U : Link4D N → Fin 4 → SU2Group} {z : Site4D N} {T D₁ D₂ : ℝ}
    (v : Site4D N) (h : FourNear l U (z + v) T D₁ D₂) : FourNear l (movedBy v U) z T D₁ D₂ where
  pos := h.pos
  first := h.first
  second := h.second
  links₁ _ hk := h.links₁ _ (nearLinks_add v hk)
  links₂ _ hk := h.links₂ _ (nearLinks_add v hk)
  links₃ _ hk := h.links₃ _ (nearLinks_add v hk)
  size y μ ν hy := by
    rw [loop_movedBy]
    exact h.size _ _ _ (nearLoop_add v hy)
  loops₁ y μ ν hy := by
    rw [loop_movedBy]
    exact h.loops₁ _ _ _ (nearLoop_add v hy)
  loops₂ y μ ν hy := by
    rw [loop_movedBy]
    exact h.loops₂ _ _ _ (nearLoop_add v hy)
  loops₃ y μ ν hy := by
    rw [loop_movedBy]
    exact h.loops₃ _ _ _ (nearLoop_add v hy)

/-- **THE DATA OF FOUR FIELDS MOVE WITH THE TORUS.** -/
theorem crossData_movedBy {l₁ : ℕ} {T₀ : ℝ} {U : Link4D N → Fin 4 → SU2Group}
    {S₁ S : Finset (Site4D N)} {T₁ D₁ D₂ T₂ G₁ G₂ : Site4D N → ℝ} (v : Site4D N)
    (h : CrossData l₁ l T₀ U S₁ S T₁ D₁ D₂ T₂ G₁ G₂) :
    CrossData l₁ l T₀ (movedBy v U) (movedSet v S₁) (movedSet v S) (fun z ↦ T₁ (z + v))
      (fun z ↦ D₁ (z + v)) (fun z ↦ D₂ (z + v)) (fun z ↦ T₂ (z + v)) (fun z ↦ G₁ (z + v))
        fun z ↦ G₂ (z + v) where
  near z k hk h1 := mem_movedSet.mpr (h.near (z + v) (k.1 + v, k.2) (nearLinks_add v hk) h1)
  start z ν h1 := mem_movedSet.mpr (h.start (z + v) ν h1)
  short _ hz := fourNear_movedBy v (h.short _ (mem_movedSet.mp hz))
  long _ hz := fourNear_movedBy v (h.long _ (mem_movedSet.mp hz))
  small₁ _ hz := h.small₁ _ (mem_movedSet.mp hz)
  small₂ _ hz := h.small₂ _ (mem_movedSet.mp hz)

omit [∀ μ, NeZero (N μ)] in
/-- The fields of a moved family are the moved fields. -/
theorem fieldOf_movedBy (v : Site4D N) (U : Link4D N → Fin 4 → SU2Group) (i : Fin 4) :
    fieldOf (movedBy v U) i = movedBy v (fieldOf U i) := rfl

omit [∀ μ, NeZero (N μ)] in
/-- A changed link of the moved family is a moved changed link. -/
theorem changed_movedBy (v : Site4D N) (U : Link4D N → Fin 4 → SU2Group) (z : Site4D N)
    (ν : Fin 4) (h : Changed (movedBy v U) (z, ν)) : Changed U (z + v, ν) := by
  unfold Changed movedBy at h
  unfold Changed
  exact h

omit [∀ μ, NeZero (N μ)] in
/-- A function that the moves of the torus do not change has the same second difference over four
    fields and over the moved ones. -/
theorem crossOf_movedBy {F : (Link4D N → SU2Group) → ℝ}
    (hF : ∀ (v : Site4D N) (V : Link4D N → SU2Group), F (movedBy v V) = F V) (v : Site4D N)
    (U : Link4D N → Fin 4 → SU2Group) : crossOf F (movedBy v U) = crossOf F U :=
  congrArg cross (funext fun i ↦ hF v (fieldOf U i))

/-- **FROM THE BOX OF THE HEIGHTS TO EVERY BOX.** A bound of the second difference for the fields
    that part in the inner part of the box of the heights is the property at every place, when the
    moves of the torus do not change the function. -/
theorem crossAtClean_of_heightBox {F : (Link4D N → SU2Group) → ℝ} {t T₀ K₃ Q₃ E : ℝ}
    {l₁ D K : ℕ} (hl : D + 1 ≤ l)
    (hF : ∀ (v : Site4D N) (V : Link4D N → SU2Group), F (movedBy v V) = F V)
    (hbox : ∀ (U : Link4D N → Fin 4 → SU2Group) (S₁ S : Finset (Site4D N))
      (T₁ D₁ D₂ T₂ G₁ G₂ : Site4D N → ℝ),
      (∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) (fieldOf U i)) →
      (∀ z ν, Changed U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
        shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) →
      CrossData l₁ l T₀ U S₁ S T₁ D₁ D₂ T₂ G₁ G₂ →
        |crossOf F U| ≤ K₃ * ∑ z ∈ S₁, D₁ z * D₂ z + Q₃ * ∑ z ∈ S, G₁ z * G₂ z + E) :
    CrossAtClean F t T₀ K₃ Q₃ E l₁ l (3 * l) ((K + 1) * l) := by
  intro v lo hi U S₁ S T₁ D₁ D₂ T₂ G₁ G₂ hlo hhi hU hch hd
  have a1 : ∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l))
      (fieldOf (movedBy v U) i) := fun i ↦ by
    rw [fieldOf_movedBy]
    exact cleanOn_movedBy (hU i)
  have n1 : D + 2 ≤ lo := by omega
  have n2 : hi + D + 1 < (K + 1) * l := by omega
  have a2 : ∀ z ν, Changed (movedBy v U) (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1) := fun z ν h1 ↦
    inner_of_place n1 n2 (mem_placeBox_add.mp (hch (z + v) ν (changed_movedBy v U z ν h1))) ν
  have main := hbox (movedBy v U) (movedSet v S₁) (movedSet v S) _ _ _ _ _ _ a1 a2
    (crossData_movedBy v hd)
  rw [crossOf_movedBy hF, sum_movedSet v S₁ fun z ↦ D₁ z * D₂ z,
    sum_movedSet v S fun z ↦ G₁ z * G₂ z] at main
  exact main

end Property

/-! ## Section 7. The action of a level -/

section Level

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C t ηe ηb R₀ h ε₁ : ℝ}
  {F : (Link4D N → SU2Group) → ℝ}

/-- The second difference of the action of a level over four fields that are clean in the box of the
    heights and part only in its inner part. -/
theorem abs_crossOf_level_le {D K l l₁ m₀ : ℕ} {mt r : Fin 4 → ℕ}
    (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D ((K + 1) * l)) (hδ : 0 < δ)
    (T : TileNumbers N l K mt r) (hD : 2 * m₀ + 2 + 1 ≤ D) (hl : D + 1 ≤ l)
    (hl₁ : 2 * m₀ + 2 + 1 ≤ 2 * l₁) (hll : l₁ ≤ l) (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hR : 0 < R₀)
    (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {η : ℝ} (hη : 0 < η) {Cx ρ₀ r₀ : ℝ} (hCx1 : 1 ≤ Cx)
    (hCx : FourCoordinates Cx ρ₀) (hr1 : r₀ ≤ 1) (hrρ : 3 * r₀ ≤ ρ₀) (hrR : 5 * (Cx * r₀) ≤ R₀)
    (hrf : 3 / 2 * r₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (hrn : ((17 * (2 * m₀ + 2) : ℕ) : ℝ) * r₀ ≤ 1 / 2) {T₀ : ℝ} (hT0 : 0 ≤ T₀)
    (hTl : 576 * (l : ℝ) * T₀ ≤ 1) (hTr : 576 * (l : ℝ) * T₀ ≤ r₀)
    (hTn : 39168 * ((2 * m₀ + 2 : ℕ) : ℝ) * l₁ * T₀ ≤ 1) {U : Link4D N → Fin 4 → SU2Group}
    (hU : ∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) (fieldOf U i))
    (hin : ∀ z ν, Changed U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1))
    {S₁ S : Finset (Site4D N)} {T₁ D₁ D₂ T₂ G₁ G₂ : Site4D N → ℝ}
    (hd : CrossData l₁ l T₀ U S₁ S T₁ D₁ D₂ T₂ G₁ G₂) :
    |crossOf F U| ≤ squaresNumber (2 * m₀ + 2) l₁ (C * shell δ) * ∑ z ∈ S₁, D₁ z * D₂ z +
      restNumber l (firstRest δ C ε₁ η Cx m₀) (secondRest δ C h Cx m₀) T₀ *
        ∑ z ∈ S, G₁ z * G₂ z + 4 * exchangeError K l ηe ηb := by
  have hf := hF.forms
  have hC := forms_nonneg hf
  have hsh := shell_nonneg δ
  have hN : ∀ μ, 2 * (2 * m₀ + 2) + 2 < N μ := by
    intro μ
    have h1 := T.eight μ
    have h2 : 16 * l ≤ 2 * (2 * mt μ) * l := Nat.mul_le_mul_right l (by omega)
    rw [T.sides μ] at h2
    omega
  have hN1 : ∀ μ, 2 * m₀ + 2 ≤ N μ := fun μ ↦ by
    have h1 := hN μ
    omega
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
  have main := abs_crossOf_action_le (U := U) (b := starts β m₀) (c := levelRows W x s₀ m₀)
    inside_boxCoeff h0 hηe hD hl hl₁ hN T hF.link hF.box hF.gauge hF.move
    (smallFour_of_levelAction hF hδ hN1 hR hh0 hε₁ hη hCx1 hCx hr1 hrρ hrR hrf hrn hs) hH₀ hH₁
    hU hin hd.near hd.start hd.short hd.small₁ hd.long hd.small₂ hll hT0 hTl hTr hTn
  refine main.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  have p1 : 0 ≤ ∑ z ∈ S₁, D₁ z * D₂ z := sum_nonneg fun z hz ↦
    mul_nonneg (hd.short z hz).first.le (hd.short z hz).second.le
  refine mul_le_mul_of_nonneg_right ?_ p1
  unfold squaresNumber
  exact mul_le_mul_of_nonneg_left (sum_sq_sum_abs_le hf hδ hN1 hs) (by positivity)

/-- **THE SECOND DIFFERENCE OF THE ACTION OF A LEVEL IS READ OFF ITS PLAQUETTES AT TWO RADII**, in
    every box of the size `(K + 1) l` with the margin `3 l`. The number of the short radius sees the
    forms of the level and `l₁` alone; the cell `l` of the exchange enters with `restNumber`, which
    is as small as the distance of the forms and the clean number are. -/
theorem crossAtClean_of_levelAction {D K l l₁ m₀ : ℕ} {mt r : Fin 4 → ℕ}
    (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D ((K + 1) * l)) (hδ : 0 < δ)
    (T : TileNumbers N l K mt r) (hD : 2 * m₀ + 2 + 1 ≤ D) (hl : D + 1 ≤ l)
    (hl₁ : 2 * m₀ + 2 + 1 ≤ 2 * l₁) (hll : l₁ ≤ l) (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hR : 0 < R₀)
    (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {η : ℝ} (hη : 0 < η) {Cx ρ₀ r₀ : ℝ} (hCx1 : 1 ≤ Cx)
    (hCx : FourCoordinates Cx ρ₀) (hr1 : r₀ ≤ 1) (hrρ : 3 * r₀ ≤ ρ₀) (hrR : 5 * (Cx * r₀) ≤ R₀)
    (hrf : 3 / 2 * r₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (hrn : ((17 * (2 * m₀ + 2) : ℕ) : ℝ) * r₀ ≤ 1 / 2) {T₀ : ℝ} (hT0 : 0 ≤ T₀)
    (hTl : 576 * (l : ℝ) * T₀ ≤ 1) (hTr : 576 * (l : ℝ) * T₀ ≤ r₀)
    (hTn : 39168 * ((2 * m₀ + 2 : ℕ) : ℝ) * l₁ * T₀ ≤ 1) :
    CrossAtClean F t T₀ (squaresNumber (2 * m₀ + 2) l₁ (C * shell δ))
      (restNumber l (firstRest δ C ε₁ η Cx m₀) (secondRest δ C h Cx m₀) T₀)
        (4 * exchangeError K l ηe ηb) l₁ l (3 * l) ((K + 1) * l) := by
  refine crossAtClean_of_heightBox hl (fun v V ↦ ?_)
    fun U S₁ S T₁ D₁ D₂ T₂ G₁ G₂ a1 a2 a3 ↦
      abs_crossOf_level_le hF hδ T hD hl hl₁ hll h0 hηe hR hh0 hε₁ hη hCx1 hCx hr1 hrρ hrR
        hrf hrn hT0 hTl hTr hTn a1 a2 a3
  have h1 := hF.move (fun _ ↦ true) v V
  rw [← moveBy_eq_isoMap, pullBack_moveBy] at h1
  exact h1

end Level

end

end Aperanton.TheSecondDifferenceOfTheActionOfALevelIsReadOffItsPlaquettesAtTwoRadii4D
