/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
import Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D
/-!
# Two pairs of a fine field and frames near one coarse site, in one gauge, and their transitions

Namespace `Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D`.

## What it binds

One block step of the side `L` in SU(2) with frames on a torus of four dimensions, and two pairs
`(U₁, r₁)`, `(U₂, r₂)` of a fine field and frames. For a coarse site `y`: `fieldDiff` is the
difference of the two framed fields in its cube in the fourth powers, `blockGap` the squared
differences of the plaquettes of its block, `linkGain y ν` the gain `‖M₁‖ ‖M₂‖ - ⟪M₁, M₂⟫` of the
means of the framed lines of the coarse link `(y, ν)`, `lineDiff y ν` the mean squared difference of
these lines, and `passage r₁ r₂ (y, z)` the change from the frames of the second pair to those of
the first one. `nearSum n F y` is the sum of `F` over the coarse sites up to `n` steps from `y`.
`InGauge L r₁ r₂` says that nearly equal passages near a fine site give nearly equal frames and
links there.

## What it proves

1. `transition_le`: THE PASSAGES AT TWO NEIGHBOURS differ, in the square, by at most 128 times the
   gain of the coarse link between them and `360000 (J + 1) ^ 2` times the differences of the framed
   fields in the two cubes, for `L = 2 ^ J`; the framed lines by twice as much in the mean.
2. `fieldDiff_le`: THE FRAMED FIELDS of two pairs whose frames at `y` cannot be lowered by more than
   `δ` differ by the differences of the plaquettes, of the framed lines and the gains of the eight
   coarse links at `y`, and a number times `L ^ 6 δ`. `gapDiff_framed_le` reads the plaquettes of
   the cube from its blocks.
3. `exists_inGauge`: there is a turn of the fine lattice after which the two pairs are in one gauge.
4. `frames_near`, `links_near`: ONE GAUGE NEAR A COARSE SITE. If the framed fields up to two steps
   from `y` differ by at most `s ^ 2` and the passages at neighbours by at most `s`, then in one
   gauge the frames differ by at most `32 s` and the links of the cube by at most `500 s` in the
   fourth powers.

## The proof

The statements of the cube in the letters of the box, carried to the torus. The same place of a
block is the start of a line in the cube of `y` and its end in the cube of the next coarse site. The
passages at all coarse sites near one fine site are joined by steps to neighbours, at most eight to
each side.

## The row

`TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D` has the bounds in
one box. This module has them at every coarse site of the torus, and with
`OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D` as bounds of the raw links.

## The constants at the values the hypotheses force

`32 s ≤ 1`. AGAINST THE QUANTITY IT STANDS BESIDE: `s ^ 2` is of the order of the gains near `y`
times the square of the logarithm of `L`; the links of a cube are read in the fourth powers, where
the part of the gauge is `T / L` for each of `L ^ 4` links.

## The controls

Equal pairs: `s = 0`, equal frames and equal links. The forged claim leaves the gauge out of 4: a
pair and its turn refute it.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`block_val`; `place_shift`; `ahead_up`; `exists_overlap`; `framedField`; `unitLinks_framedField`;
`fieldDiff`; `fieldDiff_nonneg`; `change1`; `unitFrame_change1`; `turn_cancel`; `change1_up`;
`framedLine_split`; `stepMean_eq_base`; `linkGain`; `lineDiff`; `linkGain_nonneg`; `lineDiff_out`;
`lineDiff_in`; `transition_le`; `siteGap`; `gap_place`; `blockGap`; `blockGap_nonneg`; `midDiff_eq`;
`gapDiff_box_le`; `meanGain_star`; `noisePart`; `fieldDiff_le`; `gapDiff_framed_le`;
`passage_turned`; `InGauge`; `exists_inGauge`; `nearSum`; `exists_of_within`; `within_pt`;
`le_nearSum`; `nearSum_le`; `nearSum_nonneg`; `within_of_near`; `add_pow_four_le`; `NearPair`;
`passage_near`; `frames_near`; `sum_framed_four_le`; `links_near`.

## The domain of the statements

Every torus with `Nf = L Nc` and at least four coarse sites along every axis; `L = 2 ^ J` in 1;
every coarse field; two pairs with the bounds stated near one coarse site.
-/

set_option autoImplicit false

namespace Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (blockCorner)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (blockPlaq)
open Aperanton.LinkFieldsOnABox4D (Pt sites links plaqs up mem_sites mem_links mem_plaqs up_self
  up_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn size energy gap
  unitLinks_turn unitFrame_mul mul_star_of_unit star_mul_of_unit)
open Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D (diffSize
  diffSize_nonneg gapDiff)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
  (allLinks sum_allLinks card_allLinks_le midFaces sum_midFaces midDiff)
open Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D

/-! ## Section 1. The cubes of two neighbours -/

section Places

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

theorem block_val {N n : ℕ} [NeZero n] (hN : N = L * n) (x : ZMod n) :
    ((L * (x + 1).val : ℕ) : ZMod N) = ((L * x.val + L : ℕ) : ZMod N) := by
  subst hN
  have h1 : (((x + 1).val : ℕ) : ZMod n) = ((x.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1).mul_left' L
  rw [mul_add, mul_one] at h2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2

/-- **(1) `place_shift`.** A place of the cube of the next coarse site is the place one block ahead
    in the cube of the first one. -/
theorem place_shift [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc)
    (ν : Fin 4) (a : Pt) : (pt (cubeBase L (shiftSite4D y ν)) a : Site4D Nf) =
      pt (cubeBase L y) (ahead a ν L) := funext fun μ ↦ by
  change ((L * (shiftSite4D y ν μ - 1).val : ℕ) : ZMod (Nf μ)) + ((a μ : ℕ) : ZMod (Nf μ)) =
    ((L * (y μ - 1).val : ℕ) : ZMod (Nf μ)) + ((ahead a ν L μ : ℕ) : ZMod (Nf μ))
  by_cases hμ : μ = ν
  · subst hμ
    have e1 : shiftSite4D y μ μ - 1 = (y μ - 1) + 1 := by
      have h : shiftSite4D y μ μ = y μ + 1 := Function.update_self _ _ _
      rw [h]
      ring
    have e2 : ahead a μ L μ = a μ + L := Function.update_self _ _ _
    rw [e1, e2, block_val (hNf μ), Nat.cast_add, Nat.cast_add]
    ring
  · have e1 : shiftSite4D y ν μ = y μ := Function.update_of_ne hμ _ _
    have e2 : ahead a ν L μ = a μ := Function.update_of_ne hμ _ _
    rw [e1, e2]

theorem ahead_up (a : Pt) (μ ν : Fin 4) (n : ℕ) : ahead (up a μ) ν n = up (ahead a ν n) μ := by
  funext i
  unfold ahead up
  by_cases hi : i = ν
  · subst hi
    rw [Function.update_self]
    by_cases hμ : i = μ
    · subst hμ
      rw [Function.update_self, Function.update_self, Function.update_self]
      omega
    · rw [Function.update_of_ne hμ, Function.update_of_ne hμ, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases hμ : i = μ
    · subst hμ
      rw [Function.update_self, Function.update_self, Function.update_of_ne hi]
    · rw [Function.update_of_ne hμ, Function.update_of_ne hμ, Function.update_of_ne hi]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(1) `exists_overlap`.** A fine site near two neighbours is a place that their cubes have in
    common. -/
theorem exists_overlap (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {y : Site4D Nc} {ν : Fin 4} {z : Site4D Nf} (h : NearBlock L y z)
    (h' : NearBlock L (shiftSite4D y ν) z) :
    ∃ a ∈ sites (overlap L ν), z = pt (cubeBase L (shiftSite4D y ν)) a := by
  obtain ⟨a, ha, rfl⟩ := exists_place hL hNf (shiftSite4D y ν) h'
  refine ⟨a, mem_sites.mpr fun i ↦ ?_, rfl⟩
  by_cases hi : i = ν
  · subst hi
    rw [overlap_self]
    obtain ⟨t, ht⟩ := h
    have h1 := ht i
    rw [coarse_place hL hNf] at h1
    have h2 : shiftSite4D y i i = y i + 1 := Function.update_self _ _ _
    have h3 : ((1 + a i / L : ℕ) : ZMod (Nc i)) = ((t i : ℕ) : ZMod (Nc i)) := by
      rw [h2] at h1
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination h1
    have h5 : a i < 3 * L := mem_sites.mp ha i
    have h6 : a i / L < 3 := (Nat.div_lt_iff_lt_mul hL).mpr h5
    have h7 := (t i).isLt
    have h8 := h4 i
    have h9 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h9
    exact (Nat.div_lt_iff_lt_mul hL).mp (by omega)
  · rw [overlap_of_ne hi]
    exact mem_sites.mp ha i

end Places

/-! ## Section 2. The transitions of two pairs on the torus -/

section Pairs

variable {Nf Nc : Fin 4 → ℕ} {L J : ℕ} {U U₁ U₂ : Link4D Nf → SU2Group}
  {r r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {y : Site4D Nc} {ν : Fin 4} {S : ℝ}

/-- **(2) `framedField`.** The field in the cube of `y`, in the frame of `y`. -/
def framedField (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : LinkField := turn (boxFrame L y r y) (boxField L y U)

theorem unitLinks_framedField (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : UnitLinks (framedField L U r y) :=
  unitLinks_turn (unitLinks_boxField L y U) (unitFrame_boxFrame L y r y)

/-- **(2) `fieldDiff`.** The size of the difference of the framed fields of two pairs in the cube of
    `y`. It does not see the gauge. -/
def fieldDiff (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : ℝ :=
  diffSize (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y)

theorem fieldDiff_nonneg (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ fieldDiff L U₁ U₂ r₁ r₂ y := diffSize_nonneg _ _ _

/-- The change from the frame of `y` to that of the next coarse site. -/
def change1 (L : ℕ) (y : Site4D Nc) (ν : Fin 4) (r : Site4D Nc × Site4D Nf → SU2Group) : Pt → ℍ :=
  fun a ↦ star (boxFrame L y r y (ahead a ν L)) *
    boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) a

theorem unitFrame_change1 (L : ℕ) (y : Site4D Nc) (ν : Fin 4)
    (r : Site4D Nc × Site4D Nf → SU2Group) : UnitFrame (change1 L y ν r) := fun a ↦ by
  change ‖star (boxFrame L y r y (ahead a ν L)) *
    boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) a‖ = 1
  rw [norm_mul, norm_star, unitFrame_boxFrame L y r y, unitFrame_boxFrame L _ r _, one_mul]

theorem turn_cancel {p q u : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (s t : ℍ) :
    star (star p * u * s) * (star p * q) * (star q * u * t) = star s * t := by
  rw [star_mul, star_mul, star_star]
  calc star s * (star u * p) * (star p * q) * (star q * u * t) =
        star s * (star u * (p * star p) * (q * star q) * u) * t := by simp only [mul_assoc]
    _ = star s * t := by
        rw [mul_star_of_unit hp, mul_star_of_unit hq, mul_one, mul_one, star_mul_of_unit hu,
          mul_one]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nf μ)] in
theorem change1_up (hNf : ∀ μ, Nf μ = L * Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (ν μ : Fin 4) (a : Pt) :
    change1 L y ν r (up a μ) = star (framedField L U r y μ (ahead a ν L)) * change1 L y ν r a *
      framedField L U r (shiftSite4D y ν) μ a := by
  have h1 : boxField L (shiftSite4D y ν) U μ a = boxField L y U μ (ahead a ν L) :=
    congrArg (fun z : Site4D Nf ↦ quat (U (z, μ))) (place_shift hNf y ν a)
  change star (boxFrame L y r y (ahead (up a μ) ν L)) *
      boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) (up a μ) =
    star (star (boxFrame L y r y (ahead a ν L)) * boxField L y U μ (ahead a ν L) *
      boxFrame L y r y (up (ahead a ν L) μ)) * (star (boxFrame L y r y (ahead a ν L)) *
        boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) a) *
          (star (boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) a) *
            boxField L (shiftSite4D y ν) U μ a *
              boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) (up a μ))
  rw [h1, turn_cancel (unitFrame_boxFrame L y r y _) (unitFrame_boxFrame L _ r _ _)
    (unitLinks_boxField L y U _ _), ahead_up]

omit [∀ μ, NeZero (Nf μ)] in
/-- A framed line is the line of the framed field, then the change of the frame at its end. -/
theorem framedLine_split (hNf : ∀ μ, Nf μ = L * Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (ν : Fin 4) (a : Pt) :
    quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) =
      boxLine (framedField L U r y) ν a L * change1 L y ν r a := by
  have h1 : boxFrame L (shiftSite4D y ν) r (shiftSite4D y ν) a =
      boxFrame L y r (shiftSite4D y ν) (ahead a ν L) :=
    congrArg (fun z : Site4D Nf ↦ quat (r (shiftSite4D y ν, z))) (place_shift hNf y ν a)
  rw [framedLine_at]
  unfold framedField change1
  rw [boxLine_turn (unitFrame_boxFrame L y r y), h1]
  calc star (boxFrame L y r y a) * boxLine (boxField L y U) ν a L *
        boxFrame L y r (shiftSite4D y ν) (ahead a ν L) =
      star (boxFrame L y r y a) * boxLine (boxField L y U) ν a L * 1 *
        boxFrame L y r (shiftSite4D y ν) (ahead a ν L) := by rw [mul_one]
    _ = _ := by
      rw [← mul_star_of_unit (unitFrame_boxFrame L y r y (ahead a ν L))]
      simp only [mul_assoc]

/-- The mean of a coarse link over the places of its block. -/
theorem stepMean_eq_base (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc)
    (ν : Fin 4) : stepMean L (blockWeight L) U r (y, ν) =
      baseMean (midBlock L) fun a ↦ quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) := by
  rw [stepMean_box hL hNf h4]
  unfold baseMean boxMean
  rw [card_midBlock]
  exact congrArg (fun s : ℍ ↦ ((L : ℝ) ^ 4)⁻¹ • s) (sum_congr rfl fun a _ ↦
    (framedLine_place y U r ν a).symm)

/-- **(2) `linkGain`.** What the two means of a coarse link gain by the difference of their
    directions. -/
def linkGain (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (ν : Fin 4) : ℝ :=
  meanGain (stepMean L (blockWeight L) U₁ r₁ (y, ν)) (stepMean L (blockWeight L) U₂ r₂ (y, ν))

/-- **(2) `lineDiff`.** The mean of the squared differences of the framed lines of a coarse
    link. -/
def lineDiff (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (ν : Fin 4) : ℝ :=
  ((L : ℝ) ^ 4)⁻¹ * ∑ z ∈ univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y),
    ‖quat (framedLine L U₁ r₁ (y, ν) z) - quat (framedLine L U₂ r₂ (y, ν) z)‖ ^ 2

omit [∀ μ, NeZero (Nc μ)] in
theorem linkGain_nonneg (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (ν : Fin 4) :
    0 ≤ linkGain L U₁ U₂ r₁ r₂ y ν := meanGain_nonneg _ _

/-- The lines of a coarse link from `y`, read in the cube of `y`. -/
theorem lineDiff_out (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (ν : Fin 4) : lineDiff L U₁ U₂ r₁ r₂ y ν =
      wordDiff (midBlock L) (fun a ↦ quat (framedLine L U₁ r₁ (y, ν) (pt (cubeBase L y) a)))
        fun a ↦ quat (framedLine L U₂ r₂ (y, ν) (pt (cubeBase L y) a)) := by
  have h := sum_block (Nf := Nf) hL hNf h4 y (c := fun _ ↦ 1) (fun _ ↦ one_le_two) fun z ↦
    ‖quat (framedLine L U₁ r₁ (y, ν) z) - quat (framedLine L U₂ r₂ (y, ν) z)‖ ^ 2
  rw [pt_before] at h
  unfold lineDiff wordDiff
  rw [h, card_midBlock]
  rfl

/-- The lines of a coarse link to `y`, read in the cube of `y`. -/
theorem lineDiff_in (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (ν : Fin 4) : lineDiff L U₁ U₂ r₁ r₂ (prev y ν) ν =
      wordDiff (midBlock L)
        (fun b ↦ star (quat (framedLine L U₁ r₁ (prev y ν, ν)
          (pt (cubeBase L y) (behind b ν L)))))
        fun b ↦ star (quat (framedLine L U₂ r₂ (prev y ν, ν)
          (pt (cubeBase L y) (behind b ν L)))) := by
  have h := sum_block (Nf := Nf) hL hNf h4 y (c := oneBack ν)
    (fun μ ↦ (oneBack_le ν μ).trans one_le_two) fun z ↦
      ‖quat (framedLine L U₁ r₁ (prev y ν, ν) z) - quat (framedLine L U₂ r₂ (prev y ν, ν) z)‖ ^ 2
  have h' := sum_behind L ν fun a ↦
    ‖quat (framedLine L U₁ r₁ (prev y ν, ν) (pt (cubeBase L y) a)) -
      quat (framedLine L U₂ r₂ (prev y ν, ν) (pt (cubeBase L y) a))‖ ^ 2
  unfold lineDiff wordDiff
  rw [card_midBlock]
  refine congrArg (fun s : ℝ ↦ ((L : ℝ) ^ 4)⁻¹ * s) ((h.trans h'.symm).trans ?_)
  exact sum_congr rfl fun b _ ↦ by rw [← star_sub, norm_star]

/-- **(2) `transition_le`.** THE TRANSITIONS OF TWO PAIRS on the torus: the passages from the second
    pair to the first at two neighbours differ, at every fine site near both, by at most the gain
    of the two means of the coarse link between them and the differences of the framed fields. -/
theorem transition_le (hL : L = 2 ^ J) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (S₁ : √(size (cubeBox L) (framedField L U₂ r₂ y)) ≤ S)
    (S₂ : √(size (cubeBox L) (framedField L U₁ r₁ (shiftSite4D y ν))) ≤ S)
    (hS : 192 * (J + 1) * S ≤ 1)
    (m₁ : 1 - ‖stepMean L (blockWeight L) U₁ r₁ (y, ν)‖ ≤ 1 / 1024)
    (m₂ : 1 - ‖stepMean L (blockWeight L) U₂ r₂ (y, ν)‖ ≤ 1 / 1024) :
    (∀ z, NearBlock L y z → NearBlock L (shiftSite4D y ν) z →
      ‖passage r₁ r₂ (shiftSite4D y ν, z) - passage r₁ r₂ (y, z)‖ ^ 2 ≤
        128 * linkGain L U₁ U₂ r₁ r₂ y ν + 360000 * ((J : ℝ) + 1) ^ 2 *
          (fieldDiff L U₁ U₂ r₁ r₂ y + fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν))) ∧
      lineDiff L U₁ U₂ r₁ r₂ y ν ≤ 256 * linkGain L U₁ U₂ r₁ r₂ y ν +
        730000 * ((J : ℝ) + 1) ^ 2 *
          (fieldDiff L U₁ U₂ r₁ r₂ y + fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν)) := by
  have hL0 : 0 < L := by
    rw [hL]
    exact Nat.two_pow_pos J
  rw [stepMean_eq_base hL0 hNf h4] at m₁ m₂
  obtain ⟨h1, h2⟩ := transition_sq_le (ν := ν) (w₂ := framedField L U₂ r₂ (shiftSite4D y ν)) hL
    (unitLinks_framedField L U₁ r₁ y) (unitLinks_framedField L U₂ r₂ y)
    (unitLinks_framedField L U₁ r₁ _) (unitFrame_change1 L y ν r₁) (unitFrame_change1 L y ν r₂)
    (fun μ a ↦ change1_up hNf U₁ r₁ y ν μ a) (fun μ a ↦ change1_up hNf U₂ r₂ y ν μ a) S₁ S₂ hS
    (fun a ↦ framedLine_split hNf U₁ r₁ y ν a) (fun a ↦ framedLine_split hNf U₂ r₂ y ν a) m₁ m₂
  rw [← stepMean_eq_base hL0 hNf h4, ← stepMean_eq_base hL0 hNf h4] at h1 h2
  rw [← lineDiff_out hL0 hNf h4] at h2
  refine ⟨fun z hz hz' ↦ ?_, h2⟩
  obtain ⟨a, ha, he⟩ := exists_overlap hL0 hNf h4 hz hz'
  refine le_trans (le_of_eq ?_) (h1 a ha)
  refine congrArg (fun x : ℝ ↦ x ^ 2) ?_
  have e1 : ∀ r : Site4D Nc × Site4D Nf → SU2Group,
      change1 L y ν r a = star (quat (r (y, z))) * quat (r (shiftSite4D y ν, z)) := fun r ↦ by
    have h3 : z = pt (cubeBase L y) (ahead a ν L) := he.trans (place_shift hNf y ν a)
    change star (quat (r (y, pt (cubeBase L y) (ahead a ν L)))) *
      quat (r (shiftSite4D y ν, pt (cubeBase L (shiftSite4D y ν)) a)) = _
    rw [← h3, ← he]
  rw [e1, e1]
  have e2 : passage r₁ r₂ (shiftSite4D y ν, z) - passage r₁ r₂ (y, z) =
      quat (r₁ (y, z)) * (star (quat (r₁ (y, z))) * quat (r₁ (shiftSite4D y ν, z)) -
        star (quat (r₂ (y, z))) * quat (r₂ (shiftSite4D y ν, z))) *
          star (quat (r₂ (shiftSite4D y ν, z))) := by
    unfold passage
    have h5 : quat (r₁ (y, z)) * (star (quat (r₂ (y, z))) * quat (r₂ (shiftSite4D y ν, z))) *
        star (quat (r₂ (shiftSite4D y ν, z))) = quat (r₁ (y, z)) * star (quat (r₂ (y, z))) := by
      rw [mul_assoc, mul_assoc, mul_star_of_unit (norm_quat _), mul_one]
    have h6 : quat (r₁ (y, z)) * (star (quat (r₁ (y, z))) * quat (r₁ (shiftSite4D y ν, z))) =
        quat (r₁ (shiftSite4D y ν, z)) := by
      rw [← mul_assoc, mul_star_of_unit (norm_quat _), one_mul]
    rw [quat_mul, quat_mul, quat_inv_star, quat_inv_star, mul_sub, sub_mul, h5, h6]
  rw [e2, norm_mul, norm_mul, norm_star, norm_quat, norm_quat, one_mul, mul_one]

end Pairs

/-! ## Section 3. The difference of the framed fields in one cube -/

section OneCube

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}
  {U U₁ U₂ : Link4D Nf → SU2Group} {r r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group} {y : Site4D Nc} {α₁ α₂ δ τ T : ℝ}

/-- The gap of a plaquette of the torus. -/
def siteGap (U : Link4D Nf → SU2Group) (z : Site4D Nf) (a b : Fin 4) : ℍ :=
  quat (U (z, a)) * quat (U (shiftSite4D z a, b)) - quat (U (z, b)) * quat (U (shiftSite4D z b, a))

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem gap_place (y : Site4D Nc) (U : Link4D Nf → SU2Group) (a b : Fin 4) (p : Pt) :
    gap (boxField L y U) a b p = siteGap U (pt (cubeBase L y) p) a b := by
  unfold siteGap
  rw [shift_place, shift_place]
  rfl

/-- **(3) `blockGap`.** The squared differences of the plaquettes of two fields in one block. -/
def blockGap (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  ∑ z ∈ univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y),
    ∑ a, ∑ b, ‖siteGap U₁ z a b - siteGap U₂ z a b‖ ^ 2

omit [∀ μ, NeZero (Nc μ)] in
theorem blockGap_nonneg (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ blockGap L U₁ U₂ y :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The same in the letters of the cube of `y`. -/
theorem midDiff_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) (y : Site4D Nc) :
    midDiff L (boxField L y U₁) (boxField L y U₂) = blockGap L U₁ U₂ y := by
  have h := sum_block (Nf := Nf) hL hNf h4 y (c := fun _ ↦ 1) (fun _ ↦ one_le_two) fun z ↦
    ∑ a, ∑ b, ‖siteGap U₁ z a b - siteGap U₂ z a b‖ ^ 2
  rw [pt_before] at h
  refine Eq.trans ?_ h.symm
  refine (sum_midFaces fun p ↦ ‖gap (boxField L y U₁) p.2.1 p.2.2 p.1 -
    gap (boxField L y U₂) p.2.1 p.2.2 p.1‖ ^ 2).trans ?_
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
    rw [gap_place, gap_place]

/-- **(3) `gapDiff_box_le`.** The differences of the gaps in a cube, by its blocks. -/
theorem gapDiff_box_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) (y : Site4D Nc) :
    gapDiff (cubeBox L) (boxField L y U₁) (boxField L y U₂) ≤
      ∑ c ∈ nearSites, blockGap L U₁ U₂ (pt (before y) c) := by
  have h1 : ∑ a, ∑ b, ∑ p ∈ sites (cubeBox L),
      ‖gap (boxField L y U₁) a b p - gap (boxField L y U₂) a b p‖ ^ 2 =
        ∑ p ∈ sites (cubeBox L), ∑ a, ∑ b, ‖siteGap U₁ (pt (cubeBase L y) p) a b -
          siteGap U₂ (pt (cubeBase L y) p) a b‖ ^ 2 := by
    rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
      rw [gap_place, gap_place]
  have h2 := sum_box_blocks hL hNf h4 y fun z : Site4D Nf ↦
    ∑ a, ∑ b, ‖siteGap U₁ z a b - siteGap U₂ z a b‖ ^ 2
  refine le_trans ?_ (le_of_eq (h1.trans h2))
  unfold gapDiff
  exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ (mem_plaqs.mp hp).1) fun _ _ _ ↦ sq_nonneg _

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem meanGain_star (M₁ M₂ : ℍ) : meanGain (star M₁) (star M₂) = meanGain M₁ M₂ := by
  unfold meanGain
  rw [norm_star, norm_star, inner_star_star]

/-- What the noises at a coarse site give to the difference of the framed fields there. -/
def noisePart (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (τ : ℝ) (y : Site4D Nc) (ν : Fin 4) : ℝ :=
  4 * τ * lineDiff L U₁ U₂ r₁ r₂ y ν + 8 * linkGain L U₁ U₂ r₁ r₂ y ν

/-- **(3) `fieldDiff_le`.** THE DIFFERENCE OF THE FRAMED FIELDS OF TWO PAIRS IN THE CUBE OF `y`,
    when no other frame of `y` lowers the energy of either pair by more than `δ`: it is paid by the
    differences of the plaquettes and by the gains of the eight coarse links at `y`. -/
theorem fieldDiff_le (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (d0 : 0 ≤ δ)
    (hs : size (cubeBox L) (framedField L U₁ r₁ y) + size (cubeBox L) (framedField L U₂ r₂ y) ≤
      1 / 2560)
    (hlow₁ : ∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r₁ (y', z)) →
      siteCost α₁ α₂ L U₁ r₁ V y ≤ siteCost α₁ α₂ L U₁ r' V y + δ)
    (hlow₂ : ∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r₂ (y', z)) →
      siteCost α₁ α₂ L U₂ r₂ V y ≤ siteCost α₁ α₂ L U₂ r' V y + δ)
    (hM₁ : ∀ ν, 1 / 2 ≤ ‖stepMean L (blockWeight L) U₁ r₁ (y, ν)‖ ∧
      1 / 2 ≤ ‖stepMean L (blockWeight L) U₁ r₁ (prev y ν, ν)‖)
    (hM₂ : ∀ ν, 1 / 2 ≤ ‖stepMean L (blockWeight L) U₂ r₂ (y, ν)‖ ∧
      1 / 2 ≤ ‖stepMean L (blockWeight L) U₂ r₂ (prev y ν, ν)‖)
    (hτ : ∀ ν, linkNoise L U₁ r₁ V y ν ≤ τ ∧ linkNoise L U₁ r₁ V (prev y ν) ν ≤ τ) :
    fieldDiff L U₁ U₂ r₁ r₂ y ≤
      320 * gapDiff (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y) +
        3840 * (α₁ / α₂) ^ 2 * ∑ ν, (noisePart L U₁ U₂ r₁ r₂ τ y ν +
          noisePart L U₁ U₂ r₁ r₂ τ (prev y ν) ν) +
            7464960 * (1 + α₁ / α₂) * (L : ℝ) ^ 4 * (δ * ((L : ℝ) ^ 2 / α₂)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨W, hW⟩ : ∃ W : (Link4D Nf → SU2Group) → (Site4D Nc × Site4D Nf → SU2Group) →
      Fin 4 ⊕ Fin 4 → Pt → ℍ, ∀ U r j b, W U r j b =
        star (boxFrame L y r y b) * pullWords L y U r j b := ⟨_, fun _ _ _ _ ↦ rfl⟩
  have e0 : ∀ U r, W U r = fun j b ↦ star (boxFrame L y r y b) * pullWords L y U r j b :=
    fun U r ↦ funext fun j ↦ funext fun b ↦ hW U r j b
  have uW : ∀ U r j b, ‖W U r j b‖ = 1 := fun U r j b ↦ by
    rw [hW, norm_mul, norm_star, unitFrame_boxFrame L y r y, norm_pullWords, one_mul]
  have mout : ∀ U r ν, baseMean (midBlock L) (W U r (Sum.inl ν)) =
      stepMean L (blockWeight L) U r (y, ν) := fun U r ν ↦ by
    rw [e0]
    exact wordMean_out hL hNf h4 y U r ν
  have min' : ∀ U r ν, baseMean (midBlock L) (W U r (Sum.inr ν)) =
      star (stepMean L (blockWeight L) U r (prev y ν, ν)) := fun U r ν ↦ by
    rw [e0]
    exact wordMean_in hL hNf h4 y U r ν
  -- the two frames cannot be lowered by much
  have low : ∀ U r, (∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) →
      siteCost α₁ α₂ L U r V y ≤ siteCost α₁ α₂ L U r' V y + δ) → ∀ χ, UnitFrame χ →
        frameCost (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2) (W U r) (pullLinks y V)
            (framedField L U r y) (fun _ ↦ 1) ≤
          frameCost (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2) (W U r) (pullLinks y V)
            (framedField L U r y) χ + δ * ((L : ℝ) ^ 2 / α₂) := fun U r hlow χ hχ ↦ by
    have h5 := frameCost_le_of_low h₂ hL hNf h4 hlow
      (unitFrame_mul (unitFrame_boxFrame L y r y) hχ)
    have h6 := frameCost_mul (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2) (pullWords L y U r)
      (pullLinks y V) (boxField L y U) (boxFrame L y r y) χ
    have h7 := frameCost_mul (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2) (pullWords L y U r)
      (pullLinks y V) (boxField L y U) (boxFrame L y r y) fun _ ↦ 1
    have h8 := congrArg (fun ζ ↦ frameCost (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2)
      (pullWords L y U r) (pullLinks y V) (boxField L y U) ζ)
        (funext fun b ↦ (mul_one (boxFrame L y r y b)).symm)
    rw [e0]
    exact ((h8.trans h7).symm.le.trans h5).trans (add_le_add h6.le le_rfl)
  have half : ∀ U r, (∀ ν, 1 / 2 ≤ ‖stepMean L (blockWeight L) U r (y, ν)‖ ∧
      1 / 2 ≤ ‖stepMean L (blockWeight L) U r (prev y ν, ν)‖) →
        ∀ j, 1 / 2 ≤ ‖baseMean (midBlock L) (W U r j)‖ := fun U r h j ↦ by
    rcases j with ν | ν
    · rw [mout]
      exact (h ν).1
    · rw [min', norm_star]
      exact (h ν).2
  have hτ' : ∀ j, noise (baseMean (midBlock L) (W U₁ r₁ j)) (pullLinks y V j) ≤ τ := fun j ↦ by
    rcases j with ν | ν
    · rw [mout]
      exact (hτ ν).1
    · rw [min']
      exact (noise_star _ _).le.trans (hτ ν).2
  have h9 := diffSize_pair_le (k := cubeBox L) (A := midBlock L) (V := pullLinks y V)
    (a₀ := α₁ / α₂) (l := (L : ℝ)) (n := 3 * (L : ℝ)) (δ := δ * ((L : ℝ) ^ 2 / α₂))
    (mul_pos (by norm_num) hL') (fun μ ↦ by
      change 3 * (L : ℝ) ≤ ((3 * L : ℕ) : ℝ)
      push_cast
      exact le_rfl) (fun μ ↦ by
      change ((3 * L : ℕ) : ℝ) ≤ 2 * (3 * (L : ℝ))
      push_cast
      linarith) hL' (card_midBlock L) (card_sites_cubeBox L).le (midBlock_subset L)
    (div_pos h₁ h₂).le (mul_nonneg d0 (div_nonneg (sq_nonneg _) h₂.le)) (uW U₁ r₁) (uW U₂ r₂)
    (fun j ↦ (norm_pullLinks y V j).le) (half U₁ r₁ hM₁) (half U₂ r₂ hM₂) hτ' (by
      rw [Fintype.card_sum, Fintype.card_fin]
      norm_num) hL1 (unitLinks_framedField L U₁ r₁ y) (unitLinks_framedField L U₂ r₂ y) hs
    (low U₁ r₁ hlow₁) (low U₂ r₂ hlow₂)
  have o1 : ∀ ν, 4 * τ * wordDiff (midBlock L) (W U₁ r₁ (Sum.inl ν)) (W U₂ r₂ (Sum.inl ν)) +
      8 * meanGain (baseMean (midBlock L) (W U₁ r₁ (Sum.inl ν)))
        (baseMean (midBlock L) (W U₂ r₂ (Sum.inl ν))) = noisePart L U₁ U₂ r₁ r₂ τ y ν :=
    fun ν ↦ by
      have h10 : wordDiff (midBlock L) (W U₁ r₁ (Sum.inl ν)) (W U₂ r₂ (Sum.inl ν)) =
          lineDiff L U₁ U₂ r₁ r₂ y ν := by
        rw [lineDiff_out hL hNf h4]
        unfold wordDiff
        refine congrArg (fun s : ℝ ↦ (#(midBlock L) : ℝ)⁻¹ * s) (sum_congr rfl fun b _ ↦ ?_)
        rw [hW, hW, pullWord_out, pullWord_out]
      rw [h10, mout, mout]
      rfl
  have o2 : ∀ ν, 4 * τ * wordDiff (midBlock L) (W U₁ r₁ (Sum.inr ν)) (W U₂ r₂ (Sum.inr ν)) +
      8 * meanGain (baseMean (midBlock L) (W U₁ r₁ (Sum.inr ν)))
        (baseMean (midBlock L) (W U₂ r₂ (Sum.inr ν))) =
          noisePart L U₁ U₂ r₁ r₂ τ (prev y ν) ν := fun ν ↦ by
      have h10 : wordDiff (midBlock L) (W U₁ r₁ (Sum.inr ν)) (W U₂ r₂ (Sum.inr ν)) =
          lineDiff L U₁ U₂ r₁ r₂ (prev y ν) ν := by
        rw [lineDiff_in hL hNf h4]
        unfold wordDiff
        refine congrArg (fun s : ℝ ↦ (#(midBlock L) : ℝ)⁻¹ * s) (sum_congr rfl fun b hb ↦ ?_)
        rw [hW, hW, pullWord_in y U₁ r₁ ν hb, pullWord_in y U₂ r₂ ν hb]
      rw [h10, min', min', meanGain_star]
      rfl
  rw [Fintype.sum_sum_type, sum_congr rfl fun ν _ ↦ o1 ν, sum_congr rfl fun ν _ ↦ o2 ν,
    ← sum_add_distrib] at h9
  exact h9

/-- **(3) `gapDiff_framed_le`.** The gaps of the framed fields, by the plaquettes of the two fields
    and the energy of one of them, in a gauge where the frames of `y` are near. -/
theorem gapDiff_framed_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hT : ∀ z, NearBlock L y z → ‖quat (r₁ (y, z)) - quat (r₂ (y, z))‖ ≤ T) :
    gapDiff (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y) ≤
      2 * ∑ c ∈ nearSites, blockGap L U₁ U₂ (pt (before y) c) +
        8 * T ^ 2 * ∑ c ∈ nearSites, blockPlaq L U₂ (pt (before y) c) := by
  have h1 := gapDiff_turn_le (k := cubeBox L) (unitFrame_boxFrame L y r₁ y)
    (unitFrame_boxFrame L y r₂ y) (T := T) (fun a ha ↦ hT _ (near_place hL hNf y ha))
    (boxField L y U₁) (boxField L y U₂)
  have h2 := gapDiff_box_le hL hNf h4 U₁ U₂ y
  have h3 := mul_le_mul_of_nonneg_left (energy_box_le hL hNf h4 y U₂)
    (by positivity : 0 ≤ 8 * T ^ 2)
  unfold framedField
  linarith

end OneCube

/-! ## Section 4. One gauge near a coarse site -/

section Gauge

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}

theorem passage_turned (g : Site4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (z : Site4D Nf) :
    passage r₁ (turnedFrames g r₂) (y, z) = passage r₁ r₂ (y, z) * quat (g z)⁻¹ := by
  unfold passage turnedFrames
  rw [← quat_mul]
  refine congrArg quat ?_
  group

/-- **(4) `InGauge`.** TWO FAMILIES OF FRAMES IN ONE GAUGE. At a fine site where the passages at all
    coarse sites near it are within `T ≤ 1 / 2` of one another, the frames are within `2 T`, and the
    links of any two fields from this site are within four times the differences of the framed links
    and `T / L`. -/
def InGauge (L : ℕ) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) : Prop :=
  ∀ (z : Site4D Nf) (T : ℝ), 0 ≤ T → T ≤ 1 / 2 →
    (∀ y y', NearBlock L y z → NearBlock L y' z →
      ‖passage r₁ r₂ (y, z) - passage r₁ r₂ (y', z)‖ ≤ T) →
    (∀ y, NearBlock L y z → ‖quat (r₁ (y, z)) - quat (r₂ (y, z))‖ ≤ 2 * T) ∧
      ∀ (U₁ U₂ : Link4D Nf → SU2Group) (μ : Fin 4) (B : ℝ),
        (∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
          ‖quat (framedLink U₁ (fun x ↦ r₁ (y, x)) (z, μ)) -
            quat (framedLink U₂ (fun x ↦ r₂ (y, x)) (z, μ))‖ ≤ B) →
        ‖quat (U₁ (z, μ)) - quat (U₂ (z, μ))‖ ≤ 4 * (B + T / L)

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(4) `exists_inGauge`.** Any two families of frames are in one gauge after a turn of the fine
    lattice. -/
theorem exists_inGauge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) :
    ∃ g : Site4D Nf → SU2Group, InGauge L r₁ (turnedFrames g r₂) := by
  obtain ⟨g, hg⟩ := exists_common_gauge hL hNf r₁ r₂
  refine ⟨g, fun z T T0 T1 hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hg z T T0 T1 fun y y' hy hy' ↦ by
    have h3 := hT y y' hy hy'
    rwa [passage_turned, passage_turned, ← sub_mul, norm_mul, norm_quat, mul_one] at h3
  refine ⟨h1, fun U₁ U₂ μ B hB ↦ ?_⟩
  have h3 := h2 U₁ (turnedField (fun z ↦ (g z)⁻¹) U₂) μ B fun y hy hy' ↦ by
    have h5 := framedLink_turned g (turnedField (fun z ↦ (g z)⁻¹) U₂) r₂ y (z, μ)
    rw [turnedField_inv'] at h5
    rw [← h5]
    exact hB y hy hy'
  rwa [turnedField_inv'] at h3

end Gauge

section Near

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- **(4) `nearSum`.** The sum of a function over the coarse sites at most `n` steps from `y` along
    every axis. -/
def nearSum (n : ℕ) (F : Site4D Nc → ℝ) (y : Site4D Nc) : ℝ :=
  ∑ c ∈ Fintype.piFinset fun _ : Fin 4 ↦ range (2 * n + 1),
    F (pt (fun μ ↦ y μ - (n : ZMod (Nc μ))) c)

theorem exists_of_within {n : ℕ} {y y' : Site4D Nc} (h : Within n y y') :
    ∃ c ∈ Fintype.piFinset fun _ : Fin 4 ↦ range (2 * n + 1),
      y' = pt (fun μ ↦ y μ - (n : ZMod (Nc μ))) c := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨t, Fintype.mem_piFinset.mpr fun μ ↦ mem_range.mpr (Nat.lt_succ_of_le (ht μ)),
    funext fun μ ↦ ?_⟩
  change y' μ = y μ - (n : ZMod (Nc μ)) + ((t μ : ℕ) : ZMod (Nc μ))
  linear_combination e μ

theorem within_pt (n : ℕ) (y : Site4D Nc) {c : Pt}
    (hc : c ∈ Fintype.piFinset fun _ : Fin 4 ↦ range (2 * n + 1)) :
    Within n y (pt (fun μ ↦ y μ - (n : ZMod (Nc μ))) c) := by
  refine ⟨c, fun μ ↦ Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hc μ)), fun μ ↦ ?_⟩
  change y μ - (n : ZMod (Nc μ)) + ((c μ : ℕ) : ZMod (Nc μ)) + (n : ZMod (Nc μ)) =
    y μ + ((c μ : ℕ) : ZMod (Nc μ))
  ring

theorem le_nearSum {n : ℕ} {F : Site4D Nc → ℝ} (F0 : ∀ y, 0 ≤ F y) {y y' : Site4D Nc}
    (h : Within n y y') : F y' ≤ nearSum n F y := by
  obtain ⟨c, hc, rfl⟩ := exists_of_within h
  exact single_le_sum (f := fun c : Pt ↦ F (pt (fun μ ↦ y μ - (n : ZMod (Nc μ))) c))
    (fun _ _ ↦ F0 _) hc

theorem nearSum_le {n : ℕ} {F : Site4D Nc → ℝ} {y : Site4D Nc} {B : ℝ}
    (h : ∀ y', Within n y y' → F y' ≤ B) : nearSum n F y ≤ (2 * (n : ℝ) + 1) ^ 4 * B := by
  refine (sum_le_sum fun c hc ↦ h _ (within_pt n y hc)).trans (le_of_eq ?_)
  rw [sum_const, Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem nearSum_nonneg {n : ℕ} {F : Site4D Nc → ℝ} (F0 : ∀ y, 0 ≤ F y) (y : Site4D Nc) :
    0 ≤ nearSum n F y := sum_nonneg fun _ _ ↦ F0 _

/-- Two coarse sites near one fine site are at most two steps apart. -/
theorem within_of_near {y y' : Site4D Nc} {z : Site4D Nf} (h : NearBlock L y z)
    (h' : NearBlock L y' z) : Within 2 y y' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  have b1 : ∀ μ, (t μ : ℕ) ≤ 2 := fun μ ↦ Nat.le_of_lt_succ (t μ).isLt
  have b2 : ∀ μ, (t' μ : ℕ) ≤ 2 := fun μ ↦ Nat.le_of_lt_succ (t' μ).isLt
  refine ⟨fun μ ↦ (t μ : ℕ) + 2 - (t' μ : ℕ), fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 := b1 μ
    change (t μ : ℕ) + 2 - (t' μ : ℕ) ≤ 2 * 2
    omega
  · have h1 := ht μ
    have h2 := ht' μ
    rw [h1] at h2
    change y' μ + ((2 : ℕ) : ZMod (Nc μ)) = y μ + (((t μ : ℕ) + 2 - (t' μ : ℕ) : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_sub ((b2 μ).trans (Nat.le_add_left 2 _)), Nat.cast_add]
    linear_combination -h2

theorem add_pow_four_le {a b : ℝ} : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := add_sq_le
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2) := add_sq_le
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := h2
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 8 * (a ^ 4 + b ^ 4) := by ring

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {y : Site4D Nc} {s : ℝ}

/-- **(4) `NearPair`.** Two pairs near a coarse site `y`: at the coarse sites up to two steps from
    `y` the framed fields differ by at most `s ^ 2`, and the passages at two neighbours by at most
    `s`. -/
structure NearPair (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (s : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : 32 * s ≤ 1
  field : ∀ y', Within 2 y y' → fieldDiff L U₁ U₂ r₁ r₂ y' ≤ s ^ 2
  step : ∀ y' ν, Within 2 y y' → ∀ z, NearBlock L y' z → NearBlock L (shiftSite4D y' ν) z →
    ‖passage r₁ r₂ (shiftSite4D y' ν, z) - passage r₁ r₂ (y', z)‖ ≤ s

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem passage_near (h : NearPair L U₁ U₂ r₁ r₂ y s) {z : Site4D Nf} (hz : NearBlock L y z) :
    ∀ y' y'', NearBlock L y' z → NearBlock L y'' z →
      ‖passage r₁ r₂ (y', z) - passage r₁ r₂ (y'', z)‖ ≤ 16 * s :=
  spread_of_steps (f := fun y' ↦ passage r₁ r₂ (y', z))
    (fun y' ν hy' hν ↦ h.step y' ν (within_of_near hz hy') z hy' hν) h.s0

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(4) `frames_near`.** The frames of two pairs in one gauge, near `y`. -/
theorem frames_near (hG : InGauge L r₁ r₂) (h : NearPair L U₁ U₂ r₁ r₂ y s) {z : Site4D Nf}
    (hz : NearBlock L y z) {y' : Site4D Nc} (hy' : NearBlock L y' z) :
    ‖quat (r₁ (y', z)) - quat (r₂ (y', z))‖ ≤ 32 * s := by
  have h1 := (hG z (16 * s) (mul_nonneg (by norm_num) h.s0) (by linarith [h.s1])
    (passage_near h hz)).1 y' hy'
  linarith

/-- The framed links of the cube of a coarse site, in the fourth powers. -/
theorem sum_framed_four_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    ∑ l ∈ cubeLinks L y, ‖quat (framedLink U₁ (fun x ↦ r₁ (y, x)) l) -
      quat (framedLink U₂ (fun x ↦ r₂ (y, x)) l)‖ ^ 4 ≤ fieldDiff L U₁ U₂ r₁ r₂ y ^ 2 := by
  have h1 := sum_four_le_diffSize (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y)
  have h2 : √(diffSize (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y)) ^ 4 =
      fieldDiff L U₁ U₂ r₁ r₂ y ^ 2 := by
    have h3 := Real.sq_sqrt (fieldDiff_nonneg L U₁ U₂ r₁ r₂ y)
    calc √(fieldDiff L U₁ U₂ r₁ r₂ y) ^ 4 = (√(fieldDiff L U₁ U₂ r₁ r₂ y) ^ 2) ^ 2 := by ring
      _ = fieldDiff L U₁ U₂ r₁ r₂ y ^ 2 := by rw [h3]
  rw [h2, sum_allLinks (cubeBox L) fun i ↦
    ‖framedField L U₁ r₁ y i.1 i.2 - framedField L U₂ r₂ y i.1 i.2‖ ^ 4] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [sum_cubeLinks hL hNf h4 y]
  exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun a _ ↦ by
    rw [framed_place, framed_place]
    rfl

/-- **(4) `links_near`.** THE LINKS OF TWO PAIRS IN ONE GAUGE, near `y`: in the fourth powers over
    the cube of `y` they differ by `500 s`, for every side of the blocks. -/
theorem links_near (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hG : InGauge L r₁ r₂) (h : NearPair L U₁ U₂ r₁ r₂ y s) :
    ∑ l ∈ cubeLinks L y, ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ (500 * s) ^ 4 := by
  classical
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨φ, hφ⟩ : ∃ φ : Site4D Nc → Link4D Nf → ℝ, ∀ y' l, φ y' l =
      ‖quat (framedLink U₁ (fun x ↦ r₁ (y', x)) l) -
        quat (framedLink U₂ (fun x ↦ r₂ (y', x)) l)‖ := ⟨_, fun _ _ ↦ rfl⟩
  have φ0 : ∀ y' l, 0 ≤ φ y' l := fun y' l ↦ by
    rw [hφ]
    exact norm_nonneg _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Link4D Nf → Site4D Nc → ℝ, ∀ l y', ψ l y' =
      if l ∈ cubeLinks L y' then φ y' l ^ 4 else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have ψ0 : ∀ l y', 0 ≤ ψ l y' := fun l y' ↦ by
    rw [hψ]
    split_ifs
    · exact pow_nonneg (φ0 _ _) 4
    · exact le_rfl
  have mem : ∀ (l : Link4D Nf) (y' : Site4D Nc), l ∈ cubeLinks L y' ↔
      NearBlock L y' l.1 ∧ NearBlock L y' (shiftSite4D l.1 l.2) := fun l y' ↦ by
    unfold cubeLinks
    rw [mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  -- one link
  have one : ∀ l ∈ cubeLinks L y, ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤
      2048 * (nearSum 2 (ψ l) y + (16 * s / L) ^ 4) := by
    rintro ⟨z, μ⟩ hl
    obtain ⟨n1, n2⟩ := (mem _ _).mp hl
    obtain ⟨y', hy', hmax⟩ := exists_max_image (univ.filter fun y' : Site4D Nc ↦
      (z, μ) ∈ cubeLinks L y') (fun y' ↦ φ y' (z, μ)) ⟨y, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    have hy2 := (mem_filter.mp hy').2
    have h1 := (hG z (16 * s) (mul_nonneg (by norm_num) h.s0) (by linarith [h.s1])
      (passage_near h n1)).2 U₁ U₂ μ (φ y' (z, μ)) fun y'' h1 h2 ↦ by
        have h3 := hmax y'' (mem_filter.mpr ⟨mem_univ _, (mem _ _).mpr ⟨h1, h2⟩⟩)
        rwa [hφ y'' (z, μ)] at h3
    have h2 : φ y' (z, μ) ^ 4 ≤ nearSum 2 (ψ (z, μ)) y := by
      have h3 := le_nearSum (ψ0 (z, μ)) (within_of_near n1 ((mem _ _).mp hy2).1)
      rw [hψ] at h3
      simp only [hy2, ↓reduceIte] at h3
      exact h3
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
    rw [mul_pow]
    have h3 : (φ y' (z, μ) + 16 * s / L) ^ 4 ≤ 8 * (φ y' (z, μ) ^ 4 + (16 * s / L) ^ 4) :=
      add_pow_four_le
    linarith
  have h1 := sum_le_sum one
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h1
  -- the framed links
  have h2 : ∑ l ∈ cubeLinks L y, nearSum 2 (ψ l) y ≤ 625 * s ^ 4 := by
    unfold nearSum
    rw [sum_comm]
    have h3 : ∀ y', Within 2 y y' → ∑ l ∈ cubeLinks L y, ψ l y' ≤ s ^ 4 := fun y' hy' ↦ by
      have h5 : ∑ l ∈ cubeLinks L y, ψ l y' ≤ ∑ l ∈ cubeLinks L y', φ y' l ^ 4 := by
        refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ ψ0 l y').trans
          (le_of_eq ?_)
        rw [sum_congr rfl fun l _ ↦ hψ l y', ← sum_filter]
        exact sum_congr (by
          ext l
          rw [mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩) fun _ _ ↦ rfl
      have h6 := sum_framed_four_le hL hNf h4 U₁ U₂ r₁ r₂ y'
      have h7 := pow_le_pow_left₀ (fieldDiff_nonneg L U₁ U₂ r₁ r₂ y') (h.field y' hy') 2
      have h8 : (s ^ 2) ^ 2 = s ^ 4 := by ring
      rw [h8] at h7
      refine h5.trans (le_trans (le_of_eq ?_) (h6.trans h7))
      exact sum_congr rfl fun l _ ↦ by rw [hφ]
    have h5 := nearSum_le (n := 2) (F := fun y' ↦ ∑ l ∈ cubeLinks L y, ψ l y') (y := y) h3
    refine le_trans h5 (le_of_eq ?_)
    norm_num
  -- the number of the links
  have h3 : (#(cubeLinks L y : Finset (Link4D Nf)) : ℝ) ≤ 324 * (L : ℝ) ^ 4 := by
    have h5 := sum_cubeLinks hL hNf h4 y (Nf := Nf) fun _ ↦ (1 : ℝ)
    rw [← sum_allLinks (cubeBox L) fun _ ↦ (1 : ℝ), sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, mul_one] at h5
    rw [h5]
    exact card_allLinks_le L
  have h5 : (0 : ℝ) ≤ (16 * s / L) ^ 4 :=
    pow_nonneg (div_nonneg (mul_nonneg (by norm_num) h.s0) hL'.le) 4
  have h6 := mul_le_mul_of_nonneg_right h3 h5
  have h7 : 324 * (L : ℝ) ^ 4 * (16 * s / L) ^ 4 = 21233664 * s ^ 4 * ((L : ℝ) / L) ^ 4 := by ring
  rw [h7, div_self hL'.ne', one_pow, mul_one] at h6
  have h8 : 0 ≤ s ^ 4 := pow_nonneg h.s0 4
  have h9 : (500 * s) ^ 4 = 62500000000 * s ^ 4 := by ring
  rw [h9]
  linarith

end Near

end

end Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
