/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D
import Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D
/-!
# The gap of the block potential near the least pair, in powers of the side

Namespace `Aperanton.TheGapOfTheBlockPotentialNearTheLeastPairInPowersOfTheSide4D`.

## What it binds

One block step of SU(2) with frames over a held coarse field, on Wilson's weight at the coupling
`κ`. `coordPot` is its potential in coordinates of the exponential charts round any point, a
function of the fine links and the frames: the plaquettes with the sharpness `κ`, the frames of the
coarse sites with `α₂ κ / (2 L ^ 2)`, the coarse links with `α₁ κ / 4`, both with their normalisers,
a pull of the sharpness `κ` on every own frame, and the densities of the charts. `sideNumber α₁ α₂`
is one number that the side `L` has to exceed.

## What it proves

1. `sharp_of_side`: the sharpnesses pay for a gain of `κ / L ^ 17` in every cell; `loss_of_side`:
   defects of at most `1 / L ^ 24` cost less than that.
2. `regularSite_of_side`, `regularSite_near`: a coarse site with defects of at most `1 / L ^ 30` is
   regular with the number `1 / L ^ 24`, and so is every configuration within `1 / L ^ 32` of a
   reference with defects of at most `1 / (2 L ^ 30)`, for couplings between `L ^ 60` and `exp L`.
3. `gap_near_reference`: THE GAP NEAR THE LEAST PAIR. In every direction that moves cells only where
   the point is near the reference the form of the second derivatives of the potential is at least
   `κ / (8 L ^ 17)` times the square of the direction. What the point is elsewhere is free.
4. `rows_everywhere`: AT EVERY CONFIGURATION the rows of the second derivatives, with an exponential
   weight in the distance, are at most `κ ^ 2 L ^ 13`.

## The proof

With the inverse `u` of the side every condition is an identity between powers of `L` and `u` and
one inequality `c u ≤ 1`. The mean energies of the normalisers are bounded by the volume of small
balls near the reference, and by the number of the cells elsewhere.

## The row

This is the second of the two statements on one ball of cells by which outsides are exchanged across
a clean layer of the coarse field: where the cells are near the reference the potential of the free
ones has a gap, whatever the cells beyond are.

## The constants at the values the hypotheses force

`sideNumber` is `10 ^ 14 (1 + α₁ + α₂ + 1 / α₁ + 1 / α₂ + α₁ / α₂)` and two numbers of the group.
AGAINST THE QUANTITIES THEY STAND BESIDE: the gap is `κ / (8 L ^ 17)` and the rows `κ ^ 2 L ^ 13`;
for `κ` between `L ^ 60` and a fixed power `L ^ C` both are `κ` times powers of the side.

## The controls

The coarse field one: the field one with frames one is a reference with defects zero. The forged
claim leaves the factor `exp (δ R)` out of the rows: two cells that one term reads have a distance.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`sideNumber`; `mul_le_one_of_le`; `sideNumber_parts`; `frame_sharpness_eq`; `pow_le_pow_of_unit`;
`sharp_of_side`; `loss_of_side`; `exists_large_nat`; `regularSite_of_side`; `regularSite_near`;
`meanAtMost_everywhere`; `gap_near_reference`; `rows_everywhere`.

## The domain of the statements

SU(2) in four dimensions; every torus with `Nf = L Nc`, `4 ≤ Nc μ`; every coarse field; sides above
`sideNumber α₁ α₂` for `α₁`, `α₂` positive; couplings `κ ≥ L ^ 60`, for the gap also `κ ≤ exp L`.
-/

set_option autoImplicit false

namespace Aperanton.TheGapOfTheBlockPotentialNearTheLeastPairInPowersOfTheSide4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (card_cubeLinks_le_side)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.TwistedSecondDerivative4D (hess)
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (jacFormConst jacFormConst_nonneg)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
open Aperanton.EveryTermOfTheBlockPotentialHasSecondDerivativesBoundedFromBothSides4D (meanSite_le
  meanValue_le)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D
open Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
  (SmallSite regularSite_of_small)
open Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
  (NearRef)
open Aperanton.TheLeastPairOfABlockStepAndAllNearItAreRegularDeepInsideAWindow4D
  (smallSite_of_nearRef)

/-! ## 1. The number that the side has to exceed -/

section Number

/-- **`sideNumber`.** The number of `α₁` and `α₂` that the side of the blocks has to exceed. -/
def sideNumber (α₁ α₂ : ℝ) : ℝ :=
  100000000000000 * (1 + α₁ + α₂ + 1 / α₁ + 1 / α₂ + α₁ / α₂) +
    jacFormConst su2Subgroup isClosed_su2Subgroup + (dim2 : ℝ)

variable {α₁ α₂ l u c : ℝ}

/-- What a side above a number `c` does: its inverse `u` makes `c u` at most one. -/
theorem mul_le_one_of_le (hu : l * u = 1) (u0 : 0 < u) (h : c ≤ l) : c * u ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_right h u0.le
  rwa [hu] at h1

/-- The parts of the number of the side, each times the inverse of the side. -/
theorem sideNumber_parts (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hu : l * u = 1) (u0 : 0 < u)
    (h : sideNumber α₁ α₂ ≤ l) : 100000000000000 * u ≤ 1 ∧ 100000000000000 * (α₁ * u) ≤ 1 ∧
      100000000000000 * (α₂ * u) ≤ 1 ∧ 100000000000000 * u ≤ α₁ ∧ 100000000000000 * u ≤ α₂ ∧
        100000000000000 * (α₁ * u) ≤ α₂ ∧ jacFormConst su2Subgroup isClosed_su2Subgroup ≤ l ∧
          (dim2 : ℝ) ≤ l ∧ 100000000000000 ≤ l := by
  have p1 := one_div_pos.mpr h₁
  have p2 := one_div_pos.mpr h₂
  have p3 := div_pos h₁ h₂
  have p4 := jacFormConst_nonneg su2Subgroup isClosed_su2Subgroup
  have p5 : (0 : ℝ) ≤ (dim2 : ℝ) := Nat.cast_nonneg _
  unfold sideNumber at h
  have e4 := mul_le_one_of_le (c := 100000000000000 * (1 / α₁)) hu u0
    (by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂])
  have e5 := mul_le_one_of_le (c := 100000000000000 * (1 / α₂)) hu u0
    (by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂])
  have e6 := mul_le_one_of_le (c := 100000000000000 * (α₁ / α₂)) hu u0
    (by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂])
  refine ⟨mul_le_one_of_le hu u0 (by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂]), ?_, ?_, ?_,
    ?_, ?_, by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂],
    by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂],
    by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂]⟩
  · rw [← mul_assoc]
    exact mul_le_one_of_le hu u0 (by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂])
  · rw [← mul_assoc]
    exact mul_le_one_of_le hu u0 (by linarith only [h, p1, p2, p3, p4, p5, h₁, h₂])
  · have e := mul_le_mul_of_nonneg_left e4 h₁.le
    have e' : α₁ * (100000000000000 * (1 / α₁) * u) = 100000000000000 * u * (α₁ / α₁) := by ring
    rwa [e', div_self h₁.ne', mul_one, mul_one] at e
  · have e := mul_le_mul_of_nonneg_left e5 h₂.le
    have e' : α₂ * (100000000000000 * (1 / α₂) * u) = 100000000000000 * u * (α₂ / α₂) := by ring
    rwa [e', div_self h₂.ne', mul_one, mul_one] at e
  · have e := mul_le_mul_of_nonneg_left e6 h₂.le
    have e' : α₂ * (100000000000000 * (α₁ / α₂) * u) =
        100000000000000 * (α₁ * u) * (α₂ / α₂) := by ring
    rwa [e', div_self h₂.ne', mul_one, mul_one] at e

/-- The sharpness of the frames with the inverse of the side. -/
theorem frame_sharpness_eq (κ : ℝ) (hu : l * u = 1) :
    α₂ * κ / (2 * l ^ 2) = α₂ * κ * u ^ 2 / 2 := by
  have l0 : l ≠ 0 := left_ne_zero_of_mul_eq_one hu
  rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 l0))]
  have e : α₂ * κ * u ^ 2 / 2 * (2 * l ^ 2) = α₂ * κ * (l * u) ^ 2 := by ring
  rw [e, hu, one_pow, mul_one]

/-- A power of a number between zero and one is at most a lower power. -/
theorem pow_le_pow_of_unit {m n : ℕ} (u0 : 0 < u) (u1 : u ≤ 1) (h : m ≤ n) : u ^ n ≤ u ^ m :=
  pow_le_pow_of_le_one u0.le u1 h

end Number

/-! ## 2. The sharpnesses that pay -/

section Sharpness

variable {α₁ α₂ κ : ℝ} {L : ℕ}

/-- **THE SHARPNESSES OF A STEP PAY FOR A GAIN OF `κ / L ^ 17` IN EVERY CELL**: the plaquettes with
the sharpness `κ`, the frames with `α₂ κ / (2 L ^ 2)`, the coarse links with `α₁ κ / 4` and the
pulls on the own frames with `κ`, for every side `L` above `sideNumber α₁ α₂`. -/
theorem sharp_of_side (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hN : sideNumber α₁ α₂ ≤ L)
    (hκ : 0 ≤ κ) : Sharp L κ (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) κ
      (κ * (L : ℝ)⁻¹ ^ 17) ((L : ℝ)⁻¹ ^ 5) ((L : ℝ)⁻¹ ^ 10) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (L : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (L : ℝ)⁻¹ := ⟨_, rfl⟩
  have l0 : 0 < l := by
    rw [hl]
    exact Nat.cast_pos.mpr hL
  have hu : l * u = 1 := by
    rw [hu', ← hl]
    exact mul_inv_cancel₀ l0.ne'
  have u0 : 0 < u := by
    rw [hu', ← hl]
    exact inv_pos.mpr l0
  rw [← hl] at hN
  obtain ⟨q1, -, q3, q4, q5, q6, -, -, -⟩ := sideNumber_parts h₁ h₂ hu u0 hN
  have u1 : u ≤ 1 := by linarith only [q1, u0]
  have k1 : 0 ≤ κ * u ^ 7 := mul_nonneg hκ (pow_nonneg u0.le 7)
  have k2 : 0 ≤ κ * u ^ 10 := mul_nonneg hκ (pow_nonneg u0.le 10)
  have w1 : u ^ 4 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
  have w2 : u ^ 11 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
  rw [← hu', ← hl, frame_sharpness_eq κ hu]
  refine ⟨hκ, by positivity, by positivity, hκ, by positivity, by positivity,
    pow_le_one₀ u0.le u1, by positivity, pow_le_one₀ u0.le u1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hl]
    have e : u ^ 5 * (α₂ * κ * u ^ 2 / 2 * (46656 * l ^ 6)) * 81 =
        1889568 * (α₂ * u) * κ * (l * u) ^ 6 := by ring
    rw [e, hu, one_pow, mul_one]
    have h := mul_le_mul_of_nonneg_right q3 hκ
    linarith only [h, hκ, mul_nonneg (mul_pos h₂ u0).le hκ]
  · rw [← hl]
    have e : u ^ 10 * (α₁ * κ / 4 * (2601 * l ^ 2)) * 8 =
        5202 * (α₁ * u) * (κ * u ^ 7) * (l * u) ^ 2 := by ring
    have e' : u ^ 5 * (α₂ * κ * u ^ 2 / 2) / 4 = α₂ * (κ * u ^ 7) / 8 := by ring
    rw [e, e', hu, one_pow, mul_one]
    have h := mul_le_mul_of_nonneg_right q6 k1
    linarith only [h, mul_nonneg (mul_pos h₁ u0).le k1]
  · rw [← hl]
    have e : κ * u ^ 17 * (3125000000000 * l ^ 6) =
        3125000000000 * u ^ 4 * (κ * u ^ 7) * (l * u) ^ 6 := by ring
    have e' : u ^ 5 * (α₂ * κ * u ^ 2 / 2) / 4 = α₂ * (κ * u ^ 7) / 8 := by ring
    rw [e, e', hu, one_pow, mul_one]
    have h := mul_le_mul_of_nonneg_right
      (by linarith only [q5, w1] : 100000000000000 * u ^ 4 ≤ α₂) k1
    linarith only [h, mul_nonneg (pow_nonneg u0.le 4) k1]
  · rw [← hl]
    have e : κ * u ^ 17 * (3125000000000 * l ^ 6) =
        3125000000000 * u * (κ * u ^ 10) * (l * u) ^ 6 := by ring
    have e' : 3 / 8 * (u ^ 10 * (α₁ * κ / 4)) = 3 / 32 * (α₁ * (κ * u ^ 10)) := by ring
    rw [e, e', hu, one_pow, mul_one]
    have h := mul_le_mul_of_nonneg_right q4 k2
    linarith only [h, mul_nonneg u0.le k2]
  · rw [← hl]
    have e : κ * u ^ 17 * (3125000000000 * l ^ 6) =
        3125000000000 * u ^ 11 * κ * (l * u) ^ 6 := by ring
    rw [e, hu, one_pow, mul_one]
    have h := mul_le_mul_of_nonneg_right
      (by linarith only [q1, w2] : 100000000000000 * u ^ 11 ≤ 1) hκ
    linarith only [h, hκ, mul_nonneg (pow_nonneg u0.le 11) hκ]

/-- **THE DEFECTS THAT THE GAIN ALLOWS** are at most `1 / L ^ 24`. -/
theorem loss_of_side (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hN : sideNumber α₁ α₂ ≤ L)
    (hκ : 0 ≤ κ) : 416 * (L : ℝ) * (L : ℝ)⁻¹ ^ 24 ≤ 1 ∧
      35640000000 * (L : ℝ)⁻¹ ^ 24 * (α₂ * κ / (2 * (L : ℝ) ^ 2) * (L : ℝ) ^ 8 +
        α₁ * κ / 4 * (L : ℝ) ^ 2 + κ + κ) ≤ κ * (L : ℝ)⁻¹ ^ 17 / 9 := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (L : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (L : ℝ)⁻¹ := ⟨_, rfl⟩
  have l0 : 0 < l := by
    rw [hl]
    exact Nat.cast_pos.mpr hL
  have hu : l * u = 1 := by
    rw [hu', ← hl]
    exact mul_inv_cancel₀ l0.ne'
  have u0 : 0 < u := by
    rw [hu', ← hl]
    exact inv_pos.mpr l0
  rw [← hl] at hN
  obtain ⟨q1, q2, q3, -, -, -, -, -, -⟩ := sideNumber_parts h₁ h₂ hu u0 hN
  have u1 : u ≤ 1 := by linarith only [q1, u0]
  have k1 : 0 ≤ κ * u ^ 17 := mul_nonneg hκ (pow_nonneg u0.le 17)
  rw [← hu', ← hl, frame_sharpness_eq κ hu]
  constructor
  · have e : 416 * l * u ^ 24 = 416 * u ^ 23 * (l * u) := by ring
    rw [e, hu, mul_one]
    have w : u ^ 23 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    linarith only [w, q1]
  · have e : 35640000000 * u ^ 24 * (α₂ * κ * u ^ 2 / 2 * l ^ 8 + α₁ * κ / 4 * l ^ 2 + κ + κ) =
        17820000000 * (α₂ * u) * (κ * u ^ 17) * (l * u) ^ 8 +
          8910000000 * (α₁ * u) * u ^ 4 * (κ * u ^ 17) * (l * u) ^ 2 +
            71280000000 * u ^ 7 * (κ * u ^ 17) := by ring
    rw [e, hu, one_pow, one_pow, mul_one, mul_one]
    have w1 : u ^ 4 ≤ 1 := pow_le_one₀ u0.le u1
    have w2 : u ^ 7 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    have j1 : α₁ * u * u ^ 4 ≤ α₁ * u := mul_le_of_le_one_right (mul_pos h₁ u0).le w1
    have j2 : 17820000000 * (α₂ * u) + 8910000000 * (α₁ * u) * u ^ 4 + 71280000000 * u ^ 7 ≤
        1 / 9 := by
      have j3 : 8910000000 * (α₁ * u) * u ^ 4 = 8910000000 * (α₁ * u * u ^ 4) := by ring
      rw [j3]
      linarith only [j1, w2, q1, q2, q3]
    have j4 := mul_le_mul_of_nonneg_right j2 k1
    linarith only [j4]

end Sharpness

/-! ## 3. Small defects make a regular site, in powers of the side -/

section Regular

/-- A natural number above both sharpnesses, whose logarithm is at most twice the side. -/
theorem exists_large_nat {α₁ α₂ κ l : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) (l1 : 1 ≤ l)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ Real.exp l) (hl : 3 + 2 * α₁ + 2 * α₂ ≤ l) : ∃ M : ℕ, 0 < M ∧
      α₂ * κ / (2 * l ^ 2) ≤ (M : ℝ) ^ 2 ∧ α₁ * κ / 4 ≤ (M : ℝ) ^ 2 ∧ Real.log M ≤ 2 * l := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + α₁ + α₂) * Real.exp l := ⟨_, rfl⟩
  have e1 : (1 : ℝ) ≤ Real.exp l := Real.one_le_exp (zero_le_one.trans l1)
  have a1 : 1 ≤ 1 + α₁ + α₂ := by linarith only [h₁, h₂]
  have X1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le a1 e1
  have b1 : 0 ≤ α₁ * κ := mul_nonneg h₁.le hκ0
  have b2 : 0 ≤ α₂ * κ := mul_nonneg h₂.le hκ0
  have X2 : α₁ * κ + α₂ * κ ≤ X := by
    have j := mul_le_mul_of_nonneg_left hκ (add_pos h₁ h₂).le
    rw [hX]
    linarith only [j, e1]
  have hM : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hM' : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (zero_le_one.trans X1)
  have M1 : (1 : ℝ) ≤ (⌈X⌉₊ : ℝ) := X1.trans hM
  have M2 : (⌈X⌉₊ : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ 2 := le_self_pow₀ M1 two_ne_zero
  refine ⟨⌈X⌉₊, Nat.cast_pos.mp (zero_lt_one.trans_le M1), ?_, ?_, ?_⟩
  · have j : α₂ * κ / (2 * l ^ 2) ≤ α₂ * κ :=
      div_le_self b2 (by linarith only [one_le_pow₀ (n := 2) l1])
    linarith only [j, X2, hM, M2, b1]
  · linarith only [X2, hM, M2, b1, b2]
  · have j1 : (⌈X⌉₊ : ℝ) ≤ 2 * (1 + α₁ + α₂) * Real.exp l := by
      rw [hX] at hM' X1
      rw [hX]
      linarith only [hM', X1]
    have j2 := Real.log_le_log (zero_lt_one.trans_le M1) j1
    have p0 : 0 < 2 * (1 + α₁ + α₂) := by linarith only [h₁, h₂]
    rw [Real.log_mul p0.ne' (Real.exp_pos l).ne', Real.log_exp] at j2
    have j3 := Real.log_le_sub_one_of_pos p0
    linarith only [j2, j3, hl]

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {α₁ α₂ κ : ℝ} {L : ℕ}
  {V : Link4D Nc → SU2Group} {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group}
  {y : Site4D Nc}

/-- **DEFECTS OF AT MOST `1 / L ^ 30` MAKE A SITE REGULAR WITH THE NUMBER `1 / L ^ 24`**, for every
coupling `κ` between `L ^ 60` and `exp L`. -/
theorem regularSite_of_side (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (hN : sideNumber α₁ α₂ ≤ L)
    (hκ : (L : ℝ) ^ 60 ≤ κ) (hκ' : κ ≤ Real.exp L) (hs : SmallSite L V U r ((L : ℝ)⁻¹ ^ 30) y) :
    RegularSite L (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) V U r ((L : ℝ)⁻¹ ^ 24) y := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (L : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (L : ℝ)⁻¹ := ⟨_, rfl⟩
  have l0 : 0 < l := by
    rw [hl]
    exact Nat.cast_pos.mpr hL
  have hu : l * u = 1 := by
    rw [hu', ← hl]
    exact mul_inv_cancel₀ l0.ne'
  have u0 : 0 < u := by
    rw [hu', ← hl]
    exact inv_pos.mpr l0
  rw [← hl] at hN hκ hκ'
  obtain ⟨q1, q2, q3, q4, q5, -, -, -, q7⟩ := sideNumber_parts h₁ h₂ hu u0 hN
  have u1 : u ≤ 1 := by linarith only [q1, u0]
  have l1 : 1 ≤ l := by linarith only [q7]
  have κ0 : 0 < κ := (pow_pos l0 60).trans_le hκ
  have hl3 : 3 + 2 * α₁ + 2 * α₂ ≤ l := by
    have j1 := mul_le_mul_of_nonneg_left q2 l0.le
    have j2 := mul_le_mul_of_nonneg_left q3 l0.le
    have e1 : l * (100000000000000 * (α₁ * u)) = 100000000000000 * α₁ * (l * u) := by ring
    have e2 : l * (100000000000000 * (α₂ * u)) = 100000000000000 * α₂ * (l * u) := by ring
    rw [e1, hu, mul_one, mul_one] at j1
    rw [e2, hu, mul_one, mul_one] at j2
    linarith only [j1, j2, q7]
  obtain ⟨M, M0, s1, s2, s3⟩ := exists_large_nat h₁ h₂ l1 κ0.le hκ' hl3
  -- the coupling against the side
  have k1 : l ^ 10 ≤ κ * u ^ 50 := by
    have j := mul_le_mul_of_nonneg_right hκ (pow_nonneg u0.le 50)
    have e : l ^ 60 * u ^ 50 = l ^ 10 * (l * u) ^ 50 := by ring
    rwa [e, hu, one_pow, mul_one] at j
  have k2 : l ^ 5 ≤ l ^ 10 := pow_le_pow_right₀ l1 (by norm_num)
  have l5 : 1 ≤ l ^ 5 := one_le_pow₀ l1
  have w8 : u ^ 8 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
  have w12 : u ^ 12 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
  have w6 : u ^ 6 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
  have m0 : 0 < α₂ * κ * u ^ 2 / 2 := by positivity
  have a0 : 0 < α₁ * κ / 4 := by positivity
  rw [← hu'] at hs ⊢
  rw [← hl]
  rw [frame_sharpness_eq κ hu] at s1 ⊢
  have hη : u ^ 30 ≤ u ^ 24 := pow_le_pow_of_unit u0 u1 (by norm_num)
  -- the volume of the frames
  have c1 : 648 * l ^ 4 * (α₂ * κ * u ^ 2 / 2 * (u ^ 30) ^ 2 + 128 + Real.log M) ≤
      α₂ * κ * u ^ 2 / 2 * (u ^ 24) ^ 2 := by
    have j1 : 648 * l ^ 4 * (α₂ * κ * u ^ 2 / 2 * (u ^ 30) ^ 2) =
        648 * u ^ 8 * (α₂ * (κ * u ^ 50) / 2) * (l * u) ^ 4 := by ring
    have j2 : α₂ * κ * u ^ 2 / 2 * (u ^ 24) ^ 2 = α₂ * (κ * u ^ 50) / 2 := by ring
    have P0 : 0 ≤ α₂ * (κ * u ^ 50) / 2 := by positivity
    have j3 : 648 * u ^ 8 * (α₂ * (κ * u ^ 50) / 2) ≤ 1 / 2 * (α₂ * (κ * u ^ 50) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [w8, q1]) P0
    have j4 : 648 * l ^ 4 * (128 + Real.log M) ≤ 84240 * l ^ 5 := by
      have j5 : 128 + Real.log M ≤ 130 * l := by linarith only [s3, l1]
      have j6 := mul_le_mul_of_nonneg_left j5 (by positivity : 0 ≤ 648 * l ^ 4)
      have e : 648 * l ^ 4 * (130 * l) = 84240 * l ^ 5 := by ring
      rwa [e] at j6
    have j7 : 84240 * l ^ 5 ≤ 1 / 2 * (α₂ * (κ * u ^ 50) / 2) := by
      have j8 : l ^ 10 * α₂ ≤ α₂ * (κ * u ^ 50) := by
        have j := mul_le_mul_of_nonneg_left k1 h₂.le
        linarith only [j]
      have j9 : 100000000000000 * l ^ 9 ≤ l ^ 10 * α₂ := by
        have j := mul_le_mul_of_nonneg_left q5 (pow_nonneg l0.le 10)
        have e : l ^ 10 * (100000000000000 * u) = 100000000000000 * l ^ 9 * (l * u) := by ring
        rwa [e, hu, mul_one] at j
      have j10 : l ^ 5 ≤ l ^ 9 := pow_le_pow_right₀ l1 (by norm_num)
      linarith only [j8, j9, j10, l5]
    have e : 648 * l ^ 4 * (α₂ * κ * u ^ 2 / 2 * (u ^ 30) ^ 2 + 128 + Real.log M) =
        648 * l ^ 4 * (α₂ * κ * u ^ 2 / 2 * (u ^ 30) ^ 2) +
          648 * l ^ 4 * (128 + Real.log M) := by ring
    rw [e, j1, j2, hu, one_pow, mul_one]
    linarith only [j3, j4, j7]
  -- the volume of the value of a coarse link
  have c2 : 2 * u ^ 30 + √((2 * (α₁ * κ / 4 * (u ^ 30) ^ 2) + 64 + 8 * Real.log M) /
      (α₁ * κ / 4)) ≤ u ^ 24 := by
    have j1 : 2 * u ^ 30 ≤ 1 / 2 * u ^ 24 := by
      have e : 2 * u ^ 30 = 2 * u ^ 6 * u ^ 24 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith only [w6, q1]) (pow_nonneg u0.le 24)
    have j2 : √((2 * (α₁ * κ / 4 * (u ^ 30) ^ 2) + 64 + 8 * Real.log M) / (α₁ * κ / 4)) ≤
        1 / 2 * u ^ 24 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ a0]
      have P0 : 0 ≤ α₁ * (κ * u ^ 48) := by positivity
      have e1 : 2 * (α₁ * κ / 4 * (u ^ 30) ^ 2) = 1 / 2 * u ^ 12 * (α₁ * (κ * u ^ 48)) := by ring
      have e2 : (1 / 2 * u ^ 24) ^ 2 * (α₁ * κ / 4) = 1 / 16 * (α₁ * (κ * u ^ 48)) := by ring
      have j3 : 1 / 2 * u ^ 12 * (α₁ * (κ * u ^ 48)) ≤ 1 / 32 * (α₁ * (κ * u ^ 48)) :=
        mul_le_mul_of_nonneg_right (by linarith only [w12, q1]) P0
      have j4 : 64 + 8 * Real.log M ≤ 80 * l := by linarith only [s3, l1]
      have k3 : l ^ 10 ≤ κ * u ^ 48 := by
        have j : κ * u ^ 50 ≤ κ * u ^ 48 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_unit u0 u1 (by norm_num)) κ0.le
        exact k1.trans j
      have j5 : 80 * l ≤ 1 / 32 * (α₁ * (κ * u ^ 48)) := by
        have j8 := mul_le_mul_of_nonneg_left k3 h₁.le
        have j9 : 100000000000000 * l ^ 9 ≤ α₁ * l ^ 10 := by
          have j := mul_le_mul_of_nonneg_right q4 (pow_nonneg l0.le 10)
          have e : 100000000000000 * u * l ^ 10 = 100000000000000 * l ^ 9 * (l * u) := by ring
          rwa [e, hu, mul_one] at j
        have j10 : l ≤ l ^ 9 := le_self_pow₀ l1 (by norm_num)
        linarith only [j8, j9, j10, l1]
      rw [e1, e2]
      linarith only [j3, j4, j5]
    linarith only [j1, j2]
  have c1' : 648 * (L : ℝ) ^ 4 * (α₂ * κ * u ^ 2 / 2 * (u ^ 30) ^ 2 + 128 + Real.log M) ≤
      α₂ * κ * u ^ 2 / 2 * (u ^ 24) ^ 2 := by
    rw [← hl]
    exact c1
  exact regularSite_of_small hs hL hNf h4 m0 a0 M0 s1 s2 hη c1' c2

end Regular

/-! ## 4. Near a reference, and everywhere -/

section Near

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {α₁ α₂ κ : ℝ} {L : ℕ}
  {V : Link4D Nc → SU2Group} {p : StepCell Nf Nc → SU2Group}

/-- **NEAR A REFERENCE WITH SMALL DEFECTS EVERY SITE IS REGULAR**, in powers of the side: defects of
the reference of at most `1 / (2 L ^ 30)` and a distance of at most `1 / L ^ 32` from it. -/
theorem regularSite_near (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (hN : sideNumber α₁ α₂ ≤ L) (hκ : (L : ℝ) ^ 60 ≤ κ)
    (hκ' : κ ≤ Real.exp L) {x : StepCell Nf Nc → SU2Group} {y : Site4D Nc}
    (hs : SmallSite L V (fieldOf p) (framesOf p) ((L : ℝ)⁻¹ ^ 30 / 2) y)
    (h0 : NearRef L y ((L : ℝ)⁻¹ ^ 32) x p)
    (h1 : ∀ ν, NearRef L (shiftSite4D y ν) ((L : ℝ)⁻¹ ^ 32) x p) :
    RegularSite L (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) V (fieldOf x) (framesOf x)
      ((L : ℝ)⁻¹ ^ 24) y := by
  have l0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hu : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ l0.ne'
  have u0 : 0 < (L : ℝ)⁻¹ := inv_pos.mpr l0
  have q1 := (sideNumber_parts h₁ h₂ hu u0 hN).1
  have u1 : (L : ℝ)⁻¹ ≤ 1 := by linarith only [q1, u0]
  have hsm := smallSite_of_nearRef hL hNf h4 hs (pow_nonneg u0.le 32) h0 h1
  have e : (L : ℝ)⁻¹ ^ 30 / 2 + ((L : ℝ) + 4) * (L : ℝ)⁻¹ ^ 32 ≤ (L : ℝ)⁻¹ ^ 30 := by
    obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (L : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hu'] at hu u0 q1 u1 ⊢
    have e1 : ((L : ℝ) + 4) * u ^ 32 = ((L : ℝ) * u * u + 4 * u ^ 2) * u ^ 30 := by ring
    have w2 : u ^ 2 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    have j := mul_le_mul_of_nonneg_right
      (by linarith only [w2, q1] : 1 * u + 4 * u ^ 2 ≤ 1 / 2) (pow_nonneg u0.le 30)
    rw [e1, hu]
    linarith only [j]
  have hsm' : SmallSite L V (fieldOf x) (framesOf x) ((L : ℝ)⁻¹ ^ 30) y :=
    ⟨fun q hq ↦ (hsm.plaqs q hq).trans e, fun l hl ↦ (hsm.framed l hl).trans e,
      fun ν b hb ↦ (hsm.value ν b hb).trans e, fun z hz ↦ (hsm.own z hz).trans e⟩
  exact regularSite_of_side h₁ h₂ hL hNf h4 hN hκ hκ' hsm'

/-- At every configuration the mean energies of all terms are at most `κ L ^ 3`. -/
theorem meanAtMost_everywhere (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (hN : sideNumber α₁ α₂ ≤ L) (hκ : 0 ≤ κ)
    (x : StepCell Nf Nc → SU2Group) (t : StepTerm Nf Nc) :
    MeanAtMost L (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) x (κ * (L : ℝ) ^ 3) t := by
  have l0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hu : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ l0.ne'
  have u0 : 0 < (L : ℝ)⁻¹ := inv_pos.mpr l0
  obtain ⟨q1, q2, q3, -, -, -, -, -, q9⟩ := sideNumber_parts h₁ h₂ hu u0 hN
  have k3 : 0 ≤ κ * (L : ℝ) ^ 3 := mul_nonneg hκ (pow_nonneg l0.le 3)
  have m0 : 0 ≤ α₂ * κ / (2 * (L : ℝ) ^ 2) := by positivity
  rcases t with p | y | ℓ | t
  · trivial
  · refine (meanSite_le m0 (cubeLinks L y) (fieldOf x)).trans ?_
    have c : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 4 * (3 * (L : ℝ)) ^ 4 := by
      exact_mod_cast card_cubeLinks_le_side hL hNf h4 y
    have j := mul_le_mul_of_nonneg_right c m0
    rw [frame_sharpness_eq κ hu] at j ⊢
    have e : 4 * (3 * (L : ℝ)) ^ 4 * (α₂ * κ * (L : ℝ)⁻¹ ^ 2 / 2) =
        162 * (α₂ * (L : ℝ)⁻¹) * (κ * (L : ℝ) ^ 3) * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
    rw [e, hu, mul_one] at j
    have j2 := mul_le_mul_of_nonneg_right
      (by linarith only [q3, mul_pos h₂ u0] : 162 * (α₂ * (L : ℝ)⁻¹) ≤ 1 / 4) k3
    linarith only [j, j2]
  · refine (meanValue_le hL hNf (by positivity) (fieldOf x) (framesOf x) ℓ).trans ?_
    have e : 4 * (α₁ * κ / 4) = α₁ * (L : ℝ)⁻¹ * (κ * (L : ℝ)) * 1 := by
      have e1 : α₁ * (L : ℝ)⁻¹ * (κ * (L : ℝ)) * 1 = α₁ * κ * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
      rw [e1, hu]
      ring
    rw [e, mul_one]
    have j1 : κ * (L : ℝ) ≤ κ * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith only [q9]) (by norm_num)) hκ
    have j2 := mul_le_mul_of_nonneg_right
      (by linarith only [q2, mul_pos h₁ u0] : α₁ * (L : ℝ)⁻¹ ≤ 1) (mul_nonneg hκ l0.le)
    linarith only [j1, j2]
  · trivial

end Near

/-! ## 5. The gap near the least pair -/

section Gap

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {α₁ α₂ κ : ℝ} {L : ℕ} {V : Link4D Nc → SU2Group}
  {P p : StepCell Nf Nc → SU2Group} {A : Finset (StepCell Nf Nc)}
  {em : ι → StepCell Nf Nc × Fin dim2} {w : ι → ℝ}

/-- **THE GAP OF THE BLOCK POTENTIAL NEAR THE LEAST PAIR.** The step has the side `L` above
`sideNumber α₁ α₂` and a coupling `κ` between `L ^ 60` and `exp L`. The coordinates `w` are in the
charts round any point `P`; `u` is a direction. At every coarse site `y` with a cell that `u` moves,
and at every one before such a site, the reference `p` has defects of at most `1 / (2 L ^ 30)`, and
the point is within `1 / L ^ 32` of `p` at `y` and at the four next sites. Then the form of the
second derivatives of the potential in the direction `u` is at least `κ / (8 L ^ 17)` times the
square of `u`. -/
theorem gap_near_reference (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (hN : sideNumber α₁ α₂ ≤ L) (hκ : (L : ℝ) ^ 60 ≤ κ)
    (hκ' : κ ≤ Real.exp L) (hem : Function.Injective em)
    (hnear : ∀ j y x, (em j).1 = Sum.inr (y, x) → NearBlock L y x)
    (hw : ∀ i, ‖scatter em w i‖ ≤ 1 / 20) {u : ι → ℝ}
    (href : ∀ y, (Moves L (scatter em u) y ∨ ∃ ν, Moves L (scatter em u) (shiftSite4D y ν)) →
      SmallSite L V (fieldOf p) (framesOf p) ((L : ℝ)⁻¹ ^ 30 / 2) y ∧
        NearRef L y ((L : ℝ)⁻¹ ^ 32) (chartPoint P (scatter em w)) p ∧
          ∀ ν, NearRef L (shiftSite4D y ν) ((L : ℝ)⁻¹ ^ 32) (chartPoint P (scatter em w)) p) :
    κ * (L : ℝ)⁻¹ ^ 17 / 8 * ∑ j, u j ^ 2 ≤ ∑ i, ∑ j,
      hess (coordPot L κ (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) κ V P A em) w i j *
        (u i * u j) := by
  have l0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hu : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ l0.ne'
  have u0 : 0 < (L : ℝ)⁻¹ := inv_pos.mpr l0
  have κ0 : 0 ≤ κ := (pow_nonneg l0.le 60).trans hκ
  obtain ⟨-, -, -, -, -, -, q7, -, q9⟩ := sideNumber_parts h₁ h₂ hu u0 hN
  obtain ⟨c1, c2⟩ := loss_of_side h₁ h₂ hL hN κ0
  have main := coordPot_gap (A := A) hL hNf h4 (sharp_of_side h₁ h₂ hL hN κ0) hem hnear hw
    (fun y hy ↦ regularSite_near h₁ h₂ hL hNf h4 hN hκ hκ' (href y hy).1 (href y hy).2.1
      (href y hy).2.2) (pow_pos u0 24) c1 c2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) main
  have k1 : (L : ℝ) ^ 43 ≤ κ * (L : ℝ)⁻¹ ^ 17 := by
    have j := mul_le_mul_of_nonneg_right hκ (pow_nonneg u0.le 17)
    have e : (L : ℝ) ^ 60 * (L : ℝ)⁻¹ ^ 17 = (L : ℝ) ^ 43 * ((L : ℝ) * (L : ℝ)⁻¹) ^ 17 := by ring
    rwa [e, hu, one_pow, mul_one] at j
  have k2 : 8 * (L : ℝ) ≤ (L : ℝ) ^ 43 := by
    have j1 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 43 :=
      pow_le_pow_right₀ (by linarith only [q9]) (by norm_num)
    have j2 := mul_le_mul_of_nonneg_right (by linarith only [q9] : (8 : ℝ) ≤ L) l0.le
    linarith only [j1, j2]
  linarith only [k1, k2, q7]

end Gap

/-! ## 6. The rows everywhere -/

section Rows

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {α₁ α₂ κ : ℝ} {L : ℕ} {V : Link4D Nc → SU2Group}
  {P : StepCell Nf Nc → SU2Group} {A : Finset (StepCell Nf Nc)}
  {em : ι → StepCell Nf Nc × Fin dim2} {w : ι → ℝ}

/-- **THE ROWS OF THE SECOND DERIVATIVES AT EVERY CONFIGURATION.** Whatever the configuration is,
the sizes of the second derivatives of the potential with one coordinate, with the weight
`exp (δ d)` for a coordinate at the distance `d`, add up to at most `κ ^ 2 L ^ 13 exp (δ R)`, where
`R` bounds the distance of two cells that one term reads. For a side that is a small power of the
coupling this is again a power of the side times the coupling. -/
theorem rows_everywhere (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (hN : sideNumber α₁ α₂ ≤ L) (hκ : (L : ℝ) ^ 60 ≤ κ)
    (hem : Function.Injective em) (hw : ∀ i, ‖scatter em w i‖ ≤ 1 / 20) {X : Type*}
    [PseudoMetricSpace X] {x : ι → X} {δ R : ℝ} (hδ : 0 ≤ δ)
    (hR : ∀ (t : StepTerm Nf Nc) (j j' : ι), (em j).1 ∈ termCells L t →
      (em j').1 ∈ termCells L t → dist (x j) (x j') ≤ R) (i : ι) :
    ∑ j, |hess (coordPot L κ (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) κ V P A em) w i j| *
      Real.exp (δ * dist (x i) (x j)) ≤ κ ^ 2 * (L : ℝ) ^ 13 * Real.exp (δ * R) := by
  have l0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hu : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ l0.ne'
  have u0 : 0 < (L : ℝ)⁻¹ := inv_pos.mpr l0
  obtain ⟨q1, q2, q3, -, q5, -, q7, q8, q9⟩ := sideNumber_parts h₁ h₂ hu u0 hN
  have l1 : (1 : ℝ) ≤ L := by linarith only [q9]
  have κ1 : 1 ≤ κ := (one_le_pow₀ l1).trans hκ
  have κ0 : 0 ≤ κ := zero_le_one.trans κ1
  have m1 : 1 ≤ α₂ * κ / (2 * (L : ℝ) ^ 2) := by
    rw [frame_sharpness_eq κ hu]
    have j1 := mul_le_mul_of_nonneg_right q5 (mul_nonneg κ0 (pow_nonneg u0.le 2))
    have j2 := mul_le_mul_of_nonneg_right hκ (pow_nonneg u0.le 3)
    have e : (L : ℝ) ^ 60 * (L : ℝ)⁻¹ ^ 3 = (L : ℝ) ^ 57 * ((L : ℝ) * (L : ℝ)⁻¹) ^ 3 := by ring
    rw [e, hu, one_pow, mul_one] at j2
    have j3 : (1 : ℝ) ≤ (L : ℝ) ^ 57 := one_le_pow₀ l1
    linarith only [j1, j2, j3]
  have main := coordPot_rows (V := V) (P := P) (A := A) (x := x) (B := κ * (L : ℝ) ^ 3) hL hNf h4 κ0
    m1 (by positivity : 0 ≤ α₁ * κ / 4) κ0 (by positivity) hem hw hδ i
    (fun t _ ↦ meanAtMost_everywhere h₁ h₂ hL hNf h4 hN κ0 _ t) hR
  refine main.trans ?_
  have E0 : 0 < Real.exp (δ * R) := Real.exp_pos _
  -- the bound of one term
  have T : termBound L κ (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) κ (κ * (L : ℝ) ^ 3) ≤
      1 / 1000000 * (κ ^ 2 * (L : ℝ) ^ 7) := by
    have k0 : 0 ≤ κ ^ 2 * (L : ℝ) ^ 6 := by positivity
    have k7 : κ ^ 2 * (L : ℝ) ^ 7 = (L : ℝ) * (κ ^ 2 * (L : ℝ) ^ 6) := by ring
    have a1 : κ ≤ κ ^ 2 * (L : ℝ) ^ 6 :=
      (le_self_pow₀ κ1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1))
    have a2 : (L : ℝ) ≤ κ ^ 2 * (L : ℝ) ^ 6 :=
      (le_self_pow₀ l1 (by norm_num)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ κ1))
    have a3 : κ * (L : ℝ) ^ 2 ≤ κ ^ 2 * (L : ℝ) ^ 6 :=
      mul_le_mul (le_self_pow₀ κ1 two_ne_zero) (pow_le_pow_right₀ l1 (by norm_num))
        (by positivity) (by positivity)
    have a4 : κ ^ 2 * (L : ℝ) ^ 5 ≤ κ ^ 2 * (L : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by norm_num)) (by positivity)
    have e : termBound L κ (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) κ (κ * (L : ℝ) ^ 3) =
        1023 / 1 * κ + 23328 / 1 * (α₂ * (κ * (L : ℝ) ^ 2)) +
          12393 / 2 * (α₂ * (κ ^ 2 * (L : ℝ) ^ 5)) + 81 * (α₁ * (κ * (L : ℝ) ^ 2)) +
            81 * (α₁ * (κ ^ 2 * (L : ℝ) ^ 5)) + 3 / 4 * κ +
              jacFormConst su2Subgroup isClosed_su2Subgroup := by
      unfold termBound
      rw [frame_sharpness_eq κ hu]
      have e1 : 324 * (L : ℝ) ^ 4 * (α₂ * κ * (L : ℝ)⁻¹ ^ 2 / 2) =
          162 * (α₂ * (κ * (L : ℝ) ^ 2)) * ((L : ℝ) * (L : ℝ)⁻¹) ^ 2 := by ring
      rw [e1, hu]
      ring
    have b1 := mul_le_mul_of_nonneg_left a3 h₂.le
    have b2 := mul_le_mul_of_nonneg_left a4 h₂.le
    have b3 := mul_le_mul_of_nonneg_left a3 h₁.le
    have b4 := mul_le_mul_of_nonneg_left a4 h₁.le
    have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q2 k0) l0.le
    have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q3 k0) l0.le
    have d1 : (L : ℝ) * (100000000000000 * (α₁ * (L : ℝ)⁻¹) * (κ ^ 2 * (L : ℝ) ^ 6)) =
        100000000000000 * (α₁ * (κ ^ 2 * (L : ℝ) ^ 6)) * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
    have d2 : (L : ℝ) * (100000000000000 * (α₂ * (L : ℝ)⁻¹) * (κ ^ 2 * (L : ℝ) ^ 6)) =
        100000000000000 * (α₂ * (κ ^ 2 * (L : ℝ) ^ 6)) * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
    rw [d1, hu, mul_one, one_mul] at c1
    rw [d2, hu, mul_one, one_mul] at c2
    have c3 := mul_le_mul_of_nonneg_right q9 k0
    rw [e, k7]
    linarith only [a1, a2, b1, b2, b3, b4, c1, c2, c3, q7, k0]
  have D : (755 : ℝ) * (810 * (L : ℝ) ^ 4 * (dim2 : ℝ)) ≤ 1000000 * (L : ℝ) ^ 5 := by
    have j := mul_le_mul_of_nonneg_left q8 (by positivity : 0 ≤ 755 * (810 * (L : ℝ) ^ 4))
    have e : 755 * (810 * (L : ℝ) ^ 4) * (L : ℝ) = 611550 * (L : ℝ) ^ 5 := by ring
    rw [e] at j
    linarith only [j, pow_nonneg l0.le 5]
  have F := mul_le_mul D (mul_le_mul_of_nonneg_right T E0.le)
    (mul_nonneg (termBound_nonneg κ0 m1 (by positivity) κ0 (by positivity)) E0.le) (by positivity)
  have e2 : 1000000 * (L : ℝ) ^ 5 *
      (1 / 1000000 * (κ ^ 2 * (L : ℝ) ^ 7) * Real.exp (δ * R)) =
        κ ^ 2 * (L : ℝ) ^ 12 * Real.exp (δ * R) := by ring
  rw [e2] at F
  have G : κ ^ 2 * (L : ℝ) ^ 12 * Real.exp (δ * R) ≤ κ ^ 2 * (L : ℝ) ^ 13 * Real.exp (δ * R) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ l1 (by norm_num)) (by positivity)) E0.le
  refine le_trans (le_of_eq ?_) (F.trans G)
  push_cast
  ring

end Rows

end

end Aperanton.TheGapOfTheBlockPotentialNearTheLeastPairInPowersOfTheSide4D
