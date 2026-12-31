/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheLogarithmOfTheWeightOfATowerIsLipschitzAtTheCellsOfOneStep4D
/-!
# The numbers of the exchange on a tower fit for sides that grow slowly

Namespace `Aperanton.NumbersOfTheStepsFit4D`.

## What it binds

The numbers that the exchange on a tower of block steps asks for (roots 3091, 3094, 3099): sides
`L`, radii, strides, the number `θ` of a step, the loss of the finer steps, the constant of the
logarithm of the weight and the error of the gap of a ball. `SlowSides p L w` says that the side
`L i` is at least `1500` and does not fall from step to step, and that the radius of a step is `w i`
blocks with `3 ≤ w i ≤ L i ^ p` and `w (i + 1) ≤ 2 w i`, for any fixed power `p`. The number `θ` of
the step `i` is `L i ^ (-(8 p + 17))`.

## What it proves

1. THE COUNTS (`eight_mates_le`, `two_kids_le`, `eight_inner_le`, `eight_start_le`) are at most
   powers of the side of the step.
2. THE STEPS (`rate_step`, `middleFits`, `siteFits`): the trees of failed cells do not grow from
   step to step, and `L i / 150 - 3` strides of the next step fit between the middle of a ball and
   its rim.
3. THE LOSS (`loss_le`, `error_le`): in the middle of a ball the finer steps cost at most
   `L (i + 1) ^ (-(4 p + 7) - (4 p + 9) n)` with `n = L i / 150 - 3`; times the constant of the
   logarithm of the weight and the side of the boxes this is below `L i ^ (-(24 p + 51)) / 4`.
4. ALL NUMBERS (`ballNumbers`) hold, for every number of steps, if at every step the slope of the
   logarithm of the weight times the constant `k₀` of the charts and the half side of the boxes is
   at most `L i ^ (L i / 150 - 3)`.
5. THE EFFECTIVE WEIGHT SPLITS (`effWeight_exchange_of_slow_sides`): the mixed difference of its
   logarithm is at most `16 a₀ c₀ |A| ^ 2 L₀ ^ (-(4 p + 9) (n₀ + 1))` if the two changes are farther
   apart than `75 w₀ (n₀ + 1) + 78 w₀` links of the coarsest lattice.

## The use

Root 3099 has numbers as hypotheses. Here they are chosen, so the two properties of the law over one
coarsest field in one ball stay, with explicit rates: a ball with the radius of two spacings is
rough with a chance of at most `L i ^ (-(24 p + 51))`, over every outside of its surroundings of
three spacings that is clean next to it, and its effective potential has a twisted gap with an error
of at most a fourth of this. The power `p` is free: a gap whose decay has the rate one over the side
gives such an error as soon as the radius is a higher power of the side.

## The proof

The counts are fourth powers of numbers that are at most a power `p + 2` of the side. The loss has
one factor `8 M θ` for every stride, `M` the number of the cells within one stride, and `8 M θ` is
at most `L ^ (-(4 p + 9))`. The number of the strides grows with the side, so the loss beats every
fixed power.

## The row

Root 3099 has the exchange with numbers that are asked to fit.

## The constants at the values the hypotheses force

With couplings of the size `κ` times powers of the side, item 4 asks `κ ≤ L ^ (L / 150 - 3)` up to
such powers. A side `L` that is a power of `log κ` is far above what is needed.

## The controls

Wilson's coupling enters the slope at the last step alone, so item 4 does not become stronger with
the number of steps. The forged claim has the first power of `θ` in the place of the square in item
2: the counts alone are far above one.

## The names it supplies

`SlowSides`; `radii`; `strides`; `rate`; `gapError`; `SlowSides.seven_le`; `SlowSides.siteFits`;
`SlowSides.middleFits`; `SlowSides.four_pow`; `SlowSides.radii_le`; `SlowSides.const_mul_pow_le`;
`SlowSides.eight_mates_le`; `SlowSides.eight_start_le`; `SlowSides.radii_mul_le`;
`SlowSides.two_kids_le`; `SlowSides.eight_inner_le`; `SlowSides.one_le_cast`;
`SlowSides.rate_le_one`; `SlowSides.rate_step`; `SlowSides.loss_le`; `SlowSides.gapError_pos`;
`SlowSides.error_le`; `SlowSides.ballNumbers`; `SlowSides.siteBound_le`; `SlowSides.stride_eq`;
`effWeight_exchange_of_slow_sides`.

## The domain of the statements

All sequences of sides and radii in the sense of `SlowSides`, every torus of four dimensions, every
number of steps, every closed subgroup of the unitary matrices with a continuous class function that
has a constant and short paths. The two properties of the law in one ball are hypotheses of item 5.
-/

set_option autoImplicit false

namespace Aperanton.NumbersOfTheStepsFit4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.LieExpHaarJacobian4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D
open Aperanton.EffectiveWeightOfATowerInAnyGauge4D
open Aperanton.FinerWeightInTheMiddleOfABall4D
open Aperanton.SecondInputFromTheFinestLevelDown4D
open Aperanton.EffectiveWeightOfATowerFromBowls4D
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D
open Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D

noncomputable section
/-! ## 1. Sides that grow slowly, and the counts as powers of the side -/

/-- **SIDES AND RADII THAT GROW SLOWLY.** The side `L i` of the blocks of the step `i` is at least
`1500` and does not fall from step to step. The radius of the step is `w i` blocks, with
`3 ≤ w i ≤ L i ^ p`, and `w` at most doubles from step to step. -/
structure SlowSides (p : ℕ) (L w : ℕ → ℕ) : Prop where
  large : ∀ i, 1500 ≤ L i
  mono : ∀ i, L i ≤ L (i + 1)
  three_le : ∀ i, 3 ≤ w i
  le_power : ∀ i, w i ≤ L i ^ p
  double : ∀ i, w (i + 1) ≤ 2 * w i

/-- The radius of a step in links of its finer lattice: `w` blocks. -/
def radii (L w : ℕ → ℕ) (i : ℕ) : ℕ := w i * L i

/-- The number of the strides of the next step between the middle of a ball and its rim. -/
def strides (L : ℕ → ℕ) (i : ℕ) : ℕ := L i / 150 - 3

/-- The number `θ` of a step: one over the power `8 p + 17` of its side. -/
def rate (p : ℕ) (L : ℕ → ℕ) (i : ℕ) : ℝ≥0 := ((L i : ℝ≥0) ^ (8 * p + 17))⁻¹

/-- The error that is left to the gap of a ball: a fourth of one over the power `24 p + 51` of the
side. -/
def gapError (p : ℕ) (L : ℕ → ℕ) (i : ℕ) : ℝ := ((L i : ℝ) ^ (24 * p + 51))⁻¹ / 4

namespace SlowSides

variable {p : ℕ} {L w : ℕ → ℕ} (h : SlowSides p L w)

include h

theorem seven_le (i : ℕ) : 7 ≤ strides L i := by
  have h1 := h.large i
  unfold strides
  omega

theorem siteFits : SiteFits L (radii L w) where
  range q := Nat.mul_le_mul_right (L q) (h.three_le q)
  ratio q := by
    have h2 := h.large q
    have h3 : 22 * w (q + 1) ≤ w q * L q := by
      calc 22 * w (q + 1) ≤ 22 * (2 * w q) := Nat.mul_le_mul_left 22 (h.double q)
        _ = w q * 44 := by ring
        _ ≤ w q * L q := Nat.mul_le_mul_left (w q) (by omega)
    unfold radii
    calc 22 * (w (q + 1) * L (q + 1)) = 22 * w (q + 1) * L (q + 1) := by ring
      _ ≤ w q * L q * L (q + 1) := Nat.mul_le_mul_right (L (q + 1)) h3

/-- THE MIDDLE OF A BALL AND THE STRIDES OF THE NEXT STEP FIT, with the surroundings of a ball three
times, the clean ball twice and the middle once the radius of the step. -/
theorem middleFits : MiddleFits L (radii L w) 2 3 1 (strides L) where
  lt := le_rfl
  steps q := by
    have h2 := h.large q
    have h3 : 0 < L (q + 1) := by
      have := h.large (q + 1)
      omega
    have h4 : 0 < w q := by
      have := h.three_le q
      omega
    have h5 : 156 + 150 * (strides L q + 1) < L q := by
      unfold strides
      omega
    have h6 : (78 + (strides L q + 1) * 75) * w (q + 1) < w q * L q := by
      calc (78 + (strides L q + 1) * 75) * w (q + 1) ≤
            (78 + (strides L q + 1) * 75) * (2 * w q) := Nat.mul_le_mul_left _ (h.double q)
        _ = w q * (156 + 150 * (strides L q + 1)) := by ring
        _ < w q * L q := mul_lt_mul_of_pos_left h5 h4
    have h7 : (78 + (strides L q + 1) * 75) * w (q + 1) * L (q + 1) < w q * L q * L (q + 1) :=
      mul_lt_mul_of_pos_right h6 h3
    unfold radii
    nlinarith

theorem four_pow (i : ℕ) : 2073600000000 ≤ L i ^ 4 :=
  (by norm_num : 2073600000000 ≤ 1500 ^ 4).trans (Nat.pow_le_pow_left (h.large i) 4)

theorem radii_le (i : ℕ) : radii L w i ≤ L i ^ (p + 1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_right (L i) (h.le_power i)

omit h in
/-- The powers of a side grow with the exponent. -/
theorem const_mul_pow_le {x c k q : ℕ} (hc : c ≤ x ^ k) : c * x ^ q ≤ x ^ (k + q) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hc

theorem eight_mates_le (i : ℕ) : 8 * matesCount (radii L w) 3 1 i ≤ L i ^ (4 * p + 8) := by
  have hℓ := h.large i
  have h1 : 2 * ((18 * (3 + 1) + 3) * radii L w i) + 1 ≤ 151 * L i ^ (p + 1) := by
    have h2 := h.radii_le i
    have h3 : 0 < L i ^ (p + 1) := pow_pos (show 0 < L i by omega) _
    omega
  unfold matesCount
  calc 8 * (5 * (2 * ((18 * (3 + 1) + 3) * radii L w i) + 1) ^ 4) ≤
        8 * (5 * (151 * L i ^ (p + 1)) ^ 4) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h1 4))
    _ = 20795424040 * L i ^ (4 * p + 4) := by ring
    _ ≤ L i ^ (4 + (4 * p + 4)) :=
        const_mul_pow_le ((by norm_num : 20795424040 ≤ 2073600000000).trans (h.four_pow i))
    _ = L i ^ (4 * p + 8) := by ring

theorem eight_start_le : 8 * startCount (radii L w) 3 1 ≤ L 0 ^ (4 * p + 8) := by
  have hℓ := h.large 0
  have h1 : 2 * ((19 * (3 + 1) + 2) * radii L w 0) + 1 ≤ 157 * L 0 ^ (p + 1) := by
    have h2 := h.radii_le 0
    have h3 : 0 < L 0 ^ (p + 1) := pow_pos (show 0 < L 0 by omega) _
    omega
  unfold startCount
  calc 8 * (5 * (2 * ((19 * (3 + 1) + 2) * radii L w 0) + 1) ^ 4) ≤
        8 * (5 * (157 * L 0 ^ (p + 1)) ^ 4) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h1 4))
    _ = 24302928040 * L 0 ^ (4 * p + 4) := by ring
    _ ≤ L 0 ^ (4 + (4 * p + 4)) :=
        const_mul_pow_le ((by norm_num : 24302928040 ≤ 2073600000000).trans (h.four_pow 0))
    _ = L 0 ^ (4 * p + 8) := by ring

theorem radii_mul_le (i : ℕ) : radii L w i * L (i + 1) ≤ L (i + 1) ^ (p + 2) := by
  have h2 : radii L w i ≤ L (i + 1) ^ (p + 1) :=
    (h.radii_le i).trans (Nat.pow_le_pow_left (h.mono i) (p + 1))
  calc radii L w i * L (i + 1) ≤ L (i + 1) ^ (p + 1) * L (i + 1) := Nat.mul_le_mul_right _ h2
    _ = L (i + 1) ^ (p + 2) := by ring

theorem two_kids_le (i : ℕ) : 2 * kidsCount L (radii L w) i ≤ L (i + 1) ^ (4 * p + 9) := by
  have hℓ := h.large (i + 1)
  have h1 : 2 * (radii L w i * L (i + 1)) + 1 ≤ 3 * L (i + 1) ^ (p + 2) := by
    have h3 := h.radii_mul_le i
    have h4 : 0 < L (i + 1) ^ (p + 2) := pow_pos (show 0 < L (i + 1) by omega) _
    omega
  unfold kidsCount
  calc 2 * (5 * (2 * (radii L w i * L (i + 1)) + 1) ^ 4) ≤
        2 * (5 * (3 * L (i + 1) ^ (p + 2)) ^ 4) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h1 4))
    _ = 810 * L (i + 1) ^ (4 * p + 8) := by ring
    _ ≤ L (i + 1) ^ (1 + (4 * p + 8)) := const_mul_pow_le (by rw [pow_one]; omega)
    _ = L (i + 1) ^ (4 * p + 9) := by ring

theorem eight_inner_le (i : ℕ) :
    8 * innerCount L (radii L w) 3 1 i ≤ L (i + 1) ^ (4 * p + 10) := by
  have hℓ := h.large (i + 1)
  have h1 : 2 * (1 * (radii L w i * L (i + 1)) + (19 * (3 + 1) + 2) * radii L w (i + 1)) + 1 ≤
      3 * L (i + 1) ^ (p + 2) := by
    have h3 := h.radii_mul_le i
    have h5 := h.radii_le (i + 1)
    have h6 : 157 * L (i + 1) ^ (p + 1) ≤ L (i + 1) ^ (p + 2) := by
      calc 157 * L (i + 1) ^ (p + 1) ≤ L (i + 1) ^ (1 + (p + 1)) :=
            const_mul_pow_le (by rw [pow_one]; omega)
        _ = L (i + 1) ^ (p + 2) := by ring
    have h7 : 0 < L (i + 1) ^ (p + 1) := pow_pos (show 0 < L (i + 1) by omega) _
    omega
  have h8 : 3240 ≤ L (i + 1) ^ 2 :=
    (by norm_num : 3240 ≤ 1500 ^ 2).trans (Nat.pow_le_pow_left hℓ 2)
  unfold innerCount
  calc 8 * (5 * (2 * (1 * (radii L w i * L (i + 1)) +
        (19 * (3 + 1) + 2) * radii L w (i + 1)) + 1) ^ 4) ≤
          8 * (5 * (3 * L (i + 1) ^ (p + 2)) ^ 4) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h1 4))
    _ = 3240 * L (i + 1) ^ (4 * p + 8) := by ring
    _ ≤ L (i + 1) ^ (2 + (4 * p + 8)) := const_mul_pow_le h8
    _ = L (i + 1) ^ (4 * p + 10) := by ring

/-! ## 2. The numbers of the induction over the levels -/

theorem one_le_cast (i : ℕ) : (1 : ℝ≥0) ≤ (L i : ℝ≥0) := by
  have h1 : 1 ≤ L i := by
    have := h.large i
    omega
  exact_mod_cast h1

theorem rate_le_one (i : ℕ) : rate p L i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (h.one_le_cast i))

/-- THE NUMBERS OF TWO STEPS THAT FOLLOW EACH OTHER: the trees of failed cells do not grow. -/
theorem rate_step (i : ℕ) : 16 * (kidsCount L (radii L w) i : ℝ≥0) *
    matesCount (radii L w) 3 1 (i + 1) * rate p L (i + 1) ^ 2 ≤ rate p L i := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ≥0, y = (L (i + 1) : ℝ≥0) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact h.one_le_cast (i + 1)
  have hy0 : y ≠ 0 := (zero_lt_one.trans_le hy1).ne'
  have h1 : 2 * (kidsCount L (radii L w) i : ℝ≥0) ≤ y ^ (4 * p + 9) := by
    rw [hy]
    exact_mod_cast h.two_kids_le i
  have h2 : 8 * (matesCount (radii L w) 3 1 (i + 1) : ℝ≥0) ≤ y ^ (4 * p + 8) := by
    rw [hy]
    exact_mod_cast h.eight_mates_le (i + 1)
  have h0 : 0 < (L i : ℝ≥0) ^ (8 * p + 17) :=
    pow_pos (zero_lt_one.trans_le (h.one_le_cast i)) _
  have h3 : rate p L (i + 1) ≤ rate p L i :=
    inv_anti₀ h0 (pow_le_pow_left₀ zero_le (by exact_mod_cast h.mono i) _)
  have h5 : rate p L (i + 1) = (y ^ (8 * p + 17))⁻¹ := by
    rw [hy]
    rfl
  have h6 : y ^ (4 * p + 9) * y ^ (4 * p + 8) = y ^ (8 * p + 17) := by
    rw [← pow_add]
    congr 1
    omega
  refine le_trans ?_ h3
  calc 16 * (kidsCount L (radii L w) i : ℝ≥0) * matesCount (radii L w) 3 1 (i + 1) *
        rate p L (i + 1) ^ 2 = 2 * (kidsCount L (radii L w) i : ℝ≥0) *
          (8 * matesCount (radii L w) 3 1 (i + 1)) * rate p L (i + 1) ^ 2 := by ring
    _ ≤ y ^ (4 * p + 9) * y ^ (4 * p + 8) * rate p L (i + 1) ^ 2 :=
        mul_le_mul' (mul_le_mul' h1 h2) le_rfl
    _ = rate p L (i + 1) := by
        rw [h5, h6, pow_two, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]

/-- THE LOSS OF THE FINER STEPS in the middle of a ball, with one factor for every stride. -/
theorem loss_le (i : ℕ) : loss (fun i ↦ (rate p L i : ℝ≥0∞)) (matesCount (radii L w) 3 1)
    (innerCount L (radii L w) 3 1) (strides L) i ≤
      ENNReal.ofReal ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * strides L i))⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n, n = strides L i := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ≥0, y = (L (i + 1) : ℝ≥0) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact h.one_le_cast (i + 1)
  have hy0 : y ≠ 0 := (zero_lt_one.trans_le hy1).ne'
  have h1 : 8 * (innerCount L (radii L w) 3 1 i : ℝ≥0) ≤ y ^ (4 * p + 10) := by
    rw [hy]
    exact_mod_cast h.eight_inner_le i
  have h2 : 8 * (matesCount (radii L w) 3 1 (i + 1) : ℝ≥0) ≤ y ^ (4 * p + 8) := by
    rw [hy]
    exact_mod_cast h.eight_mates_le (i + 1)
  have h5 : rate p L (i + 1) = (y ^ (8 * p + 17))⁻¹ := by
    rw [hy]
    rfl
  have h7 : ∀ r q : ℕ, r + q = 8 * p + 17 → y ^ r * (y ^ (8 * p + 17))⁻¹ = (y ^ q)⁻¹ :=
    fun r q hrq ↦ by
      rw [← hrq, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
  have h7a : y ^ (4 * p + 10) * (y ^ (8 * p + 17))⁻¹ = (y ^ (4 * p + 7))⁻¹ := h7 _ _ (by omega)
  have h7b : y ^ (4 * p + 8) * (y ^ (8 * p + 17))⁻¹ = (y ^ (4 * p + 9))⁻¹ := h7 _ _ (by omega)
  have h6 : (innerCount L (radii L w) 3 1 i : ℝ≥0) * (8 * rate p L (i + 1) *
      (8 * (matesCount (radii L w) 3 1 (i + 1) : ℝ≥0) * rate p L (i + 1)) ^ n) ≤
        (y ^ (4 * p + 7 + (4 * p + 9) * n))⁻¹ := by
    calc (innerCount L (radii L w) 3 1 i : ℝ≥0) * (8 * rate p L (i + 1) *
          (8 * (matesCount (radii L w) 3 1 (i + 1) : ℝ≥0) * rate p L (i + 1)) ^ n) =
          8 * (innerCount L (radii L w) 3 1 i : ℝ≥0) * rate p L (i + 1) *
            (8 * (matesCount (radii L w) 3 1 (i + 1) : ℝ≥0) * rate p L (i + 1)) ^ n := by ring
      _ ≤ y ^ (4 * p + 10) * rate p L (i + 1) * (y ^ (4 * p + 8) * rate p L (i + 1)) ^ n :=
          mul_le_mul' (mul_le_mul' h1 le_rfl)
            (pow_le_pow_left₀ zero_le (mul_le_mul' h2 le_rfl) n)
      _ = (y ^ (4 * p + 7 + (4 * p + 9) * n))⁻¹ := by
          rw [h5, h7a, h7b, inv_pow, ← pow_mul, ← mul_inv, ← pow_add]
  have e1 : (((y ^ (4 * p + 7 + (4 * p + 9) * n))⁻¹ : ℝ≥0) : ℝ) =
      ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * n))⁻¹ := by
    rw [hy, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
  have h9 : ENNReal.ofReal ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * n))⁻¹ =
      (((y ^ (4 * p + 7 + (4 * p + 9) * n))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← e1, ENNReal.ofReal_coe_nnreal]
  rw [← hn, h9]
  refine le_trans (le_of_eq ?_) (ENNReal.coe_le_coe.2 h6)
  unfold loss
  rw [← hn]
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat]

end SlowSides

/-! ## 3. The numbers of a ball, the bound and the distances -/

namespace SlowSides

variable {p : ℕ} {L w : ℕ → ℕ} (h : SlowSides p L w)

include h

theorem gapError_pos (i : ℕ) : 0 < gapError p L i := by
  have h1 : (0 : ℝ) < L i := by
    have := h.large i
    exact Nat.cast_pos.2 (by omega)
  unfold gapError
  positivity

/-- THE ERROR OF THE FINER STEPS IS SMALL. The slope of the logarithm of the weight times the side
of the boxes is at most the power `strides L i` of the side `L i`. Then four times the constant of
a ball, times the side of the boxes, times the loss, is below the error left to the gap. -/
theorem error_le {T : ℕ} {β : ℝ} {m a ρ : ℕ → ℝ} {k₀ : ℝ} (hk₀ : 0 < k₀) (hρ : ∀ i, 0 < ρ i)
    (hw : ∀ i, 0 < weightSlope T β m a i)
    (hroom : ∀ i, weightSlope T β m a i * k₀ * ρ i ≤ (L i : ℝ) ^ strides L i) (i : ℕ) :
    4 * (ballSlope T β m a (radii L w) 3 k₀ i * (2 * ρ i)) *
      ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * strides L i))⁻¹ ≤ gapError p L i := by
  obtain ⟨n, hn⟩ : ∃ n, n = strides L i := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (L i : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (matesCount (radii L w) 3 1 i : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = weightSlope T β m a i * k₀ * ρ i := ⟨_, rfl⟩
  have h7 : 7 ≤ n := by
    rw [hn]
    exact h.seven_le i
  have hy1 : (1500 : ℝ) ≤ y := by
    rw [hy]
    exact_mod_cast h.large i
  have hy0 : 0 < y := by linarith
  have hy' : y ≤ (L (i + 1) : ℝ) := by
    rw [hy]
    exact_mod_cast h.mono i
  have hM1 : 8 * M ≤ y ^ (4 * p + 8) := by
    rw [hM, hy]
    exact_mod_cast h.eight_mates_le i
  have hq1 : q ≤ y ^ n := by
    rw [hq, hy, hn]
    exact hroom i
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact (mul_pos (mul_pos (hw i) hk₀) (hρ i)).le
  have e1 : 4 * (ballSlope T β m a (radii L w) 3 k₀ i * (2 * ρ i)) = 8 * M * q := by
    unfold ballSlope
    rw [hM, hq]
    ring
  -- the exponent of the loss, and that it beats the exponents of the other factors
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4 * p + 7 + (4 * p + 9) * n := ⟨_, rfl⟩
  have hK1 : 28 * p + 60 + n ≤ K := by
    have k1 : (4 * p + 9) * n = (4 * p + 8) * n + n := by ring
    have k2 : (4 * p + 8) * 7 ≤ (4 * p + 8) * n := Nat.mul_le_mul_left _ h7
    omega
  have e2 : ((L (i + 1) : ℝ) ^ K)⁻¹ ≤ (y ^ K)⁻¹ :=
    inv_anti₀ (pow_pos hy0 _) (pow_le_pow_left₀ hy0.le hy' _)
  have e4 : 4 * (y ^ (4 * p + 8) * y ^ n) * y ^ (24 * p + 51) ≤ y ^ K := by
    have e5 : y ^ (28 * p + 60 + n) ≤ y ^ K := pow_le_pow_right₀ (by linarith) hK1
    have e6 : y ^ (28 * p + 60 + n) = y * (y ^ (4 * p + 8) * y ^ n * y ^ (24 * p + 51)) := by
      rw [← pow_add, ← pow_add, ← pow_succ']
      congr 1
      omega
    have e7 : 0 ≤ y ^ (4 * p + 8) * y ^ n * y ^ (24 * p + 51) := by positivity
    have e8 : 4 * (y ^ (4 * p + 8) * y ^ n * y ^ (24 * p + 51)) ≤
        y * (y ^ (4 * p + 8) * y ^ n * y ^ (24 * p + 51)) :=
      mul_le_mul_of_nonneg_right (by linarith) e7
    rw [e6] at e5
    linarith
  have e3 : y ^ (4 * p + 8) * y ^ n * (y ^ K)⁻¹ ≤ (y ^ (24 * p + 51))⁻¹ / 4 := by
    have hp : 0 < y ^ K := pow_pos hy0 _
    have hr : 0 < y ^ (24 * p + 51) := pow_pos hy0 _
    rw [← div_eq_mul_inv, div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff₀ (by norm_num),
      inv_mul_eq_div, le_div_iff₀ hr]
    linarith
  have h0 : 0 ≤ 8 * M := by
    rw [hM]
    positivity
  rw [e1, ← hn, ← hK]
  unfold gapError
  rw [← hy]
  exact (mul_le_mul (mul_le_mul hM1 hq1 hq0 (by positivity)) e2 (by positivity)
    (by positivity)).trans e3

/-- **ALL NUMBERS OF THE INDUCTION OVER THE LEVELS FIT**, for every number of steps, as soon as the
slope of the logarithm of the weight times the side of the boxes is at most the power
`strides L i` of the side `L i`. The chance that is left to a ball that does not forget is the third
power of `θ`. -/
theorem ballNumbers {T : ℕ} {β : ℝ} {m a ρ : ℕ → ℝ} {k₀ : ℝ} (hk₀ : 0 < k₀) (hρ : ∀ i, 0 < ρ i)
    (hw : ∀ i, 0 < weightSlope T β m a i)
    (hroom : ∀ i, weightSlope T β m a i * k₀ * ρ i ≤ (L i : ℝ) ^ strides L i) :
    BallNumbers (fun i ↦ (rate p L i : ℝ≥0∞)) (fun i ↦ (rate p L i : ℝ≥0∞) ^ 3)
      (matesCount (radii L w) 3 1) (innerCount L (radii L w) 3 1) (strides L)
      (ballSlope T β m a (radii L w) 3 k₀) (fun i ↦ 2 * ρ i) (gapError p L)
      (fun i ↦ ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * strides L i))⁻¹) where
  lip_pos i := by
    have h1 : 0 < matesCount (radii L w) 3 1 i := by
      unfold matesCount
      positivity
    exact mul_pos (mul_pos (Nat.cast_pos.2 h1) (hw i)) hk₀
  side_pos i := mul_pos two_pos (hρ i)
  error_nonneg i := (h.gapError_pos i).le
  loss_nonneg i := by
    positivity
  loss_le i := h.loss_le i
  exp_le i := by
    have hX := h.error_le hk₀ hρ hw hroom i
    obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = 4 * (ballSlope T β m a (radii L w) 3 k₀ i * (2 * ρ i)) *
      ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * strides L i))⁻¹ := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      have h1 : 0 ≤ ballSlope T β m a (radii L w) 3 k₀ i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i).le) hk₀.le
      have h2 := (hρ i).le
      rw [hXd]
      positivity
    rw [← hXd] at hX
    have hy1 : (1 : ℝ) ≤ L i := by
      have := h.large i
      exact Nat.one_le_cast.2 (by omega)
    have h3 : ((L i : ℝ) ^ (24 * p + 51))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hy1)
    have h4 : gapError p L i + X ≤ ((L i : ℝ) ^ (24 * p + 51))⁻¹ / 2 := by
      unfold gapError at hX ⊢
      linarith
    have h5 : 0 ≤ gapError p L i + X := add_nonneg (h.gapError_pos i).le hX0
    have h6 : Real.exp (gapError p L i + X) - 1 ≤ ((L i : ℝ) ^ (24 * p + 51))⁻¹ := by
      have h7 := Real.abs_exp_sub_one_le (x := gapError p L i + X)
        (by rw [abs_of_nonneg h5]; linarith)
      rw [abs_of_nonneg h5] at h7
      linarith [le_abs_self (Real.exp (gapError p L i + X) - 1)]
    have h8 : ((rate p L i ^ 3 : ℝ≥0) : ℝ) = ((L i : ℝ) ^ (24 * p + 51))⁻¹ := by
      unfold rate
      rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, inv_pow, ← pow_mul,
        show (8 * p + 17) * 3 = 24 * p + 51 by ring]
    change ENNReal.ofReal (Real.exp (gapError p L i +
      4 * (ballSlope T β m a (radii L w) 3 k₀ i * (2 * ρ i)) *
        ((L (i + 1) : ℝ) ^ (4 * p + 7 + (4 * p + 9) * strides L i))⁻¹) - 1) ≤
          (rate p L i : ℝ≥0∞) ^ 3
    rw [← hXd]
    refine (ENNReal.ofReal_le_ofReal h6).trans (le_of_eq ?_)
    rw [← h8, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
  le_cube _ := le_rfl

/-- THE BOUND of the exchange, for `n₀ + 1` strides between the two changes. -/
theorem siteBound_le (k n₀ : ℕ) :
    siteBound (radii L w) 3 (rate p L) k n₀ ≤ k * ((L 0 : ℝ) ^ ((4 * p + 9) * (n₀ + 1)))⁻¹ := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (L 0 : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    have := h.large 0
    rw [hy]
    exact Nat.cast_pos.2 (by omega)
  have h1 : 8 * (startCount (radii L w) 3 1 : ℝ) ≤ y ^ (4 * p + 8) := by
    rw [hy]
    exact_mod_cast h.eight_start_le
  have h2 : 8 * (matesCount (radii L w) 3 1 0 : ℝ) ≤ y ^ (4 * p + 8) := by
    rw [hy]
    exact_mod_cast h.eight_mates_le 0
  have h5 : ((rate p L 0 : ℝ≥0) : ℝ) = (y ^ (8 * p + 17))⁻¹ := by
    unfold rate
    rw [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← hy]
  have h8 : y ^ (4 * p + 8) * (y ^ (8 * p + 17))⁻¹ = (y ^ (4 * p + 9))⁻¹ := by
    have h9 : y ^ (8 * p + 17) = y ^ (4 * p + 8) * y ^ (4 * p + 9) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h9, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hy0 _).ne', one_mul]
  have hi : 0 ≤ (y ^ (8 * p + 17))⁻¹ := (inv_pos.2 (pow_pos hy0 _)).le
  unfold siteBound
  rw [h5, ← hy]
  calc (k : ℝ) * startCount (radii L w) 3 1 *
        (8 * (y ^ (8 * p + 17))⁻¹ *
          (8 * matesCount (radii L w) 3 1 0 * (y ^ (8 * p + 17))⁻¹) ^ n₀) =
        k * (8 * startCount (radii L w) 3 1 * (y ^ (8 * p + 17))⁻¹ *
          (8 * matesCount (radii L w) 3 1 0 * (y ^ (8 * p + 17))⁻¹) ^ n₀) := by ring
    _ ≤ k * (y ^ (4 * p + 8) * (y ^ (8 * p + 17))⁻¹ *
          (y ^ (4 * p + 8) * (y ^ (8 * p + 17))⁻¹) ^ n₀) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right h1 hi)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 hi) n₀)
          (by positivity) (by positivity)) (Nat.cast_nonneg k)
    _ = k * (y ^ ((4 * p + 9) * (n₀ + 1)))⁻¹ := by
        rw [h8, ← pow_succ', inv_pow, ← pow_mul]

theorem stride_eq : siteStride L (radii L w) 3 = 75 * w 0 ∧
    siteMargin L (radii L w) 3 = 78 * w 0 := by
  have h1 : (L 0 : ℝ) ≠ 0 := by
    have := h.large 0
    exact Nat.cast_ne_zero.2 (by omega)
  have h2 : ((radii L w 0 : ℕ) : ℝ) / (L 0 : ℝ) = w 0 := by
    unfold radii
    rw [Nat.cast_mul, mul_div_assoc, div_self h1, mul_one]
  constructor
  · unfold siteStride
    rw [h2]
    norm_num
  · unfold siteMargin
    rw [h2]
    norm_num

end SlowSides

/-! ## 4. The effective weight splits, with all numbers -/

section Exchange

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}
  [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ} {D : ℕ} {w : ℕ → ℕ}
  {A B : Finset (Site4D (side N L 0))}

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER, WITH ALL NUMBERS.**
`T` block steps with random frames over Wilson's weight, with values in a closed subgroup of the
unitary matrices, with slowly growing sides `L i ≥ 1500` and with radii of `w i` blocks, where
`w i` is at most the power `D` of the side. The slope of the logarithm of the weight at the step
`i`, times the constant `k₀` of the charts and the half side of the boxes, is at most the power
`L i / 150 - 3` of the side `L i`. Four coarsest fields agree off `A` and `B`, where they are one
field `V₀₀`. For every pair of coarsest fields that are `V₀₀` there and differ from each other only
next to `B` let there be common reference values for which, over each of the two fields,
* a ball with the radius of two spacings is rough with a chance of at most
  `L i ^ (-(24 D + 51))`, over every outside of its surroundings of three spacings that is clean
  next to it;
* its effective potential has a twisted gap between its middle cell and the cells beyond one
  spacing, with an error of at most `L i ^ (-(24 D + 51)) / 4`.
Then the mixed difference of the logarithm of the effective weight is at most
`16 a₀ c₀ |A| ^ 2 L₀ ^ (-(4 D + 9) (n₀ + 1))`, if `A` and `B` are farther apart than
`75 w₀ (n₀ + 1) + 78 w₀` links of the coarsest lattice. The number of the steps does not enter. -/
theorem effWeight_exchange_of_slow_sides (h : SlowSides D L w) {s : H → ℝ} (hs : Continuous s)
    (hs' : ∀ g v, s (g * v * g⁻¹) = s v) {k k₀ : ℝ} (hk : 0 ≤ k) (hk₀ : 0 < k₀)
    (hk₁ : chartSlope hc k ≤ k₀)
    (hs1 : ∀ v v' : H, |s v - s v'| ≤ matrixSize k v v') (β : ℝ) {m a : ℕ → ℝ}
    (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a 0) (hρ : ∀ j, SmallSide H hc (ρ j))
    (hu : ∀ j z, Continuous (u j z)) (hψ : ∀ j z, TurnWeight (turnDensity u j z)) (hT : 0 < T)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpath : ShortPaths s c₀)
    (hroom : ∀ i, weightSlope T β m a i * k₀ * ρ i ≤ (L i : ℝ) ^ strides L i)
    (hA : A.Nonempty) {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → H}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ)
    (hin : ∀ W W' : Link4D (side N L 0) → H, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (J : Set (SiteCell N L T))
        (p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H)
        (hp : Reference (siteTower (radii L w) A B 2 3) p)
        (hJ : ∀ c, Good (siteTower (radii L w) A B 2 3) c →
          ∀ j ∈ (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L T)).ball c, j ∈ J),
          RareAndCurved hρ hu hp hJ s β m a W (spacing L (radii L w)) (gapError D L)
              (fun i ↦ (rate D L i : ℝ≥0∞) ^ 3) ∧
            RareAndCurved hρ hu hp hJ s β m a W' (spacing L (radii L w)) (gapError D L)
              (fun i ↦ (rate D L i : ℝ≥0∞) ^ 3)) {n₀ : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, ((n₀ : ℝ) + 1) * (75 * w 0) + 78 * w 0 <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c₀ * A.card) * (A.card * ((L 0 : ℝ) ^ ((4 * D + 9) * (n₀ + 1)))⁻¹) := by
  have hw : ∀ i, 0 < weightSlope T β m a i := fun i ↦ by
    have e1 := hm i
    have e2 := ha i
    have e3 := ha (i + 1)
    have e4 : 0 ≤ if i + 1 = T then 24 * |β| else 0 := zero_le_ite (by positivity) _
    unfold weightSlope
    positivity
  have ht : (fun i ↦ ((1 : ℕ) : ℝ) * spacing L (radii L w) i) = spacing L (radii L w) :=
    funext fun i ↦ by rw [Nat.cast_one, one_mul]
  refine (effWeight_exchange_of_rare_and_curved (s₀ := 2) (S₀ := 3) (τ := 1) (n := strides L)
    (p₀ := fun i ↦ (rate D L i : ℝ≥0∞) ^ 3) (q := fun i ↦ (rate D L i : ℝ≥0∞) ^ 3)
    (θ := rate D L) (e := gapError D L)
    (E := fun i ↦ ((L (i + 1) : ℝ) ^ (4 * D + 7 + (4 * D + 9) * strides L i))⁻¹) (n₀ := n₀)
    hs hs' hk hk₁ hs1 β (fun j ↦ (hm j).le) ha ha₀ hρ hu hψ h.siteFits hT hc₀ hpath hA h1 h1'
    h2 h2'
    one_le_two (Nat.le_succ 2) h.middleFits h.rate_le_one h.rate_step (fun _ ↦ le_rfl)
    (h.ballNumbers hk₀ (fun j ↦ (hρ j).1) hw hroom) (fun W W' hW hW' ↦ ?_) ?_).trans
      (mul_le_mul_of_nonneg_left (h.siteBound_le A.card n₀) (by positivity))
  · rw [ht]
    exact hin W W' hW hW'
  · rw [h.stride_eq.1, h.stride_eq.2]
    exact hAB

end Exchange

end

end Aperanton.NumbersOfTheStepsFit4D
