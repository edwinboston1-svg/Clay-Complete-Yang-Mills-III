/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdOrbitOfTheWilsonComparison4D
/-!
# A cold sequence from a step with violations of scaling of the power three halves of the coupling

Namespace
`Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D`.

## What it binds

The cold sequence from a step of the comparison with summable violations of scaling
(`coldSequence_of_summableScalingViolation`, root 1367, with `exp_neg_two_mul_le_one_sub`),
the two-loop step of a faithful carrier and the linear growth of its orbit
(`add_mul_le_iterate_carrierTwoLoopStep`), the comparison `swapDefect4D`, and the conclusion
of the law in the dial with the root (`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt`,
root 2066), read as a property of a function of the dial.

## What it proves

1. `prod_one_add_bounds`: for `|ε j| ≤ u j ≤ 1 / 2` on the first `n` indices and
   `∑ u j ≤ E`: `exp (-(2 E)) ≤ ∏ (1 + ε j) ≤ exp E`.
2. `inv_sub_bounds_of_sq`, `inv_sqrt_sub_bounds`, `ladder_term_le`: for `0 < a ≤ b`,
   `(b - a) / (2 b sqrt b) ≤ 1 / sqrt a - 1 / sqrt b ≤ (b - a) / (2 a sqrt a)`; for
   `b = a + δ`, `1 / (b sqrt b) ≤ (2 / δ) (1 / sqrt a - 1 / sqrt b)`.
3. `sum_inv_three_halves_ladder_le`: for stiffnesses `κ j ≥ κ_base + j δ` the sum of
   `1 / (κ j sqrt (κ j))` over any number of rungs is at most
   `1 / (κ_base sqrt κ_base) + 2 / (δ sqrt κ_base)`.
4. `multiRung_dialShare_product_threeHalves_bounds`: THE PRODUCT OF THE SHARES. With errors
   `|ε j| ≤ C / (κ j sqrt (κ j))` and `C / (κ_base sqrt κ_base) ≤ 1 / 2`, the product of the
   shares `(1 / 16) (1 + ε j)` over `n` rungs lies between `(1 / 16) ^ n exp (-(2 E))` and
   `(1 / 16) ^ n exp E`, `E = C (1 / (κ_base sqrt κ_base) + 2 / (δ sqrt κ_base))`.
5. `abs_sub_le_threeHalves_of_sqrt_law`: a function of the dial that obeys the law with the
   root moves between two dials `κ₀ ≤ κ₁` by at most
   `(κ₁ - κ₀) (μ₀ A / 2) / (κ₀ sqrt κ₀)`.
6. `sum_range_invThreeHalves_along_twoLoopOrbit_le`: along the orbit `y_j` of a coupling
   `x₀ > 0` under the two-loop step of a faithful carrier, the partial sums of
   `C / (y_j sqrt y_j)` are at most `C (1 / (x₀ sqrt x₀) + 2 / (c₁ log 2 sqrt x₀))`.
7. `coldSequence_of_threeHalvesScalingViolation`: A STEP WITH VIOLATIONS OF SCALING OF THE
   POWER THREE HALVES GIVES A COLD SEQUENCE. If the box of the side `M₀` is cold at `x`, and
   on every base side `2 ^ r M₀` and at every rung a cold box at the coupling `y_j` of the
   orbit gives, at the next coupling and the doubled side, a comparison at most
   `exp (Cκ / (y_j sqrt y_j))` times the `(1 - Cη / (y_j sqrt y_j))`-th power of the
   comparison before, with `Cη / (x sqrt x) ≤ 1 / 2`, then on some base side the orbit from
   `x` is cold and `ColdSequenceWithSummableTwoLoopSteps` holds there.

## The field it works towards

The fields `hηS`, `hκS` and `hstep` of `coldSequence_of_summableScalingViolation` (root 1367):
statement 7 concludes that theorem's conclusion from a step whose two losses are of the order
of the coupling to the power `-3/2`. That is the order which the law in the dial with the
root gives for the error of the share of one rung (statement 5): bounds of covariances by
Lipschitz constants give the chart laws the order `(μ - 1) / sqrt κ`, and root 1010's
arithmetic of the inverse square is replaced by statements 3 and 4.

## Domain of the theorems

Statements 1 to 5 are statements on real numbers and real sequences. Statements 6 and 7 hold
for every faithful carrier of a compact group, every coupling `x > 0`, every base side
`M₀ ≥ 1` and all constants `Cη, Cκ ≥ 0` with `Cη / (x sqrt x) ≤ 1 / 2`.
-/

set_option autoImplicit false

namespace Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D

open Aperanton.ColdOrbitOfTheWilsonComparison4D

noncomputable section

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D

/-! ## Section 1. A product of factors near one -/

/-- **A product of factors near one.** For `|ε j| ≤ u j ≤ 1 / 2` on the first `n` indices and
    `∑ u j ≤ E`: `exp (-(2 E)) ≤ ∏ (1 + ε j) ≤ exp E`. -/
theorem prod_one_add_bounds {n : ℕ} {ε u : ℕ → ℝ} {E : ℝ}
    (hε : ∀ j ∈ Finset.range n, |ε j| ≤ u j) (hu : ∀ j ∈ Finset.range n, u j ≤ 1 / 2)
    (hE : ∑ j ∈ Finset.range n, u j ≤ E) :
    Real.exp (-(2 * E)) ≤ ∏ j ∈ Finset.range n, (1 + ε j) ∧
      ∏ j ∈ Finset.range n, (1 + ε j) ≤ Real.exp E := by
  have hu0 : ∀ j ∈ Finset.range n, 0 ≤ u j := fun j hj ↦ (abs_nonneg _).trans (hε j hj)
  constructor
  · have h1 : Real.exp (-(2 * E)) ≤ Real.exp (∑ j ∈ Finset.range n, -(2 * u j)) := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    rw [Real.exp_sum] at h1
    refine h1.trans (Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j hj ↦ ?_)
    have h2 := exp_neg_two_mul_le_one_sub (hu0 j hj) (hu j hj)
    have h3 := (abs_le.mp (hε j hj)).1
    linarith
  · have h1 : ∏ j ∈ Finset.range n, (1 + ε j) ≤ ∏ j ∈ Finset.range n, Real.exp (u j) := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) fun j hj ↦ ?_
      · have h3 := (abs_le.mp (hε j hj)).1
        have h4 := hu j hj
        linarith
      · have h3 := (abs_le.mp (hε j hj)).2
        have h4 := Real.add_one_le_exp (u j)
        linarith
    rw [← Real.exp_sum] at h1
    exact h1.trans (Real.exp_le_exp.mpr hE)

/-! ## Section 2. The differences of the inverse of the root -/

/-- For `0 < s ≤ t`: `1 / s - 1 / t` lies between `(t ^ 2 - s ^ 2) / (2 t ^ 2 t)` and
    `(t ^ 2 - s ^ 2) / (2 s ^ 2 s)`. -/
theorem inv_sub_bounds_of_sq {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t ^ 2 - s ^ 2) / (2 * t ^ 2 * t) ≤ 1 / s - 1 / t ∧
      1 / s - 1 / t ≤ (t ^ 2 - s ^ 2) / (2 * s ^ 2 * s) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hst0 : 0 < s * t := mul_pos hs ht
  have h1 : s * (1 / s) = 1 := mul_one_div_cancel hs.ne'
  have h2 : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
  have hR : s * t * (1 / s - 1 / t) = t - s := by
    have e : s * t * (1 / s - 1 / t) = t * (s * (1 / s)) - s * (t * (1 / t)) := by ring
    rw [e, h1, h2, mul_one, mul_one]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have key : (t ^ 2 - s ^ 2) * (s * t) ≤ (1 / s - 1 / t) * (2 * t ^ 2 * t) * (s * t) := by
      have e : (1 / s - 1 / t) * (2 * t ^ 2 * t) * (s * t) =
          s * t * (1 / s - 1 / t) * (2 * t ^ 2 * t) := by ring
      rw [e, hR]
      have h3 : 0 ≤ (t - s) ^ 2 * t * (2 * t + s) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) (by linarith)
      linarith
    exact le_of_mul_le_mul_right key hst0
  · rw [le_div_iff₀ (by positivity)]
    have key : (1 / s - 1 / t) * (2 * s ^ 2 * s) * (s * t) ≤ (t ^ 2 - s ^ 2) * (s * t) := by
      have e : (1 / s - 1 / t) * (2 * s ^ 2 * s) * (s * t) =
          s * t * (1 / s - 1 / t) * (2 * s ^ 2 * s) := by ring
      rw [e, hR]
      have h3 : 0 ≤ (t - s) ^ 2 * s * (t + 2 * s) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hs.le) (by linarith)
      linarith
    exact le_of_mul_le_mul_right key hst0

/-- **The differences of the inverse of the root.** For `0 < a ≤ b`:
    `(b - a) / (2 b sqrt b) ≤ 1 / sqrt a - 1 / sqrt b ≤ (b - a) / (2 a sqrt a)`. -/
theorem inv_sqrt_sub_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / (2 * b * Real.sqrt b) ≤ 1 / Real.sqrt a - 1 / Real.sqrt b ∧
      1 / Real.sqrt a - 1 / Real.sqrt b ≤ (b - a) / (2 * a * Real.sqrt a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := inv_sub_bounds_of_sq (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hab)
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at h
  exact h

/-- One step of a ladder: for `0 < a`, `0 < δ` and `b = a + δ`:
    `1 / (b sqrt b) ≤ (2 / δ) (1 / sqrt a - 1 / sqrt b)`. -/
theorem ladder_term_le {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hb : b = a + δ) :
    1 / (b * Real.sqrt b) ≤ 2 / δ * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
  have hb0 : 0 < b := by
    rw [hb]
    linarith
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hab : a ≤ b := by
    rw [hb]
    linarith
  have h := (inv_sqrt_sub_bounds ha hab).1
  have hd : b - a = δ := by
    rw [hb]
    ring
  rw [hd] at h
  have h2 := mul_le_mul_of_nonneg_left h (div_nonneg zero_le_two hδ.le)
  have e : 2 / δ * (δ / (2 * b * Real.sqrt b)) = 1 / (b * Real.sqrt b) := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_pos hδ (mul_pos (mul_pos two_pos hb0) hsb)).ne' (mul_pos hb0 hsb).ne']
    ring
  rw [e] at h2
  exact h2

/-! ## Section 3. The sum over a ladder and the product of the shares -/

/-- **The sum of the inverse powers three halves over a ladder.** For stiffnesses
    `κ j ≥ κ_base + j δ`: `∑ j < n, 1 / (κ j sqrt (κ j))` is at most
    `1 / (κ_base sqrt κ_base) + 2 / (δ sqrt κ_base)`, for every number `n` of rungs. -/
theorem sum_inv_three_halves_ladder_le {κ_base δ : ℝ} (hκ : 0 < κ_base) (hδ : 0 < δ)
    (κ : ℕ → ℝ) (hlin : ∀ j : ℕ, κ_base + (j : ℝ) * δ ≤ κ j) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (κ j * Real.sqrt (κ j)) ≤
      1 / (κ_base * Real.sqrt κ_base) + 2 / (δ * Real.sqrt κ_base) := by
  have hb : ∀ j : ℕ, 0 < κ_base + (j : ℝ) * δ := fun j ↦ by positivity
  have hterm : ∀ j : ℕ, 1 / (κ j * Real.sqrt (κ j)) ≤
      1 / ((κ_base + (j : ℝ) * δ) * Real.sqrt (κ_base + (j : ℝ) * δ)) := by
    intro j
    have h1 := hlin j
    exact one_div_le_one_div_of_le (mul_pos (hb j) (Real.sqrt_pos.mpr (hb j)))
      (mul_le_mul h1 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) ((hb j).le.trans h1))
  have hind : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), 1 / (κ j * Real.sqrt (κ j)) ≤
      1 / (κ_base * Real.sqrt κ_base) +
        2 / δ * (1 / Real.sqrt κ_base - 1 / Real.sqrt (κ_base + (m : ℝ) * δ)) := by
    intro m
    induction m with
    | zero =>
      have h := hterm 0
      rw [Nat.cast_zero, zero_mul, add_zero] at h
      rw [zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, sub_self,
        mul_zero, add_zero]
      exact h
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := hterm (m + 1)
      have h2 := ladder_term_le (hb m) hδ (b := κ_base + ((m + 1 : ℕ) : ℝ) * δ)
        (by push_cast; ring)
      have e : 2 / δ * (1 / Real.sqrt κ_base -
            1 / Real.sqrt (κ_base + ((m + 1 : ℕ) : ℝ) * δ)) =
          2 / δ * (1 / Real.sqrt κ_base - 1 / Real.sqrt (κ_base + (m : ℝ) * δ)) +
            2 / δ * (1 / Real.sqrt (κ_base + (m : ℝ) * δ) -
              1 / Real.sqrt (κ_base + ((m + 1 : ℕ) : ℝ) * δ)) := by ring
      rw [e]
      linarith
  rcases n with _ | m
  · rw [Finset.sum_range_zero]
    positivity
  · have h := hind m
    have hpos : 0 ≤ 2 / δ * (1 / Real.sqrt (κ_base + (m : ℝ) * δ)) := by positivity
    have e : 2 / (δ * Real.sqrt κ_base) = 2 / δ * (1 / Real.sqrt κ_base) := by
      rw [div_mul_div_comm, mul_one]
    rw [e]
    linarith

/-- **THE PRODUCT OF THE SHARES WITH ERRORS OF THE POWER THREE HALVES.** For stiffnesses
    `κ j ≥ κ_base + j δ` and errors `|ε j| ≤ C / (κ j sqrt (κ j))` with
    `C / (κ_base sqrt κ_base) ≤ 1 / 2`: for every number `n` of rungs the product of the
    shares `(1 / 16) (1 + ε j)` lies between `(1 / 16) ^ n exp (-(2 E))` and
    `(1 / 16) ^ n exp E`, `E = C (1 / (κ_base sqrt κ_base) + 2 / (δ sqrt κ_base))`. -/
theorem multiRung_dialShare_product_threeHalves_bounds {κ_base δ C : ℝ} (hκ : 0 < κ_base)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : C / (κ_base * Real.sqrt κ_base) ≤ 1 / 2)
    (κ ε : ℕ → ℝ) (hlin : ∀ j : ℕ, κ_base + (j : ℝ) * δ ≤ κ j)
    (hε : ∀ j : ℕ, |ε j| ≤ C / (κ j * Real.sqrt (κ j))) (n : ℕ) :
    (1 / 16 : ℝ) ^ n * Real.exp (-(2 * (C * (1 / (κ_base * Real.sqrt κ_base) +
          2 / (δ * Real.sqrt κ_base))))) ≤
        ∏ j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + ε j)) ∧
      ∏ j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + ε j)) ≤
        (1 / 16 : ℝ) ^ n * Real.exp (C * (1 / (κ_base * Real.sqrt κ_base) +
          2 / (δ * Real.sqrt κ_base))) := by
  have hprod : ∏ j ∈ Finset.range n, ((1 / 16 : ℝ) * (1 + ε j)) =
      (1 / 16 : ℝ) ^ n * ∏ j ∈ Finset.range n, (1 + ε j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hκj : ∀ j : ℕ, κ_base ≤ κ j := fun j ↦ by
    have h := hlin j
    have h0 : (0 : ℝ) ≤ (j : ℝ) * δ := by positivity
    linarith
  have hu : ∀ j ∈ Finset.range n, C / (κ j * Real.sqrt (κ j)) ≤ 1 / 2 := fun j _ ↦ by
    have h1 : κ_base * Real.sqrt κ_base ≤ κ j * Real.sqrt (κ j) :=
      mul_le_mul (hκj j) (Real.sqrt_le_sqrt (hκj j)) (Real.sqrt_nonneg _)
        (hκ.le.trans (hκj j))
    exact (div_le_div_of_nonneg_left hC (mul_pos hκ (Real.sqrt_pos.mpr hκ)) h1).trans hsmall
  have hE : ∑ j ∈ Finset.range n, C / (κ j * Real.sqrt (κ j)) ≤
      C * (1 / (κ_base * Real.sqrt κ_base) + 2 / (δ * Real.sqrt κ_base)) := by
    have h := mul_le_mul_of_nonneg_left (sum_inv_three_halves_ladder_le hκ hδ κ hlin n) hC
    rw [Finset.mul_sum] at h
    have e : ∀ j ∈ Finset.range n,
        C * (1 / (κ j * Real.sqrt (κ j))) = C / (κ j * Real.sqrt (κ j)) :=
      fun j _ ↦ by rw [mul_one_div]
    rw [Finset.sum_congr rfl e] at h
    exact h
  obtain ⟨hlo, hhi⟩ := prod_one_add_bounds (fun j _ ↦ hε j) hu hE
  have h16 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ n := by positivity
  rw [hprod]
  exact ⟨mul_le_mul_of_nonneg_left hlo h16, mul_le_mul_of_nonneg_left hhi h16⟩

/-! ## Section 4. The law in the dial with the root, between two dials -/

/-- **The increment between two dials.** A function `g` of the dial that obeys the law with the
    root, `|g κ₁ - g κ₀| ≤ μ₀ A / sqrt κ₀ - μ₀ A / sqrt κ₁` (the conclusion of
    `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt`), moves between `0 < κ₀ ≤ κ₁` by
    at most `(κ₁ - κ₀)` times `(μ₀ A / 2) / (κ₀ sqrt κ₀)`. -/
theorem abs_sub_le_threeHalves_of_sqrt_law {g : ℝ → ℝ} {κ₀ κ₁ μ₀ A : ℝ} (h0 : 0 < κ₀)
    (h01 : κ₀ ≤ κ₁) (hμA : 0 ≤ μ₀ * A)
    (hlaw : |g κ₁ - g κ₀| ≤ μ₀ * A / Real.sqrt κ₀ - μ₀ * A / Real.sqrt κ₁) :
    |g κ₁ - g κ₀| ≤ (κ₁ - κ₀) * (μ₀ * A / 2 / (κ₀ * Real.sqrt κ₀)) := by
  have h := (inv_sqrt_sub_bounds h0 h01).2
  have h2 := mul_le_mul_of_nonneg_left h hμA
  have e1 : μ₀ * A * (1 / Real.sqrt κ₀ - 1 / Real.sqrt κ₁) =
      μ₀ * A / Real.sqrt κ₀ - μ₀ * A / Real.sqrt κ₁ := by ring
  have e2 : μ₀ * A * ((κ₁ - κ₀) / (2 * κ₀ * Real.sqrt κ₀)) =
      (κ₁ - κ₀) * (μ₀ * A / 2 / (κ₀ * Real.sqrt κ₀)) := by
    rw [div_div, mul_assoc 2 κ₀]
    ring
  rw [e1, e2] at h2
  exact hlaw.trans h2

/-! ## Section 5. Along the two-loop orbit, and the cold sequence -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (F : FaithfulGaugeCarrier G d)

/-- **LOSSES OF THE POWER THREE HALVES ALONG THE ORBIT.** For a faithful carrier, a coupling
    `x₀ > 0` and `C ≥ 0`: the partial sums of `C / (y_j sqrt y_j)` along the orbit `y_j` of
    `x₀` under the two-loop step are at most
    `C (1 / (x₀ sqrt x₀) + 2 / (c₁ log 2 sqrt x₀))`, `c₁` the one-loop slope of the carrier. -/
theorem sum_range_invThreeHalves_along_twoLoopOrbit_le {x₀ C : ℝ} (hx₀ : 0 < x₀)
    (hC : 0 ≤ C) (k : ℕ) :
    ∑ j ∈ Finset.range k, C / ((carrierTwoLoopStep F)^[j] x₀ *
        Real.sqrt ((carrierTwoLoopStep F)^[j] x₀)) ≤
      C * (1 / (x₀ * Real.sqrt x₀) +
        2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x₀)) := by
  have hc : 0 < faithfulOneLoopSlope F * Real.log 2 :=
    mul_pos (faithfulOneLoopSlope_pos F) (Real.log_pos (by norm_num))
  have h := mul_le_mul_of_nonneg_left
    (sum_inv_three_halves_ladder_le hx₀ hc (fun j ↦ (carrierTwoLoopStep F)^[j] x₀)
      (fun j ↦ add_mul_le_iterate_carrierTwoLoopStep F hx₀ j) k) hC
  rw [Finset.mul_sum] at h
  have e : ∀ j ∈ Finset.range k,
      C * (1 / ((carrierTwoLoopStep F)^[j] x₀ * Real.sqrt ((carrierTwoLoopStep F)^[j] x₀))) =
        C / ((carrierTwoLoopStep F)^[j] x₀ * Real.sqrt ((carrierTwoLoopStep F)^[j] x₀)) :=
    fun j _ ↦ by rw [mul_one_div]
  rw [Finset.sum_congr rfl e] at h
  exact h

/-- **A STEP WITH VIOLATIONS OF SCALING OF THE POWER THREE HALVES GIVES A COLD SEQUENCE.** Let
    the box of the side `M₀ ≥ 1` be cold at `x > 0`, and let `Cη, Cκ ≥ 0` with
    `Cη / (x sqrt x) ≤ 1 / 2`. If on every base side `2 ^ r * M₀` and at every rung `j` a cold
    box at the `j`-th coupling `y_j` of the orbit gives, at the next coupling and the doubled
    side, a comparison at most `exp (Cκ / (y_j sqrt y_j))` times the
    `(1 - Cη / (y_j sqrt y_j))`-th power of the comparison before, then on some base side
    `2 ^ r * M₀` the orbit from `x` is cold, and
    `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)` holds. -/
theorem coldSequence_of_threeHalvesScalingViolation {x : ℝ} (hx : 0 < x) {M₀ : ℕ}
    (hM₀ : 0 < M₀) (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80)
    {Cη Cκ : ℝ} (hCη : 0 ≤ Cη) (hCκ : 0 ≤ Cκ) (hsmall : Cη / (x * Real.sqrt x) ≤ 1 / 2)
    (hstep : ∀ r j : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          Real.exp (Cκ / ((carrierTwoLoopStep F)^[j] x *
              Real.sqrt ((carrierTwoLoopStep F)^[j] x))) *
            (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
              (2 ^ j * (2 ^ r * M₀))) ^
              (1 - Cη / ((carrierTwoLoopStep F)^[j] x *
                Real.sqrt ((carrierTwoLoopStep F)^[j] x)))) :
    ∃ r : ℕ,
      ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)
          (2 ^ r * M₀) x ∧
        ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀) := by
  have hyx : ∀ j : ℕ, x ≤ (carrierTwoLoopStep F)^[j] x := fun j ↦ by
    have h := add_mul_le_iterate_carrierTwoLoopStep F hx j
    have h0' : (0 : ℝ) ≤ (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (faithfulOneLoopSlope_pos F).le (Real.log_pos (by norm_num)).le)
    linarith
  have hden : ∀ j : ℕ, x * Real.sqrt x ≤
      (carrierTwoLoopStep F)^[j] x * Real.sqrt ((carrierTwoLoopStep F)^[j] x) := fun j ↦
    mul_le_mul (hyx j) (Real.sqrt_le_sqrt (hyx j)) (Real.sqrt_nonneg _) (hx.le.trans (hyx j))
  have hxs : 0 < x * Real.sqrt x := mul_pos hx (Real.sqrt_pos.mpr hx)
  have hpos : ∀ j : ℕ, 0 <
      (carrierTwoLoopStep F)^[j] x * Real.sqrt ((carrierTwoLoopStep F)^[j] x) := fun j ↦
    lt_of_lt_of_le hxs (hden j)
  exact coldSequence_of_summableScalingViolation F hx hM₀ h0
    (η := fun j ↦ Cη / ((carrierTwoLoopStep F)^[j] x *
      Real.sqrt ((carrierTwoLoopStep F)^[j] x)))
    (κ := fun j ↦ Cκ / ((carrierTwoLoopStep F)^[j] x *
      Real.sqrt ((carrierTwoLoopStep F)^[j] x)))
    (S := Cη * (1 / (x * Real.sqrt x) +
      2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x)))
    (S' := Cκ * (1 / (x * Real.sqrt x) +
      2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x)))
    (fun j ↦ div_nonneg hCη (hpos j).le)
    (fun j ↦ (div_le_div_of_nonneg_left hCη hxs (hden j)).trans hsmall)
    (fun j ↦ div_nonneg hCκ (hpos j).le)
    (fun n ↦ sum_range_invThreeHalves_along_twoLoopOrbit_le F hx hCη n)
    (fun n ↦ sum_range_invThreeHalves_along_twoLoopOrbit_le F hx hCκ n)
    hstep

end

end Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D
