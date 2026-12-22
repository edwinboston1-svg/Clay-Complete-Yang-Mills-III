/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D
/-!
# A cold sequence from any powers at finitely many rungs, losses of the power 3/2 after them

Namespace
`Aperanton.ColdSequenceFromAnyPowersAtFinitelyManyRungsAndLossesOfPowerThreeHalvesAfter4D`.

## What it binds

The cold sequence from a step of the comparison that loses a bounded total power
(`coldSequence_of_powerTolerantStep`, root 1367, with `exp_neg_two_sum_le_prod_one_sub`), the
sum of the losses of the power three halves along the two-loop orbit
(`sum_range_invThreeHalves_along_twoLoopOrbit_le`, root 2092), the growth of the orbit
(`twoLoopOrbit_strictMono_step`, `add_mul_le_iterate_carrierTwoLoopStep`) and the comparison
`swapDefect4D`.

## What it proves

1. `prod_range_eq_of_eventually_one`, `prod_range_ge_of_eventually_one`,
   `prod_range_le_of_eventually_one`: for factors that are `1` from the index `J` on, a
   partial product of any length is at least the product of the first `J` factors when the
   factors lie in `(0, 1]`, and at most it when they are at least `1`.
2. `iterate_carrierTwoLoopStep_mono`: from a rung `J` on every coupling of the orbit of the
   two-loop step is at least the `J`-th one.
3. `coldSequence_of_anyPowers_then_threeHalves`: ANY POWERS AT FINITELY MANY RUNGS, LOSSES OF
   THE POWER THREE HALVES AFTER THEM. Let the box of the side `M₀` be cold at `x > 0` and let
   `J` be a rung. If on every base side `2 ^ r M₀` a cold box at the coupling `y_j` of the
   orbit gives, at the next coupling and the doubled side, at each rung `j < J` a comparison
   at most `K₀ j` times the `ρ₀ j`-th power of the comparison before (any `0 < ρ₀ j ≤ 1`, any
   `K₀ j ≥ 1`), and at each rung `j ≥ J` a comparison at most `exp (Cκ / (y_j sqrt y_j))`
   times its `(1 - Cη / (y_j sqrt y_j))`-th power, with `Cη / (y_J sqrt y_J) ≤ 1 / 2`, then on
   some base side the orbit from `x` is cold and `ColdSequenceWithSummableTwoLoopSteps` holds
   there.

## The field it works towards

The fields `hθ_le`, `hP` and `hstep` of `coldSequence_of_powerTolerantStep` (root 1367):
statement 3 concludes that theorem's conclusion. It reads the rungs of the cold orbit after
the first as two statements on the comparison, each with constants that hold no side of a
box: at each of the finitely many rungs below `J`, one inequality
`A (y_(j+1), 2 N) ≤ K A (y_j, N) ^ ρ` with some `ρ > 0`; from `J` on, the step with the two
losses of the order of the coupling to the power `-3/2`, the order which the law in the dial
with the root (root 2066) gives for the error of the share of one rung.

## Domain of the theorems

Statement 1 holds for every real sequence; statements 2 and 3 for every faithful carrier of a
compact group, every coupling `x > 0`, every base side `M₀ ≥ 1` and every rung `J`.
-/

set_option autoImplicit false

namespace Aperanton.ColdSequenceFromAnyPowersAtFinitelyManyRungsAndLossesOfPowerThreeHalvesAfter4D

open Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D

noncomputable section

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D

/-! ## Section 1. Products of factors that are one from a rung on -/

/-- A product of factors that are `1` from the index `J` on is the product of the first `J`
    factors, at every length at least `J`. -/
theorem prod_range_eq_of_eventually_one {a : ℕ → ℝ} {J : ℕ} (hJ : ∀ i, J ≤ i → a i = 1)
    (m : ℕ) (hm : J ≤ m) : ∏ i ∈ Finset.range m, a i = ∏ i ∈ Finset.range J, a i := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [Finset.prod_range_succ, hJ m hm, mul_one, ih]

/-- For factors in `(0, 1]` that are `1` from the index `J` on, every partial product is at
    least the product of the first `J` factors. -/
theorem prod_range_ge_of_eventually_one {a : ℕ → ℝ} {J : ℕ} (h0 : ∀ i, 0 < a i)
    (h1 : ∀ i, a i ≤ 1) (hJ : ∀ i, J ≤ i → a i = 1) (n : ℕ) :
    ∏ i ∈ Finset.range J, a i ≤ ∏ i ∈ Finset.range n, a i := by
  have hanti : Antitone fun m : ℕ ↦ ∏ i ∈ Finset.range m, a i :=
    antitone_nat_of_succ_le fun m ↦ by
      change ∏ i ∈ Finset.range (m + 1), a i ≤ ∏ i ∈ Finset.range m, a i
      rw [Finset.prod_range_succ]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ (h0 i).le) (h1 m)
  have h' : ∏ i ∈ Finset.range (max n J), a i ≤ ∏ i ∈ Finset.range n, a i :=
    hanti (le_max_left n J)
  rw [prod_range_eq_of_eventually_one hJ (max n J) (le_max_right n J)] at h'
  exact h'

/-- For factors at least `1` that are `1` from the index `J` on, every partial product is at
    most the product of the first `J` factors. -/
theorem prod_range_le_of_eventually_one {a : ℕ → ℝ} {J : ℕ} (h1 : ∀ i, 1 ≤ a i)
    (hJ : ∀ i, J ≤ i → a i = 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range J, a i := by
  have hmono : Monotone fun m : ℕ ↦ ∏ i ∈ Finset.range m, a i :=
    monotone_nat_of_le_succ fun m ↦ by
      change ∏ i ∈ Finset.range m, a i ≤ ∏ i ∈ Finset.range (m + 1), a i
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (h1 i)) (h1 m)
  have h' : ∏ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range (max n J), a i :=
    hmono (le_max_left n J)
  rw [prod_range_eq_of_eventually_one hJ (max n J) (le_max_right n J)] at h'
  exact h'

/-! ## Section 2. Any powers at the rungs below a rung, the power three halves from it on -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (F : FaithfulGaugeCarrier G d)

/-- The orbit of the two-loop step does not fall: from a rung `J` on every coupling of the
    orbit is at least the `J`-th one. -/
theorem iterate_carrierTwoLoopStep_mono {x : ℝ} (hx : 0 < x) (J j : ℕ) (hj : J ≤ j) :
    (carrierTwoLoopStep F)^[J] x ≤ (carrierTwoLoopStep F)^[j] x := by
  induction j, hj using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih =>
    have h : twoLoopOrbit (faithfulOneLoopSlope F) x m <
        twoLoopOrbit (faithfulOneLoopSlope F) x (m + 1) :=
      twoLoopOrbit_strictMono_step (faithfulOneLoopSlope_pos F) hx m
    exact ih.trans (le_of_lt h)

/-- **ANY POWERS AT FINITELY MANY RUNGS, LOSSES OF THE POWER THREE HALVES AFTER THEM.** Let the
    box of the side `M₀ ≥ 1` be cold at `x > 0`, and let `J` be a rung. Suppose that on every
    base side `2 ^ r * M₀` a cold box at the `j`-th coupling `y_j` of the orbit gives, at the
    next coupling and the doubled side: at every rung `j < J` a comparison at most `K₀ j`
    times the `ρ₀ j`-th power of the comparison before, with any `0 < ρ₀ j ≤ 1` and
    `K₀ j ≥ 1`; and at every rung `j ≥ J` a comparison at most `exp (Cκ / (y_j sqrt y_j))`
    times the `(1 - Cη / (y_j sqrt y_j))`-th power of the comparison before, with
    `Cη / (y_J sqrt y_J) ≤ 1 / 2`. Then on some base side `2 ^ r * M₀` the orbit from `x` is
    cold, and `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)` holds. -/
theorem coldSequence_of_anyPowers_then_threeHalves {x : ℝ} (hx : 0 < x) {M₀ : ℕ}
    (hM₀ : 0 < M₀) (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80) (J : ℕ)
    {ρ₀ K₀ : ℕ → ℝ} (hρ₀_pos : ∀ j, j < J → 0 < ρ₀ j) (hρ₀_le : ∀ j, j < J → ρ₀ j ≤ 1)
    (hK₀ : ∀ j, j < J → 1 ≤ K₀ j) {Cη Cκ : ℝ} (hCη : 0 ≤ Cη) (hCκ : 0 ≤ Cκ)
    (hsmall : Cη / ((carrierTwoLoopStep F)^[J] x *
      Real.sqrt ((carrierTwoLoopStep F)^[J] x)) ≤ 1 / 2)
    (hlow : ∀ r j : ℕ, j < J →
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          K₀ j * (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
            (2 ^ j * (2 ^ r * M₀))) ^ (ρ₀ j))
    (hhigh : ∀ r j : ℕ, J ≤ j →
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
  have hypos : ∀ j : ℕ, 0 <
      (carrierTwoLoopStep F)^[j] x * Real.sqrt ((carrierTwoLoopStep F)^[j] x) := fun j ↦
    mul_pos (lt_of_lt_of_le hx (hyx j)) (Real.sqrt_pos.mpr (lt_of_lt_of_le hx (hyx j)))
  have hdenJ : ∀ j : ℕ, J ≤ j →
      (carrierTwoLoopStep F)^[J] x * Real.sqrt ((carrierTwoLoopStep F)^[J] x) ≤
        (carrierTwoLoopStep F)^[j] x * Real.sqrt ((carrierTwoLoopStep F)^[j] x) :=
    fun j hj ↦ mul_le_mul (iterate_carrierTwoLoopStep_mono F hx J j hj)
      (Real.sqrt_le_sqrt (iterate_carrierTwoLoopStep_mono F hx J j hj)) (Real.sqrt_nonneg _)
      (hx.le.trans (hyx j))
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun i ↦ if i < J then ρ₀ i else 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun i ↦ if i < J then 0 else
      Cη / ((carrierTwoLoopStep F)^[i] x * Real.sqrt ((carrierTwoLoopStep F)^[i] x)) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun i ↦ if i < J then K₀ i else 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℝ, k = fun i ↦ if i < J then 0 else
      Cκ / ((carrierTwoLoopStep F)^[i] x * Real.sqrt ((carrierTwoLoopStep F)^[i] x)) :=
    ⟨_, rfl⟩
  have ha_low : ∀ i, i < J → a i = ρ₀ i := fun i hi ↦ by
    rw [ha]
    simp only [hi, ↓reduceIte]
  have ha_high : ∀ i, J ≤ i → a i = 1 := fun i hi ↦ by
    rw [ha]
    simp only [Nat.not_lt.mpr hi, ↓reduceIte]
  have he_low : ∀ i, i < J → e i = 0 := fun i hi ↦ by
    rw [he]
    simp only [hi, ↓reduceIte]
  have he_high : ∀ i, J ≤ i → e i =
      Cη / ((carrierTwoLoopStep F)^[i] x * Real.sqrt ((carrierTwoLoopStep F)^[i] x)) :=
    fun i hi ↦ by
      rw [he]
      simp only [Nat.not_lt.mpr hi, ↓reduceIte]
  have hb_low : ∀ i, i < J → b i = K₀ i := fun i hi ↦ by
    rw [hb]
    simp only [hi, ↓reduceIte]
  have hb_high : ∀ i, J ≤ i → b i = 1 := fun i hi ↦ by
    rw [hb]
    simp only [Nat.not_lt.mpr hi, ↓reduceIte]
  have hk_low : ∀ i, i < J → k i = 0 := fun i hi ↦ by
    rw [hk]
    simp only [hi, ↓reduceIte]
  have hk_high : ∀ i, J ≤ i → k i =
      Cκ / ((carrierTwoLoopStep F)^[i] x * Real.sqrt ((carrierTwoLoopStep F)^[i] x)) :=
    fun i hi ↦ by
      rw [hk]
      simp only [Nat.not_lt.mpr hi, ↓reduceIte]
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by
    rcases Nat.lt_or_ge i J with hi | hi
    · rw [ha_low i hi]
      exact hρ₀_pos i hi
    · rw [ha_high i hi]
      exact one_pos
  have ha_le : ∀ i, a i ≤ 1 := fun i ↦ by
    rcases Nat.lt_or_ge i J with hi | hi
    · rw [ha_low i hi]
      exact hρ₀_le i hi
    · exact (ha_high i hi).le
  have he0 : ∀ i, 0 ≤ e i := fun i ↦ by
    rcases Nat.lt_or_ge i J with hi | hi
    · exact (he_low i hi).ge
    · rw [he_high i hi]
      exact div_nonneg hCη (hypos i).le
  have he1 : ∀ i, e i ≤ 1 / 2 := fun i ↦ by
    rcases Nat.lt_or_ge i J with hi | hi
    · rw [he_low i hi]
      norm_num
    · rw [he_high i hi]
      exact (div_le_div_of_nonneg_left hCη (hypos J) (hdenJ i hi)).trans hsmall
  have he_le : ∀ i, e i ≤
      Cη / ((carrierTwoLoopStep F)^[i] x * Real.sqrt ((carrierTwoLoopStep F)^[i] x)) :=
    fun i ↦ by
      rcases Nat.lt_or_ge i J with hi | hi
      · rw [he_low i hi]
        exact div_nonneg hCη (hypos i).le
      · exact (he_high i hi).le
  have hb1 : ∀ i, 1 ≤ b i := fun i ↦ by
    rcases Nat.lt_or_ge i J with hi | hi
    · rw [hb_low i hi]
      exact hK₀ i hi
    · exact (hb_high i hi).ge
  have hk0 : ∀ i, 0 ≤ k i := fun i ↦ by
    rcases Nat.lt_or_ge i J with hi | hi
    · exact (hk_low i hi).ge
    · rw [hk_high i hi]
      exact div_nonneg hCκ (hypos i).le
  have hk_le : ∀ i, k i ≤
      Cκ / ((carrierTwoLoopStep F)^[i] x * Real.sqrt ((carrierTwoLoopStep F)^[i] x)) :=
    fun i ↦ by
      rcases Nat.lt_or_ge i J with hi | hi
      · rw [hk_low i hi]
        exact div_nonneg hCκ (hypos i).le
      · exact (hk_high i hi).le
  have heS : ∀ n : ℕ, ∑ i ∈ Finset.range n, e i ≤
      Cη * (1 / (x * Real.sqrt x) +
        2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x)) := fun n ↦
    (Finset.sum_le_sum fun i _ ↦ he_le i).trans
      (sum_range_invThreeHalves_along_twoLoopOrbit_le F hx hCη n)
  have hkS : ∀ n : ℕ, ∑ i ∈ Finset.range n, k i ≤
      Cκ * (1 / (x * Real.sqrt x) +
        2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x)) := fun n ↦
    (Finset.sum_le_sum fun i _ ↦ hk_le i).trans
      (sum_range_invThreeHalves_along_twoLoopOrbit_le F hx hCκ n)
  have hρ_pos : ∀ j, 0 < a j * (1 - e j) := fun j ↦
    mul_pos (ha_pos j) (by linarith [he1 j])
  have hρ_le : ∀ j, a j * (1 - e j) ≤ 1 := fun j ↦ by
    have h1 : a j * (1 - e j) ≤ 1 * (1 - e j) :=
      mul_le_mul_of_nonneg_right (ha_le j) (by linarith [he1 j])
    linarith [he0 j]
  have hK : ∀ j, 1 ≤ b j * Real.exp (k j) := fun j ↦
    one_le_mul_of_one_le_of_one_le (hb1 j) (Real.one_le_exp (hk0 j))
  have hθ_le : ∀ n : ℕ, (∏ i ∈ Finset.range J, a i) *
      Real.exp (-(2 * (Cη * (1 / (x * Real.sqrt x) +
        2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x))))) ≤
      ∏ i ∈ Finset.range n, (a i * (1 - e i)) := fun n ↦ by
    have hexp : Real.exp (-(2 * (Cη * (1 / (x * Real.sqrt x) +
        2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x))))) ≤
        ∏ i ∈ Finset.range n, (1 - e i) :=
      le_trans (Real.exp_le_exp.mpr (by linarith [heS n]))
        (exp_neg_two_sum_le_prod_one_sub he0 he1 n)
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul (prod_range_ge_of_eventually_one ha_pos ha_le ha_high n) hexp
      (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ (ha_pos i).le)
  have hP : ∀ n : ℕ, ∏ i ∈ Finset.range n, (b i * Real.exp (k i)) ≤
      (∏ i ∈ Finset.range J, b i) *
        Real.exp (Cκ * (1 / (x * Real.sqrt x) +
          2 / (faithfulOneLoopSlope F * Real.log 2 * Real.sqrt x))) := fun n ↦ by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    exact mul_le_mul (prod_range_le_of_eventually_one hb1 hb_high n)
      (Real.exp_le_exp.mpr (hkS n)) (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hb1 i))
  have hstep : ∀ r j : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          b j * Real.exp (k j) *
            (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
              (2 ^ j * (2 ^ r * M₀))) ^ (a j * (1 - e j)) := by
    intro r j hcold
    rcases Nat.lt_or_ge j J with hj | hj
    · rw [hb_low j hj, hk_low j hj, ha_low j hj, he_low j hj, Real.exp_zero, mul_one,
        sub_zero, mul_one]
      exact hlow r j hj hcold
    · rw [hb_high j hj, hk_high j hj, ha_high j hj, he_high j hj, one_mul, one_mul]
      exact hhigh r j hj hcold
  exact coldSequence_of_powerTolerantStep F hx hM₀ h0 (ρ := fun j ↦ a j * (1 - e j))
    (K := fun j ↦ b j * Real.exp (k j))
    (mul_pos (Finset.prod_pos fun i _ ↦ ha_pos i) (Real.exp_pos _))
    hρ_pos hρ_le hK hθ_le hP hstep

end

end Aperanton.ColdSequenceFromAnyPowersAtFinitelyManyRungsAndLossesOfPowerThreeHalvesAfter4D
