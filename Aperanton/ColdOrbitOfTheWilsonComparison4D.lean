/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
import Aperanton.SignedTwoLoop
import Aperanton.SignedWindow

/-!
# A step that loses a bounded total power gives a cold orbit, and the cold orbit of the
# comparison of a faithful carrier

Namespace `Aperanton.ColdOrbitOfTheWilsonComparison4D`. The module imports
`ColdBoxesAlongTheOrbitAtEverySize4D` and reads its statements at the comparison
`swapDefect4D G F.wilsonPlaq` of a faithful carrier `F`, with `c₁ = faithfulOneLoopSlope F`.
In the first section `A` is any function of a real number (a coupling) and a natural number
(a side); in the second, `a` is any function of a coupling (a spacing).

## What it proves
* `seq_le_of_powerTolerantStep`. Let `a j ≥ 0` with `a 0 ≤ 1`, let `0 < ρ j ≤ 1` and `K j ≥ 1`,
  let `θ > 0` be at most every product `ρ 0 ⋯ ρ (n - 1)` and `P` at least every product
  `K 0 ⋯ K (n - 1)`, and let `P * (a 0) ^ θ ≤ 1 / 80`. If `a j ≤ 1 / 80` gives
  `a (j + 1) ≤ K j * (a j) ^ (ρ j)` at every `j`, then `a j ≤ 1 / 80` at every `j`.
* `iterated_doubling_le`. If `A ≥ 0`, `A β (2 N) ≤ 40 (A β N)²` where `A β N ≤ 1 / 60`, and
  `A x M₀ ≤ 1 / 80`, then `A x (2 ^ r * M₀) ≤ (1 / 40) (1 / 2) ^ (2 ^ r)` for every `r`.
* `existsColdOrbit_of_powerTolerantStep`. With the same `A`, the same `ρ`, `K`, `θ`, `P`, and a
  box cold at the seed, `A x M₀ ≤ 1 / 80`: if on every base side `2 ^ r * M₀` and at every rung
  `j` a reading at most `1 / 80` gives
  `orbitReading A c₁ (2 ^ r * M₀) x (j + 1) ≤ K j * (orbitReading A c₁ (2 ^ r * M₀) x j) ^ (ρ j)`,
  then some `r` has `ColdAlongTheOrbit A c₁ (2 ^ r * M₀) x`.
* `modelDefect`, `modelDefect_le_iff`, `modelDefect_double`, `modelDefect_powerStep`,
  `existsColdOrbit_modelDefect`. `modelDefect a β N = (1 / 80) exp (1 - N * a β)`; the model of
  root 1366 is `modelDefect (twoLoopSpacing c₁)`. A box of the model is cold exactly when
  `1 ≤ N * a β`; `modelDefect a β (2 N) ≤ 40 (modelDefect a β N)²`; if `ρ ≤ 1` and
  `ρ (N * a y) ≤ (2 N) * a y'`, then `modelDefect a y' (2 N) ≤ (modelDefect a y N) ^ ρ`. If
  `1 ≤ M₀ * a x`, `0 < ρ j ≤ 1` with every product of the `ρ j` at least `θ > 0`, and along
  the orbit of `x` twice the spacing of the next coupling is at least `ρ j` times the spacing of
  the `j`-th coupling, then some `r` has `ColdAlongTheOrbit (modelDefect a) c₁ (2 ^ r * M₀) x`.
* `faithfulOneLoopSlope_pos`, `twoLoopStep_eq_carrierTwoLoopStep`, `twoLoopOrbit_eq_iterate`,
  `coldAlongTheOrbit_iff`. The slope `c₁` is positive; `twoLoopStep c₁` is the step
  `carrierTwoLoopStep F` of the carrier, and `twoLoopOrbit c₁ x j` its `j`-th iterate from `x`;
  `ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) c₁ M x` holds exactly when the box of the side
  `dyadicConfBase M k = 2 ^ k * M` is cold at the `k`-th coupling of the orbit, for every `k`.
* `coldSequence_of_coldAlongTheOrbit`, `unboundedCold_of_coldAlongTheOrbit_of_comparison`. For
  `M ≥ 1` and `x > 0`, a cold orbit of the comparison gives
  `ColdSequenceWithSummableTwoLoopSteps F M`, and it gives
  `UnboundedCold (swapDefect4D G F.wilsonPlaq)`.
* `comparison_double_le_sixtyeight`, `doubly_exp_coldness_of_comparison`. Where the box is cold,
  the box of the doubled side reads at most `68` times the square; and if the orbit from `x` is
  cold on the base side `M`, then at every rung `j` and for every `r`, the comparison
  `swapDefect4D G F.wilsonPlaq (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M)` is at most
  `(1 / 68) (17 / 20) ^ (2 ^ r)`.
* `no_cold_orbit_of_terminal_hot`. If `1 / 80 < swapDefect4D G F.wilsonPlaq β N` for every
  `β ≥ β_c` and every `N ≥ 1`, then no `x > 0` and no `M ≥ 1` have a cold orbit.
* `coldSequence_of_powerTolerantStep`. Let `x > 0` and `M₀ ≥ 1` with the box of the side `M₀`
  cold at `x`, and `ρ`, `K`, `θ`, `P` as above. If on every base side `2 ^ r * M₀` and at every
  rung `j`, a cold box of the side `2 ^ j * (2 ^ r * M₀)` at the `j`-th coupling of the orbit
  gives, at the `(j + 1)`-th coupling and the doubled side, a comparison at most `K j` times the
  `ρ j`-th power of the comparison before, then some `r` has a cold orbit on the base side
  `2 ^ r * M₀` and `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)`.
* `exp_neg_two_mul_le_one_sub`, `exp_neg_two_sum_le_prod_one_sub`,
  `coldSequence_of_summableScalingViolation`. For `0 ≤ η ≤ 1 / 2`, `exp (-2 η) ≤ 1 - η`, and
  every product of numbers `1 - η i` with `0 ≤ η i ≤ 1 / 2` is at least `exp (-2 ∑ η i)`. Let
  `x > 0` and `M₀ ≥ 1` with the box of the side `M₀` cold at `x`, let `0 ≤ η j ≤ 1 / 2` and
  `κ j ≥ 0`, with every partial sum of the `η j` at most `S` and every partial sum of the `κ j`
  at most `S'`. If on every base side `2 ^ r * M₀` and at every rung `j` a cold box at the
  `j`-th coupling of the orbit gives, at the next coupling and the doubled side, a comparison
  at most `exp (κ j)` times the `(1 - η j)`-th power of the comparison before, then some `r`
  has a cold orbit on the base side `2 ^ r * M₀` and
  `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)`.
* `twoLoopOrbit_le_linear`, `capacity_le`, `window_side_le`, `window_rungs_finite`. For `c₁ > 0`
  and `x > 0`, `twoLoopOrbit c₁ x j ≤ x + j (c₁ log 2 + (51 / 121) c₁² log 2 / x)`. The capacity
  of root 1361, `capacity F y = y / (81920 c₁ perSite d y)`, is at most `y / (7864320 c₁)` for
  `y ≥ 0`, so a side `n` with `n⁴ ≤ capacity F y` has `n⁴ ≤ y / (7864320 c₁)`. And along the
  orbit of a seed `x > 0` on a base side `M ≥ 1`, the set of the rungs `j` with
  `(2 ^ j * M)⁴ ≤ capacity F (twoLoopOrbit c₁ x j)` is finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D

namespace Aperanton.ColdOrbitOfTheWilsonComparison4D

noncomputable section

/-! ## Section 1. A step that loses a bounded total power -/

section PowerTolerantStep

/-- A sequence of nonnegative numbers that starts small enough, and that loses at each rung at
    most the power `ρ j` and the factor `K j`, stays at or below `1 / 80`: the products of the
    `ρ j` are at least `θ > 0` and the products of the `K j` at most `P`. -/
theorem seq_le_of_powerTolerantStep {a ρ K : ℕ → ℝ} {θ P : ℝ} (hθ : 0 < θ)
    (ha_nn : ∀ j, 0 ≤ a j) (ha0 : a 0 ≤ 1)
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1) (hK : ∀ j, 1 ≤ K j)
    (hθ_le : ∀ n, θ ≤ ∏ i ∈ Finset.range n, ρ i)
    (hP : ∀ n, ∏ i ∈ Finset.range n, K i ≤ P)
    (hstart : P * (a 0) ^ θ ≤ 1 / 80)
    (hstep : ∀ j, a j ≤ 1 / 80 → a (j + 1) ≤ K j * (a j) ^ (ρ j)) :
    ∀ j, a j ≤ 1 / 80 := by
  have hKprod : ∀ n : ℕ, 1 ≤ ∏ i ∈ Finset.range n, K i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (hK n)
  have hP0 : 0 ≤ P := le_trans zero_le_one ((hKprod 0).trans (hP 0))
  have hcold_of : ∀ j : ℕ,
      a j ≤ (∏ i ∈ Finset.range j, K i) * (a 0) ^ (∏ i ∈ Finset.range j, ρ i) →
        a j ≤ 1 / 80 := by
    intro j hj
    have h1 : (a 0) ^ (∏ i ∈ Finset.range j, ρ i) ≤ (a 0) ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge' (ha_nn 0) ha0 hθ.le (hθ_le j)
    have h2 : 0 ≤ (a 0) ^ (∏ i ∈ Finset.range j, ρ i) := Real.rpow_nonneg (ha_nn 0) _
    calc a j ≤ (∏ i ∈ Finset.range j, K i) * (a 0) ^ (∏ i ∈ Finset.range j, ρ i) := hj
      _ ≤ P * (a 0) ^ θ := mul_le_mul (hP j) h1 h2 hP0
      _ ≤ 1 / 80 := hstart
  have hclaim : ∀ j : ℕ,
      a j ≤ (∏ i ∈ Finset.range j, K i) * (a 0) ^ (∏ i ∈ Finset.range j, ρ i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hKj1 : 1 ≤ ∏ i ∈ Finset.range j, K i := hKprod j
      have hKj0 : 0 ≤ ∏ i ∈ Finset.range j, K i := le_trans zero_le_one hKj1
      have hpow0 : 0 ≤ (a 0) ^ (∏ i ∈ Finset.range j, ρ i) := Real.rpow_nonneg (ha_nn 0) _
      have hpow1 : 0 ≤ (a 0) ^ ((∏ i ∈ Finset.range j, ρ i) * ρ j) :=
        Real.rpow_nonneg (ha_nn 0) _
      have hKj : 0 ≤ K j := le_trans zero_le_one (hK j)
      have h1 : a (j + 1) ≤ K j * (a j) ^ (ρ j) := hstep j (hcold_of j ih)
      have h2 : (a j) ^ (ρ j) ≤
          ((∏ i ∈ Finset.range j, K i) * (a 0) ^ (∏ i ∈ Finset.range j, ρ i)) ^ (ρ j) :=
        Real.rpow_le_rpow (ha_nn j) ih (hρ_pos j).le
      have h3 : ((∏ i ∈ Finset.range j, K i) * (a 0) ^ (∏ i ∈ Finset.range j, ρ i)) ^ (ρ j) =
          (∏ i ∈ Finset.range j, K i) ^ (ρ j) *
            (a 0) ^ ((∏ i ∈ Finset.range j, ρ i) * ρ j) := by
        rw [Real.mul_rpow hKj0 hpow0, ← Real.rpow_mul (ha_nn 0)]
      have h4 : (∏ i ∈ Finset.range j, K i) ^ (ρ j) ≤ ∏ i ∈ Finset.range j, K i := by
        calc (∏ i ∈ Finset.range j, K i) ^ (ρ j)
            ≤ (∏ i ∈ Finset.range j, K i) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hKj1 (hρ_le j)
          _ = ∏ i ∈ Finset.range j, K i := Real.rpow_one _
      have h5 : (a j) ^ (ρ j) ≤
          (∏ i ∈ Finset.range j, K i) * (a 0) ^ ((∏ i ∈ Finset.range j, ρ i) * ρ j) := by
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right h4 hpow1)
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc a (j + 1) ≤ K j * (a j) ^ (ρ j) := h1
        _ ≤ K j * ((∏ i ∈ Finset.range j, K i) *
              (a 0) ^ ((∏ i ∈ Finset.range j, ρ i) * ρ j)) :=
            mul_le_mul_of_nonneg_left h5 hKj
        _ = (∏ i ∈ Finset.range j, K i) * K j *
              (a 0) ^ ((∏ i ∈ Finset.range j, ρ i) * ρ j) := by ring
  exact fun j ↦ hcold_of j (hclaim j)

/-- The doubling at one coupling, iterated from a cold box: the box of the side `2 ^ r * M₀`
    reads at most `(1 / 40) (1 / 2) ^ (2 ^ r)`. -/
theorem iterated_doubling_le {A : ℝ → ℕ → ℝ} (hA_nn : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N)
    (hA_doub40 : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 60 → A β (2 * N) ≤ 40 * (A β N) ^ 2)
    {x : ℝ} {M₀ : ℕ} (h0 : A x M₀ ≤ 1 / 80) (r : ℕ) :
    A x (2 ^ r * M₀) ≤ (1 / 40 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ r) := by
  induction r with
  | zero =>
    have h : A x (2 ^ 0 * M₀) = A x M₀ := by rw [pow_zero, one_mul]
    have h2 : (1 / 40 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ 0) = 1 / 80 := by norm_num
    rw [h, h2]
    exact h0
  | succ r ih =>
    have hle1 : (1 / 2 : ℝ) ^ (2 ^ r) ≤ 1 / 2 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) h1
    have hcold : A x (2 ^ r * M₀) ≤ 1 / 60 := by linarith
    have hd := hA_doub40 x (2 ^ r * M₀) hcold
    have hpow : 2 ^ (r + 1) * M₀ = 2 * (2 ^ r * M₀) := by ring
    rw [hpow]
    have hsq := pow_le_pow_left₀ (hA_nn x (2 ^ r * M₀)) ih 2
    calc A x (2 * (2 ^ r * M₀)) ≤ 40 * (A x (2 ^ r * M₀)) ^ 2 := hd
      _ ≤ 40 * ((1 / 40 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ r)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (1 / 40 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ (r + 1)) := by
          rw [mul_pow, ← pow_mul, pow_succ]; ring

/-- **A step that loses a bounded total power gives a cold orbit.** Let `A ≥ 0` double as
    `A β (2 N) ≤ 40 (A β N)²` where `A β N ≤ 1 / 60`, and let the box of the side `M₀` be cold
    at the seed `x`. Let `0 < ρ j ≤ 1` and `K j ≥ 1`, with every product of the `ρ j` at least
    `θ > 0` and every product of the `K j` at most `P`. If on every base side `2 ^ r * M₀` and
    at every rung `j` a reading at most `1 / 80` gives a next reading at most `K j` times its
    `ρ j`-th power, then the orbit from `x` is cold on some base side `2 ^ r * M₀`. -/
theorem existsColdOrbit_of_powerTolerantStep {A : ℝ → ℕ → ℝ}
    (hA_nn : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N)
    (hA_doub40 : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 60 → A β (2 * N) ≤ 40 * (A β N) ^ 2)
    {c₁ x : ℝ} {M₀ : ℕ} (h0 : A x M₀ ≤ 1 / 80)
    {ρ K : ℕ → ℝ} {θ P : ℝ} (hθ : 0 < θ)
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1) (hK : ∀ j, 1 ≤ K j)
    (hθ_le : ∀ n, θ ≤ ∏ i ∈ Finset.range n, ρ i)
    (hP : ∀ n, ∏ i ∈ Finset.range n, K i ≤ P)
    (hstep : ∀ r j : ℕ, orbitReading A c₁ (2 ^ r * M₀) x j ≤ 1 / 80 →
      orbitReading A c₁ (2 ^ r * M₀) x (j + 1) ≤
        K j * (orbitReading A c₁ (2 ^ r * M₀) x j) ^ (ρ j)) :
    ∃ r : ℕ, ColdAlongTheOrbit A c₁ (2 ^ r * M₀) x := by
  have hP1 : 1 ≤ P := by simpa using hP 0
  have hPpos : 0 < P := lt_of_lt_of_le one_pos hP1
  have hbase_pos : 0 < 1 / (80 * P) := by positivity
  have hε_pos : 0 < (1 / (80 * P)) ^ (1 / θ) := Real.rpow_pos_of_pos hbase_pos _
  have hεθ : ((1 / (80 * P)) ^ (1 / θ)) ^ θ = 1 / (80 * P) := by
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
  have hlim : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ r)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds hε_pos)).exists
  have hr' : (1 / 2 : ℝ) ^ (2 ^ r) < (1 / (80 * P)) ^ (1 / θ) := hr
  refine ⟨r, ?_⟩
  have hdoub := iterated_doubling_le hA_nn hA_doub40 h0 r
  have ht_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ r) := by positivity
  have ht_le : (1 / 2 : ℝ) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha0 : orbitReading A c₁ (2 ^ r * M₀) x 0 = A x (2 ^ r * M₀) := by
    unfold orbitReading
    rw [twoLoopOrbit_zero, pow_zero, one_mul]
  have ha0_le : orbitReading A c₁ (2 ^ r * M₀) x 0 ≤ (1 / (80 * P)) ^ (1 / θ) := by
    rw [ha0]; linarith
  have ha0_one : orbitReading A c₁ (2 ^ r * M₀) x 0 ≤ 1 := by
    rw [ha0]; linarith
  have ha0_nn : 0 ≤ orbitReading A c₁ (2 ^ r * M₀) x 0 := by
    rw [ha0]; exact hA_nn _ _
  have hstart : P * (orbitReading A c₁ (2 ^ r * M₀) x 0) ^ θ ≤ 1 / 80 := by
    have h1 : (orbitReading A c₁ (2 ^ r * M₀) x 0) ^ θ ≤ ((1 / (80 * P)) ^ (1 / θ)) ^ θ :=
      Real.rpow_le_rpow ha0_nn ha0_le hθ.le
    rw [hεθ] at h1
    have hP0 : P ≠ 0 := hPpos.ne'
    calc P * (orbitReading A c₁ (2 ^ r * M₀) x 0) ^ θ ≤ P * (1 / (80 * P)) :=
          mul_le_mul_of_nonneg_left h1 hPpos.le
      _ = 1 / 80 := by field_simp
  have hnn : ∀ j, 0 ≤ orbitReading A c₁ (2 ^ r * M₀) x j := fun j ↦ hA_nn _ _
  exact seq_le_of_powerTolerantStep (a := fun j ↦ orbitReading A c₁ (2 ^ r * M₀) x j) hθ
    hnn ha0_one hρ_pos hρ_le hK hθ_le hP hstart (hstep r)

end PowerTolerantStep

/-! ## Section 2. The model of a spacing -/

section Model

/-- The model comparison of a spacing `a`: `(1 / 80) * exp (1 - N * a β)`, a function of the
    side times the spacing. -/
def modelDefect (a : ℝ → ℝ) (β : ℝ) (N : ℕ) : ℝ :=
  (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * a β)

/-- The model of root 1366 is the model of the two-loop spacing. -/
theorem asympFreeModelDefect_eq_modelDefect (c₁ : ℝ) :
    asympFreeModelDefect c₁ =
      modelDefect (Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D.twoLoopSpacing c₁) := rfl

/-- The model is nonnegative. -/
theorem modelDefect_nonneg (a : ℝ → ℝ) (β : ℝ) (N : ℕ) : 0 ≤ modelDefect a β N := by
  unfold modelDefect
  positivity

/-- A box of the model is cold exactly when its side times the spacing is at least `1`. -/
theorem modelDefect_le_iff (a : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    modelDefect a β N ≤ 1 / 80 ↔ 1 ≤ (N : ℝ) * a β := by
  unfold modelDefect
  constructor
  · intro h
    have h1 : Real.exp (1 - (N : ℝ) * a β) ≤ 1 := by linarith
    have h2 := Real.exp_le_one_iff.mp h1
    linarith
  · intro h
    have h1 : Real.exp (1 - (N : ℝ) * a β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

/-- `exp (-1) ≤ 1 / 2` and `1 / 80 ≤ exp (-1)`. -/
theorem exp_neg_one_bounds : Real.exp (-1) ≤ 1 / 2 ∧ (1 / 80 : ℝ) ≤ Real.exp (-1) := by
  have hone : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h80 : Real.exp 1 ≤ 80 := by linarith [Real.exp_one_lt_d9]
  have h3 : 2 * Real.exp (-1) ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right h2 hpos
  have h4 : Real.exp 1 * Real.exp (-1) ≤ 80 * Real.exp (-1) :=
    mul_le_mul_of_nonneg_right h80 hpos
  constructor <;> linarith

/-- The model doubles with the constant `40`: `A (2 N) = (80 / e) (A N)²`. -/
theorem modelDefect_double (a : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    modelDefect a β (2 * N) ≤ 40 * (modelDefect a β N) ^ 2 := by
  unfold modelDefect
  have hE : Real.exp (1 - ((2 * N : ℕ) : ℝ) * a β) =
      Real.exp (-1) * (Real.exp (1 - (N : ℝ) * a β)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hE2 : 0 ≤ (Real.exp (1 - (N : ℝ) * a β)) ^ 2 := sq_nonneg _
  have h4 : Real.exp (-1) * (Real.exp (1 - (N : ℝ) * a β)) ^ 2 ≤
      (1 / 2) * (Real.exp (1 - (N : ℝ) * a β)) ^ 2 :=
    mul_le_mul_of_nonneg_right exp_neg_one_bounds.1 hE2
  have h5 : 40 * ((1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * a β)) ^ 2 =
      (1 / 160) * (Real.exp (1 - (N : ℝ) * a β)) ^ 2 := by ring
  rw [hE, h5]
  linarith

/-- The power step of the model: if the doubled side times the new spacing is at least `ρ`
    times the side times the old spacing, with `ρ ≤ 1`, the new comparison is at most the
    `ρ`-th power of the old one. -/
theorem modelDefect_powerStep (a : ℝ → ℝ) {y y' : ℝ} {N : ℕ} {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (h : ρ * ((N : ℝ) * a y) ≤ ((2 * N : ℕ) : ℝ) * a y') :
    modelDefect a y' (2 * N) ≤ 1 * (modelDefect a y N) ^ ρ := by
  unfold modelDefect
  have hS : 1 - ((2 * N : ℕ) : ℝ) * a y' ≤ 1 - ρ * ((N : ℝ) * a y) := by linarith
  have ht : 0 ≤ 1 - ρ := by linarith
  have hsum : ρ + (1 - ρ) = 1 := by ring
  have h80pos : (0 : ℝ) < 1 / 80 := by norm_num
  have hpow : (1 / 80 : ℝ) ^ (1 - ρ) ≤ Real.exp (-(1 - ρ)) := by
    calc (1 / 80 : ℝ) ^ (1 - ρ) ≤ (Real.exp (-1)) ^ (1 - ρ) :=
          Real.rpow_le_rpow h80pos.le exp_neg_one_bounds.2 ht
      _ = Real.exp (-(1 - ρ)) := by
          rw [← Real.exp_mul]; congr 1; ring
  have hsplit : (1 / 80 : ℝ) = (1 / 80 : ℝ) ^ ρ * (1 / 80 : ℝ) ^ (1 - ρ) := by
    rw [← Real.rpow_add h80pos, hsum, Real.rpow_one]
  calc (1 / 80 : ℝ) * Real.exp (1 - ((2 * N : ℕ) : ℝ) * a y')
      ≤ (1 / 80 : ℝ) * Real.exp (1 - ρ * ((N : ℝ) * a y)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS) h80pos.le
    _ = (1 / 80 : ℝ) ^ ρ *
          ((1 / 80 : ℝ) ^ (1 - ρ) * Real.exp (1 - ρ * ((N : ℝ) * a y))) := by
        rw [← mul_assoc ((1 / 80 : ℝ) ^ ρ) ((1 / 80 : ℝ) ^ (1 - ρ)), ← hsplit]
    _ ≤ (1 / 80 : ℝ) ^ ρ *
          (Real.exp (-(1 - ρ)) * Real.exp (1 - ρ * ((N : ℝ) * a y))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
          (Real.rpow_nonneg h80pos.le _)
    _ = (1 / 80 : ℝ) ^ ρ * Real.exp ((1 - (N : ℝ) * a y) * ρ) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = 1 * ((1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * a y)) ^ ρ := by
        rw [one_mul, Real.mul_rpow h80pos.le (Real.exp_pos _).le, ← Real.exp_mul]

/-- **A model with a cold orbit for every spacing that loses a bounded total power.** Let the
    box of the side `M₀` be cold at `x` in the model of a spacing `a`, and let `0 < ρ j ≤ 1`
    with every product of the `ρ j` at least `θ > 0`. If along the orbit of `x` twice the
    spacing of the next coupling is at least `ρ j` times the spacing of the `j`-th coupling,
    the orbit is cold on some base side `2 ^ r * M₀`. -/
theorem existsColdOrbit_modelDefect {a : ℝ → ℝ} {c₁ x : ℝ} {M₀ : ℕ}
    (h0 : 1 ≤ (M₀ : ℝ) * a x)
    {ρ : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ) (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1)
    (hθ_le : ∀ n, θ ≤ ∏ i ∈ Finset.range n, ρ i)
    (hratio : ∀ j, ρ j * a (twoLoopOrbit c₁ x j) ≤ 2 * a (twoLoopOrbit c₁ x (j + 1))) :
    ∃ r : ℕ, ColdAlongTheOrbit (modelDefect a) c₁ (2 ^ r * M₀) x := by
  have hcold0 : modelDefect a x M₀ ≤ 1 / 80 := (modelDefect_le_iff a x M₀).mpr h0
  refine existsColdOrbit_of_powerTolerantStep (modelDefect_nonneg a)
    (fun β N _ ↦ modelDefect_double a β N) hcold0 (K := fun _ ↦ 1) (P := 1) hθ hρ_pos hρ_le
    (fun _ ↦ le_rfl) hθ_le (fun n ↦ by simp) (fun r j _ ↦ ?_)
  unfold orbitReading
  have hN : 2 ^ (j + 1) * (2 ^ r * M₀) = 2 * (2 ^ j * (2 ^ r * M₀)) := by ring
  rw [hN]
  refine modelDefect_powerStep a (hρ_le j) ?_
  have hNnn : (0 : ℝ) ≤ ((2 ^ j * (2 ^ r * M₀) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ρ j * (((2 ^ j * (2 ^ r * M₀) : ℕ) : ℝ) * a (twoLoopOrbit c₁ x j))
      = ((2 ^ j * (2 ^ r * M₀) : ℕ) : ℝ) * (ρ j * a (twoLoopOrbit c₁ x j)) := by ring
    _ ≤ ((2 ^ j * (2 ^ r * M₀) : ℕ) : ℝ) * (2 * a (twoLoopOrbit c₁ x (j + 1))) :=
        mul_le_mul_of_nonneg_left (hratio j) hNnn
    _ = ((2 * (2 ^ j * (2 ^ r * M₀)) : ℕ) : ℝ) * a (twoLoopOrbit c₁ x (j + 1)) := by
        push_cast; ring

end Model

/-! ## Section 3. The comparison of a faithful carrier -/

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (F : FaithfulGaugeCarrier G d)

/-- The one-loop slope of a faithful carrier is positive. -/
theorem faithfulOneLoopSlope_pos : 0 < faithfulOneLoopSlope F := by
  unfold faithfulOneLoopSlope
  have := F.hc_R_pos
  positivity

/-- The step `twoLoopStep c₁` at `c₁ = faithfulOneLoopSlope F` is the step of the carrier. -/
theorem twoLoopStep_eq_carrierTwoLoopStep :
    twoLoopStep (faithfulOneLoopSlope F) = carrierTwoLoopStep F := rfl

/-- The orbit `twoLoopOrbit c₁ x` is the orbit of the step of the carrier. -/
theorem twoLoopOrbit_eq_iterate (x : ℝ) (j : ℕ) :
    twoLoopOrbit (faithfulOneLoopSlope F) x j = (carrierTwoLoopStep F)^[j] x := rfl

/-- A cold orbit of the comparison, in the words of the library: the box of the side
    `dyadicConfBase M k` is cold at the `k`-th coupling of the orbit, for every `k`. -/
theorem coldAlongTheOrbit_iff (M : ℕ) (x : ℝ) :
    ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) M x ↔
      ∀ k : ℕ, swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x)
        (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M k) ≤ 1 / 80 :=
  Iff.rfl

/-- A cold orbit of the comparison gives a cold sequence with summable two-loop steps. -/
theorem coldSequence_of_coldAlongTheOrbit {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x)
    (h : ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) M x) :
    ColdSequenceWithSummableTwoLoopSteps F M :=
  coldSequence_of_cold_orbit_of_pos F hM hx ((coldAlongTheOrbit_iff F M x).mp h)

/-- A cold orbit of the comparison gives cold boxes at unbounded couplings. -/
theorem unboundedCold_of_coldAlongTheOrbit_of_comparison {M : ℕ} (hM : 0 < M) {x : ℝ}
    (hx : 0 < x)
    (h : ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) M x) :
    Aperanton.UnboundedCold.UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  intro B
  obtain ⟨y, hy, N, hN, hA⟩ :=
    unboundedCold_of_coldAlongTheOrbit (faithfulOneLoopSlope_pos F) hx hM h B
  exact ⟨y, hy, N, hN, hA⟩

/-- The doubling of the comparison in the form `68`: where the box is cold, the box of the
    doubled side reads at most `68` times the square. -/
theorem comparison_double_le_sixtyeight (β : ℝ) (N : ℕ)
    (hc : swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D G F.wilsonPlaq β (2 * N) ≤ 68 * (swapDefect4D G F.wilsonPlaq β N) ^ 2 := by
  have h40 : swapDefect4D G F.wilsonPlaq β (2 * N) ≤
      40 * (swapDefect4D G F.wilsonPlaq β N) ^ 2 :=
    swapDefect4D_double_le_sq_of_le_one_sixtieth G F.rep β N (le_trans hc (by norm_num))
  have hsq : 0 ≤ (swapDefect4D G F.wilsonPlaq β N) ^ 2 := sq_nonneg _
  linarith

/-- Along a cold orbit of the comparison, the boxes of the larger dyadic sides at the same
    coupling read at most `(1 / 68) (17 / 20) ^ (2 ^ r)`. -/
theorem doubly_exp_coldness_of_comparison {M : ℕ} {x : ℝ}
    (h : ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) M x)
    (j r : ℕ) :
    swapDefect4D G F.wilsonPlaq (twoLoopOrbit (faithfulOneLoopSlope F) x j)
        (2 ^ (j + r) * M) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r) :=
  doubly_exp_coldness_along_orbit
    (fun β N ↦ (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg β N)
    (fun β N hc ↦ comparison_double_le_sixtyeight F β N hc) h j r

/-- If every box is above the bar at every coupling from `β_c` on, no orbit of the comparison
    is cold. -/
theorem no_cold_orbit_of_terminal_hot {β_c : ℝ}
    (hhot : ∀ β : ℝ, β_c ≤ β → ∀ N : ℕ, 1 ≤ N → 1 / 80 < swapDefect4D G F.wilsonPlaq β N)
    {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : 1 ≤ M) :
    ¬ ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) M x :=
  not_coldAlongTheOrbit_of_terminal_hot_cutoff hhot (faithfulOneLoopSlope_pos F) hx hM

/-- **A step of the comparison that loses a bounded total power gives a cold sequence.** Let
    the box of the side `M₀ ≥ 1` be cold at `x > 0`. Let `0 < ρ j ≤ 1` and `K j ≥ 1`, with
    every product of the `ρ j` at least `θ > 0` and every product of the `K j` at most `P`. If
    on every base side `2 ^ r * M₀` and at every rung `j` a cold box at the `j`-th coupling of
    the orbit gives, at the next coupling and the doubled side, a comparison at most `K j`
    times the `ρ j`-th power of the comparison before, then on some base side `2 ^ r * M₀` the
    orbit from `x` is cold, and `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)` holds. -/
theorem coldSequence_of_powerTolerantStep {x : ℝ} (hx : 0 < x) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80)
    {ρ K : ℕ → ℝ} {θ P : ℝ} (hθ : 0 < θ)
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1) (hK : ∀ j, 1 ≤ K j)
    (hθ_le : ∀ n, θ ≤ ∏ i ∈ Finset.range n, ρ i)
    (hP : ∀ n, ∏ i ∈ Finset.range n, K i ≤ P)
    (hstep : ∀ r j : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          K j * (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
            (2 ^ j * (2 ^ r * M₀))) ^ (ρ j)) :
    ∃ r : ℕ,
      ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)
          (2 ^ r * M₀) x ∧
        ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀) := by
  have hstep' : ∀ r j : ℕ,
      orbitReading (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) (2 ^ r * M₀) x j ≤
          1 / 80 →
        orbitReading (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) (2 ^ r * M₀) x
            (j + 1) ≤
          K j * (orbitReading (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)
            (2 ^ r * M₀) x j) ^ (ρ j) := fun r j hc ↦ hstep r j hc
  obtain ⟨r, hr⟩ := existsColdOrbit_of_powerTolerantStep
    (A := swapDefect4D G F.wilsonPlaq) (c₁ := faithfulOneLoopSlope F)
    (fun β N ↦ (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg β N)
    (fun β N hc ↦ swapDefect4D_double_le_sq_of_le_one_sixtieth G F.rep β N hc)
    h0 hθ hρ_pos hρ_le hK hθ_le hP hstep'
  exact ⟨r, hr, coldSequence_of_coldAlongTheOrbit F (Nat.mul_pos (pow_pos two_pos r) hM₀) hx hr⟩

/-! ### The power step in the form of summable violations of scaling -/

/-- For `0 ≤ η ≤ 1 / 2`, `exp (-2 η) ≤ 1 - η`. -/
theorem exp_neg_two_mul_le_one_sub {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    Real.exp (-(2 * η)) ≤ 1 - η := by
  have hexp : 1 + 2 * η ≤ Real.exp (2 * η) := by linarith [Real.add_one_le_exp (2 * η)]
  have hpos : 0 < Real.exp (-(2 * η)) := Real.exp_pos _
  have hone : Real.exp (-(2 * η)) * Real.exp (2 * η) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod : 1 ≤ (1 - η) * (1 + 2 * η) := by
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * η)]
  have h1η : 0 ≤ 1 - η := by linarith
  calc Real.exp (-(2 * η)) = Real.exp (-(2 * η)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(2 * η)) * ((1 - η) * Real.exp (2 * η)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        calc (1 : ℝ) ≤ (1 - η) * (1 + 2 * η) := hprod
          _ ≤ (1 - η) * Real.exp (2 * η) := mul_le_mul_of_nonneg_left hexp h1η
    _ = (1 - η) * (Real.exp (-(2 * η)) * Real.exp (2 * η)) := by ring
    _ = 1 - η := by rw [hone, mul_one]

/-- Every product of numbers `1 - η i` with `0 ≤ η i ≤ 1 / 2` is at least
    `exp (-2 ∑ η i)`. -/
theorem exp_neg_two_sum_le_prod_one_sub {η : ℕ → ℝ} (h0 : ∀ j, 0 ≤ η j)
    (h1 : ∀ j, η j ≤ 1 / 2) (n : ℕ) :
    Real.exp (-(2 * ∑ i ∈ Finset.range n, η i)) ≤ ∏ i ∈ Finset.range n, (1 - η i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsplit : -(2 * (∑ i ∈ Finset.range n, η i + η n)) =
        -(2 * ∑ i ∈ Finset.range n, η i) + -(2 * η n) := by ring
    rw [hsplit, Real.exp_add]
    exact mul_le_mul ih (exp_neg_two_mul_le_one_sub (h0 n) (h1 n)) (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ ↦ by linarith [h1 i])

/-- **A step of the comparison with summable violations of scaling gives a cold sequence.** Let
    the box of the side `M₀ ≥ 1` be cold at `x > 0`. Let `0 ≤ η j ≤ 1 / 2` and `κ j ≥ 0`, with
    every partial sum of the `η j` at most `S` and every partial sum of the `κ j` at most `S'`.
    If on every base side `2 ^ r * M₀` and at every rung `j` a cold box at the `j`-th coupling
    of the orbit gives, at the next coupling and the doubled side, a comparison at most
    `exp (κ j)` times the `(1 - η j)`-th power of the comparison before, then on some base side
    `2 ^ r * M₀` the orbit from `x` is cold, and
    `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)` holds. -/
theorem coldSequence_of_summableScalingViolation {x : ℝ} (hx : 0 < x) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80)
    {η κ : ℕ → ℝ} {S S' : ℝ} (hη0 : ∀ j, 0 ≤ η j) (hη1 : ∀ j, η j ≤ 1 / 2)
    (hκ0 : ∀ j, 0 ≤ κ j)
    (hηS : ∀ n, ∑ i ∈ Finset.range n, η i ≤ S) (hκS : ∀ n, ∑ i ∈ Finset.range n, κ i ≤ S')
    (hstep : ∀ r j : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          Real.exp (κ j) * (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
            (2 ^ j * (2 ^ r * M₀))) ^ (1 - η j)) :
    ∃ r : ℕ,
      ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)
          (2 ^ r * M₀) x ∧
        ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀) := by
  have hρ_pos : ∀ j, 0 < 1 - η j := fun j ↦ by linarith [hη1 j]
  have hρ_le : ∀ j, 1 - η j ≤ 1 := fun j ↦ by linarith [hη0 j]
  have hK : ∀ j, 1 ≤ Real.exp (κ j) := fun j ↦ Real.one_le_exp (hκ0 j)
  have hθ_le : ∀ n, Real.exp (-(2 * S)) ≤ ∏ i ∈ Finset.range n, (1 - η i) := by
    intro n
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_two_sum_le_prod_one_sub hη0 hη1 n)
    linarith [hηS n]
  have hP : ∀ n, ∏ i ∈ Finset.range n, Real.exp (κ i) ≤ Real.exp S' := by
    intro n
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hκS n)
  exact coldSequence_of_powerTolerantStep F hx hM₀ h0 (ρ := fun j ↦ 1 - η j)
    (K := fun j ↦ Real.exp (κ j)) (θ := Real.exp (-(2 * S))) (P := Real.exp S')
    (Real.exp_pos _) hρ_pos hρ_le hK hθ_le hP hstep

/-! ### The window of root 1361 along an orbit -/

/-- The orbit grows at most linearly: `twoLoopOrbit c₁ x j ≤ x + j (a + b / x)` with
    `a = c₁ log 2` and `b = (51 / 121) c₁² log 2`. -/
theorem twoLoopOrbit_le_linear {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) :
    twoLoopOrbit c₁ x j ≤
      x + (j : ℝ) * (c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hb : 0 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  induction j with
  | zero => simp [twoLoopOrbit_zero]
  | succ j ih =>
    rw [twoLoopOrbit_succ]
    unfold twoLoopStep
    have hge : x ≤ twoLoopOrbit c₁ x j := by
      have h := twoLoopOrbit_ge_linear hc₁ hx j
      have hnn : 0 ≤ (j : ℝ) * (c₁ * Real.log 2) := by positivity
      linarith
    have hdiv : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x j ≤
        (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / x := div_le_div_of_nonneg_left hb hx hge
    push_cast
    linarith

/-- The capacity of root 1361 is at most `y / (7864320 c₁)` for `y ≥ 0`: its factor
    `perSite d y` is at least `96`, and `81920 * 96 = 7864320`. -/
theorem capacity_le (y : ℝ) (hy : 0 ≤ y) :
    Aperanton.SignedWilson.capacity F y ≤ y / (7864320 * faithfulOneLoopSlope F) := by
  have hc : 0 < faithfulOneLoopSlope F := faithfulOneLoopSlope_pos F
  have hcell : 1 ≤ Aperanton.SignedWilson.cells d y := Nat.succ_pos _
  have hl : 0 ≤ Real.log (Aperanton.SignedWilson.cells d y) :=
    Real.log_nonneg (by exact_mod_cast hcell)
  have h96 : (96 : ℝ) ≤ Aperanton.SignedWilson.perSite d y := by
    unfold Aperanton.SignedWilson.perSite
    have hnn : 0 ≤ 4 * ((d * (d * 2) : ℕ) : ℝ) *
        Real.log (Aperanton.SignedWilson.cells d y) := by positivity
    linarith
  unfold Aperanton.SignedWilson.capacity
  refine div_le_div_of_nonneg_left hy (by positivity) ?_
  have h := mul_le_mul_of_nonneg_left h96
    (by positivity : (0 : ℝ) ≤ 81920 * faithfulOneLoopSlope F)
  linarith

/-- A side `n` inside the window of the coupling `y ≥ 0` has `n⁴ ≤ y / (7864320 c₁)`. -/
theorem window_side_le (y : ℝ) (hy : 0 ≤ y) (n : ℕ)
    (hn : (n : ℝ) ^ 4 ≤ Aperanton.SignedWilson.capacity F y) :
    (n : ℝ) ^ 4 ≤ y / (7864320 * faithfulOneLoopSlope F) :=
  hn.trans (capacity_le F y hy)

/-- Along the orbit of a seed `x > 0` on a base side `M ≥ 1`, only finitely many rungs `j` have
    the side `2 ^ j * M` inside the window of the `j`-th coupling: the fourth power of the side
    is at least `16 ^ j`, and the capacity grows at most linearly in `j`. -/
theorem window_rungs_finite {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : 1 ≤ M) :
    {j : ℕ | ((2 ^ j * M : ℕ) : ℝ) ^ 4 ≤
      Aperanton.SignedWilson.capacity F (twoLoopOrbit (faithfulOneLoopSlope F) x j)}.Finite := by
  have hc : 0 < faithfulOneLoopSlope F := faithfulOneLoopSlope_pos F
  have hK : 0 < 7864320 * faithfulOneLoopSlope F := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = faithfulOneLoopSlope F * Real.log 2 +
      (51 / 121 : ℝ) * faithfulOneLoopSlope F ^ 2 * Real.log 2 / x := ⟨_, rfl⟩
  have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (16 : ℝ) ^ j) atTop (nhds 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 16)
    simpa using h
  have h2 : Tendsto (fun j : ℕ ↦ (j : ℝ) / (16 : ℝ) ^ j) atTop (nhds 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 16)
    simpa using h
  have h3 : Tendsto (fun j : ℕ ↦
      x / (7864320 * faithfulOneLoopSlope F) * ((1 : ℝ) / (16 : ℝ) ^ j) +
        s / (7864320 * faithfulOneLoopSlope F) * ((j : ℝ) / (16 : ℝ) ^ j)) atTop
      (nhds (x / (7864320 * faithfulOneLoopSlope F) * 0 +
        s / (7864320 * faithfulOneLoopSlope F) * 0)) :=
    (h1.const_mul _).add (h2.const_mul _)
  rw [mul_zero, mul_zero, add_zero] at h3
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    (h3.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  refine (Set.finite_lt_nat J).subset fun j hj ↦ ?_
  change j < J
  by_contra hjJ
  have hlt := hJ j (not_lt.mp hjJ)
  have hmem : ((2 ^ j * M : ℕ) : ℝ) ^ 4 ≤
      Aperanton.SignedWilson.capacity F (twoLoopOrbit (faithfulOneLoopSlope F) x j) := hj
  have hpos := twoLoopOrbit_pos hc hx j
  have hcap := capacity_le F _ hpos.le
  have hup := twoLoopOrbit_le_linear hc hx j
  rw [← hs] at hup
  have h16 : (16 : ℝ) ^ j ≤ ((2 ^ j * M : ℕ) : ℝ) ^ 4 := by
    have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hle : (2 : ℝ) ^ j ≤ ((2 ^ j * M : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right h2j.le hM'
    calc (16 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 4 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
      _ ≤ ((2 ^ j * M : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ h2j.le hle 4
  have h16pos : (0 : ℝ) < (16 : ℝ) ^ j := by positivity
  have hchain : (16 : ℝ) ^ j ≤ (x + (j : ℝ) * s) / (7864320 * faithfulOneLoopSlope F) :=
    h16.trans (hmem.trans (hcap.trans (div_le_div_of_nonneg_right hup hK.le)))
  have heq : x / (7864320 * faithfulOneLoopSlope F) * ((1 : ℝ) / (16 : ℝ) ^ j) +
      s / (7864320 * faithfulOneLoopSlope F) * ((j : ℝ) / (16 : ℝ) ^ j) =
      ((x + (j : ℝ) * s) / (7864320 * faithfulOneLoopSlope F)) / (16 : ℝ) ^ j := by
    ring
  have hone : 1 ≤ x / (7864320 * faithfulOneLoopSlope F) * ((1 : ℝ) / (16 : ℝ) ^ j) +
      s / (7864320 * faithfulOneLoopSlope F) * ((j : ℝ) / (16 : ℝ) ^ j) := by
    rw [heq, le_div_iff₀ h16pos, one_mul]
    exact hchain
  linarith

end Comparison

end

end Aperanton.ColdOrbitOfTheWilsonComparison4D
