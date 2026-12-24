/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

/-!
# The centred form of an expansion from its near pairs and the variances of the conditional means

Namespace `Aperanton.CentredFormFromNearPairsAndConditionalMeans4D`.

WHAT IT BINDS. `cenForm μ ρ ℓ ℓ` of the module of the centred totals, at a kernel
`∑ a_i F_i(x) F_i(y)` with `a_i ≥ 0`: by `cenForm_rankOne_sum` it is `∑ a_i a_j C_ij²`, with
`C_ij = wcov μ ρ (F i) (F j) = q ∫ ρ F_i F_j - ∫ ρ F_i ∫ ρ F_j` the covariance of `F_i` and `F_j`
under the weight `ρ` in the units `q²`, `q = ∫ ρ`. For the layer of a slice the `F_i` are the
functions of an expansion of the layer and `ρ` is the weight of the slice.

WHAT IT PROVES.
* `sum_sq_le_near_add_sqrt_mul`: THE STATEMENT, for numbers. A relation `far` on the indices,
  numbers `Y i j` and `n i ≥ 0` with `C i j = Y i j` at every far pair and
  `(∑ c_j Y_ij)² ≤ n_i ∑ c_j c_k C_jk` for every `i` and every `c` (the Cauchy-Schwarz
  inequality of a vector `y_i` of the square norm `n_i` against a family with the Gram matrix
  `C`, `Y_ij` the products of `y_i` with the family). Then, with `H = ∑ t_i t_j C_ij²` and
  `t_i ≥ 0`: `H ≤ (the sum of t_i t_j C_ij² over the pairs that are not far) + √H ∑ t_i n_i`.
* `le_sq_of_le_add_sqrt_mul`: THE CLOSING STEP. From `H ≤ m + √H s`, `0 ≤ s ≤ c` and
  `m + c s ≤ c²`: `H ≤ c²`.
* `sum_sq_le_sq_of_near_le_of_means_le`: the two together, with a ceiling `m` of the near pairs
  and a ceiling `s` of `∑ t_i n_i`.
* `cenForm_rankOne_sum_eq_wcov`, `cenForm_rankOne_sum_le_near_add`,
  `cenForm_rankOne_sum_le_sq_of_near_le_of_means_le`: the same three for the centred form of the
  kernel `∑ a_i F_i(x) F_i(y)`.

THE ROW. For functions of the links of a slice under the law of the slice take `far i j` to be
"`F_i` and `F_j` have no common link" and `y_i` the mean of `F_i` over its own links with every
other link given, less its mean. A function `F_j` with no link of `F_i` is a function of the
given links, so the covariance of `F_i` and `F_j` is the covariance of `y_i` and `F_j`: the
hypothesis `hfar`, with `Y i j` that covariance and `n i` the variance of `y_i`. The hypothesis
`hCS` is the Cauchy-Schwarz inequality of the covariance. So every pair with no common link is
paid by one number for each function, the variance of its conditional mean, times `√H`; what
is left to bound pair by pair are the pairs with a common link. Of the 2560 closed walks of six
links of the slice of side four a walk has a common link with at most 474 others.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE. With a ceiling `m` of the near pairs and a
ceiling `s` of `∑ a_i n_i` the least `c` of the closing step is `(s + √(s² + 4 m)) / 2`. At the
window of the second rung of SU(2) (`0.48890 ≤ β ≤ 0.48892`, the level of the spin one half
`0.2353`) the right side of `hrest` of root 2405 allows `c² = 61/10000`, `c = 0.0781`, so
`m ≤ 0.0061 - 0.0781 s`: `m ≤ 0.0030` at `s = 0.04`, `m ≤ 0.0061` at `s = 0`. The closed walks
of six links enter `s` with `2560 · 0.2353⁶ = 0.434` times the variance of their conditional
mean. With the square of a range `0.433` at every outside field in the place of that variance
(two links at the rate `0.65`, four at the rate `0.845`) their part of `s` is `0.081`, above
`c`: the statement then gives nothing. In sampling runs the variance reads below `0.001`
(`hand_20261210b/proofplan_1219/ro/hex/READINGS.md`; readings, no bounds), their part of `s`
below `0.0005`.

THE CONTROLS. With `far` never true the statement is `H ≤ H + √H ∑ t_i n_i`. With `far` always
true, `Y = C` and `n_i = C_ii`, the hypothesis `hCS` is the Cauchy-Schwarz inequality of a
positive matrix and the statement is `√H ≤ ∑ t_i C_ii`: the Hilbert-Schmidt norm of a positive
matrix is at most its trace. In the closing step `s ≤ c` cannot be dropped: `m = 0`, `c = 0`,
`s = 1`, `H = 1` satisfy the other hypotheses.

THE FIELD IT WORKS TOWARDS. The hypothesis `hrest` of
`su2_second_rung_from_tenth_of_rest_classes_at` (root 2405): the centred form of the rest of the
layer of SU(2) over the slice of side four, at most `61/10000` of the square of the vacuum
level times `q²`. It is the second rung of the first premise `ColdSchedule F M b e` of the end
theorem (root 1594) for SU(2).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CentredFormFromNearPairsAndConditionalMeans4D

open Aperanton
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

noncomputable section

/-! ## Section 1. Finite sums of real numbers -/

/-- The Cauchy-Schwarz inequality of a finite sum with weights `w ≥ 0`. -/
theorem sum_weight_mul_sq_le {κ : Type*} (s : Finset κ) (w u v : κ → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) :
    (∑ p ∈ s, w p * (u p * v p)) ^ 2 ≤ (∑ p ∈ s, w p * u p ^ 2) * ∑ p ∈ s, w p * v p ^ 2 := by
  have h : (∑ p ∈ s, Real.sqrt (w p) * u p * (Real.sqrt (w p) * v p)) ^ 2 ≤
      (∑ p ∈ s, (Real.sqrt (w p) * u p) ^ 2) * ∑ p ∈ s, (Real.sqrt (w p) * v p) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun p ↦ Real.sqrt (w p) * u p)
      (fun p ↦ Real.sqrt (w p) * v p)
  have e1 : ∑ p ∈ s, Real.sqrt (w p) * u p * (Real.sqrt (w p) * v p) =
      ∑ p ∈ s, w p * (u p * v p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hs := Real.mul_self_sqrt (hw p hp)
      calc Real.sqrt (w p) * u p * (Real.sqrt (w p) * v p)
          = Real.sqrt (w p) * Real.sqrt (w p) * (u p * v p) := by ring
        _ = w p * (u p * v p) := by rw [hs]
  have e2 : ∀ f : κ → ℝ, ∑ p ∈ s, (Real.sqrt (w p) * f p) ^ 2 = ∑ p ∈ s, w p * f p ^ 2 :=
    fun f ↦ Finset.sum_congr rfl fun p hp ↦ by
      rw [mul_pow, Real.sq_sqrt (hw p hp)]
  rw [e1, e2 u, e2 v] at h
  exact h

/-- **The pairs that are far are paid by one number for each index.** Numbers `C i j`,
`Y i j` and `n i ≥ 0` with `C i j = Y i j` at every far pair and the Cauchy-Schwarz inequality
`(∑ c_j Y_ij)² ≤ n_i ∑ c_j c_k C_jk`: with weights `t_i ≥ 0` and `H = ∑ t_i t_j C_ij²`, `H` is
at most its sum over the pairs that are not far plus `√H ∑ t_i n_i`. -/
theorem sum_sq_le_near_add_sqrt_mul {ι : Type*} [Fintype ι] (far : ι → ι → Prop)
    [DecidableRel far] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (C Y : ι → ι → ℝ) (n : ι → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hfar : ∀ i j, far i j → C i j = Y i j)
    (hCS : ∀ (i : ι) (c : ι → ℝ),
      (∑ j, c j * Y i j) ^ 2 ≤ n i * ∑ j, ∑ k, c j * c k * C j k) :
    ∑ i, ∑ j, t i * t j * C i j ^ 2 ≤
      (∑ i, ∑ j, if far i j then 0 else t i * t j * C i j ^ 2) +
        Real.sqrt (∑ i, ∑ j, t i * t j * C i j ^ 2) * ∑ i, t i * n i := by
  set H : ℝ := ∑ i, ∑ j, t i * t j * C i j ^ 2 with hH
  have hH0 : 0 ≤ H := by
    rw [hH]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (ht i) (ht j)) (sq_nonneg _)
  have hs0 : 0 ≤ Real.sqrt H := Real.sqrt_nonneg H
  have hHsum : ∑ j, t j * ∑ k, t k * C j k ^ 2 = H := by
    rw [hH]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- the sum over all `j` of `t_j Y_ij²` is at most `n_i √H`
  have hQ : ∀ i, ∑ j, t j * Y i j ^ 2 ≤ n i * Real.sqrt H := by
    intro i
    have hQ0 : 0 ≤ ∑ j, t j * Y i j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (ht j) (sq_nonneg _)
    have hA : ∀ j, (∑ k, t k * (Y i k * C j k)) ^ 2 ≤
        (∑ k, t k * Y i k ^ 2) * ∑ k, t k * C j k ^ 2 := fun j ↦
      sum_weight_mul_sq_le Finset.univ t (Y i) (C j) fun k _ ↦ ht k
    have hR2 : (∑ j, t j * (Y i j * ∑ k, t k * (Y i k * C j k))) ^ 2 ≤
        (∑ j, t j * Y i j ^ 2) * ∑ j, t j * (∑ k, t k * (Y i k * C j k)) ^ 2 :=
      sum_weight_mul_sq_le Finset.univ t (Y i) (fun j ↦ ∑ k, t k * (Y i k * C j k))
        fun j _ ↦ ht j
    have hsumA : ∑ j, t j * (∑ k, t k * (Y i k * C j k)) ^ 2 ≤
        (∑ j, t j * Y i j ^ 2) * H := by
      have hle : ∑ j, t j * (∑ k, t k * (Y i k * C j k)) ^ 2 ≤
          ∑ j, (∑ k, t k * Y i k ^ 2) * (t j * ∑ k, t k * C j k ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by
          have h1 := mul_le_mul_of_nonneg_left (hA j) (ht j)
          refine h1.trans (le_of_eq ?_)
          ring
      refine hle.trans (le_of_eq ?_)
      rw [← Finset.mul_sum, hHsum]
    have hR : ∑ j, t j * (Y i j * ∑ k, t k * (Y i k * C j k)) ≤
        (∑ j, t j * Y i j ^ 2) * Real.sqrt H := by
      have h2 : (∑ j, t j * (Y i j * ∑ k, t k * (Y i k * C j k))) ^ 2 ≤
          ((∑ j, t j * Y i j ^ 2) * Real.sqrt H) ^ 2 := by
        refine hR2.trans ?_
        have h3 := mul_le_mul_of_nonneg_left hsumA hQ0
        refine h3.trans (le_of_eq ?_)
        rw [mul_pow, Real.sq_sqrt hH0]
        ring
      exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hQ0 hs0)).2
    have hcs : (∑ j, t j * Y i j * Y i j) ^ 2 ≤
        n i * ∑ j, ∑ k, t j * Y i j * (t k * Y i k) * C j k := hCS i fun j ↦ t j * Y i j
    have e1 : ∑ j, t j * Y i j * Y i j = ∑ j, t j * Y i j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have e2 : ∑ j, ∑ k, t j * Y i j * (t k * Y i k) * C j k =
        ∑ j, t j * (Y i j * ∑ k, t k * (Y i k * C j k)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1, e2] at hcs
    have h5 : (∑ j, t j * Y i j ^ 2) ^ 2 ≤
        n i * ((∑ j, t j * Y i j ^ 2) * Real.sqrt H) :=
      hcs.trans (mul_le_mul_of_nonneg_left hR (hn i))
    rcases hQ0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (hn i) hs0
    · refine le_of_mul_le_mul_left ?_ hpos
      calc (∑ j, t j * Y i j ^ 2) * ∑ j, t j * Y i j ^ 2
          = (∑ j, t j * Y i j ^ 2) ^ 2 := by ring
        _ ≤ n i * ((∑ j, t j * Y i j ^ 2) * Real.sqrt H) := h5
        _ = (∑ j, t j * Y i j ^ 2) * (n i * Real.sqrt H) := by ring
  -- a far pair is paid by `Y`, a pair that is not far stays
  have hterm : ∀ i j, t i * t j * C i j ^ 2 ≤
      (if far i j then 0 else t i * t j * C i j ^ 2) + t i * (t j * Y i j ^ 2) := by
    intro i j
    split_ifs with h
    · rw [hfar i j h, zero_add]
      exact le_of_eq (by ring)
    · exact le_add_of_nonneg_right (mul_nonneg (ht i) (mul_nonneg (ht j) (sq_nonneg _)))
  calc H ≤ ∑ i, ∑ j, ((if far i j then 0 else t i * t j * C i j ^ 2) +
          t i * (t j * Y i j ^ 2)) := by
        rw [hH]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i, ∑ j, if far i j then 0 else t i * t j * C i j ^ 2) +
          ∑ i, t i * ∑ j, t j * Y i j ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ i, ∑ j, if far i j then 0 else t i * t j * C i j ^ 2) +
          ∑ i, t i * (n i * Real.sqrt H) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hQ i) (ht i))
    _ = (∑ i, ∑ j, if far i j then 0 else t i * t j * C i j ^ 2) +
          Real.sqrt H * ∑ i, t i * n i := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The closing step.** From `H ≤ m + √H s`, `0 ≤ s ≤ c` and `m + c s ≤ c²`: `H ≤ c²`. -/
theorem le_sq_of_le_add_sqrt_mul {H m s c : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s) (hsc : s ≤ c)
    (h : H ≤ m + Real.sqrt H * s) (hc : m + c * s ≤ c ^ 2) : H ≤ c ^ 2 := by
  have hx0 : 0 ≤ Real.sqrt H := Real.sqrt_nonneg H
  have hxx : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH
  have hx : Real.sqrt H ≤ c := by
    by_contra hlt
    rw [not_le] at hlt
    have hp : 0 < (Real.sqrt H - c) * (Real.sqrt H + c - s) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith [hp, hxx]
  calc H = Real.sqrt H ^ 2 := hxx.symm
    _ ≤ c ^ 2 := pow_le_pow_left₀ hx0 hx 2

/-- **The sum of the squares under a ceiling of the near pairs and a ceiling of the means.** With
the hypotheses of `sum_sq_le_near_add_sqrt_mul`, a ceiling `m` of the sum over the pairs that
are not far, a ceiling `s` of `∑ t_i n_i` with `0 ≤ s ≤ c`, and `m + c s ≤ c²`:
`∑ t_i t_j C_ij² ≤ c²`. -/
theorem sum_sq_le_sq_of_near_le_of_means_le {ι : Type*} [Fintype ι] (far : ι → ι → Prop)
    [DecidableRel far] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (C Y : ι → ι → ℝ) (n : ι → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hfar : ∀ i j, far i j → C i j = Y i j)
    (hCS : ∀ (i : ι) (c : ι → ℝ),
      (∑ j, c j * Y i j) ^ 2 ≤ n i * ∑ j, ∑ k, c j * c k * C j k)
    {m s c : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c)
    (hnear : (∑ i, ∑ j, if far i j then 0 else t i * t j * C i j ^ 2) ≤ m)
    (hmean : ∑ i, t i * n i ≤ s) (hc : m + c * s ≤ c ^ 2) :
    ∑ i, ∑ j, t i * t j * C i j ^ 2 ≤ c ^ 2 := by
  have h := sum_sq_le_near_add_sqrt_mul far t ht C Y n hn hfar hCS
  have hH0 : 0 ≤ ∑ i, ∑ j, t i * t j * C i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (ht i) (ht j)) (sq_nonneg _)
  have h2 : Real.sqrt (∑ i, ∑ j, t i * t j * C i j ^ 2) * ∑ i, t i * n i ≤
      Real.sqrt (∑ i, ∑ j, t i * t j * C i j ^ 2) * s :=
    mul_le_mul_of_nonneg_left hmean (Real.sqrt_nonneg _)
  refine le_sq_of_le_add_sqrt_mul hH0 hs hsc ?_ hc
  linarith

/-! ## Section 2. The centred form of a kernel `∑ a_i F_i(x) F_i(y)` -/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The covariance of two functions under the weight `ρ` in the units `q²`, `q = ∫ ρ`:
`q ∫ ρ f g - ∫ ρ f ∫ ρ g`. -/
def wcov (ρ f g : X → ℝ) : ℝ :=
  (∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ f x * g x) - wint μ ρ f * wint μ ρ g

/-- The centred form of a kernel `∑ a_i F_i(x) F_i(y)` is `∑ a_i a_j wcov(F_i, F_j)²`. -/
theorem cenForm_rankOne_sum_eq_wcov {ρ : X → ℝ} (hρ : Continuous ρ) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) :
    cenForm μ ρ (fun x y ↦ ∑ i, a i * (F i x * F i y))
        (fun x y ↦ ∑ i, a i * (F i x * F i y)) =
      ∑ i, ∑ j, a i * a j * wcov μ ρ (F i) (F j) ^ 2 :=
  cenForm_rankOne_sum μ hρ a F hF

/-- **The centred form of an expansion from its near pairs and the conditional means.** For a
kernel `∑ a_i F_i(x) F_i(y)` with `a_i ≥ 0`, numbers `Y i j` and `n i ≥ 0` with
`wcov(F_i, F_j) = Y i j` at every far pair and the Cauchy-Schwarz inequality
`(∑ c_j Y_ij)² ≤ n_i ∑ c_j c_k wcov(F_j, F_k)`: the centred form is at most the sum of
`a_i a_j wcov(F_i, F_j)²` over the pairs that are not far plus its own square root times
`∑ a_i n_i`. -/
theorem cenForm_rankOne_sum_le_near_add {ρ : X → ℝ} (hρ : Continuous ρ) {ι : Type*}
    [Fintype ι] (far : ι → ι → Prop) [DecidableRel far] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) (Y : ι → ι → ℝ) (n : ι → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hfar : ∀ i j, far i j → wcov μ ρ (F i) (F j) = Y i j)
    (hCS : ∀ (i : ι) (c : ι → ℝ),
      (∑ j, c j * Y i j) ^ 2 ≤ n i * ∑ j, ∑ k, c j * c k * wcov μ ρ (F j) (F k)) :
    cenForm μ ρ (fun x y ↦ ∑ i, a i * (F i x * F i y))
        (fun x y ↦ ∑ i, a i * (F i x * F i y)) ≤
      (∑ i, ∑ j, if far i j then 0 else a i * a j * wcov μ ρ (F i) (F j) ^ 2) +
        Real.sqrt (cenForm μ ρ (fun x y ↦ ∑ i, a i * (F i x * F i y))
          (fun x y ↦ ∑ i, a i * (F i x * F i y))) * ∑ i, a i * n i := by
  rw [cenForm_rankOne_sum_eq_wcov μ hρ a F hF]
  exact sum_sq_le_near_add_sqrt_mul far a ha (fun i j ↦ wcov μ ρ (F i) (F j)) Y n hn hfar hCS

/-- **The centred form of an expansion under a ceiling of the near pairs and a ceiling of the
conditional means.** With the hypotheses of `cenForm_rankOne_sum_le_near_add`, a ceiling `m` of
the sum over the pairs that are not far, a ceiling `s` of `∑ a_i n_i` with `0 ≤ s ≤ c`, and
`m + c s ≤ c²`: the centred form is at most `c²`. -/
theorem cenForm_rankOne_sum_le_sq_of_near_le_of_means_le {ρ : X → ℝ} (hρ : Continuous ρ)
    {ι : Type*} [Fintype ι] (far : ι → ι → Prop) [DecidableRel far] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) (Y : ι → ι → ℝ)
    (n : ι → ℝ) (hn : ∀ i, 0 ≤ n i)
    (hfar : ∀ i j, far i j → wcov μ ρ (F i) (F j) = Y i j)
    (hCS : ∀ (i : ι) (c : ι → ℝ),
      (∑ j, c j * Y i j) ^ 2 ≤ n i * ∑ j, ∑ k, c j * c k * wcov μ ρ (F j) (F k))
    {m s c : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c)
    (hnear : (∑ i, ∑ j, if far i j then 0 else a i * a j * wcov μ ρ (F i) (F j) ^ 2) ≤ m)
    (hmean : ∑ i, a i * n i ≤ s) (hc : m + c * s ≤ c ^ 2) :
    cenForm μ ρ (fun x y ↦ ∑ i, a i * (F i x * F i y))
        (fun x y ↦ ∑ i, a i * (F i x * F i y)) ≤ c ^ 2 := by
  rw [cenForm_rankOne_sum_eq_wcov μ hρ a F hF]
  exact sum_sq_le_sq_of_near_le_of_means_le far a ha (fun i j ↦ wcov μ ρ (F i) (F j)) Y n hn
    hfar hCS hs hsc hnear hmean hc

end

end Aperanton.CentredFormFromNearPairsAndConditionalMeans4D
