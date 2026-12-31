/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneBallForgetsWhatIsBeyondItByATwistedSecondDerivative4D
/-!
# The second derivatives of a potential from its second differences

Namespace `Aperanton.TheSecondDerivativesOfAPotentialFromItsSecondDifferences4D`.

## What it binds

A real function `V` with two continuous derivatives at a point `z`, on a normed space, and on a
space of finitely many real coordinates. `hess V z i j` is the entry of the table of its second
derivatives. The second difference with the step `t` in the direction `w` is
`V (z + t w) + V (z - t w) - 2 V z`.

## What it proves

1. `tendsto_mixed_difference`, `tendsto_second_difference`: the differences over a small
   parallelogram and along a line, divided by the square of the step, go to the second derivative.
2. `le_second_derivative`, `second_derivative_le`: a bound of the second differences for all small
   steps is one of the second derivative, from below and from above.
3. `gap_of_second_differences`: A GAP FROM SECOND DIFFERENCES: the form of the second derivatives is
   at least `g` times the square of the direction.
4. `abs_hess_le`: AN ENTRY FROM THE FORM on the directions with two coordinates.
5. `hess_sum`, `hess_eq_zero_left`, `hess_eq_zero_right`: the table of a sum, and of a function that
   does not read a coordinate.
6. `rows_of_sum_le`: THE ROWS OF A SUM OF FUNCTIONS THAT READ FEW COORDINATES EACH, with the weight
   `exp (δ d)` for the distance `d`: the number of the terms that read the coordinate, times the
   number of the coordinates of a term, times the bound of an entry and `exp (δ R)`.

## The proof

The mean value theorem writes a mixed difference as a second derivative at a point of the
parallelogram, and the second derivative is continuous at the corner.

## The row

The estimates of a block step are made for triples of group elements, without any derivative. The
exchange of outsides reads the table of the second derivatives in coordinates; this module goes from
the first to the second.

## The constants at the values the hypotheses force

None is hidden: every bound passes with the factor one.

## The controls

A constant function: all sides are zero. The forged claim reads an entry off the form without the
factor of the directions: with two coordinates the form has the entry twice.

## The field it works towards

The gap and the fall of the Hessian of the potential of a ball of cells, which the exchange of
outsides at every level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`eventually_second_near`; `tendsto_mixed_difference`; `tendsto_second_difference`;
`le_second_derivative`; `second_derivative_le`; `second_derivative_eq_zero`;
`second_derivative_sum`; `second_eq_sum_hess`; `gap_of_second_differences`; `sum_sq_single`;
`sum_sq_two`; `abs_hess_le`; `hess_sum`; `hess_eq_zero_left`; `hess_eq_zero_right`;
`rows_of_sum_le`.

## The domain of the statements

Real functions with two continuous derivatives at a point, on every normed space; for the tables a
finite number of real coordinates.
-/

set_option autoImplicit false

namespace Aperanton.TheSecondDerivativesOfAPotentialFromItsSecondDifferences4D



noncomputable section

open Filter Set Topology
open Aperanton.TwistedSecondDerivative4D (hess hess_symm bilin_eq_sum exists_mixed_difference)

/-! ## 1. Differences over a small parallelogram -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → ℝ} {z : E}

/-- Near a point where a function has two continuous derivatives its second derivative in two
directions is near its value at the point. -/
theorem eventually_second_near (hV : ContDiffAt ℝ 2 V z) (a b : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 V y ∧
      dist (fderiv ℝ (fderiv ℝ V) y b a) (fderiv ℝ (fderiv ℝ V) z b a) < ε := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ V) z := hV.fderiv_right one_add_one_eq_two.le
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ V)) z :=
    (h1.fderiv_right (m := 0) (zero_add _).le).continuousAt
  have h3 : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ V) y b a) z :=
    (h2.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact (hV.eventually (by simp)).and (Metric.tendsto_nhds.mp h3 ε hε)

/-- **THE MIXED DIFFERENCE OVER A SMALL PARALLELOGRAM** with the sides `t a`, `t b` and the corner
`z + t c`, divided by `t ^ 2`, goes to the second derivative at `z`. -/
theorem tendsto_mixed_difference (hV : ContDiffAt ℝ 2 V z) (a b c : E) :
    Tendsto (fun t : ℝ ↦ (V (z + t • c + t • a + t • b) - V (z + t • c + t • a) -
      (V (z + t • c + t • b) - V (z + t • c))) / t ^ 2) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ V) z b a)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_second_near hV a b hε)
  obtain ⟨M, hM⟩ : ∃ M, M = ‖c‖ + ‖a‖ + ‖b‖ + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by
    rw [hM]
    positivity
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r / M :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr M0))
  filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
  have t0 : 0 < t := ht0
  have h3 : t * M < r := (lt_div_iff₀ M0).mp ht
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      z + t • c + s • (t • a) + u • (t • b) ∈ Metric.ball z r := by
    intro s hs u hu
    rw [mem_ball_iff_norm]
    have e3 : z + t • c + s • (t • a) + u • (t • b) - z = t • (c + s • a + u • b) := by
      rw [smul_add, smul_add, smul_comm s t, smul_comm u t]
      abel
    have h5 : ‖s • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have h6 : ‖u • b‖ ≤ ‖b‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2
    have h7 := norm_add_le (c + s • a) (u • b)
    have h8 := norm_add_le c (s • a)
    have h4 : ‖c + s • a + u • b‖ ≤ M := by
      rw [hM]
      linarith only [h5, h6, h7, h8]
    rw [e3, norm_smul, Real.norm_of_nonneg t0.le]
    exact (mul_le_mul_of_nonneg_left h4 t0.le).trans_lt h3
  obtain ⟨y, hy, e⟩ := exists_mixed_difference (V := V) (K := Metric.ball z r) (q := z + t • c)
    (A := t • a) (B := t • b) (fun y hy ↦ (h1 y hy).1) hK
  have e2 : fderiv ℝ (fderiv ℝ V) y (t • b) (t • a) = t ^ 2 * fderiv ℝ (fderiv ℝ V) y b a := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  rw [e, e2, mul_div_cancel_left₀ _ (pow_pos t0 2).ne']
  exact (h1 y hy).2

/-- **THE SECOND DIFFERENCE ALONG A LINE**, divided by the square of the step, goes to the second
derivative. -/
theorem tendsto_second_difference (hV : ContDiffAt ℝ 2 V z) (w : E) :
    Tendsto (fun t : ℝ ↦ (V (z + t • w) + V (z - t • w) - 2 * V z) / t ^ 2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ V) z w w)) := by
  refine (tendsto_mixed_difference hV w w (-w)).congr fun t ↦ ?_
  have e1 : z + t • -w + t • w = z := by
    rw [smul_neg]
    abel
  have e2 : z + t • -w = z - t • w := by rw [smul_neg, sub_eq_add_neg]
  rw [e1, e2]
  ring

/-- A lower bound of the second differences is one of the second derivative. -/
theorem le_second_derivative (hV : ContDiffAt ℝ 2 V z) {w : E} {A : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, A * t ^ 2 ≤ V (z + t • w) + V (z - t • w) - 2 * V z) :
    A ≤ fderiv ℝ (fderiv ℝ V) z w w := by
  refine ge_of_tendsto (tendsto_second_difference hV w) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht t0
  exact (le_div_iff₀ (pow_pos (mem_Ioi.mp t0) 2)).mpr ht

/-- An upper bound of the second differences is one of the second derivative. -/
theorem second_derivative_le (hV : ContDiffAt ℝ 2 V z) {w : E} {A : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, V (z + t • w) + V (z - t • w) - 2 * V z ≤ A * t ^ 2) :
    fderiv ℝ (fderiv ℝ V) z w w ≤ A := by
  refine le_of_tendsto (tendsto_second_difference hV w) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht t0
  exact (div_le_iff₀ (pow_pos (mem_Ioi.mp t0) 2)).mpr ht

/-- A function whose value does not change in the direction `b` has no second derivative with it. -/
theorem second_derivative_eq_zero (hV : ContDiffAt ℝ 2 V z) (a : E) {b : E}
    (h : ∀ y (t : ℝ), V (y + t • b) = V y) : fderiv ℝ (fderiv ℝ V) z b a = 0 := by
  have h1 := tendsto_mixed_difference hV a b 0
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) = (V (z + t • (0 : E) + t • a + t • b) -
      V (z + t • (0 : E) + t • a) - (V (z + t • (0 : E) + t • b) - V (z + t • (0 : E)))) /
        t ^ 2 := Eventually.of_forall fun t ↦ by
    rw [h, h, sub_self, sub_self, sub_self, zero_div]
  exact tendsto_nhds_unique h1 (Tendsto.congr' h2 tendsto_const_nhds)

/-- The second derivative of a finite sum. -/
theorem second_derivative_sum {A : Type*} (s : Finset A) {F : A → E → ℝ}
    (hF : ∀ a ∈ s, ContDiffAt ℝ 2 (F a) z) (a b : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ ∑ i ∈ s, F i y) z b a =
      ∑ i ∈ s, fderiv ℝ (fderiv ℝ (F i)) z b a := by
  have h0 : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, F i y) z := ContDiffAt.sum hF
  have h1 := tendsto_mixed_difference h0 a b 0
  have h2 := tendsto_finsetSum s fun i hi ↦ tendsto_mixed_difference (hF i hi) a b 0
  refine tendsto_nhds_unique h1 (h2.congr fun t ↦ ?_)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]

end General

/-! ## 2. The table of the second derivatives in the coordinates -/

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : (ι → ℝ) → ℝ} {z : ι → ℝ}

theorem second_eq_sum_hess (V : (ι → ℝ) → ℝ) (z w : ι → ℝ) :
    fderiv ℝ (fderiv ℝ V) z w w = ∑ i, ∑ j, hess V z i j * (w i * w j) :=
  bilin_eq_sum _ w w

/-- **A GAP FROM SECOND DIFFERENCES.** If the second differences of a function with small steps in
the direction `w` are at least `g` times the square of the step, then the form of its second
derivatives is at least `g` times the square of `w`. -/
theorem gap_of_second_differences (hV : ContDiffAt ℝ 2 V z) {g : ℝ} {w : ι → ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      g * (∑ i, w i ^ 2) * t ^ 2 ≤ V (z + t • w) + V (z - t • w) - 2 * V z) :
    g * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, hess V z i j * (w i * w j) := by
  rw [← second_eq_sum_hess]
  exact le_second_derivative hV h

theorem sum_sq_single (i : ι) : ∑ k, (Pi.single i (1 : ℝ) : ι → ℝ) k ^ 2 = 1 := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_pow]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, zero_pow two_ne_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem sum_sq_two {i j : ι} (hij : i ≠ j) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∑ k, ((Pi.single i (1 : ℝ) : ι → ℝ) + σ • (Pi.single j (1 : ℝ) : ι → ℝ)) k ^ 2 = 2 := by
  have h : ∀ k, ((Pi.single i (1 : ℝ) : ι → ℝ) + σ • (Pi.single j (1 : ℝ) : ι → ℝ)) k ^ 2 =
      (Pi.single i (1 : ℝ) : ι → ℝ) k ^ 2 + (Pi.single j (1 : ℝ) : ι → ℝ) k ^ 2 := fun k ↦ by
    have h0 : (Pi.single i (1 : ℝ) : ι → ℝ) k * (Pi.single j (1 : ℝ) : ι → ℝ) k = 0 := by
      by_cases hk : k = i
      · have hk' : k ≠ j := fun e ↦ hij (hk.symm.trans e)
        rw [Pi.single_eq_of_ne hk', mul_zero]
      · rw [Pi.single_eq_of_ne hk, zero_mul]
    change ((Pi.single i (1 : ℝ) : ι → ℝ) k + σ * (Pi.single j (1 : ℝ) : ι → ℝ) k) ^ 2 = _
    linear_combination 2 * σ * h0 + (Pi.single j (1 : ℝ) : ι → ℝ) k ^ 2 * hσ
  rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, sum_sq_single, sum_sq_single]
  norm_num

/-- **AN ENTRY FROM THE FORM.** The entry of two coordinates is at most `H` if the form is at most
`H` times the square of every direction with these two coordinates alone. -/
theorem abs_hess_le (hV : ContDiffAt ℝ 2 V z) {i j : ι} {H : ℝ}
    (h : ∀ w : ι → ℝ, (∀ k, k ≠ i → k ≠ j → w k = 0) →
      |fderiv ℝ (fderiv ℝ V) z w w| ≤ H * ∑ k, w k ^ 2) : |hess V z i j| ≤ H := by
  have hs : hess V z i j = hess V z j i := hess_symm hV i j
  obtain ⟨W, hW⟩ : ∃ W, W = fderiv ℝ (fderiv ℝ V) z := ⟨_, rfl⟩
  have e1 : hess V z i j = W (Pi.single i 1) (Pi.single j 1) := by
    rw [hW]
    rfl
  have e2 : hess V z j i = W (Pi.single j 1) (Pi.single i 1) := by
    rw [hW]
    rfl
  rw [e1, e2] at hs
  rw [← hW] at h
  rw [e1]
  by_cases hij : i = j
  · have h1 := h (Pi.single i 1) fun k hk _ ↦ Pi.single_eq_of_ne hk 1
    rw [sum_sq_single, mul_one] at h1
    rw [← hij]
    exact h1
  · have h0 : ∀ (σ : ℝ) (k : ι), k ≠ i → k ≠ j →
        ((Pi.single i (1 : ℝ) : ι → ℝ) + σ • (Pi.single j (1 : ℝ) : ι → ℝ)) k = 0 :=
      fun σ k h1 h2 ↦ by
        change (Pi.single i (1 : ℝ) : ι → ℝ) k + σ * (Pi.single j (1 : ℝ) : ι → ℝ) k = 0
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero, add_zero]
    have h1 := h ((Pi.single i (1 : ℝ) : ι → ℝ) + (1 : ℝ) • (Pi.single j (1 : ℝ) : ι → ℝ)) (h0 1)
    have h2 := h ((Pi.single i (1 : ℝ) : ι → ℝ) + (-1 : ℝ) • (Pi.single j (1 : ℝ) : ι → ℝ))
      (h0 (-1))
    rw [sum_sq_two (σ := 1) hij (one_pow 2)] at h1
    rw [sum_sq_two (σ := -1) hij (by norm_num)] at h2
    obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, u = Pi.single i 1 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = Pi.single j 1 := ⟨_, rfl⟩
    rw [← hu, ← hv] at h1 h2 hs ⊢
    have e : ∀ σ : ℝ, W (u + σ • v) (u + σ • v) =
        W u u + σ * W u v + (σ * W v u + σ * (σ * W v v)) := fun σ ↦ by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [e] at h1 h2
    obtain ⟨p1, p2⟩ := abs_le.mp h1
    obtain ⟨q1, q2⟩ := abs_le.mp h2
    rw [← hs] at p1 p2 q1 q2
    rw [abs_le]
    constructor
    · linarith only [p1, q2]
    · linarith only [p2, q1]

/-- The table of a sum. -/
theorem hess_sum {A : Type*} (s : Finset A) {F : A → (ι → ℝ) → ℝ}
    (hF : ∀ a ∈ s, ContDiffAt ℝ 2 (F a) z) (i j : ι) :
    hess (fun y ↦ ∑ a ∈ s, F a y) z i j = ∑ a ∈ s, hess (F a) z i j :=
  second_derivative_sum s hF _ _

/-- A function that does not read the coordinate `i` has no entries with it. -/
theorem hess_eq_zero_left (hV : ContDiffAt ℝ 2 V z) {i : ι}
    (h : ∀ y (t : ℝ), V (y + t • Pi.single i 1) = V y) (j : ι) : hess V z i j = 0 :=
  second_derivative_eq_zero hV _ h

theorem hess_eq_zero_right (hV : ContDiffAt ℝ 2 V z) {j : ι}
    (h : ∀ y (t : ℝ), V (y + t • Pi.single j 1) = V y) (i : ι) : hess V z i j = 0 := by
  rw [hess_symm hV]
  exact hess_eq_zero_left hV h i

/-- **THE ROWS OF THE SECOND DERIVATIVES OF A SUM OF FUNCTIONS THAT READ FEW COORDINATES EACH.** The
term `a` reads the coordinates `rd a`; at most `N` terms read the coordinate `i`, each of these
reads at most `M` coordinates, all within the distance `R`, and its entries are at most `H`. The
terms that do not read `i` are not asked for a bound. -/
theorem rows_of_sum_le {A X : Type*} [PseudoMetricSpace X] {s : Finset A}
    {F : A → (ι → ℝ) → ℝ} (hF : ∀ a ∈ s, ContDiffAt ℝ 2 (F a) z) {rd : A → Finset ι}
    (hrd : ∀ a ∈ s, ∀ j, j ∉ rd a → ∀ y (t : ℝ), F a (y + t • Pi.single j 1) = F a y) {i : ι}
    {N M : ℕ} (hN : (s.filter fun a ↦ i ∈ rd a).card ≤ N)
    (hM : ∀ a ∈ s, i ∈ rd a → (rd a).card ≤ M) {H R δ : ℝ} (H0 : 0 ≤ H) (hδ : 0 ≤ δ)
    (hle : ∀ a ∈ s, i ∈ rd a → ∀ j ∈ rd a, |hess (F a) z i j| ≤ H) {x : ι → X}
    (hR : ∀ a ∈ s, i ∈ rd a → ∀ j ∈ rd a, dist (x i) (x j) ≤ R) :
    ∑ j, |hess (fun y ↦ ∑ a ∈ s, F a y) z i j| * Real.exp (δ * dist (x i) (x j)) ≤
      N * (M * (H * Real.exp (δ * R))) := by
  have B0 : 0 ≤ H * Real.exp (δ * R) := mul_nonneg H0 (Real.exp_pos _).le
  have h1 : ∀ j, |hess (fun y ↦ ∑ a ∈ s, F a y) z i j| * Real.exp (δ * dist (x i) (x j)) ≤
      ∑ a ∈ s, |hess (F a) z i j| * Real.exp (δ * dist (x i) (x j)) := fun j ↦ by
    rw [hess_sum s hF, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ s, ∑ j, |hess (F a) z i j| * Real.exp (δ * dist (x i) (x j)) ≤
      if i ∈ rd a then M * (H * Real.exp (δ * R)) else 0 := by
    intro a ha
    by_cases hi : i ∈ rd a
    · simp only [hi, ↓reduceIte]
      have h3 : ∑ j, |hess (F a) z i j| * Real.exp (δ * dist (x i) (x j)) =
          ∑ j ∈ rd a, |hess (F a) z i j| * Real.exp (δ * dist (x i) (x j)) :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          rw [hess_eq_zero_right (hF a ha) (hrd a ha j hj), abs_zero, zero_mul]).symm
      rw [h3]
      have h4 : ∀ j ∈ rd a, |hess (F a) z i j| * Real.exp (δ * dist (x i) (x j)) ≤
          H * Real.exp (δ * R) := fun j hj ↦
        mul_le_mul (hle a ha hi j hj) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hR a ha hi j hj) hδ)) (Real.exp_pos _).le H0
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM a ha hi)) B0
    · simp only [hi, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [hess_eq_zero_left (hF a ha) (hrd a ha i hi), abs_zero, zero_mul]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (mul_nonneg (Nat.cast_nonneg _) B0)

end Coordinates

end

end Aperanton.TheSecondDerivativesOfAPotentialFromItsSecondDifferences4D
