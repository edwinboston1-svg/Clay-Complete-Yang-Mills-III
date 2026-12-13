/-
  Aperanton.NestedMeansHaveOrthogonalIncrements4D
  The martingale of a pyramid of conditional means: for a nested family of symmetric projections
  the increments are centred, pairwise orthogonal, and their squared norms add up to the squared
  norm of the telescoped sum.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# Nested means have orthogonal increments

Let `P j` be the conditional mean given the fields of the first `j` levels of a pyramid: a family
of linear maps on a real inner product space with `P i (P j x) = P i x = P j (P i x)` for `i ≤ j`
(the tower rule) and `⟪P i x, y⟫ = ⟪x, P i y⟫`. The rung term of the level `j` is the increment
`D j x = P (j + 1) x - P j x`.

* `mean_increment_eq_zero`: `P i (D j x) = 0` for `i ≤ j`: a rung term is centred given the
  coarser levels.
* `increment_mem_range`: `P (i + 1) (D i x) = D i x`.
* `inner_increment_eq_zero`: `⟪D i x, D j x⟫ = 0` for `i < j`.
* `sum_increment`: `∑ j < n, D j x = P n x - P 0 x`, the telescope.
* `norm_sq_sum_increment`: `‖P n x - P 0 x‖ ^ 2 = ∑ j < n, ‖D j x‖ ^ 2`.
* `norm_sq_le_of_budget`, `norm_sq_le_geometric`: a budget `‖D j x‖ ^ 2 ≤ v j` for the rung terms
  bounds the telescoped sum by `∑ v j`, and a geometric budget `C q ^ j`, `q < 1`, by
  `C / (1 - q)` at every depth.
-/

namespace Aperanton.NestedMeansHaveOrthogonalIncrements4D

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a nested family of symmetric means: the tower rule in both orders and the symmetry -/
structure NestedMeans (P : ℕ → E →ₗ[ℝ] E) : Prop where
  tower : ∀ i j, i ≤ j → ∀ x, P i (P j x) = P i x
  tower' : ∀ i j, i ≤ j → ∀ x, P j (P i x) = P i x
  symm : ∀ i x y, inner ℝ (P i x) y = inner ℝ x (P i y)

/-- the rung term of the level `j` -/
def increment (P : ℕ → E →ₗ[ℝ] E) (j : ℕ) (x : E) : E := P (j + 1) x - P j x

variable {P : ℕ → E →ₗ[ℝ] E}

/-- **A rung term is centred given the coarser levels.** -/
theorem mean_increment_eq_zero (h : NestedMeans P) {i j : ℕ} (hij : i ≤ j) (x : E) :
    P i (increment P j x) = 0 := by
  unfold increment
  rw [map_sub, h.tower i (j + 1) (Nat.le_succ_of_le hij), h.tower i j hij, sub_self]

/-- a rung term lies in the range of the mean of its own level -/
theorem increment_mem_range (h : NestedMeans P) (i : ℕ) (x : E) :
    P (i + 1) (increment P i x) = increment P i x := by
  unfold increment
  rw [map_sub, h.tower (i + 1) (i + 1) le_rfl, h.tower' i (i + 1) (Nat.le_succ i)]

/-- **Rung terms of different levels are orthogonal.** -/
theorem inner_increment_eq_zero (h : NestedMeans P) {i j : ℕ} (hij : i < j) (x : E) :
    inner ℝ (increment P i x) (increment P j x) = 0 := by
  rw [← increment_mem_range h i x, h.symm, mean_increment_eq_zero h (Nat.succ_le_of_lt hij),
    inner_zero_right]

/-- **The telescope.** -/
theorem sum_increment (P : ℕ → E →ₗ[ℝ] E) (n : ℕ) (x : E) :
    ∑ j ∈ Finset.range n, increment P j x = P n x - P 0 x :=
  Finset.sum_range_sub (fun j => P j x) n

/-- **The squared norms of the rung terms add up.** -/
theorem norm_sq_sum_increment (h : NestedMeans P) (n : ℕ) (x : E) :
    ‖P n x - P 0 x‖ ^ 2 = ∑ j ∈ Finset.range n, ‖increment P j x‖ ^ 2 := by
  rw [← sum_increment P n x]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih]
    have hz : inner ℝ (∑ j ∈ Finset.range k, increment P j x) (increment P k x) = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi =>
        inner_increment_eq_zero h (Finset.mem_range.mp hi) x
    rw [hz]
    ring

/-- **A budget for the rung terms bounds the telescoped sum.** -/
theorem norm_sq_le_of_budget (h : NestedMeans P) (n : ℕ) (x : E) {v : ℕ → ℝ}
    (hv : ∀ j < n, ‖increment P j x‖ ^ 2 ≤ v j) :
    ‖P n x - P 0 x‖ ^ 2 ≤ ∑ j ∈ Finset.range n, v j := by
  rw [norm_sq_sum_increment h n x]
  exact Finset.sum_le_sum fun j hj => hv j (Finset.mem_range.mp hj)

/-- **A geometric budget bounds every depth.** If `‖D j x‖ ^ 2 ≤ C q ^ j` with `0 ≤ C` and
`0 ≤ q < 1`, then `‖P n x - P 0 x‖ ^ 2 ≤ C / (1 - q)` at every depth `n`. -/
theorem norm_sq_le_geometric (h : NestedMeans P) (x : E) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hv : ∀ j, ‖increment P j x‖ ^ 2 ≤ C * q ^ j) (n : ℕ) :
    ‖P n x - P 0 x‖ ^ 2 ≤ C / (1 - q) := by
  have h1 := norm_sq_le_of_budget h n x (v := fun j => C * q ^ j) (fun j _ => hv j)
  have h2 : ∑ j ∈ Finset.range n, C * q ^ j ≤ C / (1 - q) := by
    rw [← Finset.mul_sum, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hs := sum_le_hasSum (Finset.range n) (fun j _ => pow_nonneg hq0 j)
      (hasSum_geometric_of_lt_one hq0 hq1)
    exact hs
  exact le_trans h1 h2

end Aperanton.NestedMeansHaveOrthogonalIncrements4D
