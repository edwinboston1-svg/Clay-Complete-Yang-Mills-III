/-
  Aperanton/ExpKernelShift.lean -- THE EXPONENTIAL KERNEL SHIFTS BY ONE POWER AT THE PRICE
  (n+1)/β: THE WEIGHTS, ON TRUNCATED SUMS.

  The page:
    DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 73 (staked at `e3f6fd436b`, before any code and before any run; seat iii-6f,
  2026-11-18).  Step (i) of the desk proof of input 4 of Claim F (sections 69 to 72 of that
  page), for the record's 5.1 (ii).

  WHERE IT STANDS IN THE LIBRARY.  The first text of this module (2026-11-18 22:43) did not
  compile: `ring` cannot split the inverse of `(n + 1) * n!` once it has expanded the product.
  An hour later the same seat landed `Aperanton.PositiveFormShift`, whose row PF7 is the general
  statement: `sum_shift_le` bounds the partial sums of `β⁻ᵏ C(N+k, k) (βy)^N / N!` by
  `shiftConst k β y`, and `shift_seq_k` is the inequality on sequences for `k` powers and
  infinite sums.  This module is the case `k = 1` ON TRUNCATED SUMS, in the staked names:
    ES0  `shift_seq`: for nonnegative `a`, `c n ≤ b^(2n) X`, `p n ² ≤ a (n+1) c n`:
           `(Σ_{n ≤ N} wt n · p n)² ≤ gammaTrunc β b N · X · Σ_{n ≤ N+1} wt n · a n`,
         `gammaTrunc β b N = Σ_{n ≤ N} wt n ² b^(2n) / wt (n+1)`.  Proved here on finite sums
         (the library's `shift_seq_k` is stated on infinite ones).
    ES4  `gammaTrunc_le`: `gammaTrunc β b N ≤ (1 + β b²) exp (β b²) / β` for `β > 0`.  NOT proved
         afresh: `gamma_term_eq_shift_term` identifies each term of `gammaTrunc` with the term
         of `PositiveFormShift.sum_shift_le` at `k = 1`, `y = b²`, and `shiftConst_one` computes
         `shiftConst 1 β y = (1 + β y) exp (β y) / β`.
    with `wt_succ`, `gamma_term`: `wt n ² b^(2n) / wt (n+1) = (n+1) (β b²)^n / n! / β`.

  `wt β n = β^n / n!` is the weight of the power `n` in `exp (β S)`.  The square of one weight
  over the next is summable because the factorial is: that is the whole content.

  WHAT THIS IS NOT.  Arithmetic of real sequences: no lattice object occurs, it binds neither
  `ymExpect4D` nor `swapDefect4D`.  Rows ES1, ES2, ES3, ES5 of the stake (the moments of a
  measure, the kernel itself) are not here; `PositiveFormShift` has the measure.  `(UNB)`,
  `hoffB`, `hrot`, `hUrsell4_lb` are not proved.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.PositiveFormShift

set_option linter.style.header false
set_option autoImplicit false

open Finset

namespace Aperanton.ExpKernelShift

/-- The weight of the power `n` in `exp (β S)`. -/
noncomputable def wt (β : ℝ) (n : ℕ) : ℝ := β ^ n / (n.factorial : ℝ)

lemma wt_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < wt β n :=
  div_pos (pow_pos hβ n) (Nat.cast_pos.mpr n.factorial_pos)

/-- One weight from the one before. -/
lemma wt_succ (β : ℝ) (n : ℕ) : wt β (n + 1) = wt β n * (β / ((n : ℝ) + 1)) := by
  unfold wt
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, div_mul_div_comm,
    mul_comm (n.factorial : ℝ) ((n : ℝ) + 1)]

/-- `Γ_N(β, b)`: the sum over `n ≤ N` of the square of one weight over the next, with the bound
of the features. -/
noncomputable def gammaTrunc (β b : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1)

/-- One term of `gammaTrunc`: `(n + 1) (β b²)^n / n! / β`. -/
lemma gamma_term {β : ℝ} (hβ : 0 < β) (b : ℝ) (n : ℕ) :
    wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) =
      ((n : ℝ) + 1) * ((β * b ^ 2) ^ n / (n.factorial : ℝ)) / β := by
  have hw : wt β n ≠ 0 := (wt_pos hβ n).ne'
  rw [wt_succ, sq, mul_assoc, mul_div_mul_left _ _ hw, div_div_eq_mul_div]
  unfold wt
  ring

/-- **ES0. THE SHIFT ON THE WEIGHTS.** -/
theorem shift_seq {β b X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (N : ℕ) (a c p : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, c n ≤ b ^ (2 * n) * X)
    (hp : ∀ n, p n ^ 2 ≤ a (n + 1) * c n) :
    (∑ n ∈ range (N + 1), wt β n * p n) ^ 2 ≤
      gammaTrunc β b N * X * ∑ n ∈ range (N + 1 + 1), wt β n * a n := by
  have hw : ∀ n, 0 < wt β n := wt_pos hβ
  have hf : ∀ n ∈ range (N + 1),
      0 ≤ wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) * X := by
    intro n _
    have h1 : 0 ≤ b ^ (2 * n) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg b) n
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) h1) (hw (n + 1)).le) hX
  have hg : ∀ n ∈ range (N + 1), 0 ≤ wt β (n + 1) * a (n + 1) :=
    fun n _ ↦ mul_nonneg (hw (n + 1)).le (ha (n + 1))
  have ht : ∀ n ∈ range (N + 1), (wt β n * p n) ^ 2 ≤
      wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) * X * (wt β (n + 1) * a (n + 1)) := by
    intro n _
    have hne : wt β (n + 1) ≠ 0 := (hw (n + 1)).ne'
    have e : wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) * X * (wt β (n + 1) * a (n + 1)) =
        wt β n ^ 2 * (a (n + 1) * (b ^ (2 * n) * X)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne]
      ring
    rw [e, mul_pow]
    have h2 : p n ^ 2 ≤ a (n + 1) * (b ^ (2 * n) * X) :=
      (hp n).trans (mul_le_mul_of_nonneg_left (hc n) (ha (n + 1)))
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have key := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (N + 1))
    (r := fun n ↦ wt β n * p n)
    (f := fun n ↦ wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) * X)
    (g := fun n ↦ wt β (n + 1) * a (n + 1)) hf hg ht
  have e1 : ∑ n ∈ range (N + 1), wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) * X =
      gammaTrunc β b N * X := by
    unfold gammaTrunc
    rw [Finset.sum_mul]
  have e2 : ∑ n ∈ range (N + 1), wt β (n + 1) * a (n + 1) ≤
      ∑ n ∈ range (N + 1 + 1), wt β n * a n := by
    rw [Finset.sum_range_succ' (fun n ↦ wt β n * a n) (N + 1)]
    exact le_add_of_nonneg_right (mul_nonneg (hw 0).le (ha 0))
  have hG : 0 ≤ gammaTrunc β b N * X := by
    rw [← e1]
    exact Finset.sum_nonneg hf
  calc (∑ n ∈ range (N + 1), wt β n * p n) ^ 2
      ≤ (∑ n ∈ range (N + 1), wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) * X) *
          ∑ n ∈ range (N + 1), wt β (n + 1) * a (n + 1) := key
    _ = gammaTrunc β b N * X * ∑ n ∈ range (N + 1), wt β (n + 1) * a (n + 1) := by rw [e1]
    _ ≤ gammaTrunc β b N * X * ∑ n ∈ range (N + 1 + 1), wt β n * a n :=
        mul_le_mul_of_nonneg_left e2 hG

/-- One term of `gammaTrunc` is the term of `PositiveFormShift.sum_shift_le` at `k = 1` and
`y = b²`. -/
lemma gamma_term_eq_shift_term {β : ℝ} (hβ : 0 < β) (b : ℝ) (n : ℕ) :
    wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) =
      (β ^ 1)⁻¹ * (((n + 1).choose 1 : ℝ) * (β * b ^ 2) ^ n / (n.factorial : ℝ)) := by
  rw [gamma_term hβ b n, Nat.choose_one_right, Nat.cast_succ]
  ring

/-- The constant of the library's shift at one power: `(1 + β y) exp (β y) / β`. -/
lemma shiftConst_one (β y : ℝ) :
    PositiveFormShift.shiftConst 1 β y = (1 + β * y) * Real.exp (β * y) / β := by
  have h : ∑ i ∈ Finset.range (1 + 1),
      ((1 : ℕ).choose i : ℝ) * (β * y) ^ i / (i.factorial : ℝ) = 1 + β * y := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  unfold PositiveFormShift.shiftConst
  rw [h]
  ring

/-- **ES4 from PF7.** `gammaTrunc` is a partial sum of the series of the library's shift at one
power. -/
theorem gammaTrunc_le_shiftConst {β : ℝ} (hβ : 0 < β) (b : ℝ) (N : ℕ) :
    gammaTrunc β b N ≤ PositiveFormShift.shiftConst 1 β (b ^ 2) := by
  unfold gammaTrunc
  rw [Finset.sum_congr rfl fun n _ ↦ gamma_term_eq_shift_term hβ b n]
  exact PositiveFormShift.sum_shift_le 1 hβ (sq_nonneg b) (N + 1)

/-- **ES4. THE CONSTANT.** `gammaTrunc β b N ≤ (1 + β b²) exp (β b²) / β`. -/
theorem gammaTrunc_le {β : ℝ} (hβ : 0 < β) (b : ℝ) (N : ℕ) :
    gammaTrunc β b N ≤ (1 + β * b ^ 2) * Real.exp (β * b ^ 2) / β := by
  rw [← shiftConst_one]
  exact gammaTrunc_le_shiftConst hβ b N

/-- **ES0 with ES4.** The shift on the weights with the closed constant. -/
theorem shift_seq_le {β b X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (N : ℕ) (a c p : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, c n ≤ b ^ (2 * n) * X)
    (hp : ∀ n, p n ^ 2 ≤ a (n + 1) * c n) :
    (∑ n ∈ range (N + 1), wt β n * p n) ^ 2 ≤
      (1 + β * b ^ 2) * Real.exp (β * b ^ 2) / β * X *
        ∑ n ∈ range (N + 1 + 1), wt β n * a n := by
  have h := shift_seq hβ hX N a c p ha hc hp
  have hS : 0 ≤ ∑ n ∈ range (N + 1 + 1), wt β n * a n :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (wt_pos hβ n).le (ha n)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gammaTrunc_le hβ b N) hX) hS)

#print axioms shift_seq
#print axioms gammaTrunc_le_shiftConst
#print axioms gammaTrunc_le
#print axioms shift_seq_le

end Aperanton.ExpKernelShift
