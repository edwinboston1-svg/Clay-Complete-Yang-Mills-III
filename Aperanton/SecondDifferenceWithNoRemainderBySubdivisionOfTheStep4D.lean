/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# A second difference with no remainder, by subdivision of the step

Namespace `Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D`.

## What it binds

Real sequences and real functions of one real variable. No lattice object enters.

## What it proves

* `abs_second_difference_grid_le`: THE GRID. For two sequences `p`, `q` with `q 0 = p 0` (the
  values of a function at the points `n τ` and `- n τ`): if the second difference at the
  origin, `p 1 + q 1 - 2 p 0`, and the second differences `p (n + 2) + p n - 2 p (n + 1)` and
  `q (n + 2) + q n - 2 q (n + 1)` for `n + 1 < N` are at most `δ` in absolute value, then
  `|p N + q N - 2 p 0| ≤ N² δ`.
* `abs_second_difference_le_of_local`: NO REMAINDER. Let `0 ≤ t`, any reals `K`, `C` and
  `0 < τ₀`. If for every base point `s` and every step `0 < τ ≤ τ₀` with `|s| + τ ≤ t` the
  second difference `f (s + τ) + f (s - τ) - 2 f s` is at most `K τ² + C τ³` in absolute value,
  then `|f t + f (-t) - 2 f 0| ≤ K t²`.

## How it is used

The expansion of the second difference of a box mean (root 1991) has the remainder
`12 a / R ^ 3`, of the order of the third power of the step, with the supremum `a` of the
observable. For a sum of local terms over a region the supremum grows with the region, while the
coefficient of the second order is bounded through Lipschitz constants and the decay through the
shells. With the second theorem the second difference at a step `t` along a curve of coarse
fields is at most the coefficient times `t²`, when the expansion holds at every base point of
the curve: the supremum of the observable leaves the bound.

## Its strength

Every real function; no continuity is asked.
-/

namespace Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D

set_option autoImplicit false

/-- **The grid.** Second differences at most `δ` at the grid points between `-N` and `N` give
    the second difference over the whole step at most `N² δ`. -/
theorem abs_second_difference_grid_le (p q : ℕ → ℝ) (hpq : q 0 = p 0) {δ : ℝ} (N : ℕ)
    (h0 : 0 < N → |p 1 + q 1 - 2 * p 0| ≤ δ)
    (hp : ∀ n : ℕ, n + 1 < N → |p (n + 2) + p n - 2 * p (n + 1)| ≤ δ)
    (hq : ∀ n : ℕ, n + 1 < N → |q (n + 2) + q n - 2 * q (n + 1)| ≤ δ) :
    |p N + q N - 2 * p 0| ≤ (N : ℝ) ^ 2 * δ := by
  -- the first differences `e n` and the sums `S (n + 1)`, by induction
  have key : ∀ n : ℕ, n + 1 ≤ N →
      |(p (n + 1) - p n) + (q (n + 1) - q n)| ≤ (2 * (n : ℝ) + 1) * δ ∧
        |p (n + 1) + q (n + 1) - 2 * p 0| ≤ ((n : ℝ) + 1) ^ 2 * δ := by
    intro n
    induction n with
    | zero =>
        intro hN
        have h := h0 (by omega)
        have e1 : (p (0 + 1) - p 0) + (q (0 + 1) - q 0) = p 1 + q 1 - 2 * p 0 := by
          rw [hpq]
          ring
        have e2 : p (0 + 1) + q (0 + 1) - 2 * p 0 = p 1 + q 1 - 2 * p 0 := by ring
        rw [e1, e2]
        constructor
        · simpa using h
        · simpa using h
    | succ n ih =>
        intro hN
        obtain ⟨he, hS⟩ := ih (by omega)
        have h1 := hp n (by omega)
        have h2 := hq n (by omega)
        have ee : (p (n + 1 + 1) - p (n + 1)) + (q (n + 1 + 1) - q (n + 1)) =
            ((p (n + 1) - p n) + (q (n + 1) - q n)) +
              (p (n + 2) + p n - 2 * p (n + 1)) + (q (n + 2) + q n - 2 * q (n + 1)) := by
          ring
        have he' : |(p (n + 1 + 1) - p (n + 1)) + (q (n + 1 + 1) - q (n + 1))| ≤
            (2 * ((n + 1 : ℕ) : ℝ) + 1) * δ := by
          rw [ee]
          push_cast
          rw [abs_le] at he h1 h2 ⊢
          constructor <;> nlinarith [he.1, he.2, h1.1, h1.2, h2.1, h2.2]
        refine ⟨he', ?_⟩
        have eS : p (n + 1 + 1) + q (n + 1 + 1) - 2 * p 0 =
            (p (n + 1) + q (n + 1) - 2 * p 0) +
              ((p (n + 1 + 1) - p (n + 1)) + (q (n + 1 + 1) - q (n + 1))) := by ring
        rw [eS]
        push_cast at he' ⊢
        rw [abs_le] at hS he' ⊢
        constructor <;> nlinarith [hS.1, hS.2, he'.1, he'.2]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    have e : p 0 + q 0 - 2 * p 0 = 0 := by
      rw [hpq]
      ring
    rw [e]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have h := (key m le_rfl).2
    push_cast
    exact h

/-- **No remainder.** A second difference that is at most `K τ² + C τ³` at every base point
    and every small step is at most `K t²` over the whole step. -/
theorem abs_second_difference_le_of_local (f : ℝ → ℝ) {t K C τ₀ : ℝ} (ht : 0 ≤ t)
    (hτ₀ : 0 < τ₀)
    (h : ∀ s τ : ℝ, 0 < τ → τ ≤ τ₀ → |s| + τ ≤ t →
      |f (s + τ) + f (s - τ) - 2 * f s| ≤ K * τ ^ 2 + C * τ ^ 3) :
    |f t + f (-t) - 2 * f 0| ≤ K * t ^ 2 := by
  rcases ht.eq_or_lt with ht0 | htpos
  · subst ht0
    have e : f 0 + f (-0) - 2 * f 0 = 0 := by
      rw [neg_zero]
      ring
    rw [e]
    simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a number of steps `N` with `t / N ≤ τ₀` and `C t³ / N ≤ ε`
  obtain ⟨N, hN⟩ := exists_nat_gt (max (t / τ₀) (C * t ^ 3 / ε))
  have hN1 : t / τ₀ < N := (le_max_left _ _).trans_lt hN
  have hN2 : C * t ^ 3 / ε < N := (le_max_right _ _).trans_lt hN
  have hNpos : (0 : ℝ) < N := (div_pos htpos hτ₀).trans hN1
  have hNnat : 0 < N := by exact_mod_cast hNpos
  set τ : ℝ := t / N with hτ
  have hτpos : 0 < τ := div_pos htpos hNpos
  have hτle : τ ≤ τ₀ := by
    rw [hτ, div_le_iff₀ hNpos]
    have := (div_lt_iff₀ hτ₀).mp hN1
    linarith
  have hNτ : (N : ℝ) * τ = t := by
    rw [hτ]
    field_simp
  -- the grid
  have hgrid := abs_second_difference_grid_le (fun n ↦ f ((n : ℝ) * τ))
    (fun n ↦ f (-((n : ℝ) * τ))) (by simp) (δ := K * τ ^ 2 + C * τ ^ 3) N
    (fun _ ↦ by
      have h0 := h 0 τ hτpos hτle (by
        rw [abs_zero, zero_add, ← hNτ]
        have : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
        nlinarith)
      have e : f ((1 : ℕ) * τ) + f (-(((1 : ℕ) : ℝ) * τ)) - 2 * f (((0 : ℕ) : ℝ) * τ) =
          f (0 + τ) + f (0 - τ) - 2 * f 0 := by
        norm_num
      rw [e]
      exact h0)
    (fun n hn ↦ by
      have hs : |((n + 1 : ℕ) : ℝ) * τ| + τ ≤ t := by
        rw [abs_of_nonneg (by positivity), ← hNτ]
        have : ((n + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hn
        nlinarith
      have h1 := h (((n + 1 : ℕ) : ℝ) * τ) τ hτpos hτle hs
      have e1 : ((n + 2 : ℕ) : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ + τ := by
        push_cast
        ring
      have e2 : ((n : ℕ) : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ - τ := by
        push_cast
        ring
      change |f (((n + 2 : ℕ) : ℝ) * τ) + f (((n : ℕ) : ℝ) * τ) -
        2 * f (((n + 1 : ℕ) : ℝ) * τ)| ≤ K * τ ^ 2 + C * τ ^ 3
      rw [e1, e2]
      exact h1)
    (fun n hn ↦ by
      have hs : |-(((n + 1 : ℕ) : ℝ) * τ)| + τ ≤ t := by
        rw [abs_neg, abs_of_nonneg (by positivity), ← hNτ]
        have : ((n + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hn
        nlinarith
      have h1 := h (-(((n + 1 : ℕ) : ℝ) * τ)) τ hτpos hτle hs
      have e1 : -(((n + 2 : ℕ) : ℝ) * τ) = -(((n + 1 : ℕ) : ℝ) * τ) - τ := by
        push_cast
        ring
      have e2 : -(((n : ℕ) : ℝ) * τ) = -(((n + 1 : ℕ) : ℝ) * τ) + τ := by
        push_cast
        ring
      change |f (-(((n + 2 : ℕ) : ℝ) * τ)) + f (-(((n : ℕ) : ℝ) * τ)) -
        2 * f (-(((n + 1 : ℕ) : ℝ) * τ))| ≤ K * τ ^ 2 + C * τ ^ 3
      rw [e1, e2]
      have e3 : f (-(((n + 1 : ℕ) : ℝ) * τ) - τ) + f (-(((n + 1 : ℕ) : ℝ) * τ) + τ) -
          2 * f (-(((n + 1 : ℕ) : ℝ) * τ)) =
          f (-(((n + 1 : ℕ) : ℝ) * τ) + τ) + f (-(((n + 1 : ℕ) : ℝ) * τ) - τ) -
            2 * f (-(((n + 1 : ℕ) : ℝ) * τ)) := by ring
      rw [e3]
      exact h1)
  -- the bound of the grid in `t`
  have e0 : f (((0 : ℕ) : ℝ) * τ) = f 0 := by norm_num
  change |f ((N : ℝ) * τ) + f (-((N : ℝ) * τ)) - 2 * f (((0 : ℕ) : ℝ) * τ)| ≤
    (N : ℝ) ^ 2 * (K * τ ^ 2 + C * τ ^ 3) at hgrid
  rw [hNτ, e0] at hgrid
  have hbound : (N : ℝ) ^ 2 * (K * τ ^ 2 + C * τ ^ 3) = K * t ^ 2 + C * t ^ 3 / N := by
    rw [← hNτ]
    field_simp
  rw [hbound] at hgrid
  have hsmall : C * t ^ 3 / N ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp hN2
    linarith
  linarith

end Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D
