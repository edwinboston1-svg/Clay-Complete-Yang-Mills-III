/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# The first variation of a function with second differences bounded by a form

Namespace `Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D`.

## What it binds

Nothing of the lattice: a real vector space `E`, a set `S`, a real function `f` on `E` and a
form `q` of the second degree (`IsQuadForm`: nonnegative, `q (v / 2) = q v / 4`, the
parallelogram law). The one hypothesis on `f` is `SecondDiffLe S f q`:
`|f (u + v) + f (u - v) - 2 f u| <= q v` whenever `u + v` and `u - v` lie in `S`.

## What it proves

1. `abs_cross_le`: the mixed difference over a parallelogram with its four corners in `S` is
   at most half the sum of the forms of its two sides.
2. `dyadicQuot`, `firstVar`, `tendsto_dyadicQuot`, `abs_sub_firstVar_le`: the dyadic quotients
   `2 ^ n (f (x + v / 2 ^ n) - f x)` converge, and their limit `firstVar f x v` satisfies
   `|f (x + v) - f x - firstVar f x v| <= q v / 2`. No derivative of `f` is assumed: the first
   variation is made from the bound of the second differences.
3. `firstVar_add`, `firstVar_neg`, `firstVar_half`: the first variation is additive and odd in
   the direction and commutes with halving.
4. `firstVar_eq_zero_of_isMinOn`, `abs_sub_le_of_isMinOn`: at a point where `f` is least on
   `S` the first variation is zero and `|f (x + v) - f x| <= q v / 2`.
5. `firstVar_add_fun`, `firstVar_sub_fun`, `firstVar_sum_fun`, `secondDiffLe_add`,
   `secondDiffLe_sub`, `secondDiffLe_sum`, `isQuadForm_add`, `isQuadForm_sum`,
   `isQuadForm_weightedSq`: the first variation of a sum of functions is the sum of the first
   variations, the bound of the second differences adds, and `sum_k w_k v_k ^ 2` with
   nonnegative weights is a form of the second degree on `Fin D -> R`.
6. `abs_sub_le_of_sub_isMinOn`: if `f` and `g` are both least at `x` on `S` and the second
   differences of `f - g` are at most `qT`, then
   `|(f - g) (x + v) - (f - g) x| <= qT v / 2`: the difference of two potentials with the same
   point of minimum is of the second order about it, with the form of the difference itself.
7. `add_half_pow_smul_mem`: in a convex set that holds `x` and `x + v` every point
   `x + v / 2 ^ n` lies in the set.

## The field it works towards

The chart potential of the block step is known through differences: its modulus of midpoint
convexity, the Lipschitz constants of its terms. In a chart that follows the minimiser of the
fibre energy the change of the potential under a move of a coarse link is the difference of two
potentials that are both least at the centre of the chart; statement 6 makes that change of
the second order in the chart coordinates from bounds of second differences alone, term by
term, with no derivative of the lattice expressions. It works towards the dial share errors
`hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung
terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every real vector space; no norm, no dimension and no continuity enters statements 1 to 6.
-/

namespace Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D

open Filter Topology

set_option autoImplicit false

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A form of the second degree: nonnegative, of the degree two under halving, with the
    parallelogram law. -/
structure IsQuadForm (q : E → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ q v
  half : ∀ v, q ((1 / 2 : ℝ) • v) = q v / 4
  para : ∀ u w, q (u + w) + q (u - w) = 2 * q u + 2 * q w

/-- The second differences of `f` are at most `q` on `S`. -/
def SecondDiffLe (S : Set E) (f q : E → ℝ) : Prop :=
  ∀ u v, u + v ∈ S → u - v ∈ S → |f (u + v) + f (u - v) - 2 * f u| ≤ q v

theorem isQuadForm_half_pow {q : E → ℝ} (hq : IsQuadForm q) (v : E) (n : ℕ) :
    q (((1 / 2 : ℝ) ^ n) • v) = q v / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, hq.half, ih, pow_succ]
    ring

theorem two_pow_mul_div_four_pow (c : ℝ) (n : ℕ) : 2 ^ n * (c / 4 ^ n) = c * (1 / 2) ^ n := by
  have h4n : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [h4n, one_div, inv_pow]
  field_simp

theorem tendsto_const_mul_half_pow (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul c
  rwa [mul_zero] at h

/-- In a convex set that holds `x` and `x + v` every point `x + v / 2 ^ n` lies in the set. -/
theorem add_half_pow_smul_mem {S : Set E} (hS : Convex ℝ S) {x v : E} (hx : x ∈ S)
    (hxv : x + v ∈ S) (n : ℕ) : x + ((1 / 2 : ℝ) ^ n) • v ∈ S :=
  hS.add_smul_mem hx hxv ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-! ## Section 1. The mixed difference over a parallelogram -/

/-- **The mixed difference over a parallelogram** is at most half the sum of the forms of its
    two sides: two second differences about the centre of the parallelogram. -/
theorem abs_cross_le {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q) (hf : SecondDiffLe S f q)
    {b u w : E} (h0 : b ∈ S) (h1 : b + u ∈ S) (h2 : b + w ∈ S) (h3 : b + u + w ∈ S) :
    |f (b + u + w) - f (b + u) - f (b + w) + f b| ≤ (q u + q w) / 2 := by
  have e1 : (b + (1 / 2 : ℝ) • (u + w)) + (1 / 2 : ℝ) • (u + w) = b + u + w := by module
  have e2 : (b + (1 / 2 : ℝ) • (u + w)) - (1 / 2 : ℝ) • (u + w) = b := by module
  have e3 : (b + (1 / 2 : ℝ) • (u + w)) + (1 / 2 : ℝ) • (u - w) = b + u := by module
  have e4 : (b + (1 / 2 : ℝ) • (u + w)) - (1 / 2 : ℝ) • (u - w) = b + w := by module
  have a1 := hf (b + (1 / 2 : ℝ) • (u + w)) ((1 / 2 : ℝ) • (u + w))
    (by rw [e1]; exact h3) (by rw [e2]; exact h0)
  have a2 := hf (b + (1 / 2 : ℝ) • (u + w)) ((1 / 2 : ℝ) • (u - w))
    (by rw [e3]; exact h1) (by rw [e4]; exact h2)
  rw [e1, e2, hq.half] at a1
  rw [e3, e4, hq.half] at a2
  have hp := hq.para u w
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ## Section 2. The first variation -/

/-- The dyadic difference quotients of `f` at `x` in the direction `v`. -/
def dyadicQuot (f : E → ℝ) (x v : E) (n : ℕ) : ℝ :=
  2 ^ n * (f (x + ((1 / 2 : ℝ) ^ n) • v) - f x)

/-- The first variation of `f` at `x` in the direction `v`: the limit of the dyadic
    quotients. -/
def firstVar (f : E → ℝ) (x v : E) : ℝ := limUnder atTop (dyadicQuot f x v)

theorem dyadicQuot_zero (f : E → ℝ) (x v : E) : dyadicQuot f x v 0 = f (x + v) - f x := by
  simp [dyadicQuot]

theorem abs_dyadicQuot_succ_sub_le {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x v : E} (hx : x ∈ S)
    (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) (n : ℕ) :
    |dyadicQuot f x v (n + 1) - dyadicQuot f x v n| ≤ q v / 2 / 2 / 2 ^ n := by
  have e1 : (x + ((1 / 2 : ℝ) ^ (n + 1)) • v) + ((1 / 2 : ℝ) ^ (n + 1)) • v =
      x + ((1 / 2 : ℝ) ^ n) • v := by
    rw [pow_succ]
    module
  have e2 : (x + ((1 / 2 : ℝ) ^ (n + 1)) • v) - ((1 / 2 : ℝ) ^ (n + 1)) • v = x := by module
  have a := hf (x + ((1 / 2 : ℝ) ^ (n + 1)) • v) (((1 / 2 : ℝ) ^ (n + 1)) • v)
    (by rw [e1]; exact hv n) (by rw [e2]; exact hx)
  rw [e1, e2, isQuadForm_half_pow hq] at a
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have key : dyadicQuot f x v (n + 1) - dyadicQuot f x v n =
      -(2 ^ n * (f (x + ((1 / 2 : ℝ) ^ n) • v) + f x -
        2 * f (x + ((1 / 2 : ℝ) ^ (n + 1)) • v))) := by
    unfold dyadicQuot
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos h2]
  have h4 : (4 : ℝ) ^ (n + 1) = 4 * (2 ^ n * 2 ^ n) := by
    rw [pow_succ, ← mul_pow]
    norm_num
    ring
  calc 2 ^ n * |f (x + ((1 / 2 : ℝ) ^ n) • v) + f x -
        2 * f (x + ((1 / 2 : ℝ) ^ (n + 1)) • v)|
      ≤ 2 ^ n * (q v / 4 ^ (n + 1)) := mul_le_mul_of_nonneg_left a h2.le
    _ = q v / 2 / 2 / 2 ^ n := by
        rw [h4]
        field_simp
        ring

theorem cauchySeq_dyadicQuot {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x v : E} (hx : x ∈ S)
    (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) : CauchySeq (dyadicQuot f x v) :=
  cauchySeq_of_le_geometric_two (C := q v / 2) fun n ↦ by
    rw [dist_comm, Real.dist_eq]
    exact abs_dyadicQuot_succ_sub_le hq hf hx hv n

/-- **The dyadic quotients converge to the first variation.** -/
theorem tendsto_dyadicQuot {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x v : E} (hx : x ∈ S)
    (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) :
    Tendsto (dyadicQuot f x v) atTop (𝓝 (firstVar f x v)) :=
  CauchySeq.tendsto_limUnder (cauchySeq_dyadicQuot hq hf hx hv)

/-- **The increment of `f` is its first variation up to half the form.** -/
theorem abs_sub_firstVar_le {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x v : E} (hx : x ∈ S)
    (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) :
    |f (x + v) - f x - firstVar f x v| ≤ q v / 2 := by
  have h := dist_le_of_le_geometric_two_of_tendsto₀ (C := q v / 2) (fun n ↦ by
    rw [dist_comm, Real.dist_eq]
    exact abs_dyadicQuot_succ_sub_le hq hf hx hv n) (tendsto_dyadicQuot hq hf hx hv)
  rw [Real.dist_eq, dyadicQuot_zero] at h
  exact h

theorem firstVar_eq_of_tendsto {f : E → ℝ} {x v : E} {L : ℝ}
    (h : Tendsto (dyadicQuot f x v) atTop (𝓝 L)) : firstVar f x v = L :=
  h.limUnder_eq

/-! ## Section 3. The first variation in its direction -/

/-- **The first variation is additive in the direction.** -/
theorem firstVar_add {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q) (hf : SecondDiffLe S f q)
    {x u w : E} (hx : x ∈ S) (hu : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • u ∈ S)
    (hw : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • w ∈ S)
    (huw : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (u + w) ∈ S) :
    firstVar f x (u + w) = firstVar f x u + firstVar f x w := by
  have h1 := tendsto_dyadicQuot hq hf hx huw
  have h2 := (tendsto_dyadicQuot hq hf hx hu).add (tendsto_dyadicQuot hq hf hx hw)
  have h3 : Tendsto (fun n ↦ dyadicQuot f x (u + w) n -
      (dyadicQuot f x u n + dyadicQuot f x w n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (q u + q w) / 2 * (1 / 2 : ℝ) ^ n)
      (fun n ↦ ?_) (tendsto_const_mul_half_pow _)
    rw [Real.norm_eq_abs]
    have c := abs_cross_le hq hf hx (hu n) (hw n)
      (by rw [add_assoc, ← smul_add]; exact huw n)
    rw [isQuadForm_half_pow hq, isQuadForm_half_pow hq] at c
    have key : dyadicQuot f x (u + w) n - (dyadicQuot f x u n + dyadicQuot f x w n) =
        2 ^ n * (f (x + ((1 / 2 : ℝ) ^ n) • u + ((1 / 2 : ℝ) ^ n) • w) -
          f (x + ((1 / 2 : ℝ) ^ n) • u) - f (x + ((1 / 2 : ℝ) ^ n) • w) + f x) := by
      unfold dyadicQuot
      rw [smul_add, ← add_assoc]
      ring
    rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    calc 2 ^ n * |f (x + ((1 / 2 : ℝ) ^ n) • u + ((1 / 2 : ℝ) ^ n) • w) -
          f (x + ((1 / 2 : ℝ) ^ n) • u) - f (x + ((1 / 2 : ℝ) ^ n) • w) + f x|
        ≤ 2 ^ n * ((q u / 4 ^ n + q w / 4 ^ n) / 2) :=
          mul_le_mul_of_nonneg_left c (by positivity)
      _ = 2 ^ n * ((q u + q w) / 2 / 4 ^ n) := by ring
      _ = (q u + q w) / 2 * (1 / 2) ^ n := two_pow_mul_div_four_pow _ n
  have h4 := tendsto_nhds_unique (h1.sub h2) h3
  linarith

/-- **The first variation is odd in the direction.** -/
theorem firstVar_neg {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q) (hf : SecondDiffLe S f q)
    {x v : E} (hx : x ∈ S) (hp : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S)
    (hn : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (-v) ∈ S) :
    firstVar f x (-v) = -firstVar f x v := by
  have h1 := (tendsto_dyadicQuot hq hf hx hn).add (tendsto_dyadicQuot hq hf hx hp)
  have h3 : Tendsto (fun n ↦ dyadicQuot f x (-v) n + dyadicQuot f x v n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ q v * (1 / 2 : ℝ) ^ n)
      (fun n ↦ ?_) (tendsto_const_mul_half_pow _)
    rw [Real.norm_eq_abs]
    have a := hf x (((1 / 2 : ℝ) ^ n) • v) (hp n)
      (by rw [sub_eq_add_neg, ← smul_neg]; exact hn n)
    rw [isQuadForm_half_pow hq] at a
    have key : dyadicQuot f x (-v) n + dyadicQuot f x v n =
        2 ^ n * (f (x + ((1 / 2 : ℝ) ^ n) • v) + f (x - ((1 / 2 : ℝ) ^ n) • v) - 2 * f x) := by
      unfold dyadicQuot
      rw [smul_neg, ← sub_eq_add_neg]
      ring
    rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    calc 2 ^ n * |f (x + ((1 / 2 : ℝ) ^ n) • v) + f (x - ((1 / 2 : ℝ) ^ n) • v) - 2 * f x|
        ≤ 2 ^ n * (q v / 4 ^ n) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = q v * (1 / 2) ^ n := two_pow_mul_div_four_pow _ n
  have h4 := tendsto_nhds_unique h1 h3
  linarith

/-- **The first variation commutes with halving the direction.** -/
theorem firstVar_half {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q) (hf : SecondDiffLe S f q)
    {x v : E} (hx : x ∈ S) (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) :
    firstVar f x ((1 / 2 : ℝ) • v) = firstVar f x v / 2 := by
  have h2 : Tendsto (fun n ↦ dyadicQuot f x v (n + 1) / 2) atTop
      (𝓝 (firstVar f x v / 2)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_dyadicQuot hq hf hx hv)).div_const 2
  have e : (fun n ↦ dyadicQuot f x v (n + 1) / 2) = dyadicQuot f x ((1 / 2 : ℝ) • v) := by
    funext n
    unfold dyadicQuot
    rw [smul_smul, ← pow_succ]
    ring
  rw [e] at h2
  exact firstVar_eq_of_tendsto h2

/-! ## Section 4. A point of minimum -/

/-- **At a point where `f` is least on `S` the first variation is zero.** -/
theorem firstVar_eq_zero_of_isMinOn {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x v : E} (hx : x ∈ S)
    (hp : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S)
    (hn : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (-v) ∈ S) (hmin : ∀ y ∈ S, f x ≤ f y) :
    firstVar f x v = 0 := by
  have h1 : 0 ≤ firstVar f x v :=
    ge_of_tendsto' (tendsto_dyadicQuot hq hf hx hp) fun n ↦ by
      unfold dyadicQuot
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmin _ (hp n)))
  have h2 : 0 ≤ firstVar f x (-v) :=
    ge_of_tendsto' (tendsto_dyadicQuot hq hf hx hn) fun n ↦ by
      unfold dyadicQuot
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmin _ (hn n)))
  rw [firstVar_neg hq hf hx hp hn] at h2
  linarith

/-- At a point of minimum the increment is at most half the form. -/
theorem abs_sub_le_of_isMinOn {S : Set E} {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x v : E} (hx : x ∈ S)
    (hp : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S)
    (hn : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (-v) ∈ S) (hmin : ∀ y ∈ S, f x ≤ f y) :
    |f (x + v) - f x| ≤ q v / 2 := by
  have h := abs_sub_firstVar_le hq hf hx hp
  rw [firstVar_eq_zero_of_isMinOn hq hf hx hp hn hmin, sub_zero] at h
  exact h

/-! ## Section 5. Sums of functions and of forms -/

theorem isQuadForm_add {q₁ q₂ : E → ℝ} (h₁ : IsQuadForm q₁) (h₂ : IsQuadForm q₂) :
    IsQuadForm (fun v ↦ q₁ v + q₂ v) where
  nonneg v := add_nonneg (h₁.nonneg v) (h₂.nonneg v)
  half v := by
    rw [h₁.half, h₂.half]
    ring
  para u w := by
    have a := h₁.para u w
    have b := h₂.para u w
    linarith

theorem isQuadForm_sum {ι : Type*} (s : Finset ι) {q : ι → E → ℝ}
    (h : ∀ i ∈ s, IsQuadForm (q i)) : IsQuadForm (fun v ↦ ∑ i ∈ s, q i v) where
  nonneg v := Finset.sum_nonneg fun i hi ↦ (h i hi).nonneg v
  half v := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).half v
  para u w := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).para u w

/-- A sum of squares of the coordinates with nonnegative weights is a form of the second
    degree. -/
theorem isQuadForm_weightedSq {D : ℕ} (w : Fin D → ℝ) (hw : ∀ k, 0 ≤ w k) :
    IsQuadForm (fun v : Fin D → ℝ ↦ ∑ k, w k * v k ^ 2) where
  nonneg v := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
  half v := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  para u v := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

omit [Module ℝ E] in
theorem secondDiffLe_add {S : Set E} {f g qf qg : E → ℝ} (hf : SecondDiffLe S f qf)
    (hg : SecondDiffLe S g qg) : SecondDiffLe S (fun y ↦ f y + g y) (fun v ↦ qf v + qg v) := by
  intro u v h1 h2
  have a := hf u v h1 h2
  have b := hg u v h1 h2
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

omit [Module ℝ E] in
theorem secondDiffLe_sub {S : Set E} {f g qf qg : E → ℝ} (hf : SecondDiffLe S f qf)
    (hg : SecondDiffLe S g qg) : SecondDiffLe S (fun y ↦ f y - g y) (fun v ↦ qf v + qg v) := by
  intro u v h1 h2
  have a := hf u v h1 h2
  have b := hg u v h1 h2
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

omit [Module ℝ E] in
theorem secondDiffLe_sum {ι : Type*} (s : Finset ι) {S : Set E} {f q : ι → E → ℝ}
    (h : ∀ i ∈ s, SecondDiffLe S (f i) (q i)) :
    SecondDiffLe S (fun y ↦ ∑ i ∈ s, f i y) (fun v ↦ ∑ i ∈ s, q i v) := by
  intro u v h1 h2
  have e : (∑ i ∈ s, f i (u + v)) + (∑ i ∈ s, f i (u - v)) - 2 * ∑ i ∈ s, f i u =
      ∑ i ∈ s, (f i (u + v) + f i (u - v) - 2 * f i u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ h i hi u v h1 h2)

/-- The first variation of a sum of two functions is the sum of their first variations. -/
theorem firstVar_add_fun {S : Set E} {f g qf qg : E → ℝ} (hqf : IsQuadForm qf)
    (hqg : IsQuadForm qg) (hf : SecondDiffLe S f qf) (hg : SecondDiffLe S g qg) {x v : E}
    (hx : x ∈ S) (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) :
    firstVar (fun y ↦ f y + g y) x v = firstVar f x v + firstVar g x v := by
  have h := (tendsto_dyadicQuot hqf hf hx hv).add (tendsto_dyadicQuot hqg hg hx hv)
  have e : (fun n ↦ dyadicQuot f x v n + dyadicQuot g x v n) =
      dyadicQuot (fun y ↦ f y + g y) x v := by
    funext n
    unfold dyadicQuot
    ring
  rw [e] at h
  exact firstVar_eq_of_tendsto h

/-- The first variation of a difference of two functions is the difference of their first
    variations. -/
theorem firstVar_sub_fun {S : Set E} {f g qf qg : E → ℝ} (hqf : IsQuadForm qf)
    (hqg : IsQuadForm qg) (hf : SecondDiffLe S f qf) (hg : SecondDiffLe S g qg) {x v : E}
    (hx : x ∈ S) (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) :
    firstVar (fun y ↦ f y - g y) x v = firstVar f x v - firstVar g x v := by
  have h := (tendsto_dyadicQuot hqf hf hx hv).sub (tendsto_dyadicQuot hqg hg hx hv)
  have e : (fun n ↦ dyadicQuot f x v n - dyadicQuot g x v n) =
      dyadicQuot (fun y ↦ f y - g y) x v := by
    funext n
    unfold dyadicQuot
    ring
  rw [e] at h
  exact firstVar_eq_of_tendsto h

/-- The first variation of a finite sum of functions is the sum of their first variations. -/
theorem firstVar_sum_fun {ι : Type*} (s : Finset ι) {S : Set E} {f q : ι → E → ℝ}
    (hq : ∀ i ∈ s, IsQuadForm (q i)) (hf : ∀ i ∈ s, SecondDiffLe S (f i) (q i)) {x v : E}
    (hx : x ∈ S) (hv : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S) :
    firstVar (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, firstVar (f i) x v := by
  have h := tendsto_finsetSum s fun i hi ↦ tendsto_dyadicQuot (hq i hi) (hf i hi) hx hv
  have e : (fun n ↦ ∑ i ∈ s, dyadicQuot (f i) x v n) =
      dyadicQuot (fun y ↦ ∑ i ∈ s, f i y) x v := by
    funext n
    unfold dyadicQuot
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e] at h
  exact firstVar_eq_of_tendsto h

/-! ## Section 6. Two functions with the same point of minimum -/

/-- **The difference of two functions that are both least at `x` is of the second order about
    `x`, with the form of the difference.** -/
theorem abs_sub_le_of_sub_isMinOn {S : Set E} {f g qf qg qT : E → ℝ} (hqf : IsQuadForm qf)
    (hqg : IsQuadForm qg) (hqT : IsQuadForm qT) (hf : SecondDiffLe S f qf)
    (hg : SecondDiffLe S g qg) (hT : SecondDiffLe S (fun y ↦ f y - g y) qT) {x v : E}
    (hx : x ∈ S) (hp : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S)
    (hn : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (-v) ∈ S)
    (hfmin : ∀ y ∈ S, f x ≤ f y) (hgmin : ∀ y ∈ S, g x ≤ g y) :
    |(f (x + v) - g (x + v)) - (f x - g x)| ≤ qT v / 2 := by
  have a := abs_sub_firstVar_le hqT hT hx hp
  rw [firstVar_sub_fun hqf hqg hf hg hx hp,
    firstVar_eq_zero_of_isMinOn hqf hf hx hp hn hfmin,
    firstVar_eq_zero_of_isMinOn hqg hg hx hp hn hgmin, sub_zero, sub_zero] at a
  exact a

end

end Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
