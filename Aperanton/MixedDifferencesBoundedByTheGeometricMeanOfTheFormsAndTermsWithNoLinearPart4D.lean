/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
/-!
# Mixed differences bounded by the geometric mean of the forms, and terms with no linear part

Namespace
`Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D`.

## What it binds

The forms of the second degree, the bounds of second differences and the first variation of
root 2022 (`IsQuadForm`, `SecondDiffLe`, `firstVar`, `dyadicQuot`), on a real vector space with
no norm.

## What it proves

1. `isQuadForm_zero`, `isQuadForm_nat_smul`, `isQuadForm_inv_nat_smul`: a form of the second
   degree is zero at zero, `n ^ 2` times itself on `n` times a vector and itself over `n ^ 2`
   on a vector divided by `n`.
2. `mixedDiff`, `mixedDiff_comm`, `mixedDiff_zero_left`, `mixedDiff_add_left`: the mixed
   difference `f (b + u + w) - f (b + u) - f (b + w) + f b` over a parallelogram is symmetric
   in its sides and adds up when a side is cut in two.
3. `abs_mixedDiff_nat_smul_le`, `abs_mixedDiff_grid_le`, `abs_mixedDiff_ratio_le`: on a convex
   set, a bound of the mixed difference over every parallelogram with the sides `u`, `w` gives
   `N` times it over the sides `N u`, `w`; for a function with second differences at most a
   form `q` the mixed difference over a parallelogram cut into `N` times `M` cells is at most
   `((M / N) q u + (N / M) q w) / 2`.
4. `sq_mixedDiff_le`, `abs_mixedDiff_le_sqrt`: THE MIXED DIFFERENCE IS AT MOST THE GEOMETRIC
   MEAN OF THE FORMS. `(mixedDiff f b u w) ^ 2 <= q u * q w` for the four corners in the set.
5. `sq_firstVar_sub_firstVar_le`: the first variations of `f` at two points `x`, `y` in a
   direction `w` differ by at most `sqrt (q (y - x) * q w)`.
6. `noLinear`, `abs_noLinear_le`, `abs_noLinear_sub_le`: A TERM WITH NO LINEAR PART.
   `noLinear f x y = f y - f x - firstVar f x (y - x)` is at most `q (y - x) / 2`, and between
   two points `y`, `y'` of the set it changes by at most
   `sqrt (q (y - x) * q (y' - y)) + q (y' - y) / 2`.
7. `firstVar_sub_eq_zero_of_isMinOn`, `sum_noLinear_eq`: the difference of two functions that
   are both least at `x` has the first variation zero at `x`; for a finite family whose sum has
   the first variation zero at `x`, the sum of the terms with no linear part is the increment
   of the sum.

## The field it works towards

In a chart that follows the minimiser of the fibre energy, the change of the chart potential
under a move of a coarse link is the difference of two potentials that are both least at the
centre. It is a sum of local changes, one for each plaquette and each coarse link, and the
linear parts of the local changes cancel in the sum and not term by term. Statement 7 writes
the change as the sum of the local changes with their linear parts removed, and statement 6
gives each of them a supremum and a Lipschitz bound of the second order on the box, from the
bound of its second differences alone. These are the hypotheses under which the decay of the
covariance of two local pickups (root 1195) is summed over the terms. It works towards the
dial share errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through
them, the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every real vector space and every convex set of it; no norm, no dimension and no continuity
enters.
-/

set_option autoImplicit false

namespace Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D

open Filter Topology
open Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D

noncomputable section

/-! ## Section 1. The mixed difference over a parallelogram -/

/-- The mixed difference of `f` over the parallelogram at `b` with the sides `u` and `w`. -/
def mixedDiff {E : Type*} [AddCommGroup E] (f : E → ℝ) (b u w : E) : ℝ :=
  f (b + u + w) - f (b + u) - f (b + w) + f b

/-- The mixed difference is symmetric in the two sides. -/
theorem mixedDiff_comm {E : Type*} [AddCommGroup E] (f : E → ℝ) (b u w : E) :
    mixedDiff f b u w = mixedDiff f b w u := by
  unfold mixedDiff
  rw [add_right_comm b u w]
  ring

/-- The mixed difference over a parallelogram with a side zero. -/
theorem mixedDiff_zero_left {E : Type*} [AddCommGroup E] (f : E → ℝ) (b w : E) :
    mixedDiff f b 0 w = 0 := by
  unfold mixedDiff
  rw [add_zero]
  ring

/-- The mixed difference adds up when the first side is cut in two. -/
theorem mixedDiff_add_left {E : Type*} [AddCommGroup E] (f : E → ℝ) (b u u' w : E) :
    mixedDiff f b (u + u') w = mixedDiff f b u w + mixedDiff f (b + u) u' w := by
  unfold mixedDiff
  rw [← add_assoc b u u']
  ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ## Section 2. A form of the second degree on the multiples of a vector -/

/-- A form of the second degree is zero at the zero vector. -/
theorem isQuadForm_zero {q : E → ℝ} (hq : IsQuadForm q) : q 0 = 0 := by
  have h := hq.half 0
  rw [smul_zero] at h
  linarith

/-- A form of the second degree on a natural multiple of a vector. -/
theorem isQuadForm_nat_smul {q : E → ℝ} (hq : IsQuadForm q) (v : E) (n : ℕ) :
    q ((n : ℝ) • v) = (n : ℝ) ^ 2 * q v := by
  have key : ∀ k : ℕ, q ((k : ℝ) • v) = (k : ℝ) ^ 2 * q v ∧
      q (((k + 1 : ℕ) : ℝ) • v) = ((k + 1 : ℕ) : ℝ) ^ 2 * q v := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [isQuadForm_zero hq]
      · simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hp := hq.para (((k + 1 : ℕ) : ℝ) • v) v
      have e1 : ((k + 1 : ℕ) : ℝ) • v + v = ((k + 1 + 1 : ℕ) : ℝ) • v := by
        push_cast
        module
      have e2 : ((k + 1 : ℕ) : ℝ) • v - v = (k : ℝ) • v := by
        push_cast
        module
      rw [e1, e2, ih.1, ih.2] at hp
      push_cast at hp ⊢
      linear_combination hp
  exact (key n).1

/-- A form of the second degree on a vector divided by a natural number. -/
theorem isQuadForm_inv_nat_smul {q : E → ℝ} (hq : IsQuadForm q) (v : E) {n : ℕ} (hn : 0 < n) :
    q ((1 / (n : ℝ)) • v) = q v / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := isQuadForm_nat_smul hq ((1 / (n : ℝ)) • v) n
  rw [smul_smul, mul_one_div_cancel hn', one_smul] at h
  rw [eq_div_iff (pow_ne_zero 2 hn'), h]
  ring

/-! ## Section 3. The mixed difference over a parallelogram cut into cells -/

/-- **The first side cut into `N` parts.** On a convex set, a bound of the mixed difference
    over every parallelogram with the sides `u`, `w` gives `N` times it over the sides `N u`,
    `w`. -/
theorem abs_mixedDiff_nat_smul_le {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {u w : E} {c : ℝ}
    (hc : ∀ b : E, b ∈ S → b + u ∈ S → b + w ∈ S → b + u + w ∈ S → |mixedDiff f b u w| ≤ c)
    (N : ℕ) : ∀ b : E, b ∈ S → b + (N : ℝ) • u ∈ S → b + w ∈ S → b + (N : ℝ) • u + w ∈ S →
      |mixedDiff f b ((N : ℝ) • u) w| ≤ (N : ℝ) * c := by
  induction N with
  | zero =>
    intro b _ _ _ _
    simp [mixedDiff_zero_left]
  | succ N ih =>
    intro b h0 h1 h2 h3
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hne : (N : ℝ) + 1 ≠ 0 := hN1.ne'
    have hsplit : ((N + 1 : ℕ) : ℝ) • u = (N : ℝ) • u + u := by
      push_cast
      module
    have ht : (N : ℝ) / ((N : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hN0 hN1.le, (div_le_one hN1).mpr (by linarith)⟩
    have hsm : ((N : ℝ) / ((N : ℝ) + 1)) • (((N + 1 : ℕ) : ℝ) • u) = (N : ℝ) • u := by
      rw [smul_smul]
      congr 1
      push_cast
      field_simp
    -- the two points that cut the parallelogram
    have m1 : b + (N : ℝ) • u ∈ S := by
      have h := hS.add_smul_mem h0 h1 ht
      rwa [hsm] at h
    have m2 : b + (N : ℝ) • u + w ∈ S := by
      have h3' : b + w + ((N + 1 : ℕ) : ℝ) • u ∈ S := by
        rwa [add_right_comm] at h3
      have h := hS.add_smul_mem h2 h3' ht
      rw [hsm] at h
      rwa [add_right_comm]
    have e : b + (N : ℝ) • u + u = b + ((N + 1 : ℕ) : ℝ) • u := by
      rw [hsplit, add_assoc]
    have a1 := ih b h0 m1 h2 m2
    have a2 := hc (b + (N : ℝ) • u) m1 (by rw [e]; exact h1) m2 (by rw [e]; exact h3)
    rw [hsplit, mixedDiff_add_left]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- **The parallelogram cut into `N` times `M` cells.** For a function with second differences
    at most the form `q` on a convex set. -/
theorem abs_mixedDiff_grid_le {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {b u w : E} (N M : ℕ) (h0 : b ∈ S) (h1 : b + (N : ℝ) • u ∈ S)
    (h2 : b + (M : ℝ) • w ∈ S) (h3 : b + (N : ℝ) • u + (M : ℝ) • w ∈ S) :
    |mixedDiff f b ((N : ℝ) • u) ((M : ℝ) • w)| ≤ (N : ℝ) * ((M : ℝ) * ((q u + q w) / 2)) := by
  have inner : ∀ b' : E, b' ∈ S → b' + u ∈ S → b' + (M : ℝ) • w ∈ S →
      b' + u + (M : ℝ) • w ∈ S →
      |mixedDiff f b' u ((M : ℝ) • w)| ≤ (M : ℝ) * ((q u + q w) / 2) := by
    intro b' k0 k1 k2 k3
    rw [mixedDiff_comm]
    refine abs_mixedDiff_nat_smul_le hS (u := w) (w := u) (c := (q u + q w) / 2) ?_ M b' k0 k2
      k1 ?_
    · intro b'' l0 l1 l2 l3
      have h := abs_cross_le hq hf l0 l1 l2 l3
      rw [add_comm (q w) (q u)] at h
      exact h
    · rwa [add_right_comm]
  exact abs_mixedDiff_nat_smul_le hS inner N b h0 h1 h2 h3

/-- **The bound with the ratio of the two numbers of cells.** -/
theorem abs_mixedDiff_ratio_le {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {b u w : E} {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (h0 : b ∈ S)
    (h1 : b + u ∈ S) (h2 : b + w ∈ S) (h3 : b + u + w ∈ S) :
    |mixedDiff f b u w| ≤ ((M : ℝ) / (N : ℝ) * q u + (N : ℝ) / (M : ℝ) * q w) / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have eu : (N : ℝ) • ((1 / (N : ℝ)) • u) = u := by
    rw [smul_smul, mul_one_div_cancel hN', one_smul]
  have ew : (M : ℝ) • ((1 / (M : ℝ)) • w) = w := by
    rw [smul_smul, mul_one_div_cancel hM', one_smul]
  have key := abs_mixedDiff_grid_le hS hq hf (b := b) (u := (1 / (N : ℝ)) • u)
    (w := (1 / (M : ℝ)) • w) N M h0 (by rwa [eu]) (by rwa [ew]) (by rwa [eu, ew])
  rw [eu, ew, isQuadForm_inv_nat_smul hq u hN, isQuadForm_inv_nat_smul hq w hM] at key
  refine key.trans (le_of_eq ?_)
  field_simp

/-! ## Section 4. The geometric mean of the forms -/

/-- **The mixed difference is at most the geometric mean of the forms of the two sides.** For a
    function with second differences at most the form `q` on a convex set that holds the four
    corners of the parallelogram. -/
theorem sq_mixedDiff_le {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {b u w : E} (h0 : b ∈ S) (h1 : b + u ∈ S) (h2 : b + w ∈ S)
    (h3 : b + u + w ∈ S) : mixedDiff f b u w ^ 2 ≤ q u * q w := by
  have hx0 : 0 ≤ |mixedDiff f b u w| := abs_nonneg _
  have hA : 0 ≤ q u := hq.nonneg u
  have hB : 0 ≤ q w := hq.nonneg w
  -- the inequality at every rational number
  have hrat : ∀ r : ℚ, 0 ≤ q w * ((r : ℝ) * (r : ℝ)) +
      -(2 * |mixedDiff f b u w|) * (r : ℝ) + q u := by
    intro r
    rcases le_or_gt r 0 with hr | hr
    · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
      nlinarith [mul_nonneg hB (mul_self_nonneg (r : ℝ)),
        mul_nonneg hx0 (neg_nonneg.mpr hr')]
    · have hnum : 0 < r.num := Rat.num_pos.mpr hr
      obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hnum.le
      have hNpos : 0 < N := by
        have h : (0 : ℤ) < (N : ℤ) := hN ▸ hnum
        exact_mod_cast h
      have hMpos : 0 < r.den := r.den_pos
      have hr_eq : (r : ℝ) = (N : ℝ) / (r.den : ℝ) := by
        rw [Rat.cast_def, hN, Int.cast_natCast]
      have key := abs_mixedDiff_ratio_le hS hq hf hNpos hMpos h0 h1 h2 h3
      have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hM' : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr hMpos
      have hpos : (0 : ℝ) < (N : ℝ) / (r.den : ℝ) := div_pos hN' hM'
      have h2' := mul_le_mul_of_nonneg_right key
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
      have e : (((r.den : ℝ) / (N : ℝ) * q u + (N : ℝ) / (r.den : ℝ) * q w) / 2) *
          (2 * ((N : ℝ) / (r.den : ℝ))) =
          q u + q w * (((N : ℝ) / (r.den : ℝ)) * ((N : ℝ) / (r.den : ℝ))) := by
        field_simp
      rw [e] at h2'
      rw [hr_eq]
      linarith
  -- at every real number, by the density of the rational numbers
  have hreal : ∀ t : ℝ, 0 ≤ q w * (t * t) + -(2 * |mixedDiff f b u w|) * t + q u := by
    intro t
    refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun t : ℝ ↦
      0 ≤ q w * (t * t) + -(2 * |mixedDiff f b u w|) * t + q u) t ?_ hrat
    exact isClosed_le continuous_const (by fun_prop)
  have hd := discrim_le_zero hreal
  rw [discrim] at hd
  have hsq : mixedDiff f b u w ^ 2 = |mixedDiff f b u w| ^ 2 := (sq_abs _).symm
  rw [hsq]
  nlinarith [hd]

/-- The mixed difference is at most the square root of the product of the forms. -/
theorem abs_mixedDiff_le_sqrt {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {b u w : E} (h0 : b ∈ S) (h1 : b + u ∈ S) (h2 : b + w ∈ S)
    (h3 : b + u + w ∈ S) : |mixedDiff f b u w| ≤ Real.sqrt (q u * q w) :=
  Real.abs_le_sqrt (sq_mixedDiff_le hS hq hf h0 h1 h2 h3)

/-! ## Section 5. The first variations at two points -/

/-- **The first variations at two points differ by at most the geometric mean of the forms** of
    the difference of the points and of the direction. -/
theorem sq_firstVar_sub_firstVar_le {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ}
    (hq : IsQuadForm q) (hf : SecondDiffLe S f q) {x y w : E} (hx : x ∈ S) (hy : y ∈ S)
    (hxw : x + w ∈ S) (hyw : y + w ∈ S) :
    (firstVar f y w - firstVar f x w) ^ 2 ≤ q (y - x) * q w := by
  have hxn := add_half_pow_smul_mem hS hx hxw
  have hyn := add_half_pow_smul_mem hS hy hyw
  have tx := tendsto_dyadicQuot hq hf hx hxn
  have ty := tendsto_dyadicQuot hq hf hy hyn
  have hxy : x + (y - x) = y := by abel
  have key : ∀ n : ℕ, (dyadicQuot f y w n - dyadicQuot f x w n) ^ 2 ≤ q (y - x) * q w := by
    intro n
    have e : dyadicQuot f y w n - dyadicQuot f x w n =
        2 ^ n * mixedDiff f x (y - x) (((1 / 2 : ℝ) ^ n) • w) := by
      unfold dyadicQuot mixedDiff
      rw [hxy]
      ring
    have c := sq_mixedDiff_le hS hq hf (b := x) (u := y - x) (w := ((1 / 2 : ℝ) ^ n) • w) hx
      (by rw [hxy]; exact hy) (hxn n) (by rw [hxy]; exact hyn n)
    rw [isQuadForm_half_pow hq w n] at c
    have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h4pos : (0 : ℝ) < 4 ^ n := by positivity
    rw [e, mul_pow, h4]
    calc (4 : ℝ) ^ n * mixedDiff f x (y - x) (((1 / 2 : ℝ) ^ n) • w) ^ 2
        ≤ 4 ^ n * (q (y - x) * (q w / 4 ^ n)) := mul_le_mul_of_nonneg_left c h4pos.le
      _ = q (y - x) * q w := by field_simp
  exact le_of_tendsto' ((ty.sub tx).pow 2) key

/-! ## Section 6. A term with no linear part -/

/-- `f` less its value and its first variation at `x`: the part of `f` with no linear term at
    `x`. -/
def noLinear (f : E → ℝ) (x y : E) : ℝ := f y - f x - firstVar f x (y - x)

/-- **A term with no linear part is at most half the form.** -/
theorem abs_noLinear_le {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |noLinear f x y| ≤ q (y - x) / 2 := by
  have hxy : x + (y - x) = y := by abel
  have h := abs_sub_firstVar_le hq hf hx (add_half_pow_smul_mem hS hx (by rw [hxy]; exact hy))
  rw [hxy] at h
  exact h

/-- **The change of a term with no linear part between two points.** For `x`, `y`, `y'` in a
    convex set that also holds `x + (y' - y) / 2`. -/
theorem abs_noLinear_sub_le {S : Set E} (hS : Convex ℝ S) {f q : E → ℝ} (hq : IsQuadForm q)
    (hf : SecondDiffLe S f q) {x y y' : E} (hx : x ∈ S) (hy : y ∈ S) (hy' : y' ∈ S)
    (hmid : x + (1 / 2 : ℝ) • (y' - y) ∈ S) :
    |noLinear f x y' - noLinear f x y| ≤
      Real.sqrt (q (y - x) * q (y' - y)) + q (y' - y) / 2 := by
  have e1 : x + (y - x) = y := by abel
  have e2 : x + (y' - x) = y' := by abel
  have e3 : y + (y' - y) = y' := by abel
  have hsplit : (1 / 2 : ℝ) • (y' - x) = (1 / 2 : ℝ) • (y - x) + (1 / 2 : ℝ) • (y' - y) := by
    rw [← smul_add]
    congr 1
    abel
  have hxu : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (y - x) ∈ S :=
    add_half_pow_smul_mem hS hx (by rw [e1]; exact hy)
  have hxu' : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (y' - x) ∈ S :=
    add_half_pow_smul_mem hS hx (by rw [e2]; exact hy')
  have hyw : ∀ n : ℕ, y + ((1 / 2 : ℝ) ^ n) • (y' - y) ∈ S :=
    add_half_pow_smul_mem hS hy (by rw [e3]; exact hy')
  -- the halves of the three vectors at `x`
  have hxu2 : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • ((1 / 2 : ℝ) • (y - x)) ∈ S :=
    add_half_pow_smul_mem hS hx (by simpa using hxu 1)
  have hxh2 : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • ((1 / 2 : ℝ) • (y' - y)) ∈ S :=
    add_half_pow_smul_mem hS hx hmid
  have hxs2 : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) •
      ((1 / 2 : ℝ) • (y - x) + (1 / 2 : ℝ) • (y' - y)) ∈ S := by
    rw [← hsplit]
    exact add_half_pow_smul_mem hS hx (by simpa using hxu' 1)
  -- the first variations at `x`
  have a1 := firstVar_half hq hf hx hxu'
  have a2 := firstVar_half hq hf hx hxu
  have a3 := firstVar_add hq hf hx hxu2 hxh2 hxs2
  rw [← hsplit, a1, a2] at a3
  -- the increment along `y' - y` at `y`
  have b1 := abs_sub_firstVar_le hq hf hy hyw
  rw [e3] at b1
  have b2 := firstVar_half hq hf hy hyw
  -- the first variations at `y` and at `x` along the half
  have hyh : y + (1 / 2 : ℝ) • (y' - y) ∈ S := by simpa using hyw 1
  have c1 := sq_firstVar_sub_firstVar_le hS hq hf (w := (1 / 2 : ℝ) • (y' - y)) hx hy hmid hyh
  rw [hq.half] at c1
  have c2 : |2 * firstVar f y ((1 / 2 : ℝ) • (y' - y)) -
      2 * firstVar f x ((1 / 2 : ℝ) • (y' - y))| ≤ Real.sqrt (q (y - x) * q (y' - y)) := by
    refine Real.abs_le_sqrt ?_
    nlinarith [c1]
  have hval : noLinear f x y' - noLinear f x y =
      (f y' - f y - firstVar f y (y' - y)) +
        (2 * firstVar f y ((1 / 2 : ℝ) • (y' - y)) -
          2 * firstVar f x ((1 / 2 : ℝ) • (y' - y))) := by
    unfold noLinear
    linarith [a3, b2]
  rw [hval]
  exact (abs_add_le _ _).trans (by linarith [b1, c2])

/-! ## Section 7. Two functions least at one point, and sums of terms -/

/-- **The difference of two functions that are both least at `x` has the first variation zero
    at `x`.** -/
theorem firstVar_sub_eq_zero_of_isMinOn {S : Set E} {f g qf qg : E → ℝ} (hqf : IsQuadForm qf)
    (hqg : IsQuadForm qg) (hf : SecondDiffLe S f qf) (hg : SecondDiffLe S g qg) {x v : E}
    (hx : x ∈ S) (hp : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • v ∈ S)
    (hn : ∀ n : ℕ, x + ((1 / 2 : ℝ) ^ n) • (-v) ∈ S)
    (hfmin : ∀ y ∈ S, f x ≤ f y) (hgmin : ∀ y ∈ S, g x ≤ g y) :
    firstVar (fun y ↦ f y - g y) x v = 0 := by
  rw [firstVar_sub_fun hqf hqg hf hg hx hp, firstVar_eq_zero_of_isMinOn hqf hf hx hp hn hfmin,
    firstVar_eq_zero_of_isMinOn hqg hg hx hp hn hgmin, sub_zero]

/-- **The sum of the terms with no linear part is the increment of the sum**, for a finite
    family whose sum has the first variation zero at `x`. -/
theorem sum_noLinear_eq {ι : Type*} (s : Finset ι) {S : Set E} (hS : Convex ℝ S)
    {f q : ι → E → ℝ} (hq : ∀ i ∈ s, IsQuadForm (q i))
    (hf : ∀ i ∈ s, SecondDiffLe S (f i) (q i)) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (h0 : firstVar (fun z ↦ ∑ i ∈ s, f i z) x (y - x) = 0) :
    ∑ i ∈ s, noLinear (f i) x y = (∑ i ∈ s, f i y) - ∑ i ∈ s, f i x := by
  have hxy : x + (y - x) = y := by abel
  have hv := add_half_pow_smul_mem hS hx (by rw [hxy]; exact hy)
  have h1 := firstVar_sum_fun s hq hf hx hv
  rw [h0] at h1
  unfold noLinear
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h1, sub_zero]

end

end Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D
