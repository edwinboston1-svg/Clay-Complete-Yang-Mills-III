/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
/-!
# The four points of a parallelogram are a ring with a size that weighs their differences

Namespace `Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D`.

## What it binds

Four values `q 0, q 1, q 2, q 3`, the corners of a parallelogram: `q 1` is `q 0` moved in the first
direction, `q 2` is `q 0` moved in the second one, `q 3` is moved in both. `firstOf` and `secondOf`
are the larger of the two differences in a direction and `cross q = q 0 - q 1 - q 2 + q 3` is the
second difference. For weights `a` and `b` the size of the four points is
`fourSize a b q = topOf q + a firstOf q + b secondOf q + a b ‖cross q‖`.

## What it proves

1. `RingSize`: a size on a ring; `size_mul_sub_one_le`, `size_conj_sub_one_le`, `pow_one_add_le`: a
   product and a conjugate beside one.
2. `Order2`, `order2_letter`, `order2_inv`, `order2_mul`, `majorant_le`: A WORD TO THE SECOND ORDER
   in a ring with a size: a word of `m` letters of the size `s` beside one is one and the sum of its
   letters less one, up to `5 (m s) ^ 2`.
3. `norm_cross_mul_le`: THE RULE OF LEIBNIZ FOR THE SECOND DIFFERENCE.
4. `ringSize_fourSize`: THE SIZE OF FOUR POINTS IS A SIZE ON THEIR RING: it takes products to at
   most products.

## The proof

The second difference of a product is the sum of four products: a value with a second difference,
twice a first difference with one in the other direction, and a second difference with a value. All
of them stand in the product of the two sizes.

## The row

An estimate for words near one that uses the laws of a size alone holds in this ring, and there it
is one estimate for the values of four fields, their first differences and their second difference.
The second difference of a function of fields at four nearby fields is what the exchange of parts of
two pairs, the second derivative at a clean field and the lifts of a step ask of the action of a
level.

## The constants at the values the hypotheses force

There is no constant in 3 and 4. The weights are free: with `a` and `b` the inverses of the first
differences of the letters, times the length of the words, all walks have a bounded size.

## The controls

With `a = b = 0` the size is the largest of the four norms. The forged claim leaves the products of
the first differences out of 3; four real numbers refute it.

## The field it works towards

The second derivative of the action of a level at a clean field, and with it the exchange of
outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`RingSize`; `size_sub_le`; `size_sum_le`; `size_le_one_add`; `size_mul_sub_one_le`;
`size_conj_sub_one_le`; `pow_one_add_le`; `size_inv_add_le`; `Order2`; `order2_one`;
`order2_letter`; `order2_inv`; `order2_mul`; `majorant_le`; `topOf`; `firstOf`; `secondOf`; `cross`;
`fourSize`; `topOf_nonneg`; `firstOf_nonneg`; `secondOf_nonneg`; `norm_le_topOf`; `topOf_le`;
`topOf_le_fourSize`; `first_le_fourSize`; `second_le_fourSize`; `cross_le_fourSize`;
`fourSize_nonneg`; `fourSize_le`; `topOf_add_le`; `firstOf_add_le`; `secondOf_add_le`; `cross_add`;
`fourSize_add_le`; `fourSize_neg`; `fourSize_zero`; `firstOf_mul_le`; `secondOf_mul_le`;
`norm_cross_mul_le`; `topOf_mul_le`; `ringSize_fourSize`.

## The domain of the statements

Section 1: every ring with a real function that has the laws of a size. Section 2: every normed
group and every normed ring in which one has the norm one, all weights that are not negative.
-/

set_option autoImplicit false

namespace Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D



noncomputable section

open Finset

/-! ## Section 1. Sizes of the elements of a ring, and words near one -/

section Words

variable {M : Type*} [Ring M]

/-- **A SIZE ON A RING**: it is not negative, takes sums to at most sums and products to at most
    products, does not see a sign, and is at most one at the unit. -/
structure RingSize (N : M → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  add : ∀ x y, N (x + y) ≤ N x + N y
  neg : ∀ x, N (-x) = N x
  mul : ∀ x y, N (x * y) ≤ N x * N y
  one : N 1 ≤ 1

variable {N : M → ℝ}

theorem size_sub_le (h : RingSize N) (x y : M) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg, ← h.neg y]
  exact h.add x (-y)

theorem size_sum_le (h : RingSize N) {ι : Type*} (s : Finset ι) (f : ι → M) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, h.zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h.add _ _).trans (add_le_add le_rfl ih)

theorem size_le_one_add (h : RingSize N) (x : M) : N x ≤ 1 + N (x - 1) := by
  have h1 := h.add 1 (x - 1)
  rw [add_sub_cancel] at h1
  linarith only [h1, h.one]

/-- The size of a product beside one. -/
theorem size_mul_sub_one_le (h : RingSize N) (x y : M) :
    N (x * y - 1) ≤ (1 + N (x - 1)) * (1 + N (y - 1)) - 1 := by
  have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
  rw [e]
  have h1 := h.add ((x - 1) * (y - 1) + (x - 1)) (y - 1)
  have h2 := h.add ((x - 1) * (y - 1)) (x - 1)
  have h3 := h.mul (x - 1) (y - 1)
  linarith only [h1, h2, h3]

/-- **A CONJUGATE BESIDE ONE**: the losses are the sizes of the two factors. -/
theorem size_conj_sub_one_le (h : RingSize N) {p q c : M} (hpq : p * q = 1) {k : ℝ} (hp : N p ≤ k)
    (hq : N q ≤ k) : N (p * c * q - 1) ≤ k ^ 2 * N (c - 1) := by
  have e : p * c * q - 1 = p * (c - 1) * q := by
    rw [mul_sub, mul_one, sub_mul, hpq]
  have hk : 0 ≤ k := (h.nonneg p).trans hp
  rw [e]
  calc N (p * (c - 1) * q) ≤ N (p * (c - 1)) * N q := h.mul _ _
    _ ≤ k * N (c - 1) * k := by
      refine mul_le_mul ?_ hq (h.nonneg q) (mul_nonneg hk (h.nonneg _))
      exact (h.mul p (c - 1)).trans (mul_le_mul_of_nonneg_right hp (h.nonneg _))
    _ = k ^ 2 * N (c - 1) := by ring

/-- A power of `1 + x` with `n x ≤ 1` is at most `1 + 2 n x`. -/
theorem pow_one_add_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : (n : ℝ) * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + 2 * (n * x) := by
  have h1 : (1 + x) ^ n ≤ Real.exp (n * x) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith only [hx]) ?_ n
    have h := Real.add_one_le_exp x
    linarith only [h]
  have h0 : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := (n : ℝ) * x) (by rwa [abs_of_nonneg h0])
  have h3 := (abs_le.mp h2).2
  have h4 : ((n : ℝ) * x) ^ 2 ≤ n * x := by
    rw [sq]
    exact mul_le_of_le_one_left h0 hn
  linarith only [h1, h3, h4]

/-- **AN ELEMENT AND ITS INVERSE BESIDE ONE**: their sum is of the second order. -/
theorem size_inv_add_le (h : RingSize N) {x y : M} (hxy : x * y = 1) :
    N (y - 1 + (x - 1)) ≤ N (x - 1) * N (y - 1) := by
  have e : y - 1 + (x - 1) = -((x - 1) * (y - 1)) := by
    have h1 : (x - 1) * (y - 1) = x * y - x - y + 1 := by noncomm_ring
    rw [h1, hxy]
    abel
  rw [e, h.neg]
  exact h.mul _ _

/-- **A WORD TO THE SECOND ORDER IN A RING**: `g` is a word of `m` letters of the size `s` beside
    one, `g'` the word that undoes it, and `v` the sum of the letters less one, with their signs.
    The majorant of a letter is `1 + s + s ^ 2`, since an inverse letter is one less the letter up
    to the square. -/
structure Order2 (N : M → ℝ) (s : ℝ) (m : ℕ) (g g' v : M) : Prop where
  near : N (g - 1) ≤ (1 + s + s ^ 2) ^ m - 1
  near' : N (g' - 1) ≤ (1 + s + s ^ 2) ^ m - 1
  out : N (g - 1 - v) ≤ (1 + s + s ^ 2) ^ m - 1 - m * s
  back : N (g' - 1 + v) ≤ (1 + s + s ^ 2) ^ m - 1 - m * s

variable {s : ℝ} {m m' : ℕ} {g g' v k k' u : M}

theorem order2_one (h : RingSize N) (s : ℝ) : Order2 N s 0 1 1 0 := by
  have h1 : N ((1 : M) - 1) = 0 := by rw [sub_self, h.zero]
  have h2 : (1 + s + s ^ 2) ^ 0 - 1 - ((0 : ℕ) : ℝ) * s = 0 := by
    rw [pow_zero, sub_self, Nat.cast_zero, zero_mul, sub_zero]
  have h3 : (1 + s + s ^ 2) ^ 0 - 1 = 0 := by rw [pow_zero, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h3]
  · rw [h1, h3]
  · rw [sub_zero, h1, h2]
  · rw [add_zero, h1, h2]

theorem order2_letter (h : RingSize N) (h1 : g * g' = 1) (hg : N (g - 1) ≤ s)
    (hg' : N (g' - 1) ≤ s) : Order2 N s 1 g g' (g - 1) := by
  have hs : 0 ≤ s := (h.nonneg _).trans hg
  have h2 := size_inv_add_le h h1
  have h3 : N (g - 1) * N (g' - 1) ≤ s * s := mul_le_mul hg hg' (h.nonneg _) hs
  have h4 := sq_nonneg s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_one]
    linarith only [hg, h4]
  · rw [pow_one]
    linarith only [hg', h4]
  · rw [sub_self, h.zero, pow_one, Nat.cast_one]
    linarith only [h4]
  · rw [pow_one, Nat.cast_one]
    linarith only [h2, h3]

theorem order2_inv (hg : Order2 N s m g g' v) : Order2 N s m g' g (-v) where
  near := hg.near'
  near' := hg.near
  out := by
    rw [sub_neg_eq_add]
    exact hg.back
  back := by
    rw [← sub_eq_add_neg]
    exact hg.out

/-- **THE PRODUCT OF TWO WORDS** has the majorant of the word of all their letters. -/
theorem order2_mul (h : RingSize N) (hg : Order2 N s m g g' v) (hk : Order2 N s m' k k' u) :
    Order2 N s (m + m') (g * k) (k' * g') (v + u) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + s + s ^ 2) ^ m := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + s + s ^ 2) ^ m' := ⟨_, rfl⟩
  have eXY : (1 + s + s ^ 2) ^ (m + m') = X * Y := by rw [pow_add, hX, hY]
  have g1 := hg.near
  have g2 := hg.near'
  have g3 := hg.out
  have g4 := hg.back
  have k1 := hk.near
  have k2 := hk.near'
  have k3 := hk.out
  have k4 := hk.back
  rw [← hX] at g1 g2 g3 g4
  rw [← hY] at k1 k2 k3 k4
  have hX1 : 0 ≤ X - 1 := (h.nonneg _).trans g1
  have hY1 : 0 ≤ Y - 1 := (h.nonneg _).trans k1
  have p1 : N ((g - 1) * (k - 1)) ≤ (X - 1) * (Y - 1) :=
    (h.mul _ _).trans (mul_le_mul g1 k1 (h.nonneg _) hX1)
  have p2 : N ((k' - 1) * (g' - 1)) ≤ (Y - 1) * (X - 1) :=
    (h.mul _ _).trans (mul_le_mul k2 g2 (h.nonneg _) hY1)
  have c1 : ((m + m' : ℕ) : ℝ) * s = m * s + m' * s := by
    rw [Nat.cast_add, add_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : g * k - 1 = (g - 1) * (k - 1) + (g - 1) + (k - 1) := by noncomm_ring
    rw [e, eXY]
    have q1 := h.add ((g - 1) * (k - 1) + (g - 1)) (k - 1)
    have q2 := h.add ((g - 1) * (k - 1)) (g - 1)
    linarith only [q1, q2, p1, g1, k1]
  · have e : k' * g' - 1 = (k' - 1) * (g' - 1) + (k' - 1) + (g' - 1) := by noncomm_ring
    rw [e, eXY]
    have q1 := h.add ((k' - 1) * (g' - 1) + (k' - 1)) (g' - 1)
    have q2 := h.add ((k' - 1) * (g' - 1)) (k' - 1)
    linarith only [q1, q2, p2, g2, k2]
  · have e : g * k - 1 - (v + u) = (g - 1) * (k - 1) + (g - 1 - v) + (k - 1 - u) := by
      noncomm_ring
    rw [e, eXY, c1]
    have q1 := h.add ((g - 1) * (k - 1) + (g - 1 - v)) (k - 1 - u)
    have q2 := h.add ((g - 1) * (k - 1)) (g - 1 - v)
    linarith only [q1, q2, p1, g3, k3]
  · have e : k' * g' - 1 + (v + u) = (k' - 1) * (g' - 1) + (k' - 1 + u) + (g' - 1 + v) := by
      noncomm_ring
    rw [e, eXY, c1]
    have q1 := h.add ((k' - 1) * (g' - 1) + (k' - 1 + u)) (g' - 1 + v)
    have q2 := h.add ((k' - 1) * (g' - 1)) (k' - 1 + u)
    linarith only [q1, q2, p2, g4, k4]

/-- The majorant of a word of `m` letters with `m s` at most one half. -/
theorem majorant_le (hs : 0 ≤ s) (hm : (m : ℝ) * s ≤ 1 / 2) :
    (1 + s + s ^ 2) ^ m - 1 ≤ 4 * (m * s) ∧
      (1 + s + s ^ 2) ^ m - 1 - m * s ≤ 5 * (m * s) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, pow_zero, Nat.cast_zero, zero_mul]
    norm_num
  have h1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr h0
  have hx0 : 0 ≤ s + s ^ 2 := by positivity
  have hs1 : s ≤ m * s := le_mul_of_one_le_left hs h1
  have hs2 : s ≤ 1 := by linarith only [hs1, hm]
  obtain ⟨y, hy⟩ : ∃ y, y = (m : ℝ) * s := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  obtain ⟨z, hz⟩ : ∃ z, z = (m : ℝ) * (s + s ^ 2) := ⟨_, rfl⟩
  have e1 : z = y + y * s := by
    rw [hz, hy]
    ring
  have hys : y * s ≤ y * y := by
    refine mul_le_mul_of_nonneg_left ?_ hy0
    rw [hy]
    exact hs1
  have hyy : y * y ≤ 1 / 2 * y := mul_le_mul_of_nonneg_right (by rw [hy]; exact hm) hy0
  have hys0 : 0 ≤ y * s := mul_nonneg hy0 hs
  have hz0 : 0 ≤ z := by linarith only [e1, hy0, hys0]
  have hz2 : z ≤ 2 * y := by linarith only [e1, hys, hyy, hy0]
  have hz1 : z ≤ 1 := by
    have h2 : y ≤ 1 / 2 := by
      rw [hy]
      exact hm
    linarith only [hz2, h2]
  have h2 : (1 + s + s ^ 2) ^ m ≤ Real.exp z := by
    rw [hz, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith only [hx0]) ?_ m
    have h := Real.add_one_le_exp (s + s ^ 2)
    linarith only [h]
  have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := z)
    (by rwa [abs_of_nonneg hz0]))).2
  have h4 : z ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hz0 hz2 2
  rw [← hy]
  constructor
  · linarith only [h2, h3, h4, hz2, hyy, hy0]
  · linarith only [h2, h3, h4, e1, hys]

end Words

/-! ## Section 2. Four points of a parallelogram with weights for their differences -/

section Four

variable {E : Type*} [NormedAddCommGroup E]

/-- The largest of the four values. -/
def topOf (q : Fin 4 → E) : ℝ := max (max ‖q 0‖ ‖q 1‖) (max ‖q 2‖ ‖q 3‖)

/-- The two differences in the first direction: from the first to the second point and from the
    third to the fourth. -/
def firstOf (q : Fin 4 → E) : ℝ := max ‖q 1 - q 0‖ ‖q 3 - q 2‖

/-- The two differences in the second direction. -/
def secondOf (q : Fin 4 → E) : ℝ := max ‖q 2 - q 0‖ ‖q 3 - q 1‖

/-- **THE SECOND DIFFERENCE** of four points. -/
def cross {F : Type*} [AddCommGroup F] (q : Fin 4 → F) : F := q 0 - q 1 - q 2 + q 3

/-- **THE SIZE OF FOUR POINTS** with the weights `a` and `b` of the two directions. -/
def fourSize (a b : ℝ) (q : Fin 4 → E) : ℝ :=
  topOf q + a * firstOf q + b * secondOf q + a * b * ‖cross q‖

theorem topOf_nonneg (q : Fin 4 → E) : 0 ≤ topOf q :=
  (norm_nonneg (q 0)).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem firstOf_nonneg (q : Fin 4 → E) : 0 ≤ firstOf q :=
  (norm_nonneg (q 1 - q 0)).trans (le_max_left _ _)

theorem secondOf_nonneg (q : Fin 4 → E) : 0 ≤ secondOf q :=
  (norm_nonneg (q 2 - q 0)).trans (le_max_left _ _)

theorem norm_le_topOf (q : Fin 4 → E) (i : Fin 4) : ‖q i‖ ≤ topOf q := by
  unfold topOf
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem topOf_le {q : Fin 4 → E} {s : ℝ} (h : ∀ i, ‖q i‖ ≤ s) : topOf q ≤ s :=
  max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

variable {a b : ℝ}

theorem topOf_le_fourSize (ha : 0 ≤ a) (hb : 0 ≤ b) (q : Fin 4 → E) : topOf q ≤ fourSize a b q := by
  have h1 := mul_nonneg ha (firstOf_nonneg q)
  have h2 := mul_nonneg hb (secondOf_nonneg q)
  have h3 := mul_nonneg (mul_nonneg ha hb) (norm_nonneg (cross q))
  unfold fourSize
  linarith only [h1, h2, h3]

theorem first_le_fourSize (ha : 0 ≤ a) (hb : 0 ≤ b) (q : Fin 4 → E) :
    a * firstOf q ≤ fourSize a b q := by
  have h1 := topOf_nonneg q
  have h2 := mul_nonneg hb (secondOf_nonneg q)
  have h3 := mul_nonneg (mul_nonneg ha hb) (norm_nonneg (cross q))
  unfold fourSize
  linarith only [h1, h2, h3]

theorem second_le_fourSize (ha : 0 ≤ a) (hb : 0 ≤ b) (q : Fin 4 → E) :
    b * secondOf q ≤ fourSize a b q := by
  have h1 := topOf_nonneg q
  have h2 := mul_nonneg ha (firstOf_nonneg q)
  have h3 := mul_nonneg (mul_nonneg ha hb) (norm_nonneg (cross q))
  unfold fourSize
  linarith only [h1, h2, h3]

theorem cross_le_fourSize (ha : 0 ≤ a) (hb : 0 ≤ b) (q : Fin 4 → E) :
    a * b * ‖cross q‖ ≤ fourSize a b q := by
  have h1 := topOf_nonneg q
  have h2 := mul_nonneg ha (firstOf_nonneg q)
  have h3 := mul_nonneg hb (secondOf_nonneg q)
  unfold fourSize
  linarith only [h1, h2, h3]

theorem fourSize_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (q : Fin 4 → E) : 0 ≤ fourSize a b q :=
  (topOf_nonneg q).trans (topOf_le_fourSize ha hb q)

/-- The size of four points from bounds of the values and of the differences. -/
theorem fourSize_le (ha : 0 ≤ a) (hb : 0 ≤ b) {q : Fin 4 → E} {s u v w : ℝ} (h : ∀ i, ‖q i‖ ≤ s)
    (h1 : ‖q 1 - q 0‖ ≤ u) (h1' : ‖q 3 - q 2‖ ≤ u) (h2 : ‖q 2 - q 0‖ ≤ v) (h2' : ‖q 3 - q 1‖ ≤ v)
    (h3 : ‖cross q‖ ≤ w) : fourSize a b q ≤ s + a * u + b * v + a * b * w :=
  add_le_add (add_le_add (add_le_add (topOf_le h) (mul_le_mul_of_nonneg_left (max_le h1 h1') ha))
    (mul_le_mul_of_nonneg_left (max_le h2 h2') hb))
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hb))

theorem topOf_add_le (p q : Fin 4 → E) : topOf (p + q) ≤ topOf p + topOf q :=
  topOf_le fun i ↦ (norm_add_le (p i) (q i)).trans
    (add_le_add (norm_le_topOf p i) (norm_le_topOf q i))

theorem firstOf_add_le (p q : Fin 4 → E) : firstOf (p + q) ≤ firstOf p + firstOf q := by
  refine max_le ?_ ?_
  · have e : (p + q) 1 - (p + q) 0 = p 1 - p 0 + (q 1 - q 0) := by
      rw [Pi.add_apply, Pi.add_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have e : (p + q) 3 - (p + q) 2 = p 3 - p 2 + (q 3 - q 2) := by
      rw [Pi.add_apply, Pi.add_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem secondOf_add_le (p q : Fin 4 → E) : secondOf (p + q) ≤ secondOf p + secondOf q := by
  refine max_le ?_ ?_
  · have e : (p + q) 2 - (p + q) 0 = p 2 - p 0 + (q 2 - q 0) := by
      rw [Pi.add_apply, Pi.add_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have e : (p + q) 3 - (p + q) 1 = p 3 - p 1 + (q 3 - q 1) := by
      rw [Pi.add_apply, Pi.add_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem cross_add {F : Type*} [AddCommGroup F] (p q : Fin 4 → F) :
    cross (p + q) = cross p + cross q := by
  unfold cross
  simp only [Pi.add_apply]
  abel

theorem fourSize_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Fin 4 → E) :
    fourSize a b (p + q) ≤ fourSize a b p + fourSize a b q := by
  have h1 := mul_le_mul_of_nonneg_left (firstOf_add_le p q) ha
  have h2 := mul_le_mul_of_nonneg_left (secondOf_add_le p q) hb
  have h3 : ‖cross (p + q)‖ ≤ ‖cross p‖ + ‖cross q‖ := by
    rw [cross_add]
    exact norm_add_le _ _
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hb)
  have h5 := topOf_add_le p q
  unfold fourSize
  linarith only [h1, h2, h4, h5]

theorem fourSize_neg (a b : ℝ) (q : Fin 4 → E) : fourSize a b (-q) = fourSize a b q := by
  have h1 : topOf (-q) = topOf q := by
    unfold topOf
    simp only [Pi.neg_apply, norm_neg]
  have h2 : ∀ i j, ‖(-q) i - (-q) j‖ = ‖q i - q j‖ := fun i j ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, ← norm_neg]
    congr 1
    abel
  have h3 : cross (-q) = -cross q := by
    unfold cross
    simp only [Pi.neg_apply]
    abel
  unfold fourSize firstOf secondOf
  rw [h1, h2, h2, h2, h2, h3, norm_neg]

theorem fourSize_zero (ha : 0 ≤ a) (hb : 0 ≤ b) : fourSize a b (0 : Fin 4 → E) = 0 := by
  have h1 : ∀ i, ‖(0 : Fin 4 → E) i‖ ≤ 0 := fun i ↦ by rw [Pi.zero_apply, norm_zero]
  have h2 : ∀ i j, ‖(0 : Fin 4 → E) i - (0 : Fin 4 → E) j‖ ≤ 0 := fun i j ↦ by
    rw [Pi.zero_apply, Pi.zero_apply, sub_zero, norm_zero]
  have h3 : ‖cross (0 : Fin 4 → E)‖ ≤ 0 := by
    unfold cross
    simp only [Pi.zero_apply, sub_zero, add_zero, norm_zero, le_refl]
  refine le_antisymm ((fourSize_le ha hb h1 (h2 1 0) (h2 3 2) (h2 2 0) (h2 3 1) h3).trans
    (le_of_eq ?_)) (fourSize_nonneg ha hb _)
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]

variable {A : Type*} [NormedRing A]

theorem firstOf_mul_le (p q : Fin 4 → A) :
    firstOf (p * q) ≤ topOf p * firstOf q + firstOf p * topOf q := by
  refine max_le ?_ ?_
  · have e : (p * q) 1 - (p * q) 0 = p 1 * (q 1 - q 0) + (p 1 - p 0) * q 0 := by
      rw [Pi.mul_apply, Pi.mul_apply]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_topOf p 1) (le_max_left _ _)
        (norm_nonneg _) (topOf_nonneg p))
    · exact (norm_mul_le _ _).trans (mul_le_mul (le_max_left _ _) (norm_le_topOf q 0)
        (norm_nonneg _) (firstOf_nonneg p))
  · have e : (p * q) 3 - (p * q) 2 = p 3 * (q 3 - q 2) + (p 3 - p 2) * q 2 := by
      rw [Pi.mul_apply, Pi.mul_apply]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_topOf p 3) (le_max_right _ _)
        (norm_nonneg _) (topOf_nonneg p))
    · exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (norm_le_topOf q 2)
        (norm_nonneg _) (firstOf_nonneg p))

theorem secondOf_mul_le (p q : Fin 4 → A) :
    secondOf (p * q) ≤ topOf p * secondOf q + secondOf p * topOf q := by
  refine max_le ?_ ?_
  · have e : (p * q) 2 - (p * q) 0 = p 2 * (q 2 - q 0) + (p 2 - p 0) * q 0 := by
      rw [Pi.mul_apply, Pi.mul_apply]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_topOf p 2) (le_max_left _ _)
        (norm_nonneg _) (topOf_nonneg p))
    · exact (norm_mul_le _ _).trans (mul_le_mul (le_max_left _ _) (norm_le_topOf q 0)
        (norm_nonneg _) (secondOf_nonneg p))
  · have e : (p * q) 3 - (p * q) 1 = p 3 * (q 3 - q 1) + (p 3 - p 1) * q 1 := by
      rw [Pi.mul_apply, Pi.mul_apply]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_topOf p 3) (le_max_right _ _)
        (norm_nonneg _) (topOf_nonneg p))
    · exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (norm_le_topOf q 1)
        (norm_nonneg _) (secondOf_nonneg p))

/-- **THE RULE OF LEIBNIZ FOR THE SECOND DIFFERENCE.** -/
theorem norm_cross_mul_le (p q : Fin 4 → A) : ‖cross (p * q)‖ ≤ topOf p * ‖cross q‖ +
    firstOf p * secondOf q + secondOf p * firstOf q + ‖cross p‖ * topOf q := by
  have e : cross (p * q) = p 3 * cross q + (p 3 - p 2) * (q 2 - q 0) + (p 3 - p 1) * (q 1 - q 0) +
      cross p * q 0 := by
    unfold cross
    simp only [Pi.mul_apply]
    noncomm_ring
  rw [e]
  have h1 : ‖p 3 * cross q‖ ≤ topOf p * ‖cross q‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_le_topOf p 3) (norm_nonneg _))
  have h2 : ‖(p 3 - p 2) * (q 2 - q 0)‖ ≤ firstOf p * secondOf q :=
    (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
      (firstOf_nonneg p))
  have h3 : ‖(p 3 - p 1) * (q 1 - q 0)‖ ≤ secondOf p * firstOf q :=
    (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
      (secondOf_nonneg p))
  have h4 : ‖cross p * q 0‖ ≤ ‖cross p‖ * topOf q :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_topOf q 0) (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)

theorem topOf_mul_le (p q : Fin 4 → A) : topOf (p * q) ≤ topOf p * topOf q :=
  topOf_le fun i ↦ (norm_mul_le (p i) (q i)).trans
    (mul_le_mul (norm_le_topOf p i) (norm_le_topOf q i) (norm_nonneg _) (topOf_nonneg p))

/-- **THE SIZE OF FOUR POINTS IS A SIZE ON THEIR RING.** So every estimate for words near one in a
    ring with a size holds at once for the values of four fields, for their differences in the two
    directions and for their second difference. -/
theorem ringSize_fourSize [NormOneClass A] (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RingSize (fourSize a b : (Fin 4 → A) → ℝ) where
  nonneg := fourSize_nonneg ha hb
  zero := fourSize_zero ha hb
  add := fourSize_add_le ha hb
  neg := fourSize_neg a b
  mul p q := by
    have t1 := topOf_nonneg p
    have t2 := topOf_nonneg q
    have f1 := firstOf_nonneg p
    have f2 := firstOf_nonneg q
    have s1 := secondOf_nonneg p
    have s2 := secondOf_nonneg q
    have c1 := norm_nonneg (cross p)
    have c2 := norm_nonneg (cross q)
    have h1 := mul_le_mul_of_nonneg_left (firstOf_mul_le p q) ha
    have h2 := mul_le_mul_of_nonneg_left (secondOf_mul_le p q) hb
    have h3 := mul_le_mul_of_nonneg_left (norm_cross_mul_le p q) (mul_nonneg ha hb)
    have h4 := topOf_mul_le p q
    unfold fourSize
    obtain ⟨P, hP⟩ : ∃ P, P = topOf p := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = topOf q := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = firstOf p := ⟨_, rfl⟩
    obtain ⟨F', hF'⟩ : ∃ F', F' = firstOf q := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = secondOf p := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S', S' = secondOf q := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = ‖cross p‖ := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X', X' = ‖cross q‖ := ⟨_, rfl⟩
    rw [← hP, ← hQ, ← hF, ← hF'] at h1
    rw [← hP, ← hQ, ← hS, ← hS'] at h2
    rw [← hP, ← hQ, ← hF, ← hF', ← hS, ← hS', ← hX, ← hX'] at h3
    rw [← hP, ← hQ] at h4
    rw [← hP, ← hQ, ← hF, ← hF', ← hS, ← hS', ← hX, ← hX']
    rw [← hF] at f1
    rw [← hF'] at f2
    rw [← hS] at s1
    rw [← hS'] at s2
    rw [← hX] at c1
    rw [← hX'] at c2
    have n1 : 0 ≤ a * F * (a * F') := by positivity
    have n2 : 0 ≤ b * S * (b * S') := by positivity
    have n3 : 0 ≤ a * F * (a * b * X') := by positivity
    have n4 : 0 ≤ b * S * (a * b * X') := by positivity
    have n5 : 0 ≤ a * b * X * (a * F') := by positivity
    have n6 : 0 ≤ a * b * X * (b * S') := by positivity
    have n7 : 0 ≤ a * b * X * (a * b * X') := by positivity
    linarith only [h1, h2, h3, h4, n1, n2, n3, n4, n5, n6, n7]
  one := by
    have h1 : ∀ i, ‖(1 : Fin 4 → A) i‖ ≤ 1 := fun i ↦ by rw [Pi.one_apply, norm_one]
    have h2 : ∀ i j, ‖(1 : Fin 4 → A) i - (1 : Fin 4 → A) j‖ ≤ 0 := fun i j ↦ by
      rw [Pi.one_apply, Pi.one_apply, sub_self, norm_zero]
    have h3 : ‖cross (1 : Fin 4 → A)‖ ≤ 0 := by
      unfold cross
      simp only [Pi.one_apply, sub_self, zero_sub, neg_add_cancel, norm_zero, le_refl]
    refine (fourSize_le ha hb h1 (h2 1 0) (h2 3 2) (h2 2 0) (h2 3 1) h3).trans (le_of_eq ?_)
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]

end Four

end

end Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
