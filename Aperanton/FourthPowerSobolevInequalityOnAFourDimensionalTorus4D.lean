/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeGaugeModel4D
/-!
# The inequality of the fourth powers on a four-dimensional torus

Namespace `Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`Site4D`, `shiftSite4D` (`LatticeGaugeModel4D`); mathlib's inequality of the grid lines
(`MeasureTheory.lintegral_prod_lintegral_pow_le`), read here for the counting measures.

## What it proves

1. `sum_prod_line_rpow_le`: THE GRID-LINES INEQUALITY ON A FINITE BOX WITH FOUR SIDES: the sum over
   the points of the product over the four directions of the cube roots of the sums of `g` over
   the lines through the point is at most the power `4/3` of the sum of `g`, for `g ≥ 0`.
2. `le_mean_add_variation`: a function on a circle of `n` points is at most its mean plus its
   variation. `le_sum_line_lineBound`: a function `f ≥ 0` on a torus with sides at least `n` is at
   most the sum of `f / n + ∑_μ |f (x + e_μ) - f x|` over each of the four lines through the point.
3. `sum_pow_four_le`: THE SOBOLEV INEQUALITY OF THE FOURTH POWER. For `u ≥ 0` on a torus with sides
   at least `n > 0`,

       ∑ u⁴ ≤ (|u|₂ / n + 3 ∑_μ |∇_μ u|₂)⁴,

   `|·|₂` the root of the sum of the squares and `∇_μ` the increment in the direction `μ`.
4. `sum_norm_pow_four_le`: the same for a function with values in a normed space;
   `sqrt_sum_norm_pow_four_le`: THE SQUARE FORM,

       √(∑ ‖Y‖⁴) ≤ 2 (∑ ‖Y‖²) / n² + 72 ∑_μ ∑_x ‖Y (x + e_μ) - Y x‖².

5. `sum_mul_mul_le`: the sum of a product of three functions, two of them in the norm of the fourth
   power and one in the square norm.

## The row

On file before this module, read on 2026-12-25: `loomisWhitney4D_card_cube_le_prod`
(`CrossoverColdWindowKantorovichEngine4D`), the inequality of the four projections of a finite set
of sites: the cube of its number of points is at most the product of the numbers of points of its
projections. Statement 1 is the form with functions. The bounds of fourth powers of a field on
file are those of cosine waves (the profiles of the four-point statements). Here the function is
any function on the torus, and the constants hold neither the sides nor the function.

## The constants at the values the hypotheses force

`3` is the `3` of `|a³ - b³| ≤ (3/2) (a² + b²) |a - b|` with the two ends of a link summed; `72` is
`2 · 9 · 4`: two for the two terms, nine the square of `3`, four directions. AGAINST THE QUANTITY
THEY STAND BESIDE: the two sides of 3 scale in the same way in four dimensions: for a profile of
the size `1/ℓ` on `ℓ⁴` sites the left side is of the order one, and so is the right side, whatever
`ℓ` is.

## The controls

A constant function `u = c` on the torus with `n` sites a side: the left side is `n⁴ c⁴`, the right
side `(n² c / n)⁴ = n⁴ c⁴`: the first term is attained. The function that is one at one site and
zero elsewhere, on a torus with sides at least three: the left side is `1`, each `|∇_μ u|₂` is
`√2`, and the right side is at least `(12 √2)⁴`. `u = 0`: both sides are zero.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the text
(S1). The third derivative of minus the logarithm of the weight of a level along three smooth
directions is at most the constant of the third order times `|Y|₄ |∇Y|₄ |∇Y|₂` plus terms with
the constant of the second order (root 2688 at one link). With the inequality of this module for
`Y` and for its increments the first term is at most a number times `|∇Y|₂² |∇²Y|₂`; for the
lift of a coarse direction through `m` levels `|∇²Y|₂` is of the order `2^-m`: the constant of
the third order at the next level is at most half of the constant at the level plus a number.
For the chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3), the first clause
of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_prod_line_rpow_le`; `le_mean_add_variation`; `sum_shift_site_eq`; `lineBound`;
`le_sum_line_lineBound`; `abs_cube_sub_cube_le`; `gradSize`; `sum_lineBound_cube_le`;
`sum_pow_four_le`; `sum_norm_pow_four_le`; `sqrt_sum_norm_pow_four_le`; `sum_mul_mul_le`.

## The domain of the statements

Every four-dimensional torus with nonzero sides at least `n > 0`, every function on it, every
normed space for the values.
-/

set_option autoImplicit false

namespace Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D

noncomputable section

open MeasureTheory

/-! ## Section 1. The grid lines of a finite box with four sides -/

/-- **The grid-lines inequality on a finite box with four sides**: the sum over the points of the
    product over the four directions of the cube roots of the sums of `g` over the lines through
    the point is at most the power `4/3` of the sum of `g`. -/
theorem sum_prod_line_rpow_le {A : Fin 4 → Type} [∀ i, Fintype (A i)] (g : (∀ i, A i) → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ x : (∀ i, A i), ∏ i, (∑ t : A i, g (Function.update x i t)) ^ (1 / 3 : ℝ) ≤
      (∑ x, g x) ^ (4 / 3 : ℝ) := by
  let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (A i) :=
    fun _ ↦ ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hp : Real.HolderConjugate (Fintype.card (Fin 4) : ℝ) (4 / 3) := by
    rw [Fintype.card_fin, Real.holderConjugate_iff]
    norm_num
  have h := lintegral_prod_lintegral_pow_le (fun i : Fin 4 ↦ (Measure.count : Measure (A i))) hp
    (f := fun x ↦ ENNReal.ofReal (g x)) (measurable_of_finite _)
  have hpi : ∀ H : (∀ i, A i) → ENNReal,
      ∫⁻ x, H x ∂(Measure.pi fun i : Fin 4 ↦ (Measure.count : Measure (A i))) = ∑ x, H x := by
    intro H
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.pi_singleton]
    simp only [Measure.count_singleton, Finset.prod_const_one, mul_one]
  have hline : ∀ (x : ∀ i, A i) (i : Fin 4),
      ∫⁻ t, ENNReal.ofReal (g (Function.update x i t)) ∂(Measure.count : Measure (A i)) =
        ENNReal.ofReal (∑ t, g (Function.update x i t)) := by
    intro x i
    rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hg _]
    simp only [Measure.count_singleton, mul_one]
  have e3 : (1 : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1) = 1 / 3 := by
    rw [Fintype.card_fin]
    norm_num
  have hS0 : ∀ (x : ∀ i, A i) (i : Fin 4), 0 ≤ ∑ t, g (Function.update x i t) :=
    fun x i ↦ Finset.sum_nonneg fun t _ ↦ hg _
  have h1 : ∀ x : (∀ i, A i),
      ∏ i, ENNReal.ofReal (∑ t, g (Function.update x i t)) ^ (1 / 3 : ℝ) =
        ENNReal.ofReal (∏ i, (∑ t, g (Function.update x i t)) ^ (1 / 3 : ℝ)) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hS0 x i) _]
    exact Finset.prod_congr rfl fun i _ ↦
      ENNReal.ofReal_rpow_of_nonneg (hS0 x i) (by norm_num)
  rw [hpi, hpi] at h
  simp only [hline, e3, h1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hS0 x i) _,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hg x,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ ↦ hg x) (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hg x) _)).mp h

/-! ## Section 2. A function on a circle -/

/-- **A function on a circle is at most its mean plus its variation.** -/
theorem le_mean_add_variation {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (s : ZMod n) :
    f s ≤ (∑ t, f t) / n + ∑ t, |f (t + 1) - f t| := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hstep : ∀ (t : ZMod n) (k : ℕ),
      f (t + k) ≤ f t + ∑ j ∈ Finset.range k, |f (t + j + 1) - f (t + j)| := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
      have h := le_abs_self (f (t + k + 1) - f (t + k))
      linarith
  have hsum : ∀ (t : ZMod n) (k : ℕ), k ≤ n →
      ∑ j ∈ Finset.range k, |f (t + j + 1) - f (t + j)| ≤ ∑ r, |f (r + 1) - f r| := by
    intro t k hk
    have hinj : Set.InjOn (fun j : ℕ ↦ t + (j : ZMod n)) (Finset.range k : Set ℕ) := by
      intro i hi j hj hij
      have h1 : (i : ZMod n) = (j : ZMod n) := add_left_cancel hij
      have h2 := (ZMod.natCast_eq_natCast_iff' i j n).mp h1
      rwa [Nat.mod_eq_of_lt ((Finset.mem_range.mp (Finset.mem_coe.mp hi)).trans_le hk),
        Nat.mod_eq_of_lt ((Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans_le hk)] at h2
    have h3 := Finset.sum_image (f := fun r : ZMod n ↦ |f (r + 1) - f r|) hinj
    rw [← h3]
    exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ abs_nonneg _
  have hall : ∀ t, f s ≤ f t + ∑ r, |f (r + 1) - f r| := by
    intro t
    have h1 := hstep t (s - t).val
    have h2 := hsum t (s - t).val (ZMod.val_lt (s - t)).le
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
    linarith
  have h := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (ZMod n))) ↦ hall t
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
  have e : (n : ℝ) * ((∑ t, f t) / n) = ∑ t, f t := by field_simp
  have h3 : (n : ℝ) * f s ≤ n * ((∑ t, f t) / n + ∑ t, |f (t + 1) - f t|) := by
    rw [mul_add, e]
    exact h
  exact le_of_mul_le_mul_left h3 hn

/-! ## Section 3. A function on the torus and the lines through a point -/

section Torus

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The sum over the torus does not change under a shift. -/
theorem sum_shift_site_eq (h : Site4D N → ℝ) (μ : Fin 4) :
    ∑ x, h (shiftSite4D x μ) = ∑ x, h x := by
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : Site4D N)) h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have e : shiftSite4D x μ = x + Pi.single μ 1 := by
    funext ν
    unfold shiftSite4D
    by_cases hν : ν = μ
    · subst hν
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [Function.update_of_ne hν, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
  rw [e]
  rfl

/-- **The line bound of a function**: its value over `n` plus the sizes of its four increments. -/
def lineBound (n : ℝ) (f : Site4D N → ℝ) (x : Site4D N) : ℝ :=
  f x / n + ∑ μ, |f (shiftSite4D x μ) - f x|

/-- A function that is at least zero is at most the sum of its line bound over each of the four
    lines through the point. -/
theorem le_sum_line_lineBound {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) {f : Site4D N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : Site4D N) (μ : Fin 4) :
    f x ≤ ∑ t : ZMod (N μ), lineBound n f (Function.update x μ t) := by
  have h := le_mean_add_variation (fun t : ZMod (N μ) ↦ f (Function.update x μ t)) (x μ)
  simp only [Function.update_eq_self] at h
  refine h.trans ?_
  unfold lineBound
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun t _ ↦ div_le_div_of_nonneg_left (hf _) hn (hN μ)
  · refine Finset.sum_le_sum fun t _ ↦ ?_
    have e : Function.update x μ (t + 1) = shiftSite4D (Function.update x μ t) μ := by
      unfold shiftSite4D
      rw [Function.update_self, Function.update_idem]
    rw [e]
    exact Finset.single_le_sum
      (f := fun ν ↦ |f (shiftSite4D (Function.update x μ t) ν) - f (Function.update x μ t)|)
      (fun ν _ ↦ abs_nonneg _) (Finset.mem_univ μ)

/-! ## Section 4. The inequality of the fourth powers -/

theorem abs_cube_sub_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ 3 - b ^ 3| ≤ 3 / 2 * (|a - b| * a ^ 2 + |a - b| * b ^ 2) := by
  have h : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have h0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
  have h1 : a ^ 2 + a * b + b ^ 2 ≤ 3 / 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  rw [h, abs_mul, abs_of_nonneg h0]
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (a - b))
  linarith

/-- The square root of the sum of the squared increments of a function in the direction `μ`. -/
def gradSize (u : Site4D N → ℝ) (μ : Fin 4) : ℝ :=
  √(∑ x, (u (shiftSite4D x μ) - u x) ^ 2)

theorem sum_lineBound_cube_le {n : ℝ} (hn : 0 < n) {u : Site4D N → ℝ} (hu : ∀ x, 0 ≤ u x) :
    ∑ x, lineBound n (fun y ↦ u y ^ 3) x ≤
      √(∑ x, u x ^ 4) * (√(∑ x, u x ^ 2) / n + 3 * ∑ μ, gradSize u μ) := by
  have h1 : ∑ x, u x ^ 3 ≤ √(∑ x, u x ^ 4) * √(∑ x, u x ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x ↦ u x ^ 2) u
    have e1 : ∀ x, u x ^ 2 * u x = u x ^ 3 := fun x ↦ by ring
    have e2 : ∀ x, (u x ^ 2) ^ 2 = u x ^ 4 := fun x ↦ by ring
    simp only [e1, e2] at h
    exact h
  have h2 : ∀ μ, ∑ x, |u (shiftSite4D x μ) ^ 3 - u x ^ 3| ≤
      √(∑ x, u x ^ 4) * (3 * gradSize u μ) := by
    intro μ
    have a1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun x ↦ |u (shiftSite4D x μ) - u x|) (fun x ↦ u (shiftSite4D x μ) ^ 2)
    have a2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun x ↦ |u (shiftSite4D x μ) - u x|) (fun x ↦ u x ^ 2)
    have e2 : ∀ y : Site4D N, (u y ^ 2) ^ 2 = u y ^ 4 := fun y ↦ by ring
    simp only [sq_abs, e2] at a1 a2
    rw [sum_shift_site_eq (fun y ↦ u y ^ 4) μ] at a1
    calc ∑ x, |u (shiftSite4D x μ) ^ 3 - u x ^ 3|
        ≤ ∑ x, 3 / 2 * (|u (shiftSite4D x μ) - u x| * u (shiftSite4D x μ) ^ 2 +
            |u (shiftSite4D x μ) - u x| * u x ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ abs_cube_sub_cube_le (hu _) (hu x)
      _ = 3 / 2 * (∑ x, |u (shiftSite4D x μ) - u x| * u (shiftSite4D x μ) ^ 2 +
            ∑ x, |u (shiftSite4D x μ) - u x| * u x ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 / 2 * (gradSize u μ * √(∑ x, u x ^ 4) + gradSize u μ * √(∑ x, u x ^ 4)) := by
          unfold gradSize
          linarith
      _ = √(∑ x, u x ^ 4) * (3 * gradSize u μ) := by ring
  have h3 := Finset.sum_le_sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦ h2 μ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h4 := div_le_div_of_nonneg_right h1 hn.le
  simp only [lineBound]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm, mul_add, ← mul_div_assoc]
  exact add_le_add h4 h3

/-- **THE SOBOLEV INEQUALITY OF THE FOURTH POWER ON A FOUR-DIMENSIONAL TORUS.** For a function `u`
    that is at least zero on a torus with sides at least `n`, the sum of the fourth powers is at
    most the fourth power of the square norm of `u` over `n` plus three times the sum of the square
    norms of its four increments. -/
theorem sum_pow_four_le {n : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) {u : Site4D N → ℝ}
    (hu : ∀ x, 0 ≤ u x) :
    ∑ x, u x ^ 4 ≤ (√(∑ x, u x ^ 2) / n + 3 * ∑ μ, gradSize u μ) ^ 4 := by
  set T : ℝ := ∑ x, u x ^ 4 with hT
  set K : ℝ := √(∑ x, u x ^ 2) / n + 3 * ∑ μ, gradSize u μ with hK
  set G : ℝ := ∑ x, lineBound n (fun y ↦ u y ^ 3) x with hG
  have hu3 : ∀ x, 0 ≤ u x ^ 3 := fun x ↦ pow_nonneg (hu x) 3
  have hl0 : ∀ x, 0 ≤ lineBound n (fun y ↦ u y ^ 3) x := fun x ↦
    add_nonneg (div_nonneg (hu3 x) hn.le) (Finset.sum_nonneg fun μ _ ↦ abs_nonneg _)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ ↦ pow_nonneg (hu x) 4
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun x _ ↦ hl0 x
  have h1 : T ≤ G ^ (4 / 3 : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun x _ ↦ ?_)
      (sum_prod_line_rpow_le (A := fun μ ↦ ZMod (N μ)) (lineBound n fun y ↦ u y ^ 3) hl0)
    have e : u x ^ 4 = ∏ _μ : Fin 4, (u x ^ 3) ^ (1 / 3 : ℝ) := by
      have e3 : (u x ^ 3) ^ (1 / 3 : ℝ) = u x := by
        have h := Real.pow_rpow_inv_natCast (hu x) (n := 3) (by norm_num)
        rwa [Nat.cast_ofNat, ← one_div] at h
      rw [e3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e]
    exact Finset.prod_le_prod₀ (fun μ _ ↦ Real.rpow_nonneg (hu3 x) _) fun μ _ ↦
      Real.rpow_le_rpow (hu3 x) (le_sum_line_lineBound hn hN hu3 x μ) (by norm_num)
  have h2 : G ≤ √T * K := sum_lineBound_cube_le hn hu
  have h3 : T ^ 3 ≤ G ^ 4 := by
    have h := pow_le_pow_left₀ hT0 h1 3
    have e : (G ^ (4 / 3 : ℝ)) ^ 3 = G ^ 4 := by
      rw [← Real.rpow_natCast (G ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hG0,
        ← Real.rpow_natCast G 4]
      norm_num
    rwa [e] at h
  have h4 : G ^ 4 ≤ T ^ 2 * K ^ 4 := by
    have h := pow_le_pow_left₀ hG0 h2 4
    have e : (√T * K) ^ 4 = T ^ 2 * K ^ 4 := by
      have e2 : √T ^ 4 = T ^ 2 := by
        have e4 : √T ^ 4 = (√T ^ 2) ^ 2 := by ring
        rw [e4, Real.sq_sqrt hT0]
      rw [mul_pow, e2]
    rwa [e] at h
  rcases hT0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h5 : T ^ 2 * T ≤ T ^ 2 * K ^ 4 := by
      have e : T ^ 2 * T = T ^ 3 := by ring
      rw [e]
      exact h3.trans h4
    exact le_of_mul_le_mul_left h5 (pow_pos h0 2)

/-! ## Section 5. Functions with values in a normed space, and the product of three sizes -/

/-- **The inequality for a function with values in a normed space.** -/
theorem sum_norm_pow_four_le {E : Type*} [SeminormedAddCommGroup E] {n : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (Y : Site4D N → E) :
    ∑ x, ‖Y x‖ ^ 4 ≤ (√(∑ x, ‖Y x‖ ^ 2) / n +
      3 * ∑ μ, √(∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2)) ^ 4 := by
  refine (sum_pow_four_le hn hN (u := fun x ↦ ‖Y x‖) fun x ↦ norm_nonneg _).trans
    (pow_le_pow_left₀ (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le) (mul_nonneg
      (by norm_num) (Finset.sum_nonneg fun μ _ ↦ Real.sqrt_nonneg _))) ?_ 4)
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ ↦ ?_)
    (by norm_num))
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [← sq_abs (‖Y (shiftSite4D x μ)‖ - ‖Y x‖)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

/-- **The square form**: the square root of the sum of the fourth powers is at most twice the sum
    of the squares over `n²` plus `72` times the sum of the squared increments. -/
theorem sqrt_sum_norm_pow_four_le {E : Type*} [SeminormedAddCommGroup E] {n : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (Y : Site4D N → E) :
    √(∑ x, ‖Y x‖ ^ 4) ≤ 2 * ((∑ x, ‖Y x‖ ^ 2) / n ^ 2) +
      72 * ∑ μ, ∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2 := by
  set a : ℝ := √(∑ x, ‖Y x‖ ^ 2) / n with ha
  set b : ℝ := ∑ μ, √(∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2) with hb
  have h1 : √(∑ x, ‖Y x‖ ^ 4) ≤ (a + 3 * b) ^ 2 := by
    have h := Real.sqrt_le_sqrt (sum_norm_pow_four_le hn hN Y)
    have e : (a + 3 * b) ^ 4 = ((a + 3 * b) ^ 2) ^ 2 := by ring
    rw [e, Real.sqrt_sq (sq_nonneg _)] at h
    exact h
  have h2 : a ^ 2 = (∑ x, ‖Y x‖ ^ 2) / n ^ 2 := by
    rw [ha, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)]
  have h3 : b ^ 2 ≤ 4 * ∑ μ, ∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun μ ↦ √(∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2))
    have e : ∀ μ, √(∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2) ^ 2 =
        ∑ x, ‖Y (shiftSite4D x μ) - Y x‖ ^ 2 := fun μ ↦
      Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)
    simp only [e] at h
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  rw [← h2]
  nlinarith [sq_nonneg (a - 3 * b)]

end Torus

/-- **The sum of a product of three functions**: two in the norm of the fourth power, one in the
    square norm. -/
theorem sum_mul_mul_le {ι : Type*} [Fintype ι] (a b c : ι → ℝ) :
    ∑ i, a i * b i * c i ≤
      √(√(∑ i, a i ^ 4) * √(∑ i, b i ^ 4)) * √(∑ i, c i ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ a i * b i) c
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ a i ^ 2) (fun i ↦ b i ^ 2)
  have e1 : ∀ i, (a i ^ 2) ^ 2 = a i ^ 4 := fun i ↦ by ring
  have e2 : ∀ i, (b i ^ 2) ^ 2 = b i ^ 4 := fun i ↦ by ring
  have e3 : ∀ i, a i ^ 2 * b i ^ 2 = (a i * b i) ^ 2 := fun i ↦ by ring
  simp only [e1, e2, e3] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))

end

end Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
