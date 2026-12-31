/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TwoIntegralsGrowWhenTheirPointsAreInterpolatedInEveryCoordinate4D
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One ball forgets what is beyond it, by a twisted second derivative

Namespace `Aperanton.TwistedSecondDerivative4D`.

## What it binds

The coordinates `i` of a box carry numbers `ρ i` that grow from the rim to the core.
`part r = e ^ (r / 2) / (2 cosh (r / 2))` goes from zero to one, and `cut core rim ρ` is one on the
set `core`, zero on the set `rim` and `part (ρ i)` between them. `hess V z` is the table of the
second derivatives of `V` at `z`. The TWISTED FORM of a symmetric table `H` is the sum of
`H i j * cosh ((ρ i - ρ j) / 2) * w i * w j`. `MixedLe G a b k` says that the mixed differences of
`G` in the box, in the coordinates `i` and `j`, are at most `k i j` times the two steps.

## What it proves

1. THE TWISTED FORM (`sum_exp_eq_cosh`, `cut_form_ge`): the form in the two complementary parts of
   one vector is the twisted form in one vector. For the cut profile it keeps the gap, up to
   `2 e ^ (-m) B`, where `ρ` is at least `m` on the core and at most `-m` on the rim. The gap is
   asked for the directions that vanish on the rim.
2. A GAP OF THE FORM IS A GAP OF THE TWISTED FORM (`twisted_ge_of_gap`), less the rows of
   `|H i j| (cosh ((ρ i - ρ j) / 2) - 1)`, which are of the second order in the slope of `ρ`.
3. FOUR VALUES (`exists_four_values`, `four_values_le`): the values of a function at the two points
   between `x` and `y` against those at `x` and `y`, by the second derivatives at one point of the
   box, or by the mixed differences.
4. ONE BALL FORGETS WHAT IS BEYOND IT (`ball_forgets`). The potential `V + G` on a box: the
   twisted form of `V` has the gap `g`, the twisted table of `G` has rows of at most `g`. A second
   potential `W` differs from it by a function that changes by at most `τ` as long as the values on
   the rim are held. Then the means of a function of the core with values in `[0, 1]` under the two
   laws differ by at most `exp (2 e ^ (-m) (B + B') + τ) - 1`.

## The use

The second input of the exchange across a clean layer, `Forgets` of root 2950, for one step of the
tower of block steps: `V` is the classical energy of the step in charts, `G` the rest of the
effective potential of the finer levels, the rim the outer cells of a clean ball, and `τ` the
exchange at the finer levels, which comes before. The rate is the slope that the form of `V`
admits.

## The proof

For symmetric `H` the weights `e ^ ((ρ i - ρ j) / 2)` may be replaced by their even part. The cut
moves a part by at most `e ^ (-m)`, and between a coordinate off the rim and one on it the weight
`e ^ |ρ i - ρ j|` in `B` pays for the range of `H`. The four values are two mean values, in the
directions of the two parts. For (4) the four values of `V + G` and the change of `W - V - G`
between two points that agree on the rim give the hypothesis of the four functions, with the part
one on the core.

## The row

Root 3000 holds the inequality of the four functions with a part for every coordinate, and the
means of some coordinates under two potentials.

## The constants at the values the hypotheses force

`B` and `B'` are sums over the pairs of coordinates of the box: with `n` coordinates and second
derivatives of the size `κ` in a range that `ρ` crosses with a bounded change they are at most a
constant times `κ n`, and `m` has to be above the logarithm of this. For the chain with the form
`∑ (w i - w (i + 1)) ^ 2 + μ ^ 2 ∑ w i ^ 2` the twisted form is positive for the slope `2 c` of `ρ`
with `2 cosh c = 2 + μ ^ 2`, so over `n` places the factor `e ^ (-m)` is `e ^ (-c n)`: the rate at
which the covariance of the chain falls.

## The controls

For `ρ` constant the twisted form is the form itself. The forged claim leaves out the error in (1):
a coordinate of the core that is coupled to one of the rim gives a term of either sign, and the gap
does not see it.

## The names it supplies

`part`; `width`; `two_cosh_pos`; `two_cosh_eq`; `part_eq`; `one_sub_part`; `part_neg`; `part_pos`;
`part_le_one`; `part_le_exp`; `one_sub_part_le_exp`; `sum_exp_eq_cosh`; `sum_mul_le_of_rows`;
`abs_sum_sub_sum_le`; `twisted_ge_of_gap`; `cut`; `offRim`; `cut_core`; `cut_rim`; `cut_mid`;
`cut_mem`; `abs_cut_sub_part_le`; `cut_close`; `cut_form_ge`; `cut_table_le`;
`exists_deriv_eq_sub`; `hasDerivAt_along`; `hasDerivAt_fderiv_along`; `exists_mixed_difference`;
`hess`; `hess_symm`; `bilin_eq_sum`; `move_mem`; `exists_four_values`; `MixedLe`; `abs_mixed_le`;
`four_values_le`; `four_values_of_two`; `ball_forgets`.

## The domain of the statements

Every finite set of coordinates and every box with sides of positive length; `V` with two
derivatives at the points of the box, `G` and `W` continuous on it.
-/

set_option autoImplicit false

namespace Aperanton.TwistedSecondDerivative4D

open MeasureTheory Set
open scoped ENNReal
open Aperanton.FourFunctionsOfInterpolatedPoints4D

noncomputable section

/-! ## 1. A profile and the twisted form -/

section Profile

/-- The part `e ^ (r / 2) / (2 cosh (r / 2))`: it goes from zero to one as `r` runs over the
line. -/
def part (r : ℝ) : ℝ := Real.exp (r / 2) / (2 * Real.cosh (r / 2))

/-- The number `1 / (2 cosh (r / 2))`: its square is the product of the two parts. -/
def width (r : ℝ) : ℝ := 1 / (2 * Real.cosh (r / 2))

theorem two_cosh_pos (r : ℝ) : 0 < 2 * Real.cosh r := mul_pos two_pos (Real.cosh_pos r)

theorem two_cosh_eq (r : ℝ) : 2 * Real.cosh r = Real.exp r + Real.exp (-r) := by
  rw [Real.cosh_eq]
  ring

theorem part_eq (r : ℝ) : part r = Real.exp (r / 2) * width r := by
  unfold part width
  rw [mul_one_div]

theorem one_sub_part (r : ℝ) : 1 - part r = Real.exp (-(r / 2)) * width r := by
  have h := two_cosh_pos (r / 2)
  unfold part width
  rw [mul_one_div, one_sub_div h.ne', two_cosh_eq, add_sub_cancel_left]

theorem part_neg (r : ℝ) : part (-r) = 1 - part r := by
  rw [one_sub_part]
  unfold part width
  rw [mul_one_div, neg_div, Real.cosh_neg]

theorem part_pos (r : ℝ) : 0 < part r := div_pos (Real.exp_pos _) (two_cosh_pos _)

theorem part_le_one (r : ℝ) : part r ≤ 1 := by
  have h := part_pos (-r)
  rw [part_neg] at h
  linarith

theorem part_le_exp (r : ℝ) : part r ≤ Real.exp r := by
  unfold part
  rw [div_le_iff₀ (two_cosh_pos _), two_cosh_eq, mul_add, ← Real.exp_add, ← Real.exp_add]
  have h : r + -(r / 2) = r / 2 := by ring
  rw [h]
  linarith [Real.exp_pos (r + r / 2)]

theorem one_sub_part_le_exp (r : ℝ) : 1 - part r ≤ Real.exp (-r) := by
  rw [← part_neg]
  exact part_le_exp _

variable {ι : Type*} [Fintype ι]

/-- **THE TWISTED FORM.** For a symmetric matrix the weights `e ^ ((ρ i - ρ j) / 2)` may be replaced
by `cosh ((ρ i - ρ j) / 2)`: what is odd in the difference drops out. -/
theorem sum_exp_eq_cosh {H : ι → ι → ℝ} (hH : ∀ i j, H i j = H j i) (ρ u : ι → ℝ) :
    ∑ i, ∑ j, H i j * (Real.exp ((ρ i - ρ j) / 2) * (u i * u j)) =
      ∑ i, ∑ j, H i j * (Real.cosh ((ρ i - ρ j) / 2) * (u i * u j)) := by
  have h1 : ∑ i, ∑ j, H i j * (Real.exp ((ρ i - ρ j) / 2) * (u i * u j)) =
      ∑ i, ∑ j, H i j * (Real.exp (-((ρ i - ρ j) / 2)) * (u i * u j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : (ρ j - ρ i) / 2 = -((ρ i - ρ j) / 2) := by ring
    rw [hH j i, h2, mul_comm (u j) (u i)]
  have h3 : ∑ i, ∑ j, H i j * (Real.cosh ((ρ i - ρ j) / 2) * (u i * u j)) =
      (∑ i, ∑ j, H i j * (Real.exp ((ρ i - ρ j) / 2) * (u i * u j)) +
        ∑ i, ∑ j, H i j * (Real.exp (-((ρ i - ρ j) / 2)) * (u i * u j))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.cosh_eq]
    ring
  rw [h3, ← h1]
  ring

/-- A symmetric table with small rows is small against the sum of the squares. -/
theorem sum_mul_le_of_rows {c : ι → ι → ℝ} (hc0 : ∀ i j, 0 ≤ c i j) (hcs : ∀ i j, c i j = c j i)
    {g : ℝ} (hc : ∀ i, ∑ j, c i j ≤ g) (w : ι → ℝ) :
    ∑ i, ∑ j, c i j * |w i * w j| ≤ g * ∑ i, w i ^ 2 := by
  have h1 : ∀ i j, c i j * |w i * w j| ≤ c i j * (w i ^ 2 / 2) + c i j * (w j ^ 2 / 2) := by
    intro i j
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hc0 i j)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w i - w j), sq_nonneg (w i + w j)]
  have h2 : ∑ i, ∑ j, c i j * (w j ^ 2 / 2) = ∑ i, ∑ j, c i j * (w i ^ 2 / 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcs j i]
  calc ∑ i, ∑ j, c i j * |w i * w j|
      ≤ ∑ i, ∑ j, (c i j * (w i ^ 2 / 2) + c i j * (w j ^ 2 / 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h1 i j
    _ = ∑ i, ∑ j, c i j * (w i ^ 2 / 2) + ∑ i, ∑ j, c i j * (w j ^ 2 / 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_add_distrib]
    _ = ∑ i, (∑ j, c i j) * w i ^ 2 := by
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul]
        ring
    _ ≤ g * ∑ i, w i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

/-- Two sums against one table, for entries that are close to each other. -/
theorem abs_sum_sub_sum_le {K X Y E : ι → ι → ℝ} {ε : ℝ}
    (h : ∀ i j, |X i j - Y i j| ≤ ε * E i j) :
    |∑ i, ∑ j, K i j * X i j - ∑ i, ∑ j, K i j * Y i j| ≤ ε * ∑ i, ∑ j, |K i j| * E i j := by
  have h1 : ∑ i, ∑ j, K i j * X i j - ∑ i, ∑ j, K i j * Y i j =
      ∑ i, ∑ j, K i j * (X i j - Y i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  calc |K i j| * |X i j - Y i j| ≤ |K i j| * (ε * E i j) :=
        mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
    _ = ε * (|K i j| * E i j) := by ring

/-- A gap of the form is a gap of the twisted form, less the rows of `|H i j| * (cosh - 1)`: for a
profile with a small slope this costs a term of the second order in the slope. -/
theorem twisted_ge_of_gap {H : ι → ι → ℝ} (hH : ∀ i j, H i j = H j i) {ρ : ι → ℝ}
    {rim : Finset ι} {g g' : ℝ}
    (h1 : ∀ w : ι → ℝ, (∀ i ∈ rim, w i = 0) →
      g * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, H i j * (w i * w j))
    (h2 : ∀ i, ∑ j, |H i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1) ≤ g') {w : ι → ℝ}
    (hw : ∀ i ∈ rim, w i = 0) :
    (g - g') * ∑ i, w i ^ 2 ≤
      ∑ i, ∑ j, H i j * (Real.cosh ((ρ i - ρ j) / 2) * (w i * w j)) := by
  have hch : ∀ i j, 0 ≤ Real.cosh ((ρ i - ρ j) / 2) - 1 := fun i j ↦
    sub_nonneg.2 (Real.one_le_cosh _)
  have h3 := sum_mul_le_of_rows (c := fun i j ↦ |H i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1))
    (fun i j ↦ mul_nonneg (abs_nonneg _) (hch i j)) (fun i j ↦ by
      have h4 : (ρ j - ρ i) / 2 = -((ρ i - ρ j) / 2) := by ring
      change |H i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1) =
        |H j i| * (Real.cosh ((ρ j - ρ i) / 2) - 1)
      rw [h4, Real.cosh_neg, hH i j]) h2 w
  have h5 : ∑ i, ∑ j, H i j * (w i * w j) -
      ∑ i, ∑ j, |H i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1) * |w i * w j| ≤
        ∑ i, ∑ j, H i j * (Real.cosh ((ρ i - ρ j) / 2) * (w i * w j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h6 : -(|H i j| * (Real.cosh ((ρ i - ρ j) / 2) - 1) * |w i * w j|) ≤
        H i j * (Real.cosh ((ρ i - ρ j) / 2) - 1) * (w i * w j) := by
      have h7 := neg_abs_le (H i j * (Real.cosh ((ρ i - ρ j) / 2) - 1) * (w i * w j))
      rwa [abs_mul, abs_mul, abs_of_nonneg (hch i j)] at h7
    linarith
  have h8 := h1 w hw
  linarith

variable [DecidableEq ι]

/-- The profile that is one on the core, zero on the rim and the part of `ρ` between them. -/
def cut (core rim : Finset ι) (ρ : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ core then 1 else if i ∈ rim then 0 else part (ρ i)

/-- The differences of the coordinates off the rim, each with the width of the profile. -/
def offRim (rim : Finset ι) (ρ d : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ rim then 0 else width (ρ i) * d i

variable {core rim : Finset ι} {ρ d : ι → ℝ} {m : ℝ}

omit [Fintype ι] in
theorem cut_core {i : ι} (h : i ∈ core) : cut core rim ρ i = 1 := ite_eq_left h

omit [Fintype ι] in
theorem cut_rim {i : ι} (h : i ∉ core) (h' : i ∈ rim) : cut core rim ρ i = 0 :=
  (ite_eq_right h).trans (ite_eq_left h')

omit [Fintype ι] in
theorem cut_mid {i : ι} (h : i ∉ core) (h' : i ∉ rim) : cut core rim ρ i = part (ρ i) :=
  (ite_eq_right h).trans (ite_eq_right h')

omit [Fintype ι] in
theorem cut_mem (i : ι) : cut core rim ρ i ∈ Icc (0 : ℝ) 1 := by
  unfold cut
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(part_pos _).le, part_le_one _⟩

omit [Fintype ι] in
/-- If `ρ` is at least `m` on the core and at most `-m` on the rim, the profile is within
`e ^ (-m)` of the parts of `ρ`. -/
theorem abs_cut_sub_part_le (hcore : ∀ i ∈ core, m ≤ ρ i) (hrim : ∀ i ∈ rim, ρ i ≤ -m) (i : ι) :
    |cut core rim ρ i - part (ρ i)| ≤ Real.exp (-m) := by
  unfold cut
  split_ifs with h h'
  · rw [abs_of_nonneg (sub_nonneg.2 (part_le_one _))]
    exact (one_sub_part_le_exp _).trans (Real.exp_le_exp.2 (neg_le_neg (hcore i h)))
  · rw [zero_sub, abs_neg, abs_of_pos (part_pos _)]
    exact (part_le_exp _).trans (Real.exp_le_exp.2 (hrim i h'))
  · rw [sub_self, abs_zero]
    exact (Real.exp_pos _).le

omit [Fintype ι] in
/-- The two complementary parts of the cut profile, at two coordinates. Up to `2 e ^ (-m)` times
`e ^ |ρ i - ρ j|` they are the weight `e ^ ((ρ i - ρ j) / 2)` in the differences off the rim. -/
theorem cut_close (hm : 0 < m) (hcore : ∀ i ∈ core, m ≤ ρ i) (hrim : ∀ i ∈ rim, ρ i ≤ -m)
    {D : ι → ℝ} (hd : ∀ i, |d i| ≤ D i) (i j : ι) :
    |cut core rim ρ i * (1 - cut core rim ρ j) * (d i * d j) -
        Real.exp ((ρ i - ρ j) / 2) * (offRim rim ρ d i * offRim rim ρ d j)| ≤
      2 * Real.exp (-m) * (Real.exp |ρ i - ρ j| * (D i * D j)) := by
  have hD : |d i| * |d j| ≤ D i * D j :=
    mul_le_mul (hd i) (hd j) (abs_nonneg _) ((abs_nonneg _).trans (hd i))
  have h0 : 0 ≤ |d i| * |d j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : 1 ≤ Real.exp |ρ i - ρ j| := Real.one_le_exp (abs_nonneg _)
  have hE := Real.exp_pos (-m)
  suffices h : |cut core rim ρ i * (1 - cut core rim ρ j) * (d i * d j) -
      Real.exp ((ρ i - ρ j) / 2) * (offRim rim ρ d i * offRim rim ρ d j)| ≤
        2 * Real.exp (-m) * (Real.exp |ρ i - ρ j| * (|d i| * |d j|)) from
    h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le) (mul_pos two_pos hE).le)
  by_cases hi : i ∈ rim
  · have hic : i ∉ core := fun h ↦ by linarith [hcore i h, hrim i hi]
    have hr : offRim rim ρ d i = 0 := ite_eq_left hi
    rw [cut_rim hic hi, hr, zero_mul, zero_mul, zero_mul, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (mul_pos two_pos hE).le (mul_nonneg (Real.exp_pos _).le h0)
  by_cases hj : j ∈ rim
  · have hjc : j ∉ core := fun h ↦ by linarith [hcore j h, hrim j hj]
    have hr : offRim rim ρ d j = 0 := ite_eq_left hj
    have h2 : |cut core rim ρ i| ≤ 2 * Real.exp (-m + |ρ i - ρ j|) := by
      rw [abs_of_nonneg (cut_mem i).1]
      have h3 := le_abs_self (ρ i - ρ j)
      have h4 := hrim j hj
      by_cases hic : i ∈ core
      · rw [cut_core hic]
        have h5 : 0 ≤ -m + |ρ i - ρ j| := by linarith [hcore i hic]
        linarith [Real.one_le_exp h5]
      · rw [cut_mid hic hi]
        have h5 : ρ i ≤ -m + |ρ i - ρ j| := by linarith
        linarith [part_le_exp (ρ i), Real.exp_le_exp.2 h5, Real.exp_pos (-m + |ρ i - ρ j|)]
    rw [cut_rim hjc hj, hr, sub_zero, mul_one, mul_zero, mul_zero, sub_zero, abs_mul,
      abs_mul (d i)]
    calc |cut core rim ρ i| * (|d i| * |d j|)
        ≤ 2 * Real.exp (-m + |ρ i - ρ j|) * (|d i| * |d j|) := mul_le_mul_of_nonneg_right h2 h0
      _ = 2 * Real.exp (-m) * (Real.exp |ρ i - ρ j| * (|d i| * |d j|)) := by
          rw [Real.exp_add]
          ring
  · have h2 : Real.exp ((ρ i - ρ j) / 2) * (offRim rim ρ d i * offRim rim ρ d j) =
        part (ρ i) * (1 - part (ρ j)) * (d i * d j) := by
      have h3 : Real.exp ((ρ i - ρ j) / 2) = Real.exp (ρ i / 2) * Real.exp (-(ρ j / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h4 : offRim rim ρ d i = width (ρ i) * d i := ite_eq_right hi
      have h5 : offRim rim ρ d j = width (ρ j) * d j := ite_eq_right hj
      rw [h3, h4, h5, one_sub_part, part_eq]
      ring
    have k1 := abs_cut_sub_part_le (core := core) (rim := rim) hcore hrim i
    have k2 := abs_cut_sub_part_le (core := core) (rim := rim) hcore hrim j
    have k3 : |1 - cut core rim ρ j| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 (cut_mem j).2)]
      linarith [(cut_mem (core := core) (rim := rim) (ρ := ρ) j).1]
    have k4 : |part (ρ i)| ≤ 1 := by
      rw [abs_of_pos (part_pos _)]
      exact part_le_one _
    have k5 : |cut core rim ρ i * (1 - cut core rim ρ j) - part (ρ i) * (1 - part (ρ j))| ≤
        2 * Real.exp (-m) := by
      have e : cut core rim ρ i * (1 - cut core rim ρ j) - part (ρ i) * (1 - part (ρ j)) =
          (cut core rim ρ i - part (ρ i)) * (1 - cut core rim ρ j) +
            -(part (ρ i) * (cut core rim ρ j - part (ρ j))) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul]
      have a1 := mul_le_mul k1 k3 (abs_nonneg _) hE.le
      have a2 := mul_le_mul k4 k2 (abs_nonneg _) zero_le_one
      linarith
    rw [h2, ← sub_mul, abs_mul, abs_mul (d i)]
    exact (mul_le_mul_of_nonneg_right k5 h0).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left h0 h1) (mul_pos two_pos hE).le)

/-- **THE FORM IN THE TWO PARTS OF THE CUT PROFILE** keeps the gap of the twisted form, up to a term
with the factor `e ^ (-m)`. The gap is asked for directions that vanish on the rim. -/
theorem cut_form_ge {H : ι → ι → ℝ} (hH : ∀ i j, H i j = H j i) (hm : 0 < m)
    (hcore : ∀ i ∈ core, m ≤ ρ i) (hrim : ∀ i ∈ rim, ρ i ≤ -m) {g : ℝ}
    (htw : ∀ w : ι → ℝ, (∀ i ∈ rim, w i = 0) → g * ∑ i, w i ^ 2 ≤
      ∑ i, ∑ j, H i j * (Real.cosh ((ρ i - ρ j) / 2) * (w i * w j))) {D : ι → ℝ}
    (hd : ∀ i, |d i| ≤ D i) {B : ℝ}
    (hB : ∑ i, ∑ j, |H i j| * (Real.exp |ρ i - ρ j| * (D i * D j)) ≤ B) :
    g * ∑ i, offRim rim ρ d i ^ 2 - 2 * Real.exp (-m) * B ≤
      ∑ i, ∑ j, H i j * (cut core rim ρ i * (1 - cut core rim ρ j) * (d i * d j)) := by
  have h1 := abs_sum_sub_sum_le (K := H) (cut_close (core := core) hm hcore hrim hd)
  have h2 := htw (offRim rim ρ d) fun i hi ↦ ite_eq_left hi
  rw [← sum_exp_eq_cosh hH] at h2
  have h3 := mul_le_mul_of_nonneg_left hB (mul_pos two_pos (Real.exp_pos (-m))).le
  have h4 := (abs_le.1 h1).1
  linarith

/-- The same parts against a table with small rows. -/
theorem cut_table_le {k : ι → ι → ℝ} (hk0 : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i)
    (hm : 0 < m) (hcore : ∀ i ∈ core, m ≤ ρ i) (hrim : ∀ i ∈ rim, ρ i ≤ -m) {g : ℝ}
    (hg : ∀ i, ∑ j, k i j * Real.cosh ((ρ i - ρ j) / 2) ≤ g) {D : ι → ℝ}
    (hd : ∀ i, |d i| ≤ D i) {B : ℝ}
    (hB : ∑ i, ∑ j, k i j * (Real.exp |ρ i - ρ j| * (D i * D j)) ≤ B) :
    ∑ i, ∑ j, k i j * |cut core rim ρ i * (1 - cut core rim ρ j) * (d i * d j)| ≤
      g * ∑ i, offRim rim ρ d i ^ 2 + 2 * Real.exp (-m) * B := by
  have h1 := abs_sum_sub_sum_le (K := k)
    (X := fun i j ↦ |cut core rim ρ i * (1 - cut core rim ρ j) * (d i * d j)|)
    (Y := fun i j ↦ |Real.exp ((ρ i - ρ j) / 2) * (offRim rim ρ d i * offRim rim ρ d j)|)
    fun i j ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans (cut_close (core := core) hm hcore hrim hd i j)
  have h2 : ∑ i, ∑ j, k i j *
      |Real.exp ((ρ i - ρ j) / 2) * (offRim rim ρ d i * offRim rim ρ d j)| =
        ∑ i, ∑ j, k i j * Real.cosh ((ρ i - ρ j) / 2) * |offRim rim ρ d i * offRim rim ρ d j| := by
    have h3 := sum_exp_eq_cosh hks ρ fun i ↦ |offRim rim ρ d i|
    calc _ = ∑ i, ∑ j, k i j *
          (Real.exp ((ρ i - ρ j) / 2) * (|offRim rim ρ d i| * |offRim rim ρ d j|)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_mul (offRim rim ρ d i), abs_of_pos (Real.exp_pos _)]
      _ = ∑ i, ∑ j, k i j *
          (Real.cosh ((ρ i - ρ j) / 2) * (|offRim rim ρ d i| * |offRim rim ρ d j|)) := h3
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul (offRim rim ρ d i), mul_assoc]
  have h4 := sum_mul_le_of_rows (c := fun i j ↦ k i j * Real.cosh ((ρ i - ρ j) / 2))
    (fun i j ↦ mul_nonneg (hk0 i j) (Real.cosh_pos _).le) (fun i j ↦ by
      have h5 : (ρ j - ρ i) / 2 = -((ρ i - ρ j) / 2) := by ring
      change k i j * Real.cosh ((ρ i - ρ j) / 2) = k j i * Real.cosh ((ρ j - ρ i) / 2)
      rw [h5, Real.cosh_neg, hks i j]) hg (offRim rim ρ d)
  have h6 : ∑ i, ∑ j, |k i j| * (Real.exp |ρ i - ρ j| * (D i * D j)) ≤ B :=
    le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_of_nonneg (hk0 i j)]) hB
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos two_pos (Real.exp_pos (-m))).le
  have h8 := (abs_le.1 h1).2
  linarith

end Profile

/-! ## 2. Four values of a function with two derivatives -/

section Four

/-- The mean value of a function of one variable on the unit interval. -/
theorem exists_deriv_eq_sub {f f' : ℝ → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) :
    ∃ t ∈ Icc (0 : ℝ) 1, f' t = f 1 - f 0 := by
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt) fun t ht ↦ h t (Ioo_subset_Icc_self ht)
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  rw [sub_zero, div_one] at e
  exact e

/-- The derivative of a function along a line. -/
theorem hasDerivAt_along {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : E → F} {W' : E →L[ℝ] F} {p A c : E} {s : ℝ}
    (h : HasFDerivAt W W' (p + s • A + c)) :
    HasDerivAt (fun s : ℝ ↦ W (p + s • A + c)) (W' A) s := by
  have h2 : HasDerivAt (fun s : ℝ ↦ p + s • A + c) A s := by
    have h3 := (((hasDerivAt_id s).smul_const A).const_add p).add_const c
    rw [one_smul] at h3
    exact h3
  exact h.comp_hasDerivAt s h2

/-- The second derivative of a function along a line in the direction `B`, of its derivative in the
direction `A`. -/
theorem hasDerivAt_fderiv_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → ℝ}
    {p A B : E} {t : ℝ} (h : ContDiffAt ℝ 2 V (p + t • B)) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ V (p + t • B) A) (fderiv ℝ (fderiv ℝ V) (p + t • B) B A)
      t := by
  obtain ⟨D, hD⟩ : ∃ D : E → E →L[ℝ] ℝ, D = fderiv ℝ V := ⟨_, rfl⟩
  have h1 : HasFDerivAt D (fderiv ℝ D (p + t • B)) (p + t • B) := by
    rw [hD]
    exact ((h.fderiv_right one_add_one_eq_two.le).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ p + t • B) B t := by
    have h3 := ((hasDerivAt_id t).smul_const B).const_add p
    rw [one_smul] at h3
    exact h3
  have h4 : HasDerivAt (fun t : ℝ ↦ D (p + t • B)) (fderiv ℝ D (p + t • B) B) t :=
    h1.comp_hasDerivAt t h2
  have h5 : HasDerivAt (fun t : ℝ ↦ D (p + t • B) A)
      (fderiv ℝ D (p + t • B) B A + D (p + t • B) 0) t :=
    h4.clm_apply (hasDerivAt_const t A)
  rw [map_zero, add_zero, hD] at h5
  exact h5

/-- The mixed difference of a function over a parallelogram is a second derivative at one of its
points. -/
theorem exists_mixed_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → ℝ}
    {K : Set E} (hV : ∀ z ∈ K, ContDiffAt ℝ 2 V z) {q A B : E}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, q + s • A + t • B ∈ K) :
    ∃ z ∈ K, V (q + A + B) - V (q + A) - (V (q + B) - V q) =
      fderiv ℝ (fderiv ℝ V) z B A := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd : ∀ z ∈ K, HasFDerivAt V (fderiv ℝ V z) z := fun z hz ↦
    ((hV z hz).differentiableAt two_ne_zero).hasFDerivAt
  -- one mean value in the direction `A`
  obtain ⟨s₀, hs₀, e₁⟩ := exists_deriv_eq_sub
    (f := fun s : ℝ ↦ V (q + s • A + (1 : ℝ) • B) - V (q + s • A + (0 : ℝ) • B))
    (f' := fun s ↦ fderiv ℝ V (q + s • A + (1 : ℝ) • B) A -
      fderiv ℝ V (q + s • A + (0 : ℝ) • B) A)
    fun s hs ↦ (hasDerivAt_along (hd _ (hK s hs 1 h1))).sub
      (hasDerivAt_along (hd _ (hK s hs 0 h0)))
  -- and one in the direction `B`
  obtain ⟨t₀, ht₀, e₂⟩ := exists_deriv_eq_sub
    (f := fun t : ℝ ↦ fderiv ℝ V (q + s₀ • A + t • B) A)
    (f' := fun t ↦ fderiv ℝ (fderiv ℝ V) (q + s₀ • A + t • B) B A)
    fun t ht ↦ hasDerivAt_fderiv_along (hV _ (hK s₀ hs₀ t ht))
  refine ⟨_, hK s₀ hs₀ t₀ ht₀, ?_⟩
  have e₃ : fderiv ℝ (fderiv ℝ V) (q + s₀ • A + t₀ • B) B A =
      fderiv ℝ V (q + s₀ • A + (1 : ℝ) • B) A - fderiv ℝ V (q + s₀ • A + (0 : ℝ) • B) A := e₂
  have e₄ : fderiv ℝ V (q + s₀ • A + (1 : ℝ) • B) A -
      fderiv ℝ V (q + s₀ • A + (0 : ℝ) • B) A =
        V (q + (1 : ℝ) • A + (1 : ℝ) • B) - V (q + (1 : ℝ) • A + (0 : ℝ) • B) -
          (V (q + (0 : ℝ) • A + (1 : ℝ) • B) - V (q + (0 : ℝ) • A + (0 : ℝ) • B)) := e₁
  rw [e₃, e₄, one_smul, one_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b η : ι → ℝ}

/-- The second derivatives of a function in the coordinates. -/
def hess (V : (ι → ℝ) → ℝ) (z : ι → ℝ) (i j : ι) : ℝ :=
  fderiv ℝ (fderiv ℝ V) z (Pi.single i 1) (Pi.single j 1)

theorem hess_symm {V : (ι → ℝ) → ℝ} {z : ι → ℝ} (hV : ContDiffAt ℝ 2 V z) (i j : ι) :
    hess V z i j = hess V z j i :=
  hV.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _

/-- A bilinear form in the coordinates. -/
theorem bilin_eq_sum (L : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (x y : ι → ℝ) :
    L x y = ∑ i, ∑ j, L (Pi.single i 1) (Pi.single j 1) * (x i * y j) := by
  have h : ∀ z : ι → ℝ, z = ∑ i, z i • (Pi.single i (1 : ℝ) : ι → ℝ) := fun z ↦ by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have h1 : L x = ∑ i, x i • L (Pi.single i 1) := by
    conv_lhs => rw [h x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul L _ _
  have h2 : ∀ i, L (Pi.single i 1) y = ∑ j, y j * L (Pi.single i 1) (Pi.single j 1) := fun i ↦ by
    conv_lhs => rw [h y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul (L (Pi.single i 1)) _ _
  rw [h1, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.smul_apply, h2, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [Fintype ι] [DecidableEq ι] in
/-- A point that has gone a part of the way from `x` to `y` in every coordinate is in the box. -/
theorem move_mem {x y : ι → ℝ} (hx : x ∈ box a b) (hy : y ∈ box a b) {z c : ι → ℝ}
    (hz : ∀ i, z i = x i + c i * (y i - x i)) (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) : z ∈ box a b := by
  intro i
  have h1 := mul_nonneg (hc i).1 (sub_nonneg.2 (hy i).1)
  have h2 := mul_nonneg (sub_nonneg.2 (hc i).2) (sub_nonneg.2 (hx i).1)
  have h3 := mul_nonneg (hc i).1 (sub_nonneg.2 (hy i).2)
  have h4 := mul_nonneg (sub_nonneg.2 (hc i).2) (sub_nonneg.2 (hx i).2)
  rw [hz i]
  exact ⟨by linarith, by linarith⟩

/-- **FOUR VALUES ON A BOX.** The sum of the values of `V` at the two points between `x` and `y`
is the sum of the values at `x` and `y`, less the second derivative at one point of the box in the
two complementary parts of the difference. -/
theorem exists_four_values (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1) {V : (ι → ℝ) → ℝ}
    (hV : ∀ z ∈ box a b, ContDiffAt ℝ 2 V z) {x y : ι → ℝ} (hx : x ∈ box a b)
    (hy : y ∈ box a b) :
    ∃ z ∈ box a b, V (mix η x y) + V (mix η y x) = V x + V y -
      ∑ i, ∑ j, hess V z i j * (η i * (1 - η j) * ((y i - x i) * (y j - x j))) := by
  obtain ⟨A, hA⟩ : ∃ A : ι → ℝ, ∀ i, A i = η i * (y i - x i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ι → ℝ, ∀ i, B i = (1 - η i) * (y i - x i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨z, hz, h⟩ := exists_mixed_difference hV (q := x) (A := A) (B := B)
    fun s hs t ht ↦ move_mem hx hy (c := fun i ↦ s * η i + t * (1 - η i)) (fun i ↦ by
      change x i + s * A i + t * B i = x i + (s * η i + t * (1 - η i)) * (y i - x i)
      rw [hA, hB]
      ring) fun i ↦ by
        have h1 := mul_nonneg hs.1 (hη i).1
        have h2 := mul_nonneg ht.1 (sub_nonneg.2 (hη i).2)
        have h3 := mul_nonneg (sub_nonneg.2 hs.2) (hη i).1
        have h4 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hη i).2)
        exact ⟨by linarith, by linarith⟩
  refine ⟨z, hz, ?_⟩
  have e₁ : x + A = mix η x y := funext fun i ↦ by
    change x i + A i = x i + η i * (y i - x i)
    rw [hA]
  have e₂ : x + B = mix η y x := funext fun i ↦ by
    change x i + B i = y i + η i * (x i - y i)
    rw [hB]
    ring
  have e₃ : mix η x y + B = y := funext fun i ↦ by
    change x i + η i * (y i - x i) + B i = y i
    rw [hB]
    ring
  rw [e₁, e₂, e₃, bilin_eq_sum, Finset.sum_comm] at h
  have e₄ : ∑ i, ∑ j, hess V z i j * (η i * (1 - η j) * ((y i - x i) * (y j - x j))) =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ V) z (Pi.single j 1) (Pi.single i 1) * (B j * A i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = hess V z j i * (B j * A i)
    rw [hess_symm (hV z hz) j i, hA, hB]
    ring
  rw [e₄, ← h]
  ring

end Four

/-! ## 3. Four values of a function with bounded mixed differences -/

section Mixed

variable {ι : Type*} [DecidableEq ι] {a b η : ι → ℝ}

/-- THE MIXED DIFFERENCES OF `V` IN THE BOX, in two coordinates `i` and `j`, are at most `k i j`
times the two steps. -/
def MixedLe (V : (ι → ℝ) → ℝ) (a b : ι → ℝ) (k : ι → ι → ℝ) : Prop :=
  ∀ (i j : ι) (s t : ℝ), ∀ z ∈ box a b, z + Pi.single i s ∈ box a b →
    z + Pi.single j t ∈ box a b → z + Pi.single i s + Pi.single j t ∈ box a b →
      |V (z + Pi.single i s + Pi.single j t) - V (z + Pi.single i s) -
        (V (z + Pi.single j t) - V z)| ≤ k i j * (|s| * |t|)

/-- The mixed difference for steps in many coordinates is the sum of those for pairs of them. -/
theorem abs_mixed_le {V : (ι → ℝ) → ℝ} {k : ι → ι → ℝ} (hV : MixedLe V a b k) {q A B : ι → ℝ}
    (hbox : ∀ s t : Finset ι,
      q + ∑ i ∈ s, Pi.single i (A i) + ∑ j ∈ t, Pi.single j (B j) ∈ box a b) (s t : Finset ι) :
    |V (q + ∑ i ∈ s, Pi.single i (A i) + ∑ j ∈ t, Pi.single j (B j)) -
        V (q + ∑ i ∈ s, Pi.single i (A i)) -
          (V (q + ∑ j ∈ t, Pi.single j (B j)) - V q)| ≤
      ∑ i ∈ s, ∑ j ∈ t, k i j * (|A i| * |B j|) := by
  obtain ⟨P, hP⟩ : ∃ P : Finset ι → Finset ι → ι → ℝ, ∀ s t,
      P s t = q + ∑ i ∈ s, Pi.single i (A i) + ∑ j ∈ t, Pi.single j (B j) := ⟨_, fun _ _ ↦ rfl⟩
  have hPb : ∀ s t, P s t ∈ box a b := fun s t ↦ by
    rw [hP]
    exact hbox s t
  have hi : ∀ {i : ι} {s : Finset ι}, i ∉ s → ∀ t, P (insert i s) t = P s t + Pi.single i (A i) :=
    fun {i s} h t ↦ by
      rw [hP, hP, Finset.sum_insert h]
      abel
  have hj : ∀ {j : ι} {t : Finset ι}, j ∉ t → ∀ s, P s (insert j t) = P s t + Pi.single j (B j) :=
    fun {j t} h s ↦ by
      rw [hP, hP, Finset.sum_insert h]
      abel
  have h1 : ∀ (i : ι) (s : Finset ι), i ∉ s → ∀ t : Finset ι,
      |V (P (insert i s) t) - V (P (insert i s) ∅) - (V (P s t) - V (P s ∅))| ≤
        ∑ j ∈ t, k i j * (|A i| * |B j|) := by
    intro i s his t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hjt ih =>
      have h2 := hV i j (A i) (B j) (P s t) (hPb s t)
        (by rw [← hi his]; exact hPb _ _) (by rw [← hj hjt]; exact hPb _ _)
        (by rw [← hi his, ← hj hjt]; exact hPb _ _)
      rw [← hi his, ← hj hjt, ← hj hjt] at h2
      rw [Finset.sum_insert hjt]
      have h3 := abs_add_le
        (V (P (insert i s) (insert j t)) - V (P (insert i s) t) -
          (V (P s (insert j t)) - V (P s t)))
        (V (P (insert i s) t) - V (P (insert i s) ∅) - (V (P s t) - V (P s ∅)))
      have e : V (P (insert i s) (insert j t)) - V (P (insert i s) t) -
          (V (P s (insert j t)) - V (P s t)) +
            (V (P (insert i s) t) - V (P (insert i s) ∅) - (V (P s t) - V (P s ∅))) =
              V (P (insert i s) (insert j t)) - V (P (insert i s) ∅) -
                (V (P s (insert j t)) - V (P s ∅)) := by ring
      rw [e] at h3
      linarith
  have h4 : |V (P s t) - V (P s ∅) - (V (P ∅ t) - V (P ∅ ∅))| ≤
      ∑ i ∈ s, ∑ j ∈ t, k i j * (|A i| * |B j|) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his]
      have h3 := abs_add_le
        (V (P (insert i s) t) - V (P (insert i s) ∅) - (V (P s t) - V (P s ∅)))
        (V (P s t) - V (P s ∅) - (V (P ∅ t) - V (P ∅ ∅)))
      have e : V (P (insert i s) t) - V (P (insert i s) ∅) - (V (P s t) - V (P s ∅)) +
          (V (P s t) - V (P s ∅) - (V (P ∅ t) - V (P ∅ ∅))) =
            V (P (insert i s) t) - V (P (insert i s) ∅) - (V (P ∅ t) - V (P ∅ ∅)) := by ring
      rw [e] at h3
      linarith [h1 i s his t]
  rw [hP, hP, hP, hP, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, add_zero] at h4
  exact h4

variable [Fintype ι]

/-- FOUR VALUES OF A FUNCTION WITH BOUNDED MIXED DIFFERENCES. -/
theorem four_values_le (hη : ∀ i, η i ∈ Icc (0 : ℝ) 1) {V : (ι → ℝ) → ℝ} {k : ι → ι → ℝ}
    (hV : MixedLe V a b k) {x y : ι → ℝ} (hx : x ∈ box a b) (hy : y ∈ box a b) :
    V (mix η x y) + V (mix η y x) ≤ V x + V y +
      ∑ i, ∑ j, k i j * |η i * (1 - η j) * ((y i - x i) * (y j - x j))| := by
  obtain ⟨A, hA⟩ : ∃ A : ι → ℝ, ∀ i, A i = η i * (y i - x i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ι → ℝ, ∀ i, B i = (1 - η i) * (y i - x i) := ⟨_, fun _ ↦ rfl⟩
  have hs : ∀ (C : ι → ℝ) (s : Finset ι) (l : ι),
      (∑ i ∈ s, Pi.single i (C i) : ι → ℝ) l = if l ∈ s then C l else 0 := by
    intro C s l
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have hbox : ∀ s t : Finset ι,
      x + ∑ i ∈ s, Pi.single i (A i) + ∑ j ∈ t, Pi.single j (B j) ∈ box a b := by
    intro s t
    refine move_mem hx hy (c := fun l ↦ (if l ∈ s then η l else 0) +
      if l ∈ t then 1 - η l else 0) (fun l ↦ ?_) fun l ↦ ?_
    · change x l + (∑ i ∈ s, Pi.single i (A i) : ι → ℝ) l +
        (∑ j ∈ t, Pi.single j (B j) : ι → ℝ) l =
          x l + ((if l ∈ s then η l else 0) + if l ∈ t then 1 - η l else 0) * (y l - x l)
      rw [hs, hs, hA, hB]
      split_ifs <;> ring
    · have h1 := (hη l).1
      have h2 := (hη l).2
      change (if l ∈ s then η l else 0) + (if l ∈ t then 1 - η l else 0) ∈ Icc (0 : ℝ) 1
      split_ifs <;> constructor <;> linarith
  have h := abs_mixed_le hV hbox Finset.univ Finset.univ
  have hu : ∀ C : ι → ℝ, (∑ i, Pi.single i (C i) : ι → ℝ) = C := fun C ↦ funext fun l ↦ by
    rw [hs, ite_eq_left (Finset.mem_univ l)]
  have e₁ : x + A = mix η x y := funext fun i ↦ by
    change x i + A i = x i + η i * (y i - x i)
    rw [hA]
  have e₂ : x + B = mix η y x := funext fun i ↦ by
    change x i + B i = y i + η i * (x i - y i)
    rw [hB]
    ring
  have e₃ : mix η x y + B = y := funext fun i ↦ by
    change x i + η i * (y i - x i) + B i = y i
    rw [hB]
    ring
  rw [hu, hu, e₁, e₂, e₃] at h
  have e₄ : ∑ i, ∑ j, k i j * (|A i| * |B j|) =
      ∑ i, ∑ j, k i j * |η i * (1 - η j) * ((y i - x i) * (y j - x j))| := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← abs_mul, hA, hB]
    congr 2
    ring
  rw [e₄] at h
  linarith [(abs_le.1 h).1]

end Mixed

/-! ## 4. One ball forgets what is beyond it -/

section Ball

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b ρ : ι → ℝ} {core rim : Finset ι} {m g : ℝ}

/-- **FOUR VALUES OF TWO POTENTIALS THAT DIFFER BEYOND THE RIM.** The potential `V + G` has a part
`V` with two derivatives whose twisted form has the gap `g` for directions that vanish on the rim,
and a part `G` whose mixed differences have a twisted table with rows of at most `g`. The potential
`W` differs from it by a function that changes by at most `τ` as long as the values on the rim are
held. Then the two potentials satisfy the inequality of the four functions for the cut profile,
with an error of `2 e ^ (-m) (B + B')` and `τ`. -/
theorem four_values_of_two (hm : 0 < m) (hcore : ∀ i ∈ core, m ≤ ρ i)
    (hrim : ∀ i ∈ rim, ρ i ≤ -m) {V G W : (ι → ℝ) → ℝ}
    (hV : ∀ z ∈ box a b, ContDiffAt ℝ 2 V z)
    (htw : ∀ z ∈ box a b, ∀ w : ι → ℝ, (∀ i ∈ rim, w i = 0) → g * ∑ i, w i ^ 2 ≤
      ∑ i, ∑ j, hess V z i j * (Real.cosh ((ρ i - ρ j) / 2) * (w i * w j))) {B : ℝ}
    (hB : ∀ z ∈ box a b, ∑ i, ∑ j, |hess V z i j| *
      (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤ B)
    {k : ι → ι → ℝ} (hk0 : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i)
    (hG : MixedLe G a b k) (hg : ∀ i, ∑ j, k i j * Real.cosh ((ρ i - ρ j) / 2) ≤ g) {B' : ℝ}
    (hB' : ∑ i, ∑ j, k i j * (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤ B') {τ : ℝ}
    (hW : ∀ y ∈ box a b, ∀ y' ∈ box a b, (∀ i ∈ rim, y' i = y i) →
      W y' - (V y' + G y') ≤ W y - (V y + G y) + τ) {x y : ι → ℝ} (hx : x ∈ box a b)
    (hy : y ∈ box a b) :
    V (mix (cut core rim ρ) x y) + G (mix (cut core rim ρ) x y) + W (mix (cut core rim ρ) y x) ≤
      V x + G x + W y + (2 * Real.exp (-m) * (B + B') + τ) := by
  have hc : ∀ i, cut core rim ρ i ∈ Icc (0 : ℝ) 1 := fun i ↦ cut_mem i
  have hd : ∀ i, |y i - x i| ≤ b i - a i := fun i ↦ by
    rw [abs_le]
    exact ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hx i).1, (hy i).2]⟩
  obtain ⟨z, hz, h1⟩ := exists_four_values hc hV hx hy
  have h2 := cut_form_ge (d := fun i ↦ y i - x i) (hess_symm (hV z hz)) hm hcore hrim (htw z hz)
    hd (hB z hz)
  have h3 := four_values_le hc hG hx hy
  have h4 := cut_table_le (d := fun i ↦ y i - x i) hk0 hks hm hcore hrim hg hd hB'
  have h5 := hW y hy _ (mix_mem hc hy hx) fun i hi ↦
    mix_of_zero (cut_rim (fun h ↦ by linarith [hcore i h, hrim i hi]) hi)
  linarith

/-- **ONE BALL FORGETS WHAT IS BEYOND IT.** Under the hypotheses of `four_values_of_two` the means
of a function that reads the coordinates of the core and has its values in `[0, 1]`, under the two
laws on the box with the densities `exp (-(V + G))` and `exp (-W)`, differ by at most
`exp (2 e ^ (-m) (B + B') + τ) - 1`. -/
theorem ball_forgets (hab : ∀ i, a i < b i) (hm : 0 < m) (hcore : ∀ i ∈ core, m ≤ ρ i)
    (hrim : ∀ i ∈ rim, ρ i ≤ -m) {V G W : (ι → ℝ) → ℝ}
    (hV : ∀ z ∈ box a b, ContDiffAt ℝ 2 V z)
    (htw : ∀ z ∈ box a b, ∀ w : ι → ℝ, (∀ i ∈ rim, w i = 0) → g * ∑ i, w i ^ 2 ≤
      ∑ i, ∑ j, hess V z i j * (Real.cosh ((ρ i - ρ j) / 2) * (w i * w j))) {B : ℝ}
    (hB : ∀ z ∈ box a b, ∑ i, ∑ j, |hess V z i j| *
      (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤ B)
    {k : ι → ι → ℝ} (hk0 : ∀ i j, 0 ≤ k i j) (hks : ∀ i j, k i j = k j i)
    (hG : MixedLe G a b k) (hg : ∀ i, ∑ j, k i j * Real.cosh ((ρ i - ρ j) / 2) ≤ g) {B' : ℝ}
    (hB' : ∑ i, ∑ j, k i j * (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤ B') {τ : ℝ}
    (hτ : 0 ≤ τ) (hW : ∀ y ∈ box a b, ∀ y' ∈ box a b, (∀ i ∈ rim, y' i = y i) →
      W y' - (V y' + G y') ≤ W y - (V y + G y) + τ) (hGc : ContinuousOn G (box a b))
    (hWc : ContinuousOn W (box a b)) {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hφ1 : ∀ x, φ x ≤ 1) (hφS : ∀ x y : ι → ℝ, (∀ i ∈ core, x i = y i) → φ x = φ y) :
    (∫⁻ x, φ x * ENNReal.ofReal (Real.exp (-(V x + G x))) ∂Measure.pi (sides a b)) /
        (∫⁻ x, ENNReal.ofReal (Real.exp (-(V x + G x))) ∂Measure.pi (sides a b)) ≤
      (∫⁻ x, φ x * ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b)) /
        (∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂Measure.pi (sides a b)) +
          ENNReal.ofReal (Real.exp (2 * Real.exp (-m) * (B + B') + τ) - 1) := by
  have ha : a ∈ box a b := fun i ↦ ⟨le_rfl, (hab i).le⟩
  have hs : ∀ i, 0 ≤ b i - a i := fun i ↦ sub_nonneg.2 (hab i).le
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hs i) (hs j))))
      (hB a ha)
  have hB0' : 0 ≤ B' := le_trans (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hk0 i j) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hs i) (hs j)))) hB'
  have hVc : ContinuousOn V (box a b) := fun z hz ↦ (hV z hz).continuousAt.continuousWithinAt
  exact mean_le_add (η := cut core rim ρ) (S := core) (V := fun x ↦ V x + G x) hab
    (fun i ↦ cut_mem i) (fun i hi ↦ cut_core hi) (hVc.add hGc) hWc
    (add_nonneg (mul_nonneg (mul_pos two_pos (Real.exp_pos _)).le (add_nonneg hB0 hB0')) hτ)
    (fun x hx y hy ↦ four_values_of_two hm hcore hrim hV htw hB hk0 hks hG hg hB' hW hx hy)
    hφ hφ1 hφS

end Ball

end

end Aperanton.TwistedSecondDerivative4D
