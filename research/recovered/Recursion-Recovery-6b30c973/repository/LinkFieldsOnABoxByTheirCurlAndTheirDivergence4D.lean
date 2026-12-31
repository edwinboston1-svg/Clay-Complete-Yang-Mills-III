/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D

/-!
# Link fields on a box, by their curl and their divergence

Namespace `Aperanton.LinkFieldsOnABox4D`.

## What it binds

A site is four whole numbers. `sites k` is the box with `k μ` sites in the direction `μ`,
`links k μ` the sites from which a link of the box in the direction `μ` starts, `plaqs k a b` the
sites from which a plaquette with the axes `a` and `b` starts. A link field `w a y` with values in a
space with an inner product LIVES ON THE BOX if it is zero where no link of the box starts.
`inc w a b y` is its increment `w a (y + b) - w a y`, and `divPart (w a) a y` the part of its
divergence at `y` that belongs to the direction `a`.

## What it proves

1. THE FOURTH POWERS ON A BOX WITH FREE WALLS (`sqrt_sum_sites_pow_four_le`): the square root of the
   sum of `‖Y‖ ^ 4` is at most `2 / n ^ 2` times the sum of `‖Y‖ ^ 2` plus `72` times the sum of the
   squared increments along the links of the box, if every side has at least `n` sites.
2. SUMMATION BY PARTS (`sum_inner_inc`, `sum_mul_inc_eq`) and THE IDENTITY OF CURL AND DIVERGENCE
   (`sum_inc_le`): for a field that is zero across the walls, all squared increments together are at
   most half the squared curl over the ordered pairs of axes plus the squared divergence.
3. THE SIZE OF A LINK FIELD (`sum_sqrt_pow_four_le`): on a box with sides between `n` and `2 n`, the
   sum over the four directions of the square roots of the sums of the fourth powers is at most
   `80` times curl and divergence as in (2).
4. A FUNCTION OF THE SITES IS CLOSE TO A CONSTANT (`exists_const_sqrt_pow_four_le`), in the fourth
   powers, by `104` times its squared increments along the links.

## The use

The least frame of a field of small energy on a cube of any side: its imaginary part has
divergence zero, its curl is the field strength up to a square, and (3) bounds it by the energy
alone. (4) is the inequality with which a frame without divergence is seen to be the least one.

## The proof

(1) is the inequality of the lines of root 2692 with the variation taken along the links inside
the box only. (2) is two shifts of the sum for each pair of axes; the zeros across the walls make
all terms at the walls agree. For (3) a component is zero at the end of every line in its own
direction, so its squares are bounded by its increments along these lines. (4) takes the means
along the lines in the four directions one after the other.

## The row

Root 2692 holds the inequality of the fourth powers on a torus with periodic sums.

## The constants at the values the hypotheses force

`n` and the number of the sites do not enter the constants of (3) and (4). Four is the number of
directions, so the inequality of the fourth powers has no power of `n` in front of the increments.

## The controls

A field with one link in each direction has no curl term and the sums are equal up to the constant.
The forged claim leaves out the divergence in (3): the increments of a function that is zero near
the walls have curl zero and are not zero.

## The names it supplies

`Pt`; `sites`; `up`; `dn`; `links`; `plaqs`; `mem_sites`; `mem_links`; `mem_plaqs`; `up_self`;
`up_of_ne`; `dn_self`; `dn_of_ne`; `dn_up`; `up_dn`; `up_comm`; `up_mem_sites`; `dn_mem_links`;
`plaqs_comm`; `sum_up`; `sum_up_le`; `sum_links_le`; `swap_mem`; `swap_swap`; `sum_lines`;
`sum_le_of_line`; `ite_abs_nonneg`; `ite_sq`; `norm_sub_le_variation_of_le`;
`norm_sub_le_variation`; `sq_variation_le`; `le_mean_add_variation`; `lineBound`;
`lineBound_nonneg`; `update_up`; `le_sum_line`; `sum_sites_eq`; `coe_update`;
`sum_sites_prod_line_le`; `sum_lineBound_cube_le`; `sum_sites_pow_four_le`;
`sqrt_sum_sites_pow_four_le`; `sum_up_up`; `LivesOn`; `divPart`; `inc`; `sum_inner_same`;
`sum_inner_shift`; `sum_inner_corner`; `sum_inner_inc`; `sum_inc_le_divPart`; `sum_inc_pair_le`;
`sum_inc_le`; `sum_mul_inc_eq`; `incSq`; `sum_incSq`; `sum_line_incSq`; `sum_sq_le_of_end`;
`const_of_update`; `lineMean`; `lineMean_sub`; `lineMean_update`; `lineMean_update_of_ne`;
`sum_lineMean_sq_le`; `sum_sub_lineMean_sq_le`; `sq_norm_add_four_le`; `exists_const_sum_sq_le`;
`sq_le_four_mul`; `sum_sqrt_pow_four_le_inc`; `sum_sqrt_pow_four_le`;
`exists_const_sqrt_pow_four_le`; `sum_three_le`.

## The domain of the statements

Every box in four dimensions with sides between `n` and `2 n`, `n` any positive number; (1), (2)
and the bounds by lines for every box.
-/

set_option autoImplicit false

namespace Aperanton.LinkFieldsOnABox4D

open Finset
open scoped InnerProductSpace
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D (sum_prod_line_rpow_le
  abs_cube_sub_cube_le)

noncomputable section

/-! ## 1. Boxes of numbers -/

/-- A site: four whole numbers. -/
abbrev Pt : Type := Fin 4 → ℕ

/-- The box with `k μ` sites in the direction `μ`. -/
def sites (k : Pt) : Finset Pt := Fintype.piFinset fun i ↦ range (k i)

/-- The next site in the direction `μ`. -/
def up (y : Pt) (μ : Fin 4) : Pt := Function.update y μ (y μ + 1)

/-- The site before in the direction `μ`. -/
def dn (y : Pt) (μ : Fin 4) : Pt := Function.update y μ (y μ - 1)

/-- The sites of the box from which a link in the direction `μ` starts. -/
def links (k : Pt) (μ : Fin 4) : Finset Pt := (sites k).filter fun y ↦ y μ + 1 < k μ

/-- The sites of the box from which a plaquette with the axes `a` and `b` starts. -/
def plaqs (k : Pt) (a b : Fin 4) : Finset Pt :=
  (sites k).filter fun y ↦ y a + 1 < k a ∧ y b + 1 < k b

section Sites

variable {k y : Pt} {μ ν a b : Fin 4}

theorem mem_sites : y ∈ sites k ↔ ∀ i, y i < k i := by
  simp only [sites, Fintype.mem_piFinset, mem_range]

theorem mem_links : y ∈ links k μ ↔ y ∈ sites k ∧ y μ + 1 < k μ := mem_filter

theorem mem_plaqs : y ∈ plaqs k a b ↔ y ∈ sites k ∧ y a + 1 < k a ∧ y b + 1 < k b := mem_filter

theorem up_self (y : Pt) (μ : Fin 4) : up y μ μ = y μ + 1 := by
  simp only [up, Function.update_self]

theorem up_of_ne (y : Pt) (h : ν ≠ μ) : up y μ ν = y ν := by
  unfold up
  rw [Function.update_of_ne h]

theorem dn_self (y : Pt) (μ : Fin 4) : dn y μ μ = y μ - 1 := by
  simp only [dn, Function.update_self]

theorem dn_of_ne (y : Pt) (h : ν ≠ μ) : dn y μ ν = y ν := by
  unfold dn
  rw [Function.update_of_ne h]

theorem dn_up (y : Pt) (μ : Fin 4) : dn (up y μ) μ = y := by
  unfold dn
  rw [up_self, Nat.add_sub_cancel]
  unfold up
  rw [Function.update_idem, Function.update_eq_self]

theorem up_dn (h : 0 < y μ) : up (dn y μ) μ = y := by
  unfold up
  rw [dn_self, Nat.sub_add_cancel h]
  unfold dn
  rw [Function.update_idem, Function.update_eq_self]

theorem up_comm (y : Pt) (a b : Fin 4) : up (up y a) b = up (up y b) a := by
  by_cases h : a = b
  · rw [h]
  · have h' : b ≠ a := fun e ↦ h e.symm
    funext i
    by_cases h1 : i = a
    · rw [h1, up_of_ne _ h, up_self, up_self, up_of_ne _ h]
    · by_cases h2 : i = b
      · rw [h2, up_self, up_of_ne _ h', up_of_ne _ h', up_self]
      · rw [up_of_ne _ h2, up_of_ne _ h1, up_of_ne _ h1, up_of_ne _ h2]

theorem up_mem_sites (hy : y ∈ links k μ) : up y μ ∈ sites k := by
  have h1 := mem_sites.1 (mem_links.1 hy).1
  refine mem_sites.2 fun i ↦ ?_
  by_cases h : i = μ
  · rw [h, up_self]
    exact (mem_links.1 hy).2
  · rw [up_of_ne _ h]
    exact h1 i

theorem dn_mem_links (hy : y ∈ sites k) (h0 : 0 < y μ) : dn y μ ∈ links k μ := by
  have h1 := mem_sites.1 hy
  have h2 := h1 μ
  refine mem_links.2 ⟨mem_sites.2 fun i ↦ ?_, ?_⟩
  · by_cases h : i = μ
    · rw [h, dn_self]
      omega
    · rw [dn_of_ne _ h]
      exact h1 i
  · rw [dn_self]
    omega

theorem plaqs_comm (k : Pt) (a b : Fin 4) : plaqs k b a = plaqs k a b :=
  filter_congr fun _ _ ↦ and_comm

/-- **Summation by shifts**: the links in the direction `μ` by their last and by their first
sites. -/
theorem sum_up {M : Type*} [AddCommMonoid M] (k : Pt) (μ : Fin 4) (h : Pt → M) :
    ∑ y ∈ links k μ, h (up y μ) = ∑ y ∈ (sites k).filter (fun y ↦ 0 < y μ), h y := by
  refine sum_nbij' (fun y ↦ up y μ) (fun y ↦ dn y μ) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y _ ↦ dn_up y μ) (fun y hy ↦ ?_) fun y _ ↦ rfl
  · have h1 : 0 < up y μ μ := by
      rw [up_self]
      exact Nat.succ_pos _
    exact mem_filter.2 ⟨up_mem_sites hy, h1⟩
  · exact dn_mem_links (mem_filter.1 hy).1 (mem_filter.1 hy).2
  · exact up_dn (mem_filter.1 hy).2

/-- The sum over the last sites of the links is at most the sum over the box. -/
theorem sum_up_le (k : Pt) (μ : Fin 4) {h : Pt → ℝ} (h0 : ∀ y, 0 ≤ h y) :
    ∑ y ∈ links k μ, h (up y μ) ≤ ∑ y ∈ sites k, h y := by
  rw [sum_up]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ h0 y

theorem sum_links_le (k : Pt) (μ : Fin 4) {h : Pt → ℝ} (h0 : ∀ y, 0 ≤ h y) :
    ∑ y ∈ links k μ, h y ≤ ∑ y ∈ sites k, h y :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ h0 y

theorem swap_mem {p : Pt × ℕ} (hp : p ∈ sites k ×ˢ range (k μ)) :
    (Function.update p.1 μ p.2, p.1 μ) ∈ sites k ×ˢ range (k μ) := by
  have h1 := mem_sites.1 (mem_product.1 hp).1
  have h2 := mem_range.1 (mem_product.1 hp).2
  refine mem_product.2 ⟨mem_sites.2 fun i ↦ ?_, mem_range.2 (h1 μ)⟩
  change Function.update p.1 μ p.2 i < k i
  by_cases h : i = μ
  · rw [h, Function.update_self]
    exact h2
  · rw [Function.update_of_ne h]
    exact h1 i

theorem swap_swap (μ : Fin 4) (p : Pt × ℕ) :
    (Function.update (Function.update p.1 μ p.2) μ (p.1 μ), Function.update p.1 μ p.2 μ) = p := by
  refine Prod.ext ?_ ?_
  · change Function.update (Function.update p.1 μ p.2) μ (p.1 μ) = p.1
    rw [Function.update_idem, Function.update_eq_self]
  · change Function.update p.1 μ p.2 μ = p.2
    rw [Function.update_self]

/-- Every site is met `k μ` times when the line in the direction `μ` is run through from each of
its sites. -/
theorem sum_lines (k : Pt) (μ : Fin 4) (F : Pt → ℝ) :
    ∑ y ∈ sites k, ∑ j ∈ range (k μ), F (Function.update y μ j) = k μ * ∑ y ∈ sites k, F y := by
  have h : ∑ p ∈ sites k ×ˢ range (k μ), F (Function.update p.1 μ p.2) =
      ∑ p ∈ sites k ×ˢ range (k μ), F p.1 :=
    sum_nbij' (fun p ↦ (Function.update p.1 μ p.2, p.1 μ))
      (fun p ↦ (Function.update p.1 μ p.2, p.1 μ)) (fun _ hp ↦ swap_mem hp)
      (fun _ hp ↦ swap_mem hp) (fun p _ ↦ swap_swap μ p) (fun p _ ↦ swap_swap μ p) fun _ _ ↦ rfl
  calc ∑ y ∈ sites k, ∑ j ∈ range (k μ), F (Function.update y μ j)
      = ∑ p ∈ sites k ×ˢ range (k μ), F (Function.update p.1 μ p.2) :=
        (sum_product (sites k) (range (k μ)) fun p ↦ F (Function.update p.1 μ p.2)).symm
    _ = ∑ p ∈ sites k ×ˢ range (k μ), F p.1 := h
    _ = ∑ y ∈ sites k, ∑ _j ∈ range (k μ), F y :=
        sum_product (sites k) (range (k μ)) fun p ↦ F p.1
    _ = k μ * ∑ y ∈ sites k, F y := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [mul_sum]

/-- A bound by the line through each site is a bound on the box. -/
theorem sum_le_of_line {B A : Pt → ℝ}
    (h : ∀ y ∈ sites k, B y ≤ k μ * ∑ j ∈ range (k μ), A (Function.update y μ j)) :
    ∑ y ∈ sites k, B y ≤ (k μ : ℝ) ^ 2 * ∑ y ∈ sites k, A y := by
  have h1 := sum_le_sum h
  rw [← mul_sum, sum_lines, ← mul_assoc, ← sq] at h1
  exact h1

end Sites

/-! ## 2. The inequality of the fourth powers on a box -/

theorem ite_abs_nonneg (p : Prop) [Decidable p] (x : ℝ) : 0 ≤ if p then |x| else 0 := by
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem ite_sq (p : Prop) [Decidable p] (x : ℝ) :
    (if p then x else 0) ^ 2 = if p then x ^ 2 else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact zero_pow two_ne_zero

section Line

variable {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}

theorem norm_sub_le_variation_of_le (f : ℕ → E) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    ‖f i - f j‖ ≤ ∑ t ∈ range m, if t + 1 < m then ‖f (t + 1) - f t‖ else 0 := by
  have h1 := dist_le_Ico_sum_dist f hij
  rw [dist_eq_norm] at h1
  refine h1.trans ?_
  have e : ∀ t ∈ Ico i j, dist (f t) (f (t + 1)) = ‖f (t + 1) - f t‖ := fun t _ ↦ by
    rw [dist_comm, dist_eq_norm]
  rw [sum_congr rfl e, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) fun t _ _ ↦ norm_nonneg _
  have h4 := (mem_Ico.1 ht).2
  have h5 : t + 1 < m := by omega
  have h6 : t < m := by omega
  exact mem_filter.2 ⟨mem_range.2 h6, h5⟩

/-- The increments of a sequence bound the difference of any two of its first `m` values. -/
theorem norm_sub_le_variation (f : ℕ → E) {i j : ℕ} (hi : i < m) (hj : j < m) :
    ‖f i - f j‖ ≤ ∑ t ∈ range m, if t + 1 < m then ‖f (t + 1) - f t‖ else 0 := by
  rcases le_total i j with h | h
  · exact norm_sub_le_variation_of_le f h hj
  · rw [norm_sub_rev]
    exact norm_sub_le_variation_of_le f h hi

theorem sq_variation_le (f : ℕ → E) :
    (∑ t ∈ range m, if t + 1 < m then ‖f (t + 1) - f t‖ else 0) ^ 2 ≤
      m * ∑ t ∈ range m, if t + 1 < m then ‖f (t + 1) - f t‖ ^ 2 else 0 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range m)
    (f := fun t ↦ if t + 1 < m then ‖f (t + 1) - f t‖ else 0)
  rw [card_range] at h
  refine h.trans (le_of_eq ?_)
  refine congrArg (fun x : ℝ ↦ (m : ℝ) * x) (sum_congr rfl fun t _ ↦ ?_)
  exact ite_sq _ _

end Line

/-- **A function on `m` numbers is at most its mean plus its variation.** -/
theorem le_mean_add_variation {m : ℕ} (f : ℕ → ℝ) {s : ℕ} (hs : s < m) :
    f s ≤ (∑ t ∈ range m, f t) / m +
      ∑ t ∈ range m, if t + 1 < m then |f (t + 1) - f t| else 0 := by
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ t ∈ range m, if t + 1 < m then |f (t + 1) - f t| else 0 :=
    ⟨_, rfl⟩
  have h5 : ∀ t ∈ range m, f s ≤ f t + V := fun t ht ↦ by
    have h6 := norm_sub_le_variation f hs (mem_range.1 ht)
    simp only [Real.norm_eq_abs] at h6
    rw [← hV] at h6
    have h7 := le_abs_self (f s - f t)
    linarith
  have h8 := sum_le_sum h5
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at h8
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have e : (∑ t ∈ range m, f t) / m * m = ∑ t ∈ range m, f t := div_mul_cancel₀ _ hm.ne'
  rw [← hV]
  refine le_of_mul_le_mul_left ?_ hm
  rw [mul_add, mul_comm (m : ℝ) (_ / _), e]
  exact h8

section Fourth

variable {k y : Pt} {μ : Fin 4}

/-- The line bound of a function on the box: its value over `n` plus the sizes of its increments
along the links of the box that start at the site. -/
def lineBound (k : Pt) (n : ℝ) (f : Pt → ℝ) (y : Pt) : ℝ :=
  f y / n + ∑ μ, if y μ + 1 < k μ then |f (up y μ) - f y| else 0

theorem lineBound_nonneg {n : ℝ} (hn : 0 < n) {f : Pt → ℝ} (hf : ∀ y, 0 ≤ f y) (y : Pt) :
    0 ≤ lineBound k n f y :=
  add_nonneg (div_nonneg (hf y) hn.le) (sum_nonneg fun _ _ ↦ ite_abs_nonneg _ _)

theorem update_up (y : Pt) (μ : Fin 4) (j : ℕ) :
    Function.update y μ (j + 1) = up (Function.update y μ j) μ := by
  unfold up
  rw [Function.update_self, Function.update_idem]

/-- A function that is at least zero is at most the sum of its line bound over each of the four
lines through the site. -/
theorem le_sum_line {n : ℝ} (hn : 0 < n) {f : Pt → ℝ} (hf : ∀ y, 0 ≤ f y) (hy : y ∈ sites k)
    (hk : n ≤ k μ) :
    f y ≤ ∑ j ∈ range (k μ), lineBound k n f (Function.update y μ j) := by
  have h := le_mean_add_variation (fun j ↦ f (Function.update y μ j)) (mem_sites.1 hy μ)
  simp only [Function.update_eq_self] at h
  refine h.trans ?_
  unfold lineBound
  rw [sum_add_distrib]
  refine add_le_add ?_ (sum_le_sum fun j _ ↦ ?_)
  · rw [sum_div]
    exact sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (hf _) hn hk
  · have e1 : Function.update y μ j μ = j := Function.update_self ..
    have h1 := single_le_sum (f := fun ν ↦ if Function.update y μ j ν + 1 < k ν then
      |f (up (Function.update y μ j) ν) - f (Function.update y μ j)| else 0)
      (fun ν _ ↦ ite_abs_nonneg _ _) (mem_univ μ)
    refine le_trans (le_of_eq ?_) h1
    rw [e1, update_up]

/-- The sum over the box as a sum over a product of four finite types. -/
theorem sum_sites_eq (k : Pt) (F : Pt → ℝ) :
    ∑ y ∈ sites k, F y = ∑ z : (∀ i, Fin (k i)), F fun i ↦ (z i : ℕ) := by
  symm
  refine sum_bij (fun z _ i ↦ (z i : ℕ)) (fun z _ ↦ mem_sites.2 fun i ↦ (z i).2) ?_ ?_
    fun _ _ ↦ rfl
  · intro z _ z' _ h
    funext i
    exact Fin.ext (congrFun h i)
  · intro y hy
    exact ⟨fun i ↦ ⟨y i, mem_sites.1 hy i⟩, mem_univ _, rfl⟩

theorem coe_update (z : ∀ i, Fin (k i)) (μ : Fin 4) (t : Fin (k μ)) :
    (fun i ↦ ((Function.update z μ t i : Fin (k i)) : ℕ)) =
      Function.update (fun i ↦ (z i : ℕ)) μ (t : ℕ) := by
  funext i
  by_cases h : i = μ
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- The grid-lines inequality on the box. -/
theorem sum_sites_prod_line_le (k : Pt) {g : Pt → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ sites k, ∏ μ, (∑ j ∈ range (k μ), g (Function.update y μ j)) ^ (1 / 3 : ℝ) ≤
      (∑ y ∈ sites k, g y) ^ (4 / 3 : ℝ) := by
  have h := sum_prod_line_rpow_le (A := fun i ↦ Fin (k i)) (fun z ↦ g fun i ↦ (z i : ℕ))
    fun z ↦ hg _
  rw [sum_sites_eq k g, sum_sites_eq k]
  refine le_trans (le_of_eq (sum_congr rfl fun z _ ↦ prod_congr rfl fun μ _ ↦ ?_)) h
  refine congrArg (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) ?_
  rw [sum_range]
  exact sum_congr rfl fun t _ ↦ (congrArg g (coe_update z μ t)).symm

theorem sum_lineBound_cube_le {n : ℝ} (hn : 0 < n) {u : Pt → ℝ} (hu : ∀ y, 0 ≤ u y) :
    ∑ y ∈ sites k, lineBound k n (fun z ↦ u z ^ 3) y ≤
      √(∑ y ∈ sites k, u y ^ 4) * (√(∑ y ∈ sites k, u y ^ 2) / n +
        3 * ∑ μ, √(∑ y ∈ links k μ, (u (up y μ) - u y) ^ 2)) := by
  have e2 : ∀ y : Pt, (u y ^ 2) ^ 2 = u y ^ 4 := fun y ↦ by ring
  have h1 : ∑ y ∈ sites k, u y ^ 3 ≤
      √(∑ y ∈ sites k, u y ^ 4) * √(∑ y ∈ sites k, u y ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (sites k) (fun y ↦ u y ^ 2) u
    have e1 : ∀ y, u y ^ 2 * u y = u y ^ 3 := fun y ↦ by ring
    simp only [e1, e2] at h
    exact h
  have h2 : ∀ μ, ∑ y ∈ sites k, (if y μ + 1 < k μ then |u (up y μ) ^ 3 - u y ^ 3| else 0) ≤
      √(∑ y ∈ sites k, u y ^ 4) * (3 * √(∑ y ∈ links k μ, (u (up y μ) - u y) ^ 2)) := by
    intro μ
    rw [← sum_filter]
    have a1 := Real.sum_mul_le_sqrt_mul_sqrt (links k μ)
      (fun y ↦ |u (up y μ) - u y|) (fun y ↦ u (up y μ) ^ 2)
    have a2 := Real.sum_mul_le_sqrt_mul_sqrt (links k μ)
      (fun y ↦ |u (up y μ) - u y|) (fun y ↦ u y ^ 2)
    simp only [sq_abs, e2] at a1 a2
    have b1 : ∑ y ∈ links k μ, u (up y μ) ^ 4 ≤ ∑ y ∈ sites k, u y ^ 4 :=
      sum_up_le k μ (h := fun y ↦ u y ^ 4) fun y ↦ pow_nonneg (hu y) 4
    have b2 : ∑ y ∈ links k μ, u y ^ 4 ≤ ∑ y ∈ sites k, u y ^ 4 :=
      sum_links_le k μ fun y ↦ pow_nonneg (hu y) 4
    obtain ⟨D, hD⟩ : ∃ D, D = √(∑ y ∈ links k μ, (u (up y μ) - u y) ^ 2) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = √(∑ y ∈ sites k, u y ^ 4) := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact Real.sqrt_nonneg _
    rw [← hD] at a1 a2
    have c1 := a1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt b1) hD0)
    have c2 := a2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt b2) hD0)
    rw [← hF] at c1 c2
    rw [← hD, ← hF]
    calc ∑ y ∈ (sites k).filter (fun y ↦ y μ + 1 < k μ), |u (up y μ) ^ 3 - u y ^ 3|
        ≤ ∑ y ∈ links k μ, 3 / 2 * (|u (up y μ) - u y| * u (up y μ) ^ 2 +
            |u (up y μ) - u y| * u y ^ 2) :=
          sum_le_sum fun y _ ↦ abs_cube_sub_cube_le (hu _) (hu y)
      _ = 3 / 2 * (∑ y ∈ links k μ, |u (up y μ) - u y| * u (up y μ) ^ 2 +
            ∑ y ∈ links k μ, |u (up y μ) - u y| * u y ^ 2) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ 3 / 2 * (D * F + D * F) := by linarith
      _ = F * (3 * D) := by ring
  have h3 := sum_le_sum fun μ (_ : μ ∈ (univ : Finset (Fin 4))) ↦ h2 μ
  rw [← mul_sum, ← mul_sum] at h3
  have h4 := div_le_div_of_nonneg_right h1 hn.le
  simp only [lineBound]
  rw [sum_add_distrib, ← sum_div, sum_comm, mul_add, ← mul_div_assoc]
  exact add_le_add h4 h3

/-- **THE INEQUALITY OF THE FOURTH POWERS ON A BOX WITH FREE WALLS.** Only the increments along the
links of the box are read. -/
theorem sum_sites_pow_four_le {n : ℝ} (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) {u : Pt → ℝ}
    (hu : ∀ y, 0 ≤ u y) :
    ∑ y ∈ sites k, u y ^ 4 ≤ (√(∑ y ∈ sites k, u y ^ 2) / n +
      3 * ∑ μ, √(∑ y ∈ links k μ, (u (up y μ) - u y) ^ 2)) ^ 4 := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ y ∈ sites k, u y ^ 4 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = √(∑ y ∈ sites k, u y ^ 2) / n +
      3 * ∑ μ, √(∑ y ∈ links k μ, (u (up y μ) - u y) ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ y ∈ sites k, lineBound k n (fun z ↦ u z ^ 3) y := ⟨_, rfl⟩
  have hu3 : ∀ y, 0 ≤ u y ^ 3 := fun y ↦ pow_nonneg (hu y) 3
  have hl0 : ∀ y, 0 ≤ lineBound k n (fun z ↦ u z ^ 3) y := fun y ↦ lineBound_nonneg hn hu3 y
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact sum_nonneg fun y _ ↦ pow_nonneg (hu y) 4
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact sum_nonneg fun y _ ↦ hl0 y
  have h1 : T ≤ G ^ (4 / 3 : ℝ) := by
    rw [hT, hG]
    refine le_trans (sum_le_sum fun y hy ↦ ?_) (sum_sites_prod_line_le k hl0)
    have e : u y ^ 4 = ∏ _μ : Fin 4, (u y ^ 3) ^ (1 / 3 : ℝ) := by
      have e3 : (u y ^ 3) ^ (1 / 3 : ℝ) = u y := by
        have h := Real.pow_rpow_inv_natCast (hu y) (n := 3) (by norm_num)
        rwa [Nat.cast_ofNat, ← one_div] at h
      rw [e3, prod_const, card_univ, Fintype.card_fin]
    rw [e]
    exact prod_le_prod₀ (fun μ _ ↦ Real.rpow_nonneg (hu3 y) _) fun μ _ ↦
      Real.rpow_le_rpow (hu3 y) (le_sum_line hn hu3 hy (hk μ)) (by norm_num)
  have h2 : G ≤ √T * K := by
    rw [hG, hT, hK]
    exact sum_lineBound_cube_le hn hu
  rw [← hT, ← hK]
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
  have hK4 : 0 ≤ K ^ 4 := by positivity
  rcases hT0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hK4
  · have h5 : T ^ 2 * T ≤ T ^ 2 * K ^ 4 := by
      have e : T ^ 2 * T = T ^ 3 := by ring
      rw [e]
      exact h3.trans h4
    exact le_of_mul_le_mul_left h5 (pow_pos h0 2)

/-- **The square form**, for functions with values in a normed space: the square root of the sum of
the fourth powers is at most twice the sum of the squares over `n²` plus `72` times the sum of the
squared increments along the links of the box. -/
theorem sqrt_sum_sites_pow_four_le {E : Type*} [SeminormedAddCommGroup E] {n : ℝ} (hn : 0 < n)
    (hk : ∀ μ, n ≤ k μ) (Y : Pt → E) :
    √(∑ y ∈ sites k, ‖Y y‖ ^ 4) ≤ 2 * ((∑ y ∈ sites k, ‖Y y‖ ^ 2) / n ^ 2) +
      72 * ∑ μ, ∑ y ∈ links k μ, ‖Y (up y μ) - Y y‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = √(∑ y ∈ sites k, ‖Y y‖ ^ 2) / n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ μ, √(∑ y ∈ links k μ, ‖Y (up y μ) - Y y‖ ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact div_nonneg (Real.sqrt_nonneg _) hn.le
  have h0 : ∑ μ, √(∑ y ∈ links k μ, (‖Y (up y μ)‖ - ‖Y y‖) ^ 2) ≤ b := by
    rw [hb]
    refine sum_le_sum fun μ _ ↦ Real.sqrt_le_sqrt (sum_le_sum fun y _ ↦ ?_)
    rw [← sq_abs (‖Y (up y μ)‖ - ‖Y y‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have h1 : √(∑ y ∈ sites k, ‖Y y‖ ^ 4) ≤ (a + 3 * b) ^ 2 := by
    have h := sum_sites_pow_four_le hn hk (u := fun y ↦ ‖Y y‖) fun y ↦ norm_nonneg _
    rw [← ha] at h
    have h5 : 0 ≤ ∑ μ, √(∑ y ∈ links k μ, (‖Y (up y μ)‖ - ‖Y y‖) ^ 2) :=
      sum_nonneg fun μ _ ↦ Real.sqrt_nonneg _
    have h6 := h.trans (pow_le_pow_left₀ (add_nonneg ha0 (mul_nonneg (by norm_num) h5))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 (by norm_num))) 4)
    have h7 := Real.sqrt_le_sqrt h6
    have e : (a + 3 * b) ^ 4 = ((a + 3 * b) ^ 2) ^ 2 := by ring
    rw [e, Real.sqrt_sq (sq_nonneg _)] at h7
    exact h7
  have h2 : a ^ 2 = (∑ y ∈ sites k, ‖Y y‖ ^ 2) / n ^ 2 := by
    rw [ha, div_pow, Real.sq_sqrt (sum_nonneg fun y _ ↦ sq_nonneg _)]
  have h3 : b ^ 2 ≤ 4 * ∑ μ, ∑ y ∈ links k μ, ‖Y (up y μ) - Y y‖ ^ 2 := by
    rw [hb]
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4)))
      (f := fun μ ↦ √(∑ y ∈ links k μ, ‖Y (up y μ) - Y y‖ ^ 2))
    have e : ∀ μ, √(∑ y ∈ links k μ, ‖Y (up y μ) - Y y‖ ^ 2) ^ 2 =
        ∑ y ∈ links k μ, ‖Y (up y μ) - Y y‖ ^ 2 := fun μ ↦
      Real.sq_sqrt (sum_nonneg fun y _ ↦ sq_nonneg _)
    simp only [e] at h
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  rw [← h2]
  nlinarith [sq_nonneg (a - 3 * b)]

end Fourth

/-! ## 3. Increments of a link field are its curl and its divergence -/

section Parts

variable {k : Pt} {a b : Fin 4}

/-- Both ends moved: the plaquettes by their corner that is farthest from the start. -/
theorem sum_up_up {M : Type*} [AddCommMonoid M] (k : Pt) (hab : a ≠ b) (h : Pt → M) :
    ∑ y ∈ plaqs k a b, h (up (up y a) b) =
      ∑ y ∈ (sites k).filter (fun y ↦ 0 < y a ∧ 0 < y b), h y := by
  have hba : b ≠ a := hab.symm
  refine sum_nbij' (fun y ↦ up (up y a) b) (fun y ↦ dn (dn y b) a) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (fun y _ ↦ ?_) (fun y hy ↦ ?_) fun y _ ↦ rfl
  · obtain ⟨h1, h2, h3⟩ := mem_plaqs.1 hy
    have h4 : up y a b + 1 < k b := by
      rw [up_of_ne _ hba]
      exact h3
    have h5 : up y a ∈ links k b := mem_links.2 ⟨up_mem_sites (mem_links.2 ⟨h1, h2⟩), h4⟩
    have h6 : 0 < up (up y a) b a := by
      rw [up_of_ne _ hab, up_self]
      exact Nat.succ_pos _
    have h7 : 0 < up (up y a) b b := by
      rw [up_self]
      exact Nat.succ_pos _
    exact mem_filter.2 ⟨up_mem_sites h5, h6, h7⟩
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy
    have h4 := dn_mem_links h1 h3
    have h5 : 0 < dn y b a := by
      rw [dn_of_ne _ hab]
      exact h2
    have h6 := dn_mem_links (mem_links.1 h4).1 h5
    have h7 : dn (dn y b) a b + 1 < k b := by
      rw [dn_of_ne _ hba]
      exact (mem_links.1 h4).2
    exact mem_plaqs.2 ⟨(mem_links.1 h6).1, (mem_links.1 h6).2, h7⟩
  · rw [dn_up, dn_up]
  · obtain ⟨_, h2, h3⟩ := mem_filter.1 hy
    have h5 : 0 < dn y b a := by
      rw [dn_of_ne _ hab]
      exact h2
    rw [up_dn h5, up_dn h3]

/-- The field `F` of the links in the direction `a` lives on the box: it is zero where no link of
the box starts. -/
def LivesOn {E : Type*} [Zero E] (k : Pt) (a : Fin 4) (F : Pt → E) : Prop :=
  ∀ y, ¬ y a + 1 < k a → F y = 0

/-- The part of the divergence at `y` that belongs to the direction `a`: the link that starts at
`y` minus the link that ends there. -/
def divPart {E : Type*} [AddCommGroup E] (F : Pt → E) (a : Fin 4) (y : Pt) : E :=
  F y - if 0 < y a then F (dn y a) else 0

/-- The increment of the component `a` of a link field in the direction `b`. -/
def inc {E : Type*} [AddCommGroup E] (w : Fin 4 → Pt → E) (a b : Fin 4) (y : Pt) : E :=
  w a (up y b) - w a y

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F G : Pt → E}

theorem sum_inner_same (hF : LivesOn k a F) (hG : LivesOn k b G) :
    ∑ y ∈ sites k, ⟪F y, G y⟫_ℝ = ∑ y ∈ plaqs k a b, ⟪F y, G y⟫_ℝ := by
  symm
  refine sum_subset (filter_subset _ _) fun y hy hy' ↦ ?_
  by_cases h1 : y a + 1 < k a
  · have h2 : ¬ y b + 1 < k b := fun h2 ↦ hy' (mem_plaqs.2 ⟨hy, h1, h2⟩)
    rw [hG _ h2, inner_zero_right]
  · rw [hF _ h1, inner_zero_left]

theorem sum_inner_shift (hab : a ≠ b) (hF : LivesOn k a F) (G : Pt → E) :
    ∑ y ∈ sites k, ⟪F y, if 0 < y b then G (dn y b) else 0⟫_ℝ =
      ∑ y ∈ plaqs k a b, ⟪F (up y b), G y⟫_ℝ := by
  have e1 : ∀ y, ⟪F y, if 0 < y b then G (dn y b) else 0⟫_ℝ =
      if 0 < y b then ⟪F y, G (dn y b)⟫_ℝ else 0 := fun y ↦ by
    by_cases h : 0 < y b
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, inner_zero_right]
  have e2 : ∑ y ∈ links k b, ⟪F (up y b), G (dn (up y b) b)⟫_ℝ =
      ∑ y ∈ (sites k).filter (fun y ↦ 0 < y b), ⟪F y, G (dn y b)⟫_ℝ :=
    sum_up k b fun y ↦ ⟪F y, G (dn y b)⟫_ℝ
  rw [sum_congr rfl fun y _ ↦ e1 y, ← sum_filter, ← e2]
  simp only [dn_up]
  symm
  refine sum_subset (fun y hy ↦ ?_) fun y hy hy' ↦ ?_
  · have h := mem_plaqs.1 hy
    exact mem_links.2 ⟨h.1, h.2.2⟩
  · have h := mem_links.1 hy
    have h1 : ¬ y a + 1 < k a := fun h2 ↦ hy' (mem_plaqs.2 ⟨h.1, h2, h.2⟩)
    have h3 : ¬ up y b a + 1 < k a := by
      rw [up_of_ne _ hab]
      exact h1
    rw [hF _ h3, inner_zero_left]

theorem sum_inner_corner (hab : a ≠ b) (F G : Pt → E) :
    ∑ y ∈ sites k, ⟪if 0 < y a then F (dn y a) else 0, if 0 < y b then G (dn y b) else 0⟫_ℝ =
      ∑ y ∈ plaqs k a b, ⟪F (up y b), G (up y a)⟫_ℝ := by
  have e1 : ∀ y, ⟪if 0 < y a then F (dn y a) else 0, if 0 < y b then G (dn y b) else 0⟫_ℝ =
      if 0 < y a ∧ 0 < y b then ⟪F (dn y a), G (dn y b)⟫_ℝ else 0 := fun y ↦ by
    by_cases h1 : 0 < y a
    · by_cases h2 : 0 < y b
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
      · have h3 : ¬ (0 < y a ∧ 0 < y b) := fun h ↦ h2 h.2
        rw [ite_eq_right h2, inner_zero_right, ite_eq_right h3]
    · have h3 : ¬ (0 < y a ∧ 0 < y b) := fun h ↦ h1 h.1
      rw [ite_eq_right h1, inner_zero_left, ite_eq_right h3]
  have e2 : ∑ y ∈ plaqs k a b,
      ⟪F (dn (up (up y a) b) a), G (dn (up (up y a) b) b)⟫_ℝ =
      ∑ y ∈ (sites k).filter (fun y ↦ 0 < y a ∧ 0 < y b), ⟪F (dn y a), G (dn y b)⟫_ℝ :=
    sum_up_up k hab fun y ↦ ⟪F (dn y a), G (dn y b)⟫_ℝ
  rw [sum_congr rfl fun y _ ↦ e1 y, ← sum_filter, ← e2]
  refine sum_congr rfl fun y _ ↦ ?_
  have e3 : dn (up (up y a) b) b = up y a := dn_up _ _
  have e4 : dn (up (up y a) b) a = up y b := by
    rw [up_comm]
    exact dn_up _ _
  rw [e3, e4]

/-- **Summation by parts for two link fields**: the mixed products over the plaquettes are the
mixed products of the parts of the divergence over the sites. -/
theorem sum_inner_inc (hab : a ≠ b) (hF : LivesOn k a F) (hG : LivesOn k b G) :
    ∑ y ∈ plaqs k a b, ⟪F (up y b) - F y, G (up y a) - G y⟫_ℝ =
      ∑ y ∈ sites k, ⟪divPart F a y, divPart G b y⟫_ℝ := by
  have h1 := sum_inner_same hF hG
  have h2 := sum_inner_shift hab hF G
  have h3 := sum_inner_shift hab.symm hG F
  have h4 := sum_inner_corner (k := k) hab F G
  rw [plaqs_comm] at h3
  have h5 : ∑ y ∈ sites k, ⟪if 0 < y a then F (dn y a) else 0, G y⟫_ℝ =
      ∑ y ∈ plaqs k a b, ⟪F y, G (up y a)⟫_ℝ :=
    (sum_congr rfl fun y _ ↦ real_inner_comm _ _).trans
      (h3.trans (sum_congr rfl fun y _ ↦ real_inner_comm _ _))
  simp only [divPart, inner_sub_left, inner_sub_right, sum_sub_distrib]
  linarith

omit [InnerProductSpace ℝ E] in
theorem sum_inc_le_divPart (F : Pt → E) :
    ∑ y ∈ links k a, ‖F (up y a) - F y‖ ^ 2 ≤ ∑ y ∈ sites k, ‖divPart F a y‖ ^ 2 := by
  have e1 : ∀ y ∈ links k a, ‖F (up y a) - F y‖ ^ 2 = ‖divPart F a (up y a)‖ ^ 2 := by
    intro y _
    have h0 : 0 < up y a a := by
      rw [up_self]
      exact Nat.succ_pos _
    unfold divPart
    rw [ite_eq_left h0, dn_up]
  rw [sum_congr rfl e1]
  exact sum_up_le k a (h := fun y ↦ ‖divPart F a y‖ ^ 2) fun y ↦ sq_nonneg _

/-- One pair of directions: the increments of the component `a` in the direction `b`, by the
plaquettes with the axes `a` and `b` and by the parts of the divergence. -/
theorem sum_inc_pair_le {w : Fin 4 → Pt → E} (hw : ∀ a, LivesOn k a (w a)) (a b : Fin 4) :
    ∑ y ∈ links k b, ‖inc w a b y‖ ^ 2 ≤
      (∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 -
        ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ) +
        ∑ y ∈ sites k, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ := by
  by_cases hab : a = b
  · rw [← hab]
    have h := sum_inc_le_divPart (k := k) (a := a) (w a)
    simp only [real_inner_self_eq_norm_sq]
    unfold inc
    linarith
  · have h1 : ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ =
        ∑ y ∈ sites k, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ := sum_inner_inc hab (hw a) (hw b)
    have h2 : ∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 = ∑ y ∈ links k b, ‖inc w a b y‖ ^ 2 := by
      refine sum_subset (fun y hy ↦ ?_) fun y hy hy' ↦ ?_
      · have h := mem_plaqs.1 hy
        exact mem_links.2 ⟨h.1, h.2.2⟩
      · have h := mem_links.1 hy
        have h1 : ¬ y a + 1 < k a := fun h2 ↦ hy' (mem_plaqs.2 ⟨h.1, h2, h.2⟩)
        have h3 : ¬ up y b a + 1 < k a := by
          rw [up_of_ne _ hab]
          exact h1
        unfold inc
        rw [hw a _ h3, hw a _ h1, sub_zero, norm_zero]
        exact zero_pow two_ne_zero
    rw [h1, h2]
    linarith

/-- **ALL INCREMENTS OF A LINK FIELD, BY ITS CURL AND ITS DIVERGENCE**, on a box with free walls,
for a field that is zero across the walls. -/
theorem sum_inc_le {w : Fin 4 → Pt → E} (hw : ∀ a, LivesOn k a (w a)) :
    ∑ a, ∑ b, ∑ y ∈ links k b, ‖inc w a b y‖ ^ 2 ≤
      1 / 2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖inc w a b y - inc w b a y‖ ^ 2 +
        ∑ y ∈ sites k, ‖∑ a, divPart (w a) a y‖ ^ 2 := by
  have e1 : ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖inc w a b y - inc w b a y‖ ^ 2 =
      2 * ∑ a, ∑ b, (∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 -
        ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ) := by
    have h1 : ∀ a b, ∑ y ∈ plaqs k a b, ‖inc w a b y - inc w b a y‖ ^ 2 =
        ∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 + ∑ y ∈ plaqs k b a, ‖inc w b a y‖ ^ 2 -
          2 * ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ := fun a b ↦ by
      rw [plaqs_comm k a b, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [norm_sub_sq_real]
      ring
    have h2 : ∑ a, ∑ b, ∑ y ∈ plaqs k b a, ‖inc w b a y‖ ^ 2 =
        ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 := sum_comm
    have h3 : ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖inc w a b y - inc w b a y‖ ^ 2 =
        ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 +
          ∑ a, ∑ b, ∑ y ∈ plaqs k b a, ‖inc w b a y‖ ^ 2 -
            2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ := by
      simp only [h1, sum_sub_distrib, sum_add_distrib, mul_sum]
    rw [h3, h2]
    simp only [sum_sub_distrib]
    ring
  have e2 : ∑ y ∈ sites k, ‖∑ a, divPart (w a) a y‖ ^ 2 =
      ∑ a, ∑ b, ∑ y ∈ sites k, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ := by
    have h1 : ∀ y, ‖∑ a, divPart (w a) a y‖ ^ 2 =
        ∑ a, ∑ b, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ := fun y ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact sum_congr rfl fun a _ ↦ inner_sum _ _ _
    rw [sum_congr rfl fun y _ ↦ h1 y, sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_comm
  have h5 : ∑ a, ∑ b, ∑ y ∈ links k b, ‖inc w a b y‖ ^ 2 ≤
      ∑ a, ∑ b, ((∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 -
        ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ) +
          ∑ y ∈ sites k, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ) :=
    sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_inc_pair_le hw a b
  have h6 : ∑ a, ∑ b, ((∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 -
        ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ) +
          ∑ y ∈ sites k, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ) =
      ∑ a, ∑ b, (∑ y ∈ plaqs k a b, ‖inc w a b y‖ ^ 2 -
        ∑ y ∈ plaqs k a b, ⟪inc w a b y, inc w b a y⟫_ℝ) +
          ∑ a, ∑ b, ∑ y ∈ sites k, ⟪divPart (w a) a y, divPart (w b) b y⟫_ℝ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ sum_add_distrib
  rw [h6] at h5
  rw [e1, e2]
  linarith

end Inner

/-- **The divergence theorem for a product**: a link field against the increments of a function of
the sites is its divergence against the function. -/
theorem sum_mul_inc_eq {R : Type*} [Ring R] {w : Fin 4 → Pt → R} (hw : ∀ a, LivesOn k a (w a))
    (χ : Pt → R) :
    ∑ a, ∑ y ∈ links k a, w a y * (χ (up y a) - χ y) =
      -∑ y ∈ sites k, (∑ a, divPart (w a) a y) * χ y := by
  have h1 : ∀ a, ∑ y ∈ links k a, w a y * (χ (up y a) - χ y) =
      -∑ y ∈ sites k, divPart (w a) a y * χ y := by
    intro a
    have e1 : ∑ y ∈ links k a, w a (dn (up y a) a) * χ (up y a) =
        ∑ y ∈ (sites k).filter (fun y ↦ 0 < y a), w a (dn y a) * χ y :=
      sum_up k a fun y ↦ w a (dn y a) * χ y
    simp only [dn_up] at e1
    have e2 : ∑ y ∈ links k a, w a y * χ y = ∑ y ∈ sites k, w a y * χ y := by
      refine sum_subset (filter_subset _ _) fun y hy hy' ↦ ?_
      have h2 : ¬ y a + 1 < k a := fun h2 ↦ hy' (mem_links.2 ⟨hy, h2⟩)
      rw [hw a _ h2, zero_mul]
    have e3 : ∀ y, divPart (w a) a y * χ y =
        w a y * χ y - if 0 < y a then w a (dn y a) * χ y else 0 := fun y ↦ by
      unfold divPart
      by_cases h : 0 < y a
      · rw [ite_eq_left h, ite_eq_left h, sub_mul]
      · rw [ite_eq_right h, ite_eq_right h, sub_zero, sub_zero]
    rw [sum_congr rfl fun y _ ↦ mul_sub (w a y) (χ (up y a)) (χ y), sum_sub_distrib, e1, e2,
      sum_congr rfl fun y _ ↦ e3 y, sum_sub_distrib, sum_filter, neg_sub]
  rw [sum_congr rfl fun a _ ↦ h1 a, sum_neg_distrib, sum_comm]
  refine congrArg Neg.neg (sum_congr rfl fun y _ ↦ ?_)
  exact (sum_mul _ _ _).symm

end Parts

/-! ## 4. The size of a function by its increments -/

section Size

variable {E : Type*} [SeminormedAddCommGroup E] {k : Pt} {a μ ν : Fin 4}

/-- The squared increment along the link of the box that starts at the site in the direction `a`;
zero where there is none. -/
def incSq (k : Pt) (a : Fin 4) (F : Pt → E) (y : Pt) : ℝ :=
  if y a + 1 < k a then ‖F (up y a) - F y‖ ^ 2 else 0

theorem sum_incSq (k : Pt) (a : Fin 4) (F : Pt → E) :
    ∑ y ∈ sites k, incSq k a F y = ∑ y ∈ links k a, ‖F (up y a) - F y‖ ^ 2 := by
  unfold incSq links
  rw [sum_filter]

theorem sum_line_incSq (k : Pt) (a : Fin 4) (F : Pt → E) (y : Pt) :
    (∑ j ∈ range (k a), if j + 1 < k a then
      ‖F (Function.update y a (j + 1)) - F (Function.update y a j)‖ ^ 2 else 0) =
      ∑ j ∈ range (k a), incSq k a F (Function.update y a j) := by
  refine sum_congr rfl fun j _ ↦ ?_
  unfold incSq
  rw [Function.update_self, update_up]

/-- **A field that is zero at the end of every line** in the direction `a`: its size by the
increments along these lines. -/
theorem sum_sq_le_of_end {F : Pt → E} (hF : ∀ y, ¬ y a + 1 < k a → F y = 0) :
    ∑ y ∈ sites k, ‖F y‖ ^ 2 ≤ (k a : ℝ) ^ 2 * ∑ y ∈ links k a, ‖F (up y a) - F y‖ ^ 2 := by
  rw [← sum_incSq]
  refine sum_le_of_line fun y hy ↦ ?_
  have h2 := mem_sites.1 hy a
  have h1 : k a - 1 < k a := by omega
  have h3 : ¬ Function.update y a (k a - 1) a + 1 < k a := by
    rw [Function.update_self]
    omega
  have h4 := norm_sub_le_variation (fun j ↦ F (Function.update y a j)) h2 h1
  beta_reduce at h4
  rw [Function.update_eq_self, hF _ h3, sub_zero] at h4
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans
    (sq_variation_le (m := k a) fun j ↦ F (Function.update y a j))
  beta_reduce at h5
  rw [sum_line_incSq k a F y] at h5
  exact h5

/-- A function that does not change when one coordinate is changed is a constant. -/
theorem const_of_update {β : Type*} {G : Pt → β}
    (h : ∀ (μ : Fin 4) (y : Pt) (i : ℕ), G (Function.update y μ i) = G y) (s : Finset (Fin 4)) :
    ∀ y z : Pt, (∀ i, i ∉ s → y i = z i) → G y = G z := by
  induction s using Finset.induction_on with
  | empty => exact fun y z hyz ↦ congrArg G (funext fun i ↦ hyz i (notMem_empty i))
  | insert c s _ ih =>
    intro y z hyz
    rw [← h c y (z c)]
    refine ih _ _ fun i hi ↦ ?_
    by_cases e : i = c
    · rw [e, Function.update_self]
    · rw [Function.update_of_ne e]
      exact hyz i fun h' ↦ (mem_insert.1 h').elim e hi

section Mean

variable [NormedSpace ℝ E]

/-- The mean over the line through the site in the direction `μ`. -/
def lineMean (k : Pt) (μ : Fin 4) (F : Pt → E) (y : Pt) : E :=
  (k μ : ℝ)⁻¹ • ∑ j ∈ range (k μ), F (Function.update y μ j)

theorem lineMean_sub (k : Pt) (μ : Fin 4) (F G : Pt → E) (y : Pt) :
    lineMean k μ (fun z ↦ F z - G z) y = lineMean k μ F y - lineMean k μ G y := by
  unfold lineMean
  rw [sum_sub_distrib, smul_sub]

theorem lineMean_update (k : Pt) (μ : Fin 4) (F : Pt → E) (y : Pt) (i : ℕ) :
    lineMean k μ F (Function.update y μ i) = lineMean k μ F y := by
  unfold lineMean
  simp only [Function.update_idem]

theorem lineMean_update_of_ne (h : ν ≠ μ) {F : Pt → E}
    (hF : ∀ (y : Pt) (i : ℕ), F (Function.update y μ i) = F y) (y : Pt) (i : ℕ) :
    lineMean k ν F (Function.update y μ i) = lineMean k ν F y := by
  unfold lineMean
  refine congrArg (fun x : E ↦ (k ν : ℝ)⁻¹ • x) (sum_congr rfl fun j _ ↦ ?_)
  rw [Function.update_comm h.symm, hF]

/-- Means along lines do not enlarge the sum of the squares. -/
theorem sum_lineMean_sq_le (k : Pt) (μ : Fin 4) (F : Pt → E) :
    ∑ y ∈ sites k, ‖lineMean k μ F y‖ ^ 2 ≤ ∑ y ∈ sites k, ‖F y‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos (k μ) with h0 | h0
  · have h2 : sites k = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      have h3 := mem_sites.1 hy μ
      omega
    rw [h2, sum_empty, sum_empty]
  have hk : (0 : ℝ) < k μ := Nat.cast_pos.2 h0
  have e2 : ∀ S : ℝ, ((k μ : ℝ)⁻¹) ^ 2 * (k μ * S) = (k μ : ℝ)⁻¹ * S := fun S ↦ by
    rw [sq, mul_assoc, ← mul_assoc _ (k μ : ℝ) S, inv_mul_cancel₀ hk.ne', one_mul]
  have h1 : ∀ y ∈ sites k, ‖lineMean k μ F y‖ ^ 2 ≤
      (k μ : ℝ)⁻¹ * ∑ j ∈ range (k μ), ‖F (Function.update y μ j)‖ ^ 2 := by
    intro y _
    have h2 := norm_sum_le (range (k μ)) fun j ↦ F (Function.update y μ j)
    have h3 := (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      (sq_sum_le_card_mul_sum_sq (s := range (k μ)) (f := fun j ↦ ‖F (Function.update y μ j)‖))
    rw [card_range] at h3
    unfold lineMean
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hk.le), ← e2]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h4 := sum_le_sum h1
  rw [← mul_sum, sum_lines k μ fun y ↦ ‖F y‖ ^ 2, ← mul_assoc, inv_mul_cancel₀ hk.ne',
    one_mul] at h4
  exact h4

/-- **A function is close to its means along the lines in one direction.** -/
theorem sum_sub_lineMean_sq_le (k : Pt) (μ : Fin 4) (F : Pt → E) :
    ∑ y ∈ sites k, ‖F y - lineMean k μ F y‖ ^ 2 ≤
      (k μ : ℝ) ^ 2 * ∑ y ∈ links k μ, ‖F (up y μ) - F y‖ ^ 2 := by
  rw [← sum_incSq]
  refine sum_le_of_line fun y hy ↦ ?_
  have h2 := mem_sites.1 hy μ
  have hk : (0 : ℝ) < k μ := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt h2)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E, f = fun j ↦ F (Function.update y μ j) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ t ∈ range (k μ),
    if t + 1 < k μ then ‖f (t + 1) - f t‖ else 0 := ⟨_, rfl⟩
  have e : f (y μ) = F y := by
    rw [hf]
    change F (Function.update y μ (y μ)) = F y
    rw [Function.update_eq_self]
  have h3 : ∀ j ∈ range (k μ), ‖F y - f j‖ ≤ V := fun j hj ↦ by
    have h := norm_sub_le_variation f h2 (mem_range.1 hj)
    rw [← hV, e] at h
    exact h
  have h4 : F y - lineMean k μ F y = (k μ : ℝ)⁻¹ • ∑ j ∈ range (k μ), (F y - f j) := by
    unfold lineMean
    rw [sum_sub_distrib, sum_const, card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hk.ne', one_smul, hf]
  have h5 : ‖F y - lineMean k μ F y‖ ≤ V := by
    rw [h4, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le)]
    have h6 := (norm_sum_le (range (k μ)) fun j ↦ F y - f j).trans (sum_le_sum h3)
    rw [sum_const, card_range, nsmul_eq_mul] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hk.le)
    rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at h7
    exact h7
  have h8 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rw [hV] at h8
  have h9 := h8.trans (sq_variation_le f)
  rw [hf] at h9
  beta_reduce at h9
  rw [sum_line_incSq k μ F y] at h9
  exact h9

omit [NormedSpace ℝ E] in
theorem sq_norm_add_four_le (x₀ x₁ x₂ x₃ : E) :
    ‖x₀ + x₁ + x₂ + x₃‖ ^ 2 ≤ 4 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2) := by
  have h1 := norm_add_le (x₀ + x₁ + x₂) x₃
  have h2 := norm_add_le (x₀ + x₁) x₂
  have h3 := norm_add_le x₀ x₁
  have h4 : ‖x₀ + x₁ + x₂ + x₃‖ ≤ ‖x₀‖ + ‖x₁‖ + ‖x₂‖ + ‖x₃‖ := by linarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_nonneg (‖x₀‖ - ‖x₁‖), sq_nonneg (‖x₀‖ - ‖x₂‖), sq_nonneg (‖x₀‖ - ‖x₃‖),
    sq_nonneg (‖x₁‖ - ‖x₂‖), sq_nonneg (‖x₁‖ - ‖x₃‖), sq_nonneg (‖x₂‖ - ‖x₃‖)]

/-- **A FUNCTION ON THE BOX IS CLOSE TO A CONSTANT**, by its increments along the links of the
box. -/
theorem exists_const_sum_sq_le (k : Pt) (F : Pt → E) :
    ∃ q : E, ∑ y ∈ sites k, ‖F y - q‖ ^ 2 ≤
      4 * ∑ μ, (k μ : ℝ) ^ 2 * ∑ y ∈ links k μ, ‖F (up y μ) - F y‖ ^ 2 := by
  have hQ : ∃ q : E, ∀ y, lineMean k 0 (lineMean k 1 (lineMean k 2 (lineMean k 3 F))) y = q := by
    refine ⟨_, fun y ↦ const_of_update (fun μ y i ↦ ?_) univ y 0 fun i hi ↦
      absurd (mem_univ i) hi⟩
    have h4 : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
    rcases h4 μ with rfl | rfl | rfl | rfl
    · exact lineMean_update _ _ _ _ _
    · exact lineMean_update_of_ne (by decide) (lineMean_update _ _ _) _ _
    · exact lineMean_update_of_ne (by decide)
        (lineMean_update_of_ne (by decide) (lineMean_update _ _ _)) _ _
    · exact lineMean_update_of_ne (by decide) (lineMean_update_of_ne (by decide)
        (lineMean_update_of_ne (by decide) (lineMean_update _ _ _))) _ _
  obtain ⟨q, hq⟩ := hQ
  refine ⟨q, ?_⟩
  have f1 : (lineMean k 1 fun z ↦ F z - lineMean k 2 F z) =
      fun z ↦ lineMean k 1 F z - lineMean k 1 (lineMean k 2 F) z :=
    funext fun z ↦ lineMean_sub k 1 F (lineMean k 2 F) z
  have f2 : (lineMean k 2 fun z ↦ F z - lineMean k 3 F z) =
      fun z ↦ lineMean k 2 F z - lineMean k 2 (lineMean k 3 F) z :=
    funext fun z ↦ lineMean_sub k 2 F (lineMean k 3 F) z
  have f3 : (lineMean k 1 fun z ↦ lineMean k 2 F z - lineMean k 2 (lineMean k 3 F) z) =
      fun z ↦ lineMean k 1 (lineMean k 2 F) z - lineMean k 1 (lineMean k 2 (lineMean k 3 F)) z :=
    funext fun z ↦ lineMean_sub k 1 (lineMean k 2 F) (lineMean k 2 (lineMean k 3 F)) z
  have e : ∀ y, F y - q = (F y - lineMean k 0 F y) +
      lineMean k 0 (fun z ↦ F z - lineMean k 1 F z) y +
      lineMean k 0 (lineMean k 1 fun z ↦ F z - lineMean k 2 F z) y +
      lineMean k 0 (lineMean k 1 (lineMean k 2 fun z ↦ F z - lineMean k 3 F z)) y := by
    intro y
    have e1 := lineMean_sub k 0 F (lineMean k 1 F) y
    have e2 : lineMean k 0 (lineMean k 1 fun z ↦ F z - lineMean k 2 F z) y =
        lineMean k 0 (lineMean k 1 F) y - lineMean k 0 (lineMean k 1 (lineMean k 2 F)) y := by
      rw [f1]
      exact lineMean_sub k 0 (lineMean k 1 F) (lineMean k 1 (lineMean k 2 F)) y
    have e3 : lineMean k 0 (lineMean k 1 (lineMean k 2 fun z ↦ F z - lineMean k 3 F z)) y =
        lineMean k 0 (lineMean k 1 (lineMean k 2 F)) y -
          lineMean k 0 (lineMean k 1 (lineMean k 2 (lineMean k 3 F))) y := by
      rw [f2, f3]
      exact lineMean_sub k 0 (lineMean k 1 (lineMean k 2 F))
        (lineMean k 1 (lineMean k 2 (lineMean k 3 F))) y
    rw [e1, e2, e3, hq]
    abel
  have h0 := sum_sub_lineMean_sq_le k 0 F
  have h1 := (sum_lineMean_sq_le k 0 fun z ↦ F z - lineMean k 1 F z).trans
    (sum_sub_lineMean_sq_le k 1 F)
  have h2 := (sum_lineMean_sq_le k 0 (lineMean k 1 fun z ↦ F z - lineMean k 2 F z)).trans
    ((sum_lineMean_sq_le k 1 fun z ↦ F z - lineMean k 2 F z).trans
      (sum_sub_lineMean_sq_le k 2 F))
  have h3 := (sum_lineMean_sq_le k 0
    (lineMean k 1 (lineMean k 2 fun z ↦ F z - lineMean k 3 F z))).trans
    ((sum_lineMean_sq_le k 1 (lineMean k 2 fun z ↦ F z - lineMean k 3 F z)).trans
      ((sum_lineMean_sq_le k 2 fun z ↦ F z - lineMean k 3 F z).trans
        (sum_sub_lineMean_sq_le k 3 F)))
  have h4 : ∑ y ∈ sites k, ‖F y - q‖ ^ 2 ≤ ∑ y ∈ sites k, 4 * (‖F y - lineMean k 0 F y‖ ^ 2 +
      ‖lineMean k 0 (fun z ↦ F z - lineMean k 1 F z) y‖ ^ 2 +
      ‖lineMean k 0 (lineMean k 1 fun z ↦ F z - lineMean k 2 F z) y‖ ^ 2 +
      ‖lineMean k 0 (lineMean k 1 (lineMean k 2 fun z ↦ F z - lineMean k 3 F z)) y‖ ^ 2) :=
    sum_le_sum fun y _ ↦ by
      rw [e y]
      exact sq_norm_add_four_le _ _ _ _
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h4
  rw [Fin.sum_univ_four]
  linarith

end Mean

end Size

/-! ## 5. The two estimates in the fourth powers, with constants that do not see the box -/

section Fourth

variable {k : Pt} {n : ℝ}

theorem sq_le_four_mul {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * n) : x ^ 2 ≤ 4 * n ^ 2 := by
  calc x ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 4 * n ^ 2 := by ring

/-- **THE SIZE OF A LINK FIELD THAT IS ZERO ACROSS THE WALLS**, by all its increments. -/
theorem sum_sqrt_pow_four_le_inc {E : Type*} [SeminormedAddCommGroup E] (hn : 0 < n)
    (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) {w : Fin 4 → Pt → E}
    (hw : ∀ a y, ¬ y a + 1 < k a → w a y = 0) :
    ∑ a, √(∑ y ∈ sites k, ‖w a y‖ ^ 4) ≤
      80 * ∑ a, ∑ b, ∑ y ∈ links k b, ‖w a (up y b) - w a y‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have h1 := sqrt_sum_sites_pow_four_le hn hk (w a)
  have h2 := sum_sq_le_of_end (hw a)
  have h3 : ∑ y ∈ links k a, ‖w a (up y a) - w a y‖ ^ 2 ≤
      ∑ b, ∑ y ∈ links k b, ‖w a (up y b) - w a y‖ ^ 2 :=
    single_le_sum (f := fun b ↦ ∑ y ∈ links k b, ‖w a (up y b) - w a y‖ ^ 2)
      (fun b _ ↦ sum_nonneg fun y _ ↦ sq_nonneg _) (mem_univ a)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ b, ∑ y ∈ links k b, ‖w a (up y b) - w a y‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS] at h1 h3 ⊢
  have h6 : (∑ y ∈ sites k, ‖w a y‖ ^ 2) / n ^ 2 ≤ 4 * S := by
    rw [div_le_iff₀ (pow_pos hn 2)]
    calc ∑ y ∈ sites k, ‖w a y‖ ^ 2
        ≤ (k a : ℝ) ^ 2 * ∑ y ∈ links k a, ‖w a (up y a) - w a y‖ ^ 2 := h2
      _ ≤ 4 * n ^ 2 * S := mul_le_mul (sq_le_four_mul (Nat.cast_nonneg _) (hk' a)) h3
          (sum_nonneg fun y _ ↦ sq_nonneg _) (by positivity)
      _ = 4 * S * n ^ 2 := by ring
  linarith

/-- **THE SIZE OF A LINK FIELD BY ITS CURL AND ITS DIVERGENCE.** The constant does not see the box
and the number of its sites. -/
theorem sum_sqrt_pow_four_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) {w : Fin 4 → Pt → E}
    (hw : ∀ a, LivesOn k a (w a)) :
    ∑ a, √(∑ y ∈ sites k, ‖w a y‖ ^ 4) ≤
      80 * (1 / 2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖inc w a b y - inc w b a y‖ ^ 2 +
        ∑ y ∈ sites k, ‖∑ a, divPart (w a) a y‖ ^ 2) :=
  (sum_sqrt_pow_four_le_inc hn hk hk' hw).trans
    (mul_le_mul_of_nonneg_left (sum_inc_le hw) (by norm_num))

/-- **A FUNCTION ON THE BOX IS CLOSE TO A CONSTANT IN THE FOURTH POWERS**, by its increments. -/
theorem exists_const_sqrt_pow_four_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (F : Pt → E) :
    ∃ q : E, √(∑ y ∈ sites k, ‖F y - q‖ ^ 4) ≤
      104 * ∑ μ, ∑ y ∈ links k μ, ‖F (up y μ) - F y‖ ^ 2 := by
  obtain ⟨q, hq⟩ := exists_const_sum_sq_le k F
  refine ⟨q, ?_⟩
  have h1 := sqrt_sum_sites_pow_four_le hn hk fun y ↦ F y - q
  simp only [sub_sub_sub_cancel_right] at h1
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ μ, ∑ y ∈ links k μ, ‖F (up y μ) - F y‖ ^ 2 := ⟨_, rfl⟩
  have h2 : ∑ μ, (k μ : ℝ) ^ 2 * ∑ y ∈ links k μ, ‖F (up y μ) - F y‖ ^ 2 ≤ 4 * n ^ 2 * S := by
    rw [hS, mul_sum]
    exact sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right
      (sq_le_four_mul (Nat.cast_nonneg _) (hk' μ)) (sum_nonneg fun y _ ↦ sq_nonneg _)
  have h3 : (∑ y ∈ sites k, ‖F y - q‖ ^ 2) / n ^ 2 ≤ 16 * S := by
    rw [div_le_iff₀ (pow_pos hn 2)]
    linarith
  rw [← hS] at h1 ⊢
  linarith

/-- The sum of three factors by the fourth powers of two and the squares of the third. -/
theorem sum_three_le (s : Finset Pt) (a b c : Pt → ℝ) :
    ∑ y ∈ s, a y * b y * c y ≤
      √(√(∑ y ∈ s, a y ^ 4) * √(∑ y ∈ s, b y ^ 4)) * √(∑ y ∈ s, c y ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun y ↦ a y * b y) c
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt s (fun y ↦ a y ^ 2) (fun y ↦ b y ^ 2)
  have e1 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x ↦ by ring
  have e3 : ∀ y, a y ^ 2 * b y ^ 2 = (a y * b y) ^ 2 := fun y ↦ by ring
  simp only [e1, e3] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))

end Fourth

end

end Aperanton.LinkFieldsOnABox4D
