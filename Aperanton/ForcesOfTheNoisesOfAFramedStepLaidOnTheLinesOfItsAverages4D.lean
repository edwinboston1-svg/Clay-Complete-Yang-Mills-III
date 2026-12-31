/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LeastFieldOfAFramedStepOfAnySide4D

/-!
# The force of the noises of a framed block step is laid on the lines of its averages

Namespace `Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D`.

## What it binds

The framed block step of the side `L` of `LeastFieldOfAFramedStepOfAnySide4D`: the average `avg U φ
y ν` on the coarse link from `y` in the direction `ν` is the mean over the cube of `y` with the
weights `wt` of the transports of the fine field `U` along lines of `L` links, turned by the frames
`φ`. `term U φ y ν z` is its summand at the place `z`, `slope V U φ y ν` the unit part of the
average less the coarse link, and `spread U φ δ` the current that numbers `δ` on the coarse links
make on the links of these lines. `pull M v = 2 Im (M v*)` is the force of the noise `2 (|M| - (M,
v))` at its coarse link `v`. `lay ν g` lays a number `g y z` for each summand of each average in the
direction `ν` on the links of its line, with the weight of the line.

## What it holds

1. THE WEIGHTS AT ONE LINK (`sum_wt_place_le`, `sum_lines_wt_le`): the weights of all cubes at one
   site of the fine torus add up to at most `1 / L⁴`, those of all lines through one link to at most
   `1 / L³`.
2. NUMBERS LAID ON THE LINES (`lay_le`, `sum_lay_sq_le`, `sum_lay_const_sq_le`): numbers at most `c`
   give at most `c / L³` at every link, and the sum of the squares over the links is at most `1 /
   L²` times the weighted sum of the squares of the numbers.
3. THE CURRENT OF THE NOISES (`norm_spread_le`): at every fine link the current that the noises of a
   step spread is at most the forces of the noises at the coarse links, laid on the lines WITH THE
   FACTOR ONE, plus twice the products of a slope and of the distance of a summand from its average,
   laid on the lines.

## From which hypotheses, and what supplies each

The averages are not zero, for item 3. For a framed field of small action or of small plaquettes
this is in `LeastFieldOfAFramedStepOfAnySide4D`.

## The names that this module holds

`hat_pair`; `line_fibre`; `cell`; `cell_nonneg`; `sum_cell_le`; `sum_wt_place_le`; `side_mul_inv`;
`sum_lines_wt_le`; `lay`; `lay_nonneg`; `lay_mono`; `lay_add`; `lay_sum`; `lay_le`;
`sum_sq_of_side`; `sum_lay_sq_le`; `sum_lay_const_sq_le`; `norm_sq_eq_re_add_im`; `norm_im_cyc`;
`pull`; `two_norm_im_tilt`; `term`; `norm_im_bead`; `norm_spread_le`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every side `L ≥ 1`, every field of SU(2) and every
family of functions on the cubes in the place of the frames.

## The proof

A fine link in the direction `ν` lies on the line of the summand `z` of the average of `y` for at
most two values of `z` in each coordinate and each place of the line, and the two weights add up to
`1 / L`. The square norm follows from the two sums, over the lines through a link and over the links
of a line, by the inequality of Cauchy and Schwarz. At a place of a line the current is the slope
carried along the line; the summand is the average up to its distance from it, and the slope against
the average itself is half of the force `pull`.

## The constants at the values the hypotheses force

Item 2 is an equality for equal numbers on all lines of one direction. AGAINST THE QUANTITY IT
STANDS BESIDE: item 3 is used at every level of a chain of steps, so a factor `C` in the place of
one would stand as `C ^ n` after `n` levels against the gain `L ^ (-3 n)` of the largest value.

## The row

`LeastFieldOfAFramedStepOfAnySide4D` reads the covariant curl of the spread current of one step
(`rise_spread`), which is enough when the level below is the last one. Here the current is bounded
link by link by the forces of the noises, with the factor one, as a chain of steps needs it.

## The controls

`V` the unit part of the averages: no force, no slope, no current. The forged claim puts `1 / L³` in
the place of `1 / L²` in the square norm of laid numbers: for equal numbers on all lines the two
sides of item 2 are equal, so it fails for `L ≥ 2`. It is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
force that a level of a least chain passes to the level below, for the second hypothesis of the end
theorem of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (up)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (up_apply)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt

/-! ## Section 1. The weights of all cubes at one site of the fine torus -/

variable {L : ℕ} [NeZero L]

theorem hat_pair {c : ℕ} (hc : c < L) : hat L c + hat L (c + L) = 1 / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : min c (2 * L - c) + min (c + L) (2 * L - (c + L)) = L := by omega
  rw [hat, hat, ← add_div, ← Nat.cast_add, h1, sq, div_mul_cancel_left₀ hL.ne', one_div]

/-- Two places of the lines of `2 L` sites at the coarse sites that lie at one site of the fine
    torus: they agree modulo `L`, and equal places have equal coarse sites. -/
theorem line_fibre {n : ℕ} [NeZero n] {t : ℤ} {p p' : ZMod n × Fin (2 * L)}
    (h : ((((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t) - L : ℤ) : ZMod (L * n)) =
      ((((L * p'.1.val : ℕ) : ℤ) + ((p'.2.val : ℤ) + t) - L : ℤ) : ZMod (L * n))) :
    p.2.val ≡ p'.2.val [MOD L] ∧ (p.2.val = p'.2.val → p = p') := by
  have hL : 0 < L := NeZero.pos L
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  simp only [Nat.cast_mul] at hk
  constructor
  · refine (Nat.modEq_iff_dvd).mpr ⟨n * k - p'.1.val + p.1.val, ?_⟩
    linear_combination hk
  · intro h5
    have h6 : p.1.val ≡ p'.1.val [MOD n] := by
      refine (Nat.modEq_iff_dvd).mpr ⟨k, ?_⟩
      have h7 : (L : ℤ) * ((p'.1.val : ℤ) - p.1.val) = L * (n * k) := by
        have h8 : (p.2.val : ℤ) = p'.2.val := by exact_mod_cast h5
        linear_combination hk + h8
      exact mul_left_cancel₀ (by exact_mod_cast hL.ne') h7
    have h7 : p.1.val = p'.1.val := by
      have h8 := Nat.mod_eq_of_lt (ZMod.val_lt p.1)
      have h9 := Nat.mod_eq_of_lt (ZMod.val_lt p'.1)
      rw [← h8, ← h9]
      exact h6
    exact Prod.ext (ZMod.val_injective n h7) (Fin.ext h5)

/-- The weight of a pair of a coarse place and a place of a line, if it lies at the place `x`. -/
def cell (L : ℕ) {n : ℕ} (t : ℤ) (x : ZMod (L * n)) (p : ZMod n × Fin (2 * L)) : ℝ :=
  if ((((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t) - L : ℤ) : ZMod (L * n)) = x then
    hat L p.2.val else 0

omit [NeZero L] in
theorem cell_nonneg {n : ℕ} (t : ℤ) (x : ZMod (L * n)) (p : ZMod n × Fin (2 * L)) :
    0 ≤ cell L t x p := by
  unfold cell
  split_ifs
  · exact hat_nonneg _ _
  · exact le_rfl

/-- **IN ONE DIRECTION** the hats of all coarse places add up to `1 / L` at every place. -/
theorem sum_cell_le {n : ℕ} [NeZero n] (t : ℤ) (x : ZMod (L * n)) :
    ∑ p : ZMod n × Fin (2 * L), cell L t x p ≤ 1 / L := by
  have hL : 0 < L := NeZero.pos L
  unfold cell
  rw [← sum_filter]
  set S : Finset (ZMod n × Fin (2 * L)) := {p : ZMod n × Fin (2 * L) |
    ((((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t) - L : ℤ) : ZMod (L * n)) = x} with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0, sum_empty]
    positivity
  have hfib : ∀ p ∈ S, ∀ p' ∈ S, p.2.val ≡ p'.2.val [MOD L] ∧ (p.2.val = p'.2.val → p = p') :=
    fun p hp p' hp' ↦ line_fibre ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  have hinj : Set.InjOn (fun p : ZMod n × Fin (2 * L) ↦ p.2.val) S :=
    fun p hp p' hp' h ↦ (hfib p hp p' hp').2 h
  have hsub : S.image (fun p : ZMod n × Fin (2 * L) ↦ p.2.val) ⊆
      {p₀.2.val % L, p₀.2.val % L + L} := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := mem_image.mp ha
    have h1 : p.2.val % L = p₀.2.val % L := (hfib p hp p₀ hp₀).1
    have h2 := Nat.div_add_mod p.2.val L
    have h3 : p.2.val / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr p.2.isLt
    have h4 : p.2.val / L = 0 ∨ p.2.val / L = 1 := by
      generalize p.2.val / L = q at h3 ⊢
      omega
    rw [mem_insert, mem_singleton, ← hpa, ← h1]
    rcases h4 with h4 | h4
    · left
      rw [h4, mul_zero, zero_add] at h2
      exact h2.symm
    · right
      rw [h4, mul_one, add_comm] at h2
      exact h2.symm
  calc ∑ p ∈ S, hat L p.2.val = ∑ a ∈ S.image (fun p : ZMod n × Fin (2 * L) ↦ p.2.val), hat L a :=
        (sum_image hinj).symm
    _ ≤ ∑ a ∈ ({p₀.2.val % L, p₀.2.val % L + L} : Finset ℕ), hat L a :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hat_nonneg _ _
    _ = hat L (p₀.2.val % L) + hat L (p₀.2.val % L + L) := sum_pair (by omega)
    _ = 1 / L := hat_pair (Nat.mod_lt _ hL)

variable {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- **THE WEIGHTS OF ALL CUBES ADD UP TO `1 / L ^ 4` AT EVERY SITE**, moved by any vector. -/
theorem sum_wt_place_le (t : Fin 4 → ℤ) (x : Λ) :
    ∑ y : Site4D Nc, ∑ z : Bx (2 * L),
      (if place y (fun i ↦ pt z i + t i) = x then wt L z else 0) ≤ 1 / (L : ℝ) ^ 4 := by
  have e1 : ∀ (y : Site4D Nc) (z : Bx (2 * L)),
      (if place y (fun i ↦ pt z i + t i) = x then wt L z else 0) =
        ∏ i, cell L (t i) (x i) (y i, z i) := by
    intro y z
    by_cases h : place y (fun i ↦ pt z i + t i) = x
    · rw [ite_eq_left h, Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt]
      refine prod_congr rfl fun i _ ↦ ?_
      have hi : ((((L * (y i).val : ℕ) : ℤ) + (((z i).val : ℤ) + t i) - L : ℤ) :
          ZMod (L * Nc i)) = x i := congrFun h i
      exact (ite_eq_left hi).symm
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      have hi' : ¬((((L * (y i).val : ℕ) : ℤ) + (((z i).val : ℤ) + t i) - L : ℤ) :
          ZMod (L * Nc i)) = x i := hi
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi')).symm
  have e2 : ∑ y : Site4D Nc, ∑ z : Bx (2 * L), ∏ i, cell L (t i) (x i) (y i, z i) =
      ∑ p : ∀ i, ZMod (Nc i) × Fin (2 * L), ∏ i, cell L (t i) (x i) (p i) := by
    have k1 := Fintype.sum_prod_type (fun q : Site4D Nc × Bx (2 * L) ↦
      ∏ i, cell L (t i) (x i) (q.1 i, q.2 i))
    refine k1.symm.trans ?_
    exact Fintype.sum_equiv (⟨fun p i ↦ (p.1 i, p.2 i),
      fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2), fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        (Site4D Nc × Bx (2 * L)) ≃ (∀ i, ZMod (Nc i) × Fin (2 * L))) _ _ fun _ ↦ rfl
  have e3 := prod_univ_sum (fun i : Fin 4 ↦ (univ : Finset (ZMod (Nc i) × Fin (2 * L))))
    fun i p ↦ cell L (t i) (x i) p
  rw [Fintype.piFinset_univ] at e3
  rw [sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ e1 y z, e2, ← e3]
  calc ∏ i, ∑ p : ZMod (Nc i) × Fin (2 * L), cell L (t i) (x i) p ≤ ∏ _i : Fin 4, 1 / (L : ℝ) :=
        prod_le_prod₀ (fun i _ ↦ sum_nonneg fun p _ ↦ cell_nonneg _ _ _)
          fun i _ ↦ sum_cell_le (t i) (x i)
    _ = 1 / (L : ℝ) ^ 4 := by rw [prod_const, card_univ, Fintype.card_fin, one_div_pow]

theorem side_mul_inv : (L : ℝ) * (1 / (L : ℝ) ^ 4) = 1 / (L : ℝ) ^ 3 := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [show (L : ℝ) ^ 4 = L * (L : ℝ) ^ 3 by ring, ← one_div_mul_one_div, ← mul_assoc,
    mul_one_div_cancel hL, one_mul]

/-- The weights of the lines of the averages at one link of the fine torus add up to
    `1 / L ^ 3`. -/
theorem sum_lines_wt_le (ν : Fin 4) (x : Λ) :
    ∑ y : Site4D Nc, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      (if place y (up (pt z) ν j) = x then wt L z else 0) ≤ 1 / (L : ℝ) ^ 3 := by
  have e : ∑ y : Site4D Nc, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      (if place y (up (pt z) ν j) = x then wt L z else 0) =
        ∑ j ∈ range L, ∑ y : Site4D Nc, ∑ z : Bx (2 * L),
          (if place y (up (pt z) ν j) = x then wt L z else 0) :=
    (sum_congr rfl fun y _ ↦ sum_comm).trans sum_comm
  rw [e]
  calc ∑ j ∈ range L, ∑ y : Site4D Nc, ∑ z : Bx (2 * L),
        (if place y (up (pt z) ν j) = x then wt L z else 0) ≤ ∑ _j ∈ range L, 1 / (L : ℝ) ^ 4 := by
        refine sum_le_sum fun j _ ↦ ?_
        have e1 : ∀ z : Bx (2 * L), up (pt z) ν j =
            fun i ↦ pt z i + (if i = ν then (j : ℤ) else 0) := fun z ↦
          funext fun i ↦ up_apply _ _ _ _
        simp only [e1]
        exact sum_wt_place_le (fun i ↦ if i = ν then (j : ℤ) else 0) x
    _ = 1 / (L : ℝ) ^ 3 := by rw [sum_const, card_range, nsmul_eq_mul, side_mul_inv]

/-! ## Section 2. Numbers laid on the lines of the averages -/

/-- **NUMBERS LAID ON THE LINES**: a number for each summand of each average in the direction `ν`,
    laid on the links of its line with the weight of the line. -/
def lay (ν : Fin 4) (g : Site4D Nc → Bx (2 * L) → ℝ) (x : Λ) : ℝ :=
  ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
    if place y (up (pt z) ν j) = x then wt L z * g y z else 0

variable {ν : Fin 4} {g g' : Site4D Nc → Bx (2 * L) → ℝ}

omit [NeZero L] in
theorem lay_nonneg (h : ∀ y z, 0 ≤ g y z) (x : Λ) : 0 ≤ lay ν g x :=
  sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ sum_nonneg fun j _ ↦ by
    split_ifs
    · exact mul_nonneg (wt_nonneg z) (h y z)
    · exact le_rfl

omit [NeZero L] in
theorem lay_mono (h : ∀ y z, g y z ≤ g' y z) (x : Λ) : lay ν g x ≤ lay ν g' x :=
  sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun j _ ↦ by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (h y z) (wt_nonneg z)
    · exact le_rfl

omit [NeZero L] in
theorem lay_add (x : Λ) : lay ν (fun y z ↦ g y z + g' y z) x = lay ν g x + lay ν g' x := by
  unfold lay
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [mul_add]
  · rw [add_zero]

omit [NeZero L] in
theorem lay_sum {ι : Type*} (s : Finset ι) (f : ι → Site4D Nc → Bx (2 * L) → ℝ) (x : Λ) :
    lay ν (fun y z ↦ ∑ l ∈ s, f l y z) x = ∑ l ∈ s, lay ν (f l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, lay, mul_zero, ite_self, sum_const_zero]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [lay_add, ih]

/-- **IN THE LARGEST VALUE** the laying takes the factor `1 / L ^ 3`. -/
theorem lay_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ y z, g y z ≤ c) (x : Λ) :
    lay ν g x ≤ c / (L : ℝ) ^ 3 := by
  have h1 : lay ν g x ≤ ∑ y : Site4D Nc, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      c * (if place y (up (pt z) ν j) = x then wt L z else 0) :=
    sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun j _ ↦ by
      split_ifs
      · rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (h y z) (wt_nonneg z)
      · rw [mul_zero]
  refine h1.trans ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_lines_wt_le ν x) hc).trans (le_of_eq ?_)
  rw [mul_one_div]

theorem sum_sq_of_side {S : ℝ} : 1 / (L : ℝ) ^ 3 * (L * S) = 1 / (L : ℝ) ^ 2 * S := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [show (L : ℝ) ^ 3 = (L : ℝ) ^ 2 * L by ring, ← one_div_mul_one_div, mul_assoc,
    ← mul_assoc (1 / (L : ℝ)), one_div_mul_cancel hL, one_mul]

/-- **IN THE SQUARE NORM** the laying takes the factor `1 / L`. -/
theorem sum_lay_sq_le (ν : Fin 4) (g : Site4D Nc → Bx (2 * L) → ℝ) :
    ∑ x : Λ, lay ν g x ^ 2 ≤ 1 / (L : ℝ) ^ 2 * ∑ y, ∑ z, wt L z * g y z ^ 2 := by
  have h1 : ∀ x : Λ, lay ν g x ^ 2 ≤ 1 / (L : ℝ) ^ 3 * lay ν (fun y z ↦ g y z ^ 2) x := by
    intro x
    have k := sum_sq_le_sum_mul_sum_of_sq_le_mul
      ((univ : Finset (Site4D Nc)) ×ˢ ((univ : Finset (Bx (2 * L))) ×ˢ range L))
      (r := fun i ↦ if place i.1 (up (pt i.2.1) ν i.2.2) = x then wt L i.2.1 * g i.1 i.2.1 else 0)
      (f := fun i ↦ if place i.1 (up (pt i.2.1) ν i.2.2) = x then wt L i.2.1 else 0)
      (g := fun i ↦ if place i.1 (up (pt i.2.1) ν i.2.2) = x then
        wt L i.2.1 * g i.1 i.2.1 ^ 2 else 0)
      (fun i _ ↦ by
        split_ifs
        · exact wt_nonneg _
        · exact le_rfl)
      (fun i _ ↦ by
        split_ifs
        · exact mul_nonneg (wt_nonneg _) (sq_nonneg _)
        · exact le_rfl)
      (fun i _ ↦ by
        split_ifs
        · exact le_of_eq (by ring)
        · norm_num)
    rw [sum_triple fun y z j ↦ if place y (up (pt z) ν j) = x then wt L z * g y z else 0,
      sum_triple fun y z j ↦ if place y (up (pt z) ν j) = x then wt L z else 0,
      sum_triple fun y z j ↦ if place y (up (pt z) ν j) = x then wt L z * g y z ^ 2 else 0] at k
    exact k.trans (mul_le_mul_of_nonneg_right (sum_lines_wt_le ν x)
      (lay_nonneg (fun y z ↦ sq_nonneg _) x))
  have h2 : ∑ x : Λ, lay ν (fun y z ↦ g y z ^ 2) x =
      L * ∑ y, ∑ z : Bx (2 * L), wt L z * g y z ^ 2 := by
    unfold lay
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [sum_const, card_range, nsmul_eq_mul]
  calc ∑ x : Λ, lay ν g x ^ 2 ≤ ∑ x : Λ, 1 / (L : ℝ) ^ 3 * lay ν (fun y z ↦ g y z ^ 2) x :=
        sum_le_sum fun x _ ↦ h1 x
    _ = 1 / (L : ℝ) ^ 2 * ∑ y, ∑ z, wt L z * g y z ^ 2 := by
        rw [← mul_sum, h2, sum_sq_of_side]

/-- The laying of numbers that belong to the coarse links, in the square norm. -/
theorem sum_lay_const_sq_le (ν : Fin 4) (h : Site4D Nc → ℝ) :
    ∑ x : Λ, lay ν (fun y _ ↦ h y) x ^ 2 ≤ 1 / (L : ℝ) ^ 2 * ∑ y, h y ^ 2 := by
  refine (sum_lay_sq_le ν _).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_mul, sum_wt (NeZero.pos L), one_mul]

/-! ## Section 3. The spread current of the noises of a level is their force laid on the lines -/

theorem norm_sq_eq_re_add_im (x : ℍ) : ‖x‖ ^ 2 = x.re ^ 2 + ‖x.im‖ ^ 2 := by
  have e : ((x.re : ℝ) : ℍ) + x.im = x := Quaternion.re_add_im x
  have h1 : inner ℝ ((x.re : ℝ) : ℍ) x.im = 0 := by
    rw [real_inner_comm, inner_eq_re, Quaternion.star_coe, ← Quaternion.coe_commutes]
    simp
  have h2 : ‖((x.re : ℝ) : ℍ)‖ ^ 2 = x.re ^ 2 := by
    rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  calc ‖x‖ ^ 2 = ‖((x.re : ℝ) : ℍ) + x.im‖ ^ 2 := by rw [e]
    _ = x.re ^ 2 + ‖x.im‖ ^ 2 := by rw [norm_add_sq_real, h1, h2, mul_zero, add_zero]

/-- The imaginary part of a cyclic product has the same length wherever the product begins. -/
theorem norm_im_cyc (a d b : ℍ) : ‖(a * d * star b).im‖ = ‖(d * star (star a * b)).im‖ := by
  have h1 : (a * d * star b).re = (d * star (star a * b)).re := by
    rw [star_mul, star_star, ← mul_assoc, re_mul_comm (d * star b) a, ← mul_assoc]
  have h2 : ‖a * d * star b‖ = ‖d * star (star a * b)‖ := by
    rw [norm_mul, norm_mul, norm_star, norm_mul, norm_star, norm_mul, norm_star]
    ring
  have h3 := norm_sq_eq_re_add_im (a * d * star b)
  have h4 := norm_sq_eq_re_add_im (d * star (star a * b))
  rw [h1, h2] at h3
  have h5 : ‖(a * d * star b).im‖ ^ 2 = ‖(d * star (star a * b)).im‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h5

/-- The force of a noise at its coarse link: twice the imaginary part of the mean against the
    unit quaternion of the link. -/
def pull (M v : ℍ) : ℍ := (2 : ℝ) • (M * star v).im

theorem two_norm_im_tilt {M : ℍ} (hM : 0 < ‖M‖) (v : ℍ) :
    2 * ‖(tilt M v * star M).im‖ = ‖pull M v‖ := by
  have e1 : (tilt M v * star M).im = -(v * star M).im := by
    have e2 : tilt M v * star M = ((‖M‖ : ℝ) : ℍ) - v * star M := by
      rw [Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt, sub_mul, smul_mul_assoc,
        mul_star_self', smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
      congr 1
      ext <;> simp
    rw [e2]
    ext <;> simp
  have e3 : ‖(v * star M).im‖ = ‖(M * star v).im‖ := by
    have e4 : (v * star M).im = -(M * star v).im := by
      have e5 : v * star M = star (M * star v) := by rw [star_mul, star_star]
      rw [e5, Quaternion.im_star]
    rw [e4, norm_neg]
  rw [e1, norm_neg, e3, pull, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

variable {U : Link4D (fine L Nc) → G} {φ : Site4D Nc → Bx (2 * L) → ℍ}
  {δ : Site4D Nc → Fin 4 → ℍ}

omit [NeZero L] [∀ i, NeZero (Nc i)] in
/-- One summand of the framed average. -/
def term (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) :
    ℍ := star (φ y z) * (line U y ν z * φ (y + unitStep ν) z)

omit [NeZero L] [∀ i, NeZero (Nc i)] in
/-- The length of a bead: the imaginary part of the noise against the summand of its line. -/
theorem norm_im_bead (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (j : ℕ) :
    ‖(bead U φ δ y ν z j).im‖ = ‖(δ y ν * star (term U φ y ν z)).im‖ := by
  have e1 : bead U φ δ y ν z j =
      star (part U y ν z j) * seed U φ δ y ν z * star (star (part U y ν z j)) := by
    rw [star_star, bead]
  have e2 : star (star (star (part U y ν z j)) * star (part U y ν z j)) = 1 := by
    rw [star_star, mul_star_self_one (norm_part U y ν z j), star_one]
  rw [e1, norm_im_cyc, e2, mul_one, seed, norm_im_cyc]
  rfl

omit [NeZero L] in
/-- **THE SPREAD CURRENT IS BELOW THE FORCES OF THE NOISES LAID ON THE LINES**, with the factor one
    in front of them, and an error that has the noise and the distance of a summand from its mean as
    factors. -/
theorem norm_spread_le (hM : ∀ y ν, 0 < ‖avg U φ y ν‖) (V : Link4D Nc → G) (ν : Fin 4) (x : Λ) :
    ‖spread U φ (slope V U φ) ν x‖ ≤
      lay ν (fun y _ ↦ ‖pull (avg U φ y ν) (quat (V (y, ν)))‖) x +
        lay ν (fun y z ↦ 2 * (‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖)) x := by
  rw [← lay_add]
  have h1 : ‖spread U φ (slope V U φ) ν x‖ ≤ ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      if place y (up (pt z) ν j) = x then
        wt L z * (2 * ‖(bead U φ (slope V U φ) y ν z j).im‖) else 0 := by
    unfold spread
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    by_cases h : place y (up (pt z) ν j) = x
    · rw [ite_eq_left h, spike, ite_eq_left h.symm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by norm_num) (wt_nonneg z))]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h, spike, ite_eq_right (Ne.symm h), norm_zero]
  refine h1.trans (sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ sum_le_sum fun j _ ↦ ?_)
  by_cases h : place y (up (pt z) ν j) = x
  · rw [ite_eq_left h, ite_eq_left h]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg z)
    rw [norm_im_bead]
    have e : slope V U φ y ν * star (term U φ y ν z) = slope V U φ y ν * star (avg U φ y ν) +
        slope V U φ y ν * star (term U φ y ν z - avg U φ y ν) := by
      rw [← mul_add, ← star_add, add_sub_cancel]
    have h2 : ‖(slope V U φ y ν * star (term U φ y ν z)).im‖ ≤
        ‖(slope V U φ y ν * star (avg U φ y ν)).im‖ +
          ‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖ := by
      rw [e, Quaternion.im_add]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_im_le' _).trans (le_of_eq ?_)))
      rw [norm_mul, norm_star]
    have h3 := two_norm_im_tilt (hM y ν) (quat (V (y, ν)))
    have h4 : slope V U φ y ν = tilt (avg U φ y ν) (quat (V (y, ν))) := rfl
    change 2 * ‖(slope V U φ y ν * star (term U φ y ν z)).im‖ ≤
      ‖pull (avg U φ y ν) (quat (V (y, ν)))‖ +
        2 * (‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖)
    rw [← h3, ← h4]
    linarith
  · rw [ite_eq_right h, ite_eq_right h]

end

end Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D
