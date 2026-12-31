/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

/-!
# The gradients of two lowest covariant modes of a cube, each in its own frame

Namespace `Aperanton.DifferenceOfTwoLowestCovariantModesOfACube4D`.

## What it binds

`Mode a φ κ`: `a` is a field of unit quaternions on the edges of a cube with `m` sites a side, one
at the upper faces, `φ` a lowest covariant mode of it (`IsLow`) with values at most three, the
squares of the plaquettes add up to at most `κ²`, and the energy of `φ` is at most `84 m² κ²`. `grad
a φ` is the covariant gradient of the mode, a one-form on the cube; `inFrame a φ` is `φ* grad a φ`,
the gradient read in the frame that the mode gives, `seen a φ` the plaquettes read in this frame,
and `len φ` the squared length. `Flat b ρ R l κ` collects what such a form `b` with the squared
length `ρ`, the plaquettes `R` and the eigenvalue `l` satisfies. `root4 K` is the root of the sum of
the fourth powers of `K`.

## What it holds

1. THE GRADIENT OF ONE MODE (`dive_grad`, `curl_grad`, `Mode.steep_le`, `Mode.four_le`,
   `Mode.grad_le`): its divergence is the eigenvalue times the mode and its curl the plaquettes
   times the mode. So its differences have the square sum at most `10 κ²`, the root of the sum of
   its fourth powers is at most `23360 κ²`, and every value is at most `154 κ`.
2. THE LENGTH OF ONE MODE (`Mode.abs_len_sub_le`, `Mode.len_near_one`): on a cube of the side `2 ^
   k` it varies by at most `3700 k κ`; if `29600 k κ ≤ 1` it is within one eighth of one at every
   site.
3. IN ITS OWN FRAME (`Mode.flat`) the gradient is a form for the trivial field: its curl is the
   plaquettes in the frame plus products of two values of the form, and its divergence is real.
4. TWO MODES OF TWO FIELDS ON ONE CUBE (`steep_le_of_flat`, `root4_apart_le`): let `b`, `b'` be the
   two gradients, each in its own frame, `R`, `R'` the plaquettes in these frames, and `100000 (k +
   1) κ ≤ 1`. Then

       steep (b - b') ≤ 2 ∑ ‖R - R'‖² ,        root4 (b - b') ≤ 4672 ∑ ‖R - R'‖² .

   No power of the side enters; the condition holds its logarithm.
5. THE LENGTHS OF THE TWO MODES (`abs_len_sub_le`, `sum_sq_len_sub_le`): the squared lengths differ
   by at most `144 k` times the root of `root4 (b - b')` at every site, and in the mean square by at
   most `145 root4 (b - b')`.

## From which hypotheses, and what supplies each

The items of `Mode`. For a framed field of small action the largest value and the energy stand in
`tame_of_low` of `LeastFieldOfAFramedStepOfAnySide4D`, and the plaquettes in the square sum are at
most the action.

## The names that this module holds

`dif_wall`; `dif_end`; `grad`; `grad_apply`; `walled_grad`; `dive_grad`; `curl_grad`; `Mode`;
`Mode.size`; `Mode.steep_le`; `Mode.four_le`; `root_root_le`; `Mode.grad_le`; `Mode.abs_len_sub_le`;
`Mode.len_near_one`; `one`; `unit_one`; `quad`; `loss`; `Flat`; `abs_inv_sub_le`; `inv_le_two'`;
`abs_sq_div_sub_le`; `norm_real_one`; `norm_quad_sub_le`; `sum_sq_mul_sq_le`; `sum_ahead_pair_le`;
`sum_behind_le`; `sum_sq_le_root`; `root4`; `root4_nonneg`; `root4_sq`; `apart`; `both`;
`apart_nonneg`; `both_nonneg`; `sum_pow_four_le_of_root`; `root4_both_le`; `sq_add_three_le`;
`sum_quad_sub_le`; `gap2`; `abs_gap2_le`; `sum_gap2_sq_le`; `sum_loss_sub_le`; `sq_value_sub_le`;
`sq_value_le`; `dive_sub`; `curl_sub`; `sum_dive_sub_le`; `turn_one`; `steep_sub_le`;
`abs_re_le_norm'`; `abs_step_sub_le`; `quads_sub_le`; `mean_sub_eq_zero`; `abs_len_sub_le`;
`steep_le_of_flat`; `root4_apart_le`; `sum_sq_len_sub_le`; `len`; `inFrame`; `seen`;
`inFrame_apply`; `norm_inFrame`; `sq_inFrame_div`; `carried`; `star_next`; `quad_inFrame`;
`curl_inFrame`; `tgt_back`; `dive_inFrame`; `len_next`; `Mode.flat`.

## The domain of the statement

Cubes of the side `2 ^ k` in four dimensions and any two fields of unit quaternions with small
plaquettes in the square sum. The two fields need not be near each other, and no gauge is chosen.

## The proof

The frame of a mode takes the place of a gauge, so the two gradients are compared as forms of one
and the same trivial field. The curl of `b - b'` is `R - R'` plus differences of products of two
values, its divergence is a difference of real numbers. Both are at most `∑ ‖R - R'‖²` and a small
number times `steep (b - b')`, by the inequality of the fourth powers of
`OneFormsOnACubeFromTheirCurlAndDivergence4D`. The difference of the lengths enters the products;
its steps are the real parts of `b - b'`, so it costs a logarithm, which meets the small factor `κ`.

## The constants at the values the hypotheses force

AGAINST THE QUANTITY IT STANDS BESIDE: `R - R'` is the curl of `b - b'` up to products, so `∑ ‖R -
R'‖²` is at most a number times `steep (b - b')`: the two sides of item 4 are of the same order.

## The row

`LowestCovariantModesOfACube4D` has the change of a mode with the field from the square norm of the
change on the edges, with a power of the side. Here two modes are compared by their plaquettes
alone, with no power of the side.

## The controls

One mode twice: all differences are zero. The forged claim puts zero in the place of two in item 4:
the constant mode of the field of units and a mode of a field with a small plaquette have different
gradients. It is refused.

## The field it works towards

Clause (K_L), item 1, of section 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`, the
uniqueness of the least field of a framed step and the growth of the functional round it: this is
the comparison of the frames of two fields on one cube, for the second hypothesis of the end theorem
of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.DifferenceOfTwoLowestCovariantModesOfACube4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 1. The gradient of a lowest mode -/

section One

variable {m : ℕ} {a X : Bx m × Fin 4 → ℍ} {φ : Bx m → ℍ}

theorem dif_wall (hw : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1) {i : Fin 4} {z : Bx m}
    (h : ¬(z i).val + 1 < m) (j : Fin 4) : dif a X i j z = 0 := by
  rw [dif, hw z i h, tgt_last h, one_mul, sub_self]

theorem dif_end (hX : Walled X) {i j : Fin 4} (hij : i ≠ j) {z : Bx m}
    (h : ¬(z j).val + 1 < m) : dif a X i j z = 0 := by
  rw [dif, hX _ _ (by rwa [tgt_ne hij.symm] : ¬(to(z, i) j).val + 1 < m), hX _ _ h, mul_zero,
    sub_self]

/-- The covariant gradient of a function on the cube, a one-form. -/
def grad (a : Bx m × Fin 4 → ℍ) (φ : Bx m → ℍ) : Bx m × Fin 4 → ℍ := dl (boxNet m) a φ

theorem grad_apply (z : Bx m) (i : Fin 4) : grad a φ (z, i) = a (z, i) * φ (to(z, i)) - φ z := rfl

theorem walled_grad (hw : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1) : Walled (grad a φ) :=
  fun z i h ↦ by rw [grad_apply, hw z i h, tgt_last h, one_mul, sub_self]

/-- **The divergence of the gradient of a lowest mode** is the mode times its eigenvalue, at every
    site of the cube, the walls included. -/
theorem dive_grad (hw : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1)
    (h : IsLow (boxNet m) a φ) (z : Bx m) :
    dive a (grad a φ) z = (en (boxNet m) a φ / sz φ) • φ z := by
  have hne : Nonempty (Bx m) := ⟨z⟩
  have hs := h.sz_pos
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = en (boxNet m) a φ / sz φ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Bx m → ℍ, ∀ w, η w = dive a (grad a φ) w - l • φ w :=
    ⟨fun w ↦ dive a (grad a φ) w - l • φ w, fun _ ↦ rfl⟩
  have e1 : ∀ w, ‖η w‖ ^ 2 =
      inner ℝ (dive a (grad a φ) w) (η w) - l * inner ℝ (φ w) (η w) := fun w ↦ by
    rw [← real_inner_smul_left, ← inner_sub_left, ← hη, real_inner_self_eq_norm_sq]
  have h1 : ∑ w, ‖η w‖ ^ 2 = 0 := by
    have e2 := h.euler η
    have e3 : ∑ p, inner ℝ (grad a φ p) (dl (boxNet m) a η p) = bil (boxNet m) a φ η := rfl
    rw [sum_congr rfl fun w _ ↦ e1 w, sum_sub_distrib, ← mul_sum, sum_dive (walled_grad hw) η, e3,
      ← re_hip φ η, hl, div_mul_eq_mul_div, ← e2, mul_div_assoc, div_self hs.ne', mul_one,
      sub_self]
  have h2 := (sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg ‖η w‖).mp h1 z (mem_univ z)
  have h3 : η z = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  rw [hη] at h3
  rw [← hl]
  exact sub_eq_zero.mp h3

/-- **The curl of a gradient** is the plaquette times the function at the far corner. -/
theorem curl_grad (hw : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1) (i j : Fin 4) (z : Bx m) :
    curl a (grad a φ) i j z = turn a i j z * φ (to(to(z, i), j)) := by
  by_cases hij : i = j
  · subst hij
    rw [curl, sub_self, turn]
    split_ifs
    · rw [sub_self, zero_mul]
    · rw [zero_mul]
  by_cases hI : (z i).val + 1 < m
  · by_cases hJ : (z j).val + 1 < m
    · rw [turn, ite_eq_left ⟨hI, hJ⟩]
      simp only [curl, dif, grad_apply]
      rw [tgt_comm hij z]
      noncomm_ring
    · have hn : ¬((z i).val + 1 < m ∧ (z j).val + 1 < m) := fun h ↦ hJ h.2
      rw [curl, dif_end (walled_grad hw) hij hJ, dif_wall hw hJ, sub_self, turn, ite_eq_right hn,
        zero_mul]
  · have hn : ¬((z i).val + 1 < m ∧ (z j).val + 1 < m) := fun h ↦ hI h.1
    rw [curl, dif_wall hw hI, dif_end (walled_grad hw) (Ne.symm hij) hI, sub_self, turn,
      ite_eq_right hn, zero_mul]

/-- **`Mode`.** A lowest mode of a field of unit quaternions on a cube with free walls whose
    plaquettes have the square sum at most `κ²`. -/
structure Mode (a : Bx m × Fin 4 → ℍ) (φ : Bx m → ℍ) (κ : ℝ) : Prop where
  unit : ∀ p, ‖a p‖ = 1
  wall : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1
  low : IsLow (boxNet m) a φ
  three : ∀ z, ‖φ z‖ ≤ 3
  turns : ∑ i, ∑ j, ∑ z, ‖turn a i j z‖ ^ 2 ≤ κ ^ 2
  energy : en (boxNet m) a φ ≤ 84 * (m : ℝ) ^ 2 * κ ^ 2

variable {κ : ℝ}

theorem Mode.size (h : Mode a φ κ) : sz φ = (m : ℝ) ^ 4 := by
  rw [h.low.1, card_box]

theorem Mode.steep_le [NeZero m] (h : Mode a φ κ) (hκ0 : 0 ≤ κ) (hκ : 18688 * κ ≤ 1) :
    steep a (grad a φ) ≤ 10 * κ ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1 := steep_le_curl_dive h.unit (walled_grad (φ := φ) h.wall) hκ0 h.turns hκ
  have h2 : ∑ i, ∑ j, ∑ z, ‖curl a (grad a φ) i j z‖ ^ 2 ≤ 9 * κ ^ 2 := by
    have k : ∑ i, ∑ j, ∑ z, ‖curl a (grad a φ) i j z‖ ^ 2 ≤
        9 * ∑ i, ∑ j, ∑ z, ‖turn a i j z‖ ^ 2 := by
      simp only [mul_sum]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun z _ ↦ ?_
      rw [curl_grad h.wall, norm_mul, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (h.three _) 2).trans (by norm_num)
    exact k.trans (mul_le_mul_of_nonneg_left h.turns (by norm_num))
  have h3 : ∑ z, ‖dive a (grad a φ) z‖ ^ 2 ≤ 7056 * κ ^ 4 := by
    have k1 : ∀ z, ‖dive a (grad a φ) z‖ ^ 2 =
        (en (boxNet m) a φ / (m : ℝ) ^ 4) ^ 2 * ‖φ z‖ ^ 2 := fun z ↦ by
      rw [dive_grad h.wall h.low, h.size, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have k2 : ∑ z, ‖φ z‖ ^ 2 = (m : ℝ) ^ 4 := h.size
    rw [sum_congr rfl fun z _ ↦ k1 z, ← mul_sum, k2]
    have k3 : en (boxNet m) a φ / (m : ℝ) ^ 4 ≤ 84 * κ ^ 2 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc en (boxNet m) a φ * (m : ℝ) ^ 2 ≤ 84 * (m : ℝ) ^ 2 * κ ^ 2 * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h.energy (sq_nonneg _)
        _ = 84 * κ ^ 2 * (m : ℝ) ^ 4 := by ring
    have k4 : 0 ≤ en (boxNet m) a φ / (m : ℝ) ^ 4 := div_nonneg (en_nonneg _) (by positivity)
    calc (en (boxNet m) a φ / (m : ℝ) ^ 4) ^ 2 * (m : ℝ) ^ 4
        ≤ (84 * κ ^ 2 / (m : ℝ) ^ 2) ^ 2 * (m : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k4 k3 2) (by positivity)
      _ = (84 * κ ^ 2 / (m : ℝ) ^ 2 * (m : ℝ) ^ 2) ^ 2 := by ring
      _ = (84 * κ ^ 2) ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ = 7056 * κ ^ 4 := by ring
  have h4 : 14112 * κ ^ 4 ≤ κ ^ 2 := by
    have k1 : κ ^ 2 ≤ 1 / 14112 := by
      have k2 : κ ≤ 1 / 18688 := by linarith
      calc κ ^ 2 ≤ (1 / 18688) ^ 2 := pow_le_pow_left₀ hκ0 k2 2
        _ ≤ 1 / 14112 := by norm_num
    calc 14112 * κ ^ 4 = 14112 * κ ^ 2 * κ ^ 2 := by ring
      _ ≤ 1 * κ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = κ ^ 2 := one_mul _
  linarith

/-- The fourth powers of the gradient of a lowest mode are paid by the plaquettes. -/
theorem Mode.four_le [NeZero m] (h : Mode a φ κ) (hκ0 : 0 ≤ κ) (hκ : 18688 * κ ≤ 1) :
    √(∑ p, ‖grad a φ p‖ ^ 4) ≤ 23360 * κ ^ 2 := by
  have h1 := sqrt_sum_four_form_le h.unit (walled_grad (φ := φ) h.wall)
  have h2 := h.steep_le hκ0 hκ
  linarith

theorem root_root_le {s κ : ℝ} (hκ0 : 0 ≤ κ) (hs : √s ≤ 23360 * κ ^ 2) : √(√s) ≤ 154 * κ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hs.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem Mode.grad_le [NeZero m] (h : Mode a φ κ) (hκ0 : 0 ≤ κ) (hκ : 18688 * κ ≤ 1)
    (p : Bx m × Fin 4) : ‖grad a φ p‖ ≤ 154 * κ := by
  refine le_trans ?_ (root_root_le hκ0 (h.four_le hκ0 hκ))
  have h1 : ‖grad a φ p‖ ^ 4 ≤ ∑ p, ‖grad a φ p‖ ^ 4 :=
    single_le_sum (f := fun p ↦ ‖grad a φ p‖ ^ 4) (fun _ _ ↦ by positivity) (mem_univ p)
  exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by ring)) h1))

/-- **The length of a lowest mode varies by at most `3700 k κ` over a cube of side `2 ^ k`.** -/
theorem Mode.abs_len_sub_le [NeZero m] (h : Mode a φ κ) (hκ0 : 0 ≤ κ) (hκ : 18688 * κ ≤ 1) {k : ℕ}
    (hk : m = 2 ^ k) (z z' : Bx m) : |‖φ z‖ - ‖φ z'‖| ≤ 3700 * k * κ := by
  have h1 := norm_sub_le_quads hk (fun z ↦ ‖φ z‖) z z'
  have h2 : quads (fun z ↦ ‖φ z‖) ≤ ∑ p, ‖grad a φ p‖ ^ 4 := by
    refine sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    exact abs_norm_step_le h.unit φ p
  have h3 : √(√(quads fun z ↦ ‖φ z‖)) ≤ 154 * κ :=
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h2)).trans (root_root_le hκ0 (h.four_le hκ0 hκ))
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 24 * k)
  rw [Real.norm_eq_abs] at h1
  have h5 : 0 ≤ (k : ℝ) * κ := by positivity
  linarith

/-- **The length of a lowest mode is within one eighth of one at every site.** -/
theorem Mode.len_near_one [NeZero m] (h : Mode a φ κ) (hκ0 : 0 ≤ κ) (hκ : 18688 * κ ≤ 1) {k : ℕ}
    (hk : m = 2 ^ k) (hs : 29600 * k * κ ≤ 1) (z : Bx m) : 7 / 8 ≤ ‖φ z‖ ∧ ‖φ z‖ ≤ 9 / 8 := by
  have h1 : ∑ z, ‖φ z‖ ^ 2 = ∑ _z : Bx m, (1 : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact h.low.1
  have hne : (univ : Finset (Bx m)).Nonempty := ⟨z, mem_univ z⟩
  obtain ⟨z₁, -, h2⟩ := exists_le_of_sum_le hne h1.le
  obtain ⟨z₂, -, h3⟩ := exists_le_of_sum_le hne h1.ge
  have h4 : ‖φ z₁‖ ≤ 1 := by nlinarith [norm_nonneg (φ z₁)]
  have h5 : 1 ≤ ‖φ z₂‖ := by nlinarith [norm_nonneg (φ z₂)]
  have h6 := abs_le.mp (h.abs_len_sub_le hκ0 hκ hk z z₁)
  have h7 := abs_le.mp (h.abs_len_sub_le hκ0 hκ hk z z₂)
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

end One

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D (sum_next)
open Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 2. The gradient of a mode, read in its own frame -/

section Flat

variable {m : ℕ}

/-- The trivial field. -/
def one : Bx m × Fin 4 → ℍ := fun _ ↦ 1

theorem unit_one (p : Bx m × Fin 4) : ‖(one p : ℍ)‖ = 1 := norm_one

/-- The product of two components of a one-form that is read in the frame of a mode. -/
def quad (b : Bx m × Fin 4 → ℍ) (ρ : Bx m → ℝ) (i j : Fin 4) (z : Bx m) : ℍ :=
  (ρ (to(z, i)))⁻¹ •
    ((star (b (z, i)) + (‖b (z, i)‖ ^ 2 / ρ z) • (1 : ℍ)) * b (to(z, i), j))

/-- What the squares on the incoming links take from the divergence. -/
def loss (b : Bx m × Fin 4 → ℍ) (ρ : Bx m → ℝ) (z : Bx m) : ℝ :=
  ∑ i, if (z i).val = 0 then 0 else ‖b (back i z, i)‖ ^ 2 / ρ (back i z)

/-- **`Flat`.** What the gradient of a lowest mode is in the frame of the mode: a one-form `b` with
    the squared length `ρ` of the mode, the plaquettes `R` in the frame and the eigenvalue `l`. The
    curl and the divergence are those of the trivial field. -/
structure Flat (b : Bx m × Fin 4 → ℍ) (ρ : Bx m → ℝ) (R : Fin 4 → Fin 4 → Bx m → ℍ)
    (l κ : ℝ) : Prop where
  walled : Walled b
  low : ∀ z, 1 / 2 ≤ ρ z
  high : ∀ z, ρ z ≤ 2
  step_eq : ∀ z i, ρ (to(z, i)) = ρ z + 2 * (b (z, i)).re + ‖b (z, i)‖ ^ 2 / ρ z
  curl_eq : ∀ i j z, curl one b i j z = R i j z + (quad b ρ i j z - quad b ρ j i z)
  dive_eq : ∀ z, dive one b z = (l * ρ z - loss b ρ z) • (1 : ℍ)
  mass : ∑ z, ρ z = Fintype.card (Bx m)
  value : l * Fintype.card (Bx m) = ∑ p : Bx m × Fin 4, ‖b p‖ ^ 2 / ρ p.1
  four : √(∑ p, ‖b p‖ ^ 4) ≤ κ ^ 2
  size : ∀ p, ‖b p‖ ≤ κ

/-! ## Section 3. Differences of the products at one site -/

theorem abs_inv_sub_le {t t' M : ℝ} (ht : 1 / 2 ≤ t) (ht' : 1 / 2 ≤ t') (hM : |t - t'| ≤ M) :
    |t⁻¹ - t'⁻¹| ≤ 4 * M := by
  have h1 : 0 < t := by linarith
  have h2 : 0 < t' := by linarith
  have e : t⁻¹ - t'⁻¹ = (t' - t) * (t⁻¹ * t'⁻¹) := by
    calc t⁻¹ - t'⁻¹ = t⁻¹ * (t' * t'⁻¹) - (t * t⁻¹) * t'⁻¹ := by
          rw [mul_inv_cancel₀ h1.ne', mul_inv_cancel₀ h2.ne', mul_one, one_mul]
      _ = (t' - t) * (t⁻¹ * t'⁻¹) := by ring
  have h3 : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1 two_pos]
    linarith
  have h4 : t'⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h2 two_pos]
    linarith
  have h5 : t⁻¹ * t'⁻¹ ≤ 2 * 2 := mul_le_mul h3 h4 (inv_pos.mpr h2).le zero_le_two
  have h6 : 0 ≤ t⁻¹ * t'⁻¹ := mul_nonneg (inv_pos.mpr h1).le (inv_pos.mpr h2).le
  rw [e, abs_mul, abs_sub_comm, abs_of_nonneg h6]
  calc |t - t'| * (t⁻¹ * t'⁻¹) ≤ M * (2 * 2) :=
        mul_le_mul hM h5 h6 ((abs_nonneg _).trans hM)
    _ = 4 * M := by ring

theorem inv_le_two' {t : ℝ} (ht : 1 / 2 ≤ t) : 0 ≤ t⁻¹ ∧ t⁻¹ ≤ 2 := by
  have h1 : 0 < t := by linarith
  refine ⟨(inv_pos.mpr h1).le, ?_⟩
  rw [inv_le_comm₀ h1 two_pos]
  linarith

theorem abs_sq_div_sub_le {u u' : ℍ} {t t' M : ℝ} (ht : 1 / 2 ≤ t) (ht' : 1 / 2 ≤ t')
    (hM : |t - t'| ≤ M) : |‖u‖ ^ 2 / t - ‖u'‖ ^ 2 / t'| ≤
      2 * ((‖u‖ + ‖u'‖) * ‖u - u'‖) + 4 * M * ‖u'‖ ^ 2 := by
  have e : ‖u‖ ^ 2 / t - ‖u'‖ ^ 2 / t' =
      (‖u‖ + ‖u'‖) * (‖u‖ - ‖u'‖) * t⁻¹ + ‖u'‖ ^ 2 * (t⁻¹ - t'⁻¹) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have h1 := abs_norm_sub_norm_le u u'
  have h2 := inv_le_two' ht
  have h3 := abs_inv_sub_le ht ht' hM
  have h4 : 0 ≤ ‖u‖ + ‖u'‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg h4, abs_of_nonneg h2.1]
    calc (‖u‖ + ‖u'‖) * |‖u‖ - ‖u'‖| * t⁻¹ ≤ (‖u‖ + ‖u'‖) * ‖u - u'‖ * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h4) h2.2 h2.1
            (mul_nonneg h4 (norm_nonneg _))
      _ = 2 * ((‖u‖ + ‖u'‖) * ‖u - u'‖) := by ring
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖u'‖ ^ 2 * |t⁻¹ - t'⁻¹| ≤ ‖u'‖ ^ 2 * (4 * M) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 4 * M * ‖u'‖ ^ 2 := by ring

theorem norm_real_one (r : ℝ) : ‖r • (1 : ℍ)‖ = |r| := by
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]

/-- The products of two forms at one place differ by the differences of the forms and of the
    squared lengths, each with another factor of the forms. -/
theorem norm_quad_sub_le {u u' w w' : ℍ} {t t' s s' M : ℝ} (ht : 1 / 2 ≤ t) (ht' : 1 / 2 ≤ t')
    (hs : 1 / 2 ≤ s) (hs' : 1 / 2 ≤ s') (hM : |t - t'| ≤ M) (hN : |s - s'| ≤ M)
    (hu : ‖u‖ ≤ 1 / 8) (hu' : ‖u'‖ ≤ 1 / 8) :
    ‖s⁻¹ • ((star u + (‖u‖ ^ 2 / t) • (1 : ℍ)) * w) -
      s'⁻¹ • ((star u' + (‖u'‖ ^ 2 / t') • (1 : ℍ)) * w')‖ ≤
        3 * (‖u - u'‖ * (‖w‖ + ‖w'‖)) + 3 * ((‖u‖ + ‖u'‖) * ‖w - w'‖) +
          6 * (M * ((‖u‖ + ‖u'‖) * (‖w‖ + ‖w'‖))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hs2 := inv_le_two' hs
  have ht2 := inv_le_two' ht'
  have n0 := norm_nonneg u
  have n1 := norm_nonneg u'
  have n2 := norm_nonneg w
  have n3 := norm_nonneg w'
  have n4 := norm_nonneg (u - u')
  have n5 := norm_nonneg (w - w')
  obtain ⟨P, hP⟩ : ∃ P, P = star u + (‖u‖ ^ 2 / t) • (1 : ℍ) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = star u' + (‖u'‖ ^ 2 / t') • (1 : ℍ) := ⟨_, rfl⟩
  rw [← hP, ← hP']
  have h1 : ‖P - P'‖ ≤ 3 / 2 * ‖u - u'‖ + 4 * M * ‖u'‖ ^ 2 := by
    have e : P - P' = star (u - u') + (‖u‖ ^ 2 / t - ‖u'‖ ^ 2 / t') • (1 : ℍ) := by
      rw [hP, hP', star_sub, sub_smul]
      abel
    have k1 := abs_sq_div_sub_le (u := u) (u' := u') ht ht' hM
    have k2 : 2 * ((‖u‖ + ‖u'‖) * ‖u - u'‖) ≤ 1 / 2 * ‖u - u'‖ := by
      have := mul_le_mul_of_nonneg_right (by linarith : ‖u‖ + ‖u'‖ ≤ 1 / 4) n4
      linarith
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_star, norm_real_one]
    linarith
  have h2 : ‖P'‖ ≤ 5 / 4 * ‖u'‖ := by
    rw [hP']
    refine (norm_add_le _ _).trans ?_
    rw [norm_star, norm_real_one, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)),
      div_eq_mul_inv]
    have k1 : ‖u'‖ ^ 2 * t'⁻¹ ≤ ‖u'‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left ht2.2 (sq_nonneg _)
    have k2 : ‖u'‖ ^ 2 ≤ 1 / 8 * ‖u'‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hu' n1
    linarith
  have h3 : ‖s⁻¹ • w - s'⁻¹ • w'‖ ≤ 2 * ‖w - w'‖ + 4 * M * ‖w'‖ := by
    have e : s⁻¹ • w - s'⁻¹ • w' = s⁻¹ • (w - w') + (s⁻¹ - s'⁻¹) • w' := by
      rw [smul_sub, sub_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs2.1]
    exact add_le_add (mul_le_mul_of_nonneg_right hs2.2 n5)
      (mul_le_mul_of_nonneg_right (abs_inv_sub_le hs hs' hN) n3)
  have e : s⁻¹ • (P * w) - s'⁻¹ • (P' * w') =
      s⁻¹ • ((P - P') * w) + P' * (s⁻¹ • w - s'⁻¹ • w') := by
    rw [sub_mul, smul_sub, mul_sub, mul_smul_comm, mul_smul_comm]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hs2.1]
  have k1 : s⁻¹ * (‖P - P'‖ * ‖w‖) ≤ 2 * ((3 / 2 * ‖u - u'‖ + 4 * M * ‖u'‖ ^ 2) * ‖w‖) :=
    mul_le_mul hs2.2 (mul_le_mul_of_nonneg_right h1 n2) (by positivity) zero_le_two
  have k2 : ‖P'‖ * ‖s⁻¹ • w - s'⁻¹ • w'‖ ≤
      5 / 4 * ‖u'‖ * (2 * ‖w - w'‖ + 4 * M * ‖w'‖) :=
    mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  have k3 : M * ‖u'‖ ^ 2 * ‖w‖ ≤ 1 / 8 * (M * (‖u'‖ * ‖w‖)) := by
    have := mul_le_mul_of_nonneg_right hu' (mul_nonneg n1 (mul_nonneg hM0 n2))
    calc M * ‖u'‖ ^ 2 * ‖w‖ = ‖u'‖ * (‖u'‖ * (M * ‖w‖)) := by ring
      _ ≤ 1 / 8 * (‖u'‖ * (M * ‖w‖)) := this
      _ = 1 / 8 * (M * (‖u'‖ * ‖w‖)) := by ring
  have k4 := mul_nonneg n4 n3
  have k5 := mul_nonneg n0 n5
  have k6 := mul_nonneg n1 n5
  have k7 := mul_nonneg hM0 (mul_nonneg n0 n2)
  have k8 := mul_nonneg hM0 (mul_nonneg n0 n3)
  have k9 := mul_nonneg hM0 (mul_nonneg n1 n2)
  have k10 := mul_nonneg hM0 (mul_nonneg n1 n3)
  linarith

/-! ## Section 4. Sums over the cube -/

theorem sum_sq_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i ^ 2 * g i ^ 2 ≤ √(∑ i ∈ s, f i ^ 4) * √(∑ i ∈ s, g i ^ 4) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ f i ^ 2) fun i ↦ g i ^ 2).trans (le_of_eq ?_)
  have e : ∀ h : ι → ℝ, ∑ i ∈ s, (h i ^ 2) ^ 2 = ∑ i ∈ s, h i ^ 4 :=
    fun h ↦ sum_congr rfl fun i _ ↦ by ring
  rw [e, e]

/-- A function of one component at a site against a function of another component at the next site,
    if the first vanishes at the walls. -/
theorem sum_ahead_pair_le {F H : Bx m × Fin 4 → ℝ}
    (hF : ∀ z i, ¬(z i).val + 1 < m → F (z, i) = 0) :
    ∑ i, ∑ j, ∑ z, F (z, i) ^ 2 * H (to(z, i), j) ^ 2 ≤
      16 * (√(∑ p, F p ^ 4) * √(∑ p, H p ^ 4)) := by
  have hc : ∀ (K : Bx m × Fin 4 → ℝ) (i : Fin 4), ∑ z, K (z, i) ^ 4 ≤ ∑ p, K p ^ 4 := fun K i ↦ by
    rw [Fintype.sum_prod_type, sum_comm]
    exact single_le_sum (f := fun i ↦ ∑ z, K (z, i) ^ 4)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_univ i)
  have h1 : ∀ i j, ∑ z, F (z, i) ^ 2 * H (to(z, i), j) ^ 2 ≤
      √(∑ p, F p ^ 4) * √(∑ p, H p ^ 4) := by
    intro i j
    have e : ∀ z : Bx m, F (z, i) ^ 2 * H (to(z, i), j) ^ 2 =
        F (z, i) ^ 2 * (if (z i).val + 1 < m then H (to(z, i), j) else 0) ^ 2 := fun z ↦ by
      by_cases h : (z i).val + 1 < m
      · rw [ite_eq_left h]
      · rw [hF z i h]
        ring
    rw [sum_congr rfl fun z _ ↦ e z]
    refine (sum_sq_mul_sq_le univ (fun z ↦ F (z, i)) fun z ↦
      if (z i).val + 1 < m then H (to(z, i), j) else 0).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (hc F i)) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    refine le_trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_))
      ((sum_ahead_le i (F := fun z ↦ H (z, j) ^ 4) fun z ↦ by positivity).trans (hc H j))
    by_cases h : (z i).val + 1 < m
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      norm_num
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h1 i j).trans (le_of_eq ?_)
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- A sum over the incoming links is at most the sum over all links. -/
theorem sum_behind_le {K : Bx m × Fin 4 → ℝ} (hK : ∀ p, 0 ≤ K p) :
    ∑ z : Bx m, ∑ i, (if (z i).val = 0 then 0 else K (back i z, i)) ≤ ∑ p, K p := by
  rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset (Bx m)))]
  refine sum_le_sum fun i _ ↦ ?_
  have h0 : ∀ z : Bx m, (z i).val = 0 → (if (z i).val = 0 then 0 else K (back i z, i)) = 0 :=
    fun z hz ↦ ite_eq_left hz
  rw [sum_next i (fun z ↦ if (z i).val = 0 then 0 else K (back i z, i)) h0]
  refine sum_le_sum fun z _ ↦ ?_
  by_cases h : (z i).val + 1 < m
  · have h4 : ¬(to(z, i) i).val = 0 := by
      rw [tgt_val h]
      exact Nat.succ_ne_zero _
    rw [ite_eq_left h, ite_eq_right h4, back_tgt h]
  · rw [ite_eq_right h]
    exact hK _

theorem sum_sq_le_root (K : Bx m × Fin 4 → ℝ) :
    ∑ p, K p ^ 2 ≤ 2 * (m : ℝ) ^ 2 * √(∑ p, K p ^ 4) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Bx m × Fin 4))) (f := fun p ↦ K p ^ 2)
  have e : ∀ p : Bx m × Fin 4, (K p ^ 2) ^ 2 = K p ^ 4 := fun p ↦ by ring
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, sum_congr rfl fun p _ ↦ e p, Nat.cast_mul,
    card_box] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)]
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end Flat

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 5. Two forms on one cube -/

section Two

variable {m : ℕ}

/-- The root of the sum of the fourth powers. -/
def root4 (K : Bx m × Fin 4 → ℝ) : ℝ := √(∑ p, K p ^ 4)

theorem root4_nonneg (K : Bx m × Fin 4 → ℝ) : 0 ≤ root4 K := Real.sqrt_nonneg _

theorem root4_sq (K : Bx m × Fin 4 → ℝ) : root4 K ^ 2 = ∑ p, K p ^ 4 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)

/-- The length of the difference of two forms. -/
def apart (b b' : Bx m × Fin 4 → ℍ) (p : Bx m × Fin 4) : ℝ := ‖b p - b' p‖

/-- The sum of the lengths of two forms. -/
def both (b b' : Bx m × Fin 4 → ℍ) (p : Bx m × Fin 4) : ℝ := ‖b p‖ + ‖b' p‖

variable {b b' : Bx m × Fin 4 → ℍ} {ρ ρ' : Bx m → ℝ} {R R' : Fin 4 → Fin 4 → Bx m → ℍ}
  {l l' κ M : ℝ}

theorem apart_nonneg (p : Bx m × Fin 4) : 0 ≤ apart b b' p := norm_nonneg _

theorem both_nonneg (p : Bx m × Fin 4) : 0 ≤ both b b' p :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sum_pow_four_le_of_root {K : Bx m × Fin 4 → ℝ} {c : ℝ} (h : √(∑ p, K p ^ 4) ≤ c ^ 2) :
    ∑ p, K p ^ 4 ≤ c ^ 4 := by
  have h0 : 0 ≤ ∑ p, K p ^ 4 := sum_nonneg fun _ _ ↦ by positivity
  calc ∑ p, K p ^ 4 = √(∑ p, K p ^ 4) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ (c ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    _ = c ^ 4 := by ring

theorem root4_both_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ) :
    root4 (both b b') ≤ 4 * κ ^ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := sum_pow_four_le_of_root (K := fun p ↦ ‖b p‖) hb.four
  have h2 := sum_pow_four_le_of_root (K := fun p ↦ ‖b' p‖) hb'.four
  have h3 : ∀ p : Bx m × Fin 4, both b b' p ^ 4 ≤ 8 * (‖b p‖ ^ 4 + ‖b' p‖ ^ 4) := fun p ↦ by
    have k1 : (‖b p‖ + ‖b' p‖) ^ 2 ≤ 2 * (‖b p‖ ^ 2 + ‖b' p‖ ^ 2) := add_sq_le
    have k2 : (‖b p‖ ^ 2 + ‖b' p‖ ^ 2) ^ 2 ≤ 2 * ((‖b p‖ ^ 2) ^ 2 + (‖b' p‖ ^ 2) ^ 2) := add_sq_le
    calc both b b' p ^ 4 = ((‖b p‖ + ‖b' p‖) ^ 2) ^ 2 := by
          unfold both
          ring
      _ ≤ (2 * (‖b p‖ ^ 2 + ‖b' p‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) k1 2
      _ = 4 * (‖b p‖ ^ 2 + ‖b' p‖ ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * ((‖b p‖ ^ 2) ^ 2 + (‖b' p‖ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left k2 (by norm_num)
      _ = 8 * (‖b p‖ ^ 4 + ‖b' p‖ ^ 4) := by ring
  refine (sum_le_sum fun p _ ↦ h3 p).trans ?_
  rw [← mul_sum, sum_add_distrib]
  calc 8 * (∑ p, ‖b p‖ ^ 4 + ∑ p, ‖b' p‖ ^ 4) ≤ 8 * (κ ^ 4 + κ ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = (4 * κ ^ 2) ^ 2 := by ring

theorem sq_add_three_le (x y w : ℝ) : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - w), sq_nonneg (y - w)]

/-- The products of the two forms, in the square norm. -/
theorem sum_quad_sub_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ) (hκ : κ ≤ 1 / 8)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) :
    ∑ i, ∑ j, ∑ z, ‖quad b ρ i j z - quad b' ρ' i j z‖ ^ 2 ≤
      864 * (root4 (apart b b') * root4 (both b b')) +
        1728 * (M ^ 2 * root4 (both b b') ^ 2) := by
  have h1 : ∀ i j z, ‖quad b ρ i j z - quad b' ρ' i j z‖ ^ 2 ≤
      27 * (apart b b' (z, i) ^ 2 * both b b' (to(z, i), j) ^ 2) +
        27 * (both b b' (z, i) ^ 2 * apart b b' (to(z, i), j) ^ 2) +
          108 * M ^ 2 * (both b b' (z, i) ^ 2 * both b b' (to(z, i), j) ^ 2) := by
    intro i j z
    have k := norm_quad_sub_le (u := b (z, i)) (u' := b' (z, i)) (w := b (to(z, i), j))
      (w' := b' (to(z, i), j)) (hb.low z) (hb'.low z) (hb.low (to(z, i))) (hb'.low (to(z, i)))
      (hM z) (hM (to(z, i))) ((hb.size _).trans hκ) ((hb'.size _).trans hκ)
    refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans
      ((sq_add_three_le _ _ _).trans (le_of_eq ?_))
    unfold apart both
    ring
  have hw1 : ∀ z i, ¬(z i).val + 1 < m → apart b b' (z, i) = 0 := fun z i h ↦ by
    rw [apart, hb.walled z i h, hb'.walled z i h, sub_self, norm_zero]
  have hw2 : ∀ z i, ¬(z i).val + 1 < m → both b b' (z, i) = 0 := fun z i h ↦ by
    rw [both, hb.walled z i h, hb'.walled z i h, norm_zero, add_zero]
  have h2 := sum_ahead_pair_le (H := both b b') hw1
  have h3 := sum_ahead_pair_le (H := apart b b') hw2
  have h4 := mul_le_mul_of_nonneg_left (sum_ahead_pair_le (H := both b b') hw2)
    (by positivity : 0 ≤ 108 * M ^ 2)
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun z _ ↦ h1 i j z).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  unfold root4
  linarith

/-- The square of a component against the squared length, in the difference of the two forms. -/
def gap2 (b b' : Bx m × Fin 4 → ℍ) (ρ ρ' : Bx m → ℝ) (p : Bx m × Fin 4) : ℝ :=
  ‖b p‖ ^ 2 / ρ p.1 - ‖b' p‖ ^ 2 / ρ' p.1

theorem abs_gap2_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) (p : Bx m × Fin 4) :
    |gap2 b b' ρ ρ' p| ≤ 2 * (both b b' p * apart b b' p) + 4 * M * both b b' p ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p.1)
  have k := abs_sq_div_sub_le (u := b p) (u' := b' p) (hb.low p.1) (hb'.low p.1) (hM p.1)
  refine k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) 2

theorem sum_gap2_sq_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) : ∑ p, gap2 b b' ρ ρ' p ^ 2 ≤
      8 * (root4 (apart b b') * root4 (both b b')) + 32 * (M ^ 2 * root4 (both b b') ^ 2) := by
  have h1 : ∀ p : Bx m × Fin 4, gap2 b b' ρ ρ' p ^ 2 ≤
      8 * (apart b b' p ^ 2 * both b b' p ^ 2) + 32 * M ^ 2 * both b b' p ^ 4 := fun p ↦ by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_gap2_le hb hb' hM p) 2).trans ?_
    refine (add_sq_le (a := 2 * (both b b' p * apart b b' p))
      (b := 4 * M * both b b' p ^ 2)).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum fun p _ ↦ h1 p).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, root4_sq]
  have h2 : ∑ p, apart b b' p ^ 2 * both b b' p ^ 2 ≤
      root4 (apart b b') * root4 (both b b') := sum_sq_mul_sq_le univ (apart b b') (both b b')
  linarith

theorem sum_loss_sub_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) : ∑ z, (loss b ρ z - loss b' ρ' z) ^ 2 ≤
      32 * (root4 (apart b b') * root4 (both b b')) + 128 * (M ^ 2 * root4 (both b b') ^ 2) := by
  have h1 : ∀ z : Bx m, (loss b ρ z - loss b' ρ' z) ^ 2 ≤
      4 * ∑ i, (if (z i).val = 0 then 0 else gap2 b b' ρ ρ' (back i z, i) ^ 2) := by
    intro z
    have e : loss b ρ z - loss b' ρ' z =
        ∑ i, if (z i).val = 0 then 0 else gap2 b b' ρ ρ' (back i z, i) := by
      unfold loss
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : (z i).val = 0
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, sub_self]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, gap2]
    have k := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4)))
      (f := fun i ↦ if (z i).val = 0 then 0 else gap2 b b' ρ ρ' (back i z, i))
    rw [card_univ, Fintype.card_fin] at k
    rw [e]
    refine k.trans (le_of_eq ?_)
    refine congrArg₂ (fun x y : ℝ ↦ x * y) (by norm_num) (sum_congr rfl fun i _ ↦ ?_)
    by_cases h : (z i).val = 0
    · rw [ite_eq_left h, ite_eq_left h]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
  refine (sum_le_sum fun z _ ↦ h1 z).trans ?_
  rw [← mul_sum]
  have h2 := sum_behind_le (K := fun p ↦ gap2 b b' ρ ρ' p ^ 2) fun p ↦ sq_nonneg _
  have h3 := sum_gap2_sq_le hb hb' hM
  linarith

theorem sq_value_sub_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) : ((l - l') * (m : ℝ) ^ 4) ^ 2 ≤ (m : ℝ) ^ 4 *
      (32 * (root4 (apart b b') * root4 (both b b')) +
        128 * (M ^ 2 * root4 (both b b') ^ 2)) := by
  have e : (l - l') * (m : ℝ) ^ 4 = ∑ p, gap2 b b' ρ ρ' p := by
    have h1 := hb.value
    have h2 := hb'.value
    rw [card_box] at h1 h2
    unfold gap2
    rw [sum_sub_distrib, ← h1, ← h2, sub_mul]
  have h1 : |∑ p, gap2 b b' ρ ρ' p| ≤
      2 * ∑ p, both b b' p * apart b b' p + 4 * M * ∑ p, both b b' p ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦ abs_gap2_le hb hb' hM p).trans
      (le_of_eq ?_))
    rw [sum_add_distrib, mul_sum, mul_sum]
  have h2 := sum_mul_sq_le_sq_mul_sq (univ : Finset (Bx m × Fin 4)) (both b b') (apart b b')
  have h3 := sum_sq_le_root (both b b')
  have h4 := sum_sq_le_root (apart b b')
  have h5 : 0 ≤ ∑ p, both b b' p ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h6 : 0 ≤ ∑ p, apart b b' p ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h7 := mul_le_mul h3 h4 h6 (h5.trans h3)
  have h8 := pow_le_pow_left₀ h5 h3 2
  rw [e, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (add_sq_le.trans ?_)
  have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg M)
  change _ ≤ 2 * (m : ℝ) ^ 2 * root4 (both b b') * (2 * (m : ℝ) ^ 2 * root4 (apart b b')) at h7
  change _ ≤ M ^ 2 * (2 * (m : ℝ) ^ 2 * root4 (both b b')) ^ 2 at h9
  calc 2 * ((2 * ∑ p, both b b' p * apart b b' p) ^ 2 + (4 * M * ∑ p, both b b' p ^ 2) ^ 2)
      = 8 * (∑ p, both b b' p * apart b b' p) ^ 2 +
          32 * (M ^ 2 * (∑ p, both b b' p ^ 2) ^ 2) := by ring
    _ ≤ 8 * (2 * (m : ℝ) ^ 2 * root4 (both b b') * (2 * (m : ℝ) ^ 2 * root4 (apart b b'))) +
          32 * (M ^ 2 * (2 * (m : ℝ) ^ 2 * root4 (both b b')) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (h2.trans h7) (by norm_num))
          (mul_le_mul_of_nonneg_left h9 (by norm_num))
    _ = _ := by ring

theorem sq_value_le (hb' : Flat b' ρ' R' l' κ) :
    (l' * (m : ℝ) ^ 4) ^ 2 ≤ (m : ℝ) ^ 4 * (16 * root4 (both b b') ^ 2) := by
  have h1 := hb'.value
  rw [card_box] at h1
  have h2 : ∑ p : Bx m × Fin 4, ‖b' p‖ ^ 2 / ρ' p.1 ≤ 2 * ∑ p, both b b' p ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    have k1 := inv_le_two' (hb'.low p.1)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul k1.2 (pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_left (norm_nonneg _)) 2) (sq_nonneg _) zero_le_two
  have h3 : 0 ≤ ∑ p : Bx m × Fin 4, ‖b' p‖ ^ 2 / ρ' p.1 :=
    sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (by linarith [hb'.low p.1])
  have h4 := h2.trans (mul_le_mul_of_nonneg_left (sum_sq_le_root (both b b')) zero_le_two)
  rw [h1]
  refine (pow_le_pow_left₀ h3 h4 2).trans (le_of_eq ?_)
  unfold root4
  ring

theorem dive_sub (z : Bx m) : dive one (b - b') z = dive one b z - dive one b' z := by
  unfold dive
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have e : pull one (b - b') i z = pull one b i z - pull one b' i z := by
    unfold pull
    by_cases h : (z i).val = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, sub_self]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Pi.sub_apply, mul_sub]
  rw [e, Pi.sub_apply]
  abel

theorem curl_sub (i j : Fin 4) (z : Bx m) :
    curl one (b - b') i j z = curl one b i j z - curl one b' i j z := by
  unfold curl dif
  simp only [Pi.sub_apply, mul_sub]
  abel

theorem sum_dive_sub_le [NeZero m] (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) : ∑ z, ‖dive one (b - b') z‖ ^ 2 ≤
      576 * (root4 (apart b b') * root4 (both b b')) +
        2368 * (M ^ 2 * root4 (both b b') ^ 2) := by
  have hm : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (NeZero.pos m)) 4
  obtain ⟨A, hA⟩ : ∃ A, A = root4 (apart b b') * root4 (both b b') := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = M ^ 2 * root4 (both b b') ^ 2 := ⟨_, rfl⟩
  have h1 : ∀ z, ‖dive one (b - b') z‖ ^ 2 ≤
      16 * (l - l') ^ 2 + 4 * l' ^ 2 * M ^ 2 + 2 * (loss b ρ z - loss b' ρ' z) ^ 2 := by
    intro z
    have e : dive one (b - b') z =
        ((l - l') * ρ z + l' * (ρ z - ρ' z) - (loss b ρ z - loss b' ρ' z)) • (1 : ℍ) := by
      rw [dive_sub, hb.dive_eq, hb'.dive_eq, ← sub_smul]
      congr 1
      ring
    rw [e, norm_real_one, sq_abs]
    have k1 : ρ z ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (by linarith [hb.low z] : 0 ≤ ρ z) (hb.high z) 2
      linarith
    have k2 : (ρ z - ρ' z) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM z) 2
    have k3 : ((l - l') * ρ z + l' * (ρ z - ρ' z) - (loss b ρ z - loss b' ρ' z)) ^ 2 ≤
        2 * (((l - l') * ρ z + l' * (ρ z - ρ' z)) ^ 2 + (-(loss b ρ z - loss b' ρ' z)) ^ 2) := by
      rw [sub_eq_add_neg ((l - l') * ρ z + l' * (ρ z - ρ' z))]
      exact add_sq_le
    have k4 : ((l - l') * ρ z + l' * (ρ z - ρ' z)) ^ 2 ≤
        2 * (((l - l') * ρ z) ^ 2 + (l' * (ρ z - ρ' z)) ^ 2) := add_sq_le
    have k5 := mul_le_mul_of_nonneg_left k1 (sq_nonneg (l - l'))
    have k6 := mul_le_mul_of_nonneg_left k2 (sq_nonneg l')
    rw [neg_sq] at k3
    rw [mul_pow, mul_pow] at k4
    linarith
  have h2 : (m : ℝ) ^ 4 * (l - l') ^ 2 ≤ 32 * A + 128 * D := by
    have h := sq_value_sub_le hb hb' hM
    rw [← hA, ← hD] at h
    refine le_of_mul_le_mul_left ?_ hm
    refine le_trans (le_of_eq ?_) h
    ring
  have h3 : (m : ℝ) ^ 4 * l' ^ 2 ≤ 16 * root4 (both b b') ^ 2 := by
    have h := sq_value_le (b := b) hb'
    refine le_of_mul_le_mul_left ?_ hm
    refine le_trans (le_of_eq ?_) h
    ring
  have h4 := sum_loss_sub_le hb hb' hM
  rw [← hA, ← hD] at h4 ⊢
  refine (sum_le_sum fun z _ ↦ h1 z).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_box]
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg M)
  have h6 : 16 * root4 (both b b') ^ 2 * M ^ 2 = 16 * D := by
    rw [hD]
    ring
  rw [h6] at h5
  linarith

theorem turn_one (i j : Fin 4) (z : Bx m) : turn one i j z = 0 := by
  rw [turn]
  split_ifs
  · exact sub_self _
  · rfl

/-- All differences of the difference of two forms, from the plaquettes in the frames. -/
theorem steep_sub_le [NeZero m] (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ)
    (hκ : κ ≤ 1 / 8) (hM : ∀ z, |ρ z - ρ' z| ≤ M) :
    steep one (b - b') ≤ ∑ i, ∑ j, ∑ z, ‖R i j z - R' i j z‖ ^ 2 +
      4032 * (root4 (apart b b') * root4 (both b b')) +
        9280 * (M ^ 2 * root4 (both b b') ^ 2) := by
  have hw : Walled (b - b') := fun z i h ↦ by
    rw [Pi.sub_apply, hb.walled z i h, hb'.walled z i h, sub_self]
  have h1 := steep_le (a := one) unit_one hw
  have h2 : ∑ i, ∑ j, ∑ z, ‖turn one i j z‖ * ‖(b - b') (to(z, i), j)‖ *
      ‖(b - b') (to(z, j), i)‖ = 0 := by
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun z _ ↦ ?_
    rw [turn_one, norm_zero, zero_mul, zero_mul]
  have h3 := sum_dive_sub_le hb hb' hM
  have h4 := sum_quad_sub_le hb hb' hκ hM
  have h5 : ∀ i j z, ‖curl one (b - b') i j z‖ ^ 2 ≤ 2 * ‖R i j z - R' i j z‖ ^ 2 +
      4 * ‖quad b ρ i j z - quad b' ρ' i j z‖ ^ 2 +
        4 * ‖quad b ρ j i z - quad b' ρ' j i z‖ ^ 2 := by
    intro i j z
    have e : curl one (b - b') i j z = (R i j z - R' i j z) +
        ((quad b ρ i j z - quad b' ρ' i j z) - (quad b ρ j i z - quad b' ρ' j i z)) := by
      rw [curl_sub, hb.curl_eq, hb'.curl_eq]
      abel
    rw [e]
    have k1 := norm_add_le (R i j z - R' i j z)
      ((quad b ρ i j z - quad b' ρ' i j z) - (quad b ρ j i z - quad b' ρ' j i z))
    have k2 := norm_sub_le (quad b ρ i j z - quad b' ρ' i j z)
      (quad b ρ j i z - quad b' ρ' j i z)
    have k3 := pow_le_pow_left₀ (norm_nonneg _) k1 2
    have k4 := pow_le_pow_left₀ (norm_nonneg _) k2 2
    have k5 := add_sq_le (a := ‖R i j z - R' i j z‖)
      (b := ‖(quad b ρ i j z - quad b' ρ' i j z) - (quad b ρ j i z - quad b' ρ' j i z)‖)
    have k6 := add_sq_le (a := ‖quad b ρ i j z - quad b' ρ' i j z‖)
      (b := ‖quad b ρ j i z - quad b' ρ' j i z‖)
    linarith
  have h6 : ∑ i, ∑ j, ∑ z, ‖quad b ρ j i z - quad b' ρ' j i z‖ ^ 2 =
      ∑ i, ∑ j, ∑ z, ‖quad b ρ i j z - quad b' ρ' i j z‖ ^ 2 := sum_comm
  have h7 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) ↦
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) ↦
      sum_le_sum fun z (_ : z ∈ (univ : Finset (Bx m))) ↦ h5 i j z
  simp only [sum_add_distrib, ← mul_sum] at h7
  rw [h6] at h7
  rw [h2] at h1
  linarith

end Two

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 6. The squared lengths of two modes -/

section Lengths

variable {m : ℕ} {b b' : Bx m × Fin 4 → ℍ} {ρ ρ' : Bx m → ℝ}
  {R R' : Fin 4 → Fin 4 → Bx m → ℍ} {l l' κ M : ℝ}

theorem abs_re_le_norm' (x : ℍ) : |x.re| ≤ ‖x‖ := by
  rw [re_eq_inner_one]
  refine (abs_real_inner_le_norm x 1).trans (le_of_eq ?_)
  rw [norm_one, mul_one]

/-- One step of the difference of the squared lengths. -/
theorem abs_step_sub_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ) (hκ : κ ≤ 1 / 8)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) (p : Bx m × Fin 4) :
    ‖(ρ ((boxNet m).tgt p) - ρ' ((boxNet m).tgt p)) - (ρ ((boxNet m).src p) -
      ρ' ((boxNet m).src p))‖ ≤ 3 * apart b b' p + M * both b b' p := by
  obtain ⟨z, i⟩ := p
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  have h1 := hb.step_eq z i
  have h2 := hb'.step_eq z i
  have h3 := abs_gap2_le hb hb' hM (z, i)
  have h4 : |(b (z, i) - b' (z, i)).re| ≤ apart b b' (z, i) := abs_re_le_norm' _
  have h5 : both b b' (z, i) ≤ 1 / 4 := by
    have k1 := hb.size (z, i)
    have k2 := hb'.size (z, i)
    unfold both
    linarith
  have h6 : (0 : ℝ) ≤ apart b b' (z, i) := apart_nonneg _
  have h7 : (0 : ℝ) ≤ both b b' (z, i) := both_nonneg _
  have h8 := mul_le_mul_of_nonneg_right h5 h6
  have h9 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hM0 h7)
  have e : ρ (to(z, i)) - ρ' (to(z, i)) - (ρ z - ρ' z) =
      2 * (b (z, i) - b' (z, i)).re + gap2 b b' ρ ρ' (z, i) := by
    have k : gap2 b b' ρ ρ' (z, i) = ‖b (z, i)‖ ^ 2 / ρ z - ‖b' (z, i)‖ ^ 2 / ρ' z := rfl
    rw [h1, h2, k, Quaternion.re_sub]
    ring
  change ‖ρ (to(z, i)) - ρ' (to(z, i)) - (ρ z - ρ' z)‖ ≤ _
  rw [e, Real.norm_eq_abs]
  have h10 := abs_add_le (2 * (b (z, i) - b' (z, i)).re) (gap2 b b' ρ ρ' (z, i))
  rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h10
  have h11 : 4 * M * both b b' (z, i) ^ 2 = 4 * (both b b' (z, i) * (M * both b b' (z, i))) := by
    ring
  rw [h11] at h3
  linarith

theorem quads_sub_le (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ) (hκ : κ ≤ 1 / 8)
    (hM : ∀ z, |ρ z - ρ' z| ≤ M) : quads (fun z ↦ ρ z - ρ' z) ≤
      (26 * root4 (apart b b') + 3 * (M ^ 2 * root4 (both b b'))) ^ 2 := by
  have h1 : ∀ p : Bx m × Fin 4, ‖(ρ ((boxNet m).tgt p) - ρ' ((boxNet m).tgt p)) -
      (ρ ((boxNet m).src p) - ρ' ((boxNet m).src p))‖ ^ 4 ≤
        648 * apart b b' p ^ 4 + 8 * M ^ 4 * both b b' p ^ 4 := fun p ↦ by
    have k1 := pow_le_pow_left₀ (norm_nonneg _) (abs_step_sub_le hb hb' hκ hM p) 4
    have k2 := add_sq_le (a := 3 * apart b b' p) (b := M * both b b' p)
    have k3 := add_sq_le (a := (3 * apart b b' p) ^ 2) (b := (M * both b b' p) ^ 2)
    have k4 := pow_le_pow_left₀ (sq_nonneg _) k2 2
    refine k1.trans ?_
    calc (3 * apart b b' p + M * both b b' p) ^ 4
        = ((3 * apart b b' p + M * both b b' p) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((3 * apart b b' p) ^ 2 + (M * both b b' p) ^ 2)) ^ 2 := k4
      _ = 4 * ((3 * apart b b' p) ^ 2 + (M * both b b' p) ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (((3 * apart b b' p) ^ 2) ^ 2 + ((M * both b b' p) ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left k3 (by norm_num)
      _ = 648 * apart b b' p ^ 4 + 8 * M ^ 4 * both b b' p ^ 4 := by ring
  have h2 : quads (fun z ↦ ρ z - ρ' z) ≤
      648 * root4 (apart b b') ^ 2 + 8 * M ^ 4 * root4 (both b b') ^ 2 := by
    refine (sum_le_sum fun p _ ↦ h1 p).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, root4_sq, root4_sq]
  have h3 := root4_nonneg (apart b b')
  have h4 : 0 ≤ M ^ 2 * root4 (both b b') := mul_nonneg (sq_nonneg _) (root4_nonneg _)
  refine h2.trans ?_
  have h5 := mul_nonneg h3 h4
  have h6 := sq_nonneg (root4 (apart b b'))
  have h7 := sq_nonneg (M ^ 2 * root4 (both b b'))
  calc 648 * root4 (apart b b') ^ 2 + 8 * M ^ 4 * root4 (both b b') ^ 2
      = 648 * root4 (apart b b') ^ 2 + 8 * (M ^ 2 * root4 (both b b')) ^ 2 := by ring
    _ ≤ 676 * root4 (apart b b') ^ 2 + 156 * (root4 (apart b b') * (M ^ 2 * root4 (both b b'))) +
          9 * (M ^ 2 * root4 (both b b')) ^ 2 := by linarith
    _ = (26 * root4 (apart b b') + 3 * (M ^ 2 * root4 (both b b'))) ^ 2 := by ring

theorem mean_sub_eq_zero (hb : Flat b ρ R l κ) (hb' : Flat b' ρ' R' l' κ) :
    mean (fun z ↦ ρ z - ρ' z) = 0 := by
  rw [mean, sum_sub_distrib, hb.mass, hb'.mass, sub_self, smul_zero]

/-- **THE SQUARED LENGTHS OF TWO MODES** differ by at most `144 k` times the root of what the
    gradients differ by. -/
theorem abs_len_sub_le [NeZero m] {k : ℕ} (hm : m = 2 ^ k) (hb : Flat b ρ R l κ)
    (hb' : Flat b' ρ' R' l' κ) (hκ : κ ≤ 1 / 8) (hk : 96 * (k * κ) ≤ 1) (z : Bx m) :
    |ρ z - ρ' z| ≤ 144 * k * √(root4 (apart b b')) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hb.size (z, 0))
  obtain ⟨z₀, -, hz₀⟩ := exists_max_image univ (fun z ↦ |ρ z - ρ' z|) ⟨z, mem_univ z⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = |ρ z₀ - ρ' z₀| := ⟨_, rfl⟩
  have hM : ∀ z, |ρ z - ρ' z| ≤ M := fun z ↦ by
    rw [hMdef]
    exact hz₀ z (mem_univ z)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  obtain ⟨s, hs⟩ : ∃ s, s = √(root4 (apart b b')) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs2 : root4 (apart b b') = s ^ 2 := by
    rw [hs, Real.sq_sqrt (root4_nonneg _)]
  have h1 := norm_sub_mean_le k hm (fun z ↦ ρ z - ρ' z) z₀
  rw [mean_sub_eq_zero hb hb', sub_zero, Real.norm_eq_abs, ← hMdef] at h1
  have h2 : √(quads fun z ↦ ρ z - ρ' z) ≤
      26 * root4 (apart b b') + 3 * (M ^ 2 * root4 (both b b')) := by
    refine Real.sqrt_le_iff.mpr ⟨?_, quads_sub_le hb hb' hκ hM⟩
    exact add_nonneg (mul_nonneg (by norm_num) (root4_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (root4_nonneg _)))
  have h3 := root4_both_le hb hb'
  have h4 : √(√(quads fun z ↦ ρ z - ρ' z)) ≤ 6 * s + 4 * (M * κ) := by
    have h0 : 0 ≤ M * κ := mul_nonneg hM0 hκ0
    refine Real.sqrt_le_iff.mpr ⟨by linarith, h2.trans ?_⟩
    have k1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
    have k2 := mul_nonneg hs0 h0
    have k3 := sq_nonneg s
    have k4 := sq_nonneg (M * κ)
    rw [hs2]
    calc 26 * s ^ 2 + 3 * (M ^ 2 * root4 (both b b')) ≤ 26 * s ^ 2 + 3 * (M ^ 2 * (4 * κ ^ 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left k1 (by norm_num))
      _ = 26 * s ^ 2 + 12 * (M * κ) ^ 2 := by ring
      _ ≤ 36 * s ^ 2 + 48 * (s * (M * κ)) + 16 * (M * κ) ^ 2 := by linarith
      _ = (6 * s + 4 * (M * κ)) ^ 2 := by ring
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 12 * k)
  have h6 := mul_le_mul_of_nonneg_right hk hM0
  rw [← hs]
  have h7 : 12 * (k : ℝ) * (6 * s + 4 * (M * κ)) = 72 * k * s + 48 * (k * κ) * M := by ring
  rw [h7] at h5
  have h8 := hM z
  linarith

/-- **TWO MODES ON ONE CUBE.** All differences of the difference of the two gradients, each read in
    the frame of its mode, are paid by the difference of the plaquettes read in the frames. The
    side enters the condition by its logarithm only and the bound not at all. -/
theorem steep_le_of_flat [NeZero m] {k : ℕ} (hm : m = 2 ^ k) (hb : Flat b ρ R l κ)
    (hb' : Flat b' ρ' R' l' κ) (hκ : 100000 * ((k + 1) * κ) ≤ 1) :
    steep one (b - b') ≤ 2 * ∑ i, ∑ j, ∑ z, ‖R i j z - R' i j z‖ ^ 2 := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hb.size (fun _ ↦ 0, 0))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkκ : 0 ≤ (k : ℝ) * κ := mul_nonneg hk0 hκ0
  have a1 : κ ≤ 1 / 100000 := by linarith
  have a2 : (k : ℝ) * κ ≤ 1 / 100000 := by linarith
  have b1 : κ ^ 2 ≤ 1 / 10000000000 :=
    (pow_le_pow_left₀ hκ0 a1 2).trans (by norm_num)
  have b2 : ((k : ℝ) * κ) ^ 2 ≤ 1 / 10000000000 :=
    (pow_le_pow_left₀ hkκ a2 2).trans (by norm_num)
  have hM := abs_len_sub_le hm hb hb' (by linarith) (by linarith)
  have h1 := steep_sub_le hb hb' (by linarith) hM
  have hw : Walled (b - b') := fun z i h ↦ by
    rw [Pi.sub_apply, hb.walled z i h, hb'.walled z i h, sub_self]
  have h2 : root4 (apart b b') ≤ 2336 * steep one (b - b') := sqrt_sum_four_form_le unit_one hw
  have h3 := root4_both_le hb hb'
  have s0 := steep_nonneg (a := one) (X := b - b')
  obtain ⟨s, hs⟩ : ∃ s, s = steep one (b - b') := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = root4 (apart b b') := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = root4 (both b b') := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact root4_nonneg _
  have B0 : 0 ≤ B := by
    rw [hB]
    exact root4_nonneg _
  rw [← hs] at h1 h2 s0 ⊢
  rw [← hS] at h1 h2
  rw [← hB] at h1 h3
  have h4 : S * B ≤ 2336 * s * (4 * (1 / 10000000000)) :=
    mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_left b1 (by norm_num))) B0 (by linarith)
  have h5 : (144 * (k : ℝ) * √S) ^ 2 * B ^ 2 ≤
      331776 * (2336 * s) * (1 / 10000000000 * (1 / 10000000000)) := by
    have k1 : B ^ 2 ≤ (4 * κ ^ 2) ^ 2 := pow_le_pow_left₀ B0 h3 2
    have k2 : (144 * (k : ℝ) * √S) ^ 2 = 20736 * (k : ℝ) ^ 2 * S := by
      rw [mul_pow, mul_pow, Real.sq_sqrt S0]
      ring
    have k3 : ((k : ℝ) * κ) ^ 2 * κ ^ 2 ≤ 1 / 10000000000 * (1 / 10000000000) :=
      mul_le_mul b2 b1 (sq_nonneg _) (by norm_num)
    rw [k2]
    calc 20736 * (k : ℝ) ^ 2 * S * B ^ 2 ≤ 20736 * (k : ℝ) ^ 2 * S * (4 * κ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = 331776 * S * (((k : ℝ) * κ) ^ 2 * κ ^ 2) := by ring
      _ ≤ 331776 * (2336 * s) * (1 / 10000000000 * (1 / 10000000000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) k3 (by positivity)
            (by linarith)
  linarith

/-- The fourth powers of the difference of the two gradients. -/
theorem root4_apart_le [NeZero m] {k : ℕ} (hm : m = 2 ^ k) (hb : Flat b ρ R l κ)
    (hb' : Flat b' ρ' R' l' κ) (hκ : 100000 * ((k + 1) * κ) ≤ 1) :
    root4 (apart b b') ≤ 4672 * ∑ i, ∑ j, ∑ z, ‖R i j z - R' i j z‖ ^ 2 := by
  have hw : Walled (b - b') := fun z i h ↦ by
    rw [Pi.sub_apply, hb.walled z i h, hb'.walled z i h, sub_self]
  have h2 : root4 (apart b b') ≤ 2336 * steep one (b - b') := sqrt_sum_four_form_le unit_one hw
  have h1 := steep_le_of_flat hm hb hb' hκ
  linarith

/-- **The squared lengths of two modes in the mean**: no logarithm enters. -/
theorem sum_sq_len_sub_le [NeZero m] {k : ℕ} (hm : m = 2 ^ k) (hb : Flat b ρ R l κ)
    (hb' : Flat b' ρ' R' l' κ) (hκ : 100000 * ((k + 1) * κ) ≤ 1) :
    ∑ z, (ρ z - ρ' z) ^ 2 ≤ 145 * (m : ℝ) ^ 4 * root4 (apart b b') := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hb.size (fun _ ↦ 0, 0))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkκ : 0 ≤ (k : ℝ) * κ := mul_nonneg hk0 hκ0
  have a1 : κ ≤ 1 / 100000 := by linarith
  have a2 : (k : ℝ) * κ ≤ 1 / 100000 := by linarith
  have b2 : ((k : ℝ) * κ) ^ 2 ≤ 1 / 10000000000 :=
    (pow_le_pow_left₀ hkκ a2 2).trans (by norm_num)
  have hM := abs_len_sub_le hm hb hb' (by linarith) (by linarith)
  have h3 := root4_both_le hb hb'
  obtain ⟨M, hMdef⟩ : ∃ M, M = 144 * (k : ℝ) * √(root4 (apart b b')) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  have S0 := root4_nonneg (apart b b')
  have h1 := sum_sq_sub_mean_le (fun _ ↦ 0) (fun z ↦ ρ z - ρ' z)
  rw [mean_sub_eq_zero hb hb'] at h1
  have h2 : duals (fun z ↦ ρ z - ρ' z) ≤ 18 * ∑ p, apart b b' p ^ 2 +
      2 * M ^ 2 * ∑ p, both b b' p ^ 2 := by
    have k1 : ∀ p : Bx m × Fin 4, ‖(ρ ((boxNet m).tgt p) - ρ' ((boxNet m).tgt p)) -
        (ρ ((boxNet m).src p) - ρ' ((boxNet m).src p))‖ ^ 2 ≤
          18 * apart b b' p ^ 2 + 2 * M ^ 2 * both b b' p ^ 2 := fun p ↦ by
      refine (pow_le_pow_left₀ (norm_nonneg _)
        (abs_step_sub_le hb hb' (by linarith) hM p) 2).trans
        ((add_sq_le (a := 3 * apart b b' p) (b := M * both b b' p)).trans (le_of_eq ?_))
      ring
    refine (sum_le_sum fun p _ ↦ k1 p).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h4 := sum_sq_le_root (apart b b')
  have h5 := mul_le_mul_of_nonneg_left (sum_sq_le_root (both b b'))
    (by positivity : 0 ≤ 2 * M ^ 2)
  have h6 : M ^ 2 * root4 (both b b') ≤ 1 / 100000 * root4 (apart b b') := by
    have k2 : M ^ 2 = 20736 * (k : ℝ) ^ 2 * root4 (apart b b') := by
      rw [hMdef, mul_pow, mul_pow, Real.sq_sqrt S0]
      ring
    calc M ^ 2 * root4 (both b b') ≤ M ^ 2 * (4 * κ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 82944 * ((k : ℝ) * κ) ^ 2 * root4 (apart b b') := by
          rw [k2]
          ring
      _ ≤ 82944 * (1 / 10000000000) * root4 (apart b b') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 (by norm_num)) S0
      _ ≤ 1 / 100000 * root4 (apart b b') :=
          mul_le_mul_of_nonneg_right (by norm_num) S0
  change ∑ p, apart b b' p ^ 2 ≤ 2 * (m : ℝ) ^ 2 * root4 (apart b b') at h4
  change 2 * M ^ 2 * ∑ p, both b b' p ^ 2 ≤
    2 * M ^ 2 * (2 * (m : ℝ) ^ 2 * root4 (both b b')) at h5
  have hm2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 hm2
  have h8 : duals (fun z ↦ ρ z - ρ' z) ≤ (m : ℝ) ^ 2 * (145 / 4 * root4 (apart b b')) := by
    have k1 := mul_nonneg hm2 S0
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * (m : ℝ) ^ 2)
  have e : ∑ z, (ρ z - ρ' z) ^ 2 = ∑ z, ‖ρ z - ρ' z - 0‖ ^ 2 :=
    sum_congr rfl fun z _ ↦ by rw [sub_zero, Real.norm_eq_abs, sq_abs]
  rw [e]
  refine (h1.trans h9).trans (le_of_eq ?_)
  ring

end Lengths

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 7. The gradient of a lowest mode in the frame of the mode -/

section Frame

variable {m : ℕ} {a : Bx m × Fin 4 → ℍ} {φ : Bx m → ℍ} {κ : ℝ}

/-- The squared length of a function. -/
def len (φ : Bx m → ℍ) (z : Bx m) : ℝ := ‖φ z‖ ^ 2

/-- The gradient of a function, read in the frame that the function gives. -/
def inFrame (a : Bx m × Fin 4 → ℍ) (φ : Bx m → ℍ) (p : Bx m × Fin 4) : ℍ :=
  star (φ p.1) * grad a φ p

/-- A plaquette, read in the frame that a function gives. -/
def seen (a : Bx m × Fin 4 → ℍ) (φ : Bx m → ℍ) (i j : Fin 4) (z : Bx m) : ℍ :=
  star (φ z) * (turn a i j z * φ (to(to(z, i), j)))

theorem inFrame_apply (z : Bx m) (i : Fin 4) :
    inFrame a φ (z, i) = star (φ z) * grad a φ (z, i) := rfl

theorem norm_inFrame (p : Bx m × Fin 4) : ‖inFrame a φ p‖ = ‖φ p.1‖ * ‖grad a φ p‖ := by
  rw [inFrame, norm_mul, norm_star]

theorem sq_inFrame_div {p : Bx m × Fin 4} (hz : φ p.1 ≠ 0) :
    ‖inFrame a φ p‖ ^ 2 / len φ p.1 = ‖grad a φ p‖ ^ 2 := by
  rw [norm_inFrame, mul_pow, len]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

theorem carried (z : Bx m) (i : Fin 4) :
    a (z, i) * φ (to(z, i)) = φ z + grad a φ (z, i) := by
  rw [grad_apply]
  abel

theorem star_next (ha : ∀ p, ‖a p‖ = 1) (z : Bx m) (i : Fin 4) :
    star (φ (to(z, i))) = star (φ z + grad a φ (z, i)) * a (z, i) := by
  rw [← carried (a := a) (φ := φ) z i, star_mul, mul_assoc, star_mul_self', ha, one_pow, one_smul,
    mul_one]

theorem quad_inFrame (hφ : ∀ z, φ z ≠ 0) (i j : Fin 4) (z : Bx m) :
    quad (inFrame a φ) (len φ) i j z =
      star (grad a φ (z, i)) * (a (z, i) * grad a φ (to(z, i), j)) := by
  have e1 : star (inFrame a φ (z, i)) + (‖inFrame a φ (z, i)‖ ^ 2 / len φ z) • (1 : ℍ) =
      star (grad a φ (z, i)) * (a (z, i) * φ (to(z, i))) := by
    have k : ‖inFrame a φ (z, i)‖ ^ 2 / len φ z = ‖grad a φ (z, i)‖ ^ 2 :=
      sq_inFrame_div (p := (z, i)) (hφ z)
    rw [k, ← star_mul_self', carried (a := a) (φ := φ) z i, inFrame_apply, star_mul, star_star,
      mul_add]
  have e2 : φ (to(z, i)) * star (φ (to(z, i))) = (‖φ (to(z, i))‖ ^ 2) • (1 : ℍ) :=
    mul_star_self' _
  have hn : ‖φ (to(z, i))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hφ _))
  rw [quad, e1, inFrame_apply, len]
  calc (‖φ (to(z, i))‖ ^ 2)⁻¹ • (star (grad a φ (z, i)) * (a (z, i) * φ (to(z, i))) *
        (star (φ (to(z, i))) * grad a φ (to(z, i), j)))
      = (‖φ (to(z, i))‖ ^ 2)⁻¹ • (star (grad a φ (z, i)) * (a (z, i) *
          ((φ (to(z, i)) * star (φ (to(z, i)))) * grad a φ (to(z, i), j)))) := by
        simp only [mul_assoc]
    _ = star (grad a φ (z, i)) * (a (z, i) * grad a φ (to(z, i), j)) := by
        rw [e2, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, smul_smul,
          inv_mul_cancel₀ hn, one_smul]

/-- **The curl of the gradient in the frame**: the plaquette in the frame and the products. -/
theorem curl_inFrame (ha : ∀ p, ‖a p‖ = 1) (hw : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1)
    (hφ : ∀ z, φ z ≠ 0) (i j : Fin 4) (z : Bx m) :
    curl one (inFrame a φ) i j z = seen a φ i j z +
      (quad (inFrame a φ) (len φ) i j z - quad (inFrame a φ) (len φ) j i z) := by
  have h1 : ∀ i j, inFrame a φ (to(z, i), j) = star (φ z) * (a (z, i) * grad a φ (to(z, i), j)) +
      star (grad a φ (z, i)) * (a (z, i) * grad a φ (to(z, i), j)) := fun i j ↦ by
    rw [inFrame_apply, star_next ha, star_add, add_mul, add_mul, mul_assoc, mul_assoc]
  have h2 := curl_grad (φ := φ) hw i j z
  have h3 : seen a φ i j z = star (φ z) * curl a (grad a φ) i j z := by rw [h2, seen]
  rw [h3, quad_inFrame hφ, quad_inFrame hφ]
  simp only [curl, dif, one, one_mul]
  rw [h1 i j, h1 j i, inFrame_apply, inFrame_apply]
  noncomm_ring

theorem tgt_back {z : Bx m} {i : Fin 4} (h : ¬(z i).val = 0) : to(back i z, i) = z := by
  have e : sc (pd (z i)) = z i := by
    have h1 := (z i).isLt
    refine Fin.ext ?_
    rw [sc_val, pd_val]
    split_ifs <;> omega
  rw [tgt_eq, back, Function.update_idem, Function.update_self, e, Function.update_eq_self]

/-- **The divergence of the gradient in the frame** is real: the eigenvalue times the squared
    length, less the squares on the incoming links. -/
theorem dive_inFrame (hw : ∀ z i, ¬(z i).val + 1 < m → a (z, i) = 1)
    (hφ : ∀ z, φ z ≠ 0) (h : IsLow (boxNet m) a φ) (z : Bx m) :
    dive one (inFrame a φ) z =
      (en (boxNet m) a φ / sz φ * len φ z - loss (inFrame a φ) (len φ) z) • (1 : ℍ) := by
  have h1 : ∀ i, pull one (inFrame a φ) i z = star (φ z) * pull a (grad a φ) i z -
      (if (z i).val = 0 then 0 else ‖inFrame a φ (back i z, i)‖ ^ 2 / len φ (back i z)) •
        (1 : ℍ) := by
    intro i
    by_cases h0 : (z i).val = 0
    · rw [pull, pull, ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, mul_zero, zero_smul,
        sub_zero]
    · have k1 : ‖inFrame a φ (back i z, i)‖ ^ 2 / len φ (back i z) =
          ‖grad a φ (back i z, i)‖ ^ 2 := sq_inFrame_div (p := (back i z, i)) (hφ _)
      have k2 : star (φ (back i z)) =
          star (φ z) * star (a (back i z, i)) - star (grad a φ (back i z, i)) := by
        rw [← star_mul, ← star_sub, grad_apply, tgt_back h0, sub_sub_cancel]
      have k3 : (one (back i z, i) : ℍ) = 1 := rfl
      rw [pull, pull, ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, k1, k3, star_one,
        one_mul, inFrame_apply, k2, sub_mul, mul_assoc, star_mul_self']
  have h2 : dive one (inFrame a φ) z =
      star (φ z) * dive a (grad a φ) z - loss (inFrame a φ) (len φ) z • (1 : ℍ) := by
    unfold dive loss
    rw [mul_sum, sum_smul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h1 i, inFrame_apply z i, mul_sub]
    abel
  rw [h2, dive_grad hw h, mul_smul_comm, star_mul_self', smul_smul, ← sub_smul, len]

theorem len_next (ha : ∀ p, ‖a p‖ = 1) (hφ : ∀ z, φ z ≠ 0) (z : Bx m) (i : Fin 4) :
    len φ (to(z, i)) = len φ z + 2 * (inFrame a φ (z, i)).re +
      ‖inFrame a φ (z, i)‖ ^ 2 / len φ z := by
  have k1 : ‖inFrame a φ (z, i)‖ ^ 2 / len φ z = ‖grad a φ (z, i)‖ ^ 2 :=
    sq_inFrame_div (p := (z, i)) (hφ z)
  have k2 : ‖φ (to(z, i))‖ = ‖φ z + grad a φ (z, i)‖ := by
    rw [← carried (a := a) (φ := φ) z i, norm_mul, ha, one_mul]
  rw [k1, inFrame_apply, ← inner_eq_re', len, len, k2, norm_add_sq_real]

/-- **THE GRADIENT OF A LOWEST MODE IN ITS FRAME.** -/
theorem Mode.flat [NeZero m] (h : Mode a φ κ) (hκ0 : 0 ≤ κ) (hκ : 18688 * κ ≤ 1) {k : ℕ}
    (hk : m = 2 ^ k) (hs : 29600 * k * κ ≤ 1) :
    Flat (inFrame a φ) (len φ) (seen a φ) (en (boxNet m) a φ / sz φ) (174 * κ) := by
  have hl := h.len_near_one hκ0 hκ hk hs
  have hφ : ∀ z, φ z ≠ 0 := fun z hz ↦ by
    have := (hl z).1
    rw [hz, norm_zero] at this
    norm_num at this
  have hne : Nonempty (Bx m) := ⟨fun _ ↦ 0⟩
  have hp := h.low.sz_pos
  have hsum : ∑ p : Bx m × Fin 4, ‖inFrame a φ p‖ ^ 2 / len φ p.1 = en (boxNet m) a φ :=
    sum_congr rfl fun p _ ↦ sq_inFrame_div (hφ p.1)
  have hle : ∀ p, ‖inFrame a φ p‖ ≤ 9 / 8 * ‖grad a φ p‖ := fun p ↦ by
    rw [norm_inFrame]
    exact mul_le_mul_of_nonneg_right (hl p.1).2 (norm_nonneg _)
  refine ⟨fun z i hz ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, len_next h.unit hφ,
    curl_inFrame h.unit h.wall hφ, dive_inFrame h.wall hφ h.low, h.low.1, ?_, ?_, fun p ↦ ?_⟩
  · rw [inFrame_apply, walled_grad h.wall z i hz, mul_zero]
  · have k1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) (hl z).1 2
    unfold len
    linarith
  · have k1 := pow_le_pow_left₀ (norm_nonneg _) (hl z).2 2
    unfold len
    linarith
  · rw [hsum, ← h.low.1]
    exact div_mul_cancel₀ _ hp.ne'
  · have k1 : ∑ p, ‖inFrame a φ p‖ ^ 4 ≤ (81 / 64) ^ 2 * ∑ p, ‖grad a φ p‖ ^ 4 := by
      rw [mul_sum]
      refine sum_le_sum fun p _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (hle p) 4).trans
        (le_of_eq ?_)
      ring
    have k2 := h.four_le hκ0 hκ
    refine (Real.sqrt_le_sqrt k1).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have k3 := sq_nonneg κ
    calc 81 / 64 * √(∑ p, ‖grad a φ p‖ ^ 4) ≤ 81 / 64 * (23360 * κ ^ 2) :=
          mul_le_mul_of_nonneg_left k2 (by norm_num)
      _ ≤ (174 * κ) ^ 2 := by linarith
  · have k1 := h.grad_le hκ0 hκ p
    have k2 := hle p
    linarith

end Frame

end

end Aperanton.DifferenceOfTwoLowestCovariantModesOfACube4D
