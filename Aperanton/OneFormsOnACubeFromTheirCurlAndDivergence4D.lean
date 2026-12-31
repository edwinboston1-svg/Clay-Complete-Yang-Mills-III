/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LeastFieldOfAFramedStepOfAnySide4D
import Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D

/-!
# One-forms on a cube with free walls from their curl and their divergence

Namespace `Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D`.

## What it binds

`Bx m` is the cube with `m` sites a side in four dimensions and `boxNet m` its graph, `a` a field of
unit quaternions on the edges and `X` a one-form: a quaternion on every edge, zero at the upper
faces (`Walled`). `curl a X` is the covariant curl of `X`, `dive a X` its covariant divergence at
every site, the faces included, `turn a` the difference of the products of `a` along the two ways
round a plaquette, and `steep a X` the sum of the squares of all covariant differences of `X`. For a
function `f` on the sites `mean f` is its mean, `duals f` and `quads f` are the sums of the second
and of the fourth powers of its differences.

## What it holds

1. THE IDENTITY (`steep_le`), for every field and every form:

       steep a X ≤ (1/2) ∑ ‖curl a X‖² + ∑ ‖dive a X‖² + ∑ ‖turn a‖ ‖X‖ ‖X‖ .

2. ALL DIFFERENCES FROM CURL AND DIVERGENCE (`steep_le_curl_dive`): if the squares of the plaquettes
   add up to at most `τ²` and `18688 τ ≤ 1`, then

       steep a X ≤ ∑ ‖curl a X‖² + 2 ∑ ‖dive a X‖² .

   No power of the side `m` enters, neither the condition nor the bound.
3. THE SIZE OF THE FORM (`sum_sq_form_le`, `sqrt_sum_four_form_le`): `∑ ‖X‖² ≤ m² steep a X` and
   `√(∑ ‖X‖⁴) ≤ 2336 steep a X`.
4. FUNCTIONS ON THE CUBE (`sum_sq_sub_mean_le`, `sqrt_sum_four_sub_mean_le`, `norm_sub_mean_le`): `∑
   ‖f - mean f‖² ≤ 4 m² duals f`, `√(∑ ‖f - mean f‖⁴) ≤ 2432 duals f`, and for `m = 2 ^ k` every
   value is within `12 k` times the fourth root of `quads f` of the mean.

## From which hypotheses, and what supplies each

Unit quaternions on the edges, a form that is zero at the upper faces, and for item 2 small
plaquettes in the square sum. The gradient of a lowest covariant mode is such a form;
`DifferenceOfTwoLowestCovariantModesOfACube4D` uses the bounds for it and for the difference of two
gradients.

## The names that this module holds

`tgt_self`; `tgt_ne`; `tgt_val`; `tgt_comm`; `back_tgt`; `back_first`; `sum_ahead_le`;
`sum_sq_back`; `Walled`; `pull`; `dive`; `dif`; `curl`; `turn`; `slo`; `steep`; `steep_nonneg`;
`pull_tgt`; `sum_pull`; `sum_dive`; `inner_quad`; `cross_le`; `steep_le`; `fold_next`; `foldS_next`;
`upper`; `foldS_upper`; `norm_pow_four`; `sum_four_over_le`; `sqrt_sum_four_le`; `col`;
`col_nonneg`; `sum_col`; `sum_norm_steps_le`; `sum_sq_comp_le`; `four_comp_le`; `sqrt_mul_le_half`;
`turn_triple_le`; `steep_le_curl_dive`; `sum_sq_form_le`; `sum_sq_le_sq_sum`;
`sqrt_sum_four_form_le`; `sum_comp_le`; `mean`; `card_box_pos`; `mean_sub_eq`;
`norm_mean_sub_sq_le`; `quads`; `quads_nonneg`; `duals`; `duals_nonneg`; `duals_le`;
`sum_sq_sub_mean_le`; `half`; `half_injective`; `half_tgt`; `quads_half_le`;
`norm_mean_half_sub_le`; `norm_sub_mean_le`; `norm_sub_le_quads`; `sqrt_sum_four_sub_mean_le`.

## The domain of the statement

Cubes of any side in four dimensions, every field of unit quaternions on the edges; the side `2 ^ k`
for the largest value.

## The proof

The pairing of the two mixed differences of two components is, after a summation by parts along both
directions, the pairing of their backward differences, up to a commutator that is a plaquette.
Nothing stays at the faces, because the form is zero at the upper ones and the divergence is read at
every site. The inequality of the fourth powers comes from the one on the torus of twice the side by
reflection, and it absorbs the term with the plaquette. A value of a function is compared with the
means over cubes of half the side, `k` times.

## The constants at the values the hypotheses force

AGAINST THE QUANTITY IT STANDS BESIDE: a form that varies over the whole cube only has `steep` of
the size `m^(-2) ∑ ‖X‖²`, so item 3 has the right power of `m`. A power of the logarithm is needed
in item 4: the function `log (1 + |z|)` has `quads` of the size of `k` and differences of the size
of `k`.

## The row

`FourthPowerSobolevInequalityOnAFourDimensionalTorus4D` has the inequality of the fourth powers for
functions on a torus. Here it is carried to a cube with free walls, to one-forms, and to a field
that is not trivial.

## The controls

`X = 0`: both sides are zero. The forged claim leaves the divergence out of item 2: for the field of
units the gradient of a function that is not constant has no curl, and its differences are not all
zero. It is refused.

## The field it works towards

Clause (K_L), item 1, of section 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`, the
uniqueness of the least field of a framed step and the growth of the functional round it: the frames
of two fields on one cube are compared by these bounds, for the second hypothesis of the end theorem
of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D (sum_next)

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 1. Steps on a cube with free walls -/

section Steps

variable {m : ℕ}

theorem tgt_self (z : Bx m) (i : Fin 4) : to(z, i) i = sc (z i) := by
  rw [tgt_eq, Function.update_self]

theorem tgt_ne {z : Bx m} {i j : Fin 4} (h : j ≠ i) : to(z, i) j = z j := by
  rw [tgt_eq, Function.update_of_ne h]

theorem tgt_val {z : Bx m} {i : Fin 4} (h : (z i).val + 1 < m) :
    (to(z, i) i).val = (z i).val + 1 := by
  rw [tgt_self, sc_val, ite_eq_left h]

theorem tgt_comm {i j : Fin 4} (h : i ≠ j) (z : Bx m) : to(to(z, j), i) = to(to(z, i), j) := by
  funext l
  by_cases h1 : l = i
  · subst h1
    rw [tgt_self, tgt_ne h, tgt_ne h, tgt_self]
  · by_cases h2 : l = j
    · subst h2
      rw [tgt_ne h1, tgt_self, tgt_self, tgt_ne h1]
    · rw [tgt_ne h1, tgt_ne h2, tgt_ne h2, tgt_ne h1]

theorem back_tgt {z : Bx m} {i : Fin 4} (h : (z i).val + 1 < m) : back i (to(z, i)) = z := by
  have e : pd (sc (z i)) = z i := by
    have h1 := pd_val (sc (z i))
    have h2 := sc_val (z i)
    rw [ite_eq_left h] at h2
    exact Fin.ext (by omega)
  rw [back, tgt_eq, Function.update_idem, Function.update_self, e, Function.update_eq_self]

theorem back_first {z : Bx m} {i : Fin 4} (h : (z i).val = 0) : back i z = z := by
  have e : pd (z i) = z i := by
    have h1 := pd_val (z i)
    exact Fin.ext (by omega)
  rw [back, e, Function.update_eq_self]

/-- A sum over the links along an axis, read at their far ends, is at most the sum over all
    sites. -/
theorem sum_ahead_le (i : Fin 4) {F : Bx m → ℝ} (hF : ∀ z, 0 ≤ F z) :
    ∑ z : Bx m, (if (z i).val + 1 < m then F (to(z, i)) else 0) ≤ ∑ z, F z := by
  have h0 : ∀ z : Bx m, (z i).val = 0 → (if (z i).val = 0 then 0 else F z) = 0 :=
    fun z hz ↦ ite_eq_left hz
  have h1 := sum_next i (fun z ↦ if (z i).val = 0 then 0 else F z) h0
  have h2 : ∑ z : Bx m, (if (z i).val + 1 < m then F (to(z, i)) else 0) =
      ∑ z : Bx m, if (z i).val = 0 then 0 else F z := by
    rw [h1]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases h3 : (z i).val + 1 < m
    · have h4 : ¬(to(z, i) i).val = 0 := by
        rw [tgt_val h3]
        exact Nat.succ_ne_zero _
      rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right h4]
    · rw [ite_eq_right h3, ite_eq_right h3]
  rw [h2]
  refine sum_le_sum fun z _ ↦ ?_
  split_ifs
  · exact hF z
  · exact le_rfl

/-- The steps backwards and the steps forwards of a function have the same squares. -/
theorem sum_sq_back (h : Bx m → ℝ) (i : Fin 4) :
    ∑ z, (h (back i z) - h z) ^ 2 = ∑ z, (h (to(z, i)) - h z) ^ 2 := by
  have h0 : ∀ z : Bx m, (z i).val = 0 → (h (back i z) - h z) ^ 2 = 0 := fun z hz ↦ by
    rw [back_first hz, sub_self, sq, mul_zero]
  rw [sum_next i (fun z ↦ (h (back i z) - h z) ^ 2) h0]
  refine sum_congr rfl fun z _ ↦ ?_
  split_ifs with h1
  · rw [back_tgt h1, ← neg_sub, neg_sq]
  · rw [tgt_last h1, sub_self, sq, mul_zero]

end Steps

/-! ## Section 2. One-forms, their curl and their divergence -/

section Forms

variable {m : ℕ}

/-- **`Walled`.** A one-form on the cube: a quaternion on every edge, zero on the edges that lead
    back. -/
def Walled (X : Bx m × Fin 4 → ℍ) : Prop := ∀ z i, ¬(z i).val + 1 < m → X (z, i) = 0

variable (a X : Bx m × Fin 4 → ℍ)

/-- The value of a one-form on the link that comes in along an axis, carried to the site. -/
def pull (i : Fin 4) (z : Bx m) : ℍ :=
  if (z i).val = 0 then 0 else star (a (back i z, i)) * X (back i z, i)

/-- The divergence of a one-form. -/
def dive (z : Bx m) : ℍ := ∑ i, (pull a X i z - X (z, i))

/-- The covariant difference of the component `j` along the axis `i`. -/
def dif (i j : Fin 4) (z : Bx m) : ℍ := a (z, i) * X (to(z, i), j) - X (z, j)

/-- The covariant curl of a one-form. -/
def curl (i j : Fin 4) (z : Bx m) : ℍ := dif a X i j z - dif a X j i z

/-- The difference of the two ways round a plaquette of the cube. -/
def turn (i j : Fin 4) (z : Bx m) : ℍ :=
  if (z i).val + 1 < m ∧ (z j).val + 1 < m then
    a (z, i) * a (to(z, i), j) - a (z, j) * a (to(z, j), i) else 0

/-- One difference of a one-form: across its own direction the covariant difference, along its own
    direction the difference of what comes in and what goes out. -/
def slo (i j : Fin 4) (z : Bx m) : ℍ := if i = j then pull a X i z - X (z, i) else dif a X i j z

/-- **`steep`.** The sum of the squares of all differences of a one-form. -/
def steep : ℝ := ∑ i, ∑ j, ∑ z, ‖slo a X i j z‖ ^ 2

variable {a X}

theorem steep_nonneg : 0 ≤ steep a X :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem pull_tgt {z : Bx m} {i : Fin 4} (h : (z i).val + 1 < m) :
    pull a X i (to(z, i)) = star (a (z, i)) * X (z, i) := by
  have h1 : ¬(to(z, i) i).val = 0 := by
    rw [tgt_val h]
    exact Nat.succ_ne_zero _
  rw [pull, ite_eq_right h1, back_tgt h]

theorem sum_pull (hX : Walled X) (i : Fin 4) (χ : Bx m → ℍ) :
    ∑ z, inner ℝ (pull a X i z) (χ z) = ∑ z, inner ℝ (X (z, i)) (a (z, i) * χ (to(z, i))) := by
  have h0 : ∀ z : Bx m, (z i).val = 0 → inner ℝ (pull a X i z) (χ z) = 0 := fun z hz ↦ by
    rw [pull, ite_eq_left hz, inner_zero_left]
  rw [sum_next i (fun z ↦ inner ℝ (pull a X i z) (χ z)) h0]
  refine sum_congr rfl fun z _ ↦ ?_
  split_ifs with h
  · rw [pull_tgt h, inner_mulL (X (z, i)) _ (star (a (z, i))), star_star]
  · rw [hX z i h, inner_zero_left]

/-- **Summation by parts**: the divergence is the adjoint of the covariant difference, with no term
    at the walls. -/
theorem sum_dive (hX : Walled X) (χ : Bx m → ℍ) :
    ∑ z, inner ℝ (dive a X z) (χ z) = ∑ p, inner ℝ (X p) (dl (boxNet m) a χ p) := by
  have h1 : ∀ z, inner ℝ (dive a X z) (χ z) =
      ∑ i, (inner ℝ (pull a X i z) (χ z) - inner ℝ (X (z, i)) (χ z)) := by
    intro z
    rw [dive, sum_inner]
    exact sum_congr rfl fun i _ ↦ inner_sub_left _ _ _
  have h2 : ∑ p, inner ℝ (X p) (dl (boxNet m) a χ p) =
      ∑ i, ∑ z, inner ℝ (X (z, i)) (dl (boxNet m) a χ (z, i)) := by
    rw [Fintype.sum_prod_type]
    exact sum_comm
  rw [h2, sum_congr rfl fun z _ ↦ h1 z, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_sub_distrib, sum_pull hX i χ, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← inner_sub_right]
  rfl

theorem inner_quad {a b c d : ℍ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (Y W : ℍ) :
    inner ℝ (a * Y) (c * W) - inner ℝ W (d * (star b * Y)) ≤ ‖a * b - c * d‖ * ‖Y‖ * ‖W‖ := by
  have hbb : b * star b = 1 := by rw [mul_star_self', hb, one_pow, one_smul]
  have hcc : star c * c = 1 := by rw [star_mul_self', hc, one_pow, one_smul]
  have e1 : inner ℝ (a * Y) (c * W) = inner ℝ (star c * (a * Y)) W := by
    rw [inner_mulL (a * Y) W (star c), star_star]
  have e3 : star c * (a * Y) - d * (star b * Y) = star c * (a * b - c * d) * star b * Y := by
    calc star c * (a * Y) - d * (star b * Y)
        = star c * a * (b * star b) * Y - star c * c * d * star b * Y := by
          rw [hbb, hcc]
          noncomm_ring
      _ = star c * (a * b - c * d) * star b * Y := by noncomm_ring
  rw [e1, real_inner_comm (d * (star b * Y)) W, ← inner_sub_left, e3]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, hb, hc, one_mul, mul_one]

/-- **The cross terms**: the pairing of the two mixed differences is the pairing of the two
    divergences up to the plaquette between them. No term at the walls is left. -/
theorem cross_le (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) {i j : Fin 4} (hij : i ≠ j) :
    ∑ z, inner ℝ (dif a X i j z) (dif a X j i z) ≤
      ∑ z, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) +
        ∑ z, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ := by
  have h1 := sum_pull (a := a) hX i fun z ↦ X (z, j)
  have h2 := sum_pull (a := a) hX j fun z ↦ X (z, i)
  have h3 : ∑ z, inner ℝ (pull a X i z) (pull a X j z) = ∑ z, inner ℝ (X (to(z, j), i))
      (a (to(z, j), i) * (star (a (to(z, i), j)) * X (to(z, i), j))) := by
    have h0 : ∀ z : Bx m, (z j).val = 0 →
        inner ℝ (X (z, i)) (a (z, i) * pull a X j (to(z, i))) = 0 := fun z hz ↦ by
      rw [pull, ite_eq_left (by rw [tgt_ne hij.symm]; exact hz), mul_zero, inner_zero_right]
    rw [sum_pull hX i (pull a X j),
      sum_next j (fun z ↦ inner ℝ (X (z, i)) (a (z, i) * pull a X j (to(z, i)))) h0]
    refine sum_congr rfl fun z _ ↦ ?_
    split_ifs with h
    · have h' : (to(z, i) j).val + 1 < m := by rwa [tgt_ne hij.symm]
      rw [tgt_comm hij z, pull_tgt h']
    · have h' : ¬(to(z, i) j).val + 1 < m := by rwa [tgt_ne hij.symm]
      rw [hX _ _ h', mul_zero, mul_zero, inner_zero_right]
  have h4 : ∀ z, inner ℝ (dif a X i j z) (dif a X j i z) ≤
      ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ +
        inner ℝ (X (to(z, j), i)) (a (to(z, j), i) * (star (a (to(z, i), j)) * X (to(z, i), j))) -
        inner ℝ (X (z, i)) (a (z, i) * X (to(z, i), j)) -
        inner ℝ (X (z, j)) (a (z, j) * X (to(z, j), i)) + inner ℝ (X (z, j)) (X (z, i)) := by
    intro z
    have e : inner ℝ (dif a X i j z) (dif a X j i z) =
        inner ℝ (a (z, i) * X (to(z, i), j)) (a (z, j) * X (to(z, j), i)) -
          inner ℝ (X (z, i)) (a (z, i) * X (to(z, i), j)) -
          inner ℝ (X (z, j)) (a (z, j) * X (to(z, j), i)) + inner ℝ (X (z, j)) (X (z, i)) := by
      rw [dif, dif, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (X (z, i)) (a (z, i) * X (to(z, i), j))]
      ring
    have q : inner ℝ (a (z, i) * X (to(z, i), j)) (a (z, j) * X (to(z, j), i)) -
        inner ℝ (X (to(z, j), i)) (a (to(z, j), i) * (star (a (to(z, i), j)) * X (to(z, i), j))) ≤
          ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ := by
      by_cases hI : (z i).val + 1 < m
      · by_cases hJ : (z j).val + 1 < m
        · rw [turn, ite_eq_left ⟨hI, hJ⟩]
          exact inner_quad (ha _) (ha _) _ _
        · have hY : X (to(z, i), j) = 0 := hX _ _ (by rwa [tgt_ne hij.symm])
          rw [hY]
          simp
      · have hW : X (to(z, j), i) = 0 := hX _ _ (by rwa [tgt_ne hij])
        rw [hW]
        simp
    rw [e]
    linarith
  have h5 := sum_le_sum fun z (_ : z ∈ (univ : Finset (Bx m))) ↦ h4 z
  have h6 : ∑ z, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) =
      ∑ z, inner ℝ (pull a X i z) (pull a X j z) - ∑ z, inner ℝ (pull a X i z) (X (z, j)) -
        ∑ z, inner ℝ (pull a X j z) (X (z, i)) + ∑ z, inner ℝ (X (z, j)) (X (z, i)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (pull a X i z) (pull a X j z), real_inner_comm (pull a X i z) (X (z, j))]
    ring
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib] at h5
  rw [h6, h3, h1, h2]
  linarith

/-- **ALL DIFFERENCES FROM CURL AND DIVERGENCE.** For every field of unit quaternions on the links
    of a cube with free walls and every one-form the sum of the squares of all differences is at
    most half the square of the curl plus the square of the divergence plus the plaquettes against
    the form. -/
theorem steep_le (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) :
    steep a X ≤ 1 / 2 * ∑ i, ∑ j, ∑ z, ‖curl a X i j z‖ ^ 2 + ∑ z, ‖dive a X z‖ ^ 2 +
      ∑ i, ∑ j, ∑ z, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ := by
  have h1 : ∀ i j, ∑ z, ‖slo a X i j z‖ ^ 2 ≤ 1 / 2 * ∑ z, ‖curl a X i j z‖ ^ 2 +
      ∑ z, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) +
      ∑ z, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ +
      1 / 2 * (∑ z, ‖dif a X i j z‖ ^ 2 - ∑ z, ‖dif a X j i z‖ ^ 2) := by
    intro i j
    have k0 : 0 ≤ ∑ z, ‖curl a X i j z‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have k1 : 0 ≤ ∑ z, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ :=
      sum_nonneg fun _ _ ↦ by positivity
    by_cases hij : i = j
    · subst hij
      have k2 : ∑ z, ‖slo a X i i z‖ ^ 2 =
          ∑ z, inner ℝ (pull a X i z - X (z, i)) (pull a X i z - X (z, i)) :=
        sum_congr rfl fun z _ ↦ by rw [slo, ite_eq_left rfl, real_inner_self_eq_norm_sq]
      rw [k2]
      linarith
    · have k2 : ∑ z, ‖slo a X i j z‖ ^ 2 = ∑ z, ‖dif a X i j z‖ ^ 2 :=
        sum_congr rfl fun z _ ↦ by rw [slo, ite_eq_right hij]
      have k3 : ∑ z, ‖curl a X i j z‖ ^ 2 = ∑ z, ‖dif a X i j z‖ ^ 2 -
          2 * ∑ z, inner ℝ (dif a X i j z) (dif a X j i z) + ∑ z, ‖dif a X j i z‖ ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun z _ ↦ by rw [curl, norm_sub_sq_real]
      have k4 := cross_le ha hX hij
      rw [k2, k3]
      linarith
  have h2 : ∑ i, ∑ j, ∑ z, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) =
      ∑ z, ‖dive a X z‖ ^ 2 := by
    have k : ∀ z, ‖dive a X z‖ ^ 2 =
        ∑ i, ∑ j, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) := by
      intro z
      rw [← real_inner_self_eq_norm_sq, dive, inner_sum]
      exact sum_congr rfl fun i _ ↦ sum_inner _ _ _
    calc ∑ i, ∑ j, ∑ z, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i))
        = ∑ i, ∑ z, ∑ j, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) :=
          sum_congr rfl fun i _ ↦ sum_comm
      _ = ∑ z, ∑ i, ∑ j, inner ℝ (pull a X j z - X (z, j)) (pull a X i z - X (z, i)) := sum_comm
      _ = ∑ z, ‖dive a X z‖ ^ 2 := sum_congr rfl fun z _ ↦ (k z).symm
  have h3 : ∑ i, ∑ j, ∑ z, ‖dif a X j i z‖ ^ 2 = ∑ i, ∑ j, ∑ z, ‖dif a X i j z‖ ^ 2 := sum_comm
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) ↦
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) ↦ h1 i j
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h4
  unfold steep
  linarith

end Forms

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.ClayCompleteJaffeWittenTarget4D (shiftSite4D_eq_add_single)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D (sum_next)
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
  (sqrt_sum_norm_pow_four_le sum_mul_mul_le)

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 3. The inequality of the fourth powers on a cube with free walls -/

section Fourth

variable {m : ℕ} [NeZero m]

theorem fold_next (c : ZMod (2 * m)) :
    fold (m := m) (c + 1) = sc (fold (m := m) c) ∨
      fold (m := m) (c + 1) = pd (fold (m := m) c) := by
  have hm := NeZero.pos m
  have hc := ZMod.val_lt c
  by_cases h : c.val < m
  · left
    refine Fin.ext ?_
    rw [sc_val, fold_val, fold_val, val_succ]
    split_ifs <;> omega
  · right
    refine Fin.ext ?_
    rw [pd_val, fold_val, fold_val, val_succ]
    split_ifs <;> omega

theorem foldS_next (x : Site4D (dbl m)) (i : Fin 4) :
    foldS (x + unitStep i) = to(foldS x, i) ∨ foldS (x + unitStep i) = back i (foldS x) := by
  rw [foldS_add]
  rcases fold_next (x i) with h | h
  · exact Or.inl (congrArg (Function.update (foldS x) i) h)
  · exact Or.inr (congrArg (Function.update (foldS x) i) h)

/-- The site of the torus over a site of the cube. -/
def upper (z : Bx m) : Site4D (dbl m) := fun i ↦ (((z i).val : ℕ) : ZMod (2 * m))

theorem foldS_upper (z : Bx m) : foldS (upper z) = z := by
  funext i
  refine Fin.ext ?_
  have hz := (z i).isLt
  change (fold (m := m) (((z i).val : ℕ) : ZMod (2 * m))).val = (z i).val
  rw [fold_val, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem norm_pow_four (t : ℝ) : ‖t‖ ^ 4 = t ^ 4 := by
  rw [Real.norm_eq_abs]
  exact Even.pow_abs ⟨2, rfl⟩ t

theorem sum_four_over_le (h : Bx m → ℝ) :
    ∑ z, h z ^ 4 ≤ ∑ x : Site4D (dbl m), ‖h (foldS x)‖ ^ 4 := by
  have hinj : Set.InjOn (upper : Bx m → Site4D (dbl m)) (univ : Finset (Bx m)) :=
    fun z _ z' _ e ↦ by
      have e' := congrArg foldS e
      rwa [foldS_upper, foldS_upper] at e'
  calc ∑ z, h z ^ 4 = ∑ z, ‖h (foldS (upper z))‖ ^ 4 :=
        sum_congr rfl fun z _ ↦ by rw [foldS_upper, norm_pow_four]
    _ = ∑ x ∈ univ.image (upper : Bx m → Site4D (dbl m)), ‖h (foldS x)‖ ^ 4 :=
        (sum_image (f := fun x ↦ ‖h (foldS x)‖ ^ 4) hinj).symm
    _ ≤ ∑ x, ‖h (foldS x)‖ ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity

/-- **The inequality of the fourth powers on a cube with free walls**, with constants free of the
    side. -/
theorem sqrt_sum_four_le (h : Bx m → ℝ) :
    √(∑ z, h z ^ 4) ≤ 32 / (m : ℝ) ^ 2 * ∑ z, h z ^ 2 +
      2304 * ∑ i, ∑ z, (h (to(z, i)) - h z) ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hN : ∀ μ : Fin 4, (m : ℝ) ≤ ((dbl m μ : ℕ) : ℝ) := fun μ ↦ by
    change (m : ℝ) ≤ ((2 * m : ℕ) : ℝ)
    push_cast
    linarith
  have h1 := sqrt_sum_norm_pow_four_le (N := dbl m) hm hN fun x ↦ h (foldS x)
  have h2 : ∑ x : Site4D (dbl m), ‖h (foldS x)‖ ^ 2 ≤ 16 * ∑ z, h z ^ 2 := by
    refine (sum_foldS_le (F := fun z ↦ ‖h z‖ ^ 2) fun z ↦ sq_nonneg _).trans (le_of_eq ?_)
    refine congrArg (fun t : ℝ ↦ 16 * t) (sum_congr rfl fun z _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
  have h3 : ∀ i, ∑ x : Site4D (dbl m), ‖h (foldS (shiftSite4D x i)) - h (foldS x)‖ ^ 2 ≤
      32 * ∑ z, (h (to(z, i)) - h z) ^ 2 := by
    intro i
    have k1 : ∀ x : Site4D (dbl m), ‖h (foldS (shiftSite4D x i)) - h (foldS x)‖ ^ 2 ≤
        (h (to(foldS x, i)) - h (foldS x)) ^ 2 + (h (back i (foldS x)) - h (foldS x)) ^ 2 := by
      intro x
      have e : foldS (shiftSite4D x i) = foldS (x + unitStep i) := by
        rw [shiftSite4D_eq_add_single]
        rfl
      rw [e, Real.norm_eq_abs, sq_abs]
      rcases foldS_next x i with h4 | h4
      · rw [h4]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [h4]
        exact le_add_of_nonneg_left (sq_nonneg _)
    refine (sum_le_sum fun x _ ↦ k1 x).trans ?_
    refine (sum_foldS_le (F := fun z ↦ (h (to(z, i)) - h z) ^ 2 + (h (back i z) - h z) ^ 2)
      fun z ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)).trans ?_
    rw [sum_add_distrib, sum_sq_back]
    linarith
  have h4 : ∑ i, ∑ x : Site4D (dbl m), ‖h (foldS (shiftSite4D x i)) - h (foldS x)‖ ^ 2 ≤
      32 * ∑ i, ∑ z, (h (to(z, i)) - h z) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ h3 i
  have h5 : (∑ x : Site4D (dbl m), ‖h (foldS x)‖ ^ 2) / (m : ℝ) ^ 2 ≤
      16 / (m : ℝ) ^ 2 * ∑ z, h z ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 (sq_nonneg _)
  have h6 : 32 / (m : ℝ) ^ 2 * ∑ z, h z ^ 2 = 2 * (16 / (m : ℝ) ^ 2 * ∑ z, h z ^ 2) := by ring
  have h7 := Real.sqrt_le_sqrt (sum_four_over_le h)
  rw [h6]
  linarith

end Fourth

/-! ## Section 4. The curvature is absorbed -/

section Absorb

variable {m : ℕ} {a X : Bx m × Fin 4 → ℍ}

/-- The sum of the squares of all differences of one component of a one-form. -/
def col (a X : Bx m × Fin 4 → ℍ) (j : Fin 4) : ℝ := ∑ i, ∑ z, ‖slo a X i j z‖ ^ 2

theorem col_nonneg (j : Fin 4) : 0 ≤ col a X j :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sum_col : ∑ j, col a X j = steep a X := by
  unfold col steep
  exact sum_comm

theorem sum_norm_steps_le (ha : ∀ p, ‖a p‖ = 1) (j : Fin 4) :
    ∑ i, ∑ z, (‖X (to(z, i), j)‖ - ‖X (z, j)‖) ^ 2 ≤ col a X j := by
  unfold col
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ z : Bx m, (z i).val = 0 →
        (if (z i).val = 0 then (0 : ℝ) else (‖X (z, i)‖ - ‖X (back i z, i)‖) ^ 2) = 0 :=
      fun z hz ↦ ite_eq_left hz
    have h1 := sum_next i
      (fun z ↦ if (z i).val = 0 then (0 : ℝ) else (‖X (z, i)‖ - ‖X (back i z, i)‖) ^ 2) h0
    have h2 : ∑ z, (‖X (to(z, i), i)‖ - ‖X (z, i)‖) ^ 2 =
        ∑ z : Bx m, if (z i).val = 0 then (0 : ℝ) else (‖X (z, i)‖ - ‖X (back i z, i)‖) ^ 2 := by
      rw [h1]
      refine sum_congr rfl fun z _ ↦ ?_
      by_cases h3 : (z i).val + 1 < m
      · have h4 : ¬(to(z, i) i).val = 0 := by
          rw [tgt_val h3]
          exact Nat.succ_ne_zero _
        rw [ite_eq_left h3, ite_eq_right h4, back_tgt h3]
      · rw [ite_eq_right h3, tgt_last h3, sub_self, sq, mul_zero]
    rw [h2]
    refine sum_le_sum fun z _ ↦ ?_
    rw [slo, ite_eq_left (rfl : i = i)]
    by_cases h3 : (z i).val = 0
    · rw [ite_eq_left h3]
      exact sq_nonneg _
    · rw [ite_eq_right h3, pull, ite_eq_right h3]
      have h4 := abs_norm_sub_norm_le (star (a (back i z, i)) * X (back i z, i)) (X (z, i))
      rw [norm_mul, norm_star, ha, one_mul] at h4
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  · refine sum_le_sum fun z _ ↦ ?_
    rw [slo, ite_eq_right hij, dif]
    have h4 := abs_norm_sub_norm_le (a (z, i) * X (to(z, i), j)) (X (z, j))
    rw [norm_mul, ha, one_mul] at h4
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2

/-- A component of a one-form vanishes at the wall in its own direction, so its square is paid by
    its differences along this direction. -/
theorem sum_sq_comp_le (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) (j : Fin 4) :
    ∑ z, ‖X (z, j)‖ ^ 2 ≤ (m : ℝ) ^ 2 * col a X j := by
  have h1 : ∀ z, ‖X (z, j)‖ ^ 2 ≤ lineVar (fun z ↦ ‖X (z, j)‖) j z ^ 2 := by
    intro z
    have hz := (z j).isLt
    have h2 := norm_update_sub_le (fun z ↦ ‖X (z, j)‖) j z (z j) ⟨m - 1, by omega⟩
    have h3 : X (Function.update z j ⟨m - 1, by omega⟩, j) = 0 := hX _ _ (by
      rw [Function.update_self]
      change ¬(m - 1 + 1 < m)
      omega)
    simp only [Function.update_eq_self, h3, norm_zero, sub_zero, norm_norm] at h2
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  refine (sum_le_sum fun z _ ↦ h1 z).trans ?_
  refine (sum_sq_lineVar_le (fun z ↦ ‖X (z, j)‖) j).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h4 : ∑ z, (‖X (to(z, j), j)‖ - ‖X (z, j)‖) ^ 2 ≤
      ∑ i, ∑ z, (‖X (to(z, i), j)‖ - ‖X (z, j)‖) ^ 2 :=
    single_le_sum (f := fun i ↦ ∑ z, (‖X (to(z, i), j)‖ - ‖X (z, j)‖) ^ 2)
      (fun i _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ j)
  refine le_trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_)) (h4.trans (sum_norm_steps_le ha j))
  rw [Real.norm_eq_abs, sq_abs]

theorem four_comp_le [NeZero m] (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) (j : Fin 4) :
    √(∑ z, ‖X (z, j)‖ ^ 4) ≤ 2336 * col a X j := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1 := sqrt_sum_four_le fun z ↦ ‖X (z, j)‖
  have h2 := mul_le_mul_of_nonneg_left (sum_norm_steps_le (X := X) ha j)
    (by norm_num : (0 : ℝ) ≤ 2304)
  have h3 : 32 / (m : ℝ) ^ 2 * ∑ z, ‖X (z, j)‖ ^ 2 ≤ 32 * col a X j := by
    refine (mul_le_mul_of_nonneg_left (sum_sq_comp_le ha hX j) (by positivity)).trans
      (le_of_eq ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
  linarith

theorem sqrt_mul_le_half {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : √(p * q) ≤ 1 / 2 * (p + q) :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (p - q)]⟩

theorem turn_triple_le [NeZero m] (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) (i j : Fin 4) :
    ∑ z, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ ≤
      √(∑ z, ‖turn a i j z‖ ^ 2) * (1168 * (col a X j + col a X i)) := by
  have h1 : ∀ z : Bx m, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ =
      (if (z i).val + 1 < m then ‖X (to(z, i), j)‖ else 0) *
        (if (z j).val + 1 < m then ‖X (to(z, j), i)‖ else 0) * ‖turn a i j z‖ := by
    intro z
    by_cases h : (z i).val + 1 < m ∧ (z j).val + 1 < m
    · rw [ite_eq_left h.1, ite_eq_left h.2]
      ring
    · rw [turn, ite_eq_right h, norm_zero]
      ring
  have h2 := sum_mul_mul_le (fun z : Bx m ↦ if (z i).val + 1 < m then ‖X (to(z, i), j)‖ else 0)
    (fun z ↦ if (z j).val + 1 < m then ‖X (to(z, j), i)‖ else 0) fun z ↦ ‖turn a i j z‖
  have h3 : ∀ (i j : Fin 4), √(∑ z : Bx m,
      (if (z i).val + 1 < m then ‖X (to(z, i), j)‖ else 0) ^ 4) ≤ 2336 * col a X j := by
    intro i j
    refine (Real.sqrt_le_sqrt (le_trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_))
      (sum_ahead_le i (F := fun z ↦ ‖X (z, j)‖ ^ 4) fun z ↦ by positivity))).trans
      (four_comp_le ha hX j)
    by_cases h : (z i).val + 1 < m
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      norm_num
  have h4 := sqrt_mul_le_half (Real.sqrt_nonneg (∑ z : Bx m,
      (if (z i).val + 1 < m then ‖X (to(z, i), j)‖ else 0) ^ 4))
    (Real.sqrt_nonneg (∑ z : Bx m, (if (z j).val + 1 < m then ‖X (to(z, j), i)‖ else 0) ^ 4))
  rw [sum_congr rfl fun z _ ↦ h1 z, mul_comm (√_)]
  refine h2.trans (mul_le_mul_of_nonneg_right (h4.trans ?_) (Real.sqrt_nonneg _))
  linarith [h3 i j, h3 j i]

/-- **ONE-FORMS ON A CUBE WITH FREE WALLS.** There is no condition on the side: if the plaquettes
    of the field are small in the square norm, the sum of the squares of ALL differences of a
    one-form is at most the square of its curl plus twice the square of its divergence. -/
theorem steep_le_curl_dive [NeZero m] (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : ∑ i, ∑ j, ∑ z, ‖turn a i j z‖ ^ 2 ≤ τ ^ 2) (h1 : 18688 * τ ≤ 1) :
    steep a X ≤ ∑ i, ∑ j, ∑ z, ‖curl a X i j z‖ ^ 2 + 2 * ∑ z, ‖dive a X z‖ ^ 2 := by
  have h2 : ∀ i j, √(∑ z, ‖turn a i j z‖ ^ 2) ≤ τ := fun i j ↦ by
    refine Real.sqrt_le_iff.mpr ⟨hτ0, le_trans ?_ hτ⟩
    refine (single_le_sum (f := fun j ↦ ∑ z, ‖turn a i j z‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun i ↦ ∑ j, ∑ z, ‖turn a i j z‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have e1 : ∀ i, ∑ j, τ * (1168 * (col a X j + col a X i)) =
      τ * 1168 * (steep a X + 4 * col a X i) := fun i ↦ by
    rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_col, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have e2 : ∑ i, ∑ j, τ * (1168 * (col a X j + col a X i)) = 9344 * τ * steep a X := by
    rw [sum_congr rfl fun i _ ↦ e1 i, ← mul_sum, sum_add_distrib, ← mul_sum, sum_col, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ i, ∑ j, ∑ z, ‖turn a i j z‖ * ‖X (to(z, i), j)‖ * ‖X (to(z, j), i)‖ ≤
      9344 * τ * steep a X := by
    rw [← e2]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ (turn_triple_le ha hX i j).trans
      (mul_le_mul_of_nonneg_right (h2 i j) ?_)
    exact mul_nonneg (by norm_num) (add_nonneg (col_nonneg j) (col_nonneg i))
  have h4 := steep_le ha hX
  have h5 := mul_le_mul_of_nonneg_right (by linarith : 9344 * τ ≤ 1 / 2)
    (steep_nonneg (a := a) (X := X))
  linarith

theorem sum_sq_form_le (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) :
    ∑ p, ‖X p‖ ^ 2 ≤ (m : ℝ) ^ 2 * steep a X := by
  rw [Fintype.sum_prod_type, sum_comm, ← sum_col, mul_sum]
  exact sum_le_sum fun j _ ↦ sum_sq_comp_le ha hX j

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (single_le_sum hf hi) (hf i hi)

/-- **The fourth powers of a one-form** from the squares of its differences. -/
theorem sqrt_sum_four_form_le [NeZero m] (ha : ∀ p, ‖a p‖ = 1) (hX : Walled X) :
    √(∑ p, ‖X p‖ ^ 4) ≤ 2336 * steep a X := by
  have h0 := steep_nonneg (a := a) (X := X)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) h0, ?_⟩
  rw [Fintype.sum_prod_type, sum_comm, ← sum_col, mul_sum]
  refine le_trans (sum_le_sum fun j _ ↦ ?_)
    (sum_sq_le_sq_sum univ fun j _ ↦ mul_nonneg (by norm_num) (col_nonneg j))
  have h1 := four_comp_le ha hX j
  have h2 : 0 ≤ ∑ z, ‖X (z, j)‖ ^ 4 := sum_nonneg fun _ _ ↦ by positivity
  calc ∑ z, ‖X (z, j)‖ ^ 4 = √(∑ z, ‖X (z, j)‖ ^ 4) ^ 2 := (Real.sq_sqrt h2).symm
    _ ≤ (2336 * col a X j) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

end Absorb

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LowestCovariantModesOfACube4D

local notation:max "to(" z ", " i ")" => Net.tgt (boxNet _) (z, i)

/-! ## Section 5. The mean of a function on a cube -/

theorem sum_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → κ}
    (he : Function.Injective e) {g : κ → ℝ} (hg : ∀ k, 0 ≤ g k) : ∑ i, g (e i) ≤ ∑ k, g k := by
  classical
  rw [← sum_image (s := univ) (f := g) he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hg _

section Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of a function on the cube. -/
def mean {m : ℕ} (f : Bx m → E) : E := (Fintype.card (Bx m) : ℝ)⁻¹ • ∑ z, f z

theorem card_box_pos {m : ℕ} (z : Bx m) : (0 : ℝ) < Fintype.card (Bx m) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)

theorem mean_sub_eq {n : ℕ} (w₀ : Bx n) (f : Bx n → E) (c : E) :
    mean f - c = (Fintype.card (Bx n) : ℝ)⁻¹ • ∑ w, (f w - c) := by
  have hN := (card_box_pos w₀).ne'
  rw [sum_sub_distrib, sum_const, card_univ, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hN, one_smul, mean]

theorem norm_mean_sub_sq_le {n : ℕ} (w₀ : Bx n) (f : Bx n → E) (c : E) :
    ‖mean f - c‖ ^ 2 ≤ (Fintype.card (Bx n) : ℝ)⁻¹ * ∑ w, ‖f w - c‖ ^ 2 := by
  have hN := card_box_pos w₀
  have h1 : ‖∑ w, (f w - c)‖ ^ 2 ≤ (Fintype.card (Bx n) : ℝ) * ∑ w, ‖f w - c‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Bx n))) (f := fun w ↦ ‖f w - c‖)
    rwa [card_univ] at h
  rw [mean_sub_eq w₀, norm_smul, norm_inv, Real.norm_of_nonneg hN.le, mul_pow]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq ?_)
  rw [sq, mul_assoc, ← mul_assoc _ (Fintype.card (Bx n) : ℝ) (∑ w, ‖f w - c‖ ^ 2),
    inv_mul_cancel₀ hN.ne', one_mul]

/-- The sum of the fourth powers of the steps of a function. -/
def quads {m : ℕ} (f : Bx m → E) : ℝ :=
  ∑ p : Bx m × Fin 4, ‖f ((boxNet m).tgt p) - f ((boxNet m).src p)‖ ^ 4

omit [NormedSpace ℝ E] in
theorem quads_nonneg {m : ℕ} (f : Bx m → E) : 0 ≤ quads f := sum_nonneg fun _ _ ↦ by positivity

/-- The sum of the squares of the steps of a function. -/
def duals {m : ℕ} (f : Bx m → E) : ℝ :=
  ∑ p : Bx m × Fin 4, ‖f ((boxNet m).tgt p) - f ((boxNet m).src p)‖ ^ 2

omit [NormedSpace ℝ E] in
theorem duals_nonneg {m : ℕ} (f : Bx m → E) : 0 ≤ duals f := sum_nonneg fun _ _ ↦ sq_nonneg _

omit [NormedSpace ℝ E] in
theorem duals_le {m : ℕ} (f : Bx m → E) : duals f ≤ 2 * (m : ℝ) ^ 2 * √(quads f) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Bx m × Fin 4)))
    (f := fun p ↦ ‖f ((boxNet m).tgt p) - f ((boxNet m).src p)‖ ^ 2)
  have e : ∀ p : Bx m × Fin 4, (‖f ((boxNet m).tgt p) - f ((boxNet m).src p)‖ ^ 2) ^ 2 =
      ‖f ((boxNet m).tgt p) - f ((boxNet m).src p)‖ ^ 4 := fun p ↦ by ring
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, sum_congr rfl fun p _ ↦ e p, Nat.cast_mul,
    card_box] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (quads_nonneg f)]
  refine h.trans (le_of_eq ?_)
  unfold quads
  push_cast
  ring

/-- The squares of the distances to the mean are paid by the steps. -/
theorem sum_sq_sub_mean_le {m : ℕ} (z₀ : Bx m) (f : Bx m → E) :
    ∑ z, ‖f z - mean f‖ ^ 2 ≤ 4 * (m : ℝ) ^ 2 * duals f := by
  have hN := card_box_pos z₀
  have h1 : ∀ z, ‖f z - mean f‖ ^ 2 ≤
      (Fintype.card (Bx m) : ℝ)⁻¹ * ∑ w, ‖f z - f w‖ ^ 2 := fun z ↦ by
    have h := norm_mean_sub_sq_le z f (f z)
    have e : ∑ w, ‖f w - f z‖ ^ 2 = ∑ w, ‖f z - f w‖ ^ 2 :=
      sum_congr rfl fun w _ ↦ by rw [norm_sub_rev]
    rwa [norm_sub_rev, e] at h
  refine (sum_le_sum fun z _ ↦ h1 z).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_sq_pairs_le f) (inv_nonneg.mpr hN.le)).trans
    (le_of_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  rfl

/-! ## Section 6. Half of a cube, and largest values -/

/-- A cube of half the side inside of a cube. -/
def half {n : ℕ} (s : Fin 4 → ℕ) (hs : ∀ i, s i ≤ n) (w : Bx n) : Bx (2 * n) := fun i ↦
  ⟨(w i).val + s i, by
    have h1 := (w i).isLt
    have h2 := hs i
    omega⟩

theorem half_injective {n : ℕ} (s : Fin 4 → ℕ) (hs : ∀ i, s i ≤ n) :
    Function.Injective (half s hs) := by
  intro w w' h
  funext i
  refine Fin.ext ?_
  have h' : (w i).val + s i = (w' i).val + s i := congrArg Fin.val (congrFun h i)
  omega

theorem half_tgt {n : ℕ} (s : Fin 4 → ℕ) (hs : ∀ i, s i ≤ n) {w : Bx n} {i : Fin 4}
    (h : (w i).val + 1 < n) : half s hs (to(w, i)) = to(half s hs w, i) := by
  funext l
  refine Fin.ext ?_
  by_cases hl : l = i
  · subst hl
    have h2 := hs l
    have hw : (half s hs w l).val + 1 < 2 * n := by
      change (w l).val + s l + 1 < 2 * n
      omega
    change (to(w, l) l).val + s l = (to(half s hs w, l) l).val
    rw [tgt_val h, tgt_val hw]
    change (w l).val + 1 + s l = (w l).val + s l + 1
    omega
  · change (to(w, i) l).val + s l = (to(half s hs w, i) l).val
    rw [tgt_ne hl, tgt_ne hl]
    rfl

omit [NormedSpace ℝ E] in
theorem quads_half_le {n : ℕ} (s : Fin 4 → ℕ) (hs : ∀ i, s i ≤ n) (f : Bx (2 * n) → E) :
    quads (fun w ↦ f (half s hs w)) ≤ quads f := by
  have h1 : ∀ p : Bx n × Fin 4,
      ‖f (half s hs ((boxNet n).tgt p)) - f (half s hs ((boxNet n).src p))‖ ^ 4 ≤
        ‖f ((boxNet (2 * n)).tgt (half s hs p.1, p.2)) -
          f ((boxNet (2 * n)).src (half s hs p.1, p.2))‖ ^ 4 := by
    rintro ⟨w, i⟩
    by_cases h : (w i).val + 1 < n
    · rw [half_tgt s hs h]
      exact le_rfl
    · rw [tgt_last h]
      change ‖f (half s hs w) - f (half s hs w)‖ ^ 4 ≤ _
      rw [sub_self, norm_zero]
      exact le_trans (le_of_eq (by norm_num)) (by positivity : (0 : ℝ) ≤ _)
  have h2 : Function.Injective fun p : Bx n × Fin 4 ↦ (half s hs p.1, p.2) := by
    rintro ⟨w, i⟩ ⟨w', i'⟩ h
    have h3 := congrArg Prod.fst h
    have h4 := congrArg Prod.snd h
    exact Prod.ext (half_injective s hs h3) h4
  exact (sum_le_sum fun p _ ↦ h1 p).trans (sum_comp_le h2
    (g := fun p ↦ ‖f ((boxNet (2 * n)).tgt p) - f ((boxNet (2 * n)).src p)‖ ^ 4)
    fun p ↦ by positivity)

/-- The mean over a cube of half the side differs from the mean by at most twelve times the root of
    the root of the sum of the fourth powers of the steps, whatever the side is. -/
theorem norm_mean_half_sub_le {n : ℕ} (s : Fin 4 → ℕ) (hs : ∀ i, s i ≤ n) (w₀ : Bx n)
    (f : Bx (2 * n) → E) :
    ‖mean (fun w ↦ f (half s hs w)) - mean f‖ ≤ 12 * √(√(quads f)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (w₀ 0).pos
  have h1 := norm_mean_sub_sq_le w₀ (fun w ↦ f (half s hs w)) (mean f)
  have h2 := sum_comp_le (half_injective s hs) (g := fun z ↦ ‖f z - mean f‖ ^ 2)
    fun z ↦ sq_nonneg _
  have h3 := sum_sq_sub_mean_le (half s hs w₀) f
  have h4 := duals_le f
  have h5 : ∑ w, ‖f (half s hs w) - mean f‖ ^ 2 ≤ 128 * (n : ℝ) ^ 4 * √(quads f) := by
    refine (h2.trans h3).trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      (le_of_eq ?_))
    push_cast
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine h1.trans ?_
  rw [card_box]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
  have e : ((n : ℝ) ^ 4)⁻¹ * (128 * (n : ℝ) ^ 4 * √(quads f)) = 128 * √(quads f) := by
    rw [mul_comm (128 : ℝ), mul_assoc, ← mul_assoc _ ((n : ℝ) ^ 4) (128 * √(quads f)),
      inv_mul_cancel₀ (pow_ne_zero 4 hn.ne'), one_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

/-- **LARGEST VALUES.** On a cube of side `2 ^ k` a value differs from the mean by at most `12 k`
    times the root of the root of the sum of the fourth powers of the steps. -/
theorem norm_sub_mean_le (k : ℕ) : ∀ {m : ℕ}, m = 2 ^ k → ∀ (f : Bx m → E) (z : Bx m),
    ‖f z - mean f‖ ≤ 12 * k * √(√(quads f)) := by
  induction k with
  | zero =>
    intro m hm f z
    have hm1 : m = 1 := by simpa using hm
    subst hm1
    have h2 : ∑ w, (f w - f z) = 0 := sum_eq_zero fun w _ ↦ by
      rw [Subsingleton.elim w z, sub_self]
    rw [norm_sub_rev, mean_sub_eq z f (f z), h2, smul_zero, norm_zero]
    simp
  | succ k ih =>
    intro m hm f z
    obtain ⟨n, hn, rfl⟩ : ∃ n, n = 2 ^ k ∧ m = 2 * n := ⟨2 ^ k, rfl, by rw [hm, pow_succ, mul_comm]⟩
    obtain ⟨s, hs, w₀, hw⟩ : ∃ (s : Fin 4 → ℕ) (hs : ∀ i, s i ≤ n) (w₀ : Bx n),
        half s hs w₀ = z := by
      refine ⟨fun i ↦ if (z i).val < n then 0 else n, fun i ↦ ?_, fun i ↦
        ⟨(z i).val - (if (z i).val < n then 0 else n), ?_⟩, ?_⟩
      · change (if (z i).val < n then 0 else n) ≤ n
        split_ifs <;> omega
      · have h := (z i).isLt
        split_ifs <;> omega
      · funext i
        refine Fin.ext ?_
        change (z i).val - (if (z i).val < n then 0 else n) + (if (z i).val < n then 0 else n) =
          (z i).val
        split_ifs <;> omega
    have h1 := ih hn (fun w ↦ f (half s hs w)) w₀
    have h2 := norm_mean_half_sub_le s hs w₀ f
    have h3 : √(√(quads fun w ↦ f (half s hs w))) ≤ √(√(quads f)) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (quads_half_le s hs f))
    have h4 : 12 * (k : ℝ) * √(√(quads fun w ↦ f (half s hs w))) ≤ 12 * k * √(√(quads f)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (f z) (mean fun w ↦ f (half s hs w)) (mean f)
    simp only [hw] at h1
    push_cast
    linarith

/-- Two values differ by at most `24 k` times the root of the root of the sum of the fourth powers
    of the steps. -/
theorem norm_sub_le_quads {k m : ℕ} (hm : m = 2 ^ k) (f : Bx m → E) (z z' : Bx m) :
    ‖f z - f z'‖ ≤ 24 * k * √(√(quads f)) := by
  have h1 := norm_sub_mean_le k hm f z
  have h2 := norm_sub_mean_le k hm f z'
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f z) (mean f) (f z')
  rw [norm_sub_rev (mean f)] at h3
  linarith

/-- **The fourth powers of the distances to the mean**: no power of the side and no logarithm of it
    enters. -/
theorem sqrt_sum_four_sub_mean_le {m : ℕ} [NeZero m] (f : Bx m → E) :
    √(∑ z, ‖f z - mean f‖ ^ 4) ≤ 2432 * duals f := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1 := sqrt_sum_four_le fun z ↦ ‖f z - mean f‖
  have h2 := mul_le_mul_of_nonneg_left (sum_sq_sub_mean_le (fun _ ↦ 0) f)
    (by positivity : (0 : ℝ) ≤ 32 / (m : ℝ) ^ 2)
  have h3 : 32 / (m : ℝ) ^ 2 * (4 * (m : ℝ) ^ 2 * duals f) = 128 * duals f := by
    rw [mul_comm (4 : ℝ), mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
    ring
  have h4 : ∑ i, ∑ z, (‖f (to(z, i)) - mean f‖ - ‖f z - mean f‖) ^ 2 ≤ duals f := by
    rw [duals, Fintype.sum_prod_type, sum_comm]
    refine sum_le_sum fun z _ ↦ sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)) 2
    rw [sub_sub_sub_cancel_right]
    rfl
  rw [h3] at h2
  linarith

end Mean

end

end Aperanton.OneFormsOnACubeFromTheirCurlAndDivergence4D
