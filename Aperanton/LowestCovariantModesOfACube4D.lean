/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D
import Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D

/-!
# The lowest covariant mode of a field of SU(2) on a cube

Namespace `Aperanton.LowestCovariantModesOfACube4D`.

## What it binds

`Net B P`: a finite graph with the sites `B` and the edges `P`. For quaternions `a p` on the edges
and a function `φ` with quaternion values on the sites, `dl a φ p = a p φ(target) - φ(source)`, `en
a φ` is the sum of the squares of these differences, the covariant energy, `sz φ` the sum of the
squares of `φ`, and `hip φ η` the product of two functions with values in the quaternions. `Bx m` is
the cube with `m` sites a side in four dimensions, `boxNet m` its graph with the edges at the upper
faces left out.

## What it holds

1. A LOWEST MODE (`IsLow`): a function of the mean square one with the least covariant energy. It
   exists for all quaternions on the edges (`exists_isLow`), it satisfies its equation
   (`IsLow.euler`), and a unit quaternion on the right gives another one (`IsLow.mulR`).
2. THE GAP (`gap`): on a cube with `m` sites a side, whatever the unit quaternions on the edges: if
   one function of mean square one has an energy at most `m² / 36`, every function orthogonal to it
   for the quaternion product has a sum of squares at most `36 m²` times its energy. So a lowest
   mode of small energy is one up to a unit quaternion on the right.
3. ITS LARGEST VALUE (`IsLow.le_three`): on a cube whose double side is a power of two a lowest mode
   with an energy at most `m² / 4096` is at most three at every site, whatever the field.
4. ITS ENERGY (`en_star_le`, `off_comb_le`, `IsLow.en_le_pay`): it is at most a number times `m²`
   times the sum of the squares of the plaquettes of the cube, by a comb.
5. ITS CHANGE WITH THE FIELD (`IsLow.stable`, `IsLow.exists_near`): if the quaternions on the edges
   change by factors within `κ` of the unit with the square norm `M`, there is a lowest mode of the
   changed field whose difference to the old one has the square norm at most a number times `m M`,
   turned so that its weighted product with the old one is real.
6. THE TERM OF A FRAME IS OF THE SECOND ORDER (`frame_term`): a change of the mode whose weighted
   product with the mode is real moves the noise of a weighted average by the product of the change
   with the noise and with the distance of the two sides, and by no term of the first order.
7. THE SIZE IS NEARLY ONE (`sum_abs_sq_sub_one_le`).

## From which hypotheses, and what supplies each

The energy of the lowest mode is small. It is supplied by the plaquettes of the cube
(`IsLow.en_le_pay`): `m²` times the sum of their squares has to be small against `m²`, that is, the
sum of the squares of the plaquettes in the cube is below an absolute number.

## The names that this module holds

`inner_eq_re`; `re_mul_comm`; `inner_eq_re'`; `re_eq_inner_one`; `inner_mulR`; `inner_mulL`;
`star_mul_self'`; `mul_star_self'`; `re_smul_one`; `inner_mul_self_left`; `re_sub_one`; `Net`; `dl`;
`en`; `bil`; `sz`; `hip`; `IsLow`; `en_nonneg`; `sz_nonneg`; `dl_add`; `dl_mulR`; `dl_smul`;
`en_add`; `sz_add`; `en_smul`; `sz_smul`; `en_mulR`; `sz_mulR`; `bil_smul`; `bil_mulR`; `re_hip`;
`hip_mulR`; `hip_self`; `eq_zero_of_quadratic`; `IsLow.euler`; `IsLow.sz_pos`; `IsLow.bil_eq_zero`;
`sum_inner_eq_zero`; `IsLow.en_split`; `sz_split`; `exists_split`; `weight_algebra`;
`inner_weighted`; `IsLow.weight_le`; `sum_mul_mul_le`; `moved`; `en_sub_en`; `moved_expand`;
`inner_step`; `abs_inner_mul_le`; `abs_inner_self_le`; `abs_inner_pair_le`; `abs_moved_self_le`;
`IsLow.stable_weight`; `stable_cross`; `stable_self`; `IsLow.stable`; `Bx`; `sc`; `boxNet`;
`norm_sub_le_sum_sc`; `sum_sum_update`; `mix`; `mix_zero`; `mix_four`; `mix_succ`; `mix_self`;
`sum_sum_mix`; `lineVar`; `lineVar_nonneg`; `norm_update_sub_le`; `norm_sub_le_lineVar`;
`sum_lineVar`; `sum_sq_lineVar_le`; `sum_swap`; `sum_pairs_le`; `sum_sq_pairs_le`; `card_box`;
`sum_src_sq`; `abs_norm_step_le`; `norm_step_product_le`; `no_two_low`; `gap`; `continuous_sz`;
`continuous_en`; `continuous_en_right`; `continuous_en_left`; `norm_le_of_sz`; `isCompact_bounded`;
`isCompact_sz`; `sz_one`; `exists_least_energy`; `en_mul_sz_le`; `exists_isLow`;
`IsLow.norm_le_card`; `isClosed_isLow`; `pd`; `sc_val`; `pd_val`; `of_sc_eq`; `sc_pd`; `tgt_eq`;
`back`; `of_tgt_eq`; `tgt_back`; `sum_into`; `IsLow.sub_le`; `fold`; `fold_val`; `two_m_ne`;
`val_succ`; `val_pred`; `fold_step`; `neZero_two_mul`; `card_fold_le`; `dbl`; `neZero_dbl`; `foldS`;
`foldS_add`; `foldS_sub`; `foldS_step`; `card_foldS_le`; `sum_foldS_le`; `lazy`; `heatStep_one`;
`evolve_one_ge`; `sub_le_three`; `IsLow.le_three`; `pt`; `qt`; `bq`; `norm_bq`; `pay`; `pay_nonneg`;
`exists_slice`; `off`; `swept`; `swept_nonneg`; `off_carried_self`; `off_carried_le`; `comb`;
`norm_comb`; `off_comb_le`; `sum_sq_swept_le`; `qt_update`; `lift2`; `qt_lift2`; `lift2_injective`;
`pt_tgt`; `tgt_last`; `en_star_le`; `exists_frame`; `IsLow.en_le_pay`; `wip`; `norm_wip_le`;
`wip_add_right`; `wip_mulR`; `wip_self`; `star_wip`; `frame_term`; `IsLow.mulR`; `near_size`;
`IsLow.exists_near`; `sum_abs_sq_sub_one_le`.

## The domain of the statement

Cubes of four dimensions with any number `m` of sites a side for the gap, `2 m` a power of two for
the bound of the largest value; every field of unit quaternions on the edges.

## The proof

The lengths of a function and its products with a lowest mode are functions of real numbers whose
differences are bounded by the covariant ones; the sum over pairs of sites of the cube
(`sum_sq_pairs_le`) gives the gap with no smallness of the field on single links. The length of a
lowest mode is a subsolution of the Laplacian of the cube with reflecting walls (`IsLow.sub_le`),
and the walk on the doubled torus bounds it by its mean square (`sub_le_three`). The changed mode is
compared with the old one by the least property of both.

## The constants at the values the hypotheses force

`36 m²` is the inverse gap; the lowest gap of the cube without a field is near `(π/m)²`, so the
number is about 360 times the true one. AGAINST THE QUANTITY IT STANDS BESIDE: an energy of a number
times `m²` times the sum of the squares of the plaquettes has to be below `m² / 4096`.

## The row

A least unit frame of a field on a cube is a gauge of the field; its uniqueness asks the field in
the norm of the fourth powers. The lowest mode is the least frame with the condition of the length
one at every site replaced by its mean: the problem is linear, and the gap gives existence,
uniqueness and the change with the field from the sum of the squares of the plaquettes alone.

## The controls

The field of units: the constant functions are the lowest modes, the energy is zero. The forged
claim puts one in the place of three in the bound of the largest value: a function of mean square
one is at most one everywhere only if its length is constant, which a curved field does not give. It
is refused.

## The field it works towards

The frames of a block step whose averages run over whole cubes, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`, for
the second hypothesis of the end theorem of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.LowestCovariantModesOfACube4D

noncomputable section

open Finset
open scoped Quaternion

/-! ## Section 1. Quaternions -/

theorem inner_eq_re (x y : ℍ) : inner ℝ x y = (x * star y).re := Quaternion.inner_def x y

theorem re_mul_comm (x y : ℍ) : (x * y).re = (y * x).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

theorem inner_eq_re' (x y : ℍ) : inner ℝ x y = (star x * y).re := by
  have h : star (star y * x) = star x * y := by rw [star_mul, star_star]
  rw [inner_eq_re, re_mul_comm, ← h, Quaternion.re_star]

theorem re_eq_inner_one (x : ℍ) : x.re = inner ℝ x (1 : ℍ) := by
  rw [inner_eq_re, star_one, mul_one]

theorem inner_mulR (x y c : ℍ) : inner ℝ (x * c) y = inner ℝ x (y * star c) := by
  rw [inner_eq_re, inner_eq_re, star_mul, star_star, mul_assoc]

theorem inner_mulL (x y c : ℍ) : inner ℝ (c * x) y = inner ℝ x (star c * y) := by
  rw [inner_eq_re', inner_eq_re', star_mul, mul_assoc]

theorem star_mul_self' (x : ℍ) : star x * x = (‖x‖ ^ 2) • (1 : ℍ) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq,
    ← Quaternion.coe_mul_eq_smul, mul_one]

theorem mul_star_self' (x : ℍ) : x * star x = (‖x‖ ^ 2) • (1 : ℍ) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
    ← Quaternion.coe_mul_eq_smul, mul_one]

theorem re_smul_one (r : ℝ) : (r • (1 : ℍ)).re = r := by simp

theorem inner_mul_self_left (e x : ℍ) : inner ℝ (e * x) x = e.re * ‖x‖ ^ 2 := by
  rw [inner_eq_re, mul_assoc, mul_star_self', mul_smul_comm, mul_one]
  simp [mul_comm]

theorem re_sub_one {e : ℍ} (he : ‖e‖ = 1) : (e - 1).re = -(‖e - 1‖ ^ 2 / 2) := by
  have h := norm_sub_sq_real e 1
  rw [← re_eq_inner_one, he, norm_one] at h
  have h1 : (e - 1).re = e.re - 1 := by simp
  rw [h1]
  linarith

/-! ## Section 2. Functions on a finite graph with a quaternion on every edge -/

/-- A finite graph: every edge has a first and a second end. -/
structure Net (B P : Type*) where
  /-- The first end. -/
  src : P → B
  /-- The second end. -/
  tgt : P → B

variable {B P : Type*} [Fintype B] [Fintype P] (Γ : Net B P) (a : P → ℍ)

/-- The covariant difference of a function along an edge. -/
def dl (φ : B → ℍ) (p : P) : ℍ := a p * φ (Γ.tgt p) - φ (Γ.src p)

/-- The covariant energy. -/
def en (φ : B → ℍ) : ℝ := ∑ p, ‖dl Γ a φ p‖ ^ 2

/-- The form of the covariant energy. -/
def bil (φ χ : B → ℍ) : ℝ := ∑ p, inner ℝ (dl Γ a φ p) (dl Γ a χ p)

/-- The sum of the squares of a function. -/
def sz (φ : B → ℍ) : ℝ := ∑ z, ‖φ z‖ ^ 2

/-- The quaternion product of two functions. -/
def hip (φ χ : B → ℍ) : ℍ := ∑ z, star (φ z) * χ z

/-- **`IsLow`.** A LOWEST COVARIANT MODE: a function of mean square one whose covariant energy is
    the least at this mean square. -/
def IsLow (φ : B → ℍ) : Prop :=
  sz φ = Fintype.card B ∧ ∀ χ : B → ℍ, en Γ a φ * sz χ ≤ en Γ a χ * sz φ

variable {Γ a} {φ χ η : B → ℍ}

omit [Fintype B] in
theorem en_nonneg (φ : B → ℍ) : 0 ≤ en Γ a φ := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sz_nonneg (φ : B → ℍ) : 0 ≤ sz φ := sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Fintype B] [Fintype P] in
theorem dl_add (φ χ : B → ℍ) (p : P) : dl Γ a (φ + χ) p = dl Γ a φ p + dl Γ a χ p := by
  simp only [dl, Pi.add_apply, mul_add]
  abel

omit [Fintype B] [Fintype P] in
theorem dl_mulR (φ : B → ℍ) (c : ℍ) (p : P) : dl Γ a (fun z ↦ φ z * c) p = dl Γ a φ p * c := by
  simp only [dl, sub_mul, mul_assoc]

omit [Fintype B] [Fintype P] in
theorem dl_smul (t : ℝ) (φ : B → ℍ) (p : P) : dl Γ a (t • φ) p = t • dl Γ a φ p := by
  simp only [dl, Pi.smul_apply, smul_sub, mul_smul_comm]

omit [Fintype B] in
theorem en_add (φ χ : B → ℍ) : en Γ a (φ + χ) = en Γ a φ + 2 * bil Γ a φ χ + en Γ a χ := by
  rw [en, en, en, bil, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by rw [dl_add, norm_add_sq_real]

omit [Fintype P] in
theorem sz_add (φ χ : B → ℍ) : sz (φ + χ) = sz φ + 2 * ∑ z, inner ℝ (φ z) (χ z) + sz χ := by
  rw [sz, sz, sz, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by rw [Pi.add_apply, norm_add_sq_real]

omit [Fintype B] in
theorem en_smul (t : ℝ) (φ : B → ℍ) : en Γ a (t • φ) = t ^ 2 * en Γ a φ := by
  rw [en, en, mul_sum]
  exact sum_congr rfl fun p _ ↦ by
    rw [dl_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

omit [Fintype P] in
theorem sz_smul (t : ℝ) (φ : B → ℍ) : sz (t • φ) = t ^ 2 * sz φ := by
  rw [sz, sz, mul_sum]
  exact sum_congr rfl fun p _ ↦ by
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

omit [Fintype B] in
theorem en_mulR (φ : B → ℍ) (c : ℍ) : en Γ a (fun z ↦ φ z * c) = ‖c‖ ^ 2 * en Γ a φ := by
  rw [en, en, mul_sum]
  exact sum_congr rfl fun p _ ↦ by rw [dl_mulR, norm_mul]; ring

omit [Fintype P] in
theorem sz_mulR (φ : B → ℍ) (c : ℍ) : sz (fun z ↦ φ z * c) = ‖c‖ ^ 2 * sz φ := by
  rw [sz, sz, mul_sum]
  exact sum_congr rfl fun p _ ↦ by rw [norm_mul]; ring

omit [Fintype B] in
theorem bil_smul (t : ℝ) (φ χ : B → ℍ) : bil Γ a φ (t • χ) = t * bil Γ a φ χ := by
  rw [bil, bil, mul_sum]
  exact sum_congr rfl fun p _ ↦ by rw [dl_smul, real_inner_smul_right]

omit [Fintype B] in
theorem bil_mulR (φ χ : B → ℍ) (c : ℍ) :
    bil Γ a (fun z ↦ φ z * c) χ = bil Γ a φ (fun z ↦ χ z * star c) := by
  rw [bil, bil]
  exact sum_congr rfl fun p _ ↦ by rw [dl_mulR, dl_mulR, inner_mulR]

omit [Fintype P] in
theorem re_hip (φ χ : B → ℍ) : (hip φ χ).re = ∑ z, inner ℝ (φ z) (χ z) := by
  rw [re_eq_inner_one, hip, sum_inner]
  exact sum_congr rfl fun z _ ↦ by rw [← re_eq_inner_one, inner_eq_re']

omit [Fintype P] in
theorem hip_mulR (φ χ : B → ℍ) (c : ℍ) : hip φ (fun z ↦ χ z * c) = hip φ χ * c := by
  rw [hip, hip, sum_mul]
  exact sum_congr rfl fun z _ ↦ by rw [mul_assoc]

omit [Fintype P] in
theorem hip_self (φ : B → ℍ) : hip φ φ = sz φ • (1 : ℍ) := by
  rw [hip, sz, sum_smul]
  exact sum_congr rfl fun z _ ↦ star_mul_self' _

theorem eq_zero_of_quadratic {p q : ℝ} (h : ∀ t : ℝ, 0 ≤ t * p + t ^ 2 * q) : p = 0 := by
  by_contra hp
  have hp' : p ≠ 0 := hp
  have h1 := h 1
  have h2 := h (-1)
  have hq : 0 < q := by
    rcases lt_or_gt_of_ne hp' with h' | h'
    · linarith
    · linarith
  have h3 := h (-(p / (2 * q)))
  have h4 : -(p / (2 * q)) * p + (-(p / (2 * q))) ^ 2 * q = -(p ^ 2 / (4 * q)) := by
    field_simp
    ring
  rw [h4] at h3
  have h5 : 0 < p ^ 2 / (4 * q) := by positivity
  linarith

/-- **THE EQUATION OF A LOWEST MODE**, tested with any function. -/
theorem IsLow.euler (h : IsLow Γ a φ) (χ : B → ℍ) :
    bil Γ a φ χ * sz φ = en Γ a φ * (hip φ χ).re := by
  have key : ∀ t : ℝ, 0 ≤ t * (2 * (bil Γ a φ χ * sz φ - en Γ a φ * (hip φ χ).re)) +
      t ^ 2 * (en Γ a χ * sz φ - en Γ a φ * sz χ) := by
    intro t
    have h1 := h.2 (φ + t • χ)
    have h2 : ∑ z, inner ℝ (φ z) ((t • χ) z) = t * (hip φ χ).re := by
      rw [re_hip, mul_sum]
      exact sum_congr rfl fun z _ ↦ by rw [Pi.smul_apply, real_inner_smul_right]
    rw [en_add, sz_add, en_smul, sz_smul, bil_smul, h2] at h1
    linarith
  have := eq_zero_of_quadratic key
  linarith

theorem IsLow.sz_pos [Nonempty B] (h : IsLow Γ a φ) : 0 < sz φ := by
  rw [h.1]
  exact_mod_cast Fintype.card_pos

/-- A function orthogonal to a lowest mode for the quaternion product is orthogonal to its right
    multiples for the form of the energy. -/
theorem IsLow.bil_eq_zero [Nonempty B] (h : IsLow Γ a φ) (hη : hip φ η = 0) (c : ℍ) :
    bil Γ a (fun z ↦ φ z * c) η = 0 := by
  have h1 := h.euler (fun z ↦ η z * star c)
  rw [hip_mulR, hη, zero_mul, Quaternion.re_zero, mul_zero] at h1
  rw [bil_mulR]
  exact (mul_eq_zero.mp h1).resolve_right h.sz_pos.ne'

omit [Fintype P] in
theorem sum_inner_eq_zero (hη : hip φ η = 0) (c : ℍ) : ∑ z, inner ℝ (φ z * c) (η z) = 0 := by
  have h : ∀ z, inner ℝ (φ z * c) (η z) = inner ℝ (φ z) (η z * star c) := fun z ↦ inner_mulR _ _ _
  rw [sum_congr rfl fun z _ ↦ h z, ← re_hip φ (fun z ↦ η z * star c), hip_mulR, hη, zero_mul,
    Quaternion.re_zero]

theorem IsLow.en_split [Nonempty B] (h : IsLow Γ a φ) (hη : hip φ η = 0) (c : ℍ) :
    en Γ a ((fun z ↦ φ z * c) + η) = ‖c‖ ^ 2 * en Γ a φ + en Γ a η := by
  rw [en_add, h.bil_eq_zero hη, en_mulR]
  ring

omit [Fintype P] in
theorem sz_split (hη : hip φ η = 0) (c : ℍ) :
    sz ((fun z ↦ φ z * c) + η) = ‖c‖ ^ 2 * sz φ + sz η := by
  rw [sz_add, sum_inner_eq_zero hη, sz_mulR]
  ring

/-- Every function is a right multiple of a function plus a function orthogonal to it. -/
theorem exists_split (hφ : 0 < sz φ) (χ : B → ℍ) :
    ∃ q : ℍ, ∃ η : B → ℍ, hip φ η = 0 ∧ χ = (fun z ↦ φ z * q) + η := by
  refine ⟨(sz φ)⁻¹ • hip φ χ, fun z ↦ χ z - φ z * ((sz φ)⁻¹ • hip φ χ), ?_, ?_⟩
  · have h1 : hip φ (fun z ↦ χ z - φ z * ((sz φ)⁻¹ • hip φ χ)) =
        hip φ χ - hip φ (fun z ↦ φ z * ((sz φ)⁻¹ • hip φ χ)) := by
      rw [hip, hip, hip, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ ↦ mul_sub _ _ _
    rw [h1, hip_mulR, hip_self, smul_mul_smul_comm, mul_inv_cancel₀ hφ.ne', one_mul, one_smul,
      sub_self]
  · funext z
    simp

/-! ## Section 3. The sum of the squares of the differences of a lowest mode against a function -/

theorem weight_algebra {p q D G C s t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsC : s ≤ C) (htC : t ≤ C) (h1 : |s - t| ≤ D)
    (h2 : |p - q| ≤ G) :
    1 / 4 * (p ^ 2 + q ^ 2) * D ^ 2 - 2 * C ^ 2 * G ^ 2 ≤
      1 / 2 * (p ^ 2 + q ^ 2) * D ^ 2 + 1 / 2 * ((p ^ 2 - q ^ 2) * (s ^ 2 - t ^ 2)) := by
  have hG : 0 ≤ G := (abs_nonneg _).trans h2
  have e1 : |p ^ 2 - q ^ 2| ≤ G * (p + q) := by
    rw [show p ^ 2 - q ^ 2 = (p - q) * (p + q) by ring, abs_mul, abs_of_nonneg (add_nonneg hp hq)]
    exact mul_le_mul_of_nonneg_right h2 (add_nonneg hp hq)
  have e2 : |s ^ 2 - t ^ 2| ≤ D * (2 * C) := by
    rw [show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul, abs_of_nonneg (add_nonneg hs ht)]
    exact mul_le_mul h1 (by linarith) (add_nonneg hs ht) hD
  have h3 : |(p ^ 2 - q ^ 2) * (s ^ 2 - t ^ 2)| ≤ G * (p + q) * (D * (2 * C)) := by
    rw [abs_mul]
    exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
  have h4 := (abs_le.mp h3).1
  nlinarith [sq_nonneg ((p + q) * D - 4 * C * G), sq_nonneg ((p - q) * D)]

theorem inner_weighted (x y : ℍ) (p q : ℝ) :
    inner ℝ (x - y) (p • x - q • y) =
      1 / 2 * (p + q) * ‖x - y‖ ^ 2 + 1 / 2 * ((p - q) * (‖x‖ ^ 2 - ‖y‖ ^ 2)) := by
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- **THE WEIGHT BOUND.** For a lowest mode that is bounded by `C` the sum of `|η|²` against the
    squares of its differences is at most a number times the energy of `η`. -/
theorem IsLow.weight_le [Nonempty B] (h : IsLow Γ a φ) (ha : ∀ p, ‖a p‖ = 1) {C : ℝ}
    (hC : ∀ z, ‖φ z‖ ≤ C) (η : B → ℍ) :
    ∑ p, (‖η (Γ.tgt p)‖ ^ 2 + ‖η (Γ.src p)‖ ^ 2) * ‖dl Γ a φ p‖ ^ 2 ≤
      4 * (en Γ a φ / sz φ) * C ^ 2 * sz η + 8 * C ^ 2 * en Γ a η := by
  set χ : B → ℍ := fun z ↦ (‖η z‖ ^ 2) • φ z with hχ
  have hs := h.sz_pos
  have h1 : bil Γ a φ χ = en Γ a φ / sz φ * (hip φ χ).re := by
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
    exact h.euler χ
  have h2 : (hip φ χ).re ≤ C ^ 2 * sz η := by
    rw [re_hip, sz, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    change inner ℝ (φ z) ((‖η z‖ ^ 2) • φ z) ≤ C ^ 2 * ‖η z‖ ^ 2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC z) 2)
      (sq_nonneg ‖η z‖)
    linarith
  have h3 : ∑ p, (1 / 4 * (‖η (Γ.tgt p)‖ ^ 2 + ‖η (Γ.src p)‖ ^ 2) * ‖dl Γ a φ p‖ ^ 2 -
      2 * C ^ 2 * ‖dl Γ a η p‖ ^ 2) ≤ bil Γ a φ χ := by
    rw [bil]
    refine sum_le_sum fun p _ ↦ ?_
    have e1 : dl Γ a χ p = (‖η (Γ.tgt p)‖ ^ 2) • (a p * φ (Γ.tgt p)) -
        (‖η (Γ.src p)‖ ^ 2) • φ (Γ.src p) := by
      change a p * ((‖η (Γ.tgt p)‖ ^ 2) • φ (Γ.tgt p)) - (‖η (Γ.src p)‖ ^ 2) • φ (Γ.src p) = _
      rw [mul_smul_comm]
    have e4 : dl Γ a φ p = a p * φ (Γ.tgt p) - φ (Γ.src p) := rfl
    have e2 : ‖a p * φ (Γ.tgt p)‖ = ‖φ (Γ.tgt p)‖ := by rw [norm_mul, ha, one_mul]
    have e3 : ‖a p * η (Γ.tgt p)‖ = ‖η (Γ.tgt p)‖ := by rw [norm_mul, ha, one_mul]
    rw [e1, e4, inner_weighted, e2]
    refine weight_algebra (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hC _) (hC _) ?_ ?_
    · rw [← e2]
      exact abs_norm_sub_norm_le _ _
    · rw [← e3, dl]
      exact abs_norm_sub_norm_le _ _
  have h4 : ∑ p, (1 / 4 * (‖η (Γ.tgt p)‖ ^ 2 + ‖η (Γ.src p)‖ ^ 2) * ‖dl Γ a φ p‖ ^ 2 -
      2 * C ^ 2 * ‖dl Γ a η p‖ ^ 2) =
      1 / 4 * ∑ p, (‖η (Γ.tgt p)‖ ^ 2 + ‖η (Γ.src p)‖ ^ 2) * ‖dl Γ a φ p‖ ^ 2 -
        2 * C ^ 2 * en Γ a η := by
    rw [sum_sub_distrib, en, mul_sum, mul_sum]
    congr 1
    exact sum_congr rfl fun p _ ↦ by ring
  have h5 : en Γ a φ / sz φ * (hip φ χ).re ≤ en Γ a φ / sz φ * (C ^ 2 * sz η) :=
    mul_le_mul_of_nonneg_left h2 (div_nonneg (en_nonneg _) hs.le)
  rw [h4, h1] at h3
  linarith

/-! ## Section 4. The lowest mode moves little when the quaternions on the edges move little -/

theorem sum_mul_mul_le (u v : P → ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hu : ∑ p, u p ^ 2 ≤ A ^ 2) (hv : ∑ p, v p ^ 2 ≤ D ^ 2) : ∑ p, u p * v p ≤ A * D := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  have h1 : (∑ p, u p * v p) ^ 2 ≤ (A * D) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul hu hv (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg A))
  exact le_of_sq_le_sq h1 (mul_nonneg hA hD)

/-- The part of the change of the energy that is linear in the change `e - 1`. -/
def moved (Γ : Net B P) (a e : P → ℍ) (φ χ : B → ℍ) : ℝ :=
  ∑ p, inner ℝ ((e p - 1) * (a p * φ (Γ.tgt p))) (χ (Γ.src p))

omit [Fintype B] in
theorem en_sub_en (e : P → ℍ) (he : ∀ p, ‖e p‖ = 1) (φ : B → ℍ) :
    en Γ a φ - en Γ (fun p ↦ e p * a p) φ = 2 * moved Γ a e φ φ := by
  rw [en, en, moved, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have e1 : dl Γ (fun p ↦ e p * a p) φ p = e p * (a p * φ (Γ.tgt p)) - φ (Γ.src p) := by
    change e p * a p * φ (Γ.tgt p) - φ (Γ.src p) = _
    rw [mul_assoc]
  have e2 : dl Γ a φ p = a p * φ (Γ.tgt p) - φ (Γ.src p) := rfl
  rw [e1, e2, norm_sub_sq_real, norm_sub_sq_real, norm_mul (e p), he, one_mul, sub_mul, one_mul,
    inner_sub_left]
  ring

omit [Fintype B] in
theorem moved_expand (e : P → ℍ) (φ η : B → ℍ) (t : ℝ) :
    moved Γ a e (t • φ + η) (t • φ + η) = t ^ 2 * moved Γ a e φ φ +
      t * (moved Γ a e φ η + moved Γ a e η φ) + moved Γ a e η η := by
  simp only [moved]
  rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem inner_step (e x y d v : ℍ) (hd : d = x - y) :
    inner ℝ ((e - 1) * x) v = inner ℝ ((e - 1) * d) v + inner ℝ ((e - 1) * y) v := by
  rw [hd, ← inner_add_left, ← mul_add, sub_add_cancel]

theorem abs_inner_mul_le (e d v : ℍ) : |inner ℝ (e * d) v| ≤ ‖e‖ * ‖d‖ * ‖v‖ := by
  rw [← norm_mul]
  exact abs_real_inner_le_norm _ _

theorem abs_inner_self_le {e : ℍ} (he : ‖e‖ = 1) (v : ℍ) :
    |inner ℝ ((e - 1) * v) v| ≤ ‖e - 1‖ ^ 2 / 2 * ‖v‖ ^ 2 := by
  rw [inner_mul_self_left, re_sub_one he, abs_mul, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]

theorem abs_inner_pair_le {e : ℍ} (he : ‖e‖ = 1) (v w : ℍ) :
    |inner ℝ ((e - 1) * v) w + inner ℝ ((e - 1) * w) v| ≤ ‖e - 1‖ ^ 2 * (‖v‖ * ‖w‖) := by
  have h1 : inner ℝ ((e - 1) * v) w + inner ℝ ((e - 1) * w) v =
      2 * (e - 1).re * inner ℝ v w := by
    have h2 : inner ℝ ((e - 1) * w) v = inner ℝ (star (e - 1) * v) w := by
      rw [inner_mulL, real_inner_comm]
    have h3 : (e - 1) + star (e - 1) = (2 * (e - 1).re) • (1 : ℍ) := by
      rw [Quaternion.self_add_star', ← Quaternion.coe_mul_eq_smul, mul_one]
    rw [h2, ← inner_add_left, ← add_mul, h3, smul_mul_assoc, one_mul, real_inner_smul_left]
  rw [h1, re_sub_one he, show 2 * -(‖e - 1‖ ^ 2 / 2) = -(‖e - 1‖ ^ 2) by ring, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)

section Stability

variable [Nonempty B] {C g κ M : ℝ} {e : P → ℍ}

omit [Fintype B] [Nonempty B] in
theorem abs_moved_self_le (he : ∀ p, ‖e p‖ = 1) (hC0 : 0 ≤ C) (hC : ∀ z, ‖φ z‖ ≤ C) (hM0 : 0 ≤ M)
    (hM : ∑ p, ‖e p - 1‖ ^ 2 ≤ M ^ 2) :
    |moved Γ a e φ φ| ≤ C ^ 2 * M ^ 2 / 2 + C * M * √(en Γ a φ) := by
  have h1 : |moved Γ a e φ φ| ≤ ∑ p, (‖e p - 1‖ * (C * ‖dl Γ a φ p‖) +
      C ^ 2 / 2 * ‖e p - 1‖ ^ 2) := by
    rw [moved]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [inner_step (e p) (a p * φ (Γ.tgt p)) (φ (Γ.src p)) (dl Γ a φ p) _ rfl]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_inner_mul_le _ _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hC (Γ.src p))
        (mul_nonneg (norm_nonneg (e p - 1)) (norm_nonneg (dl Γ a φ p)))
      linarith
    · refine (abs_inner_self_le (he p) _).trans ?_
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC (Γ.src p)) 2)
        (by positivity : 0 ≤ ‖e p - 1‖ ^ 2 / 2)
      linarith
  have h2 : ∑ p, ‖e p - 1‖ * (C * ‖dl Γ a φ p‖) ≤ M * (C * √(en Γ a φ)) := by
    refine sum_mul_mul_le _ _ hM0 (by positivity) hM ?_
    rw [mul_pow, Real.sq_sqrt (en_nonneg _), en, mul_sum]
    exact le_of_eq (sum_congr rfl fun p _ ↦ mul_pow _ _ _)
  rw [sum_add_distrib, ← mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ C ^ 2 / 2)
  linarith

/-- The sum of the squares of `η` against the differences of the lowest mode. -/
theorem IsLow.stable_weight (h : IsLow Γ a φ) (ha : ∀ p, ‖a p‖ = 1) (hC : ∀ z, ‖φ z‖ ≤ C)
    (hl : en Γ a φ * g ≤ sz φ / 2) {X : ℝ} (hX2 : X ^ 2 = en Γ a η)
    (hgap : sz η ≤ g * X ^ 2) :
    ∑ p, (‖dl Γ a φ p‖ * ‖η (Γ.src p)‖) ^ 2 ≤ (16 / 5 * C * X) ^ 2 := by
  have hs := h.sz_pos
  have h6 := h.weight_le ha hC η
  have h7 : ∑ p, (‖dl Γ a φ p‖ * ‖η (Γ.src p)‖) ^ 2 ≤
      ∑ p, (‖η (Γ.tgt p)‖ ^ 2 + ‖η (Γ.src p)‖ ^ 2) * ‖dl Γ a φ p‖ ^ 2 :=
    sum_le_sum fun p _ ↦ by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have h8 : en Γ a φ / sz φ * sz η ≤ X ^ 2 / 2 := by
    calc en Γ a φ / sz φ * sz η ≤ en Γ a φ / sz φ * (g * X ^ 2) :=
          mul_le_mul_of_nonneg_left hgap (div_nonneg (en_nonneg _) hs.le)
      _ = en Γ a φ * g / sz φ * X ^ 2 := by ring
      _ ≤ 1 / 2 * X ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_le_iff₀ hs]
          linarith
      _ = X ^ 2 / 2 := by ring
  rw [← hX2] at h6
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * C ^ 2)
  have h10 : 0 ≤ C ^ 2 * X ^ 2 := by positivity
  refine h7.trans (h6.trans ?_)
  have h11 : (16 / 5 * C * X) ^ 2 = 256 / 25 * (C ^ 2 * X ^ 2) := by ring
  have h12 : 4 * (en Γ a φ / sz φ) * C ^ 2 * sz η =
      4 * C ^ 2 * (en Γ a φ / sz φ * sz η) := by ring
  have h13 : 4 * C ^ 2 * (X ^ 2 / 2) = 2 * (C ^ 2 * X ^ 2) := by ring
  have h14 : 8 * C ^ 2 * X ^ 2 = 8 * (C ^ 2 * X ^ 2) := by ring
  rw [h11, h12, h14]
  rw [h13] at h9
  linarith

omit [Fintype B] [Nonempty B] in
/-- The part of the change of the energy that is linear in the change and in `η`. -/
theorem stable_cross (he : ∀ p, ‖e p‖ = 1) (hC0 : 0 ≤ C) (hC : ∀ z, ‖φ z‖ ≤ C) (hκ0 : 0 ≤ κ)
    (hκ : ∀ p, ‖e p - 1‖ ≤ κ) (hM0 : 0 ≤ M) (hM : ∑ p, ‖e p - 1‖ ^ 2 ≤ M ^ 2)
    (h1 : κ * √g ≤ 1 / 32) {X : ℝ} (hX0 : 0 ≤ X) (hX2 : X ^ 2 = en Γ a η)
    (hsrc : ∑ p, ‖η (Γ.src p)‖ ^ 2 ≤ (2 * (√g * X)) ^ 2)
    (hw : ∑ p, (‖dl Γ a φ p‖ * ‖η (Γ.src p)‖) ^ 2 ≤ (16 / 5 * C * X) ^ 2) :
    |moved Γ a e φ η + moved Γ a e η φ| ≤ C * M * X * (43 / 10) := by
  have h6 : |moved Γ a e φ η + moved Γ a e η φ| ≤
      ∑ p, (‖e p - 1‖ * (‖dl Γ a φ p‖ * ‖η (Γ.src p)‖) +
        ‖e p - 1‖ * (C * ‖dl Γ a η p‖) + ‖e p - 1‖ * (κ * C * ‖η (Γ.src p)‖)) := by
    rw [moved, moved, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [inner_step (e p) (a p * φ (Γ.tgt p)) (φ (Γ.src p)) (dl Γ a φ p) _ rfl,
      inner_step (e p) (a p * η (Γ.tgt p)) (η (Γ.src p)) (dl Γ a η p) _ rfl]
    have q1 := abs_inner_mul_le (e p - 1) (dl Γ a φ p) (η (Γ.src p))
    have q2 := abs_inner_mul_le (e p - 1) (dl Γ a η p) (φ (Γ.src p))
    have q3 := abs_inner_pair_le (he p) (φ (Γ.src p)) (η (Γ.src p))
    have q4 : ‖e p - 1‖ * ‖dl Γ a η p‖ * ‖φ (Γ.src p)‖ ≤ ‖e p - 1‖ * ‖dl Γ a η p‖ * C :=
      mul_le_mul_of_nonneg_left (hC _) (by positivity)
    have q5 : ‖e p - 1‖ ^ 2 * (‖φ (Γ.src p)‖ * ‖η (Γ.src p)‖) ≤
        ‖e p - 1‖ * (κ * C * ‖η (Γ.src p)‖) := by
      calc ‖e p - 1‖ ^ 2 * (‖φ (Γ.src p)‖ * ‖η (Γ.src p)‖)
          = ‖e p - 1‖ * (‖e p - 1‖ * ‖φ (Γ.src p)‖ * ‖η (Γ.src p)‖) := by ring
        _ ≤ ‖e p - 1‖ * (κ * C * ‖η (Γ.src p)‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hκ p) (hC _) (norm_nonneg _) hκ0) (norm_nonneg _)
    rw [abs_le] at q1 q2 q3 ⊢
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
  have r1 : ∑ p, ‖e p - 1‖ * (‖dl Γ a φ p‖ * ‖η (Γ.src p)‖) ≤ M * (16 / 5 * C * X) :=
    sum_mul_mul_le _ _ hM0 (by positivity) hM hw
  have r2 : ∑ p, ‖e p - 1‖ * (C * ‖dl Γ a η p‖) ≤ M * (C * X) := by
    refine sum_mul_mul_le _ _ hM0 (by positivity) hM ?_
    rw [mul_pow, hX2, en, mul_sum]
    exact le_of_eq (sum_congr rfl fun p _ ↦ mul_pow _ _ _)
  have r3 : ∑ p, ‖e p - 1‖ * (κ * C * ‖η (Γ.src p)‖) ≤ M * (κ * C * (2 * (√g * X))) := by
    refine sum_mul_mul_le _ _ hM0 (by positivity) hM ?_
    rw [mul_pow (κ * C)]
    calc ∑ p, (κ * C * ‖η (Γ.src p)‖) ^ 2 = (κ * C) ^ 2 * ∑ p, ‖η (Γ.src p)‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ ↦ mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsrc (sq_nonneg _)
  rw [sum_add_distrib, sum_add_distrib] at h6
  have r4 : M * (κ * C * (2 * (√g * X))) ≤ C * M * X * (1 / 16) := by
    calc M * (κ * C * (2 * (√g * X))) = C * M * X * (2 * (κ * √g)) := by ring
      _ ≤ C * M * X * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r5 : 0 ≤ C * M * X := by positivity
  linarith

omit [Fintype B] [Nonempty B] in
/-- The part of the change of the energy that is linear in the change and quadratic in `η`. -/
theorem stable_self (he : ∀ p, ‖e p‖ = 1) (hκ0 : 0 ≤ κ) (hκ : ∀ p, ‖e p - 1‖ ≤ κ)
    (h1 : κ * √g ≤ 1 / 32) {X : ℝ} (hX0 : 0 ≤ X) (hX2 : X ^ 2 = en Γ a η)
    (hsrc : ∑ p, ‖η (Γ.src p)‖ ^ 2 ≤ (2 * (√g * X)) ^ 2) :
    |moved Γ a e η η| ≤ X ^ 2 * (13 / 200) := by
  have h6 : |moved Γ a e η η| ≤ ∑ p, (κ * (‖dl Γ a η p‖ * ‖η (Γ.src p)‖) +
      κ ^ 2 / 2 * ‖η (Γ.src p)‖ ^ 2) := by
    rw [moved]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [inner_step (e p) (a p * η (Γ.tgt p)) (η (Γ.src p)) (dl Γ a η p) _ rfl]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_inner_mul_le _ _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hκ p) (by positivity)
    · refine (abs_inner_self_le (he p) _).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hκ p) 2) (by norm_num))
        (sq_nonneg _)
  have r1 : ∑ p, ‖dl Γ a η p‖ * ‖η (Γ.src p)‖ ≤ X * (2 * (√g * X)) := by
    refine sum_mul_mul_le _ _ hX0 (by positivity) ?_ hsrc
    rw [hX2]
    exact le_rfl
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h6
  have r2 := mul_le_mul_of_nonneg_left r1 hκ0
  have r3 := mul_le_mul_of_nonneg_left hsrc (by positivity : 0 ≤ κ ^ 2 / 2)
  have r4 : 0 ≤ κ * √g := by positivity
  have r5 : (κ * √g) ^ 2 ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ r4 h1 2
  have r6 : κ * (X * (2 * (√g * X))) = 2 * (κ * √g) * X ^ 2 := by ring
  have r7 : κ ^ 2 / 2 * (2 * (√g * X)) ^ 2 = 2 * (κ * √g) ^ 2 * X ^ 2 := by ring
  rw [r6] at r2
  rw [r7] at r3
  have r8 : 0 ≤ X ^ 2 := sq_nonneg _
  have r9 := mul_le_mul_of_nonneg_right h1 r8
  have r10 := mul_le_mul_of_nonneg_right r5 r8
  linarith

/-- **STABILITY OF THE LOWEST MODE.** Let `φ` be a lowest mode, bounded by `C`, with a gap `1 / g`
    above it, and let `χ` have the same mean square and no more energy than `φ` after the
    quaternions on the edges were changed by the factors `e`. Then up to a constant unit quaternion
    on the right `χ` is a number in `[0, 1]` times `φ` plus a function orthogonal to `φ` whose
    energy is at most the square of `28 C M`, `M` the square norm of `e - 1`. -/
theorem IsLow.stable (h : IsLow Γ a φ) (ha : ∀ p, ‖a p‖ = 1)
    (hdeg : ∀ η : B → ℍ, ∑ p, ‖η (Γ.src p)‖ ^ 2 ≤ 4 * sz η) (hC1 : 1 ≤ C) (hC : ∀ z, ‖φ z‖ ≤ C)
    (hg0 : 0 ≤ g) (hg : ∀ η, hip φ η = 0 → sz η ≤ g * en Γ a η) (hl : en Γ a φ * g ≤ sz φ / 2)
    (he : ∀ p, ‖e p‖ = 1) (hκ0 : 0 ≤ κ) (hκ : ∀ p, ‖e p - 1‖ ≤ κ) (hM0 : 0 ≤ M)
    (hM : ∑ p, ‖e p - 1‖ ^ 2 ≤ M ^ 2) (h1 : κ * √g ≤ 1 / 32)
    (h2 : g * (C ^ 2 * M ^ 2 / 2 + C * M * √(en Γ a φ)) ≤ sz φ / 32)
    (hχ : sz χ = sz φ)
    (hen : en Γ (fun p ↦ e p * a p) χ ≤ en Γ (fun p ↦ e p * a p) φ) :
    ∃ c : ℍ, ‖c‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ η : B → ℍ, hip φ η = 0 ∧
      (fun z ↦ χ z * c) = t • φ + η ∧ (1 - t ^ 2) * sz φ = sz η ∧
        √(en Γ a η) ≤ 28 * C * M := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hs := h.sz_pos
  obtain ⟨q, η₀, hη₀, hq⟩ := exists_split hs χ
  -- the constant on the right
  obtain ⟨c, hc, hqc⟩ : ∃ c : ℍ, ‖c‖ = 1 ∧ q * c = ‖q‖ • (1 : ℍ) := by
    by_cases h0 : q = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      refine ⟨‖q‖⁻¹ • star q, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, norm_star, inv_mul_cancel₀ hn]
      · rw [mul_smul_comm, mul_star_self', smul_smul]
        congr 1
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  set t : ℝ := ‖q‖ with ht
  set η : B → ℍ := fun z ↦ η₀ z * c with hηdef
  have hη : hip φ η = 0 := by rw [hηdef, hip_mulR, hη₀, zero_mul]
  have e1 : (fun z ↦ χ z * c) = t • φ + η := by
    funext z
    have h3 : χ z = φ z * q + η₀ z := congrFun hq z
    change χ z * c = t • φ z + η₀ z * c
    rw [h3, add_mul, mul_assoc, hqc, mul_smul_comm, mul_one]
  have e2 : t • φ + η = (fun z ↦ φ z * (t • (1 : ℍ))) + η := by
    funext z
    change t • φ z + η z = φ z * (t • (1 : ℍ)) + η z
    rw [mul_smul_comm, mul_one]
  have hnt : ‖t • (1 : ℍ)‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  have hsz : t ^ 2 * sz φ + sz η = sz φ := by
    rw [← hnt, ← sz_split hη, ← e2, ← e1, sz_mulR, hc, hχ]
    ring
  have hszη := sz_nonneg η
  have ht0 : 0 ≤ t := norm_nonneg q
  have ht2 : t ^ 2 ≤ 1 := by
    by_contra! h'
    have := mul_pos (sub_pos.mpr h') hs
    linarith
  have ht1 : t ≤ 1 := by nlinarith
  refine ⟨c, hc, t, ht0, ht1, η, hη, e1, by linarith, ?_⟩
  -- the energies
  set X : ℝ := √(en Γ a η) with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = en Γ a η := Real.sq_sqrt (en_nonneg _)
  have hgap : sz η ≤ g * X ^ 2 := by rw [hX2]; exact hg η hη
  have hsg : √g ^ 2 = g := Real.sq_sqrt hg0
  have hsg0 : 0 ≤ √g := Real.sqrt_nonneg _
  have hen1 : en Γ a (t • φ + η) = t ^ 2 * en Γ a φ + X ^ 2 := by
    rw [e2, h.en_split hη, hnt, hX2]
  have hen2 : en Γ (fun p ↦ e p * a p) (t • φ + η) ≤ en Γ (fun p ↦ e p * a p) φ := by
    rw [← e1, en_mulR, hc]
    linarith
  have h3 := en_sub_en (Γ := Γ) (a := a) e he (t • φ + η)
  have h4 := en_sub_en (Γ := Γ) (a := a) e he φ
  rw [moved_expand, hen1] at h3
  have h5 : (1 - t ^ 2) * en Γ a φ ≤ X ^ 2 / 2 := by
    have h6 : (1 - t ^ 2) * sz φ ≤ g * X ^ 2 := by linarith
    have h7 : (1 - t ^ 2) * en Γ a φ * sz φ ≤ X ^ 2 / 2 * sz φ := by
      calc (1 - t ^ 2) * en Γ a φ * sz φ = (1 - t ^ 2) * sz φ * en Γ a φ := by ring
        _ ≤ g * X ^ 2 * en Γ a φ := mul_le_mul_of_nonneg_right h6 (en_nonneg _)
        _ = en Γ a φ * g * X ^ 2 := by ring
        _ ≤ sz φ / 2 * X ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
        _ = X ^ 2 / 2 * sz φ := by ring
    exact le_of_mul_le_mul_right h7 hs
  -- the three parts
  have hself := abs_moved_self_le (Γ := Γ) (a := a) he hC0 hC hM0 hM
  have p1 : (1 - t ^ 2) * |moved Γ a e φ φ| ≤ X ^ 2 / 32 := by
    have h6 : (1 - t ^ 2) * sz φ ≤ g * X ^ 2 := by linarith
    have h7 : (1 - t ^ 2) * |moved Γ a e φ φ| * sz φ ≤ X ^ 2 / 32 * sz φ := by
      calc (1 - t ^ 2) * |moved Γ a e φ φ| * sz φ
          = (1 - t ^ 2) * sz φ * |moved Γ a e φ φ| := by ring
        _ ≤ g * X ^ 2 * (C ^ 2 * M ^ 2 / 2 + C * M * √(en Γ a φ)) :=
            mul_le_mul h6 hself (abs_nonneg _) (by positivity)
        _ = g * (C ^ 2 * M ^ 2 / 2 + C * M * √(en Γ a φ)) * X ^ 2 := by ring
        _ ≤ sz φ / 32 * X ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = X ^ 2 / 32 * sz φ := by ring
    exact le_of_mul_le_mul_right h7 hs
  have hsrc : ∑ p, ‖η (Γ.src p)‖ ^ 2 ≤ (2 * (√g * X)) ^ 2 := by
    refine (hdeg η).trans ?_
    calc 4 * sz η ≤ 4 * (g * X ^ 2) := by linarith
      _ = (2 * (√g * X)) ^ 2 := by rw [mul_pow, mul_pow, hsg]; ring
  have hw := h.stable_weight ha hC hl hX2 hgap
  have p2 := stable_cross he hC0 hC hκ0 hκ hM0 hM h1 hX0 hX2 hsrc hw
  have p3 := stable_self he hκ0 hκ h1 hX0 hX2 hsrc
  -- the end
  have q1 := (abs_le.mp hself).1
  have q2 : t * (moved Γ a e φ η + moved Γ a e η φ) ≤ C * M * X * (43 / 10) := by
    calc t * (moved Γ a e φ η + moved Γ a e η φ)
        ≤ t * |moved Γ a e φ η + moved Γ a e η φ| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0
      _ ≤ 1 * |moved Γ a e φ η + moved Γ a e η φ| :=
          mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact p2
  have q3 := (le_abs_self _).trans p3
  have q4 : (t ^ 2 - 1) * moved Γ a e φ φ ≤ X ^ 2 / 32 := by
    have h6 : (t ^ 2 - 1) * moved Γ a e φ φ ≤ (1 - t ^ 2) * |moved Γ a e φ φ| := by
      have h8 : 0 ≤ 1 - t ^ 2 := by linarith
      have h7 := mul_le_mul_of_nonneg_left (neg_le_abs (moved Γ a e φ φ)) h8
      linarith
    exact h6.trans p1
  have q5 : X ^ 2 * (123 / 400) ≤ C * M * X * (43 / 5) := by linarith
  by_cases hX00 : X = 0
  · rw [hX00]
    positivity
  · have hXpos : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hX00)
    have q6 : X * (123 / 400) ≤ C * M * (43 / 5) := by
      have : X * (X * (123 / 400)) ≤ X * (C * M * (43 / 5)) := by linarith
      exact le_of_mul_le_mul_left this hXpos
    have : 0 ≤ C * M := by positivity
    linarith

end Stability

end

noncomputable section

open Finset
open scoped Quaternion

/-! ## Section 5. A cube of `m` sites a side: sums over pairs of sites -/

/-- The sites of a cube with `m` sites a side. -/
abbrev Bx (m : ℕ) := Fin 4 → Fin m

variable {m : ℕ}

/-- The next number, where the last one is its own next one. -/
def sc (c : Fin m) : Fin m := if h : c.val + 1 < m then ⟨c.val + 1, h⟩ else c

/-- The graph of the cube: from every site one edge in each of the four directions, which at the
    last site of a line leads back to it. -/
def boxNet (m : ℕ) : Net (Bx m) (Bx m × Fin 4) where
  src p := p.1
  tgt p := Function.update p.1 p.2 (sc (p.1 p.2))

variable {E : Type*} [NormedAddCommGroup E]

theorem norm_sub_le_sum_sc (h : Fin m → E) (a b : Fin m) :
    ‖h a - h b‖ ≤ ∑ c, ‖h (sc c) - h c‖ := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev]
    exact this b a ((le_total a b).resolve_left hab)
  have hm : 0 < m := a.pos
  obtain ⟨H, hH⟩ : ∃ H : ℕ → E, ∀ (n : ℕ) (c : Fin m), min n (m - 1) = c.val → H n = h c :=
    ⟨fun n ↦ h ⟨min n (m - 1), by omega⟩, fun n c hc ↦ congrArg h (Fin.ext hc)⟩
  have h0 : ∀ c : Fin m, H c.val = h c := fun c ↦ hH _ c (by have := c.isLt; omega)
  have hS : ∀ c : Fin m, H (c.val + 1) = h (sc c) := by
    intro c
    refine hH _ _ ?_
    have := c.isLt
    unfold sc
    split_ifs with hc
    · change min (c.val + 1) (m - 1) = c.val + 1
      omega
    · omega
  have h1 := dist_le_Ico_sum_dist H (show a.val ≤ b.val from hab)
  rw [h0 a, h0 b, dist_eq_norm] at h1
  refine h1.trans ?_
  calc ∑ i ∈ Finset.Ico a.val b.val, dist (H i) (H (i + 1))
      ≤ ∑ i ∈ Finset.range m, dist (H i) (H (i + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_range]
          have := b.isLt
          omega) fun _ _ _ ↦ dist_nonneg
    _ = ∑ c : Fin m, dist (H c.val) (H (c.val + 1)) := Finset.sum_range _
    _ = ∑ c, ‖h (sc c) - h c‖ := Finset.sum_congr rfl fun c _ ↦ by
        rw [h0, hS, dist_eq_norm, norm_sub_rev]

/-- Summing over one more value of a coordinate counts every site `m` times. -/
theorem sum_sum_update (i : Fin 4) (F : Bx m → ℝ) :
    ∑ z, ∑ c, F (Function.update z i c) = m * ∑ z, F z := by
  have hσ : Function.Involutive (fun p : Bx m × Fin m ↦
      ((Function.update p.1 i p.2, p.1 i) : Bx m × Fin m)) := by
    rintro ⟨z, c⟩
    simp only [Function.update_idem, Function.update_self, Function.update_eq_self]
  have h := Equiv.sum_comp hσ.toPerm (fun p : Bx m × Fin m ↦ F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- The site that has the first `j` coordinates of `z'` and the others of `z`. -/
def mix (j : ℕ) (z z' : Bx m) : Bx m := fun i ↦ if i.val < j then z' i else z i

theorem mix_zero (z z' : Bx m) : mix 0 z z' = z := by
  funext i
  simp [mix]

theorem mix_four (z z' : Bx m) : mix 4 z z' = z' := by
  funext i
  exact ite_eq_left i.isLt

theorem mix_succ (i : Fin 4) (z z' : Bx m) :
    mix (i.val + 1) z z' = Function.update (mix i.val z z') i (z' i) := by
  funext l
  by_cases h : l = i
  · subst h
    simp [mix]
  · have h1 : l.val ≠ i.val := fun h' ↦ h (Fin.ext h')
    rw [Function.update_of_ne h]
    unfold mix
    by_cases h2 : l.val < i.val
    · rw [ite_eq_left h2, ite_eq_left (show l.val < i.val + 1 by omega)]
    · rw [ite_eq_right h2, ite_eq_right (show ¬l.val < i.val + 1 by omega)]

theorem mix_self (i : Fin 4) (z z' : Bx m) :
    mix i.val z z' = Function.update (mix i.val z z') i (z i) := by
  funext l
  by_cases h : l = i
  · subst h
    simp [mix]
  · rw [Function.update_of_ne h]

theorem sum_sum_mix (j : ℕ) (F : Bx m → ℝ) :
    ∑ z, ∑ z', F (mix j z z') = Fintype.card (Bx m) * ∑ z, F z := by
  have hσ : Function.Involutive (fun p : Bx m × Bx m ↦
      ((mix j p.1 p.2, mix j p.2 p.1) : Bx m × Bx m)) := by
    rintro ⟨z, z'⟩
    refine Prod.ext ?_ ?_ <;> (funext l; by_cases h : l.val < j <;> simp [mix, h])
  have h := Equiv.sum_comp hσ.toPerm (fun p : Bx m × Bx m ↦ F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- The sum of the steps of a function along the line of the axis `i` through a site. -/
def lineVar (g : Bx m → E) (i : Fin 4) (z : Bx m) : ℝ :=
  ∑ c, ‖g ((boxNet m).tgt (Function.update z i c, i)) - g (Function.update z i c)‖

theorem lineVar_nonneg (g : Bx m → E) (i : Fin 4) (z : Bx m) : 0 ≤ lineVar g i z :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

theorem norm_update_sub_le (g : Bx m → E) (i : Fin 4) (z : Bx m) (a b : Fin m) :
    ‖g (Function.update z i a) - g (Function.update z i b)‖ ≤ lineVar g i z := by
  refine (norm_sub_le_sum_sc (fun c ↦ g (Function.update z i c)) a b).trans (le_of_eq ?_)
  refine sum_congr rfl fun c _ ↦ ?_
  have h : (boxNet m).tgt (Function.update z i c, i) = Function.update z i (sc c) := by
    change Function.update (Function.update z i c) i (sc (Function.update z i c i)) = _
    rw [Function.update_idem, Function.update_self]
  rw [h]

theorem norm_sub_le_lineVar (g : Bx m → E) (z z' : Bx m) :
    ‖g z - g z'‖ ≤ ∑ i : Fin 4, lineVar g i (mix i.val z z') := by
  have h := dist_le_range_sum_dist (fun j ↦ g (mix j z z')) 4
  rw [mix_zero, mix_four, dist_eq_norm] at h
  refine h.trans ?_
  rw [Finset.sum_range]
  refine sum_le_sum fun i _ ↦ ?_
  rw [dist_eq_norm]
  calc ‖g (mix i.val z z') - g (mix (i.val + 1) z z')‖
      = ‖g (Function.update (mix i.val z z') i (z i)) -
          g (Function.update (mix i.val z z') i (z' i))‖ := by rw [← mix_self, ← mix_succ]
    _ ≤ _ := norm_update_sub_le g i _ _ _

theorem sum_lineVar (g : Bx m → E) (i : Fin 4) :
    ∑ z, lineVar g i z = m * ∑ z, ‖g ((boxNet m).tgt (z, i)) - g z‖ :=
  sum_sum_update i fun z ↦ ‖g ((boxNet m).tgt (z, i)) - g z‖

theorem sum_sq_lineVar_le (g : Bx m → E) (i : Fin 4) :
    ∑ z, lineVar g i z ^ 2 ≤ (m : ℝ) ^ 2 * ∑ z, ‖g ((boxNet m).tgt (z, i)) - g z‖ ^ 2 := by
  have h : ∀ z, lineVar g i z ^ 2 ≤
      m * ∑ c, ‖g ((boxNet m).tgt (Function.update z i c, i)) - g (Function.update z i c)‖ ^ 2 := by
    intro z
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m)))
      (f := fun c ↦ ‖g ((boxNet m).tgt (Function.update z i c, i)) - g (Function.update z i c)‖)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  refine (sum_le_sum fun z _ ↦ h z).trans (le_of_eq ?_)
  rw [← mul_sum, sum_sum_update i fun z ↦ ‖g ((boxNet m).tgt (z, i)) - g z‖ ^ 2]
  ring

theorem sum_swap (f : Bx m → Bx m → Fin 4 → ℝ) :
    ∑ z, ∑ z', ∑ i, f z z' i = ∑ i, ∑ z, ∑ z', f z z' i :=
  (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm

/-- **SUMS OVER PAIRS OF SITES, FIRST POWERS.** -/
theorem sum_pairs_le (g : Bx m → E) :
    ∑ z, ∑ z', ‖g z - g z'‖ ≤ Fintype.card (Bx m) *
      (m * ∑ p : Bx m × Fin 4, ‖g ((boxNet m).tgt p) - g ((boxNet m).src p)‖) := by
  calc ∑ z, ∑ z', ‖g z - g z'‖ ≤ ∑ z, ∑ z', ∑ i : Fin 4, lineVar g i (mix i.val z z') :=
        sum_le_sum fun z _ ↦ sum_le_sum fun z' _ ↦ norm_sub_le_lineVar g z z'
    _ = ∑ i : Fin 4, ∑ z, ∑ z', lineVar g i (mix i.val z z') :=
        sum_swap fun z z' i ↦ lineVar g i (mix i.val z z')
    _ = ∑ i : Fin 4, Fintype.card (Bx m) * (m * ∑ z, ‖g ((boxNet m).tgt (z, i)) - g z‖) :=
        sum_congr rfl fun i _ ↦ by rw [sum_sum_mix, sum_lineVar]
    _ = _ := by
        rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type, sum_comm]
        rfl

/-- **SUMS OVER PAIRS OF SITES, SQUARES.** -/
theorem sum_sq_pairs_le (g : Bx m → E) :
    ∑ z, ∑ z', ‖g z - g z'‖ ^ 2 ≤ Fintype.card (Bx m) *
      (4 * (m : ℝ) ^ 2 * ∑ p : Bx m × Fin 4,
        ‖g ((boxNet m).tgt p) - g ((boxNet m).src p)‖ ^ 2) := by
  have h : ∀ z z', ‖g z - g z'‖ ^ 2 ≤ 4 * ∑ i : Fin 4, lineVar g i (mix i.val z z') ^ 2 := by
    intro z z'
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_lineVar g z z') 2).trans ?_
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4)))
      (f := fun i ↦ lineVar g i (mix i.val z z'))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  calc ∑ z, ∑ z', ‖g z - g z'‖ ^ 2
      ≤ ∑ z, ∑ z', 4 * ∑ i : Fin 4, lineVar g i (mix i.val z z') ^ 2 :=
        sum_le_sum fun z _ ↦ sum_le_sum fun z' _ ↦ h z z'
    _ = 4 * ∑ i : Fin 4, ∑ z, ∑ z', lineVar g i (mix i.val z z') ^ 2 := by
        rw [← sum_swap fun z z' i ↦ lineVar g i (mix i.val z z') ^ 2, mul_sum]
        exact sum_congr rfl fun z _ ↦ (mul_sum _ _ _).symm
    _ = 4 * ∑ i : Fin 4, Fintype.card (Bx m) * ∑ z, lineVar g i z ^ 2 := by
        congr 1
        exact sum_congr rfl fun i _ ↦ sum_sum_mix i.val fun z ↦ lineVar g i z ^ 2
    _ ≤ 4 * ∑ i : Fin 4, Fintype.card (Bx m) *
          ((m : ℝ) ^ 2 * ∑ z, ‖g ((boxNet m).tgt (z, i)) - g z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (sum_sq_lineVar_le g i) (Nat.cast_nonneg _)) (by norm_num)
    _ = _ := by
        rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type, sum_comm]
        change _ = (Fintype.card (Bx m) : ℝ) * (4 * (m : ℝ) ^ 2 *
          ∑ z, ∑ i : Fin 4, ‖g ((boxNet m).tgt (z, i)) - g z‖ ^ 2)
        ring

/-! ## Section 6. The gap above a lowest mode of a cube -/

theorem card_box (m : ℕ) : (Fintype.card (Bx m) : ℝ) = (m : ℝ) ^ 4 := by
  have h : Fintype.card (Fin 4 → Fin m) = m ^ 4 := by simp
  change ((Fintype.card (Fin 4 → Fin m) : ℕ) : ℝ) = _
  rw [h]
  exact Nat.cast_pow m 4

theorem sum_src_sq (η : Bx m → ℍ) :
    ∑ p : Bx m × Fin 4, ‖η ((boxNet m).src p)‖ ^ 2 = 4 * sz η := by
  rw [Fintype.sum_prod_type, sz, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  change ∑ _i : Fin 4, ‖η z‖ ^ 2 = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

variable {a : Bx m × Fin 4 → ℍ} {φ χ : Bx m → ℍ}

theorem abs_norm_step_le (ha : ∀ p, ‖a p‖ = 1) (φ : Bx m → ℍ) (p : Bx m × Fin 4) :
    ‖‖φ ((boxNet m).tgt p)‖ - ‖φ ((boxNet m).src p)‖‖ ≤ ‖dl (boxNet m) a φ p‖ := by
  have h : ‖a p * φ ((boxNet m).tgt p)‖ = ‖φ ((boxNet m).tgt p)‖ := by rw [norm_mul, ha, one_mul]
  rw [← h, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

theorem norm_step_product_le (ha : ∀ p, ‖a p‖ = 1) (φ χ : Bx m → ℍ) (p : Bx m × Fin 4) :
    ‖star (φ ((boxNet m).tgt p)) * χ ((boxNet m).tgt p) -
        star (φ ((boxNet m).src p)) * χ ((boxNet m).src p)‖ ≤
      ‖dl (boxNet m) a φ p‖ * ‖χ ((boxNet m).src p)‖ +
        ‖φ ((boxNet m).src p)‖ * ‖dl (boxNet m) a χ p‖ +
        ‖dl (boxNet m) a φ p‖ * ‖dl (boxNet m) a χ p‖ := by
  set x := φ ((boxNet m).tgt p)
  set y := φ ((boxNet m).src p) with hy
  set v := χ ((boxNet m).tgt p)
  set w := χ ((boxNet m).src p) with hw
  have h1 : star (a p) * a p = 1 := by rw [star_mul_self', ha]; simp
  have h2 : star x * v = star (a p * x) * (a p * v) := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (a p)), h1, one_mul]
  have h3 : star x * v - star y * w = star (a p * x - y) * w + star y * (a p * v - w) +
      star (a p * x - y) * (a p * v - w) := by
    rw [h2, star_sub]
    noncomm_ring
  have e1 : dl (boxNet m) a φ p = a p * x - y := rfl
  have e2 : dl (boxNet m) a χ p = a p * v - w := rfl
  rw [h3, e1, e2]
  refine (norm_add₃_le).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]

/-- Two functions with the sum of squares `m ^ 4` and the energy at most `m² / 36` are not
    orthogonal for the quaternion product. -/
theorem no_two_low (hm : 0 < m) (ha : ∀ p, ‖a p‖ = 1) (h1 : sz φ = (m : ℝ) ^ 4)
    (h2 : sz χ = (m : ℝ) ^ 4) (e1 : en (boxNet m) a φ ≤ (m : ℝ) ^ 2 / 36)
    (e2 : en (boxNet m) a χ ≤ (m : ℝ) ^ 2 / 36) : hip φ χ ≠ 0 := by
  intro h0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set M : ℝ := (m : ℝ) with hM
  have hN : (Fintype.card (Bx m) : ℝ) = M ^ 4 := card_box m
  have hN0 : (0 : ℝ) < M ^ 4 := by positivity
  -- the product of the two functions has small steps and the mean zero
  have s1 : ∑ p : Bx m × Fin 4, ‖dl (boxNet m) a φ p‖ ^ 2 ≤ (M / 6) ^ 2 := by
    refine e1.trans (le_of_eq ?_)
    ring
  have s2 : ∑ p : Bx m × Fin 4, ‖dl (boxNet m) a χ p‖ ^ 2 ≤ (M / 6) ^ 2 := by
    refine e2.trans (le_of_eq ?_)
    ring
  have s3 : ∑ p : Bx m × Fin 4, ‖φ ((boxNet m).src p)‖ ^ 2 ≤ (2 * M ^ 2) ^ 2 := by
    rw [sum_src_sq, h1]
    exact le_of_eq (by ring)
  have s4 : ∑ p : Bx m × Fin 4, ‖χ ((boxNet m).src p)‖ ^ 2 ≤ (2 * M ^ 2) ^ 2 := by
    rw [sum_src_sq, h2]
    exact le_of_eq (by ring)
  set g : Bx m → ℍ := fun z ↦ star (φ z) * χ z with hg
  have hstep : ∑ p : Bx m × Fin 4, ‖g ((boxNet m).tgt p) - g ((boxNet m).src p)‖ ≤
      M / 6 * (2 * M ^ 2) + 2 * M ^ 2 * (M / 6) + M / 6 * (M / 6) := by
    refine (sum_le_sum fun p _ ↦ norm_step_product_le ha φ χ p).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    exact add_le_add (add_le_add
      (sum_mul_mul_le _ _ (by positivity) (by positivity) s1 s4)
      (sum_mul_mul_le _ _ (by positivity) (by positivity) s3 s2))
      (sum_mul_mul_le _ _ (by positivity) (by positivity) s1 s2)
  have hsum : ∑ z, g z = 0 := h0
  have hup : ∑ z, ‖φ z‖ * ‖χ z‖ ≤
      M * (M / 6 * (2 * M ^ 2) + 2 * M ^ 2 * (M / 6) + M / 6 * (M / 6)) := by
    have t1 : ∀ z, M ^ 4 * (‖φ z‖ * ‖χ z‖) ≤ ∑ z', ‖g z - g z'‖ := by
      intro z
      have t2 : ∑ z', (g z - g z') = (M ^ 4) • g z := by
        rw [sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ, ← hN,
          Nat.cast_smul_eq_nsmul ℝ]
      calc M ^ 4 * (‖φ z‖ * ‖χ z‖) = ‖(M ^ 4) • g z‖ := by
            change _ = ‖(M ^ 4) • (star (φ z) * χ z)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN0, norm_mul, norm_star]
        _ = ‖∑ z', (g z - g z')‖ := by rw [t2]
        _ ≤ _ := norm_sum_le _ _
    have t3 := (sum_le_sum fun z (_ : z ∈ univ) ↦ t1 z).trans (sum_pairs_le g)
    rw [← mul_sum, hN] at t3
    exact (le_of_mul_le_mul_left t3 hN0).trans (mul_le_mul_of_nonneg_left hstep hm0.le)
  -- both sizes are nearly constant
  have hvar : ∀ ψ : Bx m → ℍ, sz ψ = M ^ 4 → en (boxNet m) a ψ ≤ M ^ 2 / 36 →
      ∑ z, ∑ z', (‖ψ z‖ - ‖ψ z'‖) ^ 2 ≤ (M ^ 4) ^ 2 / 9 := by
    intro ψ _ he
    have t1 := sum_sq_pairs_le (fun z ↦ ‖ψ z‖)
    simp only [Real.norm_eq_abs, sq_abs] at t1
    have t2 : ∑ p : Bx m × Fin 4, (‖ψ ((boxNet m).tgt p)‖ - ‖ψ ((boxNet m).src p)‖) ^ 2 ≤
        M ^ 2 / 36 := by
      refine le_trans (sum_le_sum fun p _ ↦ ?_) he
      have := pow_le_pow_left₀ (norm_nonneg _) (abs_norm_step_le ha ψ p) 2
      rwa [Real.norm_eq_abs, sq_abs] at this
    refine t1.trans ?_
    rw [hN]
    calc M ^ 4 * (4 * M ^ 2 * ∑ p : Bx m × Fin 4,
          (‖ψ ((boxNet m).tgt p)‖ - ‖ψ ((boxNet m).src p)‖) ^ 2)
        ≤ M ^ 4 * (4 * M ^ 2 * (M ^ 2 / 36)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t2 (by positivity)) hN0.le
      _ = (M ^ 4) ^ 2 / 9 := by ring
  have hexp : ∀ u v : Bx m → ℝ, ∑ z, ∑ z', (u z - u z') * (v z - v z') =
      2 * M ^ 4 * ∑ z, u z * v z - 2 * (∑ z, u z) * ∑ z, v z := by
    intro u v
    have t1 : ∀ z, ∑ z', (u z - u z') * (v z - v z') =
        M ^ 4 * (u z * v z) - u z * (∑ z', v z') - v z * (∑ z', u z') + ∑ z', u z' * v z' := by
      intro z
      have t2 : ∀ z', (u z - u z') * (v z - v z') =
          u z * v z - u z * v z' - v z * u z' + u z' * v z' := fun z' ↦ by ring
      rw [sum_congr rfl fun z' _ ↦ t2 z', sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
        ← mul_sum univ v (u z), ← mul_sum univ u (v z), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hN]
    rw [sum_congr rfl fun z _ ↦ t1 z, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← sum_mul, ← sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    ring
  have hmean : ∀ ψ : Bx m → ℍ, sz ψ = M ^ 4 → en (boxNet m) a ψ ≤ M ^ 2 / 36 →
      17 / 18 * (M ^ 4) ^ 2 ≤ (∑ z, ‖ψ z‖) ^ 2 := by
    intro ψ h he
    have t1 := hvar ψ h he
    have t2 : ∑ z, ∑ z', (‖ψ z‖ - ‖ψ z'‖) * (‖ψ z‖ - ‖ψ z'‖) =
        2 * M ^ 4 * ∑ z, ‖ψ z‖ * ‖ψ z‖ - 2 * (∑ z, ‖ψ z‖) * ∑ z, ‖ψ z‖ := hexp _ _
    have t3 : ∑ z, ‖ψ z‖ * ‖ψ z‖ = M ^ 4 := by
      rw [← h, sz]
      exact sum_congr rfl fun z _ ↦ (sq _).symm
    rw [t3] at t2
    have t4 : ∑ z, ∑ z', (‖ψ z‖ - ‖ψ z'‖) * (‖ψ z‖ - ‖ψ z'‖) =
        ∑ z, ∑ z', (‖ψ z‖ - ‖ψ z'‖) ^ 2 :=
      sum_congr rfl fun z _ ↦ sum_congr rfl fun z' _ ↦ (sq _).symm
    rw [t4] at t2
    rw [t2] at t1
    linarith
  have hprod : 17 / 18 * (M ^ 4) ^ 2 ≤ (∑ z, ‖φ z‖) * ∑ z, ‖χ z‖ := by
    have t1 := hmean φ h1 e1
    have t2 := hmean χ h2 e2
    have t3 : 0 ≤ ∑ z, ‖φ z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have t4 : 0 ≤ ∑ z, ‖χ z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    refine le_of_sq_le_sq ?_ (mul_nonneg t3 t4)
    calc (17 / 18 * (M ^ 4) ^ 2) ^ 2 = 17 / 18 * (M ^ 4) ^ 2 * (17 / 18 * (M ^ 4) ^ 2) := by ring
      _ ≤ (∑ z, ‖φ z‖) ^ 2 * (∑ z, ‖χ z‖) ^ 2 := mul_le_mul t1 t2 (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hcross : -((M ^ 4) ^ 2 / 9) ≤
      ∑ z, ∑ z', (‖φ z‖ - ‖φ z'‖) * (‖χ z‖ - ‖χ z'‖) := by
    have t1 : ∑ z, ∑ z', -(1 / 2 * (‖φ z‖ - ‖φ z'‖) ^ 2 + 1 / 2 * (‖χ z‖ - ‖χ z'‖) ^ 2) ≤
        ∑ z, ∑ z', (‖φ z‖ - ‖φ z'‖) * (‖χ z‖ - ‖χ z'‖) :=
      sum_le_sum fun z _ ↦ sum_le_sum fun z' _ ↦ by
        nlinarith [sq_nonneg ((‖φ z‖ - ‖φ z'‖) + (‖χ z‖ - ‖χ z'‖))]
    refine le_trans ?_ t1
    simp_rw [sum_neg_distrib, sum_add_distrib, ← mul_sum]
    have t2 := hvar φ h1 e1
    have t3 := hvar χ h2 e2
    linarith
  have hx : ∑ z, ∑ z', (‖φ z‖ - ‖φ z'‖) * (‖χ z‖ - ‖χ z'‖) =
      2 * M ^ 4 * ∑ z, ‖φ z‖ * ‖χ z‖ - 2 * (∑ z, ‖φ z‖) * ∑ z, ‖χ z‖ := hexp _ _
  rw [hx] at hcross
  have hlow : 8 / 9 * M ^ 4 ≤ ∑ z, ‖φ z‖ * ‖χ z‖ := by
    have : M ^ 4 * (8 / 9 * M ^ 4) ≤ M ^ 4 * ∑ z, ‖φ z‖ * ‖χ z‖ := by linarith
    exact le_of_mul_le_mul_left this hN0
  have hM34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

/-- **THE GAP.** On a cube with `m` sites a side, whatever the unit quaternions on its edges: if one
    function of mean square one has an energy at most `m² / 36`, then every function orthogonal to
    it for the quaternion product has a sum of squares at most `36 m²` times its energy. -/
theorem gap (hm : 0 < m) (ha : ∀ p, ‖a p‖ = 1) (h1 : sz φ = (m : ℝ) ^ 4)
    (e1 : en (boxNet m) a φ ≤ (m : ℝ) ^ 2 / 36) (η : Bx m → ℍ) (hη : hip φ η = 0) :
    sz η ≤ 36 * (m : ℝ) ^ 2 * en (boxNet m) a η := by
  by_contra! h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he0 : 0 ≤ en (boxNet m) a η := en_nonneg _
  have hs : 0 < sz η := lt_of_le_of_lt (mul_nonneg (by positivity) he0) h
  set r : ℝ := √((m : ℝ) ^ 4 / sz η) with hr
  have hr2 : r ^ 2 = (m : ℝ) ^ 4 / sz η := Real.sq_sqrt (div_pos (pow_pos hm0 4) hs).le
  refine no_two_low (χ := r • η) hm ha h1 ?_ e1 ?_ ?_
  · rw [sz_smul, hr2]
    exact div_mul_cancel₀ _ hs.ne'
  · rw [en_smul, hr2, div_mul_eq_mul_div, div_le_iff₀ hs]
    have h3 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h.le h3
    linarith
  · have h3 : hip φ (r • η) = r • hip φ η := by
      rw [hip, hip, smul_sum]
      exact sum_congr rfl fun z _ ↦ by rw [Pi.smul_apply, mul_smul_comm]
    rw [h3, hη, smul_zero]

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike)
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (size spike_size)
open Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D (walk_formula)
open Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D
  (dyadic_nash waitTime)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (heatStep)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D (evolve_site_of_spike)

/-! ## Section 7. A lowest mode exists -/

section Exist

variable {B P : Type*} [Fintype B] [Fintype P]

theorem continuous_sz : Continuous (fun φ : B → ℍ ↦ sz φ) :=
  continuous_finsetSum _ fun z _ ↦ ((continuous_apply z).norm).pow 2

omit [Fintype B] in
theorem continuous_en (Γ : Net B P) :
    Continuous (fun x : (P → ℍ) × (B → ℍ) ↦ en Γ x.1 x.2) := by
  refine continuous_finsetSum _ fun p _ ↦ (Continuous.norm ?_).pow 2
  exact (((continuous_apply p).comp continuous_fst).mul
    ((continuous_apply (Γ.tgt p)).comp continuous_snd)).sub
      ((continuous_apply (Γ.src p)).comp continuous_snd)

omit [Fintype B] in
theorem continuous_en_right (Γ : Net B P) (a : P → ℍ) : Continuous (fun φ : B → ℍ ↦ en Γ a φ) := by
  refine continuous_finsetSum _ fun p _ ↦ (Continuous.norm ?_).pow 2
  exact (continuous_const.mul (continuous_apply (Γ.tgt p))).sub (continuous_apply (Γ.src p))

omit [Fintype B] in
theorem continuous_en_left (Γ : Net B P) (η : B → ℍ) : Continuous (fun a : P → ℍ ↦ en Γ a η) := by
  refine continuous_finsetSum _ fun p _ ↦ (Continuous.norm ?_).pow 2
  exact ((continuous_apply p).mul continuous_const).sub continuous_const

theorem norm_le_of_sz {φ : B → ℍ} {r : ℝ} (hr : 0 ≤ r) (h : sz φ ≤ r ^ 2) (z : B) :
    ‖φ z‖ ≤ r :=
  le_of_sq_le_sq ((Finset.single_le_sum (f := fun z ↦ ‖φ z‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ z)).trans h) hr

/-- The functions with values in a ball of the quaternions form a compact set. -/
theorem isCompact_bounded (ι : Type*) (r : ℝ) : IsCompact {φ : ι → ℍ | ∀ i, ‖φ i‖ ≤ r} := by
  have h : {φ : ι → ℍ | ∀ i, ‖φ i‖ ≤ r} =
      Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℍ) r := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, mem_closedBall_zero_iff]
  have : ProperSpace ℍ := FiniteDimensional.proper ℝ ℍ
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℍ) r

/-- The functions of one mean square form a compact set. -/
theorem isCompact_sz {N : ℝ} (hN : 0 ≤ N) : IsCompact {φ : B → ℍ | sz φ = N} := by
  refine (isCompact_bounded B (√N)).of_isClosed_subset
    (isClosed_eq continuous_sz continuous_const) fun φ hφ ↦ ?_
  refine norm_le_of_sz (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt hN]
  exact le_of_eq hφ

theorem sz_one : sz (fun _ : B ↦ (1 : ℍ)) = (Fintype.card B : ℝ) := by
  unfold sz
  rw [sum_congr rfl fun (z : B) _ ↦ show ‖(1 : ℍ)‖ ^ 2 = (1 : ℝ) by rw [norm_one, one_pow],
    sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- Among the functions of one mean square there is one of least energy. -/
theorem exists_least_energy (Γ : Net B P) (a : P → ℍ) {N : ℝ} (hN : 0 ≤ N)
    (hne : {φ : B → ℍ | sz φ = N}.Nonempty) :
    ∃ φ : B → ℍ, sz φ = N ∧ ∀ χ : B → ℍ, sz χ = N → en Γ a φ ≤ en Γ a χ := by
  obtain ⟨φ, hφ, hmin⟩ :=
    (isCompact_sz hN).exists_isMinOn hne (continuous_en_right Γ a).continuousOn
  exact ⟨φ, hφ, fun χ hχ ↦ isMinOn_iff.mp hmin χ hχ⟩

/-- A function of least energy among those of its mean square is of least energy against its mean
    square among all functions. -/
theorem en_mul_sz_le {Γ : Net B P} {a : P → ℍ} {φ : B → ℍ} {N : ℝ} (hN : 0 < N) (hφ : sz φ = N)
    (hmin : ∀ χ : B → ℍ, sz χ = N → en Γ a φ ≤ en Γ a χ) (χ : B → ℍ) :
    en Γ a φ * sz χ ≤ en Γ a χ * sz φ := by
  by_cases h0 : sz χ = 0
  · rw [h0, mul_zero]
    exact mul_nonneg (en_nonneg _) (sz_nonneg _)
  have hs : 0 < sz χ := lt_of_le_of_ne (sz_nonneg _) (Ne.symm h0)
  have hr2 : √(N / sz χ) ^ 2 = N / sz χ := Real.sq_sqrt (div_pos hN hs).le
  have h1 : sz (√(N / sz χ) • χ) = N := by
    rw [sz_smul, hr2]
    exact div_mul_cancel₀ _ hs.ne'
  have h2 := hmin _ h1
  rw [en_smul, hr2, div_mul_eq_mul_div, le_div_iff₀ hs] at h2
  rw [hφ]
  linarith

/-- **A LOWEST COVARIANT MODE EXISTS** for any quaternions on the edges. -/
theorem exists_isLow [Nonempty B] (Γ : Net B P) (a : P → ℍ) : ∃ φ : B → ℍ, IsLow Γ a φ := by
  have hN : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  obtain ⟨φ, hφ, hmin⟩ := exists_least_energy Γ a hN.le ⟨fun _ ↦ 1, sz_one⟩
  exact ⟨φ, hφ, en_mul_sz_le hN hφ hmin⟩

/-- The values of a lowest mode are bounded by the number of the sites. -/
theorem IsLow.norm_le_card {Γ : Net B P} {a : P → ℍ} {φ : B → ℍ} (h : IsLow Γ a φ) (z : B) :
    ‖φ z‖ ≤ √(Fintype.card B : ℝ) := by
  refine norm_le_of_sz (Real.sqrt_nonneg _) ?_ z
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_eq h.1

/-- The lowest modes form a closed set, together with the quaternions on the edges. -/
theorem isClosed_isLow (Γ : Net B P) :
    IsClosed {x : (P → ℍ) × (B → ℍ) | IsLow Γ x.1 x.2} := by
  have h1 : Continuous fun x : (P → ℍ) × (B → ℍ) ↦ sz x.2 := continuous_sz.comp continuous_snd
  have h2 : ∀ η : B → ℍ, Continuous fun x : (P → ℍ) × (B → ℍ) ↦ en Γ x.1 η := fun η ↦
    (continuous_en_left Γ η).comp continuous_fst
  have e : {x : (P → ℍ) × (B → ℍ) | IsLow Γ x.1 x.2} =
      {x | sz x.2 = (Fintype.card B : ℝ)} ∩
        ⋂ η : B → ℍ, {x | en Γ x.1 x.2 * sz η ≤ en Γ x.1 η * sz x.2} := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, Set.mem_iInter.mpr h.2⟩, fun h ↦ ⟨h.1, Set.mem_iInter.mp h.2⟩⟩
  rw [e]
  exact (isClosed_eq h1 continuous_const).inter (isClosed_iInter fun η ↦
    isClosed_le ((continuous_en Γ).mul continuous_const) ((h2 η).mul h1))

end Exist

/-! ## Section 8. A lowest mode of a cube is bounded -/

variable {m : ℕ}

/-- The number before, where zero is its own one before. -/
def pd (c : Fin m) : Fin m := ⟨c.val - 1, by have := c.isLt; omega⟩

theorem sc_val (c : Fin m) : (sc c).val = if c.val + 1 < m then c.val + 1 else c.val := by
  unfold sc
  split_ifs <;> rfl

theorem pd_val (c : Fin m) : (pd c).val = c.val - 1 := rfl

theorem of_sc_eq {c d : Fin m} (h : sc c = d) : c = d ∨ c = pd d := by
  have h1 := congrArg Fin.val h
  rw [sc_val] at h1
  have := c.isLt
  split_ifs at h1 with h2
  · right
    refine Fin.ext ?_
    rw [pd_val]
    omega
  · left
    exact Fin.ext h1

theorem sc_pd (d : Fin m) : sc (pd d) = d ∨ pd d = d := by
  have := d.isLt
  by_cases h : d.val = 0
  · right
    refine Fin.ext ?_
    rw [pd_val]
    omega
  · left
    refine Fin.ext ?_
    rw [sc_val, pd_val]
    split_ifs <;> omega

theorem tgt_eq (z : Bx m) (i : Fin 4) :
    (boxNet m).tgt (z, i) = Function.update z i (sc (z i)) := rfl

/-- The site before along an axis. -/
def back (i : Fin 4) (z : Bx m) : Bx m := Function.update z i (pd (z i))

theorem of_tgt_eq {w z : Bx m} {i : Fin 4} (h : (boxNet m).tgt (w, i) = z) :
    w = z ∨ w = back i z := by
  rw [tgt_eq] at h
  have h1 : sc (w i) = z i := by rw [← h, Function.update_self]
  have h2 : ∀ l, l ≠ i → w l = z l := fun l hl ↦ by rw [← h, Function.update_of_ne hl]
  rcases of_sc_eq h1 with h3 | h3
  · left
    funext l
    by_cases hl : l = i
    · rw [hl, h3]
    · exact h2 l hl
  · right
    funext l
    by_cases hl : l = i
    · rw [hl, back, Function.update_self, h3]
    · rw [back, Function.update_of_ne hl, h2 l hl]

theorem tgt_back (i : Fin 4) (z : Bx m) :
    (boxNet m).tgt (back i z, i) = z ∨ back i z = z := by
  rcases sc_pd (z i) with h | h
  · left
    rw [tgt_eq, back, Function.update_idem, Function.update_self, h, Function.update_eq_self]
  · right
    rw [back, h, Function.update_eq_self]

theorem sum_into (h : Bx m → ℝ) (i : Fin 4) (z : Bx m) :
    ∑ w, (if (boxNet m).tgt (w, i) = z then h z - h w else 0) = h z - h (back i z) := by
  have h1 : ∀ w, (if (boxNet m).tgt (w, i) = z then h z - h w else 0) =
      if w = back i z then h z - h (back i z) else 0 := by
    intro w
    by_cases hw : w = back i z
    · subst hw
      rw [ite_eq_left rfl]
      rcases tgt_back i z with h2 | h2
      · rw [ite_eq_left h2]
      · rw [h2]
        simp
    · rw [ite_eq_right hw]
      split_ifs with h2
      · rcases of_tgt_eq h2 with h3 | h3
        · rw [h3, sub_self]
        · exact absurd h3 hw
      · rfl
  rw [sum_congr rfl fun w _ ↦ h1 w, Finset.sum_ite_eq' univ (back i z) fun _ ↦ h z - h (back i z),
    ite_eq_left (mem_univ _)]

variable {a : Bx m × Fin 4 → ℍ} {φ : Bx m → ℍ}

/-- **THE SIZE OF A LOWEST MODE IS A SUBSOLUTION**: at every site the sum of its differences to the
    neighbours is at most the lowest value times it. -/
theorem IsLow.sub_le [NeZero m] (h : IsLow (boxNet m) a φ) (ha : ∀ p, ‖a p‖ = 1) (z : Bx m) :
    ∑ i : Fin 4, (2 * ‖φ z‖ - ‖φ ((boxNet m).tgt (z, i))‖ - ‖φ (back i z)‖) ≤
      en (boxNet m) a φ / sz φ * ‖φ z‖ := by
  have hs := h.sz_pos
  by_cases h0 : φ z = 0
  · have h1 : ∀ i : Fin 4,
        2 * ‖φ z‖ - ‖φ ((boxNet m).tgt (z, i))‖ - ‖φ (back i z)‖ ≤ 0 := by
      intro i
      have k1 := norm_nonneg (φ ((boxNet m).tgt (z, i)))
      have k2 := norm_nonneg (φ (back i z))
      have k3 : ‖φ z‖ = 0 := by rw [h0, norm_zero]
      linarith
    refine (Finset.sum_nonpos fun i _ ↦ h1 i).trans (le_of_eq ?_)
    rw [h0, norm_zero, mul_zero]
  have hc : 0 < ‖φ z‖ := norm_pos_iff.mpr h0
  set c : ℝ := ‖φ z‖ with hcdef
  set χ : Bx m → ℍ := fun w ↦ if w = z then φ z else 0 with hχ
  have e1 : (hip φ χ).re = c ^ 2 := by
    rw [re_hip, Finset.sum_eq_single z]
    · change inner ℝ (φ z) (if z = z then φ z else 0) = _
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
    · intro w _ hw
      change inner ℝ (φ w) (if w = z then φ z else 0) = _
      rw [ite_eq_right hw, inner_zero_right]
    · intro hz
      exact absurd (mem_univ z) hz
  have e2 : bil (boxNet m) a φ χ = en (boxNet m) a φ / sz φ * c ^ 2 := by
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne', h.euler χ, e1]
  have e3 : ∀ p : Bx m × Fin 4,
      c * ((if (boxNet m).tgt p = z then c - ‖φ ((boxNet m).src p)‖ else 0) +
        (if (boxNet m).src p = z then c - ‖φ ((boxNet m).tgt p)‖ else 0)) ≤
      inner ℝ (dl (boxNet m) a φ p) (dl (boxNet m) a χ p) := by
    intro p
    have q0 : ‖a p * φ ((boxNet m).tgt p)‖ = ‖φ ((boxNet m).tgt p)‖ := by
      rw [norm_mul, ha, one_mul]
    have q1 : inner ℝ (dl (boxNet m) a φ p) (dl (boxNet m) a χ p) =
        inner ℝ (dl (boxNet m) a φ p) (a p * χ ((boxNet m).tgt p)) -
          inner ℝ (dl (boxNet m) a φ p) (χ ((boxNet m).src p)) := inner_sub_right _ _ _
    have q2 : c * (if (boxNet m).tgt p = z then c - ‖φ ((boxNet m).src p)‖ else 0) ≤
        inner ℝ (dl (boxNet m) a φ p) (a p * χ ((boxNet m).tgt p)) := by
      by_cases ht : (boxNet m).tgt p = z
      · have r1 : χ ((boxNet m).tgt p) = φ ((boxNet m).tgt p) := by
          change (if (boxNet m).tgt p = z then φ z else 0) = _
          rw [ite_eq_left ht, ht]
        have r2 : inner ℝ (dl (boxNet m) a φ p) (a p * φ ((boxNet m).tgt p)) =
            ‖a p * φ ((boxNet m).tgt p)‖ ^ 2 -
              inner ℝ (φ ((boxNet m).src p)) (a p * φ ((boxNet m).tgt p)) := by
          rw [dl, inner_sub_left, real_inner_self_eq_norm_sq]
        have r3 := real_inner_le_norm (φ ((boxNet m).src p)) (a p * φ ((boxNet m).tgt p))
        rw [r1, r2, ite_eq_left ht]
        rw [q0, ht] at r3 ⊢
        nlinarith
      · have r1 : χ ((boxNet m).tgt p) = 0 := ite_eq_right ht
        rw [r1, ite_eq_right ht, mul_zero, mul_zero, inner_zero_right]
    have q3 : c * (if (boxNet m).src p = z then c - ‖φ ((boxNet m).tgt p)‖ else 0) ≤
        -inner ℝ (dl (boxNet m) a φ p) (χ ((boxNet m).src p)) := by
      by_cases ht : (boxNet m).src p = z
      · have r1 : χ ((boxNet m).src p) = φ ((boxNet m).src p) := by
          change (if (boxNet m).src p = z then φ z else 0) = _
          rw [ite_eq_left ht, ht]
        have r2 : inner ℝ (dl (boxNet m) a φ p) (φ ((boxNet m).src p)) =
            inner ℝ (a p * φ ((boxNet m).tgt p)) (φ ((boxNet m).src p)) -
              ‖φ ((boxNet m).src p)‖ ^ 2 := by
          rw [dl, inner_sub_left, real_inner_self_eq_norm_sq]
        have r3 := real_inner_le_norm (a p * φ ((boxNet m).tgt p)) (φ ((boxNet m).src p))
        rw [r1, r2, ite_eq_left ht]
        rw [q0, ht] at r3
        rw [ht]
        nlinarith
      · have r1 : χ ((boxNet m).src p) = 0 := ite_eq_right ht
        rw [r1, ite_eq_right ht, mul_zero, inner_zero_right, neg_zero]
    rw [q1, mul_add]
    linarith
  have e4 := sum_le_sum fun p (_ : p ∈ (univ : Finset (Bx m × Fin 4))) ↦ e3 p
  rw [← mul_sum, sum_add_distrib] at e4
  have e5 : ∑ p : Bx m × Fin 4, (if (boxNet m).tgt p = z then c - ‖φ ((boxNet m).src p)‖ else 0) =
      ∑ i : Fin 4, (c - ‖φ (back i z)‖) := by
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_into (fun w ↦ ‖φ w‖) i z
  have e6 : ∑ p : Bx m × Fin 4, (if (boxNet m).src p = z then c - ‖φ ((boxNet m).tgt p)‖ else 0) =
      ∑ i : Fin 4, (c - ‖φ ((boxNet m).tgt (z, i))‖) := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    change ∑ w, (if w = z then c - ‖φ ((boxNet m).tgt (w, i))‖ else 0) = _
    rw [Finset.sum_ite_eq' univ z fun w ↦ c - ‖φ ((boxNet m).tgt (w, i))‖, ite_eq_left (mem_univ _)]
  rw [e5, e6, ← sum_add_distrib] at e4
  have e7 : c * ∑ i : Fin 4, (2 * c - ‖φ ((boxNet m).tgt (z, i))‖ - ‖φ (back i z)‖) ≤
      c * (en (boxNet m) a φ / sz φ * c) := by
    calc c * ∑ i : Fin 4, (2 * c - ‖φ ((boxNet m).tgt (z, i))‖ - ‖φ (back i z)‖)
        = c * ∑ i : Fin 4, (c - ‖φ (back i z)‖ + (c - ‖φ ((boxNet m).tgt (z, i))‖)) := by
          congr 1
          exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ bil (boxNet m) a φ χ := e4
      _ = c * (en (boxNet m) a φ / sz φ * c) := by rw [e2]; ring
  exact le_of_mul_le_mul_left e7 hc

/-! ### The cube folded out to a torus -/

section Fold

variable [NeZero m]

/-- A circle of `2 m` places folded onto a line of `m` places. -/
def fold (c : ZMod (2 * m)) : Fin m :=
  ⟨min c.val (2 * m - 1 - c.val), by have := NeZero.pos m; omega⟩

theorem fold_val (c : ZMod (2 * m)) : (fold c).val = min c.val (2 * m - 1 - c.val) := rfl

theorem two_m_ne : 2 * m ≠ 0 := by
  have := NeZero.pos m
  omega

theorem val_succ (c : ZMod (2 * m)) :
    (c + 1).val = if c.val + 1 = 2 * m then 0 else c.val + 1 := by
  have : NeZero (2 * m) := ⟨two_m_ne⟩
  have hc := ZMod.val_lt c
  have e : c + 1 = ((c.val + 1 : ℕ) : ZMod (2 * m)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_pred (c : ZMod (2 * m)) :
    (c - 1).val = if c.val = 0 then 2 * m - 1 else c.val - 1 := by
  have : NeZero (2 * m) := ⟨two_m_ne⟩
  have hm := NeZero.pos m
  have hc := ZMod.val_lt c
  split_ifs with h
  · have c0 : c = 0 := (ZMod.val_eq_zero c).mp h
    have e : c - 1 = ((2 * m - 1 : ℕ) : ZMod (2 * m)) := by
      rw [c0, Nat.cast_sub (by omega : 1 ≤ 2 * m), ZMod.natCast_self, Nat.cast_one]
    rw [e]
    exact ZMod.val_natCast_of_lt (by omega)
  · have e : c - 1 = ((c.val - 1 : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ c.val), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e]
    exact ZMod.val_natCast_of_lt (by omega)

theorem fold_step (F : Fin m → ℝ) (c : ZMod (2 * m)) :
    F (fold (c + 1)) + F (fold (c - 1)) = F (sc (fold c)) + F (pd (fold c)) := by
  have : NeZero (2 * m) := ⟨two_m_ne⟩
  have hm := NeZero.pos m
  have hc := ZMod.val_lt c
  by_cases h : c.val < m
  · have e1 : fold (c + 1) = sc (fold c) := by
      refine Fin.ext ?_
      rw [sc_val, fold_val, fold_val, val_succ]
      split_ifs <;> omega
    have e2 : fold (c - 1) = pd (fold c) := by
      refine Fin.ext ?_
      rw [pd_val, fold_val, fold_val, val_pred]
      split_ifs <;> omega
    rw [e1, e2]
  · have e1 : fold (c + 1) = pd (fold c) := by
      refine Fin.ext ?_
      rw [pd_val, fold_val, fold_val, val_succ]
      split_ifs <;> omega
    have e2 : fold (c - 1) = sc (fold c) := by
      refine Fin.ext ?_
      rw [sc_val, fold_val, fold_val, val_pred]
      split_ifs <;> omega
    rw [e1, e2, add_comm]

instance neZero_two_mul : NeZero (2 * m) := ⟨two_m_ne⟩

theorem card_fold_le (d : Fin m) : #{c : ZMod (2 * m) | fold c = d} ≤ 2 := by
  have hm := NeZero.pos m
  refine (card_le_card (t := {((d.val : ℕ) : ZMod (2 * m)),
    ((2 * m - 1 - d.val : ℕ) : ZMod (2 * m))}) fun c hc ↦ ?_).trans card_le_two
  have h1 := congrArg Fin.val (mem_filter.mp hc).2
  rw [fold_val] at h1
  have hc' := ZMod.val_lt c
  rw [mem_insert, mem_singleton]
  by_cases h3 : c.val = d.val
  · left
    rw [← h3, ZMod.natCast_zmod_val]
  · right
    have h4 : 2 * m - 1 - d.val = c.val := by omega
    rw [h4, ZMod.natCast_zmod_val]

/-- The sides of the torus of a cube folded out. -/
abbrev dbl (m : ℕ) : Fin 4 → ℕ := fun _ ↦ 2 * m

instance neZero_dbl : ∀ i, NeZero (dbl m i) := fun _ ↦ ⟨two_m_ne⟩

/-- The torus folded onto the cube. -/
def foldS (x : Site4D (dbl m)) : Bx m := fun i ↦ fold (m := m) (x i)

theorem foldS_add (x : Site4D (dbl m)) (i : Fin 4) :
    foldS (x + unitStep i) = Function.update (foldS x) i (fold (m := m) (x i + 1)) := by
  funext l
  by_cases h : l = i
  · subst h
    rw [Function.update_self]
    change fold (m := m) (x l + (unitStep l : Site4D (dbl m)) l) = _
    rw [unitStep, Pi.single_eq_same]
  · rw [Function.update_of_ne h]
    change fold (m := m) (x l + (unitStep i : Site4D (dbl m)) l) = fold (m := m) (x l)
    rw [unitStep, Pi.single_eq_of_ne h, add_zero]

theorem foldS_sub (x : Site4D (dbl m)) (i : Fin 4) :
    foldS (x - unitStep i) = Function.update (foldS x) i (fold (m := m) (x i - 1)) := by
  funext l
  by_cases h : l = i
  · subst h
    rw [Function.update_self]
    change fold (m := m) (x l - (unitStep l : Site4D (dbl m)) l) = _
    rw [unitStep, Pi.single_eq_same]
  · rw [Function.update_of_ne h]
    change fold (m := m) (x l - (unitStep i : Site4D (dbl m)) l) = fold (m := m) (x l)
    rw [unitStep, Pi.single_eq_of_ne h, sub_zero]

theorem foldS_step (h : Bx m → ℝ) (x : Site4D (dbl m)) (i : Fin 4) :
    h (foldS (x + unitStep i)) + h (foldS (x - unitStep i)) =
      h ((boxNet m).tgt (foldS x, i)) + h (back i (foldS x)) := by
  rw [foldS_add, foldS_sub]
  exact fold_step (fun c ↦ h (Function.update (foldS x) i c)) (x i)

theorem card_foldS_le (z : Bx m) : #{x : Site4D (dbl m) | foldS x = z} ≤ 16 := by
  have e : ({x : Site4D (dbl m) | foldS x = z} : Finset (Site4D (dbl m))) =
      Fintype.piFinset fun i ↦ ({c : ZMod (2 * m) | fold c = z i} : Finset (ZMod (2 * m))) := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, hx⟩ i
      rw [mem_filter]
      exact ⟨mem_univ _, congrFun hx i⟩
    · intro hx
      exact ⟨mem_univ _, funext fun i ↦ (mem_filter.mp (hx i)).2⟩
  rw [e, Fintype.card_piFinset]
  calc ∏ i : Fin 4, #{c : ZMod (2 * m) | fold c = z i} ≤ ∏ _i : Fin 4, 2 :=
        prod_le_prod fun i _ ↦ card_fold_le (z i)
    _ = 16 := by simp

theorem sum_foldS_le {F : Bx m → ℝ} (hF : ∀ z, 0 ≤ F z) :
    ∑ x : Site4D (dbl m), F (foldS x) ≤ 16 * ∑ z, F z := by
  rw [← sum_fiberwise (univ : Finset (Site4D (dbl m))) foldS fun x ↦ F (foldS x), mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  have h : ∑ x ∈ univ.filter (fun x : Site4D (dbl m) ↦ foldS x = z), F (foldS x) =
      ∑ x ∈ univ.filter (fun x : Site4D (dbl m) ↦ foldS x = z), F z :=
    sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
  rw [h, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_foldS_le z) (hF z)

/-- The step of the walk on real functions of the torus, half of it resting. -/
def lazy (F : Site4D (dbl m) → ℝ) (x : Site4D (dbl m)) : ℝ :=
  1 / 2 * F x + 1 / 16 * ∑ i, (F (x + unitStep i) + F (x - unitStep i))

omit [NeZero m] in
theorem heatStep_one (F : Site4D (dbl m) → ℝ) :
    heatStep (N := dbl m) 1 0 (fun x ↦ ((F x : ℝ) : ℍ)) = fun x ↦ ((lazy F x : ℝ) : ℍ) := by
  funext x
  have h1 : ∀ (i : Fin 4) (y : Site4D (dbl m)), u (N := dbl m) 1 i y = 1 := fun i y ↦ quat_one
  have h2 : ∀ (i : Fin 4), advance (N := dbl m) 1 i (fun x ↦ ((F x : ℝ) : ℍ)) x +
      retreat (N := dbl m) 1 i (fun x ↦ ((F x : ℝ) : ℍ)) x =
        ((F (x + unitStep i) + F (x - unitStep i) : ℝ) : ℍ) := by
    intro i
    rw [advance_at, retreat_at, h1, h1, inv_one, rotate_val, rotate_val, inv_one, one_mul, mul_one,
      one_mul, mul_one, Quaternion.coe_add]
  rw [walk_formula, sum_congr rfl fun i _ ↦ h2 i, lazy, Quaternion.coe_add, Quaternion.coe_mul,
    Quaternion.coe_mul, Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]
  congr 2
  exact (map_sum (algebraMap ℝ ℍ) (fun i ↦ F (x + unitStep i) + F (x - unitStep i)) univ).symm

theorem evolve_one_ge {h : Bx m → ℝ} {l : ℝ} (hl : l ≤ 8)
    (hs : ∀ z, ∑ i : Fin 4, (2 * h z - h ((boxNet m).tgt (z, i)) - h (back i z)) ≤ l * h z)
    (n : ℕ) : ∃ F : Site4D (dbl m) → ℝ,
      evolve (N := dbl m) 1 0 n (fun x ↦ ((h (foldS x) : ℝ) : ℍ)) = (fun x ↦ ((F x : ℝ) : ℍ)) ∧
        ∀ x, (1 - l / 16) ^ n * h (foldS x) ≤ F x := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ h (foldS x), evolve_zero _ _ _, fun x ↦ ?_⟩
    rw [pow_zero, one_mul]
  | succ n ih =>
    obtain ⟨F, h1, h2⟩ := ih
    refine ⟨lazy F, ?_, fun x ↦ ?_⟩
    · rw [evolve_succ, h1, heatStep_one]
    have h3 : 0 ≤ (1 - l / 16) ^ n := pow_nonneg (by linarith) n
    have h4 : ∑ i : Fin 4, ((1 - l / 16) ^ n * h (foldS (x + unitStep i)) +
        (1 - l / 16) ^ n * h (foldS (x - unitStep i))) ≤
          ∑ i, (F (x + unitStep i) + F (x - unitStep i)) :=
      sum_le_sum fun i _ ↦ add_le_add (h2 _) (h2 _)
    have h5 : ∑ i : Fin 4, ((1 - l / 16) ^ n * h (foldS (x + unitStep i)) +
        (1 - l / 16) ^ n * h (foldS (x - unitStep i))) =
          (1 - l / 16) ^ n * ∑ i : Fin 4, (h ((boxNet m).tgt (foldS x, i)) +
            h (back i (foldS x))) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [← mul_add, foldS_step]
    have h6 := hs (foldS x)
    have h7 : ∑ i : Fin 4, (2 * h (foldS x) - h ((boxNet m).tgt (foldS x, i)) -
        h (back i (foldS x))) = 8 * h (foldS x) -
          ∑ i : Fin 4, (h ((boxNet m).tgt (foldS x, i)) + h (back i (foldS x))) := by
      have e : ∀ i : Fin 4, 2 * h (foldS x) - h ((boxNet m).tgt (foldS x, i)) -
          h (back i (foldS x)) = 2 * h (foldS x) -
            (h ((boxNet m).tgt (foldS x, i)) + h (back i (foldS x))) := fun i ↦ by ring
      rw [sum_congr rfl fun i _ ↦ e i, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    rw [h7] at h6
    rw [h5] at h4
    have h8 : (1 - l / 16) ^ n * ((8 - l) * h (foldS x)) ≤ (1 - l / 16) ^ n *
        ∑ i : Fin 4, (h ((boxNet m).tgt (foldS x, i)) + h (back i (foldS x))) :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have h9 := h2 x
    calc (1 - l / 16) ^ (n + 1) * h (foldS x)
        = 1 / 2 * ((1 - l / 16) ^ n * h (foldS x)) +
            1 / 16 * ((1 - l / 16) ^ n * ((8 - l) * h (foldS x))) := by ring
      _ ≤ 1 / 2 * F x + 1 / 16 * ∑ i, (F (x + unitStep i) + F (x - unitStep i)) := by linarith
      _ = lazy F x := rfl

/-- **A SUBSOLUTION OF A CUBE IS BOUNDED BY ITS MEAN SQUARE.** On a cube whose double side is a
    power of two: a nonnegative function with the mean square one, whose differences to the
    neighbours add up to at most `l` times its value, `l ≤ 1 / (4096 m²)`, is at most three. -/
theorem sub_le_three {k : ℕ} (hk : 2 * m = 2 ^ k) {h : Bx m → ℝ} (h0 : ∀ z, 0 ≤ h z)
    (h2 : ∑ z, h z ^ 2 = (m : ℝ) ^ 4) {l : ℝ} (hl : l ≤ 1 / (4096 * (m : ℝ) ^ 2))
    (hs : ∀ z, ∑ i : Fin 4, (2 * h z - h ((boxNet m).tgt (z, i)) - h (back i z)) ≤ l * h z)
    (z : Bx m) : h z ≤ 3 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have hl1 : l * (4096 * (m : ℝ) ^ 2) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hl
  have hl2 : l ≤ 8 := by nlinarith
  -- a site of the torus over the site of the cube
  obtain ⟨x, hx⟩ : ∃ x : Site4D (dbl m), foldS x = z := by
    refine ⟨fun i ↦ (((z i).val : ℕ) : ZMod (2 * m)), funext fun i ↦ Fin.ext ?_⟩
    change min (((z i).val : ℕ) : ZMod (2 * m)).val
      (2 * m - 1 - (((z i).val : ℕ) : ZMod (2 * m)).val) = (z i).val
    have := (z i).isLt
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  set n : ℕ := waitTime (2 ^ k) with hn
  obtain ⟨F, hF, hge⟩ := evolve_one_ge hl2 hs n
  set X : Site4D (dbl m) → ℍ := fun x ↦ ((h (foldS x) : ℝ) : ℍ) with hX
  have hside : ((2 : ℝ) ^ k) = 2 * m := by exact_mod_cast hk.symm
  have hmass : mass X ≤ (4 * (m : ℝ) ^ 2) ^ 2 := by
    have e : mass X = ∑ x : Site4D (dbl m), h (foldS x) ^ 2 := by
      rw [mass]
      exact sum_congr rfl fun x _ ↦ by rw [hX]; simp [Quaternion.norm_coe]
    rw [e]
    refine (sum_foldS_le (F := fun z ↦ h z ^ 2) fun z ↦ sq_nonneg _).trans (le_of_eq ?_)
    rw [h2]
    ring
  have hsite : ‖evolve (N := dbl m) 1 0 n X x‖ ≤ √2 / (2 * (m : ℝ)) ^ 2 * √(mass X) := by
    refine evolve_site_of_spike 1 n (by positivity) (fun v hv ↦ ?_) X
    refine (dyadic_nash (N := dbl m) 1 (spike x v) (k := k) (fun i ↦ hk.symm.le) le_rfl).trans ?_
    rw [spike_size, hside, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := pow_le_one₀ (n := 2) (norm_nonneg v) hv
    linarith
  have hroot : √(mass X) ≤ 4 * (m : ℝ) ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hmass⟩
  have hup : F x ≤ √2 := by
    have e1 : F x ≤ ‖evolve (N := dbl m) 1 0 n X x‖ := by
      rw [hF, Quaternion.norm_coe]
      exact le_abs_self _
    refine e1.trans (hsite.trans ?_)
    calc √2 / (2 * (m : ℝ)) ^ 2 * √(mass X) ≤ √2 / (2 * (m : ℝ)) ^ 2 * (4 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = √2 * ((m : ℝ) ^ 2 / (m : ℝ) ^ 2) := by ring
      _ = √2 := by rw [div_self (by positivity), mul_one]
  have hbern : 1 / 2 ≤ (1 - l / 16) ^ n := by
    have e1 : 1 + (n : ℝ) * (-(l / 16)) ≤ (1 + -(l / 16)) ^ n :=
      one_add_mul_le_pow (by linarith) n
    have e2 : (n : ℝ) = 8192 * (2 * (m : ℝ)) ^ 2 := by
      rw [hn, waitTime]
      push_cast
      rw [hside]
    rw [e2, ← sub_eq_add_neg] at e1
    refine le_trans ?_ e1
    nlinarith
  have hfin := hge x
  rw [hx] at hfin
  have h3 : 1 / 2 * h z ≤ √2 :=
    (mul_le_mul_of_nonneg_right hbern (h0 z)).trans (hfin.trans hup)
  have h4 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- **A LOWEST MODE OF A CUBE IS AT MOST THREE** if its energy is at most `m² / 4096`, whatever the
    unit quaternions on the edges. -/
theorem IsLow.le_three {k : ℕ} (hk : 2 * m = 2 ^ k) (h : IsLow (boxNet m) a φ)
    (ha : ∀ p, ‖a p‖ = 1) (he : en (boxNet m) a φ ≤ (m : ℝ) ^ 2 / 4096) (z : Bx m) :
    ‖φ z‖ ≤ 3 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hsz : sz φ = (m : ℝ) ^ 4 := h.1.trans (card_box m)
  refine sub_le_three hk (fun z ↦ norm_nonneg _) hsz ?_
    (h.sub_le ha) z
  rw [hsz, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ 4096 * (m : ℝ) ^ 2)]

end Fold

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_self next_ne up up_self up_ne UnitField defect defect_nonneg run norm_run carried
    norm_carried carried_axis up_update update_next)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 norm_ladder_le_sum)

variable {m : ℕ}

/-! ## Section 9. A frame of a field on a cube at the cost of its plaquettes -/

/-- The site of the lattice under a site of the cube. -/
def pt (z : Bx m) : Fin 4 → ℤ := fun i ↦ ((z i).val : ℤ)

/-- The site of the lattice under a site of the cube of twice the side round the cube. -/
def qt (w : Bx (2 * m)) : Fin 4 → ℤ := fun i ↦ ((w i).val : ℤ) - m

/-- The quaternions of a field on the edges of a cube, one on the edges that lead back. -/
def bq (b : Field4) (m : ℕ) (p : Bx m × Fin 4) : ℍ :=
  if (p.1 p.2).val + 1 < m then b (pt p.1) p.2 else 1

theorem norm_bq {b : Field4} (hb : UnitField b) (p : Bx m × Fin 4) : ‖bq b m p‖ = 1 := by
  unfold bq
  split_ifs
  · exact hb _ _
  · exact norm_one

/-- The sum of the squares of the plaquettes at a site. -/
def pay (b : Field4) (x : Fin 4 → ℤ) : ℝ := ∑ k, ∑ μ, defect b x k μ ^ 2

theorem pay_nonneg (b : Field4) (x : Fin 4 → ℤ) : 0 ≤ pay b x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A slice in the lower half of the cube whose share is at most twice the mean. -/
theorem exists_slice (hm : 0 < m) (i : Fin 4) {F : Bx (2 * m) → ℝ} (hF : ∀ w, 0 ≤ F w) :
    ∃ c : Fin (2 * m), c.val < m ∧ ∑ w, F (Function.update w i c) ≤ 2 * ∑ w, F w := by
  by_contra! h
  have h1 := sum_sum_update i F
  rw [sum_comm] at h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : ∑ c ∈ (univ : Finset (Fin (2 * m))).filter (fun c ↦ c.val < m), 2 * ∑ w, F w <
      ∑ c ∈ (univ : Finset (Fin (2 * m))).filter (fun c ↦ c.val < m),
        ∑ w, F (Function.update w i c) := by
    refine sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, ?_⟩ fun c hc ↦ h c (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _, hm⟩
  have h3 : ∑ c ∈ (univ : Finset (Fin (2 * m))).filter (fun c ↦ c.val < m),
      ∑ w, F (Function.update w i c) ≤ ∑ c, ∑ w, F (Function.update w i c) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hF _
  have h4 : m ≤ #((univ : Finset (Fin (2 * m))).filter fun c ↦ c.val < m) := by
    have h5 := card_le_card_of_injOn (s := (univ : Finset (Fin m)))
      (t := (univ : Finset (Fin (2 * m))).filter fun c ↦ c.val < m)
      (fun c ↦ (⟨c.val, by have := c.isLt; omega⟩ : Fin (2 * m)))
      (fun c _ ↦ by
        rw [mem_coe, mem_filter]
        exact ⟨mem_univ _, c.isLt⟩)
      (fun c _ c' _ h ↦ Fin.ext (Fin.mk.inj h))
    rwa [card_univ, Fintype.card_fin] at h5
  have h6 : (m : ℝ) ≤ #((univ : Finset (Fin (2 * m))).filter fun c ↦ c.val < m) := by
    exact_mod_cast h4
  rw [sum_const, nsmul_eq_mul] at h2
  rw [h1] at h3
  push_cast at h3
  have h7 : 0 ≤ 2 * ∑ w, F w := mul_nonneg (by norm_num) (sum_nonneg fun w _ ↦ hF w)
  have h8 := mul_le_mul_of_nonneg_right h6 h7
  linarith

variable {b : Field4} {g : (Fin 4 → ℤ) → ℍ}

/-- How far a gauge is from carrying the link at `x` in the direction `μ` to the unit. -/
def off (b : Field4) (g : (Fin 4 → ℤ) → ℍ) (x : Fin 4 → ℤ) (μ : Fin 4) : ℝ :=
  ‖g x * b x μ - g (next x μ)‖

/-- The plaquettes swept from the slice `c` along the axis `k` to `x`. -/
def swept (b : Field4) (k : Fin 4) (c : ℤ) (x : Fin 4 → ℤ) (μ : Fin 4) : ℝ :=
  ∑ s ∈ range (x k - c).toNat, defect b (up (Function.update x k c) k s) k μ

theorem swept_nonneg (b : Field4) (k : Fin 4) (c : ℤ) (x : Fin 4 → ℤ) (μ : Fin 4) :
    0 ≤ swept b k c x μ := sum_nonneg fun _ _ ↦ defect_nonneg _ _ _ _

theorem off_carried_self {k : Fin 4} {c : ℤ} {x : Fin 4 → ℤ} (h : c ≤ x k) :
    off b (carried b g k c) x k = 0 := by
  rw [off, carried_axis h, sub_self, norm_zero]

theorem off_carried_le (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) {k μ : Fin 4} (hμ : μ ≠ k)
    {c : ℤ} {x : Fin 4 → ℤ} (h : c ≤ x k) :
    off b (carried b g k c) x μ ≤ swept b k c x μ + off b g (Function.update x k c) μ := by
  have h1 := norm_ladder_le_sum hb (Function.update x k c) k μ (x k - c).toNat
  rw [up_update h] at h1
  rw [off, off, swept, carried, carried, update_next _ hμ, next_ne _ hμ.symm]
  generalize (x k - c).toNat = n at *
  generalize Function.update x k c = y at *
  have e : g y * run b y k n * b x μ - g (next y μ) * run b (next y μ) k n =
      g y * (run b y k n * b x μ - b y μ * run b (next y μ) k n) +
        (g y * b y μ - g (next y μ)) * run b (next y μ) k n := by
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hg, one_mul, norm_mul, norm_run hb, mul_one]
  exact add_le_add h1 le_rfl

/-- The gauge that is carried along the four axes one after the other from the slices `c`. -/
def comb (b : Field4) (c : Fin 4 → ℤ) : (Fin 4 → ℤ) → ℍ :=
  carried b (carried b (carried b (carried b (fun _ ↦ 1) 0 (c 0)) 1 (c 1)) 2 (c 2)) 3 (c 3)

theorem norm_comb (hb : UnitField b) (c : Fin 4 → ℤ) (x : Fin 4 → ℤ) : ‖comb b c x‖ = 1 :=
  norm_carried hb (norm_carried hb (norm_carried hb (norm_carried hb (fun _ ↦ norm_one) _ _)
    _ _) _ _) _ _ _

/-- The link at `x` in the carried gauge, by the plaquettes swept along three axes. -/
theorem off_comb_le (hb : UnitField b) {c x : Fin 4 → ℤ} (h : ∀ i, c i ≤ x i) (μ : Fin 4) :
    off b (comb b c) x μ ≤ swept b 3 (c 3) x μ + swept b 2 (c 2) (Function.update x 3 (c 3)) μ +
      swept b 1 (c 1) (Function.update (Function.update x 3 (c 3)) 2 (c 2)) μ := by
  have n0 : ∀ x : Fin 4 → ℤ, ‖(fun _ ↦ 1 : (Fin 4 → ℤ) → ℍ) x‖ = 1 := fun _ ↦ norm_one
  have n1 := norm_carried hb n0 0 (c 0)
  have n2 := norm_carried hb n1 1 (c 1)
  have n3 := norm_carried hb n2 2 (c 2)
  have p1 := swept_nonneg b 3 (c 3) x μ
  have p2 := swept_nonneg b 2 (c 2) (Function.update x 3 (c 3)) μ
  have p3 := swept_nonneg b 1 (c 1) (Function.update (Function.update x 3 (c 3)) 2 (c 2)) μ
  set y := Function.update x 3 (c 3) with hy
  set v := Function.update y 2 (c 2) with hv
  have y2 : c 2 ≤ y 2 := by
    rw [hy, Function.update_of_ne (by decide)]
    exact h 2
  have v1 : c 1 ≤ v 1 := by
    rw [hv, Function.update_of_ne (by decide), hy, Function.update_of_ne (by decide)]
    exact h 1
  have w0 : c 0 ≤ Function.update v 1 (c 1) 0 := by
    rw [Function.update_of_ne (by decide), hv, Function.update_of_ne (by decide), hy,
      Function.update_of_ne (by decide)]
    exact h 0
  by_cases h3 : μ = 3
  · subst h3
    rw [comb, off_carried_self (h 3)]
    linarith
  have q3 := off_carried_le hb n3 h3 (h 3)
  by_cases h2 : μ = 2
  · subst h2
    rw [← hy, off_carried_self y2] at q3
    rw [comb]
    linarith
  have q2 := off_carried_le hb n2 h2 y2
  by_cases h1 : μ = 1
  · subst h1
    rw [← hv, off_carried_self v1] at q2
    rw [comb]
    linarith
  have q1 := off_carried_le hb n1 h1 v1
  have h0 : μ = 0 := by omega
  subst h0
  rw [off_carried_self w0] at q1
  rw [comb]
  linarith

/-- The square of what is swept, by the squares of all plaquettes on the line. -/
theorem sum_sq_swept_le (b : Field4) (k : Fin 4) (d : Fin (2 * m)) (w : Bx (2 * m)) :
    ∑ μ, swept b k ((d.val : ℤ) - m) (qt w) μ ^ 2 ≤
      2 * m * ∑ c, pay b (qt (Function.update w k c)) := by
  have h1 : ∀ μ, swept b k ((d.val : ℤ) - m) (qt w) μ ^ 2 ≤
      2 * m * ∑ c, defect b (qt (Function.update w k c)) k μ ^ 2 := by
    intro μ
    have hd := d.isLt
    have hw := (w k).isLt
    have hq : qt w k = ((w k).val : ℤ) - m := rfl
    set n := (qt w k - ((d.val : ℤ) - m)).toNat with hn
    have hn1 : n + d.val ≤ 2 * m := by omega
    have h2 : swept b k ((d.val : ℤ) - m) (qt w) μ ^ 2 ≤ n * ∑ s ∈ range n,
        defect b (up (Function.update (qt w) k ((d.val : ℤ) - m)) k s) k μ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := range n)
        (f := fun s ↦ defect b (up (Function.update (qt w) k ((d.val : ℤ) - m)) k s) k μ)
      rwa [card_range] at this
    have h3 : ∑ s ∈ range n, defect b (up (Function.update (qt w) k ((d.val : ℤ) - m)) k s) k μ ^ 2
        ≤ ∑ c, defect b (qt (Function.update w k c)) k μ ^ 2 := by
      have e : ∀ s ∈ range n, ∃ hs : d.val + s < 2 * m,
          up (Function.update (qt w) k ((d.val : ℤ) - m)) k s =
            qt (Function.update w k ⟨d.val + s, hs⟩) := by
        intro s hs
        have hs' := mem_range.mp hs
        refine ⟨by omega, funext fun i ↦ ?_⟩
        by_cases hi : i = k
        · rw [hi, up_self, Function.update_self]
          change _ = ((Function.update w k ⟨d.val + s, _⟩ k).val : ℤ) - m
          rw [Function.update_self]
          push_cast
          ring
        · rw [up_ne _ _ hi, Function.update_of_ne hi]
          change _ = ((Function.update w k ⟨d.val + s, _⟩ i).val : ℤ) - m
          rw [Function.update_of_ne hi]
          rfl
      refine sum_le_sum_of_injOn (fun s ↦ if hs : d.val + s < 2 * m then ⟨d.val + s, hs⟩ else d)
        ?_ (subset_univ _) (fun s hs ↦ ?_) fun _ _ _ ↦ sq_nonneg _
      · intro s hs t ht hst
        obtain ⟨h4, -⟩ := e s (mem_coe.mp hs)
        obtain ⟨h5, -⟩ := e t (mem_coe.mp ht)
        simp only [dite_eq_left h4, dite_eq_left h5, Fin.mk.injEq] at hst
        omega
      · obtain ⟨h4, h5⟩ := e s hs
        simp only [dite_eq_left h4]
        rw [h5]
    refine h2.trans (mul_le_mul ?_ h3 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have : n ≤ 2 * m := by omega
    exact_mod_cast this
  refine (sum_le_sum fun μ _ ↦ h1 μ).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ ?_) (by positivity)
  exact single_le_sum (f := fun l ↦ ∑ μ, defect b (qt (Function.update w k c)) l μ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ k)

theorem qt_update (w : Bx (2 * m)) (k : Fin 4) (d : Fin (2 * m)) :
    qt (Function.update w k d) = Function.update (qt w) k ((d.val : ℤ) - m) := by
  funext i
  by_cases hi : i = k
  · rw [hi, Function.update_self]
    change ((Function.update w k d k).val : ℤ) - m = _
    rw [Function.update_self]
  · rw [Function.update_of_ne hi]
    change ((Function.update w k d i).val : ℤ) - m = _
    rw [Function.update_of_ne hi]
    rfl

/-- The site of the cube of twice the side over a site of the cube. -/
def lift2 (z : Bx m) : Bx (2 * m) := fun i ↦ ⟨(z i).val + m, by have := (z i).isLt; omega⟩

theorem qt_lift2 (z : Bx m) : qt (lift2 z) = pt z := by
  funext i
  change (((z i).val + m : ℕ) : ℤ) - m = (z i).val
  push_cast
  ring

theorem lift2_injective : Function.Injective (lift2 : Bx m → Bx (2 * m)) := by
  intro z z' h
  funext i
  refine Fin.ext ?_
  have h' : (z i).val + m = (z' i).val + m := congrArg Fin.val (congrFun h i)
  omega

theorem pt_tgt {z : Bx m} {i : Fin 4} (h : (z i).val + 1 < m) :
    pt ((boxNet m).tgt (z, i)) = next (pt z) i := by
  funext l
  by_cases hl : l = i
  · rw [hl, next_self]
    change ((Function.update z i (sc (z i)) i).val : ℤ) = ((z i).val : ℤ) + 1
    rw [Function.update_self, sc_val, ite_eq_left h]
    push_cast
    ring
  · rw [next_ne _ hl]
    change ((Function.update z i (sc (z i)) l).val : ℤ) = ((z l).val : ℤ)
    rw [Function.update_of_ne hl]

theorem tgt_last {z : Bx m} {i : Fin 4} (h : ¬(z i).val + 1 < m) :
    (boxNet m).tgt (z, i) = z := by
  change Function.update z i (sc (z i)) = z
  have e : sc (z i) = z i := dite_eq_right h
  rw [e, Function.update_eq_self]

/-- The energy of a carried gauge, read as a function on the cube. -/
theorem en_star_le (hg : ∀ x, ‖g x‖ = 1) :
    en (boxNet m) (bq b m) (fun z ↦ star (g (pt z))) ≤ ∑ z : Bx m, ∑ i, off b g (pt z) i ^ 2 := by
  rw [en, Fintype.sum_prod_type]
  refine sum_le_sum fun z _ ↦ sum_le_sum fun i _ ↦ ?_
  by_cases h : (z i).val + 1 < m
  · have e : dl (boxNet m) (bq b m) (fun z ↦ star (g (pt z))) (z, i) =
        star (g (pt z)) * (g (pt z) * b (pt z) i - g (next (pt z) i)) *
          star (g (next (pt z) i)) := by
      have e1 : bq b m (z, i) = b (pt z) i := ite_eq_left h
      have e2 : star (g (pt z)) * g (pt z) = 1 := by rw [star_mul_self', hg]; simp
      have e3 : g (next (pt z) i) * star (g (next (pt z) i)) = 1 := by
        rw [mul_star_self', hg]
        simp
      change bq b m (z, i) * star (g (pt ((boxNet m).tgt (z, i)))) - star (g (pt z)) = _
      rw [e1, pt_tgt h, mul_sub, sub_mul, ← mul_assoc, e2, one_mul,
        mul_assoc (star (g (pt z))), e3, mul_one]
    rw [e, norm_mul, norm_mul, norm_star, norm_star, hg, hg, one_mul, mul_one]
    exact le_rfl
  · have e : dl (boxNet m) (bq b m) (fun z ↦ star (g (pt z))) (z, i) = 0 := by
      have e1 : bq b m (z, i) = 1 := ite_eq_right h
      change bq b m (z, i) * star (g (pt ((boxNet m).tgt (z, i)))) - star (g (pt z)) = 0
      rw [e1, tgt_last h, one_mul, sub_self]
    rw [e, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- **A FRAME OF A FIELD ON A CUBE** at the cost of `84 m²` times the sum of the squares of its
    plaquettes in the cube of twice the side round it, for every field of unit quaternions. -/
theorem exists_frame (hm : 0 < m) (hb : UnitField b) :
    ∃ s : Bx m → ℍ, (∀ z, ‖s z‖ = 1) ∧
      en (boxNet m) (bq b m) s ≤ 84 * (m : ℝ) ^ 2 * ∑ w : Bx (2 * m), pay b (qt w) := by
  set F : Bx (2 * m) → ℝ := fun w ↦ pay b (qt w) with hF
  have F0 : ∀ w, 0 ≤ F w := fun w ↦ pay_nonneg _ _
  obtain ⟨d3, h3, k3⟩ := exists_slice hm 3 F0
  obtain ⟨d2, h2, k2⟩ := exists_slice hm 2 (F := fun w ↦ F (Function.update w 3 d3)) fun w ↦ F0 _
  set o : Fin (2 * m) := ⟨0, by omega⟩ with ho
  set d : Fin 4 → Fin (2 * m) := ![o, o, d2, d3] with hd
  have hdm : ∀ i, (d i).val < m := by
    intro i
    fin_cases i
    · exact hm
    · exact hm
    · exact h2
    · exact h3
  set c : Fin 4 → ℤ := fun i ↦ ((d i).val : ℤ) - m with hc
  have c1 : c 1 = ((o.val : ℕ) : ℤ) - m := rfl
  have c2 : c 2 = (d2.val : ℤ) - m := rfl
  have c3 : c 3 = (d3.val : ℤ) - m := rfl
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- what a site of the cube pays
  set H : Bx (2 * m) → ℝ := fun w ↦ ∑ e, F (Function.update w 3 e) +
    ∑ e, F (Function.update (Function.update w 3 d3) 2 e) +
    ∑ e, F (Function.update (Function.update (Function.update w 3 d3) 2 d2) 1 e) with hH
  have H0 : ∀ w, 0 ≤ H w := fun w ↦ add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ F0 _)
    (sum_nonneg fun _ _ ↦ F0 _)) (sum_nonneg fun _ _ ↦ F0 _)
  have key : ∀ z : Bx m, ∑ i, off b (comb b c) (pt z) i ^ 2 ≤ 3 * (2 * m * H (lift2 z)) := by
    intro z
    set w := lift2 z with hw
    have hle : ∀ i, c i ≤ qt w i := by
      intro i
      rw [hw, qt_lift2]
      change ((d i).val : ℤ) - m ≤ ((z i).val : ℤ)
      have := hdm i
      omega
    have t1 := sum_sq_swept_le b 3 d3 w
    have t2 := sum_sq_swept_le b 2 d2 (Function.update w 3 d3)
    have t3 := sum_sq_swept_le b 1 o (Function.update (Function.update w 3 d3) 2 d2)
    have t4 : ∀ i, off b (comb b c) (qt w) i ^ 2 ≤ 3 * (swept b 3 ((d3.val : ℤ) - m) (qt w) i ^ 2 +
        swept b 2 ((d2.val : ℤ) - m) (qt (Function.update w 3 d3)) i ^ 2 +
        swept b 1 ((o.val : ℤ) - m)
          (qt (Function.update (Function.update w 3 d3) 2 d2)) i ^ 2) := by
      intro i
      have t5 := off_comb_le hb hle i
      rw [c1, c2, c3, ← qt_update, ← qt_update] at t5
      have t6 : 0 ≤ off b (comb b c) (qt w) i := norm_nonneg _
      refine (pow_le_pow_left₀ t6 t5 2).trans ?_
      nlinarith [sq_nonneg (swept b 3 ((d3.val : ℤ) - m) (qt w) i -
          swept b 2 ((d2.val : ℤ) - m) (qt (Function.update w 3 d3)) i),
        sq_nonneg (swept b 3 ((d3.val : ℤ) - m) (qt w) i - swept b 1 ((o.val : ℤ) - m)
          (qt (Function.update (Function.update w 3 d3) 2 d2)) i),
        sq_nonneg (swept b 2 ((d2.val : ℤ) - m) (qt (Function.update w 3 d3)) i -
          swept b 1 ((o.val : ℤ) - m) (qt (Function.update (Function.update w 3 d3) 2 d2)) i)]
    rw [← qt_lift2, ← hw]
    refine (sum_le_sum fun i _ ↦ t4 i).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
    change _ = 2 * (m : ℝ) * (_ + _ + _)
    ring
  -- the sum over the big cube
  have s1 : ∑ w, ∑ e, F (Function.update w 3 e) = 2 * m * ∑ w, F w := by
    have := sum_sum_update 3 F
    push_cast at this
    exact this
  have s2 : ∑ w, ∑ e, F (Function.update (Function.update w 3 d3) 2 e) ≤
      2 * m * (2 * ∑ w, F w) := by
    have e1 : ∀ w e, F (Function.update (Function.update w 3 d3) 2 e) =
        (fun w ↦ F (Function.update w 3 d3)) (Function.update w 2 e) := fun w e ↦ by
      change _ = F (Function.update (Function.update w 2 e) 3 d3)
      rw [Function.update_comm (by decide : (3 : Fin 4) ≠ 2)]
    have := sum_sum_update 2 (fun w ↦ F (Function.update w 3 d3))
    push_cast at this
    rw [sum_congr rfl fun w _ ↦ sum_congr rfl fun e _ ↦ e1 w e, this]
    exact mul_le_mul_of_nonneg_left k3 (by positivity)
  have s3 : ∑ w, ∑ e, F (Function.update (Function.update (Function.update w 3 d3) 2 d2) 1 e) ≤
      2 * m * (2 * (2 * ∑ w, F w)) := by
    have e1 : ∀ w e, F (Function.update (Function.update (Function.update w 3 d3) 2 d2) 1 e) =
        (fun w ↦ F (Function.update (Function.update w 2 d2) 3 d3)) (Function.update w 1 e) :=
      fun w e ↦ by
        change _ = F (Function.update (Function.update (Function.update w 1 e) 2 d2) 3 d3)
        rw [Function.update_comm (by decide : (3 : Fin 4) ≠ 2),
          Function.update_comm (by decide : (3 : Fin 4) ≠ 1),
          Function.update_comm (by decide : (2 : Fin 4) ≠ 1)]
    have := sum_sum_update 1 (fun w ↦ F (Function.update (Function.update w 2 d2) 3 d3))
    push_cast at this
    rw [sum_congr rfl fun w _ ↦ sum_congr rfl fun e _ ↦ e1 w e, this]
    exact mul_le_mul_of_nonneg_left (k2.trans (mul_le_mul_of_nonneg_left k3 (by norm_num)))
      (by positivity)
  have s4 : ∑ w, H w ≤ 14 * m * ∑ w, F w := by
    rw [hH, sum_add_distrib, sum_add_distrib, s1]
    linarith
  refine ⟨fun z ↦ star (comb b c (pt z)), fun z ↦ by rw [norm_star, norm_comb hb], ?_⟩
  refine (en_star_le (norm_comb hb c)).trans ?_
  calc ∑ z : Bx m, ∑ i, off b (comb b c) (pt z) i ^ 2 ≤ ∑ z : Bx m, 3 * (2 * m * H (lift2 z)) :=
        sum_le_sum fun z _ ↦ key z
    _ = 6 * m * ∑ z : Bx m, H (lift2 z) := by
        rw [mul_sum]
        exact sum_congr rfl fun z _ ↦ by ring
    _ ≤ 6 * m * ∑ w, H w := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum_of_injOn lift2 lift2_injective.injOn (subset_univ _) (fun _ _ ↦ le_rfl)
          fun w _ _ ↦ H0 w
    _ ≤ 6 * m * (14 * m * ∑ w, F w) := mul_le_mul_of_nonneg_left s4 (by positivity)
    _ = 84 * (m : ℝ) ^ 2 * ∑ w, F w := by ring

/-- **THE ENERGY OF A LOWEST MODE** of a field on a cube is at most `84 m²` times the sum of the
    squares of the plaquettes in the cube of twice the side. -/
theorem IsLow.en_le_pay {φ : Bx m → ℍ} (hm : 0 < m) (hb : UnitField b)
    (h : IsLow (boxNet m) (bq b m) φ) :
    en (boxNet m) (bq b m) φ ≤ 84 * (m : ℝ) ^ 2 * ∑ w : Bx (2 * m), pay b (qt w) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨s, hs, he⟩ := exists_frame hm hb
  have h1 : sz s = sz φ := by
    rw [h.1, sz]
    simp only [hs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have h2 := h.2 s
  rw [h1] at h2
  exact (le_of_mul_le_mul_right h2 h.sz_pos).trans he

end

noncomputable section

open Finset
open scoped Quaternion

/-! ## Section 10. Weighted means of a mode against a function near it -/

section Mean

variable {B : Type*} [Fintype B] {w : B → ℝ} {W : ℝ}

/-- The weighted quaternion product of two functions. -/
def wip (w : B → ℝ) (φ χ : B → ℍ) : ℍ := ∑ z, w z • (star (φ z) * χ z)

theorem norm_wip_le (h0 : ∀ z, 0 ≤ w z) (hW : ∀ z, w z ≤ W) (hW0 : 0 ≤ W) (φ χ : B → ℍ) :
    ‖wip w φ χ‖ ≤ W * (√(sz φ) * √(sz χ)) := by
  have h1 : ‖wip w φ χ‖ ≤ ∑ z, W * (‖φ z‖ * ‖χ z‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [norm_smul, norm_mul, norm_star, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact mul_le_mul_of_nonneg_right (hW z) (by positivity)
  refine h1.trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hW0
  refine sum_mul_mul_le _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [Real.sq_sqrt (sz_nonneg _)]
    exact le_rfl
  · rw [Real.sq_sqrt (sz_nonneg _)]
    exact le_rfl

theorem wip_add_right (φ χ η : B → ℍ) :
    wip w φ (fun z ↦ χ z + η z) = wip w φ χ + wip w φ η := by
  rw [wip, wip, wip, ← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by rw [mul_add, smul_add]

theorem wip_mulR (φ χ : B → ℍ) (c : ℍ) : wip w φ (fun z ↦ χ z * c) = wip w φ χ * c := by
  rw [wip, wip, sum_mul]
  exact sum_congr rfl fun z _ ↦ by rw [← mul_assoc, smul_mul_assoc]

theorem wip_self (φ : B → ℍ) : wip w φ φ = (∑ z, w z * ‖φ z‖ ^ 2) • (1 : ℍ) := by
  rw [wip, sum_smul]
  exact sum_congr rfl fun z _ ↦ by rw [star_mul_self', smul_smul]

theorem star_wip (φ χ : B → ℍ) : star (wip w φ χ) = wip w χ φ := by
  rw [wip, wip, star_sum]
  exact sum_congr rfl fun z _ ↦ by rw [Quaternion.star_smul, star_mul, star_star]

/-- **THE TERM OF A FRAME IS OF THE SECOND ORDER.** Let `M` be the weighted product of `φ` and `ω`,
    `ω` a right multiple of `φ` plus `ξ`, and let `δ` be the gradient of the noise at `M`, so that
    the product of `δ` and `M` is half the noise `ψ`. A change `ζ` of `φ` whose weighted product
    with `φ` is a real number moves the noise by a product of the change with `ψ` and `‖δ‖ ‖ξ‖`. -/
theorem frame_term (h0 : ∀ z, 0 ≤ w z) (hW : ∀ z, w z ≤ W) (hW0 : 0 ≤ W) {φ ω ξ ζ : B → ℍ}
    {β δ : ℍ} {ψ ρ : ℝ} (hω : ω = fun z ↦ φ z * β + ξ z)
    (hs : 3 / 4 ≤ ∑ z, w z * ‖φ z‖ ^ 2) (hψ : 0 ≤ ψ) (hδ : inner ℝ δ (wip w φ ω) = ψ / 2)
    (hρ : wip w ζ φ = ρ • (1 : ℍ)) :
    |inner ℝ δ (wip w ζ ω)| ≤
      4 / 3 * (W * (√(sz ζ) * √(sz φ))) * (ψ / 2 + ‖δ‖ * (W * (√(sz φ) * √(sz ξ)))) +
        ‖δ‖ * (W * (√(sz ζ) * √(sz ξ))) := by
  set s : ℝ := ∑ z, w z * ‖φ z‖ ^ 2 with hsdef
  have hs0 : 0 < s := by linarith
  have e1 : wip w φ ω = s • β + wip w φ ξ := by
    rw [hω, wip_add_right φ (fun z ↦ φ z * β) ξ, wip_mulR, wip_self, ← hsdef, smul_mul_assoc,
      one_mul]
  have e2 : wip w ζ ω = ρ • β + wip w ζ ξ := by
    rw [hω, wip_add_right ζ (fun z ↦ φ z * β) ξ, wip_mulR, hρ, smul_mul_assoc, one_mul]
  have b1 := norm_wip_le h0 hW hW0 φ ξ
  have b2 := norm_wip_le h0 hW hW0 ζ ξ
  have b3 : |ρ| ≤ W * (√(sz ζ) * √(sz φ)) := by
    have := norm_wip_le h0 hW hW0 ζ φ
    rwa [hρ, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at this
  have d1 : |inner ℝ δ (wip w φ ξ)| ≤ ‖δ‖ * (W * (√(sz φ) * √(sz ξ))) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b1 (norm_nonneg _))
  have d2 : |inner ℝ δ (wip w ζ ξ)| ≤ ‖δ‖ * (W * (√(sz ζ) * √(sz ξ))) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b2 (norm_nonneg _))
  have e3 : s * inner ℝ δ β = ψ / 2 - inner ℝ δ (wip w φ ξ) := by
    rw [e1, inner_add_right, real_inner_smul_right] at hδ
    linarith
  set Q : ℝ := ψ / 2 + ‖δ‖ * (W * (√(sz φ) * √(sz ξ))) with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have d3 : |inner ℝ δ β| ≤ 4 / 3 * Q := by
    have h1 : |s * inner ℝ δ β| ≤ Q := by
      rw [e3]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ ψ / 2)]
      linarith
    rw [abs_mul, abs_of_pos hs0] at h1
    have h2 := mul_le_mul_of_nonneg_right hs (abs_nonneg (inner ℝ δ β))
    linarith
  rw [e2, inner_add_right, real_inner_smul_right]
  refine (abs_add_le _ _).trans (add_le_add ?_ d2)
  rw [abs_mul]
  calc |ρ| * |inner ℝ δ β| ≤ W * (√(sz ζ) * √(sz φ)) * (4 / 3 * Q) :=
        mul_le_mul b3 d3 (abs_nonneg _) (by positivity)
    _ = 4 / 3 * (W * (√(sz ζ) * √(sz φ))) * Q := by ring

end Mean

/-! ## Section 11. A lowest mode of the changed quaternions near the old one -/

section Near

variable {B P : Type*} [Fintype B] [Fintype P] [Nonempty B] {Γ : Net B P} {a : P → ℍ}
  {φ : B → ℍ}

omit [Nonempty B] in
theorem IsLow.mulR (h : IsLow Γ a φ) {c : ℍ} (hc : ‖c‖ = 1) : IsLow Γ a (fun z ↦ φ z * c) := by
  refine ⟨?_, fun χ ↦ ?_⟩
  · rw [sz_mulR, hc, one_pow, one_mul]
    exact h.1
  · rw [sz_mulR, en_mulR, hc, one_pow, one_mul, one_mul]
    exact h.2 χ

omit [Fintype P] [Nonempty B] in
/-- The size of the difference of `t φ + η`, turned by `d`, and `φ`. -/
theorem near_size {χ' η : B → ℍ} {d : ℍ} {t N S : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hχ : ∀ z, χ' z = t • φ z + η z) (hN : 0 ≤ N) (hφN : sz φ = N) (hχN : sz χ' = N)
    (htη : (1 - t ^ 2) * N = sz η) (hη2 : sz η ≤ S ^ 2) (hd : ‖d - 1‖ * √N ≤ 64 * S) :
    sz (fun z ↦ χ' z * d - φ z) ≤ (111 * S) ^ 2 := by
  have k1 : ∀ z, χ' z * d - φ z = (t - 1) • φ z + η z + χ' z * (d - 1) := by
    intro z
    calc χ' z * d - φ z = (t • φ z + η z) - φ z + χ' z * (d - 1) := by
          rw [← hχ z, mul_sub, mul_one]
          abel
      _ = (t - 1) • φ z + η z + χ' z * (d - 1) := by
          rw [sub_smul, one_smul]
          abel
  have k2 : ∀ x y v : ℍ, ‖x + y + v‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖v‖ ^ 2) := by
    intro x y v
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := x) (b := y) (c := v)) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖v‖), sq_nonneg (‖y‖ - ‖v‖)]
  have k3 : sz (fun z ↦ χ' z * d - φ z) ≤
      3 * ((t - 1) ^ 2 * N + sz η + ‖d - 1‖ ^ 2 * sz χ') := by
    have k4 : (t - 1) ^ 2 * N + sz η + ‖d - 1‖ ^ 2 * sz χ' =
        ∑ z, (‖(t - 1) • φ z‖ ^ 2 + ‖η z‖ ^ 2 + ‖χ' z * (d - 1)‖ ^ 2) := by
      rw [← hφN, sz, sz, sz, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_mul (χ' z), mul_pow]
      ring
    rw [k4, sz, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    change ‖χ' z * d - φ z‖ ^ 2 ≤ _
    rw [k1 z]
    exact k2 _ _ _
  have k6 : (t - 1) ^ 2 * N ≤ S ^ 2 := by
    have k7 : (t - 1) ^ 2 ≤ 1 - t ^ 2 := by
      have := mul_nonneg ht0 (sub_nonneg.mpr ht1)
      linarith
    exact ((mul_le_mul_of_nonneg_right k7 hN).trans (le_of_eq htη)).trans hη2
  have k8 : ‖d - 1‖ ^ 2 * N ≤ (64 * S) ^ 2 := by
    have k10 := pow_le_pow_left₀ (by positivity) hd 2
    rwa [mul_pow, Real.sq_sqrt hN] at k10
  rw [hχN] at k3
  refine k3.trans ?_
  have k11 : 0 ≤ S ^ 2 := sq_nonneg S
  have k12 : (64 * S) ^ 2 = 4096 * S ^ 2 := by ring
  have k13 : (111 * S) ^ 2 = 12321 * S ^ 2 := by ring
  rw [k12] at k8
  rw [k13]
  linarith

/-- **A LOWEST MODE FOR THE CHANGED QUATERNIONS NEAR THE OLD ONE**, turned so that its weighted
    product with the old one is a real number: the square norm of the difference is a number times
    the square norm of the change. -/
theorem IsLow.exists_near (h : IsLow Γ a φ) (ha : ∀ p, ‖a p‖ = 1)
    (hdeg : ∀ η : B → ℍ, ∑ p, ‖η (Γ.src p)‖ ^ 2 ≤ 4 * sz η) (hC : ∀ z, ‖φ z‖ ≤ 3) {g : ℝ}
    (hg0 : 0 ≤ g) (hg : ∀ η, hip φ η = 0 → sz η ≤ g * en Γ a η) (hl : en Γ a φ * g ≤ sz φ / 2)
    {e : P → ℍ} (he : ∀ p, ‖e p‖ = 1) {κ M : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ p, ‖e p - 1‖ ≤ κ)
    (hM0 : 0 ≤ M) (hM : ∑ p, ‖e p - 1‖ ^ 2 ≤ M ^ 2) (h1 : κ * √g ≤ 1 / 32)
    (h2 : g * (3 ^ 2 * M ^ 2 / 2 + 3 * M * √(en Γ a φ)) ≤ sz φ / 32)
    (h3 : (√g * (84 * M)) ^ 2 ≤ sz φ / 10000)
    {w : B → ℝ} {W : ℝ} (h0 : ∀ z, 0 ≤ w z) (hW : ∀ z, w z ≤ W) (hW0 : 0 ≤ W)
    (hWN : W * sz φ ≤ 16) (hs : 3 / 4 ≤ ∑ z, w z * ‖φ z‖ ^ 2) :
    ∃ φ' : B → ℍ, IsLow Γ (fun p ↦ e p * a p) φ' ∧
      (∃ ρ : ℝ, wip w (fun z ↦ φ' z - φ z) φ = ρ • (1 : ℍ)) ∧
        sz (fun z ↦ φ' z - φ z) ≤ (111 * (√g * (84 * M))) ^ 2 := by
  obtain ⟨χ, hχ⟩ := exists_isLow Γ (fun p ↦ e p * a p)
  have hszχ : sz χ = sz φ := hχ.1.trans h.1.symm
  have hN := h.sz_pos
  have hen : en Γ (fun p ↦ e p * a p) χ ≤ en Γ (fun p ↦ e p * a p) φ := by
    have := hχ.2 φ
    rw [hszχ] at this
    exact le_of_mul_le_mul_right this hN
  obtain ⟨c, hc, t, ht0, ht1, η, hη, hχc, htη, hEη⟩ :=
    h.stable ha hdeg (by norm_num : (1 : ℝ) ≤ 3) hC hg0 hg hl he hκ0 hκ hM0 hM h1 h2 hszχ hen
  set S : ℝ := √g * (84 * M) with hS
  have hS0 : 0 ≤ S := by positivity
  set N : ℝ := sz φ with hNdef
  have hS2 : S ^ 2 = g * (84 * M) ^ 2 := by rw [hS, mul_pow, Real.sq_sqrt hg0]
  -- the size of the orthogonal part
  have hη2 : sz η ≤ S ^ 2 := by
    have k1 : en Γ a η ≤ (28 * 3 * M) ^ 2 := (Real.sqrt_le_left (by positivity)).mp hEη
    calc sz η ≤ g * en Γ a η := hg η hη
      _ ≤ g * (28 * 3 * M) ^ 2 := mul_le_mul_of_nonneg_left k1 hg0
      _ = S ^ 2 := by
          rw [hS2]
          ring
  have ht2 : (1 - t ^ 2) * N ≤ N / 10000 := by
    rw [htη]
    exact hη2.trans h3
  have ht3 : 1 - t ^ 2 ≤ 1 / 10000 := by
    have : (1 - t ^ 2) * N ≤ 1 / 10000 * N := by linarith
    exact le_of_mul_le_mul_right this hN
  have ht4 : 99 / 100 ≤ t := by
    by_contra! h4
    have h5 : t ^ 2 ≤ (99 / 100) ^ 2 := pow_le_pow_left₀ ht0 h4.le 2
    norm_num at h5
    linarith
  -- the weighted product
  set s : ℝ := ∑ z, w z * ‖φ z‖ ^ 2 with hsdef
  set χ' : B → ℍ := fun z ↦ χ z * c with hχ'
  have hlow : IsLow Γ (fun p ↦ e p * a p) χ' := hχ.mulR hc
  have hχ'z : ∀ z, χ' z = t • φ z + η z := fun z ↦ congrFun hχc z
  set q : ℍ := wip w χ' φ with hq
  have hq1 : q - (t * s) • (1 : ℍ) = wip w η φ := by
    have k1 : wip w χ' φ = t • wip w φ φ + wip w η φ := by
      rw [wip, wip, wip, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [hχ'z z, star_add, Quaternion.star_smul, add_mul, smul_add, smul_mul_assoc, smul_comm]
    rw [hq, k1, wip_self, ← hsdef, smul_smul, add_sub_cancel_left]
  set ν : ℝ := ‖wip w η φ‖ with hν
  have hν1 : ν ≤ W * (S * √N) := by
    refine (norm_wip_le h0 hW hW0 η φ).trans (mul_le_mul_of_nonneg_left ?_ hW0)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hS0, hη2⟩) (Real.sqrt_nonneg _)
  have hrN : √N * √N = N := Real.mul_self_sqrt hN.le
  have hrN0 : 0 < √N := Real.sqrt_pos.mpr hN
  have hνN : ν * √N ≤ 16 * S := by
    calc ν * √N ≤ W * (S * √N) * √N := mul_le_mul_of_nonneg_right hν1 hrN0.le
      _ = W * (√N * √N) * S := by ring
      _ = W * N * S := by rw [hrN]
      _ ≤ 16 * S := mul_le_mul_of_nonneg_right hWN hS0
  have hSN : S ≤ √N / 100 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt hN.le]
    refine h3.trans (le_of_eq ?_)
    norm_num
  have hν2 : ν ≤ 16 / 100 := by
    have k1 : ν * √N ≤ 16 / 100 * √N := by linarith
    exact le_of_mul_le_mul_right k1 hrN0
  have hts : 74 / 100 ≤ t * s := by
    have k1 : 99 / 100 * (3 / 4) ≤ t * s := mul_le_mul ht4 hs (by norm_num) ht0
    linarith
  have hq2 : ‖q - (t * s) • (1 : ℍ)‖ = ν := by rw [hq1]
  have hn1 : ‖(t * s) • (1 : ℍ)‖ = t * s := by
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hq3 : |‖q‖ - t * s| ≤ ν := by
    have := abs_norm_sub_norm_le q ((t * s) • (1 : ℍ))
    rwa [hn1, hq2] at this
  have hq4 : 1 / 2 ≤ ‖q‖ := by
    have := (abs_le.mp hq3).1
    linarith
  have hq0 : ‖q‖ ≠ 0 := by linarith
  -- the turn
  set d : ℍ := ‖q‖⁻¹ • q with hd
  have hd1 : ‖d‖ = 1 := by rw [hd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq0]
  have hd2 : ‖d - 1‖ ≤ 4 * ν := by
    have k1 : d - 1 = ‖q‖⁻¹ • ((q - (t * s) • (1 : ℍ)) + (t * s - ‖q‖) • (1 : ℍ)) := by
      have k2 : (q - (t * s) • (1 : ℍ)) + (t * s - ‖q‖) • (1 : ℍ) = q - ‖q‖ • (1 : ℍ) := by
        rw [sub_smul]
        abel
      rw [hd, k2, smul_sub, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    have k3 : ‖(q - (t * s) • (1 : ℍ)) + (t * s - ‖q‖) • (1 : ℍ)‖ ≤ ν + ν := by
      refine (norm_add_le _ _).trans (add_le_add hq2.le ?_)
      rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_sub_comm]
      exact hq3
    rw [k1, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (by linarith)]
    have k4 : 0 ≤ ν := norm_nonneg _
    have k5 := mul_le_mul_of_nonneg_right hq4 k4
    linarith
  refine ⟨fun z ↦ χ' z * d, hlow.mulR hd1, ⟨‖q‖ - s, ?_⟩, ?_⟩
  · have k1 : wip w (fun z ↦ χ' z * d - φ z) φ = star d * q - wip w φ φ := by
      rw [hq, wip, wip, wip, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [star_sub, star_mul, sub_mul, smul_sub, mul_smul_comm, mul_assoc]
    have k2 : star d * q = ‖q‖ • (1 : ℍ) := by
      rw [hd, Quaternion.star_smul, smul_mul_assoc, star_mul_self', smul_smul]
      congr 1
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    rw [k1, k2, wip_self, ← hsdef, ← sub_smul]
  · have k5 : sz χ' = N := hlow.1.trans h.1.symm
    have k9 : ‖d - 1‖ * √N ≤ 64 * S := by
      have := mul_le_mul_of_nonneg_right hd2 hrN0.le
      linarith
    exact near_size ht0 ht1 hχ'z hN.le rfl k5 htη hη2 k9

end Near

/-! ## Section 12. The size of a lowest mode of small energy is nearly one -/

theorem sum_abs_sq_sub_one_le {m : ℕ} (hm : 0 < m) {a : Bx m × Fin 4 → ℍ} {φ : Bx m → ℍ}
    (ha : ∀ p, ‖a p‖ = 1) (h1 : sz φ = (m : ℝ) ^ 4) (hC : ∀ z, ‖φ z‖ ≤ 3) :
    ∑ z, |‖φ z‖ ^ 2 - 1| ≤ 12 * (m : ℝ) ^ 3 * √(en (boxNet m) a φ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (Fintype.card (Bx m) : ℝ) = (m : ℝ) ^ 4 := card_box m
  have hN0 : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have t1 : ∀ z, (m : ℝ) ^ 4 * |‖φ z‖ ^ 2 - 1| ≤ ∑ z', ‖‖φ z‖ ^ 2 - ‖φ z'‖ ^ 2‖ := by
    intro z
    have e : ∑ z', (‖φ z‖ ^ 2 - ‖φ z'‖ ^ 2) = (m : ℝ) ^ 4 * (‖φ z‖ ^ 2 - 1) := by
      have e1 : ∑ z', ‖φ z'‖ ^ 2 = (m : ℝ) ^ 4 := h1
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hN, e1]
      ring
    calc (m : ℝ) ^ 4 * |‖φ z‖ ^ 2 - 1| = |∑ z', (‖φ z‖ ^ 2 - ‖φ z'‖ ^ 2)| := by
          rw [e, abs_mul, abs_of_pos hN0]
      _ ≤ ∑ z', |‖φ z‖ ^ 2 - ‖φ z'‖ ^ 2| := abs_sum_le_sum_abs _ _
      _ = _ := rfl
  have t2 := (sum_le_sum fun z (_ : z ∈ univ) ↦ t1 z).trans (sum_pairs_le fun z ↦ ‖φ z‖ ^ 2)
  rw [← mul_sum, hN] at t2
  have t3 := le_of_mul_le_mul_left t2 hN0
  have t4 : ∀ p : Bx m × Fin 4, ‖‖φ ((boxNet m).tgt p)‖ ^ 2 - ‖φ ((boxNet m).src p)‖ ^ 2‖ ≤
      6 * (‖dl (boxNet m) a φ p‖ * 1) := by
    intro p
    have k1 := abs_norm_step_le ha φ p
    have k2 := hC ((boxNet m).tgt p)
    have k3 := hC ((boxNet m).src p)
    have k4 := norm_nonneg (φ ((boxNet m).tgt p))
    have k5 := norm_nonneg (φ ((boxNet m).src p))
    rw [Real.norm_eq_abs] at k1 ⊢
    rw [show ‖φ ((boxNet m).tgt p)‖ ^ 2 - ‖φ ((boxNet m).src p)‖ ^ 2 =
      (‖φ ((boxNet m).tgt p)‖ - ‖φ ((boxNet m).src p)‖) *
        (‖φ ((boxNet m).tgt p)‖ + ‖φ ((boxNet m).src p)‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg k4 k5)]
    calc |‖φ ((boxNet m).tgt p)‖ - ‖φ ((boxNet m).src p)‖| *
          (‖φ ((boxNet m).tgt p)‖ + ‖φ ((boxNet m).src p)‖) ≤ ‖dl (boxNet m) a φ p‖ * 6 :=
          mul_le_mul k1 (by linarith) (add_nonneg k4 k5) (norm_nonneg _)
      _ = 6 * (‖dl (boxNet m) a φ p‖ * 1) := by ring
  have t5 : ∑ p : Bx m × Fin 4, ‖dl (boxNet m) a φ p‖ * 1 ≤
      √(en (boxNet m) a φ) * (2 * (m : ℝ) ^ 2) := by
    refine sum_mul_mul_le _ _ (Real.sqrt_nonneg _) (by positivity) ?_ ?_
    · rw [Real.sq_sqrt (en_nonneg _)]
      exact le_rfl
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [hN]
      exact le_of_eq (by ring)
  have t6 := sum_le_sum fun p (_ : p ∈ (univ : Finset (Bx m × Fin 4))) ↦ t4 p
  rw [← mul_sum] at t6
  refine t3.trans ?_
  have t7 := mul_le_mul_of_nonneg_left (t6.trans (mul_le_mul_of_nonneg_left t5
    (by norm_num : (0 : ℝ) ≤ 6))) hm0.le
  refine t7.trans (le_of_eq ?_)
  ring

end

end Aperanton.LowestCovariantModesOfACube4D
