/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LinkFieldsOnABoxByTheirCurlAndTheirDivergence4D

/-!
# The certificate and the size of a least frame on a box

Namespace `Aperanton.LeastFramesOnABox4D`.

## What it binds

A field is a quaternion `u μ y` for every direction and every site; a frame is a unit quaternion
`χ y` at every site, and `turn χ u` is the field read in it. `linkSum k u` is the sum of
`‖u - 1‖ ^ 2` over the links of the box, `energy k u` the sum of the squared distances of the
plaquettes from the unit over the ordered pairs of axes, `size k u` the sum over the four directions
of the square roots of the sums of `‖u - 1‖ ^ 4`. `LeastFrame k u` says that no frame makes
`linkSum` smaller. `imPart k u` is the imaginary part on the links of the box, zero across the
walls.

## What it proves

1. THE FIRST VARIATION (`div_eq_zero_of_leastFrame`): in a least frame the imaginary part has
   divergence zero at every site of the box, at the walls too.
2. THE CERTIFICATE (`certificate`, `leastFrame_of_div`): a field without divergence, with real parts
   at least `3 / 4` and an imaginary part of size at most `1 / 6656`, is read in a least frame, and
   every other frame costs at least half of its squared increments more.
3. ONE UP TO A CONSTANT (`exists_const_of_leastFrame`): if a least frame has a size at most
   `1 / 6656`, every other least frame of the field differs from it by one constant quaternion.
4. THE SIZE (`size_le_energy`): a least frame of size at most `1 / 6656` has a size at most `120`
   times the energy, and the squared increments of its imaginary part are at most twice the energy.

## The use

The gauge theorem for fields of small energy on a cube: (2) to (4) are its analytic half, with
constants that do not see the side of the cube. They hold for the cubes of side `3 L` of one block
step and for the cubes of any level of a tower.

## The proof

(1) A frame that is the unit off one site changes only the links that touch it; if no unit
quaternion there makes their sum longer, this sum is a real number, and its imaginary part is the
divergence. (2) The cost of a frame `χ` is `re u ‖∇χ‖ ^ 2` minus twice a mixed term; without
divergence a constant may be taken off `χ` in the mixed term, and the inequality of the fourth
powers of root 2960 bounds it by the size times the squared increments. (4) The curl of the
imaginary part is the difference of the two ways round a plaquette up to the squares of its links,
so root 2960 bounds the size by the energy plus the square of the size.

## The row

Root 2960 holds the two estimates on a box by curl, divergence and increments.

## The constants at the values the hypotheses force

`1 / 6656` and `120` are free of the sides of the box and of the number of its sites. A cold field
has an energy far below both.

## The controls

The unit field has size and energy zero and is its own least frame. The forged claim leaves out the
bound of the size in (4): a field can be read in a least frame with a large size.

## The names it supplies

`sq_norm_eq`; `sq_norm_im_eq`; `dot`; `dot_add_left`; `dot_sub_right`; `dot_sum_left`;
`dot_zero_left`; `dot_smul_right`; `dot_self`; `dot_le`; `dot_one`; `abs_re_le`; `norm_im_le`;
`im_sub_one`; `sq_norm_sub_one`; `re_eq_of_unit`; `sq_norm_sub_one_le`; `norm_turned`;
`turn_identity`; `LinkField`; `UnitLinks`; `UnitFrame`; `turn`; `linkSum`; `gap`; `energy`;
`size`; `LeastFrame`; `imPart`; `imPart_livesOn`; `imPart_of_mem`; `norm_imPart_le`;
`unitLinks_turn`; `unitFrame_mul`; `turn_turn`; `size_nonneg`; `energy_nonneg`;
`mul_star_of_unit`; `star_mul_of_unit`; `links_of_plaq`; `gap_turn`; `norm_gap_turn`;
`energy_turn`; `sum_sqrt_imPart_le`; `sq_norm_sub_one_le_size`; `re_ge_of_size`; `hub`;
`unitFrame_update`; `re_left`; `re_right`; `re_turn_update`; `sum_re_turn_update`; `dot_hub_le`;
`im_hub`; `imHom`; `imHom_apply`; `sum_divPart_eq`; `div_eq_zero_of_leastFrame`;
`two_mul_sqrt_mul_sqrt_le`; `linkSum_turn`; `exists_const_frame`; `sum_imPart_mul_inc_eq`;
`sum_dot_sub_const`; `two_mul_sum_dot_le`; `certificate`; `leastFrame_of_div`;
`exists_const_of_leastFrame`; `curl_eq`; `sq_curl_le`; `sum_plaqs_up_le`; `sum_plaqs_le`;
`sum_four_links_le`; `sum_plaqs_le_of_four`; `half_curl_le`; `size_le_imPart`;
`sum_sqrt_imPart_le_curl_div`; `sum_inc_imPart_le`; `size_le_energy`.

## The domain of the statements

Every field of unit quaternions on every box in four dimensions with sides between `n` and `2 n`.
-/

set_option autoImplicit false

namespace Aperanton.LeastFramesOnABox4D

open Finset
open scoped InnerProductSpace Quaternion
open Aperanton.LinkFieldsOnABox4D

noncomputable section

/-! ## 1. Unit quaternions -/

theorem sq_norm_eq (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem sq_norm_im_eq (a : ℍ) : ‖a.im‖ ^ 2 = a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  have h := sq_norm_eq a.im
  simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at h
  rw [h]
  ring

/-- The pairing of two quaternions: the real part of `a` times the conjugate of `b`. -/
def dot (a b : ℍ) : ℝ := (a * star b).re

theorem dot_add_left (a b c : ℍ) : dot (a + b) c = dot a c + dot b c :=
  inner_add_left (𝕜 := ℝ) a b c

theorem dot_sub_right (a b c : ℍ) : dot a (b - c) = dot a b - dot a c :=
  inner_sub_right (𝕜 := ℝ) a b c

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℍ) (c : ℍ) :
    dot (∑ i ∈ s, f i) c = ∑ i ∈ s, dot (f i) c :=
  sum_inner (𝕜 := ℝ) s f c

theorem dot_zero_left (c : ℍ) : dot 0 c = 0 :=
  inner_zero_left (𝕜 := ℝ) c

theorem dot_smul_right (a b : ℍ) (r : ℝ) : dot a (r • b) = r * dot a b :=
  real_inner_smul_right a b r

theorem dot_self (a : ℍ) : dot a a = ‖a‖ ^ 2 :=
  real_inner_self_eq_norm_sq a

theorem dot_le (a b : ℍ) : dot a b ≤ ‖a‖ * ‖b‖ :=
  real_inner_le_norm a b

theorem dot_one (a : ℍ) : dot a 1 = a.re := by
  unfold dot
  rw [star_one, mul_one]

theorem abs_re_le (a : ℍ) : |a.re| ≤ ‖a‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_norm_eq]
  nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]

theorem norm_im_le (a : ℍ) : ‖a.im‖ ≤ ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_norm_im_eq, sq_norm_eq]
  nlinarith [sq_nonneg a.re]

theorem im_sub_one (a : ℍ) : (a - 1).im = a.im := by
  rw [Quaternion.im_sub, Quaternion.im_one, sub_zero]

theorem sq_norm_sub_one (a : ℍ) : ‖a - 1‖ ^ 2 = ‖a‖ ^ 2 + 1 - 2 * a.re := by
  rw [sq_norm_eq, sq_norm_eq]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  ring

theorem re_eq_of_unit {u : ℍ} (hu : ‖u‖ = 1) : u.re = 1 - ‖u - 1‖ ^ 2 / 2 := by
  rw [sq_norm_sub_one, hu]
  ring

/-- Near the unit the distance from the unit is the length of the imaginary part. -/
theorem sq_norm_sub_one_le {u : ℍ} (hu : ‖u‖ = 1) (hr : 3 / 4 ≤ u.re) :
    ‖u - 1‖ ^ 2 ≤ 8 / 7 * ‖u.im‖ ^ 2 := by
  have h2 := sq_norm_eq u
  have h3 := sq_norm_im_eq u
  have h4 : u.re ≤ 1 := by
    have h := (abs_le.1 (abs_re_le u)).2
    rwa [hu] at h
  rw [sq_norm_sub_one]
  rw [hu] at h2 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hr)]

theorem norm_turned {a b u : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖star a * u * b‖ = ‖u‖ := by
  rw [norm_mul, norm_mul, Quaternion.norm_star, ha, hb, one_mul, mul_one]

/-- **A link in a turned frame.** -/
theorem turn_identity {a b u : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖star a * u * b - 1‖ ^ 2 =
      ‖u - 1‖ ^ 2 + u.re * ‖b - a‖ ^ 2 - 2 * dot (u.im * (b - a)) a := by
  have ha2 := sq_norm_eq a
  have hb2 := sq_norm_eq b
  rw [ha] at ha2
  rw [hb] at hb2
  rw [sq_norm_sub_one, sq_norm_sub_one, norm_turned ha hb, sq_norm_eq (b - a), dot]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  linear_combination u.re * ha2 + u.re * hb2

/-! ## 2. Fields and frames -/

/-- A field on the links: a quaternion for every direction and every site. -/
abbrev LinkField : Type := Fin 4 → Pt → ℍ

/-- All links are unit quaternions. -/
def UnitLinks (u : LinkField) : Prop := ∀ μ y, ‖u μ y‖ = 1

/-- All frames are unit quaternions. -/
def UnitFrame (χ : Pt → ℍ) : Prop := ∀ y, ‖χ y‖ = 1

/-- The field, read in the frame `χ`. -/
def turn (χ : Pt → ℍ) (u : LinkField) : LinkField := fun μ y ↦ star (χ y) * u μ y * χ (up y μ)

/-- The sum of the squared distances of the links of the box from the unit. -/
def linkSum (k : Pt) (u : LinkField) : ℝ := ∑ μ, ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 2

/-- The difference of the products along the two ways round a plaquette; its length is the
distance of the plaquette from the unit. -/
def gap (u : LinkField) (a b : Fin 4) (y : Pt) : ℍ := u a y * u b (up y a) - u b y * u a (up y b)

/-- The squared field strength of the box, over the ordered pairs of axes. -/
def energy (k : Pt) (u : LinkField) : ℝ := ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖gap u a b y‖ ^ 2

/-- The size of a field in the fourth powers. -/
def size (k : Pt) (u : LinkField) : ℝ := ∑ μ, √(∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4)

/-- The field is read in a least frame: no other frame makes the sum over the links smaller. -/
def LeastFrame (k : Pt) (u : LinkField) : Prop :=
  ∀ χ, UnitFrame χ → linkSum k u ≤ linkSum k (turn χ u)

/-- The imaginary part of the field on the links of the box, zero across the walls. -/
def imPart (k : Pt) (u : LinkField) : LinkField :=
  fun μ y ↦ if y μ + 1 < k μ then (u μ y).im else 0

section Basic

variable {k : Pt} {u : LinkField} {χ χ' : Pt → ℍ}

theorem imPart_livesOn (k : Pt) (u : LinkField) (a : Fin 4) : LivesOn k a (imPart k u a) :=
  fun _ hy ↦ ite_eq_right hy

theorem imPart_of_mem {μ : Fin 4} {y : Pt} (hy : y ∈ links k μ) : imPart k u μ y = (u μ y).im :=
  ite_eq_left (mem_links.1 hy).2

theorem norm_imPart_le {μ : Fin 4} {y : Pt} (hy : y ∈ links k μ) :
    ‖imPart k u μ y‖ ≤ ‖u μ y - 1‖ := by
  rw [imPart_of_mem hy, ← im_sub_one]
  exact norm_im_le _

theorem unitLinks_turn (hu : UnitLinks u) (hχ : UnitFrame χ) : UnitLinks (turn χ u) :=
  fun μ y ↦ (norm_turned (hχ y) (hχ (up y μ))).trans (hu μ y)

theorem unitFrame_mul (hχ : UnitFrame χ) (hχ' : UnitFrame χ') :
    UnitFrame fun y ↦ χ y * χ' y := fun y ↦ by
  rw [norm_mul, hχ y, hχ' y, one_mul]

theorem turn_turn (χ χ' : Pt → ℍ) (u : LinkField) :
    turn χ' (turn χ u) = turn (fun y ↦ χ y * χ' y) u := by
  funext μ y
  simp only [turn, star_mul, mul_assoc]

theorem size_nonneg (k : Pt) (u : LinkField) : 0 ≤ size k u :=
  sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem energy_nonneg (k : Pt) (u : LinkField) : 0 ≤ energy k u :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem mul_star_of_unit {a : ℍ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ha, one_mul,
    Quaternion.coe_one]

theorem star_mul_of_unit {a : ℍ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ha, one_mul,
    Quaternion.coe_one]

/-- The four links of a plaquette with two different axes are links of the box. -/
theorem links_of_plaq {a b : Fin 4} (hab : a ≠ b) {y : Pt} (hy : y ∈ plaqs k a b) :
    y ∈ links k a ∧ up y a ∈ links k b ∧ y ∈ links k b ∧ up y b ∈ links k a := by
  obtain ⟨h2, h3, h4⟩ := mem_plaqs.1 hy
  have h5 : up y a b + 1 < k b := by
    rw [up_of_ne _ hab.symm]
    exact h4
  have h6 : up y b a + 1 < k a := by
    rw [up_of_ne _ hab]
    exact h3
  have m1 : y ∈ links k a := mem_links.2 ⟨h2, h3⟩
  have m2 : y ∈ links k b := mem_links.2 ⟨h2, h4⟩
  exact ⟨m1, mem_links.2 ⟨up_mem_sites m1, h5⟩, m2, mem_links.2 ⟨up_mem_sites m2, h6⟩⟩

theorem gap_turn (hχ : UnitFrame χ) (u : LinkField) (a b : Fin 4) (y : Pt) :
    gap (turn χ u) a b y = star (χ y) * gap u a b y * χ (up (up y a) b) := by
  have h : ∀ p q r s t : ℍ, ‖r‖ = 1 → p * q * r * (star r * s * t) = p * (q * s) * t := by
    intro p q r s t hr
    calc p * q * r * (star r * s * t) = p * q * (r * star r) * s * t := by
          simp only [mul_assoc]
      _ = p * (q * s) * t := by
          rw [mul_star_of_unit hr, mul_one, mul_assoc p q s]
  unfold gap turn
  rw [h _ _ _ _ _ (hχ (up y a)), h _ _ _ _ _ (hχ (up y b)), up_comm y b a, mul_sub, sub_mul]

theorem norm_gap_turn (hχ : UnitFrame χ) (u : LinkField) (a b : Fin 4) (y : Pt) :
    ‖gap (turn χ u) a b y‖ = ‖gap u a b y‖ := by
  rw [gap_turn hχ]
  exact norm_turned (hχ _) (hχ _)

/-- The energy does not see the frame. -/
theorem energy_turn (hχ : UnitFrame χ) (k : Pt) (u : LinkField) :
    energy k (turn χ u) = energy k u := by
  unfold energy
  simp only [norm_gap_turn hχ]

/-- The imaginary parts are not larger than the links, in the fourth powers. -/
theorem sum_sqrt_imPart_le (k : Pt) (u : LinkField) :
    ∑ μ, √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4) ≤ size k u := by
  refine sum_le_sum fun μ _ ↦ Real.sqrt_le_sqrt ?_
  have h : ∑ y ∈ links k μ, ‖imPart k u μ y‖ ^ 4 = ∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4 := by
    refine sum_subset (filter_subset _ _) fun y hy hy' ↦ ?_
    have h2 : ¬ y μ + 1 < k μ := fun h2 ↦ hy' (mem_links.2 ⟨hy, h2⟩)
    rw [imPart_livesOn k u μ y h2, norm_zero]
    exact zero_pow four_ne_zero
  rw [← h]
  exact sum_le_sum fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_imPart_le hy) 4

/-- A field of small size is near the unit at every link. -/
theorem sq_norm_sub_one_le_size {μ : Fin 4} {y : Pt} (hy : y ∈ links k μ) :
    ‖u μ y - 1‖ ^ 2 ≤ size k u := by
  have h1 : ‖u μ y - 1‖ ^ 4 ≤ ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4 :=
    single_le_sum (f := fun y ↦ ‖u μ y - 1‖ ^ 4) (fun y _ ↦ pow_nonneg (norm_nonneg _) 4) hy
  have h2 : √(∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4) ≤ size k u :=
    single_le_sum (f := fun μ ↦ √(∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4))
      (fun _ _ ↦ Real.sqrt_nonneg _) (mem_univ μ)
  have h3 := Real.sqrt_le_sqrt h1
  have e : ‖u μ y - 1‖ ^ 4 = (‖u μ y - 1‖ ^ 2) ^ 2 := by ring
  rw [e, Real.sqrt_sq (sq_nonneg _)] at h3
  exact h3.trans h2

theorem re_ge_of_size (hu : UnitLinks u) (hs : size k u ≤ 1 / 2) {μ : Fin 4} {y : Pt}
    (hy : y ∈ links k μ) : 3 / 4 ≤ (u μ y).re := by
  have h := sq_norm_sub_one_le_size (u := u) hy
  rw [re_eq_of_unit (hu μ y)]
  linarith

end Basic

/-! ## 3. The first variation: a least frame has divergence zero -/

section Variation

variable {k z : Pt} {u : LinkField} {g : ℍ}

/-- The links that start at a site plus the conjugates of those that end there. -/
def hub (k : Pt) (u : LinkField) (z : Pt) : ℍ :=
  ∑ μ, ((if z μ + 1 < k μ then u μ z else 0) + if 0 < z μ then star (u μ (dn z μ)) else 0)

theorem unitFrame_update (hg : ‖g‖ = 1) (z : Pt) :
    UnitFrame (Function.update (fun _ ↦ (1 : ℍ)) z g) := fun y ↦ by
  by_cases h : y = z
  · rw [h, Function.update_self, hg]
  · rw [Function.update_of_ne h, norm_one]

theorem re_left (x g : ℍ) : (star g * x * 1).re = x.re + dot x (g - 1) := by
  unfold dot
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  ring

theorem re_right (x g : ℍ) : (star 1 * x * g).re = x.re + dot (star x) (g - 1) := by
  unfold dot
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  ring

/-- One frame turned: only the links that touch its site change. -/
theorem re_turn_update (u : LinkField) (z : Pt) (g : ℍ) (μ : Fin 4) (y : Pt) :
    (turn (Function.update (fun _ ↦ (1 : ℍ)) z g) u μ y).re = (u μ y).re +
      ((if y = z then dot (u μ y) (g - 1) else 0) +
        if up y μ = z then dot (star (u μ (dn (up y μ) μ))) (g - 1) else 0) := by
  unfold turn
  rw [dn_up]
  by_cases h1 : y = z
  · have h2 : ¬ up y μ = z := fun h2 ↦ by
      have h3 := congrFun (h2.trans h1.symm) μ
      rw [up_self] at h3
      omega
    rw [ite_eq_left h1, ite_eq_right h2, Function.update_of_ne h2, h1, Function.update_self,
      add_zero]
    exact re_left _ _
  · by_cases h2 : up y μ = z
    · rw [ite_eq_right h1, ite_eq_left h2, Function.update_of_ne h1, h2, Function.update_self,
        zero_add]
      exact re_right _ _
    · rw [ite_eq_right h1, ite_eq_right h2, Function.update_of_ne h1, Function.update_of_ne h2,
        add_zero, add_zero, star_one, one_mul, mul_one]

theorem sum_re_turn_update (hz : z ∈ sites k) (u : LinkField) (g : ℍ) :
    ∑ μ, ∑ y ∈ links k μ, (turn (Function.update (fun _ ↦ (1 : ℍ)) z g) u μ y).re =
      ∑ μ, ∑ y ∈ links k μ, (u μ y).re + dot (hub k u z) (g - 1) := by
  unfold hub
  rw [dot_sum_left, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  have e0 : ∑ y ∈ links k μ, (turn (Function.update (fun _ ↦ (1 : ℍ)) z g) u μ y).re =
      ∑ y ∈ links k μ, (u μ y).re +
        (∑ y ∈ links k μ, (if y = z then dot (u μ y) (g - 1) else 0) +
          ∑ y ∈ links k μ,
            if up y μ = z then dot (star (u μ (dn (up y μ) μ))) (g - 1) else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ re_turn_update u z g μ y
  have e1 : ∑ y ∈ links k μ, (if up y μ = z then
      dot (star (u μ (dn (up y μ) μ))) (g - 1) else 0) =
      ∑ y ∈ (sites k).filter (fun y ↦ 0 < y μ),
        if y = z then dot (star (u μ (dn y μ))) (g - 1) else 0 :=
    sum_up k μ fun y ↦ if y = z then dot (star (u μ (dn y μ))) (g - 1) else 0
  have e2 : ∑ y ∈ links k μ, (if y = z then dot (u μ y) (g - 1) else 0) =
      dot (if z μ + 1 < k μ then u μ z else 0) (g - 1) := by
    by_cases h : z μ + 1 < k μ
    · have e : ∑ y ∈ links k μ, (if y = z then dot (u μ y) (g - 1) else 0) =
          if z = z then dot (u μ z) (g - 1) else 0 :=
        sum_eq_single_of_mem z (mem_links.2 ⟨hz, h⟩) fun y _ hy ↦ ite_eq_right hy
      rw [ite_eq_left h, e, ite_eq_left (rfl : z = z)]
    · rw [ite_eq_right h, dot_zero_left]
      refine sum_eq_zero fun y hy ↦ ite_eq_right fun e ↦ h ?_
      rw [← e]
      exact (mem_links.1 hy).2
  have e3 : ∑ y ∈ (sites k).filter (fun y ↦ 0 < y μ),
      (if y = z then dot (star (u μ (dn y μ))) (g - 1) else 0) =
      dot (if 0 < z μ then star (u μ (dn z μ)) else 0) (g - 1) := by
    by_cases h : 0 < z μ
    · have e : ∑ y ∈ (sites k).filter (fun y ↦ 0 < y μ),
          (if y = z then dot (star (u μ (dn y μ))) (g - 1) else 0) =
          if z = z then dot (star (u μ (dn z μ))) (g - 1) else 0 :=
        sum_eq_single_of_mem z (mem_filter.2 ⟨hz, h⟩) fun y _ hy ↦ ite_eq_right hy
      rw [ite_eq_left h, e, ite_eq_left (rfl : z = z)]
    · rw [ite_eq_right h, dot_zero_left]
      refine sum_eq_zero fun y hy ↦ ite_eq_right fun e ↦ h ?_
      rw [← e]
      exact (mem_filter.1 hy).2
  rw [e0, e1, e2, e3, dot_add_left]

/-- In a least frame no unit quaternion at one site makes the sum of the links longer. -/
theorem dot_hub_le (hl : LeastFrame k u) (hz : z ∈ sites k) (hg : ‖g‖ = 1) :
    dot (hub k u z) (g - 1) ≤ 0 := by
  have hχ := unitFrame_update hg z
  have h1 := hl _ hχ
  have e : ∀ v : LinkField, (∀ μ y, ‖v μ y‖ = ‖u μ y‖) →
      linkSum k v = ∑ μ, ∑ y ∈ links k μ, (‖u μ y‖ ^ 2 + 1) -
        2 * ∑ μ, ∑ y ∈ links k μ, (v μ y).re := by
    intro v hv
    unfold linkSum
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sq_norm_sub_one, hv]
  rw [e u fun _ _ ↦ rfl, e (turn (Function.update (fun _ ↦ (1 : ℍ)) z g) u) fun μ y ↦
    norm_turned (hχ y) (hχ (up y μ)), sum_re_turn_update hz] at h1
  linarith

/-- **AT EVERY SITE OF A LEAST FRAME** the links that start there plus the conjugates of those
that end there are a real number. -/
theorem im_hub (hl : LeastFrame k u) (hz : z ∈ sites k) : (hub k u z).im = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = hub k u z := ⟨_, rfl⟩
  have h1 : ∀ g : ℍ, ‖g‖ = 1 → dot N (g - 1) ≤ 0 := fun g hg ↦ by
    rw [hN]
    exact dot_hub_le hl hz hg
  rw [← hN]
  by_cases h0 : N = 0
  · rw [h0, Quaternion.im_zero]
  · have hp : 0 < ‖N‖ := norm_pos_iff.2 h0
    have hg : ‖(‖N‖⁻¹ : ℝ) • N‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
    have h2 := h1 _ hg
    have h4 : ‖N‖⁻¹ * ‖N‖ ^ 2 = ‖N‖ := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    rw [dot_sub_right, dot_smul_right, dot_self, dot_one, h4] at h2
    have h5 := sq_norm_eq N
    have h6 := sq_norm_im_eq N
    have h7 : ‖N‖ ^ 2 ≤ N.re ^ 2 := pow_le_pow_left₀ hp.le (by linarith) 2
    have h8 : ‖N.im‖ ^ 2 ≤ 0 := by linarith
    have h9 : ‖N.im‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h8 (sq_nonneg _))
    exact norm_eq_zero.1 h9

/-- The imaginary part as a map of groups. -/
def imHom : ℍ →+ ℍ where
  toFun := fun a ↦ a.im
  map_zero' := Quaternion.im_zero
  map_add' := fun a b ↦ Quaternion.im_add a b

theorem imHom_apply (a : ℍ) : imHom a = a.im := rfl

theorem sum_divPart_eq (hz : z ∈ sites k) (u : LinkField) :
    ∑ μ, divPart (imPart k u μ) μ z = (hub k u z).im := by
  rw [← imHom_apply]
  unfold hub
  rw [map_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  have e1 : imHom (if z μ + 1 < k μ then u μ z else 0) = imPart k u μ z := by
    unfold imPart
    by_cases h : z μ + 1 < k μ
    · rw [ite_eq_left h, ite_eq_left h, imHom_apply]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  have e2 : imHom (if 0 < z μ then star (u μ (dn z μ)) else 0) =
      -(if 0 < z μ then imPart k u μ (dn z μ) else 0) := by
    by_cases h : 0 < z μ
    · rw [ite_eq_left h, ite_eq_left h, imPart_of_mem (dn_mem_links hz h), imHom_apply,
        Quaternion.im_star]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, neg_zero]
  rw [map_add, e1, e2]
  exact sub_eq_add_neg _ _

/-- **A LEAST FRAME HAS DIVERGENCE ZERO**, at the walls too. -/
theorem div_eq_zero_of_leastFrame (hl : LeastFrame k u) (hz : z ∈ sites k) :
    ∑ μ, divPart (imPart k u μ) μ z = 0 := by
  rw [sum_divPart_eq hz, im_hub hl hz]

end Variation

/-! ## 4. The certificate: a frame without divergence and of small size is a least one -/

section Certificate

variable {k : Pt} {n : ℝ} {u : LinkField} {χ : Pt → ℍ}

theorem two_mul_sqrt_mul_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (√x * √y) ≤ 8 * x + y / 8 := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith [sq_nonneg (8 * √x - √y)]

/-- The sum over the links in a turned frame. -/
theorem linkSum_turn (hχ : UnitFrame χ) (k : Pt) (u : LinkField) :
    linkSum k (turn χ u) = linkSum k u +
      ∑ μ, ∑ y ∈ links k μ, (u μ y).re * ‖χ (up y μ) - χ y‖ ^ 2 -
        2 * ∑ μ, ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y) := by
  unfold linkSum
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [imPart_of_mem hy]
  exact turn_identity (hχ y) (hχ (up y μ))

/-- A frame is close to a constant in the fourth powers, by its increments. -/
theorem exists_const_frame (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (χ : Pt → ℍ) :
    ∃ q : ℍ, √(∑ y ∈ sites k, ‖χ y - q‖ ^ 4) ≤
      104 * ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2 :=
  exists_const_sqrt_pow_four_le hn hk hk' χ

/-- The divergence theorem for the imaginary part of a field against a frame. -/
theorem sum_imPart_mul_inc_eq (k : Pt) (u : LinkField) (χ : Pt → ℍ) :
    ∑ μ, ∑ y ∈ links k μ, imPart k u μ y * (χ (up y μ) - χ y) =
      -∑ y ∈ sites k, (∑ μ, divPart (imPart k u μ) μ y) * χ y :=
  sum_mul_inc_eq (imPart_livesOn k u) χ

/-- Without divergence a constant may be taken off the frame. -/
theorem sum_dot_sub_const (hd : ∀ z ∈ sites k, ∑ μ, divPart (imPart k u μ) μ z = 0)
    (χ : Pt → ℍ) (q : ℍ) :
    ∑ μ, ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y) =
      ∑ μ, ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) := by
  have h2 := sum_imPart_mul_inc_eq k u χ
  have h3 : ∑ y ∈ sites k, (∑ μ, divPart (imPart k u μ) μ y) * χ y = 0 :=
    sum_eq_zero fun y hy ↦ by rw [hd y hy, zero_mul]
  rw [h3, neg_zero] at h2
  have h4 : ∑ μ, ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) q = 0 := by
    have h5 : dot (∑ μ, ∑ y ∈ links k μ, imPart k u μ y * (χ (up y μ) - χ y)) q = 0 := by
      rw [h2, dot_zero_left]
    rw [dot_sum_left] at h5
    exact (sum_congr rfl fun μ _ ↦ (dot_sum_left _ _ _).symm).trans h5
  simp only [dot_sub_right, sum_sub_distrib]
  rw [h4, sub_zero]

/-- The mixed term of one direction, by the fourth powers. -/
theorem two_mul_sum_dot_le (k : Pt) (u : LinkField) (χ : Pt → ℍ) (q : ℍ) (μ : Fin 4) :
    2 * ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) ≤
      8 * (√(∑ y ∈ sites k, ‖χ y - q‖ ^ 4) * √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4)) +
        (∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2) / 8 := by
  have a1 : ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) ≤
      ∑ y ∈ links k μ, ‖χ y - q‖ * ‖imPart k u μ y‖ * ‖χ (up y μ) - χ y‖ := by
    refine sum_le_sum fun y _ ↦ (dot_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]
    ring
  have a2 := sum_three_le (links k μ) (fun y ↦ ‖χ y - q‖) (fun y ↦ ‖imPart k u μ y‖)
    fun y ↦ ‖χ (up y μ) - χ y‖
  have b1 : √(∑ y ∈ links k μ, ‖χ y - q‖ ^ 4) ≤ √(∑ y ∈ sites k, ‖χ y - q‖ ^ 4) :=
    Real.sqrt_le_sqrt (sum_links_le k μ fun y ↦ pow_nonneg (norm_nonneg _) 4)
  have b2 : √(∑ y ∈ links k μ, ‖imPart k u μ y‖ ^ 4) ≤
      √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4) :=
    Real.sqrt_le_sqrt (sum_links_le k μ fun y ↦ pow_nonneg (norm_nonneg _) 4)
  have a3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul b1 b2
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg (∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2))
  have a4 := two_mul_sqrt_mul_sqrt_le (mul_nonneg (Real.sqrt_nonneg (∑ y ∈ sites k,
    ‖χ y - q‖ ^ 4)) (Real.sqrt_nonneg (∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4)))
    (sum_nonneg fun y (_ : y ∈ links k μ) ↦ sq_nonneg ‖χ (up y μ) - χ y‖)
  have a5 := a1.trans (a2.trans a3)
  linarith

/-- **THE CERTIFICATE.** A field without divergence, with real parts at least `3 / 4` and a small
imaginary part in the fourth powers, is read in a least frame, and every other frame costs at least
half of its squared increments. -/
theorem certificate (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hd : ∀ z ∈ sites k, ∑ μ, divPart (imPart k u μ) μ z = 0)
    (hr : ∀ μ, ∀ y ∈ links k μ, 3 / 4 ≤ (u μ y).re)
    (hs : ∑ μ, √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4) ≤ 1 / 6656) (hχ : UnitFrame χ) :
    linkSum k u + 1 / 2 * ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2 ≤
      linkSum k (turn χ u) := by
  obtain ⟨q, hq⟩ := exists_const_frame hn hk hk' χ
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = √(∑ y ∈ sites k, ‖χ y - q‖ ^ 4) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ μ, √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4) := ⟨_, rfl⟩
  rw [← hD, ← hA] at hq
  rw [← hW] at hs
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h7 : 2 * ∑ μ, ∑ y ∈ links k μ, dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) ≤
      8 * (A * W) + D / 8 := by
    have h := sum_le_sum fun μ (_ : μ ∈ (univ : Finset (Fin 4))) ↦ two_mul_sum_dot_le k u χ q μ
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← hD, ← hA, ← hW] at h
    exact h
  have h8 : 3 / 4 * D ≤ ∑ μ, ∑ y ∈ links k μ, (u μ y).re * ‖χ (up y μ) - χ y‖ ^ 2 := by
    rw [hD, mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (hr μ y hy) (sq_nonneg _)
  have h9 : A * W ≤ 104 * D * (1 / 6656) := mul_le_mul hq hs hW0 (by positivity)
  rw [linkSum_turn hχ, sum_dot_sub_const hd χ q, ← hD]
  linarith

/-- A field of small size without divergence is read in a least frame. -/
theorem leastFrame_of_div (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hu : UnitLinks u) (hs : size k u ≤ 1 / 6656)
    (hd : ∀ z ∈ sites k, ∑ μ, divPart (imPart k u μ) μ z = 0) : LeastFrame k u := by
  intro χ hχ
  have h := certificate hn hk hk' hd (fun μ y hy ↦ re_ge_of_size hu (by linarith) hy)
    ((sum_sqrt_imPart_le k u).trans hs) hχ
  have h1 : 0 ≤ ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **THE LEAST FRAME IS ONE UP TO A CONSTANT**, for a field that has one of small size. -/
theorem exists_const_of_leastFrame (hn : 0 < n) (hk : ∀ μ, n ≤ k μ)
    (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (hu : UnitLinks u) (hs : size k u ≤ 1 / 6656)
    (hl : LeastFrame k u) (hχ : UnitFrame χ) (hl' : LeastFrame k (turn χ u)) :
    ∃ q : ℍ, ∀ y ∈ sites k, χ y = q := by
  have h := certificate hn hk hk' (fun z hz ↦ div_eq_zero_of_leastFrame hl hz)
    (fun μ y hy ↦ re_ge_of_size hu (by linarith) hy) ((sum_sqrt_imPart_le k u).trans hs) hχ
  have hχ' : UnitFrame fun y ↦ star (χ y) := fun y ↦ by
    rw [Quaternion.norm_star]
    exact hχ y
  have h1 : linkSum k (turn χ u) ≤ linkSum k u := by
    have h2 := hl' _ hχ'
    have hs : ∀ y, χ y * star (χ y) = 1 := fun y ↦ mul_star_of_unit (hχ y)
    have e : turn (fun y ↦ star (χ y)) (turn χ u) = u := by
      rw [turn_turn]
      funext μ y
      simp only [turn, hs, star_one, one_mul, mul_one]
    rwa [e] at h2
  have h3 : ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2 ≤ 0 := by linarith
  obtain ⟨q, hq⟩ := exists_const_frame hn hk hk' χ
  refine ⟨q, fun y hy ↦ ?_⟩
  have h4 : √(∑ y ∈ sites k, ‖χ y - q‖ ^ 4) = 0 :=
    le_antisymm (hq.trans (by linarith)) (Real.sqrt_nonneg _)
  have h5 : ∑ y ∈ sites k, ‖χ y - q‖ ^ 4 = 0 :=
    (Real.sqrt_eq_zero (sum_nonneg fun y _ ↦ pow_nonneg (norm_nonneg _) 4)).1 h4
  have h6 := (sum_eq_zero_iff_of_nonneg fun y _ ↦ pow_nonneg (norm_nonneg (χ y - q)) 4).1 h5 y hy
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff four_ne_zero).1 h6))

end Certificate

/-! ## 5. The size of a least frame, by the energy -/

section Size

variable {k : Pt} {n : ℝ} {u : LinkField}

/-- The curl of the imaginary part is the difference of the two ways round the plaquette, up to the
squares of its four links. -/
theorem curl_eq {u : LinkField} {a b : Fin 4} {y : Pt} (h1 : y ∈ links k a)
    (h2 : up y a ∈ links k b) (h3 : y ∈ links k b) (h4 : up y b ∈ links k a) :
    inc (imPart k u) a b y - inc (imPart k u) b a y =
      ((u a y - 1) * (u b (up y a) - 1) - (u b y - 1) * (u a (up y b) - 1) - gap u a b y).im := by
  unfold inc
  rw [imPart_of_mem h1, imPart_of_mem h2, imPart_of_mem h3, imPart_of_mem h4,
    ← Quaternion.im_sub, ← Quaternion.im_sub, ← Quaternion.im_sub]
  refine congrArg (fun x : ℍ ↦ x.im) ?_
  unfold gap
  noncomm_ring

theorem sq_curl_le {u : LinkField} {a b : Fin 4} {y : Pt} (h1 : y ∈ links k a)
    (h2 : up y a ∈ links k b) (h3 : y ∈ links k b) (h4 : up y b ∈ links k a) :
    ‖inc (imPart k u) a b y - inc (imPart k u) b a y‖ ^ 2 ≤ 2 * ‖gap u a b y‖ ^ 2 +
      2 * (‖u a y - 1‖ ^ 4 + ‖u b (up y a) - 1‖ ^ 4 + ‖u b y - 1‖ ^ 4 +
        ‖u a (up y b) - 1‖ ^ 4) := by
  obtain ⟨p, hp⟩ : ∃ p, p = ‖u a y - 1‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖u b (up y a) - 1‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖u b y - 1‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖u a (up y b) - 1‖ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ‖gap u a b y‖ := ⟨_, rfl⟩
  have e : ‖inc (imPart k u) a b y - inc (imPart k u) b a y‖ ≤ p * q + r * s + G := by
    rw [curl_eq h1 h2 h3 h4]
    refine (norm_im_le _).trans ((norm_sub_le _ _).trans ?_)
    rw [← hG]
    refine add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) le_rfl
    rw [norm_mul, norm_mul, ← hp, ← hq, ← hr, ← hs]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [← hp, ← hq, ← hr, ← hs, ← hG]
  refine h5.trans ?_
  nlinarith [sq_nonneg (p * q + r * s - G), sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (r ^ 2 - s ^ 2),
    sq_nonneg (p * q - r * s)]

/-- The sum over the plaquettes of a function of one of their sites that is not the first. -/
theorem sum_plaqs_up_le {a b : Fin 4} (hab : a ≠ b) (k : Pt) {f : Pt → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ plaqs k a b, f (up y a) ≤ ∑ y ∈ links k b, f y := by
  have h1 : ∑ y ∈ plaqs k a b, f (up y a) = ∑ y ∈ (plaqs k a b).image (fun y ↦ up y a), f y := by
    refine (sum_image fun y _ y' _ h ↦ ?_).symm
    have h2 := congrArg (fun z ↦ dn z a) h
    beta_reduce at h2
    rwa [dn_up, dn_up] at h2
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun y _ _ ↦ hf y
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  obtain ⟨h2, h3, h4⟩ := mem_plaqs.1 hy
  have h5 : up y a b + 1 < k b := by
    rw [up_of_ne _ hab.symm]
    exact h4
  exact mem_links.2 ⟨up_mem_sites (mem_links.2 ⟨h2, h3⟩), h5⟩

theorem sum_plaqs_le {a b : Fin 4} (k : Pt) {f : Pt → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ plaqs k a b, f y ≤ ∑ y ∈ links k a, f y := by
  refine sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun y _ _ ↦ hf y
  have h := mem_plaqs.1 hy
  exact mem_links.2 ⟨h.1, h.2.1⟩

/-- The fourth powers of the four links of the plaquettes with two different axes. -/
theorem sum_four_links_le {a b : Fin 4} (hab : a ≠ b) (k : Pt) (u : LinkField) :
    ∑ y ∈ plaqs k a b, (‖u a y - 1‖ ^ 4 + ‖u b (up y a) - 1‖ ^ 4 + ‖u b y - 1‖ ^ 4 +
      ‖u a (up y b) - 1‖ ^ 4) ≤
      2 * (∑ y ∈ links k a, ‖u a y - 1‖ ^ 4 + ∑ y ∈ links k b, ‖u b y - 1‖ ^ 4) := by
  have p4 : ∀ (c : Fin 4) (y : Pt), 0 ≤ ‖u c y - 1‖ ^ 4 := fun c y ↦ pow_nonneg (norm_nonneg _) 4
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have c1 : ∑ y ∈ plaqs k a b, ‖u a y - 1‖ ^ 4 ≤ ∑ y ∈ links k a, ‖u a y - 1‖ ^ 4 :=
    sum_plaqs_le k fun y ↦ p4 a y
  have c2 : ∑ y ∈ plaqs k a b, ‖u b (up y a) - 1‖ ^ 4 ≤ ∑ y ∈ links k b, ‖u b y - 1‖ ^ 4 :=
    sum_plaqs_up_le hab k (f := fun y ↦ ‖u b y - 1‖ ^ 4) fun y ↦ p4 b y
  have c3 : ∑ y ∈ plaqs k b a, ‖u b y - 1‖ ^ 4 ≤ ∑ y ∈ links k b, ‖u b y - 1‖ ^ 4 :=
    sum_plaqs_le k fun y ↦ p4 b y
  have c4 : ∑ y ∈ plaqs k b a, ‖u a (up y b) - 1‖ ^ 4 ≤ ∑ y ∈ links k a, ‖u a y - 1‖ ^ 4 :=
    sum_plaqs_up_le hab.symm k (f := fun y ↦ ‖u a y - 1‖ ^ 4) fun y ↦ p4 a y
  rw [plaqs_comm] at c3 c4
  linarith

/-- **From one plaquette to the box**: a bound of a function of the plaquettes by a second one plus
`c` times the fourth powers of the four links gives a bound of the sums with the square of the
size. -/
theorem sum_plaqs_le_of_four (k : Pt) (u : LinkField) {F G : Fin 4 → Fin 4 → Pt → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hG : ∀ a b y, 0 ≤ G a b y) (hF : ∀ a y, F a a y = 0)
    (h : ∀ a b, a ≠ b → ∀ y ∈ plaqs k a b, F a b y ≤ G a b y + c * (‖u a y - 1‖ ^ 4 +
      ‖u b (up y a) - 1‖ ^ 4 + ‖u b y - 1‖ ^ 4 + ‖u a (up y b) - 1‖ ^ 4)) :
    ∑ a, ∑ b, ∑ y ∈ plaqs k a b, F a b y ≤
      ∑ a, ∑ b, ∑ y ∈ plaqs k a b, G a b y + 16 * c * size k u ^ 2 := by
  obtain ⟨H, hH⟩ : ∃ H : Fin 4 → ℝ, ∀ a, H a = ∑ y ∈ links k a, ‖u a y - 1‖ ^ 4 :=
    ⟨fun a ↦ ∑ y ∈ links k a, ‖u a y - 1‖ ^ 4, fun _ ↦ rfl⟩
  have hH0 : ∀ a, 0 ≤ H a := fun a ↦ by
    rw [hH]
    exact sum_nonneg fun y _ ↦ pow_nonneg (norm_nonneg _) 4
  have h1 : ∀ a b, ∑ y ∈ plaqs k a b, F a b y ≤
      ∑ y ∈ plaqs k a b, G a b y + 2 * c * (H a + H b) := by
    intro a b
    by_cases hab : a = b
    · have h2 : ∑ y ∈ plaqs k a b, F a b y = 0 := by
        refine sum_eq_zero fun y _ ↦ ?_
        rw [← hab]
        exact hF a y
      rw [h2]
      exact add_nonneg (sum_nonneg fun y _ ↦ hG a b y)
        (mul_nonneg (mul_nonneg zero_le_two hc) (add_nonneg (hH0 a) (hH0 b)))
    · have h2 := sum_le_sum (h a b hab)
      rw [sum_add_distrib, ← mul_sum] at h2
      have h3 := mul_le_mul_of_nonneg_left (sum_four_links_le hab k u) hc
      rw [← hH, ← hH] at h3
      linarith
  have h4 : ∑ a, ∑ b, ∑ y ∈ plaqs k a b, F a b y ≤
      ∑ a, ∑ b, (∑ y ∈ plaqs k a b, G a b y + 2 * c * (H a + H b)) :=
    sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ h1 a b
  have h5 : ∑ a, ∑ b, (∑ y ∈ plaqs k a b, G a b y + 2 * c * (H a + H b)) =
      ∑ a, ∑ b, ∑ y ∈ plaqs k a b, G a b y + 16 * c * ∑ a, H a := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h6 : ∑ a, H a ≤ size k u ^ 2 := by
    have h7 := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset (Fin 4))) (f := fun a ↦ √(H a))
      fun a _ ↦ Real.sqrt_nonneg _
    have e : ∀ a, √(H a) ^ 2 = H a := fun a ↦ Real.sq_sqrt (hH0 a)
    have e2 : ∑ a, √(H a) = size k u := by
      unfold size
      exact sum_congr rfl fun a _ ↦ by rw [hH]
    simp only [e] at h7
    rwa [e2] at h7
  rw [h5] at h4
  have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hc)
  linarith

/-- Half the squared curl of the imaginary part is at most the energy plus `16` times the square of
the size. -/
theorem half_curl_le (k : Pt) (u : LinkField) :
    1 / 2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b,
        ‖inc (imPart k u) a b y - inc (imPart k u) b a y‖ ^ 2 ≤
      energy k u + 16 * size k u ^ 2 := by
  have h := sum_plaqs_le_of_four k u (c := 2)
    (F := fun a b y ↦ ‖inc (imPart k u) a b y - inc (imPart k u) b a y‖ ^ 2)
    (G := fun a b y ↦ 2 * ‖gap u a b y‖ ^ 2) zero_le_two
    (fun a b y ↦ mul_nonneg zero_le_two (sq_nonneg _))
    (fun a y ↦ by
      rw [sub_self, norm_zero]
      exact zero_pow two_ne_zero)
    (fun a b hab y hy ↦ by
      obtain ⟨m1, m2, m3, m4⟩ := links_of_plaq hab hy
      exact sq_curl_le m1 m2 m3 m4)
  have e : ∑ a, ∑ b, ∑ y ∈ plaqs k a b, 2 * ‖gap u a b y‖ ^ 2 = 2 * energy k u := by
    unfold energy
    simp only [mul_sum]
  beta_reduce at h
  rw [e] at h
  linarith

/-- The size of the field by the size of its imaginary part. -/
theorem size_le_imPart (hu : UnitLinks u) (hr : ∀ μ, ∀ y ∈ links k μ, 3 / 4 ≤ (u μ y).re) :
    size k u ≤ 8 / 7 * ∑ μ, √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4) := by
  unfold size
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  have h1 : ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4 ≤
      (8 / 7) ^ 2 * ∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_links_le k μ (h := fun y ↦
      ‖imPart k u μ y‖ ^ 4) fun y ↦ pow_nonneg (norm_nonneg _) 4) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    have h2 := pow_le_pow_left₀ (sq_nonneg _) (sq_norm_sub_one_le (hu μ y) (hr μ y hy)) 2
    rw [imPart_of_mem hy]
    calc ‖u μ y - 1‖ ^ 4 = (‖u μ y - 1‖ ^ 2) ^ 2 := by ring
      _ ≤ (8 / 7 * ‖(u μ y).im‖ ^ 2) ^ 2 := h2
      _ = (8 / 7) ^ 2 * ‖(u μ y).im‖ ^ 4 := by ring
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The imaginary part of a field by its curl and its divergence, in the fourth powers. -/
theorem sum_sqrt_imPart_le_curl_div (hn : 0 < n) (hk : ∀ μ, n ≤ k μ)
    (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (u : LinkField) :
    ∑ μ, √(∑ y ∈ sites k, ‖imPart k u μ y‖ ^ 4) ≤
      80 * (1 / 2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b,
        ‖inc (imPart k u) a b y - inc (imPart k u) b a y‖ ^ 2 +
          ∑ y ∈ sites k, ‖∑ μ, divPart (imPart k u μ) μ y‖ ^ 2) :=
  sum_sqrt_pow_four_le hn hk hk' (imPart_livesOn k u)

theorem sum_inc_imPart_le (k : Pt) (u : LinkField) :
    ∑ a, ∑ b, ∑ y ∈ links k b, ‖inc (imPart k u) a b y‖ ^ 2 ≤
      1 / 2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b,
        ‖inc (imPart k u) a b y - inc (imPart k u) b a y‖ ^ 2 +
          ∑ y ∈ sites k, ‖∑ μ, divPart (imPart k u μ) μ y‖ ^ 2 :=
  sum_inc_le (imPart_livesOn k u)

/-- **THE SIZE OF A LEAST FRAME.** A least frame of small size has a size at most `120` times the
energy, and the squared increments of its imaginary part are at most twice the energy. The constants
do not see the box. -/
theorem size_le_energy (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hu : UnitLinks u) (hl : LeastFrame k u) (hs : size k u ≤ 1 / 6656) :
    size k u ≤ 120 * energy k u ∧
      ∑ a, ∑ b, ∑ y ∈ links k b, ‖inc (imPart k u) a b y‖ ^ 2 ≤ 2 * energy k u := by
  have hd : ∑ y ∈ sites k, ‖∑ μ, divPart (imPart k u μ) μ y‖ ^ 2 = 0 :=
    sum_eq_zero fun y hy ↦ by
      rw [div_eq_zero_of_leastFrame hl hy, norm_zero]
      exact zero_pow two_ne_zero
  have hs2 : size k u ≤ 1 / 2 := hs.trans (by norm_num)
  have h1 := size_le_imPart (k := k) hu fun μ y hy ↦ re_ge_of_size hu hs2 hy
  have h2 := sum_sqrt_imPart_le_curl_div hn hk hk' u
  have h3 := sum_inc_imPart_le k u
  have h4 := half_curl_le k u
  rw [hd, add_zero] at h2 h3
  have h0 := size_nonneg k u
  have hE := energy_nonneg k u
  have h5 : size k u ^ 2 ≤ 1 / 6656 * size k u := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hs h0
  have h6 : size k u ≤ 120 * energy k u := by linarith
  exact ⟨h6, by linarith⟩

end Size

end

end Aperanton.LeastFramesOnABox4D
