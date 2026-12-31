/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheCertificateAndTheSizeOfALeastFrameOnABox4D

/-!
# Every least frame of a field of small energy on a box has small size

Namespace `Aperanton.ExistenceOfLeastFramesOnABox4D`.

## What it binds

The boxes, the fields of unit quaternions, the frames, `energy`, `size` and `LeastFrame` are those
of root 2961. `arc θ x` is the point at the time `θ` of the chord from the unit to the unit
quaternion `x`, pushed to the unit sphere. `carry k μ U χ` is the frame `χ` of the box `k`,
carried one layer further in the direction `μ` along the links of `U`.

## What it proves

1. A LEAST FRAME EXISTS (`exists_leastFrame`), for every field on every box.
2. ALONG A PATH (`leastFrame_along_path`): if a continuous path of fields starts at the unit field
   and `120` times its energy stays below `1 / 6656`, the field at its end has a least frame of size
   at most `1 / 6656`.
3. ONE LAYER MORE (`size_carry_le`, `one_layer_more`): the field in the carried frame has a size at
   most `3` times the size on the old box plus `3` times the energy of the larger one, and if this
   energy is at most `1 / 100000000`, a least frame on the larger box has a size at most `120` times
   it.
4. THE GAUGE THEOREM (`leastFrame_spec`, `exists_leastFrame_spec`, `leastFrame_unique`): on a box
   whose sides differ by at most one, a field with energy at most `1 / 100000000` has in EVERY least
   frame a size at most `120` times its energy; the squared increments of its imaginary part are at
   most twice the energy; the squared distance of every link from the unit is at most `120` times
   the energy; two least frames differ by one constant unit quaternion.

## The use

A field of small energy on a cube of any side is close to the unit in the fourth powers after a
change of frame, with constants that do not see the side. The fourth power is the scale-free one in
four dimensions, so the statement is the same for the cubes of one block step and for the cubes of
every level of a tower.

## The proof

(1) The unit quaternions are a compact set and the sum over the links is continuous in the frame.
(2) The times at which some least frame has a size at most `1 / 6656` and the times at which some
least frame has a size at least `1 / 6656` are two closed sets that cover the interval; by root 2961
they do not meet, and the first one holds the time zero. (3) In the carried frame a link of the new
layer is the link before it up to the plaquette between them, and the links between the layers are
the unit; along the arcs from the unit field the energy is at most twice the energy at the end plus
`1152` times the square of the size. (4) follows box by box from the box of one site.

## The row

Root 2961 holds the certificate and the size of a least frame that is known to be small. Root 2960
holds the two estimates on a box by curl and divergence.

## The constants at the values the hypotheses force

`1 / 100000000`, `120` and `1 / 6656` are free of the sides of the box and of the number of its
sites. The energy is the sum over the plaquettes of the box, both orders of the axes counted.

## The controls

The unit field has energy zero, and every least frame of it is constant. The forged claim leaves out
that the frame is a least one: a frame that is not constant gives the unit field a positive size at
energy zero.

## The names it supplies

`SameOn`; `linkSum_congr`; `size_congr`; `sameOn_turn`; `leastFrame_congr`; `linkSum_nonneg`;
`leastFrame_one`; `size_turn_const`; `continuous_linkSum`; `continuous_size`; `continuous_turn`;
`isCompact_unitFrames`; `exists_leastFrame`; `size_lt_of_leastFrame`; `isClosed_params`;
`leastFrame_along_path`; `arc`; `continuous_arc`; `arc_zero`; `arc_one`; `sq_norm_chord`;
`arc_spec`; `norm_arc_sub_one_le`; `sq_le_of_le_sum`; `norm_gap_le_of_near`; `sq_gap_arc_le`;
`le_up`; `energy_mono`; `carry`; `unitFrame_carry`; `carry_old`; `carry_new`; `turn_carry_old`;
`turn_carry_between`; `norm_turn_carry_new`; `sum_links_up_of_ne`; `sum_links_up_self`;
`pow_four_add_le`; `sqrt_carry_le`; `size_carry_le`; `arcField`; `arcField_of_mem`;
`arcField_of_not_mem`; `energy_arcField_le`; `one_layer_more`; `sum_up_coord`; `exists_side`;
`exists_small_leastFrame`; `leastFrame_spec`; `exists_leastFrame_spec`; `leastFrame_unique`.

## The domain of the statements

Every field of unit quaternions on every box in four dimensions with positive sides that differ by
at most one; (1) on every box, (2) and (3) on every box with sides between `n` and `2 n`.
-/

set_option autoImplicit false

namespace Aperanton.ExistenceOfLeastFramesOnABox4D

open Finset
open scoped Quaternion
open Aperanton.LinkFieldsOnABox4D Aperanton.LeastFramesOnABox4D

noncomputable section

/-! ## 1. What a box reads of a field, and the existence of least frames -/

section Reads

variable {k : Pt} {u v : LinkField} {χ : Pt → ℍ}

/-- Two fields are the same on the links of the box. -/
def SameOn (k : Pt) (u v : LinkField) : Prop := ∀ μ, ∀ y ∈ links k μ, u μ y = v μ y

theorem linkSum_congr (h : SameOn k u v) : linkSum k u = linkSum k v :=
  sum_congr rfl fun μ _ ↦ sum_congr rfl fun y hy ↦ by rw [h μ y hy]

theorem size_congr (h : SameOn k u v) : size k u = size k v :=
  sum_congr rfl fun μ _ ↦ congrArg Real.sqrt (sum_congr rfl fun y hy ↦ by rw [h μ y hy])

theorem sameOn_turn (h : SameOn k u v) (χ : Pt → ℍ) : SameOn k (turn χ u) (turn χ v) :=
  fun μ y hy ↦ by
    unfold turn
    rw [h μ y hy]

theorem leastFrame_congr (h : SameOn k u v) (hl : LeastFrame k u) : LeastFrame k v :=
  fun χ hχ ↦ by
    rw [← linkSum_congr h, ← linkSum_congr (sameOn_turn h χ)]
    exact hl χ hχ

theorem linkSum_nonneg (k : Pt) (u : LinkField) : 0 ≤ linkSum k u :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The unit field is its own least frame and has size zero. -/
theorem leastFrame_one (h : ∀ μ, ∀ y ∈ links k μ, u μ y = 1) :
    LeastFrame k u ∧ size k u = 0 := by
  have h1 : linkSum k u = 0 :=
    sum_eq_zero fun μ _ ↦ sum_eq_zero fun y hy ↦ by
      rw [h μ y hy, sub_self, norm_zero]
      exact zero_pow two_ne_zero
  refine ⟨fun χ _ ↦ ?_, sum_eq_zero fun μ _ ↦ ?_⟩
  · rw [h1]
    exact linkSum_nonneg _ _
  · have h2 : ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4 = 0 := sum_eq_zero fun y hy ↦ by
      rw [h μ y hy, sub_self, norm_zero]
      exact zero_pow four_ne_zero
    rw [h2, Real.sqrt_zero]

/-- A constant frame does not change the size. -/
theorem size_turn_const (hχ : UnitFrame χ) {q : ℍ} (hq : ∀ y ∈ sites k, χ y = q)
    (u : LinkField) : size k (turn χ u) = size k u := by
  refine sum_congr rfl fun μ _ ↦ congrArg Real.sqrt (sum_congr rfl fun y hy ↦ ?_)
  have h1 : y ∈ sites k := (mem_links.1 hy).1
  have h2 : ‖q‖ = 1 := by
    rw [← hq y h1]
    exact hχ y
  have h3 : turn χ u μ y - 1 = star q * (u μ y - 1) * q := by
    unfold turn
    rw [hq y h1, hq _ (up_mem_sites hy), mul_sub, sub_mul, mul_one, star_mul_of_unit h2]
  rw [h3, norm_turned h2 h2]

end Reads

section Compact

variable {X : Type*} [TopologicalSpace X] {F : X → LinkField} {χ : X → Pt → ℍ}

theorem continuous_linkSum (hF : ∀ μ y, Continuous fun x ↦ F x μ y) (k : Pt) :
    Continuous fun x ↦ linkSum k (F x) := by
  unfold linkSum
  exact continuous_finsetSum _ fun μ _ ↦ continuous_finsetSum _ fun y _ ↦
    ((hF μ y).sub continuous_const).norm.pow 2

theorem continuous_size (hF : ∀ μ y, Continuous fun x ↦ F x μ y) (k : Pt) :
    Continuous fun x ↦ size k (F x) := by
  unfold size
  exact continuous_finsetSum _ fun μ _ ↦ Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun y _ ↦ ((hF μ y).sub continuous_const).norm.pow 4)

theorem continuous_turn (hF : ∀ μ y, Continuous fun x ↦ F x μ y)
    (hχ : ∀ y, Continuous fun x ↦ χ x y) (μ : Fin 4) (y : Pt) :
    Continuous fun x ↦ turn (χ x) (F x) μ y := by
  unfold turn
  exact ((hχ y).star.mul (hF μ y)).mul (hχ (up y μ))

/-- The frames are a compact set. -/
theorem isCompact_unitFrames : IsCompact {χ : Pt → ℍ | UnitFrame χ} := by
  have _ : Module.Finite ℝ ℍ :=
    inferInstanceAs (Module.Finite ℝ (QuaternionAlgebra ℝ (-1) 0 (-1)))
  have h : {χ : Pt → ℍ | UnitFrame χ} = Set.univ.pi fun _ ↦ Metric.sphere (0 : ℍ) 1 := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, mem_sphere_zero_iff_norm]
    exact Iff.rfl
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1

/-- **Every field has a least frame.** -/
theorem exists_leastFrame (k : Pt) (u : LinkField) :
    ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ u) := by
  have hc : Continuous fun χ : Pt → ℍ ↦ linkSum k (turn χ u) :=
    continuous_linkSum (continuous_turn (F := fun _ : Pt → ℍ ↦ u) (χ := fun χ ↦ χ)
      (fun _ _ ↦ continuous_const) fun y ↦ continuous_apply y) k
  obtain ⟨χ, hχ, hm⟩ := isCompact_unitFrames.exists_isMinOn
    ⟨fun _ ↦ 1, fun _ ↦ norm_one⟩ hc.continuousOn
  refine ⟨χ, hχ, fun χ' hχ' ↦ ?_⟩
  rw [turn_turn]
  exact isMinOn_iff.1 hm _ (unitFrame_mul hχ hχ')

end Compact

/-! ## 2. Along a path of fields of small energy -/

section Path

variable {k : Pt} {n : ℝ}

/-- Two least frames of one field of small energy: if the size is small in one of them, it is small
in the other. -/
theorem size_lt_of_leastFrame (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    {u : LinkField} (hu : UnitLinks u) (hE : 120 * energy k u < 1 / 6656) {χ χ' : Pt → ℍ}
    (a1 : UnitFrame χ) (a2 : LeastFrame k (turn χ u)) (a3 : size k (turn χ u) ≤ 1 / 6656)
    (b1 : UnitFrame χ') (b2 : LeastFrame k (turn χ' u)) : size k (turn χ' u) < 1 / 6656 := by
  have hvu : UnitLinks (turn χ u) := unitLinks_turn hu a1
  have h1 := (size_le_energy hn hk hk' hvu a2 a3).1
  rw [energy_turn a1] at h1
  have hs : UnitFrame fun y ↦ star (χ y) * χ' y :=
    unitFrame_mul (χ := fun y ↦ star (χ y)) (fun y ↦ (Quaternion.norm_star _).trans (a1 y)) b1
  have e : turn (fun y ↦ star (χ y) * χ' y) (turn χ u) = turn χ' u := by
    have h3 : (fun y ↦ χ y * (star (χ y) * χ' y)) = χ' := funext fun y ↦ by
      rw [← mul_assoc, mul_star_of_unit (a1 y), one_mul]
    rw [turn_turn, h3]
  have b2' : LeastFrame k (turn (fun y ↦ star (χ y) * χ' y) (turn χ u)) := by
    rw [e]
    exact b2
  obtain ⟨q, hq⟩ := exists_const_of_leastFrame hn hk hk' hvu a3 a2 hs b2'
  have h4 := size_turn_const hs hq (turn χ u)
  rw [e] at h4
  rw [h4]
  linarith

variable {w : unitInterval → LinkField}

/-- The parameters at which some least frame has a size in a closed set are a closed set. -/
theorem isClosed_params (hw : ∀ μ y, Continuous fun θ ↦ w θ μ y) {S : Set ℝ} (hS : IsClosed S) :
    IsClosed {θ : unitInterval | ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ (w θ)) ∧
      size k (turn χ (w θ)) ∈ S} := by
  have h1 : ∀ μ y, Continuous fun p : unitInterval × (Pt → ℍ) ↦ turn p.2 (w p.1) μ y :=
    continuous_turn (F := fun p : unitInterval × (Pt → ℍ) ↦ w p.1) (χ := fun p ↦ p.2)
      (fun μ y ↦ (hw μ y).comp continuous_fst) fun y ↦ (continuous_apply y).comp continuous_snd
  have h2 : IsClosed {p : unitInterval × (Pt → ℍ) | LeastFrame k (turn p.2 (w p.1))} := by
    have e : {p : unitInterval × (Pt → ℍ) | LeastFrame k (turn p.2 (w p.1))} =
        ⋂ χ ∈ {χ : Pt → ℍ | UnitFrame χ}, {p : unitInterval × (Pt → ℍ) |
          linkSum k (turn p.2 (w p.1)) ≤ linkSum k (turn χ (turn p.2 (w p.1)))} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    refine isClosed_biInter fun χ _ ↦ isClosed_le (continuous_linkSum h1 k)
      (continuous_linkSum ?_ k)
    exact continuous_turn (F := fun p : unitInterval × (Pt → ℍ) ↦ turn p.2 (w p.1))
      (χ := fun _ ↦ χ) h1 fun _ ↦ continuous_const
  have h3 : IsClosed {p : unitInterval × (Pt → ℍ) | size k (turn p.2 (w p.1)) ∈ S} :=
    hS.preimage (continuous_size h1 k)
  have h4 := ((isCompact_univ (X := unitInterval)).prod isCompact_unitFrames).inter_right
    (h2.inter h3)
  have h5 := (h4.image continuous_fst).isClosed
  refine (congrArg IsClosed ?_).mp h5
  ext θ
  constructor
  · rintro ⟨⟨θ', χ⟩, ⟨⟨_, h6⟩, h7, h8⟩, rfl⟩
    exact ⟨χ, h6, h7, h8⟩
  · rintro ⟨χ, h6, h7, h8⟩
    exact ⟨(θ, χ), ⟨⟨Set.mem_univ _, h6⟩, h7, h8⟩, rfl⟩

/-- **ALONG A PATH**: if a path of fields starts at the unit field and its energy stays small, the
field at its end has a least frame of small size. -/
theorem leastFrame_along_path (hn : 0 < n) (hk : ∀ μ, n ≤ k μ)
    (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (hw : ∀ μ y, Continuous fun θ ↦ w θ μ y)
    (hu : ∀ θ, UnitLinks (w θ)) (h0 : ∀ μ y, w 0 μ y = 1)
    (hE : ∀ θ, 120 * energy k (w θ) < 1 / 6656) :
    ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ (w 1)) ∧ size k (turn χ (w 1)) ≤ 1 / 6656 := by
  have c1 := isClosed_params (k := k) hw (isClosed_Iic (a := (1 / 6656 : ℝ)))
  have c2 := isClosed_params (k := k) hw (isClosed_Ici (a := (1 / 6656 : ℝ)))
  by_contra hno
  have cover : ∀ θ : unitInterval,
      (∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ (w θ)) ∧
        size k (turn χ (w θ)) ∈ Set.Iic (1 / 6656 : ℝ)) ∨
      ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ (w θ)) ∧
        size k (turn χ (w θ)) ∈ Set.Ici (1 / 6656 : ℝ) := by
    intro θ
    obtain ⟨χ, h1, h2⟩ := exists_leastFrame k (w θ)
    rcases le_total (size k (turn χ (w θ))) (1 / 6656) with h | h
    · exact Or.inl ⟨χ, h1, h2, h⟩
    · exact Or.inr ⟨χ, h1, h2, h⟩
  have zero_mem : ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ (w 0)) ∧
      size k (turn χ (w 0)) ∈ Set.Iic (1 / 6656 : ℝ) := by
    have h1 : ∀ μ, ∀ y ∈ links k μ, turn (fun _ ↦ (1 : ℍ)) (w 0) μ y = 1 := fun μ y _ ↦ by
      unfold turn
      rw [h0, star_one, one_mul, one_mul]
    obtain ⟨h2, h3⟩ := leastFrame_one h1
    refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, h2, ?_⟩
    rw [h3, Set.mem_Iic]
    norm_num
  have one_mem : ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ (w 1)) ∧
      size k (turn χ (w 1)) ∈ Set.Ici (1 / 6656 : ℝ) :=
    (cover 1).resolve_left hno
  obtain ⟨θ, _, ⟨χ, a1, a2, a3⟩, χ', b1, b2, b3⟩ := isPreconnected_closed_iff.1
    (isPreconnected_univ (α := unitInterval)) _ _ c1 c2 (fun θ _ ↦ cover θ)
    ⟨0, Set.mem_univ _, zero_mem⟩ ⟨1, Set.mem_univ _, one_mem⟩
  have h := size_lt_of_leastFrame hn hk hk' (hu θ) (hE θ) a1 a2 a3 b1 b2
  exact absurd (Set.mem_Ici.1 b3) (not_le.2 h)

end Path

/-! ## 3. The arc from the unit field to a field near it -/

section Arc

variable {x : ℍ} {θ : ℝ}

/-- The chord from the unit to `x` at the time `θ`, pushed to the unit sphere. -/
def arc (θ : ℝ) (x : ℍ) : ℍ := (max (1 / 2) ‖1 + θ • (x - 1)‖)⁻¹ • (1 + θ • (x - 1))

theorem continuous_arc (x : ℍ) : Continuous fun θ : ℝ ↦ arc θ x := by
  unfold arc
  have h1 : Continuous fun θ : ℝ ↦ 1 + θ • (x - 1) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine Continuous.smul (Continuous.inv₀ (continuous_const.max h1.norm) fun θ ↦ ?_) h1
  have h2 : (1 : ℝ) / 2 ≤ max (1 / 2) ‖1 + θ • (x - 1)‖ := le_max_left _ _
  have h3 : (0 : ℝ) < 1 / 2 := by norm_num
  exact (h3.trans_le h2).ne'

theorem arc_zero (x : ℍ) : arc 0 x = 1 := by
  have h : max (1 / 2) (1 : ℝ) = 1 := max_eq_right (by norm_num)
  unfold arc
  rw [zero_smul, add_zero, norm_one, h, inv_one, one_smul]

theorem arc_one (hx : ‖x‖ = 1) : arc 1 x = x := by
  have h : max (1 / 2) (1 : ℝ) = 1 := max_eq_right (by norm_num)
  unfold arc
  rw [one_smul, add_sub_cancel, hx, h, inv_one, one_smul]

theorem sq_norm_chord (hx : ‖x‖ = 1) (θ : ℝ) :
    ‖1 + θ • (x - 1)‖ ^ 2 = 1 - θ * (1 - θ) * ‖x - 1‖ ^ 2 := by
  have h := sq_norm_eq x
  rw [hx] at h
  rw [sq_norm_eq, sq_norm_eq (x - 1)]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul]
  linear_combination (-θ) * h

/-- **The arc stays on the unit sphere and near the chord.** -/
theorem arc_spec (hx : ‖x‖ = 1) (h1 : ‖x - 1‖ ≤ 1) (h0 : 0 ≤ θ) (h2 : θ ≤ 1) :
    ‖arc θ x‖ = 1 ∧ ‖arc θ x - 1 - θ • (x - 1)‖ ≤ ‖x - 1‖ ^ 2 / 4 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + θ • (x - 1) := ⟨_, rfl⟩
  have e := sq_norm_chord hx θ
  rw [← hZ] at e
  have hq : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have hq0 : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (sub_nonneg.2 h2)
  have hd : ‖x - 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
  have hd0 := sq_nonneg ‖x - 1‖
  have h3 := mul_le_mul_of_nonneg_right hq hd0
  have h4 : 0 ≤ θ * (1 - θ) * ‖x - 1‖ ^ 2 := mul_nonneg hq0 hd0
  have hZ0 := norm_nonneg Z
  have h5 : 1 / 2 ≤ ‖Z‖ := by nlinarith
  have h6 : ‖Z‖ ≤ 1 := by nlinarith
  have h7 : arc θ x = ‖Z‖⁻¹ • Z := by
    unfold arc
    rw [← hZ, max_eq_right h5]
  have hp : 0 < ‖Z‖ := by linarith
  refine ⟨?_, ?_⟩
  · rw [h7, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  · have h8 : arc θ x - 1 - θ • (x - 1) = (‖Z‖⁻¹ - 1) • Z := by
      rw [h7, sub_smul, one_smul, sub_sub, ← hZ]
    have h9 : 0 ≤ ‖Z‖⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hp).2 h6)
    rw [h8, norm_smul, Real.norm_of_nonneg h9, sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
    nlinarith [mul_nonneg hZ0 (sub_nonneg.2 h6)]

theorem norm_arc_sub_one_le (hx : ‖x‖ = 1) (h1 : ‖x - 1‖ ≤ 1) (h0 : 0 ≤ θ) (h2 : θ ≤ 1) :
    ‖arc θ x - 1‖ ≤ 2 * ‖x - 1‖ := by
  have h3 := (arc_spec hx h1 h0 h2).2
  have h4 : arc θ x - 1 = (arc θ x - 1 - θ • (x - 1)) + θ • (x - 1) := (sub_add_cancel _ _).symm
  have h5 : ‖θ • (x - 1)‖ ≤ ‖x - 1‖ := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  have h6 : ‖x - 1‖ ^ 2 ≤ ‖x - 1‖ := by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have h7 := norm_nonneg (x - 1)
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- Four numbers and the length of a plaquette: the square of a sum. -/
theorem sq_le_of_le_sum {G d₁ d₂ d₃ d₄ t : ℝ} (ht : 0 ≤ t)
    (b : t ≤ ((d₁ ^ 2 / 4 + d₂ ^ 2 / 4 + d₃ ^ 2 / 4 + d₄ ^ 2 / 4) +
      (G + (d₁ * d₂ + d₃ * d₄))) + ((2 * d₁) * (2 * d₂) + (2 * d₃) * (2 * d₄))) :
    t ^ 2 ≤ 2 * G ^ 2 + 72 * (d₁ ^ 4 + d₂ ^ 4 + d₃ ^ 4 + d₄ ^ 4) := by
  obtain ⟨S, hS⟩ : ∃ S, S = d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2 := ⟨_, rfl⟩
  have c1 : t ≤ G + 3 * S := by
    rw [hS]
    linarith [two_mul_le_add_sq d₁ d₂, two_mul_le_add_sq d₃ d₄, sq_nonneg d₁, sq_nonneg d₂,
      sq_nonneg d₃, sq_nonneg d₄]
  have c2 : t ^ 2 ≤ (G + 3 * S) ^ 2 := pow_le_pow_left₀ ht c1 2
  have c3 : (G + 3 * S) ^ 2 ≤ 2 * G ^ 2 + 18 * S ^ 2 := by linarith [sq_nonneg (G - 3 * S)]
  have c4 : S ^ 2 ≤ 4 * (d₁ ^ 4 + d₂ ^ 4 + d₃ ^ 4 + d₄ ^ 4) := by
    rw [hS]
    linarith [sq_nonneg (d₁ ^ 2 - d₂ ^ 2), sq_nonneg (d₁ ^ 2 - d₃ ^ 2),
      sq_nonneg (d₁ ^ 2 - d₄ ^ 2), sq_nonneg (d₂ ^ 2 - d₃ ^ 2), sq_nonneg (d₂ ^ 2 - d₄ ^ 2),
      sq_nonneg (d₃ ^ 2 - d₄ ^ 2)]
  linarith

/-- The plaquette of four quaternions near the points `1 + θ (x - 1)` of four chords. -/
theorem norm_gap_le_of_near {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℍ} (h0 : 0 ≤ θ) (h2 : θ ≤ 1)
    (r₁ : ‖y₁ - 1 - θ • (x₁ - 1)‖ ≤ ‖x₁ - 1‖ ^ 2 / 4)
    (r₂ : ‖y₂ - 1 - θ • (x₂ - 1)‖ ≤ ‖x₂ - 1‖ ^ 2 / 4)
    (r₃ : ‖y₃ - 1 - θ • (x₃ - 1)‖ ≤ ‖x₃ - 1‖ ^ 2 / 4)
    (r₄ : ‖y₄ - 1 - θ • (x₄ - 1)‖ ≤ ‖x₄ - 1‖ ^ 2 / 4) (a₁ : ‖y₁ - 1‖ ≤ 2 * ‖x₁ - 1‖)
    (a₂ : ‖y₂ - 1‖ ≤ 2 * ‖x₂ - 1‖) (a₃ : ‖y₃ - 1‖ ≤ 2 * ‖x₃ - 1‖)
    (a₄ : ‖y₄ - 1‖ ≤ 2 * ‖x₄ - 1‖) :
    ‖y₁ * y₂ - y₃ * y₄‖ ≤
      ((‖x₁ - 1‖ ^ 2 / 4 + ‖x₂ - 1‖ ^ 2 / 4 + ‖x₃ - 1‖ ^ 2 / 4 + ‖x₄ - 1‖ ^ 2 / 4) +
        (‖x₁ * x₂ - x₃ * x₄‖ + (‖x₁ - 1‖ * ‖x₂ - 1‖ + ‖x₃ - 1‖ * ‖x₄ - 1‖))) +
        ((2 * ‖x₁ - 1‖) * (2 * ‖x₂ - 1‖) + (2 * ‖x₃ - 1‖) * (2 * ‖x₄ - 1‖)) := by
  have e1 : y₁ * y₂ - y₃ * y₄ = ((y₁ - 1) + (y₂ - 1) - (y₃ - 1) - (y₄ - 1)) +
      ((y₁ - 1) * (y₂ - 1) - (y₃ - 1) * (y₄ - 1)) := by noncomm_ring
  have e2 : (y₁ - 1) + (y₂ - 1) - (y₃ - 1) - (y₄ - 1) =
      ((y₁ - 1 - θ • (x₁ - 1)) + (y₂ - 1 - θ • (x₂ - 1)) - (y₃ - 1 - θ • (x₃ - 1)) -
        (y₄ - 1 - θ • (x₄ - 1))) + θ • ((x₁ - 1) + (x₂ - 1) - (x₃ - 1) - (x₄ - 1)) := by
    simp only [smul_sub, smul_add]
    abel
  have e3 : (x₁ - 1) + (x₂ - 1) - (x₃ - 1) - (x₄ - 1) =
      (x₁ * x₂ - x₃ * x₄) - ((x₁ - 1) * (x₂ - 1) - (x₃ - 1) * (x₄ - 1)) := by noncomm_ring
  have b1 : ‖(y₁ - 1 - θ • (x₁ - 1)) + (y₂ - 1 - θ • (x₂ - 1)) - (y₃ - 1 - θ • (x₃ - 1)) -
      (y₄ - 1 - θ • (x₄ - 1))‖ ≤ ‖x₁ - 1‖ ^ 2 / 4 + ‖x₂ - 1‖ ^ 2 / 4 + ‖x₃ - 1‖ ^ 2 / 4 +
        ‖x₄ - 1‖ ^ 2 / 4 :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add r₁ r₂)) r₃)) r₄)
  have b2 : ‖(x₁ - 1) * (x₂ - 1) - (x₃ - 1) * (x₄ - 1)‖ ≤
      ‖x₁ - 1‖ * ‖x₂ - 1‖ + ‖x₃ - 1‖ * ‖x₄ - 1‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have b3 : ‖θ • ((x₁ - 1) + (x₂ - 1) - (x₃ - 1) - (x₄ - 1))‖ ≤ ‖x₁ * x₂ - x₃ * x₄‖ +
      (‖x₁ - 1‖ * ‖x₂ - 1‖ + ‖x₃ - 1‖ * ‖x₄ - 1‖) := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    refine (mul_le_of_le_one_left (norm_nonneg _) h2).trans ?_
    rw [e3]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl b2)
  have b4 : ‖(y₁ - 1) * (y₂ - 1) - (y₃ - 1) * (y₄ - 1)‖ ≤
      (2 * ‖x₁ - 1‖) * (2 * ‖x₂ - 1‖) + (2 * ‖x₃ - 1‖) * (2 * ‖x₄ - 1‖) :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul a₁ a₂ (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul a₃ a₄ (norm_nonneg _) (by positivity))))
  rw [e1, e2]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b3)) b4)

/-- **One plaquette along the arcs of its four links**: twice its squared length at the end, plus
the fourth powers of the links. -/
theorem sq_gap_arc_le {x₁ x₂ x₃ x₄ : ℍ} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) (hx₃ : ‖x₃‖ = 1)
    (hx₄ : ‖x₄‖ = 1) (n₁ : ‖x₁ - 1‖ ≤ 1) (n₂ : ‖x₂ - 1‖ ≤ 1) (n₃ : ‖x₃ - 1‖ ≤ 1)
    (n₄ : ‖x₄ - 1‖ ≤ 1) (h0 : 0 ≤ θ) (h2 : θ ≤ 1) :
    ‖arc θ x₁ * arc θ x₂ - arc θ x₃ * arc θ x₄‖ ^ 2 ≤ 2 * ‖x₁ * x₂ - x₃ * x₄‖ ^ 2 +
      72 * (‖x₁ - 1‖ ^ 4 + ‖x₂ - 1‖ ^ 4 + ‖x₃ - 1‖ ^ 4 + ‖x₄ - 1‖ ^ 4) :=
  sq_le_of_le_sum (norm_nonneg _) (norm_gap_le_of_near h0 h2 (arc_spec hx₁ n₁ h0 h2).2
    (arc_spec hx₂ n₂ h0 h2).2 (arc_spec hx₃ n₃ h0 h2).2 (arc_spec hx₄ n₄ h0 h2).2
    (norm_arc_sub_one_le hx₁ n₁ h0 h2) (norm_arc_sub_one_le hx₂ n₂ h0 h2)
    (norm_arc_sub_one_le hx₃ n₃ h0 h2) (norm_arc_sub_one_le hx₄ n₄ h0 h2))

end Arc

/-! ## 4. One layer more -/

section Layer

variable {k : Pt} {μ ν : Fin 4} {U : LinkField} {χ : Pt → ℍ}

theorem le_up (k : Pt) (μ i : Fin 4) : k i ≤ up k μ i := by
  by_cases h : i = μ
  · rw [h, up_self]
    exact Nat.le_succ _
  · exact (up_of_ne _ h).ge

/-- The energy grows with the box. -/
theorem energy_mono {k k' : Pt} (h : ∀ i, k i ≤ k' i) (u : LinkField) :
    energy k u ≤ energy k' u := by
  unfold energy
  refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
    sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  obtain ⟨h1, h2, h3⟩ := mem_plaqs.1 hy
  exact mem_plaqs.2 ⟨mem_sites.2 fun i ↦ (mem_sites.1 h1 i).trans_le (h i), h2.trans_le (h a),
    h3.trans_le (h b)⟩

/-- The frame of the old box, carried one layer further in the direction `μ`: a site of the new
layer takes the frame of the site before it, moved along the link between them. -/
def carry (k : Pt) (μ : Fin 4) (U : LinkField) (χ : Pt → ℍ) (z : Pt) : ℍ :=
  if k μ ≤ z μ then star (U μ (dn z μ)) * χ (dn z μ) else χ z

theorem unitFrame_carry (hU : UnitLinks U) (hχ : UnitFrame χ) : UnitFrame (carry k μ U χ) := by
  intro z
  unfold carry
  by_cases h : k μ ≤ z μ
  · rw [ite_eq_left h, norm_mul, Quaternion.norm_star, hU μ (dn z μ), hχ (dn z μ), one_mul]
  · rw [ite_eq_right h]
    exact hχ z

theorem carry_old {z : Pt} (h : z μ < k μ) : carry k μ U χ z = χ z :=
  ite_eq_right (not_le.2 h)

theorem carry_new {x : Pt} (h : x μ + 1 = k μ) :
    carry k μ U χ (up x μ) = star (U μ x) * χ x := by
  have h1 : k μ ≤ up x μ μ := by
    rw [up_self]
    exact h.ge
  unfold carry
  rw [ite_eq_left h1, dn_up]

/-- A link of the old box is the same in the carried frame. -/
theorem turn_carry_old {y : Pt} (hy : y ∈ links k ν) :
    turn (carry k μ U χ) U ν y = turn χ U ν y := by
  have h1 := mem_sites.1 (mem_links.1 hy).1 μ
  have h2 := mem_sites.1 (up_mem_sites hy) μ
  unfold turn
  rw [carry_old h1, carry_old h2]

/-- A link between the old box and the new layer is the unit in the carried frame. -/
theorem turn_carry_between (hU : UnitLinks U) (hχ : UnitFrame χ) {x : Pt} (h : x μ + 1 = k μ) :
    turn (carry k μ U χ) U μ x = 1 := by
  have h1 : x μ < k μ := by omega
  unfold turn
  rw [carry_old h1, carry_new h, mul_assoc, ← mul_assoc (U μ x), mul_star_of_unit (hU μ x),
    one_mul, star_mul_of_unit (hχ x)]

/-- A link of the new layer is the link before it, up to the plaquette between them. -/
theorem norm_turn_carry_new (hU : UnitLinks U) (hχ : UnitFrame χ) (hν : ν ≠ μ) {x : Pt}
    (h : x μ + 1 = k μ) :
    ‖turn (carry k μ U χ) U ν (up x μ) - turn χ U ν x‖ = ‖gap U μ ν x‖ := by
  have h1 : up x ν μ + 1 = k μ := by
    rw [up_of_ne _ hν.symm]
    exact h
  have key : ∀ a b c d f g : ℍ, ‖d‖ = 1 →
      star (star a * c) * b * (star d * f) - star c * g * f =
        star c * (a * b - g * d) * (star d * f) := by
    intro a b c d f g hd
    have h2 : star c * g * f = star c * (g * d) * (star d * f) := by
      calc star c * g * f = star c * g * (d * star d) * f := by
            rw [mul_star_of_unit hd, mul_one]
        _ = star c * (g * d) * (star d * f) := by simp only [mul_assoc]
    rw [h2, star_mul, star_star, mul_sub, sub_mul, mul_assoc (star c) a b]
  have e : turn (carry k μ U χ) U ν (up x μ) - turn χ U ν x =
      star (χ x) * gap U μ ν x * (star (U μ (up x ν)) * χ (up x ν)) := by
    unfold turn gap
    rw [up_comm x μ ν, carry_new h, carry_new h1]
    exact key _ _ _ _ _ _ (hU μ (up x ν))
  rw [e, norm_mul, norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star, hχ x,
    hχ (up x ν), hU μ (up x ν)]
  ring

/-- The sum over the links of the larger box, for a direction in the layer. -/
theorem sum_links_up_of_ne (hν : ν ≠ μ) (h0 : 0 < k μ) (f : Pt → ℝ) :
    ∑ y ∈ links (up k μ) ν, f y = ∑ y ∈ links k ν, f y +
      ∑ x ∈ (links k ν).filter (fun x ↦ x μ + 1 = k μ), f (up x μ) := by
  have hA : ∑ y ∈ (links (up k μ) ν).filter (fun y ↦ y μ < k μ), f y = ∑ y ∈ links k ν, f y := by
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext y
    constructor
    · intro hy
      obtain ⟨h1, h3⟩ := mem_filter.1 hy
      obtain ⟨h1, h2⟩ := mem_links.1 h1
      rw [up_of_ne _ hν] at h2
      refine mem_links.2 ⟨mem_sites.2 fun i ↦ ?_, h2⟩
      by_cases hi : i = μ
      · rw [hi]
        exact h3
      · have h4 := mem_sites.1 h1 i
        rwa [up_of_ne _ hi] at h4
    · intro hy
      obtain ⟨h1, h2⟩ := mem_links.1 hy
      refine mem_filter.2 ⟨mem_links.2 ⟨mem_sites.2 fun i ↦ ?_, ?_⟩, mem_sites.1 h1 μ⟩
      · exact (mem_sites.1 h1 i).trans_le (le_up k μ i)
      · rw [up_of_ne _ hν]
        exact h2
  have hB : ∑ y ∈ (links (up k μ) ν).filter (fun y ↦ ¬ y μ < k μ), f y =
      ∑ x ∈ (links k ν).filter (fun x ↦ x μ + 1 = k μ), f (up x μ) := by
    have hy0 : ∀ y ∈ (links (up k μ) ν).filter (fun y ↦ ¬ y μ < k μ), y μ = k μ := by
      intro y hy
      obtain ⟨h1, h3⟩ := mem_filter.1 hy
      have h4 := mem_sites.1 (mem_links.1 h1).1 μ
      rw [up_self] at h4
      omega
    refine sum_nbij' (fun y ↦ dn y μ) (fun x ↦ up x μ) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
      (fun y hy ↦ ?_) (fun x _ ↦ dn_up x μ) fun y hy ↦ ?_
    · have h5 := hy0 y hy
      obtain ⟨h1, h2⟩ := mem_links.1 (mem_filter.1 hy).1
      rw [up_of_ne _ hν] at h2
      have h6 : ∀ i, dn y μ i < k i := by
        intro i
        by_cases hi : i = μ
        · rw [hi, dn_self]
          omega
        · have h4 := mem_sites.1 h1 i
          rw [up_of_ne _ hi] at h4
          rw [dn_of_ne _ hi]
          exact h4
      have h7 : dn y μ ν + 1 < k ν := by
        rw [dn_of_ne _ hν]
        exact h2
      have h8 : dn y μ μ + 1 = k μ := by
        rw [dn_self]
        omega
      exact mem_filter.2 ⟨mem_links.2 ⟨mem_sites.2 h6, h7⟩, h8⟩
    · obtain ⟨h1, h3⟩ := mem_filter.1 hx
      obtain ⟨h1, h2⟩ := mem_links.1 h1
      have h6 : ∀ i, up x μ i < up k μ i := by
        intro i
        by_cases hi : i = μ
        · rw [hi, up_self, up_self]
          omega
        · rw [up_of_ne _ hi, up_of_ne _ hi]
          exact mem_sites.1 h1 i
      have h7 : up x μ ν + 1 < up k μ ν := by
        rw [up_of_ne _ hν, up_of_ne _ hν]
        exact h2
      have h8 : ¬ up x μ μ < k μ := by
        rw [up_self]
        omega
      exact mem_filter.2 ⟨mem_links.2 ⟨mem_sites.2 h6, h7⟩, h8⟩
    · have h5 := hy0 y hy
      have h6 : 0 < y μ := by omega
      exact up_dn h6
    · have h5 := hy0 y hy
      have h6 : 0 < y μ := by omega
      exact congrArg f (up_dn h6).symm
  exact (sum_filter_add_sum_filter_not (links (up k μ) ν) (fun y ↦ y μ < k μ) f).symm.trans
    (congrArg₂ (fun a b : ℝ ↦ a + b) hA hB)

/-- The sum over the links of the larger box in the direction of the new layer, for a function that
is zero on the new links. -/
theorem sum_links_up_self {f : Pt → ℝ} (hf : ∀ y, y μ + 1 = k μ → f y = 0) :
    ∑ y ∈ links (up k μ) μ, f y = ∑ y ∈ links k μ, f y := by
  refine (sum_subset (fun y hy ↦ ?_) fun y hy hy' ↦ ?_).symm
  · obtain ⟨h1, h2⟩ := mem_links.1 hy
    refine mem_links.2 ⟨mem_sites.2 fun i ↦ (mem_sites.1 h1 i).trans_le (le_up k μ i), ?_⟩
    exact h2.trans_le (le_up k μ μ)
  · obtain ⟨h1, h2⟩ := mem_links.1 hy
    rw [up_self] at h2
    by_cases h3 : y μ + 1 = k μ
    · exact hf y h3
    · refine absurd (mem_links.2 ⟨mem_sites.2 fun i ↦ ?_, by omega⟩) hy'
      by_cases hi : i = μ
      · rw [hi]
        omega
      · have h4 := mem_sites.1 h1 i
        rwa [up_of_ne _ hi] at h4

theorem pow_four_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (a + b)) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

/-- One direction of the size of the field in the carried frame. -/
theorem sqrt_carry_le (hU : UnitLinks U) (hχ : UnitFrame χ) (h0 : 0 < k μ) (ν : Fin 4) :
    √(∑ y ∈ links (up k μ) ν, ‖turn (carry k μ U χ) U ν y - 1‖ ^ 4) ≤
      3 * √(∑ y ∈ links k ν, ‖turn χ U ν y - 1‖ ^ 4) +
        3 * ∑ y ∈ plaqs (up k μ) μ ν, ‖gap U μ ν y‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ y ∈ links k ν, ‖turn χ U ν y - 1‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y ∈ plaqs (up k μ) μ ν, ‖gap U μ ν y‖ ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact sum_nonneg fun y _ ↦ pow_nonneg (norm_nonneg _) 4
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun y _ ↦ sq_nonneg _
  have hq0 := Real.sqrt_nonneg A
  have old : ∑ y ∈ links k ν, ‖turn (carry k μ U χ) U ν y - 1‖ ^ 4 = A := by
    rw [hA]
    exact sum_congr rfl fun y hy ↦ by rw [turn_carry_old hy]
  rw [← hA, ← hS]
  by_cases hν : ν = μ
  · have h1 : ∑ y ∈ links (up k μ) ν, ‖turn (carry k μ U χ) U ν y - 1‖ ^ 4 = A := by
      rw [← old, hν]
      refine sum_links_up_self (f := fun y ↦ ‖turn (carry k μ U χ) U μ y - 1‖ ^ 4) fun y hy ↦ ?_
      rw [turn_carry_between hU hχ hy, sub_self, norm_zero]
      exact zero_pow four_ne_zero
    rw [h1]
    linarith
  · obtain ⟨T, hT⟩ : ∃ T, T = (links k ν).filter (fun x ↦ x μ + 1 = k μ) := ⟨_, rfl⟩
    have hTA : ∑ x ∈ T, ‖turn χ U ν x - 1‖ ^ 4 ≤ A := by
      rw [hA, hT]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun y _ _ ↦ pow_nonneg (norm_nonneg _) 4
    have hTS : ∑ x ∈ T, ‖gap U μ ν x‖ ^ 2 ≤ S := by
      rw [hS, hT]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun y _ _ ↦ sq_nonneg _
      obtain ⟨h1, h3⟩ := mem_filter.1 hx
      obtain ⟨h1, h2⟩ := mem_links.1 h1
      refine mem_plaqs.2 ⟨mem_sites.2 fun i ↦ (mem_sites.1 h1 i).trans_le (le_up k μ i), ?_,
        h2.trans_le (le_up k μ ν)⟩
      rw [up_self]
      omega
    have hTS0 : 0 ≤ ∑ x ∈ T, ‖gap U μ ν x‖ ^ 2 := sum_nonneg fun y _ ↦ sq_nonneg _
    have hB : ∑ x ∈ T, ‖gap U μ ν x‖ ^ 4 ≤ S ^ 2 := by
      have h1 := sum_sq_le_sq_sum_of_nonneg (s := T) (f := fun x ↦ ‖gap U μ ν x‖ ^ 2)
        fun x _ ↦ sq_nonneg _
      have h2 : ∑ x ∈ T, ‖gap U μ ν x‖ ^ 4 = ∑ x ∈ T, (‖gap U μ ν x‖ ^ 2) ^ 2 :=
        sum_congr rfl fun x _ ↦ by ring
      rw [h2]
      exact h1.trans (pow_le_pow_left₀ hTS0 hTS 2)
    have hN : ∑ x ∈ T, ‖turn (carry k μ U χ) U ν (up x μ) - 1‖ ^ 4 ≤
        8 * (∑ x ∈ T, ‖turn χ U ν x - 1‖ ^ 4 + ∑ x ∈ T, ‖gap U μ ν x‖ ^ 4) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun x hx ↦ ?_
      rw [hT] at hx
      have h1 := norm_turn_carry_new hU hχ hν (mem_filter.1 hx).2
      have h2 : ‖turn (carry k μ U χ) U ν (up x μ) - 1‖ ≤
          ‖turn χ U ν x - 1‖ + ‖gap U μ ν x‖ := by
        have h3 : turn (carry k μ U χ) U ν (up x μ) - 1 = (turn χ U ν x - 1) +
            (turn (carry k μ U χ) U ν (up x μ) - turn χ U ν x) := by abel
        rw [h3, ← h1]
        exact norm_add_le _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 4).trans (pow_four_add_le _ _)
    have h1 := sum_links_up_of_ne hν h0 fun y ↦ ‖turn (carry k μ U χ) U ν y - 1‖ ^ 4
    beta_reduce at h1
    rw [old, ← hT] at h1
    rw [h1]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h2 := Real.sq_sqrt hA0
    nlinarith [mul_nonneg hq0 hS0, sq_nonneg S]

/-- **The size of the field in the carried frame.** -/
theorem size_carry_le (hU : UnitLinks U) (hχ : UnitFrame χ) (h0 : 0 < k μ) :
    size (up k μ) (turn (carry k μ U χ) U) ≤
      3 * size k (turn χ U) + 3 * energy (up k μ) U := by
  have h1 : size (up k μ) (turn (carry k μ U χ) U) ≤
      ∑ ν, (3 * √(∑ y ∈ links k ν, ‖turn χ U ν y - 1‖ ^ 4) +
        3 * ∑ y ∈ plaqs (up k μ) μ ν, ‖gap U μ ν y‖ ^ 2) :=
    sum_le_sum fun ν _ ↦ sqrt_carry_le hU hχ h0 ν
  have h2 : ∑ ν, ∑ y ∈ plaqs (up k μ) μ ν, ‖gap U μ ν y‖ ^ 2 ≤ energy (up k μ) U :=
    single_le_sum (f := fun a ↦ ∑ b, ∑ y ∈ plaqs (up k μ) a b, ‖gap U a b y‖ ^ 2)
      (fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun y _ ↦ sq_nonneg _) (mem_univ μ)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h3 : ∑ ν, √(∑ y ∈ links k ν, ‖turn χ U ν y - 1‖ ^ 4) = size k (turn χ U) := rfl
  rw [h3] at h1
  linarith

/-- The arcs from the unit field to a field near it, on the links of the box; the unit elsewhere. -/
def arcField (K : Pt) (v : LinkField) (θ : unitInterval) : LinkField :=
  fun ν y ↦ if y ∈ links K ν then arc (θ : ℝ) (v ν y) else 1

theorem arcField_of_mem {K : Pt} {v : LinkField} {θ : unitInterval} {y : Pt}
    (hy : y ∈ links K ν) : arcField K v θ ν y = arc (θ : ℝ) (v ν y) := ite_eq_left hy

theorem arcField_of_not_mem {K : Pt} {v : LinkField} {θ : unitInterval} {y : Pt}
    (hy : y ∉ links K ν) : arcField K v θ ν y = 1 := ite_eq_right hy

/-- The energy along the arcs. -/
theorem energy_arcField_le {K : Pt} {v : LinkField} (hv : UnitLinks v)
    (hs : ∀ ν, ∀ y ∈ links K ν, ‖v ν y - 1‖ ≤ 1) (θ : unitInterval) :
    energy K (arcField K v θ) ≤ 2 * energy K v + 1152 * size K v ^ 2 := by
  have h := sum_plaqs_le_of_four K v (c := 72)
    (F := fun a b y ↦ ‖gap (arcField K v θ) a b y‖ ^ 2)
    (G := fun a b y ↦ 2 * ‖gap v a b y‖ ^ 2) (by norm_num)
    (fun a b y ↦ mul_nonneg zero_le_two (sq_nonneg _))
    (fun a y ↦ by
      unfold gap
      rw [sub_self, norm_zero]
      exact zero_pow two_ne_zero)
    (fun a b hab y hy ↦ by
      obtain ⟨m1, m2, m3, m4⟩ := links_of_plaq hab hy
      unfold gap
      rw [arcField_of_mem m1, arcField_of_mem m2, arcField_of_mem m3, arcField_of_mem m4]
      exact sq_gap_arc_le (hv _ _) (hv _ _) (hv _ _) (hv _ _) (hs a y m1) (hs b _ m2)
        (hs b y m3) (hs a _ m4) θ.2.1 θ.2.2)
  have e : ∑ a, ∑ b, ∑ y ∈ plaqs K a b, 2 * ‖gap v a b y‖ ^ 2 = 2 * energy K v := by
    unfold energy
    simp only [mul_sum]
  beta_reduce at h
  rw [e] at h
  have h1 : ∑ a, ∑ b, ∑ y ∈ plaqs K a b, ‖gap (arcField K v θ) a b y‖ ^ 2 =
      energy K (arcField K v θ) := rfl
  rw [h1] at h
  linarith

/-- **ONE LAYER MORE.** If the field has a frame of size at most `120` times its energy on a box,
and its energy on the box with one more layer is at most `1 / 100000000`, then it has a least frame
of size at most `120` times its energy there. -/
theorem one_layer_more {K : Pt} (hK : K = up k μ) {n : ℝ} (hn : 0 < n) (hk : ∀ ν, n ≤ K ν)
    (hk' : ∀ ν, (K ν : ℝ) ≤ 2 * n) (h0 : 0 < k μ) (hU : UnitLinks U) (hχ : UnitFrame χ)
    (hs : size k (turn χ U) ≤ 120 * energy k U) (hE : energy K U ≤ 1 / 100000000) :
    ∃ χ', UnitFrame χ' ∧ LeastFrame K (turn χ' U) ∧
      size K (turn χ' U) ≤ 120 * energy K U := by
  subst hK
  have hc : UnitFrame (carry k μ U χ) := unitFrame_carry hU hχ
  obtain ⟨v, hv⟩ : ∃ v, v = turn (carry k μ U χ) U := ⟨_, rfl⟩
  have hvu : UnitLinks v := by
    rw [hv]
    exact unitLinks_turn hU hc
  have e1 : energy (up k μ) v = energy (up k μ) U := by
    rw [hv]
    exact energy_turn hc _ U
  have e2 : energy k U ≤ energy (up k μ) U := energy_mono (le_up k μ) U
  have s1 : size (up k μ) v ≤ 363 * energy (up k μ) U := by
    have h := size_carry_le hU hχ h0
    rw [← hv] at h
    linarith
  have s2 : size (up k μ) v ≤ 1 := by linarith
  have near : ∀ ν, ∀ y ∈ links (up k μ) ν, ‖v ν y - 1‖ ≤ 1 := fun ν y hy ↦ by
    have h := (sq_norm_sub_one_le_size (u := v) hy).trans s2
    nlinarith [norm_nonneg (v ν y - 1)]
  have hc1 : ∀ ν y, Continuous fun θ ↦ arcField (up k μ) v θ ν y := by
    intro ν y
    by_cases hy : y ∈ links (up k μ) ν
    · have e : (fun θ ↦ arcField (up k μ) v θ ν y) =
          fun θ : unitInterval ↦ arc (θ : ℝ) (v ν y) := funext fun θ ↦ arcField_of_mem hy
      rw [e]
      exact (continuous_arc (v ν y)).comp continuous_subtype_val
    · have e : (fun θ ↦ arcField (up k μ) v θ ν y) = fun _ : unitInterval ↦ (1 : ℍ) :=
        funext fun θ ↦ arcField_of_not_mem hy
      rw [e]
      exact continuous_const
  have hu : ∀ θ, UnitLinks (arcField (up k μ) v θ) := by
    intro θ ν y
    by_cases hy : y ∈ links (up k μ) ν
    · rw [arcField_of_mem hy]
      exact (arc_spec (hvu ν y) (near ν y hy) θ.2.1 θ.2.2).1
    · rw [arcField_of_not_mem hy]
      exact norm_one
  have hz : ∀ ν y, arcField (up k μ) v 0 ν y = 1 := by
    intro ν y
    by_cases hy : y ∈ links (up k μ) ν
    · rw [arcField_of_mem hy]
      exact arc_zero (v ν y)
    · exact arcField_of_not_mem hy
  have hone : SameOn (up k μ) (arcField (up k μ) v 1) v := fun ν y hy ↦ by
    rw [arcField_of_mem hy]
    exact arc_one (hvu ν y)
  have hEθ : ∀ θ, 120 * energy (up k μ) (arcField (up k μ) v θ) < 1 / 6656 := by
    intro θ
    have h1 := energy_arcField_le hvu near θ
    rw [e1] at h1
    have hE0 := energy_nonneg (up k μ) U
    have h2 := pow_le_pow_left₀ (size_nonneg _ _) s1 2
    have h3 := mul_le_mul_of_nonneg_right hE hE0
    nlinarith [h1, h2, h3, hE, hE0]
  obtain ⟨χ', c1, c2, c3⟩ :=
    leastFrame_along_path (w := arcField (up k μ) v) hn hk hk' hc1 hu hz hEθ
  have c4 : LeastFrame (up k μ) (turn χ' v) := leastFrame_congr (sameOn_turn hone χ') c2
  have c5 : size (up k μ) (turn χ' v) ≤ 1 / 6656 := by
    rw [← size_congr (sameOn_turn hone χ')]
    exact c3
  rw [hv, turn_turn] at c4 c5
  have c6 := unitFrame_mul hc c1
  have h := (size_le_energy hn hk hk' (unitLinks_turn hU c6) c4 c5).1
  rw [energy_turn c6] at h
  exact ⟨_, c6, c4, h⟩

end Layer

/-! ## 5. The gauge theorem for fields of small energy -/

section Main

variable {k : Pt} {U : LinkField} {χ χ' : Pt → ℍ}

theorem sum_up_coord (k : Pt) (μ : Fin 4) : ∑ i, up k μ i = ∑ i, k i + 1 := by
  have h : ∀ i, up k μ i = k i + if i = μ then 1 else 0 := by
    intro i
    by_cases hi : i = μ
    · rw [hi, up_self, ite_eq_left (rfl : μ = μ)]
    · rw [up_of_ne _ hi, ite_eq_right hi, add_zero]
  have e : ∑ i, up k μ i = ∑ i, (k i + if i = μ then 1 else 0) := sum_congr rfl fun i _ ↦ h i
  rw [e, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ μ)]

/-- A box whose sides differ by at most one has all of them between a number and its double. -/
theorem exists_side (h0 : ∀ i, 0 < k i) (hd : ∀ i j, k i ≤ k j + 1) :
    ∃ n : ℝ, 0 < n ∧ (∀ ν, n ≤ k ν) ∧ ∀ ν, (k ν : ℝ) ≤ 2 * n := by
  obtain ⟨j, hj⟩ := Finite.exists_min k
  have h1 : (1 : ℝ) ≤ k j := by exact_mod_cast Nat.succ_le_of_lt (h0 j)
  refine ⟨k j, by linarith, fun ν ↦ by exact_mod_cast hj ν, fun ν ↦ ?_⟩
  have h2 : (k ν : ℝ) ≤ k j + 1 := by exact_mod_cast hd ν j
  linarith

/-- A least frame of small size, box by box from the box of one site. -/
theorem exists_small_leastFrame (hU : UnitLinks U) : ∀ (t : ℕ) (k : Pt), ∑ i, k i = t →
    (∀ i, 0 < k i) → (∀ i j, k i ≤ k j + 1) → energy k U ≤ 1 / 100000000 →
      ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ U) ∧ size k (turn χ U) ≤ 120 * energy k U := by
  intro t
  induction t with
  | zero =>
    intro k ht h0 _ _
    have h1 : k 0 ≤ ∑ i, k i := single_le_sum (f := k) (fun i _ ↦ Nat.zero_le _) (mem_univ 0)
    have h2 := h0 0
    exact absurd h1 (by omega)
  | succ t ih =>
    intro k ht h0 hd hE
    obtain ⟨μ, hμ⟩ := Finite.exists_max k
    by_cases h2 : k μ ≤ 1
    · have h3 : ∀ ν, ∀ y ∈ links k ν, turn (fun _ ↦ (1 : ℍ)) U ν y = 1 := by
        intro ν y hy
        have h4 := (mem_links.1 hy).2
        have h5 := hμ ν
        exact absurd h4 (by omega)
      obtain ⟨h6, h7⟩ := leastFrame_one h3
      refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, h6, ?_⟩
      rw [h7]
      exact mul_nonneg (by norm_num) (energy_nonneg _ _)
    · have e : up (dn k μ) μ = k := up_dn (h0 μ)
      have a1 : ∑ i, dn k μ i = t := by
        have h4 := sum_up_coord (dn k μ) μ
        rw [e, ht] at h4
        omega
      have a2 : ∀ i, 0 < dn k μ i := by
        intro i
        by_cases hi : i = μ
        · rw [hi, dn_self]
          omega
        · rw [dn_of_ne _ hi]
          exact h0 i
      have a3 : ∀ i, dn k μ i ≤ k i := by
        intro i
        by_cases hi : i = μ
        · rw [hi, dn_self]
          exact Nat.sub_le _ _
        · exact (dn_of_ne _ hi).le
      have a4 : ∀ j, k μ ≤ dn k μ j + 1 := by
        intro j
        by_cases hj : j = μ
        · rw [hj, dn_self]
          omega
        · rw [dn_of_ne _ hj]
          exact hd μ j
      have a5 : energy (dn k μ) U ≤ energy k U := energy_mono a3 U
      obtain ⟨χ, c1, _, c3⟩ := ih (dn k μ) a1 a2
        (fun i j ↦ (a3 i).trans ((hμ i).trans (a4 j))) (a5.trans hE)
      obtain ⟨n, hn, hk, hk'⟩ := exists_side h0 hd
      exact one_layer_more e.symm hn hk hk' (a2 μ) hU c1 c3 hE

/-- **THE GAUGE THEOREM FOR FIELDS OF SMALL ENERGY.** On a box in four dimensions whose sides differ
by at most one, a field of unit quaternions with energy at most `1 / 100000000` has in EVERY least
frame a size at most `120` times its energy, and the squared increments of the imaginary part there
are at most twice the energy. The constants do not see the sides of the box. -/
theorem leastFrame_spec (hU : UnitLinks U) (h0 : ∀ i, 0 < k i) (hd : ∀ i j, k i ≤ k j + 1)
    (hE : energy k U ≤ 1 / 100000000) (hχ : UnitFrame χ) (hl : LeastFrame k (turn χ U)) :
    size k (turn χ U) ≤ 120 * energy k U ∧
      ∑ a, ∑ b, ∑ y ∈ links k b, ‖inc (imPart k (turn χ U)) a b y‖ ^ 2 ≤ 2 * energy k U := by
  obtain ⟨n, hn, hk, hk'⟩ := exists_side h0 hd
  obtain ⟨χ₀, a1, a2, a3⟩ := exists_small_leastFrame hU _ k rfl h0 hd hE
  have a4 : size k (turn χ₀ U) ≤ 1 / 6656 := by
    linarith
  have hE' : 120 * energy k U < 1 / 6656 := by linarith
  have h1 := (size_lt_of_leastFrame hn hk hk' hU hE' a1 a2 a4 hχ hl).le
  have h2 := size_le_energy hn hk hk' (unitLinks_turn hU hχ) hl h1
  rwa [energy_turn hχ] at h2

/-- **There is such a frame**, and every link is near the unit in it. -/
theorem exists_leastFrame_spec (hU : UnitLinks U) (h0 : ∀ i, 0 < k i)
    (hd : ∀ i j, k i ≤ k j + 1) (hE : energy k U ≤ 1 / 100000000) :
    ∃ χ, UnitFrame χ ∧ LeastFrame k (turn χ U) ∧ size k (turn χ U) ≤ 120 * energy k U ∧
      (∑ a, ∑ b, ∑ y ∈ links k b, ‖inc (imPart k (turn χ U)) a b y‖ ^ 2 ≤ 2 * energy k U) ∧
      ∀ μ, ∀ y ∈ links k μ, ‖turn χ U μ y - 1‖ ^ 2 ≤ 120 * energy k U := by
  obtain ⟨χ, hχ, hl⟩ := exists_leastFrame k U
  obtain ⟨h1, h2⟩ := leastFrame_spec hU h0 hd hE hχ hl
  exact ⟨χ, hχ, hl, h1, h2, fun μ y hy ↦ (sq_norm_sub_one_le_size (u := turn χ U) hy).trans h1⟩

/-- **The least frame is one up to a constant**, for a field of small energy. -/
theorem leastFrame_unique (hU : UnitLinks U) (h0 : ∀ i, 0 < k i) (hd : ∀ i j, k i ≤ k j + 1)
    (hE : energy k U ≤ 1 / 100000000) (hχ : UnitFrame χ) (hl : LeastFrame k (turn χ U))
    (hχ' : UnitFrame χ') (hl' : LeastFrame k (turn χ' U)) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ ∀ y ∈ sites k, χ' y = χ y * q := by
  obtain ⟨n, hn, hk, hk'⟩ := exists_side h0 hd
  have a1 : size k (turn χ U) ≤ 1 / 6656 := by
    have h := (leastFrame_spec hU h0 hd hE hχ hl).1
    linarith
  have hs : UnitFrame fun y ↦ star (χ y) * χ' y :=
    unitFrame_mul (χ := fun y ↦ star (χ y)) (fun y ↦ (Quaternion.norm_star _).trans (hχ y)) hχ'
  have e : turn (fun y ↦ star (χ y) * χ' y) (turn χ U) = turn χ' U := by
    have h3 : (fun y ↦ χ y * (star (χ y) * χ' y)) = χ' := funext fun y ↦ by
      rw [← mul_assoc, mul_star_of_unit (hχ y), one_mul]
    rw [turn_turn, h3]
  have hl2 : LeastFrame k (turn (fun y ↦ star (χ y) * χ' y) (turn χ U)) := by
    rw [e]
    exact hl'
  obtain ⟨q, hq⟩ := exists_const_of_leastFrame hn hk hk' (unitLinks_turn hU hχ) a1 hl hs hl2
  have h2 : ∀ y ∈ sites k, χ' y = χ y * q := fun y hy ↦ by
    rw [← hq y hy, ← mul_assoc, mul_star_of_unit (hχ y), one_mul]
  refine ⟨q, ?_, h2⟩
  have h3 : (fun _ ↦ 0 : Pt) ∈ sites k := mem_sites.2 fun i ↦ h0 i
  rw [← hq _ h3]
  exact hs _

end Main

end

end Aperanton.ExistenceOfLeastFramesOnABox4D
