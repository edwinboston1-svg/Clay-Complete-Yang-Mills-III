/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.WilsonLatticeGroup4D

/-!
# A clean change in a box costs a gauge invariant potential almost nothing: the moving mirror

Namespace `Aperanton.MovingMirror4D`.

## What it binds

The links of a torus of any four sides with values in a group `G`; the library's gauge
transformations (`gaugeTransform4D`), products round the squares (`plaquetteHolonomy4D`) and
reflections (`LatticeGroup4D.reflLinkConfigAxis`); a length `δ` on `G` that conjugation leaves as
it is (`IsLength`). For SU(2) it is the distance of the quaternion from the unit
(`isLength_quat`). A field is `s`-CLEAN if the product round every square has a length of at most
`s` (`Clean`). `Φ` is any function of the fields that no gauge transformation changes, for example
the logarithm of the effective weight of the coarsest field of a tower of block steps.

## What it proves

1. ONE LINK AFTER THE OTHER (`Clean.of_close`, `abs_sub_le_card`): a field whose links are within
   `r` of an `s`-clean one is `(s + 4 r)`-clean, so `Φ` changes along such a move by at most the
   slope of a single link times the number of links that move, all fields in between being clean.
2. THE COLUMNS OF A DIRECTION (`rung_succ`, `rung_loop`): in the gauge in which the links along the
   direction `μ` are the unit, the links across it at two heights that follow each other differ by
   the product round one square.
3. THE FIELD WITH A MIRROR (`mir`, `mir_zero`, `mir_clean`, `dist_mir_succ`): the field `Y` below
   the height `t` and its image above it. At the height `0` it is the unit field, at every height it
   is as clean as `Y`, and when the mirror moves by one no link moves by more than `2 s`.
4. ONLY FEW LINKS MOVE (`of_changed`, `card_changed`): above a field that is the unit from the
   height `l` on, at most `l + 1` links of every column move with the mirror, wherever it is.
5. ABOVE A FLAT FIELD THE FIELD WITH A MIRROR IS `Y` TIMES ITS IMAGE (`gauge_mul_image`), up to a
   gauge transformation that is written out.
6. THE MOVING MIRROR (`moving_mirror`): `Φ` at the product of `Y` and its image in a mirror at the
   height `b` is within `b (l + 1) |C| c` of `Φ` at the unit field, where `c` bounds the change of
   `Φ` by one link of a `9 s`-clean field that moves by at most `2 s`, and `|C|` is the number of
   the columns of `Y`.
7. A CLEAN CHANGE IN A BOX (`abs_sub_unit_le_box`, `su2_abs_sub_unit_le_box`): if the mirror leaves
   the value at `Y` as it is, and the changes by `Y` and by its image add up to within `ε`, then
   for an `s`-clean `Y` that is the unit off a box of side `l`
   `|Φ Y - Φ 1| ≤ (ε + 6 b (l + 1) l ^ 3 c) / 2`; for SU(2) with a slope `η` of `Φ` at the
   `9 s`-clean fields the bound is `ε / 2 + 6 b (l + 1) l ^ 3 η s`.

## The use

For the effective potential of a level the exchange across a clean layer gives an `ε` that falls
exponentially with the height `b` of the mirror, and the slope at a clean field is small with the
size of its plaquettes. So a clean change in a box changes the potential by little, although the
values of its links need not be near the unit: a constant field on a long box is of this kind.

## The proof

`Y` has no topology to lose. Its image has the opposite orientation, so the pair of them can be
drawn out to nothing: the mirror comes down from the height `b` to the height `0`, and what the
field shows is folded away in the plane of the mirror. Every step moves few links by little and
stays among clean fields.

## The row

The cut-off of a smooth field at a finite place (root 2913) and the surfaces of agreement (root
2950) hold for fields and for laws. This module gives the change of a function of the field with a
symmetry, from its slope at single links alone.

## The constants at the values the hypotheses force

`9 s = s + 4 * (2 s)`; the count `6 l ^ 3` is that of the links across `μ` with an end over a face
of side `l`. With `b` and `l` of the order of the logarithm of the coupling the factor
`6 b (l + 1) l ^ 3` is a power of this logarithm.

## The controls

`Y = 1`: both sides are zero up to `ε`. A field that is not the unit in the plane of the height `0`
is excluded: the mirror at the height `0` then shows this plane at every height. The forged claim
leaves this hypothesis out and the kernel refuses it.

## The field it works towards

The class of the effective potentials of the levels of a tower of block steps: the value at a clean
coarse field against the value at the unit field, from the decay of the mixed differences.

## The names it supplies

`IsLength`; `IsLength.nonneg`; `IsLength.self`; `IsLength.back`; `IsLength.tri`;
`IsLength.change`; `IsLength.inverses`; `IsLength.square`; `loop`; `loop_swap`; `Clean`;
`clean_iff`; `Clean.mono`; `Clean.of_close`; `abs_sub_le_card`; `colSite`; `colSite_self`;
`colSite_shift`; `colSite_shift_self`; `shift_colSite`; `colSite_colSite`; `colSite_val`;
`val_colSite`; `shift_other`; `val_shift_self`; `up`; `up_zero`; `up_succ`; `up_shift_self`;
`rung`; `rung_shift_self`; `rung_succ`; `rung_loop`; `dist_rung_succ`; `dist_rung_two`; `fold`;
`fold_zero_left`; `mir`; `mir_self`; `mir_of_ne`; `mir_zero`; `mir_clean`; `dist_mir_succ`;
`up_const`; `rung_const`; `Holds`; `rung_one`; `of_changed`; `card_changed`; `mirrorAt`;
`cast_sub_height`; `mirrorAt_of_ne`; `mirrorAt_self`; `gauge_mul_image`; `mirrorAt_eq_refl`;
`moving_mirror`; `abs_sub_unit_le`; `shift_injective`; `face`; `card_face_le`; `boxColumns`;
`card_boxColumns_le`; `holds_box`; `abs_sub_unit_le_box`; `isLength_quat`; `dist_quat`;
`su2_abs_sub_unit_le_box`.
-/

set_option autoImplicit false

namespace Aperanton.MovingMirror4D

open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (quat_inv)

noncomputable section

/-! ## 1. A length on a group -/

section Length

variable {G : Type*} [Group G]

/-- A length on a group that conjugation leaves as it is. For the unit quaternions `‖u - 1‖` is
one (`isLength_quat`). The distance of two elements is `δ (v * u⁻¹)`. -/
structure IsLength (δ : G → ℝ) : Prop where
  one : δ 1 = 0
  inv : ∀ g, δ g⁻¹ = δ g
  mul : ∀ g h, δ (g * h) ≤ δ g + δ h
  conj : ∀ g h, δ (h * g * h⁻¹) = δ g

variable {δ : G → ℝ}

theorem IsLength.nonneg (h : IsLength δ) (g : G) : 0 ≤ δ g := by
  have h1 := h.mul g g⁻¹
  rw [mul_inv_cancel, h.one, h.inv] at h1
  linarith

theorem IsLength.self (h : IsLength δ) (g : G) : δ (g * g⁻¹) = 0 := by
  rw [mul_inv_cancel, h.one]

/-- The distance is symmetric. -/
theorem IsLength.back (h : IsLength δ) (u v : G) : δ (v * u⁻¹) = δ (u * v⁻¹) := by
  have h1 := h.inv (v * u⁻¹)
  rw [show (v * u⁻¹)⁻¹ = u * v⁻¹ by group] at h1
  exact h1.symm

/-- The inequality of the triangle. -/
theorem IsLength.tri (h : IsLength δ) (u v w : G) :
    δ (w * u⁻¹) ≤ δ (w * v⁻¹) + δ (v * u⁻¹) := by
  have h1 := h.mul (w * v⁻¹) (v * u⁻¹)
  rwa [show w * v⁻¹ * (v * u⁻¹) = w * u⁻¹ by group] at h1

/-- One factor of a product is replaced by another one. -/
theorem IsLength.change (h : IsLength δ) (a b u v : G) :
    δ (a * v * b) ≤ δ (a * u * b) + δ (v * u⁻¹) := by
  have h1 := h.mul (a * (v * u⁻¹) * a⁻¹) (a * u * b)
  rw [h.conj (v * u⁻¹) a, show a * (v * u⁻¹) * a⁻¹ * (a * u * b) = a * v * b by group] at h1
  linarith

/-- Two inverses are as far from each other as the elements. -/
theorem IsLength.inverses (h : IsLength δ) (u v : G) : δ (v⁻¹ * u⁻¹⁻¹) = δ (v * u⁻¹) := by
  have h1 := h.conj (v⁻¹ * u⁻¹⁻¹) v
  rw [show v * (v⁻¹ * u⁻¹⁻¹) * v⁻¹ = (v * u⁻¹)⁻¹ by group, h.inv] at h1
  exact h1.symm

/-- The product round a square moves by at most the sum of the moves of its four factors. -/
theorem IsLength.square (h : IsLength δ) (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : G) :
    δ (v₁ * v₂ * v₃⁻¹ * v₄⁻¹) ≤ δ (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) +
      (δ (v₁ * u₁⁻¹) + δ (v₂ * u₂⁻¹) + δ (v₃ * u₃⁻¹) + δ (v₄ * u₄⁻¹)) := by
  have h1 := h.change 1 (v₂ * v₃⁻¹ * v₄⁻¹) u₁ v₁
  have h2 := h.change u₁ (v₃⁻¹ * v₄⁻¹) u₂ v₂
  have h3 := h.change (u₁ * u₂) v₄⁻¹ u₃⁻¹ v₃⁻¹
  have h4 := h.change (u₁ * u₂ * u₃⁻¹) 1 u₄⁻¹ v₄⁻¹
  rw [h.inverses] at h3 h4
  simp only [one_mul, mul_one, ← mul_assoc] at h1 h2 h3 h4
  linarith

end Length

/-! ## 2. Clean fields, and one link after the other -/

section Fields

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ}

/-- The product of a field round the square at `x` in the directions `μ` and `ν`, in this order. -/
def loop (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) : G :=
  U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹

theorem loop_swap (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) :
    loop U x ν μ = (loop U x μ ν)⁻¹ := by
  unfold loop
  group

/-- A field is `s`-CLEAN if the product round every square has a length of at most `s`. -/
def Clean (δ : G → ℝ) (s : ℝ) (U : Link4D N → G) : Prop :=
  ∀ p : Plaquette4D N, δ (plaquetteHolonomy4D U p) ≤ s

theorem clean_iff (hδ : IsLength δ) {s : ℝ} {U : Link4D N → G} :
    Clean δ s U ↔ ∀ x μ ν, μ ≠ ν → δ (loop U x μ ν) ≤ s := by
  constructor
  · intro h x μ ν hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact h (x, ⟨(μ, ν), h1⟩)
    · have h2 : δ (loop U x ν μ) ≤ s := h (x, ⟨(ν, μ), h1⟩)
      rw [loop_swap, hδ.inv]
      exact h2
  · intro h p
    exact h p.1 p.2.1.1 p.2.1.2 (ne_of_lt p.2.2)

theorem Clean.mono {s s' : ℝ} (h : s ≤ s') {U : Link4D N → G} (hU : Clean δ s U) :
    Clean δ s' U := fun p ↦ (hU p).trans h

/-- THE LINKS MAY MOVE A LITTLE: a field whose links are within `r` of those of an `s`-clean field
is `(s + 4 r)`-clean. -/
theorem Clean.of_close (hδ : IsLength δ) {s r : ℝ} {U W : Link4D N → G} (hU : Clean δ s U)
    (h : ∀ e, δ (W e * (U e)⁻¹) ≤ r) : Clean δ (s + 4 * r) W := by
  rw [clean_iff hδ] at hU ⊢
  intro x μ ν hne
  have h0 := hU x μ ν hne
  have h1 := hδ.square (U (x, μ)) (U (shiftSite4D x μ, ν)) (U (shiftSite4D x ν, μ)) (U (x, ν))
    (W (x, μ)) (W (shiftSite4D x μ, ν)) (W (shiftSite4D x ν, μ)) (W (x, ν))
  have h2 := h (x, μ)
  have h3 := h (shiftSite4D x μ, ν)
  have h4 := h (shiftSite4D x ν, μ)
  have h5 := h (x, ν)
  unfold loop at h0 ⊢
  linarith

/-- ONE LINK AFTER THE OTHER. If a move of one link by at most `r` between fields that are
`(s + 4 r)`-clean changes `Φ` by at most `c`, then `Φ` changes by at most `c` times the number of
links that move, from an `s`-clean field to a field whose links are within `r` of it. All fields
in between are clean. -/
theorem abs_sub_le_card (hδ : IsLength δ) {s r c : ℝ} {Φ : (Link4D N → G) → ℝ}
    (hΦ : ∀ W W' : Link4D N → G, Clean δ (s + 4 * r) W → Clean δ (s + 4 * r) W' →
      ∀ e, (∀ e', e' ≠ e → W' e' = W e') → δ (W' e * (W e)⁻¹) ≤ r → |Φ W' - Φ W| ≤ c)
    {U U' : Link4D N → G} (hU : Clean δ s U) (h : ∀ e, δ (U' e * (U e)⁻¹) ≤ r)
    (D : Finset (Link4D N)) (hD : ∀ e, e ∉ D → U' e = U e) :
    |Φ U' - Φ U| ≤ D.card * c := by
  classical
  have hr : 0 ≤ r := (hδ.nonneg _).trans (h (fun _ ↦ 0, 0))
  let W : Finset (Link4D N) → Link4D N → G := fun S e ↦ if e ∈ S then U' e else U e
  have h1 : ∀ S, Clean δ (s + 4 * r) (W S) := by
    intro S
    refine hU.of_close hδ fun e ↦ ?_
    by_cases he : e ∈ S
    · simpa [W, he] using h e
    · simpa [W, he, hδ.one] using hr
  have h2 : ∀ S : Finset (Link4D N), |Φ (W S) - Φ U| ≤ S.card * c := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h3 : W ∅ = U := by
        funext e
        simp [W]
      rw [h3]
      simp
    | insert a S ha ih =>
      have h3 := hΦ (W S) (W (insert a S)) (h1 _) (h1 _) a
        (fun e' he' ↦ by simp [W, he']) (by simpa [W, ha] using h a)
      have h4 : ((insert a S).card : ℝ) = S.card + 1 := by
        rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
      rw [h4]
      refine (abs_sub_le _ (Φ (W S)) _).trans ((add_le_add h3 ih).trans (le_of_eq ?_))
      ring
  have h5 : W D = U' := by
    funext e
    by_cases he : e ∈ D
    · simp [W, he]
    · simp [W, he, hD e he]
  have h6 := h2 D
  rwa [h5] at h6

end Fields

/-! ## 3. The columns of a direction and their gauge -/

section Columns

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ} (μ : Fin 4)

/-- The site of the column of `x` in the direction `μ` at the height `k`. -/
def colSite (x : Site4D N) (k : ℕ) : Site4D N := Function.update x μ (k : ZMod (N μ))

theorem colSite_self (x : Site4D N) (k : ℕ) : colSite μ x k μ = (k : ZMod (N μ)) :=
  Function.update_self _ _ _

theorem colSite_shift {ν : Fin 4} (hν : ν ≠ μ) (x : Site4D N) (k : ℕ) :
    colSite μ (shiftSite4D x ν) k = shiftSite4D (colSite μ x k) ν := by
  unfold colSite shiftSite4D
  rw [Function.update_of_ne hν]
  exact Function.update_comm hν _ _ x

theorem colSite_shift_self (x : Site4D N) (k : ℕ) :
    colSite μ (shiftSite4D x μ) k = colSite μ x k := by
  unfold colSite shiftSite4D
  exact Function.update_idem _ _ _

theorem shift_colSite (x : Site4D N) (k : ℕ) :
    shiftSite4D (colSite μ x k) μ = colSite μ x (k + 1) := by
  unfold colSite shiftSite4D
  rw [Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one]

theorem colSite_colSite (x : Site4D N) (j k : ℕ) :
    colSite μ (colSite μ x j) k = colSite μ x k := by
  unfold colSite
  exact Function.update_idem _ _ _

theorem colSite_val [NeZero (N μ)] (x : Site4D N) : colSite μ x (x μ).val = x := by
  unfold colSite
  rw [ZMod.natCast_zmod_val, Function.update_eq_self]

theorem val_colSite (x : Site4D N) {k : ℕ} (hk : k < N μ) : (colSite μ x k μ).val = k := by
  rw [colSite_self, ZMod.val_natCast_of_lt hk]

theorem shift_other {ν : Fin 4} (hν : ν ≠ μ) (x : Site4D N) : shiftSite4D x ν μ = x μ := by
  unfold shiftSite4D
  exact Function.update_of_ne hν.symm _ _

/-- The height of the next site of a column is one more, or it is `0` after the last one. -/
theorem val_shift_self [NeZero (N μ)] (x : Site4D N) :
    (shiftSite4D x μ μ).val = (x μ).val + 1 ∨
      (x μ).val + 1 = N μ ∧ (shiftSite4D x μ μ).val = 0 := by
  have h1 : shiftSite4D x μ μ = (((x μ).val + 1 : ℕ) : ZMod (N μ)) := by
    unfold shiftSite4D
    rw [Function.update_self, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rcases Nat.lt_or_ge ((x μ).val + 1) (N μ) with h2 | h2
  · left
    rw [h1, ZMod.val_natCast_of_lt h2]
  · right
    have h3 : (x μ).val + 1 = N μ := le_antisymm (ZMod.val_lt (x μ)) h2
    refine ⟨h3, ?_⟩
    rw [h1, h3, ZMod.natCast_self, ZMod.val_zero]

variable (Y : Link4D N → G)

/-- The product of the links of the column of `x` from the height `0` up to the height `k`. -/
def up (x : Site4D N) : ℕ → G
  | 0 => 1
  | k + 1 => up x k * Y (colSite μ x k, μ)

theorem up_zero (x : Site4D N) : up μ Y x 0 = 1 := rfl

theorem up_succ (x : Site4D N) (k : ℕ) :
    up μ Y x (k + 1) = up μ Y x k * Y (colSite μ x k, μ) := rfl

theorem up_shift_self (x : Site4D N) (k : ℕ) : up μ Y (shiftSite4D x μ) k = up μ Y x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, up_succ, ih, colSite_shift_self]

/-- The link `(x, ν)` at the height `k` of the column of `x`, read in the gauge in which all links
of the columns are the unit. -/
def rung (k : ℕ) (x : Site4D N) (ν : Fin 4) : G :=
  up μ Y x k * Y (colSite μ x k, ν) * (up μ Y (shiftSite4D x ν) k)⁻¹

theorem rung_shift_self (k : ℕ) (x : Site4D N) {ν : Fin 4} (hν : ν ≠ μ) :
    rung μ Y k (shiftSite4D x μ) ν = rung μ Y k x ν := by
  unfold rung
  rw [colSite_shift_self, up_shift_self, shiftSite4D_comm x hν.symm, up_shift_self]

/-- TWO RUNGS THAT FOLLOW EACH OTHER differ by the product round one square. -/
theorem rung_succ (k : ℕ) (x : Site4D N) {ν : Fin 4} (hν : ν ≠ μ) :
    rung μ Y (k + 1) x ν * (rung μ Y k x ν)⁻¹ =
      up μ Y x k * loop Y (colSite μ x k) μ ν * (up μ Y x k)⁻¹ := by
  unfold rung loop
  rw [shift_colSite, ← colSite_shift μ hν, up_succ, up_succ]
  group

/-- The product of four rungs of one height round a square is that of the field there. -/
theorem rung_loop (k : ℕ) (x : Site4D N) {ν κ : Fin 4} (hν : ν ≠ μ) (hκ : κ ≠ μ) (hne : ν ≠ κ) :
    rung μ Y k x ν * rung μ Y k (shiftSite4D x ν) κ * (rung μ Y k (shiftSite4D x κ) ν)⁻¹ *
        (rung μ Y k x κ)⁻¹ =
      up μ Y x k * loop Y (colSite μ x k) ν κ * (up μ Y x k)⁻¹ := by
  unfold rung loop
  rw [← colSite_shift μ hν, ← colSite_shift μ hκ, shiftSite4D_comm x hne]
  group

variable {Y}

theorem dist_rung_succ (hδ : IsLength δ) {s : ℝ} (hY : Clean δ s Y) (k : ℕ) (x : Site4D N)
    {ν : Fin 4} (hν : ν ≠ μ) : δ (rung μ Y (k + 1) x ν * (rung μ Y k x ν)⁻¹) ≤ s := by
  rw [rung_succ μ Y k x hν, hδ.conj]
  exact (clean_iff hδ).1 hY _ _ _ hν.symm

theorem dist_rung_two (hδ : IsLength δ) {s : ℝ} (hY : Clean δ s Y) (k : ℕ) (x : Site4D N)
    {ν : Fin 4} (hν : ν ≠ μ) : δ (rung μ Y (k + 2) x ν * (rung μ Y k x ν)⁻¹) ≤ 2 * s := by
  have h1 := hδ.tri (rung μ Y k x ν) (rung μ Y (k + 1) x ν) (rung μ Y (k + 2) x ν)
  have h2 : δ (rung μ Y (k + 2) x ν * (rung μ Y (k + 1) x ν)⁻¹) ≤ s :=
    dist_rung_succ μ hδ hY (k + 1) x hν
  have h3 := dist_rung_succ μ hδ hY k x hν
  linarith

end Columns

/-! ## 4. The field with a mirror -/

section Mirror

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ} (μ : Fin 4)

/-- The height that a mirror in the plane of the height `t` shows at the height `i`. Above `2 t`
it is `0`: there the field with a mirror is the unit field. -/
def fold (t i : ℕ) : ℕ := if i ≤ t then i else 2 * t - i

theorem fold_zero_left (i : ℕ) : fold 0 i = 0 := by
  unfold fold
  split_ifs <;> omega

variable (Y : Link4D N → G)

/-- THE FIELD WITH A MIRROR at the height `t`: below the plane of the mirror it is `Y`, above it is
the image of `Y`, all in the gauge of the columns. -/
def mir (t : ℕ) : Link4D N → G := fun e ↦
  if e.2 = μ then 1 else rung μ Y (fold t (e.1 μ).val) e.1 e.2

theorem mir_self (t : ℕ) (x : Site4D N) : mir μ Y t (x, μ) = 1 := by
  simp [mir]

theorem mir_of_ne (t : ℕ) (x : Site4D N) {ν : Fin 4} (hν : ν ≠ μ) :
    mir μ Y t (x, ν) = rung μ Y (fold t (x μ).val) x ν := by
  simp [mir, hν]

/-- A mirror at the height `0` shows the plane of the height `0` only. -/
theorem mir_zero (h0 : ∀ x ν, ν ≠ μ → (x μ).val = 0 → Y (x, ν) = 1) :
    mir μ Y 0 = fun _ ↦ 1 := by
  funext e
  obtain ⟨x, ν⟩ := e
  by_cases hν : ν = μ
  · subst hν
    exact mir_self ν Y 0 x
  · have h1 : (colSite μ x 0 μ).val = 0 := by
      rw [colSite_self, Nat.cast_zero, ZMod.val_zero]
    rw [mir_of_ne μ Y 0 x hν, fold_zero_left]
    unfold rung
    rw [up_zero, up_zero, h0 _ ν hν h1]
    group

variable {Y}

/-- THE FIELD WITH A MIRROR IS AS CLEAN AS `Y`: every square of it is one of `Y` or its image. -/
theorem mir_clean [NeZero (N μ)] (hδ : IsLength δ) {s : ℝ} (hs : 0 ≤ s) (hY : Clean δ s Y)
    {t : ℕ} (ht : 2 * t < N μ) : Clean δ s (mir μ Y t) := by
  have key : ∀ x κ, κ ≠ μ → δ (loop (mir μ Y t) x μ κ) ≤ s := by
    intro x κ hκ
    have h1 : loop (mir μ Y t) x μ κ =
        rung μ Y (fold t (shiftSite4D x μ μ).val) x κ * (rung μ Y (fold t (x μ).val) x κ)⁻¹ := by
      unfold loop
      rw [mir_self, mir_self, mir_of_ne μ Y t _ hκ, mir_of_ne μ Y t _ hκ,
        rung_shift_self μ Y _ x hκ]
      group
    have h2 : fold t (shiftSite4D x μ μ).val = fold t (x μ).val ∨
        fold t (shiftSite4D x μ μ).val = fold t (x μ).val + 1 ∨
        fold t (x μ).val = fold t (shiftSite4D x μ μ).val + 1 := by
      have h3 := ZMod.val_lt (x μ)
      unfold fold
      rcases val_shift_self μ x with h4 | ⟨h4, h5⟩
      · rw [h4]
        split_ifs <;> omega
      · rw [h5]
        split_ifs <;> omega
    rw [h1]
    rcases h2 with h2 | h2 | h2
    · rw [h2, hδ.self]
      exact hs
    · rw [h2]
      exact dist_rung_succ μ hδ hY _ x hκ
    · rw [h2, hδ.back]
      exact dist_rung_succ μ hδ hY _ x hκ
  rw [clean_iff hδ]
  intro x ν κ hne
  by_cases hν : ν = μ
  · subst hν
    exact key x κ hne.symm
  by_cases hκ : κ = μ
  · subst hκ
    rw [loop_swap, hδ.inv]
    exact key x ν hν
  · have h1 : loop (mir μ Y t) x ν κ = up μ Y x (fold t (x μ).val) *
        loop Y (colSite μ x (fold t (x μ).val)) ν κ * (up μ Y x (fold t (x μ).val))⁻¹ := by
      rw [← rung_loop μ Y _ x hν hκ hne]
      unfold loop
      rw [mir_of_ne μ Y t _ hν, mir_of_ne μ Y t _ hκ, mir_of_ne μ Y t _ hν,
        mir_of_ne μ Y t _ hκ, shift_other μ hν x, shift_other μ hκ x]
    rw [h1, hδ.conj]
    exact (clean_iff hδ).1 hY _ _ _ hne

/-- THE MIRROR MOVES BY ONE: every link of the two fields differs by at most `2 s`, because the
image moves by two. -/
theorem dist_mir_succ (hδ : IsLength δ) {s : ℝ} (hs : 0 ≤ s) (hY : Clean δ s Y) (t : ℕ)
    (e : Link4D N) : δ (mir μ Y (t + 1) e * (mir μ Y t e)⁻¹) ≤ 2 * s := by
  obtain ⟨x, ν⟩ := e
  by_cases hν : ν = μ
  · subst hν
    rw [mir_self, mir_self, hδ.self]
    linarith
  · rw [mir_of_ne μ Y _ x hν, mir_of_ne μ Y _ x hν]
    have h1 : fold (t + 1) (x μ).val = fold t (x μ).val ∨
        fold (t + 1) (x μ).val = fold t (x μ).val + 1 ∨
        fold (t + 1) (x μ).val = fold t (x μ).val + 2 := by
      unfold fold
      split_ifs <;> omega
    rcases h1 with h1 | h1 | h1
    · rw [h1, hδ.self]
      linarith
    · rw [h1]
      exact (dist_rung_succ μ hδ hY _ x hν).trans (by linarith)
    · rw [h1]
      exact dist_rung_two μ hδ hY _ x hν

end Mirror

/-! ## 5. Which links move with the mirror -/

section Changed

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] (μ : Fin 4) {Y : Link4D N → G}

/-- Above the height `l` of a flat field the product of a column stays as it is. -/
theorem up_const {l : ℕ} (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1) (x : Site4D N) {j : ℕ}
    (h1 : l ≤ j) (h2 : j ≤ N μ) : up μ Y x j = up μ Y x l := by
  induction j, h1 using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [up_succ, ih (by omega), hl _ μ (by rw [val_colSite μ x (by omega)]; exact hj), mul_one]

/-- Above the height `l` of a flat field the rungs stay as they are. -/
theorem rung_const {l : ℕ} (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1) (x : Site4D N) (ν : Fin 4)
    {j : ℕ} (h1 : l ≤ j) (h2 : j < N μ) :
    rung μ Y j x ν = up μ Y x l * (up μ Y (shiftSite4D x ν) l)⁻¹ := by
  unfold rung
  rw [up_const μ hl x h1 h2.le, up_const μ hl _ h1 h2.le,
    hl _ ν (by rw [val_colSite μ x h2]; exact h1), mul_one]

/-- The set `C` of links of the plane of the height `0` HOLDS THE COLUMNS of `Y`: for every other
link `(x, ν)` of this plane, `ν ≠ μ`, the field is the unit at all links `(x, ν)` of the column of
`x` and along the columns of `x` and of `x + e_ν`. -/
def Holds (Y : Link4D N → G) (C : Finset (Link4D N)) : Prop :=
  ∀ x ν, ν ≠ μ → (colSite μ x 0, ν) ∉ C → ∀ k, Y (colSite μ x k, ν) = 1 ∧
    Y (colSite μ x k, μ) = 1 ∧ Y (colSite μ (shiftSite4D x ν) k, μ) = 1

theorem rung_one {C : Finset (Link4D N)} (hC : Holds μ Y C) (x : Site4D N) {ν : Fin 4}
    (hν : ν ≠ μ) (h : (colSite μ x 0, ν) ∉ C) (k : ℕ) : rung μ Y k x ν = 1 := by
  have h1 := hC x ν hν h
  have h2 : ∀ k, up μ Y x k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [up_succ, ih, (h1 k).2.1, one_mul]
  have h3 : ∀ k, up μ Y (shiftSite4D x ν) k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [up_succ, ih, (h1 k).2.2, one_mul]
  unfold rung
  rw [h2, h3, (h1 k).1, one_mul, one_mul, inv_one]

/-- WHERE A LINK MOVES when the mirror moves from the height `t` to `t + 1`: close above the plane
of the mirror, and in the columns that `C` holds. -/
theorem of_changed [NeZero (N μ)] {l : ℕ} (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1)
    {C : Finset (Link4D N)} (hC : Holds μ Y C) {t : ℕ} (ht : 2 * (t + 1) < N μ) {x : Site4D N}
    {ν : Fin 4} (h : mir μ Y (t + 1) (x, ν) ≠ mir μ Y t (x, ν)) :
    (x μ).val ≤ 2 * t + 1 ∧ 2 * t + 1 - (x μ).val < l + 1 ∧ (colSite μ x 0, ν) ∈ C := by
  have hν : ν ≠ μ := by
    rintro rfl
    exact h (by rw [mir_self, mir_self])
  rw [mir_of_ne μ Y _ x hν, mir_of_ne μ Y _ x hν] at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra h1
    refine h ?_
    have h2 : fold (t + 1) (x μ).val = fold t (x μ).val := by
      unfold fold
      split_ifs <;> omega
    rw [h2]
  · by_contra h1
    refine h ?_
    rcases Nat.lt_or_ge t (x μ).val with h2 | h2
    · have h3 : l ≤ fold (t + 1) (x μ).val ∧ fold (t + 1) (x μ).val < N μ := by
        unfold fold
        split_ifs <;> omega
      have h4 : l ≤ fold t (x μ).val ∧ fold t (x μ).val < N μ := by
        unfold fold
        split_ifs <;> omega
      rw [rung_const μ hl x ν h3.1 h3.2, rung_const μ hl x ν h4.1 h4.2]
    · have h3 : fold (t + 1) (x μ).val = fold t (x μ).val := by
        unfold fold
        split_ifs <;> omega
      rw [h3]
  · by_contra h1
    refine h ?_
    rw [rung_one μ hC x hν h1, rung_one μ hC x hν h1]

/-- THE NUMBER OF LINKS THAT MOVE with the mirror is at most `l + 1` times the number of columns,
wherever the mirror is. -/
theorem card_changed [∀ κ, NeZero (N κ)] [DecidableEq G] {l : ℕ}
    (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1) {C : Finset (Link4D N)} (hC : Holds μ Y C) {t : ℕ}
    (ht : 2 * (t + 1) < N μ) :
    (Finset.univ.filter fun e ↦ mir μ Y (t + 1) e ≠ mir μ Y t e).card ≤ (l + 1) * C.card := by
  have h1 : (Finset.univ.filter fun e ↦ mir μ Y (t + 1) e ≠ mir μ Y t e).card ≤
      (Finset.range (l + 1) ×ˢ C).card := by
    refine Finset.card_le_card_of_injOn
      (fun e ↦ (2 * t + 1 - (e.1 μ).val, (colSite μ e.1 0, e.2))) ?_ ?_
    · rintro ⟨x, ν⟩ he
      have h2 := of_changed μ hl hC ht (Finset.mem_filter.1 he).2
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 h2.2.1, h2.2.2⟩)
    · rintro ⟨x, ν⟩ he ⟨z, κ⟩ he' h
      have h2 := of_changed μ hl hC ht (Finset.mem_filter.1 he).2
      have h3 := of_changed μ hl hC ht (Finset.mem_filter.1 he').2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h4, h5, h6⟩ := h
      have h7 : (x μ).val = (z μ).val := by omega
      have h8 : x = z := by
        rw [← colSite_val μ x, ← colSite_val μ z, ← colSite_colSite μ x 0, h5, h7,
          colSite_colSite]
      rw [h8, h6]
  rwa [Finset.card_product, Finset.card_range] at h1

end Changed

/-! ## 6. The field with a mirror above a flat field is the field times its image -/

section Image

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] (μ : Fin 4)

/-- The image of a field in the plane of the height `b`. -/
def mirrorAt (b : ℕ) (U : Link4D N → G) : Link4D N → G := fun e ↦
  if e.2 = μ then
    (U (Function.update e.1 μ (((2 * b : ℕ) : ZMod (N μ)) - e.1 μ - 1), μ))⁻¹
  else U (Function.update e.1 μ (((2 * b : ℕ) : ZMod (N μ)) - e.1 μ), e.2)

/-- The height of an image. -/
theorem cast_sub_height [NeZero (N μ)] (x : Site4D N) {a c : ℕ}
    (h : c + (x μ).val = a ∨ c + (x μ).val = a + N μ) :
    ((a : ℕ) : ZMod (N μ)) - x μ = (c : ZMod (N μ)) := by
  have h1 : ((c + (x μ).val : ℕ) : ZMod (N μ)) = (a : ZMod (N μ)) := by
    rcases h with h | h
    · rw [h]
    · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at h1
  rw [← h1, add_sub_cancel_right]

theorem mirrorAt_of_ne [NeZero (N μ)] (b : ℕ) (U : Link4D N → G) (x : Site4D N) {ν : Fin 4}
    (hν : ν ≠ μ) {c : ℕ} (h : c + (x μ).val = 2 * b ∨ c + (x μ).val = 2 * b + N μ) :
    mirrorAt μ b U (x, ν) = U (colSite μ x c, ν) := by
  have h1 : mirrorAt μ b U (x, ν) =
      U (Function.update x μ (((2 * b : ℕ) : ZMod (N μ)) - x μ), ν) := by
    simp [mirrorAt, hν]
  rw [h1, cast_sub_height μ x h]
  rfl

theorem mirrorAt_self [NeZero (N μ)] (b : ℕ) (U : Link4D N → G) (x : Site4D N) {c : ℕ}
    (h : c + 1 + (x μ).val = 2 * b ∨ c + 1 + (x μ).val = 2 * b + N μ) :
    mirrorAt μ b U (x, μ) = (U (colSite μ x c, μ))⁻¹ := by
  have h1 : mirrorAt μ b U (x, μ) =
      (U (Function.update x μ (((2 * b : ℕ) : ZMod (N μ)) - x μ - 1), μ))⁻¹ := by
    simp [mirrorAt]
  rw [h1, cast_sub_height μ x h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rfl

/-- THE FIELD WITH A MIRROR ABOVE A FLAT FIELD is `Y` times its image, up to a gauge
transformation: `Y` is the unit at the heights from `l` on, and the mirror stands at a height
`b ≥ l`. -/
theorem gauge_mul_image [NeZero (N μ)] {Y : Link4D N → G} {l b : ℕ} (hlb : l ≤ b)
    (hb : 2 * b < N μ) (h0 : ∀ x ν, ν ≠ μ → (x μ).val = 0 → Y (x, ν) = 1)
    (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1) :
    gaugeTransform4D (fun x ↦ up μ Y x (fold b (x μ).val))
      (fun e ↦ Y e * mirrorAt μ b Y e) = mir μ Y b := by
  funext e
  obtain ⟨x, ν⟩ := e
  have hx := ZMod.val_lt (x μ)
  have hY : ∀ {c : ℕ} (κ : Fin 4), l ≤ c → c < N μ → Y (colSite μ x c, κ) = 1 := by
    intro c κ h1 h2
    exact hl _ κ (by rw [val_colSite μ x h2]; exact h1)
  change up μ Y x (fold b (x μ).val) * (Y (x, ν) * mirrorAt μ b Y (x, ν)) *
    (up μ Y (shiftSite4D x ν) (fold b (shiftSite4D x ν μ).val))⁻¹ = mir μ Y b (x, ν)
  by_cases hν : ν = μ
  · subst hν
    rw [mir_self, up_shift_self]
    rcases Nat.lt_or_ge (x ν).val b with h1 | h1
    · -- below the mirror
      have h2 : (shiftSite4D x ν ν).val = (x ν).val + 1 := by
        rcases val_shift_self ν x with h | h
        · exact h
        · omega
      have h3 : fold b (x ν).val = (x ν).val := by
        unfold fold
        split_ifs <;> omega
      have h4 : fold b ((x ν).val + 1) = (x ν).val + 1 := by
        unfold fold
        split_ifs <;> omega
      rw [h2, h3, h4, up_succ, colSite_val,
        mirrorAt_self ν b Y x (c := 2 * b - (x ν).val - 1) (by omega),
        hY ν (by omega) (by omega)]
      group
    · rw [hl x ν (hlb.trans h1)]
      rcases Nat.lt_or_ge (x ν).val (2 * b) with h2 | h2
      · -- between the mirror and the end of the image
        have h3 : (shiftSite4D x ν ν).val = (x ν).val + 1 := by
          rcases val_shift_self ν x with h | h
          · exact h
          · omega
        have h4 : fold b (x ν).val = 2 * b - (x ν).val - 1 + 1 := by
          unfold fold
          split_ifs <;> omega
        have h5 : fold b ((x ν).val + 1) = 2 * b - (x ν).val - 1 := by
          unfold fold
          split_ifs <;> omega
        rw [h3, h4, h5, up_succ, mirrorAt_self ν b Y x (c := 2 * b - (x ν).val - 1) (by omega)]
        group
      · -- above the image
        have h3 : fold b (x ν).val = 0 := by
          unfold fold
          split_ifs <;> omega
        have h4 : fold b (shiftSite4D x ν ν).val = 0 := by
          unfold fold
          rcases val_shift_self ν x with h | h
          · split_ifs <;> omega
          · split_ifs <;> omega
        rw [h3, h4, up_zero, mirrorAt_self ν b Y x (c := N ν + 2 * b - (x ν).val - 1) (by omega),
          hY ν (by omega) (by omega)]
        group
  · rw [mir_of_ne μ Y b x hν, shift_other μ hν x]
    unfold rung
    rcases Nat.lt_or_ge b (x μ).val with h1 | h1
    · rw [hl x ν (hlb.trans h1.le), one_mul]
      rcases Nat.lt_or_ge (2 * b) (x μ).val with h2 | h2
      · -- above the image
        have h3 : fold b (x μ).val = 0 := by
          unfold fold
          split_ifs <;> omega
        have h4 : (colSite μ x 0 μ).val = 0 := val_colSite μ x (by omega)
        rw [h3, mirrorAt_of_ne μ b Y x hν (c := N μ + 2 * b - (x μ).val) (by omega),
          hY ν (by omega) (by omega), h0 _ ν hν h4]
      · -- in the image
        have h3 : fold b (x μ).val = 2 * b - (x μ).val := by
          unfold fold
          split_ifs <;> omega
        rw [h3, mirrorAt_of_ne μ b Y x hν (c := 2 * b - (x μ).val) (by omega)]
    · -- below the mirror
      have h3 : fold b (x μ).val = (x μ).val := by
        unfold fold
        split_ifs <;> omega
      rw [h3, colSite_val, mirrorAt_of_ne μ b Y x hν (c := 2 * b - (x μ).val) (by omega),
        hY ν (by omega) (by omega), mul_one]

end Image

/-! ## 7. THE MOVING MIRROR -/

section Main

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ} (μ : Fin 4)

/-- The mirror is the reflection of the direction `μ` after a translation by twice its height. -/
theorem mirrorAt_eq_refl (b : ℕ) (U : Link4D N → G) :
    mirrorAt μ b U = LatticeGroup4D.reflLinkConfigAxis μ fun e ↦
      U (Function.update e.1 μ (e.1 μ + ((2 * b : ℕ) : ZMod (N μ))), e.2) := by
  funext e
  obtain ⟨x, ν⟩ := e
  rw [LatticeGroup4D.reflLinkConfigAxis_apply]
  by_cases hν : ν = μ
  · subst hν
    have h1 : mirrorAt ν b U (x, ν) =
        (U (Function.update x ν (((2 * b : ℕ) : ZMod (N ν)) - x ν - 1), ν))⁻¹ := by
      simp [mirrorAt]
    rw [ite_eq_left rfl, h1]
    dsimp only
    rw [Function.update_self, Function.update_idem,
      show ((2 * b : ℕ) : ZMod (N ν)) - x ν - 1 = -x ν - 1 + ((2 * b : ℕ) : ZMod (N ν)) by ring]
  · have h1 : mirrorAt μ b U (x, ν) =
        U (Function.update x μ (((2 * b : ℕ) : ZMod (N μ)) - x μ), ν) := by
      simp [mirrorAt, hν]
    unfold LatticeGroup4D.reflSiteAxis
    rw [ite_eq_right hν, h1]
    dsimp only
    rw [Function.update_self, Function.update_idem,
      show ((2 * b : ℕ) : ZMod (N μ)) - x μ = -x μ + ((2 * b : ℕ) : ZMod (N μ)) by ring]

/-- THE MOVING MIRROR. Let `Φ` be a function of the fields of a torus that no gauge transformation
changes, and that changes by at most `c` when one link of a `9 s`-clean field moves by at most
`2 s` to another `9 s`-clean field. Let `Y` be an `s`-clean field that is the unit in the plane of
the height `0` (at the links across the direction `μ`) and at all heights from `l` on, and let `C`
hold its columns. Then `Φ` at the product of `Y` and its image in a mirror at the height `b` is
within `b (l + 1) |C| c` of `Φ` at the unit field, for every `b ≥ l` with `2 b < N μ`. -/
theorem moving_mirror [∀ κ, NeZero (N κ)] (hδ : IsLength δ) {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    {l b : ℕ} (hlb : l ≤ b) (hb : 2 * b < N μ) {Φ : (Link4D N → G) → ℝ}
    (hg : ∀ (g : Site4D N → G) U, Φ (gaugeTransform4D g U) = Φ U)
    (hΦ : ∀ W W' : Link4D N → G, Clean δ (9 * s) W → Clean δ (9 * s) W' →
      ∀ e, (∀ e', e' ≠ e → W' e' = W e') → δ (W' e * (W e)⁻¹) ≤ 2 * s → |Φ W' - Φ W| ≤ c)
    {Y : Link4D N → G} (hY : Clean δ s Y)
    (h0 : ∀ x ν, ν ≠ μ → (x μ).val = 0 → Y (x, ν) = 1)
    (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1) {C : Finset (Link4D N)} (hC : Holds μ Y C) :
    |Φ (fun e ↦ Y e * mirrorAt μ b Y e) - Φ fun _ ↦ 1| ≤ b * ((l + 1) * C.card * c) := by
  classical
  rw [show 9 * s = s + 4 * (2 * s) by ring] at hΦ
  have h2 : ∀ t : ℕ, t ≤ b → |Φ (mir μ Y t) - Φ fun _ ↦ 1| ≤ t * ((l + 1) * C.card * c) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [mir_zero μ Y h0]
      simp
    | succ t ih =>
      intro ht
      have h3 := ih (by omega)
      have h4 := abs_sub_le_card hδ hΦ (mir_clean μ hδ hs hY (t := t) (by omega))
        (dist_mir_succ μ hδ hs hY t)
        (Finset.univ.filter fun e ↦ mir μ Y (t + 1) e ≠ mir μ Y t e)
        (fun e he ↦ by simpa using he)
      have h5 : ((Finset.univ.filter fun e ↦ mir μ Y (t + 1) e ≠ mir μ Y t e).card : ℝ) ≤
          (l + 1) * C.card := by
        exact_mod_cast card_changed μ hl hC (t := t) (by omega)
      have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 hc)
      refine (abs_sub_le _ (Φ (mir μ Y t)) _).trans ((add_le_add h6 h3).trans (le_of_eq ?_))
      push_cast
      ring
  have h3 := h2 b le_rfl
  rwa [← gauge_mul_image μ hlb hb h0 hl, hg] at h3

/-- ONE MIRROR SUFFICES. If moreover the mirror leaves the value at `Y` as it is, and the changes
of `Φ` by `Y` and by its image add up to within `ε`, then `Φ` at `Y` is within
`(ε + b (l + 1) |C| c) / 2` of `Φ` at the unit field. -/
theorem abs_sub_unit_le [∀ κ, NeZero (N κ)] (hδ : IsLength δ) {s c ε : ℝ} (hs : 0 ≤ s)
    (hc : 0 ≤ c) {l b : ℕ} (hlb : l ≤ b) (hb : 2 * b < N μ) {Φ : (Link4D N → G) → ℝ}
    (hg : ∀ (g : Site4D N → G) U, Φ (gaugeTransform4D g U) = Φ U)
    (hΦ : ∀ W W' : Link4D N → G, Clean δ (9 * s) W → Clean δ (9 * s) W' →
      ∀ e, (∀ e', e' ≠ e → W' e' = W e') → δ (W' e * (W e)⁻¹) ≤ 2 * s → |Φ W' - Φ W| ≤ c)
    {Y : Link4D N → G} (hY : Clean δ s Y)
    (h0 : ∀ x ν, ν ≠ μ → (x μ).val = 0 → Y (x, ν) = 1)
    (hl : ∀ x ν, l ≤ (x μ).val → Y (x, ν) = 1) {C : Finset (Link4D N)} (hC : Holds μ Y C)
    (hm : Φ (mirrorAt μ b Y) = Φ Y)
    (hε : |Φ (fun e ↦ Y e * mirrorAt μ b Y e) + Φ (fun _ ↦ 1) - Φ Y - Φ (mirrorAt μ b Y)| ≤ ε) :
    |Φ Y - Φ fun _ ↦ 1| ≤ (ε + b * ((l + 1) * C.card * c)) / 2 := by
  have h1 := moving_mirror μ hδ hs hc hlb hb hg hΦ hY h0 hl hC
  rw [hm] at hε
  rw [abs_le] at h1 hε ⊢
  constructor
  · linarith [h1.1, hε.2]
  · linarith [h1.2, hε.1]

/-! ## 8. Fields that are the unit off a box -/

theorem shift_injective {ν : Fin 4} {x y : Site4D N} (h : shiftSite4D x ν = shiftSite4D y ν) :
    x = y := by
  funext κ
  have h1 := congrFun h κ
  unfold shiftSite4D at h1
  by_cases hκ : κ = ν
  · subst hκ
    rw [Function.update_self, Function.update_self] at h1
    exact add_right_cancel h1
  · rwa [Function.update_of_ne hκ, Function.update_of_ne hκ] at h1

/-- The sites of the plane of the height `0` whose other coordinates are below `l`. -/
def face [∀ κ, NeZero (N κ)] (l : ℕ) : Finset (Site4D N) :=
  Finset.univ.filter fun z ↦ (z μ).val = 0 ∧ ∀ κ, κ ≠ μ → (z κ).val < l

theorem card_face_le [∀ κ, NeZero (N κ)] (l : ℕ) : (face (N := N) μ l).card ≤ l ^ 3 := by
  have h1 : (face (N := N) μ l).card ≤
      (Fintype.piFinset fun κ : Fin 4 ↦
        if κ = μ then ({0} : Finset ℕ) else Finset.range l).card := by
    refine Finset.card_le_card_of_injOn (fun z κ ↦ (z κ).val) ?_ ?_
    · intro z hz
      have h2 := (Finset.mem_filter.1 hz).2
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun κ ↦ ?_)
      by_cases hκ : κ = μ
      · subst hκ
        simpa using h2.1
      · simpa [hκ] using h2.2 κ hκ
    · intro z _ z' _ h
      funext κ
      exact ZMod.val_injective _ (congrFun h κ)
  have h2 : (Fintype.piFinset fun κ : Fin 4 ↦
      if κ = μ then ({0} : Finset ℕ) else Finset.range l).card = l ^ 3 := by
    have h3 : ∀ κ ∈ Finset.univ.erase μ,
        (if κ = μ then ({0} : Finset ℕ) else Finset.range l).card = l := by
      intro κ hκ
      simp [Finset.ne_of_mem_erase hκ]
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ),
      Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
      Finset.card_univ, Fintype.card_fin]
    simp
  exact h1.trans h2.le

/-- The links of the plane of the height `0` across the direction `μ` with an end over the
face of side `l`. -/
def boxColumns [∀ κ, NeZero (N κ)] (l : ℕ) : Finset (Link4D N) :=
  Finset.univ.filter fun e ↦ e.2 ≠ μ ∧ (e.1 ∈ face μ l ∨ shiftSite4D e.1 e.2 ∈ face μ l)

/-- There are at most `6 l ^ 3` of them. -/
theorem card_boxColumns_le [∀ κ, NeZero (N κ)] (l : ℕ) :
    (boxColumns (N := N) μ l).card ≤ 6 * l ^ 3 := by
  classical
  have h1 : boxColumns (N := N) μ l ⊆
      (face μ l ×ˢ Finset.univ.erase μ) ∪
        Finset.univ.filter fun e : Link4D N ↦ e.2 ≠ μ ∧ shiftSite4D e.1 e.2 ∈ face μ l := by
    intro e he
    obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 he).2
    rcases h3 with h3 | h3
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨h3, Finset.mem_erase.2 ⟨h2, Finset.mem_univ _⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩)
  have h2 : (Finset.univ.filter fun e : Link4D N ↦
      e.2 ≠ μ ∧ shiftSite4D e.1 e.2 ∈ face μ l).card ≤
      (face (N := N) μ l ×ˢ Finset.univ.erase μ).card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ (shiftSite4D e.1 e.2, e.2)) ?_ ?_
    · intro e he
      obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 he).2
      exact Finset.mem_coe.2
        (Finset.mem_product.2 ⟨h4, Finset.mem_erase.2 ⟨h3, Finset.mem_univ _⟩⟩)
    · rintro ⟨x, ν⟩ _ ⟨y, κ⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h3, rfl⟩ := h
      rw [shift_injective h3]
  have h3 : (face (N := N) μ l ×ˢ Finset.univ.erase μ).card ≤ l ^ 3 * 3 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.mul_le_mul (card_face_le μ l) le_rfl
  have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

/-- THE COLUMNS OF A FIELD THAT IS THE UNIT OFF A BOX of side `l`. -/
theorem holds_box [∀ κ, NeZero (N κ)] {Y : Link4D N → G} {l : ℕ}
    (hY : ∀ x ν, Y (x, ν) ≠ 1 → ∀ κ, κ ≠ μ → (x κ).val < l) : Holds μ Y (boxColumns μ l) := by
  have key : ∀ x : Site4D N, colSite μ x 0 ∉ face μ l → ∀ k ν, Y (colSite μ x k, ν) = 1 := by
    intro x hx k ν
    by_contra h
    refine hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
    · rw [colSite_self, Nat.cast_zero, ZMod.val_zero]
    · intro κ hκ
      have h1 := hY _ ν h κ hκ
      unfold colSite at h1 ⊢
      rw [Function.update_of_ne hκ] at h1 ⊢
      exact h1
  intro x ν hν h k
  have h1 : colSite μ x 0 ∉ face μ l := fun h2 ↦
    h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hν, Or.inl h2⟩)
  have h2 : colSite μ (shiftSite4D x ν) 0 ∉ face μ l := fun h3 ↦ by
    rw [colSite_shift μ hν] at h3
    exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hν, Or.inr h3⟩)
  exact ⟨key x h1 k ν, key x h1 k μ, key _ h2 k μ⟩

/-- A CLEAN CHANGE IN A BOX COSTS ALMOST NOTHING. Let `Φ` be a function of the fields of a torus
that no gauge transformation changes. Let `Y` be an `s`-clean field that is the unit off the links
that start in a box of side `l`, at heights from `1` on, and let `b ≥ l` be the height of a mirror
that leaves the value of `Φ` at `Y` as it is, `2 b < N μ`. If the changes of `Φ` by `Y` and by its
image add up to within `ε`, and if `Φ` changes by at most `c` when one link of a `9 s`-clean field
moves by at most `2 s` to another `9 s`-clean field, then
`|Φ Y - Φ 1| ≤ (ε + 6 b (l + 1) l ^ 3 c) / 2`. -/
theorem abs_sub_unit_le_box [∀ κ, NeZero (N κ)] (hδ : IsLength δ) {s c ε : ℝ} (hs : 0 ≤ s)
    (hc : 0 ≤ c) {l b : ℕ} (hlb : l ≤ b) (hb : 2 * b < N μ) {Φ : (Link4D N → G) → ℝ}
    (hg : ∀ (g : Site4D N → G) U, Φ (gaugeTransform4D g U) = Φ U)
    (hΦ : ∀ W W' : Link4D N → G, Clean δ (9 * s) W → Clean δ (9 * s) W' →
      ∀ e, (∀ e', e' ≠ e → W' e' = W e') → δ (W' e * (W e)⁻¹) ≤ 2 * s → |Φ W' - Φ W| ≤ c)
    {Y : Link4D N → G} (hY : Clean δ s Y)
    (hbox : ∀ x ν, Y (x, ν) ≠ 1 → 1 ≤ (x μ).val ∧ ∀ κ, (x κ).val < l)
    (hm : Φ (mirrorAt μ b Y) = Φ Y)
    (hε : |Φ (fun e ↦ Y e * mirrorAt μ b Y e) + Φ (fun _ ↦ 1) - Φ Y - Φ (mirrorAt μ b Y)| ≤ ε) :
    |Φ Y - Φ fun _ ↦ 1| ≤ (ε + 6 * b * (l + 1) * l ^ 3 * c) / 2 := by
  have h1 := abs_sub_unit_le μ hδ hs hc hlb hb hg hΦ hY
    (fun x ν _ h ↦ by
      by_contra h2
      have h3 := (hbox x ν h2).1
      omega)
    (fun x ν h ↦ by
      by_contra h2
      have h3 := (hbox x ν h2).2 μ
      omega)
    (holds_box μ fun x ν h κ _ ↦ (hbox x ν h).2 κ) hm hε
  have h2 : ((boxColumns (N := N) μ l).card : ℝ) ≤ 6 * l ^ 3 := by
    exact_mod_cast card_boxColumns_le μ l
  have h3 : (b : ℝ) * ((l + 1) * (boxColumns (N := N) μ l).card * c) ≤
      b * ((l + 1) * (6 * l ^ 3) * c) := by
    gcongr
  have h4 : (b : ℝ) * ((l + 1) * (6 * l ^ 3) * c) = 6 * b * (l + 1) * l ^ 3 * c := by ring
  linarith

end Main

/-! ## 9. The group SU(2) -/

section SU2

/-- The distance of the quaternion of an element of SU(2) from the unit is a length. -/
theorem isLength_quat : IsLength fun g : SU2Group ↦ ‖quat g - 1‖ where
  one := by rw [quat_one, sub_self, norm_zero]
  inv g := by
    have h0 : quat g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_quat]; exact one_ne_zero)
    have h1 : quat g⁻¹ - 1 = (quat g)⁻¹ * (1 - quat g) := by
      rw [quat_inv, mul_sub, mul_one, inv_mul_cancel₀ h0]
    rw [h1, norm_mul, norm_inv, norm_quat, inv_one, one_mul, norm_sub_rev]
  mul g h := by
    have h1 : quat (g * h) - 1 = quat g * (quat h - 1) + (quat g - 1) := by
      rw [quat_mul]
      noncomm_ring
    have h2 := norm_add_le (quat g * (quat h - 1)) (quat g - 1)
    rw [norm_mul, norm_quat, one_mul] at h2
    rw [h1]
    linarith
  conj g h := by
    have h0 : quat h ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_quat]; exact one_ne_zero)
    have h1 : quat (h * g * h⁻¹) - 1 = quat h * (quat g - 1) * (quat h)⁻¹ := by
      rw [quat_mul, quat_mul, quat_inv, mul_sub, sub_mul, mul_one, mul_inv_cancel₀ h0]
    rw [h1, norm_mul, norm_mul, norm_inv, norm_quat, inv_one, one_mul, mul_one]

theorem dist_quat (g h : SU2Group) : ‖quat (h * g⁻¹) - 1‖ = ‖quat h - quat g‖ := by
  have h0 : quat g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_quat]; exact one_ne_zero)
  have h1 : quat (h * g⁻¹) - 1 = (quat h - quat g) * (quat g)⁻¹ := by
    rw [quat_mul, quat_inv, sub_mul, mul_inv_cancel₀ h0]
  rw [h1, norm_mul, norm_inv, norm_quat, inv_one, mul_one]

/-- A CLEAN CHANGE IN A BOX FOR SU(2), from a slope at the clean fields: if `Φ` changes by at most
`η |q' - q|` when the quaternion of one link of a `9 s`-clean field moves from `q` to `q'` and the
field stays `9 s`-clean, the change of `Φ` by an `s`-clean field that is the unit off a box of side
`l` is at most `ε / 2 + 6 b (l + 1) l ^ 3 η s`. -/
theorem su2_abs_sub_unit_le_box {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] (μ : Fin 4) {s η ε : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η) {l b : ℕ} (hlb : l ≤ b) (hb : 2 * b < N μ)
    {Φ : (Link4D N → SU2Group) → ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) U, Φ (gaugeTransform4D g U) = Φ U)
    (hΦ : ∀ W W' : Link4D N → SU2Group, Clean (fun g ↦ ‖quat g - 1‖) (9 * s) W →
      Clean (fun g ↦ ‖quat g - 1‖) (9 * s) W' → ∀ e, (∀ e', e' ≠ e → W' e' = W e') →
        |Φ W' - Φ W| ≤ η * ‖quat (W' e) - quat (W e)‖)
    {Y : Link4D N → SU2Group} (hY : Clean (fun g ↦ ‖quat g - 1‖) s Y)
    (hbox : ∀ x ν, Y (x, ν) ≠ 1 → 1 ≤ (x μ).val ∧ ∀ κ, (x κ).val < l)
    (hm : Φ (mirrorAt μ b Y) = Φ Y)
    (hε : |Φ (fun e ↦ Y e * mirrorAt μ b Y e) + Φ (fun _ ↦ 1) - Φ Y - Φ (mirrorAt μ b Y)| ≤ ε) :
    |Φ Y - Φ fun _ ↦ 1| ≤ ε / 2 + 6 * b * (l + 1) * l ^ 3 * (η * s) := by
  have h1 := abs_sub_unit_le_box μ isLength_quat hs (c := η * (2 * s)) (by positivity) hlb hb hg
    (fun W W' hW hW' e he hd ↦ by
      rw [dist_quat] at hd
      exact (hΦ W W' hW hW' e he).trans (mul_le_mul_of_nonneg_left hd hη))
    hY hbox hm hε
  refine h1.trans (le_of_eq ?_)
  ring

end SU2

end

end Aperanton.MovingMirror4D
