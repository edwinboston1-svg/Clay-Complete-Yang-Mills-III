/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D

/-!
# A field of SU(2) is refilled in a box at the cost of the shell round it, by a graded mesh

Namespace `Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D`.

## What it binds

Fields of unit quaternions on the links of `ℤ⁴` (`Field4`, `UnitField`), the defect of a plaquette,
that is its distance from the unit, and the cubes with their boundaries of root 2907.
`boxEnergy b R` is the sum of the squares of the defects of the plaquettes in the box `[-R, R]⁴`,
each plane once; `InnerLink R` are the links of this box that lie in no face of its boundary.

## What it proves

1. THE REFILLING OF A BOX (`exists_filling_of_box`). There is a number `C` such that for every `k`
   and every field `b` there is a field `u` that is equal to `b` on every link other than the inner
   links of the box of the half side `2 ^ (k + 3)`, with

       boxEnergy u (2 ^ (k + 3)) ≤
         boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) + C * min D (D ^ (4 / 5)),

   `D` the energy of `b` between the boxes of the half sides `2 ^ k` and `2 ^ (k + 3)`. Nothing is
   asked of `b`, neither in the shell nor in the inner box, and `D` may have any size.
   The same field serves for the largest plaquette (`exists_filling_of_box_small`): if the
   plaquettes of `b` between the two boxes are at most `s`, all plaquettes of `u` in the large box
   are at most `C s`.
2. ONE STEP OF A MESH (`exists_refill`). In a box that is a union of cells of the side `L` every
   field has another one that agrees with it outside of the box, on the boundary of the box and on
   the edges of the cells, whose plaquettes in a cell are within `c D / L²` of the unit, for every
   `D` that bounds the products of the first field round the squares of the side `L` on the faces of
   the cell inside the box and `L²` times its plaquettes on the part of the boundary of the box that
   belongs to the cell; `c` is a function of a bound of `D` alone.
3. THE GRADED MESH (`exists_mesh`, `Stage.succ`): boxes with cells of the sides `1, 2, 4, …` one in
   the other, the wall of each two cells of the last size away from the wall of the last one, and
   one cell of the side `8 · 2 ^ J` in the middle. In the shell with cells of the side `2 ^ i` the
   new plaquettes are within `C / 4 ^ i` times the size of the old field near them, with one `C`
   for all shells.
4. ITS ENERGY (`mesh_energy_le`), ITS LARGEST PLAQUETTE (`mesh_small`) and THE MEAN OVER ITS
   POSITIONS (`card_places_le`, `sum_shellSum_le`, `exists_place`).

## The proof

A step fills the faces of two axes of the cells, then those of three axes, then the cells, each by
the theorem on one cube (root 2907); a link belongs to the smallest face of the grid that holds it
(`corner`, `freeAxes`), so the fillings of two faces agree where they meet. The constants of the
steps do not multiply: a step keeps the values on the edges of its cells, so the products round the
squares of the next side are those of the old field, and a wall of a box lies two cells of the last
step away from the wall of the last box, where only these products enter. The product round a square
is at most the sum of its plaquettes (`norm_rect_le_sum`, `square_le_dev`), so the shell with cells
of the side `2 ^ i` costs at most a number times the smaller of the number of its cells and `4 ^ i`
times the sum of the squares of the old plaquettes on the planes of the mesh. Over the positions of
the mesh a plaquette lies there for a share `4 ^ (-i) · 2 ^ i / 2 ^ J`, and the sum over `i` of the
smaller of `8 ^ (J - i)` and `2 ^ (i - J) D` is at most a number times `D` and times `D ^ (4 / 5)`
(`exists_sum_min_le`). For the largest plaquette: near a cell of the side `2 ^ i` the planes of the
mesh hold a number of plaquettes times `4 ^ i`, so the size of a field with plaquettes at most `s`
is a number times `4 ^ i s`, and the factor `4 ^ i` cancels.

## The row

Root 2907 is the case of one cube whose boundary has small plaquettes, bounded by their largest one.
Here the shell may hold rough plaquettes at any places and only the sum of the squares enters, with
a power below one for large sums: the form that a law of growth of the energy of a field of least
energy from box to box uses.

## The constants at the values the hypotheses force

`C` is one number, free of `k` and of the field. AGAINST THE QUANTITY IT STANDS BESIDE: for a field
of least energy in the large box the energy of the inner box is at most `C * min D (D ^ (4 / 5))`,
so it is small when the energy of the shell is, and it grows by a factor from box to box when it is
not. The largest energy of a box of the half side `R` is a number times `R ^ 4`.

## The controls

`D = 0`: the new field has the energy zero in the whole box, so a field that is flat in the shell
extends flat. The forged claim keeps the old field in the box as well; a field with one link away
from the unit at the origin refutes it, since its shell is flat for a large `k`.

## The field it works towards

The chance that a plaquette is far from the unit under Wilson's law of SU(2), at every value of the
links outside of a ball, and with it the clean rings of a ladder of block steps, which the statement
on annulus orders (root 2371) and the second premise of the end theorem of SU(2) (root 2769) ask.

## The names it supplies

`corner`; `freeAxes`; `mem_freeAxes`; `corner_dvd`; `corner_le`; `lt_corner_add`; `corner_of_dvd`;
`add_le_of_dvd`; `corner_eq`; `linkIn_smallest`; `corner_of_linkIn`; `dvd_of_onWall`;
`smallest_of_interior`; `Active`; `active_of_smallest`; `active_smallest_iff`; `Field4`; `refill`;
`Fills`; `unit_refill`; `refill_of_card_ne`; `refill_of_not_active`; `refill_face`;
`refill_eq_of_not_active`; `defect_congr`; `FaceOf`; `FaceOf.dvd`; `FaceOf.plaq`; `FaceOf.rim`;
`FaceOf.wall`; `square`; `RefillsWith`; `exists_refill`; `up_comm`; `up_apply`;
`norm_ladder_le_sum`; `norm_rect_le_sum`; `run_congr`; `square_congr`; `OnGrid`; `sitesNear`;
`mem_sitesNear`; `near`; `dev`; `near_term_nonneg`; `near_nonneg`; `near_mono`; `dev_nonneg`;
`dev_le_two`; `sq_dev`; `defect_le_dev`; `sum_comp_le`; `square_le_dev`; `lo`; `sd`; `cor`;
`InBox`; `two_pow_le`; `lo_add_sd`; `box_numbers`; `plaqIn_univ_iff`; `inBox_iff`;
`exists_cell_site`; `exists_cell`; `active_link`; `plaqIn_of_active`; `defect_eq_of_not_in`;
`active_mono`; `inBox_mono`; `FaceOf.near`; `dev_le_dev`; `scaled_le`; `Stage`; `stage_zero`;
`defect_self`; `Stage.succ`; `exists_stage`; `InSlab`; `allSites`; `mem_allSites`; `shellSum`;
`shell_term_nonneg`; `shellSum_nonneg`; `near_le_shellSum`; `exists_mesh`; `energyIn`;
`ite_sq_nonneg`; `energyIn_nonneg`; `sum_axes_const`; `card_le_of_sides`; `card_Icc_le`;
`card_sitesNear_le`; `InShell`; `inShell_of`; `shellSites`; `mem_shellSites`;
`card_shellSites_le`; `sum_near_le`; `near_shell`; `mesh_energy_le`; `shiftField`;
`defect_shiftField`; `unit_shiftField`; `places`; `mem_places`; `card_places`; `card_grid_le`;
`card_slab_places_le`; `card_places_le`; `ringSum`; `sum_shellSum_le`; `exists_place`;
`min_le_rpow`; `exists_sum_min_le`; `grid_sum_le`; `near_le_of_small`; `shellSum_le_of_small`;
`mesh_small`; `boxEnergy`; `InnerLink`; `sum_pairs_eq`; `boxEnergy_eq`; `boxEnergy_sub`;
`ringSum_le`; `BoxPlaq`; `exists_filling_of_box_small`; `exists_filling_of_box`.

## The domain of the statements

Fields of unit quaternions on the links of `ℤ⁴`, every `k`. Every statement is one about finitely
many links.
-/

set_option autoImplicit false

namespace Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D

open Finset
open scoped Quaternion BigOperators
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D

noncomputable section

/-! ### 1. The faces of a grid -/

variable {L M : ℕ} {a z x : Fin 4 → ℤ} {S : Finset (Fin 4)} {μ ν : Fin 4}

/-- **(1) `corner`.** The lowest corner of the cell of the grid of the side `L` that holds `x`. -/
def corner (L : ℕ) (x : Fin 4 → ℤ) (i : Fin 4) : ℤ := L * (x i / L)

/-- **(1) `freeAxes`.** The axes of the smallest face of the grid that holds the link at `x` along
`μ`: the axis `μ` and those in which `x` is not on the grid. -/
def freeAxes (L : ℕ) (x : Fin 4 → ℤ) (μ : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun i ↦ i = μ ∨ ¬(L : ℤ) ∣ x i

theorem mem_freeAxes {i : Fin 4} : i ∈ freeAxes L x μ ↔ i = μ ∨ ¬(L : ℤ) ∣ x i := by
  rw [freeAxes, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

theorem corner_dvd (L : ℕ) (x : Fin 4 → ℤ) (i : Fin 4) : (L : ℤ) ∣ corner L x i :=
  dvd_mul_right _ _

theorem corner_le (hL : 0 < L) (x : Fin 4 → ℤ) (i : Fin 4) : corner L x i ≤ x i :=
  Int.mul_ediv_self_le (by exact_mod_cast hL.ne')

theorem lt_corner_add (hL : 0 < L) (x : Fin 4 → ℤ) (i : Fin 4) : x i < corner L x i + L :=
  Int.lt_mul_ediv_self_add (by exact_mod_cast hL)

theorem corner_of_dvd {i : Fin 4} (h : (L : ℤ) ∣ x i) : corner L x i = x i :=
  Int.mul_ediv_cancel' h

/-- Two multiples of `L` that are not equal are at least `L` apart. -/
theorem add_le_of_dvd {u v : ℤ} (hu : (L : ℤ) ∣ u) (hv : (L : ℤ) ∣ v) (h : u < v) : u + L ≤ v := by
  have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub hv hu)
  omega

theorem corner_eq (hL : 0 < L) {i : Fin 4} {c : ℤ} (hc : (L : ℤ) ∣ c) (h1 : c ≤ x i)
    (h2 : x i < c + L) : corner L x i = c := by
  have h3 := corner_le hL x i
  have h4 := lt_corner_add hL x i
  rcases lt_trichotomy (corner L x i) c with h | h | h
  · have := add_le_of_dvd (corner_dvd L x i) hc h
    omega
  · exact h
  · have := add_le_of_dvd hc (corner_dvd L x i) h
    omega

/-- The smallest face holds the link. -/
theorem linkIn_smallest (hL : 0 < L) (x : Fin 4 → ℤ) (μ : Fin 4) :
    LinkIn (corner L x) L (freeAxes L x μ) x μ := by
  refine ⟨mem_freeAxes.mpr (Or.inl rfl), ⟨fun i _ ↦ ⟨corner_le hL x i, (lt_corner_add hL x i).le⟩,
    fun i hi ↦ ?_⟩, lt_corner_add hL x μ⟩
  have h := mt mem_freeAxes.mpr hi
  push Not at h
  exact (corner_of_dvd h.2).symm

/-- A face of the grid that holds the link holds the smallest one. -/
theorem corner_of_linkIn (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i) (h : LinkIn z L S x μ) :
    freeAxes L x μ ⊆ S ∧ ∀ i ∈ freeAxes L x μ, corner L x i = z i := by
  have h1 : ∀ i ∈ freeAxes L x μ, i ∈ S := by
    intro i hi
    rcases mem_freeAxes.mp hi with rfl | hd
    · exact h.axis
    · by_contra hiS
      exact hd (by rw [h.site.2 i hiS]; exact hz i)
  refine ⟨h1, fun i hi ↦ ?_⟩
  have h2 := h.site.1 i (h1 i hi)
  refine corner_eq hL (hz i) h2.1 ?_
  rcases mem_freeAxes.mp hi with rfl | hd
  · exact h.room
  · refine lt_of_le_of_ne h2.2 fun h' ↦ hd ?_
    rw [h']
    exact dvd_add (hz i) dvd_rfl

theorem dvd_of_onWall (hz : ∀ i, (L : ℤ) ∣ z i) {i : Fin 4} (h : OnWall z L x i) :
    (L : ℤ) ∣ x i := by
  rcases h with h | h
  · rw [h]
    exact hz i
  · rw [h]
    exact dvd_add (hz i) dvd_rfl

/-- A link of a face of the grid that is not on its boundary has this face as its smallest one. -/
theorem smallest_of_interior (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i) (h : LinkIn z L S x μ)
    (hw : ¬∃ i ∈ S, i ≠ μ ∧ OnWall z L x i) : corner L x = z ∧ freeAxes L x μ = S := by
  obtain ⟨h1, h2⟩ := corner_of_linkIn hL hz h
  have h3 : freeAxes L x μ = S := by
    refine Finset.Subset.antisymm h1 fun i hi ↦ ?_
    by_contra hf
    have h4 := mt mem_freeAxes.mpr hf
    push Not at h4
    have h5 := h.site.1 i hi
    refine hw ⟨i, hi, h4.1, ?_⟩
    rcases eq_or_lt_of_le h5.1 with h6 | h6
    · exact Or.inl h6.symm
    · have := add_le_of_dvd (hz i) h4.2 h6
      exact Or.inr (by omega)
  refine ⟨?_, h3⟩
  funext i
  by_cases hi : i ∈ S
  · exact h2 i (h3 ▸ hi)
  · have hf : i ∉ freeAxes L x μ := h3.symm ▸ hi
    have h4 := mt mem_freeAxes.mpr hf
    push Not at h4
    rw [corner_of_dvd h4.2, h.site.2 i hi]

/-- **(1) `Active`.** The face `(z, S)` lies in the box with the corner `a` and the side `M`, and
not in the boundary of the box. -/
def Active (a : Fin 4 → ℤ) (M L : ℕ) (z : Fin 4 → ℤ) (S : Finset (Fin 4)) : Prop :=
  ∀ i, (i ∈ S → a i ≤ z i ∧ z i + L ≤ a i + M) ∧ (i ∉ S → a i < z i ∧ z i < a i + M)

/-- If the smallest face of a link is active, every face of the grid that holds the link is. -/
theorem active_of_smallest (hL : 0 < L) (ha : ∀ i, (L : ℤ) ∣ a i) (hM : L ∣ M)
    (hz : ∀ i, (L : ℤ) ∣ z i) (h : LinkIn z L S x μ)
    (hact : Active a M L (corner L x) (freeAxes L x μ)) : Active a M L z S := by
  obtain ⟨h1, h2⟩ := corner_of_linkIn hL hz h
  have haM : ∀ i, (L : ℤ) ∣ a i + M := fun i ↦ dvd_add (ha i) (by exact_mod_cast hM)
  intro i
  have h3 : i ∉ freeAxes L x μ → (L : ℤ) ∣ x i ∧ a i < x i ∧ x i < a i + M := by
    intro hf
    have h4 := mt mem_freeAxes.mpr hf
    push Not at h4
    have h5 := (hact i).2 hf
    rw [corner_of_dvd h4.2] at h5
    exact ⟨h4.2, h5⟩
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_cases hf : i ∈ freeAxes L x μ
    · have h4 := (hact i).1 hf
      rwa [h2 i hf] at h4
    · obtain ⟨h4, h5, h6⟩ := h3 hf
      have h7 := h.site.1 i hi
      rcases eq_or_lt_of_le h7.1 with h8 | h8
      · have := add_le_of_dvd h4 (haM i) h6
        omega
      · have h9 := add_le_of_dvd (hz i) h4 h8
        have := add_le_of_dvd (ha i) h4 h5
        omega
  · have hf : i ∉ freeAxes L x μ := fun h' ↦ hi (h1 h')
    have h4 := h3 hf
    rw [h.site.2 i hi] at h4
    exact h4.2

/-- The smallest face of a link is active when the link lies in the box and not in its boundary. -/
theorem active_smallest_iff (hL : 0 < L) (ha : ∀ i, (L : ℤ) ∣ a i) (hM : L ∣ M) :
    Active a M L (corner L x) (freeAxes L x μ) ↔ Active a M 1 x {μ} := by
  have haM : ∀ i, (L : ℤ) ∣ a i + M := fun i ↦ dvd_add (ha i) (by exact_mod_cast hM)
  constructor
  · intro h i
    have h1 := corner_le hL x i
    have h2 := lt_corner_add hL x i
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rw [Finset.mem_singleton] at hi
      have h3 := (h i).1 (mem_freeAxes.mpr (Or.inl hi))
      push_cast
      omega
    · rw [Finset.mem_singleton] at hi
      by_cases hd : (L : ℤ) ∣ x i
      · have h3 := (h i).2 fun h' ↦ (mem_freeAxes.mp h').elim hi fun h'' ↦ h'' hd
        rwa [corner_of_dvd hd] at h3
      · have h3 := (h i).1 (mem_freeAxes.mpr (Or.inr hd))
        have h4 : corner L x i ≠ x i := fun h' ↦ hd (h' ▸ corner_dvd L x i)
        omega
  · intro h i
    have h1 := corner_le hL x i
    have h2 := lt_corner_add hL x i
    have h3 : a i ≤ x i ∧ x i < a i + M := by
      by_cases hi : i = μ
      · have h4 := (h i).1 (Finset.mem_singleton.mpr hi)
        push_cast at h4
        omega
      · have h4 := (h i).2 (mt Finset.mem_singleton.mp hi)
        omega
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hf ↦ ?_⟩
    · by_contra hc
      have := add_le_of_dvd (corner_dvd L x i) (ha i) (not_le.mp hc)
      omega
    · exact add_le_of_dvd (corner_dvd L x i) (haM i) (by omega)
    · have h4 := mt mem_freeAxes.mpr hf
      push Not at h4
      rw [corner_of_dvd h4.2]
      exact (h i).2 (mt Finset.mem_singleton.mp h4.1)

/-! ### 2. The faces of a box of cells are filled, one dimension after the other -/

/-- A field of quaternions on the links of the lattice of four axes. -/
abbrev Field4 : Type := (Fin 4 → ℤ) → Fin 4 → ℍ

open scoped Classical in
/-- **(2) `refill`.** The field after the active faces of `n` axes have been filled: on a link whose
smallest face is one of them it is the field of the filling `F` of this face, on all other links it
stays. -/
def refill (F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4) (L : ℕ) (a : Fin 4 → ℤ) (M n : ℕ)
    (b : Field4) : Field4 := fun x μ ↦
  if (freeAxes L x μ).card = n ∧ Active a M L (corner L x) (freeAxes L x μ) then
    F b (corner L x) (freeAxes L x μ) x μ else b x μ

/-- **(2) `Fills`.** `F` is a filling of the faces of the side `L` with the constants `C`. -/
structure Fills (C : ℝ → ℝ) (L : ℕ) (F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4) :
    Prop where
  unit : ∀ b z S, UnitField b → 2 ≤ S.card → UnitField (F b z S)
  rim : ∀ b z S, UnitField b → 2 ≤ S.card → ∀ x μ, RimLink z L S x μ → F b z S x μ = b x μ
  size : ∀ b z S, UnitField b → 2 ≤ S.card → ∀ η, 0 ≤ η → FillData b z L S η →
    ∀ x μ ν, PlaqIn z L S x μ ν → defect (F b z S) x μ ν ≤ C η * (η / L ^ 2)

variable {C : ℝ → ℝ} {F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4} {b : Field4} {n : ℕ}

theorem unit_refill (hF : Fills C L F) (hn : 2 ≤ n) (hb : UnitField b) :
    UnitField (refill F L a M n b) := by
  intro x μ
  rw [refill]
  split_ifs with h
  · exact hF.unit b _ _ hb (h.1.symm ▸ hn) x μ
  · exact hb x μ

theorem refill_of_card_ne (h : (freeAxes L x μ).card ≠ n) : refill F L a M n b x μ = b x μ := by
  rw [refill]
  exact ite_eq_right fun h' ↦ h h'.1

theorem refill_of_not_active (h : ¬Active a M L (corner L x) (freeAxes L x μ)) :
    refill F L a M n b x μ = b x μ := by
  rw [refill]
  exact ite_eq_right fun h' ↦ h h'.2

/-- On the whole of an active face of `n` axes the field is the filling of this face. -/
theorem refill_face (hF : Fills C L F) (hb : UnitField b) (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i)
    (hn : 2 ≤ n) (hS : S.card = n) (hact : Active a M L z S) (h : LinkIn z L S x μ) :
    refill F L a M n b x μ = F b z S x μ := by
  by_cases hw : ∃ i ∈ S, i ≠ μ ∧ OnWall z L x i
  · rw [hF.rim b z S hb (hS.symm ▸ hn) x μ ⟨h, hw⟩]
    obtain ⟨i, hi, hiμ, hwi⟩ := hw
    refine refill_of_card_ne (ne_of_lt ?_)
    rw [← hS]
    refine Finset.card_lt_card ⟨(corner_of_linkIn hL hz h).1, fun h' ↦ ?_⟩
    rcases mem_freeAxes.mp (h' hi) with h1 | h1
    · exact hiμ h1
    · exact h1 (dvd_of_onWall hz hwi)
  · obtain ⟨h1, h2⟩ := smallest_of_interior hL hz h hw
    rw [refill, h1, h2]
    exact ite_eq_left ⟨hS, hact⟩

/-- On a face of the grid that is not active the field stays. -/
theorem refill_eq_of_not_active (hL : 0 < L) (ha : ∀ i, (L : ℤ) ∣ a i) (hM : L ∣ M)
    (hz : ∀ i, (L : ℤ) ∣ z i) (hact : ¬Active a M L z S) (h : LinkIn z L S x μ) :
    refill F L a M n b x μ = b x μ :=
  refill_of_not_active fun h' ↦ hact (active_of_smallest hL ha hM hz h h')

theorem defect_congr {b b' : Field4} (h : PlaqIn z L S x μ ν)
    (hbb : ∀ x μ, LinkIn z L S x μ → b x μ = b' x μ) : defect b x μ ν = defect b' x μ ν := by
  obtain ⟨h1, h2, h3, h4⟩ := h.links
  rw [defect, defect, hbb _ _ h1, hbb _ _ h2, hbb _ _ h3, hbb _ _ h4]

/-- **(2) `FaceOf`.** `(z', S')` is a face of the cell at `z`. -/
def FaceOf (z : Fin 4 → ℤ) (L : ℕ) (z' : Fin 4 → ℤ) (S' : Finset (Fin 4)) : Prop :=
  ∀ i, (i ∈ S' → z' i = z i) ∧ (i ∉ S' → z' i = z i ∨ z' i = z i + L)

variable {z' : Fin 4 → ℤ} {S' : Finset (Fin 4)}

theorem FaceOf.dvd (h : FaceOf z L z' S') (hz : ∀ i, (L : ℤ) ∣ z i) (i : Fin 4) :
    (L : ℤ) ∣ z' i := by
  by_cases hi : i ∈ S'
  · rw [(h i).1 hi]
    exact hz i
  · rcases (h i).2 hi with h' | h' <;> rw [h']
    · exact hz i
    · exact dvd_add (hz i) dvd_rfl

/-- A plaquette of a face is a plaquette of the cell. -/
theorem FaceOf.plaq (h : FaceOf z L z' S') (hp : PlaqIn z' L S' x μ ν) :
    PlaqIn z L Finset.univ x μ ν := by
  refine ⟨Finset.mem_univ _, Finset.mem_univ _, hp.ne, ⟨fun i _ ↦ ?_, fun i hi ↦
    absurd (Finset.mem_univ i) hi⟩, ?_, ?_⟩
  · by_cases hi : i ∈ S'
    · have h1 := hp.site.1 i hi
      rwa [(h i).1 hi] at h1
    · rw [hp.site.2 i hi]
      rcases (h i).2 hi with h' | h' <;> omega
  · have h1 := hp.room_left
    rwa [(h μ).1 hp.left] at h1
  · have h1 := hp.room_right
    rwa [(h ν).1 hp.right] at h1

/-- A plaquette of a face that is not active lies in the boundary of the box. -/
theorem FaceOf.rim (h : FaceOf z L z' S') (hzR : ∀ i, a i ≤ z i ∧ z i + L ≤ a i + M)
    (hact : ¬Active a M L z' S') (hp : PlaqIn z' L S' x μ ν) : RimPlaq a M Finset.univ x μ ν := by
  have hq := h.plaq hp
  have h1 : ∃ i, i ∉ S' ∧ (z' i = a i ∨ z' i = a i + M) := by
    by_contra hc
    push Not at hc
    refine hact fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rw [(h i).1 hi]
      exact hzR i
    · have h2 := hc i hi
      have h3 := hzR i
      rcases (h i).2 hi with h' | h' <;> omega
  obtain ⟨i, hi, hw⟩ := h1
  refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hp.ne, ⟨fun j _ ↦ ?_, fun j hj ↦
    absurd (Finset.mem_univ j) hj⟩, ?_, ?_⟩, i, Finset.mem_univ i,
      (ne_of_mem_of_not_mem hp.left hi).symm, (ne_of_mem_of_not_mem hp.right hi).symm, ?_⟩
  · have h2 := hq.site.1 j (Finset.mem_univ j)
    have h3 := hzR j
    omega
  · have h2 := hq.room_left
    have h3 := hzR μ
    omega
  · have h2 := hq.room_right
    have h3 := hzR ν
    omega
  · rw [OnWall, hp.site.2 i hi]
    exact hw

/-- A plaquette of a face that lies on a wall of the face across `i` lies in a face with one axis
less. -/
theorem FaceOf.wall (h : FaceOf z L z' S') (hp : RimPlaq z' L S' x μ ν) :
    ∃ i ∈ S', FaceOf z L (Function.update z' i (x i)) (S'.erase i) ∧
      PlaqIn (Function.update z' i (x i)) L (S'.erase i) x μ ν := by
  obtain ⟨hq, i, hi, hiμ, hiν, hw⟩ := hp
  refine ⟨i, hi, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩, ?_⟩
  · rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact (h j).1 (Finset.mem_of_mem_erase hj)
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      rwa [OnWall, (h j).1 hi] at hw
    · rw [Function.update_of_ne hji]
      exact (h j).2 fun h' ↦ hj (Finset.mem_erase.mpr ⟨hji, h'⟩)
  · refine ⟨Finset.mem_erase.mpr ⟨hiμ.symm, hq.left⟩, Finset.mem_erase.mpr ⟨hiν.symm, hq.right⟩,
      hq.ne, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_, ?_⟩
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact hq.site.1 j (Finset.mem_of_mem_erase hj)
    · by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact hq.site.2 j fun h' ↦ hj (Finset.mem_erase.mpr ⟨hji, h'⟩)
    · rw [Function.update_of_ne hiμ.symm]
      exact hq.room_left
    · rw [Function.update_of_ne hiν.symm]
      exact hq.room_right

/-- **(2) `square`.** The product of a field round the square of the side `L` at `z` in the plane of
`i` and `k`, against the unit. -/
def square (b : Field4) (L : ℕ) (z : Fin 4 → ℤ) (i k : Fin 4) : ℝ :=
  ‖run b z k L * run b (up z k L) i L - run b z i L * run b (up z i L) k L‖

/-- **(2) `RefillsWith`.** The function `c` serves for one step of the mesh: every field has, for
every box that is a union of cells of the side `L`, another field that differs from it inside the
box alone and has the same values on the edges of the cells, and whose plaquettes in a cell of the
box are within `c D₀ · D / L²` of the unit for every `D ≤ D₀` that bounds the products of the first
field round the squares of the side `L` on the faces of this cell inside the box and `L²` times its
plaquettes on the part of the boundary of the box that belongs to the cell. -/
def RefillsWith (c : ℝ → ℝ) : Prop := (∀ D, 1 ≤ c D) ∧
    ∀ (b : Field4) (L : ℕ) (a : Fin 4 → ℤ) (M : ℕ), UnitField b → 0 < L → (∀ i, (L : ℤ) ∣ a i) →
      L ∣ M → ∃ W : Field4, UnitField W ∧ (∀ x μ, ¬Active a M 1 x {μ} → W x μ = b x μ) ∧
        (∀ x μ, (∀ i, i ≠ μ → (L : ℤ) ∣ x i) → W x μ = b x μ) ∧
        ∀ (D₀ D : ℝ) (z : Fin 4 → ℤ), 0 ≤ D → D ≤ D₀ → (∀ i, (L : ℤ) ∣ z i) →
          (∀ i, a i ≤ z i ∧ z i + L ≤ a i + M) →
          (∀ z' i k, i ≠ k → FaceOf z L z' {i, k} →
            (∀ j, j ≠ i → j ≠ k → a j < z' j ∧ z' j < a j + M) → square b L z' i k ≤ D) →
          (∀ x μ ν, PlaqIn z L Finset.univ x μ ν → RimPlaq a M Finset.univ x μ ν →
            defect b x μ ν ≤ D / L ^ 2) →
          ∀ x μ ν, PlaqIn z L Finset.univ x μ ν → defect W x μ ν ≤ c D₀ * (D / L ^ 2)

/-- **(2) `exists_refill`.** ONE STEP OF THE MESH, with a function `c` that sees neither the field
nor the side nor the box. -/
theorem exists_refill : ∃ c : ℝ → ℝ, RefillsWith c := by
  obtain ⟨C, hC0, hCm, hfill⟩ := exists_filling_all (ι := Fin 4)
  choose! f hf1 hf2 hf3 using hfill
  have hcard4 : ∀ S : Finset (Fin 4), S.card ≤ 4 := fun S ↦
    (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
  set k₂ : ℝ → ℝ := fun D ↦ max 1 (C D) with hk₂
  set E₂ : ℝ → ℝ := fun D ↦ k₂ D * D with hE₂
  set k₃ : ℝ → ℝ := fun D ↦ max 1 (C (E₂ D)) with hk₃
  set E₃ : ℝ → ℝ := fun D ↦ k₃ D * E₂ D with hE₃
  have hk₂1 : ∀ D, 1 ≤ k₂ D := fun D ↦ le_max_left _ _
  have hk₃1 : ∀ D, 1 ≤ k₃ D := fun D ↦ le_max_left _ _
  refine ⟨fun D ↦ max 1 (C (E₃ D)) * (k₃ D * k₂ D), fun D ↦ ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (one_le_mul_of_one_le_of_one_le (hk₃1 D) (hk₂1 D))
  intro b L a M hb hL ha hM
  have hF : Fills C L fun b z S ↦ f b z L S :=
    ⟨fun b z S hb hS ↦ hf1 b z L S hb hL hS (hcard4 S),
      fun b z S hb hS ↦ hf2 b z L S hb hL hS (hcard4 S),
      fun b z S hb hS ↦ hf3 b z L S hb hL hS (hcard4 S)⟩
  set F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4 := fun b z S ↦ f b z L S with hFd
  set W₂ := refill F L a M 2 b with hW₂
  set W₃ := refill F L a M 3 W₂ with hW₃
  have hu₂ : UnitField W₂ := unit_refill hF le_rfl hb
  have hu₃ : UnitField W₃ := unit_refill hF (by norm_num) hu₂
  refine ⟨refill F L a M 4 W₃, unit_refill hF (by norm_num) hu₃, fun x μ h ↦ ?_, fun x μ h ↦ ?_, ?_⟩
  · have h1 : ¬Active a M L (corner L x) (freeAxes L x μ) := fun h' ↦
      h ((active_smallest_iff hL ha hM).mp h')
    rw [refill_of_not_active h1, hW₃, refill_of_not_active h1, hW₂, refill_of_not_active h1]
  · have h1 : freeAxes L x μ = {μ} := by
      ext i
      rw [mem_freeAxes, Finset.mem_singleton]
      refine ⟨fun h' ↦ ?_, Or.inl⟩
      by_contra hi
      exact (h'.resolve_left hi) (h i hi)
    have h2 : ∀ n, 2 ≤ n → (freeAxes L x μ).card ≠ n := fun n hn ↦ by
      rw [h1, Finset.card_singleton]
      omega
    rw [refill_of_card_ne (h2 4 (by norm_num)), hW₃, refill_of_card_ne (h2 3 (by norm_num)), hW₂,
      refill_of_card_ne (h2 2 le_rfl)]
  intro D₀ D z hD hDD hz hzR hsq hrim
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hD₀ : 0 ≤ D₀ := hD.trans hDD
  have hDL : 0 ≤ D / (L : ℝ) ^ 2 := by positivity
  have hk₂0 : 0 ≤ k₂ D₀ := zero_le_one.trans (hk₂1 D₀)
  have hk₃0 : 0 ≤ k₃ D₀ := zero_le_one.trans (hk₃1 D₀)
  -- the faces of two axes
  have claim2 : ∀ z' S', S'.card = 2 → FaceOf z L z' S' → ∀ x μ ν, PlaqIn z' L S' x μ ν →
      defect W₂ x μ ν ≤ k₂ D₀ * D / L ^ 2 := by
    intro z' S' hS' hf x μ ν hp
    have hz' := hf.dvd hz
    have hone : D / (L : ℝ) ^ 2 ≤ k₂ D₀ * D / L ^ 2 := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left hDL (hk₂1 D₀)
    by_cases hact : Active a M L z' S'
    · rw [defect_congr hp fun x μ h ↦ refill_face hF hb hL hz' le_rfl hS' hact h]
      have h1 : FillData b z' L S' D := by
        refine ⟨fun x μ ν ⟨hq, i, hi, hiμ, hiν, _⟩ ↦ ?_, fun _ i hi k hk hik ↦ ?_⟩
        · exfalso
          have h2 : ({μ, ν, i} : Finset (Fin 4)) ⊆ S' := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl
            · exact hq.left
            · exact hq.right
            · exact hi
          have h3 := Finset.card_le_card h2
          rw [hS', Finset.card_eq_three.mpr ⟨μ, ν, i, hq.ne, hiμ.symm, hiν.symm, rfl⟩] at h3
          omega
        · have h2 : ({i, k} : Finset (Fin 4)) = S' := by
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS', Finset.card_pair hik])
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact hi
            · exact hk
          refine hsq z' i k hik (h2.symm ▸ hf) fun j hji hjk ↦ (hact j).2 ?_
          rw [← h2]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hji, hjk⟩
      refine (hF.size b z' S' hb hS'.ge D hD h1 x μ ν hp).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ((hCm hDD).trans (le_max_right _ _)) hDL
    · rw [defect_congr hp fun x μ h ↦ refill_eq_of_not_active hL ha hM hz' hact h]
      exact (hrim x μ ν (hf.plaq hp) (hf.rim hzR hact hp)).trans hone
  -- the faces of three axes
  have hD2 : 0 ≤ k₂ D₀ * D := by positivity
  have hD2E : k₂ D₀ * D ≤ E₂ D₀ := mul_le_mul_of_nonneg_left hDD hk₂0
  have claim3 : ∀ z' S', S'.card = 3 → FaceOf z L z' S' → ∀ x μ ν, PlaqIn z' L S' x μ ν →
      defect W₃ x μ ν ≤ k₃ D₀ * (k₂ D₀ * D) / L ^ 2 := by
    intro z' S' hS' hf x μ ν hp
    have hz' := hf.dvd hz
    have hD2L : 0 ≤ k₂ D₀ * D / (L : ℝ) ^ 2 := by positivity
    by_cases hact : Active a M L z' S'
    · rw [defect_congr hp fun x μ h ↦ refill_face hF hu₂ hL hz' (by norm_num) hS' hact h]
      have h1 : FillData W₂ z' L S' (k₂ D₀ * D) := by
        refine ⟨fun x μ ν h ↦ ?_, fun h ↦ absurd (hS'.symm.trans h) (by norm_num)⟩
        obtain ⟨i, hi, h2, h3⟩ := hf.wall h
        exact claim2 _ _ (by rw [Finset.card_erase_of_mem hi, hS']) h2 x μ ν h3
      refine (hF.size W₂ z' S' hu₂ (by omega) _ hD2 h1 x μ ν hp).trans ?_
      rw [mul_div_assoc (k₃ D₀)]
      exact mul_le_mul_of_nonneg_right ((hCm hD2E).trans (le_max_right _ _)) hD2L
    · rw [defect_congr hp fun x μ h ↦ (refill_eq_of_not_active hL ha hM hz' hact h).trans
        (refill_eq_of_not_active hL ha hM hz' hact h)]
      refine (hrim x μ ν (hf.plaq hp) (hf.rim hzR hact hp)).trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc D ≤ k₂ D₀ * D := le_mul_of_one_le_left hD (hk₂1 D₀)
        _ ≤ k₃ D₀ * (k₂ D₀ * D) := le_mul_of_one_le_left hD2 (hk₃1 D₀)
  -- the cell
  intro x μ ν hp
  have hD3 : 0 ≤ k₃ D₀ * (k₂ D₀ * D) := by positivity
  have hD3E : k₃ D₀ * (k₂ D₀ * D) ≤ E₃ D₀ := mul_le_mul_of_nonneg_left hD2E hk₃0
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by rw [Finset.card_univ, Fintype.card_fin]
  have hact : Active a M L z Finset.univ := fun i ↦
    ⟨fun _ ↦ hzR i, fun hi ↦ absurd (Finset.mem_univ i) hi⟩
  have hself : FaceOf z L z Finset.univ := fun i ↦
    ⟨fun _ ↦ rfl, fun hi ↦ absurd (Finset.mem_univ i) hi⟩
  rw [defect_congr hp fun x μ h ↦ refill_face hF hu₃ hL hz (by norm_num) hcard hact h]
  have h1 : FillData W₃ z L Finset.univ (k₃ D₀ * (k₂ D₀ * D)) := by
    refine ⟨fun x μ ν h ↦ ?_, fun h ↦ absurd (hcard.symm.trans h) (by norm_num)⟩
    obtain ⟨i, hi, h2, h3⟩ := hself.wall h
    exact claim3 _ _ (by rw [Finset.card_erase_of_mem hi, hcard]) h2 x μ ν h3
  refine (hF.size W₃ z Finset.univ hu₃ (by omega) _ hD3 h1 x μ ν hp).trans ?_
  have hD3L : 0 ≤ k₃ D₀ * (k₂ D₀ * D) / (L : ℝ) ^ 2 := by positivity
  calc C (k₃ D₀ * (k₂ D₀ * D)) * (k₃ D₀ * (k₂ D₀ * D) / (L : ℝ) ^ 2)
      ≤ max 1 (C (E₃ D₀)) * (k₃ D₀ * (k₂ D₀ * D) / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right ((hCm hD3E).trans (le_max_right _ _)) hD3L
    _ = max 1 (C (E₃ D₀)) * (k₃ D₀ * k₂ D₀) * (D / (L : ℝ) ^ 2) := by ring

/-! ### 3. The product round a square against the plaquettes on it -/

theorem up_comm (y : Fin 4 → ℤ) (i k : Fin 4) (m n : ℕ) : up (up y i m) k n = up (up y k n) i m :=
  add_right_comm _ _ _

theorem up_apply (y : Fin 4 → ℤ) (k i : Fin 4) (n : ℕ) :
    up y k n i = y i + if i = k then (n : ℤ) else 0 := by
  by_cases h : i = k
  · subst h
    rw [up_self, ite_eq_left rfl]
  · rw [up_ne _ _ h, ite_eq_right h, add_zero]

/-- A link carried along `n` links differs from the link at the start by the sum of the plaquettes
that it sweeps. -/
theorem norm_ladder_le_sum (hb : UnitField b) (y : Fin 4 → ℤ) (k μ : Fin 4) (n : ℕ) :
    ‖run b y k n * b (up y k n) μ - b y μ * run b (next y μ) k n‖ ≤
      ∑ s ∈ Finset.range n, defect b (up y k s) k μ := by
  induction n with
  | zero => simp [run_zero, up_zero]
  | succ n ih =>
    have e : run b y k (n + 1) * b (up y k (n + 1)) μ - b y μ * run b (next y μ) k (n + 1) =
        run b y k n * (b (up y k n) k * b (next (up y k n) k) μ -
          b (up y k n) μ * b (next (up y k n) μ) k) +
        (run b y k n * b (up y k n) μ - b y μ * run b (next y μ) k n) *
          b (next (up y k n) μ) k := by
      rw [run_succ, run_succ, next_up_self, next_up]
      noncomm_ring
    rw [e, Finset.sum_range_succ, add_comm (∑ s ∈ Finset.range n, _)]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, norm_run hb, one_mul, defect]
    · rw [norm_mul, hb, mul_one]
      exact ih

/-- The product round a rectangle differs from the unit by at most the sum of its plaquettes. -/
theorem norm_rect_le_sum (hb : UnitField b) (y : Fin 4 → ℤ) (i k : Fin 4) (n m : ℕ) :
    ‖run b y k n * run b (up y k n) i m - run b y i m * run b (up y i m) k n‖ ≤
      ∑ t ∈ Finset.range m, ∑ s ∈ Finset.range n, defect b (up (up y i t) k s) k i := by
  induction m with
  | zero => simp [run_zero, up_zero]
  | succ m ih =>
    have h1 := norm_ladder_le_sum hb (up y i m) k i n
    rw [next_up_self] at h1
    have e : run b y k n * run b (up y k n) i (m + 1) -
        run b y i (m + 1) * run b (up y i (m + 1)) k n =
        (run b y k n * run b (up y k n) i m - run b y i m * run b (up y i m) k n) *
          b (up (up y i m) k n) i +
        run b y i m * (run b (up y i m) k n * b (up (up y i m) k n) i -
          b (up y i m) i * run b (up y i (m + 1)) k n) := by
      rw [run_succ, run_succ, up_comm y k i n m]
      noncomm_ring
    rw [e, Finset.sum_range_succ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hb, mul_one]
      exact ih
    · rw [norm_mul, norm_run hb, one_mul]
      exact h1

/-- Fields that agree on the lines of a grid have the same products along them. -/
theorem run_congr {b b' : Field4} {k : Fin 4}
    (h : ∀ x μ, (∀ i, i ≠ μ → (L : ℤ) ∣ x i) → b x μ = b' x μ)
    (hz : ∀ i, i ≠ k → (L : ℤ) ∣ z i) (n : ℕ) : run b z k n = run b' z k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ih, h (up z k n) k fun i hi ↦ by rw [up_ne _ _ hi]; exact hz i hi]

theorem square_congr {b b' : Field4} (h : ∀ x μ, (∀ i, i ≠ μ → (L : ℤ) ∣ x i) → b x μ = b' x μ)
    (hz : ∀ i, (L : ℤ) ∣ z i) (i k : Fin 4) : square b L z i k = square b' L z i k := by
  have h1 : ∀ i j, (L : ℤ) ∣ up z i L j := by
    intro i j
    rw [up_apply]
    refine dvd_add (hz j) ?_
    split_ifs
    · exact dvd_rfl
    · exact dvd_zero _
  rw [square, square, run_congr h (fun j _ ↦ hz j), run_congr h (fun j _ ↦ hz j),
    run_congr h (fun j _ ↦ h1 k j), run_congr h (fun j _ ↦ h1 i j)]

/-- **(3) `OnGrid`.** The plane of `a` and `b` through `y` is one of the grid of the side `g`. -/
def OnGrid (g : ℕ) (y : Fin 4 → ℤ) (a b : Fin 4) : Prop := ∀ i, i ≠ a → i ≠ b → (g : ℤ) ∣ y i

/-- The sites within the distance `R` of `x`. -/
def sitesNear (x : Fin 4 → ℤ) (R : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (x i - R) (x i + R)

theorem mem_sitesNear {R : ℕ} {y : Fin 4 → ℤ} :
    y ∈ sitesNear x R ↔ ∀ i, x i - R ≤ y i ∧ y i ≤ x i + R := by
  rw [sitesNear, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Icc

open scoped Classical in
/-- **(3) `near`.** The sum of the squares of the plaquettes within the distance `R` of `x` on the
planes of the grid of the side `g`. -/
def near (g R : ℕ) (U : Field4) (x : Fin 4 → ℤ) : ℝ :=
  ∑ y ∈ sitesNear x R, ∑ a, ∑ b, if OnGrid g y a b then defect U y a b ^ 2 else 0

/-- **(3) `dev`.** The size of the field on the squares of the side `L` near `x`: the root of the
smaller of four and `L²` times the sum of the squares of the plaquettes near `x`. -/
def dev (L g : ℕ) (U : Field4) (x : Fin 4 → ℤ) : ℝ :=
  √(min 4 ((L : ℝ) ^ 2 * near g (2 * L) U x))

variable {U W : Field4} {g R : ℕ}

theorem near_term_nonneg (g : ℕ) (U : Field4) (y : Fin 4 → ℤ) (a b : Fin 4) :
    0 ≤ (open scoped Classical in if OnGrid g y a b then defect U y a b ^ 2 else 0) := by
  classical
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem near_nonneg (g R : ℕ) (U : Field4) (x : Fin 4 → ℤ) : 0 ≤ near g R U x :=
  Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    near_term_nonneg g U y a b

/-- More sites and a finer grid give a larger sum. -/
theorem near_mono {g' R' : ℕ} {x' : Fin 4 → ℤ} (hg : g' ∣ g)
    (h : sitesNear x R ⊆ sitesNear x' R') : near g R U x ≤ near g' R' U x' := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg h fun y _ _ ↦ Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ near_term_nonneg g U y a b).trans ?_
  refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  by_cases h1 : OnGrid g y a b
  · have hg' : (g' : ℤ) ∣ g := by exact_mod_cast hg
    have h2 : OnGrid g' y a b := fun i ha hb ↦ dvd_trans hg' (h1 i ha hb)
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    exact near_term_nonneg g' U y a b

theorem dev_nonneg (L g : ℕ) (U : Field4) (x : Fin 4 → ℤ) : 0 ≤ dev L g U x := Real.sqrt_nonneg _

theorem dev_le_two (L g : ℕ) (U : Field4) (x : Fin 4 → ℤ) : dev L g U x ≤ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, (min_le_left _ _).trans (by norm_num)⟩

theorem sq_dev (L g : ℕ) (U : Field4) (x : Fin 4 → ℤ) :
    dev L g U x ^ 2 = min 4 ((L : ℝ) ^ 2 * near g (2 * L) U x) := by
  refine Real.sq_sqrt (le_min (by norm_num) ?_)
  exact mul_nonneg (by positivity) (near_nonneg _ _ _ _)

/-- One plaquette is at most the size of the field near it. -/
theorem defect_le_dev (hU : UnitField U) (x : Fin 4 → ℤ) (μ ν : Fin 4) :
    defect U x μ ν ≤ dev 1 1 U x := by
  classical
  refine Real.le_sqrt_of_sq_le (le_min ?_ ?_)
  · have h1 := defect_nonneg U x μ ν
    have h2 := defect_le_two hU x μ ν
    nlinarith
  · have hx : x ∈ sitesNear x (2 * 1) := mem_sitesNear.mpr fun i ↦ by push_cast; omega
    have hgr : OnGrid 1 x μ ν := fun i _ _ ↦ by
      rw [Nat.cast_one]
      exact one_dvd _
    have h1 : defect U x μ ν ^ 2 ≤ near 1 (2 * 1) U x := by
      refine le_trans ?_ (Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ near_term_nonneg 1 U y a b) hx)
      refine le_trans ?_ (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        near_term_nonneg 1 U x a b) (Finset.mem_univ μ))
      refine le_trans ?_ (Finset.single_le_sum (fun b _ ↦ near_term_nonneg 1 U x μ b)
        (Finset.mem_univ ν))
      rw [ite_eq_left hgr]
    rw [Nat.cast_one, one_pow, one_mul]
    exact h1

/-- A sum over distinct places of a finite set is at most the sum over the set. -/
theorem sum_comp_le {α β : Type*} {s : Finset α} {t : Finset β} {φ : α → β}
    (h1 : ∀ a ∈ s, φ a ∈ t) (h2 : ∀ a ∈ s, ∀ a' ∈ s, φ a = φ a' → a = a') {F : β → ℝ}
    (h3 : ∀ y ∈ t, 0 ≤ F y) : ∑ a ∈ s, F (φ a) ≤ ∑ y ∈ t, F y := by
  classical
  rw [← Finset.sum_image (f := F) fun a ha a' ha' h ↦ h2 a ha a' ha' h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr h1) fun y hy _ ↦ h3 y hy

/-- **(3) `square_le_dev`.** The product of a field round a square of the side `L` with corners on
the grid of the side `L`, within the distance `L` of `x`, is at most the size of the field near
`x`. -/
theorem square_le_dev (hU : UnitField U) (hz : ∀ i, (L : ℤ) ∣ z i)
    (hx : ∀ i, x i - L ≤ z i ∧ z i ≤ x i + L) {i k : Fin 4} (hik : i ≠ k) :
    square U L z i k ≤ dev L L U x := by
  classical
  refine Real.le_sqrt_of_sq_le (le_min ?_ ?_)
  · have h1 : 0 ≤ square U L z i k := norm_nonneg _
    have h2 : square U L z i k ≤ 2 := norm_runs_sub_le_two hU _ _ _ _ _ _ _ _ _
    nlinarith
  set f : ℕ × ℕ → Fin 4 → ℤ := fun p ↦ up (up z i p.1) k p.2 with hf
  have h1 : square U L z i k ≤ ∑ p ∈ Finset.range L ×ˢ Finset.range L, defect U (f p) k i := by
    rw [Finset.sum_product]
    exact norm_rect_le_sum hU z i k L L
  have h2 : (∑ p ∈ Finset.range L ×ˢ Finset.range L, defect U (f p) k i) ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ p ∈ Finset.range L ×ˢ Finset.range L, defect U (f p) k i ^ 2 := by
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range L ×ˢ Finset.range L)
      (f := fun p ↦ defect U (f p) k i)
    rw [Finset.card_product, Finset.card_range] at h3
    push_cast at h3
    rwa [← sq] at h3
  have hfi : ∀ p, f p i = z i + p.1 := fun p ↦ by
    rw [hf]
    beta_reduce
    rw [up_ne _ _ hik, up_self]
  have hfk : ∀ p, f p k = z k + p.2 := fun p ↦ by
    rw [hf]
    beta_reduce
    rw [up_self, up_ne _ _ hik.symm]
  have hfj : ∀ p j, j ≠ i → j ≠ k → f p j = z j := fun p j h1 h2 ↦ by
    rw [hf]
    beta_reduce
    rw [up_ne _ _ h2, up_ne _ _ h1]
  have h4 : ∑ p ∈ Finset.range L ×ˢ Finset.range L, defect U (f p) k i ^ 2 ≤
      near L (2 * L) U x := by
    have h5 : ∀ p, defect U (f p) k i ^ 2 =
        if OnGrid L (f p) k i then defect U (f p) k i ^ 2 else 0 := fun p ↦ by
      refine (ite_eq_left fun j hj1 hj2 ↦ ?_).symm
      rw [hfj p j hj2 hj1]
      exact hz j
    rw [Finset.sum_congr rfl fun p _ ↦ h5 p]
    refine (sum_comp_le (t := sitesNear x (2 * L)) (φ := f)
      (F := fun y ↦ if OnGrid L y k i then defect U y k i ^ 2 else 0) (fun p hp ↦ ?_)
      (fun p _ q _ hpq ↦ ?_) fun y _ ↦ near_term_nonneg L U y k i).trans ?_
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine mem_sitesNear.mpr fun j ↦ ?_
      have h6 := hx j
      by_cases hji : j = i
      · subst hji
        rw [hfi]
        push_cast
        omega
      · by_cases hjk : j = k
        · subst hjk
          rw [hfk]
          push_cast
          omega
        · rw [hfj p j hji hjk]
          push_cast
          omega
    · have h6 := congrFun hpq i
      have h7 := congrFun hpq k
      rw [hfi, hfi] at h6
      rw [hfk, hfk] at h7
      exact Prod.ext (by omega) (by omega)
    · refine Finset.sum_le_sum fun y _ ↦ ?_
      refine le_trans ?_ (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        near_term_nonneg L U y a b) (Finset.mem_univ k))
      exact Finset.single_le_sum (f := fun b ↦ if OnGrid L y k b then defect U y k b ^ 2 else 0)
        (fun b _ ↦ near_term_nonneg L U y k b) (Finset.mem_univ i)
  calc square U L z i k ^ 2
      ≤ (∑ p ∈ Finset.range L ×ˢ Finset.range L, defect U (f p) k i) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (L : ℝ) ^ 2 * ∑ p ∈ Finset.range L ×ˢ Finset.range L, defect U (f p) k i ^ 2 := h2
    _ ≤ (L : ℝ) ^ 2 * near L (2 * L) U x := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### 4. The boxes of the mesh and its stages -/

/-- **(4) `lo`.** The lowest coordinate of the box number `j` of a mesh with `J` shells. -/
def lo (J j : ℕ) : ℤ := 2 * ((2 ^ j : ℕ) : ℤ) - 2 * ((2 ^ J : ℕ) : ℤ)

/-- **(4) `sd`.** The side of the box number `j`. -/
def sd (J j : ℕ) : ℕ := 12 * 2 ^ J - 4 * 2 ^ j

/-- The corner of the box number `j`. -/
def cor (J j : ℕ) : Fin 4 → ℤ := fun _ ↦ lo J j

/-- **(4) `InBox`.** The plaquette lies in the box number `j`. -/
def InBox (J j : ℕ) (x : Fin 4 → ℤ) (μ ν : Fin 4) : Prop :=
  PlaqIn (cor J j) (sd J j) Finset.univ x μ ν

variable {J j : ℕ}

theorem two_pow_le {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h

theorem lo_add_sd (h : j ≤ J) :
    lo J j + (sd J j : ℤ) = 10 * ((2 ^ J : ℕ) : ℤ) - 2 * ((2 ^ j : ℕ) : ℤ) := by
  have h1 := two_pow_le h
  have h2 : 4 * 2 ^ j ≤ 12 * 2 ^ J := by omega
  rw [lo, sd, Nat.cast_sub h2]
  push_cast
  ring

/-- The numbers of two boxes that follow each other. -/
theorem box_numbers {i : ℕ} (hi : i < J) : ∃ P T : ℕ, P = 2 ^ i ∧ T = 2 ^ J ∧ 1 ≤ P ∧ 2 * P ≤ T ∧
    lo J i = 2 * P - 2 * T ∧ lo J i + sd J i = 10 * T - 2 * P ∧
    lo J (i + 1) = 4 * P - 2 * T ∧ lo J (i + 1) + sd J (i + 1) = 10 * T - 4 * P := by
  have h1 : 2 * 2 ^ i ≤ 2 ^ J := by
    rw [← pow_succ']
    exact two_pow_le hi
  have h2 : ((2 ^ (i + 1) : ℕ) : ℤ) = 2 * ((2 ^ i : ℕ) : ℤ) := by
    rw [pow_succ']
    push_cast
    ring
  refine ⟨2 ^ i, 2 ^ J, rfl, rfl, Nat.one_le_two_pow, h1, rfl, lo_add_sd hi.le, ?_, ?_⟩
  · rw [lo, h2]
    ring
  · rw [lo_add_sd (Nat.succ_le_of_lt hi), h2]
    ring

theorem plaqIn_univ_iff : PlaqIn a M Finset.univ x μ ν ↔
    μ ≠ ν ∧ (∀ i, a i ≤ x i ∧ x i ≤ a i + M) ∧ x μ < a μ + M ∧ x ν < a ν + M := by
  constructor
  · exact fun h ↦ ⟨h.ne, fun i ↦ h.site.1 i (Finset.mem_univ i), h.room_left, h.room_right⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, h1, ⟨fun i _ ↦ h2 i, fun i hi ↦
      absurd (Finset.mem_univ i) hi⟩, h3, h4⟩

theorem inBox_iff : InBox J j x μ ν ↔ μ ≠ ν ∧ (∀ i, lo J j ≤ x i ∧ x i ≤ lo J j + sd J j) ∧
    x μ < lo J j + sd J j ∧ x ν < lo J j + sd J j := plaqIn_univ_iff

/-- A site of a box that is a union of cells lies in one of its cells, and below the upper walls of
this cell where it lies below those of the box. -/
theorem exists_cell_site (hL : 0 < L) (ha : ∀ i, (L : ℤ) ∣ a i) (hM : L ∣ M) (hM0 : 0 < M)
    (h2 : ∀ i, a i ≤ x i ∧ x i ≤ a i + M) : ∃ z : Fin 4 → ℤ, (∀ i, (L : ℤ) ∣ z i) ∧
      (∀ i, a i ≤ z i ∧ z i + L ≤ a i + M) ∧
      ∀ i, (z i ≤ x i ∧ x i ≤ z i + L) ∧ (x i < a i + M → x i < z i + L) := by
  have haM : ∀ i, (L : ℤ) ∣ a i + M := fun i ↦ dvd_add (ha i) (by exact_mod_cast hM)
  have hLM : L ≤ M := Nat.le_of_dvd hM0 hM
  have h5 : ∀ i, a i ≤ corner L x i := by
    intro i
    by_contra hc
    have h6 := add_le_of_dvd (corner_dvd L x i) (ha i) (not_le.mp hc)
    have h7 := lt_corner_add hL x i
    have h8 := (h2 i).1
    omega
  obtain ⟨z, hz⟩ : ∃ z : Fin 4 → ℤ, ∀ i, z i = min (corner L x i) (a i + M - L) :=
    ⟨fun i ↦ min (corner L x i) (a i + M - L), fun _ ↦ rfl⟩
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hz i]
    rcases min_choice (corner L x i) (a i + M - L) with h6 | h6 <;> rw [h6]
    · exact corner_dvd L x i
    · exact dvd_sub (haM i) dvd_rfl
  · have h6 := h5 i
    rw [hz i]
    omega
  · have h6 := corner_le hL x i
    have h7 := lt_corner_add hL x i
    have h8 := h2 i
    rw [hz i]
    omega

/-- A plaquette of a box that is a union of cells lies in one of its cells. -/
theorem exists_cell (hL : 0 < L) (ha : ∀ i, (L : ℤ) ∣ a i) (hM : L ∣ M)
    (h : PlaqIn a M Finset.univ x μ ν) : ∃ z : Fin 4 → ℤ, (∀ i, (L : ℤ) ∣ z i) ∧
      (∀ i, a i ≤ z i ∧ z i + L ≤ a i + M) ∧ PlaqIn z L Finset.univ x μ ν := by
  obtain ⟨h1, h2, h3, h4⟩ := plaqIn_univ_iff.mp h
  have hM0 : 0 < M := by
    have := (h2 μ).1
    omega
  obtain ⟨z, hz, hzR, h9⟩ := exists_cell_site hL ha hM hM0 h2
  exact ⟨z, hz, hzR, plaqIn_univ_iff.mpr ⟨h1, fun i ↦ (h9 i).1, (h9 μ).2 h3, (h9 ν).2 h4⟩⟩

theorem active_link {y : Fin 4 → ℤ} {κ : Fin 4} (h : Active a M 1 y {κ}) :
    (a κ ≤ y κ ∧ y κ + 1 ≤ a κ + M) ∧ ∀ i, i ≠ κ → a i < y i ∧ y i < a i + M := by
  refine ⟨?_, fun i hi ↦ (h i).2 (mt Finset.mem_singleton.mp hi)⟩
  have h1 := (h κ).1 (Finset.mem_singleton_self κ)
  rwa [Nat.cast_one] at h1

/-- If a link of a plaquette lies inside a box, the plaquette lies in the box. -/
theorem plaqIn_of_active (hne : μ ≠ ν)
    (h : Active a M 1 x {μ} ∨ Active a M 1 (next x μ) {ν}) : PlaqIn a M Finset.univ x μ ν := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := active_link h
    refine plaqIn_univ_iff.mpr ⟨hne, fun i ↦ ?_, by omega, (h2 ν hne.symm).2⟩
    by_cases hi : i = μ
    · subst hi
      omega
    · have := h2 i hi
      omega
  · obtain ⟨h1, h2⟩ := active_link h
    rw [next_ne _ hne.symm] at h1
    have h3 := h2 μ hne
    rw [next_self] at h3
    refine plaqIn_univ_iff.mpr ⟨hne, fun i ↦ ?_, by omega, by omega⟩
    by_cases hi : i = μ
    · subst hi
      omega
    · by_cases hi' : i = ν
      · subst hi'
        omega
      · have := h2 i hi'
        rw [next_ne _ hi] at this
        omega

/-- A field changed inside a box alone has the old plaquettes outside the box. -/
theorem defect_eq_of_not_in {b : Field4} (hW : ∀ x μ, ¬Active a M 1 x {μ} → W x μ = b x μ)
    (hne : μ ≠ ν) (h : ¬PlaqIn a M Finset.univ x μ ν) : defect W x μ ν = defect b x μ ν := by
  rw [defect, defect, hW x μ fun h' ↦ h (plaqIn_of_active hne (Or.inl h')),
    hW (next x μ) ν fun h' ↦ h (plaqIn_of_active hne (Or.inr h')),
    hW x ν fun h' ↦ h (plaqIn_of_active hne.symm (Or.inl h')).swap,
    hW (next x ν) μ fun h' ↦ h (plaqIn_of_active hne.symm (Or.inr h')).swap]

theorem active_mono {i : ℕ} (hij : i ≤ j) (hj : j ≤ J)
    (h : Active (cor J j) (sd J j) 1 x {μ}) : Active (cor J i) (sd J i) 1 x {μ} := by
  have h1 := two_pow_le hij
  have h2 := lo_add_sd hj
  have h3 := lo_add_sd (hij.trans hj)
  have h4 : lo J i ≤ lo J j := by
    rw [lo, lo]
    omega
  intro k
  have h5 : (k ∈ ({μ} : Finset (Fin 4)) → lo J j ≤ x k ∧ x k + (1 : ℕ) ≤ lo J j + sd J j) ∧
    (k ∉ ({μ} : Finset (Fin 4)) → lo J j < x k ∧ x k < lo J j + sd J j) := h k
  have h6 : (k ∈ ({μ} : Finset (Fin 4)) → lo J i ≤ x k ∧ x k + (1 : ℕ) ≤ lo J i + sd J i) ∧
      (k ∉ ({μ} : Finset (Fin 4)) → lo J i < x k ∧ x k < lo J i + sd J i) := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have := h5.1 hk
      omega
    · have := h5.2 hk
      omega
  exact h6

theorem inBox_mono {i : ℕ} (hij : i ≤ j) (hj : j ≤ J) (h : InBox J j x μ ν) :
    InBox J i x μ ν := by
  have h1 := two_pow_le hij
  have h2 := lo_add_sd hj
  have h3 := lo_add_sd (hij.trans hj)
  have h4 : lo J i ≤ lo J j := by
    rw [lo, lo]
    omega
  obtain ⟨h5, h6, h7, h8⟩ := inBox_iff.mp h
  refine inBox_iff.mpr ⟨h5, fun k ↦ ?_, by omega, by omega⟩
  have := h6 k
  omega

theorem FaceOf.near (h : FaceOf z L z' S') (hx : ∀ i, z i ≤ x i ∧ x i ≤ z i + L) (i : Fin 4) :
    x i - L ≤ z' i ∧ z' i ≤ x i + L := by
  have h1 := hx i
  by_cases hi : i ∈ S'
  · have := (h i).1 hi
    omega
  · have := (h i).2 hi
    omega

theorem dev_le_dev {L' g' : ℕ} {x' : Fin 4 → ℤ} (hL : L' ≤ L) (hg : g ∣ g')
    (hs : sitesNear x' (2 * L') ⊆ sitesNear x (2 * L)) : dev L' g' U x' ≤ dev L g U x := by
  refine Real.sqrt_le_sqrt (min_le_min le_rfl ?_)
  have h1 : (L' : ℝ) ≤ L := by exact_mod_cast hL
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) (near_mono hg hs)
    (near_nonneg _ _ _ _) (by positivity)

theorem scaled_le (hL : 0 < L) {d A D : ℝ} (h : d ≤ A * (D / (L : ℝ) ^ 2)) :
    (L : ℝ) ^ 2 * d ≤ A * D := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  calc (L : ℝ) ^ 2 * d ≤ (L : ℝ) ^ 2 * (A * (D / (L : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h hL'.le
    _ = A * D := by field_simp

/-- **(4) `Stage`.** The state of the mesh after the step with cells of the side `2 ^ j`: the field
is the old one outside the first box and on the lines of the grid; in the cells off the boundary of
the box number `j`, in the whole box, and in the shells that are done, its plaquettes are bounded by
the size of the old field near them. -/
structure Stage (C₀ C₁ : ℝ) (J j : ℕ) (U W : Field4) : Prop where
  unit : UnitField W
  out : ∀ x μ, ¬Active (cor J 0) (sd J 0) 1 x {μ} → W x μ = U x μ
  grid : ∀ x μ, (∀ i, i ≠ μ → ((2 ^ j : ℕ) : ℤ) ∣ x i) → W x μ = U x μ
  inner : ∀ x μ ν,
    (∀ i, lo J j + (2 ^ j : ℕ) ≤ x i ∧ x i + 2 * (2 ^ j : ℕ) ≤ lo J j + sd J j) →
      ((2 ^ j : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C₀ * dev (2 ^ j) (2 ^ j) U x
  all : ∀ x μ ν, InBox J j x μ ν →
    ((2 ^ j : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C₁ * dev (2 ^ j) (2 ^ (j - 1)) U x
  done : ∀ i < j, ∀ x μ ν, InBox J i x μ ν → ¬InBox J (i + 1) x μ ν →
    ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C₁ * dev (2 ^ i) (2 ^ (i - 1)) U x

theorem stage_zero {C₀ C₁ : ℝ} (h₀ : 1 ≤ C₀) (h₁ : 1 ≤ C₁) (hU : UnitField U) :
    Stage C₀ C₁ J 0 U U := by
  have key : ∀ C : ℝ, 1 ≤ C → ∀ x μ ν, ((2 ^ 0 : ℕ) : ℝ) ^ 2 * defect U x μ ν ≤
      C * dev (2 ^ 0) (2 ^ 0) U x := by
    intro C hC x μ ν
    rw [pow_zero, Nat.cast_one, one_pow, one_mul]
    exact (defect_le_dev hU x μ ν).trans (le_mul_of_one_le_left (dev_nonneg _ _ _ _) hC)
  exact ⟨hU, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun x μ ν _ ↦ key C₀ h₀ x μ ν,
    fun x μ ν _ ↦ key C₁ h₁ x μ ν, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩

theorem defect_self (b : Field4) (x : Fin 4 → ℤ) (μ : Fin 4) : defect b x μ μ = 0 := by
  rw [defect, sub_self, norm_zero]

/-- **(4) `Stage.succ`.** THE NEXT STAGE, with the same constants. -/
theorem Stage.succ {c : ℝ → ℝ} (hc : RefillsWith c) (hj : j + 1 ≤ J) (hU : UnitField U)
    (h : Stage (c 2) (4 * c 2 * c (8 * c 2)) J j U W) :
    ∃ W', Stage (c 2) (4 * c 2 * c (8 * c 2)) J (j + 1) U W' := by
  have hc2 : 1 ≤ c 2 := hc.1 2
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 ^ (j + 1) := ⟨_, rfl⟩
  have hLP : L = 2 * P := by rw [hL, hP, pow_succ, mul_comm]
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have hL0 : 0 < L := by omega
  have hLd : L ∣ 2 ^ J := hL ▸ pow_dvd_pow 2 hj
  have hPL : P ∣ L := ⟨2, by rw [hLP, mul_comm]⟩
  have hlo : lo J (j + 1) = lo J j + 2 * P := by
    rw [lo, lo, ← hL, ← hP, hLP]
    push_cast
    ring
  have hhi : lo J (j + 1) + (sd J (j + 1) : ℤ) = lo J j + sd J j - 2 * P := by
    rw [lo_add_sd hj, lo_add_sd (Nat.le_of_succ_le hj), ← hL, ← hP, hLP]
    push_cast
    ring
  have ha : ∀ i, (L : ℤ) ∣ cor J (j + 1) i := fun i ↦ by
    have h1 : cor J (j + 1) i = 2 * (L : ℤ) - 2 * ((2 ^ J : ℕ) : ℤ) := by rw [cor, lo, ← hL]
    rw [h1]
    exact dvd_sub (Dvd.dvd.mul_left dvd_rfl _) (Dvd.dvd.mul_left (by exact_mod_cast hLd) _)
  have hM : L ∣ sd J (j + 1) := by
    rw [sd, ← hL]
    exact Nat.dvd_sub (Dvd.dvd.mul_left hLd _) (Dvd.dvd.mul_left dvd_rfl _)
  obtain ⟨W', hu', hout', hgrid', hcell'⟩ :=
    hc.2 W L (cor J (j + 1)) (sd J (j + 1)) h.unit hL0 ha hM
  have hWL : ∀ x μ, (∀ i, i ≠ μ → (L : ℤ) ∣ x i) → W x μ = U x μ := fun x μ hx ↦
    h.grid x μ fun i hi ↦ hP ▸ dvd_trans (by exact_mod_cast hPL) (hx i hi)
  have hsq : ∀ {x z z' : Fin 4 → ℤ} {S' : Finset (Fin 4)}, (∀ i, (L : ℤ) ∣ z i) →
      (∀ i, z i ≤ x i ∧ x i ≤ z i + L) → FaceOf z L z' S' → ∀ {i k : Fin 4}, i ≠ k →
      square W L z' i k ≤ dev L L U x := by
    intro x z z' S' hz hx hf i k hik
    rw [square_congr hWL (hf.dvd hz)]
    exact square_le_dev hU (hf.dvd hz) (hf.near hx) hik
  refine ⟨W', hu', fun x μ hx ↦ ?_, fun x μ hx ↦ ?_, fun x μ ν hx ↦ ?_, fun x μ ν hx ↦ ?_,
    fun i hi x μ ν h1 h2 ↦ ?_⟩
  · rw [hout' x μ fun h' ↦ hx (active_mono (Nat.zero_le _) hj h')]
    exact h.out x μ hx
  · rw [← hL] at hx
    rw [hgrid' x μ hx]
    exact hWL x μ hx
  · rw [← hL] at hx ⊢
    rcases eq_or_ne μ ν with hne | hne
    · subst hne
      rw [defect_self, mul_zero]
      exact mul_nonneg (zero_le_one.trans hc2) (dev_nonneg _ _ _ _)
    have h1 : ∀ i, lo J (j + 1) + L ≤ corner L x i ∧
        corner L x i + 2 * L ≤ lo J (j + 1) + sd J (j + 1) := by
      intro i
      have h2 := hx i
      have h3 := lt_corner_add hL0 x i
      have h4 := corner_le hL0 x i
      refine ⟨?_, by omega⟩
      by_contra hc'
      have h5 := add_le_of_dvd (corner_dvd L x i) (dvd_add (ha i) dvd_rfl) (not_le.mp hc')
      have h6 : cor J (j + 1) i = lo J (j + 1) := rfl
      omega
    have h2 : ∀ i, corner L x i ≤ x i ∧ x i ≤ corner L x i + L := fun i ↦
      ⟨corner_le hL0 x i, (lt_corner_add hL0 x i).le⟩
    refine scaled_le hL0 (hcell' 2 (dev L L U x) (corner L x) (dev_nonneg _ _ _ _)
      (dev_le_two _ _ _ _) (corner_dvd L x) (fun i ↦ ?_) (fun z' i k hik hf _ ↦
        hsq (corner_dvd L x) h2 hf hik) (fun y α β hy hyr ↦ ?_) x μ ν
      (plaqIn_univ_iff.mpr ⟨hne, h2, lt_corner_add hL0 x μ, lt_corner_add hL0 x ν⟩))
    · have h3 := h1 i
      have h6 : cor J (j + 1) i = lo J (j + 1) := rfl
      omega
    · exfalso
      obtain ⟨_, i, _, _, _, hw⟩ := hyr
      have h3 := h1 i
      have h4 := (plaqIn_univ_iff.mp hy).2.1 i
      have h5 : y i = lo J (j + 1) ∨ y i = lo J (j + 1) + sd J (j + 1) := hw
      omega
  · have e : j + 1 - 1 = j := rfl
    rw [e, ← hL, ← hP]
    obtain ⟨z, hz, hzR, hp⟩ := exists_cell hL0 ha hM hx
    have hxQ := (plaqIn_univ_iff.mp hp).2.1
    have hd0 := dev_nonneg L P U x
    have hd2 := dev_le_two L P U x
    have h5 : ∀ z' i k, i ≠ k → FaceOf z L z' {i, k} → (∀ j', j' ≠ i → j' ≠ k →
        cor J (j + 1) j' < z' j' ∧ z' j' < cor J (j + 1) j' + sd J (j + 1)) →
        square W L z' i k ≤ 4 * c 2 * dev L P U x := by
      intro z' i k hik hf _
      have h6 := hsq hz hxQ hf hik
      have h7 : dev L L U x ≤ dev L P U x := dev_le_dev le_rfl hPL subset_rfl
      nlinarith
    have h6 : ∀ y α β, PlaqIn z L Finset.univ y α β →
        RimPlaq (cor J (j + 1)) (sd J (j + 1)) Finset.univ y α β →
        defect W y α β ≤ 4 * c 2 * dev L P U x / (L : ℝ) ^ 2 := by
      intro y α β hy hyr
      have h7 : ∀ i, lo J (j + 1) ≤ y i ∧ y i ≤ lo J (j + 1) + sd J (j + 1) :=
        (plaqIn_univ_iff.mp hyr.1).2.1
      have h8 := (plaqIn_univ_iff.mp hy).2.1
      have h9 := h.inner y α β fun i ↦ by
        have := h7 i
        rw [← hP]
        omega
      rw [← hP] at h9
      have h10 : dev P P U y ≤ dev L P U x := by
        refine dev_le_dev (by omega) dvd_rfl fun w hw ↦ mem_sitesNear.mpr fun i ↦ ?_
        have h11 := mem_sitesNear.mp hw i
        have h12 := h8 i
        have h13 := hxQ i
        push_cast at h11 ⊢
        omega
      have h14 : (L : ℝ) = 2 * P := by exact_mod_cast hLP
      rw [le_div_iff₀ (by positivity), h14]
      nlinarith [mul_le_mul_of_nonneg_left h10 (zero_le_one.trans hc2)]
    have h7 := scaled_le hL0 (hcell' (8 * c 2) (4 * c 2 * dev L P U x) z (by positivity)
      (by nlinarith) hz hzR h5 h6 x μ ν hp)
    refine h7.trans (le_of_eq ?_)
    ring
  · have hne := (inBox_iff.mp h1).1
    have h3 : ¬InBox J (j + 1) x μ ν := fun h' ↦ h2 (inBox_mono (by omega) hj h')
    rw [defect_eq_of_not_in hout' hne h3]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · exact h.done i hi' x μ ν h1 h2
    · subst hi'
      exact h.all x μ ν h1

theorem exists_stage {c : ℝ → ℝ} (hc : RefillsWith c) (hU : UnitField U) :
    ∀ j ≤ J, ∃ W, Stage (c 2) (4 * c 2 * c (8 * c 2)) J j U W := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := hc.1 2
    have h2 := hc.1 (8 * c 2)
    exact ⟨U, stage_zero h1 (by nlinarith) hU⟩
  | succ j ih =>
    intro hj
    obtain ⟨W, hW⟩ := ih (Nat.le_of_succ_le hj)
    exact hW.succ hc hj hU

/-- **(4) `InSlab`.** The site lies near one of the walls of the box number `i`. -/
def InSlab (J i : ℕ) (y : Fin 4 → ℤ) : Prop := ∃ k,
  (lo J i - 2 * (2 ^ i : ℕ) ≤ y k ∧ y k ≤ lo J i + 4 * (2 ^ i : ℕ) ∧ y k ≤ 2 * (2 ^ J : ℕ)) ∨
  (lo J i + sd J i - 4 * (2 ^ i : ℕ) ≤ y k ∧ 6 * (2 ^ J : ℕ) ≤ y k ∧
    y k ≤ lo J i + sd J i + 2 * (2 ^ i : ℕ))

/-- The sites of the boxes and of their surroundings. -/
def allSites (J : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(2 * ((2 ^ J : ℕ) : ℤ))) (10 * ((2 ^ J : ℕ) : ℤ))

theorem mem_allSites {y : Fin 4 → ℤ} : y ∈ allSites J ↔
    ∀ i, -(2 * ((2 ^ J : ℕ) : ℤ)) ≤ y i ∧ y i ≤ 10 * ((2 ^ J : ℕ) : ℤ) := by
  rw [allSites, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Icc

open scoped Classical in
/-- **(4) `shellSum`.** The sum of the squares of the plaquettes near the walls of the box number
`i`, on the planes of the grid of the side `2 ^ (i - 1)`. -/
def shellSum (J i : ℕ) (U : Field4) : ℝ := ∑ y ∈ allSites J, ∑ a, ∑ b,
  if OnGrid (2 ^ (i - 1)) y a b ∧ InSlab J i y then defect U y a b ^ 2 else 0

theorem shell_term_nonneg (J i : ℕ) (U : Field4) (y : Fin 4 → ℤ) (a b : Fin 4) :
    0 ≤ (open scoped Classical in
      if OnGrid (2 ^ (i - 1)) y a b ∧ InSlab J i y then defect U y a b ^ 2 else 0) := by
  classical
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem shellSum_nonneg (J i : ℕ) (U : Field4) : 0 ≤ shellSum J i U :=
  Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    shell_term_nonneg J i U y a b

theorem near_le_shellSum {i R : ℕ} (hs : ∀ y ∈ sitesNear x R, y ∈ allSites J ∧ InSlab J i y) :
    near (2 ^ (i - 1)) R U x ≤ shellSum J i U := by
  classical
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ (hs y hy).1) fun y _ _ ↦
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ shell_term_nonneg J i U y a b)
  refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  by_cases h1 : OnGrid (2 ^ (i - 1)) y a b
  · rw [ite_eq_left h1, ite_eq_left ⟨h1, (hs y hy).2⟩]
  · rw [ite_eq_right h1]
    exact shell_term_nonneg J i U y a b

/-- **(4) `exists_mesh`.** THE GRADED MESH. Every field has another one that differs from it inside
the first box alone, whose plaquettes in the shell between the boxes number `i` and `i + 1` are
within `C / 4 ^ i` times the size of the old field near them, and in the last box, of the side
`8 · 2 ^ J`, within `C / 4 ^ J` times the size of the old field near the walls of this box. -/
theorem exists_mesh : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (U : Field4), UnitField U →
    ∃ W : Field4, UnitField W ∧ (∀ x μ, ¬Active (cor J 0) (sd J 0) 1 x {μ} → W x μ = U x μ) ∧
      (∀ i < J, ∀ x μ ν, InBox J i x μ ν → ¬InBox J (i + 1) x μ ν →
        ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C * dev (2 ^ i) (2 ^ (i - 1)) U x) ∧
      ∀ x μ ν, InBox J J x μ ν → ((2 ^ J : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤
        C * √(min 4 (((2 ^ J : ℕ) : ℝ) ^ 2 * shellSum J J U)) := by
  obtain ⟨c, hc⟩ := exists_refill
  have hc2 : 1 ≤ c 2 := hc.1 2
  have hc8 : 1 ≤ c (8 * c 2) := hc.1 _
  have hc5 : 1 ≤ c (512 * c 2) := hc.1 _
  refine ⟨4 * c 2 * c (8 * c 2) + c (512 * c 2) * (256 * c 2), by positivity, fun J U hU ↦ ?_⟩
  obtain ⟨W, hW⟩ := exists_stage hc hU (J := J) (J - 1) (Nat.sub_le J 1)
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ J := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (J - 1) := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    positivity
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have hPT : P ≤ T := by
    rw [hP, hT]
    exact two_pow_le (Nat.sub_le J 1)
  have hTP : T ≤ 2 * P := by
    rw [hP, hT, ← pow_succ']
    exact two_pow_le (by omega)
  have hlo : lo J J = 0 := by rw [lo, sub_self]
  have hsd : sd J J = 8 * T := by
    rw [sd, ← hT]
    omega
  set H : ℝ := √(min 4 ((T : ℝ) ^ 2 * shellSum J J U)) with hH
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hH2 : H ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, (min_le_left _ _).trans (by norm_num)⟩
  have hrim : ∀ y α β, RimPlaq (cor J J) (sd J J) Finset.univ y α β →
      defect W y α β ≤ 256 * c 2 * H / ((8 * T : ℕ) : ℝ) ^ 2 := by
    intro y α β hy
    have h1 : ∀ i, 0 ≤ y i ∧ y i ≤ 8 * T := fun i ↦ by
      have h2 : lo J J ≤ y i ∧ y i ≤ lo J J + sd J J := (plaqIn_univ_iff.mp hy.1).2.1 i
      rw [hlo, hsd] at h2
      push_cast at h2
      omega
    have h3 : (P : ℝ) ^ 2 * defect W y α β ≤ c 2 * dev P P U y := by
      rcases Nat.eq_zero_or_pos J with h0 | h0
      · have h4 : P = 1 := by
          rw [hP, h0]
          rfl
        have h5 : defect W y α β = defect U y α β := by
          have h6 : ∀ x μ, W x μ = U x μ := fun x μ ↦ hW.grid x μ fun i _ ↦ by
            rw [← hP, h4, Nat.cast_one]
            exact one_dvd _
          rw [defect, defect, h6, h6, h6, h6]
        rw [h5, h4, Nat.cast_one, one_pow, one_mul]
        exact (defect_le_dev hU y α β).trans (le_mul_of_one_le_left (dev_nonneg _ _ _ _) hc2)
      · have h4 := hW.inner y α β fun i ↦ by
          have h5 := h1 i
          have h6 : T = 2 * P := by
            rw [hP, hT, ← pow_succ']
            congr 1
            omega
          have h7 := lo_add_sd (J := J) (j := J - 1) (Nat.sub_le J 1)
          have h8 : lo J (J - 1) = 2 * (P : ℤ) - 2 * (T : ℤ) := by rw [lo, ← hP, ← hT]
          rw [← hP, ← hT] at h7
          rw [← hP, h7, h8]
          omega
        rwa [← hP] at h4
    have h9 : dev P P U y ≤ H := by
      refine Real.sqrt_le_sqrt (min_le_min le_rfl ?_)
      have h10 : (P : ℝ) ≤ T := by exact_mod_cast hPT
      refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h10 2) ?_ (near_nonneg _ _ _ _)
        (by positivity)
      rw [hP]
      refine near_le_shellSum fun w hw ↦ ?_
      have h11 := mem_sitesNear.mp hw
      rw [← hP] at h11
      push_cast at h11
      refine ⟨mem_allSites.mpr fun i ↦ ?_, ?_⟩
      · have h12 := h11 i
        have h13 := h1 i
        rw [← hT]
        omega
      · obtain ⟨_, k, _, _, _, hw'⟩ := hy
        have h12 : y k = lo J J ∨ y k = lo J J + sd J J := hw'
        have h13 := h11 k
        refine ⟨k, ?_⟩
        rw [← hT, hlo, hsd]
        rw [hlo, hsd] at h12
        push_cast at h12 ⊢
        omega
    have h14 : (T : ℝ) ≤ 2 * P := by exact_mod_cast hTP
    have h15 : 0 ≤ defect W y α β := defect_nonneg _ _ _ _
    have h16 : (T : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) T]
    rw [le_div_iff₀ (by positivity)]
    push_cast
    calc defect W y α β * (8 * (T : ℝ)) ^ 2 = 64 * ((T : ℝ) ^ 2 * defect W y α β) := by ring
      _ ≤ 64 * (4 * (P : ℝ) ^ 2 * defect W y α β) := by gcongr
      _ = 256 * ((P : ℝ) ^ 2 * defect W y α β) := by ring
      _ ≤ 256 * (c 2 * H) := mul_le_mul_of_nonneg_left
        (h3.trans (mul_le_mul_of_nonneg_left h9 (by positivity))) (by norm_num)
      _ = 256 * c 2 * H := by ring
  have hcor : ∀ i, cor J J i = 0 := fun i ↦ hlo
  obtain ⟨W', hu', hout', -, hcell'⟩ := hc.2 W (8 * T) (cor J J) (sd J J) hW.unit (by omega)
    (fun i ↦ by rw [hcor i]; exact dvd_zero _) (by rw [hsd])
  have hfour : ∀ i k : Fin 4, ∃ j, j ≠ i ∧ j ≠ k := by decide
  refine ⟨W', hu', fun x μ hx ↦ ?_, fun i hi x μ ν h1 h2 ↦ ?_, fun x μ ν hx ↦ ?_⟩
  · rw [hout' x μ fun h' ↦ hx (active_mono (Nat.zero_le _) le_rfl h')]
    exact hW.out x μ hx
  · have hne := (inBox_iff.mp h1).1
    have h3 : ¬InBox J J x μ ν := fun h' ↦ h2 (inBox_mono (by omega) le_rfl h')
    rw [defect_eq_of_not_in hout' hne h3]
    have h4 : ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤
        4 * c 2 * c (8 * c 2) * dev (2 ^ i) (2 ^ (i - 1)) U x := by
      rcases Nat.lt_or_ge i (J - 1) with hi' | hi'
      · exact hW.done i hi' x μ ν h1 h2
      · have e : i = J - 1 := by omega
        subst e
        exact hW.all x μ ν h1
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (dev_nonneg _ _ _ _))
    have : 0 ≤ c (512 * c 2) * (256 * c 2) := by positivity
    linarith
  · have h5 := hcell' (512 * c 2) (256 * c 2 * H) (cor J J) (by positivity) (by nlinarith)
      (fun i ↦ by rw [hcor i]; exact dvd_zero _) (fun i ↦ by rw [hsd]; exact ⟨le_rfl, le_rfl⟩)
      (fun z' i k _ hf hin ↦ by
        exfalso
        obtain ⟨m, hm1, hm2⟩ := hfour i k
        have h6 := hin m hm1 hm2
        have h7 := (hf m).2 (by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hm1, hm2⟩)
        rw [hsd] at h6
        omega)
      (fun y α β _ hy ↦ hrim y α β hy) x μ ν (by rw [← hsd]; exact hx)
    have h6 := scaled_le (by omega) h5
    have h7 : 0 ≤ defect W' x μ ν := defect_nonneg _ _ _ _
    have h8 : 0 ≤ 4 * c 2 * c (8 * c 2) * H := by positivity
    rw [← hT]
    push_cast at h6
    calc (T : ℝ) ^ 2 * defect W' x μ ν ≤ (8 * (T : ℝ)) ^ 2 * defect W' x μ ν := by
          refine mul_le_mul_of_nonneg_right ?_ h7
          nlinarith [sq_nonneg (T : ℝ)]
      _ ≤ c (512 * c 2) * (256 * c 2 * H) := h6
      _ ≤ (4 * c 2 * c (8 * c 2) + c (512 * c 2) * (256 * c 2)) * H := by linarith

/-! ### 5. The energy of the mesh -/

open scoped Classical in
/-- **(5) `energyIn`.** The sum of the squares of the plaquettes with a property. -/
def energyIn (Y : Finset (Fin 4 → ℤ)) (Q : (Fin 4 → ℤ) → Fin 4 → Fin 4 → Prop) (W : Field4) : ℝ :=
  ∑ x ∈ Y, ∑ μ, ∑ ν, if Q x μ ν then defect W x μ ν ^ 2 else 0

theorem ite_sq_nonneg (Q : Prop) [Decidable Q] (d : ℝ) : 0 ≤ if Q then d ^ 2 else 0 := by
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem energyIn_nonneg (Y : Finset (Fin 4 → ℤ)) (Q : (Fin 4 → ℤ) → Fin 4 → Fin 4 → Prop)
    (W : Field4) : 0 ≤ energyIn Y Q W := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    ite_sq_nonneg _ _

theorem sum_axes_const (r : ℝ) : ∑ _a : Fin 4, ∑ _b : Fin 4, r = 16 * r := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The number of points of a box of integers is the product of the numbers of its sides. -/
theorem card_le_of_sides {A : Finset (Fin 4 → ℤ)} {B : Fin 4 → Finset ℤ} {n : Fin 4 → ℝ}
    (h : ∀ x ∈ A, ∀ i, x i ∈ B i) (hB : ∀ i, ((B i).card : ℝ) ≤ n i) : (A.card : ℝ) ≤ ∏ i, n i := by
  have h1 : A.card ≤ (Fintype.piFinset B).card :=
    Finset.card_le_card fun x hx ↦ Fintype.mem_piFinset.mpr (h x hx)
  rw [Fintype.card_piFinset] at h1
  calc (A.card : ℝ) ≤ ((∏ i, (B i).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∏ i, ((B i).card : ℝ) := Nat.cast_prod _ _
    _ ≤ ∏ i, n i := Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hB i

theorem card_Icc_le {u v : ℤ} {r : ℝ} (h : (v : ℝ) + 1 - u ≤ r) (hr : 0 ≤ r) :
    ((Finset.Icc u v).card : ℝ) ≤ r := by
  rw [Int.card_Icc]
  rcases le_total 0 (v + 1 - u) with h1 | h1
  · have h2 : (((v + 1 - u).toNat : ℤ) : ℝ) = ((v + 1 - u : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h1]
    rw [Int.cast_natCast] at h2
    rw [h2]
    push_cast
    exact h
  · rw [Int.toNat_of_nonpos h1, Nat.cast_zero]
    exact hr

/-- The number of sites within the distance `R` of a site. -/
theorem card_sitesNear_le (x : Fin 4 → ℤ) (R : ℕ) :
    ((sitesNear x R).card : ℝ) ≤ (2 * R + 1) ^ 4 := by
  refine (card_le_of_sides (B := fun i ↦ Finset.Icc (x i - R) (x i + R))
    (n := fun _ ↦ 2 * (R : ℝ) + 1) (fun y hy i ↦ Finset.mem_Icc.mpr (mem_sitesNear.mp hy i))
    fun i ↦ card_Icc_le ?_ (by positivity)).trans (le_of_eq ?_)
  · push_cast
    linarith
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **(5) `InShell`.** The site is the corner of a plaquette between the boxes `i` and `i + 1`. -/
def InShell (J i : ℕ) (x : Fin 4 → ℤ) : Prop :=
  (∀ k, lo J i ≤ x k ∧ x k ≤ lo J i + sd J i) ∧
    ∃ k, x k < lo J (i + 1) ∨ lo J (i + 1) + sd J (i + 1) ≤ x k

theorem inShell_of {i : ℕ} (h1 : InBox J i x μ ν) (h2 : ¬InBox J (i + 1) x μ ν) :
    InShell J i x := by
  obtain ⟨h3, h4, h5, h6⟩ := inBox_iff.mp h1
  refine ⟨h4, ?_⟩
  by_contra hc
  push Not at hc
  exact h2 (inBox_iff.mpr ⟨h3, fun k ↦ ⟨(hc k).1, (hc k).2.le⟩, (hc μ).2, (hc ν).2⟩)

open scoped Classical in
/-- The sites of a shell. -/
def shellSites (J i : ℕ) : Finset (Fin 4 → ℤ) := (allSites J).filter (InShell J i)

theorem mem_shellSites {i : ℕ} (hi : i ≤ J) : x ∈ shellSites J i ↔ InShell J i x := by
  classical
  rw [shellSites, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨mem_allSites.mpr fun k ↦ ?_, h⟩⟩
  have h1 := h.1 k
  have h2 := lo_add_sd hi
  have h3 : lo J i = 2 * ((2 ^ i : ℕ) : ℤ) - 2 * ((2 ^ J : ℕ) : ℤ) := rfl
  have h4 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h5 := two_pow_le hi
  omega

/-- The number of the sites of a shell. -/
theorem card_shellSites_le {i : ℕ} (hi : i < J) :
    ((shellSites J i).card : ℝ) ≤ 65536 * ((2 ^ i : ℕ) : ℝ) * ((2 ^ J : ℕ) : ℝ) ^ 3 := by
  classical
  obtain ⟨P, T, hP, hT, hP1, hPT, e3, e1, e4, e2⟩ := box_numbers hi
  have hP1' : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  -- the two families of slabs
  set A : Fin 4 → Finset (Fin 4 → ℤ) := fun k ↦
    (shellSites J i).filter fun x ↦ x k < lo J (i + 1) with hA
  set B : Fin 4 → Finset (Fin 4 → ℤ) := fun k ↦
    (shellSites J i).filter fun x ↦ lo J (i + 1) + sd J (i + 1) ≤ x k with hB
  have hcov : shellSites J i ⊆ Finset.univ.biUnion fun k ↦ A k ∪ B k := by
    intro x hx
    obtain ⟨k, hk⟩ := ((mem_shellSites hi.le).mp hx).2
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    rcases hk with hk | hk
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hk⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hk⟩)
  have hprod : ∀ k : Fin 4, ∏ m : Fin 4, (if m = k then 2 * (P : ℝ) + 1 else 12 * (T : ℝ)) =
      (2 * (P : ℝ) + 1) * (12 * (T : ℝ)) ^ 3 := by
    intro k
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_eq',
      ite_eq_left (Finset.mem_univ k), Finset.card_singleton, pow_one]
    congr 2
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
  have hAk : ∀ k, ((A k).card : ℝ) ≤ (2 * (P : ℝ) + 1) * (12 * (T : ℝ)) ^ 3 := by
    intro k
    rw [← hprod k]
    refine card_le_of_sides (B := fun m ↦ if m = k then Finset.Icc (lo J i) (lo J (i + 1)) else
      Finset.Icc (lo J i) (lo J i + sd J i)) (fun x hx m ↦ ?_) fun m ↦ ?_
    · rw [hA, Finset.mem_filter] at hx
      have h1 := ((mem_shellSites hi.le).mp hx.1).1 m
      have h2 := hx.2
      by_cases hm : m = k
      · subst hm
        rw [ite_eq_left rfl]
        exact Finset.mem_Icc.mpr ⟨h1.1, h2.le⟩
      · rw [ite_eq_right hm]
        exact Finset.mem_Icc.mpr h1
    · by_cases hm : m = k
      · rw [ite_eq_left hm, ite_eq_left hm]
        refine card_Icc_le ?_ (by positivity)
        rw [e3, e4]
        push_cast
        linarith
      · rw [ite_eq_right hm, ite_eq_right hm]
        refine card_Icc_le ?_ (by positivity)
        rw [e1, e3]
        push_cast
        linarith
  have hBk : ∀ k, ((B k).card : ℝ) ≤ (2 * (P : ℝ) + 1) * (12 * (T : ℝ)) ^ 3 := by
    intro k
    rw [← hprod k]
    refine card_le_of_sides (B := fun m ↦ if m = k then
      Finset.Icc (lo J (i + 1) + sd J (i + 1)) (lo J i + sd J i) else
      Finset.Icc (lo J i) (lo J i + sd J i)) (fun x hx m ↦ ?_) fun m ↦ ?_
    · rw [hB, Finset.mem_filter] at hx
      have h1 := ((mem_shellSites hi.le).mp hx.1).1 m
      have h2 := hx.2
      by_cases hm : m = k
      · subst hm
        rw [ite_eq_left rfl]
        exact Finset.mem_Icc.mpr ⟨h2, h1.2⟩
      · rw [ite_eq_right hm]
        exact Finset.mem_Icc.mpr h1
    · by_cases hm : m = k
      · rw [ite_eq_left hm, ite_eq_left hm]
        refine card_Icc_le ?_ (by positivity)
        rw [e1, e2]
        push_cast
        linarith
      · rw [ite_eq_right hm, ite_eq_right hm]
        refine card_Icc_le ?_ (by positivity)
        rw [e1, e3]
        push_cast
        linarith
  have h1 : ((shellSites J i).card : ℝ) ≤ ∑ k : Fin 4, (((A k).card : ℝ) + (B k).card) := by
    have h2 : (shellSites J i).card ≤ ∑ k : Fin 4, ((A k).card + (B k).card) :=
      (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun k _ ↦ Finset.card_union_le _ _))
    calc ((shellSites J i).card : ℝ) ≤ ((∑ k : Fin 4, ((A k).card + (B k).card) : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ = _ := by push_cast; rfl
  have h2 : ∑ k : Fin 4, (((A k).card : ℝ) + (B k).card) ≤
      ∑ _k : Fin 4, 2 * ((2 * (P : ℝ) + 1) * (12 * (T : ℝ)) ^ 3) :=
    Finset.sum_le_sum fun k _ ↦ by linarith [hAk k, hBk k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [← hT, ← hP]
  refine (h1.trans h2).trans ?_
  have h3 : 0 ≤ (T : ℝ) ^ 3 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hP1' h3]

/-- The sum over a set of the sums over the neighbourhoods. -/
theorem sum_near_le {Y Z : Finset (Fin 4 → ℤ)} {R : ℕ} {f : (Fin 4 → ℤ) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hYZ : ∀ x ∈ Y, ∀ y ∈ sitesNear x R, y ∈ Z) :
    ∑ x ∈ Y, ∑ y ∈ sitesNear x R, f y ≤ (2 * (R : ℝ) + 1) ^ 4 * ∑ y ∈ Z, f y := by
  classical
  have hsymm : ∀ x y : Fin 4 → ℤ, y ∈ sitesNear x R ↔ x ∈ sitesNear y R := fun x y ↦ by
    rw [mem_sitesNear, mem_sitesNear]
    exact forall_congr' fun i ↦ by omega
  calc ∑ x ∈ Y, ∑ y ∈ sitesNear x R, f y
      ≤ ∑ x ∈ Y, ∑ y ∈ Z, if y ∈ sitesNear x R then f y else 0 := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun y hy ↦ Finset.mem_filter.mpr ⟨hYZ x hx y hy, hy⟩) fun y _ _ ↦ hf y
    _ = ∑ y ∈ Z, ∑ x ∈ Y, if y ∈ sitesNear x R then f y else 0 := Finset.sum_comm
    _ ≤ ∑ y ∈ Z, (2 * (R : ℝ) + 1) ^ 4 * f y := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hf y)
        refine le_trans ?_ (card_sitesNear_le y R)
        exact_mod_cast Finset.card_le_card fun x hx ↦
          (hsymm x y).mp (Finset.mem_filter.mp hx).2
    _ = (2 * (R : ℝ) + 1) ^ 4 * ∑ y ∈ Z, f y := by rw [Finset.mul_sum]

/-- The surroundings of a shell lie near the walls of its box. -/
theorem near_shell {i : ℕ} (hi : i < J) (hx : InShell J i x) {y : Fin 4 → ℤ}
    (hy : y ∈ sitesNear x (2 * 2 ^ i)) : y ∈ allSites J ∧ InSlab J i y := by
  have h1 := mem_sitesNear.mp hy
  obtain ⟨P, T, hP, hT, hP1, hPT, e3, e1, e4, e2⟩ := box_numbers hi
  rw [← hP] at h1
  push_cast at h1
  refine ⟨mem_allSites.mpr fun k ↦ ?_, ?_⟩
  · have h4 := h1 k
    have h5 := hx.1 k
    rw [← hT]
    omega
  · obtain ⟨k, hk⟩ := hx.2
    have h4 := h1 k
    have h5 := hx.1 k
    refine ⟨k, ?_⟩
    rw [← hP, ← hT]
    omega

/-- **(5) `mesh_energy_le`.** THE ENERGY OF THE MESH: with the bounds of `exists_mesh` the sum of
the squares of the plaquettes of the new field in the first box is at most a number times the sum
over the shells of the smaller of `8 ^ J / 8 ^ i` and `4 ^ i` times the sum of the squares of the
plaquettes of the old field near the walls of the box, on the planes of the grid. -/
theorem mesh_energy_le {C : ℝ} (hC : 0 < C)
    (h1 : ∀ i < J, ∀ x μ ν, InBox J i x μ ν → ¬InBox J (i + 1) x μ ν →
      ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C * dev (2 ^ i) (2 ^ (i - 1)) U x)
    (h2 : ∀ x μ ν, InBox J J x μ ν → ((2 ^ J : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤
      C * √(min 4 (((2 ^ J : ℕ) : ℝ) ^ 2 * shellSum J J U))) :
    energyIn (allSites J) (InBox J 0) W ≤ 4194304 * C ^ 2 * ∑ i ∈ Finset.range (J + 1),
      min ((8 : ℝ) ^ J / 8 ^ i) ((4 : ℝ) ^ i * shellSum J i U) := by
  classical
  have hcast : ∀ i : ℕ, ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := fun i ↦ by push_cast; rfl
  have h48 : ∀ i : ℕ, (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 ∧ (8 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 3 := by
    intro i
    constructor
    · rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    · rw [← pow_mul, mul_comm, pow_mul]
      norm_num
  -- the part of the shell number `i`
  set E : ℕ → ℝ := fun i ↦ energyIn (allSites J) (fun x μ ν ↦ InBox J i x μ ν) W with hE
  set F : ℕ → ℝ := fun i ↦ energyIn (allSites J)
    (fun x μ ν ↦ InBox J i x μ ν ∧ ¬InBox J (i + 1) x μ ν) W with hF
  have hsplit : ∀ i < J, E i = F i + E (i + 1) := by
    intro i hi
    rw [hE, hF]
    beta_reduce
    rw [energyIn, energyIn, energyIn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h3 : InBox J (i + 1) x μ ν
    · rw [ite_eq_left h3, ite_eq_left (inBox_mono (Nat.le_succ i) hi h3),
        ite_eq_right fun h ↦ h.2 h3, zero_add]
    · rw [ite_eq_right h3, add_zero]
      by_cases h4 : InBox J i x μ ν
      · rw [ite_eq_left h4, ite_eq_left ⟨h4, h3⟩]
      · rw [ite_eq_right h4, ite_eq_right fun h ↦ h4 h.1]
  have hsum : ∀ n ≤ J, E 0 = ∑ i ∈ Finset.range n, F i + E n := by
    intro n
    induction n with
    | zero => intro _; rw [Finset.sum_range_zero, zero_add]
    | succ n ih =>
      intro hn
      rw [ih (Nat.le_of_succ_le hn), hsplit n hn, Finset.sum_range_succ, add_assoc]
  have hF' : ∀ i < J, F i ≤ 4194304 * C ^ 2 *
      min ((8 : ℝ) ^ J / 8 ^ i) ((4 : ℝ) ^ i * shellSum J i U) := by
    intro i hi
    have hP : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have h3 : F i ≤ ∑ x ∈ shellSites J i, 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 4 *
        min 4 (((2 : ℝ) ^ i) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x)) := by
      rw [hF]
      beta_reduce
      rw [energyIn, shellSites, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : InShell J i x
      · rw [ite_eq_left hx, ← sum_axes_const]
        refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
        have h4 : 0 ≤ C ^ 2 / ((2 : ℝ) ^ i) ^ 4 *
            min 4 (((2 : ℝ) ^ i) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x) :=
          mul_nonneg (by positivity) (le_min (by norm_num)
            (mul_nonneg (by positivity) (near_nonneg _ _ _ _)))
        split_ifs with h5
        · have h6 := h1 i hi x μ ν h5.1 h5.2
          have h7 : 0 ≤ defect W x μ ν := defect_nonneg _ _ _ _
          have h8 := pow_le_pow_left₀ (by positivity) h6 2
          rw [mul_pow C, sq_dev, hcast] at h8
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          calc defect W x μ ν ^ 2 * ((2 : ℝ) ^ i) ^ 4 =
              (((2 : ℝ) ^ i) ^ 2 * defect W x μ ν) ^ 2 := by ring
            _ ≤ _ := h8
        · exact h4
      · rw [ite_eq_right hx]
        refine le_of_eq (Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_)
        exact ite_eq_right fun h ↦ hx (inShell_of h.1 h.2)
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (h3.trans ?_) (h3.trans ?_)
    · have h4 : ∑ x ∈ shellSites J i, 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 4 *
          min 4 (((2 : ℝ) ^ i) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x)) ≤
          ∑ _x ∈ shellSites J i, 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 4 * 4) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) (by norm_num)
      refine h4.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h5 := card_shellSites_le hi
      rw [hcast, hcast] at h5
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
      rw [(h48 J).2, (h48 i).2]
      field_simp
      ring
    · have h4 : ∑ x ∈ shellSites J i, 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 4 *
          min 4 (((2 : ℝ) ^ i) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x)) ≤
          ∑ x ∈ shellSites J i, 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 2 *
            near (2 ^ (i - 1)) (2 * 2 ^ i) U x) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
        field_simp
      refine h4.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have h5 : ∑ x ∈ shellSites J i, near (2 ^ (i - 1)) (2 * 2 ^ i) U x ≤
          (2 * ((2 * 2 ^ i : ℕ) : ℝ) + 1) ^ 4 * shellSum J i U := by
        have h6 : ∀ x ∈ shellSites J i, near (2 ^ (i - 1)) (2 * 2 ^ i) U x ≤
            ∑ y ∈ sitesNear x (2 * 2 ^ i), ∑ a, ∑ b, if OnGrid (2 ^ (i - 1)) y a b ∧
              InSlab J i y then defect U y a b ^ 2 else 0 := by
          intro x hx
          refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun b _ ↦ ?_
          have h7 := (near_shell hi ((mem_shellSites hi.le).mp hx) hy).2
          by_cases h8 : OnGrid (2 ^ (i - 1)) y a b
          · rw [ite_eq_left h8, ite_eq_left ⟨h8, h7⟩]
          · rw [ite_eq_right h8]
            exact shell_term_nonneg J i U y a b
        refine (Finset.sum_le_sum h6).trans ?_
        exact sum_near_le (fun y ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          shell_term_nonneg J i U y a b)
          fun x hx y hy ↦ (near_shell hi ((mem_shellSites hi.le).mp hx) hy).1
      have h6 : (2 * ((2 * 2 ^ i : ℕ) : ℝ) + 1) ^ 4 ≤ 625 * ((2 : ℝ) ^ i) ^ 4 := by
        have h7 : 2 * ((2 * 2 ^ i : ℕ) : ℝ) + 1 ≤ 5 * (2 : ℝ) ^ i := by
          push_cast
          linarith
        refine (pow_le_pow_left₀ (by positivity) h7 4).trans (le_of_eq ?_)
        ring
      have h7 := shellSum_nonneg J i U
      calc 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 2 *
            ∑ x ∈ shellSites J i, near (2 ^ (i - 1)) (2 * 2 ^ i) U x)
          ≤ 16 * (C ^ 2 / ((2 : ℝ) ^ i) ^ 2 * (625 * ((2 : ℝ) ^ i) ^ 4 * shellSum J i U)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by norm_num)
            exact h5.trans (mul_le_mul_of_nonneg_right h6 h7)
        _ = 10000 * C ^ 2 * (((2 : ℝ) ^ i) ^ 2 * shellSum J i U) := by
            field_simp
            ring
        _ ≤ 4194304 * C ^ 2 * ((4 : ℝ) ^ i * shellSum J i U) := by
            rw [(h48 i).1]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [sq_nonneg C]
  have hEJ : E J ≤ 4194304 * C ^ 2 *
      min ((8 : ℝ) ^ J / 8 ^ J) ((4 : ℝ) ^ J * shellSum J J U) := by
    have hP : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    set m : ℝ := min 4 (((2 : ℝ) ^ J) ^ 2 * shellSum J J U) with hm
    have hm0 : 0 ≤ m := le_min (by norm_num)
      (mul_nonneg (by positivity) (shellSum_nonneg _ _ _))
    have h3 : E J ≤ ∑ _x ∈ allSites J, 16 * (C ^ 2 / ((2 : ℝ) ^ J) ^ 4 * m) := by
      rw [hE]
      beta_reduce
      rw [energyIn]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← sum_axes_const]
      refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
      split_ifs with h5
      · have h6 := h2 x μ ν h5
        have h7 : 0 ≤ defect W x μ ν := defect_nonneg _ _ _ _
        have h8 := pow_le_pow_left₀ (by positivity) h6 2
        rw [hcast, ← hm, mul_pow C, Real.sq_sqrt hm0] at h8
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc defect W x μ ν ^ 2 * ((2 : ℝ) ^ J) ^ 4 =
            (((2 : ℝ) ^ J) ^ 2 * defect W x μ ν) ^ 2 := by ring
          _ ≤ _ := h8
      · positivity
    have h4 : ((allSites J).card : ℝ) ≤ 28561 * ((2 : ℝ) ^ J) ^ 4 := by
      refine (card_le_of_sides (n := fun _ ↦ 13 * (2 : ℝ) ^ J)
        (B := fun _ ↦ Finset.Icc (-(2 * ((2 ^ J : ℕ) : ℤ))) (10 * ((2 ^ J : ℕ) : ℤ)))
        (fun y hy i ↦ Finset.mem_Icc.mpr (mem_allSites.mp hy i)) fun i ↦
          card_Icc_le ?_ (by positivity)).trans (le_of_eq ?_)
      · push_cast
        linarith
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h5 : E J ≤ 456976 * C ^ 2 * m := by
      refine h3.trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_))
      field_simp
      ring
    refine h5.trans ?_
    rw [div_self (by positivity), (h48 J).1]
    have h6 : m ≤ 4 * min 1 (((2 : ℝ) ^ J) ^ 2 * shellSum J J U) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), hm]
      refine min_le_min (by norm_num) ?_
      have : 0 ≤ ((2 : ℝ) ^ J) ^ 2 * shellSum J J U :=
        mul_nonneg (by positivity) (shellSum_nonneg _ _ _)
      linarith
    have h7 : 0 ≤ C ^ 2 := by positivity
    have h8 : 0 ≤ min 1 (((2 : ℝ) ^ J) ^ 2 * shellSum J J U) :=
      le_min zero_le_one (mul_nonneg (by positivity) (shellSum_nonneg _ _ _))
    calc 456976 * C ^ 2 * m
        ≤ 456976 * C ^ 2 * (4 * min 1 (((2 : ℝ) ^ J) ^ 2 * shellSum J J U)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 1827904 * C ^ 2 * min 1 (((2 : ℝ) ^ J) ^ 2 * shellSum J J U) := by ring
      _ ≤ 4194304 * C ^ 2 * min 1 (((2 : ℝ) ^ J) ^ 2 * shellSum J J U) := by
          refine mul_le_mul_of_nonneg_right ?_ h8
          nlinarith
  calc energyIn (allSites J) (InBox J 0) W = E 0 := rfl
    _ = ∑ i ∈ Finset.range J, F i + E J := hsum J le_rfl
    _ ≤ ∑ i ∈ Finset.range J, 4194304 * C ^ 2 *
          min ((8 : ℝ) ^ J / 8 ^ i) ((4 : ℝ) ^ i * shellSum J i U) +
        4194304 * C ^ 2 * min ((8 : ℝ) ^ J / 8 ^ J) ((4 : ℝ) ^ J * shellSum J J U) :=
        add_le_add (Finset.sum_le_sum fun i hi ↦ hF' i (Finset.mem_range.mp hi)) hEJ
    _ = _ := by rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]

/-! ### 6. The mean over the positions of the mesh -/

/-- The field read from the site `v`. -/
def shiftField (U : Field4) (v : Fin 4 → ℤ) : Field4 := fun x μ ↦ U (x + v) μ

theorem defect_shiftField (U : Field4) (v x : Fin 4 → ℤ) (μ ν : Fin 4) :
    defect (shiftField U v) x μ ν = defect U (x + v) μ ν := by
  have h : ∀ κ, next x κ + v = next (x + v) κ := fun κ ↦ add_right_comm _ _ _
  rw [defect, defect, shiftField, shiftField, shiftField, shiftField, h, h]

theorem unit_shiftField (hU : UnitField U) (v : Fin 4 → ℤ) : UnitField (shiftField U v) :=
  fun x μ ↦ hU (x + v) μ

/-- **(6) `places`.** The positions of the mesh. -/
def places (J : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (-(4 * ((2 ^ J : ℕ) : ℤ))) (-(3 * ((2 ^ J : ℕ) : ℤ)))

theorem mem_places {v : Fin 4 → ℤ} : v ∈ places J ↔
    ∀ i, -(4 * ((2 ^ J : ℕ) : ℤ)) ≤ v i ∧ v i < -(3 * ((2 ^ J : ℕ) : ℤ)) := by
  rw [places, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Ico

theorem card_places (J : ℕ) : ((places J).card : ℝ) = ((2 : ℝ) ^ J) ^ 4 := by
  rw [places, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Ico]
  have h0 : 0 ≤ ((2 ^ J : ℕ) : ℤ) := Int.natCast_nonneg _
  have h : (-(3 * ((2 ^ J : ℕ) : ℤ)) - -(4 * ((2 ^ J : ℕ) : ℤ))).toNat = 2 ^ J := by omega
  rw [h]
  push_cast
  rfl

/-- The number of points of a line of a grid in an interval. -/
theorem card_grid_le (hg : 0 < g) (y u : ℤ) (n : ℕ) :
    ((Finset.Icc u (u + n)).filter fun t ↦ (g : ℤ) ∣ y - t).card ≤ n / g + 1 := by
  classical
  set A := (Finset.Icc u (u + n)).filter fun t ↦ (g : ℤ) ∣ y - t with hA
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · have h0 := Finset.mem_filter.mp (A.min'_mem h)
    have h1 : A ⊆ (Finset.range (n / g + 1)).image fun s : ℕ ↦ A.min' h + g * s := by
      intro t ht
      have h2 := A.min'_le t ht
      have h3 := Finset.mem_filter.mp ht
      obtain ⟨s, hs⟩ : (g : ℤ) ∣ t - A.min' h := by
        have h4 := dvd_sub h0.2 h3.2
        rwa [sub_sub_sub_cancel_left] at h4
      have hg' : (0 : ℤ) < g := by exact_mod_cast hg
      have h5 : 0 ≤ s := by
        by_contra hc
        have := mul_neg_of_pos_of_neg hg' (not_le.mp hc)
        omega
      obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le h5
      have h6 := Finset.mem_Icc.mp h0.1
      have h7 := Finset.mem_Icc.mp h3.1
      refine Finset.mem_image.mpr ⟨s', Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by omega⟩
      rw [Nat.le_div_iff_mul_le hg]
      have h8 : ((s' * g : ℕ) : ℤ) ≤ n := by
        push_cast
        rw [mul_comm]
        omega
      exact_mod_cast h8
    exact (Finset.card_le_card h1).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- **(6) `card_slab_places_le`.** The positions of the mesh for which a plaquette lies on the
planes of the grid of the side `2 ^ (i - 1)` and in one slab of the width `6 · 2 ^ i`: their number
is at most a number times `8 ^ J / 2 ^ i`. -/
theorem card_slab_places_le {i : ℕ} (hi : i ≤ J) {α β : Fin 4} (hαβ : α ≠ β) (y : Fin 4 → ℤ)
    (k : Fin 4) (w : ℤ) : ((open scoped Classical in (places J).filter fun v ↦
      OnGrid (2 ^ (i - 1)) (y - v) α β ∧ w ≤ (y - v) k ∧
        (y - v) k ≤ w + 6 * ((2 ^ i : ℕ) : ℤ)).card : ℝ) ≤
          208 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ J := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ i := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hTr : (2 : ℝ) ^ J = T := by
    rw [hT]
    push_cast
    rfl
  have hPr : (2 : ℝ) ^ i = P := by
    rw [hP]
    push_cast
    rfl
  have hT1 : 1 ≤ T := hT ▸ Nat.one_le_two_pow
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  have hq1 : 1 ≤ q := hq ▸ Nat.one_le_two_pow
  have hPq : P ≤ 2 * q := by
    rw [hP, hq, ← pow_succ']
    exact two_pow_le (by omega)
  have hqT : q ≤ T := by
    rw [hq, hT]
    exact two_pow_le (by omega)
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hP1' : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hPq' : (P : ℝ) ≤ 2 * q := by exact_mod_cast hPq
  have hqT' : (q : ℝ) ≤ T := by exact_mod_cast hqT
  -- the numbers of the sides of one slab
  set n : Fin 4 → Fin 4 → ℝ := fun k m ↦
    (T : ℝ) * (if m = α ∨ m = β then (1 : ℝ) else 4 / P) *
      (if m = k then 13 * (P : ℝ) / T else 1) with hn
  have hprod : ∀ k, ∏ m, n k m = 208 * (T : ℝ) ^ 3 / P := by
    intro k
    have hc : ∀ α β : Fin 4, α ≠ β →
        (Finset.univ.filter fun m ↦ ¬(m = α ∨ m = β)).card = 2 := by decide
    rw [hn]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      hc α β hαβ, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]
    field_simp
    ring
  rw [hTr, hPr, ← hP, ← hprod k]
  refine card_le_of_sides (B := fun m ↦
    if m = α ∨ m = β then
      (if m = k then Finset.Icc (y m - (w + 6 * (P : ℤ))) (y m - w) else
        Finset.Icc (-(4 * (T : ℤ))) (-(3 * (T : ℤ)) - 1)) else
      (if m = k then (Finset.Icc (y m - (w + 6 * (P : ℤ)))
          (y m - (w + 6 * (P : ℤ)) + ((6 * P : ℕ) : ℤ))).filter fun t ↦ (q : ℤ) ∣ y m - t else
        (Finset.Icc (-(4 * (T : ℤ))) (-(4 * (T : ℤ)) + (T : ℤ))).filter fun t ↦
          (q : ℤ) ∣ y m - t)) (fun v hv m ↦ ?_) fun m ↦ ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hv
    have h4 := mem_places.mp h1 m
    rw [← hT] at h4
    rw [← hq] at h2
    have h5 : m = k → w ≤ y m - v m ∧ y m - v m ≤ w + 6 * (P : ℤ) := by
      rintro rfl
      exact h3
    have h6 : ¬(m = α ∨ m = β) → (q : ℤ) ∣ y m - v m := fun h ↦ by
      rw [not_or] at h
      exact h2 m h.1 h.2
    by_cases hm : m = α ∨ m = β
    · rw [ite_eq_left hm]
      by_cases hk : m = k
      · rw [ite_eq_left hk]
        have := h5 hk
        exact Finset.mem_Icc.mpr (by omega)
      · rw [ite_eq_right hk]
        exact Finset.mem_Icc.mpr (by omega)
    · rw [ite_eq_right hm]
      by_cases hk : m = k
      · rw [ite_eq_left hk]
        have := h5 hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by push_cast; omega), h6 hm⟩
      · rw [ite_eq_right hk]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), h6 hm⟩
  · rw [hn]
    beta_reduce
    by_cases hm : m = α ∨ m = β
    · rw [ite_eq_left hm, ite_eq_left hm]
      by_cases hk : m = k
      · rw [ite_eq_left hk, ite_eq_left hk]
        refine card_Icc_le ?_ (by positivity)
        have e : (T : ℝ) * 1 * (13 * P / T) = 13 * P := by field_simp
        rw [e]
        push_cast
        linarith
      · rw [ite_eq_right hk, ite_eq_right hk, mul_one, mul_one]
        refine card_Icc_le ?_ (by positivity)
        push_cast
        linarith
    · rw [ite_eq_right hm, ite_eq_right hm]
      by_cases hk : m = k
      · rw [ite_eq_left hk, ite_eq_left hk]
        have h1 := card_grid_le (g := q) (by omega) (y m) (y m - (w + 6 * (P : ℤ))) (6 * P)
        have h2 : 6 * P / q + 1 ≤ 13 := by
          have : 6 * P / q ≤ 12 := Nat.div_le_of_le_mul (by omega)
          omega
        have e : (T : ℝ) * (4 / P) * (13 * P / T) = 52 := by
          field_simp
          norm_num
        rw [e]
        exact_mod_cast (h1.trans h2).trans (by norm_num)
      · rw [ite_eq_right hk, ite_eq_right hk, mul_one]
        have h1 := card_grid_le (g := q) (by omega) (y m) (-(4 * (T : ℤ))) T
        have h2 : ((T / q + 1 : ℕ) : ℝ) ≤ (T : ℝ) * (4 / P) := by
          have h3 : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / q := Nat.cast_div_le
          have h4 : (1 : ℝ) ≤ (T : ℝ) / q := (one_le_div (by positivity)).mpr hqT'
          have h5 : (T : ℝ) / q ≤ (T : ℝ) * (2 / P) := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          push_cast
          have h6 : (T : ℝ) * (4 / P) = 2 * ((T : ℝ) * (2 / P)) := by ring
          linarith
        refine le_trans ?_ h2
        exact_mod_cast h1

/-- **(6) `card_places_le`.** The positions of the mesh for which a plaquette lies on the planes of
the grid near the walls of the box number `i`: their share is at most a number times
`2 ^ i / 2 ^ J` times `1 / 4 ^ i`. -/
theorem card_places_le {i : ℕ} (hi : i ≤ J) {α β : Fin 4} (hαβ : α ≠ β) (y : Fin 4 → ℤ) :
    ((open scoped Classical in (places J).filter fun v ↦
      OnGrid (2 ^ (i - 1)) (y - v) α β ∧ InSlab J i (y - v)).card : ℝ) ≤
        1664 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i := by
  classical
  set Sl : Fin 4 → ℤ → Finset (Fin 4 → ℤ) := fun k w ↦ (places J).filter fun v ↦
    OnGrid (2 ^ (i - 1)) (y - v) α β ∧ w ≤ (y - v) k ∧
      (y - v) k ≤ w + 6 * ((2 ^ i : ℕ) : ℤ) with hSl
  have hslab : ∀ (k : Fin 4) (w : ℤ), ((Sl k w).card : ℝ) ≤
      208 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i := fun k w ↦ card_slab_places_le hi hαβ y k w
  have hcov : ((places J).filter fun v ↦
      OnGrid (2 ^ (i - 1)) (y - v) α β ∧ InSlab J i (y - v)) ⊆ Finset.univ.biUnion fun k ↦
        Sl k (lo J i - 2 * ((2 ^ i : ℕ) : ℤ)) ∪
          Sl k (lo J i + sd J i - 4 * ((2 ^ i : ℕ) : ℤ)) := by
    intro v hv
    obtain ⟨h1, h2, k, h3⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    rcases h3 with h3 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2, h3.1, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h2, h3.1, by omega⟩)
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun k _ ↦ Finset.card_union_le (Sl k (lo J i - 2 * ((2 ^ i : ℕ) : ℤ)))
      (Sl k (lo J i + sd J i - 4 * ((2 ^ i : ℕ) : ℤ)))))
  refine (Nat.cast_le (α := ℝ).mpr h1).trans ?_
  rw [Nat.cast_sum]
  calc _ ≤ ∑ _k : Fin 4, 2 * (208 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [Nat.cast_add]
          linarith [hslab k (lo J i - 2 * ((2 ^ i : ℕ) : ℤ)),
            hslab k (lo J i + sd J i - 4 * ((2 ^ i : ℕ) : ℤ))]
    _ = 1664 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **(6) `ringSum`.** The sum of the squares of the plaquettes outside of the box of the half side
`2 ^ J` round the origin and near it. -/
def ringSum (J : ℕ) (U : Field4) : ℝ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin 4 ↦
    Finset.Icc (-(6 * ((2 ^ J : ℕ) : ℤ))) (7 * ((2 ^ J : ℕ) : ℤ) - 1)), ∑ a, ∑ b,
      if ∃ k, y k < -((2 ^ J : ℕ) : ℤ) ∨ ((2 ^ J : ℕ) : ℤ) < y k then defect U y a b ^ 2 else 0

/-- **(6) `sum_shellSum_le`.** THE SUM OVER THE POSITIONS of the squares of the plaquettes of the
field that lie on the planes of the grid near the walls of the box number `i`. -/
theorem sum_shellSum_le {i : ℕ} (hi : i ≤ J) (U : Field4) :
    ∑ v ∈ places J, shellSum J i (shiftField U v) ≤
      1664 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i * ringSum J U := by
  classical
  have hT1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  set G : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ := fun v y a b ↦
    if OnGrid (2 ^ (i - 1)) (y - v) a b ∧ InSlab J i (y - v) then defect U y a b ^ 2 else 0 with hG
  have hG0 : ∀ v y a b, 0 ≤ G v y a b := fun v y a b ↦ by
    rw [hG]
    beta_reduce
    exact ite_sq_nonneg _ _
  set Y : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 ↦
    Finset.Icc (-(6 * ((2 ^ J : ℕ) : ℤ))) (7 * ((2 ^ J : ℕ) : ℤ) - 1)) with hY
  have h1 : ∀ v ∈ places J, shellSum J i (shiftField U v) ≤ ∑ y ∈ Y, ∑ a, ∑ b, G v y a b := by
    intro v hv
    have h2 : shellSum J i (shiftField U v) =
        ∑ y ∈ allSites J, (fun y ↦ ∑ a, ∑ b, G v y a b) (y + v) := by
      rw [shellSum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hG]
      beta_reduce
      rw [add_sub_cancel_right, defect_shiftField]
    rw [h2]
    refine sum_comp_le (fun y hy ↦ ?_) (fun y _ y' _ h ↦ add_right_cancel h) fun y _ ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hG0 v y a b
    rw [hY, Fintype.mem_piFinset]
    intro k
    have h3 := mem_allSites.mp hy k
    have h4 := mem_places.mp hv k
    rw [Finset.mem_Icc, Pi.add_apply]
    omega
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, ringSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hK : 0 ≤ 1664 * ((2 : ℝ) ^ J) ^ 3 / (2 : ℝ) ^ i := by positivity
  rcases eq_or_ne a b with hab | hab
  · subst hab
    have h2 : ∀ v ∈ places J, G v y a a = 0 := fun v _ ↦ by
      rw [hG]
      beta_reduce
      rw [defect_self]
      split_ifs <;> norm_num
    rw [Finset.sum_eq_zero h2]
    exact mul_nonneg hK (ite_sq_nonneg _ _)
  · by_cases hfar : ∃ k, y k < -((2 ^ J : ℕ) : ℤ) ∨ ((2 ^ J : ℕ) : ℤ) < y k
    · rw [ite_eq_left hfar]
      have h2 : ∑ v ∈ places J, G v y a b = (((places J).filter fun v ↦
          OnGrid (2 ^ (i - 1)) (y - v) a b ∧ InSlab J i (y - v)).card : ℝ) *
            defect U y a b ^ 2 := by
        rw [hG]
        beta_reduce
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (card_places_le hi hab y) (sq_nonneg _)
    · rw [ite_eq_right hfar, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun v hv ↦ ?_)
      rw [hG]
      beta_reduce
      refine ite_eq_right fun h ↦ hfar ?_
      obtain ⟨-, k, hk⟩ := h
      have h4 := mem_places.mp hv k
      rw [Pi.sub_apply] at hk
      exact ⟨k, by omega⟩

/-- **(6) `exists_place`.** A POSITION OF THE MESH at which the bound of its energy is at most the
mean over all positions. -/
theorem exists_place (J : ℕ) (U : Field4) : ∃ v ∈ places J,
    ∑ i ∈ Finset.range (J + 1),
      min ((8 : ℝ) ^ J / 8 ^ i) ((4 : ℝ) ^ i * shellSum J i (shiftField U v)) ≤
    ∑ i ∈ Finset.range (J + 1),
      min ((8 : ℝ) ^ J / 8 ^ i) (1664 * ((2 : ℝ) ^ i / 2 ^ J) * ringSum J U) := by
  have hT : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hne : (places J).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < (places J).card := by
      rw [card_places]
      positivity
    exact_mod_cast h1
  refine Finset.exists_le_of_sum_le hne ?_
  rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, card_places, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hP : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · refine (Finset.sum_le_sum fun v _ ↦ min_le_left _ _).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_places]
  · refine (Finset.sum_le_sum fun v _ ↦ min_le_right _ _).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_shellSum_le hi' U) (by positivity)).trans (le_of_eq ?_)
    have h4 : (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    field_simp

/-! ### 7. The sum over the shells -/

theorem min_le_rpow {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min p q ≤ p ^ (1 / 5 : ℝ) * q ^ (4 / 5 : ℝ) := by
  have h0 : 0 ≤ min p q := le_min hp hq
  have h1 : min p q = min p q ^ (1 / 5 : ℝ) * min p q ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg h0 (by norm_num) (by norm_num)]
    norm_num
  calc min p q = min p q ^ (1 / 5 : ℝ) * min p q ^ (4 / 5 : ℝ) := h1
    _ ≤ p ^ (1 / 5 : ℝ) * q ^ (4 / 5 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow h0 (min_le_left _ _) (by norm_num))
        (Real.rpow_le_rpow h0 (min_le_right _ _) (by norm_num)) (by positivity) (by positivity)

/-- **(7) `exists_sum_min_le`.** The sum over the shells of the smaller of the number of their cells
and their share of `D` is at most a number times `D`, and at most a number times `D ^ (4 / 5)`. -/
theorem exists_sum_min_le (K : ℝ) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (D : ℝ), 0 ≤ D →
    ∑ i ∈ Finset.range (J + 1), min ((8 : ℝ) ^ J / 8 ^ i) (K * ((2 : ℝ) ^ i / 2 ^ J) * D) ≤
      C * min D (D ^ (4 / 5 : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 5) : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeo : ∀ (s : ℝ), 0 ≤ s → s < 1 → ∀ J : ℕ,
      ∑ i ∈ Finset.range (J + 1), s ^ (J - i) ≤ 1 / (1 - s) := by
    intro s hs0 hs1 J
    have h1 : ∑ i ∈ Finset.range (J + 1), s ^ (J - i) = ∑ i ∈ Finset.range (J + 1), s ^ i := by
      rw [← Finset.sum_range_reflect (fun i ↦ s ^ i) (J + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel]
    rw [h1, one_div, ← tsum_geometric_of_lt_one hs0 hs1]
    exact Summable.sum_le_tsum _ (fun i _ ↦ pow_nonneg hs0 i) (summable_geometric_of_lt_one hs0 hs1)
  have h1r : 0 < 1 - r := by linarith
  refine ⟨2 * K + K ^ (4 / 5 : ℝ) / (1 - r), by positivity, fun J D hD ↦ ?_⟩
  have hD' : 0 ≤ D ^ (4 / 5 : ℝ) := by positivity
  have hC1 : 0 ≤ K ^ (4 / 5 : ℝ) / (1 - r) := by positivity
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have h1 : ∑ i ∈ Finset.range (J + 1), min ((8 : ℝ) ^ J / 8 ^ i)
        (K * ((2 : ℝ) ^ i / 2 ^ J) * D) ≤ ∑ i ∈ Finset.range (J + 1),
          K * D * (1 / 2 : ℝ) ^ (J - i) := by
      refine Finset.sum_le_sum fun i hi ↦ (min_le_right _ _).trans (le_of_eq ?_)
      have hi' : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2 : (2 : ℝ) ^ J = 2 ^ (J - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [h2, one_div, inv_pow]
      field_simp
    rw [← Finset.mul_sum] at h1
    have h3 := hgeo (1 / 2) (by norm_num) (by norm_num) J
    have h4 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [h4] at h3
    have h5 : K * D * ∑ i ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (J - i) ≤ K * D * 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : 0 ≤ K ^ (4 / 5 : ℝ) / (1 - r) * D := by positivity
    linarith
  · have h1 : ∑ i ∈ Finset.range (J + 1), min ((8 : ℝ) ^ J / 8 ^ i)
        (K * ((2 : ℝ) ^ i / 2 ^ J) * D) ≤ ∑ i ∈ Finset.range (J + 1),
          K ^ (4 / 5 : ℝ) * D ^ (4 / 5 : ℝ) * r ^ (J - i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine (min_le_rpow (by positivity) (by positivity)).trans (le_of_eq ?_)
      set t : ℝ := (2 : ℝ) ^ (J - i) with ht
      have ht0 : 0 < t := by positivity
      have h2 : (2 : ℝ) ^ J = t * 2 ^ i := by rw [ht, ← pow_add, Nat.sub_add_cancel hi']
      have h3 : (8 : ℝ) ^ J / 8 ^ i = t ^ (3 : ℝ) := by
        have h4 : ∀ n : ℕ, (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := fun n ↦ by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [h4, h4, h2, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      have h5 : (2 : ℝ) ^ i / 2 ^ J = t ^ (-1 : ℝ) := by
        rw [h2, Real.rpow_neg_one]
        field_simp
      have h6 : r ^ (J - i) = t ^ (-(1 / 5) : ℝ) := by
        rw [hr, ht, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [h3, h5, h6, Real.mul_rpow (by positivity) hD, Real.mul_rpow hK.le (by positivity),
        ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
      have h7 : t ^ ((3 : ℝ) * (1 / 5)) * t ^ ((-1 : ℝ) * (4 / 5)) = t ^ (-(1 / 5) : ℝ) := by
        rw [← Real.rpow_add ht0]
        norm_num
      calc t ^ ((3 : ℝ) * (1 / 5)) * (K ^ (4 / 5 : ℝ) * t ^ ((-1 : ℝ) * (4 / 5)) *
            D ^ (4 / 5 : ℝ))
          = K ^ (4 / 5 : ℝ) * D ^ (4 / 5 : ℝ) *
            (t ^ ((3 : ℝ) * (1 / 5)) * t ^ ((-1 : ℝ) * (4 / 5))) := by ring
        _ = _ := by rw [h7]
    rw [← Finset.mul_sum] at h1
    have h3 : K ^ (4 / 5 : ℝ) * D ^ (4 / 5 : ℝ) * ∑ i ∈ Finset.range (J + 1), r ^ (J - i) ≤
        K ^ (4 / 5 : ℝ) * D ^ (4 / 5 : ℝ) * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (hgeo r hr0.le hr1 J) (by positivity)
    have h4 : K ^ (4 / 5 : ℝ) * D ^ (4 / 5 : ℝ) * (1 / (1 - r)) =
        K ^ (4 / 5 : ℝ) / (1 - r) * D ^ (4 / 5 : ℝ) := by ring
    have h5 : 0 ≤ 2 * K * D ^ (4 / 5 : ℝ) := by positivity
    linarith

/-! ### 8. Small plaquettes in the shell -/

/-- **(8) `grid_sum_le`.** If the plaquettes of a kind in a box of integers are at most `s` and lie
on the planes of a grid, the sum of their squares is at most `s ^ 2` times the number of the
plaquettes on these planes. -/
theorem grid_sum_le {U : Field4} {g n : ℕ} (hg : 0 < g) (u : Fin 4 → ℤ) {s : ℝ}
    {p : (Fin 4 → ℤ) → Fin 4 → Fin 4 → Prop} [∀ y a b, Decidable (p y a b)]
    (hp : ∀ y a b, p y a b → OnGrid g y a b)
    (h : ∀ y ∈ Fintype.piFinset (fun m ↦ Finset.Icc (u m) (u m + n)), ∀ a b, p y a b → a ≠ b →
      defect U y a b ≤ s) :
    ∑ y ∈ Fintype.piFinset (fun m ↦ Finset.Icc (u m) (u m + n)), ∑ a, ∑ b,
      (if p y a b then defect U y a b ^ 2 else 0) ≤
        16 * (((n : ℝ) + 1) ^ 2 * (((n / g : ℕ) : ℝ) + 1) ^ 2 * s ^ 2) := by
  classical
  set A : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun m ↦ Finset.Icc (u m) (u m + n)) with hA
  have hcard : ∀ a b : Fin 4, a ≠ b → (Finset.univ.filter fun m ↦ m = a ∨ m = b).card = 2 ∧
      (Finset.univ.filter fun m ↦ ¬(m = a ∨ m = b)).card = 2 := by decide
  have hc : ∀ a b : Fin 4, a ≠ b → ((A.filter fun y ↦ OnGrid g y a b).card : ℝ) ≤
      ((n : ℝ) + 1) ^ 2 * (((n / g : ℕ) : ℝ) + 1) ^ 2 := by
    intro a b hab
    have hprod : ∏ m : Fin 4, (if m = a ∨ m = b then (n : ℝ) + 1 else ((n / g : ℕ) : ℝ) + 1) =
        ((n : ℝ) + 1) ^ 2 * (((n / g : ℕ) : ℝ) + 1) ^ 2 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, (hcard a b hab).1,
        (hcard a b hab).2]
    rw [← hprod]
    refine card_le_of_sides (B := fun m ↦ if m = a ∨ m = b then Finset.Icc (u m) (u m + n) else
      (Finset.Icc (u m) (u m + n)).filter fun t ↦ (g : ℤ) ∣ 0 - t) (fun y hy m ↦ ?_) fun m ↦ ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
      have h3 := Fintype.mem_piFinset.mp h1 m
      split_ifs with h4
      · exact h3
      · push Not at h4
        refine Finset.mem_filter.mpr ⟨h3, ?_⟩
        rw [zero_sub]
        exact dvd_neg.mpr (h2 m h4.1 h4.2)
    · split_ifs with h4
      · refine card_Icc_le ?_ (by positivity)
        push_cast
        linarith
      · exact_mod_cast card_grid_le hg 0 (u m) n
  rw [Finset.sum_comm, ← sum_axes_const]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rcases eq_or_ne a b with hab | hab
  · subst hab
    refine (Finset.sum_eq_zero fun y _ ↦ ?_).trans_le (by positivity)
    rw [defect_self]
    split_ifs <;> norm_num
  · have h1 : ∑ y ∈ A, (if p y a b then defect U y a b ^ 2 else 0) ≤
        ∑ y ∈ A, (if OnGrid g y a b then s ^ 2 else 0) := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      by_cases h2 : p y a b
      · rw [ite_eq_left h2, ite_eq_left (hp y a b h2)]
        exact pow_le_pow_left₀ (defect_nonneg _ _ _ _) (h y hy a b h2 hab) 2
      · rw [ite_eq_right h2]
        exact ite_sq_nonneg _ _
    refine h1.trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc a b hab) (sq_nonneg _)

/-- The sum near a site when the plaquettes there are at most `s`. -/
theorem near_le_of_small {U : Field4} {x : Fin 4 → ℤ} {i : ℕ} {s : ℝ}
    (h : ∀ y ∈ sitesNear x (2 * 2 ^ i), ∀ a b, a ≠ b → defect U y a b ≤ s) :
    near (2 ^ (i - 1)) (2 * 2 ^ i) U x ≤ 32400 * (((2 ^ i : ℕ) : ℝ) ^ 2 * s ^ 2) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ i := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  have hg1 : 1 ≤ g := hg ▸ Nat.one_le_two_pow
  have hPg : P ≤ 2 * g := by
    rw [hP, hg, ← pow_succ']
    exact two_pow_le (by omega)
  rw [← hP, ← hg]
  rw [← hP] at h
  have e : sitesNear x (2 * P) = Fintype.piFinset (fun m ↦
      Finset.Icc (x m - ((2 * P : ℕ) : ℤ)) (x m - ((2 * P : ℕ) : ℤ) + ((4 * P : ℕ) : ℤ))) := by
    rw [sitesNear]
    refine congrArg _ (funext fun m ↦ congrArg _ ?_)
    push_cast
    ring
  have h1 := grid_sum_le (U := U) (n := 4 * P) hg1 (fun m ↦ x m - ((2 * P : ℕ) : ℤ)) (s := s)
    (p := fun y a b ↦ OnGrid g y a b) (fun _ _ _ h ↦ h) fun y hy a b _ hab ↦
      h y (by rw [e]; exact hy) a b hab
  rw [← e] at h1
  rw [near]
  refine h1.trans ?_
  have h2 : 4 * P / g ≤ 8 := Nat.div_le_of_le_mul (by omega)
  have h3 : ((4 * P / g : ℕ) : ℝ) + 1 ≤ 9 := by
    have : ((4 * P / g : ℕ) : ℝ) ≤ 8 := by exact_mod_cast h2
    linarith
  have h4 : ((4 * P : ℕ) : ℝ) + 1 ≤ 5 * P := by
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP1
    push_cast
    linarith
  calc 16 * ((((4 * P : ℕ) : ℝ) + 1) ^ 2 * (((4 * P / g : ℕ) : ℝ) + 1) ^ 2 * s ^ 2)
      ≤ 16 * ((5 * (P : ℝ)) ^ 2 * 9 ^ 2 * s ^ 2) := by gcongr
    _ = 32400 * ((P : ℝ) ^ 2 * s ^ 2) := by ring

/-- The sum near the walls of the last box when the plaquettes there are at most `s`. -/
theorem shellSum_le_of_small {U : Field4} {J : ℕ} {s : ℝ}
    (h : ∀ y ∈ allSites J, InSlab J J y → ∀ a b, a ≠ b → defect U y a b ≤ s) :
    shellSum J J U ≤ 1690000 * (((2 ^ J : ℕ) : ℝ) ^ 2 * s ^ 2) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ J := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (J - 1) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ Nat.one_le_two_pow
  have hg1 : 1 ≤ g := hg ▸ Nat.one_le_two_pow
  have hTg : T ≤ 2 * g := by
    rw [hT, hg, ← pow_succ']
    exact two_pow_le (by omega)
  have e : allSites J = Fintype.piFinset (fun _ : Fin 4 ↦
      Finset.Icc (-(2 * (T : ℤ))) (-(2 * (T : ℤ)) + ((12 * T : ℕ) : ℤ))) := by
    rw [allSites, ← hT]
    refine congrArg _ (funext fun m ↦ congrArg _ ?_)
    push_cast
    ring
  have h1 := grid_sum_le (U := U) (n := 12 * T) hg1 (fun _ ↦ -(2 * (T : ℤ))) (s := s)
    (p := fun y a b ↦ OnGrid g y a b ∧ InSlab J J y) (fun _ _ _ h ↦ h.1) fun y hy a b h' hab ↦
      h y (by rw [e]; exact hy) h'.2 a b hab
  rw [← e] at h1
  rw [shellSum, ← hT, ← hg]
  refine h1.trans ?_
  have h2 : 12 * T / g ≤ 24 := Nat.div_le_of_le_mul (by omega)
  have h3 : ((12 * T / g : ℕ) : ℝ) + 1 ≤ 25 := by
    have : ((12 * T / g : ℕ) : ℝ) ≤ 24 := by exact_mod_cast h2
    linarith
  have h4 : ((12 * T : ℕ) : ℝ) + 1 ≤ 13 * T := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    push_cast
    linarith
  calc 16 * ((((12 * T : ℕ) : ℝ) + 1) ^ 2 * (((12 * T / g : ℕ) : ℝ) + 1) ^ 2 * s ^ 2)
      ≤ 16 * ((13 * (T : ℝ)) ^ 2 * 25 ^ 2 * s ^ 2) := by gcongr
    _ = 1690000 * ((T : ℝ) ^ 2 * s ^ 2) := by ring

/-- **(8) `mesh_small`.** If the plaquettes of the old field near the walls of the boxes are at most
`s`, those of the new field in the first box are at most a number times `s`. -/
theorem mesh_small {U W : Field4} {J : ℕ} {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (h1 : ∀ i < J, ∀ x μ ν, InBox J i x μ ν → ¬InBox J (i + 1) x μ ν →
      ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C * dev (2 ^ i) (2 ^ (i - 1)) U x)
    (h2 : ∀ x μ ν, InBox J J x μ ν → ((2 ^ J : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤
      C * √(min 4 (((2 ^ J : ℕ) : ℝ) ^ 2 * shellSum J J U)))
    (h3 : ∀ i ≤ J, ∀ y ∈ allSites J, InSlab J i y → ∀ a b, a ≠ b → defect U y a b ≤ s)
    {x : Fin 4 → ℤ} {μ ν : Fin 4} (hx : InBox J 0 x μ ν) : defect W x μ ν ≤ 1300 * C * s := by
  have h4 : ∃ i ≤ J, InBox J i x μ ν ∧ (i < J → ¬InBox J (i + 1) x μ ν) := by
    by_contra hcon
    push Not at hcon
    have h5 : ∀ i ≤ J, InBox J i x μ ν := by
      intro i
      induction i with
      | zero => exact fun _ ↦ hx
      | succ n ih =>
        intro hn
        exact (hcon n (by omega) (ih (by omega))).2
    exact absurd (hcon J le_rfl (h5 J le_rfl)).1 (lt_irrefl _)
  obtain ⟨i, hi, h5, h6⟩ := h4
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((2 ^ i : ℕ) : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have key : ∀ {N : ℝ}, N ≤ 1690000 * (P ^ 2 * s ^ 2) →
      √(min 4 (P ^ 2 * N)) ≤ 1300 * s * P ^ 2 := by
    intro N hN
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hN (by positivity)).trans (le_of_eq ?_)
    ring
  have h7 : P ^ 2 * defect W x μ ν ≤ C * (1300 * s * P ^ 2) := by
    rcases Nat.lt_or_ge i J with hi' | hi'
    · have h8 := h1 i hi' x μ ν h5 (h6 hi')
      rw [← hP] at h8
      refine h8.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [dev, ← hP]
      refine key ((near_le_of_small (s := s) fun y hy a b hab ↦ ?_).trans ?_)
      · obtain ⟨h9, h10⟩ := near_shell hi' (inShell_of h5 (h6 hi')) hy
        exact h3 i hi y h9 h10 a b hab
      · rw [← hP]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · have e : i = J := le_antisymm hi hi'
      subst e
      have h8 := h2 x μ ν h5
      rw [← hP] at h8
      refine h8.trans (mul_le_mul_of_nonneg_left (key ?_) hC.le)
      rw [hP]
      exact shellSum_le_of_small fun y hy h9 a b hab ↦ h3 i le_rfl y hy h9 a b hab
  refine le_of_mul_le_mul_left (h7.trans (le_of_eq ?_)) (pow_pos hP0 2)
  ring

/-! ### 9. The filling of a box at the cost of its shell -/

/-- **(9) `boxEnergy`.** The sum of the squares of the plaquettes of a field in the box of the half
side `R` round the origin. -/
def boxEnergy (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (R : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R), ∑ μ, ∑ ν,
    if μ < ν ∧ x μ < R ∧ x ν < R then defect b x μ ν ^ 2 else 0

/-- **(9) `InnerLink`.** The link lies in the box of the half side `R` round the origin and not in a
face of its boundary. -/
def InnerLink (R : ℕ) (x : Fin 4 → ℤ) (μ : Fin 4) : Prop :=
  -(R : ℤ) ≤ x μ ∧ x μ < R ∧ ∀ ν, ν ≠ μ → -(R : ℤ) < x ν ∧ x ν < R

/-- A sum over the pairs of axes of a symmetric function that is zero on the diagonal is twice the
sum over the ordered pairs. -/
theorem sum_pairs_eq {f : Fin 4 → Fin 4 → ℝ} (hs : ∀ α β, f α β = f β α) (h0 : ∀ α, f α α = 0) :
    ∑ α, ∑ β, f α β = 2 * ∑ α, ∑ β, if α < β then f α β else 0 := by
  have h1 : ∀ α β, f α β = (if α < β then f α β else 0) + if β < α then f β α else 0 := by
    intro α β
    rcases lt_trichotomy α β with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.asymm, add_zero]
    · subst h
      rw [h0, ite_eq_right (lt_irrefl α), add_zero]
    · rw [ite_eq_right h.asymm, ite_eq_left h, zero_add, hs]
  calc ∑ α, ∑ β, f α β
      = ∑ α, ∑ β, ((if α < β then f α β else 0) + if β < α then f β α else 0) :=
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ h1 α β
    _ = ∑ α, ∑ β, (if α < β then f α β else 0) + ∑ α, ∑ β, if β < α then f β α else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_add_distrib
    _ = ∑ α, ∑ β, (if α < β then f α β else 0) + ∑ α, ∑ β, if α < β then f α β else 0 := by
        rw [Finset.sum_comm (f := fun α β ↦ if β < α then f β α else 0)]
    _ = _ := by ring

/-- The energy in a small box as a sum over the sites of a large one. -/
theorem boxEnergy_eq (b : Field4) {r R : ℕ} (h : r ≤ R) : boxEnergy b r =
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R), ∑ μ, ∑ ν,
      if (∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ r) ∧ μ < ν ∧ x μ < r ∧ x ν < r then
        defect b x μ ν ^ 2 else 0 := by
  classical
  have h1 : (Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R)).filter
      (fun x : Fin 4 → ℤ ↦ ∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ (r : ℤ)) =
        Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(r : ℤ)) r) := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    simp only [Finset.mem_Icc]
    refine ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨fun k ↦ ?_, h2⟩⟩
    have := h2 k
    omega
  rw [boxEnergy, ← h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h2 : ∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ r
  · rw [ite_eq_left h2]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h3 : μ < ν ∧ x μ < r ∧ x ν < r
    · rw [ite_eq_left h3, ite_eq_left ⟨h2, h3⟩]
    · rw [ite_eq_right h3, ite_eq_right fun h4 ↦ h3 h4.2]
  · rw [ite_eq_right h2]
    exact (Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦
      ite_eq_right fun h4 ↦ h2 h4.1).symm

/-- The energy between two boxes. -/
theorem boxEnergy_sub (b : Field4) {r R : ℕ} (h : r ≤ R) : boxEnergy b R - boxEnergy b r =
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R), ∑ μ, ∑ ν,
      if (μ < ν ∧ x μ < R ∧ x ν < R) ∧
        ¬((∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ r) ∧ x μ < r ∧ x ν < r) then
          defect b x μ ν ^ 2 else 0 := by
  classical
  rw [boxEnergy_eq b h, boxEnergy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hr : (r : ℤ) ≤ R := by exact_mod_cast h
  by_cases h1 : μ < ν ∧ x μ < R ∧ x ν < R
  · rw [ite_eq_left h1]
    by_cases h2 : (∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ r) ∧ x μ < r ∧ x ν < r
    · rw [ite_eq_left ⟨h2.1, h1.1, h2.2⟩, ite_eq_right fun h3 ↦ h3.2 h2, sub_self]
    · rw [ite_eq_right fun h3 ↦ h2 ⟨h3.1, h3.2.2⟩, ite_eq_left ⟨h1, h2⟩, sub_zero]
  · rw [ite_eq_right h1, ite_eq_right fun h3 ↦ h1 ⟨h3.2.1, by omega, by omega⟩,
      ite_eq_right fun h3 ↦ h1 h3.1, sub_zero]

/-- The plaquettes outside of the box of the half side `2 ^ J` and near it are among those between
this box and the one of the half side `2 ^ (J + 3)`. -/
theorem ringSum_le (J : ℕ) (U : Field4) :
    ringSum J U ≤ 2 * (boxEnergy U (2 ^ (J + 3)) - boxEnergy U (2 ^ J)) := by
  classical
  have hT : 2 ^ (J + 3) = 8 * 2 ^ J := by ring
  have hT1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  rw [boxEnergy_sub U (two_pow_le (by omega)), Finset.mul_sum, ringSum]
  have hsub : Fintype.piFinset (fun _ : Fin 4 ↦
      Finset.Icc (-(6 * ((2 ^ J : ℕ) : ℤ))) (7 * ((2 ^ J : ℕ) : ℤ) - 1)) ⊆
        Fintype.piFinset (fun _ : Fin 4 ↦
          Finset.Icc (-((2 ^ (J + 3) : ℕ) : ℤ)) ((2 ^ (J + 3) : ℕ) : ℤ)) := by
    intro y hy
    rw [Fintype.mem_piFinset] at hy ⊢
    intro k
    have h1 := Finset.mem_Icc.mp (hy k)
    rw [hT]
    refine Finset.mem_Icc.mpr ?_
    push_cast at h1 ⊢
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl))
  refine Finset.sum_le_sum fun y hy ↦ ?_
  rw [sum_pairs_eq (fun α β ↦ by rw [defect_comm]) fun α ↦ by
    rw [defect_self]
    split_ifs <;> norm_num]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_)
    (by norm_num)
  by_cases h1 : μ < ν
  · rw [ite_eq_left h1]
    by_cases h2 : ∃ k, y k < -((2 ^ J : ℕ) : ℤ) ∨ ((2 ^ J : ℕ) : ℤ) < y k
    · rw [ite_eq_left h2]
      have h3 : ∀ k, y k < ((2 ^ (J + 3) : ℕ) : ℤ) := fun k ↦ by
        have h4 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy k)
        rw [hT]
        push_cast at h4 ⊢
        omega
      rw [ite_eq_left ⟨⟨h1, h3 μ, h3 ν⟩, fun h4 ↦ by
        obtain ⟨k, hk⟩ := h2
        have := h4.1 k
        omega⟩]
    · rw [ite_eq_right h2]
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  · rw [ite_eq_right h1]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

/-- **(9) `BoxPlaq`.** The plaquette lies in the box of the half side `R` round the origin. -/
def BoxPlaq (R : ℕ) (x : Fin 4 → ℤ) (μ ν : Fin 4) : Prop :=
  μ ≠ ν ∧ (∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) ∧ x μ < R ∧ x ν < R

/-- **(9) `exists_filling_of_box_small`.** THE REFILLED FIELD WITH BOTH BOUNDS. One number `C` and
one field serve for the bound of the energy in `exists_filling_of_box` and for the largest
plaquette: if the plaquettes of the old field between the boxes of the half sides `2 ^ k` and
`2 ^ (k + 3)` are at most `s`, all plaquettes of the new field in the large box are at most
`C s`. -/
theorem exists_filling_of_box_small : ∃ C : ℝ, 0 < C ∧ ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ),
    UnitField b → ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
      (∀ x μ, ¬InnerLink (2 ^ (k + 3)) x μ → u x μ = b x μ) ∧
      boxEnergy u (2 ^ (k + 3)) ≤ boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) +
        C * min (boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k))
          ((boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k)) ^ (4 / 5 : ℝ)) ∧
      ∀ s : ℝ,
        (∀ x μ ν, BoxPlaq (2 ^ (k + 3)) x μ ν → ¬BoxPlaq (2 ^ k) x μ ν → defect b x μ ν ≤ s) →
        ∀ x μ ν, BoxPlaq (2 ^ (k + 3)) x μ ν → defect u x μ ν ≤ C * s := by
  classical
  obtain ⟨C₁, hC₁, hmesh⟩ := exists_mesh
  obtain ⟨C₂, hC₂, hsum⟩ := exists_sum_min_le 3328 (by norm_num)
  refine ⟨4194304 * C₁ ^ 2 * C₂ + (1300 * C₁ + 1), by positivity, fun b k hb ↦ ?_⟩
  set D : ℝ := boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) with hD
  have hDr : ringSum k b ≤ 2 * D := ringSum_le k b
  have hr0 : 0 ≤ ringSum k b := Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun β _ ↦ by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨v, hv, hvle⟩ := exists_place k b
  obtain ⟨W, hW, hout, hsh, hhole⟩ := hmesh k (shiftField b v) (unit_shiftField hb v)
  have hE := mesh_energy_le hC₁ hsh hhole
  have hEle : energyIn (allSites k) (InBox k 0) W ≤
      4194304 * C₁ ^ 2 * C₂ * min D (D ^ (4 / 5 : ℝ)) := by
    have h1 : ∑ i ∈ Finset.range (k + 1),
        min ((8 : ℝ) ^ k / 8 ^ i) (1664 * ((2 : ℝ) ^ i / 2 ^ k) * ringSum k b) ≤
        ∑ i ∈ Finset.range (k + 1),
          min ((8 : ℝ) ^ k / 8 ^ i) (3328 * ((2 : ℝ) ^ i / 2 ^ k) * D) := by
      refine Finset.sum_le_sum fun i _ ↦ min_le_min le_rfl ?_
      have h2 : 0 ≤ 1664 * ((2 : ℝ) ^ i / 2 ^ k) := by positivity
      refine (mul_le_mul_of_nonneg_left hDr h2).trans (le_of_eq ?_)
      ring
    have h3 := (hvle.trans h1).trans (hsum k D hD0)
    refine hE.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
    ring
  have hT : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have hT1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hv' := mem_places.mp hv
  have e1 := lo_add_sd (Nat.zero_le k)
  have e2 : lo k 0 = 2 * ((2 ^ 0 : ℕ) : ℤ) - 2 * ((2 ^ k : ℕ) : ℤ) := rfl
  rw [pow_zero, Nat.cast_one] at e1 e2
  set u : Field4 := shiftField W (-v) with hu
  have hux : ∀ x μ, u x μ = W (x - v) μ := fun x μ ↦ by rw [hu, shiftField, sub_eq_add_neg]
  have hbx : ∀ x μ, shiftField b v (x - v) μ = b x μ := fun x μ ↦ by
    rw [shiftField, sub_add_cancel]
  have hud : ∀ x μ ν, defect u x μ ν = defect W (x - v) μ ν := fun x μ ν ↦ by
    rw [hu, defect_shiftField, sub_eq_add_neg]
  have hbd : ∀ x μ ν, defect (shiftField b v) (x - v) μ ν = defect b x μ ν := fun x μ ν ↦ by
    rw [defect_shiftField, sub_add_cancel]
  refine ⟨u, unit_shiftField hW _, fun x μ hx ↦ ?_, ?_, fun s hs x μ ν hx ↦ ?_⟩
  · rw [hux, hout (x - v) μ fun h ↦ hx ?_, hbx]
    obtain ⟨h1, h2⟩ := active_link h
    have h1' : (lo k 0 ≤ x μ - v μ) ∧ x μ - v μ + 1 ≤ lo k 0 + sd k 0 := h1
    have h3 := hv' μ
    rw [InnerLink, hT]
    push_cast at h3 ⊢
    push_cast at e1 e2
    refine ⟨by omega, by omega, fun ν hν ↦ ?_⟩
    have h2' : lo k 0 < x ν - v ν ∧ x ν - v ν < lo k 0 + sd k 0 := h2 ν hν
    have h4 := hv' ν
    push_cast at h4
    omega
  · have key : boxEnergy u (2 ^ (k + 3)) ≤ D + energyIn (allSites k) (InBox k 0) W := by
      rw [hD, boxEnergy_sub b (two_pow_le (by omega)), boxEnergy]
      set Y : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 ↦
        Finset.Icc (-((2 ^ (k + 3) : ℕ) : ℤ)) ((2 ^ (k + 3) : ℕ) : ℤ)) with hY
      set F : (Fin 4 → ℤ) → ℝ := fun y ↦ ∑ μ, ∑ ν,
        if InBox k 0 y μ ν then defect W y μ ν ^ 2 else 0 with hF
      have hF0 : ∀ y, 0 ≤ F y := fun y ↦ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦
        ite_sq_nonneg _ _
      have h1 : ∑ x ∈ Y, F (x - v) ≤ energyIn (allSites k) (InBox k 0) W := by
        have h2 : ∑ x ∈ Y, F (x - v) = ∑ x ∈ Y.filter (fun x ↦ x - v ∈ allSites k), F (x - v) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases h3 : x - v ∈ allSites k
          · rw [ite_eq_left h3]
          · rw [ite_eq_right h3]
            refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦
              ite_eq_right fun h4 ↦ h3 (mem_allSites.mpr fun m ↦ ?_)
            have h5 := (inBox_iff.mp h4).2.1 m
            push_cast at e1 e2 ⊢
            omega
        rw [h2]
        exact sum_comp_le (F := F) (φ := fun x ↦ x - v) (t := allSites k)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun x _ y _ h ↦ sub_left_injective h)
          fun y _ ↦ hF0 y
      refine le_trans ?_ (add_le_add le_rfl h1)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [hF]
      beta_reduce
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ν _ ↦ ?_
      by_cases h2 : μ < ν ∧ x μ < ((2 ^ (k + 3) : ℕ) : ℤ) ∧ x ν < ((2 ^ (k + 3) : ℕ) : ℤ)
      · rw [ite_eq_left h2, hud]
        by_cases h3 : InBox k 0 (x - v) μ ν
        · rw [ite_eq_left h3]
          exact le_add_of_nonneg_left (by
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl)
        · have h7 : ¬((∀ m, -((2 ^ k : ℕ) : ℤ) ≤ x m ∧ x m ≤ ((2 ^ k : ℕ) : ℤ)) ∧
              x μ < ((2 ^ k : ℕ) : ℤ) ∧ x ν < ((2 ^ k : ℕ) : ℤ)) := by
            intro h4
            have h5 : ∀ m, lo k 0 ≤ (x - v) m ∧ (x - v) m < lo k 0 + sd k 0 := fun m ↦ by
              have h5 := h4.1 m
              have h6 := hv' m
              rw [Pi.sub_apply]
              omega
            exact h3 (inBox_iff.mpr ⟨h2.1.ne, fun m ↦ ⟨(h5 m).1, (h5 m).2.le⟩, (h5 μ).2, (h5 ν).2⟩)
          rw [ite_eq_right h3, add_zero, defect_eq_of_not_in hout h2.1.ne h3, hbd,
            ite_eq_left ⟨h2, h7⟩]
      · rw [ite_eq_right h2]
        exact add_nonneg (by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl) (ite_sq_nonneg _ _)
    have hm : 0 ≤ min D (D ^ (4 / 5 : ℝ)) := le_min hD0 (Real.rpow_nonneg hD0 _)
    refine key.trans (add_le_add le_rfl (hEle.trans (mul_le_mul_of_nonneg_right ?_ hm)))
    have : 0 ≤ 1300 * C₁ + 1 := by positivity
    linarith
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 4 → ℤ, ∀ i, x₀ i = ((2 ^ k : ℕ) : ℤ) :=
      ⟨fun _ ↦ ((2 ^ k : ℕ) : ℤ), fun _ ↦ rfl⟩
    have hs0 : 0 ≤ s := (defect_nonneg b x₀ 0 1).trans (hs x₀ 0 1
      ⟨by decide, fun i ↦ by rw [hx₀ i, hT]; omega, by rw [hx₀ 0, hT]; omega,
        by rw [hx₀ 1, hT]; omega⟩ fun h ↦ (h.2.2.1.trans_eq (hx₀ 0).symm).false)
    have hbig : 0 ≤ 4194304 * C₁ ^ 2 * C₂ := by positivity
    by_cases h3 : InBox k 0 (x - v) μ ν
    · rw [hud]
      refine (mesh_small hC₁ hs0 hsh hhole (fun i _ y hy hsl α β hab ↦ ?_) h3).trans ?_
      · rw [defect_shiftField]
        have h4 : ∀ m, -(6 * ((2 ^ k : ℕ) : ℤ)) ≤ (y + v) m ∧ (y + v) m < 7 * ((2 ^ k : ℕ) : ℤ) :=
          fun m ↦ by
            have h5 := mem_allSites.mp hy m
            have h6 := hv' m
            rw [Pi.add_apply]
            omega
        refine hs (y + v) α β ⟨hab, fun m ↦ ?_, ?_, ?_⟩ fun h ↦ ?_
        · have h5 := h4 m
          rw [hT]
          push_cast at h5 ⊢
          omega
        · have h5 := h4 α
          rw [hT]
          push_cast at h5 ⊢
          omega
        · have h5 := h4 β
          rw [hT]
          push_cast at h5 ⊢
          omega
        · obtain ⟨m, h5⟩ := hsl
          have h6 := h.2.1 m
          have h7 := hv' m
          rw [Pi.add_apply] at h6
          omega
      · refine mul_le_mul_of_nonneg_right ?_ hs0
        linarith
    · have h7 : ¬BoxPlaq (2 ^ k) x μ ν := by
        intro h4
        have h5 : ∀ m, lo k 0 ≤ (x - v) m ∧ (x - v) m < lo k 0 + sd k 0 := fun m ↦ by
          have h5 := h4.2.1 m
          have h6 := hv' m
          rw [Pi.sub_apply]
          omega
        exact h3 (inBox_iff.mpr ⟨hx.1, fun m ↦ ⟨(h5 m).1, (h5 m).2.le⟩, (h5 μ).2, (h5 ν).2⟩)
      rw [hud, defect_eq_of_not_in hout hx.1 h3, hbd]
      refine (hs x μ ν hx h7).trans (le_mul_of_one_le_left hs0 ?_)
      have : 0 ≤ 1300 * C₁ := by positivity
      linarith

/-- **(9) `exists_filling_of_box`.** A FIELD OF SU(2) IS REFILLED IN A BOX AT THE COST OF ITS SHELL.
There is a number `C` such that every field of unit quaternions has, for every `k`, another one that
is equal to it on every link outside of the box of the half side `2 ^ (k + 3)` and on the links of
the boundary of this box, and for which the sum of the squares of the plaquettes in this box is at
most the old one without the part of the box of the half side `2 ^ k`, plus `C` times the smaller of
`D` and `D ^ (4 / 5)`, `D` the sum of the squares of the old plaquettes between the two boxes. -/
theorem exists_filling_of_box : ∃ C : ℝ, 0 < C ∧ ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ),
    UnitField b → ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
      (∀ x μ, ¬InnerLink (2 ^ (k + 3)) x μ → u x μ = b x μ) ∧
      boxEnergy u (2 ^ (k + 3)) ≤ boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) +
        C * min (boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k))
          ((boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k)) ^ (4 / 5 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_filling_of_box_small
  refine ⟨C, hC, fun b k hb ↦ ?_⟩
  obtain ⟨u, h1, h2, h3, -⟩ := h b k hb
  exact ⟨u, h1, h2, h3⟩

end

end Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D
