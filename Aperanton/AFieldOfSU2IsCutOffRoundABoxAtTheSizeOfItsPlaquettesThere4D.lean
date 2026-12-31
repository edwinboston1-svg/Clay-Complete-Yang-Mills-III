/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D

/-!
# A field of SU(2) is cut off round a box, at the size of its plaquettes there

Namespace `Aperanton.CutOffOfAFieldOfUnitQuaternions4D`.

## What it binds

Fields of unit quaternions on the links of `ℤ⁴`, the distance of a plaquette from the unit, the
boxes of root 2911 and the theorem on the boundary of one cube of root 2907. `BoxLink R` are the
links of the closed box `[-R, R]⁴`, `cutField R b` is the field `b` on them and the unit elsewhere.

## What it proves

1. THE CUT-OFF (`exists_cut_off`). There is a number `C` such that for every `k`, every `s ≥ 0` and
   every field `b` whose plaquettes in the box of the half side `2 ^ (k + 1)` and not in that of the
   half side `2 ^ k` are at most `s`, there is a field `u` with
   * `u = b` on every link of the box of the half side `2 ^ k`,
   * `u = 1` on every link other than the inner links of the box of the half side `2 ^ (k + 2)`,
   * plaquettes of at most `C s`, but for those in the box of the half side `2 ^ k`.
   Nothing is asked of `b` in this box, and `s` need not be small. `exists_cut_off_of_shell` is the
   same between the half sides `2 ^ k` and `2 ^ (k + 3)`.
2. THE FILLING OF ANY SET OF CELLS (`exists_refill_cells`). For every set `Q` of cells of a grid of
   the side `L` every field has another one with the same values on the links of all cells off `Q`
   and on the edges of all cells, whose plaquettes in a cell of `Q` are within `c D / L²` of the
   unit, for every `D` that bounds the products of the first field round the squares of the side `L`
   on the faces of the cell and `L²` times its plaquettes in the cell that belong to a cell off `Q`;
   `c` is a function of a bound of `D` alone.
3. ONE LAYER OF CELLS (`cut_rough`) and A FORM THAT FADES OUT (`cut_smooth`), the two cases of the
   theorem.

## The proof

The half side of the box is `T`. If `s T² ≥ 1`, let `L` be a side with `L² s` between a quarter
and one. The field that is `b` on the box of the half side `2 T` and the unit elsewhere has large
plaquettes on the boundary of this box alone, and one layer of cells of the side `L` there is
filled again: the products round squares are at most two, so the new plaquettes are at most a
number times `1 / L²`, that is, times `s`. If `s T² < 1`, a gauge makes the links of the boundary
of the box of the half side `2 T` trivial up to a number times `s T` (root 2907). In it these
links are the images of a form with small curl; the form is carried off the box along the map to
the nearest site, and is multiplied with a function that goes from one to zero over the distance
`2 T`. This adds a number times `s T / T`. In the case where the bound of the gauge is above one,
`s` itself is above a number, and the field cut off at once serves. The last gauge makes the field
trivial far from the box; a gauge on a lattice may jump, so it does nothing in the box.

## The row

Root 2911 keeps a field outside of a box and makes it small inside; here it is kept in a box and is
trivial outside.

## The constants at the values the hypotheses force

`C` is one number, free of `k`, of `s` and of the field. AGAINST THE QUANTITY IT STANDS BESIDE: the
layer between the two boxes holds a number times `T ^ 4` plaquettes, so its energy is at most a
number times `T ^ 4 s ^ 2`, the order of the energy that plaquettes of the size `s` have there.

## The controls

`s = 0`: a field that is flat round the box is cut off with no plaquette other than the unit off the
box; its charge in the box, if it has one, stays there. The forged claim asks the bound `C s` for
all plaquettes, those in the box among them, and is refuted by a field with one link away from the
unit at the origin.

## The field it works towards

The comparison of the weight of a level at two clean fields that agree off a region, which the
chance of a rough place at every outside asks: an outside with small plaquettes near the region is
replaced by a trivial one. With it the clean rings of a ladder of block steps, which the statement
on annulus orders (root 2371) and the second premise of the end theorem of SU(2) (root 2769) ask.

## The names it supplies

`InnerFace`; `innerFace_of_smallest`; `faceOf_smallest`; `refillIn`; `unit_refillIn`;
`refillIn_of_card_ne`; `refillIn_of_not_inner`; `refillIn_face`; `refillIn_eq_of_not_inner`;
`RefillsCells`; `exists_refill_cells`; `BoxLink`; `cutField`; `cutField_of_box`;
`cutField_of_not`; `unit_cutField`; `boxLink_mono`; `boxPlaq_mono`; `boxPlaq_links`;
`defect_congr_links`; `defect_of_one`; `square_le_two`; `defect_cut_in`; `defect_cut_away`;
`exists_side`; `cut_rough`; `clamp`; `clamp_mem`; `clamp_of_mem`; `clamp_of_not`; `clamp_succ`;
`clamp_stay`; `nearest`; `Moves`; `nearest_of_mem`; `nearest_next_of_moves`;
`nearest_next_of_not`; `excess`; `excess_nonneg`; `excess_of_mem`; `le_excess`;
`abs_excess_succ_le`; `fade`; `sum_excess_nonneg`; `sum_excess_next`; `fade_nonneg`;
`fade_le_one`; `fade_of_mem`; `Far`; `fade_of_far`; `fade_moves`; `abs_fade_sub_le`; `low`;
`low_apply`; `onWall_low`; `rimLink_iff`; `rimPlaq_of`; `boxPlaq_of_rimPlaq`; `out_or_rim`;
`norm_gauged`; `norm_gauged_sub_one`; `rimForm`; `rimForm_re`; `norm_rimForm_le`; `cay_rimForm`;
`norm_le_half`; `norm_le_of_add`; `norm_curl_rimForm_le`; `fadedForm`; `fadedForm_of_moves`;
`fadedForm_of_not`; `fadedForm_re`; `norm_fadedForm_le`; `norm_curl_fadedForm_le`; `outer`;
`cay_zero`; `norm_outer`; `outer_of_rim`; `outer_of_far`; `cutGauge`; `glued`; `glued_of_box`;
`glued_of_not`; `joined`; `cutGauge_of_far`; `cutGauge_of_not`; `norm_cutGauge`; `not_far`;
`cut_smooth`; `far_of_not_inner`; `exists_cut_off`; `exists_cut_off_of_shell`.

## The domain of the statements

Fields of unit quaternions on the links of `ℤ⁴`, every `k` and every `s ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.CutOffOfAFieldOfUnitQuaternions4D

open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D
open scoped Quaternion

noncomputable section

/-! ### 1. The cells of a set are filled, one dimension of their faces after the other -/

variable {C : ℝ → ℝ} {F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4} {b U W : Field4}
  {L n : ℕ} {z z' x : Fin 4 → ℤ} {S S' : Finset (Fin 4)} {μ ν : Fin 4} {Q : (Fin 4 → ℤ) → Prop}

/-- **(1) `InnerFace`.** All cells of the grid of the side `L` that hold the face `(z, S)` are cells
of the set `Q`; a cell is given by its lowest corner. -/
def InnerFace (Q : (Fin 4 → ℤ) → Prop) (L : ℕ) (z : Fin 4 → ℤ) (S : Finset (Fin 4)) : Prop :=
  ∀ w : Fin 4 → ℤ, (∀ i, (L : ℤ) ∣ w i) → FaceOf w L z S → Q w

/-- If all cells that hold the smallest face of a link are in the set, so are those that hold a face
with this link. -/
theorem innerFace_of_smallest (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i) (h : LinkIn z L S x μ)
    (hin : InnerFace Q L (corner L x) (freeAxes L x μ)) : InnerFace Q L z S := by
  intro w hw hf
  obtain ⟨h1, h2⟩ := corner_of_linkIn hL hz h
  refine hin w hw fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [h2 i hi]
    exact (hf i).1 (h1 hi)
  · have h3 := mt mem_freeAxes.mpr hi
    push Not at h3
    rw [corner_of_dvd h3.2]
    by_cases hS : i ∈ S
    · have h4 := h.site.1 i hS
      have h5 := (hf i).1 hS
      rcases eq_or_lt_of_le h4.1 with h6 | h6
      · exact Or.inl (h6.symm.trans h5)
      · have := add_le_of_dvd (hz i) h3.2 h6
        exact Or.inr (by omega)
    · rw [h.site.2 i hS]
      exact (hf i).2 hS

/-- A cell that holds a link holds the smallest face of the link. -/
theorem faceOf_smallest (hL : 0 < L) {w : Fin 4 → ℤ} (hw : ∀ i, (L : ℤ) ∣ w i)
    (h : LinkIn w L Finset.univ x μ) : FaceOf w L (corner L x) (freeAxes L x μ) := by
  obtain ⟨-, h2⟩ := corner_of_linkIn hL hw h
  refine fun i ↦ ⟨fun hi ↦ h2 i hi, fun hi ↦ ?_⟩
  have h3 := mt mem_freeAxes.mpr hi
  push Not at h3
  rw [corner_of_dvd h3.2]
  have h4 := h.site.1 i (Finset.mem_univ i)
  rcases eq_or_lt_of_le h4.1 with h6 | h6
  · exact Or.inl h6.symm
  · have := add_le_of_dvd (hw i) h3.2 h6
    exact Or.inr (by omega)

open scoped Classical in
/-- **(1) `refillIn`.** The field after the faces of `n` axes all of whose cells are in the set `Q`
have been filled. -/
def refillIn (F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4) (L : ℕ)
    (Q : (Fin 4 → ℤ) → Prop) (n : ℕ) (b : Field4) : Field4 := fun x μ ↦
  if (freeAxes L x μ).card = n ∧ InnerFace Q L (corner L x) (freeAxes L x μ) then
    F b (corner L x) (freeAxes L x μ) x μ else b x μ

theorem unit_refillIn (hF : Fills C L F) (hn : 2 ≤ n) (hb : UnitField b) :
    UnitField (refillIn F L Q n b) := by
  intro x μ
  rw [refillIn]
  split_ifs with h
  · exact hF.unit b _ _ hb (by rw [h.1]; exact hn) x μ
  · exact hb x μ

theorem refillIn_of_card_ne (h : (freeAxes L x μ).card ≠ n) : refillIn F L Q n b x μ = b x μ := by
  rw [refillIn]
  exact ite_eq_right fun h' ↦ h h'.1

theorem refillIn_of_not_inner (h : ¬InnerFace Q L (corner L x) (freeAxes L x μ)) :
    refillIn F L Q n b x μ = b x μ := by
  rw [refillIn]
  exact ite_eq_right fun h' ↦ h h'.2

theorem refillIn_face (hF : Fills C L F) (hb : UnitField b) (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i)
    (hn : 2 ≤ n) (hS : S.card = n) (hin : InnerFace Q L z S) (h : LinkIn z L S x μ) :
    refillIn F L Q n b x μ = F b z S x μ := by
  by_cases hw : ∃ i ∈ S, i ≠ μ ∧ OnWall z L x i
  · rw [hF.rim b z S hb (by rw [hS]; exact hn) x μ ⟨h, hw⟩]
    obtain ⟨i, hi, hiμ, hwi⟩ := hw
    refine refillIn_of_card_ne (ne_of_lt ?_)
    rw [← hS]
    refine Finset.card_lt_card ⟨(corner_of_linkIn hL hz h).1, fun h' ↦ ?_⟩
    rcases mem_freeAxes.mp (h' hi) with h1 | h1
    · exact hiμ h1
    · exact h1 (dvd_of_onWall hz hwi)
  · obtain ⟨h1, h2⟩ := smallest_of_interior hL hz h hw
    rw [refillIn, h1, h2]
    exact ite_eq_left ⟨hS, hin⟩

theorem refillIn_eq_of_not_inner (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i) (hin : ¬InnerFace Q L z S)
    (h : LinkIn z L S x μ) : refillIn F L Q n b x μ = b x μ :=
  refillIn_of_not_inner fun h' ↦ hin (innerFace_of_smallest hL hz h h')

/-- **(1) `RefillsCells`.** The function `c` serves for the filling of the cells of any set `Q` of
cells of the side `L`: every field has another one with the same values on the links of all cells
that are not in `Q` and on the edges of all cells, whose plaquettes in a cell of `Q` are within
`c D₀ · D / L²` of the unit for every `D ≤ D₀` that bounds the products of the first field round the
squares of the side `L` on the faces of this cell, and `L²` times those of its plaquettes in this
cell that belong to a cell outside of `Q`. -/
def RefillsCells (c : ℝ → ℝ) : Prop := (∀ D, 1 ≤ c D) ∧
    ∀ (b : Field4) (L : ℕ) (Q : (Fin 4 → ℤ) → Prop), UnitField b → 0 < L →
      ∃ W : Field4, UnitField W ∧
        (∀ w : Fin 4 → ℤ, (∀ i, (L : ℤ) ∣ w i) → ¬Q w → ∀ x μ, LinkIn w L Finset.univ x μ →
          W x μ = b x μ) ∧
        (∀ x μ, (∀ i, i ≠ μ → (L : ℤ) ∣ x i) → W x μ = b x μ) ∧
        ∀ (D₀ D : ℝ) (z : Fin 4 → ℤ), 0 ≤ D → D ≤ D₀ → (∀ i, (L : ℤ) ∣ z i) → Q z →
          (∀ z' i k, i ≠ k → FaceOf z L z' {i, k} → square b L z' i k ≤ D) →
          (∀ w : Fin 4 → ℤ, (∀ i, (L : ℤ) ∣ w i) → ¬Q w → ∀ x μ ν, PlaqIn z L Finset.univ x μ ν →
            PlaqIn w L Finset.univ x μ ν → defect b x μ ν ≤ D / L ^ 2) →
          ∀ x μ ν, PlaqIn z L Finset.univ x μ ν → defect W x μ ν ≤ c D₀ * (D / L ^ 2)

/-- **(1) `exists_refill_cells`.** THE FILLING OF THE CELLS OF A SET, with a function `c` that sees
neither the field nor the side nor the set. -/
theorem exists_refill_cells : ∃ c : ℝ → ℝ, RefillsCells c := by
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
  intro b L Q hb hL
  have hF : Fills C L fun b z S ↦ f b z L S :=
    ⟨fun b z S hb hS ↦ hf1 b z L S hb hL hS (hcard4 S),
      fun b z S hb hS ↦ hf2 b z L S hb hL hS (hcard4 S),
      fun b z S hb hS ↦ hf3 b z L S hb hL hS (hcard4 S)⟩
  set F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4 := fun b z S ↦ f b z L S with hFd
  set W₂ := refillIn F L Q 2 b with hW₂
  set W₃ := refillIn F L Q 3 W₂ with hW₃
  have hu₂ : UnitField W₂ := unit_refillIn hF le_rfl hb
  have hu₃ : UnitField W₃ := unit_refillIn hF (by norm_num) hu₂
  refine ⟨refillIn F L Q 4 W₃, unit_refillIn hF (by norm_num) hu₃, fun w hw hQ x μ h ↦ ?_,
    fun x μ h ↦ ?_, ?_⟩
  · have h1 : ¬InnerFace Q L (corner L x) (freeAxes L x μ) := fun h' ↦
      hQ (h' w hw (faceOf_smallest hL hw h))
    rw [refillIn_of_not_inner h1, hW₃, refillIn_of_not_inner h1, hW₂, refillIn_of_not_inner h1]
  · have h1 : freeAxes L x μ = {μ} := by
      ext i
      rw [mem_freeAxes, Finset.mem_singleton]
      refine ⟨fun h' ↦ ?_, Or.inl⟩
      by_contra hi
      exact (h'.resolve_left hi) (h i hi)
    have h2 : ∀ n, 2 ≤ n → (freeAxes L x μ).card ≠ n := fun n hn ↦ by
      rw [h1, Finset.card_singleton]
      omega
    rw [refillIn_of_card_ne (h2 4 (by norm_num)), hW₃, refillIn_of_card_ne (h2 3 (by norm_num)),
      hW₂, refillIn_of_card_ne (h2 2 le_rfl)]
  intro D₀ D z hD hDD hz hQz hsq hrim
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hD₀ : 0 ≤ D₀ := hD.trans hDD
  have hDL : 0 ≤ D / (L : ℝ) ^ 2 := by positivity
  have hk₂0 : 0 ≤ k₂ D₀ := zero_le_one.trans (hk₂1 D₀)
  have hk₃0 : 0 ≤ k₃ D₀ := zero_le_one.trans (hk₃1 D₀)
  -- the plaquettes of a face of the cell that is not inner
  have hout : ∀ {z' S'}, FaceOf z L z' S' → ¬InnerFace Q L z' S' → ∀ {x μ ν},
      PlaqIn z' L S' x μ ν → defect b x μ ν ≤ D / L ^ 2 := by
    intro z' S' hf hin x μ ν hp
    rw [InnerFace] at hin
    push Not at hin
    obtain ⟨w, hw, hfw, hQ⟩ := hin
    exact hrim w hw hQ x μ ν (hf.plaq hp) (hfw.plaq hp)
  -- the faces of two axes
  have claim2 : ∀ z' S', S'.card = 2 → FaceOf z L z' S' → ∀ x μ ν, PlaqIn z' L S' x μ ν →
      defect W₂ x μ ν ≤ k₂ D₀ * D / L ^ 2 := by
    intro z' S' hS' hf x μ ν hp
    have hz' := hf.dvd hz
    have hone : D / (L : ℝ) ^ 2 ≤ k₂ D₀ * D / L ^ 2 := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left hDL (hk₂1 D₀)
    by_cases hin : InnerFace Q L z' S'
    · rw [defect_congr hp fun x μ h ↦ refillIn_face hF hb hL hz' le_rfl hS' hin h]
      have h1 : FillData b z' L S' D := by
        refine ⟨fun x μ ν h ↦ ?_, fun _ i hi k hk hik ↦ ?_⟩
        · exfalso
          obtain ⟨hq, i, hi, hiμ, hiν, _⟩ := h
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
          exact hsq z' i k hik (by rw [h2]; exact hf)
      refine (hF.size b z' S' hb hS'.ge D hD h1 x μ ν hp).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ((hCm hDD).trans (le_max_right _ _)) hDL
    · rw [defect_congr hp fun x μ h ↦ refillIn_eq_of_not_inner hL hz' hin h]
      exact (hout hf hin hp).trans hone
  -- the faces of three axes
  have hD2 : 0 ≤ k₂ D₀ * D := by positivity
  have hD2E : k₂ D₀ * D ≤ E₂ D₀ := mul_le_mul_of_nonneg_left hDD hk₂0
  have claim3 : ∀ z' S', S'.card = 3 → FaceOf z L z' S' → ∀ x μ ν, PlaqIn z' L S' x μ ν →
      defect W₃ x μ ν ≤ k₃ D₀ * (k₂ D₀ * D) / L ^ 2 := by
    intro z' S' hS' hf x μ ν hp
    have hz' := hf.dvd hz
    have hD2L : 0 ≤ k₂ D₀ * D / (L : ℝ) ^ 2 := by positivity
    by_cases hin : InnerFace Q L z' S'
    · rw [defect_congr hp fun x μ h ↦ refillIn_face hF hu₂ hL hz' (by norm_num) hS' hin h]
      have h1 : FillData W₂ z' L S' (k₂ D₀ * D) := by
        refine ⟨fun x μ ν h ↦ ?_, fun h ↦ absurd (hS'.symm.trans h) (by norm_num)⟩
        obtain ⟨i, hi, h2, h3⟩ := hf.wall h
        exact claim2 _ _ (by rw [Finset.card_erase_of_mem hi, hS']) h2 x μ ν h3
      refine (hF.size W₂ z' S' hu₂ (by omega) _ hD2 h1 x μ ν hp).trans ?_
      rw [mul_div_assoc (k₃ D₀)]
      exact mul_le_mul_of_nonneg_right ((hCm hD2E).trans (le_max_right _ _)) hD2L
    · rw [defect_congr hp fun x μ h ↦ (refillIn_eq_of_not_inner hL hz' hin h).trans
        (refillIn_eq_of_not_inner hL hz' hin h)]
      refine (hout hf hin hp).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      calc D ≤ k₂ D₀ * D := le_mul_of_one_le_left hD (hk₂1 D₀)
        _ ≤ k₃ D₀ * (k₂ D₀ * D) := le_mul_of_one_le_left hD2 (hk₃1 D₀)
  -- the cell
  intro x μ ν hp
  have hD3 : 0 ≤ k₃ D₀ * (k₂ D₀ * D) := by positivity
  have hD3E : k₃ D₀ * (k₂ D₀ * D) ≤ E₃ D₀ := mul_le_mul_of_nonneg_left hD2E hk₃0
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by rw [Finset.card_univ, Fintype.card_fin]
  have hin : InnerFace Q L z Finset.univ := fun w _ hf ↦ by
    have h1 : z = w := funext fun i ↦ (hf i).1 (Finset.mem_univ i)
    rwa [← h1]
  have hself : FaceOf z L z Finset.univ := fun i ↦
    ⟨fun _ ↦ rfl, fun hi ↦ absurd (Finset.mem_univ i) hi⟩
  rw [defect_congr hp fun x μ h ↦ refillIn_face hF hu₃ hL hz (by norm_num) hcard hin h]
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

/-! ### 2. The field in a box, the unit field outside of it -/

/-- **(2) `BoxLink`.** The link lies in the closed box of the half side `R` round the origin. -/
def BoxLink (R : ℕ) (x : Fin 4 → ℤ) (μ : Fin 4) : Prop :=
  (∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) ∧ x μ < R

open scoped Classical in
/-- **(2) `cutField`.** The field `b` on the links of the closed box, the unit on all others. -/
def cutField (R : ℕ) (b : Field4) (x : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  if BoxLink R x μ then b x μ else 1

variable {R T : ℕ} {s : ℝ}

theorem cutField_of_box (h : BoxLink R x μ) : cutField R b x μ = b x μ := by
  rw [cutField]
  exact ite_eq_left h

theorem cutField_of_not (h : ¬BoxLink R x μ) : cutField R b x μ = 1 := by
  rw [cutField]
  exact ite_eq_right h

theorem unit_cutField (R : ℕ) (hb : UnitField b) : UnitField (cutField R b) := by
  intro x μ
  rw [cutField]
  split_ifs
  · exact hb x μ
  · exact norm_one

theorem boxLink_mono {R' : ℕ} (h : R ≤ R') (hl : BoxLink R x μ) : BoxLink R' x μ := by
  have h' : (R : ℤ) ≤ R' := by exact_mod_cast h
  refine ⟨fun i ↦ ?_, hl.2.trans_le h'⟩
  have := hl.1 i
  exact ⟨by omega, by omega⟩

theorem boxPlaq_mono {R' : ℕ} (h : R ≤ R') (hp : BoxPlaq R x μ ν) : BoxPlaq R' x μ ν := by
  have h' : (R : ℤ) ≤ R' := by exact_mod_cast h
  refine ⟨hp.1, fun i ↦ ?_, hp.2.2.1.trans_le h', hp.2.2.2.trans_le h'⟩
  have := hp.2.1 i
  exact ⟨by omega, by omega⟩

/-- The four links of a plaquette of a box lie in the box. -/
theorem boxPlaq_links (h : BoxPlaq R x μ ν) : BoxLink R x μ ∧ BoxLink R (next x μ) ν ∧
    BoxLink R x ν ∧ BoxLink R (next x ν) μ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ∀ κ : Fin 4, x κ < R → ∀ i, -(R : ℤ) ≤ next x κ i ∧ next x κ i ≤ R := by
    intro κ hκ i
    have h6 := h2 i
    by_cases hi : i = κ
    · rw [hi, next_self]
      rw [hi] at h6
      exact ⟨by omega, by omega⟩
    · rw [next_ne _ hi]
      exact h6
  refine ⟨⟨h2, h3⟩, ⟨h5 μ h3, ?_⟩, ⟨h2, h4⟩, ⟨h5 ν h4, ?_⟩⟩
  · rw [next_ne _ h1.symm]
    exact h4
  · rw [next_ne _ h1]
    exact h3

/-- A plaquette reads its four links. -/
theorem defect_congr_links {b b' : Field4} (h1 : b x μ = b' x μ)
    (h2 : b (next x μ) ν = b' (next x μ) ν) (h3 : b x ν = b' x ν)
    (h4 : b (next x ν) μ = b' (next x ν) μ) : defect b x μ ν = defect b' x μ ν := by
  rw [defect, defect, h1, h2, h3, h4]

theorem defect_of_one {b : Field4} (h1 : b x μ = 1) (h2 : b (next x μ) ν = 1) (h3 : b x ν = 1)
    (h4 : b (next x ν) μ = 1) : defect b x μ ν = 0 := by
  rw [defect, h1, h2, h3, h4, sub_self, norm_zero]

theorem square_le_two (hb : UnitField b) (L : ℕ) (z : Fin 4 → ℤ) (i k : Fin 4) :
    square b L z i k ≤ 2 := by
  rw [square]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_run hb, norm_run hb, norm_run hb, norm_run hb]
  norm_num

/-- In a cell that lies in the box the cut field is the old one. -/
theorem defect_cut_in {w : Fin 4 → ℤ} (hin : ∀ i, -(2 * (T : ℤ)) ≤ w i ∧ w i + L ≤ 2 * T)
    (hp : PlaqIn w L Finset.univ x μ ν) :
    BoxPlaq (2 * T) x μ ν ∧ defect (cutField (2 * T) b) x μ ν = defect b x μ ν := by
  obtain ⟨h1, h2, h3, h4⟩ := plaqIn_univ_iff.mp hp
  have h5 : BoxPlaq (2 * T) x μ ν := by
    have h6 := hin μ
    have h7 := hin ν
    refine ⟨h1, fun i ↦ ?_, by push_cast; omega, by push_cast; omega⟩
    have h8 := hin i
    have h9 := h2 i
    push_cast
    exact ⟨by omega, by omega⟩
  obtain ⟨e1, e2, e3, e4⟩ := boxPlaq_links h5
  exact ⟨h5, defect_congr_links (cutField_of_box e1) (cutField_of_box e2) (cutField_of_box e3)
    (cutField_of_box e4)⟩

/-- In a cell that does not meet the box the cut field is the unit. -/
theorem defect_cut_away {w : Fin 4 → ℤ} {i : Fin 4}
    (hi : 2 * (T : ℤ) < w i ∨ w i + L < -(2 * (T : ℤ)))
    (hp : PlaqIn w L Finset.univ x μ ν) : defect (cutField (2 * T) b) x μ ν = 0 := by
  have h1 : ∀ y κ, LinkIn w L Finset.univ y κ → cutField (2 * T) b y κ = 1 := by
    intro y κ hy
    refine cutField_of_not fun h2 ↦ ?_
    have h3 := h2.1 i
    have h4 := hy.site.1 i (Finset.mem_univ i)
    push_cast at h3
    omega
  obtain ⟨h2, h3, h4, h5⟩ := hp.links
  exact defect_of_one (h1 _ _ h2) (h1 _ _ h3) (h1 _ _ h4) (h1 _ _ h5)

/-- A side of the form `2 ^ n` at which a size is neither above one nor below a quarter. -/
theorem exists_side (hs : s ≤ 1) (k : ℕ) (h : 1 ≤ ((2 : ℝ) ^ k) ^ 2 * s) :
    ∃ n ≤ k, ((2 : ℝ) ^ n) ^ 2 * s ≤ 1 ∧ 1 ≤ 4 * (((2 : ℝ) ^ n) ^ 2 * s) := by
  induction k with
  | zero =>
    rw [pow_zero, one_pow, one_mul] at h
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [pow_zero, one_pow, one_mul]
      exact hs
    · rw [pow_zero, one_pow, one_mul]
      linarith
  | succ k ih =>
    by_cases h1 : 1 ≤ ((2 : ℝ) ^ k) ^ 2 * s
    · obtain ⟨n, hn, h2⟩ := ih h1
      exact ⟨n, hn.trans k.le_succ, h2⟩
    · push Not at h1
      refine ⟨k, k.le_succ, h1.le, ?_⟩
      have e : ((2 : ℝ) ^ (k + 1)) ^ 2 * s = 4 * (((2 : ℝ) ^ k) ^ 2 * s) := by ring
      rwa [e] at h

/-- **(2) `cut_rough`.** A FIELD IS CUT OFF BY ONE LAYER OF CELLS, when the plaquettes `s` round the
box are not small against the square of its side: `L` is a side with `L² s` between a quarter and
one. The new field is the old one in the box of the half side `T` and the unit field off the box of
the half side `4 T`, and its plaquettes off the box are at most a number times `s`. -/
theorem cut_rough {c : ℝ → ℝ} (hc : RefillsCells c) (hb : UnitField b) (hL : 0 < L) (hT : 0 < T)
    (hLT : L ∣ T) (h1 : (L : ℝ) ^ 2 * s ≤ 1) (h2 : 1 ≤ 4 * ((L : ℝ) ^ 2 * s))
    (h : ∀ x μ ν, BoxPlaq (2 * T) x μ ν → ¬BoxPlaq T x μ ν → defect b x μ ν ≤ s) :
    ∃ u : Field4, UnitField u ∧ (∀ x μ, BoxLink T x μ → u x μ = b x μ) ∧
      (∀ x μ, (∃ i, x i ≤ -(4 * (T : ℤ)) ∨ 4 * (T : ℤ) ≤ x i) → u x μ = 1) ∧
      ∀ x μ ν, ¬BoxPlaq T x μ ν → defect u x μ ν ≤ (1 + 8 * c 2) * s := by
  have hLT' : (L : ℤ) ≤ T := by exact_mod_cast Nat.le_of_dvd hT hLT
  have hTz : (0 : ℤ) < T := by exact_mod_cast hT
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hc1 : 1 ≤ c 2 := hc.1 2
  have hs0 : 0 ≤ s := by
    by_contra h'
    push Not at h'
    have := mul_nonpos_of_nonneg_of_nonpos hLr.le h'.le
    linarith
  have hsL : s ≤ 2 / (L : ℝ) ^ 2 := by
    rw [le_div_iff₀ hLr, mul_comm]
    linarith
  have hLs : 2 / (L : ℝ) ^ 2 ≤ 8 * s := by
    rw [div_le_iff₀ hLr]
    linarith
  have hL2T : (L : ℤ) ∣ 2 * (T : ℤ) := Dvd.dvd.mul_left (by exact_mod_cast hLT) 2
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin 4 → ℤ) → Prop, ∀ w, Q w ↔
      (∃ i, 2 * (T : ℤ) ≤ w i ∨ w i + L ≤ -(2 * (T : ℤ))) ∧
        ∀ i, w i ≤ 2 * T ∧ -(2 * (T : ℤ)) ≤ w i + L := ⟨_, fun _ ↦ Iff.rfl⟩
  have hcell : ∀ w : Fin 4 → ℤ, (∀ i, (L : ℤ) ∣ w i) → ¬Q w →
      (∀ i, -(2 * (T : ℤ)) ≤ w i ∧ w i + L ≤ 2 * T) ∨
        ∃ i, 2 * (T : ℤ) < w i ∨ w i + L < -(2 * (T : ℤ)) := by
    intro w hw hQw
    rw [hQ] at hQw
    by_cases h3 : ∃ i, 2 * (T : ℤ) ≤ w i ∨ w i + L ≤ -(2 * (T : ℤ))
    · right
      by_contra h4
      push Not at h4
      exact hQw ⟨h3, h4⟩
    · left
      push Not at h3
      intro i
      obtain ⟨h4, h5⟩ := h3 i
      have h6 := add_le_of_dvd (hw i) hL2T h4
      have h7 := add_le_of_dvd (dvd_neg.mpr hL2T) (dvd_add (hw i) dvd_rfl) h5
      exact ⟨by omega, by omega⟩
  obtain ⟨W, hW, hW1, -, hW3⟩ := hc.2 (cutField (2 * T) b) L Q (unit_cutField _ hb) hL
  have hlink : ∀ x μ, LinkIn (corner L x) L Finset.univ x μ := fun x μ ↦
    ⟨Finset.mem_univ _, ⟨fun i _ ↦ ⟨corner_le hL x i, (lt_corner_add hL x i).le⟩, fun i hi ↦
      absurd (Finset.mem_univ i) hi⟩, lt_corner_add hL x μ⟩
  refine ⟨W, hW, fun x μ hx ↦ ?_, fun x μ hx ↦ ?_, fun x μ ν hx ↦ ?_⟩
  · -- the box
    have h3 : ¬Q (corner L x) := by
      rw [hQ]
      rintro ⟨⟨i, hi⟩, -⟩
      have h4 := corner_le hL x i
      have h5 := lt_corner_add hL x i
      have h6 := hx.1 i
      omega
    rw [hW1 _ (corner_dvd L x) h3 x μ (hlink x μ)]
    exact cutField_of_box (boxLink_mono (by omega) hx)
  · -- the outside
    obtain ⟨i, hi⟩ := hx
    have h4 := corner_le hL x i
    have h5 := lt_corner_add hL x i
    have h3 : ¬Q (corner L x) := by
      rw [hQ]
      rintro ⟨-, h6⟩
      have h7 := h6 i
      omega
    rw [hW1 _ (corner_dvd L x) h3 x μ (hlink x μ)]
    refine cutField_of_not fun h6 ↦ ?_
    have h7 := h6.1 i
    push_cast at h7
    omega
  · -- the plaquettes
    have hsC : s ≤ (1 + 8 * c 2) * s := le_mul_of_one_le_left hs0 (by linarith)
    by_cases hne : μ = ν
    · rw [hne, defect_self]
      exact hs0.trans hsC
    have hp : PlaqIn (corner L x) L Finset.univ x μ ν := plaqIn_univ_iff.mpr ⟨hne, fun i ↦
      ⟨corner_le hL x i, (lt_corner_add hL x i).le⟩, lt_corner_add hL x μ, lt_corner_add hL x ν⟩
    by_cases hQz : Q (corner L x)
    · refine (hW3 2 2 (corner L x) zero_le_two le_rfl (corner_dvd L x) hQz
        (fun z' i k _ _ ↦ square_le_two (unit_cutField _ hb) L z' i k) ?_ x μ ν hp).trans ?_
      · intro w hw hQw y κ κ' hp1 hp2
        rcases hcell w hw hQw with hin | ⟨i, hi⟩
        · obtain ⟨h3, h4⟩ := defect_cut_in (b := b) hin hp2
          rw [h4]
          refine (h y κ κ' h3 fun h5 ↦ ?_).trans hsL
          obtain ⟨⟨i, hi⟩, -⟩ := (hQ _).mp hQz
          have h6 := h5.2.1 i
          have h7 := hp1.site.1 i (Finset.mem_univ i)
          omega
        · rw [defect_cut_away hi hp2]
          positivity
      · calc c 2 * (2 / (L : ℝ) ^ 2) ≤ c 2 * (8 * s) :=
              mul_le_mul_of_nonneg_left hLs (by linarith)
          _ ≤ (1 + 8 * c 2) * s := by linarith
    · rw [defect_congr hp fun y κ hy ↦ hW1 _ (corner_dvd L x) hQz y κ hy]
      rcases hcell _ (corner_dvd L x) hQz with hin | ⟨i, hi⟩
      · obtain ⟨h3, h4⟩ := defect_cut_in (b := b) hin hp
        rw [h4]
        exact (h x μ ν h3 hx).trans hsC
      · rw [defect_cut_away hi hp]
        exact hs0.trans hsC

/-! ### 3. The nearest site of a box, and a function that fades out -/

/-- **(3) `clamp`.** The number of `[-R, R]` nearest to `t`. -/
def clamp (R : ℕ) (t : ℤ) : ℤ := max (-(R : ℤ)) (min t R)

theorem clamp_mem (R : ℕ) (t : ℤ) : -(R : ℤ) ≤ clamp R t ∧ clamp R t ≤ R := by
  unfold clamp
  exact ⟨by omega, by omega⟩

theorem clamp_of_mem {t : ℤ} (h1 : -(R : ℤ) ≤ t) (h2 : t ≤ R) : clamp R t = t := by
  unfold clamp
  omega

theorem clamp_of_not {t : ℤ} (h : ¬(-(R : ℤ) ≤ t ∧ t ≤ R)) :
    clamp R t = -(R : ℤ) ∨ clamp R t = R := by
  unfold clamp
  omega

theorem clamp_succ {t : ℤ} (h1 : -(R : ℤ) ≤ t) (h2 : t < R) :
    clamp R (t + 1) = clamp R t + 1 := by
  unfold clamp
  omega

theorem clamp_stay {t : ℤ} (h : ¬(-(R : ℤ) ≤ t ∧ t < R)) : clamp R (t + 1) = clamp R t := by
  unfold clamp
  omega

/-- **(3) `nearest`.** The site of the box of the half side `R` nearest to `x`. -/
def nearest (R : ℕ) (x : Fin 4 → ℤ) (i : Fin 4) : ℤ := clamp R (x i)

/-- **(3) `Moves`.** The nearest site moves along the link at `x` in the direction `μ`. -/
def Moves (R : ℕ) (x : Fin 4 → ℤ) (μ : Fin 4) : Prop := -(R : ℤ) ≤ x μ ∧ x μ < R

theorem nearest_of_mem (h : ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) : nearest R x = x := by
  funext i
  exact clamp_of_mem (h i).1 (h i).2

theorem nearest_next_of_moves (h : Moves R x μ) :
    nearest R (next x μ) = next (nearest R x) μ := by
  funext i
  by_cases hi : i = μ
  · rw [hi, next_self, nearest, nearest, next_self]
    exact clamp_succ h.1 h.2
  · rw [next_ne _ hi, nearest, nearest, next_ne _ hi]

theorem nearest_next_of_not (h : ¬Moves R x μ) : nearest R (next x μ) = nearest R x := by
  funext i
  by_cases hi : i = μ
  · rw [hi, nearest, nearest, next_self]
    exact clamp_stay h
  · rw [nearest, nearest, next_ne _ hi]

/-- **(3) `excess`.** How far a number lies beyond `[-R, R]`. -/
def excess (R : ℕ) (t : ℤ) : ℤ := max 0 (max (t - R) (-t - R))

theorem excess_nonneg (R : ℕ) (t : ℤ) : 0 ≤ excess R t := by
  unfold excess
  omega

theorem excess_of_mem {t : ℤ} (h1 : -(R : ℤ) ≤ t) (h2 : t ≤ R) : excess R t = 0 := by
  unfold excess
  omega

theorem le_excess {t : ℤ} (h : t ≤ -(2 * (R : ℤ)) ∨ 2 * (R : ℤ) ≤ t) : (R : ℤ) ≤ excess R t := by
  unfold excess
  omega

theorem abs_excess_succ_le (R : ℕ) (t : ℤ) : |excess R (t + 1) - excess R t| ≤ 1 := by
  rw [abs_le]
  unfold excess
  exact ⟨by omega, by omega⟩

/-- **(3) `fade`.** A function that is one on the box of the half side `R`, zero off the box of the
half side `2 R`, and changes by at most `1 / R` along a link. -/
def fade (R : ℕ) (x : Fin 4 → ℤ) : ℝ := max (1 - (∑ i, (excess R (x i) : ℝ)) / R) 0

theorem sum_excess_nonneg (R : ℕ) (x : Fin 4 → ℤ) : 0 ≤ ∑ i, (excess R (x i) : ℝ) :=
  Finset.sum_nonneg fun i _ ↦ by exact_mod_cast excess_nonneg R (x i)

theorem sum_excess_next (R : ℕ) (x : Fin 4 → ℤ) (μ : Fin 4) : ∑ i, (excess R (next x μ i) : ℝ) =
    ∑ i, (excess R (x i) : ℝ) + ((excess R (x μ + 1) : ℝ) - (excess R (x μ) : ℝ)) := by
  have h1 : ∑ i, (excess R (next x μ i) : ℝ) =
      (excess R (next x μ μ) : ℝ) + ∑ i ∈ Finset.univ.erase μ, (excess R (next x μ i) : ℝ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ μ)).symm
  have h2 : ∑ i, (excess R (x i) : ℝ) =
      (excess R (x μ) : ℝ) + ∑ i ∈ Finset.univ.erase μ, (excess R (x i) : ℝ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ μ)).symm
  have h3 : ∑ i ∈ Finset.univ.erase μ, (excess R (next x μ i) : ℝ) =
      ∑ i ∈ Finset.univ.erase μ, (excess R (x i) : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [next_ne _ (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, h3, next_self]
  ring

theorem fade_nonneg (R : ℕ) (x : Fin 4 → ℤ) : 0 ≤ fade R x := le_max_right _ _

theorem fade_le_one (R : ℕ) (x : Fin 4 → ℤ) : fade R x ≤ 1 := by
  rw [fade]
  refine max_le ?_ zero_le_one
  have h : 0 ≤ (∑ i, (excess R (x i) : ℝ)) / R :=
    div_nonneg (sum_excess_nonneg R x) (Nat.cast_nonneg R)
  linarith

theorem fade_of_mem (h : ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) : fade R x = 1 := by
  have h1 : ∑ i, (excess R (x i) : ℝ) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [excess_of_mem (h i).1 (h i).2, Int.cast_zero]
  rw [fade, h1, zero_div, sub_zero]
  exact max_eq_left zero_le_one

/-- **(3) `Far`.** The site lies off the inside of the box of twice the half side `R`. -/
def Far (R : ℕ) (x : Fin 4 → ℤ) : Prop := ∃ i, x i ≤ -(2 * (R : ℤ)) ∨ 2 * (R : ℤ) ≤ x i

theorem fade_of_far (hR : 0 < R) (h : Far R x) : fade R x = 0 := by
  obtain ⟨i, hi⟩ := h
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : (R : ℝ) ≤ ∑ i, (excess R (x i) : ℝ) := by
    have h2 : (R : ℝ) ≤ (excess R (x i) : ℝ) := by exact_mod_cast le_excess hi
    exact h2.trans (Finset.single_le_sum (f := fun i ↦ (excess R (x i) : ℝ))
      (fun j _ ↦ by exact_mod_cast excess_nonneg R (x j)) (Finset.mem_univ i))
  rw [fade]
  refine max_eq_right ?_
  rw [sub_nonpos, le_div_iff₀ hR', one_mul]
  exact h1

theorem fade_moves (h : Moves R x μ) : fade R (next x μ) = fade R x := by
  have h1 : excess R (x μ) = 0 := excess_of_mem h.1 h.2.le
  have h2 : excess R (x μ + 1) = 0 := by
    have h3 := h.1
    have h4 := h.2
    exact excess_of_mem (by omega) (by omega)
  rw [fade, fade, sum_excess_next, h1, h2, Int.cast_zero, sub_zero, add_zero]

theorem abs_fade_sub_le (hR : 0 < R) (x : Fin 4 → ℤ) (μ : Fin 4) :
    |fade R x - fade R (next x μ)| ≤ 1 / R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h : |(excess R (x μ + 1) : ℝ) - (excess R (x μ) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_excess_succ_le R (x μ)
  rw [fade, fade]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sum_excess_next, sub_sub_sub_cancel_left, ← sub_div, add_sub_cancel_left, abs_div,
    abs_of_pos hR']
  exact div_le_div_of_nonneg_right h hR'.le

/-! ### 4. The boundary of the box, and the coordinates of its links in a gauge -/

/-- **(4) `low`.** The lowest corner of the box of the half side `R`. -/
def low (R : ℕ) : Fin 4 → ℤ := fun _ ↦ -(R : ℤ)

theorem low_apply (R : ℕ) (i : Fin 4) : low R i = -(R : ℤ) := rfl

theorem onWall_low {i : Fin 4} : OnWall (low R) (2 * R) x i ↔ x i = -(R : ℤ) ∨ x i = R := by
  rw [OnWall, low_apply]
  push_cast
  omega

theorem rimLink_iff : RimLink (low R) (2 * R) Finset.univ x μ ↔
    BoxLink R x μ ∧ ∃ i, i ≠ μ ∧ (x i = -(R : ℤ) ∨ x i = R) := by
  constructor
  · rintro ⟨h, i, -, hi, hw⟩
    refine ⟨⟨fun j ↦ ?_, ?_⟩, i, hi, onWall_low.mp hw⟩
    · have h1 := h.site.1 j (Finset.mem_univ j)
      rw [low_apply] at h1
      push_cast at h1
      exact ⟨by omega, by omega⟩
    · have h1 := h.room
      rw [low_apply] at h1
      push_cast at h1
      omega
  · rintro ⟨h, i, hi, hw⟩
    refine ⟨⟨Finset.mem_univ μ, ⟨fun j _ ↦ ?_, fun j hj ↦ absurd (Finset.mem_univ j) hj⟩, ?_⟩, i,
      Finset.mem_univ i, hi, onWall_low.mpr hw⟩
    · have h1 := h.1 j
      rw [low_apply]
      push_cast
      exact ⟨by omega, by omega⟩
    · have h1 := h.2
      rw [low_apply]
      push_cast
      omega

theorem rimPlaq_of (h : BoxPlaq R x μ ν) {i : Fin 4} (h1 : i ≠ μ) (h2 : i ≠ ν)
    (hw : x i = -(R : ℤ) ∨ x i = R) : RimPlaq (low R) (2 * R) Finset.univ x μ ν := by
  refine ⟨plaqIn_univ_iff.mpr ⟨h.1, fun j ↦ ?_, ?_, ?_⟩, i, Finset.mem_univ i, h1, h2,
    onWall_low.mpr hw⟩
  · have h3 := h.2.1 j
    rw [low_apply]
    push_cast
    exact ⟨by omega, by omega⟩
  · have h3 := h.2.2.1
    rw [low_apply]
    push_cast
    omega
  · have h3 := h.2.2.2
    rw [low_apply]
    push_cast
    omega

theorem boxPlaq_of_rimPlaq (h : RimPlaq (low R) (2 * R) Finset.univ x μ ν) :
    BoxPlaq R x μ ν ∧ ∃ i, x i = -(R : ℤ) ∨ x i = R := by
  obtain ⟨hp, i, -, -, -, hw⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := plaqIn_univ_iff.mp hp
  rw [low_apply] at h3 h4
  push_cast at h3 h4
  refine ⟨⟨h1, fun j ↦ ?_, by omega, by omega⟩, i, onWall_low.mp hw⟩
  have h5 := h2 j
  rw [low_apply] at h5
  push_cast at h5
  exact ⟨by omega, by omega⟩

/-- Each link of a plaquette off the box lies off the box or in its boundary. -/
theorem out_or_rim (hne : μ ≠ ν) (h : ¬BoxPlaq R x μ ν) :
    (¬BoxLink R x μ ∨ RimLink (low R) (2 * R) Finset.univ x μ) ∧
      (¬BoxLink R (next x μ) ν ∨ RimLink (low R) (2 * R) Finset.univ (next x μ) ν) := by
  refine ⟨?_, ?_⟩
  · by_cases hl : BoxLink R x μ
    · refine Or.inr (rimLink_iff.mpr ⟨hl, ν, hne.symm, Or.inr ?_⟩)
      exact le_antisymm (hl.1 ν).2 (not_lt.mp fun h' ↦ h ⟨hne, hl.1, hl.2, h'⟩)
    · exact Or.inl hl
  · by_cases hl : BoxLink R (next x μ) ν
    · refine Or.inr (rimLink_iff.mpr ⟨hl, μ, hne, Or.inl ?_⟩)
      by_contra h'
      have h1 := hl.1 μ
      have h2 := hl.2
      rw [next_self] at h1 h'
      rw [next_ne _ hne.symm] at h2
      refine h ⟨hne, fun i ↦ ?_, by omega, h2⟩
      by_cases hi : i = μ
      · rw [hi]
        exact ⟨by omega, by omega⟩
      · have h3 := hl.1 i
        rwa [next_ne _ hi] at h3
    · exact Or.inl hl

variable {g : (Fin 4 → ℤ) → ℍ} {a : Field4} {δ κ : ℝ}

/-- A link of norm one stays so in a gauge. -/
theorem norm_gauged (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) (x : Fin 4 → ℤ) (μ : Fin 4) :
    ‖g x * b x μ * (g (next x μ))⁻¹‖ = 1 := by
  rw [norm_mul, norm_mul, norm_inv, hg, hg, hb]
  norm_num

theorem norm_gauged_sub_one (hg : ∀ x, ‖g x‖ = 1) (h : ‖g x * b x μ - g (next x μ)‖ ≤ δ) :
    ‖g x * b x μ * (g (next x μ))⁻¹ - 1‖ ≤ δ := by
  have h0 := ne_zero_of_norm_one (hg (next x μ))
  have e : g x * b x μ * (g (next x μ))⁻¹ - 1 =
      (g x * b x μ - g (next x μ)) * (g (next x μ))⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ h0]
  rw [e, norm_mul, norm_inv, hg, inv_one, mul_one]
  exact h

open scoped Classical in
/-- **(4) `rimForm`.** The coordinates of the links of the boundary of the box in the gauge `g`,
zero on all other links. -/
def rimForm (R : ℕ) (b : Field4) (g : (Fin 4 → ℤ) → ℍ) (x : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  if RimLink (low R) (2 * R) Finset.univ x μ then cay (g x * b x μ * (g (next x μ))⁻¹) else 0

theorem rimForm_re (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) (hδ : δ ≤ 1)
    (h : ∀ x μ, RimLink (low R) (2 * R) Finset.univ x μ → ‖g x * b x μ - g (next x μ)‖ ≤ δ)
    (x : Fin 4 → ℤ) (μ : Fin 4) : (rimForm R b g x μ).re = 0 := by
  rw [rimForm]
  split_ifs with hr
  · exact cay_re (norm_gauged hb hg x μ)
      (norm_cay_le ((norm_gauged_sub_one hg (h x μ hr)).trans hδ)).1
  · exact Quaternion.re_zero

theorem norm_rimForm_le (hg : ∀ x, ‖g x‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (h : ∀ x μ, RimLink (low R) (2 * R) Finset.univ x μ → ‖g x * b x μ - g (next x μ)‖ ≤ δ)
    (x : Fin 4 → ℤ) (μ : Fin 4) : ‖rimForm R b g x μ‖ ≤ δ := by
  rw [rimForm]
  split_ifs with hr
  · have h1 := norm_gauged_sub_one hg (h x μ hr)
    exact (norm_cay_le (h1.trans hδ)).2.trans h1
  · rw [norm_zero]
    exact hδ0

theorem cay_rimForm (hr : RimLink (low R) (2 * R) Finset.univ x μ) :
    cay (rimForm R b g x μ) = g x * b x μ * (g (next x μ))⁻¹ := by
  rw [rimForm, ite_eq_left hr, cay_cay]

theorem norm_le_half {A X : ℍ} {p q : ℝ} (h1 : ‖A + (2 : ℝ) • X‖ ≤ p) (h2 : ‖A‖ ≤ q) :
    ‖X‖ ≤ (q + p) / 2 := by
  have h := norm_sub_le (A + (2 : ℝ) • X) A
  rw [add_sub_cancel_left, norm_smul, Real.norm_ofNat] at h
  linarith

theorem norm_le_of_add {A X : ℍ} {p : ℝ} (h1 : ‖A + (2 : ℝ) • X‖ ≤ p) : ‖A‖ ≤ p + 2 * ‖X‖ := by
  have h := norm_sub_le (A + (2 : ℝ) • X) ((2 : ℝ) • X)
  rw [add_sub_cancel_right, norm_smul, Real.norm_ofNat] at h
  linarith

/-- The curl of the coordinates is small where the plaquettes are. -/
theorem norm_curl_rimForm_le (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (h : ∀ x μ, RimLink (low R) (2 * R) Finset.univ x μ → ‖g x * b x μ - g (next x μ)‖ ≤ δ)
    (hr : RimPlaq (low R) (2 * R) Finset.univ x μ ν) (hs : defect b x μ ν ≤ s) :
    ‖curl (rimForm R b g) x μ ν‖ ≤ (s + 16 * δ ^ 2) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hr.links
  have h5 := norm_defect_add_curl_le (x := x) (μ := μ) (ν := ν) (rimForm_re hb hg hδ h)
    (norm_rimForm_le hg hδ0 hδ h x μ) (norm_rimForm_le hg hδ0 hδ h (next x μ) ν)
    (norm_rimForm_le hg hδ0 hδ h x ν) (norm_rimForm_le hg hδ0 hδ h (next x ν) μ)
  rw [cay_rimForm h1, cay_rimForm h2, cay_rimForm h3, cay_rimForm h4] at h5
  have h6 : defect (fun x μ ↦ g x * b x μ * (g (next x μ))⁻¹) x μ ν = defect b x μ ν := by
    have hg' : ∀ x, ‖(g x)⁻¹‖ = 1 := fun x ↦ by rw [norm_inv, hg, inv_one]
    have h7 := defect_gauged (g := fun x ↦ (g x)⁻¹) hg' b x μ ν
    simpa only [inv_inv] using h7
  exact norm_le_half h5 (h6.le.trans hs)

/-! ### 5. The coordinates are carried off the box and faded out -/

open scoped Classical in
/-- **(5) `fadedForm`.** The form on the links of the boundary of the box, carried along the map to
the nearest site and multiplied with the function that fades out. -/
def fadedForm (R : ℕ) (a : Field4) (x : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  if Moves R x μ then fade R x • a (nearest R x) μ else 0

theorem fadedForm_of_moves (h : Moves R x μ) :
    fadedForm R a x μ = fade R x • a (nearest R x) μ := by
  rw [fadedForm]
  exact ite_eq_left h

theorem fadedForm_of_not (h : ¬Moves R x μ) : fadedForm R a x μ = 0 := by
  rw [fadedForm]
  exact ite_eq_right h

theorem fadedForm_re (ha : ∀ x μ, (a x μ).re = 0) (x : Fin 4 → ℤ) (μ : Fin 4) :
    (fadedForm R a x μ).re = 0 := by
  by_cases h : Moves R x μ
  · rw [fadedForm_of_moves h, Quaternion.re_smul, ha, smul_zero]
  · rw [fadedForm_of_not h]
    exact Quaternion.re_zero

theorem norm_fadedForm_le (hδ0 : 0 ≤ δ) (ha : ∀ x μ, ‖a x μ‖ ≤ δ) (x : Fin 4 → ℤ) (μ : Fin 4) :
    ‖fadedForm R a x μ‖ ≤ δ := by
  by_cases h : Moves R x μ
  · rw [fadedForm_of_moves h, norm_smul, Real.norm_of_nonneg (fade_nonneg R x)]
    exact (mul_le_mul (fade_le_one R x) (ha _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
  · rw [fadedForm_of_not h, norm_zero]
    exact hδ0

/-- **(5) `norm_curl_fadedForm_le`.** The curl of the faded form off the box. -/
theorem norm_curl_fadedForm_le (hR : 0 < R) (hδ0 : 0 ≤ δ) (hκ : 0 ≤ κ) (ha : ∀ x μ, ‖a x μ‖ ≤ δ)
    (hcurl : ∀ x μ ν, RimPlaq (low R) (2 * R) Finset.univ x μ ν → ‖curl a x μ ν‖ ≤ κ)
    (hne : μ ≠ ν) (h : ¬BoxPlaq R x μ ν) : ‖curl (fadedForm R a) x μ ν‖ ≤ κ + δ / R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hδR : 0 ≤ δ / R := div_nonneg hδ0 hR'.le
  have hmν : Moves R (next x μ) ν ↔ Moves R x ν := by rw [Moves, Moves, next_ne _ hne.symm]
  have hmμ : Moves R (next x ν) μ ↔ Moves R x μ := by rw [Moves, Moves, next_ne _ hne]
  have hstep : ∀ (κ' : Fin 4) (q : ℍ), ‖q‖ ≤ δ →
      ‖(fade R x - fade R (next x κ')) • q‖ ≤ κ + δ / R := by
    intro κ' q hq
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (abs_fade_sub_le hR x κ') hq (norm_nonneg q) (by positivity)).trans ?_
    rw [one_div_mul_eq_div]
    linarith
  by_cases h1 : Moves R x μ
  · by_cases h2 : Moves R x ν
    · have e : curl (fadedForm R a) x μ ν = fade R x • curl a (nearest R x) μ ν := by
        rw [curl, fadedForm_of_moves h1, fadedForm_of_moves (hmν.mpr h2), fadedForm_of_moves h2,
          fadedForm_of_moves (hmμ.mpr h1), fade_moves h1, fade_moves h2, nearest_next_of_moves h1,
          nearest_next_of_moves h2, ← smul_add, ← smul_sub, ← smul_sub, curl]
      obtain ⟨i, hi⟩ : ∃ i, ¬(-(R : ℤ) ≤ x i ∧ x i ≤ R) := by
        by_contra h'
        push Not at h'
        exact h ⟨hne, h', h1.2, h2.2⟩
      have hiμ : i ≠ μ := by
        rintro rfl
        exact hi ⟨h1.1, h1.2.le⟩
      have hiν : i ≠ ν := by
        rintro rfl
        exact hi ⟨h2.1, h2.2.le⟩
      have hbox : BoxPlaq R (nearest R x) μ ν := by
        refine ⟨hne, fun j ↦ clamp_mem R (x j), ?_, ?_⟩
        · rw [nearest, clamp_of_mem h1.1 h1.2.le]
          exact h1.2
        · rw [nearest, clamp_of_mem h2.1 h2.2.le]
          exact h2.2
      have h3 := hcurl _ _ _ (rimPlaq_of hbox hiμ hiν (clamp_of_not hi))
      rw [e, norm_smul, Real.norm_of_nonneg (fade_nonneg R x)]
      refine (mul_le_mul (fade_le_one R x) h3 (norm_nonneg _) zero_le_one).trans ?_
      linarith
    · have e : curl (fadedForm R a) x μ ν =
          (fade R x - fade R (next x ν)) • a (nearest R x) μ := by
        rw [curl, fadedForm_of_moves h1, fadedForm_of_not (mt hmν.mp h2), fadedForm_of_not h2,
          fadedForm_of_moves (hmμ.mpr h1), nearest_next_of_not h2, add_zero, sub_zero, ← sub_smul]
      rw [e]
      exact hstep ν _ (ha _ _)
  · by_cases h2 : Moves R x ν
    · have e : curl (fadedForm R a) x μ ν =
          -((fade R x - fade R (next x μ)) • a (nearest R x) ν) := by
        rw [curl, fadedForm_of_not h1, fadedForm_of_moves (hmν.mpr h2), fadedForm_of_moves h2,
          fadedForm_of_not (mt hmμ.mp h1), nearest_next_of_not h1, zero_add, sub_zero, ← sub_smul,
          ← neg_smul, neg_sub]
      rw [e, norm_neg]
      exact hstep μ _ (ha _ _)
    · rw [curl, fadedForm_of_not h1, fadedForm_of_not (mt hmν.mp h2), fadedForm_of_not h2,
        fadedForm_of_not (mt hmμ.mp h1), add_zero, sub_zero, sub_zero, norm_zero]
      linarith

/-! ### 6. A field with small plaquettes round the box is cut off by the faded form -/

/-- **(6) `outer`.** The field off the box: the faded form in the gauge of the nearest site. -/
def outer (R : ℕ) (a : Field4) (g : (Fin 4 → ℤ) → ℍ) (x : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  (g (nearest R x))⁻¹ * cay (fadedForm R a x μ) * g (nearest R (next x μ))

theorem cay_zero : cay 0 = 1 := by
  rw [cay, add_zero, inv_one, two_smul, add_sub_cancel_right]

theorem norm_outer (ha : ∀ x μ, (a x μ).re = 0) (hg : ∀ x, ‖g x‖ = 1) (x : Fin 4 → ℤ)
    (μ : Fin 4) : ‖outer R a g x μ‖ = 1 := by
  rw [outer, norm_mul, norm_mul, norm_inv, hg, hg, norm_cay (fadedForm_re ha x μ)]
  norm_num

/-- On the boundary of the box the outer field is the old one. -/
theorem outer_of_rim (hg : ∀ x, ‖g x‖ = 1) (hr : RimLink (low R) (2 * R) Finset.univ x μ) :
    outer R (rimForm R b g) g x μ = b x μ := by
  obtain ⟨h, -⟩ := rimLink_iff.mp hr
  have hm : Moves R x μ := ⟨(h.1 μ).1, h.2⟩
  have h0 := ne_zero_of_norm_one (hg x)
  have h1 := ne_zero_of_norm_one (hg (next x μ))
  rw [outer, nearest_next_of_moves hm, fadedForm_of_moves hm, nearest_of_mem h.1, fade_of_mem h.1,
    one_smul, cay_rimForm hr, mul_assoc (g x) (b x μ), inv_mul_cancel_left₀ h0,
    inv_mul_cancel_right₀ h1]

/-- Off the box of twice the half side the outer field is trivial. -/
theorem outer_of_far (hR : 0 < R) (h : Far R x) (μ : Fin 4) :
    outer R a g x μ = (g (nearest R x))⁻¹ * g (nearest R (next x μ)) := by
  have h1 : fadedForm R a x μ = 0 := by
    by_cases hm : Moves R x μ
    · rw [fadedForm_of_moves hm, fade_of_far hR h, zero_smul]
    · exact fadedForm_of_not hm
  rw [outer, h1, cay_zero, mul_one]

open scoped Classical in
/-- **(6) `cutGauge`.** The gauge that makes the outer field the unit far from the box and does
nothing near it. -/
def cutGauge (R : ℕ) (g : (Fin 4 → ℤ) → ℍ) (x : Fin 4 → ℤ) : ℍ :=
  if Far R x then (g (nearest R x))⁻¹ else 1

open scoped Classical in
/-- **(6) `glued`.** The old field in the box, the outer field off it. -/
def glued (R : ℕ) (b a : Field4) (g : (Fin 4 → ℤ) → ℍ) (x : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  if BoxLink R x μ then b x μ else outer R a g x μ

theorem glued_of_box (h : BoxLink R x μ) : glued R b a g x μ = b x μ := by
  rw [glued]
  exact ite_eq_left h

theorem glued_of_not (h : ¬BoxLink R x μ) : glued R b a g x μ = outer R a g x μ := by
  rw [glued]
  exact ite_eq_right h

/-- **(6) `joined`.** The glued field in the last gauge. -/
def joined (R : ℕ) (b a : Field4) (g : (Fin 4 → ℤ) → ℍ) (x : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  (cutGauge R g x)⁻¹ * glued R b a g x μ * cutGauge R g (next x μ)

theorem cutGauge_of_far (h : Far R x) : cutGauge R g x = (g (nearest R x))⁻¹ := by
  rw [cutGauge]
  exact ite_eq_left h

theorem cutGauge_of_not (h : ¬Far R x) : cutGauge R g x = 1 := by
  rw [cutGauge]
  exact ite_eq_right h

theorem norm_cutGauge (hg : ∀ x, ‖g x‖ = 1) (x : Fin 4 → ℤ) : ‖cutGauge R g x‖ = 1 := by
  rw [cutGauge]
  split_ifs
  · rw [norm_inv, hg, inv_one]
  · exact norm_one

theorem not_far (hR : 0 < R) (h : ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) : ¬Far R x := by
  rintro ⟨i, hi⟩
  have := h i
  omega

/-- **(6) `cut_smooth`.** A FIELD IS CUT OFF BY A FORM. If a gauge makes the links of the boundary
of the box of the half side `R` almost trivial, up to `δ`, and the plaquettes of this boundary are
at most `s`, there is a field that is the old one in the box, the unit field off the box of the half
side `2 R`, and has plaquettes of at most `s + 32 δ² + 2 δ / R` off the box. -/
theorem cut_smooth (hR : 0 < R) (hb : UnitField b) (hg : ∀ x, ‖g x‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hs0 : 0 ≤ s)
    (hgauge : ∀ x μ, RimLink (low R) (2 * R) Finset.univ x μ → ‖g x * b x μ - g (next x μ)‖ ≤ δ)
    (hsmall : ∀ x μ ν, RimPlaq (low R) (2 * R) Finset.univ x μ ν → defect b x μ ν ≤ s) :
    ∃ u : Field4, UnitField u ∧ (∀ x μ, BoxLink R x μ → u x μ = b x μ) ∧
      (∀ x μ, Far R x → Far R (next x μ) → u x μ = 1) ∧
      ∀ x μ ν, μ ≠ ν → ¬BoxPlaq R x μ ν →
        defect u x μ ν ≤ s + 32 * δ ^ 2 + 2 * (δ / R) := by
  have hre := rimForm_re hb hg hδ hgauge
  have hle := norm_rimForm_le (b := b) hg hδ0 hδ hgauge
  refine ⟨joined R b (rimForm R b g) g, fun x μ ↦ ?_, fun x μ hx ↦ ?_, fun x μ h1 h2 ↦ ?_,
    fun x μ ν hne hx ↦ ?_⟩
  · rw [joined, norm_mul, norm_mul, norm_inv, norm_cutGauge hg, norm_cutGauge hg, inv_one, one_mul,
      mul_one]
    by_cases hx : BoxLink R x μ
    · rw [glued_of_box hx]
      exact hb x μ
    · rw [glued_of_not hx]
      exact norm_outer hre hg x μ
  · have h1 : ¬Far R x := not_far hR hx.1
    have h2 : ¬Far R (next x μ) := by
      refine not_far hR fun i ↦ ?_
      have h3 := hx.1 i
      have h4 := hx.2
      by_cases hi : i = μ
      · rw [hi, next_self]
        rw [hi] at h3
        exact ⟨by omega, by omega⟩
      · rw [next_ne _ hi]
        exact h3
    rw [joined, cutGauge_of_not h1, cutGauge_of_not h2, glued_of_box hx, inv_one, one_mul, mul_one]
  · have h3 : ¬BoxLink R x μ := fun h ↦ not_far hR h.1 h1
    have h4 := ne_zero_of_norm_one (hg (nearest R x))
    have h5 := ne_zero_of_norm_one (hg (nearest R (next x μ)))
    rw [joined, cutGauge_of_far h1, cutGauge_of_far h2, glued_of_not h3, outer_of_far hR h1,
      inv_inv, mul_inv_cancel_left₀ h4, mul_inv_cancel₀ h5]
  · have hlink : ∀ y κ, (¬BoxLink R y κ ∨ RimLink (low R) (2 * R) Finset.univ y κ) →
        glued R b (rimForm R b g) g y κ = outer R (rimForm R b g) g y κ := by
      intro y κ h
      by_cases hy : BoxLink R y κ
      · rw [glued_of_box hy, outer_of_rim hg (h.resolve_left (not_not.mpr hy))]
      · exact glued_of_not hy
    obtain ⟨l1, l2⟩ := out_or_rim hne hx
    obtain ⟨l3, l4⟩ := out_or_rim hne.symm fun h ↦ hx ⟨hne, h.2.1, h.2.2.2, h.2.2.1⟩
    have e1 : defect (joined R b (rimForm R b g) g) x μ ν =
        defect (glued R b (rimForm R b g) g) x μ ν :=
      defect_gauged (norm_cutGauge hg) (glued R b (rimForm R b g) g) x μ ν
    have e2 : defect (glued R b (rimForm R b g) g) x μ ν =
        defect (outer R (rimForm R b g) g) x μ ν :=
      defect_congr_links (hlink _ _ l1) (hlink _ _ l2) (hlink _ _ l3) (hlink _ _ l4)
    have e3 : defect (outer R (rimForm R b g) g) x μ ν =
        defect (fun x μ ↦ cay (fadedForm R (rimForm R b g) x μ)) x μ ν :=
      defect_gauged (g := fun x ↦ g (nearest R x)) (fun x ↦ hg (nearest R x))
        (fun x μ ↦ cay (fadedForm R (rimForm R b g) x μ)) x μ ν
    have h1 := norm_defect_add_curl_le (x := x) (μ := μ) (ν := ν) (fadedForm_re (R := R) hre)
      (norm_fadedForm_le hδ0 hle x μ) (norm_fadedForm_le hδ0 hle (next x μ) ν)
      (norm_fadedForm_le hδ0 hle x ν) (norm_fadedForm_le hδ0 hle (next x ν) μ)
    have h2 := norm_curl_fadedForm_le hR hδ0 (κ := (s + 16 * δ ^ 2) / 2) (by positivity) hle
      (fun x μ ν hr ↦ norm_curl_rimForm_le hb hg hδ0 hδ hgauge hr (hsmall x μ ν hr)) hne hx
    have h3 := norm_le_of_add h1
    rw [e1, e2, e3]
    refine (h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 zero_le_two))).trans ?_
    linarith

/-! ### 7. The two cases are joined -/

/-- A link that is not an inner link of a box has both ends off the inside of the box. -/
theorem far_of_not_inner (h : ¬InnerLink (4 * T) x μ) :
    (∃ i, x i ≤ -(4 * (T : ℤ)) ∨ 4 * (T : ℤ) ≤ x i) ∧
      ∃ i, next x μ i ≤ -(4 * (T : ℤ)) ∨ 4 * (T : ℤ) ≤ next x μ i := by
  by_cases h1 : ∃ ν, ν ≠ μ ∧ (x ν ≤ -(4 * (T : ℤ)) ∨ 4 * (T : ℤ) ≤ x ν)
  · obtain ⟨ν, hν, h2⟩ := h1
    refine ⟨⟨ν, h2⟩, ν, ?_⟩
    rwa [next_ne _ hν]
  · push Not at h1
    have h2 : ¬(-(4 * (T : ℤ)) ≤ x μ ∧ x μ < 4 * (T : ℤ)) := by
      rintro ⟨h3, h4⟩
      refine h ⟨by push_cast; omega, by push_cast; omega, fun ν hν ↦ ?_⟩
      have h5 := h1 ν hν
      push_cast
      exact ⟨by omega, by omega⟩
    refine ⟨⟨μ, by omega⟩, μ, ?_⟩
    rw [next_self]
    omega

/-- **(7) `exists_cut_off`.** A FIELD OF SU(2) IS CUT OFF ROUND A BOX. There is a number `C` such
that for every `k`, every `s ≥ 0` and every field `b` of unit quaternions whose plaquettes in the
box of the half side `2 ^ (k + 1)` and not in that of the half side `2 ^ k` are at most `s`, there
is a field that is equal to `b` on every link of the box of the half side `2 ^ k`, equal to the unit
on every link other than the inner links of the box of the half side `2 ^ (k + 2)`, and whose
plaquettes, but for those in the box of the half side `2 ^ k`, are at most `C s`. -/
theorem exists_cut_off : ∃ C : ℝ, 0 < C ∧ ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ) (s : ℝ),
    UnitField b → 0 ≤ s →
    (∀ x μ ν, BoxPlaq (2 ^ (k + 1)) x μ ν → ¬BoxPlaq (2 ^ k) x μ ν → defect b x μ ν ≤ s) →
    ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
      (∀ x μ, BoxLink (2 ^ k) x μ → u x μ = b x μ) ∧
      (∀ x μ, ¬InnerLink (2 ^ (k + 2)) x μ → u x μ = 1) ∧
      ∀ x μ ν, ¬BoxPlaq (2 ^ k) x μ ν → defect u x μ ν ≤ C * s := by
  obtain ⟨c, hc⟩ := exists_refill_cells
  obtain ⟨C₁, hC₁, hgauge⟩ := exists_rim_gauge (ι := Fin 4) (η₀ := 16) (by norm_num)
  have hc1 : 1 ≤ c 2 := hc.1 2
  have hsq : 0 ≤ C₁ ^ 2 := sq_nonneg C₁
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 + (1 + 8 * c 2) + (1 + 512 * C₁ ^ 2 + 4 * C₁) := ⟨_, rfl⟩
  have hC2 : 2 ≤ C := by linarith
  refine ⟨C, by linarith, fun b k s hb hs0 h ↦ ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ k := ⟨_, rfl⟩
  have hT2 : 2 ^ (k + 1) = 2 * T := by rw [hT]; ring
  have hT4 : 2 ^ (k + 2) = 4 * T := by rw [hT]; ring
  rw [hT2, ← hT] at h
  rw [hT4, ← hT]
  have hT0 : 0 < T := by rw [hT]; exact pow_pos two_pos k
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  by_cases h2 : 2 ≤ C * s
  · refine ⟨cutField T b, unit_cutField T hb, fun x μ hx ↦ cutField_of_box hx, fun x μ hx ↦ ?_,
      fun x μ ν _ ↦ (defect_le_two (unit_cutField T hb) x μ ν).trans h2⟩
    refine cutField_of_not fun h3 ↦ ?_
    obtain ⟨⟨i, hi⟩, -⟩ := far_of_not_inner hx
    have h4 := h3.1 i
    omega
  push Not at h2
  have hs1 : s ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hC2 hs0
    linarith
  by_cases h3 : 1 ≤ (T : ℝ) ^ 2 * s
  · -- one layer of cells
    have hTk : (T : ℝ) = 2 ^ k := by rw [hT, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : 1 ≤ ((2 : ℝ) ^ k) ^ 2 * s := by rwa [hTk] at h3
    obtain ⟨n, hn, h5, h6⟩ := exists_side hs1 k h4
    obtain ⟨L, hLd⟩ : ∃ L : ℕ, L = 2 ^ n := ⟨_, rfl⟩
    have hLr : (L : ℝ) = 2 ^ n := by rw [hLd, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hLr] at h5 h6
    have hL0 : 0 < L := by rw [hLd]; exact pow_pos two_pos n
    have hLT : L ∣ T := by
      rw [hLd, hT]
      exact pow_dvd_pow 2 hn
    obtain ⟨u, hu, hu1, hu2, hu3⟩ := cut_rough hc hb hL0 hT0 hLT h5 h6 h
    refine ⟨u, hu, hu1, fun x μ hx ↦ hu2 x μ (far_of_not_inner hx).1, fun x μ ν hx ↦
      (hu3 x μ ν hx).trans (mul_le_mul_of_nonneg_right ?_ hs0)⟩
    rw [hC]
    linarith
  · -- a form that fades out
    push Not at h3
    obtain ⟨R, hRd⟩ : ∃ R : ℕ, R = 2 * T := ⟨_, rfl⟩
    have hR0 : 0 < R := by omega
    have hRr : (R : ℝ) = 2 * T := by rw [hRd, Nat.cast_mul, Nat.cast_ofNat]
    have hside : ((2 * R : ℕ) : ℝ) = 4 * T := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hRr]
      ring
    have h4T : (0 : ℝ) < 4 * T := by positivity
    have hsT : s * (T : ℝ) ^ 2 ≤ 1 := by linarith
    have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hrim : ∀ x μ ν, RimPlaq (low R) (2 * R) Finset.univ x μ ν → defect b x μ ν ≤ s := by
      intro x μ ν hr
      obtain ⟨h4, i, h5⟩ := boxPlaq_of_rimPlaq hr
      rw [hRd] at h4
      refine h x μ ν h4 fun h6 ↦ ?_
      have h7 := h6.2.1 i
      omega
    obtain ⟨g, hg, hg1⟩ := hgauge b (low R) (2 * R) Finset.univ (s * ((2 * R : ℕ) : ℝ) ^ 2) hb
      (by omega) (by rw [hcard]; norm_num) hcard.le (by positivity)
      (by
        rw [hside]
        have : s * (4 * (T : ℝ)) ^ 2 = 16 * (s * (T : ℝ) ^ 2) := by ring
        rw [this]
        linarith)
      (fun x μ ν hr ↦ (hrim x μ ν hr).trans_eq
        (mul_div_cancel_right₀ s (pow_ne_zero 2 (by rw [hside]; exact h4T.ne'))).symm)
      (fun h' ↦ absurd (hcard.symm.trans h') (by norm_num))
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = C₁ * (s * (4 * T)) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by
      rw [hδ]
      positivity
    have hg2 : ∀ x μ, RimLink (low R) (2 * R) Finset.univ x μ →
        ‖g x * b x μ - g (next x μ)‖ ≤ δ := by
      intro x μ hr
      refine (hg1 x μ hr).trans_eq ?_
      have e : s * (4 * (T : ℝ)) ^ 2 / (4 * T) = s * (4 * T) := by
        rw [div_eq_iff h4T.ne']
        ring
      rw [hside, e, hδ]
    have e1 : δ ^ 2 ≤ 16 * C₁ ^ 2 * s := by
      calc δ ^ 2 = 16 * C₁ ^ 2 * s * (s * (T : ℝ) ^ 2) := by
            rw [hδ]
            ring
        _ ≤ 16 * C₁ ^ 2 * s * 1 := mul_le_mul_of_nonneg_left hsT (by positivity)
        _ = 16 * C₁ ^ 2 * s := mul_one _
    have hCs : 0 ≤ C * s := mul_nonneg (by linarith) hs0
    have e2 : 0 ≤ c 2 * s := mul_nonneg (by linarith) hs0
    have e3 : 0 ≤ C₁ * s := mul_nonneg hC₁.le hs0
    have hexp : C * s = 2 * s + (s + 8 * (c 2 * s)) + (s + 512 * C₁ ^ 2 * s + 4 * (C₁ * s)) := by
      rw [hC]
      ring
    by_cases h5 : δ ≤ 1
    · obtain ⟨u, hu, hu1, hu2, hu3⟩ := cut_smooth hR0 hb hg hδ0 h5 hs0 hg2 hrim
      refine ⟨u, hu, fun x μ hx ↦ hu1 x μ (boxLink_mono (by omega) hx), fun x μ hx ↦ ?_,
        fun x μ ν hx ↦ ?_⟩
      · obtain ⟨⟨i, hi⟩, j, hj⟩ := far_of_not_inner hx
        exact hu2 x μ ⟨i, by omega⟩ ⟨j, by omega⟩
      · by_cases hne : μ = ν
        · rw [hne, defect_self]
          exact hCs
        by_cases hin : BoxPlaq R x μ ν
        · obtain ⟨l1, l2, l3, l4⟩ := boxPlaq_links hin
          rw [defect_congr_links (hu1 _ _ l1) (hu1 _ _ l2) (hu1 _ _ l3) (hu1 _ _ l4)]
          rw [hRd] at hin
          exact (h x μ ν hin hx).trans (le_mul_of_one_le_left hs0 (by linarith))
        · refine (hu3 x μ ν hne hin).trans ?_
          have e4 : δ / R = 2 * (C₁ * s) := by
            rw [hRr, hδ, div_eq_iff (by positivity)]
            ring
          rw [e4, hexp]
          linarith
    · exfalso
      push Not at h5
      have e4 : 1 < δ ^ 2 := one_lt_pow₀ h5 two_ne_zero
      linarith

/-- The same between the boxes of the half sides `2 ^ k` and `2 ^ (k + 3)`. -/
theorem exists_cut_off_of_shell : ∃ C : ℝ, 0 < C ∧
    ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ) (s : ℝ), UnitField b → 0 ≤ s →
    (∀ x μ ν, BoxPlaq (2 ^ (k + 3)) x μ ν → ¬BoxPlaq (2 ^ k) x μ ν → defect b x μ ν ≤ s) →
    ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
      (∀ x μ, BoxLink (2 ^ k) x μ → u x μ = b x μ) ∧
      (∀ x μ, ¬InnerLink (2 ^ (k + 3)) x μ → u x μ = 1) ∧
      ∀ x μ ν, ¬BoxPlaq (2 ^ k) x μ ν → defect u x μ ν ≤ C * s := by
  obtain ⟨C, hC, h⟩ := exists_cut_off
  refine ⟨C, hC, fun b k s hb hs hsh ↦ ?_⟩
  have h1 : 2 ^ (k + 1) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (k + 2) ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := h b k s hb hs fun x μ ν hx ↦ hsh x μ ν (boxPlaq_mono h1 hx)
  refine ⟨u, hu, hu1, fun x μ hx ↦ hu2 x μ fun h3 ↦ hx ?_, hu3⟩
  have h2' : ((2 ^ (k + 2) : ℕ) : ℤ) ≤ ((2 ^ (k + 3) : ℕ) : ℤ) := by exact_mod_cast h2
  refine ⟨(neg_le_neg h2').trans h3.1, h3.2.1.trans_le h2', fun ν hν ↦ ?_⟩
  exact ⟨(neg_le_neg h2').trans_lt (h3.2.2 ν hν).1, (h3.2.2 ν hν).2.trans_le h2'⟩

end

end Aperanton.CutOffOfAFieldOfUnitQuaternions4D
