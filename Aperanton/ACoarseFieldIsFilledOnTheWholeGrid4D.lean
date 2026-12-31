/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D

/-!
# A coarse field of SU(2) on the edges of a grid is filled on the whole lattice

Namespace `Aperanton.ACoarseFieldIsFilledOnTheWholeGrid4D`.

## What it binds

Fields of unit quaternions on the links of the lattice of integers in four dimensions (`Field4`,
`UnitField`), the defect of a plaquette, that is its distance from the unit, and the fillings of the
faces of a grid of cells of the side `L` (`Fills`, roots 2907 and 2911): a filling of a face reads
the field on the boundary of the face and gives a field inside whose plaquettes are of the size of
the boundary.

## What it holds

1. ALL CELLS OF A GRID ARE FILLED AT ONCE (`fillGrid`): first the faces with two axes, then those
   with three, then the cells. The new field is equal to the old one on every link of the edges of
   the grid (`fillGrid_edge`) and has values of length one (`unit_fillGrid`).
2. ITS PLAQUETTES (`defect_fillGrid_le`): in every cell they are at most `c D / L²`, where `D`
   bounds the products of the old field round the squares of the side `L` on the faces of this cell,
   and `c` is one number (`gridConst`). No smallness is asked of `D`, and the old field is read on
   the edges alone.
3. A FILLING THAT MOVES WITH THE GRID (`exists_moving_fills`): the filling of a face can be chosen
   so that it reads the field moved to the corner of the face. Then the filled field of a field
   moved by a multiple of `L` is the filled field moved (`shift_fillGrid`), so the filling of a
   field with periods that are multiples of `L` has the same periods.

## From which hypotheses, and what supplies each

A field of unit quaternions and a side `L > 0`. The filling of one cube is supplied by root 2907
(`exists_filling_all`).

## The names that this module holds

`fillAll`; `fillAll_of_card_ne`; `unit_fillAll`; `fillAll_face`; `fillGrid`; `unit_fillGrid`;
`fillGrid_edge`; `gridConst`; `one_le_gridConst`; `defect_fillGrid_le_of_le_two`;
`defect_fillGrid_le`; `run_shiftField`; `inFace_shift`; `inFace_unshift`; `plaqIn_shift`;
`plaqIn_unshift`; `rimLink_shift`; `rimPlaq_unshift`; `fillData_shift`; `exists_moving_fills`;
`shift_fillAll`; `shift_fillGrid`.

## The domain of the statement

The whole lattice of integers of four dimensions, every side `L > 0` of the cells, every field of
unit quaternions.

## The proof

A link belongs to the smallest face of the grid that holds it, so the fillings of two faces agree
where they meet, as in the one box of root 2911. The size of a face with three axes is bounded by
its six faces with two axes, and that of a cell by its eight faces with three axes, so the constants
of the three stages are put into one another once. For the third statement the filling of the face
at `z` is defined as the filling of the face at the origin of the field moved by `z`.

## The constants at the values the hypotheses force

`gridConst` is one number, free of `L`. AGAINST THE QUANTITY IT STANDS BESIDE: a square of the side
`L` with the product at the distance `D` from the unit has `L²` plaquettes, so one of them is at
least `D / L²`: the power of `L` is the right one.

## The row

Root 2911 fills the cells of one box and keeps the field outside. Here all cells of the lattice are
filled, and the filling commutes with the translations of the grid, which a field on a torus asks.

## The controls

A field that is one on the edges is filled by the field one. The forged claim puts `L³` in the place
of `L²`: for a large `L` the product round a square of the grid refutes it. It is refused.

## The field it works towards

A field over a coarse field of SU(2) on a torus whose action is of the size of the coarse action,
which bounds the least value of a block step from above; sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`, for
the second hypothesis of the end theorem of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.ACoarseFieldIsFilledOnTheWholeGrid4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D

/-! ## Section 1. All faces of the grid are filled, one dimension after the other -/

variable {L n : ℕ} {z x : Fin 4 → ℤ} {S : Finset (Fin 4)} {μ ν : Fin 4} {b : Field4} {C : ℝ → ℝ}
  {F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4}

open scoped Classical in
/-- The field after all faces of `n` axes of the grid of the side `L` have been filled. -/
def fillAll (F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4) (L n : ℕ) (b : Field4) : Field4 :=
  fun x μ ↦ if (freeAxes L x μ).card = n then F b (corner L x) (freeAxes L x μ) x μ else b x μ

theorem fillAll_of_card_ne (h : (freeAxes L x μ).card ≠ n) : fillAll F L n b x μ = b x μ := by
  rw [fillAll, ite_eq_right h]

theorem unit_fillAll (hF : Fills C L F) (hn : 2 ≤ n) (hb : UnitField b) :
    UnitField (fillAll F L n b) := by
  intro x μ
  rw [fillAll]
  split_ifs with h
  · exact hF.unit b _ _ hb (h.symm ▸ hn) x μ
  · exact hb x μ

/-- On the whole of a face of `n` axes the field is the filling of this face. -/
theorem fillAll_face (hF : Fills C L F) (hb : UnitField b) (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i)
    (hn : 2 ≤ n) (hS : S.card = n) (h : LinkIn z L S x μ) :
    fillAll F L n b x μ = F b z S x μ := by
  by_cases hw : ∃ i ∈ S, i ≠ μ ∧ OnWall z L x i
  · rw [hF.rim b z S hb (hS.symm ▸ hn) x μ ⟨h, hw⟩]
    obtain ⟨i, hi, hiμ, hwi⟩ := hw
    refine fillAll_of_card_ne (ne_of_lt ?_)
    rw [← hS]
    refine card_lt_card ⟨(corner_of_linkIn hL hz h).1, fun h' ↦ ?_⟩
    rcases mem_freeAxes.mp (h' hi) with h1 | h1
    · exact hiμ h1
    · exact h1 (dvd_of_onWall hz hwi)
  · obtain ⟨h1, h2⟩ := smallest_of_interior hL hz h hw
    rw [fillAll, h1, h2, ite_eq_left hS]

/-- The field after the faces of two, three and four axes have been filled. -/
def fillGrid (F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4) (L : ℕ) (b : Field4) : Field4 :=
  fillAll F L 4 (fillAll F L 3 (fillAll F L 2 b))

theorem unit_fillGrid (hF : Fills C L F) (hb : UnitField b) : UnitField (fillGrid F L b) :=
  unit_fillAll hF (by norm_num) (unit_fillAll hF (by norm_num) (unit_fillAll hF le_rfl hb))

/-- The links on the edges of the grid stay. -/
theorem fillGrid_edge (h : ∀ i, i ≠ μ → (L : ℤ) ∣ x i) : fillGrid F L b x μ = b x μ := by
  have h1 : freeAxes L x μ = {μ} := by
    ext i
    rw [mem_freeAxes, mem_singleton]
    refine ⟨fun h' ↦ ?_, Or.inl⟩
    by_contra hi
    exact (h'.resolve_left hi) (h i hi)
  have h2 : ∀ n, 2 ≤ n → (freeAxes L x μ).card ≠ n := fun n hn ↦ by
    rw [h1, card_singleton]
    omega
  rw [fillGrid, fillAll_of_card_ne (h2 4 (by norm_num)), fillAll_of_card_ne (h2 3 (by norm_num)),
    fillAll_of_card_ne (h2 2 le_rfl)]

/-- The number of the filling of the grid. -/
def gridConst (C : ℝ → ℝ) : ℝ :=
  max 1 (C (max 1 (C (max 1 (C 2) * 2)) * (max 1 (C 2) * 2))) *
    (max 1 (C (max 1 (C 2) * 2)) * max 1 (C 2))

theorem one_le_gridConst (C : ℝ → ℝ) : 1 ≤ gridConst C :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))

/-- **A CELL OF THE FILLED GRID.** If the products round the coarse squares on the faces of a cell
    are within `D ≤ 2` of the unit, all plaquettes of the filled field in the cell are within a
    number times `D / L²` of the unit. -/
theorem defect_fillGrid_le_of_le_two (hCm : Monotone C) (hF : Fills C L F) (hb : UnitField b)
    (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i) {D : ℝ} (hD : 0 ≤ D) (hDD : D ≤ 2)
    (hsq : ∀ z' i k, i ≠ k → FaceOf z L z' {i, k} → square b L z' i k ≤ D)
    (hp : PlaqIn z L univ x μ ν) :
    defect (fillGrid F L b) x μ ν ≤ gridConst C * (D / (L : ℝ) ^ 2) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hDL : 0 ≤ D / (L : ℝ) ^ 2 := by positivity
  set k₂ : ℝ := max 1 (C 2) with hk₂
  set k₃ : ℝ := max 1 (C (k₂ * 2)) with hk₃
  set k₄ : ℝ := max 1 (C (k₃ * (k₂ * 2))) with hk₄
  have hk₂1 : 1 ≤ k₂ := le_max_left _ _
  have hk₃1 : 1 ≤ k₃ := le_max_left _ _
  have hk₂0 : 0 ≤ k₂ := zero_le_one.trans hk₂1
  have hk₃0 : 0 ≤ k₃ := zero_le_one.trans hk₃1
  set W₂ := fillAll F L 2 b with hW₂
  set W₃ := fillAll F L 3 W₂ with hW₃
  have hu₂ : UnitField W₂ := unit_fillAll hF le_rfl hb
  have hu₃ : UnitField W₃ := unit_fillAll hF (by norm_num) hu₂
  -- the faces of two axes
  have claim2 : ∀ z' S', S'.card = 2 → FaceOf z L z' S' → ∀ x μ ν, PlaqIn z' L S' x μ ν →
      defect W₂ x μ ν ≤ k₂ * D / L ^ 2 := by
    intro z' S' hS' hf x μ ν hp
    have hz' := hf.dvd hz
    rw [defect_congr hp fun x μ h ↦ fillAll_face hF hb hL hz' le_rfl hS' h]
    have h1 : FillData b z' L S' D := by
      refine ⟨fun x μ ν ⟨hq, i, hi, hiμ, hiν, _⟩ ↦ ?_, fun _ i hi k hk hik ↦ ?_⟩
      · exfalso
        have h2 : ({μ, ν, i} : Finset (Fin 4)) ⊆ S' := by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact hq.left
          · exact hq.right
          · exact hi
        have h3 := card_le_card h2
        rw [hS', card_eq_three.mpr ⟨μ, ν, i, hq.ne, hiμ.symm, hiν.symm, rfl⟩] at h3
        omega
      · have h2 : ({i, k} : Finset (Fin 4)) = S' := by
          refine eq_of_subset_of_card_le ?_ (by rw [hS', card_pair hik])
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact hi
          · exact hk
        exact hsq z' i k hik (h2.symm ▸ hf)
    refine (hF.size b z' S' hb hS'.ge D hD h1 x μ ν hp).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((hCm hDD).trans (le_max_right _ _)) hDL
  -- the faces of three axes
  have hD2 : 0 ≤ k₂ * D := by positivity
  have hD2E : k₂ * D ≤ k₂ * 2 := mul_le_mul_of_nonneg_left hDD hk₂0
  have claim3 : ∀ z' S', S'.card = 3 → FaceOf z L z' S' → ∀ x μ ν, PlaqIn z' L S' x μ ν →
      defect W₃ x μ ν ≤ k₃ * (k₂ * D) / L ^ 2 := by
    intro z' S' hS' hf x μ ν hp
    have hz' := hf.dvd hz
    have hD2L : 0 ≤ k₂ * D / (L : ℝ) ^ 2 := by positivity
    rw [defect_congr hp fun x μ h ↦ fillAll_face hF hu₂ hL hz' (by norm_num) hS' h]
    have h1 : FillData W₂ z' L S' (k₂ * D) := by
      refine ⟨fun x μ ν h ↦ ?_, fun h ↦ absurd (hS'.symm.trans h) (by norm_num)⟩
      obtain ⟨i, hi, h2, h3⟩ := hf.wall h
      exact claim2 _ _ (by rw [card_erase_of_mem hi, hS']) h2 x μ ν h3
    refine (hF.size W₂ z' S' hu₂ (by omega) _ hD2 h1 x μ ν hp).trans ?_
    rw [mul_div_assoc k₃]
    exact mul_le_mul_of_nonneg_right ((hCm hD2E).trans (le_max_right _ _)) hD2L
  -- the cell
  have hD3 : 0 ≤ k₃ * (k₂ * D) := by positivity
  have hD3E : k₃ * (k₂ * D) ≤ k₃ * (k₂ * 2) := mul_le_mul_of_nonneg_left hD2E hk₃0
  have hcard : (univ : Finset (Fin 4)).card = 4 := by rw [card_univ, Fintype.card_fin]
  have hself : FaceOf z L z univ := fun i ↦
    ⟨fun _ ↦ rfl, fun hi ↦ absurd (mem_univ i) hi⟩
  have hW₄ : defect (fillGrid F L b) x μ ν = defect (F W₃ z univ) x μ ν :=
    defect_congr hp fun x μ h ↦ fillAll_face hF hu₃ hL hz (by norm_num) hcard h
  rw [hW₄]
  have h1 : FillData W₃ z L univ (k₃ * (k₂ * D)) := by
    refine ⟨fun x μ ν h ↦ ?_, fun h ↦ absurd (hcard.symm.trans h) (by norm_num)⟩
    obtain ⟨i, hi, h2, h3⟩ := hself.wall h
    exact claim3 _ _ (by rw [card_erase_of_mem hi, hcard]) h2 x μ ν h3
  refine (hF.size W₃ z univ hu₃ (by omega) _ hD3 h1 x μ ν hp).trans ?_
  have hD3L : 0 ≤ k₃ * (k₂ * D) / (L : ℝ) ^ 2 := by positivity
  calc C (k₃ * (k₂ * D)) * (k₃ * (k₂ * D) / (L : ℝ) ^ 2)
      ≤ k₄ * (k₃ * (k₂ * D) / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right ((hCm hD3E).trans (le_max_right _ _)) hD3L
    _ = k₄ * (k₃ * k₂) * (D / (L : ℝ) ^ 2) := by ring

/-- The same with no bound on `D`: the products round the squares are never more than two away. -/
theorem defect_fillGrid_le (hCm : Monotone C) (hF : Fills C L F) (hb : UnitField b)
    (hL : 0 < L) (hz : ∀ i, (L : ℤ) ∣ z i) {D : ℝ} (hD : 0 ≤ D)
    (hsq : ∀ z' i k, i ≠ k → FaceOf z L z' {i, k} → square b L z' i k ≤ D)
    (hp : PlaqIn z L univ x μ ν) :
    defect (fillGrid F L b) x μ ν ≤ gridConst C * (D / (L : ℝ) ^ 2) := by
  have h0 : 0 ≤ gridConst C := zero_le_one.trans (one_le_gridConst C)
  rcases le_total D 2 with h | h
  · exact defect_fillGrid_le_of_le_two hCm hF hb hL hz hD h hsq hp
  · refine (defect_fillGrid_le_of_le_two hCm hF hb hL hz zero_le_two le_rfl
      (fun z' i k _ _ ↦ norm_runs_sub_le_two hb _ _ _ _ _ _ _ _ _) hp).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (sq_nonneg _)) h0

/-! ## Section 2. A filling that moves with the grid -/

theorem run_shiftField (b : Field4) (v y : Fin 4 → ℤ) (k : Fin 4) (n : ℕ) :
    run (shiftField b v) y k n = run b (y + v) k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ih]
    have e : up y k n + v = up (y + v) k n := add_right_comm _ _ _
    change run b (y + v) k n * b (up y k n + v) k = _
    rw [e]

theorem inFace_shift (h : InFace z L S x) : InFace 0 L S (x - z) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have := h.1 i hi
    change 0 ≤ x i - z i ∧ x i - z i ≤ 0 + L
    omega
  · change x i - z i = 0
    rw [h.2 i hi, sub_self]

theorem inFace_unshift (h : InFace 0 L S x) : InFace z L S (x + z) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 : 0 ≤ x i ∧ x i ≤ 0 + L := h.1 i hi
    change z i ≤ x i + z i ∧ x i + z i ≤ z i + L
    omega
  · have h1 : x i = 0 := h.2 i hi
    change x i + z i = z i
    rw [h1, zero_add]

theorem plaqIn_shift (h : PlaqIn z L S x μ ν) : PlaqIn 0 L S (x - z) μ ν := by
  refine ⟨h.left, h.right, h.ne, inFace_shift h.site, ?_, ?_⟩
  · have := h.room_left
    change x μ - z μ < 0 + L
    omega
  · have := h.room_right
    change x ν - z ν < 0 + L
    omega

theorem plaqIn_unshift (h : PlaqIn 0 L S x μ ν) : PlaqIn z L S (x + z) μ ν := by
  refine ⟨h.left, h.right, h.ne, inFace_unshift h.site, ?_, ?_⟩
  · have h1 : x μ < 0 + L := h.room_left
    change x μ + z μ < z μ + L
    omega
  · have h1 : x ν < 0 + L := h.room_right
    change x ν + z ν < z ν + L
    omega

theorem rimLink_shift (h : RimLink z L S x μ) : RimLink 0 L S (x - z) μ := by
  obtain ⟨⟨h1, h2, h3⟩, i, hi, hiμ, hw⟩ := h
  refine ⟨⟨h1, inFace_shift h2, ?_⟩, i, hi, hiμ, ?_⟩
  · change x μ - z μ < 0 + L
    omega
  · change x i - z i = 0 ∨ x i - z i = 0 + L
    have h4 : x i = z i ∨ x i = z i + L := hw
    omega

theorem rimPlaq_unshift (h : RimPlaq 0 L S x μ ν) : RimPlaq z L S (x + z) μ ν := by
  obtain ⟨h1, i, hi, hiμ, hiν, hw⟩ := h
  refine ⟨plaqIn_unshift h1, i, hi, hiμ, hiν, ?_⟩
  change x i + z i = z i ∨ x i + z i = z i + L
  have h4 : x i = 0 ∨ x i = 0 + L := hw
  omega

theorem fillData_shift {η : ℝ} (h : FillData b z L S η) : FillData (shiftField b z) 0 L S η := by
  refine ⟨fun x μ ν hq ↦ ?_, fun hS i hi k hk hik ↦ ?_⟩
  · rw [defect_shiftField]
    exact h.1 _ _ _ (rimPlaq_unshift hq)
  · have h1 := h.2 hS i hi k hk hik
    have e : ∀ j, up (0 : Fin 4 → ℤ) j L + z = up z j L := fun j ↦ by
      change 0 + Pi.single j (L : ℤ) + z = z + Pi.single j (L : ℤ)
      rw [zero_add, add_comm]
    rw [run_shiftField, run_shiftField, run_shiftField, run_shiftField, e, e, zero_add]
    exact h1

/-- **A FILLING THAT MOVES WITH THE GRID**: one filling of the cubes at the origin serves for all
    cubes. -/
theorem exists_moving_fills : ∃ C : ℝ → ℝ, Monotone C ∧
    ∃ f : ℕ → Field4 → Finset (Fin 4) → Field4, ∀ L : ℕ, 0 < L →
      Fills C L fun b z S x μ ↦ f L (shiftField b z) S (x - z) μ := by
  obtain ⟨C, _, hCm, hfill⟩ := exists_filling_all (ι := Fin 4)
  choose! f hf1 hf2 hf3 using hfill
  have hcard4 : ∀ S : Finset (Fin 4), S.card ≤ 4 := fun S ↦
    (card_le_univ S).trans_eq (Fintype.card_fin 4)
  refine ⟨C, hCm, fun L b S ↦ f b 0 L S, fun L hL ↦ ⟨fun b z S hb hS x μ ↦ ?_,
    fun b z S hb hS x μ h ↦ ?_, fun b z S hb hS η hη hd x μ ν hp ↦ ?_⟩⟩
  · exact hf1 _ 0 L S (unit_shiftField hb z) hL hS (hcard4 S) _ _
  · change f (shiftField b z) 0 L S (x - z) μ = b x μ
    rw [hf2 _ 0 L S (unit_shiftField hb z) hL hS (hcard4 S) _ _ (rimLink_shift h)]
    change b (x - z + z) μ = b x μ
    rw [sub_add_cancel]
  · have h1 := hf3 _ 0 L S (unit_shiftField hb z) hL hS (hcard4 S) η hη (fillData_shift hd) _ _ _
      (plaqIn_shift hp)
    have e : ∀ κ, next x κ - z = next (x - z) κ := fun κ ↦ by
      change x + Pi.single κ 1 - z = x - z + Pi.single κ 1
      abel
    have e2 : defect (fun x μ ↦ f (shiftField b z) 0 L S (x - z) μ) x μ ν =
        defect (f (shiftField b z) 0 L S) (x - z) μ ν := by
      change ‖f (shiftField b z) 0 L S (x - z) μ * f (shiftField b z) 0 L S (next x μ - z) ν -
        f (shiftField b z) 0 L S (x - z) ν * f (shiftField b z) 0 L S (next x ν - z) μ‖ = _
      rw [e, e]
      rfl
    exact e2.trans_le h1

/-- The filled field moves with the field when the move is one of the grid. -/
theorem shift_fillAll (f : Field4 → Finset (Fin 4) → Field4) (hL : 0 < L) {v : Fin 4 → ℤ}
    (hv : ∀ i, (L : ℤ) ∣ v i) (b : Field4) :
    shiftField (fillAll (fun b z S x μ ↦ f (shiftField b z) S (x - z) μ) L n b) v =
      fillAll (fun b z S x μ ↦ f (shiftField b z) S (x - z) μ) L n (shiftField b v) := by
  funext x μ
  have h1 : freeAxes L (x + v) μ = freeAxes L x μ := by
    ext i
    rw [mem_freeAxes, mem_freeAxes]
    have : (L : ℤ) ∣ (x + v) i ↔ (L : ℤ) ∣ x i := (dvd_add_left (hv i))
    rw [this]
  have h2 : corner L (x + v) = corner L x + v := by
    funext i
    refine corner_eq hL (dvd_add (corner_dvd L x i) (hv i)) ?_ ?_
    · change corner L x i + v i ≤ x i + v i
      have := corner_le hL x i
      omega
    · change x i + v i < corner L x i + v i + L
      have := lt_corner_add hL x i
      omega
  have h3 : shiftField b (corner L x + v) = shiftField (shiftField b v) (corner L x) := by
    funext w κ
    change b (w + (corner L x + v)) κ = b (w + corner L x + v) κ
    rw [add_assoc]
  change fillAll (fun b z S x μ ↦ f (shiftField b z) S (x - z) μ) L n b (x + v) μ = _
  unfold fillAll
  beta_reduce
  rw [h1, h2, h3, add_sub_add_right_eq_sub]
  rfl

theorem shift_fillGrid (f : Field4 → Finset (Fin 4) → Field4) (hL : 0 < L) {v : Fin 4 → ℤ}
    (hv : ∀ i, (L : ℤ) ∣ v i) (b : Field4) :
    shiftField (fillGrid (fun b z S x μ ↦ f (shiftField b z) S (x - z) μ) L b) v =
      fillGrid (fun b z S x μ ↦ f (shiftField b z) S (x - z) μ) L (shiftField b v) := by
  unfold fillGrid
  rw [shift_fillAll f hL hv, shift_fillAll f hL hv, shift_fillAll f hL hv]

end

end Aperanton.ACoarseFieldIsFilledOnTheWholeGrid4D
