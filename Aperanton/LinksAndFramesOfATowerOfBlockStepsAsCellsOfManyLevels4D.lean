/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The links and frames of a tower of block steps as cells of many levels

Namespace `Aperanton.LinksAndFramesOfATowerAsCells4D`.

## What it binds

A tower of `T` block steps of side `L` on the periodic lattice of four dimensions. The lattice of
the depth `j` has the sides `N μ * L ^ j` (`side`); the step `j` leads from the lattice of the
depth `j + 1` to that of the depth `j`. Its fields are the links of the finer lattice and, at every
fine site, one frame for each coarse site whose block holds it or lies next to it (`Beside`); these
are the fields of the step whose frames are drawn at random. A `Cell` is one such frame or one
link of one step. The coarsest field is held and is no cell.

## What it proves

1. ONE TORUS FOR ALL LATTICES (`place`, `dist_place_le`, `exists_shift`, `place_finer`). A site of
   the depth `j` has the place `z / L ^ j` on the torus with the sides `N μ`. Two sites of one
   lattice are close exactly when they differ by small whole numbers, and at most `(2 R + 1) ^ 4`
   sites lie within `R` steps of a site (`card_sites_le`).
2. THREE LEVELS FOR EVERY STEP (`Cell.lev`, `gap`): the frame of the own block, then the other
   frames, then the links. The spacing falls by a factor of at least `22` from level to level as
   soon as `L` is at least `22 ^ 3 = 10648` (`gap_ratio`).
3. THE CELL OF THE LEVEL BEFORE (`Cell.up`, `Cell.up_lev`, `Cell.up_dist`): for the frame of the
   own block a link of the coarser lattice at this block, for another frame the own one at the same
   site, for a link another frame at the same site.
4. THE CELLS SIT AS THE GEOMETRY OF THE MARKS ASKS (`cells_sits`), with at most
   `85 (2 L + 1) ^ 4` cells of the next level within one spacing (`card_kids_le`) and at most
   `85 (2 (18 (S + r) + 3) 484 + 1) ^ 4` cells of one level within one step (`card_mates_le`).
5. THE RANGE OF THE FACTORS IS THREE BLOCKS (`window`, `window_beside`, `window_move`,
   `link_of_window`): the frames of one coarse site, the links between them, the lines of one coarse
   link and this link have their places in one window, so one factor may read them all.

## The use

The exchange across a clean layer through all levels, for the law of all links and frames of a
tower of block steps over Wilson's weight with the coarsest field held.

## The proof

The distance on the torus is the largest distance of the coordinates on four circles; a whole
number over a coordinate gives its place, and the nearest whole number gives the converse. The
blocks and the lines are read in whole numbers over the coordinates, where no side has to be
large.

## The row

Root 2948 asks for cells of a metric space with levels, spacings and a cell of the level before;
this module supplies them for the links and frames of a tower of block steps on the lattice.

## The constants at the values the hypotheses force

`L ≥ 10648` is asked by the ratio `22` over three levels in one step. With the range `r = 3 L` and
`S ≥ 1` the numbers of cells are powers of `L` and `S`: `K` is about `85 (2 L) ^ 4` and `N` about
`85 (17424 (S + 3 L)) ^ 4`. Neither one reads the number `T` of the steps or the sides `N μ`.

## The controls

One step (`T = 1`): the cells are the fields of a single block step. `N 0 = 1`: a coarse site is
its own neighbour, and no other frame stands next to the own one along the first axis; hence the
hypothesis `2 ≤ N 0`. The forged claim leaves out `22 ^ 3 ≤ L`: at `L = 1` all lattices are one and
the spacing does not fall from the links of one step to the frames of the next one.

## The field it works towards

The class of a level of the tower, passed from the finer levels to the coarser one: the exchange
with a rate free of the number of levels, for the law that Wilson's weight gives to all levels.

## The names it supplies

`side`; `side_neZero`; `side_succ`; `side_cast`; `place`; `pow_side_pos`; `place_of_cast`;
`dist_place_le`; `exists_shift`; `card_sites_le`; `finer`; `place_finer`; `gap`; `gap_zero`;
`gap_one`; `gap_two`; `gap_pos`; `gap_ratio`; `gap_le`; `blockOf`; `Beside`; `beside_self`;
`beside_next`; `Kind`; `Cell`; `siteK`; `subK`; `codeK`; `subK_le`; `Cell.lev`; `Cell.pos`;
`metricCell`; `Cell.dist_def`; `codeK_injective`; `fintypeBeside`; `decEqCell`; `fintypeCell`;
`card_kinds_le`; `card_cells_le`; `upFrame`; `Cell.up`; `subK_of_eq`; `subK_of_ne`; `upFrame_own`;
`upFrame_other`; `subK_next`; `Cell.up_lev`; `dist_blockOf_le`; `Cell.up_dist`; `cells`;
`cells_sits`; `Cell.lev_lt`; `card_kids_le`; `card_mates_le`; `window`; `dist_window_le`;
`window_coarse`; `val_blockOf`; `window_move`; `window_own`; `window_shift`; `window_beside`;
`gap_ge`; `Cell.lev_le`; `dist_shift_le`; `link_of_window`; `link_of_close`;
`mem_reads_of_window`; `dist_first_le`; `card_start_le`.

## The domain of the statements

Every four sides `N μ ≥ 1`, with `N 0 ≥ 2` where a cell of the level before is taken; every number
`T` of steps; every side `L ≥ 1` of a step, and `L ≥ 10648` where the ratio of the spacings is used.
-/

set_option autoImplicit false

namespace Aperanton.LinksAndFramesOfATowerAsCells4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D

noncomputable section

/-! ## 1. The lattices of a tower and their places on one torus -/

section Places

/-- The sides of the lattice of the depth `j`: `L ^ j` times those of the coarsest one. -/
def side (N : Fin 4 → ℕ) (L j : ℕ) (μ : Fin 4) : ℕ := N μ * L ^ j

instance side_neZero (N : Fin 4 → ℕ) (L j : ℕ) [∀ μ, NeZero (N μ)] [NeZero L] (μ : Fin 4) :
    NeZero (side N L j μ) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (pow_ne_zero _ (NeZero.ne L))⟩

theorem side_succ (N : Fin 4 → ℕ) (L j : ℕ) (μ : Fin 4) :
    side N L (j + 1) μ = L * side N L j μ := by
  unfold side
  ring

theorem side_cast (N : Fin 4 → ℕ) (L j : ℕ) (μ : Fin 4) :
    ((side N L j μ : ℕ) : ℝ) = (N μ : ℝ) * (L : ℝ) ^ j := by
  unfold side
  push_cast
  ring

/-- The place of a site of the lattice of the depth `j` on the torus with the sides `N μ`: the
spacing of the coarsest lattice is one. -/
def place (N : Fin 4 → ℕ) (L j : ℕ) (z : Site4D (side N L j)) (μ : Fin 4) :
    AddCircle (N μ : ℝ) :=
  ((((z μ).val : ℝ) / (L : ℝ) ^ j : ℝ) : AddCircle (N μ : ℝ))

variable {N : Fin 4 → ℕ} {L : ℕ} [∀ μ, NeZero (N μ)] [NeZero L]

omit [∀ μ, NeZero (N μ)] in
theorem pow_side_pos (j : ℕ) : (0 : ℝ) < (L : ℝ) ^ j :=
  pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) j

/-- The place may be read off any whole number over the coordinate. -/
theorem place_of_cast {j : ℕ} (z : Site4D (side N L j)) (μ : Fin 4) {k : ℤ}
    (hk : (k : ZMod (side N L j μ)) = z μ) :
    place N L j z μ = (((k : ℝ) / (L : ℝ) ^ j : ℝ) : AddCircle (N μ : ℝ)) := by
  have hL := pow_side_pos (L := L) j
  have h1 : (((z μ).val : ℤ) : ZMod (side N L j μ)) = (k : ZMod (side N L j μ)) := by
    rw [hk, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h2 : (k : ℝ) - ((z μ).val : ℝ) = (N μ : ℝ) * (L : ℝ) ^ j * (q : ℝ) := by
    have h3 : ((k - ((z μ).val : ℤ) : ℤ) : ℝ) = (((side N L j μ : ℕ) : ℤ) * q : ℤ) := by rw [hq]
    push_cast at h3
    rwa [side_cast] at h3
  have h4 : ((z μ).val : ℝ) / (L : ℝ) ^ j - (k : ℝ) / (L : ℝ) ^ j = -((q : ℝ) * (N μ : ℝ)) := by
    rw [← sub_div, div_eq_iff hL.ne']
    linarith
  unfold place
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-q, ?_⟩
  rw [h4, zsmul_eq_mul]
  push_cast
  ring

/-- The distance of two sites, of one or of two lattices, from whole numbers over their
coordinates. -/
theorem dist_place_le {j j' : ℕ} (z : Site4D (side N L j)) (z' : Site4D (side N L j'))
    {k k' : Fin 4 → ℤ} (hk : ∀ μ, (k μ : ZMod (side N L j μ)) = z μ)
    (hk' : ∀ μ, (k' μ : ZMod (side N L j' μ)) = z' μ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ μ, |(k μ : ℝ) / (L : ℝ) ^ j - (k' μ : ℝ) / (L : ℝ) ^ j'| ≤ ρ) :
    dist (place N L j z) (place N L j' z') ≤ ρ := by
  refine (dist_pi_le_iff hρ).2 fun μ ↦ ?_
  rw [place_of_cast z μ (hk μ), place_of_cast z' μ (hk' μ), dist_eq_norm, ← AddCircle.coe_sub]
  refine le_trans ?_ (h μ)
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Two sites of one lattice at a small distance differ by small whole numbers. -/
theorem exists_shift {j : ℕ} (z z' : Site4D (side N L j)) {ρ : ℝ}
    (h : dist (place N L j z) (place N L j z') ≤ ρ / (L : ℝ) ^ j) (μ : Fin 4) :
    ∃ k : ℤ, |(k : ℝ)| ≤ ρ ∧ z' μ = z μ + (k : ZMod (side N L j μ)) := by
  have hL := pow_side_pos (L := L) j
  have h1 : dist (place N L j z μ) (place N L j z' μ) ≤ ρ / (L : ℝ) ^ j :=
    (dist_le_pi_dist _ _ μ).trans h
  unfold place at h1
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h1
  obtain ⟨r, hr⟩ : ∃ r : ℤ, |((z μ).val : ℝ) / (L : ℝ) ^ j - ((z' μ).val : ℝ) / (L : ℝ) ^ j -
      (r : ℝ) * (N μ : ℝ)| ≤ ρ / (L : ℝ) ^ j := ⟨_, h1⟩
  refine ⟨((z' μ).val : ℤ) - ((z μ).val : ℤ) + r * ((side N L j μ : ℕ) : ℤ), ?_, ?_⟩
  · have h2 : (((((z' μ).val : ℤ) - ((z μ).val : ℤ) + r * ((side N L j μ : ℕ) : ℤ)) : ℤ) : ℝ) =
        -((L : ℝ) ^ j * (((z μ).val : ℝ) / (L : ℝ) ^ j - ((z' μ).val : ℝ) / (L : ℝ) ^ j -
          (r : ℝ) * (N μ : ℝ))) := by
      have h3 : (L : ℝ) ^ j * (((z μ).val : ℝ) / (L : ℝ) ^ j) = ((z μ).val : ℝ) :=
        mul_div_cancel₀ _ hL.ne'
      have h4 : (L : ℝ) ^ j * (((z' μ).val : ℝ) / (L : ℝ) ^ j) = ((z' μ).val : ℝ) :=
        mul_div_cancel₀ _ hL.ne'
      rw [mul_sub, mul_sub, h3, h4]
      push_cast
      rw [side_cast]
      ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hL]
    calc (L : ℝ) ^ j * |((z μ).val : ℝ) / (L : ℝ) ^ j - ((z' μ).val : ℝ) / (L : ℝ) ^ j -
          (r : ℝ) * (N μ : ℝ)|
        ≤ (L : ℝ) ^ j * (ρ / (L : ℝ) ^ j) := mul_le_mul_of_nonneg_left hr hL.le
      _ = ρ := mul_div_cancel₀ _ hL.ne'
  · rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
      add_zero, add_sub_cancel]

/-- The number of the sites of one lattice within `R` steps of a site. -/
theorem card_sites_le {j : ℕ} (z : Site4D (side N L j)) (R : ℕ) :
    (Finset.univ.filter fun z' : Site4D (side N L j) ↦
      dist (place N L j z) (place N L j z') ≤ (R : ℝ) / (L : ℝ) ^ j).card ≤ (2 * R + 1) ^ 4 := by
  classical
  have h : (Finset.univ.filter fun z' : Site4D (side N L j) ↦
      dist (place N L j z) (place N L j z') ≤ (R : ℝ) / (L : ℝ) ^ j) ⊆
        (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)).image
          fun k μ ↦ z μ + ((k μ : ℤ) : ZMod (side N L j μ)) := by
    intro z' hz'
    choose k hk1 hk2 using exists_shift z z' (Finset.mem_filter.1 hz').2
    refine Finset.mem_image.2 ⟨k, Fintype.mem_piFinset.2 fun μ ↦ Finset.mem_Icc.2 ?_,
      funext fun μ ↦ (hk2 μ).symm⟩
    have h1 := abs_le.1 (hk1 μ)
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- A site of a lattice as a site of the next one. -/
def finer (N : Fin 4 → ℕ) (L j : ℕ) (y : Site4D (side N L j)) : Site4D (side N L (j + 1)) :=
  fun μ ↦ ((L * (y μ).val : ℕ) : ZMod (side N L (j + 1) μ))

theorem place_finer {j : ℕ} (y : Site4D (side N L j)) :
    place N L (j + 1) (finer N L j y) = place N L j y := by
  funext μ
  have hL1 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [place_of_cast (finer N L j y) μ (k := ((L * (y μ).val : ℕ) : ℤ))
    (by unfold finer; rw [Int.cast_natCast])]
  have h : (((L * (y μ).val : ℕ) : ℤ) : ℝ) / (L : ℝ) ^ (j + 1) = ((y μ).val : ℝ) / (L : ℝ) ^ j := by
    rw [pow_succ', Int.cast_natCast, Nat.cast_mul, mul_div_mul_left _ _ hL1]
  exact congrArg (fun x : ℝ ↦ (x : AddCircle (N μ : ℝ))) h

end Places

/-! ## 2. The spacings of the levels -/

section Gaps

/-- The spacing of the level `i`. Each step has three levels, `3 j`, `3 j + 1` and `3 j + 2`: the
frames of the own blocks, the other frames, and the links of the lattice of the depth `j + 1`, whose
spacing is `1 / L ^ (j + 1)`. The two levels of frames have `484` and `22` times this spacing. -/
def gap (L i : ℕ) : ℝ := 22 ^ (2 - i % 3) / (L : ℝ) ^ (i / 3 + 1)

theorem gap_zero (L q : ℕ) : gap L (3 * q) = 484 / (L : ℝ) ^ (q + 1) := by
  unfold gap
  rw [show 3 * q % 3 = 0 by omega, show 3 * q / 3 = q by omega]
  norm_num

theorem gap_one (L q : ℕ) : gap L (3 * q + 1) = 22 / (L : ℝ) ^ (q + 1) := by
  unfold gap
  rw [show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 1) / 3 = q by omega]
  norm_num

theorem gap_two (L q : ℕ) : gap L (3 * q + 2) = 1 / (L : ℝ) ^ (q + 1) := by
  unfold gap
  rw [show (3 * q + 2) % 3 = 2 by omega, show (3 * q + 2) / 3 = q by omega]
  norm_num

theorem gap_pos {L : ℕ} (hL : 0 < L) (i : ℕ) : 0 < gap L i :=
  div_pos (by positivity) (pow_pos (Nat.cast_pos.2 hL) _)

/-- The spacing falls by a factor of at least `22` from level to level when a step has at least
`22 ^ 3` sites a side. -/
theorem gap_ratio {L : ℕ} (hL : 22 ^ 3 ≤ L) (i : ℕ) : 22 * gap L (i + 1) ≤ gap L i := by
  have hL' : (10648 : ℝ) ≤ (L : ℝ) := by
    have h1 : (22 ^ 3 : ℕ) = 10648 := by norm_num
    rw [h1] at hL
    exact_mod_cast hL
  have hL0 : (0 : ℝ) < (L : ℝ) := by linarith
  obtain ⟨q, h | h | h⟩ : ∃ q, i = 3 * q ∨ i = 3 * q + 1 ∨ i = 3 * q + 2 := ⟨i / 3, by omega⟩
  · rw [h, gap_one, gap_zero]
    exact le_of_eq (by ring)
  · rw [h, show 3 * q + 1 + 1 = 3 * q + 2 by ring, gap_two, gap_one]
    exact le_of_eq (by ring)
  · rw [h, show 3 * q + 2 + 1 = 3 * (q + 1) by ring, gap_zero, gap_two, ← mul_div_assoc,
      div_le_div_iff₀ (pow_pos hL0 _) (pow_pos hL0 _), pow_succ _ (q + 1)]
    have h1 := mul_le_mul_of_nonneg_left hL' (pow_pos hL0 (q + 1)).le
    linarith

/-- Every spacing of the step `q` is at most `484` times that of its links. -/
theorem gap_le {L : ℕ} (hL : 0 < L) {i q : ℕ} (hi : i / 3 = q) :
    gap L i ≤ 484 / (L : ℝ) ^ (q + 1) := by
  have hL0 := pow_pos (Nat.cast_pos.2 hL : (0 : ℝ) < (L : ℝ)) (q + 1)
  obtain h | h | h : i = 3 * q ∨ i = 3 * q + 1 ∨ i = 3 * q + 2 := by omega
  · exact le_of_eq (by rw [h, gap_zero])
  · rw [h, gap_one]
    exact div_le_div_of_nonneg_right (by norm_num) hL0.le
  · rw [h, gap_two]
    exact div_le_div_of_nonneg_right (by norm_num) hL0.le

end Gaps

/-! ## 3. The cells: the frames and the links of every step -/

section CellDefs

/-- The coarse site whose block holds a fine site. -/
def blockOf (L : ℕ) {Nf Nc : Fin 4 → ℕ} (z : Site4D Nf) : Site4D Nc :=
  fun μ ↦ (((z μ).val / L : ℕ) : ZMod (Nc μ))

/-- The fine site `z` lies in the block of the coarse site `y`, or in a block next to it. -/
def Beside (L : ℕ) {Nf Nc : Fin 4 → ℕ} (y : Site4D Nc) (z : Site4D Nf) : Prop :=
  ∃ t : Fin 4 → Fin 3, ∀ μ, (blockOf L z : Site4D Nc) μ + 1 = y μ + ((t μ : ℕ) : ZMod (Nc μ))

theorem beside_self (L : ℕ) {Nf Nc : Fin 4 → ℕ} (z : Site4D Nf) :
    Beside L (blockOf L z : Site4D Nc) z :=
  ⟨fun _ ↦ 1, fun μ ↦ by simp⟩

theorem beside_next (L : ℕ) {Nf Nc : Fin 4 → ℕ} (z : Site4D Nf) :
    Beside L ((blockOf L z : Site4D Nc) + Pi.single 0 1) z := by
  refine ⟨fun μ ↦ if μ = 0 then 0 else 1, fun μ ↦ ?_⟩
  rw [Pi.add_apply]
  by_cases h : μ = 0
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h]
    simp [h]

/-- What sits at a site of the lattice of the depth `j + 1`: the frame of a coarse site beside it,
or a link. -/
abbrev Kind (N : Fin 4 → ℕ) (L j : ℕ) : Type :=
  {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside L x.1 x.2} ⊕
    Link4D (side N L (j + 1))

/-- THE CELLS OF A TOWER OF `T` STEPS: for every step `j < T`, from the lattice of the depth `j + 1`
to that of the depth `j`, the values of the frames of the coarse sites at the fine sites beside
them, and the links of the finer lattice. The coarsest field is no cell: it is held. -/
structure Cell (N : Fin 4 → ℕ) (L T : ℕ) where
  /-- the step -/
  step : ℕ
  /-- there are `T` steps -/
  lt : step < T
  /-- a frame at a site, or a link -/
  kind : Kind N L step

variable {N : Fin 4 → ℕ} {L T j : ℕ}

/-- The fine site of a cell. -/
def siteK : Kind N L j → Site4D (side N L (j + 1)) := Sum.elim (fun x ↦ x.1.2) fun e ↦ e.1

open scoped Classical in
/-- The place of a cell in the order of its step: the frame of the own block first, then the other
frames, then the links. -/
def subK : Kind N L j → ℕ :=
  Sum.elim (fun x ↦ if x.1.1 = blockOf L x.1.2 then 0 else 1) fun _ ↦ 2

/-- The cells at one site are told apart by the block and by the axis. -/
def codeK : Kind N L j → (Fin 4 → Fin 3) ⊕ Fin 4 :=
  Sum.elim (fun x ↦ Sum.inl x.2.choose) fun e ↦ Sum.inr e.2

theorem subK_le (k : Kind N L j) : subK k ≤ 2 := by
  rcases k with x | e
  · unfold subK
    rw [Sum.elim_inl]
    split_ifs <;> omega
  · exact le_rfl

/-- The level of a cell. -/
def Cell.lev (c : Cell N L T) : ℕ := 3 * c.step + subK c.kind

/-- The place of a cell on the torus. -/
def Cell.pos (c : Cell N L T) : (μ : Fin 4) → AddCircle (N μ : ℝ) :=
  place N L (c.step + 1) (siteK c.kind)

instance metricCell : PseudoMetricSpace (Cell N L T) :=
  PseudoMetricSpace.induced Cell.pos inferInstance

theorem Cell.dist_def (c c' : Cell N L T) : dist c c' = dist c.pos c'.pos := rfl

theorem codeK_injective : Function.Injective fun k : Kind N L j ↦ (siteK k, codeK k) := by
  rintro (x | e) (x' | e') h
  · have h1 : x.1.2 = x'.1.2 := congrArg Prod.fst h
    have h2 : x.2.choose = x'.2.choose := Sum.inl.inj (congrArg Prod.snd h)
    have h3 := x.2.choose_spec
    have h4 := x'.2.choose_spec
    have h5 : x.1.1 = x'.1.1 := by
      funext μ
      have a := h3 μ
      have b := h4 μ
      rw [← h2] at b
      rw [← h1] at b
      exact add_right_cancel (a.symm.trans b)
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h5 h1))
  · have h2 : (Sum.inl x.2.choose : (Fin 4 → Fin 3) ⊕ Fin 4) = Sum.inr e'.2 := congrArg Prod.snd h
    exact absurd h2 Sum.inl_ne_inr
  · have h2 : (Sum.inr e.2 : (Fin 4 → Fin 3) ⊕ Fin 4) = Sum.inl x'.2.choose := congrArg Prod.snd h
    exact absurd h2 Sum.inr_ne_inl
  · have h0 := congrArg Prod.fst h
    have h1 : e.1 = e'.1 := h0
    have h2 : e.2 = e'.2 := Sum.inr.inj (congrArg Prod.snd h)
    exact congrArg Sum.inr (Prod.ext h1 h2)

variable [∀ μ, NeZero (N μ)] [NeZero L]

instance fintypeBeside :
    Fintype {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside L x.1 x.2} :=
  Fintype.ofFinite _

instance decEqCell : DecidableEq (Cell N L T) := Classical.decEq _

instance fintypeCell : Fintype (Cell N L T) :=
  Fintype.ofSurjective
    (fun s : Σ j : Fin T, Kind N L (j : ℕ) ↦ (⟨s.1, s.1.2, s.2⟩ : Cell N L T))
    fun c ↦ ⟨⟨⟨c.step, c.lt⟩, c.kind⟩, rfl⟩

/-- The number of the cells of one step at the sites within `R` steps of a site: at most `85` for
each site, `81` frames and `4` links. -/
theorem card_kinds_le (z : Site4D (side N L (j + 1))) (R : ℕ) :
    (Finset.univ.filter fun k : Kind N L j ↦ dist (place N L (j + 1) z)
      (place N L (j + 1) (siteK k)) ≤ (R : ℝ) / (L : ℝ) ^ (j + 1)).card ≤
        85 * (2 * R + 1) ^ 4 := by
  classical
  have h1 := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun k : Kind N L j ↦ dist (place N L (j + 1) z)
      (place N L (j + 1) (siteK k)) ≤ (R : ℝ) / (L : ℝ) ^ (j + 1))
    (t := (Finset.univ.filter fun z' : Site4D (side N L (j + 1)) ↦ dist (place N L (j + 1) z)
      (place N L (j + 1) z') ≤ (R : ℝ) / (L : ℝ) ^ (j + 1)) ×ˢ
        (Finset.univ : Finset ((Fin 4 → Fin 3) ⊕ Fin 4)))
    (fun k ↦ (siteK k, codeK k))
    (fun k hk ↦ Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2⟩, Finset.mem_univ _⟩))
    codeK_injective.injOn
  have h2 : (Finset.univ : Finset ((Fin 4 → Fin 3) ⊕ Fin 4)).card = 85 := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  rw [Finset.card_product, h2] at h1
  calc _ ≤ _ := h1
    _ ≤ (2 * R + 1) ^ 4 * 85 := Nat.mul_le_mul_right _ (card_sites_le z R)
    _ = 85 * (2 * R + 1) ^ 4 := Nat.mul_comm _ _

theorem card_cells_le (z : Site4D (side N L (j + 1))) (R : ℕ) :
    (Finset.univ.filter fun c : Cell N L T ↦ c.step = j ∧
      dist (place N L (j + 1) z) c.pos ≤ (R : ℝ) / (L : ℝ) ^ (j + 1)).card ≤
        85 * (2 * R + 1) ^ 4 := by
  classical
  by_cases hj : j < T
  · refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun k : Kind N L j ↦
      dist (place N L (j + 1) z) (place N L (j + 1) (siteK k)) ≤
        (R : ℝ) / (L : ℝ) ^ (j + 1)).image fun k ↦ (⟨j, hj, k⟩ : Cell N L T)) ?_)
      (Finset.card_image_le.trans (card_kinds_le z R))
    intro c hc
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨i, hi, k⟩ := c
    change i = j at h1
    subst h1
    exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  · have h : (Finset.univ.filter fun c : Cell N L T ↦ c.step = j ∧
        dist (place N L (j + 1) z) c.pos ≤ (R : ℝ) / (L : ℝ) ^ (j + 1)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c _ hc ↦ hj (hc.1 ▸ c.lt)
    rw [h, Finset.card_empty]
    exact Nat.zero_le _

end CellDefs

/-! ## 4. The cell of the level before -/

section Up

variable {N : Fin 4 → ℕ} {L T j : ℕ}

open scoped Classical in
/-- The cell of the level before a frame: the link of the coarser lattice at the coarse site for
the frame of the own block, and this frame for the other ones. -/
def upFrame : (j : ℕ) → j < T →
    {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside L x.1 x.2} → Cell N L T
  | 0, h, x => ⟨0, h, Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩⟩
  | j + 1, h, x => if x.1.1 = blockOf L x.1.2 then ⟨j, Nat.lt_of_succ_lt h, Sum.inr (x.1.1, 0)⟩
      else ⟨j + 1, h, Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩⟩

/-- The cell of the level before that holds a cell. -/
def Cell.up (c : Cell N L T) : Cell N L T :=
  Sum.elim (upFrame c.step c.lt) (fun e ↦ ⟨c.step, c.lt,
    Sum.inl ⟨(blockOf L e.1 + Pi.single 0 1, e.1), beside_next L e.1⟩⟩) c.kind

theorem subK_of_eq {x : {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside L x.1 x.2}}
    (h : x.1.1 = blockOf L x.1.2) : subK (Sum.inl x : Kind N L j) = 0 := ite_eq_left h

theorem subK_of_ne {x : {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside L x.1 x.2}}
    (h : x.1.1 ≠ blockOf L x.1.2) : subK (Sum.inl x : Kind N L j) = 1 := ite_eq_right h

theorem upFrame_own (hj : j + 1 < T)
    {x : {x : Site4D (side N L (j + 1)) × Site4D (side N L (j + 1 + 1)) // Beside L x.1 x.2}}
    (h : x.1.1 = blockOf L x.1.2) :
    upFrame (j + 1) hj x = ⟨j, Nat.lt_of_succ_lt hj, Sum.inr (x.1.1, 0)⟩ := ite_eq_left h

theorem upFrame_other : ∀ (j : ℕ) (hj : j < T)
    (x : {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside L x.1 x.2}),
    x.1.1 ≠ blockOf L x.1.2 →
      upFrame j hj x = ⟨j, hj, Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩⟩
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => ite_eq_right h

variable [∀ μ, NeZero (N μ)] [NeZero L]

omit [∀ μ, NeZero (N μ)] in
theorem subK_next (hN : 2 ≤ N 0) (z : Site4D (side N L (j + 1))) :
    subK (Sum.inl ⟨(blockOf L z + Pi.single 0 1, z), beside_next L z⟩ : Kind N L j) = 1 := by
  have h1 : 1 < side N L j 0 := by
    have h2 : 1 ≤ L ^ j := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne L))
    have h3 := Nat.mul_le_mul hN h2
    unfold side
    omega
  have : Fact (1 < side N L j 0) := ⟨h1⟩
  have h : (blockOf L z + Pi.single 0 1 : Site4D (side N L j)) ≠ blockOf L z := by
    intro h2
    have h3 := congrFun h2 0
    rw [Pi.add_apply, Pi.single_eq_same] at h3
    exact one_ne_zero (add_eq_left.1 h3)
  exact subK_of_ne h

omit [∀ μ, NeZero (N μ)] in
theorem Cell.up_lev (hN : 2 ≤ N 0) (c : Cell N L T) (hc : 0 < c.lev) : c.up.lev + 1 = c.lev := by
  obtain ⟨i, hi, x | e⟩ := c
  · by_cases hx : x.1.1 = blockOf L x.1.2
    · have h1 : (⟨i, hi, Sum.inl x⟩ : Cell N L T).lev = 3 * i + 0 :=
        congrArg (fun t ↦ 3 * i + t) (subK_of_eq hx)
      cases i with
      | zero =>
        rw [h1] at hc
        exact absurd hc (lt_irrefl _)
      | succ i =>
        have h2 : (⟨i + 1, hi, Sum.inl x⟩ : Cell N L T).up =
            ⟨i, Nat.lt_of_succ_lt hi, Sum.inr (x.1.1, 0)⟩ := upFrame_own hi hx
        rw [h1, h2]
        change 3 * i + 2 + 1 = 3 * (i + 1) + 0
        ring
    · have h1 : (⟨i, hi, Sum.inl x⟩ : Cell N L T).lev = 3 * i + 1 :=
        congrArg (fun t ↦ 3 * i + t) (subK_of_ne hx)
      have h2 : (⟨i, hi, Sum.inl x⟩ : Cell N L T).up =
          ⟨i, hi, Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩⟩ :=
        upFrame_other i hi x hx
      have h3 : subK (Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩ : Kind N L i) = 0 :=
        subK_of_eq rfl
      rw [h1, h2]
      change 3 * i + subK (Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩ : Kind N L i) +
        1 = 3 * i + 1
      omega
  · have h3 := subK_next (L := L) (j := i) hN e.1
    change 3 * i + subK (Sum.inl ⟨(blockOf L e.1 + Pi.single 0 1, e.1), beside_next L e.1⟩ :
      Kind N L i) + 1 = 3 * i + 2
    omega

/-- The block of a fine site lies within one coarse spacing of it. -/
theorem dist_blockOf_le (z : Site4D (side N L (j + 2))) :
    dist (place N L (j + 2) z) (place N L (j + 1) (blockOf L z)) ≤ 1 / (L : ℝ) ^ (j + 1) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hX : (0 : ℝ) < (L : ℝ) ^ (j + 1) := pow_pos hL0 _
  refine dist_place_le z (blockOf L z) (k := fun μ ↦ ((z μ).val : ℤ))
    (k' := fun μ ↦ (((z μ).val / L : ℕ) : ℤ)) (fun μ ↦ ?_) (fun μ ↦ ?_)
    (div_nonneg zero_le_one hX.le) fun μ ↦ ?_
  · exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  · exact Int.cast_natCast _
  · obtain ⟨v, hv⟩ : ∃ v, v = (z μ).val := ⟨_, rfl⟩
    simp only [← hv, Int.cast_natCast]
    have h1 : (v : ℝ) = (L : ℝ) * ((v / L : ℕ) : ℝ) + ((v % L : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod v L).symm
    have h2 : ((v % L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.mod_lt v hL).le
    have h3 : (v : ℝ) / (L : ℝ) ^ (j + 2) - ((v / L : ℕ) : ℝ) / (L : ℝ) ^ (j + 1) =
        ((v % L : ℕ) : ℝ) / ((L : ℝ) ^ (j + 1) * (L : ℝ)) := by
      rw [show j + 2 = j + 1 + 1 by ring, pow_succ _ (j + 1), eq_div_iff (mul_pos hX hL0).ne',
        sub_mul, div_mul_cancel₀ _ (mul_pos hX hL0).ne', ← mul_assoc, div_mul_cancel₀ _ hX.ne']
      linarith
    rw [h3, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hX hL0).le),
      div_le_div_iff₀ (mul_pos hX hL0) hX]
    have h4 := mul_le_mul_of_nonneg_right h2 hX.le
    linarith

theorem Cell.up_dist (c : Cell N L T) (hc : 0 < c.lev) : dist c c.up ≤ gap L c.up.lev := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨i, hi, x | e⟩ := c
  · by_cases hx : x.1.1 = blockOf L x.1.2
    · cases i with
      | zero =>
        have h1 : (⟨0, hi, Sum.inl x⟩ : Cell N L T).lev = 3 * 0 + 0 :=
          congrArg (fun t ↦ 3 * 0 + t) (subK_of_eq hx)
        rw [h1] at hc
        exact absurd hc (lt_irrefl _)
      | succ i =>
        have h2 : (⟨i + 1, hi, Sum.inl x⟩ : Cell N L T).up =
            ⟨i, Nat.lt_of_succ_lt hi, Sum.inr (x.1.1, 0)⟩ := upFrame_own hi hx
        rw [h2]
        change dist (place N L (i + 2) x.1.2) (place N L (i + 1) x.1.1) ≤ gap L (3 * i + 2)
        rw [gap_two, hx]
        exact dist_blockOf_le x.1.2
    · have h2 : (⟨i, hi, Sum.inl x⟩ : Cell N L T).up =
          ⟨i, hi, Sum.inl ⟨(blockOf L x.1.2, x.1.2), beside_self L x.1.2⟩⟩ :=
        upFrame_other i hi x hx
      rw [h2]
      change dist (place N L (i + 1) x.1.2) (place N L (i + 1) x.1.2) ≤ _
      rw [dist_self]
      exact (gap_pos hL _).le
  · change dist (place N L (i + 1) e.1) (place N L (i + 1) e.1) ≤ _
    rw [dist_self]
    exact (gap_pos hL _).le

end Up

/-! ## 5. The cells have the places that the geometry of the marks asks -/

section Tower

variable {N : Fin 4 → ℕ} {L T : ℕ} [∀ μ, NeZero (N μ)] [NeZero L]

/-- THE CELLS OF A TOWER AS CELLS OF MANY LEVELS, with the distances `far` and `tow` to the place
where two laws may differ and to the place where they are compared. -/
def cells (far tow : Cell N L T → ℝ) (s S r : ℝ) : Cells (Cell N L T) where
  lev := Cell.lev
  far := far
  tow := tow
  up := Cell.up
  ell := gap L
  s := s
  S := S
  r := r

variable {far tow : Cell N L T → ℝ} {s S r : ℝ}

/-- For steps of at least `22 ^ 3 = 10648` sites a side the cells of a tower sit as the geometry of
the marks asks. -/
theorem cells_sits (hL : 22 ^ 3 ≤ L) (hN : 2 ≤ N 0) (hfar : ∀ x y, far x ≤ far y + dist x y)
    (htow : ∀ x y, tow x ≤ tow y + dist x y) (h1 : 1 ≤ s) (h2 : s ≤ S) (h3 : 1 ≤ r) :
    (cells far tow s S r).Sits where
  one_le_s := h1
  s_le := h2
  one_le_r := h3
  pos := gap_pos (Nat.pos_of_ne_zero (NeZero.ne L))
  ratio := gap_ratio hL
  far_le := hfar
  tow_le := htow
  up_lev := fun x hx _ ↦ Cell.up_lev hN x hx
  up_dist := fun x hx _ ↦ Cell.up_dist x hx

omit [∀ μ, NeZero (N μ)] [NeZero L] in
/-- The levels of a tower of `T` steps are below `3 T`. -/
theorem Cell.lev_lt (c : Cell N L T) : c.lev < 3 * T := by
  have h1 := subK_le c.kind
  have h2 := c.lt
  unfold Cell.lev
  omega

/-- THE CELLS OF THE NEXT LEVEL within one spacing of a cell: their number reads the side of a step
and nothing else. -/
theorem card_kids_le (hL : 22 ^ 3 ≤ L) (m : Cell N L T) :
    ((cells far tow s S r).kids m).card ≤ 85 * (2 * L + 1) ^ 4 := by
  classical
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : 484 ≤ L := le_trans (by norm_num) hL
  have hk : ∀ x, x ∈ (cells far tow s S r).kids m → x.lev = m.lev + 1 ∧ dist x m ≤ gap L m.lev :=
    fun x hx ↦ Cells.mem_kids.1 hx
  have h0 := subK_le m.kind
  have hm : m.lev = 3 * m.step + subK m.kind := rfl
  rcases Nat.lt_or_ge (subK m.kind) 2 with h1 | h1
  · refine (Finset.card_le_card (t := Finset.univ.filter fun c : Cell N L T ↦ c.step = m.step ∧
      dist (place N L (m.step + 1) (siteK m.kind)) c.pos ≤
        ((484 : ℕ) : ℝ) / (L : ℝ) ^ (m.step + 1)) fun x hx ↦ ?_).trans
      ((card_cells_le (siteK m.kind) 484).trans ?_)
    · obtain ⟨h2, h3⟩ := hk x hx
      have h4 := subK_le x.kind
      have h5 : x.lev = 3 * x.step + subK x.kind := rfl
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, ?_⟩
      rw [dist_comm] at h3
      refine h3.trans ((gap_le hL0 (q := m.step) (by omega)).trans (le_of_eq ?_))
      norm_num
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  · refine (Finset.card_le_card (t := Finset.univ.filter fun c : Cell N L T ↦ c.step = m.step + 1 ∧
      dist (place N L (m.step + 1 + 1) (finer N L (m.step + 1) (siteK m.kind))) c.pos ≤
        (L : ℝ) / (L : ℝ) ^ (m.step + 1 + 1)) fun x hx ↦ ?_).trans (card_cells_le _ L)
    obtain ⟨h2, h3⟩ := hk x hx
    have h4 := subK_le x.kind
    have h5 : x.lev = 3 * x.step + subK x.kind := rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, ?_⟩
    rw [place_finer]
    rw [dist_comm] at h3
    refine h3.trans (le_of_eq ?_)
    rw [show m.lev = 3 * m.step + 2 by omega, gap_two, pow_succ' _ (m.step + 1), ← div_div,
      div_self (Nat.cast_ne_zero.2 hL0.ne')]

/-- THE CELLS OF ONE LEVEL within one step of the marks: their number reads the numbers `S` and `r`
and nothing else. -/
theorem card_mates_le {S₀ r₀ : ℕ} (hS : S = S₀) (hr : r = r₀) (x : Cell N L T) :
    ((cells far tow s S r).mates x).card ≤
      85 * (2 * ((18 * (S₀ + r₀) + 3) * 484) + 1) ^ 4 := by
  classical
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  refine (Finset.card_le_card (t := Finset.univ.filter fun c : Cell N L T ↦ c.step = x.step ∧
    dist (place N L (x.step + 1) (siteK x.kind)) c.pos ≤
      (((18 * (S₀ + r₀) + 3) * 484 : ℕ) : ℝ) / (L : ℝ) ^ (x.step + 1)) fun y hy ↦ ?_).trans
    (card_cells_le _ _)
  have h1 : y.lev = x.lev ∧ dist x y ≤ (cells far tow s S r).reach x.lev := Cells.mem_mates.1 hy
  obtain ⟨h2, h3⟩ := h1
  have h4 := subK_le y.kind
  have h5 := subK_le x.kind
  have h6 : y.lev = 3 * y.step + subK y.kind := rfl
  have h7 : x.lev = 3 * x.step + subK x.kind := rfl
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, h3.trans ?_⟩
  have h8 : (cells far tow s S r).reach x.lev = (18 * (S + r) + 3) * gap L x.lev := by
    change 18 * (S * gap L x.lev + r * gap L x.lev) + 3 * gap L x.lev = _
    ring
  have h9 : (0 : ℝ) ≤ 18 * (S + r) + 3 := by
    rw [hS, hr]
    positivity
  rw [h8]
  refine (mul_le_mul_of_nonneg_left (gap_le hL0 (q := x.step) (by omega)) h9).trans (le_of_eq ?_)
  rw [hS, hr]
  push_cast
  ring

end Tower

/-! ## 6. The places that one factor of a step may read -/

section Windows

variable {N : Fin 4 → ℕ} {L T j : ℕ}

/-- THE WINDOW OF A COARSE SITE `y`: the places of the lattice of the depth `j + 1` whose
coordinates lie between one block below the block of `y` and one block above it. -/
def window (N : Fin 4 → ℕ) (L j : ℕ) (y : Site4D (side N L j)) :
    Set ((μ : Fin 4) → AddCircle (N μ : ℝ)) :=
  {p | ∃ k : Fin 4 → ℤ,
    (∀ μ, p μ = (((k μ : ℝ) / (L : ℝ) ^ (j + 1) : ℝ) : AddCircle (N μ : ℝ))) ∧
      ∀ μ, (L : ℤ) * ((y μ).val : ℤ) - L ≤ k μ ∧ k μ ≤ (L : ℤ) * ((y μ).val : ℤ) + 2 * L}

/-- Two places of one window are at most three blocks apart. -/
theorem dist_window_le {y : Site4D (side N L j)} {p p' : (μ : Fin 4) → AddCircle (N μ : ℝ)}
    (hp : p ∈ window N L j y) (hp' : p' ∈ window N L j y) :
    dist p p' ≤ 3 * (L : ℝ) / (L : ℝ) ^ (j + 1) := by
  obtain ⟨k, hk, hb⟩ := hp
  obtain ⟨k', hk', hb'⟩ := hp'
  have hX : (0 : ℝ) ≤ (L : ℝ) ^ (j + 1) := pow_nonneg (Nat.cast_nonneg L) _
  have h0 : (0 : ℝ) ≤ 3 * (L : ℝ) / (L : ℝ) ^ (j + 1) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg L)) hX
  refine (dist_pi_le_iff h0).2 fun μ ↦ ?_
  rw [hk μ, hk' μ, dist_eq_norm, ← AddCircle.coe_sub, ← sub_div]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hX]
  have h1 : (k' μ - 3 * (L : ℤ) : ℤ) ≤ k μ := by linarith [(hb μ).1, (hb' μ).2]
  have h2 : (k μ : ℤ) ≤ k' μ + 3 * (L : ℤ) := by linarith [(hb μ).2, (hb' μ).1]
  have h3 : ((k' μ - 3 * (L : ℤ) : ℤ) : ℝ) ≤ ((k μ : ℤ) : ℝ) := Int.cast_le.2 h1
  have h4 : ((k μ : ℤ) : ℝ) ≤ ((k' μ + 3 * (L : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h2
  push_cast at h3 h4
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hX

variable [∀ μ, NeZero (N μ)] [NeZero L]

omit [∀ μ, NeZero (N μ)] in
/-- The place of a coarse site lies in its window. -/
theorem window_coarse (y : Site4D (side N L j)) : place N L j y ∈ window N L j y := by
  have hL1 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hL2 : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg L
  refine ⟨fun μ ↦ (L : ℤ) * ((y μ).val : ℤ), fun μ ↦ ?_, fun μ ↦ ⟨by linarith, by linarith⟩⟩
  have h : ((y μ).val : ℝ) / (L : ℝ) ^ j =
      (((L : ℤ) * ((y μ).val : ℤ) : ℤ) : ℝ) / (L : ℝ) ^ (j + 1) := by
    rw [pow_succ', Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_mul_left _ _ hL1]
  exact congrArg (fun x : ℝ ↦ (x : AddCircle (N μ : ℝ))) h

/-- The block of a fine site is read off its coordinates without a remainder. -/
theorem val_blockOf (z : Site4D (side N L (j + 1))) (μ : Fin 4) :
    ((blockOf L z : Site4D (side N L j)) μ).val = (z μ).val / L :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (by rw [← side_succ]; exact ZMod.val_lt _))

/-- A site at most one block above a site of the block of `y` along every axis lies in the
window of `y`. -/
theorem window_move {z z' : Site4D (side N L (j + 1))} {d : Fin 4 → ℕ} (hd : ∀ μ, d μ ≤ L)
    (h : ∀ μ, z' μ = z μ + ((d μ : ℕ) : ZMod (side N L (j + 1) μ))) :
    place N L (j + 1) z' ∈ window N L j (blockOf L z) := by
  refine ⟨fun μ ↦ (((z μ).val + d μ : ℕ) : ℤ), fun μ ↦ place_of_cast z' μ ?_, fun μ ↦ ?_⟩
  · rw [Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val, h μ]
  · beta_reduce
    rw [val_blockOf]
    have h1 : (z μ).val = L * ((z μ).val / L) + (z μ).val % L := (Nat.div_add_mod _ L).symm
    have h2 := Nat.mod_lt (z μ).val (Nat.pos_of_ne_zero (NeZero.ne L))
    have h3 := hd μ
    obtain ⟨q, hq⟩ : ∃ q, q = L * ((z μ).val / L) := ⟨_, rfl⟩
    rw [← hq] at h1
    have h4 : (L : ℤ) * (((z μ).val / L : ℕ) : ℤ) = (q : ℤ) := by
      rw [hq, Nat.cast_mul]
    rw [h4]
    omega

/-- The site itself. -/
theorem window_own (z : Site4D (side N L (j + 1))) :
    place N L (j + 1) z ∈ window N L j (blockOf L z) :=
  window_move (d := fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) fun μ ↦ by simp

theorem window_shift (z : Site4D (side N L (j + 1))) (ν : Fin 4) :
    place N L (j + 1) (shiftSite4D z ν) ∈ window N L j (blockOf L z) := by
  refine window_move (d := fun μ ↦ if μ = ν then 1 else 0) (fun μ ↦ ?_) fun μ ↦ ?_
  · have := Nat.pos_of_ne_zero (NeZero.ne L)
    split_ifs <;> omega
  · unfold shiftSite4D
    by_cases h : μ = ν
    · subst h
      simp
    · rw [Function.update_of_ne h]
      simp [h]

/-- A fine site beside a coarse one, and the next site along any axis, lie in its window. -/
theorem window_beside {y : Site4D (side N L j)} {z : Site4D (side N L (j + 1))}
    (h : Beside L y z) : place N L (j + 1) z ∈ window N L j y := by
  obtain ⟨t, ht⟩ := h
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : ∀ μ, ∃ q : ℤ, ((((z μ).val / L : ℕ) : ℤ) + 1) -
      (((y μ).val : ℤ) + ((t μ : ℕ) : ℤ)) = ((side N L j μ : ℕ) : ℤ) * q := by
    intro μ
    have h2 := ht μ
    have h3 : ((((y μ).val : ℤ) + ((t μ : ℕ) : ℤ) : ℤ) : ZMod (side N L j μ)) =
        ((((z μ).val / L : ℕ) : ℤ) + 1 : ℤ) := by
      rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        Int.cast_one, ZMod.natCast_zmod_val]
      exact h2.symm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
  choose q hq using h1
  refine ⟨fun μ ↦ ((z μ).val : ℤ) - ((side N L (j + 1) μ : ℕ) : ℤ) * q μ,
    fun μ ↦ place_of_cast z μ ?_, fun μ ↦ ?_⟩
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero, ZMod.natCast_zmod_val]
  · have h4 := hq μ
    have h5 : ((z μ).val : ℤ) =
        (L : ℤ) * (((z μ).val / L : ℕ) : ℤ) + (((z μ).val % L : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod _ L).symm
    have h6 : (((z μ).val % L : ℕ) : ℤ) < (L : ℤ) := by exact_mod_cast Nat.mod_lt _ hL
    have h7 : (0 : ℤ) ≤ (((z μ).val % L : ℕ) : ℤ) := Int.natCast_nonneg _
    have h8 : ((t μ : ℕ) : ℤ) ≤ 2 := by
      have := (t μ).isLt
      omega
    have h9 : (0 : ℤ) ≤ ((t μ : ℕ) : ℤ) := Int.natCast_nonneg _
    have h10 : ((side N L (j + 1) μ : ℕ) : ℤ) = (L : ℤ) * ((side N L j μ : ℕ) : ℤ) := by
      rw [side_succ, Nat.cast_mul]
    have h11 : ((z μ).val : ℤ) - ((side N L (j + 1) μ : ℕ) : ℤ) * q μ =
        (((z μ).val % L : ℕ) : ℤ) + (L : ℤ) * ((y μ).val : ℤ) + (L : ℤ) * ((t μ : ℕ) : ℤ) -
          (L : ℤ) := by
      rw [h10]
      linear_combination h5 + (L : ℤ) * h4
    have h12 := mul_le_mul_of_nonneg_left h8 (Int.natCast_nonneg L)
    have h13 := mul_nonneg (Int.natCast_nonneg L) h9
    beta_reduce
    rw [h11]
    exact ⟨by linarith, by linarith⟩

/-- The spacing of a level of the step `q`, or of an earlier one, is at least that of the links
of this step. -/
theorem gap_ge {i q : ℕ} (hi : i ≤ 3 * q + 2) : 1 / (L : ℝ) ^ (q + 1) ≤ gap L i := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  refine div_le_div₀ (by positivity) (one_le_pow₀ (by norm_num)) (by positivity) ?_
  exact pow_le_pow_right₀ hL1 (by omega)

omit [∀ μ, NeZero (N μ)] [NeZero L] in
theorem Cell.lev_le (c : Cell N L T) : c.lev ≤ 3 * c.step + 2 := by
  have h := subK_le c.kind
  unfold Cell.lev
  omega

/-- The next site along an axis is one spacing away. -/
theorem dist_shift_le (z : Site4D (side N L j)) (ν : Fin 4) :
    dist (place N L j (shiftSite4D z ν)) (place N L j z) ≤ 1 / (L : ℝ) ^ j := by
  have hL := pow_side_pos (L := L) j
  refine dist_place_le _ _ (k := fun μ ↦ ((z μ).val : ℤ) + if μ = ν then 1 else 0)
    (k' := fun μ ↦ ((z μ).val : ℤ)) (fun μ ↦ ?_) (fun μ ↦ ?_)
    (div_nonneg zero_le_one hL.le) fun μ ↦ ?_
  · unfold shiftSite4D
    by_cases h : μ = ν
    · subst h
      simp
    · rw [Function.update_of_ne h]
      simp [h]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [← sub_div, abs_div, abs_of_pos hL]
    refine div_le_div_of_nonneg_right ?_ hL.le
    by_cases h : μ = ν <;> simp [h]

variable {far tow : Cell N L T → ℝ} {s S : ℝ}

omit [∀ μ, NeZero (N μ)] in
/-- THE RANGE OF THE FACTORS IS THREE BLOCKS: two cells of the levels up to the links of the step
`j`, with places in the window of one coarse site, may be read by one factor. -/
theorem link_of_window {y : Site4D (side N L j)} {x x' : Cell N L T} (hx : x.lev ≤ 3 * j + 2)
    (hx' : x'.lev ≤ 3 * j + 2) (hp : x.pos ∈ window N L j y) (hp' : x'.pos ∈ window N L j y) :
    (cells far tow s S (3 * (L : ℝ))).Link x x' := by
  change dist x x' ≤ 3 * (L : ℝ) * gap L (max x.lev x'.lev)
  refine (dist_window_le hp hp').trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (gap_ge (max_le hx hx')) (by positivity)

omit [∀ μ, NeZero (N μ)] in
/-- Two cells within one spacing of one site of the finest lattice may be read by one factor. -/
theorem link_of_close {z : (μ : Fin 4) → AddCircle (N μ : ℝ)} {x x' : Cell N L T}
    (hx : dist x.pos z ≤ 1 / (L : ℝ) ^ T) (hx' : dist x'.pos z ≤ 1 / (L : ℝ) ^ T) :
    (cells far tow s S (3 * (L : ℝ))).Link x x' := by
  change dist x.pos x'.pos ≤ 3 * (L : ℝ) * gap L (max x.lev x'.lev)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hL2 := pow_side_pos (L := L) T
  have hT : 0 < T := (Nat.zero_le _).trans_lt x.lt
  have h1 : 1 / (L : ℝ) ^ T ≤ gap L (max x.lev x'.lev) := by
    have h2 := x.lev_le
    have h3 := x'.lev_le
    have h4 := x.lt
    have h5 := x'.lt
    have h6 : 1 / (L : ℝ) ^ (T - 1 + 1) ≤ gap L (max x.lev x'.lev) :=
      gap_ge (max_le (by omega) (by omega))
    rwa [Nat.sub_add_cancel hT] at h6
  have h7 : 0 ≤ 1 / (L : ℝ) ^ T := by positivity
  have h8 : 2 * (1 / (L : ℝ) ^ T) ≤ 3 * (L : ℝ) * gap L (max x.lev x'.lev) :=
    mul_le_mul (by linarith) h1 h7 (by positivity)
  have h9 := dist_triangle_right x.pos x'.pos z
  linarith

/-- What the clean set of a cell may read: the cells of the levels before it in one window. -/
theorem mem_reads_of_window {y : Site4D (side N L j)} {x c : Cell N L T} (hc : c.lev ≤ 3 * j + 2)
    (hl : x.lev < c.lev) (hp : x.pos ∈ window N L j y) (hp' : c.pos ∈ window N L j y) :
    x ∈ (cells far tow s S (3 * (L : ℝ))).reads c := by
  refine Cells.mem_reads.2 (Or.inr ⟨hl, ?_⟩)
  change dist x c ≤ 3 * (L : ℝ) * gap L c.lev
  refine (dist_window_le hp hp').trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (gap_ge hc) (by positivity)

omit [∀ μ, NeZero (N μ)] in
/-- A cell of the first step with its place in the window of a coarse site is close to it. -/
theorem dist_first_le (hS : 0 ≤ S) {y : Site4D (side N L 0)} {x : Cell N L T}
    (hp : x.pos ∈ window N L 0 y) :
    dist x.pos (place N L 0 y) ≤ (cells far tow s S (3 * (L : ℝ))).wide 0 := by
  have hL := pow_side_pos (L := L) 1
  have h1 := dist_window_le hp (window_coarse y)
  change _ ≤ S * gap L 0 + 3 * (L : ℝ) * gap L 0
  have h2 := gap_zero L 0
  rw [mul_zero] at h2
  have h3 : 1 / (L : ℝ) ^ (0 + 1) ≤ gap L 0 := gap_ge (L := L) (i := 0) (q := 0) (by omega)
  have h4 : 0 ≤ S * gap L 0 := mul_nonneg hS (gap_pos (Nat.pos_of_ne_zero (NeZero.ne L)) 0).le
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ))
  rw [mul_one_div] at h5
  linarith

/-- THE NUMBER OF PLACES WHERE THE SURFACES CAN COME CLOSE TO `A`, for `A` a finite set of sites
of the coarsest lattice. -/
theorem card_start_le {A : Finset (Site4D (side N L 0))} (hA : A.Nonempty) {S₀ : ℕ}
    (hS : S = S₀) :
    (Finset.univ.filter fun m : Cell N L T ↦ m.lev = 0 ∧
      Metric.infDist m.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))) ≤
        (cells far tow s S (3 * (L : ℝ))).close).card ≤
      A.card * (85 * (2 * ((19 * (S₀ + 3 * L) + 2) * 484) + 1) ^ 4) := by
  classical
  have hL := pow_side_pos (L := L) 1
  have h1 : (cells far tow s S (3 * (L : ℝ))).close =
      (((19 * (S₀ + 3 * L) + 2) * 484 : ℕ) : ℝ) / (L : ℝ) ^ (0 + 1) := by
    change 19 * (S * gap L 0 + 3 * (L : ℝ) * gap L 0) + 2 * gap L 0 = _
    have h2 := gap_zero L 0
    rw [mul_zero] at h2
    rw [h2, hS]
    push_cast
    ring
  rw [h1]
  calc _ ≤ (A.biUnion fun a ↦ Finset.univ.filter fun c : Cell N L T ↦ c.step = 0 ∧
        dist (place N L (0 + 1) (finer N L 0 a)) c.pos ≤
          (((19 * (S₀ + 3 * L) + 2) * 484 : ℕ) : ℝ) / (L : ℝ) ^ (0 + 1)).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hm).2
        have h4 : m.lev = 3 * m.step + subK m.kind := rfl
        obtain ⟨p, hp, hd⟩ := (A.finite_toSet.image
          (place N L 0)).isCompact.exists_infDist_eq_dist
            ((Finset.coe_nonempty.2 hA).image _) m.pos
        obtain ⟨a, ha, rfl⟩ := hp
        refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, ?_⟩⟩
        rw [place_finer, dist_comm, ← hd]
        exact h3
    _ ≤ ∑ a ∈ A, _ := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, 85 * (2 * ((19 * (S₀ + 3 * L) + 2) * 484) + 1) ^ 4 :=
        Finset.sum_le_sum fun a _ ↦ card_cells_le _ _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end Windows

end

end Aperanton.LinksAndFramesOfATowerAsCells4D
