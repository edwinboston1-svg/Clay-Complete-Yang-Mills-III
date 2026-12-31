/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LinksAndFramesOfATowerOfBlockStepsAsCellsOfManyLevels4D

/-!
# A tower of block steps with a side and a radius for each step, as cells of many levels

Namespace `Aperanton.TowerWithASideForEachStep4D`.

## What it binds

A tower of `T` block steps over the periodic lattice of four dimensions: the step `j` leads from the
lattice of the depth `j + 1` to that of the depth `j` with a side `L j` of its own, so one spacing
of the coarsest lattice holds `scale L j` sites of the lattice of the depth `j`, the product of the
sides of the steps before it. In root 2959 all sides are one number `L`, and one number `s` is the
radius of the balls at all levels. Here each step has its side `L j` and its radius `R j`, in sites
of the finer lattice of the step.

## What it proves

1. THE LATTICES OF ALL DEPTHS HAVE THEIR PLACES ON ONE TORUS (`place`, `dist_place_le`,
   `exists_shift`, `card_sites_le`, `place_finer`), and a site of one of them is a site of the next.
2. THE SPACINGS OF THE LEVELS (`gap`, `gap_ratio`, `gap_anti`): the three levels of the step `q`
   (the frames of the own blocks, the other frames, the links) have the spacings `484`, `22` and `1`
   times `R q` sites of the finer lattice. They fall by a factor of at least `22` from level to
   level as soon as `22 ^ 3 R (q + 1) ≤ R q L (q + 1)`.
3. THE CELLS (`Cell`, `Cell.up`, `Cell.up_lev`, `Cell.up_dist`, `cells`, `cells_sits`): the
   values of the frames of all coarse sites at the fine sites beside them and the links of all
   finer lattices sit as the geometry of the marks of root 2948 asks.
4. THE COUNTS OF A STEP READ THE NUMBERS OF THIS STEP (`card_kids_le`, `card_mates_le`,
   `card_start_le`): `kidsNumber L R q`, `matesNumber R S₀ r₀ q` and `startNumber R S₀ r₀` are
   polynomials of the fourth degree in `R q` and `L (q + 1)`.
5. THE RANGE OF THE FACTORS IS THREE BLOCKS (`window`, `dist_window_le`, `window_beside`,
   `link_of_window`, `link_of_close`, `mem_reads_of_window`, `dist_first_le`): as soon as
   `3 L q ≤ r R q`, two cells in the window of one coarse site may be read by one factor.

## The use

The radius in which one ball forgets the far field grows with the logarithm of the coupling of its
level, and the side of a step has to be chosen with this coupling too. Along a long ladder the
couplings of the levels differ without a bound. Here every step has its own numbers, and what has to
hold between two steps is one inequality.

## The proof

The radius of a step is put into the spacing of its levels, so the marks, their shells and their
distances are those of root 2948 with no change. The places are read off whole numbers over the
coordinates, and a distance on the torus is at most that of these numbers.

## The row

With `L j = L` and `R j = 1` the places are those of root 2959. Its blocks (`blockOf`) and the
relation of a coarse and a fine site (`Beside`) are used as they stand, step by step.

## The constants at the values the hypotheses force

`22 ^ 3 = 10648`. The condition `3 L q ≤ r R q` asks for a radius `R q` or a range `r` of the order
of the side. With sides that are a power of the logarithm of the coupling of the step, all numbers
of this step are powers of its own logarithm, and the inequality between two steps holds as soon as
`10648 R (q + 1)` is below the product of `R q` and the next side.

## The controls

Constant radii and sides below `10648`: the spacings of two steps that follow each other are too
close for the shells of the marks. The forged claim leaves the inequality between two steps out and
the kernel refuses it.

## The field it works towards

The exchange across a clean layer for a tower of any depth, with the numbers of each level.

## The names it supplies

`scale`; `scale_zero`; `scale_succ`; `scale_one`; `scale_cast_succ`; `scale_neZero`; `side`;
`side_neZero`; `side_succ`; `side_cast`; `place`; `scale_pos`; `place_of_cast`; `dist_place_le`;
`exists_shift`; `card_sites_le`; `finer`; `place_finer`; `gap`; `gap_zero`; `gap_one`; `gap_two`;
`gap_le`; `gap_pos`; `gap_ratio`; `gap_anti`; `gap_ge`; `Kind`; `Cell`; `siteK`; `subK`; `codeK`;
`subK_le`; `Cell.lev`; `Cell.pos`; `metricCell`; `Cell.dist_def`; `Cell.lev_div`; `Cell.lev_le`;
`Cell.lev_lt`; `codeK_injective`; `fintypeBeside`; `decEqCell`; `fintypeCell`; `card_kinds_le`;
`card_cells_le`; `upFrame`; `Cell.up`; `subK_of_eq`; `subK_of_ne`; `upFrame_own`; `upFrame_other`;
`subK_next`; `Cell.up_lev`; `dist_blockOf_le`; `Cell.up_dist`; `cells`; `cells_sits`;
`kidsNumber`; `matesNumber`; `startNumber`; `card_kids_le`; `card_mates_le`; `window`;
`dist_window_le`; `window_coarse`; `val_blockOf`; `window_move`; `window_own`; `window_beside`;
`dist_shift_le`; `range_le`; `link_of_window`; `link_of_close`; `mem_reads_of_window`;
`dist_first_le`; `card_start_le`.

## The domain of the statements

Any four sides `N μ ≥ 1` of the coarsest lattice (`N 0 ≥ 2` for `cells_sits`), any number of steps,
any sides `L j ≥ 1`, any radii `R j ≥ 1` with the stated inequalities, any real `s`, `S`, `r` with
`1 ≤ s ≤ S` and `1 ≤ r`.
-/

set_option autoImplicit false

namespace Aperanton.TowerWithASideForEachStep4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside beside_self beside_next)

noncomputable section

/-! ## 1. The lattices of a tower and their places on one torus -/

section Places

/-- The number of the sites of the lattice of the depth `j` on one spacing of the coarsest one: the
product of the sides `L i` of the steps `i < j`. -/
def scale (L : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ Finset.range j, L i

theorem scale_zero (L : ℕ → ℕ) : scale L 0 = 1 := Finset.prod_range_zero _

theorem scale_succ (L : ℕ → ℕ) (j : ℕ) : scale L (j + 1) = scale L j * L j :=
  Finset.prod_range_succ _ _

theorem scale_one (L : ℕ → ℕ) : scale L 1 = L 0 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, scale_succ, scale_zero, one_mul]

theorem scale_cast_succ (L : ℕ → ℕ) (j : ℕ) :
    (scale L (j + 1) : ℝ) = (scale L j : ℝ) * (L j : ℝ) := by
  rw [scale_succ, Nat.cast_mul]

instance scale_neZero (L : ℕ → ℕ) (j : ℕ) [∀ i, NeZero (L i)] : NeZero (scale L j) :=
  ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (L i)⟩

/-- The sides of the lattice of the depth `j`: `scale L j` times those of the coarsest one. -/
def side (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) (μ : Fin 4) : ℕ := N μ * scale L j

instance side_neZero (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) [∀ μ, NeZero (N μ)]
    [∀ i, NeZero (L i)] (μ : Fin 4) : NeZero (side N L j μ) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

theorem side_succ (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) (μ : Fin 4) :
    side N L (j + 1) μ = L j * side N L j μ := by
  unfold side
  rw [scale_succ]
  ring

theorem side_cast (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) (μ : Fin 4) :
    ((side N L j μ : ℕ) : ℝ) = (N μ : ℝ) * (scale L j : ℝ) := Nat.cast_mul _ _

/-- The place of a site of the lattice of the depth `j` on the torus with the sides `N μ`: the
spacing of the coarsest lattice is one. -/
def place (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) (z : Site4D (side N L j)) (μ : Fin 4) :
    AddCircle (N μ : ℝ) :=
  ((((z μ).val : ℝ) / (scale L j : ℝ) : ℝ) : AddCircle (N μ : ℝ))

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

omit [∀ μ, NeZero (N μ)] in
theorem scale_pos (j : ℕ) : (0 : ℝ) < (scale L j : ℝ) :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))

/-- The place may be read off any whole number over the coordinate. -/
theorem place_of_cast {j : ℕ} (z : Site4D (side N L j)) (μ : Fin 4) {k : ℤ}
    (hk : (k : ZMod (side N L j μ)) = z μ) :
    place N L j z μ = (((k : ℝ) / (scale L j : ℝ) : ℝ) : AddCircle (N μ : ℝ)) := by
  have hL := scale_pos (L := L) j
  have h1 : (((z μ).val : ℤ) : ZMod (side N L j μ)) = (k : ZMod (side N L j μ)) := by
    rw [hk, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h2 : (k : ℝ) - ((z μ).val : ℝ) = (N μ : ℝ) * (scale L j : ℝ) * (q : ℝ) := by
    have h3 : ((k - ((z μ).val : ℤ) : ℤ) : ℝ) = (((side N L j μ : ℕ) : ℤ) * q : ℤ) := by rw [hq]
    push_cast at h3
    rwa [side_cast] at h3
  have h4 : ((z μ).val : ℝ) / (scale L j : ℝ) - (k : ℝ) / (scale L j : ℝ) =
      -((q : ℝ) * (N μ : ℝ)) := by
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
    (h : ∀ μ, |(k μ : ℝ) / (scale L j : ℝ) - (k' μ : ℝ) / (scale L j' : ℝ)| ≤ ρ) :
    dist (place N L j z) (place N L j' z') ≤ ρ := by
  refine (dist_pi_le_iff hρ).2 fun μ ↦ ?_
  rw [place_of_cast z μ (hk μ), place_of_cast z' μ (hk' μ), dist_eq_norm, ← AddCircle.coe_sub]
  refine le_trans ?_ (h μ)
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Two sites of one lattice at a small distance differ by small whole numbers. -/
theorem exists_shift {j : ℕ} (z z' : Site4D (side N L j)) {ρ : ℝ}
    (h : dist (place N L j z) (place N L j z') ≤ ρ / (scale L j : ℝ)) (μ : Fin 4) :
    ∃ k : ℤ, |(k : ℝ)| ≤ ρ ∧ z' μ = z μ + (k : ZMod (side N L j μ)) := by
  have hL := scale_pos (L := L) j
  have h1 : dist (place N L j z μ) (place N L j z' μ) ≤ ρ / (scale L j : ℝ) :=
    (dist_le_pi_dist _ _ μ).trans h
  unfold place at h1
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h1
  obtain ⟨r, hr⟩ : ∃ r : ℤ, |((z μ).val : ℝ) / (scale L j : ℝ) -
      ((z' μ).val : ℝ) / (scale L j : ℝ) - (r : ℝ) * (N μ : ℝ)| ≤ ρ / (scale L j : ℝ) := ⟨_, h1⟩
  refine ⟨((z' μ).val : ℤ) - ((z μ).val : ℤ) + r * ((side N L j μ : ℕ) : ℤ), ?_, ?_⟩
  · have h2 : (((((z' μ).val : ℤ) - ((z μ).val : ℤ) + r * ((side N L j μ : ℕ) : ℤ)) : ℤ) : ℝ) =
        -((scale L j : ℝ) * (((z μ).val : ℝ) / (scale L j : ℝ) -
          ((z' μ).val : ℝ) / (scale L j : ℝ) - (r : ℝ) * (N μ : ℝ))) := by
      have h3 : (scale L j : ℝ) * (((z μ).val : ℝ) / (scale L j : ℝ)) = ((z μ).val : ℝ) :=
        mul_div_cancel₀ _ hL.ne'
      have h4 : (scale L j : ℝ) * (((z' μ).val : ℝ) / (scale L j : ℝ)) = ((z' μ).val : ℝ) :=
        mul_div_cancel₀ _ hL.ne'
      rw [mul_sub, mul_sub, h3, h4]
      push_cast
      rw [side_cast]
      ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hL]
    calc (scale L j : ℝ) * |((z μ).val : ℝ) / (scale L j : ℝ) -
          ((z' μ).val : ℝ) / (scale L j : ℝ) - (r : ℝ) * (N μ : ℝ)|
        ≤ (scale L j : ℝ) * (ρ / (scale L j : ℝ)) := mul_le_mul_of_nonneg_left hr hL.le
      _ = ρ := mul_div_cancel₀ _ hL.ne'
  · rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
      add_zero, add_sub_cancel]

/-- The number of the sites of one lattice within `R` steps of a site. -/
theorem card_sites_le {j : ℕ} (z : Site4D (side N L j)) (R : ℕ) :
    (Finset.univ.filter fun z' : Site4D (side N L j) ↦
      dist (place N L j z) (place N L j z') ≤ (R : ℝ) / (scale L j : ℝ)).card ≤
        (2 * R + 1) ^ 4 := by
  classical
  have h : (Finset.univ.filter fun z' : Site4D (side N L j) ↦
      dist (place N L j z) (place N L j z') ≤ (R : ℝ) / (scale L j : ℝ)) ⊆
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
def finer (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) (y : Site4D (side N L j)) :
    Site4D (side N L (j + 1)) :=
  fun μ ↦ ((L j * (y μ).val : ℕ) : ZMod (side N L (j + 1) μ))

theorem place_finer {j : ℕ} (y : Site4D (side N L j)) :
    place N L (j + 1) (finer N L j y) = place N L j y := by
  funext μ
  have hL1 : (L j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (L j))
  rw [place_of_cast (finer N L j y) μ (k := ((L j * (y μ).val : ℕ) : ℤ))
    (by unfold finer; rw [Int.cast_natCast])]
  have h : (((L j * (y μ).val : ℕ) : ℤ) : ℝ) / (scale L (j + 1) : ℝ) =
      ((y μ).val : ℝ) / (scale L j : ℝ) := by
    rw [scale_cast_succ, mul_comm (scale L j : ℝ), Int.cast_natCast, Nat.cast_mul,
      mul_div_mul_left _ _ hL1]
  exact congrArg (fun x : ℝ ↦ (x : AddCircle (N μ : ℝ))) h

end Places

/-! ## 2. The spacings of the levels -/

section Gaps

/-- The spacing of the level `i`. Each step has three levels, `3 q`, `3 q + 1` and `3 q + 2`: the
frames of the own blocks, the other frames, and the links of the lattice of the depth `q + 1`. The
spacing of the links is `R q` sites of this lattice, `R q` the radius of the balls of the step `q`;
the two levels of frames have `484` and `22` times this spacing. -/
def gap (L R : ℕ → ℕ) (i : ℕ) : ℝ :=
  22 ^ (2 - i % 3) * (R (i / 3) : ℝ) / (scale L (i / 3 + 1) : ℝ)

variable {L R : ℕ → ℕ}

theorem gap_zero (q : ℕ) : gap L R (3 * q) = 484 * (R q : ℝ) / (scale L (q + 1) : ℝ) := by
  unfold gap
  rw [show 3 * q % 3 = 0 by omega, show 3 * q / 3 = q by omega]
  norm_num

theorem gap_one (q : ℕ) : gap L R (3 * q + 1) = 22 * (R q : ℝ) / (scale L (q + 1) : ℝ) := by
  unfold gap
  rw [show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 1) / 3 = q by omega]
  norm_num

theorem gap_two (q : ℕ) : gap L R (3 * q + 2) = (R q : ℝ) / (scale L (q + 1) : ℝ) := by
  unfold gap
  rw [show (3 * q + 2) % 3 = 2 by omega, show (3 * q + 2) / 3 = q by omega]
  norm_num

/-- Every spacing of the step `q` is at most `484` times that of its links. -/
theorem gap_le {i q : ℕ} (hi : i / 3 = q) :
    gap L R i ≤ 484 * (R q : ℝ) / (scale L (q + 1) : ℝ) := by
  have hR : (0 : ℝ) ≤ (R q : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (scale L (q + 1) : ℝ) := Nat.cast_nonneg _
  obtain h | h | h : i = 3 * q ∨ i = 3 * q + 1 ∨ i = 3 * q + 2 := by omega
  · exact le_of_eq (by rw [h, gap_zero])
  · rw [h, gap_one]
    exact div_le_div_of_nonneg_right (by linarith) hL
  · rw [h, gap_two]
    exact div_le_div_of_nonneg_right (by linarith) hL

variable [∀ i, NeZero (L i)]

theorem gap_pos (hR : ∀ q, 0 < R q) (i : ℕ) : 0 < gap L R i :=
  div_pos (mul_pos (by positivity) (Nat.cast_pos.2 (hR _))) (scale_pos _)

/-- The spacing falls by a factor of at least `22` from level to level when the radii of two steps
that follow each other and the side of the finer one satisfy `22 ^ 3 R (q + 1) ≤ R q L (q + 1)`. -/
theorem gap_ratio (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1)) (i : ℕ) :
    22 * gap L R (i + 1) ≤ gap L R i := by
  obtain ⟨q, h | h | h⟩ : ∃ q, i = 3 * q ∨ i = 3 * q + 1 ∨ i = 3 * q + 2 := ⟨i / 3, by omega⟩
  · rw [h, gap_one, gap_zero]
    exact le_of_eq (by ring)
  · rw [h, show 3 * q + 1 + 1 = 3 * q + 2 by ring, gap_two, gap_one]
    exact le_of_eq (by ring)
  · have h1 : (10648 : ℝ) * (R (q + 1) : ℝ) ≤ (R q : ℝ) * (L (q + 1) : ℝ) := by
      have h2 := h0 q
      rw [show 22 ^ 3 = 10648 by norm_num] at h2
      exact_mod_cast h2
    have h3 := scale_pos (L := L) (q + 1)
    have h4 : (0 : ℝ) < (L (q + 1) : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (L (q + 1))))
    rw [h, show 3 * q + 2 + 1 = 3 * (q + 1) by ring, gap_zero, gap_two, ← mul_div_assoc,
      scale_cast_succ L (q + 1), div_le_div_iff₀ (mul_pos h3 h4) h3]
    have h5 := mul_le_mul_of_nonneg_right h1 h3.le
    linarith

theorem gap_anti (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1))
    {i i' : ℕ} (h : i ≤ i') : gap L R i' ≤ gap L R i := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h1 := gap_ratio h0 n
    have h2 := gap_pos (L := L) hR (n + 1)
    linarith

/-- The spacing of a level of the step `q`, or of an earlier one, is at least that of the links
of this step. -/
theorem gap_ge (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1)) {i q : ℕ}
    (hi : i ≤ 3 * q + 2) : (R q : ℝ) / (scale L (q + 1) : ℝ) ≤ gap L R i := by
  rw [← gap_two]
  exact gap_anti hR h0 hi

end Gaps

/-! ## 3. The cells: the frames and the links of every step -/

section CellDefs

/-- What sits at a site of the lattice of the depth `j + 1`: the frame of a coarse site beside it,
or a link. -/
abbrev Kind (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) : Type :=
  {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) x.1 x.2} ⊕
    Link4D (side N L (j + 1))

/-- THE CELLS OF A TOWER OF `T` STEPS WITH THE SIDES `L j`: for every step `j < T`, from the lattice
of the depth `j + 1` to that of the depth `j`, the values of the frames of the coarse sites at the
fine sites beside them, and the links of the finer lattice. The coarsest field is no cell: it is
held. -/
structure Cell (N : Fin 4 → ℕ) (L : ℕ → ℕ) (T : ℕ) where
  /-- the step -/
  step : ℕ
  /-- there are `T` steps -/
  lt : step < T
  /-- a frame at a site, or a link -/
  kind : Kind N L step

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ}

/-- The fine site of a cell. -/
def siteK : Kind N L j → Site4D (side N L (j + 1)) := Sum.elim (fun x ↦ x.1.2) fun e ↦ e.1

open scoped Classical in
/-- The place of a cell in the order of its step: the frame of the own block first, then the other
frames, then the links. -/
def subK : Kind N L j → ℕ :=
  Sum.elim (fun x ↦ if x.1.1 = blockOf (L j) x.1.2 then 0 else 1) fun _ ↦ 2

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

theorem Cell.lev_div (c : Cell N L T) : c.lev / 3 = c.step := by
  have h := subK_le c.kind
  unfold Cell.lev
  omega

theorem Cell.lev_le (c : Cell N L T) : c.lev ≤ 3 * c.step + 2 := by
  have h := subK_le c.kind
  unfold Cell.lev
  omega

/-- The levels of a tower of `T` steps are below `3 T`. -/
theorem Cell.lev_lt (c : Cell N L T) : c.lev < 3 * T := by
  have h1 := subK_le c.kind
  have h2 := c.lt
  unfold Cell.lev
  omega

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

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

instance fintypeBeside :
    Fintype {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) x.1 x.2} :=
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
      (place N L (j + 1) (siteK k)) ≤ (R : ℝ) / (scale L (j + 1) : ℝ)).card ≤
        85 * (2 * R + 1) ^ 4 := by
  classical
  have h1 := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun k : Kind N L j ↦ dist (place N L (j + 1) z)
      (place N L (j + 1) (siteK k)) ≤ (R : ℝ) / (scale L (j + 1) : ℝ))
    (t := (Finset.univ.filter fun z' : Site4D (side N L (j + 1)) ↦ dist (place N L (j + 1) z)
      (place N L (j + 1) z') ≤ (R : ℝ) / (scale L (j + 1) : ℝ)) ×ˢ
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
      dist (place N L (j + 1) z) c.pos ≤ (R : ℝ) / (scale L (j + 1) : ℝ)).card ≤
        85 * (2 * R + 1) ^ 4 := by
  classical
  by_cases hj : j < T
  · refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun k : Kind N L j ↦
      dist (place N L (j + 1) z) (place N L (j + 1) (siteK k)) ≤
        (R : ℝ) / (scale L (j + 1) : ℝ)).image fun k ↦ (⟨j, hj, k⟩ : Cell N L T)) ?_)
      (Finset.card_image_le.trans (card_kinds_le z R))
    intro c hc
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨i, hi, k⟩ := c
    change i = j at h1
    subst h1
    exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  · have h : (Finset.univ.filter fun c : Cell N L T ↦ c.step = j ∧
        dist (place N L (j + 1) z) c.pos ≤ (R : ℝ) / (scale L (j + 1) : ℝ)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c _ hc ↦ hj (hc.1 ▸ c.lt)
    rw [h, Finset.card_empty]
    exact Nat.zero_le _

end CellDefs

/-! ## 4. The cell of the level before -/

section Up

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ}

open scoped Classical in
/-- The cell of the level before a frame: the link of the coarser lattice at the coarse site for
the frame of the own block, and this frame for the other ones. -/
def upFrame : (j : ℕ) → j < T →
    {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) x.1 x.2} → Cell N L T
  | 0, h, x => ⟨0, h, Sum.inl ⟨(blockOf (L 0) x.1.2, x.1.2), beside_self (L 0) x.1.2⟩⟩
  | j + 1, h, x => if x.1.1 = blockOf (L (j + 1)) x.1.2 then
        ⟨j, Nat.lt_of_succ_lt h, Sum.inr (x.1.1, 0)⟩
      else ⟨j + 1, h, Sum.inl ⟨(blockOf (L (j + 1)) x.1.2, x.1.2), beside_self (L (j + 1)) x.1.2⟩⟩

/-- The cell of the level before that holds a cell. -/
def Cell.up (c : Cell N L T) : Cell N L T :=
  Sum.elim (upFrame c.step c.lt) (fun e ↦ ⟨c.step, c.lt,
    Sum.inl ⟨(blockOf (L c.step) e.1 + Pi.single 0 1, e.1), beside_next (L c.step) e.1⟩⟩) c.kind

theorem subK_of_eq
    {x : {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) x.1 x.2}}
    (h : x.1.1 = blockOf (L j) x.1.2) : subK (Sum.inl x : Kind N L j) = 0 := ite_eq_left h

theorem subK_of_ne
    {x : {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) x.1 x.2}}
    (h : x.1.1 ≠ blockOf (L j) x.1.2) : subK (Sum.inl x : Kind N L j) = 1 := ite_eq_right h

theorem upFrame_own (hj : j + 1 < T)
    {x : {x : Site4D (side N L (j + 1)) × Site4D (side N L (j + 1 + 1)) //
      Beside (L (j + 1)) x.1 x.2}} (h : x.1.1 = blockOf (L (j + 1)) x.1.2) :
    upFrame (j + 1) hj x = ⟨j, Nat.lt_of_succ_lt hj, Sum.inr (x.1.1, 0)⟩ := ite_eq_left h

theorem upFrame_other : ∀ (j : ℕ) (hj : j < T)
    (x : {x : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) x.1 x.2}),
    x.1.1 ≠ blockOf (L j) x.1.2 →
      upFrame j hj x = ⟨j, hj, Sum.inl ⟨(blockOf (L j) x.1.2, x.1.2), beside_self (L j) x.1.2⟩⟩
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => ite_eq_right h

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

omit [∀ μ, NeZero (N μ)] in
theorem subK_next (hN : 2 ≤ N 0) (z : Site4D (side N L (j + 1))) :
    subK (Sum.inl ⟨(blockOf (L j) z + Pi.single 0 1, z), beside_next (L j) z⟩ : Kind N L j) =
      1 := by
  have h1 : 1 < side N L j 0 := by
    have h2 : 1 ≤ scale L j := Nat.pos_of_ne_zero (NeZero.ne _)
    have h3 := Nat.mul_le_mul hN h2
    unfold side
    omega
  have : Fact (1 < side N L j 0) := ⟨h1⟩
  have h : (blockOf (L j) z + Pi.single 0 1 : Site4D (side N L j)) ≠ blockOf (L j) z := by
    intro h2
    have h3 := congrFun h2 0
    rw [Pi.add_apply, Pi.single_eq_same] at h3
    exact one_ne_zero (add_eq_left.1 h3)
  exact subK_of_ne h

omit [∀ μ, NeZero (N μ)] in
theorem Cell.up_lev (hN : 2 ≤ N 0) (c : Cell N L T) (hc : 0 < c.lev) : c.up.lev + 1 = c.lev := by
  obtain ⟨i, hi, x | e⟩ := c
  · by_cases hx : x.1.1 = blockOf (L i) x.1.2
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
          ⟨i, hi, Sum.inl ⟨(blockOf (L i) x.1.2, x.1.2), beside_self (L i) x.1.2⟩⟩ :=
        upFrame_other i hi x hx
      have h3 : subK (Sum.inl ⟨(blockOf (L i) x.1.2, x.1.2), beside_self (L i) x.1.2⟩ :
          Kind N L i) = 0 := subK_of_eq rfl
      rw [h1, h2]
      change 3 * i + subK (Sum.inl ⟨(blockOf (L i) x.1.2, x.1.2), beside_self (L i) x.1.2⟩ :
        Kind N L i) + 1 = 3 * i + 1
      omega
  · have h3 := subK_next (L := L) (j := i) hN e.1
    change 3 * i + subK (Sum.inl ⟨(blockOf (L i) e.1 + Pi.single 0 1, e.1),
      beside_next (L i) e.1⟩ : Kind N L i) + 1 = 3 * i + 2
    omega

/-- The block of a fine site lies within one coarse spacing of it. -/
theorem dist_blockOf_le (z : Site4D (side N L (j + 2))) :
    dist (place N L (j + 2) z) (place N L (j + 1) (blockOf (L (j + 1)) z)) ≤
      1 / (scale L (j + 1) : ℝ) := by
  obtain ⟨M, hM⟩ : ∃ M, M = L (j + 1) := ⟨_, rfl⟩
  have hL : 0 < M := by
    rw [hM]
    exact Nat.pos_of_ne_zero (NeZero.ne _)
  have hL0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hL
  have hX := scale_pos (L := L) (j + 1)
  have hY : (scale L (j + 2) : ℝ) = (scale L (j + 1) : ℝ) * (M : ℝ) := by
    rw [hM]
    exact scale_cast_succ L (j + 1)
  rw [← hM]
  refine dist_place_le z (blockOf M z) (k := fun μ ↦ ((z μ).val : ℤ))
    (k' := fun μ ↦ (((z μ).val / M : ℕ) : ℤ)) (fun μ ↦ ?_) (fun μ ↦ ?_)
    (div_nonneg zero_le_one hX.le) fun μ ↦ ?_
  · exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  · exact Int.cast_natCast _
  · obtain ⟨v, hv⟩ : ∃ v, v = (z μ).val := ⟨_, rfl⟩
    simp only [← hv, Int.cast_natCast]
    have h1 : (v : ℝ) = (M : ℝ) * ((v / M : ℕ) : ℝ) + ((v % M : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod v M).symm
    have h2 : ((v % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt v hL).le
    have h3 : (v : ℝ) / (scale L (j + 2) : ℝ) - ((v / M : ℕ) : ℝ) / (scale L (j + 1) : ℝ) =
        ((v % M : ℕ) : ℝ) / ((scale L (j + 1) : ℝ) * (M : ℝ)) := by
      rw [hY, eq_div_iff (mul_pos hX hL0).ne', sub_mul, div_mul_cancel₀ _ (mul_pos hX hL0).ne',
        ← mul_assoc, div_mul_cancel₀ _ hX.ne']
      linarith
    rw [h3, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hX hL0).le),
      div_le_div_iff₀ (mul_pos hX hL0) hX]
    have h4 := mul_le_mul_of_nonneg_right h2 hX.le
    linarith

theorem Cell.up_dist {R : ℕ → ℕ} (hR : ∀ q, 0 < R q) (c : Cell N L T) (hc : 0 < c.lev) :
    dist c c.up ≤ gap L R c.up.lev := by
  obtain ⟨i, hi, x | e⟩ := c
  · by_cases hx : x.1.1 = blockOf (L i) x.1.2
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
        change dist (place N L (i + 2) x.1.2) (place N L (i + 1) x.1.1) ≤ gap L R (3 * i + 2)
        rw [gap_two, hx]
        refine (dist_blockOf_le x.1.2).trans (div_le_div_of_nonneg_right ?_ (scale_pos _).le)
        exact Nat.one_le_cast.2 (hR i)
    · have h2 : (⟨i, hi, Sum.inl x⟩ : Cell N L T).up =
          ⟨i, hi, Sum.inl ⟨(blockOf (L i) x.1.2, x.1.2), beside_self (L i) x.1.2⟩⟩ :=
        upFrame_other i hi x hx
      rw [h2]
      change dist (place N L (i + 1) x.1.2) (place N L (i + 1) x.1.2) ≤ _
      rw [dist_self]
      exact (gap_pos hR _).le
  · change dist (place N L (i + 1) e.1) (place N L (i + 1) e.1) ≤ _
    rw [dist_self]
    exact (gap_pos hR _).le

end Up

/-! ## 5. The cells have the places that the geometry of the marks asks -/

section Tower

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- THE CELLS OF A TOWER AS CELLS OF MANY LEVELS, with the distances `far` and `tow` to the place
where two laws may differ and to the place where they are compared. The numbers `s`, `S` and `r`
are in units of the spacing `gap L R`, which holds the radius `R q` of each step. -/
def cells (far tow : Cell N L T → ℝ) (R : ℕ → ℕ) (s S r : ℝ) : Cells (Cell N L T) where
  lev := Cell.lev
  far := far
  tow := tow
  up := Cell.up
  ell := gap L R
  s := s
  S := S
  r := r

variable {far tow : Cell N L T → ℝ} {R : ℕ → ℕ} {s S r : ℝ}

/-- For radii and sides with `22 ^ 3 R (q + 1) ≤ R q L (q + 1)` the cells of a tower sit as the
geometry of the marks asks. -/
theorem cells_sits (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1))
    (hN : 2 ≤ N 0) (hfar : ∀ x y, far x ≤ far y + dist x y)
    (htow : ∀ x y, tow x ≤ tow y + dist x y) (h1 : 1 ≤ s) (h2 : s ≤ S) (h3 : 1 ≤ r) :
    (cells far tow R s S r).Sits where
  one_le_s := h1
  s_le := h2
  one_le_r := h3
  pos := gap_pos hR
  ratio := gap_ratio h0
  far_le := hfar
  tow_le := htow
  up_lev := fun x hx _ ↦ Cell.up_lev hN x hx
  up_dist := fun x hx _ ↦ Cell.up_dist hR x hx

/-- A bound for the number of the cells of the next level within one spacing of a cell of the
step `q`. -/
def kidsNumber (L R : ℕ → ℕ) (q : ℕ) : ℕ := 85 * (2 * (R q * (484 + L (q + 1))) + 1) ^ 4

/-- A bound for the number of the cells of one level of the step `q` within one step of the
marks. -/
def matesNumber (R : ℕ → ℕ) (S₀ r₀ q : ℕ) : ℕ :=
  85 * (2 * ((18 * (S₀ + r₀) + 3) * 484 * R q) + 1) ^ 4

/-- A bound for the number of the cells of the first level next to one site of the coarsest
lattice. -/
def startNumber (R : ℕ → ℕ) (S₀ r₀ : ℕ) : ℕ :=
  85 * (2 * ((19 * (S₀ + r₀) + 2) * 484 * R 0) + 1) ^ 4

/-- THE CELLS OF THE NEXT LEVEL within one spacing of a cell: their number reads the radius of the
step and the side of the next one. -/
theorem card_kids_le (m : Cell N L T) :
    ((cells far tow R s S r).kids m).card ≤ kidsNumber L R (m.lev / 3) := by
  classical
  have hk : ∀ x, x ∈ (cells far tow R s S r).kids m →
      x.lev = m.lev + 1 ∧ dist x m ≤ gap L R m.lev := fun x hx ↦ Cells.mem_kids.1 hx
  have h0 := subK_le m.kind
  have hm : m.lev = 3 * m.step + subK m.kind := rfl
  rw [m.lev_div]
  rcases Nat.lt_or_ge (subK m.kind) 2 with h1 | h1
  · refine (Finset.card_le_card (t := Finset.univ.filter fun c : Cell N L T ↦ c.step = m.step ∧
      dist (place N L (m.step + 1) (siteK m.kind)) c.pos ≤
        ((484 * R m.step : ℕ) : ℝ) / (scale L (m.step + 1) : ℝ)) fun x hx ↦ ?_).trans
      ((card_cells_le (siteK m.kind) (484 * R m.step)).trans ?_)
    · obtain ⟨h2, h3⟩ := hk x hx
      have h4 := subK_le x.kind
      have h5 : x.lev = 3 * x.step + subK x.kind := rfl
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, ?_⟩
      rw [dist_comm] at h3
      refine h3.trans ((gap_le (q := m.step) (by omega)).trans (le_of_eq ?_))
      rw [Nat.cast_mul, Nat.cast_ofNat]
    · refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)
      have h6 : 484 * R m.step ≤ R m.step * (484 + L (m.step + 1)) := by
        rw [Nat.mul_add, Nat.mul_comm 484]
        exact Nat.le_add_right _ _
      omega
  · refine (Finset.card_le_card (t := Finset.univ.filter fun c : Cell N L T ↦ c.step = m.step + 1 ∧
      dist (place N L (m.step + 1 + 1) (finer N L (m.step + 1) (siteK m.kind))) c.pos ≤
        ((R m.step * L (m.step + 1) : ℕ) : ℝ) / (scale L (m.step + 1 + 1) : ℝ))
        fun x hx ↦ ?_).trans ((card_cells_le _ (R m.step * L (m.step + 1))).trans ?_)
    · obtain ⟨h2, h3⟩ := hk x hx
      have h4 := subK_le x.kind
      have h5 : x.lev = 3 * x.step + subK x.kind := rfl
      have hL : (L (m.step + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, ?_⟩
      rw [place_finer]
      rw [dist_comm] at h3
      refine h3.trans (le_of_eq ?_)
      rw [show m.lev = 3 * m.step + 2 by omega, gap_two, scale_cast_succ L (m.step + 1),
        Nat.cast_mul, mul_div_mul_right _ _ hL]
    · refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)
      have h6 : R m.step * L (m.step + 1) ≤ R m.step * (484 + L (m.step + 1)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega

/-- THE CELLS OF ONE LEVEL within one step of the marks: their number reads the radius of the step
and the numbers `S` and `r`. -/
theorem card_mates_le {S₀ r₀ : ℕ} (hS : S = S₀) (hr : r = r₀) (x : Cell N L T) :
    ((cells far tow R s S r).mates x).card ≤ matesNumber R S₀ r₀ (x.lev / 3) := by
  classical
  rw [x.lev_div]
  refine (Finset.card_le_card (t := Finset.univ.filter fun c : Cell N L T ↦ c.step = x.step ∧
    dist (place N L (x.step + 1) (siteK x.kind)) c.pos ≤
      (((18 * (S₀ + r₀) + 3) * 484 * R x.step : ℕ) : ℝ) / (scale L (x.step + 1) : ℝ))
        fun y hy ↦ ?_).trans (card_cells_le _ _)
  have h1 : y.lev = x.lev ∧ dist x y ≤ (cells far tow R s S r).reach x.lev := Cells.mem_mates.1 hy
  obtain ⟨h2, h3⟩ := h1
  have h4 := subK_le y.kind
  have h5 := subK_le x.kind
  have h6 : y.lev = 3 * y.step + subK y.kind := rfl
  have h7 : x.lev = 3 * x.step + subK x.kind := rfl
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, h3.trans ?_⟩
  have h8 : (cells far tow R s S r).reach x.lev = (18 * (S + r) + 3) * gap L R x.lev := by
    change 18 * (S * gap L R x.lev + r * gap L R x.lev) + 3 * gap L R x.lev = _
    ring
  have h9 : (0 : ℝ) ≤ 18 * (S + r) + 3 := by
    rw [hS, hr]
    positivity
  rw [h8]
  refine (mul_le_mul_of_nonneg_left (gap_le (q := x.step) (by omega)) h9).trans (le_of_eq ?_)
  rw [hS, hr]
  push_cast
  ring

end Tower

/-! ## 6. The places that one factor of a step may read -/

section Windows

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ}

/-- THE WINDOW OF A COARSE SITE `y`: the places of the lattice of the depth `j + 1` whose
coordinates lie between one block below the block of `y` and one block above it. -/
def window (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) (y : Site4D (side N L j)) :
    Set ((μ : Fin 4) → AddCircle (N μ : ℝ)) :=
  {p | ∃ k : Fin 4 → ℤ,
    (∀ μ, p μ = (((k μ : ℝ) / (scale L (j + 1) : ℝ) : ℝ) : AddCircle (N μ : ℝ))) ∧
      ∀ μ, (L j : ℤ) * ((y μ).val : ℤ) - L j ≤ k μ ∧
        k μ ≤ (L j : ℤ) * ((y μ).val : ℤ) + 2 * L j}

/-- Two places of one window are at most three blocks apart. -/
theorem dist_window_le {y : Site4D (side N L j)} {p p' : (μ : Fin 4) → AddCircle (N μ : ℝ)}
    (hp : p ∈ window N L j y) (hp' : p' ∈ window N L j y) :
    dist p p' ≤ 3 * (L j : ℝ) / (scale L (j + 1) : ℝ) := by
  obtain ⟨k, hk, hb⟩ := hp
  obtain ⟨k', hk', hb'⟩ := hp'
  have hX : (0 : ℝ) ≤ (scale L (j + 1) : ℝ) := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ 3 * (L j : ℝ) / (scale L (j + 1) : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hX
  refine (dist_pi_le_iff h0).2 fun μ ↦ ?_
  rw [hk μ, hk' μ, dist_eq_norm, ← AddCircle.coe_sub, ← sub_div]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hX]
  have h1 : (k' μ - 3 * (L j : ℤ) : ℤ) ≤ k μ := by linarith [(hb μ).1, (hb' μ).2]
  have h2 : (k μ : ℤ) ≤ k' μ + 3 * (L j : ℤ) := by linarith [(hb μ).2, (hb' μ).1]
  have h3 : ((k' μ - 3 * (L j : ℤ) : ℤ) : ℝ) ≤ ((k μ : ℤ) : ℝ) := Int.cast_le.2 h1
  have h4 : ((k μ : ℤ) : ℝ) ≤ ((k' μ + 3 * (L j : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h2
  push_cast at h3 h4
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hX

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

omit [∀ μ, NeZero (N μ)] in
/-- The place of a coarse site lies in its window. -/
theorem window_coarse (y : Site4D (side N L j)) : place N L j y ∈ window N L j y := by
  have hL1 : (L j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hL2 : (0 : ℤ) ≤ (L j : ℤ) := Int.natCast_nonneg _
  refine ⟨fun μ ↦ (L j : ℤ) * ((y μ).val : ℤ), fun μ ↦ ?_, fun μ ↦ ⟨by linarith, by linarith⟩⟩
  have h : ((y μ).val : ℝ) / (scale L j : ℝ) =
      (((L j : ℤ) * ((y μ).val : ℤ) : ℤ) : ℝ) / (scale L (j + 1) : ℝ) := by
    rw [scale_cast_succ, mul_comm (scale L j : ℝ), Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, mul_div_mul_left _ _ hL1]
  exact congrArg (fun x : ℝ ↦ (x : AddCircle (N μ : ℝ))) h

/-- The block of a fine site is read off its coordinates without a remainder. -/
theorem val_blockOf (z : Site4D (side N L (j + 1))) (μ : Fin 4) :
    ((blockOf (L j) z : Site4D (side N L j)) μ).val = (z μ).val / L j :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (by rw [← side_succ]; exact ZMod.val_lt _))

/-- A site at most one block above a site of the block of `y` along every axis lies in the
window of `y`. -/
theorem window_move {z z' : Site4D (side N L (j + 1))} {d : Fin 4 → ℕ} (hd : ∀ μ, d μ ≤ L j)
    (h : ∀ μ, z' μ = z μ + ((d μ : ℕ) : ZMod (side N L (j + 1) μ))) :
    place N L (j + 1) z' ∈ window N L j (blockOf (L j) z) := by
  refine ⟨fun μ ↦ (((z μ).val + d μ : ℕ) : ℤ), fun μ ↦ place_of_cast z' μ ?_, fun μ ↦ ?_⟩
  · rw [Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val, h μ]
  · beta_reduce
    rw [val_blockOf]
    have h3 := hd μ
    have hL : 0 < L j := Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨M, hM⟩ : ∃ M, M = L j := ⟨_, rfl⟩
    rw [← hM] at h3 hL ⊢
    have h1 : (z μ).val = M * ((z μ).val / M) + (z μ).val % M := (Nat.div_add_mod _ M).symm
    have h2 := Nat.mod_lt (z μ).val hL
    obtain ⟨q, hq⟩ : ∃ q, q = M * ((z μ).val / M) := ⟨_, rfl⟩
    rw [← hq] at h1
    have h4 : (M : ℤ) * (((z μ).val / M : ℕ) : ℤ) = (q : ℤ) := by
      rw [hq, Nat.cast_mul]
    rw [h4]
    omega

/-- The site itself. -/
theorem window_own (z : Site4D (side N L (j + 1))) :
    place N L (j + 1) z ∈ window N L j (blockOf (L j) z) :=
  window_move (d := fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) fun μ ↦ by simp

/-- A fine site beside a coarse one, and the next site along any axis, lie in its window. -/
theorem window_beside {y : Site4D (side N L j)} {z : Site4D (side N L (j + 1))}
    (h : Beside (L j) y z) : place N L (j + 1) z ∈ window N L j y := by
  obtain ⟨t, ht⟩ := h
  have hL : 0 < L j := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ∀ μ, ∃ q : ℤ, ((((z μ).val / L j : ℕ) : ℤ) + 1) -
      (((y μ).val : ℤ) + ((t μ : ℕ) : ℤ)) = ((side N L j μ : ℕ) : ℤ) * q := by
    intro μ
    have h2 := ht μ
    have h3 : ((((y μ).val : ℤ) + ((t μ : ℕ) : ℤ) : ℤ) : ZMod (side N L j μ)) =
        ((((z μ).val / L j : ℕ) : ℤ) + 1 : ℤ) := by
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
        (L j : ℤ) * (((z μ).val / L j : ℕ) : ℤ) + (((z μ).val % L j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod _ (L j)).symm
    have h6 : (((z μ).val % L j : ℕ) : ℤ) < (L j : ℤ) := by exact_mod_cast Nat.mod_lt _ hL
    have h7 : (0 : ℤ) ≤ (((z μ).val % L j : ℕ) : ℤ) := Int.natCast_nonneg _
    have h8 : ((t μ : ℕ) : ℤ) ≤ 2 := by
      have := (t μ).isLt
      omega
    have h9 : (0 : ℤ) ≤ ((t μ : ℕ) : ℤ) := Int.natCast_nonneg _
    have h10 : ((side N L (j + 1) μ : ℕ) : ℤ) = (L j : ℤ) * ((side N L j μ : ℕ) : ℤ) := by
      rw [side_succ, Nat.cast_mul]
    have h11 : ((z μ).val : ℤ) - ((side N L (j + 1) μ : ℕ) : ℤ) * q μ =
        (((z μ).val % L j : ℕ) : ℤ) + (L j : ℤ) * ((y μ).val : ℤ) +
          (L j : ℤ) * ((t μ : ℕ) : ℤ) - (L j : ℤ) := by
      rw [h10]
      linear_combination h5 + (L j : ℤ) * h4
    have h12 := mul_le_mul_of_nonneg_left h8 (Int.natCast_nonneg (L j))
    have h13 := mul_nonneg (Int.natCast_nonneg (L j)) h9
    beta_reduce
    rw [h11]
    exact ⟨by linarith, by linarith⟩

/-- The next site along an axis is one spacing away. -/
theorem dist_shift_le (z : Site4D (side N L j)) (ν : Fin 4) :
    dist (place N L j (shiftSite4D z ν)) (place N L j z) ≤ 1 / (scale L j : ℝ) := by
  have hL := scale_pos (L := L) j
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

variable {far tow : Cell N L T → ℝ} {R : ℕ → ℕ} {s S r : ℝ}

omit [∀ μ, NeZero (N μ)] in
/-- A distance of three blocks of the step `j` is in the range of a cell of this step, or of an
earlier one. -/
theorem range_le (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) {i : ℕ} (hi : i ≤ 3 * j + 2) :
    3 * (L j : ℝ) / (scale L (j + 1) : ℝ) ≤ r * gap L R i := by
  calc 3 * (L j : ℝ) / (scale L (j + 1) : ℝ)
      ≤ r * (R j : ℝ) / (scale L (j + 1) : ℝ) :=
        div_le_div_of_nonneg_right (hLR j) (scale_pos _).le
    _ = r * ((R j : ℝ) / (scale L (j + 1) : ℝ)) := mul_div_assoc _ _ _
    _ ≤ r * gap L R i := mul_le_mul_of_nonneg_left (gap_ge hR h0 hi) hr

omit [∀ μ, NeZero (N μ)] in
/-- THE RANGE OF THE FACTORS IS THREE BLOCKS: two cells of the levels up to the links of the step
`j`, with places in the window of one coarse site, may be read by one factor. -/
theorem link_of_window (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) {y : Site4D (side N L j)}
    {x x' : Cell N L T} (hx : x.lev ≤ 3 * j + 2) (hx' : x'.lev ≤ 3 * j + 2)
    (hp : x.pos ∈ window N L j y) (hp' : x'.pos ∈ window N L j y) :
    (cells far tow R s S r).Link x x' := by
  change dist x x' ≤ r * gap L R (max x.lev x'.lev)
  exact (dist_window_le hp hp').trans (range_le hR h0 hr hLR (max_le hx hx'))

omit [∀ μ, NeZero (N μ)] in
/-- Two cells within one spacing of one site of the finest lattice may be read by one factor. -/
theorem link_of_close (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ))
    {z : (μ : Fin 4) → AddCircle (N μ : ℝ)} {x x' : Cell N L T}
    (hx : dist x.pos z ≤ 1 / (scale L T : ℝ)) (hx' : dist x'.pos z ≤ 1 / (scale L T : ℝ)) :
    (cells far tow R s S r).Link x x' := by
  change dist x.pos x'.pos ≤ r * gap L R (max x.lev x'.lev)
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by have := x.lt; omega⟩
  have hL1 : (1 : ℝ) ≤ (L t : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h2 := x.lev_le
  have h3 := x'.lev_le
  have h4 := x.lt
  have h5 := x'.lt
  have h6 := range_le (L := L) (j := t) hR h0 hr hLR (i := max x.lev x'.lev)
    (max_le (by omega) (by omega))
  have h7 : 2 * (1 / (scale L (t + 1) : ℝ)) ≤ 3 * (L t : ℝ) / (scale L (t + 1) : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (scale_pos _).le
  have h9 := dist_triangle_right x.pos x'.pos z
  linarith

/-- What the clean set of a cell may read: the cells of the levels before it in one window. -/
theorem mem_reads_of_window (hR : ∀ q, 0 < R q)
    (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1)) (hr : 0 ≤ r)
    (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) {y : Site4D (side N L j)} {x c : Cell N L T}
    (hc : c.lev ≤ 3 * j + 2) (hl : x.lev < c.lev) (hp : x.pos ∈ window N L j y)
    (hp' : c.pos ∈ window N L j y) : x ∈ (cells far tow R s S r).reads c := by
  refine Cells.mem_reads.2 (Or.inr ⟨hl, ?_⟩)
  change dist x c ≤ r * gap L R c.lev
  exact (dist_window_le hp hp').trans (range_le hR h0 hr hLR hc)

omit [∀ μ, NeZero (N μ)] in
/-- A cell of the first step with its place in the window of a coarse site is close to it. -/
theorem dist_first_le (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) (hS : 0 ≤ S)
    {y : Site4D (side N L 0)} {x : Cell N L T} (hp : x.pos ∈ window N L 0 y) :
    dist x.pos (place N L 0 y) ≤ (cells far tow R s S r).wide 0 := by
  have h1 := dist_window_le hp (window_coarse y)
  have h2 := range_le (L := L) (j := 0) hR h0 hr hLR (i := 0) (by omega)
  have h4 : 0 ≤ S * gap L R 0 := mul_nonneg hS (gap_pos hR 0).le
  change _ ≤ S * gap L R 0 + r * gap L R 0
  linarith

/-- THE NUMBER OF PLACES WHERE THE SURFACES CAN COME CLOSE TO `A`, for `A` a finite set of sites
of the coarsest lattice. -/
theorem card_start_le {A : Finset (Site4D (side N L 0))} (hA : A.Nonempty) {S₀ r₀ : ℕ}
    (hS : S = S₀) (hr : r = r₀) :
    (Finset.univ.filter fun m : Cell N L T ↦ m.lev = 0 ∧
      Metric.infDist m.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))) ≤
        (cells far tow R s S r).close).card ≤ A.card * startNumber R S₀ r₀ := by
  classical
  have h1 : (cells far tow R s S r).close =
      (((19 * (S₀ + r₀) + 2) * 484 * R 0 : ℕ) : ℝ) / (scale L (0 + 1) : ℝ) := by
    change 19 * (S * gap L R 0 + r * gap L R 0) + 2 * gap L R 0 = _
    have h2 := gap_zero (L := L) (R := R) 0
    rw [mul_zero] at h2
    rw [h2, hS, hr]
    push_cast
    ring
  rw [h1]
  calc _ ≤ (A.biUnion fun a ↦ Finset.univ.filter fun c : Cell N L T ↦ c.step = 0 ∧
        dist (place N L (0 + 1) (finer N L 0 a)) c.pos ≤
          (((19 * (S₀ + r₀) + 2) * 484 * R 0 : ℕ) : ℝ) / (scale L (0 + 1) : ℝ)).card := by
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
    _ ≤ ∑ _a ∈ A, startNumber R S₀ r₀ := Finset.sum_le_sum fun a _ ↦ card_cells_le _ _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end Windows

end

end Aperanton.TowerWithASideForEachStep4D
