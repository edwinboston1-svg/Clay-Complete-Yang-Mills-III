/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marks, shells and trees of failed cells of many levels

Namespace `Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D`.

## What it binds

Finitely many cells of a metric space, each with a level; the level `0` is the coarsest. The
spacing `ell i` of a level falls by a factor of at least `22` from level to level (`Sits`). `far`
is the distance to the set `B`, where two laws may differ, `tow` the distance to the set `A`,
where they are compared. `s`, `S` and `r` are the radius of a ball, the radius of its surroundings
and the range of the factors, in units of the spacing of the level. In units of
`wide i = (S + r) ell i` a mark has the radius `rad i = 10 wide i + 2 ell i`.

## What it proves

1. MARKS (`raise`, `marks`, `raise_spec`, `Drawn.sound`). A failed cell `c` puts a mark at `c`.
   If no mark of a coarser level covers it, the cell of the level before that holds it becomes a
   mark as well, and so on. After every failure the marks are `Sound`: a mark of a finer level is
   covered by a mark of a coarser one; two marks of one level are apart; every mark has a tree of
   failed cells; and a mark of the coarsest level has a chain of failed cells, or it is close to
   `B`.
2. THE SHELLS SEPARATE (`Sound.split`). A cell is deep inside the marks, or in the shell of its
   level, or outside. Two cells that one factor may read are never one deep inside and one outside
   the shells, whatever their levels are. This is a surface through ALL levels.
3. THE CELLS OF THE COARSER LEVELS (`Sound.low_shell`). Next to a cell of a shell the cells of all
   coarser levels lie in the shells of their own levels: the shells of the finer levels lie inside
   those of the coarser ones.
4. THE NUMBER OF LEVELS IS GONE (`sum_trees_le`, `sum_chains_le`, `sum_family_le`). If a cell has at
   most `K` cells of the next level within one spacing and at most `N` cells of its level within one
   step, and `4 K N t ≤ 1`, the sum of `t ^ |U|` over all trees of a mark is at most `2 t`, whatever
   the number of finer levels is. The sum over the chains of `n + 1` marks that start next to `A` is
   at most `J * 2 t (2 N t) ^ n`.

## The use

The failed cells of the draws of two laws (the module of the exchange across a clean layer). The
law of a fine field given a coarse one has cells of all levels in between; a surface of agreement
must cross every level at the scale of that level.

## The proof

A mark that is not covered has an older neighbour of its own level, since the failed cell lay in
the shell of the marks before it; the trees of the two are disjoint and make up the tree of the
mark on the level before. So every step to a coarser level joins two disjoint trees, and the
number `x = 2 t` satisfies `t + K N x² ≤ x`, which bounds the sum over the trees at every level.

## The row

Root 2912 pays for rough places one by one at one level. Here the places are of many levels and
the bound is uniform in their number.

## The constants at the values the hypotheses force

The ratio `22` is what the shells ask with a half width of `8 wide`. For cells of a lattice of four
dimensions with `S + r = w` spacings the number `N` is at most `(2 (18 w + 3) + 1) ^ 4` for each
kind of cell and `K` at most `(2 b + 1) ^ 4` with `b` the ratio of the spacings; both are free of
the number of levels and of the volume.

## The controls

`t = 0`: all sums vanish. One level: the trees are single cells and the marks are the failed cells.
The forged claim leaves out `4 K N t ≤ 1`: at `t = 1` the sum counts the trees, and their number
grows with the number of the levels.

## The field it works towards

The exchange across a clean layer at every level of a tower of block steps, with a rate that is
free of the number of levels: the statement on which the class of a level is passed from the finer
levels to the coarser one.

## The names it supplies

`Cells`; `Cells.wide`; `Cells.rad`; `Cells.reach`; `Cells.spread`; `Cells.Sits`;
`Cells.Sits.step`; `Cells.Sits.facts`; `Cells.Sits.finer`; `Cells.Sits.anti`; `Cells.Near`;
`Cells.Near.mono`; `Cells.Near.move`; `Cells.Inside`; `Cells.Shell`; `Cells.Link`;
`Cells.Inside.mono`; `Cells.inside_or_shell`; `Cells.joins`; `Cells.mem_joins`;
`Cells.exists_of_mem_joins`; `Cells.sum_biUnion_le`; `Cells.sum_joins_le`; `Cells.kids`;
`Cells.mates`; `Cells.trees`; `Cells.chains`; `Cells.mem_kids`; `Cells.mem_mates`;
`Cells.singleton_mem_trees`; `Cells.sum_insert_le`; `Cells.sum_trees_le`; `Cells.sum_chains_le`;
`Cells.dist_le_spread`; `Cells.raise`; `Cells.marks`; `Cells.Sound`; `Cells.Sound.weaken`;
`Cells.Sound.add_mark`; `Cells.raise_spec`; `Cells.Drawn`; `Cells.off_of_not_inside`;
`Cells.Drawn.sound`; `Cells.marks_subset`; `Cells.Drawn.off`; `Cells.Sound.down`;
`Cells.Sound.fine`; `Cells.Sound.low_shell`; `Cells.Sound.split`; `Cells.ball`; `Cells.low`;
`Cells.fine`; `Cells.zone`; `Cells.reads`; `Cells.mem_ball`; `Cells.mem_low`; `Cells.mem_fine`;
`Cells.mem_zone`; `Cells.mem_reads`; `Cells.self_mem_ball`; `Cells.reads_ball`; `Cells.close`;
`Cells.Free`; `Cells.inside_of_close`; `Cells.link_of_reads`; `Cells.Sound.not_inside`;
`Cells.family`; `Cells.Apart`; `Cells.sum_family_le`.

## The domain of the statements

Every finite set of cells in a pseudometric space with levels, distances and spacings that satisfy
`Sits`; every number of levels.
-/

set_option autoImplicit false

namespace Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D

open scoped ENNReal

noncomputable section

/-! ## 1. Cells of many levels -/

/-- Cells of many levels: the level of a cell, its distances to the set `B`, where two laws may
differ, and to the set `A`, where they are compared, the cell of the level before that holds it,
the spacing of a level, and three numbers in units of the spacing. -/
structure Cells (δ : Type*) where
  /-- the level of a cell; the coarsest level is `0` -/
  lev : δ → ℕ
  /-- the distance to the set where the two laws may differ -/
  far : δ → ℝ
  /-- the distance to the set where the two laws are compared -/
  tow : δ → ℝ
  /-- the cell of the level before that holds a cell -/
  up : δ → δ
  /-- the spacing of the cells of a level -/
  ell : ℕ → ℝ
  /-- the radius of a ball -/
  s : ℝ
  /-- the radius of the surroundings of a ball -/
  S : ℝ
  /-- the range of the factors -/
  r : ℝ

namespace Cells

section Widths

variable {δ : Type*}

/-- One eighth of the half width of a shell of the level `i`. -/
def wide (C : Cells δ) (i : ℕ) : ℝ := C.S * C.ell i + C.r * C.ell i

/-- The radius of a mark of the level `i`. -/
def rad (C : Cells δ) (i : ℕ) : ℝ := 10 * C.wide i + 2 * C.ell i

/-- The longest step from a mark of the level `i` to an older one. -/
def reach (C : Cells δ) (i : ℕ) : ℝ := 18 * C.wide i + 3 * C.ell i

/-- The largest distance from a mark of the level `i` to a failed cell of its tree. -/
def spread (C : Cells δ) (i : ℕ) : ℝ := (9 * C.wide i + 12 * C.ell i) / 10

variable [PseudoMetricSpace δ]

/-- What is asked of the places of the cells: the spacing falls by a factor of at least `22`
from level to level. -/
structure Sits (C : Cells δ) : Prop where
  one_le_s : 1 ≤ C.s
  s_le : C.s ≤ C.S
  one_le_r : 1 ≤ C.r
  pos : ∀ i, 0 < C.ell i
  ratio : ∀ i, 22 * C.ell (i + 1) ≤ C.ell i
  far_le : ∀ x y, C.far x ≤ C.far y + dist x y
  tow_le : ∀ x y, C.tow x ≤ C.tow y + dist x y
  up_lev : ∀ x, 0 < C.lev x → C.ell 0 < C.far x → C.lev (C.up x) + 1 = C.lev x
  up_dist : ∀ x, 0 < C.lev x → C.ell 0 < C.far x → dist x (C.up x) ≤ C.ell (C.lev (C.up x))

variable {C : Cells δ}

theorem Sits.step (h : C.Sits) {i j : ℕ} (hij : i < j) : 22 * C.ell j ≤ C.ell i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction d with
  | zero => exact h.ratio i
  | succ d ih =>
    have h1 := h.ratio (i + d + 1)
    have h2 := h.pos (i + d + 1 + 1)
    have h3 := h.pos (i + d + 1)
    have e : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
    rw [e]
    linarith

/-- The widths of one level. -/
theorem Sits.facts (h : C.Sits) (i : ℕ) : 0 < C.ell i ∧ 2 * C.ell i ≤ C.wide i ∧
    C.ell i ≤ C.s * C.ell i ∧ C.s * C.ell i + C.r * C.ell i ≤ C.wide i ∧
      C.S * C.ell i + C.r * C.ell i = C.wide i ∧ C.ell i ≤ C.r * C.ell i := by
  have h0 := h.pos i
  have h1 : C.ell i ≤ C.s * C.ell i := le_mul_of_one_le_left h0.le h.one_le_s
  have h2 : C.ell i ≤ C.r * C.ell i := le_mul_of_one_le_left h0.le h.one_le_r
  have h3 : C.s * C.ell i ≤ C.S * C.ell i := mul_le_mul_of_nonneg_right h.s_le h0.le
  refine ⟨h0, ?_, h1, ?_, rfl, h2⟩
  · unfold wide
    linarith
  · unfold wide
    linarith

/-- The widths of a finer level are smaller by the factor `22`. -/
theorem Sits.finer (h : C.Sits) {i j : ℕ} (hij : i < j) : 22 * C.ell j ≤ C.ell i ∧
    22 * C.wide j ≤ C.wide i ∧ 22 * (C.r * C.ell j) ≤ C.r * C.ell i := by
  have h0 := h.step hij
  have hS : 0 ≤ C.S := by linarith [h.one_le_s, h.s_le]
  have hr : 0 ≤ C.r := by linarith [h.one_le_r]
  have h1 : C.S * (22 * C.ell j) ≤ C.S * C.ell i := mul_le_mul_of_nonneg_left h0 hS
  have h2 : C.r * (22 * C.ell j) ≤ C.r * C.ell i := mul_le_mul_of_nonneg_left h0 hr
  refine ⟨h0, ?_, by linarith⟩
  unfold wide
  linarith

theorem Sits.anti (h : C.Sits) {i j : ℕ} (hij : i ≤ j) :
    C.ell j ≤ C.ell i ∧ C.wide j ≤ C.wide i ∧ C.r * C.ell j ≤ C.r * C.ell i := by
  rcases Nat.eq_or_lt_of_le hij with h1 | h1
  · rw [h1]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  · obtain ⟨a1, a2, a3⟩ := h.finer h1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.facts j
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A cell is `t`-near to the marks `M` of the levels up to `i`: the distance to `B`, or to one
of these marks, is at most the radius of the mark and `t`. The set `B` is a mark of the
level `0`. -/
def Near (C : Cells δ) (M : Finset δ) (i : ℕ) (t : ℝ) (x : δ) : Prop :=
  C.far x ≤ C.rad 0 + t ∨ ∃ m ∈ M, C.lev m ≤ i ∧ dist x m ≤ C.rad (C.lev m) + t

theorem Near.mono {M M' : Finset δ} {i i' : ℕ} {t t' : ℝ} {x : δ} (h : C.Near M i t x)
    (hM : M ⊆ M') (hi : i ≤ i') (ht : t ≤ t') : C.Near M' i' t' x := by
  rcases h with h | ⟨m, hm, hl, hd⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨m, hM hm, hl.trans hi, by linarith⟩

theorem Near.move (hC : C.Sits) {M : Finset δ} {i : ℕ} {t t' : ℝ} {x y : δ}
    (h : C.Near M i t y) (ht : t + dist x y ≤ t') : C.Near M i t' x := by
  rcases h with h | ⟨m, hm, hl, hd⟩
  · exact Or.inl (by linarith [hC.far_le x y])
  · exact Or.inr ⟨m, hm, hl, by linarith [dist_triangle x y m]⟩

/-- A cell deep inside the marks. -/
def Inside (C : Cells δ) (M : Finset δ) (c : δ) : Prop :=
  C.Near M (C.lev c) (-(8 * C.wide (C.lev c))) c

/-- A cell of the shell of its level: near to the marks, but not deep inside. -/
def Shell (C : Cells δ) (M : Finset δ) (c : δ) : Prop :=
  C.Near M (C.lev c) (8 * C.wide (C.lev c)) c ∧ ¬ C.Inside M c

/-- Two cells that one factor may read, of any two levels: their distance is at most the range in
units of the spacing of the finer one. -/
def Link (C : Cells δ) (x y : δ) : Prop :=
  dist x y ≤ C.r * C.ell (max (C.lev x) (C.lev y))

theorem Inside.mono {M M' : Finset δ} {c : δ} (h : C.Inside M c) (hM : M ⊆ M') :
    C.Inside M' c := Near.mono h hM le_rfl le_rfl

theorem inside_or_shell (M : Finset δ) (c : δ) :
    C.Inside M c ∨ C.Shell M c ∨ ¬ C.Near M (C.lev c) (8 * C.wide (C.lev c)) c := by
  by_cases h1 : C.Inside M c
  · exact Or.inl h1
  · by_cases h2 : C.Near M (C.lev c) (8 * C.wide (C.lev c)) c
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr h2)

end Widths

/-! ## 2. Trees and chains of failed cells -/

section Trees

variable {δ : Type*} [DecidableEq δ]

/-- The unions of a set of one family and a disjoint set of another one. -/
def joins (P P' : Finset (Finset δ)) : Finset (Finset δ) :=
  P.biUnion fun S ↦ (P'.filter fun S' ↦ Disjoint S S').biUnion fun S' ↦ {S ∪ S'}

theorem mem_joins {P P' : Finset (Finset δ)} {S S' : Finset δ} (h : S ∈ P) (h' : S' ∈ P')
    (hd : Disjoint S S') : S ∪ S' ∈ joins P P' :=
  Finset.mem_biUnion.2 ⟨S, h, Finset.mem_biUnion.2 ⟨S', Finset.mem_filter.2 ⟨h', hd⟩,
    Finset.mem_singleton_self _⟩⟩

theorem exists_of_mem_joins {P P' : Finset (Finset δ)} {U : Finset δ} (h : U ∈ joins P P') :
    ∃ S ∈ P, ∃ S' ∈ P', U = S ∪ S' := by
  obtain ⟨S, hS, h1⟩ := Finset.mem_biUnion.1 h
  obtain ⟨S', hS', h2⟩ := Finset.mem_biUnion.1 h1
  exact ⟨S, hS, S', (Finset.mem_filter.1 hS').1, Finset.mem_singleton.1 h2⟩

theorem sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (T : α → Finset β)
    (f : β → ℝ≥0∞) : ∑ b ∈ s.biUnion T, f b ≤ ∑ a ∈ s, ∑ b ∈ T a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← Finset.sum_union_inter]
    exact le_self_add

theorem sum_joins_le (P P' : Finset (Finset δ)) (t : ℝ≥0∞) :
    ∑ U ∈ joins P P', t ^ U.card ≤ (∑ S ∈ P, t ^ S.card) * ∑ S ∈ P', t ^ S.card := by
  rw [Finset.sum_mul]
  refine (sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (sum_biUnion_le _ _ _).trans ?_
  calc ∑ S' ∈ P'.filter fun S' ↦ Disjoint S S', ∑ U ∈ {S ∪ S'}, t ^ U.card
      = ∑ S' ∈ P'.filter fun S' ↦ Disjoint S S', t ^ S.card * t ^ S'.card :=
        Finset.sum_congr rfl fun S' hS' ↦ by
          rw [Finset.sum_singleton,
            Finset.card_union_of_disjoint (Finset.mem_filter.1 hS').2, pow_add]
    _ ≤ ∑ S' ∈ P', t ^ S.card * t ^ S'.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by simp

variable [Fintype δ] [PseudoMetricSpace δ]

/-- The cells of the next level within one spacing of `m`. -/
def kids (C : Cells δ) (m : δ) : Finset δ :=
  Finset.univ.filter fun x ↦ C.lev x = C.lev m + 1 ∧ dist x m ≤ C.ell (C.lev m)

/-- The cells of the level of `x` within one step of `x`. -/
def mates (C : Cells δ) (x : δ) : Finset δ :=
  Finset.univ.filter fun y ↦ C.lev y = C.lev x ∧ dist x y ≤ C.reach (C.lev x)

/-- The trees of failed cells that can belong to a mark: the mark alone, or a tree of an exposed
mark of the next level that lies next to it, with a tree of the older neighbour of this one. -/
def trees (C : Cells δ) : ℕ → δ → Finset (Finset δ)
  | 0, m => {{m}}
  | n + 1, m => insert {m} ((C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
      joins (C.trees n x) (C.trees n y))

/-- The failed cells of `n + 1` marks of the coarsest level, each within one step of the
next. -/
def chains (C : Cells δ) (T : ℕ) : ℕ → δ → Finset (Finset δ)
  | 0, m => C.trees T m
  | n + 1, m => (C.mates m).biUnion fun y ↦ joins (C.trees T m) (C.chains T n y)

variable {C : Cells δ}

omit [DecidableEq δ] in
theorem mem_kids {x m : δ} : x ∈ C.kids m ↔ C.lev x = C.lev m + 1 ∧ dist x m ≤ C.ell (C.lev m) := by
  simp [kids]

omit [DecidableEq δ] in
theorem mem_mates {x y : δ} : y ∈ C.mates x ↔ C.lev y = C.lev x ∧ dist x y ≤ C.reach (C.lev x) := by
  simp [mates]

theorem singleton_mem_trees (n : ℕ) (m : δ) : {m} ∈ C.trees n m := by
  cases n with
  | zero => exact Finset.mem_singleton_self _
  | succ n => exact Finset.mem_insert_self _ _

omit [Fintype δ] [PseudoMetricSpace δ] in
theorem sum_insert_le (S : Finset δ) (F : Finset (Finset δ)) (t : ℝ≥0∞) :
    ∑ U ∈ insert S F, t ^ U.card ≤ t ^ S.card + ∑ U ∈ F, t ^ U.card := by
  by_cases h : S ∈ F
  · rw [Finset.insert_eq_of_mem h]
    exact le_add_self
  · rw [Finset.sum_insert h]

/-- THE NUMBER OF LEVELS IS GONE: the sum over the trees of a mark is at most `2 t`, whatever
the number `n` of finer levels. -/
theorem sum_trees_le {K N : ℕ} (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    {t : ℝ≥0∞} (ht : 4 * K * N * t ≤ 1) :
    ∀ (n : ℕ) (m : δ), ∑ U ∈ C.trees n m, t ^ U.card ≤ 2 * t := by
  have h0 : t ≤ 2 * t := by
    rw [two_mul]
    exact le_self_add
  intro n
  induction n with
  | zero =>
    intro m
    have h1 : ∑ U ∈ C.trees 0 m, t ^ U.card = t := by simp [trees]
    rw [h1]
    exact h0
  | succ n ih =>
    intro m
    have h1 : ∑ U ∈ (C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
        joins (C.trees n x) (C.trees n y), t ^ U.card ≤ t := by
      calc ∑ U ∈ (C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
            joins (C.trees n x) (C.trees n y), t ^ U.card
          ≤ ∑ x ∈ C.kids m, ∑ y ∈ C.mates x,
              ∑ U ∈ joins (C.trees n x) (C.trees n y), t ^ U.card :=
            (sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun x _ ↦ sum_biUnion_le _ _ _)
        _ ≤ ∑ x ∈ C.kids m, ∑ _y ∈ C.mates x, 2 * t * (2 * t) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              (sum_joins_le _ _ t).trans (mul_le_mul' (ih x) (ih y))
        _ ≤ ∑ _x ∈ C.kids m, N * (2 * t * (2 * t)) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul' (Nat.cast_le.2 (hN x)) le_rfl
        _ ≤ K * (N * (2 * t * (2 * t))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul' (Nat.cast_le.2 (hK m)) le_rfl
        _ = 4 * K * N * t * t := by ring
        _ ≤ 1 * t := mul_le_mul' ht le_rfl
        _ = t := one_mul t
    have h2 := sum_insert_le {m} ((C.kids m).biUnion fun x ↦ (C.mates x).biUnion fun y ↦
      joins (C.trees n x) (C.trees n y)) t
    rw [Finset.card_singleton, pow_one] at h2
    calc ∑ U ∈ C.trees (n + 1) m, t ^ U.card ≤ t + t := h2.trans (add_le_add le_rfl h1)
      _ = 2 * t := (two_mul t).symm

theorem sum_chains_le {K N : ℕ} (hK : ∀ m, (C.kids m).card ≤ K)
    (hN : ∀ x, (C.mates x).card ≤ N) {t : ℝ≥0∞} (ht : 4 * K * N * t ≤ 1) (T : ℕ) :
    ∀ (n : ℕ) (m : δ), ∑ U ∈ C.chains T n m, t ^ U.card ≤ 2 * t * (N * (2 * t)) ^ n := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [pow_zero, mul_one]
    exact sum_trees_le hK hN ht T m
  | succ n ih =>
    intro m
    calc ∑ U ∈ C.chains T (n + 1) m, t ^ U.card
        ≤ ∑ y ∈ C.mates m, ∑ U ∈ joins (C.trees T m) (C.chains T n y), t ^ U.card :=
          sum_biUnion_le _ _ _
      _ ≤ ∑ _y ∈ C.mates m, 2 * t * (2 * t * (N * (2 * t)) ^ n) :=
          Finset.sum_le_sum fun y _ ↦
            (sum_joins_le _ _ t).trans (mul_le_mul' (sum_trees_le hK hN ht T m) (ih y))
      _ ≤ N * (2 * t * (2 * t * (N * (2 * t)) ^ n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul' (Nat.cast_le.2 (hN m)) le_rfl
      _ = 2 * t * (N * (2 * t)) ^ (n + 1) := by ring

/-- The failed cells of a tree lie next to its mark. -/
theorem dist_le_spread (hC : C.Sits) : ∀ (n : ℕ) (m : δ), ∀ U ∈ C.trees n m, ∀ a ∈ U,
    dist a m ≤ C.spread (C.lev m) := by
  have h0 : ∀ m : δ, ∀ a ∈ ({m} : Finset δ), dist a m ≤ C.spread (C.lev m) := by
    intro m a ha
    obtain ⟨b1, b2, -⟩ := hC.facts (C.lev m)
    rw [Finset.mem_singleton.1 ha, dist_self]
    unfold spread
    linarith
  intro n
  induction n with
  | zero =>
    intro m U hU a ha
    have h1 : U = {m} := Finset.mem_singleton.1 hU
    rw [h1] at ha
    exact h0 m a ha
  | succ n ih =>
    intro m U hU a ha
    rcases Finset.mem_insert.1 hU with h1 | h1
    · rw [h1] at ha
      exact h0 m a ha
    · obtain ⟨x, hx, h2⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨S, hS, S', hS', h4⟩ := exists_of_mem_joins h3
      obtain ⟨hxl, hxd⟩ := mem_kids.1 hx
      obtain ⟨hyl, hyd⟩ := mem_mates.1 hy
      obtain ⟨a1, a2, -⟩ := hC.finer (Nat.lt_succ_self (C.lev m))
      obtain ⟨b1, b2, -⟩ := hC.facts (C.lev m)
      rw [h4] at ha
      rcases Finset.mem_union.1 ha with h5 | h5
      · have h6 := ih x S hS a h5
        rw [hxl] at h6
        unfold spread at h6 ⊢
        have h7 := dist_triangle a x m
        have h8 := (hC.facts (C.lev m + 1)).1
        have h9 := (hC.facts (C.lev m + 1)).2.1
        linarith
      · have h6 := ih y S' hS' a h5
        rw [hyl, hxl] at h6
        rw [hxl] at hyd
        unfold spread at h6 ⊢
        unfold reach at hyd
        have h7 := dist_triangle a y m
        have h8 := dist_triangle y x m
        rw [dist_comm y x] at h8
        linarith

end Trees

/-! ## 3. The marks of a list of failed cells -/

section Marks

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ]

open scoped Classical in
/-- A new mark `x` of the level `n` is put to the marks `M`. If no mark of a coarser level
covers it, the cell of the level before that holds it becomes a mark as well. -/
def raise (C : Cells δ) (M : Finset δ) : ℕ → δ → Finset δ
  | 0, x => insert x M
  | n + 1, x =>
    if C.Near M n (4 * C.wide n) x then insert x M else insert x (C.raise M n (C.up x))

/-- The marks of a list of failed cells, the last one first. -/
def marks (C : Cells δ) : List δ → Finset δ
  | [] => ∅
  | c :: L => C.raise (C.marks L) (C.lev c) c

/-- What holds for the marks `M` of the failed cells `L`: a mark of a finer level is covered by
a mark of a coarser one; two marks of one level are apart; every mark has a tree of failed
cells; and a mark of the coarsest level has a chain of failed cells, or it is close to `B`. -/
structure Sound (C : Cells δ) (T : ℕ) (L : List δ) (M : Finset δ) : Prop where
  cover : ∀ m ∈ M, ∀ i, C.lev m = i + 1 → C.Near M i (4 * C.wide i) m
  apart : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → C.lev m = C.lev m' →
    2 * C.wide (C.lev m) + 2 * C.ell (C.lev m) < dist m m'
  tree : ∀ m ∈ M, ∃ U ∈ C.trees (T - C.lev m) m, ∀ a ∈ U, a ∈ L
  chain : ∀ m ∈ M, C.lev m = 0 → ∀ n : ℕ, C.far m ≤ (n + 1) * C.reach 0 ∨
    ∃ U ∈ C.chains T n m, ∀ a ∈ U, a ∈ L ∧ ∃ m' ∈ M, C.lev m' = 0 ∧ dist a m' ≤ C.spread 0

variable {C : Cells δ} {T : ℕ} {L : List δ} {M : Finset δ}

theorem Sound.weaken (h : C.Sound T L M) {L' : List δ} (hL : ∀ a ∈ L, a ∈ L') :
    C.Sound T L' M := by
  refine ⟨h.cover, h.apart, fun m hm ↦ ?_, fun m hm h0 n ↦ ?_⟩
  · obtain ⟨U, hU, h1⟩ := h.tree m hm
    exact ⟨U, hU, fun a ha ↦ hL a (h1 a ha)⟩
  · rcases h.chain m hm h0 n with h1 | ⟨U, hU, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨U, hU, fun a ha ↦ ⟨hL a (h1 a ha).1, (h1 a ha).2⟩⟩

/-- One mark more. -/
theorem Sound.add_mark (hC : C.Sits) (h : C.Sound T L M) {x : δ}
    (hcover : ∀ i, C.lev x = i + 1 → C.Near (insert x M) i (4 * C.wide i) x)
    (hapart : ∀ m ∈ M, C.lev m = C.lev x →
      2 * C.wide (C.lev x) + 2 * C.ell (C.lev x) < dist x m)
    (htree : ∃ U ∈ C.trees (T - C.lev x) x, ∀ a ∈ U, a ∈ L)
    (hold : C.lev x = 0 →
      C.far x ≤ C.reach 0 ∨ ∃ m ∈ M, C.lev m = 0 ∧ dist x m ≤ C.reach 0) :
    C.Sound T L (insert x M) := by
  have hsub : M ⊆ insert x M := Finset.subset_insert x M
  refine ⟨fun m hm i hi ↦ ?_, fun m hm m' hm' hne hl ↦ ?_, fun m hm ↦ ?_, fun m hm h0 n ↦ ?_⟩
  · rcases Finset.mem_insert.1 hm with h1 | h1
    · rw [h1] at hi ⊢
      exact hcover i hi
    · exact (h.cover m h1 i hi).mono hsub le_rfl le_rfl
  · rcases Finset.mem_insert.1 hm with h1 | h1
    · rcases Finset.mem_insert.1 hm' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1] at hl ⊢
        exact hapart m' h2 hl.symm
    · rcases Finset.mem_insert.1 hm' with h2 | h2
      · rw [h2] at hl ⊢
        rw [hl, dist_comm]
        exact hapart m h1 hl
      · exact h.apart m h1 m' h2 hne hl
  · rcases Finset.mem_insert.1 hm with h1 | h1
    · rw [h1]
      exact htree
    · exact h.tree m h1
  · rcases Finset.mem_insert.1 hm with h1 | h1
    · rw [h1] at h0 ⊢
      have hr : 0 ≤ C.reach 0 := by
        obtain ⟨b1, b2, -⟩ := hC.facts 0
        unfold reach
        linarith
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rcases hold h0 with h2 | ⟨y, hy, hy0, hyd⟩
      · left
        have h5 := mul_nonneg hn hr
        linarith
      · obtain ⟨U, hU, hUL⟩ := htree
        rw [h0, Nat.sub_zero] at hU
        have hUx : ∀ a ∈ U, dist a x ≤ C.spread 0 := fun a ha ↦ by
          have h3 := dist_le_spread hC T x U hU a ha
          rwa [h0] at h3
        cases n with
        | zero =>
          exact Or.inr ⟨U, hU, fun a ha ↦ ⟨hUL a ha, x, Finset.mem_insert_self _ _, h0,
            hUx a ha⟩⟩
        | succ n =>
          rcases h.chain y hy hy0 n with h3 | ⟨V, hV, hVL⟩
          · left
            have h4 := hC.far_le x y
            push_cast
            linarith
          · right
            have hyx : y ∈ C.mates x := mem_mates.2 ⟨by rw [hy0, h0], by rwa [h0]⟩
            refine ⟨U ∪ V, Finset.mem_biUnion.2 ⟨y, hyx, mem_joins hU hV ?_⟩, fun a ha ↦ ?_⟩
            · refine Finset.disjoint_left.2 fun a ha ha' ↦ ?_
              obtain ⟨m', hm', h5, h6⟩ := (hVL a ha').2
              have h7 := hapart m' hm' (h5.trans h0.symm)
              rw [h0] at h7
              have h8 := hUx a ha
              have h9 := dist_triangle x a m'
              rw [dist_comm x a] at h9
              obtain ⟨b1, b2, -⟩ := hC.facts 0
              unfold spread at h6 h8
              linarith
            · rcases Finset.mem_union.1 ha with h5 | h5
              · exact ⟨hUL a h5, x, Finset.mem_insert_self _ _, h0, hUx a h5⟩
              · obtain ⟨h6, m', hm', h7⟩ := hVL a h5
                exact ⟨h6, m', hsub hm', h7⟩
    · rcases h.chain m h1 h0 n with h2 | ⟨U, hU, h2⟩
      · exact Or.inl h2
      · refine Or.inr ⟨U, hU, fun a ha ↦ ?_⟩
        obtain ⟨h3, m', hm', h4⟩ := h2 a ha
        exact ⟨h3, m', hsub hm', h4⟩

/-- THE MARKS STAY SOUND. If a new mark is not covered, its older neighbour has the same level,
and the two trees make up the tree of the mark that is put on the level before. -/
theorem raise_spec (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (h : C.Sound T L M) :
    ∀ (n : ℕ) (x : δ), C.lev x = n → C.Near M n (8 * C.wide n + C.ell n) x →
      (∀ m ∈ M, C.lev m = n → 2 * C.wide n + 2 * C.ell n < dist x m) →
      2 * C.wide 0 + 2 * C.ell 0 < C.far x →
      (∃ U ∈ C.trees (T - n) x, ∀ a ∈ U, a ∈ L) →
      C.Sound T L (C.raise M n x) ∧ M ⊆ C.raise M n x ∧ x ∈ C.raise M n x ∧
        ∀ m ∈ C.raise M n x, m ∈ M ∨ C.lev m ≤ n := by
  intro n
  induction n with
  | zero =>
    intro x hx hnear hapart hoff htree
    have e : C.raise M 0 x = insert x M := rfl
    rw [e]
    refine ⟨h.add_mark hC (fun i hi ↦ by omega) (by rwa [hx]) (by rwa [hx]) (fun _ ↦ ?_),
      Finset.subset_insert _ _, Finset.mem_insert_self _ _, fun m hm ↦ ?_⟩
    · rcases hnear with h1 | ⟨m, hm, hml, hd⟩
      · left
        unfold reach
        unfold rad at h1
        linarith
      · right
        have h2 : C.lev m = 0 := Nat.le_zero.1 hml
        refine ⟨m, hm, h2, ?_⟩
        rw [h2] at hd
        unfold reach
        unfold rad at hd
        linarith
    · rcases Finset.mem_insert.1 hm with h1 | h1
      · rw [h1]
        exact Or.inr hx.le
      · exact Or.inl h1
  | succ n ih =>
    intro x hx hnear hapart hoff htree
    have hx0 : 0 < C.lev x := by omega
    obtain ⟨a1, a2, -⟩ := hC.finer (Nat.lt_succ_self n)
    obtain ⟨b1, b2, -⟩ := hC.facts n
    obtain ⟨c1, c2, -⟩ := hC.facts (n + 1)
    obtain ⟨d1, d2, -⟩ := hC.facts 0
    have hfar : C.ell 0 < C.far x := by linarith
    have hl := hC.up_lev x hx0 hfar
    have hd := hC.up_dist x hx0 hfar
    have hln : C.lev (C.up x) = n := by omega
    rw [hln] at hd
    by_cases hcov : C.Near M n (4 * C.wide n) x
    · have e : C.raise M (n + 1) x = insert x M := by
        rw [raise]
        exact ite_eq_left hcov
      rw [e]
      refine ⟨h.add_mark hC (fun i hi ↦ ?_) (by rwa [hx]) (by rwa [hx]) (fun h0 ↦ by omega),
        Finset.subset_insert _ _, Finset.mem_insert_self _ _, fun m hm ↦ ?_⟩
      · have hin : i = n := by omega
        rw [hin]
        exact hcov.mono (Finset.subset_insert _ _) le_rfl le_rfl
      · rcases Finset.mem_insert.1 hm with h1 | h1
        · rw [h1]
          exact Or.inr hx.le
        · exact Or.inl h1
    · have e : C.raise M (n + 1) x = insert x (C.raise M n (C.up x)) := by
        rw [raise]
        exact ite_eq_right hcov
      -- what is not near
      have hfarx : C.rad 0 + 4 * C.wide n < C.far x := by
        by_contra h1
        exact hcov (Or.inl (not_lt.1 h1))
      have hmx : ∀ m ∈ M, C.lev m ≤ n → C.rad (C.lev m) + 4 * C.wide n < dist x m := by
        intro m hm hml
        by_contra h1
        exact hcov (Or.inr ⟨m, hm, hml, not_lt.1 h1⟩)
      -- the older neighbour has the same level
      obtain ⟨m, hm, hmn, hxm⟩ : ∃ m ∈ M, C.lev m = n + 1 ∧
          dist x m ≤ C.rad (n + 1) + (8 * C.wide (n + 1) + C.ell (n + 1)) := by
        rcases hnear with h1 | ⟨m, hm, hml, h1⟩
        · exfalso
          linarith
        · rcases Nat.lt_or_ge n (C.lev m) with h2 | h2
          · have h3 : C.lev m = n + 1 := by omega
            rw [h3] at h1
            exact ⟨m, hm, h3, h1⟩
          · have h3 := hmx m hm h2
            exfalso
            linarith
      have hcovm := h.cover m hm n hmn
      have hap := hapart m hm hmn
      obtain ⟨U, hU, hUL⟩ := htree
      obtain ⟨V, hV, hVL⟩ := h.tree m hm
      have hup : dist (C.up x) x ≤ C.ell n := by rwa [dist_comm]
      have h3 : C.Near M n (8 * C.wide n + C.ell n) (C.up x) := by
        refine hcovm.move hC ?_
        have h4 := dist_triangle (C.up x) x m
        unfold rad at hxm
        linarith
      have h4 : ∀ m' ∈ M, C.lev m' = n → 2 * C.wide n + 2 * C.ell n < dist (C.up x) m' := by
        intro m' hm' hl'
        have h5 := hmx m' hm' hl'.le
        have h6 := dist_triangle x (C.up x) m'
        rw [hl'] at h5
        unfold rad at h5
        linarith
      have h5 : 2 * C.wide 0 + 2 * C.ell 0 < C.far (C.up x) := by
        have h6 := hC.far_le x (C.up x)
        unfold rad at hfarx
        linarith
      have hTx : T - n = T - (n + 1) + 1 := by
        have h6 := hT x
        omega
      have h6 : ∃ W ∈ C.trees (T - n) (C.up x), ∀ a ∈ W, a ∈ L := by
        rw [hmn] at hV
        have hxk : x ∈ C.kids (C.up x) := mem_kids.2 ⟨by rw [hln, hx], by rwa [hln]⟩
        have hmk : m ∈ C.mates x := by
          refine mem_mates.2 ⟨by rw [hmn, hx], ?_⟩
          rw [hx]
          unfold reach
          unfold rad at hxm
          linarith
        have hdis : Disjoint U V := by
          refine Finset.disjoint_left.2 fun a ha ha' ↦ ?_
          have g1 := dist_le_spread hC _ x U hU a ha
          have g2 := dist_le_spread hC _ m V hV a ha'
          rw [hx] at g1
          rw [hmn] at g2
          have g3 := dist_triangle x a m
          rw [dist_comm x a] at g3
          unfold spread at g1 g2
          linarith
        refine ⟨U ∪ V, ?_, fun a ha ↦ (Finset.mem_union.1 ha).elim (hUL a) (hVL a)⟩
        rw [hTx]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hxk,
          Finset.mem_biUnion.2 ⟨m, hmk, mem_joins hU hV hdis⟩⟩)
      obtain ⟨g1, g2, g3, g4⟩ := ih (C.up x) hln h3 h4 h5 h6
      rw [e]
      refine ⟨g1.add_mark hC (fun i hi ↦ ?_) (fun m' hm' hl' ↦ ?_) ?_ (fun h0 ↦ by omega),
        g2.trans (Finset.subset_insert _ _), Finset.mem_insert_self _ _, fun m' hm' ↦ ?_⟩
      · have hin : i = n := by omega
        rw [hin]
        refine Or.inr ⟨C.up x, Finset.mem_insert_of_mem g3, hln.le, ?_⟩
        rw [hln]
        unfold rad
        linarith
      · rw [hx] at hl' ⊢
        rcases g4 m' hm' with h7 | h7
        · exact hapart m' h7 hl'
        · omega
      · rw [hx]
        exact ⟨U, hU, hUL⟩
      · rcases Finset.mem_insert.1 hm' with h7 | h7
        · rw [h7]
          exact Or.inr hx.le
        · rcases g4 m' h7 with h8 | h8
          · exact Or.inl h8
          · exact Or.inr (h8.trans (Nat.le_succ n))

/-- The failed cells, one after the other: each of them lay in the shell of the marks before it,
and, on the coarsest level, not next to `A`. -/
inductive Drawn (C : Cells δ) : List δ → Prop
  | nil : Drawn C []
  | cons {L : List δ} {c : δ} (h : Drawn C L) (hc : C.Shell (C.marks L) c)
      (ht : C.lev c = 0 → C.wide 0 < C.tow c) : Drawn C (c :: L)

omit [Fintype δ] [DecidableEq δ] in
/-- A cell that is not deep inside is away from `B` and from the marks of its level. -/
theorem off_of_not_inside (hC : C.Sits) {c : δ} (hc : ¬ C.Inside M c) :
    2 * C.wide 0 + 2 * C.ell 0 < C.far c ∧ ∀ m ∈ M, C.lev m = C.lev c →
      2 * C.wide (C.lev c) + 2 * C.ell (C.lev c) < dist c m := by
  obtain ⟨-, a2, -⟩ := hC.anti (Nat.zero_le (C.lev c))
  constructor
  · by_contra h1
    refine hc (Or.inl ?_)
    unfold rad
    linarith
  · intro m hm hl
    by_contra h1
    refine hc (Or.inr ⟨m, hm, hl.le, ?_⟩)
    rw [hl]
    unfold rad
    linarith

theorem Drawn.sound (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (h : C.Drawn L) :
    C.Sound T L (C.marks L) ∧ (∀ a ∈ L, a ∈ C.marks L) := by
  induction h with
  | nil =>
    have e : C.marks [] = ∅ := rfl
    rw [e]
    refine ⟨⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩, fun a ha ↦ ?_⟩
    · exact absurd hm (Finset.notMem_empty m)
    · exact absurd hm (Finset.notMem_empty m)
    · exact absurd hm (Finset.notMem_empty m)
    · exact absurd hm (Finset.notMem_empty m)
    · exact absurd ha List.not_mem_nil
  | @cons L c _ hc _ ih =>
    obtain ⟨h1, h2⟩ := off_of_not_inside hC hc.2
    obtain ⟨b1, b2, -⟩ := hC.facts (C.lev c)
    obtain ⟨g1, g2, g3, -⟩ := raise_spec hC hT (ih.1.weaken (L' := c :: L) fun a ha ↦
        List.mem_cons_of_mem c ha) (C.lev c) c rfl
      (hc.1.mono subset_rfl le_rfl (by linarith)) h2 h1
      ⟨{c}, singleton_mem_trees _ _, fun a ha ↦ by
        rw [Finset.mem_singleton.1 ha]
        exact List.mem_cons_self⟩
    refine ⟨g1, fun a ha ↦ ?_⟩
    rcases List.mem_cons.1 ha with h3 | h3
    · rw [h3]
      exact g3
    · exact g2 (ih.2 a h3)

omit [Fintype δ] in
theorem marks_subset [Finite δ] (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) {c : δ}
    (h : C.Drawn (c :: L)) : C.marks L ⊆ C.marks (c :: L) := by
  have := Fintype.ofFinite δ
  cases h with
  | cons h hc _ =>
    obtain ⟨h1, h2⟩ := off_of_not_inside hC hc.2
    obtain ⟨b1, b2, -⟩ := hC.facts (C.lev c)
    exact (raise_spec hC hT ((h.sound hC hT).1.weaken (L' := c :: L) fun a ha ↦
        List.mem_cons_of_mem c ha) (C.lev c) c rfl
      (hc.1.mono subset_rfl le_rfl (by linarith)) h2 h1
      ⟨{c}, singleton_mem_trees _ _, fun a ha ↦ by
        rw [Finset.mem_singleton.1 ha]
        exact List.mem_cons_self⟩).2.1

omit [Fintype δ] in
/-- The failed cells are away from `B`, and on the coarsest level away from `A`. -/
theorem Drawn.off (hC : C.Sits) (h : C.Drawn L) : ∀ a ∈ L,
    2 * C.wide 0 + 2 * C.ell 0 < C.far a ∧ (C.lev a = 0 → C.wide 0 < C.tow a) := by
  induction h with
  | nil => exact fun a ha ↦ absurd ha List.not_mem_nil
  | cons _ hc ht ih =>
    intro a ha
    rcases List.mem_cons.1 ha with h3 | h3
    · rw [h3]
      exact ⟨(off_of_not_inside hC hc.2).1, ht⟩
    · exact ih a h3

/-! ## 4. The shells of the levels lie in one another -/

/-- Every mark is near to the marks of each coarser level. -/
theorem Sound.down (hC : C.Sits) (h : C.Sound T L M) {i : ℕ} : ∀ (k : ℕ), ∀ m ∈ M,
    C.lev m = k → i < k → C.Near M i (6 * C.wide i - 22 * C.wide k) m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hm hmk hik
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hij : i ≤ j := by omega
    obtain ⟨-, a2, -⟩ := hC.finer hik
    obtain ⟨-, b2, -⟩ := hC.anti hij
    obtain ⟨c1, c2, -⟩ := hC.facts k
    rcases h.cover m hm j (hmk.trans hj) with h1 | ⟨m', hm', hl, hd⟩
    · exact Or.inl (by linarith)
    · rcases Nat.lt_or_ge i (C.lev m') with hi | hi
      · refine (ih (C.lev m') (by omega) m' hm' rfl hi).move hC ?_
        obtain ⟨-, d2, -⟩ := hC.anti hl
        obtain ⟨-, e2, -⟩ := hC.finer (show C.lev m' < k by omega)
        obtain ⟨f1, f2, -⟩ := hC.facts (C.lev m')
        unfold rad at hd
        linarith
      · exact Or.inr ⟨m', hm', hi, by linarith⟩

/-- The cells next to a cell near a shell are near to the marks of each coarser level. -/
theorem Sound.fine (hC : C.Sits) (h : C.Sound T L M) {c y : δ}
    (hc : C.Near M (C.lev c) (8 * C.wide (C.lev c)) c)
    (hy : dist y c ≤ C.s * C.ell (C.lev c)) {i : ℕ} (hi : i < C.lev c) :
    C.Near M i (7 * C.wide i) y := by
  obtain ⟨-, a2, -⟩ := hC.finer hi
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c)
  rcases hc with h1 | ⟨m, hm, hl, hd⟩
  · exact Or.inl (by linarith [hC.far_le y c])
  · rcases Nat.lt_or_ge i (C.lev m) with hmi | hmi
    · refine (h.down hC (C.lev m) m hm rfl hmi).move hC ?_
      obtain ⟨-, d2, -⟩ := hC.anti hl
      obtain ⟨e1, e2, -⟩ := hC.facts (C.lev m)
      have h2 := dist_triangle y c m
      unfold rad at hd
      linarith
    · exact Or.inr ⟨m, hm, hmi, by linarith [dist_triangle y c m]⟩

/-- The cells of all coarser levels next to a cell of a shell lie in the shells of their levels. -/
theorem Sound.low_shell (hC : C.Sits) (h : C.Sound T L M) {c y : δ} (hc : C.Shell M c)
    (hi : C.lev y < C.lev c) (hy : dist y c ≤ C.wide (C.lev c)) : C.Shell M y := by
  obtain ⟨-, a2, -⟩ := hC.finer hi
  obtain ⟨b1, b2, -⟩ := hC.facts (C.lev c)
  obtain ⟨c1, c2, -⟩ := hC.facts (C.lev y)
  constructor
  · rcases hc.1 with h1 | ⟨m, hm, hml, hd⟩
    · exact Or.inl (by linarith [hC.far_le y c])
    · rcases Nat.lt_or_ge (C.lev y) (C.lev m) with h1 | h1
      · refine (h.down hC (C.lev m) m hm rfl h1).move hC ?_
        obtain ⟨-, d2, -⟩ := hC.anti hml
        obtain ⟨e1, e2, -⟩ := hC.facts (C.lev m)
        have h2 := dist_triangle y c m
        unfold rad at hd
        linarith
      · exact Or.inr ⟨m, hm, h1, by linarith [dist_triangle y c m]⟩
  · intro h1
    refine hc.2 (Near.mono (Near.move hC (x := c) (t' := -(8 * C.wide (C.lev c))) h1 ?_)
      subset_rfl hi.le le_rfl)
    rw [dist_comm]
    linarith

/-- NO FACTOR JOINS THE TWO SIDES: of two cells that one factor may read, whatever their levels
are, one lies outside all shells only if the other one is not deep inside. -/
theorem Sound.split (hC : C.Sits) (h : C.Sound T L M) {x y : δ} (hxy : C.Link x y)
    (hx : ¬ C.Near M (C.lev x) (8 * C.wide (C.lev x)) x) : ¬ C.Inside M y := by
  intro hy
  have h3 : dist x y ≤ C.r * C.ell (max (C.lev x) (C.lev y)) := hxy
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hC.facts (C.lev x)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev y)
  rcases lt_trichotomy (C.lev x) (C.lev y) with hl | hl | hl
  · rw [max_eq_right hl.le] at h3
    obtain ⟨-, c2, -⟩ := hC.finer hl
    rcases hy with h4 | ⟨m, hm, hml, hd⟩
    · exact hx (Or.inl (by linarith [hC.far_le x y]))
    · have h5 := dist_triangle x y m
      rcases Nat.lt_or_ge (C.lev x) (C.lev m) with h6 | h6
      · refine hx ((h.down hC (C.lev m) m hm rfl h6).move hC ?_)
        obtain ⟨e1, e2, -⟩ := hC.facts (C.lev m)
        unfold rad at hd
        linarith
      · exact hx (Or.inr ⟨m, hm, h6, by linarith⟩)
  · rw [hl, max_self] at h3
    refine hx (Near.mono (Near.move hC (x := x) (t' := 8 * C.wide (C.lev x)) hy ?_) subset_rfl
      hl.ge le_rfl)
    rw [hl]
    linarith
  · rw [max_eq_left hl.le] at h3
    obtain ⟨-, c2, -⟩ := hC.finer hl
    exact hx (Near.mono (Near.move hC (x := x) (t' := 8 * C.wide (C.lev x)) hy (by linarith))
      subset_rfl hl.le le_rfl)

end Marks

/-! ## 5. The balls and the sets that a cell reads -/

section Sets

variable {δ : Type*} [Fintype δ] [PseudoMetricSpace δ]

/-- The ball of a cell: the cells of its level within `s` spacings. -/
def ball (C : Cells δ) (c : δ) : Finset δ :=
  Finset.univ.filter fun y ↦ C.lev y = C.lev c ∧ dist y c ≤ C.s * C.ell (C.lev c)

/-- The cells of all coarser levels next to a cell. -/
def low (C : Cells δ) (c : δ) : Finset δ :=
  Finset.univ.filter fun y ↦ C.lev y < C.lev c ∧ dist y c ≤ C.wide (C.lev c)

/-- The cells of all finer levels in the surroundings of a cell. -/
def fine (C : Cells δ) (c : δ) : Finset δ :=
  Finset.univ.filter fun y ↦ C.lev c < C.lev y ∧ dist y c ≤ C.S * C.ell (C.lev c)

/-- The cells of the level of a cell and of all finer levels in its surroundings. -/
def zone (C : Cells δ) (c : δ) : Finset δ :=
  Finset.univ.filter fun y ↦ C.lev c ≤ C.lev y ∧ dist y c ≤ C.S * C.ell (C.lev c)

open scoped Classical in
/-- The cells that the clean set of a cell may read: the cell itself and the cells of all coarser
levels within the range. -/
def reads (C : Cells δ) (j : δ) : Finset δ :=
  Finset.univ.filter fun y ↦
    y = j ∨ (C.lev y < C.lev j ∧ dist y j ≤ C.r * C.ell (C.lev j))

variable {C : Cells δ} {c y j : δ}

theorem mem_ball : y ∈ C.ball c ↔ C.lev y = C.lev c ∧ dist y c ≤ C.s * C.ell (C.lev c) := by
  simp [ball]

theorem mem_low : y ∈ C.low c ↔ C.lev y < C.lev c ∧ dist y c ≤ C.wide (C.lev c) := by
  simp [low]

theorem mem_fine : y ∈ C.fine c ↔ C.lev c < C.lev y ∧ dist y c ≤ C.S * C.ell (C.lev c) := by
  simp [fine]

theorem mem_zone : y ∈ C.zone c ↔ C.lev c ≤ C.lev y ∧ dist y c ≤ C.S * C.ell (C.lev c) := by
  simp [zone]

theorem mem_reads : y ∈ C.reads j ↔
    y = j ∨ (C.lev y < C.lev j ∧ dist y j ≤ C.r * C.ell (C.lev j)) := by
  simp [reads]

theorem self_mem_ball (hC : C.Sits) (c : δ) : c ∈ C.ball c := by
  obtain ⟨b1, b2, b3, -⟩ := hC.facts (C.lev c)
  rw [mem_ball, dist_self]
  exact ⟨rfl, by linarith⟩

/-- The clean sets of the cells of a ball read the ball and the cells of coarser levels. -/
theorem reads_ball (hC : C.Sits) {z : δ} (hj : j ∈ C.ball c) (hz : z ∈ C.reads j) :
    z = j ∨ z ∈ C.low c := by
  obtain ⟨h1, h2⟩ := mem_ball.1 hj
  rcases mem_reads.1 hz with h3 | ⟨h3, h4⟩
  · exact Or.inl h3
  · right
    rw [h1] at h3 h4
    obtain ⟨b1, b2, b3, b4, -⟩ := hC.facts (C.lev c)
    exact mem_low.2 ⟨h3, by linarith [dist_triangle z j c]⟩

/-- The distance from `A` within which a mark of the coarsest level ends the draws. -/
def close (C : Cells δ) : ℝ := 19 * C.wide 0 + 2 * C.ell 0

/-- A cell at which the two inputs are asked: it is away from `B` and, on the coarsest level,
away from `A`. -/
def Free (C : Cells δ) (c : δ) : Prop :=
  C.wide 0 < C.far c ∧ (C.lev c = 0 → C.wide 0 < C.tow c)

end Sets

/-! ## 6. What a failure leaves behind -/

section Stop

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {C : Cells δ} {T : ℕ}
  {L : List δ} {M : Finset δ}

omit [Fintype δ] [DecidableEq δ] in
/-- A cell next to a mark of its level is deep inside. -/
theorem inside_of_close (hC : C.Sits) {M : Finset δ} {j m : δ} (hm : m ∈ M)
    (hl : C.lev m = C.lev j) (hd : dist j m ≤ 2 * (C.s * C.ell (C.lev j))) : C.Inside M j := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev j)
  refine Or.inr ⟨m, hm, hl.le, ?_⟩
  rw [hl]
  unfold rad
  linarith

omit [DecidableEq δ] in
/-- Two cells that one clean set reads are linked. -/
theorem link_of_reads (hC : C.Sits) {i i' j : δ} (hi : i ∈ C.reads j) (hi' : i' ∈ C.reads j) :
    C.Link i i' := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev j)
  change dist i i' ≤ C.r * C.ell (max (C.lev i) (C.lev i'))
  rcases mem_reads.1 hi with h1 | ⟨h1, h2⟩
  · rcases mem_reads.1 hi' with h3 | ⟨h3, h4⟩
    · rw [h1, h3, dist_self, max_self]
      linarith
    · rw [h1, max_eq_left h3.le, dist_comm]
      exact h4
  · rcases mem_reads.1 hi' with h3 | ⟨h3, h4⟩
    · rw [h3, max_eq_right h1.le]
      exact h2
    · obtain ⟨-, -, h6⟩ := hC.finer (max_lt h1 h3)
      have h7 := dist_triangle i j i'
      rw [dist_comm j i'] at h7
      linarith

/-- If no mark of the coarsest level is close to `A`, no cell next to `A` is deep inside. -/
theorem Sound.not_inside (hC : C.Sits) (h : C.Sound T L M)
    (hsafe : ∀ m ∈ M, C.lev m = 0 → C.close < C.tow m)
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) {i : δ} (hi : C.tow i ≤ C.wide 0) :
    ¬ C.Inside M i := by
  intro h1
  obtain ⟨b1, b2, -⟩ := hC.facts 0
  obtain ⟨c1, c2, -⟩ := hC.facts (C.lev i)
  have h2 := hAB i (by unfold close; linarith)
  unfold reach at h2
  rcases h1 with h3 | ⟨m, hm, hml, h3⟩
  · unfold rad at h3
    linarith
  · have h4 := hC.tow_le m i
    rw [dist_comm] at h4
    rcases Nat.eq_zero_or_pos (C.lev m) with h5 | h5
    · have h6 := hsafe m hm h5
      rw [h5] at h3
      unfold rad at h3
      unfold close at h6
      linarith
    · obtain ⟨d1, d2, -⟩ := hC.facts (C.lev m)
      obtain ⟨-, e2, -⟩ := hC.finer h5
      rcases h.down hC (C.lev m) m hm rfl h5 with h6 | ⟨m', hm', hml', h6⟩
      · have h7 := hC.far_le i m
        unfold rad at h3 h6
        linarith
      · have h8 : C.lev m' = 0 := Nat.le_zero.1 hml'
        have h7 := hsafe m' hm' h8
        have h9 := hC.tow_le m' m
        rw [dist_comm m' m] at h9
        rw [h8] at h6
        unfold rad at h3 h6
        unfold close at h7
        linarith

/-- The sets of failed cells that a failure leaves behind: chains of `n + 1` marks from the
neighbourhood of `A`, with the cells of one level apart from each other. -/
def family (C : Cells δ) (T n : ℕ) : Finset (Finset δ) :=
  (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).biUnion (C.chains T n)

/-- Cells at which the first input can be used one after the other. -/
def Apart (C : Cells δ) (U : Finset δ) : Prop :=
  (∀ a ∈ U, C.Free a) ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → C.lev a = C.lev b →
    2 * C.wide (C.lev a) + 2 * C.ell (C.lev a) < dist a b

theorem sum_family_le {K N J : ℕ} (hK : ∀ m, (C.kids m).card ≤ K)
    (hN : ∀ x, (C.mates x).card ≤ N)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    {t : ℝ≥0∞} (ht : 4 * K * N * t ≤ 1) (T n : ℕ) :
    ∑ U ∈ C.family T n, t ^ U.card ≤ J * (2 * t * (N * (2 * t)) ^ n) := by
  calc ∑ U ∈ C.family T n, t ^ U.card
      ≤ ∑ m ∈ Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close,
          ∑ U ∈ C.chains T n m, t ^ U.card := sum_biUnion_le _ _ _
    _ ≤ ∑ _m ∈ Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close,
          2 * t * (N * (2 * t)) ^ n :=
        Finset.sum_le_sum fun m _ ↦ sum_chains_le hK hN ht T n m
    _ ≤ J * (2 * t * (N * (2 * t)) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (Nat.cast_le.2 hJ) le_rfl

end Stop

end Cells

end

end Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
