/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
import Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D

/-!
# The exchange across a clean layer, through all levels

Namespace `Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D`.

## What it binds

The cells of many levels of root 2948, each with a probability space, and two laws on them. Each
law has a density that is a product of factors; a factor may read cells of any levels, within the
range `r` in units of the spacing of the finest of them (`Pair`). The factors of the two laws
differ only next to a set `B`. The clean set of a cell is read off the cell and the cells of the
coarser levels. For the levels of a lattice gauge field between two fields the factors are those
of the kernels of the block steps, with their normalizers, and of the finest weight, and the two
laws belong to two fields on top that agree away from `B`; a kernel with frames reads three kinds
of cells, the coarse link, the frames and the fine links.

## What it asks, in one ball at a time

1. `RoughRare`: ROUGH PLACES ARE RARE AT EVERY OUTSIDE. All cells but those of the level of `c` and
   of the finer levels in the surroundings of `c` are held with ANY values; the cells of all
   coarser levels next to `c` are clean. Then the ball of `c` is not clean with a chance of at
   most `q`.
2. `Forgets`: THE FAR FIELD IS FORGOTTEN IN ONE BALL. Two fields agree and are clean at the cells of
   all coarser levels next to `c` and at some cells of the ball of `c`; the others are held with
   any values. Then the means of a function of the value at `c`, on the fields that are clean on
   the ball, differ by at most `p`.

Both are asked away from `B` and, on the coarsest level, away from `A`.

## What it proves

`exchange`, `exchange_both`: if `p` and `q` are at most `θ ^ 3`, `16 K N θ ≤ 1`, and `n + 1` steps
of the length `reach 0` do not lead from `A` to `B`, the means of every measurable function of the
cells next to `A` with values in `[0, 1]` differ in the two laws by at most

  `J * (8 θ) * (8 N θ) ^ n`,

where `J` counts the cells of the coarsest level next to `A`, `N` the cells of one level within one
step of a cell, and `K` the cells of the next level within one spacing. The number of levels, the
number of cells and the volume are not in the bound.

## The use

Two coarse fields that agree on a layer give two laws of all finer fields; the module bounds how
much the finer fields on one side of the layer know of the other side. The two inputs are
statements on one ball.

## The proof

The rule for the next cell (`next`) takes a cell of a shell of the coarsest level that still has
one. What stays true along the draws (`Inv`) gives, at that cell, that the cells of all coarser
levels next to it are seen, equal and clean and that nothing is known of the finer cells there, so
the second input applies (`near_next`, `plan_next`). Where the draws stop without a mark next to
`A`, all shells are seen and the two sides are independent (`Pair.stop_eq`, with the separation of
root 2948 and the rule of root 2949). Where a mark is next to `A`, a chain of `n + 1` marks has
failed; the rough balls among the failed cells are paid by the first input (`rough_family`) and
the others by `p` each (root 2947), and the sum over the chains is that of root 2948.

## The row

Root 2912 lowers the chance of a rough event in one block step. Here two laws are compared through
all levels, with the two inputs at every outside.

## The constants at the values the hypotheses force

`16 K N θ ≤ 1` with `K` and `N` powers of the ratio `b` and of the numbers `s`, `S`, `r`: for a
ratio and radii that grow like a power of the logarithm of the coupling, `θ` has to fall faster
than each such power. The bound is below one as soon as `8 J θ < 1`.

## The controls

`θ = 0` (nothing is rough, and one ball forgets all): the two means are equal. The forged claim
leaves out the layer between `A` and `B`: a function of a cell that a changed factor reads has two
different means.

## The field it works towards

The law of a level of the tower of block steps as an effective weight: the class of a level is
passed from the finer levels to the coarser one if the effect of a coarse field far away on the
finer levels is forgotten at a rate that is free of the number of levels.

## The names it supplies

`IsNext`; `next`; `isNext_of_eq`; `not_isNext`; `stop_cases`; `Inv`; `IsNext.low_seen`;
`IsNext.ball_seen`; `IsNext.nothing_finer`; `IsNext.above_ball`; `IsNext.free`; `Inv.stays`;
`Inv.same`; `Inv.fail`; `mul_le_of_div_le`; `mem_of_mass_ne_zero`; `ballMean_le_one`;
`ballMean_ne_top`; `RoughRare`; `Forgets`; `near_next`; `plan_next`; `Pair`; `Pair.symm`;
`Pair.stop_eq`; `not_mem_zone`; `rough_family`; `exchange`; `exchange_both`.

## The domain of the statements

Every finite set of cells that satisfies `Sits`, every number `T` of levels, all measurable spaces
and probability measures on the cells, all factors that satisfy `Pair`.
-/

set_option autoImplicit false

namespace Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells

noncomputable section

/-! ## 1. The cell that is drawn next -/

section Draws

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ]

/-- The cell that is drawn next: it is not seen, it lies in the shell of its level, and no
coarser level has such a cell. No mark of the coarsest level is close to `A`. -/
structure IsNext (C : Cells δ) (k : Known δ) (c : δ) : Prop where
  fresh : c ∉ k.seen
  shell : C.Shell (C.marks k.failed) c
  least : ∀ y, y ∉ k.seen → C.Shell (C.marks k.failed) y → C.lev c ≤ C.lev y
  safe : ∀ m ∈ C.marks k.failed, C.lev m = 0 → C.close < C.tow m

open scoped Classical in
/-- The rule for the next cell. -/
def next (C : Cells δ) (k : Known δ) : Option δ :=
  if h : ∃ c, IsNext C k c then some h.choose else none

variable {C : Cells δ} {k : Known δ} {c : δ}

theorem isNext_of_eq (h : next C k = some c) : IsNext C k c := by
  unfold next at h
  split at h
  · rename_i h1
    injection h with h2
    rw [← h2]
    exact h1.choose_spec
  · cases h

theorem not_isNext (h : next C k = none) (c : δ) : ¬ IsNext C k c := by
  intro hc
  unfold next at h
  split at h
  · cases h
  · rename_i h1
    exact h1 ⟨c, hc⟩

/-- Where the draws stop, a mark is close to `A`, or all cells of all shells are seen. -/
theorem stop_cases (h : next C k = none) :
    (∃ m ∈ C.marks k.failed, C.lev m = 0 ∧ C.tow m ≤ C.close) ∨
      ((∀ m ∈ C.marks k.failed, C.lev m = 0 → C.close < C.tow m) ∧
        ∀ y, C.Shell (C.marks k.failed) y → y ∈ k.seen) := by
  classical
  by_cases h1 : ∃ m ∈ C.marks k.failed, C.lev m = 0 ∧ C.tow m ≤ C.close
  · exact Or.inl h1
  · have h2 : ∀ m ∈ C.marks k.failed, C.lev m = 0 → C.close < C.tow m := by
      intro m hm h0
      by_contra h3
      exact h1 ⟨m, hm, h0, not_lt.1 h3⟩
    refine Or.inr ⟨h2, fun y hy ↦ ?_⟩
    by_contra h3
    obtain ⟨c, hc, hmin⟩ := (Finset.univ.filter fun y ↦
      y ∉ k.seen ∧ C.Shell (C.marks k.failed) y).exists_min_image C.lev
        ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, hy⟩⟩
    obtain ⟨-, hc1, hc2⟩ := Finset.mem_filter.1 hc
    exact not_isNext h c ⟨hc1, hc2, fun z hz1 hz2 ↦
      hmin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz1, hz2⟩), h2⟩

variable {X : δ → Type*} {cl : δ → Set (∀ i, X i)} {T : ℕ} {x x' : ∀ i, X i}

/-- WHAT STAYS TRUE ALONG THE DRAWS. The cells that a seen cell reads are seen. A seen cell is
equal and clean in both fields, or it lies in the ball of a failed cell. The balls of the failed
cells are seen, and the cells of all coarser levels next to them are seen and clean. Next to a
seen or noted cell, a cell of a coarser level is seen or deep inside the marks. -/
structure Inv (C : Cells δ) (cl : δ → Set (∀ i, X i)) (k : Known δ) (x x' : ∀ i, X i) :
    Prop where
  drawn : C.Drawn k.failed
  reads : ∀ j ∈ k.seen, C.reads j ⊆ k.seen
  clean : ∀ j ∈ k.seen, (x j = x' j ∧ x ∈ cl j ∧ x' ∈ cl j) ∨
    ∃ m ∈ k.failed, C.lev m = C.lev j ∧ dist j m ≤ C.s * C.ell (C.lev j)
  low : ∀ a ∈ k.failed, C.ball a ⊆ k.seen ∧ C.low a ⊆ k.seen ∧ x ∈ allClean cl (C.low a) ∧
    x' ∈ allClean cl (C.low a)
  above : ∀ y, (y ∈ k.seen ∨ y ∈ k.noted) → ∀ b, C.lev b < C.lev y →
    dist b y ≤ C.wide (C.lev b) → b ∈ k.seen ∨ C.Inside (C.marks k.failed) b

/-- The cells of all coarser levels next to the next cell are seen, equal and clean. -/
theorem IsNext.low_seen (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hN : IsNext C k c)
    (hI : Inv C cl k x x') {y : δ} (hy : y ∈ C.low c) :
    y ∈ k.seen ∧ x y = x' y ∧ x ∈ cl y ∧ x' ∈ cl y := by
  obtain ⟨hl, hd⟩ := mem_low.1 hy
  obtain ⟨hS, hLM⟩ := hI.drawn.sound hC hT
  have hsh := hS.low_shell hC hN.shell hl hd
  have hs : y ∈ k.seen := by
    by_contra h1
    have h2 := hN.least y h1 hsh
    omega
  refine ⟨hs, ?_⟩
  rcases hI.clean y hs with h1 | ⟨m, hm, hml, hmd⟩
  · exact h1
  · obtain ⟨b1, b2, b3, -⟩ := hC.facts (C.lev y)
    exact absurd (inside_of_close hC (hLM m hm) hml (by linarith)) hsh.2

/-- The seen cells of the ball of the next cell are equal and clean. -/
theorem IsNext.ball_seen (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hN : IsNext C k c)
    (hI : Inv C cl k x x') {y : δ} (hy : y ∈ C.ball c) (hs : y ∈ k.seen) :
    x y = x' y ∧ x ∈ cl y ∧ x' ∈ cl y := by
  obtain ⟨hl, hd⟩ := mem_ball.1 hy
  obtain ⟨-, hLM⟩ := hI.drawn.sound hC hT
  rcases hI.clean y hs with h1 | ⟨m, hm, hml, hmd⟩
  · exact h1
  · rw [hl] at hml hmd
    have h2 := dist_triangle c y m
    rw [dist_comm c y] at h2
    exact absurd (inside_of_close hC (hLM m hm) hml (by linarith)) hN.shell.2

/-- NOTHING IS KNOWN OF THE FINER CELLS next to the next cell. -/
theorem IsNext.nothing_finer (hN : IsNext C k c) (hI : Inv C cl k x x') {y : δ}
    (hy : y ∈ k.seen ∨ y ∈ k.noted) (hl : C.lev c < C.lev y) :
    C.wide (C.lev c) < dist y c := by
  by_contra h1
  rw [not_lt, dist_comm] at h1
  rcases hI.above y hy c hl h1 with h2 | h2
  · exact hN.fresh h2
  · exact hN.shell.2 h2

/-- Next to a cell of the ball of the next cell, a cell of a coarser level is seen or deep
inside. -/
theorem IsNext.above_ball (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hN : IsNext C k c)
    (hI : Inv C cl k x x') {y b : δ} (hy : y ∈ C.ball c) (hl : C.lev b < C.lev y)
    (hd : dist b y ≤ C.wide (C.lev b)) : b ∈ k.seen ∨ C.Inside (C.marks k.failed) b := by
  obtain ⟨hyl, hyd⟩ := mem_ball.1 hy
  obtain ⟨hS, -⟩ := hI.drawn.sound hC hT
  have h1 := hS.fine hC hN.shell.1 hyd (i := C.lev b) (by omega)
  have h2 : C.Near (C.marks k.failed) (C.lev b) (8 * C.wide (C.lev b)) b :=
    Near.move hC h1 (by linarith)
  by_cases h3 : C.Inside (C.marks k.failed) b
  · exact Or.inr h3
  · left
    by_contra h4
    have h5 := hN.least b h4 ⟨h2, h3⟩
    omega

omit [Fintype δ] in
/-- The next cell is a cell at which the inputs are asked. -/
theorem IsNext.free (hC : C.Sits) (hN : IsNext C k c)
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) : C.Free c := by
  obtain ⟨b1, b2, -⟩ := hC.facts 0
  have h1 := (off_of_not_inside hC hN.shell.2).1
  have h2 : C.lev c = 0 → C.wide 0 < C.tow c := by
    intro h0
    by_contra h3
    rw [not_lt] at h3
    rcases hN.shell.1 with h4 | ⟨m, hm, hml, h4⟩
    · have h5 := hAB c (by unfold close; linarith)
      rw [h0] at h4
      unfold reach at h5
      unfold rad at h4
      linarith
    · have hm0 : C.lev m = 0 := by omega
      have h5 := hN.safe m hm hm0
      have h6 := hC.tow_le m c
      rw [hm0, h0] at h4
      rw [dist_comm] at h6
      unfold close at h5
      unfold rad at h4
      linarith
  exact ⟨by linarith, h2⟩

end Draws

/-! ## 2. The invariant is kept by the draws -/

section Keep

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  {C : Cells δ} {cl : δ → Set (∀ i, X i)} {k : Known δ} {c : δ} {T : ℕ} {x x' : ∀ i, X i}

/-- A clean cell stays clean when the seen cells keep their values. -/
theorem Inv.stays (hI : Inv C cl k x x') (hcl : ∀ j, ReadOff (C.reads j) (cl j))
    {y y' : ∀ i, X i} {j : δ} (hj : j ∈ k.seen) (h : ∀ i ∈ k.seen, y i = x i)
    (h' : ∀ i ∈ k.seen, y' i = x' i) (hx : x j = x' j ∧ x ∈ cl j ∧ x' ∈ cl j) :
    y j = y' j ∧ y ∈ cl j ∧ y' ∈ cl j := by
  refine ⟨by rw [h j hj, h' j hj, hx.1], ?_, ?_⟩
  · exact hcl j x y (fun i hi ↦ (h i (hI.reads j hj hi)).symm) hx.2.1
  · exact hcl j x' y' (fun i hi ↦ (h' i (hI.reads j hj hi)).symm) hx.2.2

theorem Inv.same (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hcl : ∀ j, ReadOff (C.reads j) (cl j))
    (hN : IsNext C k c) (hI : Inv C cl k x x') {u : X c} (hu : update x c u ∈ cl c)
    (hu' : update x' c u ∈ cl c) :
    Inv C cl (k.same (C.ball c) c) (update x c u) (update x' c u) := by
  have hup : ∀ (z : ∀ i, X i), ∀ i ∈ k.seen, update z c u i = z i := by
    intro z i hi
    refine update_of_ne (fun h ↦ hN.fresh ?_) _ _
    rw [← h]
    exact hi
  have hsub : k.seen ⊆ insert c k.seen := Finset.subset_insert _ _
  refine ⟨hI.drawn, fun j hj ↦ ?_, fun j hj ↦ ?_, fun a ha ↦ ?_, fun y hy b hl hd ↦ ?_⟩
  · have hj' : j ∈ insert c k.seen := hj
    rcases Finset.mem_insert.1 hj' with h1 | h1
    · intro z hz
      rw [h1] at hz
      rcases reads_ball hC (self_mem_ball hC c) hz with h2 | h2
      · rw [h2]
        exact Finset.mem_insert_self _ _
      · exact hsub (hN.low_seen hC hT hI h2).1
    · exact (hI.reads j h1).trans hsub
  · have hj' : j ∈ insert c k.seen := hj
    rcases Finset.mem_insert.1 hj' with h1 | h1
    · left
      rw [h1]
      exact ⟨by simp, hu, hu'⟩
    · rcases hI.clean j h1 with h2 | h2
      · exact Or.inl (hI.stays hcl h1 (hup x) (hup x') h2)
      · exact Or.inr h2
  · obtain ⟨h1, h2, h3, h4⟩ := hI.low a ha
    refine ⟨h1.trans hsub, h2.trans hsub, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · exact hcl j x _ (fun i hi ↦ (hup x i (hI.reads j (h2 hj) hi)).symm) (h3 j hj)
    · exact hcl j x' _ (fun i hi ↦ (hup x' i (hI.reads j (h2 hj) hi)).symm) (h4 j hj)
  · have h1 : (y ∈ k.seen ∨ y ∈ k.noted) ∨ y ∈ C.ball c := by
      have hy' : y ∈ insert c k.seen ∨ y ∈ k.noted ∪ C.ball c := hy
      rcases hy' with h2 | h2
      · rcases Finset.mem_insert.1 h2 with h3 | h3
        · rw [h3]
          exact Or.inr (self_mem_ball hC c)
        · exact Or.inl (Or.inl h3)
      · rcases Finset.mem_union.1 h2 with h3 | h3
        · exact Or.inl (Or.inr h3)
        · exact Or.inr h3
    have h2 : b ∈ k.seen ∨ C.Inside (C.marks k.failed) b := by
      rcases h1 with h1 | h1
      · exact hI.above y h1 b hl hd
      · exact hN.above_ball hC hT hI h1 hl hd
    exact h2.imp (fun h ↦ hsub h) id

theorem Inv.fail (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hcl : ∀ j, ReadOff (C.reads j) (cl j))
    (hN : IsNext C k c) (htow : C.lev c = 0 → C.wide 0 < C.tow c) (hI : Inv C cl k x x')
    {y y' : ∀ i, X i} (hy : ∀ i ∈ k.seen, y i = x i) (hy' : ∀ i ∈ k.seen, y' i = x' i) :
    Inv C cl (k.fail (C.ball c) c) y y' := by
  have hD : C.Drawn (c :: k.failed) := Drawn.cons hI.drawn hN.shell htow
  have hsub : k.seen ⊆ k.seen ∪ C.ball c := Finset.subset_union_left
  refine ⟨hD, fun j hj ↦ ?_, fun j hj ↦ ?_, fun a ha ↦ ?_, fun z hz b hl hd ↦ ?_⟩
  · have hj' : j ∈ k.seen ∪ C.ball c := hj
    rcases Finset.mem_union.1 hj' with h1 | h1
    · exact (hI.reads j h1).trans hsub
    · intro z hz
      rcases reads_ball hC h1 hz with h2 | h2
      · rw [h2]
        exact Finset.mem_union_right _ h1
      · exact hsub (hN.low_seen hC hT hI h2).1
  · have hj' : j ∈ k.seen ∪ C.ball c := hj
    rcases Finset.mem_union.1 hj' with h1 | h1
    · rcases hI.clean j h1 with h2 | ⟨m, hm, h2⟩
      · exact Or.inl (hI.stays hcl h1 hy hy' h2)
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, h2⟩
    · obtain ⟨h2, h3⟩ := mem_ball.1 h1
      refine Or.inr ⟨c, List.mem_cons_self, h2.symm, ?_⟩
      rw [h2]
      exact h3
  · have ha' : a ∈ c :: k.failed := ha
    rcases List.mem_cons.1 ha' with h1 | h1
    · rw [h1]
      refine ⟨Finset.subset_union_right, fun j hj ↦ hsub (hN.low_seen hC hT hI hj).1,
        fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · obtain ⟨h2, h3⟩ := hN.low_seen hC hT hI hj
        exact (hI.stays hcl h2 hy hy' h3).2.1
      · obtain ⟨h2, h3⟩ := hN.low_seen hC hT hI hj
        exact (hI.stays hcl h2 hy hy' h3).2.2
    · obtain ⟨h2, h3, h4, h5⟩ := hI.low a h1
      refine ⟨h2.trans hsub, h3.trans hsub, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · exact hcl j x _ (fun i hi ↦ (hy i (hI.reads j (h3 hj) hi)).symm) (h4 j hj)
      · exact hcl j x' _ (fun i hi ↦ (hy' i (hI.reads j (h3 hj) hi)).symm) (h5 j hj)
  · have h1 : (z ∈ k.seen ∨ z ∈ k.noted) ∨ z ∈ C.ball c := by
      have hz' : z ∈ k.seen ∪ C.ball c ∨ z ∈ k.noted := hz
      rcases hz' with h2 | h2
      · rcases Finset.mem_union.1 h2 with h3 | h3
        · exact Or.inl (Or.inl h3)
        · exact Or.inr h3
      · exact Or.inl (Or.inr h2)
    have h2 : b ∈ k.seen ∨ C.Inside (C.marks k.failed) b := by
      rcases h1 with h1 | h1
      · exact hI.above z h1 b hl hd
      · exact hN.above_ball hC hT hI h1 hl hd
    exact h2.imp (fun h ↦ hsub h) fun h ↦ h.mono (marks_subset hC hT hD)

end Keep

/-! ## 3. The two inputs on one ball, and the plan of the draws -/

theorem mul_le_of_div_le {a a' m m' p : ℝ≥0∞} (ha : a ≤ m) (hm : m ≠ ∞) (hm' : m' ≠ ∞)
    (h : m ≠ 0 → m' ≠ 0 → a / m ≤ a' / m' + p) : a * m' ≤ a' * m + p * (m * m') := by
  by_cases h0 : m = 0
  · have h1 : a = 0 := by simpa [h0] using ha
    simp [h1]
  by_cases h0' : m' = 0
  · simp [h0']
  calc a * m' = a / m * m * m' := by rw [ENNReal.div_mul_cancel h0 hm]
    _ ≤ (a' / m' + p) * m * m' := mul_le_mul' (mul_le_mul' (h h0 h0') le_rfl) le_rfl
    _ = a' / m' * m' * m + p * (m * m') := by ring
    _ = a' * m + p * (m * m') := by rw [ENNReal.div_mul_cancel h0' hm']

section Positive

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) {cl : δ → Set (∀ i, X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- A cell that is noted as clean is clean, if its clean set is read off the seen cells. -/
theorem mem_of_mass_ne_zero {w : (∀ i, X i) → ℝ≥0∞} {R Y : Finset δ} {c : δ} (hc : c ∈ Y)
    (hr : ReadOff R (cl c)) {x : ∀ i, X i} (h : mass μ cl w R Y x ≠ 0) : x ∈ cl c := by
  have hB : ReadOff R (allClean cl {c}) := by
    intro y z hyz hy j hj
    have h1 : j = c := Finset.mem_singleton.1 hj
    have h2 : y ∈ cl c := hy c (Finset.mem_singleton_self c)
    rw [h1]
    exact hr y z hyz h2
  have h1 := mass_clean μ hB w Y x
  have h2 : Y ∪ {c} = Y := Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hc)
  rw [h2] at h1
  by_contra h3
  refine h ?_
  have h5 : x ∉ allClean cl {c} := fun h4 ↦ h3 (h4 c (Finset.mem_singleton_self c))
  rw [h1, flag_of_notMem h5, zero_mul]

omit [Fintype δ] [∀ i, IsProbabilityMeasure (μ i)] in
theorem ballMean_le_one (U B : Finset δ) (c : δ) (v : (∀ i, X i) → ℝ≥0∞) {φ : X c → ℝ≥0∞}
    (hφ : ∀ u, φ u ≤ 1) (x : ∀ i, X i) :
    ballMean μ cl U B c v φ x ≤ ballMean μ cl U B c v (fun _ ↦ 1) x :=
  lmarginal_mono_on μ fun y _ ↦ mul_le_mul' le_rfl (mul_le_mul' (hφ (y c)) le_rfl)

omit [Fintype δ] in
theorem ballMean_ne_top (U B : Finset δ) (c : δ) {v : (∀ i, X i) → ℝ≥0∞} (hv : Weight v)
    (x : ∀ i, X i) : ballMean μ cl U B c v (fun _ ↦ 1) x ≠ ∞ := by
  obtain ⟨D, hD, h⟩ := hv.bounded
  refine ne_top_of_le_ne_top hD ?_
  have h1 : ballMean μ cl U B c v (fun _ ↦ 1) x ≤ (∫⋯∫⁻_U, (fun _ ↦ D) ∂μ) x :=
    lmarginal_mono_on μ fun y _ ↦ by
      calc flag (allClean cl B) y * (1 * v y) ≤ 1 * (1 * v y) :=
            mul_le_mul' (flag_le_one _ y) le_rfl
        _ = v y := by rw [one_mul, one_mul]
        _ ≤ D := h y
  exact h1.trans_eq (lmarginal_const_prob μ U D x)

end Positive

section Inputs

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- THE FIRST INPUT: ROUGH PLACES ARE RARE AT EVERY OUTSIDE. All cells are held, with any
values, but those of the level of `c` and of the finer levels in its surroundings; the cells of
all coarser levels next to `c` are clean. Then some cell of the ball of `c` is not clean with a
chance of at most `q`. -/
def RoughRare (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w : (∀ i, X i) → ℝ≥0∞) (q : ℝ≥0∞) : Prop :=
  ∀ c, C.Free c → ∀ x ∈ allClean cl (C.low c),
    (∫⋯∫⁻_(C.zone c), (allClean cl (C.ball c))ᶜ.indicator w ∂μ) x ≤
      q * (∫⋯∫⁻_(C.zone c), w ∂μ) x

/-- THE SECOND INPUT: THE FAR FIELD IS FORGOTTEN IN ONE BALL. Two fields agree and are clean at
the cells of all coarser levels next to `c` and at a set `Q` of cells of the ball of `c`; the other
cells are held with any values, but for the rest of the ball and the finer cells in the
surroundings. Then the means of a function of the value at `c`, with values in `[0, 1]`, on the
fields that are clean on the ball, differ by at most `p`. -/
def Forgets (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w w' : (∀ i, X i) → ℝ≥0∞) (p : ℝ≥0∞) : Prop :=
  ∀ c, C.Free c → ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x x' : ∀ i, X i,
    (∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i) →
      ∀ φ : X c → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
        ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w (fun _ ↦ 1) x ≠ 0 →
        ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' (fun _ ↦ 1) x' ≠ 0 →
          ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w φ x /
              ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w (fun _ ↦ 1) x ≤
            ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' φ x' /
              ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' (fun _ ↦ 1) x' + p

variable {C : Cells δ} {T : ℕ} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {cl : δ → Set (∀ i, X i)} {w w' : (∀ i, X i) → ℝ≥0∞} {p : ℝ≥0∞}

/-- The rule `near` of the plan from the second input. -/
theorem near_next (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) (hw' : Weight w')
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) (h2 : Forgets C μ cl w w' p)
    (h2' : Forgets C μ cl w' w p) {k : Known δ} {x x' : ∀ i, X i} {c : δ}
    (hI : Inv C cl k x x') (hN : IsNext C k c) (hL : Live μ cl w w' k x x') :
    min (mass μ cl w k.seen (k.noted ∪ C.ball c) x / mass μ cl w k.seen k.noted x)
      (mass μ cl w' k.seen (k.noted ∪ C.ball c) x' / mass μ cl w' k.seen k.noted x') ≤
        (∫⁻ u, common μ cl w w' k.seen k.noted (C.ball c) c x x' u ∂μ c) + p := by
  have hF := hN.free hC hAB
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.ball c ∩ k.seen := ⟨_, rfl⟩
  have hQm : ∀ i, i ∈ Q ↔ i ∈ C.ball c ∧ i ∈ k.seen := fun i ↦ by rw [hQ, Finset.mem_inter]
  have hU : C.ball c \ Q ∪ C.fine c ⊆ k.seenᶜ := by
    intro y hy
    rw [Finset.mem_compl]
    intro hs
    rcases Finset.mem_union.1 hy with h1 | h1
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
      exact h4 ((hQm y).2 ⟨h3, hs⟩)
    · obtain ⟨h3, h4⟩ := mem_fine.1 h1
      have h5 := hN.nothing_finer hI (Or.inl hs) h3
      linarith
  refine near_of_ball μ hcl hw hw' hN.fresh hU (fun y z hyz hy j hj ↦ hread j y z
    (fun i hi ↦ hyz i ?_) (hy j hj)) hL.1 hL.2 fun z z' hz hz' φ hφ hφ1 ↦ ?_
  · rw [Finset.mem_compl]
    intro hiU
    obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
    rcases mem_reads.1 hi with h1 | ⟨h1, h3⟩
    · rw [h1] at hiU
      rcases Finset.mem_union.1 hiU with h4 | h4
      · exact hj2 (Finset.mem_sdiff.1 h4).1
      · obtain ⟨h5, h6⟩ := mem_fine.1 h4
        have h7 := hN.nothing_finer hI (Or.inr hj1) h5
        linarith
    · have h4 : C.lev c ≤ C.lev i ∧ dist i c ≤ C.S * C.ell (C.lev c) := by
        rcases Finset.mem_union.1 hiU with h5 | h5
        · obtain ⟨h6, h7⟩ := mem_ball.1 (Finset.mem_sdiff.1 h5).1
          refine ⟨h6.ge, h7.trans ?_⟩
          exact mul_le_mul_of_nonneg_right hC.s_le b1.le
        · obtain ⟨h6, h7⟩ := mem_fine.1 h5
          exact ⟨h6.le, h7⟩
      have h5 : C.lev c < C.lev j := by omega
      have h6 := hN.nothing_finer hI (Or.inr hj1) h5
      obtain ⟨-, -, h7⟩ := hC.anti h5.le
      have h8 := dist_triangle j i c
      rw [dist_comm j i] at h8
      linarith
  · have h3 : ∀ i ∈ Q ∪ C.low c, z i = z' i ∧ z ∈ cl i ∧ z' ∈ cl i := by
      intro i hi
      have h4 : i ∈ k.seen ∧ x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i := by
        rcases Finset.mem_union.1 hi with h5 | h5
        · obtain ⟨h6, h7⟩ := (hQm i).1 h5
          exact ⟨h7, hN.ball_seen hC hT hI h6 h7⟩
        · exact hN.low_seen hC hT hI h5
      exact hI.stays hread h4.1 hz hz' h4.2
    have hQb : Q ⊆ C.ball c := fun i hi ↦ ((hQm i).1 hi).1
    have hcQ : c ∉ Q := fun h ↦ hN.fresh ((hQm c).1 h).2
    constructor
    · exact mul_le_of_div_le (ballMean_le_one μ _ _ c w hφ1 z) (ballMean_ne_top μ _ _ c hw z)
        (ballMean_ne_top μ _ _ c hw' z') (h2 c hF Q hQb hcQ z z' h3 φ hφ hφ1)
    · exact mul_le_of_div_le (ballMean_le_one μ _ _ c w' hφ1 z') (ballMean_ne_top μ _ _ c hw' z')
        (ballMean_ne_top μ _ _ c hw z) (h2' c hF Q hQb hcQ z' z
          (fun i hi ↦ ⟨(h3 i hi).1.symm, (h3 i hi).2.2, (h3 i hi).2.1⟩) φ hφ hφ1)

/-- THE PLAN OF THE DRAWS from the second input. -/
theorem plan_next (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) (hw' : Weight w')
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) (h2 : Forgets C μ cl w w' p)
    (h2' : Forgets C μ cl w' w p) :
    Plan μ cl w w' C.ball (next C) (Inv C cl) p := by
  refine ⟨fun k x x' c hI hk ↦ ?_, fun k x x' c hI hk u hL ↦ ?_,
    fun k x x' c hI hk y y' hy hy' _ ↦ ?_, fun k x x' hI a ha ↦ ?_, fun k x x' c hI hk hL ↦
      near_next hC hT hcl hread hw hw' hAB h2 h2' hI (isNext_of_eq hk) hL⟩
  · have hN := isNext_of_eq hk
    refine ⟨self_mem_ball hC c, hN.fresh, fun y z hyz hy j hj ↦
      hread j y z (fun i hi ↦ hyz i ?_) (hy j hj)⟩
    rcases reads_ball hC hj hi with h1 | h1
    · rw [h1]
      exact Finset.mem_union_right _ hj
    · exact Finset.mem_union_left _ (hN.low_seen hC hT hI h1).1
  · have hN := isNext_of_eq hk
    have hr : ReadOff (insert c k.seen) (cl c) := by
      intro y z hyz hy
      refine hread c y z (fun i hi ↦ hyz i ?_) hy
      rcases reads_ball hC (self_mem_ball hC c) hi with h1 | h1
      · rw [h1]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hN.low_seen hC hT hI h1).1
    have hcY : c ∈ k.noted ∪ C.ball c := Finset.mem_union_right _ (self_mem_ball hC c)
    exact hI.same hC hT hread hN (mem_of_mass_ne_zero μ hcY hr hL.1)
      (mem_of_mass_ne_zero μ hcY hr hL.2)
  · have hN := isNext_of_eq hk
    exact hI.fail hC hT hread hN (hN.free hC hAB).2
      (fun i hi ↦ hy i fun h ↦ (Finset.mem_sdiff.1 h).2 hi)
      (fun i hi ↦ hy' i fun h ↦ (Finset.mem_sdiff.1 h).2 hi)
  · obtain ⟨h1, -⟩ := hI.low a ha
    exact ⟨h1 (self_mem_ball hC a), fun y z hyz hy j hj ↦
      hread j y z (fun i hi ↦ hyz i (hI.reads j (h1 hj) hi)) (hy j hj)⟩

end Inputs

/-! ## 4. The exchange across a clean layer, through all levels -/

section Exchange

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- THE TWO LAWS. Both have a density that is a product of factors over the same places. The
factor at the place `a` reads the cells `rd a`, which are linked to each other; they may have any
levels. The factors of the two laws differ only next to `B`. The clean set of a cell is read off
the cell and the cells of the coarser levels. -/
structure Pair (C : Cells δ) (cl : δ → Set (∀ i, X i)) {A : Type*} [Fintype A]
    (φ φ' : A → (∀ i, X i) → ℝ≥0∞) (rd : A → Finset δ) : Prop where
  clean_meas : ∀ j, MeasurableSet (cl j)
  clean_read : ∀ j, ReadOff (C.reads j) (cl j)
  meas : ∀ a, Measurable (φ a)
  meas' : ∀ a, Measurable (φ' a)
  read : ∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → φ a y = φ a z
  read' : ∀ a, ∀ y z : ∀ i, X i, (∀ i ∈ rd a, y i = z i) → φ' a y = φ' a z
  link : ∀ a, ∀ i ∈ rd a, ∀ j ∈ rd a, C.Link i j
  near : ∀ a, φ a ≠ φ' a → ∀ i ∈ rd a, C.far i ≤ C.wide 0
  weight : Weight fun y ↦ ∏ a, φ a y
  weight' : Weight fun y ↦ ∏ a, φ' a y

variable {C : Cells δ} {T : ℕ} {μ : ∀ i, Measure (X i)} {cl : δ → Set (∀ i, X i)} {A : Type*}
  [Fintype A] {φ φ' : A → (∀ i, X i) → ℝ≥0∞} {rd : A → Finset δ}

omit [DecidableEq δ] in
theorem Pair.symm (h : Pair C cl φ φ' rd) : Pair C cl φ' φ rd :=
  ⟨h.clean_meas, h.clean_read, h.meas', h.meas, h.read', h.read, h.link,
    fun a ha ↦ h.near a (Ne.symm ha), h.weight', h.weight⟩

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- WHERE THE DRAWS STOP WITHOUT A FAILURE, the two conditional means agree: the cells outside
all shells see only cells that are equal in both fields. -/
theorem Pair.stop_eq (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd)
    {k : Known δ} {x x' : ∀ i, X i} (hI : Inv C cl k x x')
    (hL : Live μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) k x x')
    (hsafe : ∀ m ∈ C.marks k.failed, C.lev m = 0 → C.close < C.tow m)
    (hall : ∀ y, C.Shell (C.marks k.failed) y → y ∈ k.seen)
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) {f : (∀ i, X i) → ℝ≥0∞}
    (hf : Measurable f) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0) :
    given μ cl (fun y ↦ f y * ∏ a, φ a y) (fun y ↦ ∏ a, φ a y) k x =
      given μ cl (fun y ↦ f y * ∏ a, φ' a y) (fun y ↦ ∏ a, φ' a y) k x' := by
  classical
  obtain ⟨hS, hLM⟩ := hI.drawn.sound hC hT
  obtain ⟨s, hs⟩ : ∃ s : Finset δ,
    s = k.seenᶜ.filter fun y ↦ ¬ C.Inside (C.marks k.failed) y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset δ,
    t = k.seenᶜ.filter fun y ↦ C.Inside (C.marks k.failed) y := ⟨_, rfl⟩
  have hsm : ∀ y, y ∈ s ↔ y ∉ k.seen ∧ ¬ C.Inside (C.marks k.failed) y := fun y ↦ by
    rw [hs, Finset.mem_filter, Finset.mem_compl]
  have htm : ∀ y, y ∈ t ↔ y ∉ k.seen ∧ C.Inside (C.marks k.failed) y := fun y ↦ by
    rw [ht, Finset.mem_filter, Finset.mem_compl]
  have hout : ∀ y ∈ s, ¬ C.Near (C.marks k.failed) (C.lev y) (8 * C.wide (C.lev y)) y := by
    intro y hy
    obtain ⟨h1, h2⟩ := (hsm y).1 hy
    rcases inside_or_shell (C := C) (C.marks k.failed) y with h3 | h3 | h3
    · exact absurd h3 h2
    · exact absurd (hall y h3) h1
    · exact h3
  have hkey : ∀ i, ¬ C.Inside (C.marks k.failed) i →
      i ∉ t ∧ (i ∈ k.seen → x i = x' i) := by
    intro i hi
    refine ⟨fun h ↦ hi ((htm i).1 h).2, fun h ↦ ?_⟩
    rcases hI.clean i h with h1 | ⟨m, hm, hml, hmd⟩
    · exact h1.1
    · obtain ⟨b1, b2, b3, -⟩ := hC.facts (C.lev i)
      exact absurd (inside_of_close hC (hLM m hm) hml (by linarith)) hi
  refine given_eq_of_split (rd := rd) (nr := C.reads) (rf := rf) (s := s) (t := t) hP.meas
    hP.meas' hP.read hP.read' hP.clean_meas hP.clean_read ?_ ?_ ?_ ?_ hf hfr ?_
    (mass_ne_top μ hP.weight _ _ _) (mass_ne_top μ hP.weight' _ _ _) hL
  · exact Finset.disjoint_left.2 fun i h1 h2 ↦ ((hsm i).1 h1).2 ((htm i).1 h2).2
  · ext i
    rw [Finset.mem_compl, Finset.mem_union, hsm, htm]
    by_cases h : C.Inside (C.marks k.failed) i
    · simp [h]
    · simp [h]
  · rintro a ⟨i, hi, his⟩
    refine ⟨?_, fun j hj ↦ hkey j (hS.split hC (hP.link a i hi j hj) (hout i his))⟩
    by_contra h1
    have h2 := hP.near a h1 i hi
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    obtain ⟨c1, c2, -⟩ := hC.facts (C.lev i)
    refine hout i his (Or.inl ?_)
    unfold rad
    linarith
  · rintro j _ ⟨i, hi, his⟩ i' hi'
    exact hkey i' (hS.split hC (link_of_reads hC hi hi') (hout i his))
  · intro i hi
    exact hkey i (hS.not_inside hC hsafe hAB (hrf i hi))

omit [DecidableEq δ] [∀ i, MeasurableSpace (X i)] [Fintype A]
  [∀ i, IsProbabilityMeasure (μ i)] in
/-- The clean set of a cell of a coarser level reads nothing in the surroundings of `c`. -/
theorem not_mem_zone {c i j : δ} (h : C.lev j < C.lev c) (hi : i ∈ C.reads j) :
    i ∉ C.zone c := by
  intro h1
  have h2 := (mem_zone.1 h1).1
  rcases mem_reads.1 hi with h3 | ⟨h3, -⟩
  · rw [h3] at h2
    omega
  · omega

/-- ALL CELLS OF A SET ARE ROUGH with a chance of at most `q ^ |F|`, by the first input. -/
theorem rough_family (hC : C.Sits) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) {w : (∀ i, X i) → ℝ≥0∞} (hw : Weight w)
    {q : ℝ≥0∞} (hr : RoughRare C μ cl w q) {S F : Finset δ} (hS : C.Apart S) (hF : F ⊆ S) :
    ∫⁻ y, (roughOn cl C.ball C.low F).indicator w y ∂Measure.pi μ ≤
      q ^ F.card * ∫⁻ y, w y ∂Measure.pi μ := by
  refine rough_le hcl hw C.zone C.lev F.card F rfl (fun c hc ↦ hr c (hS.1 c (hF hc)))
    (fun c hc y z hyz hy j hj ↦ ?_) (fun c hc a ha hne hl ↦ ⟨fun y z hyz hy j hj ↦ ?_,
      fun y z hyz hy j hj ↦ ?_⟩)
  · refine hread j y z (fun i hi ↦ hyz i (Finset.mem_compl.2 (not_mem_zone ?_ hi))) (hy j hj)
    have h1 := (mem_low.1 hj).1
    omega
  · refine hread j y z (fun i hi ↦ hyz i (Finset.mem_compl.2 ?_)) (hy j hj)
    obtain ⟨h1, h2⟩ := mem_ball.1 hj
    rcases Nat.eq_or_lt_of_le hl with h3 | h3
    · intro h4
      obtain ⟨h5, h6⟩ := mem_zone.1 h4
      rcases mem_reads.1 hi with h7 | ⟨h7, -⟩
      · have h8 := hS.2 a (hF ha) c (hF hc) hne h3
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c)
        have h9 : C.s * C.ell (C.lev c) ≤ C.S * C.ell (C.lev c) :=
          mul_le_mul_of_nonneg_right hC.s_le b1.le
        have h10 := dist_triangle a j c
        rw [dist_comm a j] at h10
        rw [h3] at h2 h8
        rw [h7] at h6
        linarith
      · omega
    · exact not_mem_zone (by omega) hi
  · refine hread j y z (fun i hi ↦ hyz i (Finset.mem_compl.2 (not_mem_zone ?_ hi))) (hy j hj)
    have h1 := (mem_low.1 hj).1
    omega

/-- THE EXCHANGE ACROSS A CLEAN LAYER, THROUGH ALL LEVELS. Two laws of the cells of many levels
have densities that are products of factors with a finite range, and the factors differ only next
to `B`. In one ball, at every level, two things are asked: rough places are rare at every outside
(`RoughRare`, with the number `q`), and the far field is forgotten (`Forgets`, with the number
`p`). Then the means of a function that reads cells next to `A` differ by at most
`J * (8 θ) * (8 N θ) ^ n`, where `θ ^ 3` bounds `p` and `q`, `n + 1` steps of the length
`reach 0` do not lead from `A` to `B`, `J` counts the cells of the coarsest level next to `A`,
`N` those of one level within one step, and `K` the cells of the next level within one spacing.
The number `T` of levels and the number of cells do not enter. -/
theorem exchange (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N J n : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    (hAB : ∀ x, C.tow x ≤ C.close → (n + 1) * C.reach 0 < C.far x)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    (∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) +
        J * (8 * θ * (8 * N * θ) ^ n) := by
  classical
  have hr : 0 < C.reach 0 := by
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    unfold reach
    linarith
  have hAB' : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x := fun x hx ↦ by
    have h3 := hAB x hx
    have h4 : 0 ≤ (n : ℝ) * C.reach 0 := mul_nonneg (Nat.cast_nonneg n) hr.le
    linarith
  obtain ⟨Fam, hFam⟩ : ∃ Fam : Finset (Finset δ),
    Fam = (C.family T n).filter fun U ↦ C.Apart U := ⟨_, rfl⟩
  have hFamA : ∀ S ∈ Fam, C.Apart S := fun S hS ↦ by
    rw [hFam] at hS
    exact (Finset.mem_filter.1 hS).2
  obtain ⟨x₀⟩ : Nonempty (∀ i, X i) :=
    ⟨fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some⟩
  have hI0 : Inv C cl ⟨∅, ∅, []⟩ x₀ x₀ := by
    refine ⟨Drawn.nil, fun j hj ↦ ?_, fun j hj ↦ ?_, fun a ha ↦ ?_, fun y hy ↦ ?_⟩
    · exact absurd hj (Finset.notMem_empty j)
    · exact absurd hj (Finset.notMem_empty j)
    · exact absurd ha List.not_mem_nil
    · rcases hy with h3 | h3
      · exact absurd h3 (Finset.notMem_empty y)
      · exact absurd h3 (Finset.notMem_empty y)
  have hlow : ∀ (k : Known δ) (x x' : ∀ i, X i), Inv C cl k x x' → ∀ a ∈ k.failed,
      x ∈ allClean cl (C.low a) ∧ x' ∈ allClean cl (C.low a) ∧
        ReadOff k.seen (allClean cl (C.low a)) := by
    intro k x x' hI a ha
    obtain ⟨-, h3, h4, h5⟩ := hI.low a ha
    exact ⟨h4, h5, fun y z hyz hy j hj ↦ hP.clean_read j y z
      (fun i hi ↦ hyz i (hI.reads j (h3 hj) hi)) (hy j hj)⟩
  have hstop : ∀ (k : Known δ) (x x' : ∀ i, X i), Inv C cl k x x' →
      Live μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) k x x' → next C k = none →
      given μ cl (fun y ↦ f y * ∏ a, φ a y) (fun y ↦ ∏ a, φ a y) k x ≤
        given μ cl (fun y ↦ f y * ∏ a, φ' a y) (fun y ↦ ∏ a, φ' a y) k x' ∨
          ∃ S ∈ Fam, ∀ a ∈ S, a ∈ k.failed := by
    intro k x x' hI hL hk
    rcases stop_cases hk with ⟨m, hm, hm0, hmt⟩ | ⟨hsafe, hall⟩
    · right
      obtain ⟨hS, hLM⟩ := hI.drawn.sound hC hT
      rcases hS.chain m hm hm0 n with h3 | ⟨U, hU, hUL⟩
      · exact absurd (hAB m hmt) (not_lt.2 h3)
      · refine ⟨U, ?_, fun a ha ↦ (hUL a ha).1⟩
        rw [hFam, Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0, hmt⟩,
          hU⟩, fun a ha ↦ ?_, fun a ha b hb hne hl ↦ hS.apart a (hLM a (hUL a ha).1) b
            (hLM b (hUL b hb).1) hne hl⟩
        obtain ⟨h4, h5⟩ := hI.drawn.off hC a (hUL a ha).1
        obtain ⟨b1, b2, -⟩ := hC.facts 0
        exact ⟨by linarith, h5⟩
    · exact Or.inl (hP.stop_eq hC hT hI hL hsafe hall hAB' hf hfr hrf).le
  have h := mean_le_of_plan hP.clean_meas hP.weight hP.weight'
    (plan_next hC hT hP.clean_meas hP.clean_read hP.weight hP.weight' hAB' h2 h2') hlow hf hf1
    hstop hθ hp hq
    (fun S hS F hF ↦ rough_family hC hP.clean_meas hP.clean_read hP.weight h1 (hFamA S hS) hF)
    (fun S hS F hF ↦ rough_family hC hP.clean_meas hP.clean_read hP.weight' h1' (hFamA S hS) hF)
    hI0 h0 h0'
  refine h.trans (add_le_add le_rfl ?_)
  have h4 : 4 * K * N * (4 * θ) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hKN
    ring
  calc ∑ S ∈ Fam, (4 * θ) ^ S.card ≤ ∑ S ∈ C.family T n, (4 * θ) ^ S.card := by
        rw [hFam]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by simp
    _ ≤ J * (2 * (4 * θ) * (N * (2 * (4 * θ))) ^ n) := sum_family_le hK hN hJ h4 T n
    _ = J * (8 * θ * (8 * N * θ) ^ n) := by
        have e1 : 2 * (4 * θ) = 8 * θ := by ring
        have e2 : (N : ℝ≥0∞) * (8 * θ) = 8 * N * θ := by ring
        rw [e1, e2]

/-- The same in both directions: the two means differ by at most `J * (8 θ) * (8 N θ) ^ n`. -/
theorem exchange_both (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd)
    {p q θ : ℝ≥0∞} (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N J n : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    (hAB : ∀ x, C.tow x ≤ C.close → (n + 1) * C.reach 0 < C.far x)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    ((∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) +
        J * (8 * θ * (8 * N * θ) ^ n)) ∧
    ((∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) +
        J * (8 * θ * (8 * N * θ) ^ n)) :=
  ⟨exchange hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN hJ hAB hf hf1 hfr hrf h0 h0',
    exchange hC hT hP.symm h1' h1 h2' h2 hp hq hθ hK hN hKN hJ hAB hf hf1 hfr hrf h0' h0⟩

end Exchange

end

end Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
