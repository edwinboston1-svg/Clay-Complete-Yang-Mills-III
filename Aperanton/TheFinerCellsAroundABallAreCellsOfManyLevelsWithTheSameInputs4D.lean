/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.CleanBallInChartsAndTheSecondInputOfTheExchangeFromFourValues4D
/-!
# The finer cells around a ball are cells of many levels, with the same two inputs

Namespace `Aperanton.FinerCellsAroundABall4D`.

## What it binds

The cells of many levels of root 2982 and one cell `c`. `around C c t` are the finer cells within
the surroundings of `c`, as cells of many levels of their own: the levels are counted from the first
finer one, the set where two laws may differ is what lies beyond the ball of `c`, and the set where
they are compared is the part of the ball within the distance `t` of `c`. A cell is OFF the set `B`
(`Off`) if its surroundings stay away from `B` by more than the range of the factors. A finer cell
has ROOM (`Room`) if its surroundings lie within the ball of `c`. Two outside fields are `Same` at
`c` if they are equal and clean at the cells of the ball of `c` and at the coarser cells next to it.

## What it proves

1. THE FINER CELLS ARE CELLS OF MANY LEVELS (`sits_around`): what is asked of the places of the
   cells holds for the finer cells around a cell off `B`.
2. THE TWO INPUTS ARE INHERITED (`Same.rare`, `Same.forgets`): at a finer cell with room the first
   and the second input of the exchange for the whole field are the two inputs for the finer cells
   alone, with an outside field that is clean within the ball; the clean sets of the smaller problem
   are the same for two outside fields that are `Same`.
3. THE TWO LAWS (`pair_around`): the laws of the finer cells for two outside fields that are `Same`
   are a pair of laws of the exchange theorem; their factors differ only at cells without room.
4. THE EXCHANGE ON THE FINER CELLS (`exchange_around`): if the two inputs hold at the cells off `B`
   of all levels FINER than that of `c`, the means of a function that reads finer cells within the
   distance `t` of `c` differ by at most `J (8 θ) (8 N θ) ^ n`, with the numbers of the first finer
   level.

## The use

The second input of the exchange at the cell `c` compares two fields beyond the ball of `c`. These
fields act on the ball through the finer cells alone. (4) says that this action is small in the
middle of the ball, and it asks the two inputs only at finer levels: so the second input can be
proved from the finest level down to the coarsest one.

## The proof

A finer cell with room has its ball, its finer cells and the coarser cells next to it within the
ball of `c`, where the two outside fields agree. So its inputs for the whole field are its inputs
for the smaller problem, and root 2982 applies to this problem.

## The row

Root 2982 holds the exchange with a number for each level for a set of cells with both inputs. Here
the finer cells around one of its cells are such a set.

## The constants at the values the hypotheses force

The distance `t`, the width of the first shell, `n + 1` steps of the first finer level and the rim
have to fit into the radius of the ball: `t + 19 wide + 2 ell + (n + 1) reach < s ell`, where the
first four are those of the finer level and the last one is that of `c`. For `t` three quarters of
the radius this asks a ratio of the spacings of at least a multiple of `n + 2`.

## The controls

For equal outside fields and equal laws the two means are equal. The forged claim leaves out that
`c` is off `B`: near `B` nothing is known of the cell of the level before that holds a finer cell.

## The names it supplies

`Off`; `Room`; `off_of_free`; `ball_le`; `off_of_room`; `ball_subset_zone`; `fine_subset_zone`;
`mem_fine_of_zone`; `up_facts`; `low_cases`; `ball_near`; `around`; `lev_around`; `of_lev`;
`ell_around`; `wide_around`; `reach_around`; `mem_ball_around`; `mem_low_around`;
`mem_fine_around`; `mem_zone_around`; `mem_reads_around`; `mem_kids_around`; `mem_mates_around`;
`link_around`; `card_kids_around`; `card_mates_around`; `up_around`; `sits_around`;
`room_of_free`; `image_val`; `image_ball`; `image_fine`; `image_zone`; `glue_mem`; `cleanOn`;
`measurableSet_cleanOn`; `lmarginal_glue`; `Same`; `Same.symm`; `Same.left`; `Same.right`;
`Same.off`; `Same.glue`; `Same.clean_iff`; `clean_outside`; `Same.ball_iff`; `Same.low_clean`;
`Same.rare`; `Same.ballMean_eq`; `Same.forgets`; `weight_glue`; `pair_around`; `exchange_around`.

## The domain of the statements

All cells of root 2982 with `Sits` and `r ≤ 21 S`, probability measures on the cells, factors that
are measurable and linked, products of factors that are bounded, clean sets that read the cell and
coarser cells within the range.
-/

set_option autoImplicit false

namespace Aperanton.FinerCellsAroundABall4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.CleanBallInCharts4D

noncomputable section

/-! ## 1. Cells off the set `B`, and cells with room in a ball -/

section Off

variable {δ : Type*}

/-- A cell is OFF the set `B`, where two laws may differ, if its surroundings stay away from `B` by
more than the range of the factors of the coarsest level. -/
def Off (C : Cells δ) (c : δ) : Prop := C.S * C.ell (C.lev c) + C.r * C.ell 0 < C.far c

variable [PseudoMetricSpace δ]

/-- A finer cell has ROOM in the ball of `c`: its surroundings lie within the ball. -/
def Room (C : Cells δ) (c y : δ) : Prop :=
  C.wide (C.lev c + 1) + dist y c < C.s * C.ell (C.lev c)

variable {C : Cells δ} {c y : δ}

/-- A cell at which the inputs of the exchange are asked is off the set `B`. -/
theorem off_of_free (hC : C.Sits) (h : C.wide 0 < C.far c) : Off C c := by
  have h1 := (hC.anti (Nat.zero_le (C.lev c))).1
  have h2 : C.S * C.ell (C.lev c) ≤ C.S * C.ell 0 :=
    mul_le_mul_of_nonneg_left h1 (by linarith [hC.one_le_s, hC.s_le])
  have h3 := (hC.facts 0).2.2.2.2.1
  unfold Off
  linarith

/-- The radius of a ball is at most that of its surroundings. -/
theorem ball_le (hC : C.Sits) (i : ℕ) : C.s * C.ell i ≤ C.S * C.ell i :=
  mul_le_mul_of_nonneg_right hC.s_le (hC.pos i).le

/-- A finer cell with room in the ball of a cell off `B` is off `B`. -/
theorem off_of_room (hC : C.Sits) (hc : Off C c) (hl : C.lev c < C.lev y) (h : Room C c y) :
    Off C y := by
  have h1 := hC.far_le c y
  have h2 := (hC.anti (show C.lev c + 1 ≤ C.lev y from hl)).2.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev y)
  have h3 := ball_le hC (C.lev c)
  rw [dist_comm] at h1
  unfold Off at hc ⊢
  unfold Room at h
  linarith

variable [Fintype δ]

theorem ball_subset_zone (hC : C.Sits) (y : δ) : C.ball y ⊆ C.zone y := fun z hz ↦ by
  obtain ⟨h1, h2⟩ := mem_ball.1 hz
  exact mem_zone.2 ⟨h1.ge, h2.trans (ball_le hC _)⟩

theorem fine_subset_zone (y : δ) : C.fine y ⊆ C.zone y := fun z hz ↦ by
  obtain ⟨h1, h2⟩ := mem_fine.1 hz
  exact mem_zone.2 ⟨h1.le, h2⟩

/-- The surroundings of a finer cell with room lie among the finer cells around `c`. -/
theorem mem_fine_of_zone (hC : C.Sits) (hy : y ∈ C.fine c) (hr : Room C c y) {z : δ}
    (hz : z ∈ C.zone y) : z ∈ C.fine c := by
  obtain ⟨h1, h2⟩ := mem_zone.1 hz
  have h3 := (mem_fine.1 hy).1
  have h4 := (hC.anti (show C.lev c + 1 ≤ C.lev y from h3)).2.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev y)
  have h5 := ball_le hC (C.lev c)
  unfold Room at hr
  exact mem_fine.2 ⟨by omega, by linarith [dist_triangle z y c]⟩

/-- The cell of the level before that holds a finer cell with some room is a finer cell. -/
theorem up_facts (hC : C.Sits) (hc : Off C c) (_hy : y ∈ C.fine c) (hl : C.lev c + 1 < C.lev y)
    (hr : C.ell (C.lev c + 1) + dist y c < C.s * C.ell (C.lev c)) :
    C.up y ∈ C.fine c ∧ C.lev (C.up y) + 1 = C.lev y ∧
      dist y (C.up y) ≤ C.ell (C.lev (C.up y)) := by
  have h1 := hC.far_le c y
  rw [dist_comm] at h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts 0
  have h3 := hC.pos (C.lev c + 1)
  have h5 := ball_le hC (C.lev c)
  have hf : C.ell 0 < C.far y := by
    unfold Off at hc
    linarith
  have hl0 : 0 < C.lev y := by omega
  have e1 := hC.up_lev y hl0 hf
  have e2 := hC.up_dist y hl0 hf
  refine ⟨mem_fine.2 ⟨by omega, ?_⟩, e1, e2⟩
  have h6 := (hC.anti (show C.lev c + 1 ≤ C.lev (C.up y) by omega)).1
  have h7 := dist_triangle (C.up y) y c
  rw [dist_comm (C.up y) y] at h7
  linarith

/-- The cells of the levels before `y` next to a finer cell `y` with room: a finer cell around `c`
at some distance from the rim of the ball, or a cell that is not finer and lies within the ball. -/
theorem low_cases (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hy : y ∈ C.fine c) (hr : Room C c y) {j : δ}
    (hj : j ∈ C.low y) :
    (j ∈ C.fine c ∧ dist j c + C.r * C.ell (C.lev c + 1) ≤ C.s * C.ell (C.lev c)) ∨
      (j ∉ C.fine c ∧ dist j c ≤ C.s * C.ell (C.lev c)) := by
  obtain ⟨h1, h2⟩ := mem_low.1 hj
  have h3 := (mem_fine.1 hy).1
  have h4 := dist_triangle j y c
  unfold Room at hr
  by_cases hjF : j ∈ C.fine c
  · left
    have h5 := (mem_fine.1 hjF).1
    have h6 := (hC.finer (show C.lev c + 1 < C.lev y by omega)).2.1
    obtain ⟨b1, -, -, -, b5, -⟩ := hC.facts (C.lev c + 1)
    have h7 : C.r * C.ell (C.lev c + 1) ≤ 21 * (C.S * C.ell (C.lev c + 1)) := by
      calc C.r * C.ell (C.lev c + 1) ≤ 21 * C.S * C.ell (C.lev c + 1) :=
            mul_le_mul_of_nonneg_right hS b1.le
        _ = 21 * (C.S * C.ell (C.lev c + 1)) := by ring
    exact ⟨hjF, by linarith⟩
  · right
    have h6 := (hC.anti (show C.lev c + 1 ≤ C.lev y from h3)).2.1
    exact ⟨hjF, by linarith⟩

/-- The ball of a finer cell with room lies among the finer cells, away from the rim. -/
theorem ball_near (hC : C.Sits) (hy : y ∈ C.fine c) (hr : Room C c y) {j : δ} (hj : j ∈ C.ball y) :
    j ∈ C.fine c ∧ dist j c + C.r * C.ell (C.lev c + 1) ≤ C.s * C.ell (C.lev c) := by
  refine ⟨mem_fine_of_zone hC hy hr (ball_subset_zone hC _ hj), ?_⟩
  obtain ⟨h1, h2⟩ := mem_ball.1 hj
  have h3 := (mem_fine.1 hy).1
  have h4 := (hC.anti (show C.lev c + 1 ≤ C.lev y from h3)).1
  have h5 : C.S * C.ell (C.lev y) ≤ C.S * C.ell (C.lev c + 1) :=
    mul_le_mul_of_nonneg_left h4 (by linarith [hC.one_le_s, hC.s_le])
  have h6 := ball_le hC (C.lev y)
  have h7 := (hC.facts (C.lev c + 1)).2.2.2.2.1
  have h8 := dist_triangle j y c
  unfold Room at hr
  linarith

end Off

/-! ## 2. The finer cells around a cell, as cells of many levels -/

section Around

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ]

/-- THE FINER CELLS AROUND A CELL `c`, AS CELLS OF MANY LEVELS. The levels are counted from the
first finer one. The set where two laws may differ is what lies beyond the ball of `c`: the
distance to it is `s ell - dist y c`. The set where the laws are compared is the part of the ball
within the distance `t` of `c`. -/
def around (C : Cells δ) (c : δ) (t : ℝ) : Cells ↥(C.fine c) where
  lev y := C.lev y - (C.lev c + 1)
  far y := C.s * C.ell (C.lev c) - dist (y : δ) c
  tow y := dist (y : δ) c - t
  up y := if h : C.up y ∈ C.fine c then ⟨C.up y, h⟩ else y
  ell k := C.ell (C.lev c + 1 + k)
  s := C.s
  S := C.S
  r := C.r

variable {C : Cells δ} {c : δ} {t : ℝ}

theorem lev_around (y : ↥(C.fine c)) : C.lev y = C.lev c + 1 + (around C c t).lev y := by
  have h := (mem_fine.1 y.2).1
  change C.lev y = C.lev c + 1 + (C.lev y - (C.lev c + 1))
  omega

/-- A number that belongs to the level of a finer cell, read in both ways of counting. -/
theorem of_lev {β : Type*} (f : ℕ → β) (y : ↥(C.fine c)) :
    f (C.lev c + 1 + (around C c t).lev y) = f (C.lev y) := (congrArg f (lev_around y)).symm

theorem ell_around (y : ↥(C.fine c)) :
    (around C c t).ell ((around C c t).lev y) = C.ell (C.lev y) := of_lev C.ell y

theorem wide_around (y : ↥(C.fine c)) :
    (around C c t).wide ((around C c t).lev y) = C.wide (C.lev y) := of_lev C.wide y

theorem reach_around (y : ↥(C.fine c)) :
    (around C c t).reach ((around C c t).lev y) = C.reach (C.lev y) := of_lev C.reach y

theorem mem_ball_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).ball y ↔ (z : δ) ∈ C.ball y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_ball, mem_ball, ell_around]
  exact and_congr (by omega) Iff.rfl

theorem mem_low_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).low y ↔ (z : δ) ∈ C.low y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_low, mem_low, wide_around]
  exact and_congr (by omega) Iff.rfl

theorem mem_fine_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).fine y ↔ (z : δ) ∈ C.fine y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_fine, mem_fine, ell_around]
  exact and_congr (by omega) Iff.rfl

theorem mem_zone_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).zone y ↔ (z : δ) ∈ C.zone y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_zone, mem_zone, ell_around]
  exact and_congr (by omega) Iff.rfl

theorem mem_reads_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).reads y ↔ (z : δ) ∈ C.reads y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_reads, mem_reads, ell_around]
  exact or_congr Subtype.ext_iff (and_congr (by omega) Iff.rfl)

theorem mem_kids_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).kids y ↔ (z : δ) ∈ C.kids y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_kids, mem_kids, ell_around]
  exact and_congr (by omega) Iff.rfl

theorem mem_mates_around {y z : ↥(C.fine c)} :
    z ∈ (around C c t).mates y ↔ (z : δ) ∈ C.mates y := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  rw [mem_mates, mem_mates, reach_around]
  exact and_congr (by omega) Iff.rfl

theorem link_around {y z : ↥(C.fine c)} : (around C c t).Link y z ↔ C.Link y z := by
  have h1 := lev_around (t := t) y
  have h2 := lev_around (t := t) z
  have h : max (C.lev y) (C.lev z) =
      C.lev c + 1 + max ((around C c t).lev y) ((around C c t).lev z) := by omega
  unfold Link
  rw [h]
  exact Iff.rfl

/-- There are at most as many cells of the next level next to a finer cell as before. -/
theorem card_kids_around (y : ↥(C.fine c)) :
    ((around C c t).kids y).card ≤ (C.kids y).card :=
  Finset.card_le_card_of_injOn Subtype.val
    (fun _ hz ↦ Finset.mem_coe.2 (mem_kids_around.1 (Finset.mem_coe.1 hz)))
    Subtype.val_injective.injOn

theorem card_mates_around (y : ↥(C.fine c)) :
    ((around C c t).mates y).card ≤ (C.mates y).card :=
  Finset.card_le_card_of_injOn Subtype.val
    (fun _ hz ↦ Finset.mem_coe.2 (mem_mates_around.1 (Finset.mem_coe.1 hz)))
    Subtype.val_injective.injOn

theorem up_around (hC : C.Sits) (hc : Off C c) {y : ↥(C.fine c)} (hy : 0 < (around C c t).lev y)
    (hf : (around C c t).ell 0 < (around C c t).far y) :
    ∃ h : C.up y ∈ C.fine c, (around C c t).up y = ⟨C.up y, h⟩ ∧ C.lev (C.up y) + 1 = C.lev y ∧
      dist (y : δ) (C.up y) ≤ C.ell (C.lev (C.up y)) := by
  have h1 := lev_around (t := t) y
  have h2 : C.ell (C.lev c + 1) < C.s * C.ell (C.lev c) - dist (y : δ) c := hf
  obtain ⟨e1, e2, e3⟩ := up_facts hC hc y.2 (by omega) (by linarith)
  exact ⟨e1, dite_eq_left e1, e2, e3⟩

/-- **THE FINER CELLS AROUND A CELL OFF `B` ARE CELLS OF MANY LEVELS** with all that is asked of
their places. -/
theorem sits_around (hC : C.Sits) (hc : Off C c) (t : ℝ) : (around C c t).Sits where
  one_le_s := hC.one_le_s
  s_le := hC.s_le
  one_le_r := hC.one_le_r
  pos k := hC.pos (C.lev c + 1 + k)
  ratio k := hC.ratio (C.lev c + 1 + k)
  far_le x y := by
    have h := dist_triangle (y : δ) x c
    rw [dist_comm (y : δ) x] at h
    change C.s * C.ell (C.lev c) - dist (x : δ) c ≤
      C.s * C.ell (C.lev c) - dist (y : δ) c + dist (x : δ) y
    linarith
  tow_le x y := by
    have h := dist_triangle (x : δ) y c
    change dist (x : δ) c - t ≤ dist (y : δ) c - t + dist (x : δ) y
    linarith
  up_lev y hy hf := by
    obtain ⟨h, e, e1, -⟩ := up_around hC hc hy hf
    have h1 := lev_around (t := t) y
    have h2 : C.lev (C.up y) = C.lev c + 1 + (around C c t).lev ⟨C.up y, h⟩ :=
      lev_around (t := t) ⟨C.up y, h⟩
    rw [e]
    omega
  up_dist y hy hf := by
    obtain ⟨h, e, -, e2⟩ := up_around hC hc hy hf
    rw [e, ell_around]
    exact e2

/-- The cells at which the inputs of the smaller exchange are asked have room in the ball. -/
theorem room_of_free {y : ↥(C.fine c)} (h : (around C c t).Free y) : Room C c y := by
  have h1 : C.wide (C.lev c + 1) < C.s * C.ell (C.lev c) - dist (y : δ) c := h.1
  unfold Room
  linarith

omit [Fintype δ] [PseudoMetricSpace δ] in
/-- A set of finer cells, read as a set of cells. -/
theorem image_val {F Q : Finset δ} {P : Finset F} (h : ∀ z : F, z ∈ P ↔ (z : δ) ∈ Q)
    (hQ : ∀ z ∈ Q, z ∈ F) : P.image Subtype.val = Q := by
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (h w).1 hw
  · intro hz
    exact ⟨⟨z, hQ z hz⟩, (h _).2 hz, rfl⟩

theorem image_ball (hC : C.Sits) {y : ↥(C.fine c)} (hr : Room C c y) :
    ((around C c t).ball y).image Subtype.val = C.ball y :=
  image_val (fun _ ↦ mem_ball_around)
    fun _ hz ↦ mem_fine_of_zone hC y.2 hr (ball_subset_zone hC _ hz)

theorem image_fine (hC : C.Sits) {y : ↥(C.fine c)} (hr : Room C c y) :
    ((around C c t).fine y).image Subtype.val = C.fine y :=
  image_val (fun _ ↦ mem_fine_around)
    fun _ hz ↦ mem_fine_of_zone hC y.2 hr (fine_subset_zone _ hz)

theorem image_zone (hC : C.Sits) {y : ↥(C.fine c)} (hr : Room C c y) :
    ((around C c t).zone y).image Subtype.val = C.zone y :=
  image_val (fun _ ↦ mem_zone_around) fun _ hz ↦ mem_fine_of_zone hC y.2 hr hz

end Around

/-! ## 3. Fields on the finer cells -/

section Fields

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} {F : Finset δ}

theorem glue_mem (x : ∀ i, X i) (u : ∀ i : F, X i) {i : δ} (hi : i ∈ F) :
    updateFinset x F u i = u ⟨i, hi⟩ := dite_eq_left hi

/-- The clean sets of the finer cells `F`, with the field `x` at all other cells. -/
def cleanOn (cl : δ → Set (∀ i, X i)) (F : Finset δ) (x : ∀ i, X i) (j : F) :
    Set (∀ i : F, X i) := {u | updateFinset x F u ∈ cl j}

variable [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}

theorem measurableSet_cleanOn {cl : δ → Set (∀ i, X i)} (hcl : ∀ j, MeasurableSet (cl j))
    (x : ∀ i, X i) (j : F) : MeasurableSet (cleanOn cl F x j) :=
  measurable_updateFinset (hcl j)

/-- An integral over some of the cells `F`, of a function of the field with the values `u` on `F`
and `x` elsewhere, is the integral over the same cells of the function of the whole field. -/
theorem lmarginal_glue [∀ i, IsProbabilityMeasure (μ i)] (P : Finset F)
    {g : (∀ i, X i) → ℝ≥0∞} (hg : Measurable g) (x : ∀ i, X i) (u : ∀ i : F, X i) :
    (∫⋯∫⁻_P, (fun v ↦ g (updateFinset x F v)) ∂(fun i : F ↦ μ i)) u =
      (∫⋯∫⁻_(P.image Subtype.val), g ∂μ) (updateFinset x F u) := by
  have h : (∫⋯∫⁻_(P.image Subtype.val), (fun y ↦ g (updateFinset x F fun i : F ↦ y i)) ∂μ)
      (updateFinset x F u) = (∫⋯∫⁻_P, (fun v ↦ g (updateFinset x F v)) ∂(fun i : F ↦ μ i))
        fun i : F ↦ updateFinset x F u i :=
    lmarginal_image Subtype.val_injective P (hg.comp measurable_updateFinset)
      (updateFinset x F u)
  have e : (fun i : F ↦ updateFinset x F u i) = u := funext fun i ↦ glue_mem x u i.2
  rw [e] at h
  refine h.symm.trans (lmarginal_congr_on μ fun y hy ↦ ?_)
  refine congrArg g (funext fun i ↦ ?_)
  by_cases hi : i ∈ F
  · exact glue_mem x (fun i : F ↦ y i) hi
  · have h1 : i ∉ P.image Subtype.val := fun h2 ↦ by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h2
      rw [← hw] at hi
      exact hi w.2
    rw [updateFinset_off x _ hi, hy i h1, updateFinset_off x u hi]

end Fields

/-! ## 4. The two inputs at the finer cells -/

section Inputs

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  {C : Cells δ} {cl : δ → Set (∀ i, X i)} {c : δ} {t : ℝ} {x x' : ∀ i, X i}

/-- Two fields are EQUAL AND CLEAN at the cells of the ball of `c` and at the cells of the coarser
levels next to it. -/
def Same (C : Cells δ) (cl : δ → Set (∀ i, X i)) (c : δ) (x x' : ∀ i, X i) : Prop :=
  ∀ i ∈ C.ball c ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i

theorem Same.symm (h : Same C cl c x x') : Same C cl c x' x := fun i hi ↦
  ⟨(h i hi).1.symm, (h i hi).2.2, (h i hi).2.1⟩

theorem Same.left (h : Same C cl c x x') : Same C cl c x x := fun i hi ↦
  ⟨rfl, (h i hi).2.1, (h i hi).2.1⟩

theorem Same.right (h : Same C cl c x x') : Same C cl c x' x' := h.symm.left

/-- Within the ball the two fields are equal and clean at every cell that is not a finer one. -/
theorem Same.off (hC : C.Sits) (h : Same C cl c x x') {j : δ} (hj : j ∉ C.fine c)
    (hd : dist j c ≤ C.s * C.ell (C.lev c)) : x j = x' j ∧ x ∈ cl j ∧ x' ∈ cl j := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC.facts (C.lev c)
  refine h j ?_
  rcases lt_trichotomy (C.lev j) (C.lev c) with h2 | h2 | h2
  · exact Finset.mem_union_right _ (mem_low.2 ⟨h2, by linarith⟩)
  · exact Finset.mem_union_left _ (mem_ball.2 ⟨h2, hd⟩)
  · exact absurd (mem_fine.2 ⟨h2, hd.trans (ball_le hC _)⟩) hj

/-- With the same values at the finer cells, the two fields are equal within the ball. -/
theorem Same.glue (hC : C.Sits) (h : Same C cl c x x') (u : ∀ i : ↥(C.fine c), X i) {i : δ}
    (hd : dist i c ≤ C.s * C.ell (C.lev c)) :
    updateFinset x (C.fine c) u i = updateFinset x' (C.fine c) u i := by
  by_cases hi : i ∈ C.fine c
  · exact (glue_mem x u hi).trans (glue_mem x' u hi).symm
  · rw [updateFinset_off x u hi, updateFinset_off x' u hi]
    exact (h.off hC hi hd).1

/-- The clean set of a finer cell away from the rim does not tell the two outside fields apart. -/
theorem Same.clean_iff (hC : C.Sits) (hread : ∀ j, ReadOff (C.reads j) (cl j))
    (h : Same C cl c x x') {j : δ} (hj : j ∈ C.fine c)
    (hd : dist j c + C.r * C.ell (C.lev c + 1) ≤ C.s * C.ell (C.lev c))
    (u : ∀ i : ↥(C.fine c), X i) :
    updateFinset x (C.fine c) u ∈ cl j ↔ updateFinset x' (C.fine c) u ∈ cl j := by
  have h1 : ∀ i ∈ C.reads j, updateFinset x (C.fine c) u i = updateFinset x' (C.fine c) u i := by
    intro i hi
    refine h.glue hC u ?_
    rcases mem_reads.1 hi with h2 | ⟨h2, h3⟩
    · have h4 := (hC.facts (C.lev c + 1))
      rw [h2]
      linarith [h4.1, h4.2.2.2.2.2]
    · have h4 := (hC.anti (show C.lev c + 1 ≤ C.lev j from (mem_fine.1 hj).1)).2.2
      linarith [dist_triangle i j c]
  exact ⟨hread j _ _ h1, hread j _ _ fun i hi ↦ (h1 i hi).symm⟩

/-- A clean cell that is not a finer one stays clean when the finer cells get other values. -/
theorem clean_outside (hC : C.Sits) (hread : ∀ j, ReadOff (C.reads j) (cl j)) {j : δ}
    (hj : j ∉ C.fine c) (hd : dist j c ≤ C.s * C.ell (C.lev c)) (hx : x ∈ cl j)
    (u : ∀ i : ↥(C.fine c), X i) : updateFinset x (C.fine c) u ∈ cl j := by
  have h1 : C.lev j ≤ C.lev c := by
    by_contra h
    exact hj (mem_fine.2 ⟨not_le.1 h, hd.trans (ball_le hC _)⟩)
  refine hread j x _ (fun i hi ↦ (updateFinset_off x u fun hiF ↦ ?_).symm) hx
  rcases mem_reads.1 hi with h2 | ⟨h2, -⟩
  · rw [h2] at hiF
    exact hj hiF
  · have h3 := (mem_fine.1 hiF).1
    omega

/-- The ball of a finer cell with room is clean in the smaller problem exactly if it is clean for
the whole field, with either of the two outside fields. -/
theorem Same.ball_iff (hC : C.Sits) (hread : ∀ j, ReadOff (C.reads j) (cl j))
    (h : Same C cl c x x') {y : ↥(C.fine c)} (hr : Room C c y) (v : ∀ i : ↥(C.fine c), X i) :
    v ∈ allClean (cleanOn cl (C.fine c) x) ((around C c t).ball y) ↔
      updateFinset x' (C.fine c) v ∈ allClean cl (C.ball y) := by
  constructor
  · intro h1 j hj
    obtain ⟨hjF, hd⟩ := ball_near hC y.2 hr hj
    exact (h.clean_iff hC hread hjF hd v).1 (h1 ⟨j, hjF⟩ (mem_ball_around.2 hj))
  · intro h1 j hj
    have hj' := mem_ball_around.1 hj
    obtain ⟨hjF, hd⟩ := ball_near hC y.2 hr hj'
    exact (h.clean_iff hC hread hjF hd v).2 (h1 j hj')

/-- The cells of the coarser levels next to a finer cell with room are clean for the whole field,
if those among the finer ones are clean in the smaller problem. -/
theorem Same.low_clean (hC : C.Sits) (hS : C.r ≤ 21 * C.S)
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (h : Same C cl c x x') {y : ↥(C.fine c)}
    (hr : Room C c y) {u : ∀ i : ↥(C.fine c), X i}
    (hu : u ∈ allClean (cleanOn cl (C.fine c) x) ((around C c t).low y)) :
    updateFinset x' (C.fine c) u ∈ allClean cl (C.low y) := by
  intro j hj
  rcases low_cases hC hS y.2 hr hj with ⟨hjF, hd⟩ | ⟨hjF, hd⟩
  · exact (h.clean_iff hC hread hjF hd u).1 (hu ⟨j, hjF⟩ (mem_low_around.2 hj))
  · exact clean_outside hC hread hjF hd (h.off hC hjF hd).2.2 u

variable [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {w w' : (∀ i, X i) → ℝ≥0∞}

/-- **THE FIRST INPUT AT A FINER CELL WITH ROOM IS THE FIRST INPUT OF THE SMALLER PROBLEM.** -/
theorem Same.rare (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (h : Same C cl c x x') {y : ↥(C.fine c)}
    (hr : Room C c y) (hw : Measurable w) {q : ℝ≥0∞} (hq : RareHere C μ cl w y q) :
    RareHere (around C c t) (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x)
      (fun u ↦ w (updateFinset x' (C.fine c) u)) y q := by
  intro u hu
  have h1 := hq (updateFinset x' (C.fine c) u) (h.low_clean hC hS hread hr hu)
  have hm : Measurable ((allClean cl (C.ball y))ᶜ.indicator w) :=
    hw.indicator (measurableSet_allClean hcl _).compl
  rw [← image_zone (t := t) hC hr, ← lmarginal_glue _ hm x' u, ← lmarginal_glue _ hw x' u] at h1
  refine (lmarginal_congr_on _ fun v _ ↦ ?_).trans_le h1
  have e := h.ball_iff (t := t) hC hread hr v
  by_cases hv : updateFinset x' (C.fine c) v ∈ allClean cl (C.ball y)
  · have h2 : v ∉ (allClean (cleanOn cl (C.fine c) x) ((around C c t).ball y))ᶜ := fun h3 ↦
      h3 (e.2 hv)
    have h3 : updateFinset x' (C.fine c) v ∉ (allClean cl (C.ball y))ᶜ := fun h4 ↦ h4 hv
    rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
  · have h2 : v ∈ (allClean (cleanOn cl (C.fine c) x) ((around C c t).ball y))ᶜ := fun h3 ↦
      hv (e.1 h3)
    have h3 : updateFinset x' (C.fine c) v ∈ (allClean cl (C.ball y))ᶜ := hv
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3]

/-- An integral over one ball of the smaller problem is one of the whole problem. -/
theorem Same.ballMean_eq (hC : C.Sits) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (h : Same C cl c x x') {y : ↥(C.fine c)}
    (hr : Room C c y) (hw : Measurable w) {φ : X y → ℝ≥0∞} (hφ : Measurable φ)
    (Q : Finset ↥(C.fine c)) (u : ∀ i : ↥(C.fine c), X i) :
    ballMean (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x)
        ((around C c t).ball y \ Q ∪ (around C c t).fine y) ((around C c t).ball y) y
        (fun u ↦ w (updateFinset x' (C.fine c) u)) φ u =
      ballMean μ cl (C.ball y \ Q.image Subtype.val ∪ C.fine y) (C.ball y) y w φ
        (updateFinset x' (C.fine c) u) := by
  have hU : ((around C c t).ball y \ Q ∪ (around C c t).fine y).image Subtype.val =
      C.ball y \ Q.image Subtype.val ∪ C.fine y := by
    rw [Finset.image_union, Finset.image_sdiff _ _ Subtype.val_injective, image_ball hC hr,
      image_fine hC hr]
  have hm : Measurable fun z : ∀ i, X i ↦ flag (allClean cl (C.ball y)) z * (φ (z y) * w z) :=
    (measurable_flag (measurableSet_allClean hcl _)).mul
      ((hφ.comp (measurable_pi_apply _)).mul hw)
  have h1 := lmarginal_glue (μ := μ) ((around C c t).ball y \ Q ∪ (around C c t).fine y) hm x' u
  rw [hU] at h1
  unfold ballMean
  refine Eq.trans (lmarginal_congr_on _ fun v _ ↦ ?_) h1
  have e := h.ball_iff (t := t) hC hread hr v
  have e2 : flag (allClean (cleanOn cl (C.fine c) x) ((around C c t).ball y)) v =
      flag (allClean cl (C.ball y)) (updateFinset x' (C.fine c) v) := by
    by_cases hv : updateFinset x' (C.fine c) v ∈ allClean cl (C.ball y)
    · rw [flag_of_mem hv, flag_of_mem (e.2 hv)]
    · rw [flag_of_notMem hv, flag_of_notMem fun h2 ↦ hv (e.1 h2)]
  have e3 : updateFinset x' (C.fine c) v y = v y := glue_mem x' v y.2
  rw [e2, e3]

/-- **THE SECOND INPUT AT A FINER CELL WITH ROOM IS THE SECOND INPUT OF THE SMALLER PROBLEM.** The
field `x₀` gives the clean sets of both laws of the smaller problem. -/
theorem Same.forgets (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) {x₀ : ∀ i, X i} (h₁ : Same C cl c x₀ x)
    (h₂ : Same C cl c x₀ x') (h : Same C cl c x x') {y : ↥(C.fine c)} (hr : Room C c y)
    (hw : Measurable w) (hw' : Measurable w') {p : ℝ≥0∞} (hp : ForgetsHere C μ cl w w' y p) :
    ForgetsHere (around C c t) (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x₀)
      (fun u ↦ w (updateFinset x (C.fine c) u)) (fun u ↦ w' (updateFinset x' (C.fine c) u)) y
      p := by
  intro Q hQ hyQ u u' hu φ hφ hφ1 h0 h0'
  have hQ1 : Q.image Subtype.val ⊆ C.ball y := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hj
    exact mem_ball_around.1 (hQ hz)
  have hQ2 : (y : δ) ∉ Q.image Subtype.val := by
    intro hj
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hj
    rw [Subtype.ext e] at hz
    exact hyQ hz
  have hin : ∀ z : ↥(C.fine c), z ∈ Q ∪ (around C c t).low y →
      dist (z : δ) c + C.r * C.ell (C.lev c + 1) ≤ C.s * C.ell (C.lev c) →
        updateFinset x (C.fine c) u z = updateFinset x' (C.fine c) u' z ∧
          updateFinset x (C.fine c) u ∈ cl z ∧ updateFinset x' (C.fine c) u' ∈ cl z := by
    intro z hz hd
    obtain ⟨k1, k2, k3⟩ := hu z hz
    refine ⟨?_, (h₁.clean_iff hC hread z.2 hd u).1 k2, (h₂.clean_iff hC hread z.2 hd u').1 k3⟩
    rw [glue_mem x u z.2, glue_mem x' u' z.2]
    exact k1
  have hc : ∀ i ∈ Q.image Subtype.val ∪ C.low y,
      updateFinset x (C.fine c) u i = updateFinset x' (C.fine c) u' i ∧
        updateFinset x (C.fine c) u ∈ cl i ∧ updateFinset x' (C.fine c) u' ∈ cl i := by
    intro j hj
    rcases Finset.mem_union.1 hj with h4 | h4
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h4
      exact hin z (Finset.mem_union_left _ hz) (ball_near hC y.2 hr (hQ1 h4)).2
    · rcases low_cases hC hS y.2 hr h4 with ⟨hjF, hd⟩ | ⟨hjF, hd⟩
      · exact hin ⟨j, hjF⟩ (Finset.mem_union_right _ (mem_low_around.2 h4)) hd
      · obtain ⟨k1, k2, k3⟩ := h.off hC hjF hd
        refine ⟨?_, clean_outside hC hread hjF hd k2 u, clean_outside hC hread hjF hd k3 u'⟩
        rw [updateFinset_off x u hjF, updateFinset_off x' u' hjF]
        exact k1
  rw [h₁.ballMean_eq hC hcl hread hr hw measurable_const] at h0
  rw [h₂.ballMean_eq hC hcl hread hr hw' measurable_const] at h0'
  rw [h₁.ballMean_eq hC hcl hread hr hw hφ, h₁.ballMean_eq hC hcl hread hr hw measurable_const,
    h₂.ballMean_eq hC hcl hread hr hw' hφ, h₂.ballMean_eq hC hcl hread hr hw' measurable_const]
  exact hp (Q.image Subtype.val) hQ1 hQ2 _ _ hc φ hφ hφ1 h0 h0'

end Inputs

/-! ## 5. The exchange on the finer cells around one cell -/

section Exchange

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)] {C : Cells δ} {cl : δ → Set (∀ i, X i)} {c : δ} {t : ℝ}
  {x x' : ∀ i, X i} {A : Type*} [Fintype A] {φ φ' : A → (∀ i, X i) → ℝ≥0∞} {rd : A → Finset δ}

omit [Fintype δ] [PseudoMetricSpace δ] in
/-- A weight, as a function of the values at some cells, is a weight. -/
theorem weight_glue {w : (∀ i, X i) → ℝ≥0∞} (hw : Weight w) (F : Finset δ) (x : ∀ i, X i) :
    Weight fun u : ∀ i : F, X i ↦ w (updateFinset x F u) := by
  obtain ⟨K, h1, h2⟩ := hw.bounded
  exact ⟨hw.measurable.comp measurable_updateFinset, K, h1, fun u ↦ h2 _⟩

/-- THE TWO LAWS OF THE FINER CELLS around a cell off `B`, for two outside fields that are equal and
clean within the ball, are two laws of the exchange theorem for the smaller problem: their factors
differ only at cells without room in the ball. The factors of the two laws of the whole field may
differ within the range of the coarsest level from `B`. -/
theorem pair_around (hC : C.Sits) (hc : Off C c) (hP : Pair C cl φ φ' rd)
    (hnear : ∀ a, φ a ≠ φ' a → ∀ i ∈ rd a, C.far i ≤ C.r * C.ell 0) (h : Same C cl c x x') :
    Pair (around C c t) (cleanOn cl (C.fine c) x)
      (fun a u ↦ φ a (updateFinset x (C.fine c) u))
      (fun a u ↦ φ' a (updateFinset x' (C.fine c) u))
      (fun a ↦ (rd a).subtype (· ∈ C.fine c)) := by
  have hrd : ∀ (z : ∀ i, X i) (a : A) (u v : ∀ i : ↥(C.fine c), X i),
      (∀ i ∈ (rd a).subtype (· ∈ C.fine c), u i = v i) →
        ∀ i ∈ rd a, updateFinset z (C.fine c) u i = updateFinset z (C.fine c) v i := by
    intro z a u v huv i hi
    by_cases hiF : i ∈ C.fine c
    · rw [glue_mem z u hiF, glue_mem z v hiF]
      exact huv ⟨i, hiF⟩ (Finset.mem_subtype.2 hi)
    · rw [updateFinset_off z u hiF, updateFinset_off z v hiF]
  refine ⟨fun j ↦ measurableSet_cleanOn hP.clean_meas x j, fun j u v huv hu ↦ ?_,
    fun a ↦ (hP.meas a).comp measurable_updateFinset,
    fun a ↦ (hP.meas' a).comp measurable_updateFinset,
    fun a u v huv ↦ hP.read a _ _ (hrd x a u v huv),
    fun a u v huv ↦ hP.read' a _ _ (hrd x' a u v huv),
    fun a i hi j hj ↦ link_around.2
      (hP.link a i (Finset.mem_subtype.1 hi) j (Finset.mem_subtype.1 hj)),
    fun a ha i hi ↦ ?_, weight_glue hP.weight _ x, weight_glue hP.weight' _ x'⟩
  · refine hP.clean_read j (updateFinset x (C.fine c) u) (updateFinset x (C.fine c) v)
      (fun i hi ↦ ?_) hu
    by_cases hiF : i ∈ C.fine c
    · rw [glue_mem x u hiF, glue_mem x v hiF]
      exact huv ⟨i, hiF⟩ (mem_reads_around.2 hi)
    · rw [updateFinset_off x u hiF, updateFinset_off x v hiF]
  · by_contra h1
    have hi' : (i : δ) ∈ rd a := Finset.mem_subtype.1 hi
    have hl := (mem_fine.1 i.2).1
    have hr : Room C c i := by
      have h2 : ¬ C.s * C.ell (C.lev c) - dist (i : δ) c ≤ C.wide (C.lev c + 1) := h1
      unfold Room
      linarith [not_le.1 h2]
    have h2 : φ a = φ' a := by
      by_contra h3
      have h4 := hnear a h3 i hi'
      have h5 := off_of_room hC hc hl hr
      obtain ⟨b1, b2, b3, -⟩ := hC.facts (C.lev (i : δ))
      have h6 := ball_le hC (C.lev (i : δ))
      unfold Off at h5
      linarith
    refine ha (funext fun u ↦ ?_)
    rw [← h2]
    refine hP.read a _ _ fun j hj ↦ h.glue hC u ?_
    have h3 := hP.link a i hi' j hj
    have h4 := (hC.anti (show C.lev c + 1 ≤ max (C.lev (i : δ)) (C.lev j) from
      hl.trans_le (le_max_left _ _))).2.2
    have h5 := (hC.facts (C.lev c + 1)).2.2.2.2.1
    have h6 := hC.pos (C.lev c + 1)
    have h7 : 0 ≤ C.S * C.ell (C.lev c + 1) :=
      mul_nonneg (by linarith [hC.one_le_s, hC.s_le]) h6.le
    have h8 := dist_triangle j (i : δ) c
    rw [dist_comm j (i : δ)] at h8
    unfold Link at h3
    unfold Room at hr
    linarith

variable {T : ℕ} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **THE EXCHANGE ON THE FINER CELLS AROUND ONE CELL.** Let `c` be a cell off `B` and let `x` and
`x'` be two outside fields that are equal and clean within the ball of `c`. Let the two inputs of
the exchange hold at the cells off `B` of all levels FINER than that of `c`. Then the means, in the
two laws of the finer cells around `c`, of a function that reads finer cells within the distance
`t` of `c` and one width differ by at most `J (8 θ) (8 N θ) ^ n`, with the numbers of the first
finer level; `n + 1` steps of this level fit between the distance `t` and the rim. -/
theorem exchange_around (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hT : ∀ y, C.lev y ≤ T)
    (hc : Off C c) (hP : Pair C cl φ φ' rd)
    (hnear : ∀ a, φ a ≠ φ' a → ∀ i ∈ rd a, C.far i ≤ C.r * C.ell 0) (h : Same C cl c x x')
    {p q θ : ℕ → ℝ≥0∞}
    (h1 : ∀ y, Off C y → C.lev c < C.lev y →
      RareHere C μ cl (fun z ↦ ∏ a, φ a z) y (q (C.lev y)))
    (h1' : ∀ y, Off C y → C.lev c < C.lev y →
      RareHere C μ cl (fun z ↦ ∏ a, φ' a z) y (q (C.lev y)))
    (h2 : ∀ y, Off C y → C.lev c < C.lev y →
      ForgetsHere C μ cl (fun z ↦ ∏ a, φ a z) (fun z ↦ ∏ a, φ' a z) y (p (C.lev y)))
    (h2' : ∀ y, Off C y → C.lev c < C.lev y →
      ForgetsHere C μ cl (fun z ↦ ∏ a, φ' a z) (fun z ↦ ∏ a, φ a z) y (p (C.lev y)))
    (hp : ∀ i, C.lev c < i → p i ≤ θ i ^ 3) (hq : ∀ i, C.lev c < i → q i ≤ θ i ^ 3)
    (hθ : ∀ i, C.lev c < i → θ i ≤ 1) {K N : ℕ → ℕ} {J n : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K (C.lev m)) (hN : ∀ y, (C.mates y).card ≤ N (C.lev y))
    (hKN : ∀ i, C.lev c < i → 16 * K i * N (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = C.lev c + 1 ∧
      dist m c ≤ t + (19 * C.wide (C.lev c + 1) + 2 * C.ell (C.lev c + 1))).card ≤ J)
    (hsep : t + (19 * C.wide (C.lev c + 1) + 2 * C.ell (C.lev c + 1)) +
      (n + 1) * C.reach (C.lev c + 1) < C.s * C.ell (C.lev c))
    {f : (∀ i : ↥(C.fine c), X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ u, f u ≤ 1)
    {rf : Finset ↥(C.fine c)}
    (hfr : ∀ u v : ∀ i : ↥(C.fine c), X i, (∀ i ∈ rf, u i = v i) → f u = f v)
    (hrf : ∀ i ∈ rf, dist (i : δ) c ≤ t + C.wide (C.lev c + 1))
    (h0 : (∫⋯∫⁻_(C.fine c), (fun z ↦ ∏ a, φ a z) ∂μ) x ≠ 0)
    (h0' : (∫⋯∫⁻_(C.fine c), (fun z ↦ ∏ a, φ' a z) ∂μ) x' ≠ 0) :
    ((∫⁻ u, f u * ∏ a, φ a (updateFinset x (C.fine c) u) ∂Measure.pi fun i : ↥(C.fine c) ↦ μ i) /
        (∫⋯∫⁻_(C.fine c), (fun z ↦ ∏ a, φ a z) ∂μ) x ≤
      (∫⁻ u, f u * ∏ a, φ' a (updateFinset x' (C.fine c) u)
          ∂Measure.pi fun i : ↥(C.fine c) ↦ μ i) /
        (∫⋯∫⁻_(C.fine c), (fun z ↦ ∏ a, φ' a z) ∂μ) x' +
          J * (8 * θ (C.lev c + 1) * (8 * N (C.lev c + 1) * θ (C.lev c + 1)) ^ n)) ∧
    ((∫⁻ u, f u * ∏ a, φ' a (updateFinset x' (C.fine c) u)
          ∂Measure.pi fun i : ↥(C.fine c) ↦ μ i) /
        (∫⋯∫⁻_(C.fine c), (fun z ↦ ∏ a, φ' a z) ∂μ) x' ≤
      (∫⁻ u, f u * ∏ a, φ a (updateFinset x (C.fine c) u)
          ∂Measure.pi fun i : ↥(C.fine c) ↦ μ i) /
        (∫⋯∫⁻_(C.fine c), (fun z ↦ ∏ a, φ a z) ∂μ) x +
          J * (8 * θ (C.lev c + 1) * (8 * N (C.lev c + 1) * θ (C.lev c + 1)) ^ n)) := by
  have hoff : ∀ y : ↥(C.fine c), Room C c y → Off C (y : δ) := fun y hr ↦
    off_of_room hC hc (mem_fine.1 y.2).1 hr
  have hlt : ∀ y : ↥(C.fine c), C.lev c < C.lev (y : δ) := fun y ↦ (mem_fine.1 y.2).1
  have r1 : RareAt (around C c t) (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x)
      (fun u ↦ ∏ a, φ a (updateFinset x (C.fine c) u)) fun k ↦ q (C.lev c + 1 + k) :=
    rareAt_iff.2 fun y hy ↦ by
      have hr := room_of_free hy
      have k := h.left.rare (t := t) hC hS hP.clean_meas hP.clean_read hr hP.weight.measurable
        (h1 y (hoff y hr) (hlt y))
      rw [lev_around (t := t) y] at k
      exact k
  have r1' : RareAt (around C c t) (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x)
      (fun u ↦ ∏ a, φ' a (updateFinset x' (C.fine c) u)) fun k ↦ q (C.lev c + 1 + k) :=
    rareAt_iff.2 fun y hy ↦ by
      have hr := room_of_free hy
      have k := h.rare (t := t) hC hS hP.clean_meas hP.clean_read hr hP.weight'.measurable
        (h1' y (hoff y hr) (hlt y))
      rw [lev_around (t := t) y] at k
      exact k
  have r2 : ForgetsAt (around C c t) (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x)
      (fun u ↦ ∏ a, φ a (updateFinset x (C.fine c) u))
      (fun u ↦ ∏ a, φ' a (updateFinset x' (C.fine c) u)) fun k ↦ p (C.lev c + 1 + k) :=
    forgetsAt_iff.2 fun y hy ↦ by
      have hr := room_of_free hy
      have k := h.left.forgets (t := t) hC hS hP.clean_meas hP.clean_read h h hr
        hP.weight.measurable hP.weight'.measurable (h2 y (hoff y hr) (hlt y))
      rw [lev_around (t := t) y] at k
      exact k
  have r2' : ForgetsAt (around C c t) (fun i : ↥(C.fine c) ↦ μ i) (cleanOn cl (C.fine c) x)
      (fun u ↦ ∏ a, φ' a (updateFinset x' (C.fine c) u))
      (fun u ↦ ∏ a, φ a (updateFinset x (C.fine c) u)) fun k ↦ p (C.lev c + 1 + k) :=
    forgetsAt_iff.2 fun y hy ↦ by
      have hr := room_of_free hy
      have k := h.forgets (t := t) hC hS hP.clean_meas hP.clean_read h.left h.symm hr
        hP.weight'.measurable hP.weight.measurable (h2' y (hoff y hr) (hlt y))
      rw [lev_around (t := t) y] at k
      exact k
  refine exchange_levels_both (T := T) (K := fun k ↦ K (C.lev c + 1 + k))
    (N := fun k ↦ N (C.lev c + 1 + k)) (θ := fun k ↦ θ (C.lev c + 1 + k)) (rf := rf)
    (sits_around hC hc t) (fun y ↦ ?_) (pair_around hC hc hP hnear h) r1 r1' r2 r2'
    (fun k ↦ hp _ (by omega)) (fun k ↦ hq _ (by omega)) (fun k ↦ hθ _ (by omega)) (fun y ↦ ?_)
    (fun y ↦ ?_) (fun k ↦ hKN (C.lev c + 1 + k) (by omega)) ?_ (fun y hy ↦ ?_) hf hf1 hfr
    (fun i hi ↦ ?_) h0 h0'
  · have k1 := lev_around (t := t) y
    have k2 := hT y
    omega
  · exact (card_kids_around y).trans ((hK y).trans_eq (of_lev K y).symm)
  · exact (card_mates_around y).trans ((hN y).trans_eq (of_lev N y).symm)
  · refine le_trans (Finset.card_le_card_of_injOn Subtype.val (fun z hz ↦ ?_)
      Subtype.val_injective.injOn) hJ
    obtain ⟨-, k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    have k3 := lev_around (t := t) z
    have k4 : dist (z : δ) c - t ≤ 19 * C.wide (C.lev c + 1) + 2 * C.ell (C.lev c + 1) := k2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, by linarith⟩)
  · have k4 : dist (y : δ) c - t ≤ 19 * C.wide (C.lev c + 1) + 2 * C.ell (C.lev c + 1) := hy
    change ((n : ℝ) + 1) * C.reach (C.lev c + 1) < C.s * C.ell (C.lev c) - dist (y : δ) c
    linarith
  · have k4 := hrf i hi
    change dist (i : δ) c - t ≤ C.wide (C.lev c + 1)
    linarith

end Exchange

end

end Aperanton.FinerCellsAroundABall4D
