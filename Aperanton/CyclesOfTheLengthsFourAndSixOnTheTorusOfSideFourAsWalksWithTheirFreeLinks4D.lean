/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalksFromASiteByMovesAndTheirCodesOnTheTorusOfSideFour4D

/-!
# The cycles of the lengths four and six on the torus of side four, as walks with their free links

## What it binds
`walkOf`, `siteOf`, `moveOfCode`, `lcode`, `linkCodes`, `endC`, `maskOf`, `nonAdjB`, `linksIn` of
root 2043 (walks by moves and their codes); `Chained` of root 2027; `MutuallyFree`,
`plaqLinks3D` of root 1972; `walkVal` of root 2016; `plaquetteHolonomy3D` of
`Aperanton.LatticeGaugeModel4D`.

## The statement it supplies
A descriptor `Desc` holds the coordinates of a first site, the codes of a list of moves and the
positions of some of the links of the walk. `descs` is the list of `2800` descriptors
`descsP ++ descsL ++ descsH`: the `192` squares (three shapes at the 64 sites), the `48` lines
around the torus (three shapes at 16 sites) and the `2560` cycles of the length six (forty
shapes at the 64 sites). For every member `d` of `descs`, with `walkD d` its walk and `freeD d`
its set of free links:

* `chained_walkD`, `nodup_links_walkD`, `walkD_ne_nil`: the walk is a closed walk from its first
  site, with different links, and not empty;
* `mutuallyFree_freeD`, `freeD_subset`, `card_freeD`: the free links are links of the walk, no
  square holds two of them, and their number is the length of the list of positions (one for a
  square, four for a line; two, three or four for a cycle of the length six, at `1152`, `256`
  and `1152` of them);
* `descs_pairwise`, `fam_nodup`: no two members have the same set of links, so the walks
  `fam = descs.map walkD` are different;
* `walkVal_walkD_of_mem_descsP`, `links_walkD_of_mem_descsP`: the walk of a member of `descsP` is
  the square `plaqD d`: its member is the holonomy of the square and its links are the four
  links of the square in their order.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: `fam` is an index set for `layer_sub_cycles_posForm` (root
2032), and the free sets are those of the covariance rules and of the second moments.

## What it proves
The statements above. The checks on the 2800 descriptors (closed, different codes, the free
codes pass no test of root 2043, the masks of the codes in increasing order after a sort) are
evaluated by the kernel on natural numbers.

## From which hypotheses
None.

## The domain of the theorems
The slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

namespace Aperanton.CyclesFourSixOnTheTorus4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D (linkSet)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCFS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. Descriptors -/

/-- A descriptor of a walk on the torus of side four: the coordinates of its first site, the
codes of its moves, and the positions of its free links. -/
structure Desc where
  /-- The first coordinate of the first site. -/
  c0 : ℕ
  /-- The second coordinate of the first site. -/
  c1 : ℕ
  /-- The third coordinate of the first site. -/
  c2 : ℕ
  /-- The codes of the moves. -/
  mvs : List ℕ
  /-- The positions of the free links. -/
  fr : List ℕ

/-- The codes of the links of the walk of a descriptor. -/
def codesD (d : Desc) : List ℕ := linkCodes d.c0 d.c1 d.c2 d.mvs

/-- The codes of the free links of a descriptor. -/
def tcodesD (d : Desc) : List ℕ := d.fr.map fun i ↦ (codesD d).getD i 0

/-- A list of numbers with no repeated member, as a truth value. -/
def nodupB : List ℕ → Bool
  | [] => true
  | c :: cs => !cs.contains c && nodupB cs

theorem nodup_of_nodupB : ∀ {l : List ℕ}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | c :: cs, h => by
      have h2 : (!cs.contains c && nodupB cs) = true := h
      rw [Bool.and_eq_true] at h2
      have h3 : c ∉ cs := by
        intro hc
        have h4 : cs.contains c = true := List.contains_iff_mem.mpr hc
        rw [h4] at h2
        exact absurd h2.1 (by decide)
      exact List.nodup_cons.mpr ⟨h3, nodup_of_nodupB h2.2⟩

/-- A descriptor is admitted: its coordinates are under four and its codes of moves under six,
it has a move, its walk is closed, the codes of its links are different, and the codes of its
free links are different codes of links of the walk that pass no test of two links of one
square. -/
def goodD (d : Desc) : Bool :=
  decide (d.c0 < 4) && (decide (d.c1 < 4) && (decide (d.c2 < 4) &&
    (d.mvs.all (fun j ↦ decide (j < 6)) && (decide (0 < d.mvs.length) &&
      ((endC d.c0 d.c1 d.c2 d.mvs == (d.c0, d.c1, d.c2)) && (nodupB (codesD d) &&
        (nodupB (tcodesD d) && ((tcodesD d).all (fun c ↦ (codesD d).contains c) &&
          nonAdjB (tcodesD d)))))))))

theorem goodD_spec {d : Desc} (h : goodD d = true) :
    d.c0 < 4 ∧ d.c1 < 4 ∧ d.c2 < 4 ∧ (∀ j ∈ d.mvs, j < 6) ∧ 0 < d.mvs.length ∧
      endC d.c0 d.c1 d.c2 d.mvs = (d.c0, d.c1, d.c2) ∧ (codesD d).Nodup ∧
      (tcodesD d).Nodup ∧ (∀ c ∈ tcodesD d, c ∈ codesD d) ∧ nonAdjB (tcodesD d) = true := by
  unfold goodD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, nodup_of_nodupB h6, nodup_of_nodupB h7, h8, h9⟩

/-- The walk of a descriptor. -/
def walkD (d : Desc) : List (Step M4) :=
  walkOf (siteOf d.c0 d.c1 d.c2) (d.mvs.map moveOfCode)

/-- The free links of a descriptor. -/
def freeD (d : Desc) : Finset (Link3D M4) := linksIn (walkD d) (tcodesD d)

/-- The codes of the links of the walk of an admitted descriptor are the computed codes. -/
theorem map_lcode_walkD {d : Desc} (h : goodD d = true) :
    (walkD d).map (fun s ↦ lcode s.1) = codesD d := by
  obtain ⟨h0, h1, h2, h3, -⟩ := goodD_spec h
  rw [walkD, map_lcode_walkOf, coord_siteOf0 d.c1 d.c2 h0, coord_siteOf1 d.c0 d.c2 h1,
    coord_siteOf2 d.c0 d.c1 h2, map_code_map_moveOfCode h3]
  rfl

/-- The walk of an admitted descriptor is a closed walk from its first site. -/
theorem chained_walkD {d : Desc} (h : goodD d = true) :
    Chained (siteOf d.c0 d.c1 d.c2) (walkD d) (siteOf d.c0 d.c1 d.c2) := by
  obtain ⟨h0, h1, h2, h3, -, h5, -⟩ := goodD_spec h
  have hc := chained_walkOf (d.mvs.map moveOfCode) (siteOf d.c0 d.c1 d.c2)
  have he : endOf (siteOf d.c0 d.c1 d.c2) (d.mvs.map moveOfCode) = siteOf d.c0 d.c1 d.c2 := by
    apply endOf_eq_self_of_endC
    rw [coord_siteOf0 d.c1 d.c2 h0, coord_siteOf1 d.c0 d.c2 h1, coord_siteOf2 d.c0 d.c1 h2,
      map_code_map_moveOfCode h3]
    exact h5
  rw [he] at hc
  exact hc

theorem nodup_links_walkD {d : Desc} (h : goodD d = true) :
    ((walkD d).map Prod.fst).Nodup := by
  obtain ⟨-, -, -, -, -, -, h6, -⟩ := goodD_spec h
  exact nodup_links_of_codes (map_lcode_walkD h) h6

theorem length_walkD (d : Desc) : (walkD d).length = d.mvs.length := by
  rw [walkD, length_walkOf, List.length_map]

theorem walkD_ne_nil {d : Desc} (h : goodD d = true) : walkD d ≠ [] := by
  obtain ⟨-, -, -, -, h4, -⟩ := goodD_spec h
  apply List.ne_nil_of_length_pos
  rw [length_walkD]
  exact h4

/-- A link lies on the walk of an admitted descriptor exactly when its bit is set in the mask of
the codes. -/
theorem mem_walkD_iff_testBit {d : Desc} (h : goodD d = true) (e : Link3D M4) :
    e ∈ (walkD d).map Prod.fst ↔ (maskOf (codesD d)).testBit (lcode e) = true := by
  rw [mem_links_iff (map_lcode_walkD h) e, testBit_maskOf, decide_eq_true_eq]

theorem mutuallyFree_freeD {d : Desc} (h : goodD d = true) : MutuallyFree (freeD d) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h9⟩ := goodD_spec h
  exact mutuallyFree_linksIn (walkD d) h9

theorem freeD_subset {d : Desc} {e : Link3D M4} (he : e ∈ freeD d) :
    e ∈ (walkD d).map Prod.fst := (mem_linksIn.mp he).1

theorem card_freeD {d : Desc} (h : goodD d = true) : (freeD d).card = d.fr.length := by
  obtain ⟨-, -, -, -, -, -, -, h7, h8, -⟩ := goodD_spec h
  rw [freeD, card_linksIn (map_lcode_walkD h) h7 h8, tcodesD, List.length_map]

/-! ## Section 2. The family -/

/-- The 64 sites, by their coordinates. -/
def sites64 : List (ℕ × ℕ × ℕ) :=
  (List.range 4).flatMap fun c0 ↦ (List.range 4).flatMap fun c1 ↦
    (List.range 4).map fun c2 ↦ (c0, c1, c2)

/-- The descriptors of a list of shapes (the codes of the moves with the positions of the free
links) at the 64 sites. -/
def ofShapes (sh : List (List ℕ × List ℕ)) : List Desc :=
  sh.flatMap fun s ↦ sites64.map fun c ↦ ⟨c.1, c.2.1, c.2.2, s.1, s.2⟩

/-- The three shapes of a square. -/
def shapesP : List (List ℕ × List ℕ) :=
  [([0, 2, 1, 3], [0]), ([0, 4, 1, 5], [0]), ([2, 4, 3, 5], [0])]

/-- The forty shapes of a cycle of the length six, each with the positions of a largest set of
its links of which no square holds two. -/
def shapesH : List (List ℕ × List ℕ) :=
  [([0, 0, 2, 1, 1, 3], [0, 1]), ([0, 0, 4, 1, 1, 5], [0, 1]), ([0, 2, 1, 4, 3, 5], [0, 3]),
    ([0, 2, 1, 5, 3, 4], [0, 3]), ([0, 2, 2, 1, 3, 3], [0, 2]), ([0, 2, 4, 1, 5, 3], [0, 2]),
    ([0, 2, 4, 3, 1, 5], [0, 2]), ([0, 2, 5, 1, 4, 3], [0, 2]), ([0, 3, 4, 1, 5, 2], [0, 2]),
    ([0, 3, 4, 2, 1, 5], [0, 2]), ([0, 3, 5, 1, 4, 2], [0, 2]), ([0, 4, 1, 2, 5, 3], [0, 3]),
    ([0, 4, 1, 3, 5, 2], [0, 3]), ([0, 4, 2, 5, 1, 3], [0, 2]), ([0, 4, 4, 1, 5, 5], [0, 2]),
    ([0, 5, 2, 4, 1, 3], [0, 2]), ([2, 2, 4, 3, 3, 5], [0, 1]), ([2, 4, 4, 3, 5, 5], [0, 2]),
    ([0, 2, 4, 1, 3, 5], [0, 2, 4]), ([0, 2, 5, 1, 3, 4], [0, 2, 4]),
    ([0, 3, 4, 1, 2, 5], [0, 2, 4]), ([0, 3, 5, 1, 2, 4], [0, 2, 4]),
    ([0, 0, 0, 2, 0, 3], [0, 1, 2, 4]), ([0, 0, 0, 3, 0, 2], [0, 1, 2, 4]),
    ([0, 0, 0, 4, 0, 5], [0, 1, 2, 4]), ([0, 0, 0, 5, 0, 4], [0, 1, 2, 4]),
    ([0, 0, 2, 0, 0, 3], [0, 1, 3, 4]), ([0, 0, 4, 0, 0, 5], [0, 1, 3, 4]),
    ([0, 2, 1, 2, 2, 2], [1, 3, 4, 5]), ([0, 2, 2, 1, 2, 2], [1, 2, 4, 5]),
    ([0, 2, 2, 2, 1, 2], [1, 2, 3, 5]), ([0, 4, 1, 4, 4, 4], [1, 3, 4, 5]),
    ([0, 4, 4, 1, 4, 4], [1, 2, 4, 5]), ([0, 4, 4, 4, 1, 4], [1, 2, 3, 5]),
    ([2, 2, 2, 4, 2, 5], [0, 1, 2, 4]), ([2, 2, 2, 5, 2, 4], [0, 1, 2, 4]),
    ([2, 2, 4, 2, 2, 5], [0, 1, 3, 4]), ([2, 4, 3, 4, 4, 4], [1, 3, 4, 5]),
    ([2, 4, 4, 3, 4, 4], [1, 2, 4, 5]), ([2, 4, 4, 4, 3, 4], [1, 2, 3, 5])]

/-- The descriptors of the 192 squares. -/
def descsP : List Desc := ofShapes shapesP

/-- The descriptors of the 48 lines around the torus: each from a site with the coordinate zero
along the line. -/
def descsL : List Desc :=
  ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨0, u, v, [0, 0, 0, 0], [0, 1, 2, 3]⟩ : Desc)) ++
    (((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
        (⟨u, 0, v, [2, 2, 2, 2], [0, 1, 2, 3]⟩ : Desc)) ++
      ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
        (⟨u, v, 0, [4, 4, 4, 4], [0, 1, 2, 3]⟩ : Desc)))

/-- The descriptors of the 2560 cycles of the length six. -/
def descsH : List Desc := ofShapes shapesH

/-- The descriptors of the family: the squares, the lines, the cycles of the length six. -/
def descs : List Desc := descsP ++ (descsL ++ descsH)

theorem length_descsP : descsP.length = 192 := by decide +kernel

theorem length_descsL : descsL.length = 48 := by decide +kernel

theorem length_descsH : descsH.length = 2560 := by decide +kernel

theorem length_descs : descs.length = 2800 := by
  rw [descs, List.length_append, List.length_append, length_descsP, length_descsL,
    length_descsH]

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the admission of the 192 squares
theorem descsP_good : descsP.all goodD = true := by decide +kernel

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the admission of the 48 lines
theorem descsL_good : descsL.all goodD = true := by decide +kernel

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the admission of the 2560 cycles of the length six
theorem descsH_good : descsH.all goodD = true := by decide +kernel

theorem descs_good : descs.all goodD = true := by
  rw [descs, List.all_append, List.all_append, descsP_good, descsL_good, descsH_good]
  rfl

theorem good_of_mem {d : Desc} (hd : d ∈ descs) : goodD d = true :=
  List.all_eq_true.mp descs_good d hd

theorem mem_descs_of_mem_descsP {d : Desc} (hd : d ∈ descsP) : d ∈ descs :=
  List.mem_append.mpr (Or.inl hd)

theorem mem_descs_of_mem_descsL {d : Desc} (hd : d ∈ descsL) : d ∈ descs :=
  List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hd)))

theorem mem_descs_of_mem_descsH {d : Desc} (hd : d ∈ descsH) : d ∈ descs :=
  List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hd)))

/-- The shapes of the squares, as one truth value. -/
theorem descsP_shape : descsP.all (fun d ↦
    (d.mvs == [0, 2, 1, 3] || (d.mvs == [0, 4, 1, 5] || d.mvs == [2, 4, 3, 5])) &&
      d.fr.length == 1) = true := by
  decide +kernel

/-- The lines have four links, all free. -/
theorem descsL_shape : descsL.all (fun d ↦ d.mvs.length == 4 && d.fr.length == 4) = true := by
  decide +kernel

/-- The cycles of the length six have six links, of which two, three or four are free. -/
theorem descsH_shape : descsH.all (fun d ↦
    d.mvs.length == 6 && (d.fr.length == 2 || (d.fr.length == 3 || d.fr.length == 4))) =
      true := by
  decide +kernel

theorem count_descsH_two : (descsH.filter fun d ↦ d.fr.length == 2).length = 1152 := by
  decide +kernel

theorem count_descsH_three : (descsH.filter fun d ↦ d.fr.length == 3).length = 256 := by
  decide +kernel

theorem count_descsH_four : (descsH.filter fun d ↦ d.fr.length == 4).length = 1152 := by
  decide +kernel

/-! ## Section 3. Different sets of links -/

/-- Merge of two lists of numbers, with a number of steps. -/
def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

theorem mergeF_perm : ∀ (f : ℕ) (xs ys : List ℕ), (mergeF f xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => List.Perm.refl _
  | _ + 1, x :: xs, [] => by
      rw [mergeF, List.append_nil]
  | f + 1, x :: xs, y :: ys => by
      rw [mergeF]
      split_ifs
      · exact (mergeF_perm f xs (y :: ys)).cons x
      · exact ((mergeF_perm f (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- The members of a list at its even and at its odd places. -/
def splitAlt : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: l => (a :: (splitAlt l).1, b :: (splitAlt l).2)

theorem splitAlt_perm : ∀ l : List ℕ, l.Perm ((splitAlt l).1 ++ (splitAlt l).2)
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: l => by
      have h : (b :: l).Perm ((splitAlt l).1 ++ b :: (splitAlt l).2) :=
        ((splitAlt_perm l).cons b).trans List.perm_middle.symm
      exact h.cons a

/-- A sort of a list of numbers by merging, with a number of rounds. -/
def msortF : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | f + 1, a :: b :: l =>
      mergeF (l.length + 2) (msortF f (splitAlt (a :: b :: l)).1)
        (msortF f (splitAlt (a :: b :: l)).2)

/-- The sort returns its list in another order, whatever the number of rounds. -/
theorem msortF_perm : ∀ (f : ℕ) (l : List ℕ), (msortF f l).Perm l
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => List.Perm.refl _
  | f + 1, a :: b :: l => by
      rw [msortF]
      exact ((mergeF_perm _ _ _).trans
        ((msortF_perm f _).append (msortF_perm f _))).trans (splitAlt_perm (a :: b :: l)).symm

/-- Every member of a list of numbers is under the next, as a truth value. -/
def incB : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a < b) && incB (b :: l)

theorem pairwise_of_incB : ∀ {l : List ℕ}, incB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
      have h2 : (decide (a < b) && incB (b :: l)) = true := h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h2
      have ih := pairwise_of_incB h2.2
      refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, ih⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h2.1
      · exact lt_trans h2.1 ((List.pairwise_cons.mp ih).1 c hc')

/-- A list of numbers whose sort is increasing has no repeated member. -/
theorem nodup_of_incB_msortF {f : ℕ} {l : List ℕ} (h : incB (msortF f l) = true) : l.Nodup :=
  (msortF_perm f l).nodup_iff.mp ((pairwise_of_incB h).imp fun hab ↦ ne_of_lt hab)

/-- The mask of the codes of the links of a descriptor. -/
def maskD (d : Desc) : ℕ := maskOf (codesD d)

set_option maxHeartbeats 4000000 in
-- the kernel sorts the 2800 masks and reads them in increasing order
theorem descs_masks_sorted : incB (msortF 13 (descs.map maskD)) = true := by decide +kernel

/-- The masks of the members of the family are different. -/
theorem descs_masks_nodup : (descs.map maskD).Nodup := nodup_of_incB_msortF descs_masks_sorted

/-- Two admitted descriptors whose walks have one set of links have one mask. -/
theorem maskD_eq_of_linkSet_eq {d d' : Desc} (hg : goodD d = true) (hg' : goodD d' = true)
    (h : linkSet (walkD d) = linkSet (walkD d')) : maskD d = maskD d' := by
  apply Nat.eq_of_testBit_eq
  intro c
  rw [maskD, maskD, testBit_maskOf, testBit_maskOf]
  have key : ∀ {a b : Desc}, goodD a = true → goodD b = true →
      linkSet (walkD a) = linkSet (walkD b) → c ∈ codesD a → c ∈ codesD b := by
    intro a b ha hb hab hc
    rw [← map_lcode_walkD ha] at hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    have h1 : s.1 ∈ linkSet (walkD a) := List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
    rw [hab] at h1
    exact (mem_links_iff (map_lcode_walkD hb) s.1).mp (List.mem_toFinset.mp h1)
  exact decide_eq_decide.mpr ⟨key hg hg' h, key hg' hg h.symm⟩

/-- **No two members of the family have the same set of links.** -/
theorem descs_pairwise :
    descs.Pairwise fun d d' ↦ linkSet (walkD d) ≠ linkSet (walkD d') := by
  have h : descs.Pairwise fun d d' ↦ maskD d ≠ maskD d' := List.pairwise_map.mp descs_masks_nodup
  refine h.imp_of_mem ?_
  intro d d' hd hd' hne heq
  exact hne (maskD_eq_of_linkSet_eq (good_of_mem hd) (good_of_mem hd') heq)

/-- The walks of the family. -/
def fam : List (List (Step M4)) := descs.map walkD

theorem length_fam : fam.length = 2800 := by
  rw [fam, List.length_map, length_descs]

/-- The walks of the family are different. -/
theorem fam_nodup : fam.Nodup := by
  change (descs.map walkD).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  refine descs_pairwise.imp ?_
  intro d d' hdd heq
  exact hdd (by rw [heq])

/-! ## Section 4. The squares -/

/-- The axes of the square of a descriptor of the first kind. -/
def axesD (d : Desc) : { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } :=
  if d.mvs = [0, 2, 1, 3] then ⟨(0, 1), by decide⟩
  else if d.mvs = [0, 4, 1, 5] then ⟨(0, 2), by decide⟩
  else ⟨(1, 2), by decide⟩

/-- The square of a descriptor of the first kind. -/
def plaqD (d : Desc) : Plaquette3D M4 := (siteOf d.c0 d.c1 d.c2, axesD d)

theorem mvs_of_mem_descsP {d : Desc} (hd : d ∈ descsP) :
    d.mvs = [0, 2, 1, 3] ∨ d.mvs = [0, 4, 1, 5] ∨ d.mvs = [2, 4, 3, 5] := by
  have h := List.all_eq_true.mp descsP_shape d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1

/-- The walk of a descriptor of the first kind is the walk around its square. -/
theorem walkD_of_mem_descsP {d : Desc} (hd : d ∈ descsP) :
    walkD d = walkOf (siteOf d.c0 d.c1 d.c2)
      [((axesD d).1.1, false), ((axesD d).1.2, false), ((axesD d).1.1, true),
        ((axesD d).1.2, true)] := by
  rcases mvs_of_mem_descsP hd with h | h | h
  · have e : axesD d = ⟨(0, 1), by decide⟩ := by simp [axesD, h]
    rw [walkD, h, e]
    rfl
  · have e : axesD d = ⟨(0, 2), by decide⟩ := by simp [axesD, h]
    rw [walkD, h, e]
    rfl
  · have e : axesD d = ⟨(1, 2), by decide⟩ := by simp [axesD, h]
    rw [walkD, h, e]
    rfl

/-- **The member along the walk of a descriptor of the first kind is the holonomy of its
square.** -/
theorem walkVal_walkD_of_mem_descsP {G : Type*} [Group G] {d : Desc} (hd : d ∈ descsP)
    (V : Link3D M4 → G) : walkVal (walkD d) V = plaquetteHolonomy3D V (plaqD d) := by
  rw [walkD_of_mem_descsP hd]
  exact walkVal_walkOf_square (siteOf d.c0 d.c1 d.c2) (axesD d).1.1 (axesD d).1.2 (axesD d).2 V

/-- The links of the walk of a descriptor of the first kind are the four links of its square, in
their order. -/
theorem links_walkD_of_mem_descsP {d : Desc} (hd : d ∈ descsP) :
    (walkD d).map Prod.fst =
      [plaqLinks3D (plaqD d) 0, plaqLinks3D (plaqD d) 1, plaqLinks3D (plaqD d) 2,
        plaqLinks3D (plaqD d) 3] := by
  rw [walkD_of_mem_descsP hd]
  exact links_walkOf_square (siteOf d.c0 d.c1 d.c2) (axesD d).1.1 (axesD d).1.2 (axesD d).2

end

end Aperanton.CyclesFourSixOnTheTorus4D
