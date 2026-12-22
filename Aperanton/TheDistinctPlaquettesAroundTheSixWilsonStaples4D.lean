/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D

/-!
# Counting the plaquettes around a Wilson star

A signed step specifies a link from either of its ends. Record the
lower corner and ordered axes of each plaquette. For the time
plaquettes of the three-direction paths exchange the first two
directions. For the space plaquettes exchange the last two.

The list of lower corners with their axes is checked in the kernel.
Its evaluation on any function of a plaquette is the path cost.
-/

namespace Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D

open Finset
open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D

set_option autoImplicit false

structure Tile where
  t : ℤ
  p : P
  a : Fin 4
  b : Fin 4

def bottom (i : Arm) : P := if i.2 then 0 else step i

def vertical (t : ℤ) (p : P) (i : Arm) : Tile :=
  ⟨t, p + bottom i, 0, i.1.succ⟩

def horizontal (t : ℤ) (p : P) (i j : Arm) : Tile :=
  ⟨t, p + bottom i + bottom j, min i.1.succ j.1.succ, max i.1.succ j.1.succ⟩

theorem horizontal_swap (t : ℤ) (p : P) (i j : Arm) :
    horizontal t p i j = horizontal t p j i := by
  unfold horizontal
  rw [add_right_comm,min_comm,max_comm]

def arms : List Arm :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

def adj (i : Arm) := arms.filter (fun j ↦ j.1 != i.1)

def triad (i j : Arm) := (adj i).filter (fun k ↦ k.1 != j.1)

def post (i : Arm) := [vertical 0 0 i, vertical 0 (step i) i,
  vertical (-1) 0 i, vertical 1 0 i]

def turns (i j : Arm) := [vertical 0 (step i) j, vertical 0 (step i + step j) i,
  vertical 0 (step i + step i) j, horizontal 0 (step i) j i, horizontal 1 (step i) j i,
  vertical (-1) (step i) j, vertical 1 (step i) j] ++
  if i.1 < j.1 then [horizontal 0 0 i j, horizontal 1 0 i j,
    horizontal (-1) 0 i j, horizontal 2 0 i j] else []

def turns3 (i j k : Arm) :=
  (if i.1 < j.1 then [vertical 0 (step i + step j) k] else []) ++
  (if j.1 < k.1 then [horizontal 0 (step i) j k, horizontal 1 (step i) j k] else [])

def tiles : List Tile := arms.flatMap fun i ↦
  post i ++ (adj i).flatMap fun j ↦ turns i j ++ (triad i j).flatMap (turns3 i j)

def code (q : Tile) : ℕ :=
  ((((q.t + 2).toNat * 8 + (q.p 0 + 3).toNat) * 8 + (q.p 1 + 3).toNat) * 8 +
    (q.p 2 + 3).toNat) * 16 + q.a.val * 4 + q.b.val

def inside (q : Tile) : Bool := decide
  (q.a < q.b ∧ -1 ≤ q.t ∧ q.t ≤ 2 ∧ ∀ i, -2 ≤ q.p i ∧ q.p i ≤ 2)

set_option maxRecDepth 8000 in
theorem tile_count : tiles.length = 312 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Evaluate the coordinate inequalities at all 312 entries.
theorem valid : tiles.all inside = true := by decide +kernel

def bucket (n m : ℕ) : Bool := (m / 2 ^ n) % 2 == 0

def ordered (l : List ℕ) : ℕ → List ℕ
  | 0 => l
  | n+1 =>
    let u := ordered l n
    u.filter (bucket n) ++ u.filter (fun m ↦ !bucket n m)

theorem reorder (l : List ℕ) (n : ℕ) : (ordered l n).Perm l := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (List.filter_append_perm (bucket n) (ordered l n)).trans ih

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Sort the labels by sixteen binary digits and check each successive pair.
theorem strict : (ordered (tiles.map code) 16).IsChain (· < ·) := by
  decide +kernel

theorem distinct : tiles.Nodup := by
  apply List.Nodup.of_map code
  apply (reorder (tiles.map code) 16).nodup_iff.mp
  exact (List.isChain_iff_pairwise.mp strict).imp (fun h ↦ h.ne)

def patch : Finset Tile := ⟨tiles,distinct⟩

theorem patch_card : patch.card = 312 := tile_count

theorem patch_spec {q : Tile} (hq : q ∈ patch) :
    q.a < q.b ∧ -1 ≤ q.t ∧ q.t ≤ 2 ∧ ∀ i, -2 ≤ q.p i ∧ q.p i ≤ 2 := by
  exact of_decide_eq_true (List.all_eq_true.mp valid q hq)

noncomputable section

theorem adj_valid (i : Arm) : (adj i).Nodup ∧ (adj i).toFinset = near i := by
  revert i
  decide

theorem triad_valid (i j : Arm) :
    (triad i j).Nodup ∧ (triad i j).toFinset = across i j := by
  revert i j
  decide

theorem arms_valid : arms.Nodup ∧ arms.toFinset = univ := by decide

def value (f : Tile → ℝ) (l : List Tile) : ℝ := (l.map f).sum

theorem value_append (f : Tile → ℝ) (l r : List Tile) :
    value f (l ++ r) = value f l + value f r := by simp [value]

theorem value_bind (f : Tile → ℝ) (l : List Arm) (g : Arm → List Tile) :
    value f (l.flatMap g) = (l.map fun i ↦ value f (g i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,value_append,ih,List.map_cons,List.sum_cons]

theorem value_arms (f : Tile → ℝ) (g : Arm → List Tile) :
    value f (arms.flatMap g) = ∑ i, value f (g i) := by
  rw [value_bind,← List.sum_toFinset _ arms_valid.1,arms_valid.2]

theorem value_adj (f : Tile → ℝ) (i : Arm) (g : Arm → List Tile) :
    value f ((adj i).flatMap g) = ∑ j ∈ near i, value f (g j) := by
  rw [value_bind,← List.sum_toFinset _ (adj_valid i).1,(adj_valid i).2]

theorem value_triad (f : Tile → ℝ) (i j : Arm) (g : Arm → List Tile) :
    value f ((triad i j).flatMap g) = ∑ k ∈ across i j, value f (g k) := by
  rw [value_bind,← List.sum_toFinset _ (triad_valid i j).1,(triad_valid i j).2]

def forward (F : Arm → Arm → ℝ) (i j : Arm) :=
  if i.1 < j.1 then F i j else 0

theorem half_pair (F : Arm → Arm → ℝ) (hs : ∀ i j, F j i = F i j)
    (i j : Arm) (h : j ∈ near i) :
    forward F i j + forward F j i = F i j := by
  unfold forward
  rw [hs i j]
  rcases lt_or_gt_of_ne ((near_mem i j).mp h) with h' | h'
  · rw [ite_eq_right (not_lt.mpr h'.le),ite_eq_left h',zero_add]
  · rw [ite_eq_left h',ite_eq_right (not_lt.mpr h'.le),add_zero]

theorem half_edges (F : Arm → Arm → ℝ) (hs : ∀ i j, F j i = F i j) :
    (∑ i, ∑ j ∈ near i, forward F i j) = 1 / 2 * ∑ i, ∑ j ∈ near i, F i j := by
  have e : (∑ i, ∑ j ∈ near i, (forward F i j + forward F j i)) =
      ∑ i, ∑ j ∈ near i, F i j :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ half_pair F hs i j hj
  simp only [sum_add_distrib,reverse_sum (forward F)] at e
  linarith only [e]

theorem half_ring (F : Arm → Arm → ℝ) (hs : ∀ i j, F j i = F i j) (i : Arm) :
    (∑ j ∈ near i, ∑ k ∈ across i j, forward F j k) =
    1 / 2 * ∑ j ∈ near i, ∑ k ∈ across i j, F j k := by
  have e : (∑ j ∈ near i, ∑ k ∈ across i j, (forward F j k + forward F k j)) =
      ∑ j ∈ near i, ∑ k ∈ across i j, F j k :=
    sum_congr rfl fun j _ ↦ sum_congr rfl fun k hk ↦
      half_pair F hs j k (mem_inter.mp hk).2
  simp only [sum_add_distrib,around_reverse (forward F) i] at e
  linarith only [e]

variable (f : Tile → ℝ)

def vt : TimeCost := fun t p i ↦ f (vertical t p i)
def hz : SpaceCost := fun t p i j ↦ f (horizontal t p i j)

theorem level_sym (t : ℤ) (p : P) (i j : Arm) : hz f t p j i = hz f t p i j :=
  congrArg f (horizontal_swap t p j i)

theorem base_sym (i j : Arm) : baseFaces (hz f) j i = baseFaces (hz f) i j := by
  unfold baseFaces
  rw [level_sym f 0 0 i j,level_sym f 1 0 i j,level_sym f (-1) 0 i j,level_sym f 2 0 i j]

def outerV (i j : Arm) := ∑ k ∈ across i j, vt f 0 (step i + step j) k

def outerH (i j k : Arm) := hz f 0 (step i) j k + hz f 1 (step i) j k

theorem outerV_sym (i j : Arm) : outerV f j i = outerV f i j := by
  unfold outerV across
  rw [add_comm,inter_comm]

theorem outerH_sym (i j k : Arm) : outerH f i k j = outerH f i j k := by
  unfold outerH
  rw [level_sym f 0 _ j k, level_sym f 1 _ j k]

theorem post_value (i : Arm) :
    value f (post i) = vt f 0 0 i + radial (vt f) i := by
  simp only [post, value, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,radial,vt]
  ring

theorem turns_value (i j : Arm) :
    value f (turns i j) = corner (vt f) (hz f) i j + outerSides (vt f) i j +
      forward (baseFaces (hz f)) i j := by
  by_cases h : i.1 < j.1 <;>
    simp only [turns,h, ite_true,ite_false,value_append,forward,corner,outerSides,baseFaces] <;>
    simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,vt,hz] <;> ring

theorem turns3_value (i j k : Arm) :
    value f (turns3 i j k) = (if i.1 < j.1 then vt f 0 (step i + step j) k else 0) +
      forward (outerH f i) j k := by
  unfold turns3
  rw [value_append]
  congr 1
  · split <;> simp [value,vt]
  · unfold forward
    split <;> simp [value,outerH,hz]

theorem turns3_sum (i j : Arm) :
    (∑ k ∈ across i j, value f (turns3 i j k)) =
      forward (outerV f) i j + ∑ k ∈ across i j, forward (outerH f i) j k := by
  simp only [turns3_value, sum_add_distrib]
  unfold forward outerV
  split <;> simp_all only [sum_const_zero]

theorem turns3_total :
    (∑ i, ∑ j ∈ near i, ∑ k ∈ across i j, value f (turns3 i j k)) =
       ∑ i, 1 / 2 * ∑ j ∈ near i, ∑ k ∈ across i j, triple (vt f) (hz f) i j k := by
  simp only [turns3_sum, sum_add_distrib,half_edges _ (outerV_sym f),
    half_ring (outerH f _) (outerH_sym f _)]
  simp only [outerV,outerH,triple,sum_add_distrib,← mul_sum]
  ring

theorem eval_patch : (∑ q ∈ patch, f q) = bill (vt f) (hz f) := by
  change value f tiles = _
  unfold tiles
  simp only [value_arms,value_append,value_adj,value_triad]
  have he := turns3_total f
  simp only [post_value,turns_value,sum_add_distrib,half_edges _ (base_sym f),he]
  simp only [bill,row,sum_add_distrib]
  ring

end
end Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D
