/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoAlternatingTriplesOfTheSkewWilsonHexagonsAtEveryTranslatedCut4D

/-!
# The cost table on the translated torus

Work relative to the start of the skew descriptor. The two-face
tag records all seven links including the removed hinge. A positive
charge for a reverse entry is included only if the skew reads that
hinge. The two ways of taking the signed difference give just one
price. The table includes each spatial base and both wrap seams.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.SkewTable
open Aperanton.BondMoveDecimation4D (Plane3)
open Aperanton.LatticeGaugeModel4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairsOfOnePlane4D (plc plc' fwd fwd_trP common_link far_sides nodup_sites)
open Aperanton.PairsOfTwoPlanes4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP candSquare_trL)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.WilsonHaarContraction4D.SkewFrame hiding shifted
open Aperanton.WilsonHaarContraction4D.HingePrediction (boundary)
open Aperanton.WilsonHaarContraction4D.TwoReturns (Pack)
open private sides shifted from
  Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D
open private far_other from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "P" => Plaquette3D Λ
abbrev Strip := ((P × Bool) ⊕ Corner)

def pack : Strip → Pack
  | .inl r => ⟨r.1,fwd r.1 r.2,plc r.2,plc' r.2,across (plc' r.2),common_link r.1 r.2,
      fun j hj ↦ (far_sides r.1 r.2 j hj).1,nodup_sites r.1 r.2,
      far_other (far_sides r.1 r.2 _ (across_ne _)),across_ne _⟩
  | .inr r => ⟨_,_,_,_,_,corner_common r,corner_disjoint r,corner_sites r,
      far_other (corner_far r),across_ne _⟩

theorem pack_index (z : Strip) :
    TwoReturns.index (pack z) = StripCover.index z := by cases z <;> rfl

def along : Strip → Bool
  | .inl _ => true
  | .inr _ => false

def move (v : V) (z : Strip) := shifted v z

theorem move_inj (v : V) : Function.Injective (move v) := by
  apply Function.LeftInverse.injective (g := move (-v))
  intro z
  cases z <;> simp [move,shifted,trP,trL]

def hinge (a : Pack) := plaqLinks3D a.p a.i
def three (p : P) (i : Fin 4) := someLinks p (othersOf i)
def visible (a : Pack) := three a.p a.i ++ three a.q a.j
def both (a : Pack) := boundary a.p ++ boundary a.q
def face (q : P) (j : Fin 4) (h : Bool) := if h then three q j else boundary q
def refresh (p : P) (i : Fin 4) (q : P) (j : Fin 4) :=
  three p i ++ [plaqLinks3D q (across j)]

theorem coordinates (v : V) (z : Strip) :
    let a := pack z
    let b := pack (move v z)
    b.p = trP v a.p ∧ b.q = trP v a.q ∧ b.i = a.i ∧ b.j = a.j ∧
      along (move v z) = along z := by
  cases z with
  | inl x => exact ⟨rfl,fwd_trP v x.1 x.2,rfl,rfl,rfl⟩
  | inr x =>
    exact ⟨candSquare_trL v x.1 (dirOne x.1.2,x.2.1),
      candSquare_trL v x.1 (dirTwo x.1.2,x.2.2),rfl,rfl,rfl⟩

def covered (ms : List ℕ) (a : Pack) := (bits (loop ms) &&& bits (visible a)) == 0
def reads (ms : List ℕ) (a : Pack) := (bits (loop ms)).testBit (lcode (hinge a))

def tariff (ms : List ℕ) (h : Bool) (p : P) (i : Fin 4) (q : P) (j : Fin 4) :=
  HingeTariff.two h (size ms (bits (refresh p i q j))) (size ms (bits (face q j h)))

abbrev positive (ms : List ℕ) (h : Bool) (p : P) (i : Fin 4) (q : P) (j : Fin 4) :=
  (0 < size ms (bits (refresh p i q j))) ∧ (0 < size ms (bits (face q j h)))

abbrev ready (ms : List ℕ) (z : Strip) : Prop :=
  let a := pack z
  let h := reads ms a
  positive ms h a.p a.i a.q a.j ∧ positive ms h a.q a.j a.p a.i ∧
    ((along z && !h) = true → 0 < size ms (bits (both a)))

def fee (ms : List ℕ) (z : Strip) : ℕ :=
  let a := pack z
  let h := reads ms a
  let v := min (tariff ms h a.p a.i a.q a.j) (tariff ms h a.q a.j a.p a.i)
  if along z && !h then min v (HingeTariff.planar (size ms (bits (both a)))) else v

def entry (ms : List ℕ) (z : Strip) :=
  let a := pack z
  if covered ms a then
    if ready ms z then
      if reads ms a then 2 * fee ms z else fee ms z
    else 1000000000
  else 0

def atSite (x : V) : List Strip :=
  let pl : List Plane3 := [⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩]
  let bs := [false,true]
  (pl.flatMap fun p ↦ bs.map fun b ↦ Sum.inl ((x,p),b)) ++
    ([0,1,2].flatMap fun i ↦ bs.flatMap fun b ↦ bs.map fun c ↦ Sum.inr ((x,i),b,c))

def allTags : List Strip :=
  sites64.flatMap fun c ↦ atSite (siteOf c.1 c.2.1 c.2.2)

theorem full (z : Strip) : z ∈ allTags := by
  have h (x : V) : siteOf (x 0).val (x 1).val (x 2).val = x := by
    funext i
    fin_cases i <;> simp [siteOf]
  have site (x : V) : ((x 0).val,(x 1).val,(x 2).val) ∈ sites64 :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (x 0).val_lt,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr (x 1).val_lt,List.mem_map.mpr ⟨_,List.mem_range.mpr (x 2).val_lt,rfl⟩⟩⟩
  cases z with
  | inl z =>
    refine List.mem_flatMap.mpr ⟨_,site z.1.1,?_⟩
    dsimp only
    rw [h]
    unfold atSite
    dsimp only
    rw [List.mem_append]
    refine .inl ?_
    rw [List.mem_flatMap]
    refine ⟨z.1.2,?_,?_⟩
    · exact (show ∀ p : Plane3, p ∈ [⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,
        ⟨(1,2),by decide⟩] by decide) _
    rw [List.mem_map]
    exact ⟨z.2,(show ∀ b : Bool, b ∈ [false,true] by decide) _,rfl⟩
  | inr z =>
    refine List.mem_flatMap.mpr ⟨_,site z.1.1,?_⟩
    dsimp only
    rw [h]
    have hb : ∀ b : Bool, b ∈ [false,true] := by decide
    unfold atSite
    dsimp only
    rw [List.mem_append]
    refine .inr ?_
    rw [List.mem_flatMap]
    refine ⟨z.1.2,(show ∀ i : Fin 3, i ∈ [0,1,2] by decide) _,?_⟩
    rw [List.mem_flatMap]
    refine ⟨z.2.1,hb _,?_⟩
    rw [List.mem_map]
    exact ⟨z.2.2,hb _,rfl⟩

private theorem image_bound {α : Type} [DecidableEq α] (f : α → ℕ) (l : List α) :
    ∑ z ∈ l.toFinset, f z ≤ (l.map f).sum := by
  classical
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : x ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    rw [Finset.sum_insert h]
    exact Nat.add_le_add_left ih _

set_option maxHeartbeats 160000000 in
-- Evaluate the translated support and update predicates on the full list.
theorem table :
    skewShapes.all (fun p ↦ (allTags.map (entry p.1)).sum == 727804410) = true := by
  decide +kernel

theorem row {ms : List ℕ} {fr : List ℕ} (h : (ms, fr) ∈ skewShapes) :
    (∑ z : Strip, entry ms z) ≤ 727804410 := by
  classical
  have ht := List.all_eq_true.mp table (ms,fr) h
  change ((allTags.map (entry ms)).sum == 727804410) = true at ht
  have he := beq_iff_eq.mp ht
  have hu : allTags.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun z ↦ List.mem_toFinset.mpr (full z)
  have h' := image_bound (entry ms) allTags
  rwa [hu,he] at h'

theorem funded {ms : List ℕ} {fr : List ℕ} (h : (ms, fr) ∈ skewShapes)
    {z : Strip} (hc : covered ms (pack z) = true) :
    ready ms z := by
  have hb := (Finset.single_le_sum (s := Finset.univ) (f := entry ms)
    (fun z _ ↦ Nat.zero_le _) (Finset.mem_univ z)).trans (row h)
  by_contra hr
  simp [entry,hc,hr] at hb

end
end Aperanton.WilsonHaarContraction4D.SkewTable
