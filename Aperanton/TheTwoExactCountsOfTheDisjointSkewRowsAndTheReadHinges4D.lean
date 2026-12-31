/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThePriceOfAllDisjointSkewHexagonsAgainstBothWilsonStripOrientations4D

/-!
# Multiplicity of the skew and strip entries in the directed Wilson remainder

The forward count uses disjoint visible supports. In the reverse direction
only a read of the removed hinge remains. The retained index is the pair of
assignments. Neither the choice of one of two faces nor the two different
prediction sets is an extra term of the charge.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.SkewCensus
open Aperanton.LatticeGaugeModel4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.SkewFrame (origin picked loop bit bits skewShapes)
open Aperanton.WilsonHaarContraction4D.SkewTable
open Aperanton.WilsonHaarContraction4D.SkewCost (in_loop covered_row read_iff)
open Aperanton.WilsonHaarContraction4D.HingeRows
  (forwardSet reverseSet directed no_duplicate skewRows)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.DisjointSkew (rel injective)
open Aperanton.WilsonHaarContraction4D.TwoReturns (Pack)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)
open Aperanton.ThreeAndTwoLinksOfASquare4D (mem_othersOf)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk sideOrder_props)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_not_mem)
open private strip_size from Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private chooseTag from Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11

theorem strip_card : Fintype.card Strip = 1152 := by
  rw [Fintype.card_sum,Aperanton.PairsOfOnePlane4D.card_pairs,
    Aperanton.PairsOfTwoPlanes4D.card_corners]

private theorem all_once : allTags.Nodup := by
  classical
  have he : allTags.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun z ↦ List.mem_toFinset.mpr (full z)
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (allTags : Multiset Strip))).mp
  change allTags.toFinset.card = allTags.length
  rw [he,Finset.card_univ,strip_card]
  decide +kernel

theorem translates [DecidableEq Strip] (d : Desc) : signedStrip.image (rel d) = Finset.univ := by
  classical
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (injective d),signedStrip_eq,strip_card]
  exact strip_size

set_option maxHeartbeats 8000000 in
-- Count the periodic images using the literal six-step and face lists.
theorem skew_card : skewRows.card = 256 := by
  have hn : ((sixAt 3).map J).Nodup := by
    apply List.Nodup.sublist _ WholeSixCheck.nodup_six
    exact List.Sublist.map J List.filter_sublist
  rw [skewRows,keys,List.toFinset_card_of_nodup hn,List.length_map]
  decide +kernel

private theorem moved_visible {x : E} {a : Pack} (hx : x ∈ support (TwoReturns.index a))
    (v : V) (b : Pack) (hp : b.p = trP v a.p) (hq : b.q = trP v a.q)
    (hi : b.i = a.i) (hj : b.j = a.j) : trL v x ∈ visible b := by
  have hu : x ∈ (Aperanton.SixLinksRoundTwoSquares4D.sixWalk a.p a.i a.q a.j).map Prod.fst := by
    by_contra h
    have hv : (TwoReturns.index a x : ℕ) = 0 := walkChoice_val_of_not_mem h
    have hn := (Finset.mem_filter.mp hx).2
    omega
  rw [mem_map_fst_sixWalk] at hu
  rw [visible,hp,hq,hi,hj,List.mem_append]
  rcases hu with h|h
  · obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp h
    have ht : k ≠ a.i := fun h' ↦ (sideOrder_props a.i).2.2 (h' ▸ hk)
    exact .inl (mem_someLinks.mpr ⟨k,(mem_othersOf _ _).mpr ht,plaqLinks3D_trP v _ _⟩)
  obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp h
  have ht : k ≠ a.j := fun h' ↦ (sideOrder_props a.j).2.2 (h' ▸ hk)
  exact .inr (mem_someLinks.mpr ⟨k,(mem_othersOf _ _).mpr ht,plaqLinks3D_trP v _ _⟩)

theorem disjoint_iff (d : Desc) (z : Strip) :
    Disjoint (support (J d)) (support (TwoReturns.index (pack z))) ↔
      covered d.mvs (pack (move (-origin d) z)) = true := by
  refine ⟨covered_row,fun h ↦ Finset.disjoint_left.mpr ?_⟩
  intro e he he'
  obtain ⟨hp,hq,hi,hj,_⟩ := coordinates (-origin d) z
  have h₁ := (bit _ _).mpr ((in_loop d e).mpr he)
  have h₂ := (bit _ _).mpr (moved_visible he' _ _ hp hq hi hj)
  unfold covered at h
  have h₃ := congrArg (fun n : ℕ ↦ n.testBit (lcode (trL (-origin d) e))) (beq_iff_eq.mp h)
  simp [h₁,h₂] at h₃

def tally (rev : Bool) (ms : List ℕ) (z : Strip) : ℕ :=
  if covered ms (pack z) then
    if rev then (if reads ms (pack z) then 1 else 0) else 1
  else 0

set_option maxHeartbeats 70000000 in
-- Count the periodic images using the literal six-step and face lists.
theorem by_shape : skewShapes.all (fun p ↦
    ((allTags.map (tally false p.1)).sum == 990) &&
    ((allTags.map (tally true p.1)).sum == 6)) = true := by decide +kernel

private theorem per_shape {d : Desc} (hd : d ∈ sixAt 3) (rev : Bool) :
    (∑ s ∈ signedStrip, tally rev d.mvs (rel d s)) = if rev then 6 else 990 := by
  classical
  have h := List.all_eq_true.mp by_shape (d.mvs,d.fr) (picked hd)
  rw [Bool.and_eq_true] at h
  have he : allTags.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun z ↦ List.mem_toFinset.mpr (full z)
  rw [← Finset.sum_image (f := tally rev d.mvs) (injective d),translates,
    ← he,List.sum_toFinset _ all_once]
  cases rev
  · exact beq_iff_eq.mp h.1
  · exact beq_iff_eq.mp h.2

private theorem total (rev : Bool) :
    (∑ p ∈ forwardSet, if rev then
        (if HingeRows.hinge p.2 ∈ support p.1 then (1:ℕ) else 0)
      else 1) = 256 * (if rev then 6 else 990) := by
  classical
  rw [forwardSet,Finset.sum_filter,Finset.sum_product]
  have h : (∑ _k ∈ skewRows, if rev then (6:ℕ) else 990) =
      256 * (if rev then 6 else 990) := by rw [Finset.sum_const,skew_card,smul_eq_mul]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  refine Eq.trans ?_ (per_shape hd rev)
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have he : s = TwoReturns.index (pack (chooseTag s)) := by
    rw [pack_index]
    rw [signedStrip_eq] at hs
    rw [chooseTag,dite_eq_left hs]
    exact Classical.choose_spec (StripCover.covered hs)
  have hh : HingeRows.hinge s = hinge (pack (chooseTag s)) := by
    unfold HingeRows.hinge
    cases chooseTag s <;> rfl
  have he' : Disjoint (support (J d)) (support s) ↔
      covered d.mvs (pack (rel d s)) = true := by
    refine Iff.trans ?_ (disjoint_iff d (chooseTag s))
    exact iff_of_eq (congrArg (fun a ↦ Disjoint (support (J d)) (support a)) he)
  rw [tally]
  by_cases hc : Disjoint (support (J d)) (support s)
  · rw [ite_eq_left hc,ite_eq_left (he'.mp hc),hh,rel]
    by_cases hhit : hinge (pack (chooseTag s)) ∈ support (J d)
    · rw [ite_eq_left hhit,ite_eq_left ((read_iff d _).mpr hhit)]
    rw [ite_eq_right hhit,ite_eq_right (mt (read_iff d _).mp hhit)]
  rw [ite_eq_right hc,ite_eq_right (mt he'.mpr hc)]

private theorem tally_card {α : Type} [DecidableEq α] (S : Finset (α × α)) (p : α × α → Prop)
    [DecidablePred p]
    (h : ∀ rev : Bool, (∑ a ∈ S, if rev then (if p a then (1:ℕ) else 0) else 1)
        = 256 * (if rev then 6 else 990))
    (hd : Disjoint S ((S.filter p).image Prod.swap)) :
    S.card = 253440 ∧ ((S.filter p).image Prod.swap).card = 1536 ∧
    (S ∪ ((S.filter p).image Prod.swap)).card = 254976 := by
  have ha : S.card = 253440 := by simpa using h false
  have hb : ((S.filter p).image Prod.swap).card = 1536 := by
    rw [Finset.card_image_of_injective _ Prod.swap_injective,Finset.card_filter]
    simpa using h true
  exact ⟨ha,hb,by rw [Finset.card_union_of_disjoint hd,ha,hb]⟩

theorem counts : forwardSet.card = 253440 ∧ reverseSet.card = 1536 ∧
    directed.card = 254976 :=
  tally_card (α := Pattern) forwardSet (fun p ↦ HingeRows.hinge p.2 ∈ support p.1)
    total no_duplicate

end
end Aperanton.WilsonHaarContraction4D.SkewCensus
