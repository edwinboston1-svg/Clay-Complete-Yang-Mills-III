/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoSeparatedFourthLinksOnTheOverlappingSixStepWilsonRows4D

/-!
# Count six-step pairs by the shared positive bond

Translate that link to the origin. The two faces of each walk have
distinguished roles because the shared link cannot be updated. Sum
over ordered pairs of hinges. Fourth links enter only as witnesses.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
namespace Aperanton.WilsonHaarContraction4D.TwoReturns
open Aperanton.LatticeGaugeModel4D
open Aperanton.WalksByMovesOnTheTorus4D (lcode lcode_injective maskOf testBit_maskOf)
open Aperanton.ChoiceWithASectorOfRankOne4D
  (walkChoice walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.SixtyOneSquaresNotFar4D
  (trP trL candSquare_trL plaqLinks3D_trP trP_trP_neg)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.FourSquaresOfALink4D (candSquare starSet_subset_image)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (mem_starSet)
open Aperanton.SquareOfTheSlice4D (mem_outerSet)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.SixLinksRoundTwoSquares4D (sixWalk)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks someLinks)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk sideOrder sideOrder_props)
open Aperanton.PairsOfTwoPlanes4D (dirOne dirTwo placeAt mem_sideOrder)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.LinkOfSU2OnTheSlice4D (plaqLinks3D_injective)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
local notation "V₀" => Site3D Λ
local notation "Mark" => P × E × P

private def bonds (p : P) := [0,1,2,3].map (plaqLinks3D p)

private def turns (a : Fin 3) :=
  [(dirOne a,false),(dirOne a,true),(dirTwo a,false),(dirTwo a,true)]

private def around (e : E) := (turns e.2).map (candSquare e)

private def triples (e : E) : List Mark :=
  (around e).flatMap fun q ↦
    ((bonds q).filter fun h ↦ lcode h != lcode e).flatMap fun h ↦
      (around h).map fun p ↦ (p,h,q)

private def left (s : Mark) :=
  (bonds s.1).filter fun e ↦ lcode e != lcode s.2.1

private def allEdges (s : Mark) := bonds s.1 ++ bonds s.2.2

private def shadow (l : List E) := l.flatMap fun e ↦ (around e).flatMap bonds

private def clear (l r : List E) : Bool :=
  (maskOf (l.map lcode) &&& maskOf (r.map lcode)) == 0

private def choices (s : Mark) :=
  (bonds s.2.2).filter fun e ↦ clear [e] (shadow (left s))

private def ok (s t : Mark) : Bool :=
  (choices s).any fun e ↦
    clear (e :: left s) (allEdges t) && (choices t).any fun f ↦
      clear (f :: left t) (allEdges s) && clear (e :: left s) (shadow (f :: left t))

private def roster (i : Fin 3) : List (Mark × Mark) :=
  let l := triples (0,i)
  l.flatMap fun a ↦ (l.filter (ok a)).map fun b ↦ (a,b)

set_option maxHeartbeats 16000000 in
-- Three possible positive directions at the origin, with both periodic seams.
private theorem by_axis : ∀ i : Fin 3, (roster i).length = 176 := by decide +kernel

private lemma on_face {p : P} {e : E} :
    e ∈ bonds p ↔ ∃ i, plaqLinks3D p i = e := by
  rw [bonds,List.mem_map]
  exact ⟨fun ⟨i,_,h⟩ ↦ ⟨i,h⟩, fun ⟨i,h⟩ ↦
    ⟨i,(show ∀ k : Fin 4, k ∈ [0,1,2,3] by decide) i,h⟩⟩

private lemma near {p : P} {e : E} (h : e ∈ bonds p) : p ∈ around e := by
  obtain ⟨⟨b,r⟩,hc,rfl⟩ := Finset.mem_image.mp
    (starSet_subset_image e (mem_starSet.mpr (on_face.mp h)))
  have hn : b ≠ e.2 := (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1
  exact List.mem_map.mpr ⟨(b,r),(show ∀ a b : Fin 3, ∀ r : Bool, b ≠ a →
    (b,r) ∈ turns a by decide) _ _ _ hn,rfl⟩

private lemma incident {e : E} {p : P} (h : p ∈ around e) : e ∈ bonds p := by
  obtain ⟨⟨b,r⟩,hb,rfl⟩ := List.mem_map.mp h
  have ref : ∀ a b : Fin 3, ∀ r : Bool, (b,r) ∈ turns a →
      plaqLinks3D (candSquare ((0 : V₀),a) (b,r)) (placeAt a b r) = ((0 : V₀),a) := by
    decide +kernel
  refine on_face.mpr ⟨placeAt e.2 b r,?_⟩
  have he : trL e.1 ((0 : V₀),e.2) = e := by simp [trL]
  have ht := congrArg (trL e.1) (ref e.2 b r hb)
  rwa [← plaqLinks3D_trP,← candSquare_trL,he] at ht

private lemma clear_of {l r : List E} (h : ∀ e ∈ l, e ∉ r) : clear l r = true := by
  unfold clear
  apply beq_iff_eq.mpr
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_land,testBit_maskOf,testBit_maskOf]
  by_cases he : i ∈ l.map lcode
  · have hn : i ∉ r.map lcode := by
      obtain ⟨e,hl,rfl⟩ := List.mem_map.mp he
      rintro hi
      obtain ⟨f,hf,heq⟩ := List.mem_map.mp hi
      exact h e hl (lcode_injective heq ▸ hf)
    simp [hn]
  · simp [he]

private lemma move_inj (v : V₀) : Function.Injective (trL (M := Λ) v) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simp [trL] at h
  simp [h.1,h.2]

private lemma moved (v : V₀) (p : P) (e : E) :
    trL v e ∈ bonds (trP v p) ↔ e ∈ bonds p := by
  rw [on_face,on_face]
  simp_rw [plaqLinks3D_trP,(move_inj v).eq_iff]

private lemma pull (v : V₀) {p : P} {e : E} (h : trL v e ∈ bonds p) :
    e ∈ bonds (trP (-v) p) :=
  (moved v _ _).mp (by rwa [trP_trP_neg])

private lemma near_pull (v : V₀) {l k : List E}
    (h : ∀ b ∈ k, ∃ a ∈ l, trL v a = b) {e : E} (he : trL v e ∈ shadow k) :
    ∃ a ∈ l, ∃ p : P, a ∈ bonds p ∧ e ∈ bonds p := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,ha,rfl⟩ := h b hb
  exact ⟨a,ha,trP (-v) p,pull v (incident hp),pull v hc⟩

private def mid (a : Pack) := plaqLinks3D a.p a.i
private def mark (v : V₀) (a : Pack) : Mark := (trP v a.p,trL v (mid a),trP v a.q)
private def point (v : V₀) (a : Pack) := trL v (plaqLinks3D a.q a.l)
private def takeFour (v : V₀) (a : Pack) := point v a :: left (mark v a)

private lemma cover_left (v : V₀) (a : Pack) (b : E) (h : b ∈ left (mark v a)) :
    ∃ e ∈ someLinks a.p (othersOf a.i), trL v e = b := by
  obtain ⟨hb,hne⟩ := List.mem_filter.mp h
  obtain ⟨i,rfl⟩ := on_face.mp hb
  have hi : i ≠ a.i := by
    intro he
    subst i
    simp [mark,mid,plaqLinks3D_trP] at hne
  exact ⟨_,mem_someLinks.mpr ⟨i,(mem_othersOf _ _).mpr hi,rfl⟩,
    (plaqLinks3D_trP v a.p i).symm⟩

private lemma cover_four (v : V₀) (a : Pack) (b : E) (h : b ∈ takeFour v a) :
    ∃ e ∈ links a, trL v e = b := by
  rcases List.mem_cons.mp h with he|ht
  · exact ⟨_,List.mem_append.mpr (.inr (List.mem_singleton_self _)),he.symm⟩
  obtain ⟨e,he,he'⟩ := cover_left v a b ht
  exact ⟨e,List.mem_append.mpr (.inl he),he'⟩

private lemma mark_choice (v : V₀) (a : Pack) : point v a ∈ choices (mark v a) := by
  refine List.mem_filter.mpr ⟨(moved v a.q _).mpr (on_face.mpr ⟨a.l,rfl⟩),clear_of ?_⟩
  intro f hf he
  obtain rfl := List.mem_singleton.mp hf
  obtain ⟨e,he',p,hp,hq⟩ :=
    near_pull v (cover_left v a) (e := plaqLinks3D a.q a.l) he
  obtain ⟨i,hi,rfl⟩ := mem_someLinks.mp he'
  obtain ⟨j,hj⟩ := on_face.mp hq
  by_cases hs : p = a.p
  · subst p
    exact a.far.1 j hj
  exact a.far.2 i hi p (mem_outerSet.mpr ⟨hs,mem_starSet.mpr (on_face.mp hp)⟩) j hj

private lemma miss_all {a b : Pack} (v : V₀) (hab : avoids a b) :
    clear (takeFour v a) (allEdges (mark v b)) = true := by
  apply clear_of
  intro e he h
  obtain ⟨d,hd,rfl⟩ := cover_four v a e he
  rcases List.mem_append.mp h with hp|hp
  · obtain ⟨i,hi⟩ := on_face.mp ((moved v b.p d).mp hp)
    exact (hab d hd i).1 hi
  obtain ⟨i,hi⟩ := on_face.mp ((moved v b.q d).mp hp)
  exact (hab d hd i).2 hi

private lemma both {x y : Bool} (h : x = true ∧ y = true) : (x && y) = true := by
  rw [h.1,h.2]
  rfl

private lemma marked_ok (v : V₀) {a b : Pack} (ha : avoids a b) (hb : avoids b a)
    (h : Apart (links a) (links b)) : ok (mark v a) (mark v b) = true := by
  refine List.any_eq_true.mpr ⟨_,mark_choice v a,both
    ⟨miss_all v ha,List.any_eq_true.mpr ⟨_,mark_choice v b,
      both ⟨miss_all v hb,clear_of ?_⟩⟩⟩⟩
  intro e he hf
  obtain ⟨u,hu,rfl⟩ := cover_four v a e he
  obtain ⟨w,hw,p,h₁,h₂⟩ := near_pull v (cover_four v b) (e := u) hf
  obtain ⟨i,rfl⟩ := on_face.mp h₁
  obtain ⟨j,rfl⟩ := on_face.mp h₂
  exact h.2 p j i hu hw

private lemma other {p : P} {e : E} {i : Fin 4} :
    e ∈ someLinks p (sideOrder i) ↔ e ≠ plaqLinks3D p i ∧ e ∈ bonds p := by
  rw [mem_someLinks,on_face]
  constructor
  · rintro ⟨k,hk,rfl⟩
    refine ⟨fun he ↦ ?_,k,rfl⟩
    have heq := plaqLinks3D_injective (M := Λ) (fun _ ↦ by norm_num) p he
    exact (sideOrder_props i).2.2 (heq ▸ hk)
  rintro ⟨hne,k,rfl⟩
  exact ⟨k,mem_sideOrder i k (fun he ↦ hne (congrArg (plaqLinks3D p) he)),rfl⟩

private lemma on_walk (a : Pack) (e : E) :
    e ∈ (sixWalk a.p a.i a.q a.j).map Prod.fst ↔
      e ≠ mid a ∧ (e ∈ bonds a.p ∨ e ∈ bonds a.q) := by
  rw [mem_map_fst_sixWalk,other,other,mid,a.hinge,and_or_left]

private lemma read_edge {a : Pack} {e : E} (h : e ∈ support (index a)) :
    e ≠ mid a ∧ (e ∈ bonds a.p ∨ e ∈ bonds a.q) := by
  apply (on_walk a e).mp
  by_contra hn
  exact (Finset.mem_filter.mp h).2 (walkChoice_val_of_not_mem hn)

private lemma enter {a b : Pack} {e : E} (h : avoids a b)
    (ha : e ∈ support (index a)) (hb : e ∈ support (index b)) :
    mark (-e.1) a ∈ triples (0,e.2) := by
  obtain ⟨hne,hor⟩ := read_edge ha
  have hq : e ∈ bonds a.q := by
    rcases hor with hp|hp
    · obtain ⟨i,hi,hij⟩ := mem_someLinks.mp
        (other.mpr (show e ≠ plaqLinks3D a.p a.i ∧ e ∈ bonds a.p from ⟨hne,hp⟩))
      have h₁ : e ∈ links a := List.mem_append.mpr (.inl (mem_someLinks.mpr
        ⟨i,(mem_othersOf _ _).mpr (by
          intro h₀
          exact (sideOrder_props a.i).2.2 (h₀ ▸ hi)),hij⟩))
      have h₂ := h e h₁
      rcases (read_edge hb).2 with h₃|h₃
      · obtain ⟨k,hk⟩ := on_face.mp h₃
        exact False.elim ((h₂ k).1 hk)
      obtain ⟨k,hk⟩ := on_face.mp h₃
      exact False.elim ((h₂ k).2 hk)
    exact hp
  have hz : (0,e.2) = trL (-e.1) e := by simp [trL]
  rw [hz]
  have h₁ : mid a ∈ bonds a.q := on_face.mpr ⟨a.j,a.hinge.symm⟩
  have h₂ : mid a ∈ bonds a.p := on_face.mpr ⟨a.i,rfl⟩
  refine List.mem_flatMap.mpr ⟨_,near ((moved (-e.1) a.q e).mpr hq),?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr
    ⟨(moved (-e.1) _ _).mpr h₁,?_⟩,List.mem_map.mpr
      ⟨_,near ((moved (-e.1) _ _).mpr h₂),rfl⟩⟩
  exact bne_iff_ne.mpr fun he ↦ hne ((move_inj _ (lcode_injective he)).symm)

private def recover (v : V₀) (s : Mark) : Pattern :=
  fun e ↦ if trL v e ≠ s.2.1 ∧ trL v e ∈ allEdges s then 1 else 0

private lemma decoded (a : Pack) (v : V₀) : recover v (mark v a) = index a := by
  funext e
  have h : (trL v e ≠ (mark v a).2.1 ∧ trL v e ∈ allEdges (mark v a)) ↔
      e ∈ (sixWalk a.p a.i a.q a.j).map Prod.fst := by
    simp only [mark,allEdges,List.mem_append,moved,ne_eq,(move_inj v).eq_iff,on_walk]
  unfold recover
  split
  · rename_i he
    exact Fin.ext (walkChoice_val_of_mem (N := 11) (h.mp he)).symm
  · rename_i he
    exact Fin.ext (walkChoice_val_of_not_mem (N := 11) (mt h.mpr he)).symm

private def cells (e : E) :=
  ((roster e.2).map fun s ↦ (recover (-e.1) s.1, recover (-e.1) s.2)).toFinset

private lemma enumeration : selected ⊆ Finset.univ.biUnion cells := by
  classical
  rintro ⟨m,n⟩ hp
  have hi : admits m n := ((selected_iff m n).mp hp).2
  obtain ⟨hc,a,b,rfl,rfl,ha,hb,hab⟩ := hi
  obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one hc.symm)
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp he
  refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨(mark (-e.1) a,mark (-e.1) b),?_,?_⟩)⟩
  · exact List.mem_flatMap.mpr ⟨_,enter ha h₁ h₂,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨enter hb h₂ h₁,marked_ok _ ha hb hab⟩,rfl⟩⟩
  exact Prod.ext (decoded _ _) (decoded _ _)

/-- Count the directed pairs by their one common link. Witnesses for
different choices of the fourth link do not multiply the cost. -/
theorem census : selected.card ≤ 33792 := by
  have h (e : E) : (cells e).card ≤ 176 := by
    unfold cells
    apply (List.toFinset_card_le _).trans
    rw [List.length_map,by_axis]
  refine (Finset.card_le_card enumeration).trans
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun e _ ↦ h e).trans ?_))
  have hn : Fintype.card (Link3D Λ) = 192 := by
    rw [Fintype.card_prod,Fintype.card_pi]
    simp [ZMod.card]
  rw [Finset.sum_const,Finset.card_univ,hn]
  norm_num

open Aperanton.WilsonHaarContraction4D.AllSlabs
open Aperanton.WilsonHaarContraction4D.JointTransfer (loss)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.ClayYangMillsDefs

theorem directed_price :
    (∑ p ∈ selected, actualCell p.1 p.2) ≤ 0.000014782572 := by
  have hc : (selected.card : ℝ) ≤ 33792 := by exact_mod_cast census
  exact selected_price.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (by norm_num))

theorem signed_census :
    0.04884517 * (0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.409) ≤
      0.059492 * 1.409 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (tailAmount - 0.000109872980) := by
  refine signed_after_diagonal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [TwoReturns.split]
  linarith only [directed_price]

end
end Aperanton.WilsonHaarContraction4D.TwoReturns
